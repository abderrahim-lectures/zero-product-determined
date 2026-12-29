"""Resolve Lean declarations to verified paper items and PDF pages."""
import hashlib
import json
import posixpath
import re
import subprocess
from collections import defaultdict
from pathlib import Path

LABEL_RE = re.compile(r"`((?:thm|lem|prop|cor|def|ex|rem):[^`]+)`")
OWN_ITEM_RE = re.compile(
    r"^\s*(?:the\s+)?(?:main\s+)?(?:theorem|lemma|proposition|corollary|definition|example|remark)"
    r"\b[^`\n]*`((?:thm|lem|prop|cor|def|ex|rem):[^`]+)`", re.I)
KIND_NAMES = {"thm", "lem", "prop", "cor", "def", "ex", "rem"}


def sha256(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def heading_pattern(item):
    return re.compile(r"^\s*" + re.escape(item["kind"]) + r"\s+"
                      + re.escape(item["number"])
                      + r"(?:\s+\((?:[^()\n]|\([^()\n]*\))*\))?\.", re.M)


class PaperDocumentation:
    def __init__(self, repo):
        self.repo = Path(repo)
        data = json.loads((self.repo / "tools" / "paper-items.json").read_text(encoding="utf-8"))
        self.papers = {paper["slug"]: paper for paper in data["papers"]}
        self.by_label = defaultdict(list)
        for paper in self.papers.values():
            self._validate_paper(paper)
            for item in paper["items"]:
                record = dict(item)
                record.update(slug=paper["slug"], pdf=paper["pdf"])
                self.by_label[item["label"]].append(record)
        override_path = self.repo / "tools" / "paper-declarations.json"
        self.overrides = json.loads(override_path.read_text(encoding="utf-8")) if override_path.is_file() else {}

    def _validate_paper(self, paper):
        slug = paper["slug"]
        tex = self.repo / "paper" / slug / f"{slug}.tex"
        pdf = self.repo / "pdf" / paper["pdf"]
        if sha256(tex) != paper["tex_sha256"] or sha256(pdf) != paper["pdf_sha256"]:
            raise SystemExit(f"paper-docs: stale paper index for {slug}; rebuild tools/paper-items.json")
        source = tex.read_text(encoding="utf-8")
        labels = set(re.findall(r"\\label\{([^}]+)\}", source))
        for item in paper["items"]:
            if item["label"] not in labels:
                raise SystemExit(f"paper-docs: unknown label {slug}:{item['label']}")
            if item["label"].split(":", 1)[0] not in KIND_NAMES or item["page"] < 1:
                raise SystemExit(f"paper-docs: invalid item {slug}:{item['label']}")

    def verify_pdf_pages(self):
        """Check every indexed item heading on its recorded physical PDF page."""
        checked = 0
        for paper in self.papers.values():
            pdf = self.repo / "pdf" / paper["pdf"]
            result = subprocess.run(["pdftotext", "-layout", str(pdf), "-"],
                                    check=True, capture_output=True, text=True)
            pages = result.stdout.split("\f")
            for item in paper["items"]:
                if item["page"] > len(pages) or not heading_pattern(item).search(pages[item["page"] - 1]):
                    raise SystemExit(f"paper-docs: PDF page mismatch {paper['slug']}:{item['label']}")
                checked += 1
        return checked

    @staticmethod
    def _doc_comment(lines, declaration_line):
        index = declaration_line - 2
        while index >= 0 and (not lines[index].strip() or lines[index].lstrip().startswith("@[")):
            index -= 1
        if index < 0 or not lines[index].rstrip().endswith("-/"):
            return ""
        end = index
        while index >= 0:
            stripped = lines[index].lstrip()
            if stripped.startswith("/--"):
                return "\n".join(lines[index:end + 1])
            if stripped.startswith("/-"):
                return ""
            index -= 1
        return ""

    def scan(self, sources):
        seen_overrides = set()
        for relative, source in sources.items():
            source["paper_labels"] = {}
            source["paper_overrides"] = {}
            source["declaration_notes"] = {}
            for full, (line, _anchor) in source["declarations"].items():
                comment = re.sub(r"^\s*/--\s*", "", self._doc_comment(source["lines"], line))
                note = re.sub(r"\s+", " ", re.sub(r"-/\s*$", "", comment)).strip()
                if note:
                    source["declaration_notes"][full] = note
                labels = LABEL_RE.findall(comment)
                own_item = OWN_ITEM_RE.match(comment)
                if len(labels) == 1 and own_item and own_item.group(1) == labels[0]:
                    source["paper_labels"][full] = labels
                key = relative + "::" + full
                override = self.overrides.get(key)
                if override:
                    seen_overrides.add(key)
                    source["paper_overrides"][full] = override
        missing = sorted(set(self.overrides) - seen_overrides)
        if missing:
            raise SystemExit("paper-docs: overrides name missing declarations: " + ", ".join(missing))
        for key, override in self.overrides.items():
            slug, label = override["slug"], override["label"]
            matches = [item for item in self.by_label.get(label, []) if item["slug"] == slug]
            if slug not in self.papers or len(matches) != 1:
                raise SystemExit(f"paper-docs: invalid override value {key}")

    def validate_used(self, used_files):
        unused = sorted(key for key in self.overrides if key.split("::", 1)[0] not in used_files)
        if unused:
            raise SystemExit("paper-docs: overrides name unused modules: " + ", ".join(unused))

    def items_for(self, relative, full, file_papers):
        source_papers = set(file_papers[relative])
        records = []
        override = self.overrides.get(relative + "::" + full)
        if override:
            slug, label = override["slug"], override["label"]
            matches = [item for item in self.by_label.get(label, [])
                       if item["slug"] == slug and slug in source_papers]
            if len(matches) != 1:
                raise SystemExit(f"paper-docs: invalid override {relative}:{full}")
            return matches
        for label in self.sources_labels(relative, full):
            matches = [item for item in self.by_label.get(label, []) if item["slug"] in source_papers]
            if len(matches) == 1:
                records.extend(matches)
        unique = {(item["slug"], item["label"]): item for item in records}
        return [unique[key] for key in sorted(unique)]

    def sources_labels(self, relative, full):
        return self._sources[relative]["paper_labels"].get(full, [])

    def attach_sources(self, sources):
        self._sources = sources
        self.scan(sources)

    def note_for(self, relative, full, items):
        override = self.overrides.get(relative + "::" + full, {})
        if override.get("note"):
            return override["note"]
        note = self._sources[relative]["declaration_notes"].get(full)
        if note:
            return note
        if items:
            item = items[0]
            return f"This declaration formalizes {item['kind']} {item['number']} in {item['slug']}."
        line, _anchor = self._sources[relative]["declarations"][full]
        raw = self._sources[relative]["lines"][line - 1]
        match = re.search(r"\b(theorem|lemma|def|abbrev|instance|example|structure|inductive|class|opaque|axiom|constant)\b", raw)
        kind = self._sources[relative]["declaration_kinds"].get(full, match.group(1) if match else "declaration")
        name = full.rsplit(".", 1)[-1]
        if full in self._sources[relative]["anonymous_declarations"]:
            if kind == "instance":
                return f"Typeclass instance at line {line}. It supplies the displayed construction to Lean's typeclass system."
            return f"Example at line {line}. It checks the displayed statement in the proof library."
        if kind in {"theorem", "lemma"}:
            return f"{kind.capitalize()} {name}. The displayed Lean declaration gives its exact statement and proof."
        if kind in {"def", "abbrev"}:
            return f"Definition {name}. It introduces a notion used by the formal proof library."
        if kind == "instance":
            return f"Typeclass instance {name}. It supplies this construction to Lean's typeclass system."
        if kind == "example":
            return f"Example {name}. It checks the displayed statement in the proof library."
        if kind in {"structure", "inductive", "class"}:
            return f"Data definition {name}. It packages the data used by the formal proofs."
        return f"Declaration {name}. Its exact statement is shown in the source lines below."

    def pdf_href(self, relative, item):
        page_path = "code/source/" + relative + ".html"
        base = posixpath.relpath("pdf/" + item["pdf"], posixpath.dirname(page_path))
        return f"{base}#page={item['page']}"

    def coverage(self, sources, used_files, file_papers):
        total = mapped = 0
        for relative in sorted(used_files):
            for full in sources[relative]["declarations"]:
                total += 1
                if self.items_for(relative, full, file_papers):
                    mapped += 1
        return {"declarations": total, "paper_items": mapped, "supporting": total - mapped}
