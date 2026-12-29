"""Scan Lean declarations, imports and paper documentation."""
import re
from collections import defaultdict
from pathlib import Path

from lean_html import anchor_for
from lean_metadata import (DECL_RE, EXPECTED_MODULE_COUNT, EXTERNAL_IMPORTS,
                           IMPORT_RE, LEAN_REF_RE, P136_ENTRY_MODULES, P139_ENTRY_MODULES,
                           P141_ENTRY_MODULES, PAPER_ENTRIES)
from paper_docs import PaperDocumentation


class LeanSourceIndex:
    def __init__(self, repo, nodes, css, theme_js):
        self.repo = Path(repo)
        self.nodes = nodes
        self.css = css
        self.theme_js = theme_js
        self.source_root = self.repo / "lean" / "Research" / "Zpd"
        self.docs = self.repo / "docs"
        self.sources = {}
        self.paper_files = {}
        self.file_papers = defaultdict(list)
        self.references = set()
        self.sitemap_urls = []
        self.documentation = PaperDocumentation(self.repo)
        self._scan_sources()
        self.documentation.attach_sources(self.sources)

    def _scan_sources(self):
        basenames = defaultdict(list)
        for path in sorted(self.source_root.rglob("*.lean")):
            relative = path.relative_to(self.source_root).as_posix()
            text = path.read_text(encoding="utf-8")
            self.sources[relative] = {
                "path": path,
                "text": text,
                "lines": text.splitlines(),
                "imports": [],
                "declarations": {},
                "declaration_kinds": {},
                "anonymous_declarations": set(),
                "anchors": {},
                "by_basename": defaultdict(list),
            }
            basenames[path.stem].append(relative)
        self.basenames = dict(basenames)
        for relative, source in self.sources.items():
            self._scan_declarations(relative, source)

    @staticmethod
    def _code_lines(text):
        """Return source lines with nested comments blanked, preserving line numbers."""
        result = []
        depth = 0
        in_string = False
        for raw in text.splitlines():
            line = []
            index = 0
            escaped = False
            while index < len(raw):
                if depth:
                    if raw.startswith("-/", index):
                        depth -= 1
                        index += 2
                    else:
                        index += 1
                    continue
                char = raw[index]
                if char == '"' and not escaped:
                    in_string = not in_string
                    line.append(char)
                    index += 1
                    continue
                if not in_string and raw.startswith("--", index):
                    break
                if not in_string and raw.startswith("/-", index):
                    depth += 1
                    index += 2
                    continue
                line.append(char)
                escaped = in_string and char == "\\" and not escaped
                if char != "\\":
                    escaped = False
                index += 1
            result.append("".join(line))
        return result

    def _scan_declarations(self, relative, source):
        namespace = []
        frames = []
        code_lines = self._code_lines(source["text"])
        for number, line in enumerate(code_lines, 1):
            namespace_match = re.match(r"^\s*namespace\s+([A-Za-z0-9_.]+)\s*(?:--.*)?$", line)
            if namespace_match:
                full = namespace_match.group(1)
                parts = full.split(".")
                namespace.extend(parts)
                frames.append(("namespace", parts[-1], full))
                continue
            section_match = re.match(r"^\s*(?:noncomputable\s+)?section(?:\s+([A-Za-z0-9_.]+))?\s*(?:--.*)?$", line)
            if section_match:
                frames.append(("section", section_match.group(1) or "", ""))
                continue
            end_match = re.match(r"^\s*end(?:\s+([A-Za-z0-9_.]+))?\s*(?:--.*)?$", line)
            if end_match and frames:
                kind, _name, _full = frames.pop()
                if kind == "namespace":
                    count = len(_full.split("."))
                    del namespace[-count:]
                continue
            match = DECL_RE.match(line)
            if not match:
                continue
            kind = match.group("kind")
            name = match.group("name")
            anonymous = name is None
            if anonymous:
                if kind not in {"instance", "example"}:
                    continue
                name = f"anonymous_{kind}_{number}"
            name = name.rstrip(".")
            full = ".".join(namespace + [name]) if namespace else name
            if full in source["declarations"]:
                raise SystemExit(f"lean-code: duplicate declaration {relative}:{full}")
            anchor = anchor_for(full)
            if anchor in source["anchors"]:
                raise SystemExit(f"lean-code: anchor collision {relative}:{full}")
            source["anchors"][anchor] = full
            source["declarations"][full] = (number, anchor)
            source["declaration_kinds"][full] = kind
            if anonymous:
                source["anonymous_declarations"].add(full)
            source["by_basename"][name].append(full)
        for line in code_lines:
            match = IMPORT_RE.match(line)
            if match:
                source["imports"].append(self._resolve_import(relative, match.group(1)))

    def _resolve_import(self, importer, name):
        if name.startswith(EXTERNAL_IMPORTS):
            return None
        if name.startswith("Research.Zpd."):
            candidate = name[len("Research.Zpd."):].replace(".", "/") + ".lean"
        elif "." not in name:
            candidates = self.basenames.get(name, [])
            parent = Path(importer).parent.as_posix()
            local = [candidate for candidate in candidates if Path(candidate).parent.as_posix() == parent]
            if len(local) == 1:
                candidate = local[0]
            elif len(candidates) == 1:
                candidate = candidates[0]
            else:
                raise SystemExit(f"lean-code: ambiguous or missing bare import {importer}: {name}")
        else:
            raise SystemExit(f"lean-code: unsupported import {importer}: {name}")
        if candidate not in self.sources:
            raise SystemExit(f"lean-code: unresolved import {importer}: {name}")
        return candidate

    def _check_graph(self):
        state = {}
        def visit(relative):
            if state.get(relative) == 1:
                raise SystemExit("lean-code: import cycle at " + relative)
            if state.get(relative) == 2:
                return
            state[relative] = 1
            for dependency in self.sources[relative]["imports"]:
                if dependency:
                    visit(dependency)
            state[relative] = 2
        for relative in self.sources:
            visit(relative)

    def _entry_files(self, slug):
        if slug == "zpd-nullstellensatz-m2":
            entries = sorted(path.relative_to(self.source_root).as_posix()
                             for path in self.source_root.glob("PaperNullstellensatzM2*.lean"))
            if len(entries) != 249:
                raise SystemExit(f"lean-code: expected 249 Nullstellensatz entry modules, found {len(entries)}")
            return entries
        if slug == "zpd-fzpd-m2":
            files = {match.group(1) for node in self.nodes.values() if node["id"].startswith("res_fzpd_")
                     for match in LEAN_REF_RE.finditer(node.get("lean", ""))}
            files.update(["FzpdM2FinalAssembly.lean", "FzpdM2ExamplesF3Complete.lean", "FzpdM2ExactCountCertificates.lean"])
            files.update(P136_ENTRY_MODULES)
            files.update(P139_ENTRY_MODULES)
            files.update(P141_ENTRY_MODULES)
            return sorted(files)
        return [name + ".lean" for name in PAPER_ENTRIES[slug]]

    def _closure(self, entries):
        seen = set()
        def visit(relative):
            if relative in seen:
                return
            if relative not in self.sources:
                raise SystemExit("lean-code: missing entry module " + relative)
            seen.add(relative)
            for dependency in self.sources[relative]["imports"]:
                if dependency:
                    visit(dependency)
        for entry in entries:
            visit(entry)
        return seen

    def _resolve_declaration(self, relative, name):
        if relative not in self.sources:
            raise SystemExit("lean-code: missing source " + relative)
        declarations = self.sources[relative]["declarations"]
        if name in declarations:
            full = name
        else:
            matches = self.sources[relative]["by_basename"].get(name, [])
            if len(matches) != 1:
                raise SystemExit(f"lean-code: unresolved or ambiguous declaration {relative}:{name} ({len(matches)} matches)")
            full = matches[0]
        number, anchor = declarations[full]
        return full, number, anchor
