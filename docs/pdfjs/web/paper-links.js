/* Link numbered paper items to their checked Lean declaration anchors. */
(function () {
  "use strict";

  function escapeRegExp(text) {
    return text.replace(/[.*+?^${}()|[\]\\]/g, "\\$&");
  }

  function makeLink(item) {
    const link = document.createElement("a");
    link.className = "paper-pdf-link";
    link.dataset.paperLabel = item.label;
    if (item.declarations && item.declarations.length) {
      const declaration = item.declarations[0];
      link.href = "../../" + declaration.url;
      link.title = "Open Lean declaration: " + declaration.name;
      link.setAttribute("aria-label", item.kind + " " + item.number + ": open Lean declaration " + declaration.name);
    } else {
      link.href = "../../" + item.fallback;
      link.title = "No direct Lean declaration is recorded. Open the paper code index.";
      link.setAttribute("aria-label", item.kind + " " + item.number + ": no direct declaration; open paper code index");
    }
    link.target = "_blank";
    link.rel = "noopener";
    return link;
  }

  function linkHeading(layer, item) {
    if (!item || !item.kind || !item.number ||
        layer.querySelector('[data-paper-label="' + CSS.escape(item.label) + '"]')) return false;
    const pattern = new RegExp("\\b" + escapeRegExp(item.kind) + "\\s+" +
      escapeRegExp(item.number) + "(?:\\s+\\([^)]*\\))?\\.");
    const walker = document.createTreeWalker(layer, NodeFilter.SHOW_TEXT);
    const nodes = [];
    let text = "";
    while (walker.nextNode()) {
      const node = walker.currentNode;
      if (!node.nodeValue) continue;
      nodes.push(node);
      text += node.nodeValue;
    }
    const match = pattern.exec(text);
    if (!match) return false;
    const start = match.index;
    const end = start + match[0].length;
    let offset = 0, startNode, endNode, startOffset, endOffset;
    for (const node of nodes) {
      const next = offset + node.nodeValue.length;
      if (!startNode && start >= offset && start < next) {
        startNode = node;
        startOffset = start - offset;
      }
      if (end >= offset && end <= next) {
        endNode = node;
        endOffset = end - offset;
        break;
      }
      offset = next;
    }
    if (!startNode || !endNode) return false;
    const range = document.createRange();
    range.setStart(startNode, startOffset);
    range.setEnd(endNode, endOffset);
    const layerRect = layer.getBoundingClientRect();
    let inserted = false;
    for (const rect of Array.from(range.getClientRects())) {
      const link = makeLink(item);
      link.style.position = "absolute";
      link.style.left = (rect.left - layerRect.left) + "px";
      link.style.top = (rect.top - layerRect.top) + "px";
      link.style.width = Math.max(rect.width, 4) + "px";
      link.style.height = Math.max(rect.height, 4) + "px";
      layer.appendChild(link);
      inserted = true;
    }
    range.detach();
    return inserted;
  }

  function attach(items) {
    const byPdf = new Map();
    for (const item of items) {
      if (!byPdf.has(item.pdf)) byPdf.set(item.pdf, []);
      byPdf.get(item.pdf).push(item);
    }
    const file = new URLSearchParams(window.location.search).get("file");
    if (!file) return;
    const pdfName = new URL(file, window.location.href).pathname.split("/").pop();
    const records = byPdf.get(pdfName) || [];
    window.PDFViewerApplication.eventBus.on("textlayerrendered", function (event) {
      const pageNumber = event.pageNumber || (event.source && event.source.pageNumber);
      const layer = event.source && event.source.textLayer;
      if (!pageNumber || !layer || !layer.div) return;
      for (const item of records.filter(record => record.page === pageNumber)) {
        window.setTimeout(() => linkHeading(layer.div, item), 0);
      }
    });
  }

  document.addEventListener("DOMContentLoaded", function () {
    fetch("../../code/paper-items.json")
      .then(response => {
        if (!response.ok) throw new Error("paper item index returned " + response.status);
        return response.json();
      })
      .then(data => attach(data.items || []))
      .catch(error => console.warn("Paper-item links are unavailable:", error.message));
  });
})();
