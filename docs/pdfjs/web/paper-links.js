/* Link numbered paper items to their checked Lean declaration anchors. */
(function () {
  "use strict";

  const linkedLayers = new Set();
  let pendingClick = null;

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

  function textNodes(layer) {
    const walker = document.createTreeWalker(layer, NodeFilter.SHOW_TEXT | NodeFilter.SHOW_ELEMENT);
    const nodes = [];
    let text = "";
    while (walker.nextNode()) {
      const node = walker.currentNode;
      if (node.nodeType === Node.ELEMENT_NODE) {
        if (node.nodeName === "BR") text += "\n";
        continue;
      }
      if (!node.nodeValue) continue;
      nodes.push({node, start: text.length, end: text.length + node.nodeValue.length});
      text += node.nodeValue;
    }
    return {nodes, text};
  }

  function headingRange(layer, item) {
    const pattern = new RegExp("\\b" + escapeRegExp(item.kind) + "\\s*" +
      escapeRegExp(item.number) + "(?:\\s*\\((?:[^()]|\\([^()]*\\))*\\))?\\s*\\.");
    const content = textNodes(layer);
    const match = pattern.exec(content.text);
    if (!match) return null;
    const start = match.index;
    const end = start + match[0].length;
    let startNode, endNode, startOffset, endOffset;
    for (const entry of content.nodes) {
      if (!startNode && start >= entry.start && start < entry.end) {
        startNode = entry.node;
        startOffset = start - entry.start;
      }
      if (end > entry.start && end <= entry.end) {
        endNode = entry.node;
        endOffset = end - entry.start;
        break;
      }
    }
    if (!startNode || !endNode) return null;
    const range = document.createRange();
    range.setStart(startNode, startOffset);
    range.setEnd(endNode, endOffset);
    return range;
  }

  function updateHeading(layer, heading) {
    const layerRect = layer.getBoundingClientRect();
    const rects = Array.from(heading.range.getClientRects());
    while (heading.links.length > rects.length) heading.links.pop().remove();
    rects.forEach((rect, index) => {
      if (!heading.links[index]) {
        heading.links[index] = makeLink(heading.item);
        layer.appendChild(heading.links[index]);
      }
      const link = heading.links[index];
      link.style.left = (rect.left - layerRect.left) + "px";
      link.style.top = (rect.top - layerRect.top) + "px";
      link.style.width = Math.max(rect.width, 4) + "px";
      link.style.height = Math.max(rect.height, 4) + "px";
    });
  }

  function updateLayer(layer) {
    if (!layer.isConnected) {
      linkedLayers.delete(layer);
      return;
    }
    for (const heading of layer.paperHeadings || []) updateHeading(layer, heading);
  }

  function scheduleUpdate(layer) {
    if (layer.paperUpdatePending) return;
    layer.paperUpdatePending = true;
    window.requestAnimationFrame(() => {
      layer.paperUpdatePending = false;
      updateLayer(layer);
    });
  }

  function updateAll() {
    for (const layer of linkedLayers) scheduleUpdate(layer);
  }

  function clearLayer(layer) {
    for (const heading of layer.paperHeadings || []) {
      heading.range.detach();
      for (const link of heading.links) link.remove();
    }
    layer.paperHeadings = [];
    layer.paperLabels = new Set();
  }

  function linkHeading(layer, item) {
    if (!item || !item.label || !item.kind || !item.number || !item.pdf) return false;
    if (!layer.paperHeadings) clearLayer(layer);
    if (layer.paperLabels.has(item.label)) return true;
    const range = headingRange(layer, item);
    if (!range) return false;
    const heading = {item, range, links: []};
    layer.paperHeadings.push(heading);
    layer.paperLabels.add(item.label);
    linkedLayers.add(layer);
    updateHeading(layer, heading);
    if (!layer.paperResizeObserver && "ResizeObserver" in window) {
      layer.paperResizeObserver = new ResizeObserver(() => scheduleUpdate(layer));
      layer.paperResizeObserver.observe(layer);
    }
    return heading.links.length > 0;
  }

  function hitLink(layer, x, y) {
    updateLayer(layer);
    for (const link of layer.querySelectorAll(".paper-pdf-link")) {
      const rect = link.getBoundingClientRect();
      if (x >= rect.left && x <= rect.right && y >= rect.top && y <= rect.bottom) return link;
    }
    return null;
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

    function linkPage(pageNumber, layer) {
      if (!pageNumber || !layer) return;
      window.setTimeout(() => {
        clearLayer(layer);
        for (const item of records.filter(record => record.page === pageNumber)) {
          linkHeading(layer, item);
        }
      }, 0);
    }

    const application = window.PDFViewerApplication;
    application.eventBus.on("textlayerrendered", function (event) {
      const pageNumber = event.pageNumber || (event.source && event.source.pageNumber);
      const layer = event.source && event.source.textLayer;
      linkPage(pageNumber, layer && layer.div);
    });
    for (const name of ["scalechanging", "rotationchanging", "pagesupdate"]) {
      application.eventBus.on(name, updateAll);
    }
    window.addEventListener("resize", updateAll);

    // A cached PDF can render before the item index arrives.
    for (const layer of document.querySelectorAll(".page .textLayer")) {
      const page = layer.closest(".page");
      linkPage(Number(page && page.dataset.pageNumber), layer);
    }
  }

  document.addEventListener("dblclick", function () {
    if (pendingClick) {
      window.clearTimeout(pendingClick);
      pendingClick = null;
    }
  });

  document.addEventListener("click", function (event) {
    if (event.target.closest(".paper-pdf-link")) return;
    const layer = event.target.closest(".textLayer");
    if (!layer || event.button !== 0 || event.detail > 1) return;
    const selection = window.getSelection();
    if (selection && !selection.isCollapsed) return;
    const link = hitLink(layer, event.clientX, event.clientY);
    if (!link) return;
    event.preventDefault();
    if (pendingClick) window.clearTimeout(pendingClick);
    pendingClick = window.setTimeout(() => {
      pendingClick = null;
      link.click();
    }, 250);
  });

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
