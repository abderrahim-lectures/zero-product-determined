/* Per-document annotation persistence for the ZPD viewer. No server is used. */
(function () {
  "use strict";

  const DB_NAME = "zpd-pdf-annotations";
  const STORE_NAME = "documents";
  const pdfUrl = new URLSearchParams(window.location.search).get("file");
  if (!pdfUrl) return;

  let databasePromise = null;
  let pdfDocument = null;
  let revision = 0;
  let savedRevision = 0;
  let saveError = null;
  let savePromise = null;
  let saveQueued = false;
  let clearing = false;

  function setStatus(text) {
    try {
      const status = parent.document.getElementById("pdf-storage-status");
      if (status) status.textContent = text;
    } catch (_) {
      // The viewer also works as a standalone page.
    }
  }

  function openDatabase() {
    if (databasePromise) return databasePromise;
    databasePromise = new Promise((resolve, reject) => {
      const request = indexedDB.open(DB_NAME, 1);
      request.onupgradeneeded = () => {
        const database = request.result;
        if (!database.objectStoreNames.contains(STORE_NAME)) {
          database.createObjectStore(STORE_NAME);
        }
      };
      request.onsuccess = () => resolve(request.result);
      request.onerror = () => reject(request.error);
      request.onblocked = () => reject(new Error("The annotation database is blocked"));
    });
    return databasePromise;
  }

  async function databaseRequest(mode, action) {
    const database = await openDatabase();
    return new Promise((resolve, reject) => {
      const transaction = database.transaction(STORE_NAME, mode);
      const store = transaction.objectStore(STORE_NAME);
      const request = action(store);
      let result;
      request.onsuccess = () => { result = request.result; };
      request.onerror = () => reject(request.error);
      transaction.oncomplete = () => resolve(result);
      transaction.onerror = () => reject(transaction.error);
      transaction.onabort = () => reject(transaction.error);
    });
  }

  function getSavedDocument() {
    return databaseRequest("readonly", store => store.get(pdfUrl));
  }

  function putSavedDocument(bytes) {
    return databaseRequest("readwrite", store => store.put({ bytes, updated: Date.now() }, pdfUrl));
  }

  function deleteSavedDocument() {
    return databaseRequest("readwrite", store => store.delete(pdfUrl));
  }

  async function saveLoop() {
    while (savedRevision < revision && !clearing) {
      const targetRevision = revision;
      try {
        if (!pdfDocument) throw new Error("The PDF is not ready");
        const bytes = pdfDocument.annotationStorage.size > 0
          ? await pdfDocument.saveDocument()
          : await pdfDocument.getData();
        await putSavedDocument(bytes);
        savedRevision = targetRevision;
        saveError = null;
        setStatus("Annotations saved in this browser.");
      } catch (error) {
        saveError = error;
        setStatus("Could not save annotations in this browser.");
        console.error("ZPD annotation save failed", error);
        throw error;
      }
    }
  }

  function startSave() {
    if (clearing) return Promise.resolve();
    if (!savePromise) {
      savePromise = saveLoop().finally(() => {
        savePromise = null;
      });
    }
    return savePromise;
  }

  function queueSave() {
    if (clearing) return;
    revision += 1;
    if (!saveQueued) {
      saveQueued = true;
      queueMicrotask(() => {
        saveQueued = false;
        startSave().catch(() => {});
      });
    }
  }

  function wrapCommandManager() {
    const manager = PDFViewerApplication.pdfViewer._layerProperties.annotationEditorUIManager;
    if (!manager) return;
    for (const name of ["addCommands", "undo", "redo"]) {
      const original = manager[name].bind(manager);
      manager[name] = function (...args) {
        const result = original(...args);
        queueSave();
        return result;
      };
    }
    const commentDialog = document.getElementById("commentManagerDialog");
    if (commentDialog) commentDialog.addEventListener("close", queueSave);
  }

  function wrapAnnotationStorage() {
    const storage = pdfDocument.annotationStorage;
    for (const name of ["setValue", "remove"]) {
      const original = storage[name].bind(storage);
      storage[name] = function (...args) {
        const result = original(...args);
        queueSave();
        return result;
      };
    }
  }

  async function clearAnnotations() {
    if (clearing) return;
    clearing = true;
    try {
      if (savePromise) await savePromise.catch(() => {});
      await deleteSavedDocument();
      revision = 0;
      savedRevision = 0;
      saveError = null;
      await PDFViewerApplication.open({ url: pdfUrl });
      setStatus("Local annotations cleared.");
    } finally {
      clearing = false;
    }
  }

  async function flushAnnotations() {
    if (savePromise) await savePromise;
    if (savedRevision < revision) await startSave();
  }

  function discardChanges() {
    savedRevision = revision;
    saveError = null;
  }

  parent.document.addEventListener("webviewerloaded", function (event) {
    const source = event.detail.source;
    const options = source.PDFViewerApplicationOptions;
    const application = source.PDFViewerApplication;
    const at = relative => new URL(relative, window.location.href).href;
    options.set("workerSrc", at("../build/pdf.worker.mjs"));
    options.set("cMapUrl", at("cmaps/"));
    options.set("cMapPacked", true);
    options.set("standardFontDataUrl", at("standard_fonts/"));
    options.set("wasmUrl", at("wasm/"));
    options.set("iccUrl", at("iccs/"));
    options.set("imageResourcesPath", at("images/"));
    options.set("defaultUrl", "");
    options.set("disablePreferences", true);
    options.set("enableScripting", false);
    options.set("disableWorkerRendering", true);
    options.set("rendererSrc", "");
    options.set("annotationMode", 2);
    options.set("annotationEditorMode", 9);
    options.set("enableHighlightFloatingButton", true);

    const originalOpen = application.open.bind(application);
    application.open = async function (args) {
      if (args && String(args.url) === pdfUrl && !clearing) {
        try {
          const saved = await getSavedDocument();
          if (saved && saved.bytes) {
            setStatus("Local annotations restored.");
            return originalOpen({ ...args, data: saved.bytes });
          }
        } catch (error) {
          saveError = error;
          setStatus("Could not restore local annotations.");
          console.error("ZPD annotation restore failed", error);
        }
      }
      return originalOpen(args);
    };

    application.initializedPromise.then(() => {
      application.eventBus.on("documentinit", () => {
        pdfDocument = application.pdfDocument;
        wrapCommandManager();
        wrapAnnotationStorage();
      });
    });

    application._hasChanges = function () {
      return saveError !== null || savedRevision < revision ||
        this.pdfThumbnailViewer?.hasStructuralChanges() ||
        this._mergedDocumentNeedsSaving === true;
    };
  }, { once: true });

  window.zpdClearAnnotations = clearAnnotations;
  window.zpdFlushAnnotations = flushAnnotations;
  window.zpdDiscardChanges = discardChanges;
  window.zpdAnnotationState = () => ({ revision, savedRevision, saveError });
  window.addEventListener("pagehide", () => {
    if (savedRevision < revision) startSave().catch(() => {});
  });
})();
