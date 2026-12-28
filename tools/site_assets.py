"""Shared CSS and browser scripts."""

CSS = r"""
:root{
  --bg:#080c0a;--bg-2:#0b110e;--surface:#0e1512;--ink:#c8d6ce;--ink-strong:#f0f7f3;
  --muted:#7f9087;--faint:#52635a;--line:#1a2721;--line-2:#26372f;
  --accent:#7ee787;--accent-2:#79c0ff;--ok:#7ee787;--bad:#ff7b72;--open:#79c0ff;--ref:#d2a8ff;--warn:#e3b341;
  --body:#b8c7bf;--code:#c7d7ce;--code-bg:#101815;--pre-bg:#050807;--nav-bg:rgba(8,12,10,.86);--glow:rgba(126,231,135,.07);--sel:rgba(126,231,135,.25);
  --mono:"JetBrains Mono","IBM Plex Mono","Fira Code",ui-monospace,SFMono-Regular,Menlo,Consolas,"DejaVu Sans Mono","Liberation Mono",monospace;
}
:root[data-theme="light"]{
  --bg:#f7f9f7;--bg-2:#eef3ef;--surface:#ffffff;--ink:#243029;--ink-strong:#0f1a14;
  --muted:#5d6e64;--faint:#8a9a90;--line:#d8e2db;--line-2:#c4d1c8;
  --accent:#16794a;--accent-2:#0b63a5;--ok:#16794a;--bad:#b42318;--open:#0b63a5;--ref:#6b3fa0;--warn:#8a5a00;
  --body:#34443a;--code:#1f3029;--code-bg:#edf3ef;--pre-bg:#eef3ef;--nav-bg:rgba(247,249,247,.88);--glow:rgba(22,121,74,.07);--sel:rgba(22,121,74,.22);
}
*{box-sizing:border-box}
html{scroll-behavior:smooth;color-scheme:dark}
html[data-theme="light"]{color-scheme:light}
body{margin:0;font:14.5px/1.72 var(--mono);background:var(--bg);background-image:radial-gradient(1000px 500px at 50% -180px,var(--glow),transparent 65%);color:var(--ink);-webkit-font-smoothing:antialiased}
::selection{background:var(--sel);color:var(--ink-strong)}
a{color:var(--accent);text-decoration:none}
a:hover{color:var(--ink-strong);text-decoration:underline;text-underline-offset:3px;text-decoration-color:var(--faint)}
.wrap{max-width:1060px;margin:0 auto;padding:0 28px}
nav{position:sticky;top:0;z-index:20;background:var(--nav-bg);backdrop-filter:blur(10px);border-bottom:1px solid var(--line)}
nav .wrap{display:flex;align-items:center;gap:18px;min-height:56px;padding-top:8px;padding-bottom:8px;flex-wrap:wrap}
.brand{display:flex;align-items:center;gap:7px;font-weight:650;color:var(--ink-strong);white-space:nowrap;letter-spacing:-.01em}
.brand .prompt{color:var(--accent)}
.brand-dim{color:var(--muted);font-weight:400}
.navlinks{margin-left:auto;display:flex;gap:15px;align-items:center;font-size:12px;flex-wrap:wrap;justify-content:flex-end}
.navlinks a{color:var(--muted);font-weight:500}
.navlinks a:hover{color:var(--accent);text-decoration:none}
.navlinks a.gh{color:var(--accent-2);border-left:1px solid var(--line-2);padding-left:12px}
.navlinks .theme-toggle{background:none;border:0;padding:0;font:inherit;font-size:12px;font-weight:500;color:var(--muted);cursor:pointer}
.navlinks .theme-toggle:hover{color:var(--accent)}
.navlinks .theme-toggle::before{content:"[";color:var(--faint);margin-right:1px}
.navlinks .theme-toggle::after{content:"]";color:var(--faint);margin-left:1px}
.hero{padding:82px 0 56px}
.eyebrow{display:inline-block;font-size:11px;font-weight:500;letter-spacing:.14em;text-transform:uppercase;color:var(--accent)}
.eyebrow::before{content:"// ";color:var(--faint)}
h1{font-size:clamp(30px,4.4vw,50px);line-height:1.1;letter-spacing:-.04em;margin:18px 0 18px;max-width:940px;color:var(--ink-strong);font-weight:600}
h1::before{content:"$ ";color:var(--accent);font-weight:400}
.hero p.sub{font-size:16px;line-height:1.65;color:var(--muted);max-width:820px;margin:0 0 20px}
.authors{font-size:13px;font-weight:600;color:var(--ink)}
.authors span{color:var(--muted);font-weight:400}
.hero-actions{display:flex;gap:18px;flex-wrap:wrap;margin-top:28px}
.btn{display:inline-flex;align-items:center;padding:0;border:0;border-radius:0;background:none;color:var(--accent);font-weight:600;font-size:12.5px;box-shadow:none}
.btn::before{content:"[";color:var(--faint);margin-right:1px}
.btn::after{content:"]";color:var(--faint);margin-left:1px}
.btn:hover{color:var(--ink-strong);text-decoration:none}
.btn.primary{color:var(--accent)}
.status-list{list-style:disc;padding-left:20px;margin:34px 0 0;max-width:900px;font-size:13.5px;color:var(--muted)}
.status-list li{margin:0 0 5px}
.status-list li::marker{color:var(--accent)}
.status-list strong{color:var(--ink-strong);font-weight:600}
section{padding:52px 0;border-top:1px solid var(--line)}
h2{font-size:clamp(21px,2.5vw,28px);letter-spacing:-.025em;line-height:1.2;margin:0 0 10px;color:var(--ink-strong);font-weight:600}
h2::before{content:"# ";color:var(--accent);font-weight:400}
h3{font-size:12px;font-weight:600;letter-spacing:.1em;text-transform:uppercase;color:var(--muted);margin:26px 0 10px}
h3::before{content:"› ";color:var(--accent)}
.sec-sub{color:var(--muted);max-width:800px;margin:0 0 24px;font-size:13.5px;line-height:1.65}
.prose{max-width:900px;font-size:14.5px;line-height:1.8;color:var(--ink)}
.prose p{margin:0 0 14px}
.math-display{overflow-x:auto;margin:8px 0}
.table-wrap{overflow-x:auto;overflow-y:hidden;margin:14px 0 24px;border-top:1px solid var(--line);border-bottom:1px solid var(--line)}
table{border-collapse:collapse;width:100%;background:transparent;font-size:13px}
th,td{text-align:left;padding:10px 12px;border-bottom:1px solid var(--line);vertical-align:top}
th{background:transparent;font-weight:600;color:var(--muted);font-size:11px;text-transform:uppercase;letter-spacing:.08em;border-bottom-color:var(--line-2)}
td{color:var(--body)}
td:first-child{color:var(--ink-strong)}
tr:last-child td{border-bottom:0}
.timeline{list-style:none;margin:0;padding:0;border-left:1px solid var(--line-2)}
.timeline li{position:relative;padding:0 0 22px 24px}
.timeline li:before{content:"";position:absolute;left:-4px;top:7px;width:7px;height:7px;border-radius:0;background:var(--accent)}
.tl-head{display:flex;gap:10px;flex-wrap:wrap;align-items:baseline}
.tl-date{font:500 11.5px var(--mono);color:var(--accent);letter-spacing:.02em}
.tl-title{font-weight:600;color:var(--ink-strong)}
.tl-text{color:var(--muted);font-size:13.5px;line-height:1.7}
.prose p,.prose li,.tl-text,.res-lead,.res-body,.conc-stmt,.conc-ours,.ref-cite,.ref-simple,td,th{overflow-wrap:anywhere}
.katex-display{overflow-x:auto;overflow-y:hidden;max-width:100%}
.katex{max-width:100%;overflow-x:auto;overflow-y:hidden;vertical-align:middle}
.res-lead .katex,.res-body .katex,.res-list .katex,.conc-list .katex,.conc-stmt .katex,.conc-ours .katex,.tl-text .katex,.ref-cite .katex,.ref-simple .katex,.bullet-list .katex,.prose p .katex{display:inline-block}
.res-list,.conc-list,.bullet-list,.tl-text{min-width:0;max-width:100%}
.res-jump{list-style:disc;padding-left:20px;margin:0 0 18px;font-size:12.5px;font-weight:500}
.res-jump li{margin:0 0 4px}
.res-jump li::marker{color:var(--accent)}
.res-jump a{color:var(--accent-2)}
.res-jump b{color:var(--ink-strong);font-weight:600}
.res-heading{display:flex;align-items:center;gap:8px;margin:24px 0 9px;font-size:12px;text-transform:uppercase;letter-spacing:.1em;color:var(--muted);font-weight:600}
.res-heading::before{content:""}
.res-dot{width:7px;height:7px;border-radius:0;flex:none}
.res-heading.proved .res-dot{background:var(--ok)}
.res-heading.refuted .res-dot{background:var(--bad)}
.res-heading.open .res-dot{background:var(--open)}
.res-list.open li::marker{color:var(--open)}
.res-heading.open .res-dot{background:var(--open)}
.res-count{margin-left:auto;font:500 11px var(--mono);color:var(--faint);letter-spacing:0}
.res-list{list-style:disc;padding-left:20px;margin:0}
.res-list li{margin:0 0 9px;font-size:13.8px;color:var(--body);line-height:1.7}
.res-list.proved li::marker{color:var(--ok)}
.res-list.refuted li::marker{color:var(--bad)}
.res-list.open li::marker{color:var(--open)}
.res-lead{font-weight:600;color:var(--ink-strong)}
.res-body{color:var(--body)}
.result-lead-link{color:inherit}
.result-lead-link:hover{color:var(--accent)}
.proof-chain-link{font-size:11px;white-space:nowrap}
.proof-chain-link::before{content:"[";color:var(--faint)}
.proof-chain-link::after{content:"]";color:var(--faint)}
.proof-result{margin:22px 0 26px;padding-bottom:20px;border-bottom:1px solid var(--line)}
.proof-question,.proof-task,.proof-empty,.proof-gap{color:var(--muted);overflow-wrap:anywhere}
.proof-gap{color:var(--warn)}
.proof-steps{list-style:decimal;padding-left:24px;margin:20px 0 28px}
.proof-steps>li{margin:0 0 22px;padding-left:4px;overflow-wrap:anywhere}
.proof-steps>li::marker{color:var(--accent)}
.proof-step-head{display:flex;align-items:baseline;gap:7px;flex-wrap:wrap}
.proof-kind{font-size:10.5px;text-transform:uppercase;letter-spacing:.06em;color:var(--accent)}
.proof-lean{margin:6px 0;overflow-wrap:anywhere}
.conc-list{list-style:disc;padding-left:20px;margin:0}
.conc-list li{margin:0 0 12px;font-size:13.8px;color:var(--body);line-height:1.7}
.conc-list li::marker{color:var(--faint)}
.badge{font-size:11px;font-weight:600;padding:0;border-radius:0;background:none;color:var(--open)}
.badge::before{content:"[";color:var(--faint);margin-right:1px}
.badge::after{content:"]";color:var(--faint);margin-left:1px}
.badge.proved{background:none;color:var(--ok)}
.badge.refuted{background:none;color:var(--bad)}
.conc-who{color:var(--muted);font-size:12.5px}
.conc-stmt{font-weight:600;color:var(--ink-strong)}
.conc-ours{color:var(--muted);font-size:12.5px}
.conc-label{font:500 10.5px var(--mono);text-transform:uppercase;letter-spacing:.08em;color:var(--accent);margin-right:5px}
.progress-list{list-style:disc;padding-left:20px;margin:0 0 18px}
.progress-list li{margin:0 0 8px;font-size:13.8px;color:var(--body);line-height:1.7}
.progress-list li::marker{color:var(--accent)}
.progress-list strong{color:var(--ink-strong);font-weight:600}
.progress-target{color:var(--muted);font-size:12.5px}
.bullet-list{list-style:disc;padding-left:20px;margin:0 0 20px}
.bullet-list li{margin-bottom:8px;font-size:13.8px;color:var(--body);line-height:1.7}
.bullet-list li::marker{color:var(--accent)}
.bullet-list strong{color:var(--ink-strong);font-weight:600}
.paper-list{list-style:disc;padding-left:20px;margin:0 0 18px}.paper-list li{margin:0 0 10px;font-size:13.8px;color:var(--body);line-height:1.65}.paper-list li::marker{color:var(--accent)}.paper-list strong{color:var(--ink-strong);font-weight:600}
.paper-status{font-size:11.5px;font-weight:500;color:var(--muted);margin-left:4px}.paper-status::before{content:"[";color:var(--faint);margin-right:1px}.paper-status::after{content:"]";color:var(--faint);margin-left:1px}.paper-status.complete{color:var(--ok)}.paper-status.partial{color:var(--open)}
#pdf-dialog{display:flex;flex-direction:column;width:min(1100px,96vw);height:90vh;max-width:96vw;max-height:94vh;padding:0;border:1px solid var(--line-2);background:var(--bg);color:var(--ink)}
#pdf-dialog:not([open]){display:none}
#pdf-dialog::backdrop{background:rgba(0,0,0,.72)}
.pdf-head{display:flex;align-items:center;justify-content:space-between;gap:12px;padding:8px 12px;border-bottom:1px solid var(--line);font-size:12px}
.pdf-head strong{color:var(--ink-strong);overflow-wrap:anywhere}
.pdf-actions{display:flex;align-items:center;justify-content:flex-end;gap:12px;flex-wrap:wrap}
#pdf-close,#pdf-clear{border:0;background:none;color:var(--accent);font:inherit;cursor:pointer;padding:0}
#pdf-clear:disabled{color:var(--faint);cursor:wait}
#pdf-storage-status{color:var(--muted);font-size:11px}
#pdf-frame{display:block;flex:1;min-height:0;width:100%;height:auto;border:0;background:#fff}
code{overflow-wrap:anywhere;color:var(--code);background:var(--code-bg);padding:1px 4px;border-radius:2px}
.refs{list-style:none;margin:0;padding:0}
.ref-item{border-bottom:1px solid var(--line);padding:12px 0}
.ref-num{font:500 11.5px var(--mono);color:var(--faint);margin-right:4px}
.ref-cite{font-size:13.8px;color:var(--ink)}
.ref-simple{display:block;color:var(--muted);font-size:12.5px;margin-top:3px;line-height:1.65}
pre.bib{position:relative;background:#050807;color:var(--body);border:1px solid var(--line-2);border-radius:0;padding:18px;overflow-x:auto;font:12px/1.65 var(--mono)}
pre.bib code{white-space:pre;background:none;padding:0;color:inherit}
.copy{position:absolute;right:10px;top:10px;background:transparent;color:var(--muted);border:1px solid var(--line-2);border-radius:0;padding:3px 8px;font:11px var(--mono);cursor:pointer}
.copy:hover{color:var(--accent);border-color:var(--accent)}
footer{border-top:1px solid var(--line);padding:24px 0;color:var(--muted);font-size:12px}
footer .wrap{display:flex;justify-content:space-between;gap:12px;flex-wrap:wrap}
.omm b{color:var(--ink)}
@media(max-width:900px){.hero{padding:56px 0 44px}}
@media(max-width:640px){.wrap{padding:0 18px}.navlinks{gap:10px;font-size:11.5px}.hero{padding:44px 0 36px}section{padding:40px 0}h1{font-size:30px}#pdf-dialog{width:100vw;height:100dvh;max-width:100vw;max-height:100dvh}.pdf-head{align-items:flex-start;flex-direction:column}.pdf-actions{width:100%;justify-content:space-between}}
"""


THEME_JS = r"""
(function(){
  var root=document.documentElement;
  function apply(theme){
    root.dataset.theme=theme;
    var b=document.getElementById('theme-toggle');
    if(b){b.textContent=theme==='light'?'dark':'light';b.setAttribute('aria-label','Switch to '+(theme==='light'?'dark':'light')+' theme');}
    var meta=document.querySelector('meta[name="theme-color"]');
    if(meta) meta.setAttribute('content',theme==='light'?'#f7f9f7':'#080c0a');
  }
  var saved=null;
  try{saved=localStorage.getItem('zpd-theme');}catch(e){}
  apply(saved==='light'?'light':'dark');
  var btn=document.getElementById('theme-toggle');
  if(btn) btn.addEventListener('click',function(){
    var next=root.dataset.theme==='light'?'dark':'light';
    apply(next);
    try{localStorage.setItem('zpd-theme',next);}catch(e){}
  });
})();
"""

PDF_JS = r"""
(function(){
  var dialog=document.getElementById('pdf-dialog');
  var frame=document.getElementById('pdf-frame');
  var direct=document.getElementById('pdf-direct');
  var title=document.getElementById('pdf-title');
  var close=document.getElementById('pdf-close');
  var clear=document.getElementById('pdf-clear');
  var status=document.getElementById('pdf-storage-status');
  var opener=null, closing=false, saveCloseFailed=false;
  if(!dialog||!frame||!direct||!title||!close||!clear||!status) return;
  function setStatus(text){status.textContent=text;}
  function viewerWindow(){try{return frame.contentWindow;}catch(e){return null;}}
  async function closePdf(force){
    if(closing) return;
    closing=true;
    try{
      var win=viewerWindow();
      if(win&&typeof win.zpdFlushAnnotations==='function') await win.zpdFlushAnnotations();
    }catch(error){
      console.error('Could not save PDF annotations',error);
      if(!force){
        saveCloseFailed=true;
        setStatus('Save failed. Select Close again to close without saving.');
        closing=false;
        return;
      }
    }
    if(force){
      var win=viewerWindow();
      if(win&&typeof win.zpdDiscardChanges==='function') win.zpdDiscardChanges();
    }
    saveCloseFailed=false;
    dialog.close();
    closing=false;
  }
  function escapePdf(event){
    if(event.key!=='Escape') return;
    var internalOverlay=false;
    try{
      var app=viewerWindow().PDFViewerApplication;
      internalOverlay=!!(app&&(app.overlayManager.active||app.secondaryToolbar?.isOpen||
        app.findBar?.opened||app.signaturePropertiesManager?.isOpen||app.editorUndoBar?.isOpen||
        app.pdfViewer._layerProperties.annotationEditorUIManager?.hasSelection));
    }catch(e){}
    setTimeout(function(){
      if(internalOverlay) return;
      closePdf(saveCloseFailed);
    },0);
  }
  document.addEventListener('keydown',escapePdf,true);
  frame.addEventListener('load',function(){
    try{frame.contentDocument.addEventListener('keydown',escapePdf,true);}catch(e){}
  });
  ['dragover','drop'].forEach(function(type){
    document.addEventListener(type,function(event){
      if(!Array.from(event.dataTransfer?.types||[]).includes('Files')) return;
      event.preventDefault();
      if(type==='drop') setStatus('Open file is disabled in this embedded viewer.');
    },true);
  });
  document.querySelectorAll('.pdf-link').forEach(function(link){
    link.addEventListener('click',function(event){
      if(typeof dialog.showModal!=='function') return;
      event.preventDefault();
      opener=link;
      saveCloseFailed=false;
      title.textContent=link.dataset.title+' — PDF';
      frame.title=link.dataset.title+' PDF viewer';
      direct.href=link.href;
      var viewer=new URL('pdfjs/web/viewer.html',document.baseURI);
      viewer.searchParams.set('file',new URL(link.dataset.pdf,document.baseURI).href);
      frame.src=viewer.href;
      setStatus('Highlights are saved in this browser.');
      dialog.showModal();
      close.focus();
    });
  });
  close.addEventListener('click',function(){closePdf(saveCloseFailed);});
  clear.addEventListener('click',async function(){
    clear.disabled=true;
    try{
      var win=viewerWindow();
      if(!win||typeof win.zpdClearAnnotations!=='function'){
        setStatus('The PDF viewer is still loading. Try again.');
      }else{
        await win.zpdClearAnnotations();
      }
    }catch(error){
      console.error('Could not clear PDF annotations',error);
      setStatus('Could not clear local annotations.');
    }finally{
      clear.disabled=false;
    }
  });
  dialog.addEventListener('cancel',function(event){event.preventDefault();closePdf(saveCloseFailed);});
  dialog.addEventListener('click',function(event){if(event.target===dialog) closePdf(saveCloseFailed);});
  dialog.addEventListener('close',function(){
    frame.removeAttribute('src');
    setStatus('');
    if(opener) opener.focus();
  });
})();
"""
