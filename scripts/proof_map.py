#!/usr/bin/env python3
"""Generate or check the self-contained proof map for offline review."""

import argparse
from graphlib import TopologicalSorter
import json
import re
from urllib.parse import unquote

from check_blueprint import NODE, ROOT, SRC, distinct, fields, require
from source_links import BASE, DECL, declaration_map, source_url

TARGET = ROOT / "docs" / "ProofMap.html"
HEADING = re.compile(r"\\(chapter|section)\{([^{}]+)\}")
SHORTCUTS = {
    "intro:theorem": "Theorem 1",
    "thr:estimate": "Remark 2",
    "sol:challenge": "Standalone theorem",
    "sol:manuscript": "Combined result",
}


def title(text):
    """The blueprint uses plain headings with a few typographical TeX escapes."""
    text = " ".join(text.split()).replace("--", "–").replace(r'\"o', "ö")
    require("\\" not in text and "$" not in text, f"Unsupported TeX in heading {text}")
    return text


def source(path, line):
    return source_url(path, line).removeprefix(BASE + "/")


def collect():
    """Follow the shared theorem counter across all inputs, including split chapters."""
    locations = declaration_map(ROOT)
    chapters, nodes = [], []
    section, number = "", 0
    files = [SRC / (s + ".tex") for s in fields((SRC / "content.tex").read_text("utf-8"), "input")]
    require(distinct(files, "input") == set((SRC / "chapters").glob("*.tex")), "Missing chapter")
    for path in files:
        tex = re.sub(r"(?<!\\)%[^\n]*", "", path.read_text("utf-8"))
        starts = list(NODE.finditer(tex))
        cursor = 0
        for i, match in enumerate(starts):
            for heading in HEADING.finditer(tex, cursor, match.start()):
                if heading[1] == "chapter":
                    chapters.append(title(heading[2]))
                    section, number = "", 0
                else:
                    section = title(heading[2])
            cursor = match.end()
            number += 1
            end = starts[i + 1].start() if i + 1 < len(starts) else len(tex)
            body, sep, rest = tex[cursor:end].partition(r"\end{" + match[1] + "}")
            name = re.match(r"\s*\[([^\]]+)\]", body)
            require(chapters and sep and name, f"Invalid heading in {path} at node {i + 1}")
            label, = fields(body, "label")
            citations = fields(body, "lean")
            require(citations, f"No Lean citations in {label}")
            for decl in citations:
                require(decl in locations, f"Unknown declaration {decl} in {label}")
            nodes.append(dict(
                id=label, title=title(name[1]), kind=match[1].capitalize(),
                chapter=len(chapters), section=section, number=f"{len(chapters)}.{number}",
                tex=source(path.relative_to(ROOT).as_posix(), tex.count("\n", 0, match.start()) + 1),
                statement=fields(body, "uses"), proof=fields(rest, "uses"),
                lean=[[decl, source(*locations[decl])] for decl in citations],
            ))
    labels = distinct((n["id"] for n in nodes), "label")
    names = distinct((name for n in nodes for name, _ in n["lean"]), "citation")
    graph = {n["id"]: set(n["statement"] + n["proof"]) for n in nodes}
    missing = set(SHORTCUTS).union(*graph.values()) - labels
    require(not missing, f"Unknown proof nodes {sorted(missing)}")
    list(TopologicalSorter(graph).static_order())
    return chapters, nodes, sum(map(len, graph.values())), len(names)


def encode(value):
    # Source files and headings can contain HTML, including a literal </script>.
    return json.dumps(value, ensure_ascii=False, separators=(",", ":")).replace("<", r"\u003c")


def lean_sources(nodes):
    """Store each cited file once, preserving the full proofs and the original line endings."""
    files = {}
    for node in nodes:
        for name, path in node["lean"]:
            file, line = path.rsplit("#L", 1)
            if file not in files:
                files[file] = (ROOT / unquote(file)).read_bytes().decode("utf-8")
            match = DECL.match(files[file].split("\n")[int(line) - 1])
            require(match and name.endswith(match[1].removeprefix("_root_.")),
                    f"Wrong source line for {name} in {path}")
    return files


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="regenerate docs/ProofMap.html")
    args = parser.parse_args()
    chapters, nodes, edges, declarations = collect()
    summary = f"{len(nodes)} results · {edges} dependencies · {declarations:,} Lean declarations"
    data = f"const chapters = {encode(chapters)}, base = {encode(BASE + '/')};\n"
    data += f"const shortcuts = {encode(SHORTCUTS)};\n"
    data += "const nodes = [\n" + ",\n".join(map(encode, nodes)) + "\n];"
    files = lean_sources(nodes)
    data += "\nconst files = {\n" + ",\n".join(
        encode(path) + ":" + encode(files[path]) for path in sorted(files)
    ) + "\n};"
    html = PAGE.replace("@@SUMMARY@@", summary).replace("@@DATA@@", data).encode("utf-8")
    if args.write:
        TARGET.parent.mkdir(exist_ok=True)
        TARGET.write_bytes(html)
    elif not TARGET.is_file() or TARGET.read_bytes() != html:
        raise SystemExit("docs/ProofMap.html out of date. Run scripts/proof_map.py --write")
    print(f"{'Wrote' if args.write else 'Checked'} {TARGET.name} with {summary} · {len(files)} files.")


PAGE = r"""<!doctype html>
<!-- Generated by scripts/proof_map.py from the blueprint and Lean sources. -->
<html lang="en">
<meta charset="utf-8">
<meta name="viewport" content="width=device-width,initial-scale=1">
<meta name="referrer" content="no-referrer">
<link rel="icon" href="data:,">
<title>Landau–Coulomb proof map</title>
<style>
:root{--ink:#152e46;--pine:#00685f;--grey:#41596a;--line:#cbdedc;--wash:#f5f9f8;--mint:#d9efea}
*{box-sizing:border-box}
body{margin:0;height:100vh;height:100dvh;display:flex;flex-direction:column;color:var(--ink);
  font:1rem/1.45 system-ui,sans-serif}
button,input,select{color:inherit;background:white;border:1px solid #a0c3bf;border-radius:.4rem;
  padding:.6rem;min-width:0;font:inherit}
button,select{cursor:pointer}
a,button{color:var(--pine);text-decoration:none}
a:hover,button:hover:not(:disabled){background:var(--mint)}
:focus-visible{outline:3px solid #c97418;outline-offset:-3px}
small,code{font-size:.82rem;display:block;overflow-wrap:anywhere}
code{font-family:ui-monospace,"SFMono-Regular",Consolas,monospace}
p,small{color:var(--grey)}
p{font-size:.88rem}
header,.status,.filters,.bar,.meta,nav:not(#index){display:flex;align-items:center;gap:.75rem}
header{padding:1rem 2vw;border-bottom:1px solid var(--line);border-top:4px solid var(--pine)}
header svg{color:var(--pine);flex-shrink:0}
header strong{font:700 1.25rem/1.4 Georgia,serif}
#shortcuts{margin-left:auto;gap:.3rem}
#shortcuts a,.bar a,.bar nav span{font-size:.88rem;padding:.55rem .65rem;border-radius:.35rem;font-weight:600}
#shortcuts [aria-current]{background:var(--pine);color:white}
#workspace{min-height:0;flex:1;display:grid;grid-template-columns:clamp(19rem,26vw,24rem) minmax(0,1fr)}
aside{display:flex;flex-direction:column;overflow:auto;background:var(--wash);border-right:1px solid var(--line)}
.controls{padding:1.25rem 1rem .45rem;border-bottom:1px solid var(--line)}
.search{position:relative}
input{width:100%;padding:.72rem}
kbd{position:absolute;right:.7rem;top:.68rem;padding:0 .42rem;color:var(--grey);border:1px solid var(--line);
  border-radius:.3rem;font-size:.9rem;pointer-events:none}
input:focus+kbd,input:not(:placeholder-shown)+kbd{display:none}
.filters{gap:.5rem;margin:.6rem 0 .35rem}
select{font-size:.88rem;flex:1;text-overflow:ellipsis}
.status{font-size:.85rem;color:var(--grey)}
.status button{border:none;background:transparent;padding:.5rem}
#reset{margin-left:auto}
#reset:disabled{visibility:hidden}
#index{overflow:auto;padding:.5rem .7rem 1rem;min-height:7rem}
#index h2{font-size:.78rem;font-weight:650;color:var(--grey);margin:1rem .5rem .6rem}
#index p{padding:.5rem}
#index a,.tree a{display:flex;align-items:baseline;gap:.6rem;color:var(--ink);padding:.62rem .5rem;
  font-size:.92rem;border-radius:.35rem;overflow-wrap:anywhere}
#index [aria-current]{background:var(--mint);box-shadow:inset 3px 0 var(--pine);font-weight:650}
.number{font-size:.82rem;font-variant-numeric:tabular-nums;min-width:2.1rem;color:var(--pine)}
#index code{margin-top:.25rem;font-size:.76rem;color:var(--pine)}
main{overflow:auto}
.page{max-width:82rem;margin:auto;padding:1.25rem clamp(1.5rem,3.1vw,3.5rem) 3rem}
.bar{color:var(--grey);font-size:.9rem;justify-content:space-between;position:sticky;top:0;
  z-index:1;background:white;padding-bottom:.8rem;border-bottom:1px solid var(--line)}
#section{white-space:pre-wrap}
.bar nav{white-space:nowrap;gap:0}
.bar nav span{color:#697887}
.meta{margin-top:2rem;flex-wrap:wrap;font-size:.9rem;color:var(--grey)}
.meta strong{color:var(--pine);text-transform:uppercase;letter-spacing:.08em;font-size:.8rem}
.meta a{margin-left:auto}
.source:after{content:"→";display:inline-block;transform:rotate(-45deg);margin-left:.25rem;color:var(--pine)}
h1{margin:.55rem 0 2rem;outline:none!important;font:normal clamp(2rem,3.8vw,3.35rem)/1.13 Georgia,serif;
  letter-spacing:-.028em;text-wrap:balance}
.columns{display:grid;grid-template-columns:1fr 1fr;gap:clamp(1.5rem,2.8vw,3.5rem)}
section{border-top:2px solid var(--pine);margin-bottom:1.7rem;scroll-margin-top:5rem}
section h2{display:flex;align-items:center;gap:.65rem;font-size:1rem;margin:.8rem 0}
section h2 span{color:var(--pine);font-size:.82rem;padding:.08rem .5rem;background:var(--mint);border-radius:1rem}
.tree a{position:relative;margin-left:1.1rem}
.tree a:before,.tree a:after{content:"";position:absolute;left:-.75rem;border-left:1px solid #94b9b4}
.tree a:before{height:1.32rem;top:0;width:.78rem;border-bottom:1px solid #94b9b4}
.tree a:not(:last-child):after{top:1.32rem;bottom:0}
.tree small{margin-left:auto;font-size:.74rem;overflow-wrap:normal}
.citation{display:flex;align-items:center;gap:.5rem;border-top:1px solid var(--line)}
.citation button{font-size:.8rem;padding:.45rem .6rem;flex:none}
.declarations a{display:block;min-width:0;flex:1;padding:.77rem .5rem}
.declarations code{font-size:.91rem;font-weight:600}
.declarations small{display:inline}
.declarations p{font-size:.79rem;border-top:1px solid var(--line);margin:0;padding:.95rem .5rem}
.match{background:#fff2c9}
dialog{border:0;border-radius:.6rem;padding:0;width:min(72rem,95vw);height:90vh;height:90dvh;
  max-width:none;max-height:none;color:var(--ink);box-shadow:0 1rem 4rem #152e4644}
dialog[open]{display:flex;flex-direction:column}
dialog::backdrop{background:#10293f9e}
.reader-head,.reader-foot{display:flex;align-items:center;gap:.75rem;justify-content:space-between;
  font-size:.9rem;padding:.8rem 1.2rem;border-bottom:1px solid var(--line)}
.reader-head>div{min-width:0;overflow-wrap:anywhere}
#decl-name{margin:0;font-size:1rem}
.reader-head button{flex:none}
.reader-foot{border-top:1px solid var(--line);border-bottom:none}
.reader-foot label{display:flex;align-items:center;gap:.45rem;cursor:pointer}
.reader-foot input{margin:0;width:1rem;height:1rem;accent-color:var(--pine)}
#listing{position:relative;flex:1;margin:0;overflow:auto;overscroll-behavior:contain;padding:.6rem 0 1.5rem;
  background:var(--wash);white-space:pre-wrap;tab-size:2}
#listing code{font-size:.91rem;line-height:1.6}
#listing.nowrap{white-space:pre}
#listing.nowrap code{width:max-content;min-width:100%}
#listing span{display:block;position:relative;padding:0 .75rem 0 6ch;min-height:1.6em}
#listing span:before{content:attr(data-line);position:absolute;left:0;width:4ch;text-align:right;
  color:var(--grey);user-select:none}
#listing [aria-current]{background:var(--mint);box-shadow:inset .24rem 0 var(--pine)}
#listing [aria-current]:before{color:var(--pine);font-weight:bold}
.mobile,nav#jump{display:none}
@media(max-width:73rem){
  header{gap:.6rem;flex-wrap:wrap}
  header svg{width:40px}
  #shortcuts a{font-size:.82rem;padding:.5rem}
  .columns{grid-template-columns:100%;gap:0}
  .declarations{grid-row:1}
  nav#jump{display:flex;flex-wrap:wrap;gap:.4rem;margin:-.55rem 0 1.25rem}
  #jump button{font-size:.81rem;padding:.43rem .6rem}
}
@media(max-width:55rem){
  header{padding:.7rem 1rem}
  #shortcuts{width:100%;justify-content:space-between;flex-wrap:wrap}
  #workspace{display:flex}
  main,aside{width:100%}
  aside,.searching main,#section,kbd{display:none}
  .searching aside{display:flex}
  .mobile{display:inline-block}
  .page{padding:.6rem 1rem}
  .meta{margin-top:1.1rem}
  h1{margin-bottom:1.3rem}
  .bar{padding-bottom:.6rem}
}
@media(max-width:34rem){
  header svg{display:none}
  header strong{font-size:1.13rem}
  header small{font-size:.71rem}
  #shortcuts a{font-size:.78rem;flex:1 1 45%;text-align:center;padding:.35rem}
  .bar a,.bar nav span{padding:.5rem .3rem;font-size:.8rem}
  .meta{font-size:.79rem;gap:.45rem}
  .meta code{font-size:.74rem}
  .tree a{gap:.35rem}
  #jump button{font-size:.76rem;padding:.4rem}
  .citation{position:relative;display:block}
  .citation a{padding:.6rem 0}
  .citation a:after{display:none}
  .citation small{display:block;min-height:2.2rem;padding:.45rem 5.7rem 0 0}
  .citation small:after{content:"→";display:inline-block;transform:rotate(-45deg);margin-left:.25rem;color:var(--pine)}
  .citation button{position:absolute;right:0;bottom:.6rem;padding:.45rem;font-size:.77rem}
  dialog{width:100vw;height:100vh;height:100dvh;border-radius:0}
  .reader-head,.reader-foot{padding:.65rem;gap:.5rem;font-size:.82rem}
  #decl-name{font-size:.88rem}
  #listing code{font-size:.8rem}
  #listing span{padding-left:5ch;padding-right:.45rem}
  #listing span:before{width:3.6ch}
}
@media print{
  body,#workspace,main{display:block;height:auto;overflow:visible}
  #shortcuts,aside,.bar nav,.mobile{display:none}
  a{break-inside:avoid}
}
</style>
<body>
<header>
  <svg viewBox="0 0 52 42" width="52" height="42" aria-hidden="true" fill="none" stroke="currentColor" stroke-width="1.6">
    <path d="M2 2L50 40M2 12L50 30M2 21H50M2 30L50 12M2 40L50 2"/>
    <circle cx="26" cy="21" r="4" fill="currentColor"/>
  </svg>
  <div><strong>Landau–Coulomb proof map</strong><small>@@SUMMARY@@</small></div>
  <nav id="shortcuts" aria-label="Key results"></nav>
</header>
<div id="workspace">
  <aside aria-label="Blueprint index">
    <div class="controls">
      <div class="search">
        <input type="search" id="query" aria-label="Search results, chapters and Lean declarations" aria-keyshortcuts="/" placeholder="Find a result or Lean name" autocomplete="off" spellcheck="false">
        <kbd aria-hidden="true">/</kbd>
      </div>
      <div class="filters">
        <select id="chapter" aria-label="Filter by chapter"><option value="">All chapters</option></select>
        <select id="kind" aria-label="Filter by kind"><option value="">All kinds</option></select>
      </div>
      <div class="status"><span id="count" role="status"></span><button id="reset">Clear filters</button>
        <button class="mobile" id="close">Close</button></div>
    </div>
    <nav id="index" aria-label="Matching results"></nav>
  </aside>
  <main>
    <div class="page">
      <div class="bar">
        <button class="mobile" id="browse">Find a result</button>
        <span id="section"></span>
        <nav id="step" aria-label="Blueprint order"></nav>
      </div>
      <article id="detail"></article>
    </div>
  </main>
</div>
<dialog id="reader" aria-labelledby="decl-name">
  <div class="reader-head">
    <div><code id="decl-name"></code><div id="file-link"></div></div>
    <button id="dismiss">Close</button>
  </div>
  <pre id="listing" role="region" tabindex="0" autofocus><code></code></pre>
  <div class="reader-foot">
    <button id="go-line"></button>
    <label><input id="wrap" type="checkbox" checked>Wrap lines</label>
  </div>
</dialog>
<noscript>This offline map needs JavaScript to follow the proof links.</noscript>
<script>
"use strict";
@@DATA@@
const $ = selector => document.querySelector(selector);
const index = $("#index"), query = $("#query"), chapter = $("#chapter"), kind = $("#kind");
const byId = new Map(nodes.map(n => [n.id, n]));
const fold = s => s.normalize("NFD").replace(/[\u0300-\u036f]/g, "").toLowerCase().replace(/–/g, "-");
let current, terms = [];
for (const n of nodes) {
  n.uses = [...new Set([...n.statement, ...n.proof])];
  n.users = [];
  n.search = fold([n.kind, n.number, n.title, n.id, "Chapter " + n.chapter, chapters[n.chapter - 1],
                   n.section, ...n.lean.flat()].join(" "));
}
for (const n of nodes) for (const id of n.uses) byId.get(id).users.push(n.id);

function element(tag, text, style) {
  const el = document.createElement(tag);
  if (text) el.textContent = text;
  if (style) el.className = style;
  return el;
}
function link(n, text) {
  const a = element("a", text);
  a.href = "#" + n.id;
  a.title = n.kind + " " + n.number + " · " + n.title;
  return a;
}
function source(path, text) {
  const a = element("a", text, "source");
  a.href = base + path;
  a.title = path.replace("#L", ":") + " on GitHub (opens in a new tab)";
  a.target = "_blank";
  a.rel = "noopener noreferrer";
  return a;
}
function row(n) {
  const a = link(n);
  a.append(element("span", n.number, "number"), element("span", n.title));
  return a;
}
function matchDeclaration(name) {
  return terms.length && terms.every(t => fold(name).includes(t));
}
function markCurrent(scroll) {
  for (const a of document.querySelectorAll("#index a, #shortcuts a")) {
    if (a.hash === "#" + current.id) {
      a.setAttribute("aria-current", "page");
      if (scroll && index.contains(a)) a.scrollIntoView({block: "nearest"});
    } else a.removeAttribute("aria-current");
  }
  document.querySelectorAll(".declarations a").forEach((a, i) =>
    a.classList.toggle("match", !!matchDeclaration(current.lean[i].join(" "))));
}
function filter() {
  const search = fold(query.value.trim());
  const chapterTerm = search.match(/\bchapter\s+(\d+)\b/);
  terms = search.replace(/\bchapter\s+\d+\b/, "").split(/\s+/).filter(Boolean);
  const matches = nodes.filter(n => (!chapterTerm || n.chapter === Number(chapterTerm[1])) &&
    (!chapter.value || n.chapter === Number(chapter.value)) &&
    (!kind.value || n.kind === kind.value) && terms.every(t => n.search.includes(t)));
  $("#count").textContent = matches.length + (matches.length === 1 ? " result" : " results");
  $("#reset").disabled = !chapter.value && !kind.value && !query.value;
  index.replaceChildren();
  let group;
  for (const n of matches) {
    if (n.chapter !== group) {
      group = n.chapter;
      index.append(element("h2", group + " · " + chapters[group - 1]));
    }
    const a = row(n);
    const citation = terms.length && (n.lean.find(d => fold(d[0]) === search) ||
      n.lean.find(d => matchDeclaration(d.join(" "))));
    if (citation) a.lastChild.append(element("code", citation[0]));
    index.append(a);
  }
  if (!matches.length) index.append(element("p", "No matches. Try a shorter name or clear the filters."));
  index.scrollTop = 0;
  markCurrent($("#reset").disabled);
}

function panel(title, count, style) {
  const section = element("section", "", style);
  const heading = element("h2", title);
  heading.tabIndex = -1;
  heading.append(element("span", String(count)));
  section.append(heading);
  return section;
}
function neighbours(n, dependencies) {
  const ids = dependencies ? n.uses : n.users;
  const section = panel(dependencies ? "Direct dependencies" : "Used by", ids.length, "tree");
  for (const id of ids) {
    const other = byId.get(id);
    const a = row(other);
    if (dependencies) {
      const where = !n.statement.includes(id) ? "Proof" : n.proof.includes(id) ? "Both" : "Statement";
      a.append(element("small", where));
    }
    section.append(a);
  }
  if (!ids.length) section.append(element("p", dependencies ?
    "No dependencies listed in the blueprint." : "No other blueprint result cites this directly."));
  return section;
}
const reader = $("#reader"), listing = $("#listing"), code = $("#listing code");
function goLine() {
  const target = code.querySelector("[aria-current]");
  listing.scrollLeft = 0;
  listing.scrollTop = target.offsetTop - listing.clientHeight / 6;
  listing.focus({preventScroll: true});
}
function leanName(el, name) {
  el.replaceChildren();
  for (const part of name.split(/([._])/)) {
    el.append(part);
    if (part === "." || part === "_") el.append(element("wbr"));
  }
  return el;
}
function readLean(name, path) {
  const [file, number] = path.split("#L");
  leanName($("#decl-name"), name);
  $("#file-link").replaceChildren(source(path, path.replace("#L", ":")));
  $("#go-line").textContent = "Jump to line " + number;
  listing.setAttribute("aria-label", "Lean source, declaration at line " + number);
  // Keep the line breaks in the text so the full listing is the original file.
  const lines = files[file].match(/[^\n]*\n|[^\n]+$/g);
  code.replaceChildren(...lines.map((text, i) => {
    const line = element("span", text);
    line.dataset.line = i + 1;
    if (i + 1 === Number(number)) line.setAttribute("aria-current", "location");
    return line;
  }));
  reader.showModal();
  goLine();
}
$("#dismiss").onclick = () => reader.close();
reader.onclose = () => { if (!reader.open) code.replaceChildren(); };
$("#go-line").onclick = goLine;
$("#wrap").onchange = () => {
  listing.classList.toggle("nowrap", !$("#wrap").checked);
  goLine();
};
function citations(n) {
  const section = panel("Lean declarations", n.lean.length, "declarations");
  for (const [name, path] of n.lean) {
    const item = element("div", "", "citation");
    const a = source(path);
    a.append(leanName(element("code"), name), element("small", path.replace("#L", ":")));
    const read = element("button", "Read offline");
    read.setAttribute("aria-label", "Read offline · " + name);
    read.setAttribute("aria-haspopup", "dialog");
    read.setAttribute("aria-controls", "reader");
    read.onclick = () => readLean(name, path);
    item.append(a, read);
    section.append(item);
  }
  section.append(element("p", "Read a full Lean file offline or follow a source link to the GitHub repository."));
  return section;
}
function show() {
  if (reader.open) reader.close();
  document.body.classList.remove("searching");
  const n = current = byId.get(location.hash.slice(1)) || byId.get("intro:theorem");
  document.title = n.number + " · " + n.title + " | Landau–Coulomb proof map";
  const i = nodes.indexOf(n), heading = element("h1", n.title);
  heading.tabIndex = -1;
  $("#section").textContent = "Chapter " + n.chapter + "   /   " + n.section;
  $("#step").replaceChildren(i ? link(nodes[i - 1], "← Previous") : element("span", "← Previous"),
    nodes[i + 1] ? link(nodes[i + 1], "Next →") : element("span", "Next →"));
  const meta = element("div", "", "meta");
  meta.append(element("strong", n.kind + " " + n.number), element("code", n.id), source(n.tex, "TeX source"));
  const columns = element("div", "", "columns"), tree = element("div");
  const lean = citations(n), deps = neighbours(n, true), users = neighbours(n, false);
  tree.append(deps, users);
  columns.append(tree, lean);
  const jump = element("nav");
  jump.id = "jump";
  jump.setAttribute("aria-label", "Jump to section");
  for (const [title, section] of [["Lean", lean], ["Dependencies", deps], ["Used by", users]]) {
    const button = element("button", title + " " + section.querySelector("h2 span").textContent);
    button.onclick = () => {
      section.scrollIntoView();
      section.firstChild.focus({preventScroll: true});
    };
    jump.append(button);
  }
  $("#detail").replaceChildren(meta, heading, jump, columns);
  markCurrent(true);
  $("main").scrollTop = 0;
  heading.focus({preventScroll: true});
}
for (const [id, text] of Object.entries(shortcuts)) $("#shortcuts").append(link(byId.get(id), text));
chapters.forEach((name, i) => chapter.add(new Option((i + 1) + " · " + name, i + 1)));
for (const type of [...new Set(nodes.map(n => n.kind))].sort()) kind.add(new Option(type, type));
chapter.onchange = kind.onchange = query.oninput = filter;
$("#reset").onclick = () => {
  chapter.value = kind.value = query.value = "";
  filter();
  query.focus();
};
$("#browse").onclick = () => {
  document.body.classList.add("searching");
  markCurrent(true);
  query.focus();
  query.select();
};
$("#close").onclick = () => {
  document.body.classList.remove("searching");
  $("#browse").focus();
};
document.addEventListener("keydown", e => {
  if (reader.open || e.ctrlKey || e.metaKey || e.altKey) return;
  if (e.key === "/" && e.target !== query) {
    e.preventDefault();
    $("#browse").click();
  } else if (e.key === "Enter" && e.target === query) {
    index.querySelector("a")?.click();
  } else if (e.key === "Escape" && document.body.classList.contains("searching")) {
    $("#close").click();
  }
});
document.addEventListener("click", e => {
  const a = e.target.closest('a[href^="#"]');
  if (a && a.hash === location.hash) show();
});
window.addEventListener("hashchange", show);
show();
filter();
</script>
</body>
</html>
"""

if __name__ == "__main__":
    main()
