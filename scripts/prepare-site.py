#!/usr/bin/env python3
"""Make links in the extracted site work without a web server."""
from html import unescape
from html.parser import HTMLParser
from pathlib import Path
import re
import shutil
import subprocess
import sys
from urllib.parse import unquote, urlsplit
from xml.etree import ElementTree as ET

class Page(HTMLParser):
    """Collect both HTML and SVG references without fetching anything."""

    def __init__(self, path):
        super().__init__()
        self.ids = set()
        self.references = []
        self.feed(path.read_text(encoding="utf-8"))
        self.close()

    def handle_starttag(self, tag, attrs):
        for key, value in attrs:
            if key == "id" or (tag == "a" and key == "name"):
                self.ids.add(value)
            if key in ("href", "xlink:href", "src") and value:
                self.references.append(value)

def check_links(site):
    """Catch missing files and stale fragment identifiers in the packaged site."""
    site = site.resolve()
    pages = {path: Page(path) for path in site.rglob("*") if path.suffix in {".html", ".svg"}}
    checked = 0
    for path, page in pages.items():
        for link in page.references:
            url = urlsplit(link)
            if url.scheme or url.netloc:
                continue
            target = (path.parent / unquote(url.path)).resolve() if url.path else path
            if not target.is_relative_to(site) or not target.is_file():
                raise SystemExit(f"Broken link in {path}: {link}")
            if url.fragment and target in pages and unquote(url.fragment) not in pages[target].ids:
                raise SystemExit(f"Missing fragment in {path}: {link}")
            checked += 1
    print(f"Verified {checked} local links in the documentation.")

def render_graph(directory):
    """Lay out leanblueprint's DOT now. Browsers can block local WASM requests."""
    page = directory / "dep_graph_document.html"
    text = page.read_text(encoding="utf-8")
    dot, = re.findall(r"\.renderDot\(`([^`]+)`\)", text)
    svg = ET.fromstring(subprocess.check_output(["dot", "-Tsvg"], input=dot.encode()))
    namespace = "{http://www.w3.org/2000/svg}"
    ET.register_namespace("", namespace[1:-1])
    svg.attrib.update(width="100%", height="100%", id="drawing")
    # Keep the original Graphviz transform when zooming in the outer group.
    viewport = ET.Element(namespace + "g", id="viewport")
    viewport.extend(svg)
    svg[:] = [viewport]

    panels = set(re.findall(r'id="([^"]+)_modal"', text))
    nodes = svg.findall(".//{*}g[@class='node']")
    labels = {node.findtext("{*}title") for node in nodes}
    if not panels or labels != panels or len(nodes) != len(labels):
        raise SystemExit("Expected a unique statement panel for every dependency node.")
    for node in nodes:
        label = node.findtext("{*}title")
        node.attrib.update({"role": "button", "tabindex": "0",
                            "aria-controls": label + "_modal", "aria-label": label})

    controls = """<div id="graph-tools" hidden>
        <button type="button" id="zoom-out" aria-label="Zoom out">−</button>
        <button type="button" id="zoom-in" aria-label="Zoom in">+</button>
        <button type="button" id="zoom-fit">Fit</button>
        <span>Drag to pan. Select a node to read its statement.</span>
    </div>"""
    placeholder = '<div id="graph"></div>'
    if text.count(placeholder) != 1:
        raise SystemExit("Missing dependency graph container.")
    text = text.replace(placeholder, controls + '<div id="graph">' +
                        ET.tostring(svg, encoding="unicode") + '</div>')
    # Preserve the original statement panels and their links. The small
    # viewer uses only the copy of D3 already bundled by leanblueprint.
    before, marker, _ = text.partition('<script src="js/jquery.min.js"')
    if not marker or not (directory / "js/d3.min.js").is_file():
        raise SystemExit("Unexpected leanblueprint graph template.")
    page.write_text(before + """<script src="js/d3.min.js"></script>
<script src="../graph.js"></script>
</body>
</html>
""", encoding="utf-8")
    edges = svg.findall(".//{*}g[@class='edge']")
    print(f"Rendered {len(nodes)} statements and {len(edges)} dependencies.")

def prune_old_chapters(web, packaged):
    """Drop generated pages left over from another branch or a renamed chapter."""
    # With split-level=0 every chapter is linked from the current contents page.
    contents = Page(web / "index.html")
    current = {"index.html", "dep_graph_document.html"}
    current.update(Path(unquote(urlsplit(link).path)).name for link in contents.references)
    for directory in (web, packaged):
        if directory.is_symlink():
            raise SystemExit(f"Refusing to update a symlinked output directory: {directory}")
        for page in directory.glob("*.html"):
            if page.name in current or page.is_symlink() or not page.is_file():
                continue
            if '<meta name="generator" content="plasTeX"' in page.read_text(encoding="utf-8"):
                page.unlink()

def prepare(site):
    graph_dir = site / "blueprint"
    web = Path("blueprint/web")
    prune_old_chapters(web, graph_dir)
    shutil.copytree(web, graph_dir, dirs_exist_ok=True,
                    ignore=shutil.ignore_patterns("*.wasm", "d3-graphviz.js", "hpcc.min.js"))
    render_graph(graph_dir)
    commit = subprocess.check_output(["git", "rev-parse", "HEAD"], text=True).strip()
    home = site / "index.html"
    text = home.read_text(encoding="utf-8").replace("/blob/fluid/", f"/blob/{commit}/")
    home.write_text(text, encoding="utf-8")

    index = (site / "docs/find/index.html").read_text(encoding="utf-8")
    targets = set(re.findall(r'<section id="doc/([^"]+)">', unescape(index)))
    cited = set(Path("blueprint/lean_decls").read_text(encoding="utf-8").splitlines())
    if not cited or not cited <= targets:
        raise SystemExit(f"Missing declarations in HTML index: {sorted(cited - targets)}")

    # leanblueprint emits a directory URL. Under file:// the browser needs
    # the index filename before the fragment, also in the dependency graph.
    prefix = "../docs/find/"
    found = set()
    for path in sorted((site / "blueprint").rglob("*")):
        if path.suffix not in {".html", ".js", ".json"} or not path.is_file():
            continue
        old = path.read_text(encoding="utf-8")
        new = old.replace(prefix + "#doc/", prefix + "index.html#doc/")
        if new != old:
            path.write_text(new, encoding="utf-8")
        found.update(re.findall(r"docs/find/index\.html#doc/([\w.']+)", unescape(new)))
    if found != cited:
        raise SystemExit(f"Lean link mismatch in generated blueprint: {sorted(found ^ cited)}")

    check_links(site)
    print(f"Verified {len(found)} distinct Lean links at revision {commit}.")

if __name__ == "__main__":
    prepare(Path(sys.argv[1]))
