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

    edges = svg.findall(".//{*}g[@class='edge']")
    for edge in edges:
        source, target = edge.findtext("{*}title").split("->")
        if source not in labels or target not in labels:
            raise SystemExit(f"Missing graph endpoint: {source} or {target}")
        edge.attrib.update({"data-source": source, "data-target": target})

    controls = """<div id="graph-tools" hidden>
        <select id="graph-focus" aria-label="Find a guide statement">
            <option value="">All statements</option>
        </select>
        <button type="button" id="read-node" disabled>Read statement</button>
        <button type="button" id="zoom-out" aria-label="Zoom out">−</button>
        <button type="button" id="zoom-in" aria-label="Zoom in">+</button>
        <button type="button" id="zoom-fit">Fit</button>
        <span>Drag to pan. Select a node to see its proof links.</span>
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
    print(f"Rendered {len(nodes)} statements and {len(edges)} dependencies.")


def prepare(site):
    graph_dir = site / "blueprint"
    shutil.copytree("blueprint/web", graph_dir, dirs_exist_ok=True,
                    ignore=shutil.ignore_patterns("*.wasm", "d3-graphviz.js", "hpcc.min.js"))
    render_graph(graph_dir)
    commit = subprocess.check_output(["git", "rev-parse", "HEAD"], text=True).strip()
    home = site / "index.html"
    text = home.read_text(encoding="utf-8").replace("/blob/noncutoff/", f"/blob/{commit}/")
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
        if path.suffix == ".html":
            new = new.replace("https://cdn.jsdelivr.net/npm/mathjax@3/es5/tex-chtml.js",
                              "js/tex-svg-full.js")
            new = re.sub(r'<script type="text/x-mathjax-config">.*?</script>', '', new,
                         flags=re.S)
            if re.search(r'<script[^>]+src="(?:https?:)?//', new):
                raise SystemExit(f"Nonlocal script in {path}")
        if new != old:
            path.write_text(new, encoding="utf-8")
        found.update(re.findall(r"docs/find/index\.html#doc/([\w.'!]+)", unquote(unescape(new))))
    if found != cited:
        raise SystemExit(f"Lean link mismatch in generated blueprint: {sorted(found ^ cited)}")

    check_links(site)
    print(f"Verified {len(found)} distinct Lean links at revision {commit}.")


if __name__ == "__main__":
    prepare(Path(sys.argv[1]))
