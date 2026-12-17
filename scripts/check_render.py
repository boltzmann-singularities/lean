#!/usr/bin/env python3
"""Test local guide navigation and all source URLs after building the blueprint."""

from collections import Counter
from html import unescape
from html.parser import HTMLParser
from pathlib import Path
import re
import subprocess
from urllib.parse import urlsplit, unquote

from source_links import BASE, declaration_map, source_url

ROOT = Path(__file__).resolve().parents[1]
BP = ROOT / "blueprint"
WEB = BP / "web"


def check_pdf():
    result = subprocess.run(["pdfinfo", "-url", BP / "print/print.pdf"],
                            capture_output=True, text=True, check=True)
    actual = [row.split()[-1] for row in result.stdout.splitlines()[1:] if row.strip()]
    expected = [BASE + "/" + f for f in ["Challenge.lean", "Solution.lean", "Landau/Bundled.lean"]]
    lines = (BP / "src/macros/links.tex").read_text().splitlines()
    for row in lines[1:]:
        match = re.fullmatch(r"\\linksource\{(\d+)\}\{(.+)\}\{(\d+)\}", row)
        if not match or int(match[1]) != len(expected) - 2:
            raise SystemExit(f"Unexpected entry in links.tex: {row}")
        expected.append(source_url(match[2], int(match[3])))
    if expected != actual:
        raise SystemExit("Mismatched or missing source links in PDF")
    log = (BP / "print/print.log").read_text()
    if re.search(r"Overfull \\[hv]box|Missing character|LaTeX Warning:|undefined references", log):
        raise SystemExit("Check warnings in blueprint/print/print.log")
    print(f"Checked all {len(actual)} PDF source links in order.")


class Page(HTMLParser):
    def __init__(self, html):
        super().__init__()
        self.ids = set()
        self.links = []
        self.feed(html)
        self.close()

    def handle_starttag(self, tag, attrs):
        for name, value in attrs:
            if not value:
                continue
            if name == "id" or (tag == "a" and name == "name"):
                self.ids.add(value)
            if name in {"href", "src"}:
                self.links.append(value)


def check_web():
    pages = {p.resolve(): p.read_text(encoding="utf-8") for p in WEB.rglob("*.html")}
    docs = {p: Page(html) for p, html in pages.items()}
    if not {WEB / "index.html", WEB / "dep_graph_document.html"} <= docs.keys():
        raise SystemExit("Missing blueprint homepage or dependency graph")
    for path, doc in docs.items():
        for href in doc.links:
            u = urlsplit(href)
            if u.scheme or u.netloc:
                continue
            target = (path.parent / unquote(u.path)).resolve() if u.path else path
            if not target.is_file() or (u.fragment and target in docs and
                                        unquote(u.fragment) not in docs[target].ids):
                raise SystemExit(f"Broken local link in {path.name}: {href}")
    # Each source appears once in the guide and once in the dependency graph.
    locations = declaration_map(ROOT)
    names = (BP / "lean_decls").read_text().splitlines()
    expected = Counter(source_url(*locations[name]) for name in names)
    for graph in [False, True]:
        links = []
        for p, html in pages.items():
            if (p.name == "dep_graph_document.html") == graph:
                links.extend(re.findall(re.escape(BASE) + r"/[\w%./-]+\.lean#L\d+", unescape(html)))
        if Counter(links) != expected:
            raise SystemExit("Missing or incorrect declaration links in " +
                             ("dependency graph" if graph else "web guide"))
    print(f"Checked local links on {len(pages)} pages and {2 * len(names):,} web source links.")


if __name__ == "__main__":
    check_pdf()
    check_web()
