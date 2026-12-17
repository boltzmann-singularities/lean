#!/usr/bin/env python3
"""Bundle the standalone SVG renderer so a local guide can render mathematics offline."""
from base64 import b64encode
from hashlib import sha512
from io import BytesIO
from pathlib import Path
import os
import subprocess
import sys
import tarfile

VERSION = "3.2.2"
PACKAGE = f"mathjax-{VERSION}.tgz"
URL = f"https://registry.npmjs.org/mathjax/-/{PACKAGE}"
INTEGRITY = "Bt+SSVU8eBG27zChVewOicYs7Xsdt40qm4+UpHyX7k0/O9NliPc+x77k1/FEsPsjKPZGJvtRZM1vO+geW0OhGw=="


def main(site):
    cache = Path(os.environ.get("MATHJAX_TARBALL", site.parent / PACKAGE))
    if cache.is_file():
        data = cache.read_bytes()
    elif "MATHJAX_TARBALL" in os.environ:
        raise SystemExit(f"Missing MathJax archive at {cache}")
    else:
        data = subprocess.check_output([
            "curl", "--fail", "--silent", "--show-error", "--retry", "3",
            "--max-time", "90", URL
        ])
    if b64encode(sha512(data).digest()).decode() != INTEGRITY:
        raise SystemExit(f"Incorrect SHA-512 for the MathJax archive ({VERSION})")
    if not cache.exists():
        cache.write_bytes(data)
    target = site / "blueprint/js"
    target.mkdir(exist_ok=True, parents=True)
    # Copy only the renderer and licence. Ignore filenames from the archive
    # when choosing the output paths. No npm install or post-install hooks.
    with tarfile.open(fileobj=BytesIO(data), mode="r:gz") as archive:
        for member, filename in (("package/es5/tex-svg-full.js", "tex-svg-full.js"),
                                 ("package/LICENSE", "MathJax-LICENSE.txt")):
            (target / filename).write_bytes(archive.extractfile(member).read())
    print(f"Bundled MathJax {VERSION} for local SVG rendering.")


if __name__ == "__main__":
    main(Path(sys.argv[1]))
