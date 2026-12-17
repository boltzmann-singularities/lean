#!/usr/bin/env python3
"""Run the NanoDa checker bundled with Lean 4.36 on an existing NDJSON export."""
import json
from pathlib import Path
import subprocess
import sys
import tempfile

if len(sys.argv) != 2 or not Path(sys.argv[1]).is_file():
    raise SystemExit("usage: lake env python3 nanoda.py project.ndjson")
with tempfile.TemporaryDirectory() as directory:
    path = Path(directory) / "nanoda.json"
    path.write_text(json.dumps({
        "use_stdin": False,
        "export_file_path": str(Path(sys.argv[1]).resolve()),
        "permitted_axioms": ["Classical.choice", "propext", "Quot.sound"],
        "unpermitted_axiom_hard_error": True,
        "nat_extension": True,
        "string_extension": True,
        "num_threads": 1,
        "pp_to_stdout": True,
        "print_success_message": True,
    }), encoding="utf8")
    subprocess.run(["nanoda_bin", str(path)], check=True)
