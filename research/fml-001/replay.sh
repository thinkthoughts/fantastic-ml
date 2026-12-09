#!/usr/bin/env bash
set -euo pipefail
cd "$(git rev-parse --show-toplevel)"
PIN=d6a3c4516643423ff279dcfa9c7752ef2b0f7fa8
git merge-base --is-ancestor "$PIN" HEAD
git diff --exit-code "$PIN" -- tasks
test -z "$(git status --porcelain)"
python3 -I -S -B -c 'import sys,runpy; sys.path.insert(0,"research/fml-001"); runpy.run_path("research/fml-001/test_correspondence.py",run_name="__main__")'
test -z "$(git status --porcelain)"
