import ast
import hashlib
import math
from pathlib import Path

DIGEST = "fec59dd2fbf6c3dfba949b4df59f4ca8f2ee7dfa0a8a9cc533225ceaf02f7feb"

def inventory():
    tasks = sorted(Path("tasks").glob("*/task.toml"))
    assert len(tasks) == 48
    rows = []
    for task in tasks:
        p = task.parent / "tests/fml_eval_src/fml_eval/scoring/primitives.py"
        assert hashlib.sha256(p.read_bytes()).hexdigest() == DIGEST, p
        spec = task.parent / "tests/meta/score_spec.py"
        for node in ast.walk(ast.parse(spec.read_text())):
            if not isinstance(node, ast.Call) or not isinstance(node.func, ast.Attribute) or node.func.attr != "log_gap":
                continue
            kw = {k.arg: k.value for k in node.keywords}
            g0, f = (float(ast.literal_eval(kw[k])) for k in ("g0", "floor"))
            assert all(math.isfinite(v) and v > 0 for v in (g0, f))
            span = math.log((g0 + f) / f)
            assert math.isfinite(span) and span > 0
            rows.append((task.parent.name, node.lineno, g0, f))
    assert len(rows) == 300
    return rows
