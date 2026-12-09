import math
import runpy
from collections import Counter
from pathlib import Path
from audit_configurations import inventory
from candidate import candidate
from oracle import oracle

def main():
    rows = inventory()
    print("SOURCE PRIMITIVE AND CONFIGURATION GATE: PASS")
    path = Path("tasks/fantastic-ml__ai4sci-climate-emulation/tests/fml_eval_src/fml_eval/scoring/primitives.py")
    original = runpy.run_path(str(path))["log_gap_score"]
    counts = Counter()
    maximum = 0.0
    total = 0
    def check(g, g0, f, precision, compare_original=False):
        nonlocal maximum, total
        ref = oracle(g, g0, f, precision)
        actual = candidate(g, g0, f)
        error = abs(actual - ref)
        assert math.isfinite(actual) and 0 <= actual <= 1 and error <= 1e-14, (g,g0,f,actual,ref)
        maximum = max(maximum, error)
        total += 1
        if compare_original:
            try:
                old = original(g, "raw", -1., 0., g0, f)
                counts["within" if math.isfinite(old) and abs(old-ref)<=1e-14 else "outside"] += 1
            except ZeroDivisionError:
                counts["ZeroDivisionError"] += 1
    for exponent in range(-320,309,10):
        f = 10.0 ** exponent
        for g in (0., .1, .5, .9, 1.):
            check(g, 1., f, 1000, True)
    print("Original boundary counts:", sorted(counts.items()))
    assert counts == Counter(within=159, outside=11, ZeroDivisionError=145)
    for g,g0,f in [(5e307,1e308,1e308),(5e-17,1e-16,1.),(5e-21,1e-20,1.),(math.nextafter(1.,0.),1.,.001)]:
        check(g,g0,f,1000)
    for _,_,g0,f in rows:
        for i in range(101):
            check(g0*(i/100),g0,f,80)
        check(math.nextafter(g0,0.),g0,f,80)
    assert total == 30919
    print("Candidate comparisons:",total)
    print("Maximum absolute error:",maximum)
    for f in (.00098,.00294,.0024235068255181857):
        s = original(f,"raw",-1.,0.,1.,f)
        assert s < 1
        print("Score at floor:",s)
    print("REGISTERED REPLAY: PASS")

if __name__ == "__main__":
    main()
