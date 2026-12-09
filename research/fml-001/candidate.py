"""Experimental gap-to-score candidate; not a drop-in evaluator."""
import math

def log_ratio(a, b, c=0.0):
    scale = max(b, c)
    denominator = b / scale + c / scale
    r = a / scale
    if math.isfinite(r):
        return math.log1p(r / denominator)
    log_r = math.log(a) - math.log(scale) - math.log(denominator)
    return log_r + math.log1p(math.exp(-log_r))

def candidate(g, g0, f):
    if not (math.isfinite(g0) and math.isfinite(f) and g0 > 0 and f > 0):
        raise ValueError("Invalid parameters")
    if not math.isfinite(g):
        return 0.0
    if g <= 0:
        return 1.0
    if g >= g0:
        return 0.0
    numerator = log_ratio(g0 - g, g, f)
    denominator = log_ratio(g0, f)
    if g0 / f < 1e-300:
        return (g0 - g) / g0
    return min(1.0, max(0.0, numerator / denominator))
