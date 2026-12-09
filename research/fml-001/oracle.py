"""Decimal reference for positive finite parameters and finite gap."""
from decimal import Decimal, localcontext

def oracle(g, g0, f, precision=80):
    with localcontext() as ctx:
        ctx.prec = precision
        g, g0, f = map(Decimal.from_float, (g, g0, f))
        one = Decimal(1)
        if g <= 0:
            return 1.0
        if g >= g0:
            return 0.0
        return float(((g0 + f) / (g + f)).ln() / ((g0 + f) / f).ln())
