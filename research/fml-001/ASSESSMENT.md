# Assessment — 2026-12-09

User-reported VPS observations at the pinned source:
- 48 identical primitive copies; 300 literal g0/f pairs, all resolved, positive finite with valid original denominator.
- Climate raw-score comparison: 3969 cases, maximum absolute error 2.220446049250313e-16, no range or monotonicity failures.
- F01: at gap equal to floor, climate scores are 0.8999634244184775, 0.881153336938135, 0.8849540659997407; documentation says endpoint to within floor scores 1. Recommend documentation clarification, not a change to the scoring convention.
- F02: original 315-case synthetic sweep: 145 ZeroDivisionError, 11 outside absolute tolerance 1e-14, 159 within tolerance. Worst error 1.0. No published result shown affected.
- Experimental candidate: 30919 comparisons, zero failures, maximum absolute error 2.220446049250313e-16.

The committed replay reconstructs the candidate sweep with separate precision tiers and adds original boundary replay. Results must be established by running the committed version. No formal theorem or full pipeline equivalence claimed.
