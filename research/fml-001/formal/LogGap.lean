import Mathlib

namespace RLT.FML

noncomputable def span (g0 f : ℝ) : ℝ :=
  Real.log ((g0 + f) / f)

noncomputable def rawScore (g g0 f : ℝ) : ℝ :=
  Real.log ((g0 + f) / (g + f)) / span g0 f

noncomputable def clippedScore (g g0 f : ℝ) : ℝ :=
  min 1 (max 0 (rawScore g g0 f))

noncomputable def stableScore (g g0 f : ℝ) : ℝ :=
  Real.log (1 + (g0 - g) / (g + f)) /
    Real.log (1 + g0 / f)

-- T01: Positive normalization span.
theorem span_pos (g0 f : ℝ)
    (h0 : 0 < g0) (hf : 0 < f) :
    0 < span g0 f := by
  unfold span
  apply Real.log_pos
  apply (lt_div_iff₀ hf).2
  linarith

-- T02: Starting gap scores zero.
theorem start_zero (g0 f : ℝ)
    (h0 : 0 < g0) (hf : 0 < f) :
    rawScore g0 g0 f = 0 := by
  have h : g0 + f ≠ 0 := by positivity
  unfold rawScore
  rw [div_self h, Real.log_one, zero_div]

-- T03: Exact endpoint scores one.
theorem end_one (g0 f : ℝ)
    (h0 : 0 < g0) (hf : 0 < f) :
    rawScore 0 g0 f = 1 := by
  have hs := span_pos g0 f h0 hf
  unfold rawScore
  rw [zero_add]
  change span g0 f / span g0 f = 1
  exact div_self (ne_of_gt hs)

-- T04: Clipped score range.
theorem clipped_range (g g0 f : ℝ) :
    0 ≤ clippedScore g g0 f ∧
    clippedScore g g0 f ≤ 1 := by
  unfold clippedScore
  constructor
  · exact le_min (by norm_num) (le_max_left _ _)
  · exact min_le_left _ _

-- T05: Exact algebraic ratio correspondence.
theorem stable_ratio_identity (g g0 f : ℝ)
    (h : g + f ≠ 0) :
    (g0 + f) / (g + f) =
      1 + (g0 - g) / (g + f) := by
  field_simp [h] <;> ring

-- T06: Exact real-valued scoring correspondence.
theorem stable_score_identity (g g0 f : ℝ)
    (hg : 0 ≤ g) (hf : 0 < f) :
    rawScore g g0 f = stableScore g g0 f := by
  have hgf : g + f ≠ 0 := by positivity
  have hd : (g0 + f) / f = 1 + g0 / f := by
    field_simp [ne_of_gt hf] <;> ring
  unfold rawScore stableScore span
  rw [stable_ratio_identity g g0 f hgf, hd]

-- T07: Measurement floor is not a perfect score.
theorem floor_score_lt_one (g0 f : ℝ)
    (h0 : 0 < g0) (hf : 0 < f) :
    rawScore f g0 f < 1 := by
  have hs := span_pos g0 f h0 hf
  unfold rawScore
  apply (div_lt_iff₀ hs).2
  rw [one_mul]
  unfold span
  apply Real.log_lt_log
  · positivity
  · have hn : 0 < g0 + f := by positivity
    apply (div_lt_div_iff₀
      (show 0 < f + f by positivity) hf).2
    nlinarith [mul_pos hn hf]

end RLT.FML

#print axioms RLT.FML.span_pos
#print axioms RLT.FML.start_zero
#print axioms RLT.FML.end_one
#print axioms RLT.FML.clipped_range
#print axioms RLT.FML.stable_ratio_identity
#print axioms RLT.FML.stable_score_identity
#print axioms RLT.FML.floor_score_lt_one
