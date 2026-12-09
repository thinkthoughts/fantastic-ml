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

namespace RLT.FML

-- T08: Clipping does not eliminate the floor discrepancy.
theorem clipped_floor_lt_one (g0 f : ℝ)
    (h0 : 0 < g0) (hf : 0 < f) :
    clippedScore f g0 f < 1 := by
  unfold clippedScore
  have h := floor_score_lt_one g0 f h0 hf
  apply lt_of_le_of_lt (min_le_right _ _)
  exact max_lt (by norm_num) h

-- T09: Interior gaps have positive scores.
theorem interior_pos (g g0 f : ℝ)
    (hg : 0 ≤ g) (hgg : g < g0)
    (hf : 0 < f) :
    0 < rawScore g g0 f := by
  have h0 : 0 < g0 := by linarith
  unfold rawScore
  apply div_pos _ (span_pos g0 f h0 hf)
  apply Real.log_pos
  apply (lt_div_iff₀
    (show 0 < g + f by positivity)).2
  linarith

-- T10: Positive gaps have scores strictly below one.
theorem positive_gap_lt_one (g g0 f : ℝ)
    (hg : 0 < g) (h0 : 0 < g0)
    (hf : 0 < f) :
    rawScore g g0 f < 1 := by
  unfold rawScore
  apply (div_lt_iff₀ (span_pos g0 f h0 hf)).2
  rw [one_mul]
  unfold span
  apply Real.log_lt_log
  · positivity
  · apply (div_lt_div_iff₀
      (show 0 < g + f by positivity) hf).2
    nlinarith [mul_pos (show 0 < g0 + f by positivity) hg]

-- T11: Increasing the gap decreases the raw score.
theorem raw_antitone (a b g0 f : ℝ)
    (ha : 0 ≤ a) (hab : a ≤ b)
    (h0 : 0 < g0) (hf : 0 < f) :
    rawScore b g0 f ≤ rawScore a g0 f := by
  have hb : 0 ≤ b := le_trans ha hab
  unfold rawScore
  apply div_le_div_of_nonneg_right _
    (le_of_lt (span_pos g0 f h0 hf))
  apply Real.log_le_log
  · positivity
  · apply (div_le_div_iff₀
      (show 0 < b + f by positivity)
      (show 0 < a + f by positivity)).2
    nlinarith [mul_nonneg
      (show 0 ≤ g0 + f by positivity)
      (sub_nonneg.mpr hab)]

-- T12: Clipping preserves monotonicity.
theorem clipped_antitone (a b g0 f : ℝ)
    (ha : 0 ≤ a) (hab : a ≤ b)
    (h0 : 0 < g0) (hf : 0 < f) :
    clippedScore b g0 f ≤ clippedScore a g0 f := by
  unfold clippedScore
  exact min_le_min le_rfl
    (max_le_max le_rfl
      (raw_antitone a b g0 f ha hab h0 hf))

end RLT.FML

#print axioms RLT.FML.clipped_floor_lt_one
#print axioms RLT.FML.interior_pos
#print axioms RLT.FML.positive_gap_lt_one
#print axioms RLT.FML.raw_antitone
#print axioms RLT.FML.clipped_antitone
