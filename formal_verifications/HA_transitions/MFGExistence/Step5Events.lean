import MFGExistence.Step5Prelim

/-!
# Expectations split by the income events on `[0, h]`

On `[0, h]` the chain either does not jump (probability `e^{-λ_j h}`), ends in the other state,
or jumps at least twice and ends in its initial state (probability at most `λ₁ λ₂ h²`).
`integral_le_events` and `integral_ge_events` bound an expectation by bounds on these events.
-/

namespace MFG.Household

open MeasureTheory ProbabilityTheory Set Real Filter Topology

lemma state_eq_self_iff {j : Bool} {σ : ℝ} {ω : Path} :
    state j σ ω = j ↔ (njumps σ ω).bodd = false := by
  unfold state; cases j <;> cases (njumps σ ω).bodd <;> simp

lemma state_eq_not_iff {j : Bool} {σ : ℝ} {ω : Path} :
    state j σ ω = !j ↔ (njumps σ ω).bodd = true := by
  unfold state; cases j <;> cases (njumps σ ω).bodd <;> simp

lemma state_eq_or (j : Bool) (σ : ℝ) (ω : Path) : state j σ ω = j ∨ state j σ ω = !j := by
  rw [state_eq_self_iff, state_eq_not_iff]; cases (njumps σ ω).bodd <;> simp

/-- A path that jumps by `h` and ends in its initial state jumps at least twice by `h`. -/
lemma two_holds_le {j : Bool} {h : ℝ} {ω : Path} (h0 : ¬ h < ω 0) (hs : state j h ω = j)
    (hω0 : 0 ≤ ω 0) : ω 0 ≤ h ∧ ω 1 ≤ h := by
  have hle : ω 0 ≤ h := le_of_not_gt h0
  refine ⟨hle, ?_⟩
  have h2 : jt 2 ω ≤ h := by
    rcases njumps_eq_iff.mp (rfl : njumps h ω = njumps h ω) with ⟨h1, h2⟩ | ⟨h1, _⟩
    · have hn0 : njumps h ω ≠ 0 := by
        intro hn; rw [hn] at h1; simp at h1; exact h0 h1
      have hev := state_eq_self_iff.mp hs
      have hn2 : 2 ≤ njumps h ω := by
        rcases Nat.lt_or_ge (njumps h ω) 2 with hl | hl
        · interval_cases hn : njumps h ω
          · exact absurd rfl hn0
          · simp at hev
        · exact hl
      exact two_le_of_njumps hn2
    · exact h1 1
  have : jt 2 ω = ω 0 + ω 1 := by simp [jt, Finset.sum_range_succ]
  linarith

lemma measurableSet_A0 (h : ℝ) : MeasurableSet {ω : Path | h < ω 0} :=
  measurableSet_lt measurable_const (measurable_pi_apply 0)

lemma measurableSet_A1 (j : Bool) (h : ℝ) : MeasurableSet {ω : Path | state j h ω = !j} :=
  measurableSet_eq_fun (measurable_state_path j h) measurable_const

lemma measurableSet_A2 (j : Bool) (h : ℝ) :
    MeasurableSet {ω : Path | ¬ h < ω 0 ∧ state j h ω = j} :=
  (measurableSet_A0 h).compl.inter (measurableSet_eq_fun (measurable_state_path j h) measurable_const)

namespace Primitives

variable (M : Primitives)

lemma prob_A2_le (j : Bool) {h : ℝ} (hh : 0 ≤ h) :
    (M.P j {ω | ¬ h < ω 0 ∧ state j h ω = j}).toReal ≤ M.lam j * M.lam (!j) * h ^ 2 := by
  have hsub : {ω : Path | ¬ h < ω 0 ∧ state j h ω = j} ⊆
      {ω | ω 0 ≤ h ∧ ω 1 ≤ h} ∪ {ω | ¬ 0 < ω 0} := by
    intro ω ⟨h0, hs⟩
    by_cases hp : 0 < ω 0
    · exact Or.inl (two_holds_le h0 hs hp.le)
    · exact Or.inr hp
  have hnull : M.P j {ω : Path | ¬ 0 < ω 0} = 0 := by
    have := M.ae_hold_pos j
    rw [ae_iff] at this
    refine measure_mono_null (fun ω hω => ?_) this
    simp only [mem_ofPred_eq, not_forall] at hω ⊢
    exact ⟨0, hω⟩
  have hle : M.P j {ω | ¬ h < ω 0 ∧ state j h ω = j} ≤ M.P j {ω | ω 0 ≤ h ∧ ω 1 ≤ h} :=
    calc _ ≤ M.P j ({ω | ω 0 ≤ h ∧ ω 1 ≤ h} ∪ {ω | ¬ 0 < ω 0}) := measure_mono hsub
      _ ≤ M.P j {ω | ω 0 ≤ h ∧ ω 1 ≤ h} + M.P j {ω | ¬ 0 < ω 0} := measure_union_le _ _
      _ = _ := by rw [hnull, add_zero]
  have h1 := one_sub_exp_neg_le (M.lam j * h)
  have h2 := one_sub_exp_neg_le (M.lam (!j) * h)
  have h1' := one_sub_exp_neg_nonneg (mul_nonneg (M.hlam j).le hh)
  have h2' := one_sub_exp_neg_nonneg (mul_nonneg (M.hlam (!j)).le hh)
  calc (M.P j {ω | ¬ h < ω 0 ∧ state j h ω = j}).toReal
      ≤ (M.P j {ω | ω 0 ≤ h ∧ ω 1 ≤ h}).toReal := ENNReal.toReal_mono (measure_ne_top _ _) hle
    _ = (1 - exp (-(M.lam j * h))) * (1 - exp (-(M.lam (!j) * h))) := by
        rw [M.P_two_le j hh, ENNReal.toReal_mul, ENNReal.toReal_ofReal h1',
          ENNReal.toReal_ofReal h2']
    _ ≤ (M.lam j * h) * (M.lam (!j) * h) := mul_le_mul h1 h2 h2' (by nlinarith [M.hlam j])
    _ = M.lam j * M.lam (!j) * h ^ 2 := by ring

lemma prob_A0 (j : Bool) {h : ℝ} (hh : 0 ≤ h) :
    (M.P j {ω | h < ω 0}).toReal = exp (-(M.lam j * h)) := by
  rw [M.P_no_jump j hh, ENNReal.toReal_ofReal (exp_pos _).le]

lemma prob_A1_add_A2 (j : Bool) {h : ℝ} (hh : 0 ≤ h) :
    (M.P j {ω | state j h ω = !j}).toReal + (M.P j {ω | ¬ h < ω 0 ∧ state j h ω = j}).toReal =
      1 - exp (-(M.lam j * h)) := by
  have hdisj : Disjoint {ω : Path | state j h ω = !j} {ω | ¬ h < ω 0 ∧ state j h ω = j} := by
    rw [Set.disjoint_left]
    intro ω h1 h2
    have := h1.symm.trans h2.2
    cases j <;> simp at this
  have hunion : {ω : Path | state j h ω = !j} ∪ {ω | ¬ h < ω 0 ∧ state j h ω = j} =
      {ω | h < ω 0}ᶜ := by
    ext ω
    simp only [mem_union, mem_ofPred_eq, mem_compl_iff]
    constructor
    · rintro (h1 | ⟨h2, _⟩)
      · intro hlt
        rw [state_of_lt hlt] at h1
        cases j <;> simp at h1
      · exact h2
    · intro hn
      rcases state_eq_or j h ω with hs | hs
      · exact Or.inr ⟨hn, hs⟩
      · exact Or.inl hs
  rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
    ← measure_union hdisj (measurableSet_A2 j h), hunion,
    prob_compl_eq_one_sub (measurableSet_A0 h), M.P_no_jump j hh,
    ENNReal.toReal_sub_of_le (by simp [ENNReal.ofReal_le_one, exp_le_one_iff]; nlinarith [M.hlam j])
      ENNReal.one_ne_top,
    ENNReal.toReal_one, ENNReal.toReal_ofReal (exp_pos _).le]

/-- An expectation is bounded above by bounds on the three income events. -/
lemma integral_le_events (j : Bool) {F : Path → ℝ} (hF : Integrable F (M.P j)) {h b0 b1 b2 : ℝ}
    (hh : 0 ≤ h)
    (hb : ∀ᵐ ω ∂(M.P j), (h < ω 0 → F ω ≤ b0) ∧ (state j h ω = !j → F ω ≤ b1) ∧
      (¬ h < ω 0 → state j h ω = j → F ω ≤ b2)) :
    ∫ ω, F ω ∂(M.P j) ≤ exp (-(M.lam j * h)) * b0 + (1 - exp (-(M.lam j * h))) * b1 +
      M.lam j * M.lam (!j) * h ^ 2 * (|b1| + |b2|) := by
  set A0 := {ω : Path | h < ω 0}
  set A1 := {ω : Path | state j h ω = !j}
  set A2 := {ω : Path | ¬ h < ω 0 ∧ state j h ω = j}
  have m0 := measurableSet_A0 h
  have m1 := measurableSet_A1 j h
  have m2 := measurableSet_A2 j h
  set G : Path → ℝ := fun ω => A0.indicator (fun _ => b0) ω + A1.indicator (fun _ => b1) ω +
    A2.indicator (fun _ => b2) ω
  have hG : Integrable G (M.P j) :=
    (((integrable_const b0).indicator m0).add ((integrable_const b1).indicator m1)).add
      ((integrable_const b2).indicator m2)
  have hFG : ∫ ω, F ω ∂(M.P j) ≤ ∫ ω, G ω ∂(M.P j) := by
    refine integral_mono_ae hF hG ?_
    filter_upwards [hb] with ω ⟨h0, h1, h2⟩
    simp only [G]
    by_cases hA0 : h < ω 0
    · have hs := state_of_lt (j := j) hA0
      have n1 : ω ∉ A1 := by
        simp only [A1, mem_ofPred_eq, hs]; cases j <;> simp
      have n2 : ω ∉ A2 := by simp [A2, hA0]
      rw [indicator_of_mem (show ω ∈ A0 from hA0), indicator_of_notMem n1,
        indicator_of_notMem n2]
      linarith [h0 hA0]
    · have n0 : ω ∉ A0 := hA0
      rcases state_eq_or j h ω with hs | hs
      · have n1 : ω ∉ A1 := by
          simp only [A1, mem_ofPred_eq, hs]; cases j <;> simp
        rw [indicator_of_notMem n0, indicator_of_notMem n1,
          indicator_of_mem (show ω ∈ A2 from ⟨hA0, hs⟩)]
        linarith [h2 hA0 hs]
      · have n2 : ω ∉ A2 := by
          simp only [A2, mem_ofPred_eq, hs]; cases j <;> simp
        rw [indicator_of_notMem n0, indicator_of_mem (show ω ∈ A1 from hs),
          indicator_of_notMem n2]
        linarith [h1 hs]
  have i0 : Integrable (A0.indicator fun _ => b0) (M.P j) := (integrable_const b0).indicator m0
  have i1 : Integrable (A1.indicator fun _ => b1) (M.P j) := (integrable_const b1).indicator m1
  have i2 : Integrable (A2.indicator fun _ => b2) (M.P j) := (integrable_const b2).indicator m2
  have i01 : Integrable (fun ω => A0.indicator (fun _ => b0) ω + A1.indicator (fun _ => b1) ω)
      (M.P j) := i0.add i1
  have hint : ∫ ω, G ω ∂(M.P j) = (M.P j A0).toReal * b0 + (M.P j A1).toReal * b1 +
      (M.P j A2).toReal * b2 := by
    simp only [G]
    rw [integral_add i01 i2, integral_add i0 i1, integral_indicator_const _ m0,
      integral_indicator_const _ m1, integral_indicator_const _ m2]
    simp only [Measure.real, smul_eq_mul]; rfl
  have q0 := M.prob_A0 j hh
  have q12 := M.prob_A1_add_A2 j hh
  have q2 := M.prob_A2_le j hh
  have q2' : 0 ≤ (M.P j A2).toReal := ENNReal.toReal_nonneg
  rw [hint] at hFG
  rw [q0] at hFG
  have e1 : (M.P j A1).toReal = 1 - exp (-(M.lam j * h)) - (M.P j A2).toReal := by linarith
  rw [e1] at hFG
  have k1 : -(M.P j A2).toReal * b1 ≤ (M.P j A2).toReal * |b1| := by
    have := neg_abs_le b1; nlinarith
  have k2 : (M.P j A2).toReal * b2 ≤ (M.P j A2).toReal * |b2| :=
    mul_le_mul_of_nonneg_left (le_abs_self b2) q2'
  have k3 : (M.P j A2).toReal * (|b1| + |b2|) ≤ M.lam j * M.lam (!j) * h ^ 2 * (|b1| + |b2|) :=
    mul_le_mul_of_nonneg_right q2 (by positivity)
  nlinarith

/-- An expectation is bounded below by bounds on the three income events. -/
lemma integral_ge_events (j : Bool) {F : Path → ℝ} (hF : Integrable F (M.P j)) {h b0 b1 b2 : ℝ}
    (hh : 0 ≤ h)
    (hb : ∀ᵐ ω ∂(M.P j), (h < ω 0 → b0 ≤ F ω) ∧ (state j h ω = !j → b1 ≤ F ω) ∧
      (¬ h < ω 0 → state j h ω = j → b2 ≤ F ω)) :
    exp (-(M.lam j * h)) * b0 + (1 - exp (-(M.lam j * h))) * b1 -
      M.lam j * M.lam (!j) * h ^ 2 * (|b1| + |b2|) ≤ ∫ ω, F ω ∂(M.P j) := by
  have := M.integral_le_events j hF.neg (h := h) (b0 := -b0) (b1 := -b1) (b2 := -b2) hh (by
    filter_upwards [hb] with ω ⟨h0, h1, h2⟩
    exact ⟨fun h => neg_le_neg (h0 h), fun h => neg_le_neg (h1 h),
      fun h h' => neg_le_neg (h2 h h')⟩)
  have e : ∫ ω, (-F) ω ∂(M.P j) = -∫ ω, F ω ∂(M.P j) := by
    rw [← integral_neg]; rfl
  rw [e, abs_neg, abs_neg] at this
  linarith

end Primitives

end MFG.Household
