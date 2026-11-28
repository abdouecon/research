import MFGExistence.FiniteValue

/-!
# Concavity: utility, convex combinations of plans, and the stationary value

Tools for Lemma 19. Utility is strictly concave on `(0, ∞)`, and on `[0, ∞)` when `γ < 1`
(`util_strictConcaveOn`, `util_combo`, `util_mid_lt`). Wealth (2) is affine in initial wealth and
in the plan (`wealth_combo`), so a convex combination of feasible plans is feasible. The objective
of the stationary problem is concave in the plan (`objInf_combo`), and the stationary value `v∞`
is concave in wealth (`vinf_concave`, `termF_concaveOn`).
-/

namespace MFG.Household

open MeasureTheory ProbabilityTheory Set Real Filter Topology

/-! ## Utility -/

lemma hasDerivAt_util {γ c : ℝ} (hc : 0 < c) : HasDerivAt (util γ) (c ^ (-γ)) c := by
  by_cases h1 : γ = 1
  · subst h1
    have e : util 1 = Real.log := funext util_one
    rw [e, rpow_neg_one]
    exact Real.hasDerivAt_log hc.ne'
  · have e : util γ = fun c => c ^ (1 - γ) / (1 - γ) := funext (util_ne_one h1)
    rw [e]
    have h := (Real.hasDerivAt_rpow_const (p := 1 - γ) (x := c) (Or.inl hc.ne')).div_const (1 - γ)
    convert h using 1
    have hne : (1 - γ) ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
    rw [show 1 - γ - 1 = -γ by ring]
    field_simp

/-- Utility is strictly concave on `(0, ∞)`. -/
lemma util_strictConcaveOn {γ : ℝ} (hγ : 0 < γ) : StrictConcaveOn ℝ (Ioi 0) (util γ) := by
  refine StrictAntiOn.strictConcaveOn_of_deriv (convex_Ioi 0) continuousOn_util ?_
  rw [interior_Ioi]
  intro x hx y hy hxy
  rw [(hasDerivAt_util hx).deriv, (hasDerivAt_util hy).deriv]
  exact rpow_lt_rpow_of_neg hx hxy (by linarith)

lemma util_zero_of_lt_one {γ : ℝ} (hγ1 : γ < 1) : util γ 0 = 0 := by
  rw [util_ne_one (ne_of_lt hγ1), zero_rpow (by linarith), zero_div]

/-- With `γ < 1`, utility is strictly concave on `[0, ∞)`. -/
lemma util_strictConcaveOn_Ici {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    StrictConcaveOn ℝ (Ici 0) (util γ) := by
  have h := strictConcaveOn_rpow (p := 1 - γ) (by linarith) (by linarith)
  refine ⟨convex_Ici 0, fun x hx y hy hxy a b ha hb hab => ?_⟩
  have := h.2 hx hy hxy ha hb hab
  simp only [smul_eq_mul] at this ⊢
  rw [util_ne_one (ne_of_lt hγ1), util_ne_one (ne_of_lt hγ1), util_ne_one (ne_of_lt hγ1)]
  have hp : 0 < 1 - γ := by linarith
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
  have := mul_lt_mul_of_pos_right this (inv_pos.mpr hp)
  linarith

/-- Concavity of utility for nonnegative consumption, positive when `γ ≥ 1`. -/
lemma util_combo {γ c₁ c₂ θ : ℝ} (hγ : 0 < γ) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hpos : 1 ≤ γ → 0 < c₁ ∧ 0 < c₂) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    θ * util γ c₁ + (1 - θ) * util γ c₂ ≤ util γ (θ * c₁ + (1 - θ) * c₂) := by
  set d := θ * c₁ + (1 - θ) * c₂ with hd
  have hd0 : 0 ≤ d := by
    have := mul_nonneg hθ0 hc₁
    have := mul_nonneg (sub_nonneg.mpr hθ1) hc₂
    linarith
  rcases lt_or_eq_of_le hd0 with hdpos | hdz
  · have t1 := util_le_tangent hγ hdpos hc₁ (fun h => (hpos h).1)
    have t2 := util_le_tangent hγ hdpos hc₂ (fun h => (hpos h).2)
    have e : θ * (util γ d + d ^ (-γ) * (c₁ - d)) + (1 - θ) * (util γ d + d ^ (-γ) * (c₂ - d)) =
        util γ d := by rw [hd]; ring
    have h1 := mul_le_mul_of_nonneg_left t1 hθ0
    have h2 := mul_le_mul_of_nonneg_left t2 (sub_nonneg.mpr hθ1)
    linarith
  · -- `d = 0`: then `γ < 1` and both weighted terms vanish
    have hγ1 : γ < 1 := by
      by_contra hc
      push Not at hc
      obtain ⟨p1, p2⟩ := hpos hc
      rcases lt_or_eq_of_le hθ0 with hθ | hθ
      · have := mul_pos hθ p1; have := mul_nonneg (sub_nonneg.mpr hθ1) hc₂; linarith
      · subst hθ
        rw [hd] at hdz
        linarith
    have h1 : θ * c₁ = 0 := by
      have := mul_nonneg hθ0 hc₁; have := mul_nonneg (sub_nonneg.mpr hθ1) hc₂; linarith
    have h2 : (1 - θ) * c₂ = 0 := by
      have := mul_nonneg hθ0 hc₁; have := mul_nonneg (sub_nonneg.mpr hθ1) hc₂; linarith
    rw [← hdz, util_zero_of_lt_one hγ1]
    have e1 : θ * util γ c₁ = 0 := by
      rcases mul_eq_zero.mp h1 with h | h
      · rw [h, zero_mul]
      · rw [h, util_zero_of_lt_one hγ1, mul_zero]
    have e2 : (1 - θ) * util γ c₂ = 0 := by
      rcases mul_eq_zero.mp h2 with h | h
      · rw [h, zero_mul]
      · rw [h, util_zero_of_lt_one hγ1, mul_zero]
    linarith

/-- Strict concavity at the midpoint. -/
lemma util_mid_lt {γ c₁ c₂ : ℝ} (hγ : 0 < γ) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hpos : 1 ≤ γ → 0 < c₁ ∧ 0 < c₂) (hne : c₁ ≠ c₂) :
    (util γ c₁ + util γ c₂) / 2 < util γ ((c₁ + c₂) / 2) := by
  have key : ∀ {s : Set ℝ}, StrictConcaveOn ℝ s (util γ) → c₁ ∈ s → c₂ ∈ s →
      (util γ c₁ + util γ c₂) / 2 < util γ ((c₁ + c₂) / 2) := by
    intro s hs h1 h2
    have := hs.2 h1 h2 hne (by norm_num : (0:ℝ) < 1 / 2) (by norm_num : (0:ℝ) < 1 / 2)
      (by norm_num)
    simp only [smul_eq_mul] at this
    have e : 1 / 2 * c₁ + 1 / 2 * c₂ = (c₁ + c₂) / 2 := by ring
    rw [e] at this
    linarith
  by_cases hγ1 : 1 ≤ γ
  · exact key (util_strictConcaveOn hγ) (hpos hγ1).1 (hpos hγ1).2
  · push Not at hγ1
    exact key (util_strictConcaveOn_Ici hγ hγ1) hc₁ hc₂

/-- Utility of a convex combination is bounded by the utilities of its parts. -/
lemma abs_util_combo_le {γ c₁ c₂ θ : ℝ} (hγ : 0 < γ) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hpos : 1 ≤ γ → 0 < c₁ ∧ 0 < c₂) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    |util γ (θ * c₁ + (1 - θ) * c₂)| ≤ |util γ c₁| + |util γ c₂| := by
  have hlow := util_combo hγ hc₁ hc₂ hpos hθ0 hθ1
  have hb1 := neg_abs_le (util γ c₁)
  have hb2 := neg_abs_le (util γ c₂)
  have hl : -(|util γ c₁| + |util γ c₂|) ≤ util γ (θ * c₁ + (1 - θ) * c₂) := by
    have := mul_le_mul_of_nonneg_left (neg_abs_le (util γ c₁)) hθ0
    have := mul_le_mul_of_nonneg_left (neg_abs_le (util γ c₂)) (sub_nonneg.mpr hθ1)
    have := abs_nonneg (util γ c₁); have := abs_nonneg (util γ c₂)
    nlinarith
  have hu : util γ (θ * c₁ + (1 - θ) * c₂) ≤ |util γ c₁| + |util γ c₂| := by
    set d := θ * c₁ + (1 - θ) * c₂ with hd
    have hdle : d ≤ max c₁ c₂ := by
      have := mul_le_mul_of_nonneg_left (le_max_left c₁ c₂) hθ0
      have := mul_le_mul_of_nonneg_left (le_max_right c₁ c₂) (sub_nonneg.mpr hθ1)
      rw [hd]; nlinarith
    have hd0 : 0 ≤ d := by
      have := mul_nonneg hθ0 hc₁; have := mul_nonneg (sub_nonneg.mpr hθ1) hc₂; linarith
    rcases lt_or_eq_of_le hd0 with hdpos | hdz
    · have hm := util_mono hγ hdpos hdle
      rcases le_total c₁ c₂ with h | h
      · rw [max_eq_right h] at hm; have := le_abs_self (util γ c₂)
        have := abs_nonneg (util γ c₁); linarith
      · rw [max_eq_left h] at hm; have := le_abs_self (util γ c₁)
        have := abs_nonneg (util γ c₂); linarith
    · by_cases hγ1 : 1 ≤ γ
      · obtain ⟨p1, p2⟩ := hpos hγ1
        exfalso
        have : 0 < d := by
          rw [hd]
          rcases lt_or_eq_of_le hθ0 with hθ | hθ
          · have := mul_pos hθ p1; have := mul_nonneg (sub_nonneg.mpr hθ1) hc₂; linarith
          · subst hθ; simp; exact p2
        linarith
      · push Not at hγ1
        rw [← hdz, util_zero_of_lt_one hγ1]
        positivity
  rw [abs_le]; exact ⟨hl, hu⟩

/-! ## Convex combinations of plans -/

/-- The convex combination `θ c₁ + (1 - θ) c₂` of two plans. -/
def combo (θ : ℝ) (c₁ c₂ : ℝ → Path → ℝ) : ℝ → Path → ℝ :=
  fun σ ω => θ * c₁ σ ω + (1 - θ) * c₂ σ ω

lemma isPlan_combo {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) {c₁ c₂ : ℝ → Path → ℝ} (h1 : IsPlan c₁)
    (h2 : IsPlan c₂) : IsPlan (combo θ c₁ c₂) := by
  refine ⟨(h1.meas.const_mul θ).add (h2.meas.const_mul (1 - θ)), fun σ ω => ?_,
    fun σ hσ ω ω' hn hn' hs => ?_⟩
  · unfold combo
    have := mul_nonneg hθ0 (h1.nonneg σ ω)
    have := mul_nonneg (sub_nonneg.mpr hθ1) (h2.nonneg σ ω)
    linarith
  · unfold combo
    rw [h1.adapted σ hσ ω ω' hn hn' hs, h2.adapted σ hσ ω ω' hn hn' hs]

/-- Wealth is affine in initial wealth and in the plan. -/
lemma wealth_combo (y : Bool → ℝ) (D : ℝ → ℝ) (a₁ a₂ θ : ℝ) (j : Bool)
    (c₁ c₂ : ℝ → Path → ℝ) (σ : ℝ) (ω : Path)
    (h1 : IntervalIntegrable (fun τ => exp (-D τ) * (y (state j τ ω) - c₁ τ ω)) volume 0 σ)
    (h2 : IntervalIntegrable (fun τ => exp (-D τ) * (y (state j τ ω) - c₂ τ ω)) volume 0 σ) :
    wealth y D (θ * a₁ + (1 - θ) * a₂) j (combo θ c₁ c₂) σ ω =
      θ * wealth y D a₁ j c₁ σ ω + (1 - θ) * wealth y D a₂ j c₂ σ ω := by
  unfold wealth
  have e : (fun τ => exp (-D τ) * (y (state j τ ω) - combo θ c₁ c₂ τ ω)) =
      fun τ => θ * (exp (-D τ) * (y (state j τ ω) - c₁ τ ω)) +
        (1 - θ) * (exp (-D τ) * (y (state j τ ω) - c₂ τ ω)) := by
    funext τ; unfold combo; ring
  rw [e, intervalIntegral.integral_add (h1.const_mul θ) (h2.const_mul (1 - θ)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  ring

namespace Primitives

variable (M : Primitives)

lemma intervalIntegrable_wealth_inf {j : Bool} {c : ℝ → Path → ℝ} {ω : Path} {σ : ℝ}
    (hI : IntervalIntegrable (fun τ => c τ ω) volume 0 σ) :
    IntervalIntegrable (fun τ => exp (-(fun s => M.rinf * s) τ) * (M.y (state j τ ω) - c τ ω))
      volume 0 σ := by
  have e : (fun τ => exp (-(fun s => M.rinf * s) τ) * (M.y (state j τ ω) - c τ ω)) =
      fun τ => exp (-(M.rinf * τ)) * M.y (state j τ ω) - exp (-(M.rinf * τ)) * c τ ω := by
    funext τ; ring
  rw [e]
  exact (M.intervalIntegrable_ey M.rinf j ω 0 σ).sub
    (hI.continuousOn_mul (by fun_prop : Continuous fun τ : ℝ => exp (-(M.rinf * τ))).continuousOn)

lemma feasibleInf_combo {a₁ a₂ θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) {j : Bool}
    {c₁ c₂ : ℝ → Path → ℝ} (h1 : M.FeasibleInf a₁ j c₁) (h2 : M.FeasibleInf a₂ j c₂) :
    M.FeasibleInf (θ * a₁ + (1 - θ) * a₂) j (combo θ c₁ c₂) := by
  filter_upwards [h1, h2] with ω hω1 hω2
  intro σ hσ
  obtain ⟨hI1, hw1⟩ := hω1 σ hσ
  obtain ⟨hI2, hw2⟩ := hω2 σ hσ
  refine ⟨?_, ?_⟩
  · have e : (fun τ => combo θ c₁ c₂ τ ω) = fun τ => θ * c₁ τ ω + (1 - θ) * c₂ τ ω := rfl
    rw [e]; exact (hI1.const_mul θ).add (hI2.const_mul (1 - θ))
  · rw [wealth_combo M.y _ a₁ a₂ θ j c₁ c₂ σ ω (M.intervalIntegrable_wealth_inf hI1)
      (M.intervalIntegrable_wealth_inf hI2)]
    have := mul_le_mul_of_nonneg_left hw1 hθ0
    have := mul_le_mul_of_nonneg_left hw2 (sub_nonneg.mpr hθ1)
    nlinarith

lemma measurable_run {c : ℝ → Path → ℝ} (hc : Measurable (Function.uncurry c)) :
    Measurable (M.run c) :=
  (measurable_fst.const_mul M.ρ).neg.exp.mul ((measurable_util M.γ).comp hc)

/-- Concavity of an objective of the form `∫ e^{-ρσ} u(c)` over a time window. -/
lemma run_combo {μ : Measure (ℝ × Path)} {c₁ c₂ : ℝ → Path → ℝ} {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hθ1 : θ ≤ 1) (hc₁ : IsPlan c₁) (hc₂ : IsPlan c₂) (hp1 : M.PosCons μ c₁)
    (hp2 : M.PosCons μ c₂) (hi1 : Integrable (M.run c₁) μ) (hi2 : Integrable (M.run c₂) μ) :
    M.PosCons μ (combo θ c₁ c₂) ∧ Integrable (M.run (combo θ c₁ c₂)) μ ∧
      θ * (∫ p, M.run c₁ p ∂μ) + (1 - θ) * (∫ p, M.run c₂ p ∂μ) ≤
        ∫ p, M.run (combo θ c₁ c₂) p ∂μ := by
  have hpos : ∀ᵐ p ∂μ, 1 ≤ M.γ → 0 < c₁ p.1 p.2 ∧ 0 < c₂ p.1 p.2 := by
    by_cases hγ : 1 ≤ M.γ
    · filter_upwards [hp1 hγ, hp2 hγ] with p h1 h2 using fun _ => ⟨h1, h2⟩
    · exact ae_of_all _ fun p h => absurd h hγ
  have hcp := isPlan_combo hθ0 hθ1 hc₁ hc₂
  refine ⟨fun hγ => ?_, ?_, ?_⟩
  · filter_upwards [hpos] with p hp
    obtain ⟨h1, h2⟩ := hp hγ
    unfold combo
    rcases lt_or_eq_of_le hθ0 with hθ | hθ
    · have := mul_pos hθ h1; have := mul_nonneg (sub_nonneg.mpr hθ1) h2.le; linarith
    · subst hθ; simp; exact h2
  · refine (hi1.abs.add hi2.abs).mono' (M.measurable_run hcp.meas).aestronglyMeasurable ?_
    filter_upwards [hpos] with p hp
    simp only [Pi.add_apply, Real.norm_eq_abs, run]
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (exp_pos _)]
    have := abs_util_combo_le M.hγ (hc₁.nonneg p.1 p.2) (hc₂.nonneg p.1 p.2) hp hθ0 hθ1
    have he := exp_pos (-(M.ρ * p.1))
    unfold combo
    nlinarith
  · rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hi1.const_mul θ)
      (hi2.const_mul (1 - θ))]
    refine integral_mono_ae ((hi1.const_mul θ).add (hi2.const_mul (1 - θ)))
      ((hi1.abs.add hi2.abs).mono' (M.measurable_run hcp.meas).aestronglyMeasurable ?_) ?_
    · filter_upwards [hpos] with p hp
      simp only [Pi.add_apply, Real.norm_eq_abs, run]
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (exp_pos _)]
      have := abs_util_combo_le M.hγ (hc₁.nonneg p.1 p.2) (hc₂.nonneg p.1 p.2) hp hθ0 hθ1
      have he := exp_pos (-(M.ρ * p.1))
      unfold combo
      nlinarith
    · filter_upwards [hpos] with p hp
      simp only [run]
      have := util_combo M.hγ (hc₁.nonneg p.1 p.2) (hc₂.nonneg p.1 p.2) hp hθ0 hθ1
      have he := exp_pos (-(M.ρ * p.1))
      unfold combo
      nlinarith

/-- The objective of the stationary problem is concave in the plan. -/
theorem objInf_combo {j : Bool} {c₁ c₂ : ℝ → Path → ℝ} {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hc₁ : IsPlan c₁) (hc₂ : IsPlan c₂) (h1 : M.objInf j c₁ ≠ ⊥) (h2 : M.objInf j c₂ ≠ ⊥) :
    M.objInf j (combo θ c₁ c₂) ≠ ⊥ ∧
      θ * (M.objInf j c₁).toReal + (1 - θ) * (M.objInf j c₂).toReal ≤
        (M.objInf j (combo θ c₁ c₂)).toReal := by
  classical
  have hd1 : M.PosCons (M.measInf j) c₁ ∧ Integrable (M.run c₁) (M.measInf j) := by
    unfold objInf at h1
    split_ifs at h1 with h
    · exact h
    · exact absurd rfl h1
  have hd2 : M.PosCons (M.measInf j) c₂ ∧ Integrable (M.run c₂) (M.measInf j) := by
    unfold objInf at h2
    split_ifs at h2 with h
    · exact h
    · exact absurd rfl h2
  obtain ⟨hp, hi, hle⟩ := M.run_combo hθ0 hθ1 hc₁ hc₂ hd1.1 hd2.1 hd1.2 hd2.2
  have e1 : M.objInf j c₁ = ((∫ p, M.run c₁ p ∂(M.measInf j) : ℝ) : EReal) := by
    unfold objInf; rw [ite_eq_left hd1]
  have e2 : M.objInf j c₂ = ((∫ p, M.run c₂ p ∂(M.measInf j) : ℝ) : EReal) := by
    unfold objInf; rw [ite_eq_left hd2]
  have e3 : M.objInf j (combo θ c₁ c₂) =
      ((∫ p, M.run (combo θ c₁ c₂) p ∂(M.measInf j) : ℝ) : EReal) := by
    unfold objInf; rw [ite_eq_left ⟨hp, hi⟩]
  refine ⟨by rw [e3]; exact EReal.coe_ne_bot _, ?_⟩
  rw [e1, e2, e3, EReal.toReal_coe, EReal.toReal_coe, EReal.toReal_coe]
  exact hle

/-- Nearly optimal plans of the stationary problem. -/
lemma exists_near_opt_inf (j : Bool) {b ε : ℝ} (hb : M.abar ≤ b) (hε : 0 < ε) :
    ∃ c, IsPlan c ∧ M.FeasibleInf b j c ∧ M.objInf j c ≠ ⊥ ∧
      (M.vinf j b).toReal - ε < (M.objInf j c).toReal := by
  have hvb := M.vinf_ne_bot j hb
  have hvt := M.vinf_ne_top j b
  have hlt : (((M.vinf j b).toReal - ε : ℝ) : EReal) < M.vinf j b := by
    calc (((M.vinf j b).toReal - ε : ℝ) : EReal) < (((M.vinf j b).toReal : ℝ) : EReal) :=
          EReal.coe_lt_coe_iff.mpr (by linarith)
      _ = M.vinf j b := EReal.coe_toReal hvt hvb
  have hlt' := hlt
  unfold vinf at hlt'
  rw [lt_iSup_iff] at hlt'
  obtain ⟨c, hc'⟩ := hlt'
  rw [lt_iSup_iff] at hc'
  obtain ⟨⟨hplan, hfeas⟩, hobj⟩ := hc'
  have hobj_le : M.objInf j c ≤ M.vinf j b := by
    unfold vinf
    exact le_iSup₂_of_le (f := fun (c : ℝ → Path → ℝ) (_ : IsPlan c ∧ M.FeasibleInf b j c) =>
      M.objInf j c) c ⟨hplan, hfeas⟩ le_rfl
  have hobj_bot : M.objInf j c ≠ ⊥ := ne_bot_of_gt hobj
  have hobj_top : M.objInf j c ≠ ⊤ := ne_top_of_le_ne_top hvt hobj_le
  refine ⟨c, hplan, hfeas, hobj_bot, ?_⟩
  rw [← EReal.coe_toReal hobj_top hobj_bot] at hobj
  exact EReal.coe_lt_coe_iff.mp hobj

lemma objInf_le_vinf {j : Bool} {b : ℝ} {c : ℝ → Path → ℝ} (hc : IsPlan c)
    (hf : M.FeasibleInf b j c) : M.objInf j c ≤ M.vinf j b := by
  unfold vinf
  exact le_iSup₂_of_le (f := fun (c : ℝ → Path → ℝ) (_ : IsPlan c ∧ M.FeasibleInf b j c) =>
    M.objInf j c) c ⟨hc, hf⟩ le_rfl

/-- **The stationary value is concave in wealth.** -/
theorem vinf_concave (j : Bool) {a₁ a₂ θ : ℝ} (ha₁ : M.abar ≤ a₁) (ha₂ : M.abar ≤ a₂)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    θ * (M.vinf j a₁).toReal + (1 - θ) * (M.vinf j a₂).toReal ≤
      (M.vinf j (θ * a₁ + (1 - θ) * a₂)).toReal := by
  have ha : M.abar ≤ θ * a₁ + (1 - θ) * a₂ := by
    have := mul_le_mul_of_nonneg_left ha₁ hθ0
    have := mul_le_mul_of_nonneg_left ha₂ (sub_nonneg.mpr hθ1)
    nlinarith
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  obtain ⟨c₁, hP1, hF1, hB1, hO1⟩ := M.exists_near_opt_inf j ha₁ hε
  obtain ⟨c₂, hP2, hF2, hB2, hO2⟩ := M.exists_near_opt_inf j ha₂ hε
  obtain ⟨hB, hle⟩ := M.objInf_combo hθ0 hθ1 hP1 hP2 hB1 hB2
  have hF := M.feasibleInf_combo hθ0 hθ1 hF1 hF2
  have hv := M.objInf_le_vinf (isPlan_combo hθ0 hθ1 hP1 hP2) hF
  have hv' : (M.objInf j (combo θ c₁ c₂)).toReal ≤ (M.vinf j (θ * a₁ + (1 - θ) * a₂)).toReal :=
    EReal.toReal_le_toReal hv hB (M.vinf_ne_top j _)
  have h1 := mul_le_mul_of_nonneg_left hO1.le hθ0
  have h2 := mul_le_mul_of_nonneg_left hO2.le (sub_nonneg.mpr hθ1)
  nlinarith

/-- The terminal value `v∞` is concave on `[a̲, ∞)`. -/
theorem termF_concaveOn (i : Bool) : ConcaveOn ℝ (Ici M.abar) (M.termF i) := by
  refine ⟨convex_Ici _, fun x hx y hy a b ha hb hab => ?_⟩
  simp only [smul_eq_mul]
  have hb' : b = 1 - a := by linarith
  subst hb'
  exact M.vinf_concave i hx hy ha (by linarith)

end Primitives

end MFG.Household
