import MFGExistence.Population

/-!
# Proposition 11 (i): concavity of the value function, and the Benveniste–Scheinkman lemma

Part (i) of Proposition 11 begins: "Concavity and monotonicity follow because the set of feasible
plans is convex and increasing in initial wealth, the objective is concave, and wealth (2) is
affine in initial wealth and the plan." Monotonicity is `v_mono` (FiniteValue.lean). This file
proves concavity:

* `obj_combo`: a convex combination of feasible plans from `a₁` and `a₂` is feasible from the
  convex combination of the two wealth levels, and its objective is at least the convex
  combination of the two objectives;
* `v_concave`: for every date `t ∈ [0, T]`, `a ↦ v_j(a, t)` is concave on `[a̲, ∞)`.

It also proves the lemma that the proof of Proposition 11 (i) cites for differentiability
(Benveniste and Scheinkman, 1979): a concave function with a differentiable minorant that touches
it at an interior point is differentiable there (`hasDerivAt_of_concave_minorant`).
-/

namespace MFG.Household

open MeasureTheory ProbabilityTheory Set Real Filter Topology

/-! ## The Benveniste–Scheinkman lemma -/

/-- **A concave function with a differentiable minorant.** If `f` is concave on a neighbourhood
of `x₀`, `g ≤ f` near `x₀`, `g(x₀) = f(x₀)`, and `g` has derivative `g'` at `x₀`, then `f` has
derivative `g'` at `x₀`: the slopes of `f` at `x₀` are squeezed between slopes of `g`. -/
theorem hasDerivAt_of_concave_minorant {f g : ℝ → ℝ} {s : Set ℝ} {x₀ g' : ℝ}
    (hf : ConcaveOn ℝ s f) (hs : s ∈ 𝓝 x₀) (hgf : ∀ᶠ y in 𝓝 x₀, g y ≤ f y)
    (heq : g x₀ = f x₀) (hg : HasDerivAt g g' x₀) : HasDerivAt f g' x₀ := by
  rw [hasDerivAt_iff_tendsto_slope] at hg ⊢
  -- the reflection `y ↦ 2 x₀ - y` maps punctured neighbourhoods of `x₀` to themselves
  have hrc : Continuous fun y : ℝ => 2 * x₀ - y := continuous_const.sub continuous_id
  have hrefl : Tendsto (fun y : ℝ => 2 * x₀ - y) (𝓝[≠] x₀) (𝓝[≠] x₀) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have := hrc.tendsto x₀
      rw [show 2 * x₀ - x₀ = x₀ by ring] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with y hy
      simp only [mem_compl_iff, mem_singleton_iff] at hy ⊢
      intro h; exact hy (by linarith)
  have hg2 : Tendsto (fun y => slope g x₀ (2 * x₀ - y)) (𝓝[≠] x₀) (𝓝 g') := hg.comp hrefl
  have hlo : Tendsto (fun y => min (slope g x₀ y) (slope g x₀ (2 * x₀ - y))) (𝓝[≠] x₀)
      (𝓝 g') := by
    have := hg.min hg2; rwa [min_self] at this
  have hhi : Tendsto (fun y => max (slope g x₀ y) (slope g x₀ (2 * x₀ - y))) (𝓝[≠] x₀)
      (𝓝 g') := by
    have := hg.max hg2; rwa [max_self] at this
  -- near `x₀`, both `y` and its reflection lie in `s` and above the minorant
  have hU : {y | y ∈ s ∧ g y ≤ f y} ∈ 𝓝 x₀ := Filter.inter_mem hs hgf
  have hU2 : {y | 2 * x₀ - y ∈ s ∧ g (2 * x₀ - y) ≤ f (2 * x₀ - y)} ∈ 𝓝 x₀ := by
    have := hrc.tendsto x₀
    rw [show 2 * x₀ - x₀ = x₀ by ring] at this
    exact this hU
  have hev : ∀ᶠ y in 𝓝[≠] x₀, (y ∈ s ∧ g y ≤ f y) ∧
      (2 * x₀ - y ∈ s ∧ g (2 * x₀ - y) ≤ f (2 * x₀ - y)) ∧ y ≠ x₀ := by
    filter_upwards [nhdsWithin_le_nhds hU, nhdsWithin_le_nhds hU2, self_mem_nhdsWithin]
      with y h1 h2 h3
    exact ⟨h1, h2, h3⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [hev] with y ⟨⟨hys, hgy⟩, ⟨hzs, hgz⟩, hyx⟩
    rw [slope_def_field, slope_def_field, slope_def_field]
    rcases lt_or_gt_of_ne hyx with hlt | hgt
    · -- `y < x₀`: the reflected slope of `g` is below the slope of `f`
      have hz : x₀ < 2 * x₀ - y := by linarith
      have hcc := hf.slope_anti_adjacent hys hzs hlt hz
      have h1 : (g (2 * x₀ - y) - g x₀) / (2 * x₀ - y - x₀) ≤
          (f (2 * x₀ - y) - f x₀) / (2 * x₀ - y - x₀) :=
        div_le_div_of_nonneg_right (by linarith) (by linarith)
      have e : (f y - f x₀) / (y - x₀) = (f x₀ - f y) / (x₀ - y) := by
        rw [← neg_sub (f x₀) (f y), ← neg_sub x₀ y, neg_div_neg_eq]
      rw [e]
      exact le_trans (min_le_right _ _) (le_trans h1 hcc)
    · -- `y > x₀`: the slope of `g` is below the slope of `f`
      have h1 : (g y - g x₀) / (y - x₀) ≤ (f y - f x₀) / (y - x₀) :=
        div_le_div_of_nonneg_right (by linarith) (by linarith)
      exact le_trans (min_le_left _ _) h1
  · filter_upwards [hev] with y ⟨⟨hys, hgy⟩, ⟨hzs, hgz⟩, hyx⟩
    rw [slope_def_field, slope_def_field, slope_def_field]
    rcases lt_or_gt_of_ne hyx with hlt | hgt
    · -- `y < x₀`: the slope of `f` is below the slope of `g`
      have e : (f y - f x₀) / (y - x₀) = (f x₀ - f y) / (x₀ - y) := by
        rw [← neg_sub (f x₀) (f y), ← neg_sub x₀ y, neg_div_neg_eq]
      have e' : (g y - g x₀) / (y - x₀) = (g x₀ - g y) / (x₀ - y) := by
        rw [← neg_sub (g x₀) (g y), ← neg_sub x₀ y, neg_div_neg_eq]
      have h1 : (f x₀ - f y) / (x₀ - y) ≤ (g x₀ - g y) / (x₀ - y) :=
        div_le_div_of_nonneg_right (by linarith) (by linarith)
      rw [e, ← e'] at *
      exact le_trans (by rw [e]; exact h1) (le_max_left _ _)
    · -- `y > x₀`: concavity and the reflected slope of `g`
      have hz : 2 * x₀ - y < x₀ := by linarith
      have hcc := hf.slope_anti_adjacent hzs hys hz hgt
      have h1 : (f x₀ - f (2 * x₀ - y)) / (x₀ - (2 * x₀ - y)) ≤
          (g x₀ - g (2 * x₀ - y)) / (x₀ - (2 * x₀ - y)) :=
        div_le_div_of_nonneg_right (by linarith) (by linarith)
      have e : (g (2 * x₀ - y) - g x₀) / (2 * x₀ - y - x₀) =
          (g x₀ - g (2 * x₀ - y)) / (x₀ - (2 * x₀ - y)) := by
        rw [← neg_sub (g x₀) (g (2 * x₀ - y)), ← neg_sub x₀ (2 * x₀ - y), neg_div_neg_eq]
      rw [e]
      exact le_trans (le_trans hcc h1) (le_max_right _ _)

namespace Model

variable (M : Model)

/-! ## Convex combinations of plans of the household problem -/

/-- The integrand of wealth (2) is integrable on `[0, σ]` for `σ ∈ [0, H]` when consumption is
integrable on `[0, H]`. -/
lemma intervalIntegrable_wealth_t {t σ H : ℝ} {j : Bool} {c : ℝ → Path → ℝ} {ω : Path}
    (hσ : σ ∈ Icc 0 H) (hI : IntervalIntegrable (fun τ => c τ ω) volume 0 H) :
    IntervalIntegrable (fun τ => exp (-M.Dt t τ) * (M.y (state j τ ω) - c τ ω)) volume 0 σ := by
  have hI' : IntervalIntegrable (fun τ => c τ ω) volume 0 σ := by
    refine hI.mono_set ?_
    rw [uIcc_of_le hσ.1, uIcc_of_le (hσ.1.trans hσ.2)]
    exact Icc_subset_Icc le_rfl hσ.2
  have e : (fun τ => exp (-M.Dt t τ) * (M.y (state j τ ω) - c τ ω)) =
      fun τ => exp (-M.Dt t τ) * M.y (state j τ ω) - exp (-M.Dt t τ) * c τ ω := by
    funext τ; ring
  rw [e]
  exact (M.intervalIntegrable_ey_t t j ω 0 σ).sub
    (hI'.continuousOn_mul (M.continuous_Dt t).neg.rexp.continuousOn)

/-- A convex combination of feasible plans is feasible from the convex combination of the
initial wealth levels. -/
lemma feasible_combo {t a₁ a₂ θ : ℝ} (ht : t ≤ M.T) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) {j : Bool}
    {c₁ c₂ : ℝ → Path → ℝ} (hf₁ : M.Feasible t a₁ j c₁) (hf₂ : M.Feasible t a₂ j c₂) :
    M.Feasible t (θ * a₁ + (1 - θ) * a₂) j (combo θ c₁ c₂) ∧
      ∀ᵐ ω ∂(M.P j), wealth M.y (M.Dt t) (θ * a₁ + (1 - θ) * a₂) j (combo θ c₁ c₂) (M.T - t) ω =
        θ * wealth M.y (M.Dt t) a₁ j c₁ (M.T - t) ω +
          (1 - θ) * wealth M.y (M.Dt t) a₂ j c₂ (M.T - t) ω := by
  have key : ∀ᵐ ω ∂(M.P j), IntervalIntegrable (fun τ => combo θ c₁ c₂ τ ω) volume 0 (M.T - t) ∧
      ∀ σ ∈ Icc 0 (M.T - t),
        wealth M.y (M.Dt t) (θ * a₁ + (1 - θ) * a₂) j (combo θ c₁ c₂) σ ω =
          θ * wealth M.y (M.Dt t) a₁ j c₁ σ ω + (1 - θ) * wealth M.y (M.Dt t) a₂ j c₂ σ ω ∧
        M.abar ≤ wealth M.y (M.Dt t) a₁ j c₁ σ ω ∧ M.abar ≤ wealth M.y (M.Dt t) a₂ j c₂ σ ω := by
    filter_upwards [hf₁, hf₂] with ω ⟨hI1, hw1⟩ ⟨hI2, hw2⟩
    refine ⟨(hI1.const_mul θ).add (hI2.const_mul (1 - θ)), fun σ hσ => ⟨?_, hw1 σ hσ, hw2 σ hσ⟩⟩
    exact wealth_combo M.y (M.Dt t) a₁ a₂ θ j c₁ c₂ σ ω
      (M.intervalIntegrable_wealth_t hσ hI1) (M.intervalIntegrable_wealth_t hσ hI2)
  refine ⟨?_, ?_⟩
  · filter_upwards [key] with ω ⟨hI, hw⟩
    refine ⟨hI, fun σ hσ => ?_⟩
    obtain ⟨e, h1, h2⟩ := hw σ hσ
    rw [e]
    have := mul_le_mul_of_nonneg_left h1 hθ0
    have := mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr hθ1)
    nlinarith
  · filter_upwards [key] with ω ⟨_, hw⟩
    exact (hw (M.T - t) ⟨sub_nonneg.mpr ht, le_rfl⟩).1

/-- **The objective is concave in the plan.** The convex combination of two feasible plans with
finite objectives has a finite objective, at least the convex combination of the two. -/
theorem obj_combo {t a₁ a₂ θ : ℝ} (ht : t ∈ Icc 0 M.T) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) {j : Bool}
    {c₁ c₂ : ℝ → Path → ℝ} (hc₁ : IsPlan c₁) (hc₂ : IsPlan c₂) (hf₁ : M.Feasible t a₁ j c₁)
    (hf₂ : M.Feasible t a₂ j c₂) (h₁ : M.obj t a₁ j c₁ ≠ ⊥) (h₂ : M.obj t a₂ j c₂ ≠ ⊥) :
    M.obj t (θ * a₁ + (1 - θ) * a₂) j (combo θ c₁ c₂) ≠ ⊥ ∧
      θ * (M.obj t a₁ j c₁).toReal + (1 - θ) * (M.obj t a₂ j c₂).toReal ≤
        (M.obj t (θ * a₁ + (1 - θ) * a₂) j (combo θ c₁ c₂)).toReal := by
  obtain ⟨hp1, hi1, ht1⟩ := M.obj_ne_bot h₁
  obtain ⟨hp2, hi2, ht2⟩ := M.obj_ne_bot h₂
  obtain ⟨hp, hi, hle⟩ := M.toPrimitives.run_combo hθ0 hθ1 hc₁ hc₂ hp1 hp2 hi1 hi2
  have hcP := isPlan_combo hθ0 hθ1 hc₁ hc₂
  have hwe := (M.feasible_combo ht.2 hθ0 hθ1 hf₁ hf₂).2
  have hH : M.T - t ∈ Icc 0 (M.T - t) := ⟨sub_nonneg.mpr ht.2, le_rfl⟩
  -- the terminal value is concave and monotone in terminal wealth
  have hterm : ∀ᵐ ω ∂(M.P j), θ * M.term t a₁ j c₁ ω + (1 - θ) * M.term t a₂ j c₂ ω ≤
      M.term t (θ * a₁ + (1 - θ) * a₂) j (combo θ c₁ c₂) ω ∧
      |M.term t (θ * a₁ + (1 - θ) * a₂) j (combo θ c₁ c₂) ω| ≤
        |M.term t a₁ j c₁ ω| + |M.term t a₂ j c₂ ω| := by
    filter_upwards [hf₁, hf₂, hwe] with ω ⟨_, hw1⟩ ⟨_, hw2⟩ he
    have w1 := hw1 _ hH
    have w2 := hw2 _ hH
    rw [M.term_eq, M.term_eq, M.term_eq, he]
    set i := state j (M.T - t) ω
    set x₁ := wealth M.y (M.Dt t) a₁ j c₁ (M.T - t) ω
    set x₂ := wealth M.y (M.Dt t) a₂ j c₂ (M.T - t) ω
    have hconc := (M.termF_concaveOn i).2 (mem_Ici.mpr w1) (mem_Ici.mpr w2) hθ0
      (sub_nonneg.mpr hθ1) (by ring)
    simp only [smul_eq_mul] at hconc
    refine ⟨hconc, ?_⟩
    have hmin : min x₁ x₂ ≤ θ * x₁ + (1 - θ) * x₂ := by
      have := mul_le_mul_of_nonneg_left (min_le_left x₁ x₂) hθ0
      have := mul_le_mul_of_nonneg_left (min_le_right x₁ x₂) (sub_nonneg.mpr hθ1)
      nlinarith
    have hmax : θ * x₁ + (1 - θ) * x₂ ≤ max x₁ x₂ := by
      have := mul_le_mul_of_nonneg_left (le_max_left x₁ x₂) hθ0
      have := mul_le_mul_of_nonneg_left (le_max_right x₁ x₂) (sub_nonneg.mpr hθ1)
      nlinarith
    have hlo := M.termF_mono i (le_min w1 w2) hmin
    have hhi := M.termF_mono i (le_trans (le_min w1 w2) hmin) hmax
    have a1 := neg_abs_le (M.termF i x₁); have a2 := neg_abs_le (M.termF i x₂)
    have b1 := le_abs_self (M.termF i x₁); have b2 := le_abs_self (M.termF i x₂)
    have c1 := abs_nonneg (M.termF i x₁); have c2 := abs_nonneg (M.termF i x₂)
    rw [abs_le]
    rcases le_total x₁ x₂ with h | h
    · rw [min_eq_left h] at hlo; rw [max_eq_right h] at hhi
      constructor <;> linarith
    · rw [min_eq_right h] at hlo; rw [max_eq_left h] at hhi
      constructor <;> linarith
  have htc : Integrable (M.term t (θ * a₁ + (1 - θ) * a₂) j (combo θ c₁ c₂)) (M.P j) :=
    (ht1.abs.add ht2.abs).mono' (M.measurable_term t _ j hcP.meas).aestronglyMeasurable
      (hterm.mono fun ω hω => by rw [Real.norm_eq_abs]; exact hω.2)
  rw [M.obj_eq hp1 hi1 ht1, M.obj_eq hp2 hi2 ht2, M.obj_eq hp hi htc]
  refine ⟨EReal.coe_ne_bot _, ?_⟩
  rw [EReal.toReal_coe, EReal.toReal_coe, EReal.toReal_coe]
  have hI := integral_mono_ae ((ht1.const_mul θ).add (ht2.const_mul (1 - θ))) htc
    (hterm.mono fun ω hω => hω.1)
  simp only [Pi.add_apply] at hI
  rw [integral_add (ht1.const_mul θ) (ht2.const_mul (1 - θ)), integral_const_mul,
    integral_const_mul] at hI
  have he := exp_pos (-(M.ρ * (M.T - t)))
  have := mul_le_mul_of_nonneg_left hI he.le
  nlinarith

/-- **Proposition 11 (i), concavity.** For every date `t ∈ [0, T]`, the value `v_j(·, t)` is
concave on `[a̲, ∞)` (it is finite there, `step1`). -/
theorem v_concave (j : Bool) {t : ℝ} (ht : t ∈ Icc 0 M.T) :
    ConcaveOn ℝ (Ici M.abar) (fun a => (M.v j a t).toReal) := by
  refine ⟨convex_Ici _, fun x hx y hy θ η hθ hη hθη => ?_⟩
  simp only [smul_eq_mul]
  have hη' : η = 1 - θ := by linarith
  subst hη'
  have hθ1 : θ ≤ 1 := by linarith
  have hxy : M.abar ≤ θ * x + (1 - θ) * y := by
    have := mul_le_mul_of_nonneg_left (mem_Ici.mp hx) hθ
    have := mul_le_mul_of_nonneg_left (mem_Ici.mp hy) hη
    nlinarith
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  obtain ⟨c₁, hP1, hF1, hB1, hO1⟩ := M.exists_near_opt j (mem_Ici.mp hx) ht hε
  obtain ⟨c₂, hP2, hF2, hB2, hO2⟩ := M.exists_near_opt j (mem_Ici.mp hy) ht hε
  obtain ⟨hB, hle⟩ := M.obj_combo ht hθ hθ1 hP1 hP2 hF1 hF2 hB1 hB2
  have hF := (M.feasible_combo ht.2 hθ hθ1 hF1 hF2).1
  have hv := M.obj_le_v (isPlan_combo hθ hθ1 hP1 hP2) hF
  have hv' := EReal.toReal_le_toReal hv hB (M.step1.1 j _ t hxy ht).2
  have h1 := mul_le_mul_of_nonneg_left hO1.le hθ
  have h2 := mul_le_mul_of_nonneg_left hO2.le hη
  nlinarith

end Model

end MFG.Household
