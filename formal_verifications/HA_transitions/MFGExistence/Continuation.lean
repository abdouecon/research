import MFGExistence.Step4
import MFGExistence.Markov

/-!
# Wealth after a date, continuation values, and nearly optimal plans

Tools for Step 3 of the proof of Lemma 25 (dynamic programming):

* `wealth_split`: wealth at `h + σ` from date `t` is wealth at `σ` from date `t + h`, started
  from wealth at `h`, along the path after `h`;
* `wealth_congr`: wealth at `σ` depends only on the history up to `σ`;
* `integrable_contVal`: the value at `t + h` along the paths of a plan that keeps wealth above the
  limit on `[t, t + h]` is integrable, so the right side of (18) is well defined;
* `exists_near_opt`: nearly optimal plans.
-/

namespace MFG.Household

open MeasureTheory ProbabilityTheory Set Real Filter Topology
open scoped ENNReal

/-- Wealth at `σ` depends only on the history up to `σ`. -/
lemma wealth_congr (y : Bool → ℝ) (D : ℝ → ℝ) (a : ℝ) (j : Bool) {c : ℝ → Path → ℝ}
    (hc : IsPlan c) {σ : ℝ} (hσ : 0 ≤ σ) {ω ω' : Path} (hn : Nice ω) (hn' : Nice ω')
    (hs : SameHist σ ω ω') : wealth y D a j c σ ω = wealth y D a j c σ ω' := by
  unfold wealth
  congr 2
  refine intervalIntegral.integral_congr fun τ hτ => ?_
  rw [uIcc_of_le hσ] at hτ
  have h' := sameHist_mono hs hτ.2
  rw [hc.adapted τ hτ.1 ω ω' hn hn' h', state_eq_of_sameHist hs hτ]

namespace Model

variable (M : Model)

lemma Dt_add (t h τ : ℝ) : M.Dt t (h + τ) = M.Dt t h + M.Dt (t + h) τ := by
  unfold Dt; rw [show t + (h + τ) = t + h + τ by ring]; ring

lemma continuous_Dt (t : ℝ) : Continuous (M.Dt t) := by
  unfold Dt; exact (M.continuous_R.comp (continuous_const.add continuous_id)).sub continuous_const

lemma intervalIntegrable_ey_t (t : ℝ) (j : Bool) (ω : Path) (u w : ℝ) :
    IntervalIntegrable (fun τ => exp (-M.Dt t τ) * M.y (state j τ ω)) volume u w := by
  have hy : IntervalIntegrable (fun τ => M.y (state j τ ω)) volume u w := by
    refine (intervalIntegrable_const (c := M.y true)).mono_fun
      (M.measurable_y_state j ω).aestronglyMeasurable (ae_of_all _ fun τ => ?_)
    simp only [Real.norm_eq_abs]
    rw [abs_of_nonneg (M.y_nonneg _), abs_of_nonneg (M.y_nonneg _)]
    exact M.y_le _
  exact hy.continuousOn_mul (M.continuous_Dt t).neg.rexp.continuousOn

/-- **Wealth after `h`.** Wealth at `h + σ` from date `t` is wealth at `σ` from date `t + h`,
started from wealth at `h`, along a path `ω''` with the income states and the consumption of `ω`
after `h`. -/
lemma wealth_split {t a h σ : ℝ} (hh : 0 ≤ h) (hσ : 0 ≤ σ) {j i : Bool} {c c' : ℝ → Path → ℝ}
    {ω ω'' : Path} (hI : IntervalIntegrable (fun s => c s ω) volume 0 (h + σ))
    (hst : ∀ τ ∈ Ioc 0 σ, state j (h + τ) ω = state i τ ω'')
    (hcc : ∀ τ ∈ Ioc 0 σ, c (h + τ) ω = c' τ ω'') :
    wealth M.y (M.Dt t) a j c (h + σ) ω =
      wealth M.y (M.Dt (t + h)) (wealth M.y (M.Dt t) a j c h ω) i c' σ ω'' := by
  have hE : Continuous fun s => exp (-M.Dt t s) := (M.continuous_Dt t).neg.rexp
  have e : (fun s => exp (-M.Dt t s) * (M.y (state j s ω) - c s ω)) =
      fun s => exp (-M.Dt t s) * M.y (state j s ω) - exp (-M.Dt t s) * c s ω := by
    funext s; ring
  have hfI : IntervalIntegrable (fun s => exp (-M.Dt t s) * (M.y (state j s ω) - c s ω))
      volume 0 (h + σ) := by
    rw [e]
    exact (M.intervalIntegrable_ey_t t j ω 0 (h + σ)).sub (hI.continuousOn_mul hE.continuousOn)
  have hsub : uIcc 0 h ⊆ uIcc 0 (h + σ) := by
    rw [uIcc_of_le hh, uIcc_of_le (by linarith)]; exact Icc_subset_Icc le_rfl (by linarith)
  have hsub' : uIcc h (h + σ) ⊆ uIcc 0 (h + σ) := by
    rw [uIcc_of_le (by linarith : h ≤ h + σ), uIcc_of_le (by linarith)]
    exact Icc_subset_Icc hh le_rfl
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (hfI.mono_set hsub)
    (hfI.mono_set hsub')
  have hshift : ∫ s in h..(h + σ), exp (-M.Dt t s) * (M.y (state j s ω) - c s ω) =
      exp (-M.Dt t h) * ∫ τ in (0:ℝ)..σ,
        exp (-M.Dt (t + h) τ) * (M.y (state i τ ω'') - c' τ ω'') := by
    have := intervalIntegral.integral_comp_add_left
      (fun s => exp (-M.Dt t s) * (M.y (state j s ω) - c s ω)) h (a := 0) (b := σ)
    rw [add_zero] at this
    rw [← this, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun τ hτ => ?_)
    rw [uIoc_of_le hσ] at hτ
    rw [hst τ hτ, hcc τ hτ, M.Dt_add, neg_add, exp_add]
    ring
  unfold wealth
  rw [← hsplit, hshift, M.Dt_add, exp_add]
  have e1 : exp (M.Dt t h) * exp (-M.Dt t h) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
  linear_combination (exp (M.Dt (t + h) σ) *
    ∫ τ in (0:ℝ)..σ, exp (-M.Dt (t + h) τ) * (M.y (state i τ ω'') - c' τ ω'')) * e1

/-- Below the limit there is no feasible plan. -/
lemma v_eq_bot_of_lt (j : Bool) {a t : ℝ} (ht : t ≤ M.T) (ha : a < M.abar) : M.v j a t = ⊥ := by
  refine le_antisymm (iSup₂_le fun c ⟨_, hf⟩ => ?_) bot_le
  exfalso
  have h0 : ∀ᵐ ω ∂(M.P j), M.abar ≤ wealth M.y (M.Dt t) a j c 0 ω :=
    hf.mono fun ω hω => hω.2 0 ⟨le_rfl, sub_nonneg.mpr ht⟩
  have : ∀ ω, wealth M.y (M.Dt t) a j c 0 ω = a := by
    intro ω; simp [wealth, Dt]
  simp only [this] at h0
  have hne : (M.P j) {ω : Path | M.abar ≤ a}ᶜ = 0 := h0
  rw [show {ω : Path | M.abar ≤ a} = ∅ from by ext; simp [not_le.mpr ha], compl_empty,
    measure_univ] at hne
  exact one_ne_zero hne

/-- The value at a date as a real function of the state. -/
noncomputable def valF (s : ℝ) (i : Bool) (b : ℝ) : ℝ := (M.v i b s).toReal

lemma continuousOn_valF {s : ℝ} (hs : s ∈ Icc 0 M.T) (i : Bool) :
    ContinuousOn (M.valF s i) (Ici M.abar) := by
  obtain ⟨hmono, L, hL0, hL⟩ := M.step2
  obtain ⟨hfin, -⟩ := M.step1
  rw [Metric.continuousOn_iff]
  intro b hb ε hε
  refine ⟨ε / (L + 1), by positivity, fun b' hb' hd => ?_⟩
  rw [Real.dist_eq] at hd ⊢
  have hmono' : ∀ x x', M.abar ≤ x → x ≤ x' → M.valF s i x ≤ M.valF s i x' := fun x x' hx hxx =>
    EReal.toReal_le_toReal (hmono i x x' s hx hxx hs) (hfin i x s hx hs).1
      (hfin i x' s (le_trans hx hxx) hs).2
  have hlip : |M.valF s i b' - M.valF s i b| ≤ L * |b' - b| := by
    rcases le_total b b' with h | h
    · rw [abs_of_nonneg (by linarith : 0 ≤ b' - b),
        abs_of_nonneg (by linarith [hmono' b b' hb h])]
      exact hL i b b' s hb h hs
    · rw [abs_of_nonpos (by linarith : b' - b ≤ 0),
        abs_of_nonpos (by linarith [hmono' b' b hb' h])]
      have := hL i b' b s hb' h hs
      unfold valF at *; linarith
  calc |M.valF s i b' - M.valF s i b| ≤ L * |b' - b| := hlip
    _ ≤ L * (ε / (L + 1)) := mul_le_mul_of_nonneg_left hd.le hL0
    _ < ε := by rw [mul_div_assoc', div_lt_iff₀ (by linarith)]; nlinarith

lemma measurable_valF {s : ℝ} (hs : s ∈ Icc 0 M.T) :
    Measurable fun p : Bool × ℝ => M.valF s p.1 p.2 := by
  have hi : ∀ i, Measurable (M.valF s i) := by
    intro i
    classical
    have he : M.valF s i = (Ici M.abar).piecewise (M.valF s i) (fun _ => 0) := by
      funext b
      by_cases hb : b ∈ Ici M.abar
      · simp [Set.piecewise, hb]
      · simp only [Set.piecewise, hb, ite_false]
        simp [valF, M.v_eq_bot_of_lt i hs.2 (not_le.mp hb)]
    rw [he]
    exact (M.continuousOn_valF hs i).measurable_piecewise continuousOn_const measurableSet_Ici
  exact measurable_from_prod_countable_right fun i => hi i

lemma contVal_eq_valF (j : Bool) (a t h : ℝ) (c : ℝ → Path → ℝ) (ω : Path) :
    M.contVal j a t h c ω = M.valF (t + h) (state j h ω) (wealth M.y (M.Dt t) a j c h ω) := rfl

lemma measurable_contVal {j : Bool} {a t h : ℝ} {c : ℝ → Path → ℝ} (hth : t + h ∈ Icc 0 M.T)
    (hc : Measurable (Function.uncurry c)) : Measurable (M.contVal j a t h c) := by
  have := (M.measurable_valF hth).comp ((measurable_state_path j h).prodMk
    (M.measurable_wealth_at t a h j hc))
  exact this

/-- **The right side of (18) is well defined.** For a plan that keeps wealth above the limit on
`[t, t + h]`, the value at `t + h` is bounded along almost every path, hence integrable. -/
lemma integrable_contVal {j : Bool} {a t h : ℝ} {c : ℝ → Path → ℝ} (ht : t ∈ Icc 0 M.T)
    (hh : 0 ≤ h) (hth : t + h ≤ M.T) (hc : IsPlan c) (hf : M.FeasibleOn t h a j c) :
    Integrable (M.contVal j a t h c) (M.P j) := by
  obtain ⟨hfin, C, ϑ, hC, hϑ0, -, hgrow⟩ := M.step1
  have hth' : t + h ∈ Icc 0 M.T := ⟨by linarith [ht.1], hth⟩
  set B := C * (1 + (exp (M.rhat * M.T) * ((a - M.abar) + M.K1)) ^ ϑ) with hB
  refine (integrable_const B).mono' (M.measurable_contVal hth' hc.meas).aestronglyMeasurable ?_
  filter_upwards [hf] with ω ⟨hI, hw⟩
  have hW := hw h ⟨hh, le_rfl⟩
  have hbud := M.budget_h ht hh hth (a := a) (j := j) hI
  have hDc : 0 ≤ ∫ τ in (0:ℝ)..h, exp (-M.Dt t τ) * c τ ω :=
    intervalIntegral.integral_nonneg hh fun τ _ => mul_nonneg (exp_pos _).le (hc.nonneg τ ω)
  have hle : wealth M.y (M.Dt t) a j c h ω - M.abar ≤
      exp (M.rhat * M.T) * ((a - M.abar) + M.K1) := by
    have h1 : exp (-M.Dt t h) * (wealth M.y (M.Dt t) a j c h ω - M.abar) ≤
        (a - M.abar) + M.K1 := by linarith
    have h2 : exp (M.Dt t h) ≤ exp (M.rhat * M.T) := by
      refine exp_le_exp.mpr ?_
      have := M.Dt_abs_le t h hh
      have := le_abs_self (M.Dt t h)
      have : M.rhat * h ≤ M.rhat * M.T :=
        mul_le_mul_of_nonneg_left (by linarith [ht.1]) M.rhat_nonneg
      linarith
    have h3 : 0 ≤ (a - M.abar) + M.K1 := by
      have := mul_nonneg (exp_pos (-M.Dt t h)).le (sub_nonneg.mpr hW); linarith
    calc wealth M.y (M.Dt t) a j c h ω - M.abar =
          exp (M.Dt t h) * (exp (-M.Dt t h) * (wealth M.y (M.Dt t) a j c h ω - M.abar)) := by
          rw [← mul_assoc, ← exp_add, add_neg_cancel, exp_zero, one_mul]
      _ ≤ exp (M.Dt t h) * ((a - M.abar) + M.K1) :=
          mul_le_mul_of_nonneg_left h1 (exp_pos _).le
      _ ≤ exp (M.rhat * M.T) * ((a - M.abar) + M.K1) := mul_le_mul_of_nonneg_right h2 h3
  rw [Real.norm_eq_abs, M.contVal_eq_valF]
  calc |M.valF (t + h) (state j h ω) (wealth M.y (M.Dt t) a j c h ω)| ≤
        C * (1 + (wealth M.y (M.Dt t) a j c h ω - M.abar) ^ ϑ) := hgrow _ _ _ hW hth'
    _ ≤ B := by
        refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) hC
        exact rpow_le_rpow (sub_nonneg.mpr hW) hle hϑ0

/-- **Nearly optimal plans.** -/
lemma exists_near_opt (i : Bool) {b s ε : ℝ} (hb : M.abar ≤ b) (hs : s ∈ Icc 0 M.T)
    (hε : 0 < ε) :
    ∃ c, IsPlan c ∧ M.Feasible s b i c ∧ M.obj s b i c ≠ ⊥ ∧
      (M.v i b s).toReal - ε < (M.obj s b i c).toReal := by
  obtain ⟨hvb, hvt⟩ := M.step1.1 i b s hb hs
  have hlt : (((M.v i b s).toReal - ε : ℝ) : EReal) < M.v i b s := by
    calc (((M.v i b s).toReal - ε : ℝ) : EReal) < (((M.v i b s).toReal : ℝ) : EReal) :=
          EReal.coe_lt_coe_iff.mpr (by linarith)
      _ = M.v i b s := EReal.coe_toReal hvt hvb
  have hlt' := hlt
  unfold Model.v at hlt'
  rw [lt_iSup_iff] at hlt'
  obtain ⟨c, hc'⟩ := hlt'
  rw [lt_iSup_iff] at hc'
  obtain ⟨⟨hplan, hfeas⟩, hobj⟩ := hc'
  have hobj_le : M.obj s b i c ≤ M.v i b s := by
    unfold Model.v
    exact le_iSup₂_of_le (f := fun (c : ℝ → Path → ℝ) (_ : IsPlan c ∧ M.Feasible s b i c) =>
      M.obj s b i c) c ⟨hplan, hfeas⟩ le_rfl
  have hobj_bot : M.obj s b i c ≠ ⊥ := ne_bot_of_gt hobj
  have hobj_top : M.obj s b i c ≠ ⊤ := ne_top_of_le_ne_top hvt hobj_le
  refine ⟨c, hplan, hfeas, hobj_bot, ?_⟩
  rw [← EReal.coe_toReal hobj_top hobj_bot] at hobj
  exact EReal.coe_lt_coe_iff.mp hobj

/-- The objective of a feasible plan is at most the value. -/
lemma obj_le_v {i : Bool} {b s : ℝ} {c : ℝ → Path → ℝ} (hc : IsPlan c) (hf : M.Feasible s b i c) :
    M.obj s b i c ≤ M.v i b s := by
  unfold Model.v
  exact le_iSup₂_of_le (f := fun (c : ℝ → Path → ℝ) (_ : IsPlan c ∧ M.Feasible s b i c) =>
    M.obj s b i c) c ⟨hc, hf⟩ le_rfl

end Model

end MFG.Household
