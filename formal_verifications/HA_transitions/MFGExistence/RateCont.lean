import MFGExistence.Stability
import MFGExistence.Sec53Statements

/-!
# Consumption is continuous in the rate path

The proof of Proposition 16 for two general rate paths approximates the second one by rate paths
that coincide with the first near `T`, and passes to the limit in consumption at `(a, j, t₀)`.
This file proves the continuity this needs (`cfun_tendsto`): if models with the same primitives
and the tail `r∞` after `T` have cumulative returns `R_n(t₀, ·)` converging uniformly on
`[t₀, T]` to `R(t₀, ·)`, then `c_j(a, t₀; r_n) → c_j(a, t₀; r)` at every `a > a̲`.

* `VI_transport`: a change of the rate path costs little initial wealth. A plan that keeps wealth
  above the limit under one rate path keeps it above the limit under another from the initial
  wealth `a + (e^ε - 1)(2 Y_b + a - a̲)`, where `ε` bounds the change of cumulative returns
  (`st_rate_change`, Step 4 of Lemma 21); the payoff on `[0, ∞)` does not depend on the rate path
  nor, for a plan that ignores it, on initial wealth (`JI_dirac_liftP`).
* `v_transport`: the same for the value function `v_j(·, t₀)` (`Vr_dirac`, `Vr_eq_VI`).
* `v_tendsto`: so `v_j(a, t₀; r_n)` lies between `v_j(a - δ, t₀; r)` and `v_j(a + δ, t₀; r)` for
  large `n`, and converges by the Lipschitz bound of Step 2 of Lemma 25.
* `deriv_tendsto_of_concave`: concave functions that converge pointwise have converging
  derivatives at a point where all are differentiable.
* `cfun_tendsto`: consumption is `(∂ₐ v)^{-1/γ}`.
-/

namespace MFG.Household

open MeasureTheory ProbabilityTheory Set Real Filter Topology

namespace Model

/-! ## The payoff of a household does not depend on its initial wealth -/

lemma pmeasI_dirac (M : Model) (x : IState) :
    M.pmeasI (Measure.dirac x) = ((volume.restrict (Ici (0:ℝ))).prod (M.P x.2)).map (embX x) := by
  unfold pmeasI
  exact prod_dirac (M := M) _ x

/-- The payoff on `[0, ∞)` of a household with a Dirac initial law depends only on the section of
the plan at the initial state, not on initial wealth. -/
lemma JI_dirac_liftP (M : Model) (c : ℝ → IState × Path → ℝ) (a a' : ℝ) (j : Bool) :
    M.JI (Measure.dirac (a', j)) (liftP (sec c (a, j))) = M.JI (Measure.dirac (a, j)) c := by
  classical
  have hE := measurableEmbedding_embX (a, j)
  have hE' := measurableEmbedding_embX (a', j)
  have h1 : M.pmeasI (Measure.dirac (a, j)) =
      ((volume.restrict (Ici (0:ℝ))).prod (M.P j)).map (embX (a, j)) := M.pmeasI_dirac (a, j)
  have h2 : M.pmeasI (Measure.dirac (a', j)) =
      ((volume.restrict (Ici (0:ℝ))).prod (M.P j)).map (embX (a', j)) := M.pmeasI_dirac (a', j)
  have hrun : M.prun (liftP (sec c (a, j))) ∘ embX (a', j) = M.prun c ∘ embX (a, j) := rfl
  have hpos : M.PPos (M.pmeasI (Measure.dirac (a', j))) (liftP (sec c (a, j))) ↔
      M.PPos (M.pmeasI (Measure.dirac (a, j))) c := by
    unfold PPos
    rw [h1, h2, hE.ae_map_iff, hE'.ae_map_iff]
    rfl
  have hint : Integrable (M.prun (liftP (sec c (a, j)))) (M.pmeasI (Measure.dirac (a', j))) ↔
      Integrable (M.prun c) (M.pmeasI (Measure.dirac (a, j))) := by
    rw [h1, h2, hE.integrable_map_iff, hE'.integrable_map_iff, hrun]
  have heq : ∫ q, M.prun (liftP (sec c (a, j))) q ∂(M.pmeasI (Measure.dirac (a', j))) =
      ∫ q, M.prun c q ∂(M.pmeasI (Measure.dirac (a, j))) := by
    rw [h1, h2, hE.integral_map, hE'.integral_map]
    rfl
  unfold JI
  by_cases hc : M.PPos (M.pmeasI (Measure.dirac (a, j))) c ∧
      Integrable (M.prun c) (M.pmeasI (Measure.dirac (a, j)))
  · rw [ite_eq_left hc, ite_eq_left ⟨hpos.mpr hc.1, hint.mpr hc.2⟩, heq]
  · have hc' : ¬(M.PPos (M.pmeasI (Measure.dirac (a', j))) (liftP (sec c (a, j))) ∧
        Integrable (M.prun (liftP (sec c (a, j)))) (M.pmeasI (Measure.dirac (a', j)))) :=
      fun h => hc ⟨hpos.mp h.1, hint.mp h.2⟩
    rw [ite_eq_right hc, ite_eq_right hc']

/-! ## A change of the rate path costs little initial wealth -/

/-- **The value on `[0, ∞)` under a changed rate path.** If `|R₁ - R₂| ≤ ε` on `[0, T]`, then
`V₁(a) ≤ V₂(a')` for the Dirac laws at `(a, j)` and `(a', j)`, as soon as
`a' ≥ a + (e^ε - 1)(2 Y_b + a - a̲)`. -/
theorem VI_transport {M1 M2 : Model} (h : M1.toPrimitives = M2.toPrimitives) (ht1 : M1.Tail)
    (ht2 : M2.Tail) {ε : ℝ} (hε : ∀ t ∈ Icc 0 M1.T, |M1.R t - M2.R t| ≤ ε) {a a' : ℝ}
    (j : Bool) (ha' : a + (exp ε - 1) * (2 * M1.Yb + (a - M1.abar)) ≤ a') :
    M1.VI (Measure.dirac (a, j)) ≤ M2.VI (Measure.dirac (a', j)) := by
  refine iSup₂_le fun c ⟨hc, hf⟩ => ?_
  set c' := liftP (sec c (a, j)) with hc'def
  have hc' : IsPPlan c' := isPPlan_liftP (hc.isPlan_sec (a, j))
  have hy : M2.y = M1.y := by rw [← h]
  have habar : M2.abar = M1.abar := by rw [← h]
  have hPj : M2.P j = M1.P j := by rw [← h]
  have hε0 : 0 ≤ ε := le_trans (abs_nonneg _) (hε 0 ⟨le_rfl, M1.hT.le⟩)
  have hf' : M2.PFeasI (Measure.dirac (a', j)) c' := by
    unfold PFeasI at hf ⊢
    rw [popP_dirac (M := M1)] at hf
    rw [popP_dirac (M := M2)]
    rw [(measurableEmbedding_prodMk_left _).ae_map_iff] at hf ⊢
    change ∀ᵐ ω ∂(M2.P j), _
    rw [hPj]
    filter_upwards [hf] with ω hω σ hσ
    refine ⟨(hω σ hσ).1, ?_⟩
    have h1 := st_rate_change h ht1 ht2 hε (c := c) (p := ((a, j), ω)) (A0 := a)
      (fun s => hc.nonneg s _) le_rfl (fun σ hσ => (hω σ hσ).1) (fun σ hσ => (hω σ hσ).2) hσ
    have e := M1.wealth_affine (M2.Dt 0) (a + (exp ε - 1) * (2 * M1.Yb + (a - M1.abar))) a' j
      (sec c (a, j)) σ ω
    have hpw : M2.pw c' σ ((a', j), ω) = wealth M1.y (M2.Dt 0) a' j (sec c (a, j)) σ ω := by
      unfold pw; rw [hy]; rfl
    rw [hpw, habar, e]
    have : 0 ≤ exp (M2.Dt 0 σ) * (a' - (a + (exp ε - 1) * (2 * M1.Yb + (a - M1.abar)))) :=
      mul_nonneg (exp_pos _).le (by linarith)
    simp only at h1
    linarith
  calc M1.JI (Measure.dirac (a, j)) c = M2.JI (Measure.dirac (a, j)) c := st_JI_congr h _ c
    _ = M2.JI (Measure.dirac (a', j)) c' := (JI_dirac_liftP M2 c a a' j).symm
    _ ≤ M2.VI (Measure.dirac (a', j)) := M2.JI_le_VI hc' hf'

/-- The shifted models of two models with the same primitives have the same primitives. -/
lemma shiftM_prim_congr {M1 M2 : Model} (h : M1.toPrimitives = M2.toPrimitives) {t : ℝ}
    (ht1 : t < M1.T) (ht2 : t < M2.T) :
    (M1.shiftM t ht1).toPrimitives = (M2.shiftM t ht2).toPrimitives := by
  obtain ⟨P1, r1, m1, l1, u1⟩ := M1
  obtain ⟨P2, r2, m2, l2, u2⟩ := M2
  simp only at h
  subst h
  rfl

/-- The value of the household problem from `(a, j, t)` is the value on `[0, ∞)` of the shifted
model with the Dirac law at `(a, j)`. -/
lemma v_eq_VI_shift {M : Model} {t : ℝ} (ht : t < M.T) {a : ℝ} (ha : M.abar ≤ a) (j : Bool) :
    M.v j a t = (M.shiftM t ht).VI (Measure.dirac (a, j)) := by
  have hsupp : (M.shiftM t ht).Supp (Measure.dirac (a, j)) a := by
    unfold Supp; rw [ae_dirac_eq]; exact ⟨ha, le_rfl⟩
  rw [← Vr_dirac ht a j, (M.shiftM t ht).Vr_eq_VI (shiftM_tail ht) hsupp]

/-- **A change of the rate path after `t₀` costs little initial wealth**, for the value function:
if `|R₁(t₀, t₀ + σ) - R₂(t₀, t₀ + σ)| ≤ ε` for `σ ∈ [0, T - t₀]`, then `v₁(a, t₀) ≤ v₂(a', t₀)` as
soon as `a' ≥ a + (e^ε - 1)(2 Y + a - a̲)`, with `Y = Y_b` of the model shifted to `t₀`. -/
theorem v_transport {M1 M2 : Model} (h : M1.toPrimitives = M2.toPrimitives) {t0 : ℝ}
    (ht0 : t0 ∈ Ico 0 M1.T) {ε : ℝ}
    (hε : ∀ σ ∈ Icc 0 (M1.T - t0), |M1.Dt t0 σ - M2.Dt t0 σ| ≤ ε) {a a' : ℝ}
    (ha : M1.abar ≤ a) (j : Bool)
    (ha' : a + (exp ε - 1) * (2 * (M1.shiftM t0 ht0.2).Yb + (a - M1.abar)) ≤ a') :
    M1.v j a t0 ≤ M2.v j a' t0 := by
  have hT : M2.T = M1.T := by rw [← h]
  have ht2 : t0 < M2.T := hT ▸ ht0.2
  have habar : M2.abar = M1.abar := by rw [← h]
  have hε0 : 0 ≤ ε := le_trans (abs_nonneg _) (hε 0 ⟨le_rfl, by linarith [ht0.2]⟩)
  have hY : 0 ≤ (M1.shiftM t0 ht0.2).Yb := Yb_nonneg (M := M1.shiftM t0 ht0.2)
  have hη : 0 ≤ (exp ε - 1) * (2 * (M1.shiftM t0 ht0.2).Yb + (a - M1.abar)) :=
    mul_nonneg (by linarith [add_one_le_exp ε]) (by linarith)
  have ha'' : M2.abar ≤ a' := by rw [habar]; linarith
  rw [v_eq_VI_shift ht0.2 ha j, v_eq_VI_shift ht2 ha'' j]
  refine VI_transport (shiftM_prim_congr h ht0.2 ht2) (shiftM_tail _) (shiftM_tail _)
    (ε := ε) (fun s hs => ?_) j ha'
  have hs' : s ∈ Icc 0 (M1.T - t0) := hs
  have e1 : (M1.shiftM t0 ht0.2).R s = M1.Dt t0 s := by
    rw [← Dt0_eq, shiftM_Dt0 ht0.2 hs']
  have e2 : (M2.shiftM t0 ht2).R s = M2.Dt t0 s := by
    rw [← Dt0_eq, shiftM_Dt0 ht2 (by rw [hT]; exact hs')]
  rw [e1, e2]
  exact hε s hs'

/-! ## The value function is continuous in the rate path -/

/-- **The value function is continuous in the rate path**: if the cumulative returns from `t₀`
converge uniformly on `[t₀, T]`, then `v_j(a, t₀; r_n) → v_j(a, t₀; r)` at every `a > a̲`. -/
theorem v_tendsto {M : Model} {Ms : ℕ → Model} (hP : ∀ n, (Ms n).toPrimitives = M.toPrimitives)
    {t0 : ℝ} (ht0 : t0 ∈ Ico 0 M.T)
    (hconv : ∀ δ > 0, ∀ᶠ n in atTop, ∀ σ ∈ Icc 0 (M.T - t0), |(Ms n).Dt t0 σ - M.Dt t0 σ| ≤ δ)
    {a : ℝ} (ha : M.abar < a) (j : Bool) :
    Tendsto (fun n => ((Ms n).v j a t0).toReal) atTop (𝓝 ((M.v j a t0).toReal)) := by
  have hT : ∀ n, (Ms n).T = M.T := fun n => by rw [hP n]
  have habarn : ∀ n, (Ms n).abar = M.abar := fun n => by rw [hP n]
  have ht0I : t0 ∈ Icc 0 M.T := ⟨ht0.1, ht0.2.le⟩
  obtain ⟨L, hL0, hL⟩ := M.step2.2
  set Y := (M.shiftM t0 ht0.2).Yb with hYdef
  have hY : 0 ≤ Y := Yb_nonneg (M := M.shiftM t0 ht0.2)
  have hYn : ∀ n, ((Ms n).shiftM t0 ((hT n).symm ▸ ht0.2)).Yb = Y := fun n => by
    rw [hYdef]; exact st_Yb_congr (shiftM_prim_congr (hP n) _ ht0.2)
  rw [Metric.tendsto_nhds]
  intro κ hκ
  -- the width `δ` of the bracket
  obtain ⟨δ, hδ0, hδa, hδL⟩ : ∃ δ, 0 < δ ∧ δ < a - M.abar ∧ L * δ < κ := by
    refine ⟨min ((a - M.abar) / 2) (κ / (2 * (L + 1))), lt_min (by linarith) (by positivity),
      lt_of_le_of_lt (min_le_left _ _) (by linarith), ?_⟩
    have h1 : min ((a - M.abar) / 2) (κ / (2 * (L + 1))) ≤ κ / (2 * (L + 1)) := min_le_right _ _
    have h2 : L * min ((a - M.abar) / 2) (κ / (2 * (L + 1))) ≤ L * (κ / (2 * (L + 1))) :=
      mul_le_mul_of_nonneg_left h1 hL0
    have h3 : L * (κ / (2 * (L + 1))) < κ := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith
    linarith
  -- the rate change that costs at most `δ` of initial wealth
  set W := 2 * Y + (a + δ - M.abar) with hW
  have hW0 : 0 < W := by linarith
  have hcont : Tendsto (fun ε : ℝ => (exp ε - 1) * W) (𝓝 0) (𝓝 ((exp 0 - 1) * W)) :=
    ((continuous_exp.sub continuous_const).mul continuous_const).tendsto 0
  rw [exp_zero, sub_self, zero_mul] at hcont
  obtain ⟨ε0, hε0, hε0δ⟩ : ∃ ε0 > 0, (exp ε0 - 1) * W ≤ δ := by
    have hev := hcont.eventually (gt_mem_nhds hδ0)
    obtain ⟨ε1, hε1, hball⟩ := Metric.eventually_nhds_iff.mp hev
    have hd : dist (ε1 / 2) 0 < ε1 := by
      rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hε1)]; linarith
    exact ⟨ε1 / 2, half_pos hε1, (hball hd).le⟩
  filter_upwards [hconv ε0 hε0] with n hn
  have hn' : ∀ σ ∈ Icc 0 (M.T - t0), |M.Dt t0 σ - (Ms n).Dt t0 σ| ≤ ε0 := fun σ hσ => by
    rw [abs_sub_comm]; exact hn σ hσ
  have hexp : 0 ≤ exp ε0 - 1 := by linarith [add_one_le_exp ε0]
  -- the lower bracket: `v(a - δ) ≤ v_n(a)`
  have hlo : M.v j (a - δ) t0 ≤ (Ms n).v j a t0 := by
    refine v_transport (hP n).symm ht0 hn' (by linarith) j ?_
    have : (exp ε0 - 1) * (2 * Y + (a - δ - M.abar)) ≤ (exp ε0 - 1) * W :=
      mul_le_mul_of_nonneg_left (by rw [hW]; linarith) hexp
    rw [← hYdef]; linarith
  -- the upper bracket: `v_n(a) ≤ v(a + δ)`
  have htn : t0 ∈ Ico 0 (Ms n).T := by rw [hT n]; exact ht0
  have hup : (Ms n).v j a t0 ≤ M.v j (a + δ) t0 := by
    refine v_transport (hP n) htn (fun σ hσ => hn σ (by rw [← hT n]; exact hσ))
      (by rw [habarn n]; exact ha.le) j ?_
    rw [hYn n, habarn n]
    have : (exp ε0 - 1) * (2 * Y + (a - M.abar)) ≤ (exp ε0 - 1) * W :=
      mul_le_mul_of_nonneg_left (by rw [hW]; linarith) hexp
    linarith
  -- in real numbers
  have hfin : ∀ x, M.abar ≤ x → M.v j x t0 ≠ ⊥ ∧ M.v j x t0 ≠ ⊤ := fun x hx =>
    M.step1.1 j x t0 hx ht0I
  have hfinn : (Ms n).v j a t0 ≠ ⊥ ∧ (Ms n).v j a t0 ≠ ⊤ :=
    (Ms n).step1.1 j a t0 (by rw [habarn n]; exact ha.le) (by rw [hT n]; exact ht0I)
  have hlo' : (M.v j (a - δ) t0).toReal ≤ ((Ms n).v j a t0).toReal :=
    EReal.toReal_le_toReal hlo (hfin _ (by linarith)).1 hfinn.2
  have hup' : ((Ms n).v j a t0).toReal ≤ (M.v j (a + δ) t0).toReal :=
    EReal.toReal_le_toReal hup hfinn.1 (hfin _ (by linarith)).2
  have hL1 := hL j (a - δ) a t0 (by linarith) (by linarith) ht0I
  have hL2 := hL j a (a + δ) t0 ha.le (by linarith) ht0I
  rw [Real.dist_eq, abs_lt]
  constructor <;> nlinarith

/-! ## Derivatives of converging concave functions -/

/-- **Concave functions that converge pointwise have converging derivatives** at a point where all
of them are differentiable. -/
theorem deriv_tendsto_of_concave {S : Set ℝ} {f : ℝ → ℝ} {fs : ℕ → ℝ → ℝ} {x f' : ℝ}
    {fs' : ℕ → ℝ} (hfs : ∀ n, ConcaveOn ℝ S (fs n)) (hS : S ∈ 𝓝 x)
    (hconv : ∀ y ∈ S, Tendsto (fun n => fs n y) atTop (𝓝 (f y)))
    (hd : HasDerivAt f f' x) (hds : ∀ n, HasDerivAt (fs n) (fs' n) x) :
    Tendsto fs' atTop (𝓝 f') := by
  have hxS : x ∈ S := mem_of_mem_nhds hS
  rw [Metric.tendsto_nhds]
  intro κ hκ
  -- slopes of `f` near `x` are within `κ / 2` of `f'`
  have hsl := hd.tendsto_slope_zero
  have hev : ∀ᶠ t in 𝓝[≠] (0 : ℝ), dist (t⁻¹ • (f (x + t) - f x)) f' < κ / 2 :=
    hsl (Metric.ball_mem_nhds _ (half_pos hκ))
  obtain ⟨ρ, hρ, hρS⟩ := Metric.mem_nhds_iff.mp hS
  obtain ⟨ρ', hρ', hball⟩ := Metric.eventually_nhds_iff.mp
    (eventually_nhdsWithin_iff.mp hev)
  set t := min (ρ / 2) (ρ' / 2) with ht
  have ht0 : 0 < t := lt_min (half_pos hρ) (half_pos hρ')
  have htρ : t < ρ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have htρ' : t < ρ' := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hxp : x + t ∈ S := by
    apply hρS
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos ht0]
    exact htρ
  have hxm : x - t ∈ S := by
    apply hρS
    rw [Metric.mem_ball, Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos ht0]
    exact htρ
  have hdp : dist t 0 < ρ' := by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht0]; exact htρ'
  have hdm : dist (-t) 0 < ρ' := by
    rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos ht0]; exact htρ'
  have hp := hball hdp ht0.ne'
  have hm := hball hdm (neg_ne_zero.mpr ht0.ne')
  simp only [smul_eq_mul, Real.dist_eq] at hp hm
  rw [abs_lt] at hp hm
  -- the slopes of `fs n` converge to those of `f`
  have hcp : Tendsto (fun n => t⁻¹ * (fs n (x + t) - fs n x)) atTop
      (𝓝 (t⁻¹ * (f (x + t) - f x))) :=
    ((hconv _ hxp).sub (hconv _ hxS)).const_mul _
  have hcm : Tendsto (fun n => (-t)⁻¹ * (fs n (x + -t) - fs n x)) atTop
      (𝓝 ((-t)⁻¹ * (f (x + -t) - f x))) := by
    rw [← sub_eq_add_neg]
    exact ((hconv _ hxm).sub (hconv _ hxS)).const_mul _
  have ep := (hcp.eventually (Metric.ball_mem_nhds _ (half_pos hκ)))
  have em := (hcm.eventually (Metric.ball_mem_nhds _ (half_pos hκ)))
  filter_upwards [ep, em] with n hpn hmn
  rw [Real.dist_eq, abs_lt] at hpn hmn
  -- the derivative of `fs n` at `x` lies between its two slopes
  have hconv' : ConvexOn ℝ S (-fs n) := (hfs n).neg
  have hdn : HasDerivAt (-fs n) (-fs' n) x := (hds n).neg
  have s1 := hconv'.le_slope_of_hasDerivAt hxS hxp (by linarith) hdn
  have s2 := hconv'.slope_le_of_hasDerivAt hxm hxS (by linarith) hdn
  rw [slope_def_field] at s1 s2
  simp only [Pi.neg_apply] at s1 s2
  have e1 : (-fs n (x + t) - -fs n x) / (x + t - x) = -(t⁻¹ * (fs n (x + t) - fs n x)) := by
    rw [add_sub_cancel_left]; field_simp; ring
  have e2 : (-fs n x - -fs n (x - t)) / (x - (x - t)) =
      -((-t)⁻¹ * (fs n (x + -t) - fs n x)) := by
    rw [sub_sub_cancel, ← sub_eq_add_neg]; field_simp; ring
  rw [e1] at s1
  rw [e2] at s2
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- **Consumption is continuous in the rate path**: if the cumulative returns from `t₀` converge
uniformly on `[t₀, T]`, then `c_j(a, t₀; r_n) → c_j(a, t₀; r)` at every `a > a̲`. -/
theorem cfun_tendsto {M : Model} {Ms : ℕ → Model} (hP : ∀ n, (Ms n).toPrimitives = M.toPrimitives)
    {t0 : ℝ} (ht0 : t0 ∈ Ico 0 M.T)
    (hconv : ∀ δ > 0, ∀ᶠ n in atTop, ∀ σ ∈ Icc 0 (M.T - t0), |(Ms n).Dt t0 σ - M.Dt t0 σ| ≤ δ)
    {a : ℝ} (ha : M.abar < a) (j : Bool) :
    Tendsto (fun n => (Ms n).cfun j a t0) atTop (𝓝 (M.cfun j a t0)) := by
  have hT : ∀ n, (Ms n).T = M.T := fun n => by rw [hP n]
  have habarn : ∀ n, (Ms n).abar = M.abar := fun n => by rw [hP n]
  have hγn : ∀ n, (Ms n).γ = M.γ := fun n => by rw [hP n]
  -- the marginal values converge
  have hd : Tendsto (fun n => (Ms n).vderiv j a t0) atTop (𝓝 (M.vderiv j a t0)) := by
    refine deriv_tendsto_of_concave (S := Ioi M.abar) (f := fun x => (M.v j x t0).toReal)
      (fs := fun n x => ((Ms n).v j x t0).toReal) (fun n => ?_) (Ioi_mem_nhds ha)
      (fun y hy => v_tendsto hP ht0 hconv hy j) (M.hasDerivAt_v ht0.1 ht0.2 ha j)
      (fun n => (Ms n).hasDerivAt_v ht0.1 (by rw [hT n]; exact ht0.2) (by rw [habarn n]; exact ha) j)
    have hc := (Ms n).v_concave j (t := t0) ⟨ht0.1, by rw [hT n]; exact ht0.2.le⟩
    rw [habarn n] at hc
    exact hc.subset Ioi_subset_Ici_self (convex_Ioi _)
  have hpos := M.vderiv_pos ht0.1 ht0.2 ha j
  have hc := hd.rpow_const (p := -1 / M.γ) (Or.inl hpos.ne')
  refine hc.congr fun n => ?_
  unfold cfun
  rw [hγn n]

end Model

end MFG.Household
