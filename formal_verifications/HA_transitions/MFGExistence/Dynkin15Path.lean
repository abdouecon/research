import MFGExistence.Lemma15Path
import MFGExistence.Prop11iiiPop

/-!
# Dynkin's formula along the household's path (Lemma 15): the pathwise part

The proof of Lemma 15 (v13) integrates the equations for `ζ` and for `N` along the household's
path: between income switches the fundamental theorem of calculus, at the switches the jumps of
the function, stopped when wealth first falls to `δ` or at an elapsed time `σ₁ < T - t`. This file
proves the identity along one path; `Dynkin15.lean` takes expectations.

* Real analysis: a function whose derivative is bounded on `[x₁, x₂] × (s₁, s₂]` and which is
  continuous on the closed box is Lipschitz there (`dist_le_of_box`); a pair of absolutely
  continuous functions is absolutely continuous (`ac_pair`); the product rule for an absolutely
  continuous discount factor times a `C¹` function of an absolutely continuous path
  (`ftc_segment`).
* Wealth `Xp` is absolutely continuous with derivative `r a + y - c` almost everywhere (`Xp_ac`),
  and so is the discount factor `Dsc` with derivative `-ξ Dsc` (`Dsc_ac`).
* `stopSet`: a countable description of `{(s, ω) | s ≤ hit δ σ₁ ω}`, which depends only on the
  path strictly before `s`; along a continuous path it is exactly that set (`mem_stopSet_iff`).
-/

namespace MFG.Household

open MeasureTheory ProbabilityTheory Set Real Filter Topology
open scoped Interval NNReal

/-! ## Real analysis -/

/-- **Lipschitz bound on a box.** A function with derivative bounded by `L` on
`[x₁, x₂] × (s₁, s₂]` and continuous on `[x₁, x₂] × [s₁, s₂]` is `L`-Lipschitz on the closed
box. -/
lemma dist_le_of_box {g : ℝ × ℝ → ℝ} {g' : ℝ × ℝ → (ℝ × ℝ →L[ℝ] ℝ)} {x₁ x₂ s₁ s₂ L : ℝ}
    (hs : s₁ < s₂) (hd : ∀ q ∈ Icc x₁ x₂ ×ˢ Ioc s₁ s₂, HasFDerivAt g (g' q) q)
    (hb : ∀ q ∈ Icc x₁ x₂ ×ˢ Ioc s₁ s₂, ‖g' q‖ ≤ L)
    (hc : ContinuousOn g (Icc x₁ x₂ ×ˢ Icc s₁ s₂)) {p q : ℝ × ℝ}
    (hp : p ∈ Icc x₁ x₂ ×ˢ Icc s₁ s₂) (hq : q ∈ Icc x₁ x₂ ×ˢ Icc s₁ s₂) :
    dist (g p) (g q) ≤ L * dist p q := by
  set S := Icc x₁ x₂ ×ˢ Ioc s₁ s₂ with hS
  have hconv : Convex ℝ S := (convex_Icc x₁ x₂).prod (convex_Ioc s₁ s₂)
  set e : ℝ → ℝ × ℝ → ℝ × ℝ := fun ε p => (p.1, max p.2 (s₁ + ε)) with he
  have hmem : ∀ ε ∈ Ioo 0 (s₂ - s₁), ∀ p ∈ Icc x₁ x₂ ×ˢ Icc s₁ s₂, e ε p ∈ S := by
    intro ε hε p hp
    refine ⟨hp.1, ?_, ?_⟩
    · exact lt_of_lt_of_le (by linarith [hε.1]) (le_max_right _ _)
    · exact max_le hp.2.2 (by linarith [hε.2])
  have hL0 : 0 ≤ L := by
    have hpt : ((p.1, s₂) : ℝ × ℝ) ∈ S := ⟨hp.1, hs, le_rfl⟩
    exact (norm_nonneg _).trans (hb _ hpt)
  have hle : ∀ ε ∈ Ioo 0 (s₂ - s₁), dist (g (e ε p)) (g (e ε q)) ≤ L * dist p q := by
    intro ε hε
    have h1 := hconv.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun x hx => (hd x hx).hasFDerivWithinAt) hb (hmem ε hε q hq) (hmem ε hε p hp)
    rw [dist_eq_norm]
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ hL0)
    rw [← dist_eq_norm, Prod.dist_eq, Prod.dist_eq]
    refine max_le_max le_rfl ?_
    simp only [he, Real.dist_eq]
    exact abs_max_sub_max_le_abs p.2 q.2 (s₁ + ε)
  have hlim : ∀ p ∈ Icc x₁ x₂ ×ˢ Icc s₁ s₂,
      Tendsto (fun ε => g (e ε p)) (𝓝[>] 0) (𝓝 (g p)) := by
    intro p hp
    have h1 : Tendsto (fun ε => e ε p) (𝓝[>] 0) (𝓝[Icc x₁ x₂ ×ˢ Icc s₁ s₂] p) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have hcont : Continuous fun ε : ℝ => e ε p := by
          simp only [he]; fun_prop
        have h0 : e 0 p = p := by
          simp only [he, add_zero, max_eq_left hp.2.1]
        have := hcont.tendsto 0
        rw [h0] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [Ioo_mem_nhdsGT (by linarith : (0:ℝ) < s₂ - s₁)] with ε hε
        have := hmem ε hε p hp
        exact ⟨this.1, this.2.1.le, this.2.2⟩
    exact (hc p hp).tendsto.comp h1
  have hd2 := (hlim p hp).dist (hlim q hq)
  refine le_of_tendsto hd2 ?_
  filter_upwards [Ioo_mem_nhdsGT (by linarith : (0:ℝ) < s₂ - s₁)] with ε hε
  exact hle ε hε

/-- A pair of absolutely continuous functions is absolutely continuous. -/
lemma ac_pair {f g : ℝ → ℝ} {α β : ℝ} (hf : AbsolutelyContinuousOnInterval f α β)
    (hg : AbsolutelyContinuousOnInterval g α β) :
    AbsolutelyContinuousOnInterval (fun u => (f u, g u)) α β := by
  unfold AbsolutelyContinuousOnInterval at *
  apply squeeze_zero (fun E => ?_) (fun E => ?_) (by simpa using hf.add hg)
  · exact Finset.sum_nonneg fun i _ => dist_nonneg
  · rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Prod.dist_eq]
    exact max_le_add_of_nonneg dist_nonneg dist_nonneg

/-- **The fundamental theorem of calculus for `D · F(X, t + ·)`** on a segment, where `D` and `X`
are absolutely continuous with derivatives `-ξ D` and `X'` almost everywhere, `F` is Lipschitz on
a set containing the path and differentiable at the points of the path inside the segment. -/
lemma ftc_segment {D X ξ X' : ℝ → ℝ} {F Fa Ft : ℝ × ℝ → ℝ} {K : Set (ℝ × ℝ)} {L : ℝ≥0}
    {t α β : ℝ} (hαβ : α ≤ β)
    (hD : AbsolutelyContinuousOnInterval D α β)
    (hD' : ∀ᵐ u, u ∈ uIcc α β → HasDerivAt D (-(ξ u) * D u) u)
    (hX : AbsolutelyContinuousOnInterval X α β)
    (hX' : ∀ᵐ u, u ∈ uIcc α β → HasDerivAt X (X' u) u)
    (hF : LipschitzOnWith L F K) (hK : ∀ u ∈ Icc α β, (X u, t + u) ∈ K)
    (hFd : ∀ u ∈ Ioo α β, HasFDerivAt F
      (Fa (X u, t + u) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        Ft (X u, t + u) • ContinuousLinearMap.snd ℝ ℝ ℝ) (X u, t + u)) :
    IntervalIntegrable (fun u => D u * (Ft (X u, t + u) + X' u * Fa (X u, t + u) -
        ξ u * F (X u, t + u))) volume α β ∧
      D β * F (X β, t + β) - D α * F (X α, t + α) =
        ∫ u in α..β, D u * (Ft (X u, t + u) + X' u * Fa (X u, t + u) - ξ u * F (X u, t + u)) := by
  set γ : ℝ → ℝ × ℝ := fun u => (X u, t + u) with hγ
  have hγac : AbsolutelyContinuousOnInterval γ α β := by
    refine ac_pair hX ?_
    exact (contDiff_const.add contDiff_id).contDiffOn.absolutelyContinuousOnInterval
  have hmaps : MapsTo γ (uIcc α β) K := fun u hu => by
    rw [uIcc_of_le hαβ] at hu; exact hK u hu
  have hFac : AbsolutelyContinuousOnInterval (F ∘ γ) α β :=
    hF.comp_absolutelyContinuousOnInterval hmaps hγac
  have hprod := hD.fun_mul hFac
  -- the derivative of the product, almost everywhere on the segment
  have hder : ∀ᵐ u, u ∈ Ι α β →
      deriv (fun u => D u * (F ∘ γ) u) u =
        D u * (Ft (X u, t + u) + X' u * Fa (X u, t + u) - ξ u * F (X u, t + u)) := by
    have hne : ∀ᵐ u : ℝ, u ≠ β := by
      simp [ae_iff, measure_singleton]
    filter_upwards [hD', hX', hne] with u hDu hXu hub huI
    rw [uIoc_of_le hαβ] at huI
    have huI' : u ∈ uIcc α β := by rw [uIcc_of_le hαβ]; exact ⟨huI.1.le, huI.2⟩
    have hu : u ∈ Ioo α β := ⟨huI.1, lt_of_le_of_ne huI.2 hub⟩
    have hγd : HasDerivAt γ (X' u, 1) u := by
      have h2 : HasDerivAt (fun u : ℝ => t + u) 1 u := by
        simpa using (hasDerivAt_id u).const_add t
      exact (hXu huI').prodMk h2
    have hFγ : HasDerivAt (F ∘ γ) ((Fa (X u, t + u) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        Ft (X u, t + u) • ContinuousLinearMap.snd ℝ ℝ ℝ) (X' u, 1)) u :=
      (hFd u hu).comp_hasDerivAt u hγd
    have hP : HasDerivAt (fun u => D u * (F ∘ γ) u) _ u := (hDu huI').mul hFγ
    rw [hP.deriv]
    simp only [add_apply, smul_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul,
      Function.comp_apply, hγ]
    ring
  have hftc := hprod.integral_deriv_eq_sub
  refine ⟨hprod.intervalIntegrable_deriv.congr_ae ?_, ?_⟩
  · exact (ae_restrict_iff' measurableSet_uIoc).mpr hder
  · rw [← intervalIntegral.integral_congr_ae hder, hftc]
    rfl

/-- A function continuous on a set, extended by `0`, is measurable when the set is measurable. -/
lemma measurable_indicator_of_continuousOn' {U : Set (ℝ × ℝ)} (hU : MeasurableSet U)
    {g : ℝ × ℝ → ℝ} (hg : ContinuousOn g U) : Measurable (U.indicator g) := by
  classical
  have e : U.indicator g = U.piecewise g (fun _ => 0) := by
    funext p; simp [indicator, piecewise]
  rw [e]
  exact hg.measurable_piecewise continuousOn_const hU

/-- `∫₀^{σ₁} 1{u ≤ θ} F(u) du = ∫₀^θ F(u) du` for `θ ∈ [0, σ₁]`. -/
lemma integral_stop {F : ℝ → ℝ} {θ σ1 : ℝ} (hθ : θ ∈ Icc 0 σ1)
    (hF : IntervalIntegrable F volume 0 σ1) :
    ∫ u in (0:ℝ)..σ1, (if u ≤ θ then F u else 0) = ∫ u in (0:ℝ)..θ, F u := by
  have hsub : uIcc (0:ℝ) θ ⊆ uIcc 0 σ1 := by
    rw [uIcc_of_le hθ.1, uIcc_of_le (hθ.1.trans hθ.2)]
    exact Icc_subset_Icc le_rfl hθ.2
  have hI1 : IntervalIntegrable (fun u => if u ≤ θ then F u else 0) volume 0 θ := by
    refine (hF.mono_set hsub).congr fun u hu => ?_
    rw [uIoc_of_le hθ.1] at hu
    simp [hu.2]
  have hI2 : IntervalIntegrable (fun u => if u ≤ θ then F u else 0) volume θ σ1 := by
    refine (intervalIntegrable_const (c := (0:ℝ))).congr fun u hu => ?_
    rw [uIoc_of_le hθ.2] at hu
    simp [not_le.mpr hu.1]
  rw [← intervalIntegral.integral_add_adjacent_intervals hI1 hI2]
  have h2 : ∫ u in θ..σ1, (if u ≤ θ then F u else 0) = 0 := by
    rw [intervalIntegral.integral_of_le hθ.2]
    refine (setIntegral_congr_fun measurableSet_Ioc fun u hu => ?_).trans (integral_zero _ _)
    simp [not_le.mpr hu.1]
  rw [h2, add_zero]
  refine intervalIntegral.integral_congr_ae (ae_of_all _ fun u hu => ?_)
  rw [uIoc_of_le hθ.1] at hu
  simp [hu.2]

namespace Model

variable {M : Model} {t a : ℝ} {j : Bool} {c : ℝ → Path → ℝ}

/-! ## Wealth and the discount factor along a path -/

lemma intervalIntegrable_r_shift (t α β : ℝ) :
    IntervalIntegrable (fun s => M.r (t + s)) volume α β :=
  intervalIntegrable_of_bdd (M.measurable_r_shift t) (B := M.rhat) (fun _ => M.abs_r_le _) α β

/-- **Wealth along a path is absolutely continuous**, with derivative `r(t + u) a + y - c` almost
everywhere. -/
lemma Xp_ac {ω : Path} {β : ℝ} (hβ : 0 ≤ β)
    (hI : IntervalIntegrable (fun τ => c τ ω) volume 0 β) :
    AbsolutelyContinuousOnInterval (fun u => M.Xp t a j c u ω) 0 β ∧
      ∀ᵐ u, u ∈ uIcc 0 β → HasDerivAt (fun u => M.Xp t a j c u ω)
        (M.r (t + u) * M.Xp t a j c u ω + M.y (state j u ω) - c u ω) u := by
  have hrI := intervalIntegrable_r_shift (M := M) t 0 β
  have hDt : M.Dt t = fun u => ∫ s in (0:ℝ)..u, M.r (t + s) := funext (M.Dt_eq_integral t)
  have hDac : AbsolutelyContinuousOnInterval (M.Dt t) 0 β := by
    rw [hDt]; exact hrI.absolutelyContinuousOnInterval_intervalIntegral (c := 0) left_mem_uIcc
  have hrange : MapsTo (M.Dt t) (uIcc 0 β) (Icc (-(M.rhat * β)) (M.rhat * β)) := by
    intro u hu
    rw [uIcc_of_le hβ] at hu
    have h1 := M.Dt_abs_le t u hu.1
    have h2 : M.rhat * u ≤ M.rhat * β := mul_le_mul_of_nonneg_left hu.2 M.rhat_nonneg
    have h3 := abs_le.mp (h1.trans h2)
    exact ⟨h3.1, h3.2⟩
  have hEac : AbsolutelyContinuousOnInterval (exp ∘ M.Dt t) 0 β :=
    (lipschitzOn_exp (M.rhat * β)).comp_absolutelyContinuousOnInterval hrange hDac
  have hgI : IntervalIntegrable (fun τ => exp (-M.Dt t τ) * (M.y (state j τ ω) - c τ ω))
      volume 0 β := M.intervalIntegrable_wealth_t (σ := β) (H := β) ⟨hβ, le_rfl⟩ hI
  have hXac : AbsolutelyContinuousOnInterval
      (fun x => a + ∫ τ in (0:ℝ)..x, exp (-M.Dt t τ) * (M.y (state j τ ω) - c τ ω)) 0 β := by
    have h1 := hgI.absolutelyContinuousOnInterval_intervalIntegral (c := 0) left_mem_uIcc
    have h0 : AbsolutelyContinuousOnInterval (fun _ : ℝ => a) 0 β :=
      (LipschitzWith.const a).lipschitzOnWith.absolutelyContinuousOnInterval
    exact h0.fun_add h1
  refine ⟨hEac.fun_mul hXac, ?_⟩
  filter_upwards [hrI.ae_hasDerivAt_integral, hgI.ae_hasDerivAt_integral] with u hu1 hu2 hu
  have hR : HasDerivAt (M.Dt t) (M.r (t + u)) u := by
    rw [hDt]; exact hu1 hu 0 left_mem_uIcc
  have hX : HasDerivAt
      (fun x => a + ∫ τ in (0:ℝ)..x, exp (-M.Dt t τ) * (M.y (state j τ ω) - c τ ω))
      (exp (-M.Dt t u) * (M.y (state j u ω) - c u ω)) u := (hu2 hu 0 left_mem_uIcc).const_add a
  have hW := hR.exp.mul hX
  change HasDerivAt (fun x => exp (M.Dt t x) *
    (a + ∫ τ in (0:ℝ)..x, exp (-M.Dt t τ) * (M.y (state j τ ω) - c τ ω))) _ u
  convert hW using 1
  have e : exp (M.Dt t u) * exp (-M.Dt t u) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
  have hXu : M.Xp t a j c u ω = exp (M.Dt t u) *
      (a + ∫ τ in (0:ℝ)..u, exp (-M.Dt t τ) * (M.y (state j τ ω) - c τ ω)) := rfl
  rw [hXu]
  linear_combination -(M.y (state j u ω) - c u ω) * e

/-- Wealth at a date `q ≤ s` depends only on the history strictly before `s`. -/
lemma Xp_sameBefore (hc : IsPlan c) {s q : ℝ} (hq0 : 0 ≤ q) (hqs : q ≤ s) {ω ω' : Path}
    (hω : Nice ω) (hω' : Nice ω') (h : SameBefore s ω ω') :
    M.Xp t a j c q ω = M.Xp t a j c q ω' := by
  unfold Xp wealth
  congr 2
  refine intervalIntegral.integral_congr_Ioo_of_le hq0 fun τ hτ => ?_
  have hτs : τ < s := lt_of_lt_of_le hτ.2 hqs
  have hst : state j τ ω = state j τ ω' := by
    unfold state; rw [h τ hτ.1.le hτs]
  have hsh : SameHist τ ω ω' := fun u hu => h u hu.1 (lt_of_le_of_lt hu.2 hτs)
  rw [hst, hc.adapted τ hτ.1.le ω ω' hω hω' hsh]

/-- The income state at a date `u < s` depends only on the history strictly before `s`. -/
lemma state_sameBefore {s u : ℝ} (hu0 : 0 ≤ u) (hus : u < s) {ω ω' : Path}
    (h : SameBefore s ω ω') : state j u ω = state j u ω' := by
  unfold state; rw [h u hu0 hus]

/-- `(u, ω) ↦ ∂ₐ c_{j(u)}(X(u), t + u)` above the limit before `T`, and `0` elsewhere, is
measurable when `∂ₐ c` is continuous there. -/
lemma measurable_xipD (hc : Measurable (Function.uncurry c))
    (hcd : ∀ i, ContinuousOn (fun q : ℝ × ℝ => M.cderiv i q.1 q.2) M.Dom) :
    Measurable (Function.uncurry fun u ω => M.xip t a j c u ω) := by
  have hX := measurable_Xp (M := M) (t := t) (a := a) (j := j) hc
  have hpath : Measurable fun p : ℝ × Path => ((M.Xp t a j c p.1 p.2, t + p.1) : ℝ × ℝ) :=
    hX.prodMk (measurable_const.add measurable_fst)
  have hind : Measurable fun p : ℝ × Path =>
      M.Dom.indicator (fun q => M.cderiv (state j p.1 p.2) q.1 q.2)
        (M.Xp t a j c p.1 p.2, t + p.1) :=
    measurable_bool_dep (f := fun b (p : ℝ × Path) =>
      M.Dom.indicator (fun q => M.cderiv b q.1 q.2) (M.Xp t a j c p.1 p.2, t + p.1))
      (measurable_state j)
      (fun b => (measurable_indicator_of_continuousOn' M.isOpen_Dom.measurableSet
        (hcd b)).comp hpath)
  exact (measurable_const.sub (M.hr_meas.comp (measurable_const.add measurable_fst))).add hind

/-- The discount factor is jointly measurable. -/
lemma measurable_DscD (hc : Measurable (Function.uncurry c))
    (hcd : ∀ i, ContinuousOn (fun q : ℝ × ℝ => M.cderiv i q.1 q.2) M.Dom) :
    Measurable fun p : ℝ × Path => M.Dsc t a j c p.1 p.2 := by
  have h := measurable_intervalIntegral_param (f := fun u ω => M.xip t a j c u ω)
    (measurable_xipD hc hcd)
  have e : (fun p : ℝ × Path => M.Dsc t a j c p.1 p.2) =
      fun p => exp (-∫ τ in (0:ℝ)..p.1, M.xip t a j c τ p.2) := rfl
  rw [e]
  exact h.neg.exp

/-- The rate `ξ` along the path at a date `u < s` depends only on the history before `s`. -/
lemma xip_sameBefore (hc : IsPlan c) {s u : ℝ} (hu0 : 0 ≤ u) (hus : u < s) {ω ω' : Path}
    (hω : Nice ω) (hω' : Nice ω') (h : SameBefore s ω ω') :
    M.xip t a j c u ω = M.xip t a j c u ω' := by
  unfold xip
  rw [state_sameBefore hu0 hus h, Xp_sameBefore hc hu0 hus.le hω hω' h]

/-- The discount factor at `s > 0` depends only on the history strictly before `s`. -/
lemma Dsc_sameBefore (hc : IsPlan c) {s : ℝ} (hs : 0 < s) {ω ω' : Path}
    (hω : Nice ω) (hω' : Nice ω') (h : SameBefore s ω ω') :
    M.Dsc t a j c s ω = M.Dsc t a j c s ω' := by
  have e : ∫ u in (0:ℝ)..s, M.xip t a j c u ω = ∫ u in (0:ℝ)..s, M.xip t a j c u ω' :=
    intervalIntegral.integral_congr_Ioo_of_le hs.le fun u hu =>
      xip_sameBefore hc hu.1.le hu.2 hω hω' h
  unfold Dsc
  rw [e]

lemma Dsc_zero (ω : Path) : M.Dsc t a j c 0 ω = 1 := by
  simp [Dsc]

/-- **The discount factor is absolutely continuous**, with derivative `-ξ Dsc` almost everywhere,
on an interval where `ξ` is integrable along the path. -/
lemma Dsc_ac {ω : Path} {β : ℝ}
    (hI : IntervalIntegrable (fun u => M.xip t a j c u ω) volume 0 β) :
    AbsolutelyContinuousOnInterval (fun u => M.Dsc t a j c u ω) 0 β ∧
      ∀ᵐ u, u ∈ uIcc 0 β → HasDerivAt (fun u => M.Dsc t a j c u ω)
        (-(M.xip t a j c u ω) * M.Dsc t a j c u ω) u := by
  have hIac := (hI.absolutelyContinuousOnInterval_intervalIntegral (c := 0) left_mem_uIcc).fun_neg
  obtain ⟨B, hB⟩ := hIac.exists_bound
  have hmaps : MapsTo (fun u => -∫ v in (0:ℝ)..u, M.xip t a j c v ω) (uIcc 0 β) (Icc (-B) B) :=
    fun u hu => by
      have := hB u hu
      rw [Real.norm_eq_abs] at this
      exact abs_le.mp this
  have hac := (lipschitzOn_exp B).comp_absolutelyContinuousOnInterval hmaps hIac
  refine ⟨hac, ?_⟩
  filter_upwards [hI.ae_hasDerivAt_integral] with u hu huI
  have h1 := (hu huI 0 left_mem_uIcc).neg.exp
  change HasDerivAt (fun u => exp (-∫ v in (0:ℝ)..u, M.xip t a j c v ω)) _ u
  convert h1 using 1
  simp only [Dsc, Pi.neg_apply]
  ring

/-! ## Bounds on wealth along a path -/

/-- An upper bound on wealth on `[0, T]` for plans with nonnegative consumption. -/
noncomputable def Abar (M : Model) (a : ℝ) : ℝ :=
  exp (M.rhat * M.T) * (|a| + M.T * (exp (M.rhat * M.T) * M.y true))

lemma Abar_nonneg (a : ℝ) : 0 ≤ M.Abar a := by
  unfold Abar
  have := M.hT.le; have := M.y_nonneg true
  positivity

/-- **Wealth is at most `Abar` on `[0, T - t]`** along a path on which consumption is integrable. -/
lemma Xp_le_Abar (ht : 0 ≤ t) (hc0 : ∀ σ ω, 0 ≤ c σ ω) {ω : Path}
    (hI : IntervalIntegrable (fun τ => c τ ω) volume 0 (M.T - t)) {u : ℝ}
    (hu : u ∈ Icc 0 (M.T - t)) : M.Xp t a j c u ω ≤ M.Abar a := by
  have huT : u ≤ M.T := by linarith [hu.2]
  have hE : ∀ τ ∈ Icc 0 u, exp (-M.Dt t τ) ≤ exp (M.rhat * M.T) := fun τ hτ => by
    refine exp_le_exp.mpr ?_
    have h1 := M.Dt_abs_le t τ hτ.1
    have h2 : M.rhat * τ ≤ M.rhat * M.T := mul_le_mul_of_nonneg_left (hτ.2.trans huT) M.rhat_nonneg
    linarith [neg_abs_le (M.Dt t τ), neg_le_abs (M.Dt t τ)]
  have hgI : IntervalIntegrable (fun τ => exp (-M.Dt t τ) * (M.y (state j τ ω) - c τ ω))
      volume 0 u := M.intervalIntegrable_wealth_t hu hI
  have hint : ∫ τ in (0:ℝ)..u, exp (-M.Dt t τ) * (M.y (state j τ ω) - c τ ω) ≤
      u * (exp (M.rhat * M.T) * M.y true) := by
    have h := intervalIntegral.integral_mono_on hu.1 hgI
      (intervalIntegrable_const (c := exp (M.rhat * M.T) * M.y true)) fun τ hτ => by
        have h1 := hE τ hτ
        have h2 := M.y_le (state j τ ω)
        have h3 := M.y_nonneg (state j τ ω)
        have h4 := hc0 τ ω
        have h5 := exp_pos (-M.Dt t τ)
        calc exp (-M.Dt t τ) * (M.y (state j τ ω) - c τ ω) ≤ exp (-M.Dt t τ) * M.y true :=
              mul_le_mul_of_nonneg_left (by linarith) h5.le
          _ ≤ exp (M.rhat * M.T) * M.y true :=
              mul_le_mul_of_nonneg_right h1 (M.y_nonneg true)
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h
    exact h
  have hXu : M.Xp t a j c u ω = exp (M.Dt t u) *
      (a + ∫ τ in (0:ℝ)..u, exp (-M.Dt t τ) * (M.y (state j τ ω) - c τ ω)) := rfl
  rw [hXu]
  set A := a + ∫ τ in (0:ℝ)..u, exp (-M.Dt t τ) * (M.y (state j τ ω) - c τ ω) with hA
  rcases le_or_gt A 0 with hA0 | hA0
  · exact (mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le hA0).trans (Abar_nonneg a)
  · have hEu : exp (M.Dt t u) ≤ exp (M.rhat * M.T) := by
      refine exp_le_exp.mpr ?_
      have h1 := M.Dt_abs_le t u hu.1
      have h2 : M.rhat * u ≤ M.rhat * M.T := mul_le_mul_of_nonneg_left huT M.rhat_nonneg
      linarith [le_abs_self (M.Dt t u)]
    have hAle : A ≤ |a| + M.T * (exp (M.rhat * M.T) * M.y true) := by
      have : u * (exp (M.rhat * M.T) * M.y true) ≤ M.T * (exp (M.rhat * M.T) * M.y true) :=
        mul_le_mul_of_nonneg_right huT (by have := M.y_nonneg true; positivity)
      linarith [le_abs_self a]
    unfold Abar
    exact mul_le_mul hEu hAle hA0.le (exp_pos _).le

/-- On `[0, hit δ σ₁]`, wealth is at least `δ`, along a path that is continuous on `[0, σ₁]` and
starts above `δ`. -/
lemma le_Xp_of_le_hit {δ σ1 : ℝ} (hσ1 : 0 ≤ σ1) (hδa : δ < a) {ω : Path}
    (hcont : ContinuousOn (fun u => M.Xp t a j c u ω) (Icc 0 σ1)) {u : ℝ}
    (hu : u ∈ Icc 0 (M.hit t a j c δ σ1 ω)) : δ ≤ M.Xp t a j c u ω := by
  rcases lt_or_eq_of_le hu.2 with hlt | heq
  · exact (Xp_gt_of_lt_hit hσ1 hu.1 hlt).le
  · rw [heq]
    by_cases hr : M.Reach t a j c δ σ1 ω
    · exact (Xp_hit_eq hσ1 hδa hcont hr).1.ge
    · rw [hit_of_not_reach hr]
      by_contra hlt
      push Not at hlt
      exact hr ⟨σ1, ⟨hσ1, le_rfl⟩, hlt.le⟩

/-! ## The stopping set -/

/-- **A countable description of `{(s, ω) | s ≤ hit δ σ₁ ω}`**: `s ≤ σ₁`, and for no `m` does
wealth reach `δ` within `[0, s - 1/(m+1)]`, written with rational dates as in
`reach_iff_rat`. It is measurable, it depends only on the path strictly before `s`, and along a
continuous path it is exactly `{s ≤ hit δ σ₁}` (`mem_stopSet_iff`). -/
def stopSet (M : Model) (t a : ℝ) (j : Bool) (c : ℝ → Path → ℝ) (δ σ1 : ℝ) : Set (ℝ × Path) :=
  {p | p.1 ≤ σ1 ∧ ¬ ∃ m : ℕ, ∀ n : ℕ, ∃ q : ℚ, 0 ≤ (q : ℝ) ∧ (q : ℝ) ≤ p.1 - 1 / (m + 1) ∧
    M.Xp t a j c q p.2 < δ + 1 / (n + 1)}

lemma mem_stopSet_iff {δ σ1 : ℝ} (hσ1 : 0 ≤ σ1) {ω : Path}
    (hcont : ContinuousOn (fun u => M.Xp t a j c u ω) (Icc 0 σ1)) (s : ℝ) :
    (s, ω) ∈ M.stopSet t a j c δ σ1 ↔ s ≤ M.hit t a j c δ σ1 ω := by
  constructor
  · rintro ⟨hs, hnot⟩
    unfold hit
    refine le_csInf ⟨σ1, Or.inr rfl⟩ fun x hx => ?_
    rcases hx with hx | hx
    · by_contra hlt
      push Not at hlt
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
      have hxm : x ≤ s - 1 / ((m : ℝ) + 1) := by linarith
      have h0 : 0 ≤ s - 1 / ((m : ℝ) + 1) := hx.1.1.trans hxm
      have hσ : s - 1 / ((m : ℝ) + 1) ≤ σ1 := by
        have : 0 < 1 / ((m : ℝ) + 1) := by positivity
        linarith
      have hreach : M.Reach t a j c δ (s - 1 / ((m : ℝ) + 1)) ω := ⟨x, ⟨hx.1.1, hxm⟩, hx.2⟩
      exact hnot ⟨m, (reach_iff_rat h0 (hcont.mono (Icc_subset_Icc le_rfl hσ))).mp hreach⟩
    · rw [mem_singleton_iff.mp hx]; exact hs
  · intro hs
    have hθ := hit_mem (M := M) (t := t) (a := a) (j := j) (c := c) (δ := δ) hσ1 ω
    refine ⟨hs.trans hθ.2, ?_⟩
    rintro ⟨m, hm⟩
    obtain ⟨q, hq0, hqs, -⟩ := hm 0
    have h0 : 0 ≤ s - 1 / ((m : ℝ) + 1) := hq0.trans hqs
    have hlt : s - 1 / ((m : ℝ) + 1) < s := by
      have : 0 < 1 / ((m : ℝ) + 1) := by positivity
      linarith
    have hσ : s - 1 / ((m : ℝ) + 1) ≤ σ1 := (hlt.le.trans hs).trans hθ.2
    obtain ⟨x, hx, hxδ⟩ := (reach_iff_rat h0 (hcont.mono (Icc_subset_Icc le_rfl hσ))).mpr hm
    have : M.hit t a j c δ σ1 ω ≤ x :=
      csInf_le (hit_set_bdd hσ1 ω) (Or.inl ⟨⟨hx.1, hx.2.trans hσ⟩, hxδ⟩)
    linarith [hx.2]

lemma measurableSet_stopSet (hc : Measurable (Function.uncurry c)) (δ σ1 : ℝ) :
    MeasurableSet (M.stopSet t a j c δ σ1) := by
  have e : M.stopSet t a j c δ σ1 = {p : ℝ × Path | p.1 ≤ σ1} ∩
      (⋃ m : ℕ, ⋂ n : ℕ, ⋃ q : ℚ, {p : ℝ × Path | 0 ≤ (q : ℝ) ∧ (q : ℝ) ≤ p.1 - 1 / (m + 1) ∧
        M.Xp t a j c q p.2 < δ + 1 / (n + 1)})ᶜ := by
    ext p
    simp only [stopSet, mem_ofPred_eq, mem_inter_iff, mem_compl_iff, mem_iUnion, mem_iInter]
  rw [e]
  refine (measurableSet_le measurable_fst measurable_const).inter (MeasurableSet.compl ?_)
  refine MeasurableSet.iUnion fun m => MeasurableSet.iInter fun n =>
    MeasurableSet.iUnion fun q => ?_
  have h1 : MeasurableSet {p : ℝ × Path | (q : ℝ) ≤ p.1 - 1 / (m + 1)} :=
    measurableSet_le measurable_const (measurable_fst.sub measurable_const)
  have h2 : MeasurableSet {p : ℝ × Path | M.Xp t a j c q p.2 < δ + 1 / (n + 1)} :=
    measurableSet_lt ((measurable_Xp_at hc q).comp measurable_snd) measurable_const
  exact (MeasurableSet.const (0 ≤ (q : ℝ))).inter (h1.inter h2)

/-- Membership of `(s, ω)` in the stopping set depends only on the path strictly before `s`. -/
lemma stopSet_sameBefore (hc : IsPlan c) {δ σ1 s : ℝ} {ω ω' : Path} (hω : Nice ω)
    (hω' : Nice ω') (h : SameBefore s ω ω') :
    (s, ω) ∈ M.stopSet t a j c δ σ1 ↔ (s, ω') ∈ M.stopSet t a j c δ σ1 := by
  have key : ∀ q : ℚ, 0 ≤ (q : ℝ) → ∀ m : ℕ, (q : ℝ) ≤ s - 1 / (m + 1) →
      M.Xp t a j c q ω = M.Xp t a j c q ω' := fun q hq0 m hqs => by
    have : (q : ℝ) ≤ s := hqs.trans (by
      have : 0 < 1 / ((m : ℝ) + 1) := by positivity
      linarith)
    exact Xp_sameBefore hc hq0 this hω hω' h
  simp only [stopSet, mem_ofPred_eq]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun ⟨m, hm⟩ => h2 ⟨m, fun n => ?_⟩⟩
    obtain ⟨q, hq0, hqs, hX⟩ := hm n
    exact ⟨q, hq0, hqs, by rw [key q hq0 m hqs]; exact hX⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun ⟨m, hm⟩ => h2 ⟨m, fun n => ?_⟩⟩
    obtain ⟨q, hq0, hqs, hX⟩ := hm n
    exact ⟨q, hq0, hqs, by rw [← key q hq0 m hqs]; exact hX⟩

/-! ## The identity along one path -/

/-- The paths along which the pathwise identity is proved: holding times of the canonical space,
consumption integrable on `[0, T - t]`, and consumption given by the feedback rule at almost every
date of `(0, T - t)` at which wealth is above the limit. -/
structure GoodPath (M : Model) (t a : ℝ) (j : Bool) (c : ℝ → Path → ℝ) (ω : Path) : Prop where
  nice : Nice ω
  int : IntervalIntegrable (fun τ => c τ ω) volume 0 (M.T - t)
  feed : ∀ᵐ u, u ∈ Ioo 0 (M.T - t) → M.abar < M.Xp t a j c u ω →
    c u ω = M.cfun (state j u ω) (M.Xp t a j c u ω) (t + u)

/-- Almost every path is good for a feasible plan that follows the feedback rule. -/
lemma ae_goodPath15 (hf : M.Feasible t a j c)
    (hfeed : ∀ᵐ p ∂(M.meas j (M.T - t)), p.1 ∈ Ioo 0 (M.T - t) →
      M.abar < M.Xp t a j c p.1 p.2 →
        c p.1 p.2 = M.cfun (state j p.1 p.2) (M.Xp t a j c p.1 p.2) (t + p.1)) :
    ∀ᵐ ω ∂(M.P j), M.GoodPath t a j c ω := by
  unfold meas at hfeed
  have h1 := ae_ae_swap hfeed
  filter_upwards [M.ae_nice j, ae_goodPath hf, h1] with ω hn hI hfd
  refine ⟨hn, hI, ?_⟩
  rw [ae_restrict_iff' measurableSet_Icc] at hfd
  filter_upwards [hfd] with u hu huI
  exact hu (Ioo_subset_Icc_self huI) huI

/-- The drift of `f` along the path between switches, with consumption given by the feedback
rule: `∂ₜ f + s_j ∂ₐ f - ξ_j f` at the household's state. -/
noncomputable def pdrift (M : Model) (t a : ℝ) (j : Bool) (c : ℝ → Path → ℝ)
    (f fa ft : Bool → ℝ → ℝ → ℝ) (u : ℝ) (ω : Path) : ℝ :=
  ft (state j u ω) (M.Xp t a j c u ω) (t + u) +
    M.saving (state j u ω) (M.Xp t a j c u ω) (t + u) *
      fa (state j u ω) (M.Xp t a j c u ω) (t + u) -
    M.xi (state j u ω) (M.Xp t a j c u ω) (t + u) * f (state j u ω) (M.Xp t a j c u ω) (t + u)

/-- The jump of the discounted `f` at the `(k+1)`-th switch: from `f_{j_k}` to `f_{-j_k}` at
the current wealth and date, with `j_k = j xor (k mod 2)` the state after `k` switches. -/
noncomputable def pjump (M : Model) (t a : ℝ) (j : Bool) (c : ℝ → Path → ℝ)
    (f : Bool → ℝ → ℝ → ℝ) (k : ℕ) (ω : Path) : ℝ :=
  M.Dsc t a j c (jt (k + 1) ω) ω *
    (f (!xor j k.bodd) (M.Xp t a j c (jt (k + 1) ω) ω) (t + jt (k + 1) ω) -
      f (xor j k.bodd) (M.Xp t a j c (jt (k + 1) ω) ω) (t + jt (k + 1) ω))

section Segment

variable {δ σ1 : ℝ} {f fa ft : Bool → ℝ → ℝ → ℝ} {K : Set (ℝ × ℝ)} {L : ℝ≥0} {ω : Path}

/-- **The fundamental theorem of calculus between two switches.** On `[α, β] ⊆ [0, hit δ σ₁]`
with no switch inside, the discounted `f` changes by the integral of the discounted drift. -/
lemma segment15 (habar : M.abar = 0) (ht : t ∈ Ico 0 M.T) (hδ : 0 < δ)
    (hσ1 : σ1 ∈ Ico 0 (M.T - t))
    (hfd : ∀ i, ∀ q ∈ M.Dom, HasFDerivAt (fun q : ℝ × ℝ => f i q.1 q.2)
      (fa i q.1 q.2 • ContinuousLinearMap.fst ℝ ℝ ℝ +
        ft i q.1 q.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) q)
    (hLip : ∀ b, LipschitzOnWith L (fun q : ℝ × ℝ => f b q.1 q.2) K)
    (hg : M.GoodPath t a j c ω)
    (hK : ∀ u ∈ Icc 0 (M.hit t a j c δ σ1 ω), (M.Xp t a j c u ω, t + u) ∈ K)
    (hξ : IntervalIntegrable (fun u => M.xip t a j c u ω) volume 0 (M.hit t a j c δ σ1 ω))
    {b : Bool} {α β : ℝ} (h0α : 0 ≤ α) (hαβ : α ≤ β) (hβ : β ≤ M.hit t a j c δ σ1 ω)
    (hst : ∀ u ∈ Ioo α β, state j u ω = b) :
    IntervalIntegrable (fun u => M.Dsc t a j c u ω * M.pdrift t a j c f fa ft u ω) volume α β ∧
      M.Dsc t a j c β ω * f b (M.Xp t a j c β ω) (t + β) -
          M.Dsc t a j c α ω * f b (M.Xp t a j c α ω) (t + α) =
        ∫ u in α..β, M.Dsc t a j c u ω * M.pdrift t a j c f fa ft u ω := by
  have hθm := hit_mem (M := M) (t := t) (a := a) (j := j) (c := c) (δ := δ) hσ1.1 ω
  have hH : 0 ≤ M.T - t := hσ1.1.trans hσ1.2.le
  have hβθ : β ≤ σ1 := hβ.trans hθm.2
  have hsub : uIcc α β ⊆ uIcc 0 (M.hit t a j c δ σ1 ω) := by
    rw [uIcc_of_le hαβ, uIcc_of_le hθm.1]; exact Icc_subset_Icc h0α hβ
  have hsubH : uIcc α β ⊆ uIcc 0 (M.T - t) := by
    rw [uIcc_of_le hαβ, uIcc_of_le hH]; exact Icc_subset_Icc h0α (hβθ.trans hσ1.2.le)
  obtain ⟨hXac, hXd⟩ := Xp_ac (M := M) (t := t) (a := a) (j := j) hH hg.int
  obtain ⟨hDac, hDd⟩ := Dsc_ac hξ
  -- the path is above the limit before `T` strictly inside the segment
  have hDom : ∀ u ∈ Ioo α β, (M.Xp t a j c u ω, t + u) ∈ M.Dom := fun u hu => by
    have hXu := Xp_gt_of_lt_hit hσ1.1 (h0α.trans hu.1.le) (lt_of_lt_of_le hu.2 hβ)
    refine ⟨?_, ?_, ?_⟩
    · change M.abar < M.Xp t a j c u ω; rw [habar]; exact hδ.trans hXu
    · linarith [ht.1, h0α, hu.1]
    · linarith [hu.2, hβθ, hσ1.2]
  obtain ⟨hI, heq⟩ := ftc_segment (D := fun u => M.Dsc t a j c u ω)
    (X := fun u => M.Xp t a j c u ω) (ξ := fun u => M.xip t a j c u ω)
    (X' := fun u => M.r (t + u) * M.Xp t a j c u ω + M.y (state j u ω) - c u ω)
    (F := fun q => f b q.1 q.2) (Fa := fun q => fa b q.1 q.2) (Ft := fun q => ft b q.1 q.2)
    (K := K) (L := L) (t := t) hαβ (hDac.mono hsub) (hDd.mono fun u h hu => h (hsub hu))
    (hXac.mono hsubH) (hXd.mono fun u h hu => h (hsubH hu)) (hLip b)
    (fun u hu => hK u ⟨h0α.trans hu.1, hu.2.trans hβ⟩) (fun u hu => hfd b _ (hDom u hu))
  -- with the feedback rule, the integrand is the discounted drift
  have hne : ∀ᵐ u : ℝ, u ≠ β := by simp [ae_iff, measure_singleton]
  have hae : ∀ᵐ u, u ∈ Ι α β → M.Dsc t a j c u ω *
      (ft b (M.Xp t a j c u ω) (t + u) +
        (M.r (t + u) * M.Xp t a j c u ω + M.y (state j u ω) - c u ω) *
          fa b (M.Xp t a j c u ω) (t + u) -
        M.xip t a j c u ω * f b (M.Xp t a j c u ω) (t + u)) =
      M.Dsc t a j c u ω * M.pdrift t a j c f fa ft u ω := by
    filter_upwards [hg.feed, hne] with u hfu hub huI
    rw [uIoc_of_le hαβ] at huI
    have hu : u ∈ Ioo α β := ⟨huI.1, lt_of_le_of_ne huI.2 hub⟩
    have hD := hDom u hu
    have hsu := hst u hu
    have hcu := hfu ⟨lt_of_le_of_lt h0α hu.1, by linarith [hu.2, hβθ, hσ1.2]⟩ hD.1
    have hxi : M.xip t a j c u ω =
        M.ρ - M.r (t + u) + M.cderiv (state j u ω) (M.Xp t a j c u ω) (t + u) := by
      unfold xip; rw [indicator_of_mem hD]
    rw [hxi, hcu]
    simp only [pdrift, saving, xi, hsu]
    ring
  exact ⟨hI.congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr hae),
    heq.trans (intervalIntegral.integral_congr_ae hae)⟩

/-- The induction behind `pathwise15`: on the `n`-th holding interval. -/
lemma pathwise15_aux (habar : M.abar = 0) (ht : t ∈ Ico 0 M.T) (hδ : 0 < δ)
    (hσ1 : σ1 ∈ Ico 0 (M.T - t))
    (hfd : ∀ i, ∀ q ∈ M.Dom, HasFDerivAt (fun q : ℝ × ℝ => f i q.1 q.2)
      (fa i q.1 q.2 • ContinuousLinearMap.fst ℝ ℝ ℝ +
        ft i q.1 q.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) q)
    (hLip : ∀ b, LipschitzOnWith L (fun q : ℝ × ℝ => f b q.1 q.2) K)
    (hg : M.GoodPath t a j c ω)
    (hK : ∀ u ∈ Icc 0 (M.hit t a j c δ σ1 ω), (M.Xp t a j c u ω, t + u) ∈ K)
    (hξ : IntervalIntegrable (fun u => M.xip t a j c u ω) volume 0 (M.hit t a j c δ σ1 ω))
    (n : ℕ) : ∀ u, jt n ω ≤ u → u ≤ jt (n + 1) ω → u ≤ M.hit t a j c δ σ1 ω →
      IntervalIntegrable (fun s => M.Dsc t a j c s ω * M.pdrift t a j c f fa ft s ω) volume 0 u ∧
        M.Dsc t a j c u ω * f (xor j n.bodd) (M.Xp t a j c u ω) (t + u) - f j a t =
          (∫ s in (0:ℝ)..u, M.Dsc t a j c s ω * M.pdrift t a j c f fa ft s ω) +
            ∑ k ∈ Finset.range n, M.pjump t a j c f k ω := by
  induction n with
  | zero =>
    intro u hu1 hu2 hut
    have hu : 0 ≤ u := by simpa using hu1
    obtain ⟨hI, hid⟩ := segment15 (b := j) habar ht hδ hσ1 hfd hLip hg hK hξ le_rfl hu hut
      (fun s hs => by
        have hs' : s < ω 0 := lt_of_lt_of_le hs.2 (by simpa using hu2)
        simp [state, njumps_eq_zero_of_lt hs'])
    refine ⟨hI, ?_⟩
    rw [Dsc_zero, Xp_zero, add_zero, one_mul] at hid
    simp only [Nat.bodd_zero, Bool.xor_false, Finset.range_zero, Finset.sum_empty, add_zero]
    exact hid
  | succ n ih =>
    intro u hu1 hu2 hut
    set v := jt (n + 1) ω with hv
    have hv0 : 0 ≤ v := jt_nonneg hg.nice (n + 1)
    have hvu : v ≤ u := hu1
    have hnv : jt n ω ≤ v := jt_mono hg.nice.nonneg (Nat.le_succ n)
    obtain ⟨hIv, hidv⟩ := ih v hnv le_rfl (hvu.trans hut)
    obtain ⟨hIvu, hid⟩ := segment15 (b := xor j (n + 1).bodd) habar ht hδ hσ1 hfd hLip hg hK hξ
      hv0 hvu hut (fun s hs => state_eq_of_mem hg.nice hs.1.le (lt_of_lt_of_le hs.2 hu2))
    refine ⟨hIv.trans hIvu, ?_⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals hIv hIvu, Finset.sum_range_succ]
    have hb : xor j (n + 1).bodd = !xor j n.bodd := by
      rw [Nat.bodd_succ]; cases j <;> cases n.bodd <;> rfl
    rw [hb] at hid
    have hj : M.pjump t a j c f n ω = M.Dsc t a j c v ω *
        (f (!xor j n.bodd) (M.Xp t a j c v ω) (t + v) -
          f (xor j n.bodd) (M.Xp t a j c v ω) (t + v)) := rfl
    rw [hb, hj]
    linarith [hidv, hid]

/-- **Dynkin's identity along one path**, stopped at `θ = hit δ σ₁`: the discounted `f` at `θ`
minus `f_j(a, t)` is the integral of the discounted drift up to `θ` plus the jumps of the
discounted `f` at the switches by `θ`. -/
theorem pathwise15 (habar : M.abar = 0) (ht : t ∈ Ico 0 M.T) (hδ : 0 < δ)
    (hσ1 : σ1 ∈ Ico 0 (M.T - t))
    (hfd : ∀ i, ∀ q ∈ M.Dom, HasFDerivAt (fun q : ℝ × ℝ => f i q.1 q.2)
      (fa i q.1 q.2 • ContinuousLinearMap.fst ℝ ℝ ℝ +
        ft i q.1 q.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) q)
    (hLip : ∀ b, LipschitzOnWith L (fun q : ℝ × ℝ => f b q.1 q.2) K)
    (hg : M.GoodPath t a j c ω)
    (hK : ∀ u ∈ Icc 0 (M.hit t a j c δ σ1 ω), (M.Xp t a j c u ω, t + u) ∈ K)
    (hξ : IntervalIntegrable (fun u => M.xip t a j c u ω) volume 0 (M.hit t a j c δ σ1 ω)) :
    IntervalIntegrable (fun s => M.Dsc t a j c s ω * M.pdrift t a j c f fa ft s ω) volume 0
        (M.hit t a j c δ σ1 ω) ∧
      M.Dsc t a j c (M.hit t a j c δ σ1 ω) ω * M.along t a j c f (M.hit t a j c δ σ1 ω) ω -
          f j a t =
        (∫ s in (0:ℝ)..(M.hit t a j c δ σ1 ω),
          M.Dsc t a j c s ω * M.pdrift t a j c f fa ft s ω) +
          ∑ k ∈ Finset.range (njumps (M.hit t a j c δ σ1 ω) ω), M.pjump t a j c f k ω := by
  have hθm := hit_mem (M := M) (t := t) (a := a) (j := j) (c := c) (δ := δ) hσ1.1 ω
  obtain ⟨h1, h2⟩ := hg.nice.njumps_spec hθm.1
  exact pathwise15_aux habar ht hδ hσ1 hfd hLip hg hK hξ _ _ h1 h2.le le_rfl

end Segment

end Model

end MFG.Household
