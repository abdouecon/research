import MFGExistence.Lemma15Repr
import MFGExistence.Assumption2Facts
import MFGExistence.Sec53Statements
import MFGExistence.Prop11iFeedState

/-!
# Lemma 15 (the response to future rates shrinks with the horizon), for the model

`Model.lemma15_of_dynkin`: with `a̲ = 0` and `γ ≤ 1`, under Assumption 2 as stated in the paper
(v13), Lemma 15 holds (`Lemma15Stmt`), given Dynkin's formula along the optimal path in the form
`DynkinProvider`, which `Dynkin15.lean` proves (`dynkinAt_of_feedback`); `Lemma15Final.lean`
combines the two into `Model.lemma15`.

The proof follows the paper's:

* the HJB equation holds classically above the limit (`hjb_classical_of_regular`, from the viscosity
  property of Lemma 25 and part (a)); differentiating it in `a` gives the equation for `μ`
  (`mu_equation`, with the mixed derivative from Schwarz's theorem), and differentiating that in
  the rate path gives the equation for `ζ` (`zeta_equation`, part (c));
* for a direction `h` that vanishes after `T' < T`, `ζ = 0` from `T'` on, because the value from
  a date depends only on the later rates (`v_congr_tail`); Dynkin's formula for `ζ`, stopped when
  wealth first reaches `δ` or at `T'`, and part (d) as `δ → 0` give
  `ζ(a, t) = ∫ h(s) G_t(s) ds` (`zeta_repr`);
* `N ≥ 0` because consumption is concave and `γ ≤ 1` (`Nfun_nonneg`), and the drift of
  `e^{-∫ξ} N` is `-e^{-∫ξ} ∂ₐc (u'(c)/(IES c)) (y + (IES - 1) c) < 0` because `∂ₐc > 0`
  (part (b)); Dynkin's formula for `N` and monotone convergence as `δ → 0` make `G_t` nonnegative,
  nonincreasing, and strictly decreasing where the household is alive with positive probability
  (`kernel_props`). This step does not use part (d).
-/

namespace MFG.Household

open MeasureTheory ProbabilityTheory Set Real Filter Topology

namespace Model

/-- **Dynkin's formula along the optimal path**, in the form the proof of Lemma 15 uses: for a plan
that follows the feedback rule above the limit, with consumption and `∂ₐc` continuous on
`(a̲, ∞) × [0, T)`, and a function `f` continuous with continuous partial derivatives there
(differentiable above the limit before `T`), Dynkin's formula stopped when wealth first reaches
`δ` or at a date before `T` holds (`DynkinAt`). -/
def DynkinProvider : Prop :=
  ∀ (M : Model), M.abar = 0 → ∀ (t a : ℝ) (j : Bool), t ∈ Ico 0 M.T → 0 < a →
    ∀ c : ℝ → Path → ℝ, IsPlan c → M.Feasible t a j c →
    (∀ᵐ p ∂(M.meas j (M.T - t)), p.1 ∈ Ioo 0 (M.T - t) → M.abar < M.Xp t a j c p.1 p.2 →
      c p.1 p.2 = M.cfun (state j p.1 p.2) (M.Xp t a j c p.1 p.2) (t + p.1)) →
    (∀ i, ContinuousOn (fun q : ℝ × ℝ => M.cfun i q.1 q.2) M.DomC) →
    (∀ i, ContinuousOn (fun q : ℝ × ℝ => M.cderiv i q.1 q.2) M.DomC) →
    ∀ f fa ft : Bool → ℝ → ℝ → ℝ,
    (∀ i, ContinuousOn (fun q : ℝ × ℝ => f i q.1 q.2) M.DomC) →
    (∀ i, ContinuousOn (fun q : ℝ × ℝ => fa i q.1 q.2) M.DomC) →
    (∀ i, ContinuousOn (fun q : ℝ × ℝ => ft i q.1 q.2) M.DomC) →
    (∀ i, ∀ q ∈ M.Dom, HasFDerivAt (fun q : ℝ × ℝ => f i q.1 q.2)
      (fa i q.1 q.2 • ContinuousLinearMap.fst ℝ ℝ ℝ +
        ft i q.1 q.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) q) →
    M.DynkinAt t a j c f fa ft

/-- **The drift of `N` is negative** when `γ ≤ 1` and `∂ₐc > 0`. -/
theorem drift_N_neg (M : Model) (hγ1 : M.γ ≤ 1) {j : Bool} {a s : ℝ} (h0s : 0 ≤ s)
    (hsT : s < M.T) (ha : M.abar < a)
    (htw : HasDerivAt (fun x => M.vderiv j x s) (M.vderiv2 j a s) a)
    (hcd : 0 < M.cderiv j a s) :
    -M.cderiv j a s * M.vderiv j a s + (M.y j - M.cfun j a s) * M.vderiv2 j a s < 0 := by
  rw [M.gen_N_eq_drift h0s hsT ha htw]
  have hc := M.cfun_pos h0s hsT ha j
  have hμ := M.vderiv_pos h0s hsT ha j
  have hγ := M.hγ
  have hies : 0 ≤ 1 / M.γ - 1 := by
    rw [sub_nonneg, le_div_iff₀ hγ, one_mul]; exact hγ1
  have hy := M.y_pos j
  have h1 : 0 < M.vderiv j a s / (1 / M.γ * M.cfun j a s) := by positivity
  have h2 : 0 < M.y j + (1 / M.γ - 1) * M.cfun j a s := by
    have := mul_nonneg hies hc.le; linarith
  have h3 : 0 < M.cderiv j a s * (M.vderiv j a s / (1 / M.γ * M.cfun j a s)) *
      (M.y j + (1 / M.γ - 1) * M.cfun j a s) := by positivity
  linarith

variable {P : Primitives}

/-- The rate path `r + ε h` agrees with `r` from the date `s` on when `h` vanishes there. -/
lemma pert_r_eq_of_zero (M : Model) {h : ℝ → ℝ} (hh : Measurable h) (ε : ℝ) {u : ℝ}
    (hu : h u = 0) : (M.pert h hh ε).r u = M.widen.r u := by
  change max M.widen.rlo (min M.widen.rhi (M.widen.r u + ε * h u)) = M.widen.r u
  rw [hu, mul_zero, add_zero, min_eq_right (M.widen.hr_hi u), max_eq_right (M.widen.hr_lo u)]

/-- **`ζ = 0` from `T'` on**: if `h` vanishes after `T'`, the marginal value of wealth at the dates
of `[T', T]` does not respond to the rate path in the direction `h`. -/
lemma zeta_zero_of_tail (M : Model) {h : ℝ → ℝ} (hh : Measurable h) {T' : ℝ}
    (hhT' : ∀ s, T' ≤ s → h s = 0) {ζ : Bool → ℝ → ℝ → ℝ} {i : Bool} {x s : ℝ}
    (hs : T' ≤ s) (hsT : s ≤ M.T)
    (hζ : HasDerivAt (fun ε => (M.pert h hh ε).vderiv i x s) (ζ i x s) 0) : ζ i x s = 0 := by
  have hconst : (fun ε => (M.pert h hh ε).vderiv i x s) = fun _ => M.widen.vderiv i x s := by
    funext ε
    unfold vderiv
    have hv : (fun y => ((M.pert h hh ε).v i y s).toReal) = fun y => (M.widen.v i y s).toReal := by
      funext y
      rw [v_congr_tail (M1 := M.pert h hh ε) (M2 := M.widen) rfl hsT
        (fun u hu => pert_r_eq_of_zero M hh ε (hhT' u (hs.trans hu))) i y]
    rw [hv]
  rw [hconst] at hζ
  exact hζ.unique (hasDerivAt_const 0 _)

/-- **Lemma 15 (the response to future rates shrinks with the horizon), for the model, given
Dynkin's formula.** With `a̲ = 0` and `γ ≤ 1`, under Assumption 2, for every continuous rate path,
date `t ∈ [0, T)`, state `(a, j)` with `a > 0` and optimal plan `c` from there: consumption at
`(a, j, t)` responds to a direction `h` that vanishes after some `T' < T` by
`∫_t^T h(s) G_t(s) ds / u''(c_j(a, t))`, and `G_t` is nonnegative, nonincreasing, and strictly
decreasing on `[s, s']` when `ℙ_t(τ > s') > 0`. -/
theorem lemma15_of_dynkin (hDyn : DynkinProvider) (habar : P.abar = 0) (hγ1 : P.γ ≤ 1)
    (A2 : Assumption2 P) : Lemma15Stmt P := by
  intro M hP hM t ht a ha j c hc hf hopt
  have habarM : M.abar = 0 := hP.2.2.2.2.1.trans habar
  have hγ1M : M.γ ≤ 1 := by rw [hP.2.2.2.1]; exact hγ1
  have haM : M.abar < a := by rw [habarM]; exact ha
  set M' := M.widen with hM'
  have hP' : M'.toPrimitives.SameEcon P := M.widen_sameEcon.trans hP
  have hM'c : M'.ContPath := M.widen_contPath hM
  have Rg : Regular M'.toPrimitives := regular_of_A2 A2 hP'
  have RgM : Regular M.toPrimitives := regular_of_A2 A2 hP
  have g1 : MixedDeriv M'.toPrimitives := mixedDeriv_of_A2 A2 hP'
  have g1M : MixedDeriv M.toPrimitives := mixedDeriv_of_A2 A2 hP
  have g5M : ThirdDeriv M.toPrimitives := thirdDeriv_of_A2 A2 hP
  -- the feedback rule, and the continuity of consumption and of `∂ₐc`
  have hfeed := M.feedback_state ht haM.le j hc hf hopt
  have hcc : ∀ i, ContinuousOn (fun q : ℝ × ℝ => M.cfun i q.1 q.2) M.DomC := fun i =>
    continuousOn_cfun_of_A2 A2 hP hM i
  have hcd : ∀ i, ContinuousOn (fun q : ℝ × ℝ => M.cderiv i q.1 q.2) M.DomC := fun i =>
    continuousOn_cderiv_of_A2 A2 hP hM i
  have hDyn' := hDyn M habarM t a j ht ha c hc hf hfeed hcc hcd
  -- the HJB equation and the equation for `N`
  have hjbM : ∀ i, ∀ q ∈ M.Dom, M.HJBAt i q.1 q.2 := fun i q hq =>
    M.hjb_classical_of_regular RgM hM hq
  have htw : ∀ i, ∀ q ∈ M.DomC, HasDerivAt (fun x => M.vderiv i x q.2) (M.vderiv2 i q.1 q.2)
      q.1 := fun i q hq => (A2.deriv_a M hP hM i q hq).1
  -- the derivatives of `N` in time, extended continuously to `t = 0`
  have hdt := fun i => A2.deriv_t M hP hM i
  choose vt vat va2t hder hvt hvat hva2t using hdt
  set Nt : Bool → ℝ → ℝ → ℝ := fun i x s => vat i x s + x * va2t i x s with hNt
  have hNdt : ∀ i, ∀ q ∈ M.Dom, M.Ndt i q.1 q.2 = Nt i q.1 q.2 := by
    intro i q hq
    have h3 := g5M M rfl hM i q hq
    have e1 : M.vmixed i q.1 q.2 = vat i q.1 q.2 := (hder i q hq).2.1.deriv
    have e2 : M.vmixed2 i q.1 q.2 = va2t i q.1 q.2 := h3.2.2.unique (hder i q hq).2.2
    simp only [Ndt, hNt, e1, e2]
  have hgenN_eq : ∀ i, ∀ q ∈ M.Dom, M.gen M.Nfun M.Nda Nt i q.1 q.2 =
      M.gen M.Nfun M.Nda M.Ndt i q.1 q.2 := by
    intro i q hq
    simp only [gen, hNdt i q hq]
  have hgenN : ∀ i, ∀ q ∈ M.Dom, M.gen M.Nfun M.Nda Nt i q.1 q.2 ≤ 0 := fun i q hq => by
    rw [hgenN_eq i q hq]
    exact (M.N_equation_of_regular RgM g1M g5M rfl hM hjbM hq).2 hγ1M
  have hgenN_neg : ∀ i, ∀ q ∈ M.Dom, M.gen M.Nfun M.Nda Nt i q.1 q.2 < 0 := fun i q hq => by
    rw [hgenN_eq i q hq, (M.N_equation_of_regular RgM g1M g5M rfl hM hjbM hq).1]
    exact M.drift_N_neg hγ1M hq.2.1.le hq.2.2 hq.1 (htw i q (M.Dom_subset_DomC hq))
      (cderiv_pos_of_A2 A2 hP hM (M.Dom_subset_DomC hq))
  have hNnn : ∀ i x s, M.abar < x → s ∈ Ico 0 M.T → 0 ≤ M.Nfun i x s :=
    fun i x s hx hs => M.Nfun_nonneg_of_regular RgM rfl hM hγ1M hs hx
  -- Dynkin's formula for `N`
  have hDN : M.DynkinAt t a j c M.Nfun M.Nda Nt := by
    refine hDyn' M.Nfun M.Nda Nt (fun i => continuousOn_Nfun_of_A2 A2 hP hM i)
      (fun i => continuousOn_Nda_of_A2 A2 hP hM i)
      (fun i => (hvat i).add (continuousOn_fst.mul (hva2t i))) fun i q hq => ?_
    refine MFG.hasFDerivAt_of_partials (f := M.Nfun i) (f1 := M.Nda i) (f2 := Nt i)
      M.isOpen_Dom (fun q hq => ?_) (fun q hq => ?_)
      ((continuousOn_Nda_of_A2 A2 hP hM i).mono M.Dom_subset_DomC)
      (((hvat i).add (continuousOn_fst.mul (hva2t i))).mono M.Dom_subset_DomC) hq
    · exact M.hasDerivAt_Nfun_a (htw i q (M.Dom_subset_DomC hq))
        (A2.deriv_a M hP hM i q (M.Dom_subset_DomC hq)).2
    · unfold Nfun
      exact (hder i q hq).2.1.add ((hder i q hq).2.2.const_mul q.1)
  -- the kernel
  obtain ⟨hK1, hK2, hK3⟩ := kernel_props habarM ht ha hc hf hDN hgenN hNnn
  refine ⟨fun h hd ⟨T', hT'T, hhT'⟩ => ?_, fun σ hσ => (hK1 σ hσ).2.2.1, hK2,
    fun σ σ' hσ hσσ' hσ' hpos => hK3 hgenN_neg σ σ' hσ hσσ' hσ' hpos⟩
  -- the response to a direction that vanishes after `T'`: choose `T'' ∈ (t, T)` with the same
  -- property
  set T'' := max T' ((t + M.T) / 2) with hT''
  have htT'' : t < T'' := lt_of_lt_of_le (by linarith [ht.2]) (le_max_right _ _)
  have hT''T : T'' < M.T := max_lt hT'T (by linarith [ht.2])
  have hhT'' : ∀ s, T'' ≤ s → h s = 0 := fun s hs => hhT' s ((le_max_left _ _).trans hs)
  obtain ⟨ζ, ζa, ζt, hζ⟩ := A2.rate M hP hM h hd
  -- part (c) for the model in the widened band, whose perturbations are `pert`
  have gap2 : M'.RateDeriv h hd.meas ζ ζa ζt := fun i =>
    ⟨fun x s hx hs => ((hζ i).1 (x, s) ⟨hx, hs⟩).1, fun q hq =>
      ⟨((hζ i).1 q (M.Dom_subset_DomC hq)).2, (hζ i).2.1 q hq,
        (hζ i).2.2.1 q (M.Dom_subset_DomC hq), (hζ i).2.2.2.1 q hq⟩⟩
  have hjbε : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ i, ∀ q ∈ M'.Dom, (M'.perturb h hd.meas ε).HJBAt i q.1 q.2 :=
    Eventually.of_forall fun ε i q hq =>
      (M'.perturb h hd.meas ε).hjb_classical_of_regular Rg
        (M'.perturb_contPath hM'c hd hd.meas ε) hq
  have hgenζ : ∀ i, ∀ q ∈ M.Dom, M.gen ζ ζa ζt i q.1 q.2 = -(h q.2) * M.Nfun i q.1 q.2 :=
    fun i q hq => M'.zeta_equation_of_regular Rg g1 rfl hM'c M.widen_inner hd hd.meas gap2 hjbε hq
  have hzero : ∀ i x s, M.abar < x → T'' ≤ s → s < M.T → ζ i x s = 0 :=
    fun i x s hx hs hsT => M.zeta_zero_of_tail hd.meas hhT'' hs hsT.le
      ((hζ i).1 (x, s) ⟨hx, ⟨by linarith [ht.1], hsT⟩⟩).1
  -- Dynkin's formula for `ζ`
  have hDζ : M.DynkinAt t a j c ζ ζa ζt := by
    refine hDyn' ζ ζa ζt (fun i => (hζ i).2.2.2.2.1) (fun i => (hζ i).2.2.2.2.2.1)
      (fun i => (hζ i).2.2.2.2.2.2.1) fun i q hq => ?_
    exact MFG.hasFDerivAt_of_partials (f := ζ i) (f1 := ζa i) (f2 := ζt i) M.isOpen_Dom
      (fun q hq => (hζ i).2.2.1 q (M.Dom_subset_DomC hq)) (fun q hq => (hζ i).2.2.2.1 q hq)
      ((hζ i).2.2.2.2.2.1.mono M.Dom_subset_DomC)
      ((hζ i).2.2.2.2.2.2.1.mono M.Dom_subset_DomC) hq
  have hVζ := (hζ j).2.2.2.2.2.2.2 t ht a haM c hc hf hopt
  obtain ⟨Kh, hKh⟩ := hd.bdd
  have hrep := zeta_repr habarM ht ha hc hf hd.meas hKh htT'' hT''T hhT'' hgenζ hzero hDζ hVζ
    hDN hgenN hNnn (fun b => (hcd b).mono M.Dom_subset_DomC)
    (fun b => (continuousOn_Nfun_of_A2 A2 hP hM b).mono M.Dom_subset_DomC)
  -- consumption is `μ^{-1/γ}`, and `μ` has derivative `ζ` in the rate path
  have hμ := ((hζ j).1 (a, t) ⟨haM, ht⟩).1
  have hμ0 : (M.pert h hd.meas 0).vderiv j a t = M.vderiv j a t := by
    unfold pert; rw [perturb_zero]; rfl
  have hpos : 0 < M.vderiv j a t := M.vderiv_pos ht.1 ht.2 haM j
  have hc' := hμ.rpow_const (p := -1 / M.γ) (Or.inl (by rw [hμ0]; exact hpos.ne'))
  rw [hμ0] at hc'
  have hcfun : (fun ε => (M.pert h hd.meas ε).cfun j a t) =
      fun ε => (M.pert h hd.meas ε).vderiv j a t ^ (-1 / M.γ) := rfl
  rw [hcfun]
  refine hc'.congr_deriv ?_
  -- the substitution `s = t + σ` and the algebra of `u''`
  have hsub : ∫ s in t..M.T, h s * M.Gker t a j c (s - t) =
      ∫ σ in (0 : ℝ)..(M.T - t), h (t + σ) * M.Gker t a j c σ := by
    have := intervalIntegral.integral_comp_add_left
      (fun s => h s * M.Gker t a j c (s - t)) t (a := (0 : ℝ)) (b := M.T - t)
    simp only [add_sub_cancel_left, add_zero, add_sub_cancel] at this
    exact this.symm
  rw [hsub, ← hrep]
  have hγ0 : 0 < M.γ := M.hγ
  set μ := M.vderiv j a t with hμdef
  have hcf : M.cfun j a t = μ ^ (-1 / M.γ) := rfl
  have e1 : (μ ^ (-1 / M.γ)) ^ (-M.γ - 1) = μ ^ (1 + 1 / M.γ) := by
    rw [← rpow_mul hpos.le]
    congr 1
    field_simp
    ring
  have e2 : μ ^ (-1 / M.γ - 1) = (μ ^ (1 + 1 / M.γ))⁻¹ := by
    rw [← rpow_neg hpos.le]
    congr 1
    ring
  have hm : 0 < μ ^ (1 + 1 / M.γ) := rpow_pos_of_pos hpos _
  rw [hcf, e1, e2]
  field_simp

end Model

end MFG.Household
