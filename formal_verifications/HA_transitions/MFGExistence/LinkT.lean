import MFGExistence.Lemma19

/-!
# Lemma 19 (ii) for the objective `J_r` of Section 2

The paper's objective is the payoff on the horizon `[0, T]` plus the stationary value `v∞` at the
state reached at `T`,
`J_r(c) = E[∫₀ᵀ e^{-ρt} u(c(t)) dt + e^{-ρT} v_{∞,j(T)}(a(T))]` (`Jr`), maximized over plans
that keep wealth above the limit on `[0, T]` (`PFeas`); `Vr` is its value. `Lemma19.lean` proves
existence and uniqueness of an optimal plan for the problem on `[0, ∞)` without terminal value
(`JI`, `VI`), under the rate path `r`, which equals `r∞` after `T` (`Tail`). This file links the
two problems, which gives Lemma 19 (ii) for `J_r` itself.

* `JI_le_Jr`: the payoff on `[0, ∞)` of a feasible plan is at most its value `J_r`, because,
  given the path up to `T`, the continuation of the plan after `T` is a plan of the stationary
  problem from the state reached at `T`, so it is worth at most `v∞` there (continuation plans
  and the Markov property at `T`, as in `dpp_upper`).
* `exists_ext_ge`: every plan feasible on `[0, T]` extends to a plan feasible on `[0, ∞)` whose
  payoff is at least `J_r`. The extension follows, after `T`, an optimal plan of the stationary
  problem for the population started from the law of the states reached at `T` (`exists_optI`
  for the model with the constant rate `r∞`), restarted at `T` by the Markov property
  (`lk_restart`). That optimal plan is worth at least `E v∞` because the population value is at
  least the average of the values of single households, by a wealth grid of nearly optimal plans
  and the Lipschitz bound on `v∞` (`lk_grid`).
* `Vr_eq_VI`: the two values coincide.
* `lemma19_ii`: **Lemma 19 (ii)** for `J_r`: an optimal plan exists, its value is finite, any two
  optimal plans agree almost everywhere on `[0, T]`, and with `γ ≥ 1` the optimal plan is positive
  almost everywhere. `optr_of_optI`: the optimal plan on `[0, ∞)` restricted to `[0, T]` is the
  optimal plan for `J_r`.
-/

namespace MFG.Household

open MeasureTheory ProbabilityTheory Set Real Filter Topology
open scoped ENNReal

/-! ## Measurability -/

/-- Joint measurability of `(σ, b) ↦ ∫₀^σ f(τ, b) dτ`. -/
private lemma lk_measurable_param {β : Type*} [MeasurableSpace β] {f : ℝ → β → ℝ}
    (hf : Measurable (Function.uncurry f)) :
    Measurable fun p : ℝ × β => ∫ τ in (0:ℝ)..p.1, f τ p.2 := by
  have hset : ∀ (lo hi : ℝ × β → ℝ), Measurable lo → Measurable hi →
      Measurable fun p : ℝ × β => ∫ τ in Ioc (lo p) (hi p), f τ p.2 := by
    intro lo hi hlo hhi
    let F : ℝ × β → ℝ → ℝ := fun p τ => if lo p < τ ∧ τ ≤ hi p then f τ p.2 else 0
    have hF : StronglyMeasurable (Function.uncurry F) := by
      refine Measurable.stronglyMeasurable (Measurable.ite ?_ ?_ measurable_const)
      · exact (measurableSet_lt (hlo.comp measurable_fst) measurable_snd).inter
          (measurableSet_le measurable_snd (hhi.comp measurable_fst))
      · exact hf.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))
    have h := (hF.integral_prod_right (ν := volume)).measurable
    convert h using 1
    funext p
    rw [← integral_indicator measurableSet_Ioc]
    congr 1; funext τ; simp [F, Set.indicator, Set.mem_Ioc]
  have h1 := hset (fun _ => 0) (fun p => p.1) measurable_const measurable_fst
  have h2 := hset (fun p => p.1) (fun _ => 0) measurable_fst measurable_const
  convert h1.sub h2 using 1
  funext p
  rfl

private lemma lk_measurable_state_pop :
    Measurable fun q : ℝ × (IState × Path) => state q.2.1.2 q.1 q.2.2 := by
  have h : Measurable fun z : Bool × (ℝ × Path) => Function.uncurry (state z.1) z.2 :=
    measurable_from_prod_countable_right (f := fun z : Bool × (ℝ × Path) =>
      Function.uncurry (state z.1) z.2) fun b => measurable_state b
  have hf : Measurable fun q : ℝ × (IState × Path) => (q.2.1.2, (q.1, q.2.2)) :=
    measurable_snd.fst.snd.prodMk (measurable_fst.prodMk measurable_snd.snd)
  have e : (fun q : ℝ × (IState × Path) => state q.2.1.2 q.1 q.2.2) =
      (fun z : Bool × (ℝ × Path) => Function.uncurry (state z.1) z.2) ∘
        (fun q : ℝ × (IState × Path) => (q.2.1.2, (q.1, q.2.2))) := rfl
  rw [e]
  exact h.comp hf

private lemma lk_measurable_stateT (h : ℝ) :
    Measurable fun p : IState × Path => state p.1.2 h p.2 := by
  have hg : Measurable fun p : IState × Path => ((h, p) : ℝ × (IState × Path)) :=
    (measurable_const (a := h)).prodMk measurable_id
  have e : (fun p : IState × Path => state p.1.2 h p.2) =
      (fun q : ℝ × (IState × Path) => state q.2.1.2 q.1 q.2.2) ∘
        (fun p : IState × Path => ((h, p) : ℝ × (IState × Path))) := rfl
  rw [e]
  exact lk_measurable_state_pop.comp hg

/-- Wealth at `σ ≥ 0` depends on the cumulative return only on `[0, σ]`. -/
private lemma lk_wealth_congr_D (y : Bool → ℝ) {D₁ D₂ : ℝ → ℝ} (a : ℝ) (j : Bool)
    (c : ℝ → Path → ℝ) {σ : ℝ} (hσ : 0 ≤ σ) (ω : Path) (hD : ∀ τ ∈ Icc 0 σ, D₁ τ = D₂ τ) :
    wealth y D₁ a j c σ ω = wealth y D₂ a j c σ ω := by
  unfold wealth
  rw [hD σ ⟨hσ, le_rfl⟩]
  congr 2
  refine intervalIntegral.integral_congr fun τ hτ => ?_
  rw [uIcc_of_le hσ] at hτ
  simp only [hD τ hτ]

/-! ## Shifts in time on half lines -/

private lemma lk_mp_add (T : ℝ) :
    MeasurePreserving (fun τ : ℝ => T + τ) (volume.restrict (Ioi 0)) (volume.restrict (Ioi T)) := by
  have h := (measurePreserving_add_left (volume : Measure ℝ) T).restrict_preimage
    (measurableSet_Ioi (a := T))
  have e : (fun τ : ℝ => T + τ) ⁻¹' Ioi T = Ioi 0 := by
    ext τ; simp only [mem_preimage, mem_Ioi]; constructor <;> intro h <;> linarith
  rwa [e] at h

private lemma lk_mp_sub (T : ℝ) :
    MeasurePreserving (fun σ : ℝ => σ - T) (volume.restrict (Ioi T)) (volume.restrict (Ioi 0)) := by
  have h := (measurePreserving_sub_right (volume : Measure ℝ) T).restrict_preimage
    (measurableSet_Ioi (a := (0:ℝ)))
  have e : (fun σ : ℝ => σ - T) ⁻¹' Ioi 0 = Ioi T := by
    ext σ; simp only [mem_preimage, mem_Ioi]; constructor <;> intro h <;> linarith
  rwa [e] at h

private lemma lk_integral_Ioi_shift (f : ℝ → ℝ) (T : ℝ) :
    ∫ σ in Ioi T, f σ = ∫ τ in Ioi 0, f (T + τ) :=
  ((lk_mp_add T).integral_comp' (f := MeasurableEquiv.addLeft T) f).symm

private lemma lk_integrableOn_Ioi_shift {f : ℝ → ℝ} {T : ℝ} (hf : IntegrableOn f (Ioi T)) :
    IntegrableOn (fun τ => f (T + τ)) (Ioi 0) :=
  ((lk_mp_add T).integrable_comp_emb (MeasurableEquiv.addLeft T).measurableEmbedding).mpr hf

private lemma lk_ae_Ioi_shift {q : ℝ → Prop} {T : ℝ} (h : ∀ᵐ σ ∂(volume.restrict (Ioi T)), q σ) :
    ∀ᵐ τ ∂(volume.restrict (Ioi (0:ℝ))), q (T + τ) := by
  rw [← (lk_mp_add T).map_eq] at h
  exact ae_of_ae_map (lk_mp_add T).measurable.aemeasurable h

private lemma lk_restrict_Ioi_zero : (volume.restrict (Ioi (0:ℝ))) = volume.restrict (Ici 0) :=
  Measure.restrict_congr_set Ioi_ae_eq_Ici

namespace Model

variable (M : Model)

private lemma lk_measurable_pw {c : ℝ → IState × Path → ℝ} (hc : Measurable (Function.uncurry c))
    (σ : ℝ) : Measurable fun p : IState × Path => M.pw c σ p := by
  have hf : Measurable (Function.uncurry fun (τ : ℝ) (p : IState × Path) =>
      exp (-M.Dt 0 τ) * (M.y (state p.1.2 τ p.2) - c τ p)) :=
    ((M.continuous_Dt 0).measurable.comp measurable_fst).neg.exp.mul
      (((measurable_from_top (f := M.y)).comp lk_measurable_state_pop).sub hc)
  have h2 := (lk_measurable_param hf).comp ((measurable_const (a := σ)).prodMk measurable_id)
  have e : (fun p : IState × Path => M.pw c σ p) = fun p => exp (M.Dt 0 σ) *
      (p.1.1 + ∫ τ in (0:ℝ)..σ, exp (-M.Dt 0 τ) * (M.y (state p.1.2 τ p.2) - c τ p)) := rfl
  rw [e]
  exact measurable_const.mul (measurable_fst.fst.add h2)

/-! ## The Markov property for the population -/

/-- The law of the path after `h`, given a household: the chain started in the state at `h`. -/
noncomputable def lkKer (h : ℝ) : Kernel (IState × Path) Path where
  toFun p := M.P (state p.1.2 h p.2)
  measurable' := (measurable_of_countable M.P).comp (lk_measurable_stateT h)

lemma lkKer_apply (h : ℝ) (p : IState × Path) : M.lkKer h p = M.P (state p.1.2 h p.2) := rfl

instance (h : ℝ) : IsMarkovKernel (M.lkKer h) :=
  ⟨fun p => by rw [lkKer_apply]; infer_instance⟩

private lemma lk_measurable_glueP (h : ℝ) :
    Measurable fun q : (IState × Path) × Path => (q.1.1, glue h q.1.2 q.2) :=
  measurable_fst.fst.prodMk ((measurable_glue h).comp (measurable_fst.snd.prodMk measurable_snd))

/-- **The Markov property at `h` for the population.** Given the household and its path up to
`h`, the path after `h` is the chain started in the state at `h`. -/
theorem lk_pmarkov (ν : Measure IState) [IsProbabilityMeasure ν] {h : ℝ} (hh : 0 ≤ h) :
    ((M.popP ν) ⊗ₘ M.lkKer h).map (fun q => (q.1.1, glue h q.1.2 q.2)) = M.popP ν := by
  ext A hA
  have hG := lk_measurable_glueP h
  rw [Measure.map_apply hG hA, Measure.compProd_apply (hG hA)]
  have hmeasF := Kernel.measurable_kernel_prodMk_left (κ := M.lkKer h) (hG hA)
  rw [popP, Measure.lintegral_compProd hmeasF, Measure.compProd_apply hA]
  refine lintegral_congr fun x => ?_
  have hAx : MeasurableSet (Prod.mk x ⁻¹' A) := measurable_prodMk_left hA
  have hm : ((M.P x.2) ⊗ₘ M.chainKer x.2 h).map (fun p => glue h p.1 p.2) (Prod.mk x ⁻¹' A) =
      M.P x.2 (Prod.mk x ⁻¹' A) := by rw [M.markov x.2 hh]
  rw [Measure.map_apply (measurable_glue h) hAx,
    Measure.compProd_apply ((measurable_glue h) hAx)] at hm
  rw [initKer_apply, ← hm]
  rfl

lemma lk_pmarkov_lintegral (ν : Measure IState) [IsProbabilityMeasure ν] {h : ℝ} (hh : 0 ≤ h)
    {G : IState × Path → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ p, G p ∂(M.popP ν) =
      ∫⁻ p, ∫⁻ ω', G (p.1, glue h p.2 ω') ∂(M.P (state p.1.2 h p.2)) ∂(M.popP ν) := by
  have hGm := lk_measurable_glueP h
  have hc : Measurable fun q : (IState × Path) × Path => G (q.1.1, glue h q.1.2 q.2) :=
    hG.comp hGm
  conv_lhs => rw [← M.lk_pmarkov ν hh]
  rw [lintegral_map hG hGm, Measure.lintegral_compProd hc]
  rfl

lemma lk_pmarkov_ae (ν : Measure IState) [IsProbabilityMeasure ν] {h : ℝ} (hh : 0 ≤ h)
    {q : IState × Path → Prop} (hq : ∀ᵐ p ∂(M.popP ν), q p) :
    ∀ᵐ p ∂(M.popP ν), ∀ᵐ ω' ∂(M.P (state p.1.2 h p.2)), q (p.1, glue h p.2 ω') := by
  rw [← M.lk_pmarkov ν hh] at hq
  exact Measure.ae_ae_of_ae_compProd (ae_of_ae_map (lk_measurable_glueP h).aemeasurable hq)

private lemma lk_pmarkov_integrable_comp (ν : Measure IState) [IsProbabilityMeasure ν] {h : ℝ}
    (hh : 0 ≤ h) {G : IState × Path → ℝ} (hG : Integrable G (M.popP ν)) :
    Integrable (fun q : (IState × Path) × Path => G (q.1.1, glue h q.1.2 q.2))
      ((M.popP ν) ⊗ₘ M.lkKer h) := by
  rw [← M.lk_pmarkov ν hh] at hG
  exact (integrable_map_measure hG.aestronglyMeasurable
    (lk_measurable_glueP h).aemeasurable).mp hG

lemma lk_pmarkov_integrable (ν : Measure IState) [IsProbabilityMeasure ν] {h : ℝ} (hh : 0 ≤ h)
    {G : IState × Path → ℝ} (hG : Integrable G (M.popP ν)) :
    (∀ᵐ p ∂(M.popP ν), Integrable (fun ω' => G (p.1, glue h p.2 ω'))
        (M.P (state p.1.2 h p.2))) ∧
      Integrable (fun p => ∫ ω', G (p.1, glue h p.2 ω') ∂(M.P (state p.1.2 h p.2)))
        (M.popP ν) := by
  have hc := M.lk_pmarkov_integrable_comp ν hh hG
  refine ⟨?_, ?_⟩
  · exact ((Measure.integrable_compProd_iff hc.aestronglyMeasurable).mp hc).1
  · have := (show Integrable (fun q : (IState × Path) × Path => G (q.1.1, glue h q.1.2 q.2))
      ((Kernel.const Unit (M.popP ν) ⊗ₖ Kernel.prodMkLeft Unit (M.lkKer h)) ()) from hc)
    have h2 := this.integral_compProd
    simpa [lkKer_apply] using h2

lemma lk_pmarkov_integral (ν : Measure IState) [IsProbabilityMeasure ν] {h : ℝ} (hh : 0 ≤ h)
    {G : IState × Path → ℝ} (hG : Integrable G (M.popP ν)) :
    ∫ p, G p ∂(M.popP ν) =
      ∫ p, ∫ ω', G (p.1, glue h p.2 ω') ∂(M.P (state p.1.2 h p.2)) ∂(M.popP ν) := by
  have hc := M.lk_pmarkov_integrable_comp ν hh hG
  have hG' := hG
  rw [← M.lk_pmarkov ν hh] at hG'
  conv_lhs => rw [← M.lk_pmarkov ν hh]
  rw [integral_map (lk_measurable_glueP h).aemeasurable hG'.aestronglyMeasurable,
    Measure.integral_compProd hc]
  rfl

/-- A property that holds almost surely under every `P i`, for every index, holds almost surely in
the population at an index chosen measurably from the initial state. -/
lemma lk_ae_family (ν : Measure IState) [IsProbabilityMeasure ν] {I : IState → Bool × ℕ}
    (hI : Measurable I) (hI1 : ∀ x, (I x).1 = x.2) {Good : Bool → ℕ → Path → Prop}
    (hG : ∀ i k, ∀ᵐ ω ∂(M.P i), Good i k ω) :
    ∀ᵐ p ∂(M.popP ν), Good (I p.1).1 (I p.1).2 p.2 := by
  obtain ⟨B, hBdef⟩ : ∃ B : Bool × ℕ → Set Path,
      B = fun ik => toMeasurable (M.P ik.1) {ω | ¬ Good ik.1 ik.2 ω} := ⟨_, rfl⟩
  have hBm : ∀ ik, MeasurableSet (B ik) := fun ik => by
    rw [hBdef]; exact measurableSet_toMeasurable _ _
  have hB0 : ∀ ik, M.P ik.1 (B ik) = 0 := fun ik => by
    rw [hBdef]; simp only
    rw [measure_toMeasurable]; exact ae_iff.mp (hG ik.1 ik.2)
  have hS : MeasurableSet {p : IState × Path | p.2 ∈ B (I p.1)} := by
    have e : {p : IState × Path | p.2 ∈ B (I p.1)} = ⋃ ik : Bool × ℕ, (I ⁻¹' {ik}) ×ˢ B ik := by
      ext p
      simp only [mem_ofPred_eq, mem_iUnion, mem_prod, mem_preimage, mem_singleton_iff]
      exact ⟨fun hp => ⟨I p.1, rfl, hp⟩, fun ⟨ik, h1, h2⟩ => h1 ▸ h2⟩
    rw [e]
    exact MeasurableSet.iUnion fun ik => (hI (measurableSet_singleton ik)).prod (hBm ik)
  have h0 : M.popP ν {p : IState × Path | p.2 ∈ B (I p.1)} = 0 := by
    rw [popP, Measure.compProd_apply hS]
    have : ∀ x : IState, M.initKer x (Prod.mk x ⁻¹' {p : IState × Path | p.2 ∈ B (I p.1)}) = 0 := by
      intro x
      rw [initKer_apply]
      have e : Prod.mk x ⁻¹' {p : IState × Path | p.2 ∈ B (I p.1)} = B (I x) := rfl
      rw [e, ← hI1 x]
      exact hB0 (I x)
    rw [lintegral_congr this, lintegral_zero]
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp h0] with p hp
  by_contra hng
  apply hp
  show p.2 ∈ B (I p.1)
  rw [hBdef]
  exact subset_toMeasurable _ _ hng

lemma lk_ae_nice (ν : Measure IState) [IsProbabilityMeasure ν] : ∀ᵐ p ∂(M.popP ν), Nice p.2 :=
  M.lk_ae_family ν (I := fun x => (x.2, 0)) (measurable_snd.prodMk measurable_const)
    (fun _ => rfl) (Good := fun _ _ ω => Nice ω) (fun i _ => M.ae_nice i)

lemma lk_pmarkov_shift_lintegral (ν : Measure IState) [IsProbabilityMeasure ν] {h : ℝ}
    (hh : 0 ≤ h) {F : (IState × Path) × Path → ℝ≥0∞} (hF : Measurable F)
    (hhist : ∀ x ω ω', Nice ω → Nice ω' → F ((x, glue h ω ω'), ω') = F ((x, ω), ω')) :
    ∫⁻ p, F (p, shift h p.2) ∂(M.popP ν) =
      ∫⁻ p, ∫⁻ ω', F (p, ω') ∂(M.P (state p.1.2 h p.2)) ∂(M.popP ν) := by
  have hG : Measurable fun p : IState × Path => F (p, shift h p.2) :=
    hF.comp (measurable_id.prodMk ((measurable_shift h).comp measurable_snd))
  rw [M.lk_pmarkov_lintegral ν hh hG]
  refine lintegral_congr_ae ?_
  filter_upwards [M.lk_ae_nice ν] with p hn
  refine lintegral_congr_ae ?_
  filter_upwards [M.ae_nice (state p.1.2 h p.2)] with ω' hn'
  rw [shift_glue hn hh hn', hhist p.1 p.2 ω' hn hn']

/-- **Restart at `h`.** If `X` is the state at `h` of a household, a function of its history up
to `h`, then the state at `h` and the path after `h` have the law of the population started from
the law of the states at `h`. -/
theorem lk_restart (ν : Measure IState) [IsProbabilityMeasure ν] {h : ℝ} (hh : 0 ≤ h)
    {X : IState × Path → IState} (hX : Measurable X) (hX2 : ∀ p, (X p).2 = state p.1.2 h p.2)
    (hXhist : ∀ x ω ω', Nice ω → Nice ω' → X (x, glue h ω ω') = X (x, ω)) :
    (M.popP ν).map (fun p => (X p, shift h p.2)) = M.popP ((M.popP ν).map X) := by
  have hZ : Measurable fun p : IState × Path => (X p, shift h p.2) :=
    hX.prodMk ((measurable_shift h).comp measurable_snd)
  ext A hA
  have hF : Measurable fun q : (IState × Path) × Path =>
      A.indicator (1 : IState × Path → ℝ≥0∞) (X q.1, q.2) :=
    (measurable_one.indicator hA).comp ((hX.comp measurable_fst).prodMk measurable_snd)
  have h1 := M.lk_pmarkov_shift_lintegral ν hh hF
    (fun x ω ω' hn hn' => by simp only [hXhist x ω ω' hn hn'])
  have hL : (M.popP ν).map (fun p => (X p, shift h p.2)) A =
      ∫⁻ p, A.indicator (1 : IState × Path → ℝ≥0∞) (X p, shift h p.2) ∂(M.popP ν) := by
    rw [Measure.map_apply hZ hA, ← lintegral_indicator_one (hZ hA)]
    rfl
  have hR : M.popP ((M.popP ν).map X) A =
      ∫⁻ p, M.P (X p).2 (Prod.mk (X p) ⁻¹' A) ∂(M.popP ν) := by
    rw [popP, Measure.compProd_apply hA,
      lintegral_map (Kernel.measurable_kernel_prodMk_left (κ := M.initKer) hA) hX]
    rfl
  rw [hL, hR, h1]
  refine lintegral_congr fun p => ?_
  rw [← hX2 p, ← lintegral_indicator_one (measurable_prodMk_left hA)]
  rfl

/-! ## The objective `J_r` -/

/-- Dates in `[0, T]` and households. -/
noncomputable def pmeasT (ν : Measure IState) : Measure (ℝ × (IState × Path)) :=
  (volume.restrict (Icc (0:ℝ) M.T)).prod (M.popP ν)

/-- The terminal value `v_{∞,j(T)}(a(T))` of household `p` under the plan `c`. -/
noncomputable def pterm (c : ℝ → IState × Path → ℝ) (p : IState × Path) : ℝ :=
  M.termF (state p.1.2 M.T p.2) (M.pw c M.T p)

open Classical in
/-- **The objective `J_r` of Section 2**, `E[∫₀ᵀ e^{-ρt} u(c(t)) dt + e^{-ρT} v_{∞,j(T)}(a(T))]`,
in the extended sense. -/
noncomputable def Jr (ν : Measure IState) (c : ℝ → IState × Path → ℝ) : EReal :=
  if M.PPos (M.pmeasT ν) c ∧ Integrable (M.prun c) (M.pmeasT ν) ∧
      Integrable (M.pterm c) (M.popP ν) then
    (((∫ q, M.prun c q ∂(M.pmeasT ν)) + exp (-(M.ρ * M.T)) * ∫ p, M.pterm c p ∂(M.popP ν) : ℝ) :
      EReal)
  else ⊥

/-- The value of `J_r` over plans that keep wealth above the limit on `[0, T]`. -/
noncomputable def Vr (ν : Measure IState) : EReal :=
  ⨆ (c : ℝ → IState × Path → ℝ) (_ : IsPPlan c ∧ M.PFeas ν c), M.Jr ν c

lemma Jr_eq {ν : Measure IState} {c : ℝ → IState × Path → ℝ} (hp : M.PPos (M.pmeasT ν) c)
    (hi : Integrable (M.prun c) (M.pmeasT ν)) (ht : Integrable (M.pterm c) (M.popP ν)) :
    M.Jr ν c = (((∫ q, M.prun c q ∂(M.pmeasT ν)) +
      exp (-(M.ρ * M.T)) * ∫ p, M.pterm c p ∂(M.popP ν) : ℝ) : EReal) := by
  classical
  unfold Jr; rw [ite_eq_left ⟨hp, hi, ht⟩]

lemma Jr_ne_bot {ν : Measure IState} {c : ℝ → IState × Path → ℝ} (h : M.Jr ν c ≠ ⊥) :
    M.PPos (M.pmeasT ν) c ∧ Integrable (M.prun c) (M.pmeasT ν) ∧
      Integrable (M.pterm c) (M.popP ν) := by
  classical
  unfold Jr at h
  split_ifs at h with hc
  · exact hc
  · exact absurd rfl h

lemma Jr_le_Vr {ν : Measure IState} {c : ℝ → IState × Path → ℝ} (hc : IsPPlan c)
    (hf : M.PFeas ν c) : M.Jr ν c ≤ M.Vr ν := by
  unfold Vr
  exact le_iSup₂_of_le (f := fun (c : ℝ → IState × Path → ℝ) (_ : IsPPlan c ∧ M.PFeas ν c) =>
    M.Jr ν c) c ⟨hc, hf⟩ le_rfl

/-- Dates after `T` and households. -/
noncomputable def lkTail (ν : Measure IState) : Measure (ℝ × (IState × Path)) :=
  (volume.restrict (Ioi M.T)).prod (M.popP ν)

lemma lk_pmeasI_eq (ν : Measure IState) [IsProbabilityMeasure ν] :
    M.pmeasI ν = M.pmeasT ν + M.lkTail ν := by
  have hU : Ici (0:ℝ) = Icc 0 M.T ∪ Ioi M.T := (Icc_union_Ioi_eq_Ici M.hT.le).symm
  have hD : Disjoint (Icc (0:ℝ) M.T) (Ioi M.T) :=
    Set.disjoint_left.mpr fun x h1 h2 => by linarith [h1.2, mem_Ioi.mp h2]
  unfold pmeasI pmeasT lkTail
  rw [hU, Measure.restrict_union hD measurableSet_Ioi, Measure.add_prod]

lemma lk_pmeasT_le (ν : Measure IState) [IsProbabilityMeasure ν] : M.pmeasT ν ≤ M.pmeasI ν := by
  rw [M.lk_pmeasI_eq ν]; exact Measure.le_add_right le_rfl

lemma lk_tail_le (ν : Measure IState) [IsProbabilityMeasure ν] : M.lkTail ν ≤ M.pmeasI ν := by
  rw [M.lk_pmeasI_eq ν]; exact Measure.le_add_left le_rfl

lemma lk_ae_pmeasT (ν : Measure IState) [IsProbabilityMeasure ν] :
    ∀ᵐ q ∂(M.pmeasT ν), q.1 ∈ Icc 0 M.T := by
  have hm : MeasurableSet {q : ℝ × (IState × Path) | q.1 ∈ Icc 0 M.T} :=
    measurable_fst measurableSet_Icc
  rw [pmeasT, Measure.ae_prod_iff_ae_ae hm]
  filter_upwards [ae_restrict_mem measurableSet_Icc] with σ hσ
  exact ae_of_all _ fun _ => hσ

lemma lk_ae_tail (ν : Measure IState) [IsProbabilityMeasure ν] :
    ∀ᵐ q ∂(M.lkTail ν), M.T < q.1 := by
  have hm : MeasurableSet {q : ℝ × (IState × Path) | M.T < q.1} :=
    measurableSet_lt measurable_const measurable_fst
  rw [lkTail, Measure.ae_prod_iff_ae_ae hm]
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with σ hσ
  exact ae_of_all _ fun _ => hσ

/-- Feasibility on `[0, ∞)` implies feasibility on `[0, T]`. -/
lemma lk_pfeas_of_pfeasI {ν : Measure IState} {c : ℝ → IState × Path → ℝ} (hf : M.PFeasI ν c) :
    M.PFeas ν c := by
  filter_upwards [hf] with p hp
  exact ⟨(hp M.T M.hT.le).1, fun σ hσ => (hp σ hσ.1).2⟩

/-- The bound `Ā` on wealth at `T` of Lemma 19 (i), for initial wealth at most `A₀`. -/
noncomputable def lkAmax (A0 : ℝ) : ℝ := exp (M.rhat * M.T) * (max A0 0 + M.y true * M.T)

lemma lk_wealthT_bounds {ν : Measure IState} [IsProbabilityMeasure ν] {A0 : ℝ}
    (hsupp : M.Supp ν A0) {c : ℝ → IState × Path → ℝ} (hc : IsPPlan c) (hf : M.PFeas ν c) :
    ∀ᵐ p ∂(M.popP ν), M.abar ≤ M.pw c M.T p ∧ M.pw c M.T p ≤ M.lkAmax A0 := by
  filter_upwards [hf, M.ae_popP_of_ae hsupp] with p hfp hA
  refine ⟨hfp.2 M.T ⟨M.hT.le, le_rfl⟩, ?_⟩
  exact (M.lemma19_i_path (a := p.1.1) (j := p.1.2) (c := sec c p.1) (ω := p.2)
    (le_max_right A0 0) (le_trans hA.2 (le_max_left A0 0)) (fun σ => hc.nonneg σ p) hfp.1).1
    M.T ⟨M.hT.le, le_rfl⟩

lemma lk_abs_termF_le (i : Bool) {A W : ℝ} (hW : M.abar ≤ W) (hWA : W ≤ A) :
    |M.termF i W| ≤ |M.termF false M.abar| + |M.termF true M.abar| +
      (|M.termF false A| + |M.termF true A|) := by
  have h1 := M.termF_mono i le_rfl hW
  have h2 := M.termF_mono i hW hWA
  have hb : |M.termF i W| ≤ |M.termF i M.abar| + |M.termF i A| := by
    rw [abs_le]
    constructor
    · have := neg_abs_le (M.termF i M.abar); have := abs_nonneg (M.termF i A); linarith
    · have := le_abs_self (M.termF i A); have := abs_nonneg (M.termF i M.abar); linarith
  cases i
  · have := abs_nonneg (M.termF true M.abar); have := abs_nonneg (M.termF true A); linarith
  · have := abs_nonneg (M.termF false M.abar); have := abs_nonneg (M.termF false A); linarith

lemma lk_measurable_pterm {c : ℝ → IState × Path → ℝ} (hc : Measurable (Function.uncurry c)) :
    Measurable (M.pterm c) := by
  have h := M.measurable_termF.comp ((lk_measurable_stateT M.T).prodMk (M.lk_measurable_pw hc M.T))
  have e : M.pterm c = Function.uncurry M.termF ∘
      (fun p : IState × Path => (state p.1.2 M.T p.2, M.pw c M.T p)) := by
    funext p; simp only [Function.comp_apply, Function.uncurry_apply_pair]; unfold pterm; rfl
  rw [e]; exact h

lemma lk_integrable_pterm {ν : Measure IState} [IsProbabilityMeasure ν] {A0 : ℝ}
    (hsupp : M.Supp ν A0) {c : ℝ → IState × Path → ℝ} (hc : IsPPlan c) (hf : M.PFeas ν c) :
    Integrable (M.pterm c) (M.popP ν) := by
  refine (integrable_const (|M.termF false M.abar| + |M.termF true M.abar| +
    (|M.termF false (M.lkAmax A0)| + |M.termF true (M.lkAmax A0)|))).mono'
    (M.lk_measurable_pterm hc.meas).aestronglyMeasurable ?_
  filter_upwards [M.lk_wealthT_bounds hsupp hc hf] with p hp
  rw [Real.norm_eq_abs]
  exact M.lk_abs_termF_le _ hp.1 hp.2

private lemma lk_measurable_termF_swap : Measurable fun x : IState => M.termF x.2 x.1 := by
  have h := M.measurable_termF.comp (measurable_snd.prodMk measurable_fst (α := IState))
  have e : (fun x : IState => M.termF x.2 x.1) = Function.uncurry M.termF ∘
      (fun x : IState => (x.2, x.1)) := by
    funext x; simp only [Function.comp_apply, Function.uncurry_apply_pair]
  rw [e]; exact h

lemma lk_integrable_termF {ν' : Measure IState} [IsProbabilityMeasure ν'] {A' : ℝ}
    (hs : M.Supp ν' A') : Integrable (fun x : IState => M.termF x.2 x.1) ν' := by
  have hm := M.lk_measurable_termF_swap
  refine (integrable_const (|M.termF false M.abar| + |M.termF true M.abar| +
    (|M.termF false A'| + |M.termF true A'|))).mono' hm.aestronglyMeasurable ?_
  filter_upwards [hs] with x hx
  rw [Real.norm_eq_abs]
  exact M.lk_abs_termF_le x.2 hx.1 hx.2

/-! ## The payoff on `[0, ∞)` is at most `J_r` -/

private lemma lk_Dt_T (htail : M.Tail) {τ : ℝ} (hτ : 0 ≤ τ) : M.Dt (0 + M.T) τ = M.rinf * τ := by
  unfold Dt
  rw [zero_add, M.R_tail htail (by linarith : M.T ≤ M.T + τ)]
  ring

set_option maxHeartbeats 4000000 in
/-- **The payoff on `[0, ∞)` is at most `J_r`.** For a plan that keeps wealth above the limit on
`[0, ∞)` with a finite payoff, the plan keeps wealth above the limit on `[0, T]`, and its payoff
on `[0, ∞)` is at most `J_r`: given the path up to `T`, the continuation of the plan after `T` is
a plan of the stationary problem from the state reached at `T`, worth at most `v∞` there. -/
theorem JI_le_Jr (htail : M.Tail) {ν : Measure IState} [IsProbabilityMeasure ν] {A0 : ℝ}
    (hsupp : M.Supp ν A0) {c : ℝ → IState × Path → ℝ} (hc : IsPPlan c) (hf : M.PFeasI ν c)
    (hJ : M.JI ν c ≠ ⊥) : M.PFeas ν c ∧ M.JI ν c ≤ M.Jr ν c := by
  have hF := M.lk_pfeas_of_pfeasI hf
  refine ⟨hF, ?_⟩
  have hT0 : (0:ℝ) ≤ M.T := M.hT.le
  obtain ⟨hpos, hint⟩ := M.JI_ne_bot hJ
  have hintT : Integrable (M.prun c) (M.pmeasT ν) := hint.mono_measure (M.lk_pmeasT_le ν)
  have hintL : Integrable (M.prun c) (M.lkTail ν) := hint.mono_measure (M.lk_tail_le ν)
  have hintL' : Integrable (M.prun c) ((volume.restrict (Ioi M.T)).prod (M.popP ν)) := hintL
  have hposT : M.PPos (M.pmeasT ν) c := fun hγ => ae_mono (M.lk_pmeasT_le ν) (hpos hγ)
  have hterm := M.lk_integrable_pterm hsupp hc hF
  rw [M.JI_eq hpos hint, M.Jr_eq hposT hintT hterm, EReal.coe_le_coe_iff, M.lk_pmeasI_eq ν,
    integral_add_measure hintT hintL]
  refine add_le_add le_rfl ?_
  -- the payoff after `T`, given the household and its path up to `T`
  obtain ⟨Gt, hGtdef⟩ : ∃ Gt : IState × Path → ℝ,
      Gt = fun p => ∫ σ in Ioi M.T, M.prun c (σ, p) := ⟨_, rfl⟩
  have hGt : Integrable Gt (M.popP ν) := by rw [hGtdef]; exact hintL'.integral_prod_right
  have hL : ∫ q, M.prun c q ∂(M.lkTail ν) = ∫ p, Gt p ∂(M.popP ν) := by
    rw [lkTail, integral_prod_symm _ hintL', hGtdef]
  rw [hL, M.lk_pmarkov_integral ν hT0 hGt, ← integral_const_mul]
  refine integral_mono_ae (M.lk_pmarkov_integrable ν hT0 hGt).2 (hterm.const_mul _) ?_
  obtain ⟨N, hNdef⟩ : ∃ N : IState × Path → ℝ,
      N = fun p => ∫ σ in Ioi M.T, ‖M.prun c (σ, p)‖ := ⟨_, rfl⟩
  have hN : Integrable N (M.popP ν) := by rw [hNdef]; exact hintL'.norm.integral_prod_right
  have hposS : ∀ᵐ p ∂(M.popP ν), 1 ≤ M.γ →
      ∀ᵐ σ ∂(volume.restrict (Ioi M.T)), 0 < c σ p := by
    by_cases hγ : 1 ≤ M.γ
    · have h1 : ∀ᵐ q ∂((volume.restrict (Ioi M.T)).prod (M.popP ν)), 0 < c q.1 q.2 :=
        ae_mono (M.lk_tail_le ν) (hpos hγ)
      filter_upwards [ae_ae_swap h1] with p hp using fun _ => hp
    · exact ae_of_all _ fun p h => absurd h hγ
  have hgood : ∀ᵐ p ∂(M.popP ν), Nice p.2 ∧
      (∀ σ, 0 ≤ σ → IntervalIntegrable (fun s => c s p) volume 0 σ ∧ M.abar ≤ M.pw c σ p) ∧
      IntegrableOn (fun σ => M.prun c (σ, p)) (Ioi M.T) ∧
      (1 ≤ M.γ → ∀ᵐ σ ∂(volume.restrict (Ioi M.T)), 0 < c σ p) := by
    filter_upwards [M.lk_ae_nice ν, hf, hintL'.prod_left_ae, hposS] with p h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  filter_upwards [hgood, M.lk_pmarkov_ae ν hT0 hgood, (M.lk_pmarkov_integrable ν hT0 hN).1]
    with p ⟨hn, hfp, _, _⟩ hglue hNp
  obtain ⟨i, hi⟩ : ∃ i, i = state p.1.2 M.T p.2 := ⟨_, rfl⟩
  obtain ⟨W, hWdef⟩ : ∃ W, W = M.pw c M.T p := ⟨_, rfl⟩
  have hW : M.abar ≤ W := by rw [hWdef]; exact (hfp M.T hT0).2
  rw [← hi] at hglue hNp
  obtain ⟨C', hC'def⟩ : ∃ C' : ℝ → Path → ℝ, C' = contPlan M.T (sec c p.1) p.2 := ⟨_, rfl⟩
  have hCP : IsPlan C' := by rw [hC'def]; exact isPlan_contPlan hT0 (hc.isPlan_sec p.1) hn
  have hCv : ∀ τ ω', C' τ ω' = c (M.T + τ) (p.1, glue M.T p.2 ω') := fun τ ω' => by
    rw [hC'def]; rfl
  have hrun : ∀ τ ω', M.run C' (τ, ω') =
      exp (M.ρ * M.T) * M.prun c (M.T + τ, (p.1, glue M.T p.2 ω')) := by
    intro τ ω'
    show exp (-(M.ρ * τ)) * util M.γ (C' τ ω') =
      exp (M.ρ * M.T) * (exp (-(M.ρ * (M.T + τ))) * util M.γ (c (M.T + τ) (p.1, glue M.T p.2 ω')))
    rw [hCv, ← mul_assoc, ← exp_add]; congr 2; ring
  -- the payoff after `T` along `glue T ω ω'`, in terms of the continuation plan
  have hGtω : ∀ ω', Gt (p.1, glue M.T p.2 ω') =
      exp (-(M.ρ * M.T)) * ∫ τ in Ici 0, M.run C' (τ, ω') := by
    intro ω'
    rw [hGtdef]
    dsimp only
    rw [lk_integral_Ioi_shift _ M.T, ← lk_restrict_Ioi_zero, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun τ => ?_)
    dsimp only
    rw [hrun, ← mul_assoc, ← exp_add, neg_add_cancel, exp_zero, one_mul]
  have hNω : ∀ ω', N (p.1, glue M.T p.2 ω') =
      exp (-(M.ρ * M.T)) * ∫ τ in Ici 0, ‖M.run C' (τ, ω')‖ := by
    intro ω'
    rw [hNdef]
    dsimp only
    rw [lk_integral_Ioi_shift _ M.T, ← lk_restrict_Ioi_zero, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun τ => ?_)
    dsimp only
    rw [hrun, norm_mul, Real.norm_eq_abs (exp _), abs_of_pos (exp_pos _), ← mul_assoc, ← exp_add,
      neg_add_cancel, exp_zero, one_mul]
  -- the continuation plan is a feasible plan of the stationary problem from `(W, i)`
  have hrunI : Integrable (M.run C') (M.measInf i) := by
    refine (integrable_prod_iff' (M.measurable_run hCP.meas).aestronglyMeasurable).mpr ⟨?_, ?_⟩
    · filter_upwards [hglue] with ω' ⟨_, _, hI', _⟩
      have h1 := lk_integrableOn_Ioi_shift hI'
      rw [← integrableOn_Ici_iff_integrableOn_Ioi] at h1
      have e : (fun τ => M.run C' (τ, ω')) =
          fun τ => exp (M.ρ * M.T) * M.prun c (M.T + τ, (p.1, glue M.T p.2 ω')) :=
        funext fun τ => hrun τ ω'
      rw [e]
      exact h1.const_mul _
    · have e : (fun ω' => ∫ τ, ‖M.run C' (τ, ω')‖ ∂(volume.restrict (Ici (0:ℝ)))) =
          fun ω' => exp (M.ρ * M.T) * N (p.1, glue M.T p.2 ω') := by
        funext ω'
        rw [hNω, ← mul_assoc, ← exp_add, add_neg_cancel, exp_zero, one_mul]
      rw [e]
      exact hNp.const_mul _
  have hposC : M.PosCons (M.measInf i) C' := by
    intro hγ
    have hmeas : MeasurableSet {q : ℝ × Path | 0 < C' q.1 q.2} :=
      measurableSet_lt measurable_const hCP.meas
    rw [Primitives.measInf, Measure.ae_prod_iff_ae_ae hmeas]
    refine (Measure.ae_ae_comm (μ := volume.restrict (Ici (0:ℝ))) (ν := M.P i)
      (p := fun τ ω' => 0 < C' τ ω') hmeas).mpr ?_
    filter_upwards [hglue] with ω' ⟨_, _, _, hp'⟩
    have h1 := lk_ae_Ioi_shift (hp' hγ)
    rw [lk_restrict_Ioi_zero] at h1
    filter_upwards [h1] with τ hτ
    rw [hCv]; exact hτ
  have hfeasC : M.FeasibleInf W i C' := by
    filter_upwards [hglue, M.ae_nice i] with ω' ⟨_, hfg, _, _⟩ hn'
    intro σ hσ
    have hIg := (hfg (M.T + σ) (by linarith)).1
    refine ⟨?_, ?_⟩
    · have h1 : IntervalIntegrable (fun s => c s (p.1, glue M.T p.2 ω')) volume M.T (M.T + σ) :=
        hIg.mono_set (by
          rw [uIcc_of_le (by linarith : M.T ≤ M.T + σ), uIcc_of_le (by linarith : (0:ℝ) ≤ M.T + σ)]
          exact Icc_subset_Icc hT0 le_rfl)
      have h2 := h1.comp_add_left M.T
      rw [sub_self, show M.T + σ - M.T = σ by ring] at h2
      exact h2.congr fun τ _ => (hCv τ ω').symm
    · have hwg := (hfg (M.T + σ) (by linarith)).2
      have hsplit := M.wealth_split (t := 0) (a := p.1.1) (j := p.1.2) (i := i) (c := sec c p.1)
        (c' := C') (ω := glue M.T p.2 ω') (ω'' := ω') hT0 hσ hIg
        (fun τ hτ => by rw [hi]; exact state_glue_add hn hT0 hn' p.1.2 hτ.1.le)
        (fun τ hτ => (hCv τ ω').symm)
      have hWT : wealth M.y (M.Dt 0) p.1.1 p.1.2 (sec c p.1) M.T (glue M.T p.2 ω') = W := by
        rw [hWdef]
        exact wealth_congr M.y (M.Dt 0) p.1.1 p.1.2 (hc.isPlan_sec p.1) hT0
          (nice_glue hn hT0 hn') hn (sameHist_glue hn hT0 hn')
      have hD := lk_wealth_congr_D M.y (D₁ := M.Dt (0 + M.T)) (D₂ := fun s => M.rinf * s) W i C'
        hσ ω' (fun τ hτ => M.lk_Dt_T htail hτ.1)
      rw [← hD, ← hWT, ← hsplit]
      exact hwg
  -- the continuation is worth at most `v∞` at the state reached at `T`
  have hobj : M.objInf i C' = ((∫ q, M.run C' q ∂(M.measInf i) : ℝ) : EReal) := by
    classical
    unfold Primitives.objInf; rw [ite_eq_left ⟨hposC, hrunI⟩]
  have hle : (M.objInf i C').toReal ≤ M.termF i W :=
    EReal.toReal_le_toReal (M.objInf_le_vinf hCP hfeasC) (by rw [hobj]; exact EReal.coe_ne_bot _)
      (M.vinf_ne_top i W)
  have heq : ∫ ω', Gt (p.1, glue M.T p.2 ω') ∂(M.P i) =
      exp (-(M.ρ * M.T)) * (M.objInf i C').toReal := by
    rw [integral_congr_ae (ae_of_all _ hGtω), integral_const_mul, hobj, EReal.toReal_coe,
      Primitives.measInf, integral_prod_symm _ hrunI]
  rw [← hi, heq]
  have hpt : M.pterm c p = M.termF i W := by rw [hi, hWdef]; rfl
  rw [hpt]
  exact mul_le_mul_of_nonneg_left hle (exp_pos _).le

/-! ## The population value of the stationary problem -/

/-- The model with the constant rate `r∞`, whose problem on `[0, ∞)` is the stationary problem
for a population. -/
noncomputable def lkInf : Model where
  toPrimitives := M.toPrimitives
  r := fun _ => M.rinf
  hr_meas := measurable_const
  hr_lo := fun _ => M.hlo
  hr_hi := fun _ => M.hhi

lemma lkInf_tail : M.lkInf.Tail := fun _ _ => rfl

lemma lkInf_Dt0 (σ : ℝ) : M.lkInf.Dt 0 σ = M.rinf * σ := by
  simp only [Dt, R, lkInf, zero_add, intervalIntegral.integral_const, smul_eq_mul, sub_zero,
    intervalIntegral.integral_same]
  ring

/-- A function of one of countably many integrable functions of the path, chosen by an index that
depends measurably on the initial state and takes finitely many values, is integrable. -/
lemma lk_integrable_family (ν' : Measure IState) [IsProbabilityMeasure ν']
    {I : IState → Bool × ℕ} (hI : Measurable I) (hI1 : ∀ x, (I x).1 = x.2) {K : ℕ}
    (hK : ∀ᵐ x ∂ν', (I x).2 ≤ K) {G : Bool × ℕ → Path → ℝ} (hGm : ∀ ik, Measurable (G ik))
    (hGi : ∀ ik, Integrable (G ik) (M.P ik.1)) :
    Integrable (fun p : IState × Path => G (I p.1) p.2) (M.popP ν') := by
  have hF : Measurable fun q : (Bool × ℕ) × Path => G q.1 q.2 :=
    measurable_from_prod_countable_right (f := fun q : (Bool × ℕ) × Path => G q.1 q.2) hGm
  have hm : Measurable fun p : IState × Path => G (I p.1) p.2 :=
    hF.comp ((hI.comp measurable_fst).prodMk measurable_snd)
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  unfold HasFiniteIntegral
  have hme : Measurable fun p : IState × Path => ‖G (I p.1) p.2‖ₑ := hm.eNorm
  rw [popP, Measure.lintegral_compProd hme]
  calc ∫⁻ x, ∫⁻ ω, ‖G (I x) ω‖ₑ ∂(M.initKer x) ∂ν' ≤
        ∫⁻ _, ENNReal.ofReal (∑ i : Bool, ∑ k ∈ Finset.range (K + 1),
          ∫ ω', ‖G (i, k) ω'‖ ∂(M.P i)) ∂ν' := by
        refine lintegral_mono_ae ?_
        filter_upwards [hK] with x hx
        rw [initKer_apply, ← hI1 x]
        exact M.lintegral_enorm_le_sum hGi hx
    _ < ∞ := by simp

set_option maxHeartbeats 4000000 in
/-- **The population value of the stationary problem is at least the average of `v∞`.** For a
model with the constant rate `r∞` and a law of initial states with bounded support, the value of
the problem on `[0, ∞)` is at least `∫ v∞ dν'`: households follow nearly optimal plans of the
stationary problem chosen on a wealth grid, which loses at most `L η + ε` by the Lipschitz bound
on `v∞`. -/
theorem lk_grid (htail : M.Tail) (hD : ∀ σ, M.Dt 0 σ = M.rinf * σ) (ν' : Measure IState)
    [IsProbabilityMeasure ν'] {A' : ℝ} (hs : M.Supp ν' A') :
    (∫ x, M.termF x.2 x.1 ∂ν') ≤ (M.VI ν').toReal := by
  have hVt := M.VI_ne_top htail hs
  obtain ⟨L, hLdef⟩ : ∃ L : ℝ, L = M.zlo ^ (-M.γ) := ⟨_, rfl⟩
  have hL0 : 0 ≤ L := by rw [hLdef]; exact (rpow_pos_of_pos M.zlo_pos _).le
  refine le_of_forall_pos_lt_add fun δ hδ => ?_
  obtain ⟨ε, hεdef⟩ : ∃ ε : ℝ, ε = δ / 4 := ⟨_, rfl⟩
  obtain ⟨η, hηdef⟩ : ∃ η : ℝ, η = δ / (4 * (L + 1)) := ⟨_, rfl⟩
  have hε : 0 < ε := by rw [hεdef]; positivity
  have hη : 0 < η := by rw [hηdef]; positivity
  have hLη : L * η ≤ δ / 4 := by
    rw [hηdef, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hb : ∀ k : ℕ, M.abar ≤ M.abar + k * η := fun k => by
    have := Nat.cast_nonneg (α := ℝ) k; nlinarith
  -- nearly optimal plans of the stationary problem from the grid points
  choose P hPplan hPfeas hPbot hPopt using
    fun (i : Bool) (k : ℕ) => M.exists_near_opt_inf i (hb k) hε
  have hPpos : ∀ i k, M.PosCons (M.measInf i) (P i k) ∧
      Integrable (M.run (P i k)) (M.measInf i) := fun i k => by
    classical
    have h := hPbot i k
    unfold Primitives.objInf at h
    split_ifs at h with hc
    · exact hc
    · exact absurd rfl h
  -- the grid index of initial wealth
  set I : IState → Bool × ℕ := fun x => (x.2, ⌊(x.1 - M.abar) / η⌋₊) with hIdef
  have hIm : Measurable I :=
    measurable_snd.prodMk (((measurable_fst.sub_const _).div_const _).nat_floor)
  have hI1 : ∀ x, (I x).1 = x.2 := fun _ => rfl
  have hgrid : ∀ x : IState, M.abar ≤ x.1 → M.abar + ((I x).2 : ℝ) * η ≤ x.1 ∧
      x.1 - (M.abar + ((I x).2 : ℝ) * η) ≤ η := by
    intro x hx
    have h0 : 0 ≤ (x.1 - M.abar) / η := div_nonneg (by linarith) hη.le
    have h1 := Nat.floor_le h0
    have h2 := Nat.lt_floor_add_one ((x.1 - M.abar) / η)
    have e1 : (x.1 - M.abar) / η * η = x.1 - M.abar := div_mul_cancel₀ _ hη.ne'
    constructor
    · have := mul_le_mul_of_nonneg_right h1 hη.le
      show M.abar + (⌊(x.1 - M.abar) / η⌋₊ : ℝ) * η ≤ x.1
      linarith
    · have := mul_lt_mul_of_pos_right h2 hη
      rw [add_mul, one_mul] at this
      show x.1 - (M.abar + (⌊(x.1 - M.abar) / η⌋₊ : ℝ) * η) ≤ η
      linarith
  obtain ⟨K, hKdef⟩ : ∃ K : ℕ, K = ⌊(A' - M.abar) / η⌋₊ := ⟨_, rfl⟩
  have hKb : ∀ᵐ x ∂ν', (I x).2 ≤ K := by
    filter_upwards [hs] with x hx
    rw [hKdef]
    exact Nat.floor_mono (div_le_div_of_nonneg_right (by linarith [hx.2]) hη.le)
  -- the population plan
  set cG : ℝ → IState × Path → ℝ := fun σ p => P (I p.1).1 (I p.1).2 σ p.2 with hcGdef
  have hcGP : IsPPlan cG := by
    refine ⟨?_, fun σ p => (hPplan _ _).nonneg _ _,
      fun σ hσ x ω ω' hn hn' hsh => (hPplan (I x).1 (I x).2).adapted σ hσ ω ω' hn hn' hsh⟩
    have hF : Measurable fun z : (Bool × ℕ) × (ℝ × Path) => P z.1.1 z.1.2 z.2.1 z.2.2 :=
      measurable_from_prod_countable_right
        (f := fun z : (Bool × ℕ) × (ℝ × Path) => P z.1.1 z.1.2 z.2.1 z.2.2)
        fun ik => (hPplan ik.1 ik.2).meas
    exact hF.comp ((hIm.comp measurable_snd.fst).prodMk (measurable_fst.prodMk measurable_snd.snd))
  have hfam := M.lk_ae_family ν' hIm hI1 (Good := fun i k ω => ∀ σ, 0 ≤ σ →
      IntervalIntegrable (fun τ => P i k τ ω) volume 0 σ ∧
        M.abar ≤ wealth M.y (fun s => M.rinf * s) (M.abar + k * η) i (P i k) σ ω)
    (fun i k => hPfeas i k)
  have hcGF : M.PFeasI ν' cG := by
    filter_upwards [hfam, M.ae_popP_of_ae hs] with p hp hx σ hσ
    obtain ⟨h1, h2⟩ := hp σ hσ
    refine ⟨h1, ?_⟩
    have hg := hgrid p.1 hx.1
    have e : M.pw cG σ p = wealth M.y (fun s => M.rinf * s) p.1.1 (I p.1).1
        (P (I p.1).1 (I p.1).2) σ p.2 :=
      lk_wealth_congr_D M.y (D₁ := M.Dt 0) (D₂ := fun s => M.rinf * s) p.1.1 p.1.2
        (P (I p.1).1 (I p.1).2) hσ p.2 (fun τ _ => hD τ)
    rw [e, M.wealth_affine _ (M.abar + ((I p.1).2 : ℝ) * η) p.1.1]
    have := mul_nonneg (exp_pos (M.rinf * σ)).le (sub_nonneg.mpr hg.1)
    linarith
  have hposG : M.PPos (M.pmeasI ν') cG := by
    intro hγ
    have hf2 := M.lk_ae_family ν' hIm hI1
      (Good := fun i k ω => ∀ᵐ σ ∂(volume.restrict (Ici (0:ℝ))), 0 < P i k σ ω)
      (fun i k => (M.posCons_ae (μ := volume.restrict (Ici (0:ℝ))) (hPplan i k)
        (hPpos i k).1).mono fun ω hω => hω hγ)
    have hmeas : MeasurableSet {q : ℝ × (IState × Path) | 0 < cG q.1 q.2} :=
      measurableSet_lt measurable_const hcGP.meas
    rw [pmeasI, Measure.ae_prod_iff_ae_ae hmeas]
    exact (Measure.ae_ae_comm (μ := volume.restrict (Ici (0:ℝ))) (ν := M.popP ν')
      (p := fun σ p => 0 < cG σ p) hmeas).mpr hf2
  have hsecI := M.lk_ae_family ν' hIm hI1 (Good := fun i k ω =>
      Integrable (fun σ => M.run (P i k) (σ, ω)) (volume.restrict (Ici (0:ℝ))))
    (fun i k => (hPpos i k).2.prod_left_ae)
  have hGnm : ∀ ik : Bool × ℕ, Measurable fun ω =>
      ∫ σ, ‖M.run (P ik.1 ik.2) (σ, ω)‖ ∂(volume.restrict (Ici (0:ℝ))) := fun ik =>
    ((M.measurable_run (hPplan ik.1 ik.2).meas).norm.stronglyMeasurable.integral_prod_left'
      (μ := volume.restrict (Ici (0:ℝ)))).measurable
  have hGni : ∀ ik : Bool × ℕ, Integrable (fun ω =>
      ∫ σ, ‖M.run (P ik.1 ik.2) (σ, ω)‖ ∂(volume.restrict (Ici (0:ℝ)))) (M.P ik.1) :=
    fun ik => (hPpos ik.1 ik.2).2.norm.integral_prod_right
  have hGrm : ∀ ik : Bool × ℕ, Measurable fun ω =>
      ∫ σ, M.run (P ik.1 ik.2) (σ, ω) ∂(volume.restrict (Ici (0:ℝ))) := fun ik =>
    ((M.measurable_run (hPplan ik.1 ik.2).meas).stronglyMeasurable.integral_prod_left'
      (μ := volume.restrict (Ici (0:ℝ)))).measurable
  have hGri : ∀ ik : Bool × ℕ, Integrable (fun ω =>
      ∫ σ, M.run (P ik.1 ik.2) (σ, ω) ∂(volume.restrict (Ici (0:ℝ)))) (M.P ik.1) :=
    fun ik => (hPpos ik.1 ik.2).2.integral_prod_right
  have hintG : Integrable (M.prun cG) (M.pmeasI ν') := by
    refine (integrable_prod_iff' (M.measurable_prun hcGP.meas).aestronglyMeasurable).mpr
      ⟨hsecI, ?_⟩
    exact M.lk_integrable_family ν' hIm hI1 hKb hGnm hGni
  -- the payoff of the population plan
  obtain ⟨V, hVdef⟩ : ∃ V : Bool × ℕ → ℝ, V = fun ik => (M.objInf ik.1 (P ik.1 ik.2)).toReal :=
    ⟨_, rfl⟩
  have hVeq : ∀ ik : Bool × ℕ, V ik = ∫ ω, ∫ σ, M.run (P ik.1 ik.2) (σ, ω)
      ∂(volume.restrict (Ici (0:ℝ))) ∂(M.P ik.1) := by
    intro ik
    classical
    rw [hVdef]
    dsimp only
    unfold Primitives.objInf
    rw [ite_eq_left (hPpos ik.1 ik.2), EReal.toReal_coe, Primitives.measInf,
      integral_prod_symm _ (hPpos ik.1 ik.2).2]
  have hpopI : Integrable (fun p : IState × Path =>
      ∫ σ, M.run (P (I p.1).1 (I p.1).2) (σ, p.2) ∂(volume.restrict (Ici (0:ℝ))))
      (ν' ⊗ₘ M.initKer) := M.lk_integrable_family ν' hIm hI1 hKb hGrm hGri
  have hval : ∫ q, M.prun cG q ∂(M.pmeasI ν') = ∫ x, V (I x) ∂ν' := by
    rw [pmeasI, integral_prod_symm _ hintG]
    have e : (fun p : IState × Path => ∫ σ, M.prun cG (σ, p) ∂(volume.restrict (Ici (0:ℝ)))) =
        fun p : IState × Path =>
          ∫ σ, M.run (P (I p.1).1 (I p.1).2) (σ, p.2) ∂(volume.restrict (Ici (0:ℝ))) := rfl
    rw [e, popP, Measure.integral_compProd hpopI]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only
    rw [hVeq]
    rfl
  have hVm : Measurable fun x : IState => V (I x) := (measurable_of_countable V).comp hIm
  have hVi : Integrable (fun x : IState => V (I x)) ν' := by
    refine (integrable_const (∑ i : Bool, ∑ k ∈ Finset.range (K + 1), |V (i, k)|)).mono'
      hVm.aestronglyMeasurable ?_
    filter_upwards [hKb] with x hx
    rw [Real.norm_eq_abs]
    have h1 : |V (I x)| ≤ ∑ k ∈ Finset.range (K + 1), |V ((I x).1, k)| := by
      have := Finset.single_le_sum (f := fun k => |V ((I x).1, k)|) (fun k _ => abs_nonneg _)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hx))
      simpa using this
    have h2 : ∑ k ∈ Finset.range (K + 1), |V ((I x).1, k)| ≤
        ∑ i : Bool, ∑ k ∈ Finset.range (K + 1), |V (i, k)| :=
      Finset.single_le_sum (f := fun i => ∑ k ∈ Finset.range (K + 1), |V (i, k)|)
        (fun i _ => Finset.sum_nonneg fun k _ => abs_nonneg _) (Finset.mem_univ (I x).1)
    linarith
  have htI := M.lk_integrable_termF hs
  have hlow : ∫ x, M.termF x.2 x.1 ∂ν' - (L * η + ε) ≤ ∫ x, V (I x) ∂ν' := by
    have h1 : ∫ x, (M.termF x.2 x.1 - (L * η + ε)) ∂ν' ≤ ∫ x, V (I x) ∂ν' := by
      refine integral_mono_ae (htI.sub (integrable_const _)) hVi ?_
      filter_upwards [hs] with x hx
      obtain ⟨hg1, hg2⟩ := hgrid x hx.1
      have hopt := hPopt (I x).1 (I x).2
      have hlip := M.termF_lip x.2 (hb (I x).2) hg1
      have hLd : L * (x.1 - (M.abar + ((I x).2 : ℝ) * η)) ≤ L * η :=
        mul_le_mul_of_nonneg_left hg2 hL0
      rw [← hLdef] at hlip
      show M.termF x.2 x.1 - (L * η + ε) ≤ V (I x)
      rw [hVdef]
      dsimp only
      have e : M.termF x.2 (M.abar + ((I x).2 : ℝ) * η) =
          (M.vinf (I x).1 (M.abar + ((I x).2 : ℝ) * η)).toReal := rfl
      linarith
    rw [integral_sub htI (integrable_const _), integral_const, probReal_univ, one_smul] at h1
    exact h1
  have hJG := M.JI_eq hposG hintG
  have hJle : (M.JI ν' cG).toReal ≤ (M.VI ν').toReal :=
    EReal.toReal_le_toReal (M.JI_le_VI hcGP hcGF) (by rw [hJG]; exact EReal.coe_ne_bot _) hVt
  rw [hJG, EReal.toReal_coe, hval] at hJle
  have : L * η + ε < δ := by rw [hεdef] at *; linarith
  linarith

/-! ## Every plan feasible on `[0, T]` extends with a payoff at least `J_r` -/

/-- Wealth at a date depends only on the plan up to that date. -/
private lemma lk_pw_congr {c₁ c₂ : ℝ → IState × Path → ℝ} {σ : ℝ} (hσ : 0 ≤ σ)
    (p : IState × Path) (h : ∀ s ∈ Icc 0 σ, c₁ s p = c₂ s p) : M.pw c₁ σ p = M.pw c₂ σ p := by
  unfold pw wealth
  congr 2
  refine intervalIntegral.integral_congr fun s hs => ?_
  rw [uIcc_of_le hσ] at hs
  show exp (-M.Dt 0 s) * (M.y (state p.1.2 s p.2) - c₁ s p) =
    exp (-M.Dt 0 s) * (M.y (state p.1.2 s p.2) - c₂ s p)
  rw [h s hs]

set_option maxHeartbeats 8000000 in
/-- **Every plan feasible on `[0, T]` extends to a plan feasible on `[0, ∞)` whose payoff is at
least `J_r`.** After `T` the extension follows an optimal plan of the stationary problem for the
population started from the law of the states reached at `T` (`exists_optI` for `lkInf`),
restarted at `T` (`lk_restart`); that plan is worth at least `E v∞` at the states reached at `T`
(`lk_grid`). -/
theorem exists_ext_ge (htail : M.Tail) {ν : Measure IState} [IsProbabilityMeasure ν] {A0 : ℝ}
    (hsupp : M.Supp ν A0) {c : ℝ → IState × Path → ℝ} (hc : IsPPlan c) (hf : M.PFeas ν c) :
    ∃ c', IsPPlan c' ∧ M.PFeasI ν c' ∧ (∀ σ ≤ M.T, ∀ p, c' σ p = c σ p) ∧
      M.Jr ν c ≤ M.JI ν c' := by
  have hT0 : (0:ℝ) ≤ M.T := M.hT.le
  -- the state reached at `T`
  set X : IState × Path → IState := fun p => (M.pw c M.T p, state p.1.2 M.T p.2) with hXdef
  have hXm : Measurable X := (M.lk_measurable_pw hc.meas M.T).prodMk (lk_measurable_stateT M.T)
  have hXhist : ∀ x ω ω', Nice ω → Nice ω' → X (x, glue M.T ω ω') = X (x, ω) := by
    intro x ω ω' hn hn'
    have h1 : M.pw c M.T (x, glue M.T ω ω') = M.pw c M.T (x, ω) :=
      wealth_congr M.y (M.Dt 0) x.1 x.2 (hc.isPlan_sec x) hT0 (nice_glue hn hT0 hn') hn
        (sameHist_glue hn hT0 hn')
    have h2 : state x.2 M.T (glue M.T ω ω') = state x.2 M.T ω :=
      state_glue_of_le hn hT0 hn' x.2 ⟨hT0, le_rfl⟩
    show (M.pw c M.T (x, glue M.T ω ω'), state x.2 M.T (glue M.T ω ω')) =
      (M.pw c M.T (x, ω), state x.2 M.T ω)
    rw [h1, h2]
  have hXadapt : ∀ x ω ω', Nice ω → Nice ω' → SameHist M.T ω ω' → X (x, ω) = X (x, ω') := by
    intro x ω ω' hn hn' hs
    have h1 : M.pw c M.T (x, ω) = M.pw c M.T (x, ω') :=
      wealth_congr M.y (M.Dt 0) x.1 x.2 (hc.isPlan_sec x) hT0 hn hn' hs
    have h2 : state x.2 M.T ω = state x.2 M.T ω' := state_eq_of_sameHist hs ⟨hT0, le_rfl⟩ x.2
    show (M.pw c M.T (x, ω), state x.2 M.T ω) = (M.pw c M.T (x, ω'), state x.2 M.T ω')
    rw [h1, h2]
  set νT : Measure IState := (M.popP ν).map X with hνTdef
  have : IsProbabilityMeasure νT := by rw [hνTdef]; infer_instance
  have hrestart := M.lk_restart ν hT0 hXm (fun _ => rfl) hXhist
  have hZm : Measurable fun p : IState × Path => (X p, shift M.T p.2) :=
    hXm.prodMk ((measurable_shift M.T).comp measurable_snd)
  -- the stationary problem from the law of the states reached at `T`
  have hsuppT : M.lkInf.Supp νT (M.lkAmax A0) := by
    show ∀ᵐ x ∂νT, M.abar ≤ x.1 ∧ x.1 ≤ M.lkAmax A0
    have hmeas : MeasurableSet {x : IState | M.abar ≤ x.1 ∧ x.1 ≤ M.lkAmax A0} :=
      (measurableSet_le measurable_const measurable_fst).inter
        (measurableSet_le measurable_fst measurable_const)
    rw [hνTdef, ae_map_iff hXm.aemeasurable hmeas]
    exact M.lk_wealthT_bounds hsupp hc hf
  obtain ⟨cS, hSP, hSF, hSB, hSV⟩ := M.lkInf.exists_optI M.lkInf_tail hsuppT
  have hgrid : ∫ x, M.termF x.2 x.1 ∂νT ≤ (M.lkInf.VI νT).toReal :=
    M.lkInf.lk_grid M.lkInf_tail M.lkInf_Dt0 νT hsuppT
  -- the extension
  set c' : ℝ → IState × Path → ℝ := fun σ p =>
    if σ ≤ M.T then c σ p else cS (σ - M.T) (X p, shift M.T p.2) with hc'def
  have hc'le : ∀ σ ≤ M.T, ∀ p, c' σ p = c σ p := fun σ hσ p => by
    simp only [hc'def, hσ, ↓reduceIte]
  have hc'gt : ∀ σ, M.T < σ → ∀ p, c' σ p = cS (σ - M.T) (X p, shift M.T p.2) :=
    fun σ hσ p => by simp only [hc'def, not_le.mpr hσ, ↓reduceIte]
  have hc'P : IsPPlan c' := by
    refine ⟨?_, fun σ p => ?_, fun σ hσ x ω ω' hn hn' hs => ?_⟩
    · have h2 : Measurable fun q : ℝ × (IState × Path) =>
          cS (q.1 - M.T) (X q.2, shift M.T q.2.2) :=
        hSP.meas.comp ((measurable_fst.sub_const _).prodMk (hZm.comp measurable_snd))
      exact Measurable.ite (measurableSet_le measurable_fst measurable_const) hc.meas h2
    · rcases le_or_gt σ M.T with h | h
      · rw [hc'le σ h]; exact hc.nonneg _ _
      · rw [hc'gt σ h]; exact hSP.nonneg _ _
    · rcases le_or_gt σ M.T with hσT | hσT
      · rw [hc'le σ hσT, hc'le σ hσT]; exact hc.adapted σ hσ x ω ω' hn hn' hs
      · rw [hc'gt σ hσT, hc'gt σ hσT]
        have hX := hXadapt x ω ω' hn hn' (sameHist_mono hs hσT.le)
        show cS (σ - M.T) (X (x, ω), shift M.T ω) = cS (σ - M.T) (X (x, ω'), shift M.T ω')
        rw [hX]
        have hs' : SameHist (M.T + (σ - M.T)) ω ω' := by rw [add_sub_cancel]; exact hs
        exact hSP.adapted (σ - M.T) (by linarith) (X (x, ω')) _ _ (nice_shift hn hT0)
          (nice_shift hn' hT0) (sameHist_shift hn hn' hT0 (by linarith) hs')
  -- feasibility
  have hSFZ : ∀ᵐ p ∂(M.popP ν), ∀ τ, 0 ≤ τ →
      IntervalIntegrable (fun s => cS s (X p, shift M.T p.2)) volume 0 τ ∧
        M.abar ≤ M.lkInf.pw cS τ (X p, shift M.T p.2) := by
    have h' : ∀ᵐ z ∂((M.popP ν).map (fun p => (X p, shift M.T p.2))), ∀ τ, 0 ≤ τ →
        IntervalIntegrable (fun s => cS s z) volume 0 τ ∧ M.abar ≤ M.lkInf.pw cS τ z := by
      rw [hrestart]; exact hSF
    exact ae_of_ae_map hZm.aemeasurable h'
  have hc'F : M.PFeasI ν c' := by
    filter_upwards [hf, hSFZ, M.lk_ae_nice ν] with p hfp hSp hn
    intro σ hσ
    have hIT : IntervalIntegrable (fun s => c' s p) volume 0 M.T := by
      have h1 := hfp.1
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT0] at h1 ⊢
      exact h1.congr_fun (fun s hs => (hc'le s hs.2 p).symm) measurableSet_Ioc
    have hwT : ∀ s ∈ Icc 0 M.T, M.pw c' s p = M.pw c s p := fun s hs =>
      M.lk_pw_congr hs.1 p (fun u hu => hc'le u (le_trans hu.2 hs.2) p)
    rcases le_or_gt σ M.T with hσT | hσT
    · refine ⟨hIT.mono_set ?_, ?_⟩
      · rw [uIcc_of_le hσ, uIcc_of_le hT0]; exact Icc_subset_Icc le_rfl hσT
      · rw [hwT σ ⟨hσ, hσT⟩]; exact hfp.2 σ ⟨hσ, hσT⟩
    · obtain ⟨τ, rfl⟩ : ∃ τ, σ = M.T + τ := ⟨σ - M.T, by ring⟩
      have hτ : 0 < τ := by linarith
      obtain ⟨hIS, hwS⟩ := hSp τ hτ.le
      have hI2 : IntervalIntegrable (fun s => c' s p) volume M.T (M.T + τ) := by
        have h1 := hIS.comp_sub_right M.T
        rw [zero_add, add_comm τ M.T] at h1
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)] at h1 ⊢
        exact h1.congr_fun (fun s hs => (hc'gt s hs.1 p).symm) measurableSet_Ioc
      have hI := hIT.trans hI2
      refine ⟨hI, ?_⟩
      have hsplit := M.wealth_split (t := 0) (a := p.1.1) (j := p.1.2)
        (i := state p.1.2 M.T p.2) (c := sec c' p.1) (c' := sec cS (X p))
        (ω := p.2) (ω'' := shift M.T p.2) hT0 hτ.le hI
        (fun s hs => state_shift hn hT0 p.1.2 hs.1.le)
        (fun s hs => by
          show c' (M.T + s) (p.1, p.2) = cS s (X p, shift M.T p.2)
          rw [hc'gt _ (by linarith [hs.1]), show M.T + s - M.T = s by ring])
      have hWT : wealth M.y (M.Dt 0) p.1.1 p.1.2 (sec c' p.1) M.T p.2 = M.pw c M.T p :=
        hwT M.T ⟨hT0, le_rfl⟩
      have hD := lk_wealth_congr_D M.y (D₁ := M.Dt (0 + M.T)) (D₂ := M.lkInf.Dt 0)
        (M.pw c M.T p) (state p.1.2 M.T p.2) (sec cS (X p)) hτ.le (shift M.T p.2)
        (fun s hs => by rw [M.lk_Dt_T htail hs.1, M.lkInf_Dt0])
      show M.abar ≤ wealth M.y (M.Dt 0) p.1.1 p.1.2 (sec c' p.1) (M.T + τ) p.2
      rw [hsplit, hWT, hD]
      exact hwS
  refine ⟨c', hc'P, hc'F, hc'le, ?_⟩
  -- the payoff
  by_cases hJr : M.Jr ν c = ⊥
  · rw [hJr]; exact bot_le
  obtain ⟨hposT, hintT, htermT⟩ := M.Jr_ne_bot hJr
  obtain ⟨hposS, hintS⟩ := M.lkInf.JI_ne_bot hSB
  have hposS' : M.PPos (M.pmeasI νT) cS := hposS
  have hintS2 : Integrable (M.prun cS) (M.pmeasI νT) := hintS
  have hSV' : (M.JI νT cS).toReal = (M.lkInf.VI νT).toReal := by
    have e : M.JI νT cS = M.lkInf.JI νT cS := rfl
    rw [e, hSV]
  have hJS : (M.JI νT cS).toReal = ∫ z, M.prun cS z ∂(M.pmeasI νT) := by
    rw [M.JI_eq hposS' hintS2, EReal.toReal_coe]
  have hmeasS : (volume.restrict (Ioi (0:ℝ))).prod (M.popP νT) = M.pmeasI νT := by
    rw [lk_restrict_Ioi_zero, pmeasI]
  have hintS' : Integrable (M.prun cS) ((volume.restrict (Ioi (0:ℝ))).prod (M.popP νT)) := by
    rw [hmeasS]; exact hintS2
  have hMPZ : MeasurePreserving (fun p : IState × Path => (X p, shift M.T p.2)) (M.popP ν)
      (M.popP νT) := ⟨hZm, hrestart⟩
  have hMP : MeasurePreserving (Prod.map (fun σ : ℝ => σ - M.T)
      (fun p : IState × Path => (X p, shift M.T p.2))) (M.lkTail ν)
      ((volume.restrict (Ioi (0:ℝ))).prod (M.popP νT)) := (lk_mp_sub M.T).prod hMPZ
  have hrunTail : ∀ q : ℝ × (IState × Path), M.T < q.1 → M.prun c' q =
      exp (-(M.ρ * M.T)) * M.prun cS (Prod.map (fun σ : ℝ => σ - M.T)
        (fun p : IState × Path => (X p, shift M.T p.2)) q) := by
    intro q hq
    show exp (-(M.ρ * q.1)) * util M.γ (c' q.1 q.2) = exp (-(M.ρ * M.T)) *
      (exp (-(M.ρ * (q.1 - M.T))) * util M.γ (cS (q.1 - M.T) (X q.2, shift M.T q.2.2)))
    rw [hc'gt q.1 hq q.2, ← mul_assoc, ← exp_add]; congr 2; ring
  have hcompI : Integrable (fun q => M.prun cS (Prod.map (fun σ : ℝ => σ - M.T)
      (fun p : IState × Path => (X p, shift M.T p.2)) q)) (M.lkTail ν) :=
    (hMP.integrable_comp hintS'.aestronglyMeasurable).mpr hintS'
  have hintL : Integrable (M.prun c') (M.lkTail ν) := by
    refine (hcompI.const_mul (exp (-(M.ρ * M.T)))).congr ?_
    filter_upwards [M.lk_ae_tail ν] with q hq
    exact (hrunTail q hq).symm
  have hintT' : Integrable (M.prun c') (M.pmeasT ν) := by
    refine hintT.congr ?_
    filter_upwards [M.lk_ae_pmeasT ν] with q hq
    show exp (-(M.ρ * q.1)) * util M.γ (c q.1 q.2) = exp (-(M.ρ * q.1)) * util M.γ (c' q.1 q.2)
    rw [hc'le q.1 hq.2 q.2]
  have hint' : Integrable (M.prun c') (M.pmeasI ν) := by
    rw [M.lk_pmeasI_eq ν]; exact hintT'.add_measure hintL
  have hpos' : M.PPos (M.pmeasI ν) c' := by
    intro hγ
    rw [M.lk_pmeasI_eq ν, ae_add_measure_iff]
    constructor
    · filter_upwards [hposT hγ, M.lk_ae_pmeasT ν] with q h1 h2
      rw [hc'le q.1 h2.2 q.2]; exact h1
    · have h1 : ∀ᵐ z ∂((volume.restrict (Ioi (0:ℝ))).prod (M.popP νT)), 0 < cS z.1 z.2 := by
        rw [hmeasS]; exact hposS' hγ
      have h2 := hMP.quasiMeasurePreserving.ae h1
      filter_upwards [h2, M.lk_ae_tail ν] with q h3 h4
      rw [hc'gt q.1 h4 q.2]; exact h3
  have e1 : ∫ q, M.prun c' q ∂(M.pmeasT ν) = ∫ q, M.prun c q ∂(M.pmeasT ν) := by
    refine integral_congr_ae ?_
    filter_upwards [M.lk_ae_pmeasT ν] with q hq
    show exp (-(M.ρ * q.1)) * util M.γ (c' q.1 q.2) = exp (-(M.ρ * q.1)) * util M.γ (c q.1 q.2)
    rw [hc'le q.1 hq.2 q.2]
  have e2 : ∫ q, M.prun c' q ∂(M.lkTail ν) = exp (-(M.ρ * M.T)) *
      ∫ z, M.prun cS z ∂((volume.restrict (Ioi (0:ℝ))).prod (M.popP νT)) := by
    rw [integral_congr_ae ((M.lk_ae_tail ν).mono fun q hq => hrunTail q hq), integral_const_mul]
    congr 1
    rw [← hMP.map_eq]
    exact (integral_map hMP.measurable.aemeasurable
      (by rw [hMP.map_eq]; exact hintS'.aestronglyMeasurable)).symm
  have e3 : ∫ x, M.termF x.2 x.1 ∂νT = ∫ p, M.pterm c p ∂(M.popP ν) :=
    integral_map hXm.aemeasurable M.lk_measurable_termF_swap.aestronglyMeasurable
  have hcomb : ∫ z, M.prun cS z ∂((volume.restrict (Ioi (0:ℝ))).prod (M.popP νT)) =
      (M.lkInf.VI νT).toReal := by
    rw [hmeasS, ← hJS, hSV']
  rw [M.Jr_eq hposT hintT htermT, M.JI_eq hpos' hint', EReal.coe_le_coe_iff, M.lk_pmeasI_eq ν,
    integral_add_measure hintT' hintL, e1, e2, hcomb]
  rw [e3] at hgrid
  have := mul_le_mul_of_nonneg_left hgrid (exp_pos (-(M.ρ * M.T))).le
  linarith

/-! ## Lemma 19 (ii) for `J_r` -/

/-- The value of `J_r` equals the value of the problem on `[0, ∞)`. -/
theorem Vr_eq_VI (htail : M.Tail) {ν : Measure IState} [IsProbabilityMeasure ν] {A0 : ℝ}
    (hsupp : M.Supp ν A0) : M.Vr ν = M.VI ν := by
  apply le_antisymm
  · refine iSup₂_le fun c ⟨hc, hf⟩ => ?_
    obtain ⟨c', hc'P, hc'F, -, hle⟩ := M.exists_ext_ge htail hsupp hc hf
    exact le_trans hle (M.JI_le_VI hc'P hc'F)
  · refine iSup₂_le fun c ⟨hc, hf⟩ => ?_
    by_cases hJ : M.JI ν c = ⊥
    · rw [hJ]; exact bot_le
    obtain ⟨hF, hle⟩ := M.JI_le_Jr htail hsupp hc hf hJ
    exact le_trans hle (M.Jr_le_Vr hc hF)

/-- An optimal plan of the problem on `[0, ∞)` is optimal for `J_r`. -/
theorem optr_of_optI (htail : M.Tail) {ν : Measure IState} [IsProbabilityMeasure ν] {A0 : ℝ}
    (hsupp : M.Supp ν A0) {c : ℝ → IState × Path → ℝ} (hc : IsPPlan c) (hf : M.PFeasI ν c)
    (hb : M.JI ν c ≠ ⊥) (hJ : M.JI ν c = M.VI ν) :
    M.PFeas ν c ∧ M.Jr ν c ≠ ⊥ ∧ M.Jr ν c = M.Vr ν := by
  obtain ⟨hF, hle⟩ := M.JI_le_Jr htail hsupp hc hf hb
  refine ⟨hF, ne_bot_of_le_ne_bot hb hle, le_antisymm (M.Jr_le_Vr hc hF) ?_⟩
  rw [M.Vr_eq_VI htail hsupp, ← hJ]
  exact hle

/-- **Lemma 19 (ii).** `J_r` has an optimal plan among plans that keep wealth above the limit on
`[0, T]`, and its value is finite; the optimal plan is the restriction of the optimal plan of the
problem on `[0, ∞)`. Any two optimal plans agree almost everywhere on `[0, T]`, and with `γ ≥ 1`
the optimal plan is positive almost everywhere. -/
theorem lemma19_ii (htail : M.Tail) {ν : Measure IState} [IsProbabilityMeasure ν] {A0 : ℝ}
    (hsupp : M.Supp ν A0) :
    ∃ c, IsPPlan c ∧ M.PFeasI ν c ∧ M.JI ν c = M.VI ν ∧ M.PFeas ν c ∧ M.Jr ν c ≠ ⊥ ∧
      M.Jr ν c = M.Vr ν ∧ M.Vr ν ≠ ⊤ ∧
      (∀ c', IsPPlan c' → M.PFeas ν c' → M.Jr ν c' = M.Vr ν →
        ∀ᵐ q ∂(M.pmeasT ν), c' q.1 q.2 = c q.1 q.2) ∧
      (1 ≤ M.γ → ∀ᵐ q ∂(M.pmeasT ν), 0 < c q.1 q.2) := by
  obtain ⟨c, hcP, hcF, hcB, hcV⟩ := M.exists_optI htail hsupp
  obtain ⟨hF, hrB, hrV⟩ := M.optr_of_optI htail hsupp hcP hcF hcB hcV
  have hVt := M.VI_ne_top htail hsupp
  have hVb := M.VI_ne_bot hsupp
  have hVV := M.Vr_eq_VI htail hsupp
  refine ⟨c, hcP, hcF, hcV, hF, hrB, hrV, by rw [hVV]; exact hVt, ?_, ?_⟩
  · intro c' hc'P hc'F hc'V
    obtain ⟨c'', hP, hF'', heq, hle⟩ := M.exists_ext_ge htail hsupp hc'P hc'F
    rw [hc'V, hVV] at hle
    have hJ'' : M.JI ν c'' = M.VI ν := le_antisymm (M.JI_le_VI hP hF'') hle
    have hu := M.optI_unique hcP hP hcF hF'' hcB hcV hJ'' hVt
    filter_upwards [ae_mono (M.lk_pmeasT_le ν) hu, M.lk_ae_pmeasT ν] with q h1 h2
    rw [h1, heq q.1 h2.2 q.2]
  · intro hγ
    exact ae_mono (M.lk_pmeasT_le ν) ((M.JI_ne_bot hcB).1 hγ)

end Model

end MFG.Household
