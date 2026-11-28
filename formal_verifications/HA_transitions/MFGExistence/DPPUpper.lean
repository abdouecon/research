import MFGExistence.Continuation

/-!
# Step 3 of the proof of Lemma 25: the payoff of a plan is at most the right side of (18)

Fix a path `ω` up to `t + h`. The continuation of a plan `c`, `c⁺_ω(τ, ω') = c(h + τ, glue h ω ω')`,
is a plan from date `t + h` that depends only on the future path `ω'`. For almost every `ω` it is
feasible from `(a_c(t + h), j(t + h))`, and by the Markov property its payoff is the conditional
expectation of the payoff of `c` after `t + h`. So that conditional payoff is at most the value at
`t + h`, and taking expectations gives (18) with the reverse inequality (`dpp_upper`).
-/

namespace MFG.Household

open MeasureTheory ProbabilityTheory Set Real Filter Topology
open scoped ENNReal

namespace Model

variable (M : Model)

/-! ### Continuation plans -/

/-- The continuation of the plan `c` after `h`, along the path `ω` up to `h`. -/
noncomputable def contPlan (h : ℝ) (c : ℝ → Path → ℝ) (ω : Path) : ℝ → Path → ℝ :=
  fun τ ω' => c (h + τ) (glue h ω ω')

lemma isPlan_contPlan {h : ℝ} (hh : 0 ≤ h) {c : ℝ → Path → ℝ} (hc : IsPlan c) {ω : Path}
    (hn : Nice ω) : IsPlan (contPlan h c ω) := by
  refine ⟨?_, fun τ ω' => hc.nonneg _ _, fun τ hτ ω₁ ω₂ h₁ h₂ hs => ?_⟩
  · have hg : Measurable fun p : ℝ × Path => (h + p.1, glue h ω p.2) :=
      (measurable_const.add measurable_fst).prodMk ((measurable_glue_right h ω).comp measurable_snd)
    exact hc.meas.comp hg
  · exact hc.adapted (h + τ) (by linarith) _ _ (nice_glue hn hh h₁) (nice_glue hn hh h₂)
      (sameHist_glue_glue hn hh h₁ h₂ hs)

/-! ### Integrals over a horizon, and shifts in time -/

lemma measurable_run {c : ℝ → Path → ℝ} (hc : Measurable (Function.uncurry c)) :
    Measurable (M.run c) :=
  (measurable_fst.const_mul M.ρ).neg.exp.mul ((measurable_util M.γ).comp hc)

lemma feasibleOn_mono {t a h H : ℝ} {j : Bool} {c : ℝ → Path → ℝ} (hh : 0 ≤ h) (hhH : h ≤ H)
    (hf : M.FeasibleOn t H a j c) : M.FeasibleOn t h a j c := by
  filter_upwards [hf] with ω ⟨hI, hw⟩
  refine ⟨hI.mono_set ?_, fun σ hσ => hw σ ⟨hσ.1, le_trans hσ.2 hhH⟩⟩
  rw [uIcc_of_le hh, uIcc_of_le (le_trans hh hhH)]; exact Icc_subset_Icc le_rfl hhH

lemma integral_meas {j : Bool} {u : ℝ} (hu : 0 ≤ u) {c : ℝ → Path → ℝ}
    (hint : Integrable (M.run c) (M.meas j u)) :
    ∫ p, M.run c p ∂(M.meas j u) = ∫ ω, (∫ σ in (0:ℝ)..u, M.run c (σ, ω)) ∂(M.P j) ∧
      Integrable (fun ω => ∫ σ in (0:ℝ)..u, M.run c (σ, ω)) (M.P j) := by
  have h1 : Integrable (fun ω => ∫ σ in Icc 0 u, M.run c (σ, ω)) (M.P j) :=
    hint.integral_prod_right
  have e : (fun ω => ∫ σ in Icc 0 u, M.run c (σ, ω)) =
      fun ω => ∫ σ in (0:ℝ)..u, M.run c (σ, ω) := by
    funext ω; exact setIntegral_Icc_eq_intervalIntegral hu
  rw [← e]
  exact ⟨by rw [meas, integral_prod_symm _ hint], h1⟩

lemma integrableOn_shift {f : ℝ → ℝ} {h H' : ℝ} (hH'0 : 0 ≤ H')
    (hf : IntegrableOn f (Icc h (h + H'))) : IntegrableOn (fun τ => f (h + τ)) (Icc 0 H') := by
  rw [← intervalIntegrable_iff_integrableOn_Icc_of_le hH'0]
  have := ((intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith : h ≤ h + H')).mpr
    hf).comp_add_left h
  simpa using this

lemma integral_Icc_shift (f : ℝ → ℝ) {h H' : ℝ} (hH'0 : 0 ≤ H') :
    ∫ τ in Icc 0 H', f (h + τ) = ∫ σ in Icc h (h + H'), f σ := by
  rw [setIntegral_Icc_eq_intervalIntegral hH'0, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : h ≤ h + H'),
    intervalIntegral.integral_comp_add_left (fun σ => f σ) h, add_zero]

lemma ae_shift {p : ℝ → Prop} {h H' : ℝ}
    (hp : ∀ᵐ σ ∂(volume.restrict (Icc h (h + H'))), p σ) :
    ∀ᵐ τ ∂(volume.restrict (Icc 0 H')), p (h + τ) := by
  have hmp := (measurePreserving_add_left (volume : Measure ℝ) h).restrict_preimage
    (measurableSet_Icc (a := h) (b := h + H'))
  have e : (fun τ : ℝ => h + τ) ⁻¹' Icc h (h + H') = Icc 0 H' := by
    ext τ
    simp only [mem_preimage, mem_Icc]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩
    · rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩
  rw [e] at hmp
  rw [← hmp.map_eq] at hp
  exact ae_of_ae_map hmp.measurable.aemeasurable hp

/-- Integrability of the utility from integrable sections with an integrable bound. -/
lemma integrable_run_of_sections {i : Bool} {H' : ℝ} {c : ℝ → Path → ℝ}
    (hc : Measurable (Function.uncurry c)) {B : Path → ℝ} (hB : Integrable B (M.P i))
    (h : ∀ᵐ ω' ∂(M.P i), IntegrableOn (fun τ => M.run c (τ, ω')) (Icc 0 H') ∧
      ∫ τ in Icc 0 H', ‖M.run c (τ, ω')‖ ≤ B ω') :
    Integrable (M.run c) (M.meas i H') := by
  have hm := M.measurable_run hc
  refine (integrable_prod_iff' hm.aestronglyMeasurable).mpr ⟨h.mono fun ω hω => hω.1, ?_⟩
  refine hB.mono' ?_ ?_
  · exact (hm.norm.stronglyMeasurable.integral_prod_left'
      (μ := volume.restrict (Icc 0 H'))).aestronglyMeasurable
  · filter_upwards [h] with ω hω
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    exact hω.2

lemma posCons_of_sections {i : Bool} {H' : ℝ} {c : ℝ → Path → ℝ}
    (hc : Measurable (Function.uncurry c))
    (h : ∀ᵐ ω' ∂(M.P i), 1 ≤ M.γ → ∀ᵐ τ ∂(volume.restrict (Icc 0 H')), 0 < c τ ω') :
    M.PosCons (M.meas i H') c := by
  intro hγ
  have hmeas : MeasurableSet {x : ℝ × Path | 0 < c x.1 x.2} :=
    measurableSet_lt measurable_const hc
  rw [meas, Measure.ae_prod_iff_ae_ae hmeas]
  exact (Measure.ae_ae_comm (μ := volume.restrict (Icc 0 H')) (ν := M.P i)
    (p := fun τ ω => 0 < c τ ω) hmeas).mpr (h.mono fun ω hω => hω hγ)

/-! ### The payoff after `h` along a glued path -/

lemma run_glue {h H' : ℝ} (hH'0 : 0 ≤ H') {C C' : ℝ → Path → ℝ} {g ω' : Path}
    (hCC : ∀ τ ∈ Ioc 0 H', C (h + τ) g = C' τ ω') :
    ∫ σ in h..(h + H'), M.run C (σ, g) =
      exp (-(M.ρ * h)) * ∫ τ in (0:ℝ)..H', M.run C' (τ, ω') := by
  have := intervalIntegral.integral_comp_add_left (fun σ => M.run C (σ, g)) h (a := 0) (b := H')
  rw [add_zero] at this
  rw [← this, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr_ae (ae_of_all _ fun τ hτ => ?_)
  rw [uIoc_of_le hH'0] at hτ
  show exp (-(M.ρ * (h + τ))) * util M.γ (C (h + τ) g) =
    exp (-(M.ρ * h)) * (exp (-(M.ρ * τ)) * util M.γ (C' τ ω'))
  rw [hCC τ hτ, mul_add, neg_add, exp_add]; ring

lemma term_glue {t a h : ℝ} {j : Bool} {C C' : ℝ → Path → ℝ} (hC : IsPlan C) {ω ω' : Path}
    (hn : Nice ω) (hn' : Nice ω') (hh : 0 ≤ h) (hth : t + h ≤ M.T)
    (hI : IntervalIntegrable (fun s => C s (glue h ω ω')) volume 0 (M.T - t))
    (hCC : ∀ τ ∈ Ioc 0 (M.T - (t + h)), C (h + τ) (glue h ω ω') = C' τ ω') :
    M.term t a j C (glue h ω ω') =
      M.term (t + h) (wealth M.y (M.Dt t) a j C h ω) (state j h ω) C' ω' := by
  have hH'0 : 0 ≤ M.T - (t + h) := by linarith
  have hHe : M.T - t = h + (M.T - (t + h)) := by ring
  have hW : wealth M.y (M.Dt t) a j C h (glue h ω ω') = wealth M.y (M.Dt t) a j C h ω :=
    wealth_congr M.y (M.Dt t) a j hC hh (nice_glue hn hh hn') hn (sameHist_glue hn hh hn')
  rw [hHe] at hI
  rw [M.term_eq, M.term_eq, hHe, state_glue_add hn hh hn' j hH'0,
    M.wealth_split hh hH'0 hI (fun τ hτ => state_glue_add hn hh hn' j hτ.1.le) hCC, hW]

lemma wealth_glue {t a h τ : ℝ} {j : Bool} {C C' : ℝ → Path → ℝ} (hC : IsPlan C)
    {ω ω' : Path} (hn : Nice ω) (hn' : Nice ω') (hh : 0 ≤ h) (hτ : 0 ≤ τ)
    (hI : IntervalIntegrable (fun s => C s (glue h ω ω')) volume 0 (h + τ))
    (hCC : ∀ s ∈ Ioc 0 τ, C (h + s) (glue h ω ω') = C' s ω') :
    wealth M.y (M.Dt (t + h)) (wealth M.y (M.Dt t) a j C h ω) (state j h ω) C' τ ω' =
      wealth M.y (M.Dt t) a j C (h + τ) (glue h ω ω') := by
  have hW : wealth M.y (M.Dt t) a j C h (glue h ω ω') = wealth M.y (M.Dt t) a j C h ω :=
    wealth_congr M.y (M.Dt t) a j hC hh (nice_glue hn hh hn') hn (sameHist_glue hn hh hn')
  rw [M.wealth_split hh hτ hI (fun s hs => state_glue_add hn hh hn' j hs.1.le) hCC, hW]

/-! ### (18) with the reverse inequality -/

set_option maxHeartbeats 2000000 in
/-- **Step 3 of the proof of Lemma 25, (18) with the reverse inequality.** For a feasible plan
with a finite payoff, the value at `t + h` is integrable and the payoff is at most the right side
of (18). -/
theorem dpp_upper {j : Bool} {a t h : ℝ} {c : ℝ → Path → ℝ} (ht : t ∈ Icc 0 M.T) (hh : 0 ≤ h)
    (hth : t + h ≤ M.T) (hc : IsPlan c) (hf : M.Feasible t a j c) (hobj : M.obj t a j c ≠ ⊥) :
    Integrable (M.contVal j a t h c) (M.P j) ∧ (M.obj t a j c).toReal ≤ M.dppRhs j a t h c := by
  have hH : 0 ≤ M.T - t := by linarith [ht.2]
  have hhH : h ≤ M.T - t := by linarith
  have hH'0 : 0 ≤ M.T - (t + h) := by linarith
  have hHe : M.T - t = h + (M.T - (t + h)) := by ring
  have hth' : t + h ∈ Icc 0 M.T := ⟨by linarith [ht.1], hth⟩
  have hcont := M.integrable_contVal ht hh hth hc (M.feasibleOn_mono hh hhH hf)
  refine ⟨hcont, ?_⟩
  obtain ⟨hpos, hint, hterm⟩ := M.obj_ne_bot hobj
  have hint_h := M.integrable_run_mono hhH hint
  obtain ⟨eH, iH⟩ := M.integral_meas hH hint
  obtain ⟨eh, ih⟩ := M.integral_meas hh hint_h
  obtain ⟨Φ, hΦdef⟩ : ∃ Φ : Path → ℝ, Φ = fun ω => (∫ σ in (0:ℝ)..(M.T - t), M.run c (σ, ω)) -
      (∫ σ in (0:ℝ)..h, M.run c (σ, ω)) + exp (-(M.ρ * (M.T - t))) * M.term t a j c ω :=
    ⟨_, rfl⟩
  have hΦ : Integrable Φ (M.P j) := by rw [hΦdef]; exact (iH.sub ih).add (hterm.const_mul _)
  have hsubI : Integrable (fun ω => (∫ σ in (0:ℝ)..(M.T - t), M.run c (σ, ω)) -
      ∫ σ in (0:ℝ)..h, M.run c (σ, ω)) (M.P j) := iH.sub ih
  have hobj_eq : (M.obj t a j c).toReal =
      (∫ p, M.run c p ∂(M.meas j h)) + ∫ ω, Φ ω ∂(M.P j) := by
    rw [M.obj_eq hpos hint hterm, EReal.toReal_coe, eH, eh]
    simp only [hΦdef]
    rw [integral_add hsubI (hterm.const_mul _), integral_sub iH ih, integral_const_mul]
    ring
  rw [hobj_eq, M.markov_integral j hh hΦ]
  unfold dppRhs
  rw [← integral_const_mul]
  refine add_le_add le_rfl (integral_mono_ae (M.markov_integrable j hh hΦ).2
    (hcont.const_mul _) ?_)
  obtain ⟨N, hNdef⟩ : ∃ N : Path → ℝ, N = fun ω => ∫ σ in Icc 0 (M.T - t), ‖M.run c (σ, ω)‖ :=
    ⟨_, rfl⟩
  have hN : Integrable N (M.P j) := by rw [hNdef]; exact hint.norm.integral_prod_right
  have hgood : ∀ᵐ ω ∂(M.P j), (IntervalIntegrable (fun τ => c τ ω) volume 0 (M.T - t) ∧
      ∀ σ ∈ Icc 0 (M.T - t), M.abar ≤ wealth M.y (M.Dt t) a j c σ ω) ∧
      IntegrableOn (fun σ => M.run c (σ, ω)) (Icc 0 (M.T - t)) ∧
      (1 ≤ M.γ → ∀ᵐ σ ∂(volume.restrict (Icc 0 (M.T - t))), 0 < c σ ω) := by
    filter_upwards [hf, hint.prod_left_ae, M.posCons_ae hc hpos] with ω h2 h3 h4
    exact ⟨h2, h3, h4⟩
  filter_upwards [M.ae_nice j, hf, M.markov_ae j hh hgood, (M.markov_integrable j hh hΦ).1,
    (M.markov_integrable j hh hterm).1, (M.markov_integrable j hh hN).1]
    with ω hn hfω hgω hΦω htω hNω
  obtain ⟨i, hi⟩ : ∃ i, i = state j h ω := ⟨_, rfl⟩
  obtain ⟨W, hWdef⟩ : ∃ W, W = wealth M.y (M.Dt t) a j c h ω := ⟨_, rfl⟩
  have hW : M.abar ≤ W := by rw [hWdef]; exact hfω.2 h ⟨hh, hhH⟩
  rw [← hi] at hgω hΦω htω hNω
  have hcωP : IsPlan (contPlan h c ω) := isPlan_contPlan hh hc hn
  have hgood' : ∀ᵐ ω' ∂(M.P i), Nice ω' ∧
      (IntervalIntegrable (fun τ => c τ (glue h ω ω')) volume 0 (M.T - t) ∧
        ∀ σ ∈ Icc 0 (M.T - t), M.abar ≤ wealth M.y (M.Dt t) a j c σ (glue h ω ω')) ∧
      IntegrableOn (fun σ => M.run c (σ, glue h ω ω')) (Icc 0 (M.T - t)) ∧
      (1 ≤ M.γ → ∀ᵐ σ ∂(volume.restrict (Icc 0 (M.T - t))), 0 < c σ (glue h ω ω')) := by
    filter_upwards [hgω, M.ae_nice i] with ω' h1 h2 using ⟨h2, h1⟩
  have hsub : Icc h (h + (M.T - (t + h))) ⊆ Icc 0 (M.T - t) := by
    rw [← hHe]; exact Icc_subset_Icc hh le_rfl
  -- the run of the continuation plan, as a multiple of the run of `c`
  have hrunω : ∀ τ ω', M.run (contPlan h c ω) (τ, ω') =
      exp (M.ρ * h) * M.run c (h + τ, glue h ω ω') := by
    intro τ ω'
    show exp (-(M.ρ * τ)) * util M.γ (c (h + τ) (glue h ω ω')) =
      exp (M.ρ * h) * (exp (-(M.ρ * (h + τ))) * util M.γ (c (h + τ) (glue h ω ω')))
    rw [← mul_assoc, ← exp_add]; congr 2; ring
  -- facts about the continuation plan along good paths
  have hsec : ∀ᵐ ω' ∂(M.P i),
      IntervalIntegrable (fun τ => contPlan h c ω τ ω') volume 0 (M.T - (t + h)) ∧
      (∀ τ ∈ Icc 0 (M.T - (t + h)),
        M.abar ≤ wealth M.y (M.Dt (t + h)) W i (contPlan h c ω) τ ω') ∧
      IntegrableOn (fun τ => M.run (contPlan h c ω) (τ, ω')) (Icc 0 (M.T - (t + h))) ∧
      ∫ τ in Icc 0 (M.T - (t + h)), ‖M.run (contPlan h c ω) (τ, ω')‖ ≤
        exp (M.ρ * h) * N (glue h ω ω') ∧
      (1 ≤ M.γ → ∀ᵐ τ ∂(volume.restrict (Icc 0 (M.T - (t + h)))), 0 < contPlan h c ω τ ω') ∧
      M.term (t + h) W i (contPlan h c ω) ω' = M.term t a j c (glue h ω ω') ∧
      Φ (glue h ω ω') = exp (-(M.ρ * h)) *
        ((∫ τ in (0:ℝ)..(M.T - (t + h)), M.run (contPlan h c ω) (τ, ω')) +
          exp (-(M.ρ * (M.T - (t + h)))) * M.term (t + h) W i (contPlan h c ω) ω') := by
    filter_upwards [hgood'] with ω' ⟨hn', ⟨hI, hwg⟩, hrun, hposg⟩
    have hI' : IntervalIntegrable (fun s => c s (glue h ω ω')) volume 0
        (h + (M.T - (t + h))) := by rw [← hHe]; exact hI
    have hrunI : IntegrableOn (fun σ => M.run c (σ, glue h ω ω')) (Icc h (h + (M.T - (t + h)))) :=
      hrun.mono_set hsub
    have hrunS := integrableOn_shift hH'0 hrunI
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have h1 : IntervalIntegrable (fun s => c s (glue h ω ω')) volume h (M.T - t) := by
        refine hI.mono_set ?_
        rw [uIcc_of_le hhH, uIcc_of_le hH]; exact Icc_subset_Icc hh le_rfl
      have := h1.comp_add_left h
      rw [sub_self, show M.T - t - h = M.T - (t + h) by ring] at this
      exact this
    · intro τ hτ
      have hI'' : IntervalIntegrable (fun s => c s (glue h ω ω')) volume 0 (h + τ) := by
        refine hI.mono_set ?_
        rw [uIcc_of_le (by linarith [hτ.1]), uIcc_of_le hH]
        exact Icc_subset_Icc le_rfl (by linarith [hτ.2])
      rw [hi, hWdef, M.wealth_glue hc hn hn' hh hτ.1 hI'' (fun _ _ => rfl)]
      exact hwg (h + τ) ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
    · have e : (fun τ => M.run (contPlan h c ω) (τ, ω')) =
          fun τ => exp (M.ρ * h) * M.run c (h + τ, glue h ω ω') := funext fun τ => hrunω τ ω'
      rw [e]; exact hrunS.const_mul _
    · have e : (fun τ => ‖M.run (contPlan h c ω) (τ, ω')‖) =
          fun τ => exp (M.ρ * h) * ‖M.run c (h + τ, glue h ω ω')‖ := by
        funext τ; rw [hrunω, norm_mul, Real.norm_eq_abs (exp _), abs_of_pos (exp_pos _)]
      rw [e, integral_const_mul, hNdef]
      refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
      rw [integral_Icc_shift (fun σ => ‖M.run c (σ, glue h ω ω')‖) hH'0]
      exact setIntegral_mono_set hrun.norm (ae_of_all _ fun _ => norm_nonneg _)
        (Eventually.of_forall hsub)
    · intro hγ
      have h1 := ae_restrict_of_ae_restrict_of_subset hsub (hposg hγ)
      exact ae_shift h1
    · rw [hi, hWdef]
      exact (M.term_glue hc hn hn' hh hth hI (fun _ _ => rfl)).symm
    · have hrunI0 : IntervalIntegrable (fun σ => M.run c (σ, glue h ω ω')) volume 0 (M.T - t) :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hH).mpr hrun
      have hrunIh : IntervalIntegrable (fun σ => M.run c (σ, glue h ω ω')) volume 0 h :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hh).mpr
          (hrun.mono_set (Icc_subset_Icc le_rfl hhH))
      rw [hΦdef]
      simp only
      rw [intervalIntegral.integral_interval_sub_left hrunI0 hrunIh, hHe,
        M.run_glue hH'0 (C' := contPlan h c ω) (ω' := ω') (fun _ _ => rfl), ← hHe,
        hi, hWdef, M.term_glue (C' := contPlan h c ω) hc hn hn' hh hth hI (fun _ _ => rfl), hHe,
        mul_add, neg_add, exp_add]
      ring
  -- the continuation plan is feasible and has a finite payoff
  have hfeasω : M.Feasible (t + h) W i (contPlan h c ω) :=
    hsec.mono fun ω' hω' => ⟨hω'.1, hω'.2.1⟩
  have hposω : M.PosCons (M.meas i (M.T - (t + h))) (contPlan h c ω) :=
    M.posCons_of_sections hcωP.meas (hsec.mono fun ω' hω' => hω'.2.2.2.2.1)
  have hintω : Integrable (M.run (contPlan h c ω)) (M.meas i (M.T - (t + h))) :=
    M.integrable_run_of_sections hcωP.meas (hNω.const_mul (exp (M.ρ * h)))
      (hsec.mono fun ω' hω' => ⟨hω'.2.2.1, hω'.2.2.2.1⟩)
  have htermω : Integrable (M.term (t + h) W i (contPlan h c ω)) (M.P i) :=
    htω.congr (hsec.mono fun ω' hω' => hω'.2.2.2.2.2.1.symm)
  obtain ⟨eR, iR⟩ := M.integral_meas hH'0 hintω
  have hobjω := M.obj_eq hposω hintω htermω
  have hle : (M.obj (t + h) W i (contPlan h c ω)).toReal ≤ M.contVal j a t h c ω := by
    have h1 := M.obj_le_v hcωP hfeasω
    obtain ⟨-, hvt⟩ := M.step1.1 i W (t + h) hW hth'
    have hob : M.obj (t + h) W i (contPlan h c ω) ≠ ⊥ := by
      rw [hobjω]; exact EReal.coe_ne_bot _
    rw [M.contVal_eq_valF, ← hi, ← hWdef]
    exact EReal.toReal_le_toReal h1 hob hvt
  have heq : ∫ ω', Φ (glue h ω ω') ∂(M.P i) =
      exp (-(M.ρ * h)) * (M.obj (t + h) W i (contPlan h c ω)).toReal := by
    rw [integral_congr_ae (hsec.mono fun ω' hω' => hω'.2.2.2.2.2.2), integral_const_mul,
      integral_add iR (htermω.const_mul _), integral_const_mul, ← eR, hobjω, EReal.toReal_coe]
  rw [← hi, heq]
  exact mul_le_mul_of_nonneg_left hle (exp_pos _).le

end Model

end MFG.Household
