import MFGExistence.LowerDev

/-!
# Lemma 20, the lower bound (15), and Lemma 2

The first order condition of the scaling deviation (`foc_lwDev_lim`) bounds marginal utility
times wealth above the base on `E` by the cost `E ∫ e^{-ρs} I(s) c(s)^{1-γ} ds`. Exchanging the
order of integration (`LI_eq`), the cost is the expected value on `E` of the future,
`∫_τ^∞ e^{-ρs} c(s)^{1-γ} ds` (`tailC`). A bound on the future by a function `Bd` that marginal
utility times wealth exceeds on `E` makes `E` null (`null_of_tail`). With logarithmic utility the
future is `e^{-ρτ}/ρ` exactly, which gives (15) for `γ = 1` and Lemma 2.
-/

namespace MFG.Household

open MeasureTheory ProbabilityTheory Set Real Filter Topology
open scoped ENNReal

namespace Model

variable {M : Model}
variable {E : Set (ℝ × (IState × Path))} {c : ℝ → IState × Path → ℝ} {β η K2 : ℝ}

/-! ## The cost of the scaling as the value of the future on `E` -/

/-- The value of the future, `∫_τ^∞ e^{-ρs} c(s)^{1-γ} ds`. -/
noncomputable def tailC (M : Model) (c : ℝ → IState × Path → ℝ) (q : ℝ × (IState × Path)) : ℝ :=
  ∫ s in Ioi q.1, exp (-(M.ρ * s)) * c s q.2 ^ (1 - M.γ)

lemma ofReal_lwI (hE : M.LowSet c β η K2 E) {s : ℝ} (hs : 0 ≤ s) (p : IState × Path) :
    ENNReal.ofReal (lwI E s p) = ∫⁻ τ in Ici (0:ℝ),
      (Iic s).indicator (fun τ => ENNReal.ofReal (E.indicator (fun _ => (1:ℝ)) (τ, p))) τ := by
  rw [lintegral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
    show Iic s ∩ Ici (0:ℝ) = Icc 0 s by ext; simp [and_comm]]
  unfold lwI
  rw [intervalIntegral.integral_of_le hs, ofReal_integral_eq_lintegral_ofReal
    (intervalIntegrable_indE hE p 0 s).1 (ae_of_all _ fun τ => indE_nonneg τ p),
    setLIntegral_congr Ioc_ae_eq_Icc]

/-- **Exchanging the order of integration along a path**:
`∫₀^∞ h(s) I(s) ds = ∫₀^∞ 1_E(τ) ∫_τ^∞ h(s) ds dτ` for `h ≥ 0` integrable. -/
lemma integral_mul_lwI (hE : M.LowSet c β η K2 E) {h : ℝ → ℝ} (hh0 : ∀ s, 0 ≤ h s)
    (hhm : Measurable h) (hhi : IntegrableOn h (Ici 0)) (p : IState × Path) :
    ∫ s in Ici (0:ℝ), h s * lwI E s p =
      ∫ τ in Ici (0:ℝ), E.indicator (fun _ => (1:ℝ)) (τ, p) * ∫ s in Ioi τ, h s := by
  have hIm : Measurable fun τ => E.indicator (fun _ => (1:ℝ)) (τ, p) := by
    have := (measurable_indE hE).comp (measurable_id.prodMk (measurable_const (a := p)))
    simpa only [Function.comp_def, Function.uncurry_apply_pair, id] using this
  have hLm : Measurable fun s => lwI E s p := by
    have := (measurable_lwI hE).comp (measurable_id.prodMk (measurable_const (a := p)))
    simpa only [Function.comp_def, Function.uncurry_apply_pair, id] using this
  have htail_m : Measurable fun τ => ∫ s in Ioi τ, h s := by
    have hf : StronglyMeasurable (Function.uncurry fun (τ s : ℝ) =>
        if τ < s then h s else 0) :=
      Measurable.stronglyMeasurable (Measurable.ite (measurableSet_lt measurable_fst
        measurable_snd) (hhm.comp measurable_snd) measurable_const)
    have := (hf.integral_prod_right (ν := volume)).measurable
    convert this using 1
    funext τ
    rw [← integral_indicator measurableSet_Ioi]
    rfl
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun s => mul_nonneg (hh0 s)
      (lwI_nonneg hE s p)) (hhm.mul hLm).aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun τ => mul_nonneg (indE_nonneg τ p)
      (setIntegral_nonneg measurableSet_Ioi fun s _ => hh0 s))
      (hIm.mul htail_m).aestronglyMeasurable]
  congr 1
  obtain ⟨F, hF⟩ : ∃ F : ℝ → ℝ → ℝ≥0∞, F = fun τ s =>
      (Iic s).indicator (fun τ => ENNReal.ofReal (E.indicator (fun _ => (1:ℝ)) (τ, p))) τ *
        ENNReal.ofReal (h s) := ⟨_, rfl⟩
  have hFm : Measurable (Function.uncurry F) := by
    rw [hF]
    have e : (fun q : ℝ × ℝ => (Iic q.2).indicator (fun τ => ENNReal.ofReal
        (E.indicator (fun _ => (1:ℝ)) (τ, p))) q.1) = fun q =>
          if q.1 ≤ q.2 then ENNReal.ofReal (E.indicator (fun _ => (1:ℝ)) (q.1, p)) else 0 := by
      funext q; simp [Set.indicator, Set.mem_Iic]
    have h1 : Measurable fun q : ℝ × ℝ => (Iic q.2).indicator (fun τ => ENNReal.ofReal
        (E.indicator (fun _ => (1:ℝ)) (τ, p))) q.1 := by
      rw [e]
      exact Measurable.ite (measurableSet_le measurable_fst measurable_snd)
        (ENNReal.measurable_ofReal.comp (hIm.comp measurable_fst)) measurable_const
    exact h1.mul (ENNReal.measurable_ofReal.comp (hhm.comp measurable_snd))
  have hL : ∫⁻ s in Ici (0:ℝ), ENNReal.ofReal (h s * lwI E s p) =
      ∫⁻ s in Ici (0:ℝ), ∫⁻ τ in Ici (0:ℝ), F τ s := by
    refine setLIntegral_congr_fun measurableSet_Ici (fun s hs => ?_)
    have hm1 : Measurable fun τ => (Iic s).indicator
        (fun τ => ENNReal.ofReal (E.indicator (fun _ => (1:ℝ)) (τ, p))) τ :=
      (ENNReal.measurable_ofReal.comp hIm).indicator measurableSet_Iic
    rw [hF]
    simp only
    rw [lintegral_mul_const _ hm1, ← ofReal_lwI hE hs p,
      ← ENNReal.ofReal_mul (lwI_nonneg hE s p), mul_comm]
  have hFm' : AEMeasurable (Function.uncurry fun s τ => F τ s)
      ((volume.restrict (Ici (0:ℝ))).prod (volume.restrict (Ici (0:ℝ)))) :=
    (hFm.comp measurable_swap).aemeasurable
  rw [hL, lintegral_lintegral_swap (f := fun s τ => F τ s) hFm']
  refine setLIntegral_congr_fun measurableSet_Ici (fun τ hτ => ?_)
  rw [hF]
  simp only
  rw [ENNReal.ofReal_mul (indE_nonneg τ p)]
  have e2 : ∀ s, (Iic s).indicator (fun τ => ENNReal.ofReal
      (E.indicator (fun _ => (1:ℝ)) (τ, p))) τ * ENNReal.ofReal (h s) =
        ENNReal.ofReal (E.indicator (fun _ => (1:ℝ)) (τ, p)) *
          (Ici τ).indicator (fun s => ENNReal.ofReal (h s)) s := by
    intro s
    by_cases hts : τ ≤ s
    · rw [indicator_of_mem (mem_Iic.mpr hts), indicator_of_mem (mem_Ici.mpr hts)]
    · rw [indicator_of_notMem (fun h => hts (mem_Iic.mp h)),
        indicator_of_notMem (fun h => hts (mem_Ici.mp h)), zero_mul, mul_zero]
  simp_rw [e2]
  have hset : Ici τ ∩ Ici (0:ℝ) = Ici τ := by
    ext s
    simp only [mem_inter_iff, mem_Ici]
    exact ⟨fun h => h.1, fun h => ⟨h, le_trans hτ h⟩⟩
  have hm2 : Measurable fun s => (Ici τ).indicator (fun s => ENNReal.ofReal (h s)) s :=
    (ENNReal.measurable_ofReal.comp hhm).indicator measurableSet_Ici
  rw [lintegral_const_mul _ hm2,
    lintegral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici, hset,
    setLIntegral_congr Ioi_ae_eq_Ici.symm,
    ← ofReal_integral_eq_lintegral_ofReal (hhi.mono_set (fun s hs =>
      mem_Ici.mpr (le_trans hτ (le_of_lt (mem_Ioi.mp hs)))))
      (ae_of_all _ fun s => hh0 s)]

lemma measurable_tailC (hc : IsPPlan c) : Measurable (M.tailC c) := by
  have hf : StronglyMeasurable (Function.uncurry fun (q : ℝ × (IState × Path)) (s : ℝ) =>
      if q.1 < s then exp (-(M.ρ * s)) * c s q.2 ^ (1 - M.γ) else 0) := by
    refine Measurable.stronglyMeasurable (Measurable.ite
      (measurableSet_lt measurable_fst.fst measurable_snd) ?_ measurable_const)
    exact (measurable_snd.const_mul M.ρ).neg.exp.mul
      ((hc.meas.comp (measurable_snd.prodMk measurable_fst.snd)).pow_const _)
  have := (hf.integral_prod_right (ν := volume)).measurable
  convert this using 1
  funext q
  unfold tailC
  rw [← integral_indicator measurableSet_Ioi]
  rfl

/-- **The cost of the scaling is the value of the future on `E`**:
`E ∫ e^{-ρs} I(s) c(s)^{1-γ} ds = E ∫_E ∫_τ^∞ e^{-ρs} c(s)^{1-γ} ds dτ`. -/
theorem LI_eq (hE : M.LowSet c β η K2 E) {ν : Measure IState} [IsProbabilityMeasure ν]
    (hc : IsPPlan c) (hi : Integrable (M.prun c) (M.pmeasI ν)) :
    M.LI ν E c = ∫ q, E.indicator (M.tailC c) q ∂(M.pmeasI ν) := by
  have hR := integrable_rho_rpow hc hi (ν := ν)
  have hR' : Integrable (fun q : ℝ × (IState × Path) => exp (-(M.ρ * q.1)) *
      c q.1 q.2 ^ (1 - M.γ)) ((volume.restrict (Ici (0:ℝ))).prod (M.popP ν)) := hR
  have hsec := hR'.prod_left_ae
  have htail0 : ∀ q, 0 ≤ M.tailC c q := fun q => setIntegral_nonneg measurableSet_Ioi
    fun s _ => mul_nonneg (exp_pos _).le (Real.rpow_nonneg (hc.nonneg _ _) _)
  have hLm : Measurable fun q : ℝ × (IState × Path) =>
      exp (-(M.ρ * q.1)) * (lwI E q.1 q.2 * c q.1 q.2 ^ (1 - M.γ)) :=
    (measurable_fst.const_mul M.ρ).neg.exp.mul ((measurable_lwI hE).mul (hc.meas.pow_const _))
  have hRm : Measurable (E.indicator (M.tailC c)) := (measurable_tailC hc).indicator hE.meas
  unfold LI
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun q => mul_nonneg (exp_pos _).le
      (mul_nonneg (lwI_nonneg hE _ _) (Real.rpow_nonneg (hc.nonneg _ _) _)))
      hLm.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun q => indicator_nonneg
      (fun q _ => htail0 q) q) hRm.aestronglyMeasurable]
  congr 1
  rw [pmeasI, lintegral_prod_symm _ hLm.ennreal_ofReal.aemeasurable,
    lintegral_prod_symm _ hRm.ennreal_ofReal.aemeasurable]
  refine lintegral_congr_ae ?_
  filter_upwards [hsec] with p hp
  have hhm : Measurable fun s => exp (-(M.ρ * s)) * c s p ^ (1 - M.γ) :=
    (measurable_id.const_mul M.ρ).neg.exp.mul ((hc.meas.comp
      (measurable_id.prodMk measurable_const)).pow_const _)
  have hh0 : ∀ s, 0 ≤ exp (-(M.ρ * s)) * c s p ^ (1 - M.γ) := fun s =>
    mul_nonneg (exp_pos _).le (Real.rpow_nonneg (hc.nonneg _ _) _)
  have key := integral_mul_lwI hE hh0 hhm hp p
  have hIm : Measurable fun τ => E.indicator (fun _ => (1:ℝ)) (τ, p) := by
    have := (measurable_indE hE).comp (measurable_id.prodMk (measurable_const (a := p)))
    simpa only [Function.comp_def, Function.uncurry_apply_pair, id] using this
  have hLm' : Measurable fun s => lwI E s p := by
    have := (measurable_lwI hE).comp (measurable_id.prodMk (measurable_const (a := p)))
    simpa only [Function.comp_def, Function.uncurry_apply_pair, id] using this
  -- both sides are integrable along the path
  have hLi : IntegrableOn (fun s => exp (-(M.ρ * s)) * c s p ^ (1 - M.γ) * lwI E s p)
      (Ici 0) := by
    refine (hp.mul_const M.T).mono' (hhm.mul hLm').aestronglyMeasurable (ae_of_all _ fun s => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hh0 s), abs_of_nonneg (lwI_nonneg hE s p)]
    exact mul_le_mul_of_nonneg_left (lwI_le hE s p) (hh0 s)
  have htm : Measurable fun τ => ∫ s in Ioi τ, exp (-(M.ρ * s)) * c s p ^ (1 - M.γ) := by
    have := (measurable_tailC (M := M) hc).comp (measurable_id.prodMk (measurable_const (a := p)))
    simpa only [Function.comp_def, id, tailC] using this
  have hRi : IntegrableOn (fun τ => E.indicator (fun _ => (1:ℝ)) (τ, p) *
      ∫ s in Ioi τ, exp (-(M.ρ * s)) * c s p ^ (1 - M.γ)) (Ici 0) := by
    have hbd : IntegrableOn (fun τ => (Icc 0 M.T).indicator (fun _ => (1:ℝ)) τ *
        ∫ s in Ici (0:ℝ), exp (-(M.ρ * s)) * c s p ^ (1 - M.γ)) (Ici 0) := by
      refine Integrable.mul_const ?_ _
      refine (integrable_indicator_iff measurableSet_Icc).mpr ?_
      exact (integrableOn_const (by simp [Real.volume_Icc])).mono_measure
        Measure.restrict_le_self
    refine hbd.mono' (hIm.mul htm).aestronglyMeasurable
      (ae_of_all _ fun τ => ?_)
    by_cases hq : (τ, p) ∈ E
    · rw [indicator_of_mem hq, indicator_of_mem (hE.dates _ hq), one_mul, one_mul]
      have hτ := hE.dates _ hq
      have h0 : 0 ≤ ∫ s in Ioi τ, exp (-(M.ρ * s)) * c s p ^ (1 - M.γ) :=
        setIntegral_nonneg measurableSet_Ioi fun s _ => hh0 s
      rw [Real.norm_eq_abs, abs_of_nonneg h0]
      exact setIntegral_mono_set hp (ae_of_all _ fun s => hh0 s)
        (ae_of_all _ fun s hs => mem_Ici.mpr (le_trans hτ.1 (le_of_lt (mem_Ioi.mp hs))))
    · rw [indicator_of_notMem hq, zero_mul, norm_zero]
      exact mul_nonneg (indicator_nonneg (fun _ _ => zero_le_one) _)
        (setIntegral_nonneg measurableSet_Ici fun s _ => hh0 s)
  have e1 : ∫⁻ s in Ici (0:ℝ), ENNReal.ofReal (exp (-(M.ρ * s)) * (lwI E s p *
      c s p ^ (1 - M.γ))) = ENNReal.ofReal (∫ s in Ici (0:ℝ),
        exp (-(M.ρ * s)) * c s p ^ (1 - M.γ) * lwI E s p) := by
    rw [ofReal_integral_eq_lintegral_ofReal hLi (ae_of_all _ fun s =>
      mul_nonneg (hh0 s) (lwI_nonneg hE s p))]
    congr 1; funext s; congr 1; ring
  have e2 : ∫⁻ τ in Ici (0:ℝ), ENNReal.ofReal (E.indicator (M.tailC c) (τ, p)) =
      ENNReal.ofReal (∫ τ in Ici (0:ℝ), E.indicator (fun _ => (1:ℝ)) (τ, p) *
        ∫ s in Ioi τ, exp (-(M.ρ * s)) * c s p ^ (1 - M.γ)) := by
    rw [ofReal_integral_eq_lintegral_ofReal hRi (ae_of_all _ fun τ => mul_nonneg
      (indicator_nonneg (fun _ _ => zero_le_one) _) (setIntegral_nonneg measurableSet_Ioi
        fun s _ => hh0 s))]
    congr 1; funext τ
    by_cases hq : (τ, p) ∈ E
    · simp only [indicator_of_mem hq, one_mul, tailC]
    · simp only [indicator_of_notMem hq, zero_mul]
  rw [e1, e2, key]

/-! ## From a bound on the future to a null set -/

/-- **A bound on the value of the future that marginal utility times wealth exceeds on `E`
makes `E` null.** -/
theorem null_of_tail (htail : M.Tail) {ν : Measure IState} [IsProbabilityMeasure ν] {A0 : ℝ}
    (hsupp : M.Supp ν A0) (hE : M.LowSet c β η K2 E) (hc : IsPPlan c) (hf : M.PFeasI ν c)
    (hJb : M.JI ν c ≠ ⊥) (hopt : M.JI ν c = M.VI ν) (hz : ∀ s j, 0 ≤ M.y j + M.r s * β)
    (hβ : M.abar ≤ β) {Bd : ℝ × (IState × Path) → ℝ} (hBdm : Measurable Bd)
    (hBd0 : ∀ q ∈ E, 0 ≤ Bd q)
    (hBdi : Integrable (E.indicator fun q => exp (-(M.ρ * q.1)) * Bd q) (M.pmeasI ν))
    (htailBd : ∫ q, E.indicator (M.tailC c) q ∂(M.pmeasI ν) ≤
      ∫ q, E.indicator (fun q => exp (-(M.ρ * q.1)) * Bd q) q ∂(M.pmeasI ν))
    (hlt : ∀ q ∈ E, 0 < c q.1 q.2 → Bd q < (M.pw c q.1 q.2 - β) * c q.1 q.2 ^ (-M.γ)) :
    M.pmeasI ν E = 0 := by
  obtain ⟨hp, hi⟩ := M.JI_ne_bot hJb
  have hfoc := foc_lwDev_lim htail hsupp hE hc hf hJb hopt hz hβ
  rw [LI_eq hE hc hi] at hfoc
  obtain ⟨f, hfdef⟩ : ∃ f : ℝ × (IState × Path) → ℝ≥0∞, f = fun q => ENNReal.ofReal
      (E.indicator (fun q => exp (-(M.ρ * q.1)) * Bd q) q) := ⟨_, rfl⟩
  have hf0 : ∀ q, 0 ≤ E.indicator (fun q => exp (-(M.ρ * q.1)) * Bd q) q := fun q =>
    indicator_nonneg (fun q hq => mul_nonneg (exp_pos _).le (hBd0 q hq)) q
  have hfint : ∫⁻ q, f q ∂(M.pmeasI ν) =
      ENNReal.ofReal (∫ q, E.indicator (fun q => exp (-(M.ρ * q.1)) * Bd q) q ∂(M.pmeasI ν)) := by
    rw [hfdef, ofReal_integral_eq_lintegral_ofReal hBdi (ae_of_all _ hf0)]
  have hgm : Measurable fun q : ℝ × (IState × Path) =>
      ENNReal.ofReal (exp (-(M.ρ * q.1)) * M.lwB E c β q.1 q.2) * muE M.γ (c q.1 q.2) :=
    (ENNReal.measurable_ofReal.comp ((measurable_fst.const_mul M.ρ).neg.exp.mul
      (measurable_lwB hE hc))).mul ((measurable_muE M.γ).comp hc.meas)
  have hle_tot : ∫⁻ q, ENNReal.ofReal (exp (-(M.ρ * q.1)) * M.lwB E c β q.1 q.2) *
      muE M.γ (c q.1 q.2) ∂(M.pmeasI ν) ≤ ∫⁻ q, f q ∂(M.pmeasI ν) := by
    rw [hfint]; exact le_trans hfoc (ENNReal.ofReal_le_ofReal htailBd)
  by_contra hne
  have hpt : ∀ q, q ∈ E → f q < ENNReal.ofReal (exp (-(M.ρ * q.1)) * M.lwB E c β q.1 q.2) *
      muE M.γ (c q.1 q.2) := by
    intro q hq
    have hb : M.lwB E c β q.1 q.2 = M.pw c q.1 q.2 - β := by
      unfold lwB; rw [indicator_of_mem hq]
    have hbpos : 0 < M.pw c q.1 q.2 - β := lt_of_lt_of_le hE.pos (hE.wealth q hq).1
    simp only [hfdef, indicator_of_mem hq, hb]
    unfold muE
    by_cases hcpos : 0 < c q.1 q.2
    · simp only [hcpos, ↓reduceIte]
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr ?_
      have := hlt q hq hcpos
      have he := exp_pos (-(M.ρ * q.1))
      nlinarith
    · simp only [hcpos, ↓reduceIte]
      rw [ENNReal.mul_top (by rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity)]
      exact ENNReal.ofReal_lt_top
  have hle_pt : ∀ q, f q ≤ ENNReal.ofReal (exp (-(M.ρ * q.1)) * M.lwB E c β q.1 q.2) *
      muE M.γ (c q.1 q.2) := by
    intro q
    by_cases hq : q ∈ E
    · exact (hpt q hq).le
    · simp only [hfdef, indicator_of_notMem hq, ENNReal.ofReal_zero]; exact zero_le
  have hfin : ∫⁻ q, f q ∂(M.pmeasI ν) ≠ ⊤ := by rw [hfint]; exact ENNReal.ofReal_ne_top
  have hlt' := lintegral_strict_mono_of_ae_le_of_ae_lt_on hgm.aemeasurable hfin
    (ae_of_all _ hle_pt) hne (ae_of_all _ hpt)
  exact absurd hle_tot (not_le.mpr hlt')

/-- **The covering argument**: if every set of dates and households on which consumption is
below `L` and wealth above the base lies in `[η, K₂]` is null, then `c ≥ L` almost everywhere on
`[0, T]` wherever wealth is above the base. -/
theorem lower_ae (htail : M.Tail) {ν : Measure IState} [IsProbabilityMeasure ν]
    (hc : IsPPlan c) (hf : M.PFeasI ν c) {L : ℝ × (IState × Path) → ℝ} (hLm : Measurable L)
    (hLad : ∀ τ, 0 ≤ τ → ∀ x ω ω', Nice ω → Nice ω' → SameHist τ ω ω' →
      L (τ, (x, ω)) = L (τ, (x, ω')))
    (hnull : ∀ (η K2 : ℝ) (E : Set (ℝ × (IState × Path))), M.LowSet c β η K2 E →
      (∀ q ∈ E, c q.1 q.2 < L q) → M.pmeasI ν E = 0) :
    ∀ᵐ q ∂(M.pmeasI ν), q.1 ∈ Icc 0 M.T → 0 < M.pw c q.1 q.2 - β → L q ≤ c q.1 q.2 := by
  have hpw := M.measurable_pw_joint hc.meas
  obtain ⟨Bad, hBad⟩ : ∃ Bad : Set (ℝ × (IState × Path)), Bad = {q | q.1 ∈ Icc 0 M.T ∧
      0 < M.pw c q.1 q.2 - β ∧ c q.1 q.2 < L q} := ⟨_, rfl⟩
  have hBadm : MeasurableSet Bad := by
    have h1 : MeasurableSet {q : ℝ × (IState × Path) | q.1 ∈ Icc 0 M.T} :=
      measurable_fst measurableSet_Icc
    have h2 : MeasurableSet {q : ℝ × (IState × Path) | 0 < M.pw c q.1 q.2 - β} :=
      measurableSet_lt measurable_const (hpw.sub measurable_const)
    have h3 : MeasurableSet {q : ℝ × (IState × Path) | c q.1 q.2 < L q} :=
      measurableSet_lt hc.meas hLm
    rw [hBad]
    exact h1.inter (h2.inter h3)
  obtain ⟨En, hEn⟩ : ∃ En : ℕ → Set (ℝ × (IState × Path)), En = fun n : ℕ => Bad ∩
      {q | 1 / ((n : ℝ) + 1) ≤ M.pw c q.1 q.2 - β ∧ M.pw c q.1 q.2 - β ≤ (n : ℝ) + 1} :=
    ⟨_, rfl⟩
  have hnullE : ∀ n, M.pmeasI ν (En n) = 0 := by
    intro n
    have hn1 : (0:ℝ) < (n : ℝ) + 1 := by positivity
    have hmeas : MeasurableSet (En n) := by
      have h1 : MeasurableSet {q : ℝ × (IState × Path) | 1 / ((n : ℝ) + 1) ≤ M.pw c q.1 q.2 - β} :=
        measurableSet_le measurable_const (hpw.sub measurable_const)
      have h2 : MeasurableSet {q : ℝ × (IState × Path) | M.pw c q.1 q.2 - β ≤ (n : ℝ) + 1} :=
        measurableSet_le (hpw.sub measurable_const) measurable_const
      rw [hEn]
      exact hBadm.inter (h1.inter h2)
    have hadapt : ∀ τ, 0 ≤ τ → ∀ x ω ω', Nice ω → Nice ω' → SameHist τ ω ω' →
        ((τ, (x, ω)) ∈ En n ↔ (τ, (x, ω')) ∈ En n) := by
      intro τ hτ x ω ω' hn hn' hs
      rw [hEn, hBad]
      simp only [mem_inter_iff, mem_ofPred_eq]
      rw [hc.adapted τ hτ x ω ω' hn hn' hs, M.pw_adapted hc hτ x hn hn' hs,
        hLad τ hτ x ω ω' hn hn' hs]
    have hdates : ∀ q ∈ En n, q.1 ∈ Icc 0 M.T := fun q hq => by
      rw [hEn, hBad] at hq; exact hq.1.1
    have hwealth : ∀ q ∈ En n, 1 / ((n : ℝ) + 1) ≤ M.pw c q.1 q.2 - β ∧
        M.pw c q.1 q.2 - β ≤ (n : ℝ) + 1 := fun q hq => by rw [hEn] at hq; exact hq.2
    have hle : 1 / ((n : ℝ) + 1) ≤ (n : ℝ) + 1 := by
      rw [div_le_iff₀ hn1]; nlinarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
    exact hnull _ _ _ ⟨hmeas, hadapt, hdates, hwealth, by positivity, hle⟩
      (fun q hq => by rw [hEn, hBad] at hq; exact hq.1.2.2)
  have hcover : Bad ⊆ ⋃ n, En n := by
    intro q hq
    rw [hBad] at hq
    obtain ⟨n1, hn1⟩ := exists_nat_one_div_lt hq.2.1
    obtain ⟨n2, hn2⟩ := exists_nat_ge (M.pw c q.1 q.2 - β)
    refine mem_iUnion.mpr ⟨n1 + n2, ?_⟩
    rw [hEn]
    refine ⟨by rw [hBad]; exact hq, ?_, ?_⟩
    · refine le_trans (one_div_le_one_div_of_le (by positivity) ?_) hn1.le
      push_cast; linarith [(Nat.cast_nonneg n2 : (0:ℝ) ≤ n2)]
    · push_cast; linarith [(Nat.cast_nonneg n1 : (0:ℝ) ≤ n1)]
  have hBnull : M.pmeasI ν Bad = 0 := measure_mono_null hcover (measure_iUnion_null hnullE)
  rw [ae_iff]
  refine measure_mono_null (fun q hq => ?_) hBnull
  simp only [mem_ofPred_eq, not_imp, not_le] at hq
  rw [hBad]
  exact hq

/-! ## Logarithmic utility: Lemma 20 (15) with `γ = 1` and Lemma 2 -/

lemma tailC_log (hγ : M.γ = 1) (q : ℝ × (IState × Path)) :
    M.tailC c q = exp (-(M.ρ * q.1)) * (1 / M.ρ) := by
  unfold tailC
  simp only [hγ, sub_self, Real.rpow_zero, mul_one]
  rw [← integral_exp_neg_Ioi' M.hρ (t := q.1), ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi (fun s _ => ?_)
  rw [← exp_add]; congr 1; ring

/-- The scaling argument with logarithmic utility and base `β`: `c ≥ ρ (a - β)`. -/
theorem lower_log (htail : M.Tail) {ν : Measure IState} [IsProbabilityMeasure ν] {A0 : ℝ}
    (hsupp : M.Supp ν A0) (hγ : M.γ = 1) (hc : IsPPlan c) (hf : M.PFeasI ν c)
    (hJb : M.JI ν c ≠ ⊥) (hopt : M.JI ν c = M.VI ν) (hz : ∀ s j, 0 ≤ M.y j + M.r s * β)
    (hβ : M.abar ≤ β) :
    ∀ᵐ q ∂(M.pmeasI ν), q.1 ∈ Icc 0 M.T → M.ρ * (M.pw c q.1 q.2 - β) ≤ c q.1 q.2 := by
  have hpw := M.measurable_pw_joint hc.meas
  have h := lower_ae (β := β) (L := fun q => M.ρ * (M.pw c q.1 q.2 - β)) htail hc hf
    ((hpw.sub measurable_const).const_mul M.ρ)
    (fun τ hτ x ω ω' hn hn' hs => by simp only [M.pw_adapted hc hτ x hn hn' hs]) ?_
  · filter_upwards [h] with q hq hτ
    by_cases hb : 0 < M.pw c q.1 q.2 - β
    · exact hq hτ hb
    · exact le_trans (mul_nonpos_of_nonneg_of_nonpos M.hρ.le (not_lt.mp hb)) (hc.nonneg _ _)
  · intro η K2 E hE hEbad
    refine null_of_tail htail hsupp hE hc hf hJb hopt hz hβ (Bd := fun _ => 1 / M.ρ)
      measurable_const (fun q _ => by have := M.hρ; positivity) ?_ ?_ ?_
    · refine Integrable.indicator ?_ hE.meas
      exact (M.integrable_exp_pmeasI (ν := ν)).mul_const _
    · refine le_of_eq (integral_congr_ae (ae_of_all _ fun q => ?_))
      by_cases hq : q ∈ E
      · simp only [indicator_of_mem hq, tailC_log hγ]
      · simp only [indicator_of_notMem hq]
    · intro q hq hcpos
      have := hEbad q hq
      rw [hγ, Real.rpow_neg_one, ← div_eq_mul_inv, lt_div_iff₀ hcpos]
      have hρ := M.hρ
      rw [div_mul_eq_mul_div, div_lt_iff₀ hρ]
      linarith

/-- **Lemma 20, the lower bound (15), with logarithmic utility** (`m_r = ρ`):
`c(t) ≥ ρ (a(t) - a̲)` for almost every date `t ∈ [0, T]` and almost every household. -/
theorem lemma20_lower_log (htail : M.Tail) {ν : Measure IState} [IsProbabilityMeasure ν]
    {A0 : ℝ} (hsupp : M.Supp ν A0) (hγ : M.γ = 1) (hc : IsPPlan c) (hf : M.PFeasI ν c)
    (hJb : M.JI ν c ≠ ⊥) (hopt : M.JI ν c = M.VI ν) :
    ∀ᵐ q ∂(M.pmeasI ν), q.1 ∈ Icc 0 M.T → M.ρ * (M.pw c q.1 q.2 - M.abar) ≤ c q.1 q.2 :=
  lower_log htail hsupp hγ hc hf hJb hopt (fun s j => (M.dispInc_pos j (M.hr_hi s)).le) le_rfl

/-- **Lemma 2 (consumption out of wealth).** With logarithmic utility the optimal plan consumes
at least `ρ` times wealth: `c(t) ≥ ρ a(t)` for almost every date `t ∈ [0, T]` and almost every
household (in particular wherever `a(t) > 0`). -/
theorem lemma2 (htail : M.Tail) {ν : Measure IState} [IsProbabilityMeasure ν] {A0 : ℝ}
    (hsupp : M.Supp ν A0) (hγ : M.γ = 1) (hc : IsPPlan c) (hf : M.PFeasI ν c)
    (hJb : M.JI ν c ≠ ⊥) (hopt : M.JI ν c = M.VI ν) :
    ∀ᵐ q ∂(M.pmeasI ν), q.1 ∈ Icc 0 M.T → M.ρ * M.pw c q.1 q.2 ≤ c q.1 q.2 := by
  have h := lower_log (β := 0) htail hsupp hγ hc hf hJb hopt
    (fun s j => by rw [mul_zero, add_zero]; exact M.y_nonneg j) M.habar
  filter_upwards [h] with q hq hτ
  have := hq hτ
  rwa [sub_zero] at this

end Model

end MFG.Household
