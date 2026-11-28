import MFGExistence.Lemma13Step1

/-!
# Lemma 13: income switches after a date

Steps 2 and 3 of the proof of Lemma 13 restrict the Euler inequality to the paths along which
income does not switch on `(t, s]`. This file provides the tools on the canonical space:

* `l13_nsw t s ω` is the indicator of no switch on `(t, s]`;
* `l13_calmPath t ω` follows `ω` up to `t` and then does not switch before `t + T + 1`. Along a path
  without a switch on `(t, t + d]`, `d ≤ T`, the history up to `t + d` is that of `l13_calmPath t ω`
  (`sameHist_calmPath`), so consumption at `t + d` is a function of the history up to `t`;
* the Markov property at `t` gives `E[G 1{no switch on (t, t+d]}] = E[G e^{-λ_{j(t)} d}]` for every
  function `G` of the history up to `t` (`l13_integral_nsw`, and `l13_integral_nsw_dates` integrated over
  dates);
* a switch happens at a given date with probability zero (`l13_ae_no_switch_at`), so almost every path
  has no switch on a neighbourhood of a given date (`l13_no_switch_near`).
-/

namespace MFG.Household

open MeasureTheory ProbabilityTheory Set Real Filter Topology
open scoped ENNReal

/-! ## Paths without switches -/

/-- The indicator of no income switch on `(t, s]`. -/
noncomputable def l13_nsw (t s : ℝ) (ω : Path) : ℝ := if njumps s ω = njumps t ω then 1 else 0

lemma l13_nsw_nonneg (t s : ℝ) (ω : Path) : 0 ≤ l13_nsw t s ω := by
  unfold l13_nsw; split_ifs <;> norm_num

lemma l13_nsw_le_one (t s : ℝ) (ω : Path) : l13_nsw t s ω ≤ 1 := by
  unfold l13_nsw; split_ifs <;> norm_num

lemma l13_measurable_nsw : Measurable fun q : ℝ × ℝ × Path => l13_nsw q.1 q.2.1 q.2.2 := by
  unfold l13_nsw
  have h1 : Measurable fun q : ℝ × ℝ × Path => njumps q.2.1 q.2.2 :=
    measurable_njumps.comp (measurable_snd.fst.prodMk measurable_snd.snd)
  have h2 : Measurable fun q : ℝ × ℝ × Path => njumps q.1 q.2.2 :=
    measurable_njumps.comp (measurable_fst.prodMk measurable_snd.snd)
  exact Measurable.ite (measurableSet_eq_fun h1 h2) measurable_const measurable_const

/-- A path with first holding time `H` and unit holding times after. -/
noncomputable def l13_calm (H : ℝ) : Path := fun k => if k = 0 then H else 1

lemma l13_jt_calm (H : ℝ) (n : ℕ) : jt (n + 1) (l13_calm H) = H + n := by
  induction n with
  | zero => simp [jt, l13_calm]
  | succ n ih =>
    rw [jt_succ, ih]
    simp only [l13_calm, Nat.add_one_ne_zero, ite_false]
    push_cast; ring

lemma l13_nice_calm {H : ℝ} (hH : 0 < H) : Nice (l13_calm H) := by
  refine ⟨fun k => ?_, fun x => ?_⟩
  · unfold l13_calm; split_ifs <;> linarith
  · obtain ⟨n, hn⟩ := exists_nat_gt (x - H)
    exact ⟨n + 1, by rw [l13_jt_calm]; linarith⟩

lemma l13_njumps_calm {H σ : ℝ} (hσ : σ < H) : njumps σ (l13_calm H) = 0 :=
  njumps_eq_zero_of_lt (by simpa [l13_calm] using hσ)

/-- Gluing the same continuation to two paths with the same history up to `h` gives paths with
the same history at every date. -/
lemma l13_sameHist_glue_left {h : ℝ} (hh : 0 ≤ h) {ω₁ ω₂ ω' : Path} (h₁ : Nice ω₁) (h₂ : Nice ω₂)
    (h' : Nice ω') (hs : SameHist h ω₁ ω₂) (σ : ℝ) :
    SameHist σ (glue h ω₁ ω') (glue h ω₂ ω') := by
  intro τ hτ
  rcases lt_or_ge τ h with hlt | hge
  · rw [njumps_glue_of_lt h₁ hh h' hτ.1 hlt, njumps_glue_of_lt h₂ hh h' hτ.1 hlt]
    exact hs τ ⟨hτ.1, hlt.le⟩
  · have e : τ = h + (τ - h) := by ring
    rw [e, njumps_glue_add h₁ hh h' (by linarith), njumps_glue_add h₂ hh h' (by linarith),
      Nat.bodd_add, Nat.bodd_add, hs h ⟨hh, le_rfl⟩]

/-- After `h`, the glued path does not switch on `(h, h + d]` iff the continuation does not
switch by `d`. -/
lemma l13_nsw_glue {h d : ℝ} (hh : 0 ≤ h) (hd : 0 ≤ d) {ω ω' : Path} (hω : Nice ω)
    (hω' : Nice ω') : l13_nsw h (h + d) (glue h ω ω') = if d < ω' 0 then 1 else 0 := by
  unfold l13_nsw
  rw [njumps_glue_add hω hh hω' hd, njumps_glue hω hh hω']
  by_cases hlt : d < ω' 0
  · rw [njumps_eq_zero_of_lt hlt, add_zero]; simp only [hlt, ↓reduceIte]
  · simp only [hlt, ↓reduceIte]
    rw [ite_eq_right_iff]
    intro heq
    exfalso
    have h0 : njumps d ω' = 0 := by omega
    have := (hω'.njumps_spec hd).2
    rw [h0, zero_add, jt_one] at this
    exact hlt this

/-- Without a switch on `(h, h + d]`, a path has the history up to `h + d` of the path that
follows it up to `h` and then does not switch before `h + H`, `d < H`. -/
lemma l13_sameHist_calm {h d H : ℝ} (hh : 0 ≤ h) (hd : 0 ≤ d) (hdH : d < H) {ω : Path}
    (hω : Nice ω) (hns : l13_nsw h (h + d) ω = 1) : SameHist (h + d) ω (glue h ω (l13_calm H)) := by
  have hH : 0 < H := lt_of_le_of_lt hd hdH
  have hsh := nice_shift hω hh
  have h0 : njumps d (shift h ω) = 0 := by
    have := njumps_shift hω hh hd
    unfold l13_nsw at hns
    split_ifs at hns with heq
    · omega
    · norm_num at hns
  have hfirst : d < shift h ω 0 := by
    have := (hsh.njumps_spec hd).2
    rw [h0, zero_add, jt_one] at this; exact this
  have hs : SameHist d (shift h ω) (l13_calm H) := by
    intro τ hτ
    rw [njumps_eq_zero_of_lt (lt_of_le_of_lt hτ.2 hfirst),
      l13_njumps_calm (lt_of_le_of_lt hτ.2 hdH)]
  have := sameHist_glue_glue hω hh hsh (l13_nice_calm hH) hs
  rwa [glue_shift] at this

/-- Joint measurability of gluing a fixed continuation. -/
lemma l13_measurable_glue_joint (ω' : Path) : Measurable fun q : ℝ × Path => glue q.1 q.2 ω' := by
  refine measurable_pi_iff.mpr fun k => ?_
  have hF : Measurable fun q : ℕ × (ℝ × Path) => glueN q.1 q.2.1 q.2.2 ω' k := by
    refine measurable_from_prod_countable_right fun n => ?_
    show Measurable fun q : ℝ × Path => glueN n q.1 q.2 ω' k
    unfold glueN
    by_cases hk : k < n
    · simp only [hk, ite_true]; exact (measurable_pi_apply k).comp measurable_snd
    · by_cases hk' : k = n
      · subst hk'
        simp only [lt_irrefl, ite_true, ite_false]
        exact (measurable_fst.sub ((measurable_jt k).comp measurable_snd)).add measurable_const
      · simp only [hk, hk', ite_false]
        exact measurable_const
  exact hF.comp (measurable_njumps.prodMk measurable_id)

namespace Model

variable (M : Model)

/-- The path that follows `ω` up to `t` and then does not switch before `t + T + 1`. -/
noncomputable def l13_calmPath (t : ℝ) (ω : Path) : Path := glue t ω (l13_calm (M.T + 1))

/-- Consumption at `t + d` along the path without a switch after `t`. -/
noncomputable def l13_calmC (c : ℝ → IState × Path → ℝ) (d : ℝ) (q : ℝ × (IState × Path)) : ℝ :=
  c (q.1 + d) (q.2.1, M.l13_calmPath q.1 q.2.2)

variable {M}

lemma l13_measurable_calmPath : Measurable fun q : ℝ × Path => M.l13_calmPath q.1 q.2 :=
  l13_measurable_glue_joint _

lemma l13_measurable_calmC {c : ℝ → IState × Path → ℝ} (hc : Measurable (Function.uncurry c))
    (d : ℝ) : Measurable (M.l13_calmC c d) := by
  unfold l13_calmC
  have h1 : Measurable fun q : ℝ × (IState × Path) => M.l13_calmPath q.1 q.2.2 :=
    l13_measurable_calmPath.comp (measurable_fst.prodMk measurable_snd.snd)
  have := hc.comp ((measurable_fst.add_const d).prodMk (measurable_snd.fst.prodMk h1))
  simpa only [Function.comp_def, Function.uncurry_apply_pair] using this

lemma l13_measurable_calmC_joint {c : ℝ → IState × Path → ℝ} (hc : Measurable (Function.uncurry c)) :
    Measurable fun z : ℝ × (ℝ × (IState × Path)) => M.l13_calmC c z.1 z.2 := by
  unfold l13_calmC
  have h1 : Measurable fun z : ℝ × (ℝ × (IState × Path)) => M.l13_calmPath z.2.1 z.2.2.2 :=
    l13_measurable_calmPath.comp (measurable_snd.fst.prodMk measurable_snd.snd.snd)
  have h2 : Measurable fun z : ℝ × (ℝ × (IState × Path)) => z.2.1 + z.1 :=
    measurable_snd.fst.add measurable_fst
  have := hc.comp (h2.prodMk (measurable_snd.snd.fst.prodMk h1))
  simpa only [Function.comp_def, Function.uncurry_apply_pair] using this

lemma l13_nice_calmPath {t : ℝ} (ht : 0 ≤ t) {ω : Path} (hω : Nice ω) : Nice (M.l13_calmPath t ω) :=
  nice_glue hω ht (l13_nice_calm (by linarith [M.hT]))

/-- Consumption at `t + d` along the path without a switch is a function of the history up to
`t`. -/
lemma l13_calmC_adapted {c : ℝ → IState × Path → ℝ} (hc : IsPPlan c) {d t : ℝ} (hd : 0 ≤ d)
    (ht : 0 ≤ t) (x : IState) {ω ω' : Path} (hn : Nice ω) (hn' : Nice ω')
    (hs : SameHist t ω ω') : M.l13_calmC c d (t, (x, ω)) = M.l13_calmC c d (t, (x, ω')) := by
  unfold l13_calmC l13_calmPath
  simp only
  exact hc.adapted (t + d) (by linarith) x _ _ (nice_glue hn ht (l13_nice_calm (by linarith [M.hT])))
    (nice_glue hn' ht (l13_nice_calm (by linarith [M.hT])))
    (l13_sameHist_glue_left ht hn hn' (l13_nice_calm (by linarith [M.hT])) hs _)

/-- Without a switch on `(t, t + d]`, `d ≤ T`, consumption at `t + d` is its value along the path
without a switch. -/
lemma l13_calmC_eq {c : ℝ → IState × Path → ℝ} (hc : IsPPlan c) {d t : ℝ} (hd : 0 ≤ d)
    (hdT : d ≤ M.T) (ht : 0 ≤ t) {p : IState × Path} (hn : Nice p.2)
    (hns : l13_nsw t (t + d) p.2 = 1) : c (t + d) p = M.l13_calmC c d (t, p) := by
  unfold l13_calmC l13_calmPath
  simp only
  have := hc.adapted (t + d) (by linarith) p.1 p.2 _ hn
    (nice_glue hn ht (l13_nice_calm (by linarith [M.hT])))
    (l13_sameHist_calm (H := M.T + 1) ht hd (by linarith) hn hns)
  simpa only [Prod.mk.eta] using this

/-! ## The Markov property for the event of no switch -/

/-- **No switch on `(t, t + d]`.** For a bounded function `G` of the history up to `t`,
`E[G 1{no switch on (t, t + d]}] = E[G e^{-λ_{j(t)} d}]`. -/
theorem l13_integral_nsw {ν : Measure IState} [IsProbabilityMeasure ν] {t d : ℝ} (ht : 0 ≤ t)
    (hd : 0 ≤ d) {G : IState × Path → ℝ} (hGm : Measurable G) {C : ℝ} (hGb : ∀ p, |G p| ≤ C)
    (hGad : ∀ x ω ω', Nice ω → Nice ω' → SameHist t ω ω' → G (x, ω) = G (x, ω')) :
    ∫ p, G p * l13_nsw t (t + d) p.2 ∂(M.popP ν) =
      ∫ p, G p * exp (-(M.lam (state p.1.2 t p.2) * d)) ∂(M.popP ν) := by
  have hnm : Measurable fun p : IState × Path => l13_nsw t (t + d) p.2 := by
    have := l13_measurable_nsw.comp ((measurable_const (a := t)).prodMk
      ((measurable_const (a := t + d)).prodMk
        (measurable_snd : Measurable fun p : IState × Path => p.2)))
    simpa only [Function.comp_def] using this
  have hint : Integrable (fun p => G p * l13_nsw t (t + d) p.2) (M.popP ν) := by
    refine Integrable.of_bound (hGm.mul hnm).aestronglyMeasurable C (ae_of_all _ fun p => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (l13_nsw_nonneg _ _ _)]
    calc |G p| * l13_nsw t (t + d) p.2 ≤ C * 1 :=
          mul_le_mul (hGb p) (l13_nsw_le_one _ _ _) (l13_nsw_nonneg _ _ _)
            (le_trans (abs_nonneg _) (hGb p))
      _ = C := mul_one C
  rw [M.lk_pmarkov_integral ν ht hint]
  refine integral_congr_ae ?_
  filter_upwards [M.lk_ae_nice ν] with p hp
  have hinner : ∀ᵐ ω' ∂(M.P (state p.1.2 t p.2)),
      G (p.1, glue t p.2 ω') * l13_nsw t (t + d) (glue t p.2 ω') =
        G p * {ω' : Path | d < ω' 0}.indicator 1 ω' := by
    filter_upwards [M.ae_nice (state p.1.2 t p.2)] with ω' hω'
    rw [hGad p.1 _ _ (nice_glue hp ht hω') hp (sameHist_glue hp ht hω'), l13_nsw_glue ht hd hp hω']
    simp only [Prod.mk.eta, Set.indicator, mem_ofPred_eq, Pi.one_apply]
  rw [integral_congr_ae hinner, integral_const_mul,
    integral_indicator_one (measurableSet_lt measurable_const (measurable_pi_apply 0)),
    measureReal_def]
  have e : {ω' : Path | d < ω' 0} = {ω' : Path | d < ω' 0} := rfl
  rw [M.P_no_jump _ hd, ENNReal.toReal_ofReal (exp_pos _).le]

/-- **No switch on `(t, t + d]`, integrated over dates.** -/
theorem l13_integral_nsw_dates {ν : Measure IState} [IsProbabilityMeasure ν] {d : ℝ} (hd : 0 ≤ d)
    {G : ℝ × (IState × Path) → ℝ} (hGm : Measurable G) {C : ℝ} (hGb : ∀ q, |G q| ≤ C)
    (hG0 : ∀ q, q.1 ∉ Icc 0 M.T → G q = 0)
    (hGad : ∀ τ, 0 ≤ τ → ∀ x ω ω', Nice ω → Nice ω' → SameHist τ ω ω' →
      G (τ, (x, ω)) = G (τ, (x, ω'))) :
    ∫ q, G q * l13_nsw q.1 (q.1 + d) q.2.2 ∂(M.pmeasI ν) =
      ∫ q, G q * exp (-(M.lam (state q.2.1.2 q.1 q.2.2) * d)) ∂(M.pmeasI ν) := by
  have hC : 0 ≤ C := le_trans (abs_nonneg _) (hGb (0, Classical.arbitrary _))
  have hbound : ∀ f : ℝ × (IState × Path) → ℝ, (∀ q, 0 ≤ f q ∧ f q ≤ 1) →
      ∀ q, ‖G q * f q‖ ≤ C * exp (M.ρ * M.T) * exp (-(M.ρ * q.1)) := by
    intro f hf q
    by_cases hq : q.1 ∈ Icc 0 M.T
    · have hexp : 1 ≤ exp (M.ρ * M.T) * exp (-(M.ρ * q.1)) := by
        rw [← exp_add]; exact one_le_exp (by nlinarith [M.hρ, hq.2])
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf q).1]
      calc |G q| * f q ≤ C * 1 := mul_le_mul (hGb q) (hf q).2 (hf q).1 hC
        _ ≤ C * (exp (M.ρ * M.T) * exp (-(M.ρ * q.1))) := mul_le_mul_of_nonneg_left hexp hC
        _ = _ := by ring
    · rw [hG0 q hq, zero_mul, norm_zero]; positivity
  have hnm : Measurable fun q : ℝ × (IState × Path) => l13_nsw q.1 (q.1 + d) q.2.2 := by
    have := l13_measurable_nsw.comp ((measurable_fst : Measurable fun q : ℝ × (IState × Path) => q.1).prodMk
      ((measurable_fst.add_const d).prodMk measurable_snd.snd))
    simpa only [Function.comp_def] using this
  have hem : Measurable fun q : ℝ × (IState × Path) =>
      exp (-(M.lam (state q.2.1.2 q.1 q.2.2) * d)) := by
    have hs : Measurable fun q : ℝ × (IState × Path) => state q.2.1.2 q.1 q.2.2 :=
      measurable_bool_dep (f := fun b (q : ℝ × (IState × Path)) => state b q.1 q.2.2)
        measurable_snd.fst.snd (fun b => measurable_state_comp b measurable_fst measurable_snd.snd)
    exact (((measurable_from_top (f := M.lam)).comp hs).mul_const d).neg.exp
  have hi1 : Integrable (fun q : ℝ × (IState × Path) => G q * l13_nsw q.1 (q.1 + d) q.2.2)
      (M.pmeasI ν) :=
    Integrable.mono' ((M.integrable_exp_pmeasI (ν := ν)).const_mul (C * exp (M.ρ * M.T)))
      (hGm.mul hnm).aestronglyMeasurable
      (ae_of_all _ (hbound _ fun q => ⟨l13_nsw_nonneg _ _ _, l13_nsw_le_one _ _ _⟩))
  have hi2 : Integrable (fun q : ℝ × (IState × Path) =>
      G q * exp (-(M.lam (state q.2.1.2 q.1 q.2.2) * d))) (M.pmeasI ν) :=
    Integrable.mono' ((M.integrable_exp_pmeasI (ν := ν)).const_mul (C * exp (M.ρ * M.T)))
      (hGm.mul hem).aestronglyMeasurable
      (ae_of_all _ (hbound _ fun q => ⟨(exp_pos _).le, exp_le_one_iff.mpr (by
        have := (M.hlam (state q.2.1.2 q.1 q.2.2)).le
        nlinarith)⟩))
  rw [pmeasI, integral_prod _ hi1, integral_prod _ hi2]
  refine integral_congr_ae (ae_of_all _ fun τ => ?_)
  by_cases hτ : τ ∈ Icc 0 M.T
  · exact M.l13_integral_nsw hτ.1 hd (hGm.comp (measurable_const.prodMk measurable_id))
      (fun p => hGb (τ, p)) (fun x ω ω' hn hn' hs => hGad τ hτ.1 x ω ω' hn hn' hs)
  · simp only [hG0 (τ, _) hτ, zero_mul, integral_zero]

end Model

/-! ## No switch at a given date -/

lemma l13_expMeasure_singleton {r : ℝ} (a : ℝ) : expMeasure r {a} = 0 := by
  rw [expMeasure_eq_withDensity, withDensity_apply _ (measurableSet_singleton a),
    Measure.restrict_singleton, measure_singleton, zero_smul, lintegral_zero_measure]

namespace Primitives

variable (M : Primitives)

/-- A switch happens at a given date with probability zero. -/
lemma l13_P_jt_eq (j : Bool) (k : ℕ) (t0 : ℝ) : M.P j {ω | jt (k + 1) ω = t0} = 0 := by
  have hset : MeasurableSet {ω : Path | jt (k + 1) ω = t0} :=
    measurableSet_eq_fun (measurable_jt (k + 1)) measurable_const
  rw [M.P_eq_map_pcons j, Measure.map_apply measurable_pcons hset]
  have e : (fun p : ℝ × Path => pcons p.1 p.2) ⁻¹' {ω | jt (k + 1) ω = t0} =
      {p : ℝ × Path | p.1 = t0 - jt k p.2} := by
    ext p
    simp only [mem_preimage, mem_ofPred_eq, jt_pcons]
    constructor <;> intro h <;> linarith
  have hm2 : MeasurableSet {p : ℝ × Path | p.1 = t0 - jt k p.2} := by
    have hf : Measurable fun p : ℝ × Path => t0 - jt k p.2 :=
      measurable_const.sub ((measurable_jt k).comp measurable_snd)
    exact measurableSet_eq_fun measurable_fst hf
  have := isProbabilityMeasure_expMeasure (M.hlam j)
  rw [e, Measure.prod_apply_symm hm2]
  have : ∀ ω : Path, expMeasure (M.lam j) ((fun x => (x, ω)) ⁻¹'
      {p : ℝ × Path | p.1 = t0 - jt k p.2}) = 0 := by
    intro ω
    have e2 : (fun x => (x, ω)) ⁻¹' {p : ℝ × Path | p.1 = t0 - jt k p.2} = {t0 - jt k ω} := by
      ext x; simp
    rw [e2, l13_expMeasure_singleton]
  rw [lintegral_congr this, lintegral_zero]

end Primitives

namespace Model

variable {M : Model}

/-- Almost surely, income does not switch at a given date. -/
lemma l13_ae_no_switch_at {ν : Measure IState} [IsProbabilityMeasure ν] (t0 : ℝ) :
    ∀ᵐ p ∂(M.popP ν), ∀ k : ℕ, jt (k + 1) p.2 ≠ t0 := by
  rw [ae_all_iff]
  intro k
  exact M.lk_ae_family ν (I := fun x => (x.2, k)) (measurable_snd.prodMk measurable_const)
    (fun _ => rfl) (Good := fun _ k ω => jt (k + 1) ω ≠ t0)
    (fun i k => by
      rw [ae_iff]
      simpa only [ne_eq, not_not] using M.l13_P_jt_eq i k t0)

end Model

/-- Along a path that does not switch at `t₀ > 0`, there is no switch near `t₀`. -/
lemma l13_no_switch_near {ω : Path} (hω : Nice ω) {t0 : ℝ} (ht0 : 0 < t0)
    (hno : ∀ k : ℕ, jt (k + 1) ω ≠ t0) :
    ∃ δ > 0, ∀ s, |s - t0| < δ → njumps s ω = njumps t0 ω := by
  obtain ⟨h1, h2⟩ := hω.njumps_spec ht0.le
  obtain ⟨n, hn⟩ : ∃ n, n = njumps t0 ω := ⟨_, rfl⟩
  rw [← hn] at h1 h2
  have h1' : jt n ω < t0 := by
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · rw [h0, jt_zero]; exact ht0
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      exact lt_of_le_of_ne h1 (hno m)
  refine ⟨min (t0 - jt n ω) (jt (n + 1) ω - t0), lt_min (by linarith) (by linarith),
    fun s hs => ?_⟩
  rw [abs_lt] at hs
  have hs1 := min_le_left (t0 - jt n ω) (jt (n + 1) ω - t0)
  have hs2 := min_le_right (t0 - jt n ω) (jt (n + 1) ω - t0)
  rw [← hn]
  exact njumps_eq_of hω.nonneg (by linarith) (by linarith)

/-- Before the first switch there is no switch. -/
lemma l13_no_switch_start {ω : Path} (hω : Nice ω) :
    ∃ δ > 0, ∀ s, s < δ → njumps s ω = 0 :=
  ⟨ω 0, hω.1 0, fun _ hs => njumps_eq_zero_of_lt hs⟩

end MFG.Household
