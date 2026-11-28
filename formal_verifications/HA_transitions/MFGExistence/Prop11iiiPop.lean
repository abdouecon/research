import MFGExistence.Prop11iiiPath
import MFGExistence.Theorem4Model

/-!
# Proposition 11 (iii), third part: the compensator for the population, and wealth bounds

* `comp_pop`: the compensator of the income switches (`comp_tsum`) integrated over the initial
  states, for processes that are predictable given the initial state.
* `comp_pop_real`: the same identity for bounded real processes,
  `E Σ_{k < N(t)} g_k(τ_{k+1}) = E ∫₀ᵗ λ_{j(s)} g_{N(s)}(s) ds`, with the sum integrable.
* `pw_sameBefore`: wealth at a date depends only on the history strictly before it, so processes
  built from wealth are predictable.
* `abs_pw_le`: a bound on wealth on `[0, T]` for a plan bounded on `[0, T]`.
-/

namespace MFG.Household

open MeasureTheory ProbabilityTheory Set Real Filter Topology
open scoped ENNReal Interval

/-- A real process that is predictable on the canonical space: its value at a date `s > 0`
depends only on the history strictly before `s`. -/
def PredProcR (g : ℝ → Path → ℝ) : Prop :=
  ∀ s, 0 < s → ∀ ω ω', Nice ω → Nice ω' → SameBefore s ω ω' → g s ω = g s ω'

lemma PredProcR.ofReal_add {g : ℝ → Path → ℝ} (hg : PredProcR g) (C : ℝ) :
    PredProc fun s ω => ENNReal.ofReal (g s ω + C) := fun s hs ω ω' h1 h2 h =>
  congrArg (fun z => ENNReal.ofReal (z + C)) (hg s hs ω ω' h1 h2 h)

lemma predProc_const (K : ℝ≥0∞) : PredProc fun _ _ => K := fun _ _ _ _ _ _ _ => rfl

/-- `∫⁻ s, 1{0 ≤ s ≤ t} f(s) = ofReal (∫₀ᵗ f)` for a bounded nonnegative measurable `f`. -/
lemma lintegral_ite_Icc {t : ℝ} (ht : 0 ≤ t) {f : ℝ → ℝ} (hf : Measurable f) {B : ℝ}
    (hfb : ∀ s, 0 ≤ f s ∧ f s ≤ B) :
    ∫⁻ s, (if 0 ≤ s ∧ s ≤ t then ENNReal.ofReal (f s) else 0) =
      ENNReal.ofReal (∫ s in (0:ℝ)..t, f s) := by
  have e : (fun s => if 0 ≤ s ∧ s ≤ t then ENNReal.ofReal (f s) else 0) =
      (Icc 0 t).indicator fun s => ENNReal.ofReal (f s) := by
    funext s
    by_cases h : 0 ≤ s ∧ s ≤ t
    · rw [ite_eq_left h, indicator_of_mem (show s ∈ Icc 0 t from h)]
    · rw [ite_eq_right h, indicator_of_notMem (show s ∉ Icc 0 t from h)]
  rw [e, lintegral_indicator measurableSet_Icc, setLIntegral_congr Ioc_ae_eq_Icc.symm,
    intervalIntegral.integral_of_le ht]
  have hI : Integrable f (volume.restrict (Ioc 0 t)) :=
    Integrable.of_bound hf.aestronglyMeasurable B (ae_of_all _ fun s => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hfb s).1]; exact (hfb s).2)
  rw [ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ fun s => (hfb s).1)]

/-- A nonnegative measurable function whose `ofReal` has the same lower integral as an integrable
nonnegative function is integrable, with the same integral. -/
lemma integral_eq_of_lintegral_eq {α : Type*} [MeasurableSpace α] {μ : Measure α} {f h : α → ℝ}
    (hfm : Measurable f) (hf0 : ∀ a, 0 ≤ f a) (hh : Integrable h μ) (hh0 : ∀ a, 0 ≤ h a)
    (heq : ∫⁻ a, ENNReal.ofReal (f a) ∂μ = ∫⁻ a, ENNReal.ofReal (h a) ∂μ) :
    Integrable f μ ∧ ∫ a, f a ∂μ = ∫ a, h a ∂μ := by
  have hfin : ∫⁻ a, ENNReal.ofReal (h a) ∂μ < ⊤ :=
    (hasFiniteIntegral_iff_ofReal (ae_of_all _ hh0)).mp hh.2
  have hfI : Integrable f μ :=
    ⟨hfm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (ae_of_all _ hf0)).mpr (heq ▸ hfin)⟩
  refine ⟨hfI, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hf0) hfm.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hh0) hh.1, heq]

namespace Model

variable (M : Model)

lemma lam_bounds (b : Bool) : 0 ≤ M.lam b ∧ M.lam b ≤ max (M.lam true) (M.lam false) := by
  refine ⟨(M.hlam b).le, ?_⟩
  cases b
  · exact le_max_right _ _
  · exact le_max_left _ _

lemma measurable_state_joint :
    Measurable fun q : ℝ × (IState × Path) => state q.2.1.2 q.1 q.2.2 :=
  measurable_bool_dep (f := fun b (q : ℝ × (IState × Path)) => state b q.1 q.2.2)
    measurable_snd.fst.snd (fun b => measurable_state_comp b measurable_fst measurable_snd.snd)

lemma measurable_njumps_joint :
    Measurable fun q : ℝ × (IState × Path) => njumps q.1 q.2.2 :=
  measurable_njumps.comp (measurable_fst.prodMk measurable_snd.snd)

/-- **The compensator of the income switches, for the population.** -/
theorem comp_pop (ν : Measure IState) [IsProbabilityMeasure ν] (t : ℝ)
    {G : ℕ → ℝ → IState × Path → ℝ≥0∞} (hGm : ∀ k, Measurable (Function.uncurry (G k)))
    (hG : ∀ k x, PredProc fun s ω => G k s (x, ω)) :
    ∑' k, ∫⁻ p, jumpVal k t (fun s ω => G k s (p.1, ω)) p.2 ∂(M.popP ν) =
      ∫⁻ p, ∫⁻ s, (if 0 ≤ s ∧ s ≤ t then
        ENNReal.ofReal (M.lam (state p.1.2 s p.2)) * G (njumps s p.2) s p else 0) ∂volume
          ∂(M.popP ν) := by
  have hJm : ∀ k, Measurable fun p : IState × Path =>
      jumpVal k t (fun s ω => G k s (p.1, ω)) p.2 := by
    intro k
    unfold jumpVal
    refine Measurable.ite (measurableSet_le ((measurable_jt (k + 1)).comp measurable_snd)
      measurable_const) ?_ measurable_const
    exact (hGm k).comp (((measurable_jt (k + 1)).comp measurable_snd).prodMk measurable_id)
  have hst' : Measurable fun q : (IState × Path) × ℝ => state q.1.1.2 q.2 q.1.2 :=
    measurable_bool_dep (f := fun b (q : (IState × Path) × ℝ) => state b q.2 q.1.2)
      measurable_fst.fst.snd (fun b => measurable_state_comp b measurable_snd measurable_fst.snd)
  have hGN' : Measurable fun q : (IState × Path) × ℝ => G (njumps q.2 q.1.2) q.2 q.1 := by
    have h : Measurable fun q : ℕ × (ℝ × (IState × Path)) => G q.1 q.2.1 q.2.2 :=
      measurable_from_prod_countable_right fun k => hGm k
    exact h.comp ((measurable_njumps.comp (measurable_snd.prodMk measurable_fst.snd)).prodMk
      (measurable_snd.prodMk measurable_fst))
  have hRm : Measurable fun q : (IState × Path) × ℝ => (if 0 ≤ q.2 ∧ q.2 ≤ t then
      ENNReal.ofReal (M.lam (state q.1.1.2 q.2 q.1.2)) * G (njumps q.2 q.1.2) q.2 q.1 else 0) := by
    refine Measurable.ite ((measurableSet_le measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd measurable_const)) ?_ measurable_const
    exact (ENNReal.measurable_ofReal.comp ((measurable_from_top (f := M.lam)).comp hst')).mul hGN'
  unfold popP
  simp only [Measure.lintegral_compProd (hJm _)]
  rw [Measure.lintegral_compProd hRm.lintegral_prod_right',
    ← lintegral_tsum fun k => ((hJm k).lintegral_kernel_prod_right').aemeasurable]
  refine lintegral_congr fun x => ?_
  simp only [initKer_apply]
  exact M.comp_tsum x.2 t (G := fun k s ω => G k s (x, ω))
    (fun k => (hGm k).comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd)))
    (fun k => hG k x)

/-- **The compensator for bounded real processes.** For predictable processes `g_k` bounded by `C`
(the value at the `(k+1)`-th switch), the sum over the switches by `t` is integrable and
`E Σ_{k < N(t)} g_k(τ_{k+1}) = E ∫₀ᵗ λ_{j(s)} g_{N(s)}(s) ds`. -/
theorem comp_pop_real (ν : Measure IState) [IsProbabilityMeasure ν] {t : ℝ} (ht : 0 ≤ t)
    {g : ℕ → ℝ → IState × Path → ℝ} (hgm : ∀ k, Measurable (Function.uncurry (g k)))
    {C : ℝ} (hgb : ∀ k s p, |g k s p| ≤ C) (hgp : ∀ k x, PredProcR fun s ω => g k s (x, ω)) :
    Integrable (fun p => ∑ k ∈ Finset.range (njumps t p.2), g k (jt (k + 1) p.2) p)
        (M.popP ν) ∧
      ∫ p, ∑ k ∈ Finset.range (njumps t p.2), g k (jt (k + 1) p.2) p ∂(M.popP ν) =
        ∫ p, (∫ s in (0:ℝ)..t, M.lam (state p.1.2 s p.2) * g (njumps s p.2) s p) ∂(M.popP ν) := by
  have hC : 0 ≤ C := le_trans (abs_nonneg _) (hgb 0 0 ((0, false), fun _ => 1))
  have hg0 : ∀ k s p, 0 ≤ g k s p + C := fun k s p => by
    have := neg_abs_le (g k s p); linarith [hgb k s p]
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = max (M.lam true) (M.lam false) := ⟨_, rfl⟩
  -- measurability
  have hSm : Measurable fun p : IState × Path =>
      ∑ k ∈ Finset.range (njumps t p.2), g k (jt (k + 1) p.2) p := by
    have h : Measurable fun q : ℕ × (IState × Path) =>
        ∑ k ∈ Finset.range q.1, g k (jt (k + 1) q.2.2) q.2 :=
      measurable_from_prod_countable_right fun n => by
        change Measurable fun y : IState × Path => ∑ k ∈ Finset.range n, g k (jt (k + 1) y.2) y
        exact Finset.measurable_sum _ fun k _ =>
          (hgm k).comp (((measurable_jt (k + 1)).comp measurable_snd).prodMk measurable_id)
    exact h.comp (((measurable_njumps_path t).comp measurable_snd).prodMk measurable_id)
  have hNm : Measurable fun p : IState × Path => C * (njumps t p.2 : ℝ) :=
    measurable_const.mul ((measurable_from_top (f := fun n : ℕ => (n : ℝ))).comp
      ((measurable_njumps_path t).comp measurable_snd))
  have hgN : Measurable fun q : ℝ × (IState × Path) => g (njumps q.1 q.2.2) q.1 q.2 := by
    have h : Measurable fun q : ℕ × (ℝ × (IState × Path)) => g q.1 q.2.1 q.2.2 :=
      measurable_from_prod_countable_right fun k => hgm k
    exact h.comp (measurable_njumps_joint.prodMk measurable_id)
  have hlamm : Measurable fun q : ℝ × (IState × Path) => M.lam (state q.2.1.2 q.1 q.2.2) :=
    (measurable_from_top (f := M.lam)).comp measurable_state_joint
  -- the two integrands on the right
  obtain ⟨I1, hI1⟩ : ∃ I : IState × Path → ℝ, I = fun p =>
      ∫ s in (0:ℝ)..t, M.lam (state p.1.2 s p.2) * (g (njumps s p.2) s p + C) := ⟨_, rfl⟩
  obtain ⟨I2, hI2⟩ : ∃ I : IState × Path → ℝ, I = fun p =>
      ∫ s in (0:ℝ)..t, M.lam (state p.1.2 s p.2) * C := ⟨_, rfl⟩
  have hI1m : Measurable I1 := by
    have h := measurable_intervalIntegral_param' (f := fun s (p : IState × Path) =>
      M.lam (state p.1.2 s p.2) * (g (njumps s p.2) s p + C)) (hlamm.mul (hgN.add measurable_const))
    have h2 := h.comp ((measurable_const (a := t)).prodMk measurable_id')
    rw [hI1]
    simpa only [Function.comp_def] using h2
  have hI2m : Measurable I2 := by
    have h := measurable_intervalIntegral_param' (f := fun s (p : IState × Path) =>
      M.lam (state p.1.2 s p.2) * C) (hlamm.mul measurable_const)
    have h2 := h.comp ((measurable_const (a := t)).prodMk measurable_id')
    rw [hI2]
    simpa only [Function.comp_def] using h2
  have hbd1 : ∀ s p, 0 ≤ M.lam (state p.1.2 s p.2) * (g (njumps s p.2) s p + C) ∧
      M.lam (state p.1.2 s p.2) * (g (njumps s p.2) s p + C) ≤ L * (2 * C) := fun s p => by
    obtain ⟨h1, h2⟩ := M.lam_bounds (state p.1.2 s p.2)
    rw [← hL] at h2
    refine ⟨mul_nonneg h1 (hg0 _ _ _), mul_le_mul h2 ?_ (hg0 _ _ _) (h1.trans h2)⟩
    have := le_abs_self (g (njumps s p.2) s p); linarith [hgb (njumps s p.2) s p]
  have hbd2 : ∀ s (p : IState × Path), 0 ≤ M.lam (state p.1.2 s p.2) * C ∧
      M.lam (state p.1.2 s p.2) * C ≤ L * C := fun s p => by
    obtain ⟨h1, h2⟩ := M.lam_bounds (state p.1.2 s p.2)
    rw [← hL] at h2
    exact ⟨mul_nonneg h1 hC, mul_le_mul_of_nonneg_right h2 hC⟩
  -- interval integrability of the integrands on the right
  have hf1m : ∀ p : IState × Path,
      Measurable fun s => M.lam (state p.1.2 s p.2) * (g (njumps s p.2) s p + C) := fun p => by
    have h := (hlamm.mul (hgN.add (measurable_const (a := C)))).comp
      (measurable_id'.prodMk (measurable_const (a := p)))
    simpa only [Function.comp_def, Pi.mul_apply, Pi.add_apply] using h
  have hf2m : ∀ p : IState × Path, Measurable fun s => M.lam (state p.1.2 s p.2) * C :=
    fun p => by
      have h := (hlamm.mul (measurable_const (a := C))).comp
        (measurable_id'.prodMk (measurable_const (a := p)))
      simpa only [Function.comp_def, Pi.mul_apply] using h
  have hf1I : ∀ p, IntervalIntegrable
      (fun s => M.lam (state p.1.2 s p.2) * (g (njumps s p.2) s p + C)) volume 0 t := fun p =>
    intervalIntegrable_of_bdd (hf1m p) (B := L * (2 * C))
      (fun s => by rw [abs_of_nonneg (hbd1 s p).1]; exact (hbd1 s p).2) 0 t
  have hf2I : ∀ p : IState × Path, IntervalIntegrable
      (fun s => M.lam (state p.1.2 s p.2) * C) volume 0 t := fun p =>
    intervalIntegrable_of_bdd (hf2m p) (B := L * C)
      (fun s => by rw [abs_of_nonneg (hbd2 s p).1]; exact (hbd2 s p).2) 0 t
  have hI1b : ∀ p, 0 ≤ I1 p ∧ I1 p ≤ L * (2 * C) * t := fun p => by
    rw [hI1]
    refine ⟨intervalIntegral.integral_nonneg ht fun s _ => (hbd1 s p).1, ?_⟩
    have := intervalIntegral.integral_mono_on ht (hf1I p) intervalIntegrable_const
      fun s _ => (hbd1 s p).2
    rwa [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm] at this
  have hI2b : ∀ p, 0 ≤ I2 p ∧ I2 p ≤ L * C * t := fun p => by
    rw [hI2]
    refine ⟨intervalIntegral.integral_nonneg ht fun s _ => (hbd2 s p).1, ?_⟩
    have := intervalIntegral.integral_mono_on ht (hf2I p) intervalIntegrable_const
      fun s _ => (hbd2 s p).2
    rwa [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm] at this
  have hI1i : Integrable I1 (M.popP ν) :=
    Integrable.of_bound hI1m.aestronglyMeasurable _ (ae_of_all _ fun p => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hI1b p).1]; exact (hI1b p).2)
  have hI2i : Integrable I2 (M.popP ν) :=
    Integrable.of_bound hI2m.aestronglyMeasurable _ (ae_of_all _ fun p => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hI2b p).1]; exact (hI2b p).2)
  -- the compensator for `g + C` and for the constant `C`
  have hGm1 : ∀ k, Measurable (Function.uncurry fun s (p : IState × Path) =>
      ENNReal.ofReal (g k s p + C)) := fun k => by
    have h := ENNReal.measurable_ofReal.comp ((hgm k).add (measurable_const (a := C)))
    simpa only [Function.comp_def, Pi.add_apply, Function.uncurry_def] using h
  have h1 := M.comp_pop ν t (G := fun k s p => ENNReal.ofReal (g k s p + C)) hGm1
    (fun k x => (hgp k x).ofReal_add C)
  have h2 := M.comp_pop ν t (G := fun _ _ _ => ENNReal.ofReal C)
    (fun _ => measurable_const) (fun _ _ => predProc_const _)
  have hJm : ∀ (G : ℕ → ℝ → IState × Path → ℝ≥0∞),
      (∀ k, Measurable (Function.uncurry (G k))) → ∀ k, Measurable fun p : IState × Path =>
        jumpVal k t (fun s ω => G k s (p.1, ω)) p.2 := by
    intro G hGm k
    unfold jumpVal
    refine Measurable.ite (measurableSet_le ((measurable_jt (k + 1)).comp measurable_snd)
      measurable_const) ?_ measurable_const
    exact (hGm k).comp (((measurable_jt (k + 1)).comp measurable_snd).prodMk measurable_id)
  -- the left sides
  have hsum : ∀ p : IState × Path,
      (∑ k ∈ Finset.range (njumps t p.2), g k (jt (k + 1) p.2) p) + C * (njumps t p.2 : ℝ) =
        ∑ k ∈ Finset.range (njumps t p.2), (g k (jt (k + 1) p.2) p + C) := fun p => by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  have hL1 : ∑' k, ∫⁻ p, jumpVal k t (fun s ω => ENNReal.ofReal (g k s (p.1, ω) + C)) p.2
        ∂(M.popP ν) =
      ∫⁻ p, ENNReal.ofReal ((∑ k ∈ Finset.range (njumps t p.2), g k (jt (k + 1) p.2) p) +
        C * (njumps t p.2 : ℝ)) ∂(M.popP ν) := by
    rw [← lintegral_tsum fun k =>
      (hJm (fun k s p => ENNReal.ofReal (g k s p + C)) hGm1 k).aemeasurable]
    refine lintegral_congr_ae ?_
    filter_upwards [M.lk_ae_nice ν] with p hp
    have e := tsum_jumpVal hp ht (fun k s ω => ENNReal.ofReal (g k s (p.1, ω) + C))
    beta_reduce at e
    rw [e, hsum, ENNReal.ofReal_sum_of_nonneg (fun k _ => hg0 _ _ _)]
  have hL2 : ∑' k, ∫⁻ p, jumpVal k t (fun (_ : ℝ) (_ : Path) => ENNReal.ofReal C) p.2
        ∂(M.popP ν) =
      ∫⁻ p, ENNReal.ofReal (C * (njumps t p.2 : ℝ)) ∂(M.popP ν) := by
    rw [← lintegral_tsum fun k =>
      (hJm (fun _ _ _ => ENNReal.ofReal C) (fun _ => measurable_const) k).aemeasurable]
    refine lintegral_congr_ae ?_
    filter_upwards [M.lk_ae_nice ν] with p hp
    have e := tsum_jumpVal hp ht (fun (_ : ℕ) (_ : ℝ) (_ : Path) => ENNReal.ofReal C)
    beta_reduce at e
    rw [e, ← ENNReal.ofReal_sum_of_nonneg (fun _ _ => hC), Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, mul_comm]
  -- the right sides
  have hR1 : ∫⁻ p, ∫⁻ s, (if 0 ≤ s ∧ s ≤ t then ENNReal.ofReal (M.lam (state p.1.2 s p.2)) *
        ENNReal.ofReal (g (njumps s p.2) s p + C) else 0) ∂volume ∂(M.popP ν) =
      ∫⁻ p, ENNReal.ofReal (I1 p) ∂(M.popP ν) := by
    refine lintegral_congr fun p => ?_
    have e : ∀ s, (if 0 ≤ s ∧ s ≤ t then ENNReal.ofReal (M.lam (state p.1.2 s p.2)) *
        ENNReal.ofReal (g (njumps s p.2) s p + C) else 0) =
        (if 0 ≤ s ∧ s ≤ t then ENNReal.ofReal (M.lam (state p.1.2 s p.2) *
          (g (njumps s p.2) s p + C)) else 0) := fun s => by
      rw [ENNReal.ofReal_mul (M.lam_bounds _).1]
    simp only [e, hI1]
    exact lintegral_ite_Icc ht (hf1m p) (fun s => hbd1 s p)
  have hR2 : ∫⁻ p, ∫⁻ s, (if 0 ≤ s ∧ s ≤ t then ENNReal.ofReal (M.lam (state p.1.2 s p.2)) *
        ENNReal.ofReal C else 0) ∂volume ∂(M.popP ν) =
      ∫⁻ p, ENNReal.ofReal (I2 p) ∂(M.popP ν) := by
    refine lintegral_congr fun p => ?_
    have e : ∀ s, (if 0 ≤ s ∧ s ≤ t then ENNReal.ofReal (M.lam (state p.1.2 s p.2)) *
        ENNReal.ofReal C else 0) =
        (if 0 ≤ s ∧ s ≤ t then ENNReal.ofReal (M.lam (state p.1.2 s p.2) * C) else 0) :=
      fun s => by rw [ENNReal.ofReal_mul (M.lam_bounds _).1]
    simp only [e, hI2]
    exact lintegral_ite_Icc ht (hf2m p) (fun s => hbd2 s p)
  rw [hL1, hR1] at h1
  rw [hL2, hR2] at h2
  have hSNm : Measurable fun p : IState × Path =>
      (∑ k ∈ Finset.range (njumps t p.2), g k (jt (k + 1) p.2) p) + C * (njumps t p.2 : ℝ) :=
    hSm.add hNm
  obtain ⟨hSCi, hSCe⟩ := integral_eq_of_lintegral_eq (f := fun p : IState × Path =>
      (∑ k ∈ Finset.range (njumps t p.2), g k (jt (k + 1) p.2) p) + C * (njumps t p.2 : ℝ)) hSNm
    (fun p => by rw [hsum p]; exact Finset.sum_nonneg fun k _ => hg0 _ _ _)
    hI1i (fun p => (hI1b p).1) h1
  obtain ⟨hNi, hNe⟩ := integral_eq_of_lintegral_eq
    (f := fun p : IState × Path => C * (njumps t p.2 : ℝ)) hNm
    (fun p => mul_nonneg hC (Nat.cast_nonneg _)) hI2i (fun p => (hI2b p).1) h2
  have hSi : Integrable (fun p : IState × Path =>
      ∑ k ∈ Finset.range (njumps t p.2), g k (jt (k + 1) p.2) p) (M.popP ν) := by
    have := hSCi.sub hNi
    refine this.congr (ae_of_all _ fun p => ?_)
    simp only [Pi.sub_apply]
    ring
  refine ⟨hSi, ?_⟩
  have e1 : ∫ p, ∑ k ∈ Finset.range (njumps t p.2), g k (jt (k + 1) p.2) p ∂(M.popP ν) =
      (∫ p, ((∑ k ∈ Finset.range (njumps t p.2), g k (jt (k + 1) p.2) p) +
        C * (njumps t p.2 : ℝ)) ∂(M.popP ν)) -
        ∫ p, C * (njumps t p.2 : ℝ) ∂(M.popP ν) := by
    rw [← integral_sub hSCi hNi]
    congr 1
    funext p
    ring
  rw [e1, hSCe, hNe, ← integral_sub hI1i hI2i]
  congr 1
  funext p
  rw [hI1, hI2]
  simp only
  rw [← intervalIntegral.integral_sub (hf1I p) (hf2I p)]
  congr 1
  funext s
  ring

end Model

end MFG.Household
