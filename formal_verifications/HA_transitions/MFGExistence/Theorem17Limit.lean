import MFGExistence.Sec53Statements
import MFGExistence.Prop11iCont
import MFGExistence.Prop11iLimit
import MFGExistence.Prop11iFeedMeas

/-!
# Households at the limit: `c_j(0⁺, t) ≥ y_j` at the dates they spend there

Step 1 of the proof of Theorem 17 compares the wealth paths of a household under two rate paths.
Where the household of the second economy sits at the limit it consumes its income `y_j`
(`consumption_at_limit`), and the comparison needs `y_j ≤ c_j(b, t)` for every `b > 0`: a
household at the limit does not stay there while the consumption function prescribes saving just
above it. The paper (v13) asserts this ("households leave it at once and spend a null set of
dates there"); this file proves it from optimality.

The argument: if the claim failed on a set of dates and paths of positive measure, pick a date `s`
at which, for a positive mass of paths at the limit, the time the path spends above the limit in
`[s, s + h]` is a vanishing fraction of `h` along a sequence `h → 0` (Lebesgue's density theorem
and Fubini). Consuming `(1 - ε) c` instead of `c` on `[s, s + h)` on these paths costs at most
`ε (1 - ε)^{-γ} ∫ c^{1-γ} ≈ ε y_j^{1-γ} h` and, by the dynamic programming inequality (18), gains
at least `μ(b, s + h) · ε ∫ c ≈ c_j(b, s)^{-γ} ε y_j h`; optimality forces
`y_j^{-γ} ≥ c_j(b, s)^{-γ}`, that is `c_j(b, s) ≥ y_j`.

* `util_sub_scale_le`: `u(c) - u((1 - ε) c) ≤ ε (1 - ε)^{-γ} c^{1-γ}`.
* `devPlan`, `isPlan_devPlan`, `wealth_devPlan`: the deviation and its wealth.
* `dppRhs_dev_le`: the deviation does not raise the right side of (18).
* `limit_foc`: the claim, for an optimal plan from any state and date.
-/

namespace MFG.Household

open MeasureTheory ProbabilityTheory Set Real Filter Topology
open scoped ENNReal
open Classical

/-! ## Utility -/

/-- Scaling consumption down by `1 - ε` costs at most `ε (1 - ε)^{-γ} c^{1-γ}`. -/
lemma util_sub_scale_le {γ c ε : ℝ} (hγ : 0 < γ) (hc : 0 < c) (hε1 : ε < 1) :
    util γ c - util γ ((1 - ε) * c) ≤ ε * (1 - ε) ^ (-γ) * c ^ (1 - γ) := by
  have hd : 0 < (1 - ε) * c := mul_pos (by linarith) hc
  have h := util_le_tangent hγ hd hc.le (fun _ => hc)
  have e1 : ((1 - ε) * c) ^ (-γ) = (1 - ε) ^ (-γ) * c ^ (-γ) := mul_rpow (by linarith) hc.le
  have e2 : c ^ (-γ) * c = c ^ (1 - γ) := by
    rw [← rpow_add_one hc.ne']; ring_nf
  calc util γ c - util γ ((1 - ε) * c) ≤ ((1 - ε) * c) ^ (-γ) * (c - (1 - ε) * c) := by linarith
    _ = ε * (1 - ε) ^ (-γ) * c ^ (1 - γ) := by rw [e1, ← e2]; ring

/-- `u((1 - ε) c)` is bounded by `2 |u(c)| + |log (1 - ε)|` when `γ ≤ 1` (for `c ≥ 0`, and
`c > 0` when `γ = 1`). -/
lemma abs_util_scale_le {γ c ε : ℝ} (hγ1 : γ ≤ 1) (hc : 0 ≤ c) (hc1 : γ = 1 → 0 < c)
    (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    |util γ ((1 - ε) * c)| ≤ 2 * |util γ c| + |Real.log (1 - ε)| := by
  have h1ε : 0 < 1 - ε := by linarith
  by_cases h1 : γ = 1
  · subst h1
    rw [util_one, util_one, Real.log_mul h1ε.ne' (hc1 rfl).ne']
    have := abs_add_le (Real.log (1 - ε)) (Real.log c)
    have := abs_nonneg (Real.log c)
    linarith
  · rw [util_ne_one h1, util_ne_one h1, mul_rpow h1ε.le hc]
    have hp : 0 < 1 - γ := by
      rcases lt_or_gt_of_ne h1 with h | h
      · linarith
      · linarith
    have hq : (1 - ε) ^ (1 - γ) ≤ 1 := rpow_le_one h1ε.le (by linarith) hp.le
    have hq0 : 0 ≤ (1 - ε) ^ (1 - γ) := rpow_nonneg h1ε.le _
    rw [mul_div_assoc, abs_mul, abs_of_nonneg hq0]
    have := abs_nonneg (c ^ (1 - γ) / (1 - γ))
    have := abs_nonneg (Real.log (1 - ε))
    nlinarith

/-! ## Lebesgue's density theorem, and the choice of a date -/

section Density

open Metric

/-- The fraction of `[σ, σ + h]` at which `X ≠ 0`. -/
noncomputable def escFrac (X : ℝ → ℝ) (h σ : ℝ) : ℝ :=
  (∫ τ in σ..(σ + h), {τ | X τ ≠ 0}.indicator (fun _ => (1:ℝ)) τ) / h

lemma escFrac_eq {X : ℝ → ℝ} (hX : Measurable X) {h : ℝ} (hh : 0 < h) (σ : ℝ) :
    escFrac X h σ = volume.real (Ioc σ (σ + h) ∩ {τ | X τ ≠ 0}) / h := by
  unfold escFrac
  have hm : MeasurableSet {τ | X τ ≠ 0} := (measurableSet_singleton 0).compl.preimage hX
  rw [intervalIntegral.integral_of_le (by linarith), setIntegral_indicator hm, setIntegral_const,
    smul_eq_mul, mul_one]

lemma escFrac_nonneg {X : ℝ → ℝ} (hX : Measurable X) {h : ℝ} (hh : 0 < h) (σ : ℝ) :
    0 ≤ escFrac X h σ := by
  rw [escFrac_eq hX hh]; exact div_nonneg measureReal_nonneg hh.le

lemma escFrac_le_one {X : ℝ → ℝ} (hX : Measurable X) {h : ℝ} (hh : 0 < h) (σ : ℝ) :
    escFrac X h σ ≤ 1 := by
  rw [escFrac_eq hX hh, div_le_one hh]
  calc volume.real (Ioc σ (σ + h) ∩ {τ | X τ ≠ 0}) ≤ volume.real (Ioc σ (σ + h)) :=
        measureReal_mono inter_subset_left (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
    _ = h := by rw [Real.volume_real_Ioc]; simp [hh.le]

/-- **Lebesgue's density theorem, one sided**: at almost every date where `X = 0`, the fraction of
`[σ, σ + h]` at which `X ≠ 0` tends to `0` as `h → 0`. -/
lemma ae_tendsto_escFrac {X : ℝ → ℝ} (hX : Measurable X) :
    ∀ᵐ σ ∂volume, X σ = 0 → Tendsto (fun k : ℕ => escFrac X (1 / (k + 1)) σ) atTop (𝓝 0) := by
  set Z : Set ℝ := {τ | X τ = 0} with hZ
  have hZm : MeasurableSet Z := (measurableSet_singleton 0).preimage hX
  have hd := Besicovitch.ae_tendsto_measure_inter_div (volume : Measure ℝ) Z
  rw [ae_restrict_iff' hZm] at hd
  filter_upwards [hd] with σ hσ hXσ
  have hlim := hσ hXσ
  have hr : Tendsto (fun k : ℕ => (1 : ℝ) / (k + 1)) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun k => mem_Ioi.mpr (by positivity)⟩
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  have hlim' := (hlim.comp hr)
  -- in real numbers
  have hlimR : Tendsto (fun k : ℕ => (volume (Z ∩ closedBall σ (1 / (k + 1))) /
      volume (closedBall σ (1 / (k + 1)))).toReal) atTop (𝓝 1) := by
    have h := (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp hlim'
    rw [ENNReal.toReal_one] at h
    exact h
  have hup : ∀ k : ℕ, escFrac X (1 / (k + 1)) σ ≤ 2 * (1 - (volume (Z ∩ closedBall σ (1 / (k + 1))) /
      volume (closedBall σ (1 / (k + 1)))).toReal) := by
    intro k
    set r : ℝ := 1 / (k + 1) with hrdef
    have hr0 : 0 < r := by positivity
    rw [escFrac_eq hX hr0]
    have hB : volume (closedBall σ r) = ENNReal.ofReal (2 * r) := by
      rw [Real.volume_closedBall]
    have hBne : volume (closedBall σ r) ≠ ⊤ := by rw [hB]; exact ENNReal.ofReal_ne_top
    have hB0 : volume (closedBall σ r) ≠ 0 := by
      rw [hB]; exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    have hsub : Ioc σ (σ + r) ∩ {τ | X τ ≠ 0} ⊆ closedBall σ r \ Z := by
      intro τ hτ
      refine ⟨?_, hτ.2⟩
      rw [mem_closedBall, Real.dist_eq, abs_le]
      constructor <;> linarith [hτ.1.1, hτ.1.2]
    have h1 : volume.real (Ioc σ (σ + r) ∩ {τ | X τ ≠ 0}) ≤ volume.real (closedBall σ r \ Z) :=
      measureReal_mono hsub (measure_ne_top_of_subset sdiff_subset hBne)
    have h2 : volume.real (closedBall σ r \ Z) =
        volume.real (closedBall σ r) - volume.real (Z ∩ closedBall σ r) := by
      have := measureReal_inter_add_sdiff (μ := volume) (s := closedBall σ r) hZm hBne
      rw [inter_comm] at this
      linarith
    have h3 : volume.real (closedBall σ r) = 2 * r := by
      rw [measureReal_def, hB, ENNReal.toReal_ofReal (by positivity)]
    have h4 : (volume (Z ∩ closedBall σ r) / volume (closedBall σ r)).toReal =
        volume.real (Z ∩ closedBall σ r) / (2 * r) := by
      rw [ENNReal.toReal_div, ← h3]; rfl
    rw [h4, div_le_iff₀ hr0]
    have : 2 * (1 - volume.real (Z ∩ closedBall σ r) / (2 * r)) * r =
        2 * r - volume.real (Z ∩ closedBall σ r) := by field_simp
    rw [this]
    linarith
  have h0 : Tendsto (fun k : ℕ => 2 * (1 - (volume (Z ∩ closedBall σ (1 / (k + 1))) /
      volume (closedBall σ (1 / (k + 1)))).toReal)) atTop (𝓝 0) := by
    have := (tendsto_const_nhds (x := (1:ℝ))).sub hlimR
    have := this.const_mul 2
    simpa using this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0
    (fun k => escFrac_nonneg hX (by positivity) σ) hup

/-- **Choosing a good date.** Let `E` be a set of dates and paths of positive measure, and let
`F k` be measurable functions with values in `[0, 1]` that tend to `0` almost everywhere on `E`.
There are a date `s` whose section of `E` has positive probability and a subsequence along which
the expectation of `F k (s, ·)` over that section tends to `0` (Fubini, and a subsequence of a
sequence converging in measure that converges almost everywhere). -/
lemma exists_good_date {α : Type*} [MeasurableSpace α] {μσ : Measure ℝ} [IsFiniteMeasure μσ]
    {P : Measure α} [IsProbabilityMeasure P]
    {E : Set (ℝ × α)} (hE : MeasurableSet E) (hpos : (μσ.prod P) E ≠ 0)
    {F : ℕ → ℝ × α → ℝ} (hFm : ∀ k, Measurable (F k)) (hF0 : ∀ k q, 0 ≤ F k q)
    (hF1 : ∀ k q, F k q ≤ 1)
    (hlim : ∀ᵐ q ∂(μσ.prod P), q ∈ E → Tendsto (fun k => F k q) atTop (𝓝 0)) :
    ∃ s, P {ω | (s, ω) ∈ E} ≠ 0 ∧ ∃ ns : ℕ → ℕ, StrictMono ns ∧
      Tendsto (fun m => ∫ ω, E.indicator (F (ns m)) (s, ω) ∂P) atTop (𝓝 0) := by
  set G : ℕ → ℝ × α → ℝ := fun k => E.indicator (F k) with hG
  have hGm : ∀ k, Measurable (G k) := fun k => (hFm k).indicator hE
  have hG0 : ∀ k q, 0 ≤ G k q := fun k q => indicator_nonneg (fun q _ => hF0 k q) q
  have hG1 : ∀ k q, G k q ≤ 1 := fun k q => by
    by_cases hq : q ∈ E
    · simp only [hG, indicator_of_mem hq]; exact hF1 k q
    · simp only [hG, indicator_of_notMem hq]; norm_num
  have hGi : ∀ k, Integrable (G k) (μσ.prod P) := fun k =>
    Integrable.of_bound (hGm k).aestronglyMeasurable 1 (ae_of_all _ fun q => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hG0 k q)]; exact hG1 k q)
  have hint : Tendsto (fun k => ∫ q, G k q ∂(μσ.prod P)) atTop (𝓝 0) := by
    have := tendsto_integral_of_dominated_convergence (μ := μσ.prod P) (F := G)
      (f := fun _ => (0:ℝ)) (fun _ => (1:ℝ)) (fun k => (hGm k).aestronglyMeasurable)
      (integrable_const 1)
      (fun k => ae_of_all _ fun q => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hG0 k q)]; exact hG1 k q)
      (by
        filter_upwards [hlim] with q hq
        by_cases hqE : q ∈ E
        · simp only [hG, indicator_of_mem hqE]; exact hq hqE
        · simp only [hG, indicator_of_notMem hqE]; exact tendsto_const_nhds)
    simpa using this
  set Φ : ℕ → ℝ → ℝ := fun k σ => ∫ ω, G k (σ, ω) ∂P with hΦ
  have hΦm : ∀ k, StronglyMeasurable (Φ k) := fun k =>
    (hGm k).stronglyMeasurable.integral_prod_right'
  have hΦ0 : ∀ k σ, 0 ≤ Φ k σ := fun k σ => integral_nonneg fun ω => hG0 k _
  have hΦint : ∀ k, ∫ σ, Φ k σ ∂μσ = ∫ q, G k q ∂(μσ.prod P) := fun k =>
    (integral_prod _ (hGi k)).symm
  have hΦi : ∀ k, Integrable (Φ k) μσ := fun k => (hGi k).integral_prod_left
  have hTM : TendstoInMeasure μσ Φ atTop (fun _ => 0) := by
    refine tendstoInMeasure_of_tendsto_eLpNorm (p := 1) one_ne_zero ?_
    have e : ∀ k, eLpNorm (Φ k - fun _ => (0:ℝ)) 1 μσ = ENNReal.ofReal (∫ σ, Φ k σ ∂μσ) := by
      intro k
      have e0 : (Φ k - fun _ => (0:ℝ)) = Φ k := by funext σ; simp
      rw [e0, eLpNorm_one_eq_lintegral_eNorm,
        ofReal_integral_eq_lintegral_ofReal (hΦi k) (ae_of_all _ (hΦ0 k))]
      · congr 1; funext σ
        rw [Real.eNorm_of_nonneg (hΦ0 k σ)]
      · exact (hΦm k).aestronglyMeasurable
    simp_rw [e, hΦint]
    rw [← ENNReal.ofReal_zero]
    exact ENNReal.tendsto_ofReal hint
  obtain ⟨ns, hns, hae⟩ := hTM.exists_seq_tendsto_ae
  by_contra hcon
  push Not at hcon
  apply hpos
  rw [Measure.prod_apply hE]
  have h0 : ∀ᵐ σ ∂μσ, P (Prod.mk σ ⁻¹' E) = 0 := by
    filter_upwards [hae] with σ hσ
    by_contra hne
    exact hcon σ hne ns hns hσ
  rw [lintegral_congr_ae h0, lintegral_zero]

/-- The escape fraction of the sections of a jointly measurable function is jointly
measurable. -/
lemma measurable_escFrac_of {β : Type*} [MeasurableSpace β] {X : ℝ × β → ℝ} (hX : Measurable X)
    (h : ℝ) : Measurable fun q : ℝ × β => escFrac (fun τ => X (τ, q.2)) h q.1 := by
  have hf : Measurable fun p : ℝ × (ℝ × β) => X (p.2.1 + p.1, p.2.2) := by
    have hmap : Measurable fun p : ℝ × (ℝ × β) => (p.2.1 + p.1, p.2.2) := by
      refine Measurable.prodMk ?_ ?_
      · exact (measurable_snd.fst).add measurable_fst
      · exact measurable_snd.snd
    exact hX.comp hmap
  have hSm : MeasurableSet {p : ℝ × (ℝ × β) | X (p.2.1 + p.1, p.2.2) ≠ 0} :=
    (measurableSet_eq_fun hf measurable_const).compl
  have hgm : Measurable (fun p : ℝ × (ℝ × β) =>
      {p : ℝ × (ℝ × β) | X (p.2.1 + p.1, p.2.2) ≠ 0}.indicator (fun _ => (1:ℝ)) p) :=
    measurable_const.indicator hSm
  have hI : Measurable fun q : ℝ × (ℝ × β) => ∫ u in (0:ℝ)..q.1,
      {p : ℝ × (ℝ × β) | X (p.2.1 + p.1, p.2.2) ≠ 0}.indicator (fun _ => (1:ℝ)) (u, q.2) :=
    measurable_intervalIntegral_param' (α := ℝ × β)
      (f := fun u q => {p : ℝ × (ℝ × β) | X (p.2.1 + p.1, p.2.2) ≠ 0}.indicator
        (fun _ => (1:ℝ)) (u, q)) hgm
  have hpair : Measurable fun q : ℝ × β => ((h, q) : ℝ × (ℝ × β)) :=
    measurable_const.prodMk measurable_id
  have hI' := hI.comp hpair
  simp only [Function.comp_def] at hI'
  suffices e : (fun q : ℝ × β => escFrac (fun τ => X (τ, q.2)) h q.1) = fun q => (∫ u in (0:ℝ)..h,
      {p : ℝ × (ℝ × β) | X (p.2.1 + p.1, p.2.2) ≠ 0}.indicator (fun _ => (1:ℝ)) (u, q)) / h by
    rw [e]; exact hI'.div_const h
  funext q
  have e1 : ∫ u in (0:ℝ)..h,
      {p : ℝ × (ℝ × β) | X (p.2.1 + p.1, p.2.2) ≠ 0}.indicator (fun _ => (1:ℝ)) (u, q) =
      ∫ u in (0:ℝ)..h, {τ | X (τ, q.2) ≠ 0}.indicator (fun _ => (1:ℝ)) (q.1 + u) := by
    refine intervalIntegral.integral_congr fun u _ => ?_
    by_cases hu : X (q.1 + u, q.2) = 0
    · have h1 : (u, q) ∉ {p : ℝ × (ℝ × β) | X (p.2.1 + p.1, p.2.2) ≠ 0} := fun hm => hm hu
      have h2 : q.1 + u ∉ {τ | X (τ, q.2) ≠ 0} := fun hm => hm hu
      rw [indicator_of_notMem h1, indicator_of_notMem h2]
    · have h1 : (u, q) ∈ {p : ℝ × (ℝ × β) | X (p.2.1 + p.1, p.2.2) ≠ 0} := hu
      have h2 : q.1 + u ∈ {τ | X (τ, q.2) ≠ 0} := hu
      rw [indicator_of_mem h1, indicator_of_mem h2]
  have e2 := intervalIntegral.integral_comp_add_left
    (fun τ => {τ | X (τ, q.2) ≠ 0}.indicator (fun _ => (1:ℝ)) τ) q.1
    (a := (0:ℝ)) (b := h)
  simp only [add_zero] at e2
  show (∫ τ in q.1..(q.1 + h), {τ | X (τ, q.2) ≠ 0}.indicator (fun _ => (1:ℝ)) τ) / h =
    (∫ u in (0:ℝ)..h,
      {p : ℝ × (ℝ × β) | X (p.2.1 + p.1, p.2.2) ≠ 0}.indicator (fun _ => (1:ℝ)) (u, q)) / h
  rw [e1, e2]

end Density

/-! ## The deviation -/

/-- A set of paths determined by the history up to `s`. -/
def HistUpTo (s : ℝ) (A : Set Path) : Prop :=
  ∀ ω ω', Nice ω → Nice ω' → SameHist s ω ω' → (ω ∈ A ↔ ω' ∈ A)

/-- **The deviation**: consume `(1 - ε) d` on `(s, s + h] × A` and `d` elsewhere. -/
noncomputable def devPlan (d : ℝ → Path → ℝ) (s h ε : ℝ) (A : Set Path) : ℝ → Path → ℝ :=
  fun σ ω => if σ ∈ Ioc s (s + h) ∧ ω ∈ A then (1 - ε) * d σ ω else d σ ω

section Dev

variable {d : ℝ → Path → ℝ} {s h ε : ℝ} {A : Set Path}

lemma devPlan_eq_of_mem {σ : ℝ} {ω : Path} (hσ : σ ∈ Ioc s (s + h)) (hω : ω ∈ A) :
    devPlan d s h ε A σ ω = (1 - ε) * d σ ω := by
  unfold devPlan; rw [ite_eq_left ⟨hσ, hω⟩]

lemma devPlan_eq_of_not {σ : ℝ} {ω : Path} (h' : ¬ (σ ∈ Ioc s (s + h) ∧ ω ∈ A)) :
    devPlan d s h ε A σ ω = d σ ω := by
  unfold devPlan; rw [ite_eq_right h']

/-- The consumption given up: `ε d` on `(s, s + h] × A`. -/
lemma sub_devPlan (σ : ℝ) (ω : Path) :
    d σ ω - devPlan d s h ε A σ ω =
      (Ioc s (s + h) ×ˢ A).indicator (fun q => ε * d q.1 q.2) (σ, ω) := by
  by_cases hq : σ ∈ Ioc s (s + h) ∧ ω ∈ A
  · rw [devPlan_eq_of_mem hq.1 hq.2, indicator_of_mem (show (σ, ω) ∈ Ioc s (s + h) ×ˢ A from hq)]
    ring
  · rw [devPlan_eq_of_not hq, indicator_of_notMem (show (σ, ω) ∉ Ioc s (s + h) ×ˢ A from hq)]
    ring

lemma isPlan_devPlan (hd : IsPlan d) (hA : MeasurableSet A) (hAh : HistUpTo s A)
    (hε1 : ε ≤ 1) : IsPlan (devPlan d s h ε A) := by
  refine ⟨?_, fun σ ω => ?_, fun σ hσ ω ω' hn hn' hsh => ?_⟩
  · have hS : MeasurableSet (Ioc s (s + h) ×ˢ A) := measurableSet_Ioc.prod hA
    have e : Function.uncurry (devPlan d s h ε A) =
        (Ioc s (s + h) ×ˢ A).piecewise (fun q => (1 - ε) * d q.1 q.2)
          (Function.uncurry d) := by
      funext q
      by_cases hq : q ∈ Ioc s (s + h) ×ˢ A
      · rw [piecewise_eq_of_mem _ _ _ hq]
        exact devPlan_eq_of_mem hq.1 hq.2
      · rw [piecewise_eq_of_notMem _ _ _ hq]
        exact devPlan_eq_of_not hq
    rw [e]
    exact (hd.meas.const_mul _).piecewise hS hd.meas
  · unfold devPlan
    split_ifs
    · exact mul_nonneg (by linarith) (hd.nonneg σ ω)
    · exact hd.nonneg σ ω
  · by_cases hσs : σ ∈ Ioc s (s + h)
    · have hA' := hAh ω ω' hn hn' (sameHist_mono hsh hσs.1.le)
      have hdd := hd.adapted σ hσ ω ω' hn hn' hsh
      by_cases hω : ω ∈ A
      · rw [devPlan_eq_of_mem hσs hω, devPlan_eq_of_mem hσs (hA'.mp hω), hdd]
      · rw [devPlan_eq_of_not (fun h => hω h.2),
          devPlan_eq_of_not (fun h => hω (hA'.mpr h.2)), hdd]
    · rw [devPlan_eq_of_not (fun h => hσs h.1), devPlan_eq_of_not (fun h => hσs h.1)]
      exact hd.adapted σ hσ ω ω' hn hn' hsh

lemma devPlan_le (hd : IsPlan d) (hε0 : 0 ≤ ε) (σ : ℝ) (ω : Path) :
    devPlan d s h ε A σ ω ≤ d σ ω := by
  have := sub_devPlan (d := d) (s := s) (h := h) (ε := ε) (A := A) σ ω
  have h0 : 0 ≤ (Ioc s (s + h) ×ˢ A).indicator (fun q => ε * d q.1 q.2) (σ, ω) :=
    indicator_nonneg (fun q _ => mul_nonneg hε0 (hd.nonneg q.1 q.2)) _
  linarith

end Dev

namespace Model

variable (M : Model)

/-- **Wealth under the deviation**: it exceeds wealth under `d` by the deflated consumption
given up. -/
lemma wealth_devPlan {t a : ℝ} {j : Bool} {d : ℝ → Path → ℝ} (hd : IsPlan d) {s h ε : ℝ}
    {A : Set Path} (hA : MeasurableSet A) {σ : ℝ} {ω : Path}
    (hI : IntervalIntegrable (fun τ => d τ ω) volume 0 σ) :
    wealth M.y (M.Dt t) a j (devPlan d s h ε A) σ ω = wealth M.y (M.Dt t) a j d σ ω +
      exp (M.Dt t σ) * ∫ τ in (0:ℝ)..σ, exp (-M.Dt t τ) *
        (Ioc s (s + h) ×ˢ A).indicator (fun q => ε * d q.1 q.2) (τ, ω) := by
  have hE : Continuous fun τ => exp (-M.Dt t τ) := (M.continuous_Dt t).neg.rexp
  have hS : MeasurableSet (Ioc s (s + h) ×ˢ A) := measurableSet_Ioc.prod hA
  have hgm : Measurable fun τ => (Ioc s (s + h) ×ˢ A).indicator (fun q => ε * d q.1 q.2) (τ, ω) :=
    ((hd.meas.const_mul ε).indicator hS).comp (measurable_id.prodMk measurable_const)
  have hgI : IntervalIntegrable
      (fun τ => (Ioc s (s + h) ×ˢ A).indicator (fun q => ε * d q.1 q.2) (τ, ω)) volume 0 σ := by
    refine (hI.const_mul |ε|).mono_fun hgm.aestronglyMeasurable (ae_of_all _ fun τ => ?_)
    simp only [Real.norm_eq_abs]
    by_cases hq : (τ, ω) ∈ Ioc s (s + h) ×ˢ A
    · rw [indicator_of_mem hq, abs_mul, abs_mul, abs_abs]
    · rw [indicator_of_notMem hq, abs_zero]; exact abs_nonneg _
  have hdevI : IntervalIntegrable (fun τ => devPlan d s h ε A τ ω) volume 0 σ := by
    have e : (fun τ => devPlan d s h ε A τ ω) = fun τ => d τ ω -
        (Ioc s (s + h) ×ˢ A).indicator (fun q => ε * d q.1 q.2) (τ, ω) := by
      funext τ; have := sub_devPlan (d := d) (s := s) (h := h) (ε := ε) (A := A) τ ω; linarith
    rw [e]; exact hI.sub hgI
  have hy := M.intervalIntegrable_ey_t t j ω 0 σ
  have h1 : IntervalIntegrable (fun τ => exp (-M.Dt t τ) * d τ ω) volume 0 σ :=
    hI.continuousOn_mul hE.continuousOn
  have h2 : IntervalIntegrable (fun τ => exp (-M.Dt t τ) * devPlan d s h ε A τ ω) volume 0 σ :=
    hdevI.continuousOn_mul hE.continuousOn
  have h3 : IntervalIntegrable (fun τ => exp (-M.Dt t τ) *
      (Ioc s (s + h) ×ˢ A).indicator (fun q => ε * d q.1 q.2) (τ, ω)) volume 0 σ :=
    hgI.continuousOn_mul hE.continuousOn
  unfold wealth
  have e1 : ∫ τ in (0:ℝ)..σ, exp (-M.Dt t τ) * (M.y (state j τ ω) - devPlan d s h ε A τ ω) =
      (∫ τ in (0:ℝ)..σ, exp (-M.Dt t τ) * M.y (state j τ ω)) -
        ∫ τ in (0:ℝ)..σ, exp (-M.Dt t τ) * devPlan d s h ε A τ ω := by
    rw [← intervalIntegral.integral_sub hy h2]; congr 1; funext τ; ring
  have e2 : ∫ τ in (0:ℝ)..σ, exp (-M.Dt t τ) * (M.y (state j τ ω) - d τ ω) =
      (∫ τ in (0:ℝ)..σ, exp (-M.Dt t τ) * M.y (state j τ ω)) -
        ∫ τ in (0:ℝ)..σ, exp (-M.Dt t τ) * d τ ω := by
    rw [← intervalIntegral.integral_sub hy h1]; congr 1; funext τ; ring
  have e3 : ∫ τ in (0:ℝ)..σ, exp (-M.Dt t τ) * d τ ω =
      (∫ τ in (0:ℝ)..σ, exp (-M.Dt t τ) * devPlan d s h ε A τ ω) +
        ∫ τ in (0:ℝ)..σ, exp (-M.Dt t τ) *
          (Ioc s (s + h) ×ˢ A).indicator (fun q => ε * d q.1 q.2) (τ, ω) := by
    rw [← intervalIntegral.integral_add h2 h3]; congr 1; funext τ
    have := sub_devPlan (d := d) (s := s) (h := h) (ε := ε) (A := A) τ ω
    rw [← mul_add]; congr 1; linarith
  rw [e1, e2, e3]; ring

/-- Under the deviation, wealth is at least wealth under `d`. -/
lemma wealth_le_devPlan {t a : ℝ} {j : Bool} {d : ℝ → Path → ℝ} (hd : IsPlan d) {s h ε : ℝ}
    (hε0 : 0 ≤ ε) {A : Set Path} (hA : MeasurableSet A) {σ : ℝ} {ω : Path} (hσ : 0 ≤ σ)
    (hI : IntervalIntegrable (fun τ => d τ ω) volume 0 σ) :
    wealth M.y (M.Dt t) a j d σ ω ≤ wealth M.y (M.Dt t) a j (devPlan d s h ε A) σ ω := by
  rw [M.wealth_devPlan hd hA hI]
  have : 0 ≤ ∫ τ in (0:ℝ)..σ, exp (-M.Dt t τ) *
      (Ioc s (s + h) ×ˢ A).indicator (fun q => ε * d q.1 q.2) (τ, ω) :=
    intervalIntegral.integral_nonneg hσ fun τ _ => mul_nonneg (exp_pos _).le
      (indicator_nonneg (fun q _ => mul_nonneg hε0 (hd.nonneg q.1 q.2)) _)
  have := mul_nonneg (exp_pos (M.Dt t σ)).le this
  linarith

/-- **The deviation does not raise the right side of (18).** For an optimal plan `d` from
`(a, j)` at date `t`, the deviation `devPlan d s h ε A` has a right side of the dynamic
programming principle (18) over `[t, t + s + h]` at most that of `d`. -/
theorem dppRhs_dev_le {t a : ℝ} {j : Bool} {d : ℝ → Path → ℝ} (ht : t ∈ Ico 0 M.T)
    (ha : M.abar ≤ a) (hd : IsPlan d) (hdf : M.Feasible t a j d)
    (hdo : M.obj t a j d = M.v j a t) (hγ1 : M.γ ≤ 1) {s h ε : ℝ} (hs : 0 ≤ s) (hh : 0 < h)
    (hsh : t + (s + h) ≤ M.T) (hε0 : 0 ≤ ε) (hε1 : ε < 1) {A : Set Path} (hA : MeasurableSet A)
    (hAh : HistUpTo s A) :
    Integrable (M.run (devPlan d s h ε A)) (M.meas j (s + h)) ∧
      Integrable (M.run d) (M.meas j (s + h)) ∧
      Integrable (M.contVal j a t (s + h) (devPlan d s h ε A)) (M.P j) ∧
      Integrable (M.contVal j a t (s + h) d) (M.P j) ∧
      M.dppRhs j a t (s + h) (devPlan d s h ε A) ≤ M.dppRhs j a t (s + h) d := by
  have ht' : t ∈ Icc 0 M.T := ⟨ht.1, ht.2.le⟩
  have hsh0 : 0 ≤ s + h := by linarith
  have hshT : s + h ≤ M.T - t := by linarith
  obtain ⟨hvb, hvt⟩ := M.step1.1 j a t ha ht'
  have hobj : M.obj t a j d ≠ ⊥ := by rw [hdo]; exact hvb
  obtain ⟨hpos, hint, -⟩ := M.obj_ne_bot hobj
  -- the right side of (18) for `d` is its objective
  obtain ⟨-, hcint, hsplit⟩ := M.obj_split ht' hsh0 hsh hd hdf hobj
  have hcopt := M.cont_optimal ht' hsh0 hsh ha hd hdf hdo
  have hcv : ∫ ω, (M.obj (t + (s + h)) (wealth M.y (M.Dt t) a j d (s + h) ω)
      (state j (s + h) ω) (contPlan (s + h) d ω)).toReal ∂(M.P j) =
      ∫ ω, M.contVal j a t (s + h) d ω ∂(M.P j) := by
    refine integral_congr_ae ?_
    filter_upwards [hcopt] with ω hω
    rw [hω.2]; rfl
  have hd_rhs : (M.obj t a j d).toReal = M.dppRhs j a t (s + h) d := by
    rw [hsplit, hcv]; rfl
  -- the deviation is a plan, feasible on `[t, t + s + h]`, with an integrable payoff
  have hdev := isPlan_devPlan (h := h) hd hA hAh hε1.le
  have hfeas : M.FeasibleOn t (s + h) a j (devPlan d s h ε A) := by
    have hf' := M.feasibleOn_mono hsh0 hshT hdf
    filter_upwards [hf'] with ω ⟨hI, hw⟩
    have hdevI : IntervalIntegrable (fun τ => devPlan d s h ε A τ ω) volume 0 (s + h) :=
      hI.mono_fun (hdev.meas.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
        (ae_of_all _ fun τ => by
          simp only [Real.norm_eq_abs]
          rw [abs_of_nonneg (hdev.nonneg τ ω), abs_of_nonneg (hd.nonneg τ ω)]
          exact devPlan_le hd hε0 τ ω)
    refine ⟨hdevI, fun σ hσ => (hw σ hσ).trans (M.wealth_le_devPlan hd hε0 hA hσ.1 ?_)⟩
    exact hI.mono_set (by
      rw [uIcc_of_le hσ.1, uIcc_of_le hsh0]; exact Icc_subset_Icc le_rfl hσ.2)
  have hpos' : M.PosCons (M.meas j (s + h)) (devPlan d s h ε A) := by
    intro hγ
    filter_upwards [M.posCons_mono hshT hpos hγ] with p hp
    by_cases hq : p.1 ∈ Ioc s (s + h) ∧ p.2 ∈ A
    · rw [devPlan_eq_of_mem hq.1 hq.2]; exact mul_pos (by linarith) hp
    · rw [devPlan_eq_of_not hq]; exact hp
  have hint' : Integrable (M.run (devPlan d s h ε A)) (M.meas j (s + h)) := by
    have hint_h := M.integrable_run_mono hshT hint
    have hpos_h := M.posCons_mono hshT hpos
    have hσ0 : ∀ᵐ p ∂(M.meas j (s + h)), 0 ≤ p.1 := by
      have h1 : ∀ᵐ σ ∂(volume.restrict (Icc (0:ℝ) (s + h))), 0 ≤ σ := by
        filter_upwards [ae_restrict_mem measurableSet_Icc] with σ hσ using hσ.1
      exact Measure.quasiMeasurePreserving_fst.ae h1
    have hγ1' : M.γ = 1 → ∀ᵐ p ∂(M.meas j (s + h)), 0 < d p.1 p.2 := fun h1 =>
      hpos_h (le_of_eq h1.symm)
    have hbd : ∀ᵐ p ∂(M.meas j (s + h)), ‖M.run (devPlan d s h ε A) p‖ ≤
        2 * ‖M.run d p‖ + |Real.log (1 - ε)| := by
      by_cases hg : M.γ = 1
      · filter_upwards [hσ0, hγ1' hg] with p hp0 hpd
        have he : exp (-(M.ρ * p.1)) ≤ 1 := exp_le_one_iff.mpr (by nlinarith [M.hρ])
        have he0 := exp_pos (-(M.ρ * p.1))
        simp only [Primitives.run, Real.norm_eq_abs, abs_mul, abs_of_pos he0]
        by_cases hq : p.1 ∈ Ioc s (s + h) ∧ p.2 ∈ A
        · rw [devPlan_eq_of_mem hq.1 hq.2]
          have hb := abs_util_scale_le hγ1 (hd.nonneg p.1 p.2) (fun _ => hpd) hε0 hε1 (γ := M.γ)
          have := abs_nonneg (Real.log (1 - ε))
          nlinarith [abs_nonneg (util M.γ (d p.1 p.2))]
        · rw [devPlan_eq_of_not hq]
          nlinarith [abs_nonneg (util M.γ (d p.1 p.2)), abs_nonneg (Real.log (1 - ε))]
      · filter_upwards [hσ0] with p hp0
        have he : exp (-(M.ρ * p.1)) ≤ 1 := exp_le_one_iff.mpr (by nlinarith [M.hρ])
        have he0 := exp_pos (-(M.ρ * p.1))
        simp only [Primitives.run, Real.norm_eq_abs, abs_mul, abs_of_pos he0]
        by_cases hq : p.1 ∈ Ioc s (s + h) ∧ p.2 ∈ A
        · rw [devPlan_eq_of_mem hq.1 hq.2]
          have hb := abs_util_scale_le hγ1 (hd.nonneg p.1 p.2) (fun h1 => absurd h1 hg) hε0 hε1
            (γ := M.γ)
          have := abs_nonneg (Real.log (1 - ε))
          nlinarith [abs_nonneg (util M.γ (d p.1 p.2))]
        · rw [devPlan_eq_of_not hq]
          nlinarith [abs_nonneg (util M.γ (d p.1 p.2)), abs_nonneg (Real.log (1 - ε))]
    have hfin : IsFiniteMeasure (M.meas j (s + h)) := by unfold meas; infer_instance
    exact Integrable.mono' ((hint_h.norm.const_mul 2).add (integrable_const _))
      (M.measurable_run hdev.meas).aestronglyMeasurable hbd
  obtain ⟨hcD, hlow⟩ := M.dpp_lower ht' hsh0 hsh ha hdev hfeas hpos' hint'
  rw [← EReal.coe_toReal hvt hvb, ← hdo, EReal.coe_le_coe_iff, hd_rhs] at hlow
  exact ⟨hint', M.integrable_run_mono hshT hint, hcD,
    M.integrable_contVal ht' hsh0 hsh hd (M.feasibleOn_mono hsh0 hshT hdf), hlow⟩

/-! ## Paths -/

/-- The properties of a path of the household used below: the path is in the canonical space,
consumption is integrable and wealth stays above the limit on `[0, T - t]`, the household consumes
its income at the limit, and consumption is at most `K`. -/
structure GoodPathT (t a : ℝ) (j0 : Bool) (d : ℝ → Path → ℝ) (K : ℝ) (ω : Path) : Prop where
  nice : Nice ω
  integ : IntervalIntegrable (fun τ => d τ ω) volume 0 (M.T - t)
  feas : ∀ σ ∈ Icc 0 (M.T - t), M.abar ≤ M.Xp t a j0 d σ ω
  lim : ∀ᵐ σ ∂(volume.restrict (Ioo 0 (M.T - t))), M.Xp t a j0 d σ ω = 0 →
    d σ ω = M.y (state j0 σ ω)
  bound : ∀ᵐ σ ∂(volume.restrict (Icc 0 (M.T - t))), d σ ω ≤ K

lemma ae_goodPathT (habar : M.abar = 0) {t a : ℝ} {j0 : Bool} {d : ℝ → Path → ℝ}
    (ht : t ≤ M.T) (hd : IsPlan d) (hdf : M.Feasible t a j0 d) {K : ℝ}
    (hK : ∀ᵐ p ∂(M.meas j0 (M.T - t)), d p.1 p.2 ≤ K) :
    ∀ᵐ ω ∂(M.P j0), M.GoodPathT t a j0 d K ω := by
  have hlim := M.consumption_at_limit ht hdf
  have hKae : ∀ᵐ ω ∂(M.P j0), ∀ᵐ σ ∂(volume.restrict (Icc 0 (M.T - t))), d σ ω ≤ K := by
    have hmeas : MeasurableSet {q : ℝ × Path | d q.1 q.2 ≤ K} :=
      measurableSet_le hd.meas measurable_const
    unfold meas at hK
    have h1 := Measure.ae_ae_of_ae_prod hK
    exact (Measure.ae_ae_comm (p := fun σ ω => d σ ω ≤ K) hmeas).mp h1
  have hdf' : ∀ᵐ ω ∂(M.P j0), IntervalIntegrable (fun τ => d τ ω) volume 0 (M.T - t) ∧
      ∀ σ ∈ Icc 0 (M.T - t), M.abar ≤ wealth M.y (M.Dt t) a j0 d σ ω := hdf
  filter_upwards [M.ae_nice j0, hdf', hlim, hKae] with ω hn hω hl hk
  refine ⟨hn, hω.1, hω.2, ?_, hk⟩
  filter_upwards [hl] with σ hσ hX
  have hX' : wealth M.y (M.Dt t) a j0 d σ ω = M.abar := by rw [habar]; exact hX
  rw [hσ hX', habar, mul_zero, add_zero]

/-- Without a switch in `(s, s + h]`, the income state is constant on `[s, s + h]`. -/
lemma state_const_of_njumps {ω : Path} (hn : Nice ω) (j0 : Bool) {s h : ℝ} (hs : 0 ≤ s)
    (hh : 0 ≤ h) (hN : njumps (s + h) ω = njumps s ω) {τ : ℝ} (hτ : τ ∈ Icc s (s + h)) :
    state j0 τ ω = state j0 s ω := by
  obtain ⟨h1, -⟩ := hn.njumps_spec hs
  obtain ⟨-, h2⟩ := hn.njumps_spec (by linarith : 0 ≤ s + h)
  rw [hN] at h2
  have : njumps τ ω = njumps s ω :=
    njumps_eq_of hn.nonneg (le_trans h1 hτ.1) (lt_of_le_of_lt hτ.2 h2)
  unfold state; rw [this]

/-- Along a path of the canonical space, there is no switch in `(s, s + h]` for small `h`. -/
lemma eventually_njumps_eq {ω : Path} (hn : Nice ω) {s : ℝ} (hs : 0 ≤ s) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), njumps (s + h) ω = njumps s ω := by
  obtain ⟨h1, h2⟩ := hn.njumps_spec hs
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < jt (njumps s ω + 1) ω - s by linarith)] with h hh
  exact njumps_eq_of hn.nonneg (by linarith [hh.1]) (by linarith [hh.2])

/-- The growth factor of wealth over `[τ, s + h]` with `τ ∈ [s, s + h]` lies within
`e^{∓ r̂ h}`. -/
lemma exp_Dt_sub_bounds {t s h τ : ℝ} (hτ : τ ∈ Icc s (s + h)) :
    exp (-(M.rhat * h)) ≤ exp (M.Dt t (s + h) - M.Dt t τ) ∧
      exp (M.Dt t (s + h) - M.Dt t τ) ≤ exp (M.rhat * h) := by
  have e : M.Dt t (s + h) - M.Dt t τ = M.R (t + (s + h)) - M.R (t + τ) := by unfold Dt; ring
  have hl := M.R_lip (t + (s + h)) (t + τ)
  have hd : |t + (s + h) - (t + τ)| ≤ h := by
    rw [abs_le]; constructor <;> linarith [hτ.1, hτ.2]
  have hb : |M.R (t + (s + h)) - M.R (t + τ)| ≤ M.rhat * h :=
    hl.trans (mul_le_mul_of_nonneg_left hd M.rhat_nonneg)
  rw [e]; rw [abs_le] at hb
  exact ⟨exp_le_exp.mpr (by linarith [hb.1]), exp_le_exp.mpr hb.2⟩

/-- **The tangent bound**: `v(x') - v(x) ≥ ∂ₐ v(x') (x' - x)` for `a̲ ≤ x ≤ x'`, `x' > a̲`. -/
lemma v_tangent {i : Bool} {τ x x' : ℝ} (hτ : τ ∈ Ico 0 M.T) (hx : M.abar ≤ x) (hxx' : x ≤ x')
    (hx' : M.abar < x') :
    M.vderiv i x' τ * (x' - x) ≤ (M.v i x' τ).toReal - (M.v i x τ).toReal := by
  rcases eq_or_lt_of_le hxx' with heq | hlt
  · rw [heq]; simp
  · have hconc := M.v_concave i ⟨hτ.1, hτ.2.le⟩
    have hd := M.hasDerivAt_v hτ.1 hτ.2 hx' i
    have := hconc.le_slope_of_hasDerivAt (mem_Ici.mpr hx) (mem_Ici.mpr hx'.le) hlt hd
    rw [slope_def_field, le_div_iff₀ (by linarith)] at this
    exact this

lemma v_toReal_mono {i : Bool} {τ x x' : ℝ} (hτ : τ ∈ Icc 0 M.T) (hx : M.abar ≤ x)
    (hxx' : x ≤ x') : (M.v i x τ).toReal ≤ (M.v i x' τ).toReal :=
  EReal.toReal_le_toReal (M.step2.1 i x x' τ hx hxx' hτ) (M.step1.1 i x τ hx hτ).1
    (M.step1.1 i x' τ (hx.trans hxx') hτ).2

/-- The escape fraction along the household's path is jointly measurable. -/
lemma measurable_escF {t a : ℝ} {j0 : Bool} {d : ℝ → Path → ℝ}
    (hd : Measurable (Function.uncurry d)) (h : ℝ) :
    Measurable fun q : ℝ × Path => escFrac (fun τ => M.Xp t a j0 d τ q.2) h q.1 := by
  have hX : Measurable fun r : ℝ × Path => M.Xp t a j0 d r.1 r.2 :=
    M.measurable_Xp (t := t) (a := a) (j := j0) hd
  exact measurable_escFrac_of hX h

/-! ## The cost and the gain of the deviation -/

/-- **The cost of the deviation**, on the product of dates `[0, s + h]` and paths. -/
lemma dev_run_bound {j0 : Bool} {d : ℝ → Path → ℝ} (hd : IsPlan d) {s h ε : ℝ}
    (hs : 0 ≤ s) (hh : 0 < h) (hε0 : 0 ≤ ε) (hε1 : ε < 1) {A : Set Path} (hA : MeasurableSet A)
    (hγ1 : M.γ ≤ 1) {K : ℝ} (hK0 : 0 ≤ K)
    (hKs : ∀ᵐ p ∂(M.meas j0 (s + h)), d p.1 p.2 ≤ K)
    (hiD : Integrable (M.run (devPlan d s h ε A)) (M.meas j0 (s + h)))
    (hid : Integrable (M.run d) (M.meas j0 (s + h))) :
    ∫ p, M.run d p ∂(M.meas j0 (s + h)) - ∫ p, M.run (devPlan d s h ε A) p ∂(M.meas j0 (s + h)) ≤
      ε * (1 - ε) ^ (-M.γ) * ∫ ω, A.indicator (fun ω => ∫ σ in s..(s + h),
        exp (-(M.ρ * σ)) * d σ ω ^ (1 - M.γ)) ω ∂(M.P j0) := by
  have hC0 : 0 ≤ ε * (1 - ε) ^ (-M.γ) := mul_nonneg hε0 (rpow_nonneg (by linarith) _)
  set S : Set (ℝ × Path) := Ioc s (s + h) ×ˢ A with hSdef
  have hSm : MeasurableSet S := measurableSet_Ioc.prod hA
  set B : ℝ × Path → ℝ := S.indicator (fun q => ε * (1 - ε) ^ (-M.γ) *
    (exp (-(M.ρ * q.1)) * d q.1 q.2 ^ (1 - M.γ))) with hBdef
  have hBm : Measurable B := by
    have hpow : Measurable fun q : ℝ × Path => d q.1 q.2 ^ (1 - M.γ) := hd.meas.pow_const _
    have hexp : Measurable fun q : ℝ × Path => exp (-(M.ρ * q.1)) :=
      (measurable_fst.const_mul M.ρ).neg.exp
    exact (measurable_const.mul (hexp.mul hpow)).indicator hSm
  have hpt : ∀ q, M.run d q - M.run (devPlan d s h ε A) q ≤ B q := by
    intro q
    by_cases hq : q ∈ S
    · have hB : B q = ε * (1 - ε) ^ (-M.γ) * (exp (-(M.ρ * q.1)) * d q.1 q.2 ^ (1 - M.γ)) := by
        rw [hBdef, indicator_of_mem hq]
      rw [hB]
      simp only [Primitives.run]
      rw [devPlan_eq_of_mem hq.1 hq.2]
      have he := exp_pos (-(M.ρ * q.1))
      rcases eq_or_lt_of_le (hd.nonneg q.1 q.2) with h0 | hpos
      · rw [← h0, mul_zero]
        have : (0:ℝ) ^ (1 - M.γ) ≥ 0 := rpow_nonneg le_rfl _
        have := mul_nonneg hC0 (mul_nonneg he.le this)
        linarith
      · have hu := util_sub_scale_le M.hγ hpos hε1
        have := mul_le_mul_of_nonneg_left hu he.le
        nlinarith
    · rw [hBdef, indicator_of_notMem hq]
      simp only [Primitives.run]
      rw [devPlan_eq_of_not hq, sub_self]
  have hσ0 : ∀ᵐ p ∂(M.meas j0 (s + h)), 0 ≤ p.1 := by
    have h1 : ∀ᵐ σ ∂(volume.restrict (Icc (0:ℝ) (s + h))), 0 ≤ σ := by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with σ hσ using hσ.1
    exact Measure.quasiMeasurePreserving_fst.ae h1
  have hfin : IsFiniteMeasure (M.meas j0 (s + h)) := by unfold meas; infer_instance
  have hBi : Integrable B (M.meas j0 (s + h)) := by
    refine Integrable.of_bound hBm.aestronglyMeasurable
      (ε * (1 - ε) ^ (-M.γ) * K ^ (1 - M.γ)) ?_
    filter_upwards [hσ0, hKs] with q hq0 hqK
    rw [Real.norm_eq_abs]
    by_cases hq : q ∈ S
    · rw [hBdef, indicator_of_mem hq]
      have he : exp (-(M.ρ * q.1)) ≤ 1 := exp_le_one_iff.mpr (by nlinarith [M.hρ])
      have he0 := exp_pos (-(M.ρ * q.1))
      have hp0 : 0 ≤ d q.1 q.2 ^ (1 - M.γ) := rpow_nonneg (hd.nonneg _ _) _
      have hpK : d q.1 q.2 ^ (1 - M.γ) ≤ K ^ (1 - M.γ) :=
        rpow_le_rpow (hd.nonneg _ _) hqK (by linarith)
      rw [abs_of_nonneg (mul_nonneg hC0 (mul_nonneg he0.le hp0))]
      refine mul_le_mul_of_nonneg_left ?_ hC0
      calc exp (-(M.ρ * q.1)) * d q.1 q.2 ^ (1 - M.γ) ≤ 1 * d q.1 q.2 ^ (1 - M.γ) :=
            mul_le_mul_of_nonneg_right he hp0
        _ ≤ K ^ (1 - M.γ) := by rw [one_mul]; exact hpK
    · rw [hBdef, indicator_of_notMem hq, abs_zero]
      exact mul_nonneg hC0 (rpow_nonneg hK0 _)
  rw [← integral_sub hid hiD]
  refine (integral_mono (hid.sub hiD) hBi hpt).trans (le_of_eq ?_)
  -- the integral of the bound
  have hBi' : Integrable B ((volume.restrict (Icc (0:ℝ) (s + h))).prod (M.P j0)) := hBi
  rw [show M.meas j0 (s + h) = (volume.restrict (Icc (0:ℝ) (s + h))).prod (M.P j0) from rfl,
    integral_prod_symm B hBi', ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  simp only
  by_cases hω : ω ∈ A
  · rw [indicator_of_mem hω, intervalIntegral.integral_of_le (by linarith),
      ← integral_const_mul]
    have hsub : Ioc s (s + h) ⊆ Icc 0 (s + h) := fun σ hσ => ⟨by linarith [hσ.1], hσ.2⟩
    have e : ∀ σ, B (σ, ω) = (Ioc s (s + h)).indicator (fun σ => ε * (1 - ε) ^ (-M.γ) *
        (exp (-(M.ρ * σ)) * d σ ω ^ (1 - M.γ))) σ := by
      intro σ
      by_cases hσ : σ ∈ Ioc s (s + h)
      · rw [hBdef, indicator_of_mem (show (σ, ω) ∈ S from ⟨hσ, hω⟩), indicator_of_mem hσ]
      · rw [hBdef, indicator_of_notMem (show (σ, ω) ∉ S from fun h' => hσ h'.1),
          indicator_of_notMem hσ]
    simp_rw [e]
    rw [setIntegral_indicator measurableSet_Ioc, inter_eq_right.mpr hsub]
  · rw [indicator_of_notMem hω, mul_zero]
    have e : ∀ σ, B (σ, ω) = 0 := fun σ => by
      rw [hBdef, indicator_of_notMem (show (σ, ω) ∉ S from fun h' => hω h'.2)]
    simp_rw [e]
    exact integral_zero _ _

/-- Along a good path, the wealth of the household is measurable in time. -/
lemma measurable_Xp_time {t a : ℝ} {j0 : Bool} {d : ℝ → Path → ℝ} (hd : IsPlan d) (ω : Path) :
    Measurable fun τ => M.Xp t a j0 d τ ω := by
  have hX : Measurable fun r : ℝ × Path => M.Xp t a j0 d r.1 r.2 :=
    M.measurable_Xp (t := t) (a := a) (j := j0) hd.meas
  have hmk : Measurable fun τ : ℝ => (τ, ω) := measurable_id.prodMk measurable_const
  have h2 := hX.comp hmk
  exact h2

/-- `[s, s + h]` lies in the interior of `[0, T - t]`. -/
lemma Icc_sub_Ioo {T' s h : ℝ} (hs : 0 < s) (hshT : s + h < T') :
    Icc s (s + h) ⊆ Ioo 0 T' := fun σ hσ => ⟨by linarith [hσ.1], by linarith [hσ.2]⟩

/-- **The cost along a path.** Over `(s, s + h]`,
`∫ e^{-ρσ} d^{1-γ} ≤ e^{-ρs} h (y_i^{1-γ} + K^{1-γ} (esc + 1{switch}))`. -/
lemma cost_path_bound {t a : ℝ} {j0 : Bool} {d : ℝ → Path → ℝ} (hd : IsPlan d) {K : ℝ}
    {ω : Path} (hg : M.GoodPathT t a j0 d K ω) (hγ1 : M.γ ≤ 1) (hK0 : 0 ≤ K) {i : Bool}
    {s h : ℝ} (hs : 0 < s) (hh : 0 < h) (hshT : s + h < M.T - t) (hsi : state j0 s ω = i) :
    ∫ σ in s..(s + h), exp (-(M.ρ * σ)) * d σ ω ^ (1 - M.γ) ≤
      exp (-(M.ρ * s)) * h * (M.y i ^ (1 - M.γ) + K ^ (1 - M.γ) *
        (escFrac (fun τ => M.Xp t a j0 d τ ω) h s +
          (if njumps (s + h) ω = njumps s ω then 0 else 1))) := by
  set n : ℝ := if njumps (s + h) ω = njumps s ω then 0 else 1 with hn
  set Zc : Set ℝ := {τ | M.Xp t a j0 d τ ω ≠ 0} with hZc
  have hZm : MeasurableSet Zc :=
    (measurableSet_singleton 0).compl.preimage (M.measurable_Xp_time hd ω)
  have hsub := Icc_sub_Ioo hs hshT
  have hsub' : Icc s (s + h) ⊆ Icc 0 (M.T - t) := fun σ hσ =>
    ⟨(hsub hσ).1.le, (hsub hσ).2.le⟩
  have hshl : s ≤ s + h := by linarith
  have hlim : ∀ᵐ σ ∂(volume.restrict (Icc s (s + h))), M.Xp t a j0 d σ ω = 0 →
      d σ ω = M.y (state j0 σ ω) :=
    ae_restrict_of_ae_restrict_of_subset hsub hg.lim
  have hbd : ∀ᵐ σ ∂(volume.restrict (Icc s (s + h))), d σ ω ≤ K :=
    ae_restrict_of_ae_restrict_of_subset hsub' hg.bound
  have hy0 : 0 ≤ M.y i ^ (1 - M.γ) := rpow_nonneg (M.y_nonneg i) _
  have hK1 : 0 ≤ K ^ (1 - M.γ) := rpow_nonneg hK0 _
  have hn01 : 0 ≤ n := by rw [hn]; split_ifs <;> norm_num
  have hdm : Measurable fun σ => d σ ω := hd.meas.comp (measurable_id.prodMk measurable_const)
  -- the pointwise bound
  have hpt : ∀ᵐ σ ∂(volume.restrict (Icc s (s + h))),
      exp (-(M.ρ * σ)) * d σ ω ^ (1 - M.γ) ≤
        exp (-(M.ρ * s)) * (M.y i ^ (1 - M.γ) + K ^ (1 - M.γ) *
          (Zc.indicator (fun _ => (1:ℝ)) σ + n)) := by
    filter_upwards [hlim, hbd, ae_restrict_mem measurableSet_Icc] with σ hl hb hσ
    have he : exp (-(M.ρ * σ)) ≤ exp (-(M.ρ * s)) :=
      exp_le_exp.mpr (by nlinarith [M.hρ, hσ.1])
    have hp0 : 0 ≤ d σ ω ^ (1 - M.γ) := rpow_nonneg (hd.nonneg _ _) _
    have hpK : d σ ω ^ (1 - M.γ) ≤ K ^ (1 - M.γ) :=
      rpow_le_rpow (hd.nonneg _ _) hb (by linarith)
    have hind0 : 0 ≤ Zc.indicator (fun _ => (1:ℝ)) σ := indicator_nonneg (fun _ _ => zero_le_one) _
    have key : d σ ω ^ (1 - M.γ) ≤ M.y i ^ (1 - M.γ) + K ^ (1 - M.γ) *
        (Zc.indicator (fun _ => (1:ℝ)) σ + n) := by
      by_cases hN : njumps (s + h) ω = njumps s ω
      · have hn0 : n = 0 := by rw [hn, ite_eq_left hN]
        have hst : state j0 σ ω = i := by
          rw [state_const_of_njumps hg.nice j0 hs.le hh.le hN hσ, hsi]
        by_cases hX : M.Xp t a j0 d σ ω = 0
        · have hz : Zc.indicator (fun _ => (1:ℝ)) σ = 0 :=
            indicator_of_notMem (by simp [hZc, hX]) _
          rw [hl hX, hst, hz, hn0]; simp
        · have hz : Zc.indicator (fun _ => (1:ℝ)) σ = 1 := indicator_of_mem hX _
          rw [hz, hn0]; nlinarith
      · have hn1 : n = 1 := by rw [hn, ite_eq_right hN]
        rw [hn1]; nlinarith
    calc exp (-(M.ρ * σ)) * d σ ω ^ (1 - M.γ) ≤ exp (-(M.ρ * s)) * d σ ω ^ (1 - M.γ) :=
          mul_le_mul_of_nonneg_right he hp0
      _ ≤ _ := mul_le_mul_of_nonneg_left key (exp_pos _).le
  -- integrability
  have hfi : IntervalIntegrable (fun σ => exp (-(M.ρ * σ)) * d σ ω ^ (1 - M.γ)) volume s (s + h) := by
    refine (intervalIntegrable_const (c := K ^ (1 - M.γ))).mono_fun' ?_ ?_
    · exact (((measurable_id.const_mul M.ρ).neg.exp).mul (hdm.pow_const _)).aestronglyMeasurable
    · rw [uIoc_of_le hshl]
      have h2 : ∀ᵐ σ ∂(volume.restrict (Ioc s (s + h))), d σ ω ≤ K ∧ s ≤ σ := by
        have := ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self hbd
        filter_upwards [this, ae_restrict_mem measurableSet_Ioc] with σ h1 h2 using ⟨h1, h2.1.le⟩
      filter_upwards [h2] with σ hσ
      have he : exp (-(M.ρ * σ)) ≤ 1 := exp_le_one_iff.mpr (by nlinarith [M.hρ, hσ.2])
      have hp0 : 0 ≤ d σ ω ^ (1 - M.γ) := rpow_nonneg (hd.nonneg _ _) _
      have hpK : d σ ω ^ (1 - M.γ) ≤ K ^ (1 - M.γ) :=
        rpow_le_rpow (hd.nonneg _ _) hσ.1 (by linarith)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (exp_pos _).le hp0)]
      calc exp (-(M.ρ * σ)) * d σ ω ^ (1 - M.γ) ≤ 1 * d σ ω ^ (1 - M.γ) :=
            mul_le_mul_of_nonneg_right he hp0
        _ ≤ K ^ (1 - M.γ) := by rw [one_mul]; exact hpK
  have hindI : IntervalIntegrable (fun σ => Zc.indicator (fun _ => (1:ℝ)) σ) volume s (s + h) :=
    (intervalIntegrable_const (c := (1:ℝ))).mono_fun'
      ((measurable_const.indicator hZm).aestronglyMeasurable)
      (ae_of_all _ fun σ => by
        dsimp only
        rw [Real.norm_eq_abs, abs_of_nonneg (indicator_nonneg (fun _ _ => zero_le_one) _)]
        exact indicator_le_self' (fun _ _ => zero_le_one) σ)
  have hgi : IntervalIntegrable (fun σ => exp (-(M.ρ * s)) * (M.y i ^ (1 - M.γ) + K ^ (1 - M.γ) *
      (Zc.indicator (fun _ => (1:ℝ)) σ + n))) volume s (s + h) :=
    ((intervalIntegrable_const.add ((hindI.add intervalIntegrable_const).const_mul _)).const_mul _)
  refine (intervalIntegral.integral_mono_ae_restrict hshl hfi hgi hpt).trans (le_of_eq ?_)
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add intervalIntegrable_const
    ((hindI.add intervalIntegrable_const).const_mul _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add hindI intervalIntegrable_const, intervalIntegral.integral_const,
    intervalIntegral.integral_const]
  have hesc : escFrac (fun τ => M.Xp t a j0 d τ ω) h s * h =
      ∫ σ in s..(s + h), Zc.indicator (fun _ => (1:ℝ)) σ := by
    unfold escFrac; rw [div_mul_cancel₀ _ hh.ne']
  simp only [smul_eq_mul, add_sub_cancel_left]
  rw [← hesc]; ring

/-- **The consumption along a path without a switch.** Over `(s, s + h]`, consumption is at least
`y_i` times the time spent at the limit: `∫ d ≥ y_i h (1 - esc)`. -/
lemma gain_path_bound {t a : ℝ} {j0 : Bool} {d : ℝ → Path → ℝ} (hd : IsPlan d) {K : ℝ}
    {ω : Path} (hg : M.GoodPathT t a j0 d K ω) {i : Bool} {s h : ℝ} (hs : 0 < s) (hh : 0 < h)
    (hshT : s + h < M.T - t) (hsi : state j0 s ω = i) (hN : njumps (s + h) ω = njumps s ω) :
    M.y i * h * (1 - escFrac (fun τ => M.Xp t a j0 d τ ω) h s) ≤ ∫ σ in s..(s + h), d σ ω := by
  set Zc : Set ℝ := {τ | M.Xp t a j0 d τ ω ≠ 0} with hZc
  have hZm : MeasurableSet Zc :=
    (measurableSet_singleton 0).compl.preimage (M.measurable_Xp_time hd ω)
  have hsub := Icc_sub_Ioo hs hshT
  have hshl : s ≤ s + h := by linarith
  have hlim : ∀ᵐ σ ∂(volume.restrict (Icc s (s + h))), M.Xp t a j0 d σ ω = 0 →
      d σ ω = M.y (state j0 σ ω) :=
    ae_restrict_of_ae_restrict_of_subset hsub hg.lim
  have hpt : ∀ᵐ σ ∂(volume.restrict (Icc s (s + h))),
      M.y i * (1 - Zc.indicator (fun _ => (1:ℝ)) σ) ≤ d σ ω := by
    filter_upwards [hlim, ae_restrict_mem measurableSet_Icc] with σ hl hσ
    by_cases hX : M.Xp t a j0 d σ ω = 0
    · have hz : Zc.indicator (fun _ => (1:ℝ)) σ = 0 :=
        indicator_of_notMem (by simp [hZc, hX]) _
      have hst : state j0 σ ω = i := by
        rw [state_const_of_njumps hg.nice j0 hs.le hh.le hN hσ, hsi]
      rw [hz, hl hX, hst]; simp
    · have hz : Zc.indicator (fun _ => (1:ℝ)) σ = 1 := indicator_of_mem hX _
      rw [hz, sub_self, mul_zero]; exact hd.nonneg σ ω
  have hindI : IntervalIntegrable (fun σ => Zc.indicator (fun _ => (1:ℝ)) σ) volume s (s + h) :=
    (intervalIntegrable_const (c := (1:ℝ))).mono_fun'
      ((measurable_const.indicator hZm).aestronglyMeasurable)
      (ae_of_all _ fun σ => by
        dsimp only
        rw [Real.norm_eq_abs, abs_of_nonneg (indicator_nonneg (fun _ _ => zero_le_one) _)]
        exact indicator_le_self' (fun _ _ => zero_le_one) σ)
  have hdI : IntervalIntegrable (fun σ => d σ ω) volume s (s + h) :=
    hg.integ.mono_set (by
      rw [uIcc_of_le hshl, uIcc_of_le (by linarith : (0:ℝ) ≤ M.T - t)]
      exact fun σ hσ => ⟨(hsub hσ).1.le, (hsub hσ).2.le⟩)
  have hgi : IntervalIntegrable (fun σ => M.y i * (1 - Zc.indicator (fun _ => (1:ℝ)) σ))
      volume s (s + h) := (intervalIntegrable_const.sub hindI).const_mul _
  refine le_trans (le_of_eq ?_) (intervalIntegral.integral_mono_ae_restrict hshl hgi hdI hpt)
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub intervalIntegrable_const
    hindI, intervalIntegral.integral_const]
  have hesc : escFrac (fun τ => M.Xp t a j0 d τ ω) h s * h =
      ∫ σ in s..(s + h), Zc.indicator (fun _ => (1:ℝ)) σ := by
    unfold escFrac; rw [div_mul_cancel₀ _ hh.ne']
  simp only [smul_eq_mul, add_sub_cancel_left, mul_one]
  rw [← hesc]; ring

/-- **Wealth gained by the deviation** at `s + h`, on a path of `A`. -/
lemma dev_wealth_incr {t a : ℝ} {j0 : Bool} {d : ℝ → Path → ℝ} (hd : IsPlan d) {s h ε : ℝ}
    (hs : 0 ≤ s) (hh : 0 < h) {A : Set Path} (hA : MeasurableSet A) {ω : Path} (hω : ω ∈ A)
    (hI : IntervalIntegrable (fun τ => d τ ω) volume 0 (s + h)) :
    wealth M.y (M.Dt t) a j0 (devPlan d s h ε A) (s + h) ω - wealth M.y (M.Dt t) a j0 d (s + h) ω =
      ε * ∫ σ in s..(s + h), exp (M.Dt t (s + h) - M.Dt t σ) * d σ ω := by
  rw [M.wealth_devPlan hd hA hI, add_sub_cancel_left]
  have hsh : 0 ≤ s + h := by linarith
  have e : ∀ τ, exp (-M.Dt t τ) * (Ioc s (s + h) ×ˢ A).indicator (fun q => ε * d q.1 q.2) (τ, ω) =
      (Ioc s (s + h)).indicator (fun τ => exp (-M.Dt t τ) * (ε * d τ ω)) τ := by
    intro τ
    by_cases hτ : τ ∈ Ioc s (s + h)
    · rw [indicator_of_mem (show (τ, ω) ∈ Ioc s (s + h) ×ˢ A from ⟨hτ, hω⟩), indicator_of_mem hτ]
    · rw [indicator_of_notMem (show (τ, ω) ∉ Ioc s (s + h) ×ˢ A from fun h' => hτ h'.1),
        indicator_of_notMem hτ, mul_zero]
  simp_rw [e]
  rw [intervalIntegral.integral_of_le hsh, setIntegral_indicator measurableSet_Ioc,
    inter_eq_right.mpr (Ioc_subset_Ioc hs le_rfl), ← intervalIntegral.integral_of_le (by linarith),
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun τ _ => ?_
  show exp (M.Dt t (s + h)) * (exp (-M.Dt t τ) * (ε * d τ ω)) =
    ε * (exp (M.Dt t (s + h) - M.Dt t τ) * d τ ω)
  rw [sub_eq_add_neg, exp_add]; ring

/-- The escape fraction at `s` along each path is measurable in the path. -/
lemma measurable_esc_at {t a : ℝ} {j0 : Bool} {d : ℝ → Path → ℝ} (hd : IsPlan d) (h s : ℝ) :
    Measurable fun ω => escFrac (fun τ => M.Xp t a j0 d τ ω) h s := by
  have h1 := M.measurable_escF (t := t) (a := a) (j0 := j0) hd.meas h
  have hmk : Measurable fun ω : Path => (s, ω) := measurable_const.prodMk measurable_id
  have h2 := h1.comp hmk
  exact h2

/-- **The gain of the deviation**: on the paths of `A` that do not switch in `(s, s + h]` and
are at most `b/2` at `s + h`, the continuation value rises by at least
`μ(b, t + s + h) ε e^{-r̂ h} y_i h (1 - esc)`. -/
lemma dev_cont_bound (habar : M.abar = 0) {t a : ℝ} {j0 : Bool} {d : ℝ → Path → ℝ}
    (ht : t ∈ Ico 0 M.T) (hd : IsPlan d) {K : ℝ} {i : Bool} {b : ℝ} (hb : 0 < b)
    {s h ε : ℝ} (hs : 0 < s) (hh : 0 < h) (hshT : s + h < M.T - t) (hε0 : 0 ≤ ε)
    (hεb : ε * exp (M.rhat * h) * (K * h) ≤ b / 2)
    {A : Set Path} (hA : MeasurableSet A)
    (hAX : ∀ ω ∈ A, M.Xp t a j0 d s ω = 0 ∧ state j0 s ω = i)
    (hgood : ∀ᵐ ω ∂(M.P j0), M.GoodPathT t a j0 d K ω)
    (hiD : Integrable (M.contVal j0 a t (s + h) (devPlan d s h ε A)) (M.P j0))
    (hid : Integrable (M.contVal j0 a t (s + h) d) (M.P j0)) :
    M.vderiv i b (t + (s + h)) * ε * exp (-(M.rhat * h)) * M.y i * h *
      ((∫ ω, (A ∩ {ω | njumps (s + h) ω = njumps s ω} ∩
          {ω | M.Xp t a j0 d (s + h) ω ≤ b / 2}).indicator (fun _ => (1:ℝ)) ω ∂(M.P j0)) -
        ∫ ω, A.indicator (fun ω => escFrac (fun τ => M.Xp t a j0 d τ ω) h s) ω ∂(M.P j0)) ≤
      ∫ ω, M.contVal j0 a t (s + h) (devPlan d s h ε A) ω ∂(M.P j0) -
        ∫ ω, M.contVal j0 a t (s + h) d ω ∂(M.P j0) := by
  have hτ' : t + (s + h) ∈ Ico 0 M.T := ⟨by linarith [ht.1], by linarith⟩
  have hτ'c : t + (s + h) ∈ Icc 0 M.T := ⟨hτ'.1, hτ'.2.le⟩
  have hsh : 0 ≤ s + h := by linarith
  have hshH : s + h ≤ M.T - t := hshT.le
  set G : Set Path := A ∩ {ω | njumps (s + h) ω = njumps s ω} ∩
    {ω | M.Xp t a j0 d (s + h) ω ≤ b / 2} with hGdef
  have hGm : MeasurableSet G := by
    refine (hA.inter ?_).inter ?_
    · exact measurableSet_eq_fun (measurable_njumps_path (s + h)) (measurable_njumps_path s)
    · exact measurableSet_le (M.measurable_Xp_at hd.meas (s + h)) measurable_const
  set esc : Path → ℝ := fun ω => escFrac (fun τ => M.Xp t a j0 d τ ω) h s with hesc
  have hescm : Measurable esc := M.measurable_esc_at hd h s
  have hesc0 : ∀ ω, 0 ≤ esc ω := fun ω => escFrac_nonneg (M.measurable_Xp_time hd ω) hh s
  have hesc1 : ∀ ω, esc ω ≤ 1 := fun ω => escFrac_le_one (M.measurable_Xp_time hd ω) hh s
  set μb := M.vderiv i b (t + (s + h)) with hμbdef
  have hμb : 0 < μb := M.vderiv_pos hτ'.1 hτ'.2 (by rw [habar]; exact hb) i
  set C := μb * ε * exp (-(M.rhat * h)) * M.y i * h with hCdef
  have hC0 : 0 ≤ C := by
    have := M.y_nonneg i; have := exp_pos (-(M.rhat * h)); rw [hCdef]; positivity
  -- the pointwise bound
  have hpt : ∀ᵐ ω ∂(M.P j0), G.indicator (fun ω => C * (1 - esc ω)) ω ≤
      M.contVal j0 a t (s + h) (devPlan d s h ε A) ω - M.contVal j0 a t (s + h) d ω := by
    filter_upwards [hgood] with ω hg
    have hI : IntervalIntegrable (fun τ => d τ ω) volume 0 (s + h) :=
      hg.integ.mono_set (by
        rw [uIcc_of_le hsh, uIcc_of_le (by linarith : (0:ℝ) ≤ M.T - t)]
        exact Icc_subset_Icc le_rfl hshH)
    have hXd0 : M.abar ≤ wealth M.y (M.Dt t) a j0 d (s + h) ω := hg.feas (s + h) ⟨hsh, hshH⟩
    have hXDd : wealth M.y (M.Dt t) a j0 d (s + h) ω ≤
        wealth M.y (M.Dt t) a j0 (devPlan d s h ε A) (s + h) ω :=
      M.wealth_le_devPlan hd hε0 hA hsh hI
    have hmono : 0 ≤ M.contVal j0 a t (s + h) (devPlan d s h ε A) ω -
        M.contVal j0 a t (s + h) d ω := by
      have := M.v_toReal_mono (i := state j0 (s + h) ω) hτ'c hXd0 hXDd
      unfold contVal; linarith
    by_cases hωG : ω ∈ G
    · rw [indicator_of_mem hωG]
      obtain ⟨⟨hωA, hN⟩, hXb⟩ := hωG
      have hN' : njumps (s + h) ω = njumps s ω := hN
      have hXb' : M.Xp t a j0 d (s + h) ω ≤ b / 2 := hXb
      obtain ⟨-, hsi⟩ := hAX ω hωA
      have hst : state j0 (s + h) ω = i := by
        rw [state_const_of_njumps hg.nice j0 hs.le hh.le hN' ⟨by linarith, le_rfl⟩, hsi]
      have hΔ := M.dev_wealth_incr (t := t) (a := a) (j0 := j0) (ε := ε) hd hs.le hh hA hωA hI
      have hshl : s ≤ s + h := by linarith
      have hdI : IntervalIntegrable (fun σ => d σ ω) volume s (s + h) :=
        hI.mono_set (by
          rw [uIcc_of_le hshl, uIcc_of_le hsh]; exact Icc_subset_Icc hs.le le_rfl)
      have hEc : ContinuousOn (fun σ => exp (M.Dt t (s + h) - M.Dt t σ)) (uIcc s (s + h)) :=
        (continuous_const.sub (M.continuous_Dt t)).rexp.continuousOn
      have hEdI : IntervalIntegrable (fun σ => exp (M.Dt t (s + h) - M.Dt t σ) * d σ ω)
          volume s (s + h) := hdI.continuousOn_mul hEc
      have hlow : exp (-(M.rhat * h)) * ∫ σ in s..(s + h), d σ ω ≤
          ∫ σ in s..(s + h), exp (M.Dt t (s + h) - M.Dt t σ) * d σ ω := by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_mono_on hshl (hdI.const_mul _) hEdI fun σ hσ =>
          mul_le_mul_of_nonneg_right (M.exp_Dt_sub_bounds hσ).1 (hd.nonneg σ ω)
      have hup : ∫ σ in s..(s + h), exp (M.Dt t (s + h) - M.Dt t σ) * d σ ω ≤
          exp (M.rhat * h) * ∫ σ in s..(s + h), d σ ω := by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_mono_on hshl hEdI (hdI.const_mul _) fun σ hσ =>
          mul_le_mul_of_nonneg_right (M.exp_Dt_sub_bounds hσ).2 (hd.nonneg σ ω)
      have hdK : ∫ σ in s..(s + h), d σ ω ≤ K * h := by
        have hb' : ∀ᵐ σ ∂(volume.restrict (Icc s (s + h))), d σ ω ≤ K :=
          ae_restrict_of_ae_restrict_of_subset (show Icc s (s + h) ⊆ Icc 0 (M.T - t) from
            fun σ hσ => ⟨by linarith [hσ.1], by linarith [hσ.2]⟩) hg.bound
        have := intervalIntegral.integral_mono_ae_restrict hshl hdI intervalIntegrable_const hb'
        rw [intervalIntegral.integral_const, smul_eq_mul] at this
        linarith
      have hgain := M.gain_path_bound hd hg hs hh hshT hsi hN'
      have hd0 : 0 ≤ ∫ σ in s..(s + h), d σ ω :=
        intervalIntegral.integral_nonneg hshl fun σ _ => hd.nonneg σ ω
      set XD := wealth M.y (M.Dt t) a j0 (devPlan d s h ε A) (s + h) ω with hXDdef
      set Xd := wealth M.y (M.Dt t) a j0 d (s + h) ω with hXddef
      have hΔlow : ε * (exp (-(M.rhat * h)) * (M.y i * h * (1 - esc ω))) ≤ XD - Xd := by
        rw [hΔ]
        refine mul_le_mul_of_nonneg_left ?_ hε0
        exact (mul_le_mul_of_nonneg_left hgain (exp_pos _).le).trans hlow
      have hΔup : XD - Xd ≤ b / 2 := by
        rw [hΔ]
        calc ε * ∫ σ in s..(s + h), exp (M.Dt t (s + h) - M.Dt t σ) * d σ ω
            ≤ ε * (exp (M.rhat * h) * ∫ σ in s..(s + h), d σ ω) :=
              mul_le_mul_of_nonneg_left hup hε0
          _ ≤ ε * (exp (M.rhat * h) * (K * h)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdK (exp_pos _).le) hε0
          _ = ε * exp (M.rhat * h) * (K * h) := by ring
          _ ≤ b / 2 := hεb
      have hXDb : XD ≤ b := by
        have : Xd ≤ b / 2 := hXb'
        linarith
      have habar0 : M.abar = 0 := habar
      rcases eq_or_lt_of_le (hXd0.trans hXDd) with hXD0 | hXDpos
      · -- no wealth at all: the deviation saved nothing
        have hXd' : Xd = M.abar := le_antisymm (hXDd.trans hXD0.symm.le) hXd0
        have hz : XD - Xd = 0 := by rw [← hXD0, hXd', sub_self]
        rw [hz] at hΔlow
        have h1 : ε * (exp (-(M.rhat * h)) * (M.y i * h * (1 - esc ω))) =
            (ε * exp (-(M.rhat * h)) * M.y i * h) * (1 - esc ω) := by ring
        have h2 : C * (1 - esc ω) = μb * ((ε * exp (-(M.rhat * h)) * M.y i * h) * (1 - esc ω)) := by
          rw [hCdef]; ring
        rw [h2]
        have : μb * ((ε * exp (-(M.rhat * h)) * M.y i * h) * (1 - esc ω)) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hμb.le (by linarith)
        linarith
      · have hXDpos' : M.abar < XD := hXDpos
        have htan := M.v_tangent (i := i) hτ' hXd0 hXDd hXDpos'
        have hanti := M.vderiv_antitone hτ'.1 hτ'.2 i (mem_Ioi.mpr hXDpos')
          (mem_Ioi.mpr (by rw [habar0]; exact hb)) hXDb
        have hΔ0 : 0 ≤ XD - Xd := sub_nonneg.mpr hXDd
        have hcv : M.contVal j0 a t (s + h) (devPlan d s h ε A) ω - M.contVal j0 a t (s + h) d ω =
            (M.v i XD (t + (s + h))).toReal - (M.v i Xd (t + (s + h))).toReal := by
          unfold contVal; rw [hst]
        rw [hcv]
        calc C * (1 - esc ω) = μb * (ε * (exp (-(M.rhat * h)) * (M.y i * h * (1 - esc ω)))) := by
              rw [hCdef]; ring
          _ ≤ μb * (XD - Xd) := mul_le_mul_of_nonneg_left hΔlow hμb.le
          _ ≤ M.vderiv i XD (t + (s + h)) * (XD - Xd) := mul_le_mul_of_nonneg_right hanti hΔ0
          _ ≤ _ := htan
    · rw [indicator_of_notMem hωG]; exact hmono
  -- integrate
  have hGi : Integrable (G.indicator fun ω => C * (1 - esc ω)) (M.P j0) := by
    refine Integrable.indicator ?_ hGm
    refine Integrable.of_bound ((measurable_const.mul (measurable_const.sub hescm)).aestronglyMeasurable) C
      (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hC0 (by linarith [hesc1 ω]))]
    nlinarith [hesc0 ω]
  rw [← integral_sub hiD hid]
  refine le_trans ?_ (integral_mono_ae hGi (hiD.sub hid) hpt)
  -- `∫ 1_G C (1 - esc) = C (ℙ(G) - E[1_G esc]) ≥ C (ℙ(G) - E[1_A esc])`
  have hGesc : Integrable (G.indicator esc) (M.P j0) :=
    (Integrable.of_bound hescm.aestronglyMeasurable 1 (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hesc0 ω)]; exact hesc1 ω)).indicator hGm
  have hAesc : Integrable (A.indicator esc) (M.P j0) :=
    (Integrable.of_bound hescm.aestronglyMeasurable 1 (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hesc0 ω)]; exact hesc1 ω)).indicator hA
  have hG1 : Integrable (G.indicator fun _ => (1:ℝ)) (M.P j0) := (integrable_const 1).indicator hGm
  have heq : ∫ ω, G.indicator (fun ω => C * (1 - esc ω)) ω ∂(M.P j0) =
      C * ((∫ ω, G.indicator (fun _ => (1:ℝ)) ω ∂(M.P j0)) - ∫ ω, G.indicator esc ω ∂(M.P j0)) := by
    rw [← integral_sub hG1 hGesc, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    by_cases hω : ω ∈ G
    · simp only [indicator_of_mem hω]; try ring
    · simp only [indicator_of_notMem hω]; try ring
  have hle : ∫ ω, G.indicator esc ω ∂(M.P j0) ≤ ∫ ω, A.indicator esc ω ∂(M.P j0) :=
    integral_mono hGesc hAesc (fun ω => indicator_le_indicator_of_subset
      (show G ⊆ A from fun ω hω => hω.1.1) hesc0 ω)
  rw [heq]
  have : C * ((∫ ω, G.indicator (fun _ => (1:ℝ)) ω ∂(M.P j0)) - ∫ ω, A.indicator esc ω ∂(M.P j0)) ≤
      C * ((∫ ω, G.indicator (fun _ => (1:ℝ)) ω ∂(M.P j0)) - ∫ ω, G.indicator esc ω ∂(M.P j0)) :=
    mul_le_mul_of_nonneg_left (by linarith) hC0
  rw [hCdef] at this ⊢
  exact this

/-- **The estimate of the deviation.** Dividing the dynamic programming comparison by `ε h`:
`e^{-ρ(s+h)} μ(b, t+s+h) e^{-r̂h} y_i (ℙ(G) - E[1_A esc]) ≤
  (1 - ε)^{-γ} e^{-ρs} (y_i^{1-γ} ℙ(A) + K^{1-γ} (E[1_A esc] + ℙ(A, switch in (s, s+h])))`. -/
theorem dev_estimate (habar : M.abar = 0) (hγ1 : M.γ ≤ 1) {t a : ℝ} {j0 : Bool}
    {d : ℝ → Path → ℝ} (ht : t ∈ Ico 0 M.T) (ha : 0 ≤ a) (hd : IsPlan d)
    (hdf : M.Feasible t a j0 d) (hdo : M.obj t a j0 d = M.v j0 a t) {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ᵐ p ∂(M.meas j0 (M.T - t)), d p.1 p.2 ≤ K) {i : Bool} {b : ℝ} (hb : 0 < b)
    {s h ε : ℝ} (hs : 0 < s) (hh : 0 < h) (hshT : s + h < M.T - t) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hεb : ε * exp (M.rhat * h) * (K * h) ≤ b / 2) {A : Set Path} (hA : MeasurableSet A)
    (hAh : HistUpTo s A) (hAX : ∀ ω ∈ A, M.Xp t a j0 d s ω = 0 ∧ state j0 s ω = i) :
    exp (-(M.ρ * (s + h))) * M.vderiv i b (t + (s + h)) * exp (-(M.rhat * h)) * M.y i *
      ((∫ ω, (A ∩ {ω | njumps (s + h) ω = njumps s ω} ∩
          {ω | M.Xp t a j0 d (s + h) ω ≤ b / 2}).indicator (fun _ => (1:ℝ)) ω ∂(M.P j0)) -
        ∫ ω, A.indicator (fun ω => escFrac (fun τ => M.Xp t a j0 d τ ω) h s) ω ∂(M.P j0)) ≤
      (1 - ε) ^ (-M.γ) * exp (-(M.ρ * s)) *
        (M.y i ^ (1 - M.γ) * ∫ ω, A.indicator (fun _ => (1:ℝ)) ω ∂(M.P j0) +
          K ^ (1 - M.γ) * ((∫ ω, A.indicator
            (fun ω => escFrac (fun τ => M.Xp t a j0 d τ ω) h s) ω ∂(M.P j0)) +
            ∫ ω, A.indicator (fun ω => if njumps (s + h) ω = njumps s ω then (0:ℝ) else 1) ω
              ∂(M.P j0))) := by
  have hshT' : t + (s + h) ≤ M.T := by linarith
  obtain ⟨hiD, hid, hcD, hcd, hdpp⟩ := M.dppRhs_dev_le ht (by rw [habar]; exact ha) hd hdf hdo
    hγ1 hs.le hh hshT' hε0.le hε1 hA hAh
  have hgood := M.ae_goodPathT habar ht.2.le hd hdf hK
  have hKs : ∀ᵐ p ∂(M.meas j0 (s + h)), d p.1 p.2 ≤ K := by
    rw [M.meas_eq_restrict j0 hshT.le]; exact ae_restrict_of_ae hK
  have hrun := M.dev_run_bound hd hs.le hh hε0.le hε1 hA hγ1 hK0 hKs hiD hid
  have hcont := M.dev_cont_bound habar ht hd hb hs hh hshT hε0.le hεb hA hAX hgood hcD hcd
  have hdpp' : exp (-(M.ρ * (s + h))) * ((∫ ω, M.contVal j0 a t (s + h) (devPlan d s h ε A) ω
      ∂(M.P j0)) - ∫ ω, M.contVal j0 a t (s + h) d ω ∂(M.P j0)) ≤
      (∫ p, M.run d p ∂(M.meas j0 (s + h))) -
        ∫ p, M.run (devPlan d s h ε A) p ∂(M.meas j0 (s + h)) := by
    unfold dppRhs at hdpp; linarith
  -- the cost along paths, integrated
  set esc : Path → ℝ := fun ω => escFrac (fun τ => M.Xp t a j0 d τ ω) h s with hesc
  set nsw : Path → ℝ := fun ω => if njumps (s + h) ω = njumps s ω then (0:ℝ) else 1 with hnsw
  have hescm : Measurable esc := M.measurable_esc_at hd h s
  have hnswm : Measurable nsw := Measurable.ite
    (measurableSet_eq_fun (measurable_njumps_path (s + h)) (measurable_njumps_path s))
    measurable_const measurable_const
  have hesc0 : ∀ ω, 0 ≤ esc ω := fun ω => escFrac_nonneg (M.measurable_Xp_time hd ω) hh s
  have hesc1 : ∀ ω, esc ω ≤ 1 := fun ω => escFrac_le_one (M.measurable_Xp_time hd ω) hh s
  have hnsw0 : ∀ ω, 0 ≤ nsw ω := fun ω => by rw [hnsw]; dsimp only; split_ifs <;> norm_num
  have hnsw1 : ∀ ω, nsw ω ≤ 1 := fun ω => by rw [hnsw]; dsimp only; split_ifs <;> norm_num
  have hy0 : 0 ≤ M.y i ^ (1 - M.γ) := rpow_nonneg (M.y_nonneg i) _
  have hK1 : 0 ≤ K ^ (1 - M.γ) := rpow_nonneg hK0 _
  set gfun : Path → ℝ := fun ω => exp (-(M.ρ * s)) * h *
    (M.y i ^ (1 - M.γ) + K ^ (1 - M.γ) * (esc ω + nsw ω)) with hgfun
  have hgm : Measurable gfun :=
    measurable_const.mul (measurable_const.add (measurable_const.mul (hescm.add hnswm)))
  have hgb : ∀ ω, ‖gfun ω‖ ≤ exp (-(M.ρ * s)) * h * (M.y i ^ (1 - M.γ) + K ^ (1 - M.γ) * 2) := by
    intro ω
    have h1 := hesc0 ω; have h2 := hesc1 ω; have h3 := hnsw0 ω; have h4 := hnsw1 ω
    have he := exp_pos (-(M.ρ * s))
    rw [Real.norm_eq_abs, abs_of_nonneg (by rw [hgfun]; positivity)]
    rw [hgfun]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have : K ^ (1 - M.γ) * (esc ω + nsw ω) ≤ K ^ (1 - M.γ) * 2 :=
      mul_le_mul_of_nonneg_left (by linarith) hK1
    linarith
  have hgi : Integrable (A.indicator gfun) (M.P j0) :=
    (Integrable.of_bound hgm.aestronglyMeasurable _ (ae_of_all _ hgb)).indicator hA
  have hfnn : 0 ≤ᵐ[M.P j0] A.indicator (fun ω => ∫ σ in s..(s + h),
      exp (-(M.ρ * σ)) * d σ ω ^ (1 - M.γ)) :=
    ae_of_all _ fun ω => indicator_nonneg (fun ω _ => intervalIntegral.integral_nonneg
      (by linarith) fun σ _ => mul_nonneg (exp_pos _).le (rpow_nonneg (hd.nonneg _ _) _)) ω
  have hfg : A.indicator (fun ω => ∫ σ in s..(s + h), exp (-(M.ρ * σ)) * d σ ω ^ (1 - M.γ))
      ≤ᵐ[M.P j0] A.indicator gfun := by
    filter_upwards [hgood] with ω hg
    by_cases hω : ω ∈ A
    · rw [indicator_of_mem hω, indicator_of_mem hω]
      exact M.cost_path_bound hd hg hγ1 hK0 hs hh hshT (hAX ω hω).2
    · rw [indicator_of_notMem hω, indicator_of_notMem hω]
  have hcost := integral_mono_of_nonneg hfnn hgi hfg
  have hAone : Integrable (A.indicator fun _ => (1:ℝ)) (M.P j0) := (integrable_const 1).indicator hA
  have hAesc : Integrable (A.indicator esc) (M.P j0) :=
    (Integrable.of_bound hescm.aestronglyMeasurable 1 (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hesc0 ω)]; exact hesc1 ω)).indicator hA
  have hAnsw : Integrable (A.indicator nsw) (M.P j0) :=
    (Integrable.of_bound hnswm.aestronglyMeasurable 1 (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hnsw0 ω)]; exact hnsw1 ω)).indicator hA
  have hgint : ∫ ω, A.indicator gfun ω ∂(M.P j0) = exp (-(M.ρ * s)) * h *
      (M.y i ^ (1 - M.γ) * ∫ ω, A.indicator (fun _ => (1:ℝ)) ω ∂(M.P j0) +
        K ^ (1 - M.γ) * ((∫ ω, A.indicator esc ω ∂(M.P j0)) +
          ∫ ω, A.indicator nsw ω ∂(M.P j0))) := by
    have hpt : A.indicator gfun = fun ω => exp (-(M.ρ * s)) * h *
        (M.y i ^ (1 - M.γ) * A.indicator (fun _ => (1:ℝ)) ω +
          K ^ (1 - M.γ) * (A.indicator esc ω + A.indicator nsw ω)) := by
      funext ω
      by_cases hω : ω ∈ A
      · simp only [indicator_of_mem hω, hgfun]; ring
      · simp only [indicator_of_notMem hω]; ring
    have i1 : Integrable (fun ω => M.y i ^ (1 - M.γ) * A.indicator (fun _ => (1:ℝ)) ω)
        (M.P j0) := hAone.const_mul _
    have i2 : Integrable (fun ω => A.indicator esc ω + A.indicator nsw ω) (M.P j0) :=
      hAesc.add hAnsw
    have i3 : Integrable (fun ω => K ^ (1 - M.γ) * (A.indicator esc ω + A.indicator nsw ω))
        (M.P j0) := i2.const_mul _
    rw [hpt, integral_const_mul, integral_add i1 i3, integral_const_mul, integral_const_mul,
      integral_add hAesc hAnsw]
  rw [hgint] at hcost
  -- combine and divide by `ε h`
  have hεh : 0 < ε * h := mul_pos hε0 hh
  have hC : 0 ≤ ε * (1 - ε) ^ (-M.γ) := mul_nonneg hε0.le (rpow_nonneg (by linarith) _)
  have key : (ε * h) * (exp (-(M.ρ * (s + h))) * M.vderiv i b (t + (s + h)) *
      exp (-(M.rhat * h)) * M.y i *
      ((∫ ω, (A ∩ {ω | njumps (s + h) ω = njumps s ω} ∩
          {ω | M.Xp t a j0 d (s + h) ω ≤ b / 2}).indicator (fun _ => (1:ℝ)) ω ∂(M.P j0)) -
        ∫ ω, A.indicator esc ω ∂(M.P j0))) ≤
      (ε * h) * ((1 - ε) ^ (-M.γ) * exp (-(M.ρ * s)) *
        (M.y i ^ (1 - M.γ) * ∫ ω, A.indicator (fun _ => (1:ℝ)) ω ∂(M.P j0) +
          K ^ (1 - M.γ) * ((∫ ω, A.indicator esc ω ∂(M.P j0)) +
            ∫ ω, A.indicator nsw ω ∂(M.P j0)))) := by
    have e1 : (ε * h) * (exp (-(M.ρ * (s + h))) * M.vderiv i b (t + (s + h)) *
        exp (-(M.rhat * h)) * M.y i *
        ((∫ ω, (A ∩ {ω | njumps (s + h) ω = njumps s ω} ∩
            {ω | M.Xp t a j0 d (s + h) ω ≤ b / 2}).indicator (fun _ => (1:ℝ)) ω ∂(M.P j0)) -
          ∫ ω, A.indicator esc ω ∂(M.P j0))) =
        exp (-(M.ρ * (s + h))) * (M.vderiv i b (t + (s + h)) * ε * exp (-(M.rhat * h)) * M.y i * h *
        ((∫ ω, (A ∩ {ω | njumps (s + h) ω = njumps s ω} ∩
            {ω | M.Xp t a j0 d (s + h) ω ≤ b / 2}).indicator (fun _ => (1:ℝ)) ω ∂(M.P j0)) -
          ∫ ω, A.indicator esc ω ∂(M.P j0))) := by ring
    rw [e1]
    calc _ ≤ exp (-(M.ρ * (s + h))) * ((∫ ω, M.contVal j0 a t (s + h) (devPlan d s h ε A) ω
            ∂(M.P j0)) - ∫ ω, M.contVal j0 a t (s + h) d ω ∂(M.P j0)) :=
          mul_le_mul_of_nonneg_left hcont (exp_pos _).le
      _ ≤ _ := hdpp'
      _ ≤ ε * (1 - ε) ^ (-M.γ) * ∫ ω, A.indicator (fun ω => ∫ σ in s..(s + h),
            exp (-(M.ρ * σ)) * d σ ω ^ (1 - M.γ)) ω ∂(M.P j0) := hrun
      _ ≤ ε * (1 - ε) ^ (-M.γ) * (exp (-(M.ρ * s)) * h *
            (M.y i ^ (1 - M.γ) * ∫ ω, A.indicator (fun _ => (1:ℝ)) ω ∂(M.P j0) +
              K ^ (1 - M.γ) * ((∫ ω, A.indicator esc ω ∂(M.P j0)) +
                ∫ ω, A.indicator nsw ω ∂(M.P j0)))) := mul_le_mul_of_nonneg_left hcost hC
      _ = _ := by ring
  exact le_of_mul_le_mul_left key hεh

/-- **The core of the claim.** For an income state `i` and a level `b > 0`, the dates and paths
at which the household is at the limit in state `i` while `c_i(b, t + σ) < y_i` form a null
set. -/
theorem limit_bad_null (habar : M.abar = 0) (hγ1 : M.γ ≤ 1)
    (hcc : ∀ i b, 0 < b → ContinuousOn (fun τ => M.cfun i b τ) (Ico 0 M.T))
    {t a : ℝ} {j0 : Bool} (ht : t ∈ Ico 0 M.T) (ha : 0 ≤ a) {d : ℝ → Path → ℝ}
    (hd : IsPlan d) (hdf : M.Feasible t a j0 d) (hdo : M.obj t a j0 d = M.v j0 a t)
    {K : ℝ} (hK0 : 0 ≤ K) (hK : ∀ᵐ p ∂(M.meas j0 (M.T - t)), d p.1 p.2 ≤ K)
    (i : Bool) {b : ℝ} (hb : 0 < b) :
    ((volume.restrict (Ioo 0 (M.T - t))).prod (M.P j0))
      {q | q.1 ∈ Ioo 0 (M.T - t) ∧ M.Xp t a j0 d q.1 q.2 = 0 ∧ state j0 q.1 q.2 = i ∧
        M.cfunM i b (t + q.1) < M.y i} = 0 := by
  set H := M.T - t with hHdef
  have hH : 0 < H := by rw [hHdef]; linarith [ht.2]
  set μσ : Measure ℝ := volume.restrict (Ioo 0 H) with hμσ
  have : IsFiniteMeasure μσ := by
    rw [hμσ]; exact isFiniteMeasure_restrict.mpr (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
  set E : Set (ℝ × Path) := {q | q.1 ∈ Ioo 0 H ∧ M.Xp t a j0 d q.1 q.2 = 0 ∧
    state j0 q.1 q.2 = i ∧ M.cfunM i b (t + q.1) < M.y i} with hEdef
  have hEm : MeasurableSet E := by
    have h1 : MeasurableSet {q : ℝ × Path | q.1 ∈ Ioo 0 H} := measurable_fst measurableSet_Ioo
    have h2 : MeasurableSet {q : ℝ × Path | M.Xp t a j0 d q.1 q.2 = 0} :=
      measurableSet_eq_fun (M.measurable_Xp hd.meas) measurable_const
    have h3 : MeasurableSet {q : ℝ × Path | state j0 q.1 q.2 = i} :=
      (measurable_state j0) (measurableSet_singleton i)
    have hcm : Measurable fun q : ℝ × Path => M.cfunM i b (t + q.1) :=
      (M.measurable_cfunM i).comp (measurable_const.prodMk (measurable_const.add measurable_fst))
    have h4 : MeasurableSet {q : ℝ × Path | M.cfunM i b (t + q.1) < M.y i} :=
      measurableSet_lt hcm measurable_const
    exact h1.inter (h2.inter (h3.inter h4))
  by_contra hne
  -- the escape fractions along the sequence `1/(k+1)`
  have hpos : ∀ k : ℕ, (0:ℝ) < 1 / ((k:ℝ) + 1) := fun k => by positivity
  set F : ℕ → ℝ × Path → ℝ := fun k q =>
    escFrac (fun τ => M.Xp t a j0 d τ q.2) (1 / ((k:ℝ) + 1)) q.1 with hFdef
  have hFm : ∀ k, Measurable (F k) := fun k => M.measurable_escF hd.meas _
  have hF0 : ∀ k q, 0 ≤ F k q := fun k q =>
    escFrac_nonneg (M.measurable_Xp_time (t := t) (a := a) (j0 := j0) hd q.2) (hpos k) q.1
  have hF1 : ∀ k q, F k q ≤ 1 := fun k q =>
    escFrac_le_one (M.measurable_Xp_time (t := t) (a := a) (j0 := j0) hd q.2) (hpos k) q.1
  have hlim : ∀ᵐ q ∂(μσ.prod (M.P j0)), q ∈ E → Tendsto (fun k => F k q) atTop (𝓝 0) := by
    have hT := measurableSet_tendsto (l := atTop) (𝓝 (0:ℝ)) hFm
    have e : {q : ℝ × Path | q ∈ E → Tendsto (fun k => F k q) atTop (𝓝 0)} =
        Eᶜ ∪ {q | Tendsto (fun k => F k q) atTop (𝓝 0)} := by
      ext q; simp only [mem_setOf_eq, mem_union, mem_compl_iff]; tauto
    have hmeas : MeasurableSet {q : ℝ × Path | q ∈ E → Tendsto (fun k => F k q) atTop (𝓝 0)} := by
      rw [e]; exact hEm.compl.union hT
    rw [Measure.ae_prod_iff_ae_ae hmeas]
    refine (Measure.ae_ae_comm (p := fun σ ω => (σ, ω) ∈ E → Tendsto (fun k => F k (σ, ω))
      atTop (𝓝 0)) hmeas).mpr (ae_of_all _ fun ω => ?_)
    have h := ae_tendsto_escFrac (M.measurable_Xp_time (t := t) (a := a) (j0 := j0) hd ω)
    filter_upwards [ae_restrict_of_ae h] with σ hσ hE
    exact hσ hE.2.1
  obtain ⟨s, hsP, ns, hns, hΦ⟩ := exists_good_date hEm hne hFm hF0 hF1 hlim
  -- the section of `E` at `s`
  set A : Set Path := {ω | (s, ω) ∈ E} with hAdef
  obtain ⟨ω₀, hω₀⟩ : A.Nonempty := nonempty_of_measure_ne_zero hsP
  obtain ⟨hs, -, -, hcs⟩ := hω₀
  have hts : t + s ∈ Ico 0 M.T := ⟨by linarith [ht.1, hs.1], by linarith [hs.2]⟩
  have hb' : M.abar < b := by rw [habar]; exact hb
  have hcs' : M.cfun i b (t + s) < M.y i := by
    rwa [M.cfunM_eq i hb' hts] at hcs
  have hAeq : A = {ω | M.Xp t a j0 d s ω = 0 ∧ state j0 s ω = i} := by
    ext ω; simp only [hAdef, hEdef, mem_setOf_eq]; constructor
    · rintro ⟨-, h1, h2, -⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨hs, h1, h2, hcs⟩
  have hA : MeasurableSet A := measurable_prodMk_left hEm
  have hAh : HistUpTo s A := by
    intro ω ω' hn hn' hsh
    rw [hAeq]
    have e1 : M.Xp t a j0 d s ω = M.Xp t a j0 d s ω' :=
      wealth_congr M.y (M.Dt t) a j0 hd hs.1.le hn hn' hsh
    have e2 : state j0 s ω = state j0 s ω' := state_eq_of_sameHist hsh ⟨hs.1.le, le_rfl⟩ j0
    simp only [mem_setOf_eq, e1, e2]
  have hAX : ∀ ω ∈ A, M.Xp t a j0 d s ω = 0 ∧ state j0 s ω = i := fun ω hω => by
    rw [hAeq] at hω; exact hω
  -- the sequence of window lengths
  set hs_ : ℕ → ℝ := fun m => 1 / ((ns m : ℝ) + 1) with hhs_
  have hs_pos : ∀ m, 0 < hs_ m := fun m => hpos (ns m)
  have hns_top : Tendsto (fun m => (ns m : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hns.tendsto_atTop
  have hs_lim : Tendsto hs_ atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun m => mem_Ioi.mpr (hs_pos m)⟩
    have h1 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    exact h1.comp hns.tendsto_atTop
  have hs_lim0 : Tendsto hs_ atTop (𝓝 0) := tendsto_nhdsWithin_iff.mp hs_lim |>.1
  -- the quantities of the estimate
  set Φ : ℕ → ℝ := fun m => ∫ ω, A.indicator
    (fun ω => escFrac (fun τ => M.Xp t a j0 d τ ω) (hs_ m) s) ω ∂(M.P j0) with hΦdef
  have hΦ' : Tendsto Φ atTop (𝓝 0) := by
    refine hΦ.congr fun m => integral_congr_ae (ae_of_all _ fun ω => ?_)
    by_cases hω : ω ∈ A
    · rw [indicator_of_mem (show (s, ω) ∈ E from hω), indicator_of_mem hω]
    · rw [indicator_of_notMem (show (s, ω) ∉ E from hω), indicator_of_notMem hω]
  set PA : ℝ := ∫ ω, A.indicator (fun _ => (1:ℝ)) ω ∂(M.P j0) with hPAdef
  have hPA : 0 < PA := by
    rw [hPAdef, integral_indicator hA, setIntegral_const, smul_eq_mul, mul_one, measureReal_def]
    exact ENNReal.toReal_pos hsP (measure_ne_top _ _)
  set G : ℕ → Set Path := fun m => A ∩ {ω | njumps (s + hs_ m) ω = njumps s ω} ∩
    {ω | M.Xp t a j0 d (s + hs_ m) ω ≤ b / 2} with hGdef
  set PG : ℕ → ℝ := fun m => ∫ ω, (G m).indicator (fun _ => (1:ℝ)) ω ∂(M.P j0) with hPGdef
  set PN : ℕ → ℝ := fun m => ∫ ω, A.indicator
    (fun ω => if njumps (s + hs_ m) ω = njumps s ω then (0:ℝ) else 1) ω ∂(M.P j0) with hPNdef
  set μ_ : ℕ → ℝ := fun m => M.vderiv i b (t + (s + hs_ m)) with hμdef
  have hgood := M.ae_goodPathT habar ht.2.le hd hdf hK
  -- the limits
  have hGm : ∀ m, MeasurableSet (G m) := fun m => by
    refine (hA.inter ?_).inter ?_
    · exact measurableSet_eq_fun (measurable_njumps_path _) (measurable_njumps_path s)
    · exact measurableSet_le (M.measurable_Xp_at hd.meas _) measurable_const
  have hPG : Tendsto PG atTop (𝓝 PA) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ))
      (fun m => ((measurable_const.indicator (hGm m)).aestronglyMeasurable))
      (integrable_const 1) (fun m => ae_of_all _ fun ω => ?_) ?_
    · rw [Real.norm_eq_abs, abs_of_nonneg (indicator_nonneg (fun _ _ => zero_le_one) _)]
      exact indicator_le_self' (fun _ _ => zero_le_one) ω
    · filter_upwards [hgood] with ω hg
      by_cases hω : ω ∈ A
      · rw [indicator_of_mem hω]
        obtain ⟨hX0, -⟩ := hAX ω hω
        have hcont := (continuousOn_Xp (M := M) (t := t) (a := a) (j := j0) hH.le hg.integ)
        have hXt : Tendsto (fun m => M.Xp t a j0 d (s + hs_ m) ω) atTop (𝓝 0) := by
          have hsH : s ∈ Icc 0 H := ⟨hs.1.le, hs.2.le⟩
          have hcw := (hcont s hsH).tendsto
          rw [hX0] at hcw
          have hshift : Tendsto (fun m => s + hs_ m) atTop (𝓝[Icc 0 H] s) := by
            refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
            · have := hs_lim0.const_add s; rwa [add_zero] at this
            · filter_upwards [hs_lim0.eventually (gt_mem_nhds (show (0:ℝ) < H - s by
                linarith [hs.2]))] with m hm
              exact ⟨by linarith [hs_pos m, hs.1], by linarith⟩
          exact hcw.comp hshift
        have hev1 : ∀ᶠ m in atTop, njumps (s + hs_ m) ω = njumps s ω :=
          hs_lim.eventually (eventually_njumps_eq hg.nice hs.1.le)
        have hev2 : ∀ᶠ m in atTop, M.Xp t a j0 d (s + hs_ m) ω ≤ b / 2 :=
          hXt.eventually (ge_mem_nhds (by linarith : (0:ℝ) < b / 2))
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hev1, hev2] with m h1 h2
        rw [indicator_of_mem (show ω ∈ G m from ⟨⟨hω, h1⟩, h2⟩)]
      · rw [indicator_of_notMem hω]
        refine tendsto_const_nhds.congr' (Eventually.of_forall fun m => ?_)
        dsimp only
        rw [indicator_of_notMem (show ω ∉ G m from fun h' => hω h'.1.1)]
  have hPN : Tendsto PN atTop (𝓝 0) := by
    have hlim0 : (0:ℝ) = ∫ ω, (fun _ => (0:ℝ)) ω ∂(M.P j0) := by simp
    rw [hlim0]
    refine tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ)) (fun m => ?_)
      (integrable_const 1) (fun m => ae_of_all _ fun ω => ?_) ?_
    · exact (Measurable.indicator (Measurable.ite (measurableSet_eq_fun
        (measurable_njumps_path _) (measurable_njumps_path s)) measurable_const measurable_const)
        hA).aestronglyMeasurable
    · by_cases hω : ω ∈ A
      · rw [indicator_of_mem hω]; split_ifs <;> norm_num
      · rw [indicator_of_notMem hω]; norm_num
    · filter_upwards [hgood] with ω hg
      have hev1 : ∀ᶠ m in atTop, njumps (s + hs_ m) ω = njumps s ω :=
        hs_lim.eventually (eventually_njumps_eq hg.nice hs.1.le)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev1] with m h1
      try dsimp only
      by_cases hω : ω ∈ A
      · rw [indicator_of_mem hω, ite_eq_left h1]
      · rw [indicator_of_notMem hω]
  have hμ : Tendsto μ_ atTop (𝓝 (M.cfun i b (t + s) ^ (-M.γ))) := by
    have hcw := hcc i b hb (t + s) hts
    have hpos0 : 0 < M.cfun i b (t + s) := M.cfun_pos hts.1 hts.2 hb' i
    have hshift : Tendsto (fun m => t + (s + hs_ m)) atTop (𝓝[Ico 0 M.T] (t + s)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have := (hs_lim0.const_add s).const_add t; rwa [add_zero] at this
      · filter_upwards [hs_lim0.eventually (gt_mem_nhds (show (0:ℝ) < M.T - (t + s) by
          linarith [hts.2]))] with m hm
        exact ⟨by linarith [hs_pos m, hts.1], by linarith⟩
    have hc := hcw.tendsto.comp hshift
    have hc' := hc.rpow_const (p := -M.γ) (Or.inl hpos0.ne')
    refine hc'.congr' ?_
    filter_upwards [hs_lim0.eventually (gt_mem_nhds (show (0:ℝ) < M.T - (t + s) by
      linarith [hts.2]))] with m hm
    have hτ : t + (s + hs_ m) ∈ Ico 0 M.T := ⟨by linarith [hs_pos m, hts.1], by linarith⟩
    simp only [Function.comp_apply, hμdef]
    exact M.util_deriv_cfun hτ.1 hτ.2 hb' i
  -- the estimate at each step, with `ε → 0`
  have hest : ∀ᶠ m in atTop, exp (-(M.ρ * (s + hs_ m))) * μ_ m * exp (-(M.rhat * hs_ m)) *
      M.y i * (PG m - Φ m) ≤ exp (-(M.ρ * s)) *
        (M.y i ^ (1 - M.γ) * PA + K ^ (1 - M.γ) * (Φ m + PN m)) := by
    filter_upwards [hs_lim0.eventually (gt_mem_nhds (show (0:ℝ) < H - s by linarith [hs.2]))]
      with m hm
    have hshT : s + hs_ m < M.T - t := by linarith
    set ε0 : ℝ := min (1 / 2) (b / (2 * (exp (M.rhat * hs_ m) * (K * hs_ m) + 1))) with hε0def
    have hden : 0 < 2 * (exp (M.rhat * hs_ m) * (K * hs_ m) + 1) := by
      have := exp_pos (M.rhat * hs_ m); have := hs_pos m; positivity
    have hε0pos : 0 < ε0 := lt_min (by norm_num) (div_pos hb hden)
    have hbound : ∀ ε ∈ Ioc 0 ε0, exp (-(M.ρ * (s + hs_ m))) * μ_ m * exp (-(M.rhat * hs_ m)) *
        M.y i * (PG m - Φ m) ≤ (1 - ε) ^ (-M.γ) * (exp (-(M.ρ * s)) *
          (M.y i ^ (1 - M.γ) * PA + K ^ (1 - M.γ) * (Φ m + PN m))) := by
      intro ε hε
      have hε1 : ε < 1 := lt_of_le_of_lt (hε.2.trans (min_le_left _ _)) (by norm_num)
      have hεb : ε * exp (M.rhat * hs_ m) * (K * hs_ m) ≤ b / 2 := by
        have h1 : ε ≤ b / (2 * (exp (M.rhat * hs_ m) * (K * hs_ m) + 1)) :=
          hε.2.trans (min_le_right _ _)
        have hE : 0 ≤ exp (M.rhat * hs_ m) * (K * hs_ m) := by
          have := hs_pos m; positivity
        rw [le_div_iff₀ hden] at h1
        nlinarith [hε.1]
      have := M.dev_estimate habar hγ1 ht ha hd hdf hdo hK0 hK hb hs.1 (hs_pos m) hshT hε.1 hε1
        hεb hA hAh hAX
      simp only [hPGdef, hΦdef, hPAdef, hPNdef, hμdef, hGdef] at this ⊢
      linarith
    -- let `ε → 0`
    have hlimε : Tendsto (fun ε : ℝ => (1 - ε) ^ (-M.γ) * (exp (-(M.ρ * s)) *
        (M.y i ^ (1 - M.γ) * PA + K ^ (1 - M.γ) * (Φ m + PN m)))) (𝓝[>] 0)
        (𝓝 (exp (-(M.ρ * s)) * (M.y i ^ (1 - M.γ) * PA + K ^ (1 - M.γ) * (Φ m + PN m)))) := by
      have hc1 : ContinuousAt (fun x : ℝ => x ^ (-M.γ)) ((fun ε : ℝ => 1 - ε) 0) := by
        have e : (fun ε : ℝ => 1 - ε) 0 = 1 := by norm_num
        rw [e]; exact Real.continuousAt_rpow_const 1 (-M.γ) (Or.inl one_ne_zero)
      have hc2 : ContinuousAt (fun ε : ℝ => 1 - ε) 0 := (continuous_const.sub continuous_id).continuousAt
      have hc : ContinuousAt (fun ε : ℝ => (1 - ε) ^ (-M.γ)) 0 := hc1.comp hc2
      have := (hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))).mul_const
        (exp (-(M.ρ * s)) * (M.y i ^ (1 - M.γ) * PA + K ^ (1 - M.γ) * (Φ m + PN m)))
      have h1 : (1 - (0:ℝ)) ^ (-M.γ) = 1 := by rw [sub_zero, one_rpow]
      rw [h1, one_mul] at this
      exact this
    refine ge_of_tendsto hlimε ?_
    filter_upwards [Ioc_mem_nhdsGT hε0pos] with ε hε
    exact hbound ε hε
  -- pass to the limit
  have hL : Tendsto (fun m => exp (-(M.ρ * (s + hs_ m))) * μ_ m * exp (-(M.rhat * hs_ m)) *
      M.y i * (PG m - Φ m)) atTop
      (𝓝 (exp (-(M.ρ * (s + 0))) * M.cfun i b (t + s) ^ (-M.γ) * exp (-(M.rhat * 0)) *
        M.y i * (PA - 0))) := by
    have h1 : Tendsto (fun m => exp (-(M.ρ * (s + hs_ m)))) atTop (𝓝 (exp (-(M.ρ * (s + 0))))) :=
      ((continuous_exp.comp ((continuous_const.mul (continuous_const.add continuous_id)).neg)).tendsto
        0).comp hs_lim0
    have h2 : Tendsto (fun m => exp (-(M.rhat * hs_ m))) atTop (𝓝 (exp (-(M.rhat * 0)))) :=
      ((continuous_exp.comp ((continuous_const.mul continuous_id).neg)).tendsto 0).comp hs_lim0
    exact (((h1.mul hμ).mul h2).mul_const _).mul (hPG.sub hΦ')
  have hR : Tendsto (fun m => exp (-(M.ρ * s)) *
      (M.y i ^ (1 - M.γ) * PA + K ^ (1 - M.γ) * (Φ m + PN m))) atTop
      (𝓝 (exp (-(M.ρ * s)) * (M.y i ^ (1 - M.γ) * PA + K ^ (1 - M.γ) * (0 + 0)))) :=
    ((tendsto_const_nhds.add ((hΦ'.add hPN).const_mul _)).const_mul _)
  have hfin := le_of_tendsto_of_tendsto hL hR hest
  simp only [add_zero, mul_zero, sub_zero, neg_zero, exp_zero, mul_one] at hfin
  -- conclude `c_i(b, t + s) ≥ y_i`
  have he := exp_pos (-(M.ρ * s))
  have hy := M.y_pos i
  have h1 : M.cfun i b (t + s) ^ (-M.γ) * M.y i ≤ M.y i ^ (1 - M.γ) := by
    have h2 : exp (-(M.ρ * s)) * PA * (M.cfun i b (t + s) ^ (-M.γ) * M.y i) ≤
        exp (-(M.ρ * s)) * PA * M.y i ^ (1 - M.γ) := by
      have : exp (-(M.ρ * s)) * M.cfun i b (t + s) ^ (-M.γ) * M.y i * PA ≤
          exp (-(M.ρ * s)) * (M.y i ^ (1 - M.γ) * PA) := hfin
      nlinarith
    exact le_of_mul_le_mul_left h2 (mul_pos he hPA)
  have h3 : M.y i ^ (1 - M.γ) = M.y i ^ (-M.γ) * M.y i := by
    rw [show 1 - M.γ = -M.γ + 1 by ring, rpow_add_one hy.ne']
  rw [h3] at h1
  have h4 : M.cfun i b (t + s) ^ (-M.γ) ≤ M.y i ^ (-M.γ) := le_of_mul_le_mul_right h1 hy
  have hpos0 : 0 < M.cfun i b (t + s) := M.cfun_pos hts.1 hts.2 hb' i
  have h5 := (rpow_le_rpow_iff_of_neg hpos0 hy (by linarith [M.hγ])).mp h4
  linarith

/-- **At the limit, the consumption function prescribes at least income.** For an optimal plan
`d` from `(a, j₀)` at date `t` with consumption at most `K`, at almost every elapsed time `σ` at
which the household is at the limit, `y_{j(σ)} ≤ c_{j(σ)}(b, t + σ)` for every `b > 0`: a
household does not stay at the limit while saving just above it would be worth more than its
income. -/
theorem limit_foc (habar : M.abar = 0) (hγ1 : M.γ ≤ 1)
    (hcc : ∀ i b, 0 < b → ContinuousOn (fun τ => M.cfun i b τ) (Ico 0 M.T))
    {t a : ℝ} {j0 : Bool} (ht : t ∈ Ico 0 M.T) (ha : 0 ≤ a) {d : ℝ → Path → ℝ}
    (hd : IsPlan d) (hdf : M.Feasible t a j0 d) (hdo : M.obj t a j0 d = M.v j0 a t)
    {K : ℝ} (hK0 : 0 ≤ K) (hK : ∀ᵐ p ∂(M.meas j0 (M.T - t)), d p.1 p.2 ≤ K) :
    ∀ᵐ ω ∂(M.P j0), ∀ᵐ σ ∂(volume.restrict (Ioo 0 (M.T - t))),
      M.Xp t a j0 d σ ω = 0 → ∀ b, 0 < b →
        M.y (state j0 σ ω) ≤ M.cfun (state j0 σ ω) b (t + σ) := by
  set H := M.T - t with hHdef
  set E : Bool → ℚ → Set (ℝ × Path) := fun i q => {r | r.1 ∈ Ioo 0 H ∧
    M.Xp t a j0 d r.1 r.2 = 0 ∧ state j0 r.1 r.2 = i ∧ M.cfunM i q (t + r.1) < M.y i}
    with hEdef
  have hEm : ∀ i q, MeasurableSet (E i q) := by
    intro i q
    have h1 : MeasurableSet {r : ℝ × Path | r.1 ∈ Ioo 0 H} := measurable_fst measurableSet_Ioo
    have h2 : MeasurableSet {r : ℝ × Path | M.Xp t a j0 d r.1 r.2 = 0} :=
      measurableSet_eq_fun (M.measurable_Xp hd.meas) measurable_const
    have h3 : MeasurableSet {r : ℝ × Path | state j0 r.1 r.2 = i} :=
      (measurable_state j0) (measurableSet_singleton i)
    have hcm : Measurable fun r : ℝ × Path => M.cfunM i q (t + r.1) :=
      (M.measurable_cfunM i).comp (measurable_const.prodMk (measurable_const.add measurable_fst))
    have h4 : MeasurableSet {r : ℝ × Path | M.cfunM i q (t + r.1) < M.y i} :=
      measurableSet_lt hcm measurable_const
    exact h1.inter (h2.inter (h3.inter h4))
  have hnull : ∀ i (q : ℚ), 0 < (q:ℝ) →
      ((volume.restrict (Ioo 0 H)).prod (M.P j0)) (E i q) = 0 := fun i q hq =>
    M.limit_bad_null habar hγ1 hcc ht ha hd hdf hdo hK0 hK i hq
  set p : ℝ → Path → Prop := fun σ ω => ∀ i (q : ℚ), 0 < (q:ℝ) → (σ, ω) ∉ E i q with hpdef
  have hpm : MeasurableSet {r : ℝ × Path | p r.1 r.2} := by
    have e : {r : ℝ × Path | p r.1 r.2} = ⋂ i, ⋂ (q : ℚ), {r | 0 < (q:ℝ) → r ∉ E i q} := by
      ext r; simp only [hpdef, mem_setOf_eq, mem_iInter]
    rw [e]
    refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun q => ?_
    by_cases hq : 0 < (q:ℝ)
    · have e2 : {r : ℝ × Path | 0 < (q:ℝ) → r ∉ E i q} = (E i q)ᶜ := by
        ext r; simp only [mem_setOf_eq, mem_compl_iff]; tauto
      rw [e2]; exact (hEm i q).compl
    · have e2 : {r : ℝ × Path | 0 < (q:ℝ) → r ∉ E i q} = univ := by
        ext r; simp only [mem_setOf_eq, mem_univ, iff_true]; intro h; exact absurd h hq
      rw [e2]; exact MeasurableSet.univ
  have hae : ∀ᵐ r ∂((volume.restrict (Ioo 0 H)).prod (M.P j0)), p r.1 r.2 := by
    have : ∀ i (q : ℚ), ∀ᵐ r ∂((volume.restrict (Ioo 0 H)).prod (M.P j0)),
        0 < (q:ℝ) → r ∉ E i q := by
      intro i q
      by_cases hq : 0 < (q:ℝ)
      · filter_upwards [measure_eq_zero_iff_ae_notMem.mp (hnull i q hq)] with r hr _
        exact hr
      · exact ae_of_all _ fun r h => absurd h hq
    have h2 : ∀ᵐ r ∂((volume.restrict (Ioo 0 H)).prod (M.P j0)),
        ∀ i (q : ℚ), 0 < (q:ℝ) → r ∉ E i q := by
      rw [ae_all_iff]; intro i; rw [ae_all_iff]; exact this i
    filter_upwards [h2] with r hr
    exact hr
  have hae2 : ∀ᵐ σ ∂(volume.restrict (Ioo 0 H)), ∀ᵐ ω ∂(M.P j0), p σ ω :=
    (Measure.ae_prod_iff_ae_ae hpm).mp hae
  have hae3 := (Measure.ae_ae_comm (p := p) hpm).mp hae2
  filter_upwards [hae3] with ω hω
  filter_upwards [hω, ae_restrict_mem measurableSet_Ioo] with σ hσ hσI hX b hb
  by_contra hlt
  push Not at hlt
  set j := state j0 σ ω with hj
  have hτ : t + σ ∈ Ico 0 M.T := ⟨by linarith [ht.1, hσI.1], by linarith [hσI.2]⟩
  obtain ⟨q, hq0, hqb⟩ := exists_rat_btwn hb
  have hq' : M.abar < (q:ℝ) := by rw [habar]; exact hq0
  have hmono := M.cfun_monotone hτ.1 hτ.2 j (mem_Ioi.mpr hq') (mem_Ioi.mpr (by rw [habar]; exact hb))
    hqb.le
  have hcq : M.cfunM j q (t + σ) < M.y j := by
    rw [M.cfunM_eq j hq' hτ]; exact lt_of_le_of_lt hmono hlt
  exact hσ j q hq0 ⟨hσI, hX, hj.symm, hcq⟩

end Model

end MFG.Household
