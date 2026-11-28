import MFGExistence.Deflator
import MFGExistence.Skorokhod

/-!
# The reflected plan of Step 2 of the proof of Lemma 25

Given a plan `c` that is feasible from `a + Δ`, `reflPlan` is the plan from `a` that consumes
`c` except when the household sits at the limit, where it consumes `min(c, y + r̃ a̲)`. The
regulator `ℓ` is the running maximum of the shortfall `G = g - x^Δ + Δ` at prices of the starting
date; `ellR` writes it as a supremum over rational dates, so that the plan is jointly measurable
and nonanticipating.
-/

namespace MFG.Household

open MeasureTheory ProbabilityTheory Set Real Filter Topology

/-- Joint measurability of `(σ, ω) ↦ ∫₀^σ f(τ, ω) dτ`. -/
lemma measurable_intervalIntegral_param {f : ℝ → Path → ℝ}
    (hf : Measurable (Function.uncurry f)) :
    Measurable fun p : ℝ × Path => ∫ τ in (0:ℝ)..p.1, f τ p.2 := by
  have hset : ∀ (lo hi : ℝ × Path → ℝ), Measurable lo → Measurable hi →
      Measurable fun p : ℝ × Path => ∫ τ in Ioc (lo p) (hi p), f τ p.2 := by
    intro lo hi hlo hhi
    let F : ℝ × Path → ℝ → ℝ := fun p τ => if lo p < τ ∧ τ ≤ hi p then f τ p.2 else 0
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

section Refl

variable (y : Bool → ℝ) (rr : ℝ → ℝ) (abar : ℝ) (j : Bool) (a : ℝ) (c : ℝ → Path → ℝ)

/-- Cumulative return from the starting date. -/
noncomputable def Dg (σ : ℝ) : ℝ := ∫ s in (0:ℝ)..σ, rr s

/-- Disposable income at the limit, `y + r̃ a̲`. -/
noncomputable def dispInc (σ : ℝ) (ω : Path) : ℝ := y (state j σ ω) + rr σ * abar

/-- The rate at which the shortfall grows, `e^{-D} (c - y - r̃ a̲)`. -/
noncomputable def phiR (σ : ℝ) (ω : Path) : ℝ :=
  exp (-Dg rr σ) * (c σ ω - dispInc y rr abar j σ ω)

/-- The shortfall `G = g - x^Δ + Δ = (a̲ - a) + ∫₀^σ φ` at prices of the starting date. -/
noncomputable def GR (σ : ℝ) (ω : Path) : ℝ :=
  Skorokhod.prim (abar - a) (fun τ => phiR y rr abar j c τ ω) σ

/-- The regulator, as a supremum over rational dates in `[0, σ]`. -/
noncomputable def ellR (σ : ℝ) (ω : Path) : ℝ :=
  ⨆ q : ℚ, if 0 ≤ (q : ℝ) ∧ (q : ℝ) ≤ σ then max (GR y rr abar j a c q ω) 0 else 0

/-- **The reflected plan**: consume `c`, except at the limit, where consume `min(c, y + r̃ a̲)`. -/
noncomputable def reflPlan (σ : ℝ) (ω : Path) : ℝ :=
  c σ ω - if 0 ≤ σ ∧ ellR y rr abar j a c σ ω = GR y rr abar j a c σ ω then
    max (c σ ω - dispInc y rr abar j σ ω) 0 else 0

variable {y rr abar j a c}

lemma measurable_Dg (hm : Measurable rr) {B : ℝ} (hb : ∀ s, |rr s| ≤ B) : Measurable (Dg rr) := by
  have hc : Continuous (Dg rr) := by
    unfold Dg
    exact intervalIntegral.continuous_primitive (intervalIntegrable_of_bdd hm hb) 0
  exact hc.measurable

lemma measurable_dispInc (hm : Measurable rr) :
    Measurable (Function.uncurry (dispInc y rr abar j)) := by
  have h1 : Measurable fun p : ℝ × Path => y (state j p.1 p.2) :=
    (measurable_from_top (f := y)).comp (measurable_state j)
  exact h1.add ((hm.comp measurable_fst).mul_const _)

lemma measurable_phiR (hm : Measurable rr) {B : ℝ} (hb : ∀ s, |rr s| ≤ B)
    (hc : Measurable (Function.uncurry c)) :
    Measurable (Function.uncurry (phiR y rr abar j c)) := by
  have h1 : Measurable fun p : ℝ × Path => exp (-Dg rr p.1) :=
    ((measurable_Dg hm hb).comp measurable_fst).neg.exp
  exact h1.mul (hc.sub (measurable_dispInc hm))

lemma measurable_GR (hm : Measurable rr) {B : ℝ} (hb : ∀ s, |rr s| ≤ B)
    (hc : Measurable (Function.uncurry c)) :
    Measurable (Function.uncurry (GR y rr abar j a c)) := by
  unfold GR Skorokhod.prim
  exact measurable_const.add (measurable_intervalIntegral_param (measurable_phiR hm hb hc))

lemma measurable_ellR (hm : Measurable rr) {B : ℝ} (hb : ∀ s, |rr s| ≤ B)
    (hc : Measurable (Function.uncurry c)) :
    Measurable (Function.uncurry (ellR y rr abar j a c)) := by
  unfold ellR
  refine Measurable.iSup fun q => Measurable.ite ?_ ?_ measurable_const
  · exact (MeasurableSet.const (0 ≤ (q : ℝ))).inter
      (measurableSet_le (measurable_const (a := (q : ℝ))) measurable_fst)
  · have hG := measurable_GR (y := y) (abar := abar) (j := j) (a := a) hm hb hc
    have hq : Measurable fun p : ℝ × Path => ((q : ℝ), p.2) :=
      (measurable_const (a := (q : ℝ))).prodMk measurable_snd
    have := hG.comp hq
    exact this.max (measurable_const : Measurable fun _ : ℝ × Path => (0:ℝ))

/-- Two paths with the same history up to `σ` have the same income state at every date of
`[0, σ]`. -/
lemma state_eq_of_sameHist {σ τ : ℝ} {ω ω' : Path} (h : SameHist σ ω ω') (hτ : τ ∈ Icc 0 σ)
    (i : Bool) : state i τ ω = state i τ ω' := by
  unfold state; rw [h τ hτ]

lemma sameHist_mono {σ τ : ℝ} {ω ω' : Path} (h : SameHist σ ω ω') (hτ : τ ≤ σ) :
    SameHist τ ω ω' := fun s hs => h s ⟨hs.1, le_trans hs.2 hτ⟩

lemma dispInc_adapted {σ : ℝ} {ω ω' : Path} (h : SameHist σ ω ω') (hσ : 0 ≤ σ) :
    dispInc y rr abar j σ ω = dispInc y rr abar j σ ω' := by
  unfold dispInc; rw [state_eq_of_sameHist h ⟨hσ, le_rfl⟩]

lemma GR_adapted (hc : IsPlan c) {σ : ℝ} (hσ : 0 ≤ σ) {ω ω' : Path} (hn : Nice ω)
    (hn' : Nice ω') (h : SameHist σ ω ω') :
    GR y rr abar j a c σ ω = GR y rr abar j a c σ ω' := by
  unfold GR Skorokhod.prim
  congr 1
  refine intervalIntegral.integral_congr fun τ hτ => ?_
  rw [uIcc_of_le hσ] at hτ
  have h' := sameHist_mono h hτ.2
  unfold phiR
  rw [hc.adapted τ hτ.1 ω ω' hn hn' h', dispInc_adapted h' hτ.1]

lemma ellR_adapted (hc : IsPlan c) {σ : ℝ} {ω ω' : Path} (hn : Nice ω) (hn' : Nice ω')
    (h : SameHist σ ω ω') :
    ellR y rr abar j a c σ ω = ellR y rr abar j a c σ ω' := by
  unfold ellR
  congr 1; funext q
  split_ifs with hq
  · rw [GR_adapted hc hq.1 hn hn' (sameHist_mono h hq.2)]
  · rfl

/-- The reflected plan is a plan. -/
theorem isPlan_reflPlan (hm : Measurable rr) {B : ℝ} (hb : ∀ s, |rr s| ≤ B)
    (hpos : ∀ s i, 0 ≤ y i + rr s * abar) (hc : IsPlan c) :
    IsPlan (reflPlan y rr abar j a c) := by
  refine ⟨?_, fun σ ω => ?_, fun σ hσ ω ω' hn hn' h => ?_⟩
  · unfold reflPlan
    refine hc.meas.sub (Measurable.ite ?_ ((hc.meas.sub (measurable_dispInc hm)).max
      measurable_const) measurable_const)
    exact (measurableSet_le measurable_const measurable_fst).inter
      (measurableSet_eq_fun (measurable_ellR hm hb hc.meas) (measurable_GR hm hb hc.meas))
  · unfold reflPlan
    split_ifs
    · have := hc.nonneg σ ω
      have := hpos σ (state j σ ω)
      unfold dispInc
      rcases le_total (c σ ω - (y (state j σ ω) + rr σ * abar)) 0 with h' | h'
      · rw [max_eq_right h']; linarith
      · rw [max_eq_left h']; linarith
    · simpa using hc.nonneg σ ω
  · unfold reflPlan
    rw [hc.adapted σ hσ ω ω' hn hn' h, ellR_adapted hc hn hn' h, GR_adapted hc hσ hn hn' h,
      dispInc_adapted h hσ]

/-! ### Pathwise properties -/

lemma exists_rat_near {σ τ δ : ℝ} (hσ : 0 < σ) (hτ : τ ∈ Icc 0 σ) (hδ : 0 < δ) :
    ∃ q : ℚ, (q : ℝ) ∈ Icc 0 σ ∧ |(q : ℝ) - τ| < δ := by
  have hlt : max (τ - δ) 0 < min (τ + δ) σ := by
    rcases lt_or_eq_of_le hτ.2 with h | h
    · exact max_lt (lt_min (by linarith) (by linarith)) (lt_min (by linarith [hτ.1]) hσ)
    · subst h
      exact max_lt (lt_min (by linarith) (by linarith)) (lt_min (by linarith) hσ)
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt
  refine ⟨q, ⟨le_trans (le_max_right _ _) hq1.le, le_trans hq2.le (min_le_right _ _)⟩, ?_⟩
  rw [abs_lt]
  constructor
  · linarith [le_max_left (τ - δ) 0]
  · linarith [min_le_left (τ + δ) σ]

/-- On a path along which the shortfall is continuous, the rational supremum is the running
maximum. -/
lemma ellR_eq_runMax {S σ : ℝ} {ω : Path}
    (hG : ContinuousOn (fun τ => GR y rr abar j a c τ ω) (Icc 0 S)) (hσ : σ ∈ Icc 0 S) :
    ellR y rr abar j a c σ ω = Skorokhod.runMax (fun τ => GR y rr abar j a c τ ω) σ := by
  set G := fun τ => GR y rr abar j a c τ ω with hGdef
  have hterm : ∀ q : ℚ, (if 0 ≤ (q : ℝ) ∧ (q : ℝ) ≤ σ then max (G q) 0 else 0) ≤
      Skorokhod.runMax G σ := by
    intro q
    split_ifs with hq
    · exact Skorokhod.le_runMax hG hσ.2 hq
    · exact Skorokhod.runMax_nonneg hG hσ.1 hσ.2
  have hbdd : BddAbove (Set.range fun q : ℚ =>
      if 0 ≤ (q : ℝ) ∧ (q : ℝ) ≤ σ then max (G q) 0 else 0) :=
    ⟨_, by rintro _ ⟨q, rfl⟩; exact hterm q⟩
  apply le_antisymm
  · exact ciSup_le hterm
  · refine Skorokhod.runMax_le hσ.1 fun τ hτ => ?_
    rcases eq_or_lt_of_le hσ.1 with h0 | hpos
    · -- `σ = 0`
      subst h0
      have hτ0 : τ = 0 := le_antisymm hτ.2 hτ.1
      have := le_ciSup hbdd (0 : ℚ)
      simp only [Rat.cast_zero, le_refl, and_self, ite_true] at this
      rw [hτ0]; exact this
    · -- approximate `τ` by rational dates in `[0, σ]`
      have hcont : ContinuousWithinAt (fun s => max (G s) 0) (Icc 0 σ) τ :=
        ((hG.mono (Icc_subset_Icc le_rfl hσ.2)).sup continuousOn_const) τ hτ
      have hseq : ∀ n : ℕ, ∃ q : ℚ, (q : ℝ) ∈ Icc 0 σ ∧ |(q : ℝ) - τ| < 1 / (n + 1) :=
        fun n => exists_rat_near hpos hτ (by positivity)
      choose qs hqs using hseq
      have htend : Tendsto (fun n => (qs n : ℝ)) atTop (𝓝[Icc 0 σ] τ) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n => (hqs n).1⟩
        rw [Metric.tendsto_atTop]
        intro ε hε
        obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
        refine ⟨N, fun n hn => ?_⟩
        rw [Real.dist_eq]
        refine lt_of_lt_of_le (hqs n).2 (le_trans ?_ hN.le)
        exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hn)
      refine le_of_tendsto (hcont.tendsto.comp htend) (Eventually.of_forall fun n => ?_)
      have := le_ciSup hbdd (qs n)
      simp only [(hqs n).1.1, (hqs n).1.2, and_self, ite_true] at this
      exact this

lemma intervalIntegrable_dispInc (hm : Measurable rr) {B : ℝ} (hb : ∀ s, |rr s| ≤ B) (ω : Path)
    (s t : ℝ) : IntervalIntegrable (fun τ => dispInc y rr abar j τ ω) volume s t := by
  have hy : IntervalIntegrable (fun τ => y (state j τ ω)) volume s t := by
    refine (intervalIntegrable_const (c := |y true| + |y false|)).mono_fun
      ((measurable_from_top (f := y)).comp (measurable_state_time j ω)).aestronglyMeasurable
      (ae_of_all _ fun τ => ?_)
    simp only [Real.norm_eq_abs]
    rw [abs_of_nonneg (by positivity : (0:ℝ) ≤ |y true| + |y false|)]
    cases state j τ ω <;> simp
  exact hy.add ((intervalIntegrable_of_bdd hm hb s t).mul_const abar)

lemma continuous_expDg (hm : Measurable rr) {B : ℝ} (hb : ∀ s, |rr s| ≤ B) :
    Continuous fun τ => exp (-Dg rr τ) := by
  have : Continuous (Dg rr) := by
    unfold Dg; exact intervalIntegral.continuous_primitive (intervalIntegrable_of_bdd hm hb) 0
  exact this.neg.rexp

lemma intervalIntegrable_phiR (hm : Measurable rr) {B : ℝ} (hb : ∀ s, |rr s| ≤ B) {ω : Path}
    {S : ℝ} (hcI : IntervalIntegrable (fun τ => c τ ω) volume 0 S) :
    IntervalIntegrable (fun τ => phiR y rr abar j c τ ω) volume 0 S := by
  unfold phiR
  exact (hcI.sub (intervalIntegrable_dispInc hm hb ω 0 S)).continuousOn_mul
    (continuous_expDg hm hb).continuousOn

/-- **The consumption cut.** Along a path with integrable consumption, the deflated consumption
given up by the reflected plan on `[0, σ]` equals the regulator. -/
theorem integral_cut_eq (hm : Measurable rr) {B : ℝ} (hb : ∀ s, |rr s| ≤ B) {ω : Path} {S : ℝ}
    (hS : 0 ≤ S) (ha : abar ≤ a) (hcI : IntervalIntegrable (fun τ => c τ ω) volume 0 S)
    {σ : ℝ} (hσ : σ ∈ Icc 0 S) :
    ∫ τ in (0:ℝ)..σ, exp (-Dg rr τ) * (c τ ω - reflPlan y rr abar j a c τ ω) =
      ellR y rr abar j a c σ ω := by
  have hφ := intervalIntegrable_phiR (y := y) (abar := abar) (j := j) hm hb hcI
  have hG : ContinuousOn (fun τ => GR y rr abar j a c τ ω) (Icc 0 S) :=
    Skorokhod.continuousOn_prim hφ
  rw [ellR_eq_runMax hG hσ]
  have hid := Skorokhod.runMax_eq_integral (G0 := abar - a) hφ hS (by linarith) hσ
  rw [show (fun τ => GR y rr abar j a c τ ω) =
    Skorokhod.prim (abar - a) (fun τ => phiR y rr abar j c τ ω) from rfl, hid]
  refine intervalIntegral.integral_congr fun τ hτ => ?_
  rw [uIcc_of_le hσ.1] at hτ
  have hτS : τ ∈ Icc 0 S := ⟨hτ.1, le_trans hτ.2 hσ.2⟩
  have heq : ellR y rr abar j a c τ ω =
      Skorokhod.runMax (Skorokhod.prim (abar - a) fun τ => phiR y rr abar j c τ ω) τ :=
    ellR_eq_runMax hG hτS
  simp only [reflPlan, GR, hτ.1, true_and, heq]
  split_ifs with hcase
  · simp only [phiR]
    have he := exp_pos (-Dg rr τ)
    rcases le_total (c τ ω - dispInc y rr abar j τ ω) 0 with h | h
    · rw [max_eq_right h, max_eq_right (mul_nonpos_of_nonneg_of_nonpos he.le h)]; ring
    · rw [max_eq_left h, max_eq_left (mul_nonneg he.le h)]; ring
  · simp

/-- The shortfall in terms of the wealth of the original plan from `a + Δ`. -/
lemma GR_eq_wealth (hm : Measurable rr) {B : ℝ} (hb : ∀ s, |rr s| ≤ B) {ω : Path} {S Δ : ℝ}
    (hcI : IntervalIntegrable (fun τ => c τ ω) volume 0 S) {σ : ℝ} (hσ : σ ∈ Icc 0 S) :
    GR y rr abar j a c σ ω = exp (-Dg rr σ) * abar -
      exp (-Dg rr σ) * wealth y (Dg rr) (a + Δ) j c σ ω + Δ := by
  have hcI' : IntervalIntegrable (fun τ => c τ ω) volume 0 σ :=
    hcI.mono_set (by rw [uIcc_of_le hσ.1, uIcc_of_le (le_trans hσ.1 hσ.2)];
                     exact Icc_subset_Icc le_rfl hσ.2)
  have hw := deflated_wealth_gen y (Dg rr) (a + Δ) j c σ ω
  have hE : exp (-Dg rr σ) = 1 - ∫ τ in (0:ℝ)..σ, rr τ * exp (-Dg rr τ) :=
    exp_neg_integral_eq hm hb σ
  have hdI := intervalIntegrable_dispInc (y := y) (abar := abar) (j := j) hm hb ω 0 σ
  have hEc : IntervalIntegrable (fun τ => exp (-Dg rr τ) * c τ ω) volume 0 σ :=
    hcI'.continuousOn_mul (continuous_expDg hm hb).continuousOn
  have hEy : IntervalIntegrable (fun τ => exp (-Dg rr τ) * y (state j τ ω)) volume 0 σ := by
    have : IntervalIntegrable (fun τ => y (state j τ ω)) volume 0 σ := by
      have h1 := hdI.sub ((intervalIntegrable_of_bdd hm hb 0 σ).mul_const abar)
      exact h1.congr fun τ _ => by simp [dispInc]
    exact this.continuousOn_mul (continuous_expDg hm hb).continuousOn
  have hEr : IntervalIntegrable (fun τ => rr τ * exp (-Dg rr τ)) volume 0 σ :=
    (intervalIntegrable_of_bdd hm hb 0 σ).mul_continuousOn (continuous_expDg hm hb).continuousOn
  unfold GR Skorokhod.prim phiR dispInc
  have e1 : ∫ τ in (0:ℝ)..σ, exp (-Dg rr τ) * (c τ ω - (y (state j τ ω) + rr τ * abar)) =
      (∫ τ in (0:ℝ)..σ, exp (-Dg rr τ) * c τ ω) -
        (∫ τ in (0:ℝ)..σ, exp (-Dg rr τ) * y (state j τ ω)) -
        abar * ∫ τ in (0:ℝ)..σ, rr τ * exp (-Dg rr τ) := by
    rw [← intervalIntegral.integral_sub hEc hEy, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub (hEc.sub hEy) (hEr.const_mul abar)]
    congr 1; funext τ; ring
  have e2 : ∫ τ in (0:ℝ)..σ, exp (-Dg rr τ) * (y (state j τ ω) - c τ ω) =
      (∫ τ in (0:ℝ)..σ, exp (-Dg rr τ) * y (state j τ ω)) -
        ∫ τ in (0:ℝ)..σ, exp (-Dg rr τ) * c τ ω := by
    rw [← intervalIntegral.integral_sub hEy hEc]; congr 1; funext τ; ring
  rw [e1]
  rw [e2] at hw
  have hpos := exp_pos (-Dg rr σ)
  have hw' : exp (-Dg rr σ) * wealth y (Dg rr) (a + Δ) j c σ ω =
      a + Δ + ((∫ τ in (0:ℝ)..σ, exp (-Dg rr τ) * y (state j τ ω)) -
        ∫ τ in (0:ℝ)..σ, exp (-Dg rr τ) * c τ ω) := hw
  rw [hw']
  have : abar * ∫ τ in (0:ℝ)..σ, rr τ * exp (-Dg rr τ) = abar - exp (-Dg rr σ) * abar := by
    rw [show ∫ τ in (0:ℝ)..σ, rr τ * exp (-Dg rr τ) = 1 - exp (-Dg rr σ) by linarith]; ring
  linarith

lemma intervalIntegrable_reflPlan (hm : Measurable rr) {B : ℝ} (hb : ∀ s, |rr s| ≤ B)
    (hpos : ∀ s i, 0 ≤ y i + rr s * abar) (hc : IsPlan c) {ω : Path} {S : ℝ}
    (hcI : IntervalIntegrable (fun τ => c τ ω) volume 0 S) :
    IntervalIntegrable (fun τ => reflPlan y rr abar j a c τ ω) volume 0 S := by
  have hP := isPlan_reflPlan (j := j) (a := a) hm hb hpos hc
  refine hcI.mono_fun (hP.meas.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
    (ae_of_all _ fun τ => ?_)
  simp only [Real.norm_eq_abs]
  rw [abs_of_nonneg (hP.nonneg τ ω), abs_of_nonneg (hc.nonneg τ ω)]
  unfold reflPlan
  split_ifs
  · have := le_max_right (c τ ω - dispInc y rr abar j τ ω) 0; linarith
  · linarith

/-- **Wealth of the reflected plan**, at prices of the starting date:
`x̃ = x^Δ - Δ + ℓ`. -/
theorem wealth_reflPlan (hm : Measurable rr) {B : ℝ} (hb : ∀ s, |rr s| ≤ B)
    (hpos : ∀ s i, 0 ≤ y i + rr s * abar) (hc : IsPlan c) {ω : Path} {S Δ : ℝ} (hS : 0 ≤ S)
    (ha : abar ≤ a) (hcI : IntervalIntegrable (fun τ => c τ ω) volume 0 S) {σ : ℝ}
    (hσ : σ ∈ Icc 0 S) :
    exp (-Dg rr σ) * wealth y (Dg rr) a j (reflPlan y rr abar j a c) σ ω =
      exp (-Dg rr σ) * wealth y (Dg rr) (a + Δ) j c σ ω - Δ + ellR y rr abar j a c σ ω := by
  have hsub : uIcc 0 σ ⊆ uIcc 0 S := by
    rw [uIcc_of_le hσ.1, uIcc_of_le hS]; exact Icc_subset_Icc le_rfl hσ.2
  have hcI' := hcI.mono_set hsub
  have hrI := (intervalIntegrable_reflPlan (j := j) (a := a) hm hb hpos hc hcI).mono_set hsub
  have hE := (continuous_expDg hm hb).continuousOn (s := uIcc 0 σ)
  have hdI := intervalIntegrable_dispInc (y := y) (abar := abar) (j := j) hm hb ω 0 σ
  have hy : IntervalIntegrable (fun τ => y (state j τ ω)) volume 0 σ := by
    have h1 := hdI.sub ((intervalIntegrable_of_bdd hm hb 0 σ).mul_const abar)
    exact h1.congr fun τ _ => by simp [dispInc]
  have hcut := integral_cut_eq (y := y) (abar := abar) (j := j) (a := a) hm hb hS ha hcI hσ
  rw [deflated_wealth_gen, deflated_wealth_gen]
  have e1 : ∫ τ in (0:ℝ)..σ, exp (-Dg rr τ) * (y (state j τ ω) - reflPlan y rr abar j a c τ ω) =
      (∫ τ in (0:ℝ)..σ, exp (-Dg rr τ) * (y (state j τ ω) - c τ ω)) +
        ∫ τ in (0:ℝ)..σ, exp (-Dg rr τ) * (c τ ω - reflPlan y rr abar j a c τ ω) := by
    rw [← intervalIntegral.integral_add ((hy.sub hcI').continuousOn_mul hE)
      ((hcI'.sub hrI).continuousOn_mul hE)]
    congr 1; funext τ; ring
  rw [e1, hcut]; ring

/-- **The reflected plan is feasible**: its wealth stays above the limit. -/
theorem abar_le_wealth_reflPlan (hm : Measurable rr) {B : ℝ} (hb : ∀ s, |rr s| ≤ B)
    (hpos : ∀ s i, 0 ≤ y i + rr s * abar) (hc : IsPlan c) {ω : Path} {S Δ : ℝ} (hS : 0 ≤ S)
    (ha : abar ≤ a) (hcI : IntervalIntegrable (fun τ => c τ ω) volume 0 S) {σ : ℝ}
    (hσ : σ ∈ Icc 0 S) : abar ≤ wealth y (Dg rr) a j (reflPlan y rr abar j a c) σ ω := by
  have hw := wealth_reflPlan (j := j) (Δ := Δ) hm hb hpos hc hS ha hcI hσ
  have hG := GR_eq_wealth (y := y) (abar := abar) (j := j) (a := a) (Δ := Δ) hm hb hcI hσ
  have hφ := intervalIntegrable_phiR (y := y) (abar := abar) (j := j) hm hb hcI
  have hGc : ContinuousOn (fun τ => GR y rr abar j a c τ ω) (Icc 0 S) :=
    Skorokhod.continuousOn_prim hφ
  have hge : GR y rr abar j a c σ ω ≤ ellR y rr abar j a c σ ω := by
    rw [ellR_eq_runMax hGc hσ]; exact Skorokhod.runMax_ge hGc hσ.1 hσ.2
  have hpe := exp_pos (-Dg rr σ)
  have : exp (-Dg rr σ) * abar ≤ exp (-Dg rr σ) * wealth y (Dg rr) a j (reflPlan y rr abar j a c) σ ω := by
    linarith
  exact le_of_mul_le_mul_left this hpe

/-- **The regulator is at most `Δ`** when the original plan is feasible from `a + Δ`. -/
theorem ellR_le (hm : Measurable rr) {B : ℝ} (hb : ∀ s, |rr s| ≤ B) {ω : Path} {S Δ : ℝ}
    (hΔ : 0 ≤ Δ) (hcI : IntervalIntegrable (fun τ => c τ ω) volume 0 S)
    (hfeas : ∀ σ ∈ Icc 0 S, abar ≤ wealth y (Dg rr) (a + Δ) j c σ ω) {σ : ℝ}
    (hσ : σ ∈ Icc 0 S) : ellR y rr abar j a c σ ω ≤ Δ := by
  have hφ := intervalIntegrable_phiR (y := y) (abar := abar) (j := j) hm hb hcI
  have hGc : ContinuousOn (fun τ => GR y rr abar j a c τ ω) (Icc 0 S) :=
    Skorokhod.continuousOn_prim hφ
  rw [ellR_eq_runMax hGc hσ]
  refine Skorokhod.runMax_le_of_le hσ.1 hΔ fun τ hτ => ?_
  have hτS : τ ∈ Icc 0 S := ⟨hτ.1, le_trans hτ.2 hσ.2⟩
  rw [GR_eq_wealth (Δ := Δ) hm hb hcI hτS]
  have := mul_le_mul_of_nonneg_left (hfeas τ hτS) (exp_pos (-Dg rr τ)).le
  linarith

end Refl

end MFG.Household
