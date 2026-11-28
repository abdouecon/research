import MFGExistence.Assumption2

/-!
# The household's path in Lemma 15

Facts about the path `Xp` of a household that starts from `(a, j)` at date `t` and follows a plan
`c`, and about the first elapsed time `hit δ σ₁` at which wealth is at most `δ`:
* wealth starts at `a`, is continuous on `[0, H]` along every path on which consumption is
  integrable on `[0, H]`, and is jointly measurable in the elapsed time and the path;
* `hit δ σ₁ ∈ [0, σ₁]`, wealth exceeds `δ` before it, and if wealth reaches `δ` within `[0, σ₁]`
  along a continuous path that starts above `δ`, then wealth equals `δ` at `hit δ σ₁`, which does
  not change when `σ₁` grows; `hit` is nondecreasing in `σ₁`;
* along a continuous path, reaching `δ` within `[0, σ]` has a countable description, which makes
  the event measurable jointly in `σ` and the path.
-/

namespace MFG.Household

open MeasureTheory ProbabilityTheory Set Real Filter Topology

namespace Model

variable {M : Model} {t a : ℝ} {j : Bool} {c : ℝ → Path → ℝ}

lemma Xp_zero (ω : Path) : M.Xp t a j c 0 ω = a := by
  simp [Xp, wealth, Dt]

/-- Along a path on which consumption is integrable on `[0, H]`, wealth is continuous there. -/
lemma continuousOn_Xp {H : ℝ} (hH : 0 ≤ H) {ω : Path}
    (hI : IntervalIntegrable (fun τ => c τ ω) volume 0 H) :
    ContinuousOn (fun σ => M.Xp t a j c σ ω) (Icc 0 H) := by
  have hint : IntervalIntegrable (fun τ => exp (-M.Dt t τ) * (M.y (state j τ ω) - c τ ω))
      volume 0 H :=
    M.intervalIntegrable_wealth_t (σ := H) (H := H) (t := t) (j := j) ⟨hH, le_rfl⟩ hI
  have hint' : IntegrableOn (fun τ => exp (-M.Dt t τ) * (M.y (state j τ ω) - c τ ω))
      (uIcc 0 H) volume := by
    rw [uIcc_of_le hH]; exact (intervalIntegrable_iff_integrableOn_Icc_of_le hH).mp hint
  have hprim := intervalIntegral.continuousOn_primitive_interval hint'
  rw [uIcc_of_le hH] at hprim
  have h2 : ContinuousOn (fun σ => exp (M.Dt t σ) *
      (a + ∫ τ in (0 : ℝ)..σ, exp (-M.Dt t τ) * (M.y (state j τ ω) - c τ ω))) (Icc 0 H) :=
    (M.continuous_Dt t).rexp.continuousOn.mul (continuousOn_const.add hprim)
  exact h2

/-- Wealth is jointly measurable in the elapsed time and the path. -/
lemma measurable_Xp (hc : Measurable (Function.uncurry c)) :
    Measurable fun q : ℝ × Path => M.Xp t a j c q.1 q.2 := by
  have hf : Measurable (Function.uncurry fun τ ω =>
      exp (-M.Dt t τ) * (M.y (state j τ ω) - c τ ω)) :=
    ((M.continuous_Dt t).measurable.comp measurable_fst).neg.exp.mul
      (((measurable_from_top (f := M.y)).comp (measurable_state j)).sub hc)
  have h1 := measurable_intervalIntegral_param hf
  have h2 : Measurable fun q : ℝ × Path => exp (M.Dt t q.1) *
      (a + ∫ τ in (0 : ℝ)..q.1, exp (-M.Dt t τ) * (M.y (state j τ q.2) - c τ q.2)) :=
    ((M.continuous_Dt t).measurable.comp measurable_fst).exp.mul (measurable_const.add h1)
  exact h2

lemma measurable_Xp_at (hc : Measurable (Function.uncurry c)) (σ : ℝ) :
    Measurable fun ω => M.Xp t a j c σ ω := by
  have h := M.measurable_wealth_at t a σ j hc
  exact h

/-! ## The first elapsed time at which wealth is at most `δ` -/

lemma hit_set_bdd {δ σ1 : ℝ} (hσ1 : 0 ≤ σ1) (ω : Path) :
    BddBelow ({σ ∈ Icc 0 σ1 | M.Xp t a j c σ ω ≤ δ} ∪ {σ1}) :=
  ⟨0, fun x hx => by
    rcases hx with hx | hx
    · exact hx.1.1
    · rw [mem_singleton_iff.mp hx]; exact hσ1⟩

lemma hit_mem {δ σ1 : ℝ} (hσ1 : 0 ≤ σ1) (ω : Path) : M.hit t a j c δ σ1 ω ∈ Icc 0 σ1 := by
  unfold hit
  constructor
  · refine le_csInf ⟨σ1, Or.inr rfl⟩ fun x hx => ?_
    rcases hx with hx | hx
    · exact hx.1.1
    · rw [mem_singleton_iff.mp hx]; exact hσ1
  · exact csInf_le (hit_set_bdd hσ1 ω) (Or.inr rfl)

lemma hit_of_not_reach {δ σ1 : ℝ} {ω : Path} (h : ¬ M.Reach t a j c δ σ1 ω) :
    M.hit t a j c δ σ1 ω = σ1 := by
  unfold hit
  have : {σ ∈ Icc 0 σ1 | M.Xp t a j c σ ω ≤ δ} = ∅ := by
    ext σ
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
    exact fun hσ => h ⟨σ, hσ.1, hσ.2⟩
  rw [this, empty_union, csInf_singleton]

/-- Before `hit`, wealth exceeds `δ`. -/
lemma Xp_gt_of_lt_hit {δ σ1 σ : ℝ} {ω : Path} (hσ1 : 0 ≤ σ1) (hσ0 : 0 ≤ σ)
    (hσ : σ < M.hit t a j c δ σ1 ω) : δ < M.Xp t a j c σ ω := by
  by_contra hle
  push Not at hle
  have hσ1' : σ ≤ σ1 := hσ.le.trans (hit_mem hσ1 ω).2
  have : M.hit t a j c δ σ1 ω ≤ σ :=
    csInf_le (hit_set_bdd hσ1 ω) (Or.inl ⟨⟨hσ0, hσ1'⟩, hle⟩)
  linarith

/-- If wealth reaches `δ` within `[0, σ₁]` along a continuous path, `hit` is the first such
elapsed time, and wealth is at most `δ` there. -/
lemma hit_of_reach {δ σ1 : ℝ} {ω : Path} (hσ1 : 0 ≤ σ1)
    (hcont : ContinuousOn (fun σ => M.Xp t a j c σ ω) (Icc 0 σ1))
    (hr : M.Reach t a j c δ σ1 ω) :
    M.hit t a j c δ σ1 ω = sInf {σ ∈ Icc 0 σ1 | M.Xp t a j c σ ω ≤ δ} ∧
      M.hit t a j c δ σ1 ω ∈ {σ ∈ Icc 0 σ1 | M.Xp t a j c σ ω ≤ δ} := by
  set S := {σ ∈ Icc 0 σ1 | M.Xp t a j c σ ω ≤ δ} with hS
  have hSc : IsClosed S := hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hSne : S.Nonempty := let ⟨σ, h1, h2⟩ := hr; ⟨σ, h1, h2⟩
  have hSb : BddBelow S := ⟨0, fun x hx => hx.1.1⟩
  have hmem : sInf S ∈ S := hSc.csInf_mem hSne hSb
  have heq : M.hit t a j c δ σ1 ω = sInf S := by
    unfold hit
    rw [csInf_union hSb hSne bddBelow_singleton (singleton_nonempty _), csInf_singleton,
      min_eq_left hmem.1.2]
  exact ⟨heq, heq ▸ hmem⟩

/-- If wealth starts above `δ` and reaches `δ` within `[0, σ₁]` along a continuous path, it
equals `δ` at `hit`, and `hit > 0`. -/
lemma Xp_hit_eq {δ σ1 : ℝ} {ω : Path} (hσ1 : 0 ≤ σ1) (hδa : δ < a)
    (hcont : ContinuousOn (fun σ => M.Xp t a j c σ ω) (Icc 0 σ1))
    (hr : M.Reach t a j c δ σ1 ω) :
    M.Xp t a j c (M.hit t a j c δ σ1 ω) ω = δ ∧ 0 < M.hit t a j c δ σ1 ω := by
  obtain ⟨-, hmem⟩ := hit_of_reach hσ1 hcont hr
  set θ := M.hit t a j c δ σ1 ω with hθ
  have hθ0 : 0 < θ := by
    rcases eq_or_lt_of_le hmem.1.1 with h | h
    · have := hmem.2
      rw [← h, Xp_zero] at this
      linarith
    · exact h
  refine ⟨le_antisymm hmem.2 ?_, hθ0⟩
  -- wealth exceeds `δ` on `[0, θ)`, so at `θ` it is at least `δ` by continuity
  have hcw : ContinuousWithinAt (fun σ => M.Xp t a j c σ ω) (Ico 0 θ) θ :=
    (hcont θ hmem.1).mono (fun x hx => ⟨hx.1, hx.2.le.trans hmem.1.2⟩)
  have hcl : θ ∈ closure (Ico 0 θ) := by
    rw [closure_Ico hθ0.ne]; exact ⟨hθ0.le, le_rfl⟩
  have hne : (𝓝[Ico 0 θ] θ).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hcl
  exact ge_of_tendsto hcw (eventually_nhdsWithin_of_forall fun x hx =>
    (Xp_gt_of_lt_hit hσ1 hx.1 hx.2).le)

/-- Once wealth has reached `δ` within `[0, σ₁]`, `hit` does not change when `σ₁` grows. -/
lemma hit_eq_of_reach {δ σ1 σ2 : ℝ} {ω : Path} (hσ1 : 0 ≤ σ1) (h12 : σ1 ≤ σ2)
    (hcont : ContinuousOn (fun σ => M.Xp t a j c σ ω) (Icc 0 σ2))
    (hr : M.Reach t a j c δ σ1 ω) :
    M.hit t a j c δ σ2 ω = M.hit t a j c δ σ1 ω := by
  have hσ2 : 0 ≤ σ2 := hσ1.trans h12
  have hr2 : M.Reach t a j c δ σ2 ω :=
    let ⟨σ, h1, h2⟩ := hr; ⟨σ, ⟨h1.1, h1.2.trans h12⟩, h2⟩
  obtain ⟨e1, m1⟩ := hit_of_reach hσ1 (hcont.mono (Icc_subset_Icc le_rfl h12)) hr
  obtain ⟨e2, m2⟩ := hit_of_reach hσ2 hcont hr2
  apply le_antisymm
  · -- the first hit within `[0, σ₁]` is also a hit within `[0, σ₂]`
    exact csInf_le (hit_set_bdd hσ2 ω) (Or.inl ⟨⟨m1.1.1, m1.1.2.trans h12⟩, m1.2⟩)
  · -- the first hit within `[0, σ₂]` comes no later than that within `[0, σ₁]`
    by_contra hlt
    push Not at hlt
    have h2le : M.hit t a j c δ σ2 ω ≤ σ1 := hlt.le.trans (hit_mem hσ1 ω).2
    have h12' : M.hit t a j c δ σ1 ω ≤ M.hit t a j c δ σ2 ω :=
      csInf_le (hit_set_bdd hσ1 ω) (Or.inl ⟨⟨m2.1.1, h2le⟩, m2.2⟩)
    linarith

/-- `hit` is nondecreasing in `σ₁` along a continuous path. -/
lemma hit_mono {δ σ1 σ2 : ℝ} {ω : Path} (hσ1 : 0 ≤ σ1) (h12 : σ1 ≤ σ2)
    (hcont : ContinuousOn (fun σ => M.Xp t a j c σ ω) (Icc 0 σ2)) :
    M.hit t a j c δ σ1 ω ≤ M.hit t a j c δ σ2 ω := by
  by_cases hr : M.Reach t a j c δ σ1 ω
  · rw [hit_eq_of_reach hσ1 h12 hcont hr]
  · rw [hit_of_not_reach hr]
    unfold hit
    refine le_csInf ⟨σ2, Or.inr rfl⟩ fun x hx => ?_
    rcases hx with hx | hx
    · by_contra hlt
      push Not at hlt
      exact hr ⟨x, ⟨hx.1.1, hlt.le⟩, hx.2⟩
    · rw [mem_singleton_iff.mp hx]; exact h12

/-! ## Reaching `δ`, described with countably many dates -/

/-- Along a path that is continuous on `[0, σ]`, wealth reaches `δ` within `[0, σ]` exactly when,
for every `n`, wealth is below `δ + 1/(n+1)` at some rational date of `[0, σ]`. -/
lemma reach_iff_rat {δ σ : ℝ} {ω : Path} (hσ : 0 ≤ σ)
    (hcont : ContinuousOn (fun u => M.Xp t a j c u ω) (Icc 0 σ)) :
    M.Reach t a j c δ σ ω ↔
      ∀ n : ℕ, ∃ q : ℚ, 0 ≤ (q : ℝ) ∧ (q : ℝ) ≤ σ ∧ M.Xp t a j c q ω < δ + 1 / (n + 1) := by
  constructor
  · rintro ⟨u, hu, hXu⟩ n
    have hn : (0 : ℝ) < 1 / (n + 1) := by positivity
    -- near `u`, within `[0, σ]`, wealth is below `δ + 1/(n+1)`
    have hev : ∀ᶠ x in 𝓝[Icc 0 σ] u, M.Xp t a j c x ω < δ + 1 / (n + 1) :=
      (hcont u hu).eventually (gt_mem_nhds (by linarith))
    rcases eq_or_lt_of_le hσ with h0 | hpos
    · -- `σ = 0`: the only date is `0`
      have hu0 : u = 0 := le_antisymm (le_of_le_of_eq hu.2 h0.symm) hu.1
      refine ⟨0, by simp, by simpa using hσ, ?_⟩
      have e : M.Xp t a j c ((0 : ℚ) : ℝ) ω = M.Xp t a j c u ω := by rw [hu0]; simp
      rw [e]; linarith
    · -- `σ > 0`: rational dates are dense in `[0, σ]`
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.mp hev
      -- pick a rational in `(u - ε, u + ε) ∩ (0, σ)`
      have hlo : max 0 (u - ε) < min σ (u + ε) :=
        max_lt (lt_min hpos (by linarith [hu.1])) (lt_min (by linarith [hu.2]) (by linarith))
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlo
      have hq0 : (0 : ℝ) ≤ q := (le_max_left _ _).trans hq1.le
      have hqσ : (q : ℝ) ≤ σ := hq2.le.trans (min_le_left _ _)
      refine ⟨q, hq0, hqσ, hball ⟨?_, hq0, hqσ⟩⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor
      · linarith [le_max_right 0 (u - ε)]
      · linarith [min_le_right σ (u + ε)]
  · intro h
    choose q hq0 hqσ hqX using h
    -- a limit point of the rational dates lies in `[0, σ]`, and wealth is at most `δ` there
    obtain ⟨u, hu, φ, hφ, hlim⟩ := isCompact_Icc.tendsto_subseq
      (fun n => (⟨hq0 n, hqσ n⟩ : ((q n : ℚ) : ℝ) ∈ Icc 0 σ))
    refine ⟨u, hu, ?_⟩
    have hX : Tendsto (fun n => M.Xp t a j c (q (φ n)) ω) atTop (𝓝 (M.Xp t a j c u ω)) :=
      (hcont u hu).tendsto.comp (tendsto_nhdsWithin_iff.mpr
        ⟨hlim, Eventually.of_forall fun n => ⟨hq0 _, hqσ _⟩⟩)
    have hbound : Tendsto (fun n : ℕ => δ + 1 / ((φ n : ℝ) + 1)) atTop (𝓝 δ) := by
      have h1 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have h2 := h1.comp hφ.tendsto_atTop
      simpa using (tendsto_const_nhds (x := δ)).add h2
    exact le_of_tendsto_of_tendsto' hX hbound fun n => (hqX (φ n)).le

/-- The countable description of reaching `δ` within `[0, σ]` is a measurable set of pairs
`(σ, ω)`. -/
lemma measurableSet_reach_rat (hc : Measurable (Function.uncurry c)) (δ : ℝ) :
    MeasurableSet {q : ℝ × Path | ∀ n : ℕ, ∃ r : ℚ, 0 ≤ (r : ℝ) ∧ (r : ℝ) ≤ q.1 ∧
      M.Xp t a j c r q.2 < δ + 1 / (n + 1)} := by
  have e : {q : ℝ × Path | ∀ n : ℕ, ∃ r : ℚ, 0 ≤ (r : ℝ) ∧ (r : ℝ) ≤ q.1 ∧
      M.Xp t a j c r q.2 < δ + 1 / (n + 1)} = ⋂ n : ℕ, ⋃ r : ℚ, {q : ℝ × Path | 0 ≤ (r : ℝ) ∧
        (r : ℝ) ≤ q.1 ∧ M.Xp t a j c r q.2 < δ + 1 / (n + 1)} := by
    ext q; simp only [mem_ofPred_eq, mem_iInter, mem_iUnion]
  rw [e]
  refine MeasurableSet.iInter fun n => MeasurableSet.iUnion fun r => ?_
  have h1 : MeasurableSet {q : ℝ × Path | (r : ℝ) ≤ q.1} :=
    measurableSet_le measurable_const measurable_fst
  have h2 : MeasurableSet {q : ℝ × Path | M.Xp t a j c r q.2 < δ + 1 / (n + 1)} :=
    measurableSet_lt ((measurable_Xp_at hc r).comp measurable_snd) measurable_const
  exact (MeasurableSet.const (0 ≤ (r : ℝ))).inter (h1.inter h2)

section Prelim

/-! ## Preliminaries -/

lemma Dsc_pos (σ : ℝ) (ω : Path) : 0 < M.Dsc t a j c σ ω := exp_pos _

/-- Along almost every path, consumption is integrable on `[0, T - t]`. -/
lemma ae_goodPath (hf : M.Feasible t a j c) :
    ∀ᵐ ω ∂(M.P j), IntervalIntegrable (fun τ => c τ ω) volume 0 (M.T - t) := by
  unfold Feasible FeasibleOn at hf
  filter_upwards [hf] with ω hω using hω.1

/-- Before the stopping time, the household's state lies above the limit before `T`. -/
lemma mem_Dom_of_lt_hit (habar : M.abar = 0) (ht0 : 0 ≤ t) {δ σ1 u : ℝ} {ω : Path}
    (hδ : 0 < δ) (hσ1 : σ1 ∈ Icc 0 (M.T - t)) (hu : u ∈ Ioo 0 (M.hit t a j c δ σ1 ω)) :
    (M.Xp t a j c u ω, t + u) ∈ M.Dom := by
  have hθ := hit_mem (M := M) (t := t) (a := a) (j := j) (c := c) (δ := δ) hσ1.1 ω
  refine ⟨?_, ?_, ?_⟩
  · change M.abar < M.Xp t a j c u ω
    rw [habar]
    exact hδ.trans (Xp_gt_of_lt_hit hσ1.1 hu.1.le hu.2)
  · linarith [hu.1]
  · linarith [hu.2, hθ.2, hσ1.2]

/-- Reaching `δ` within `[0, σ]` is measurable up to a null set. -/
lemma nullMeasurableSet_reach (hc : IsPlan c) (hf : M.Feasible t a j c) {δ σ : ℝ}
    (hσ : σ ∈ Icc 0 (M.T - t)) : NullMeasurableSet {ω | M.Reach t a j c δ σ ω} (M.P j) := by
  have hmeas : MeasurableSet {ω : Path | ∀ n : ℕ, ∃ q : ℚ, 0 ≤ (q : ℝ) ∧ (q : ℝ) ≤ σ ∧
      M.Xp t a j c q ω < δ + 1 / (n + 1)} :=
    (measurableSet_reach_rat (M := M) (t := t) (a := a) (j := j) hc.meas δ).preimage
      (measurable_const.prodMk measurable_id)
  refine hmeas.nullMeasurableSet.congr (Filter.eventuallyEqSet_iff.mpr ?_)
  filter_upwards [ae_goodPath hf] with ω hω
  have hH : 0 ≤ M.T - t := hσ.1.trans hσ.2
  have hcont := (continuousOn_Xp (M := M) (t := t) (a := a) (j := j) hH hω).mono
    (Icc_subset_Icc le_rfl hσ.2)
  exact (reach_iff_rat hσ.1 hcont).symm

end Prelim

end Model

end MFG.Household
