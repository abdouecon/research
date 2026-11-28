import MFGExistence.Lemma15Path

/-!
# Lemma 15: the kernel `G_t` is nonnegative and nonincreasing

The proof of Lemma 15 shows that `G_t(s) = E_t[e^{-∫_t^s ξ} N(s) 1{s < τ}]` is nonincreasing in
`s` from the drift of `e^{-∫ξ} N` along the household's path, which is nonpositive, and strictly
decreasing where the drift is negative. Formally, for `0 ≤ σ ≤ σ' < T - t` (elapsed times) and
`δ ∈ (0, a)`:

* Dynkin's formula for `N` (`DynkinAt`), stopped when wealth first reaches `δ` or at `σ`, gives
  `E[e^{-∫ξ} N]` at the stopping time `= N_j(a, t) + E ∫ e^{-∫ξ} (generator of N)`;
* the generator of `N` is nonpositive above the limit (the equation for `N`), so the right side
  falls when `σ` grows (`ival_anti`);
* at the stopping time, the households whose wealth stayed above `δ` contribute
  `E[e^{-∫ξ} N(σ); X > δ on [0, σ]]` (`abovePart`), and the others contribute a nonnegative amount
  that grows with `σ`, because `N ≥ 0` (`reachPart_mono`);
* as `δ → 0`, `E[e^{-∫ξ} N(σ); X > δ on [0, σ]]` increases to `G_t(t + σ)` (monotone
  convergence).

`kernel_props` collects the result: on `[0, T - t)`, `G_t` is nonincreasing, nonnegative, at most
`N_j(a, t)`, and strictly decreasing on `[σ, σ']` when the generator is negative and the household
is alive at `σ'` with positive probability. As in the paper, this step does not use part (d) of
Assumption 2.
-/

namespace MFG.Household

open MeasureTheory ProbabilityTheory Set Real Filter Topology

namespace Model

/-- The discounted value of `f` at the stopping time `hit δ σ`. -/
noncomputable def stopVal (M : Model) (t a : ℝ) (j : Bool) (c : ℝ → Path → ℝ)
    (f : Bool → ℝ → ℝ → ℝ) (δ σ : ℝ) (ω : Path) : ℝ :=
  M.Dsc t a j c (M.hit t a j c δ σ ω) ω * M.along t a j c f (M.hit t a j c δ σ ω) ω

/-- The discounted value of `f` at `σ` on the paths along which wealth stays above `δ` on
`[0, σ]`. -/
noncomputable def abovePart (M : Model) (t a : ℝ) (j : Bool) (c : ℝ → Path → ℝ)
    (f : Bool → ℝ → ℝ → ℝ) (δ σ : ℝ) (ω : Path) : ℝ :=
  {ω | ¬ M.Reach t a j c δ σ ω}.indicator
    (fun ω => M.Dsc t a j c σ ω * M.along t a j c f σ ω) ω

/-- The integral of the discounted generator up to the stopping time `hit δ σ`. -/
noncomputable def ival (M : Model) (t a : ℝ) (j : Bool) (c : ℝ → Path → ℝ)
    (f fa ft : Bool → ℝ → ℝ → ℝ) (δ σ : ℝ) (ω : Path) : ℝ :=
  ∫ u in (0 : ℝ)..(M.hit t a j c δ σ ω), M.Dsc t a j c u ω * M.along t a j c (M.gen f fa ft) u ω

variable {M : Model} {t a : ℝ} {j : Bool} {c : ℝ → Path → ℝ}

/-! ## The stopping time and the decomposition of the stopped value -/

/-- The stopped value splits into the part along which wealth stays above `δ` and the part
along which it reaches `δ`. -/
lemma stopVal_split (δ σ : ℝ) (f : Bool → ℝ → ℝ → ℝ) (ω : Path) :
    M.stopVal t a j c f δ σ ω = M.abovePart t a j c f δ σ ω +
      {ω | M.Reach t a j c δ σ ω}.indicator (M.stopVal t a j c f δ σ) ω := by
  by_cases hr : M.Reach t a j c δ σ ω
  · have h1 : ω ∉ {ω | ¬ M.Reach t a j c δ σ ω} := fun h => h hr
    simp only [abovePart, indicator_of_notMem h1, indicator_of_mem (show ω ∈ {ω | M.Reach t a j c
      δ σ ω} from hr), zero_add]
  · have h1 : ω ∈ {ω | ¬ M.Reach t a j c δ σ ω} := hr
    simp only [abovePart, indicator_of_mem h1, indicator_of_notMem (show ω ∉ {ω | M.Reach t a j c
      δ σ ω} from hr), add_zero, stopVal, hit_of_not_reach hr]

lemma integral_stopVal_split (hc : IsPlan c) (hf : M.Feasible t a j c) {δ σ : ℝ}
    (hσ : σ ∈ Icc 0 (M.T - t)) {f : Bool → ℝ → ℝ → ℝ}
    (hint : Integrable (M.stopVal t a j c f δ σ) (M.P j)) :
    Integrable (M.abovePart t a j c f δ σ) (M.P j) ∧
      ∫ ω, M.stopVal t a j c f δ σ ω ∂(M.P j) = ∫ ω, M.abovePart t a j c f δ σ ω ∂(M.P j) +
        ∫ ω, {ω | M.Reach t a j c δ σ ω}.indicator (M.stopVal t a j c f δ σ) ω ∂(M.P j) := by
  have hind : Integrable ({ω | M.Reach t a j c δ σ ω}.indicator (M.stopVal t a j c f δ σ))
      (M.P j) := hint.indicator₀ (nullMeasurableSet_reach hc hf hσ)
  have habove : M.abovePart t a j c f δ σ = fun ω => M.stopVal t a j c f δ σ ω -
      {ω | M.Reach t a j c δ σ ω}.indicator (M.stopVal t a j c f δ σ) ω := by
    funext ω; rw [stopVal_split δ σ f ω]; ring
  have hab : Integrable (M.abovePart t a j c f δ σ) (M.P j) := by
    rw [habove]; exact hint.sub hind
  refine ⟨hab, ?_⟩
  rw [← integral_add hab hind]
  exact integral_congr_ae (ae_of_all _ fun ω => stopVal_split δ σ f ω)

/-! ## Monotone limits -/

/-- A monotone limit of nonnegative integrable functions with bounded integrals is integrable. -/
lemma integrable_of_monotone_bdd {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : ℕ → α → ℝ} {F : α → ℝ} {C : ℝ} (hf : ∀ n, Integrable (f n) μ)
    (hnn : ∀ n, 0 ≤ᵐ[μ] f n) (h_mono : ∀ᵐ x ∂μ, Monotone fun n => f n x)
    (h_tendsto : ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 (F x)))
    (hC : ∀ n, ∫ x, f n x ∂μ ≤ C) : Integrable F μ := by
  have hFm : AEStronglyMeasurable F μ :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hf n).1) h_tendsto
  have hFnn : 0 ≤ᵐ[μ] F := by
    filter_upwards [h_tendsto, hnn 0, h_mono] with x hx h0 hm
    exact ge_of_tendsto' hx fun n => h0.trans (hm (Nat.zero_le n))
  refine ⟨hFm, ?_⟩
  have hlim := lintegral_tendsto_of_tendsto_of_monotone (μ := μ)
    (f := fun n x => ENNReal.ofReal (f n x)) (F := fun x => ENNReal.ofReal (F x))
    (fun n => (hf n).1.aemeasurable.ennreal_ofReal)
    (h_mono.mono fun x hx n m hnm => ENNReal.ofReal_le_ofReal (hx hnm))
    (h_tendsto.mono fun x hx => (ENNReal.continuous_ofReal.tendsto _).comp hx)
  have hle : ∀ n, ∫⁻ x, ENNReal.ofReal (f n x) ∂μ ≤ ENNReal.ofReal C := fun n => by
    rw [← ofReal_integral_eq_lintegral_ofReal (hf n) (hnn n)]
    exact ENNReal.ofReal_le_ofReal (hC n)
  have hFle : ∫⁻ x, ENNReal.ofReal (F x) ∂μ ≤ ENNReal.ofReal C := le_of_tendsto' hlim hle
  rw [hasFiniteIntegral_iff_ofReal hFnn]
  exact lt_of_le_of_lt hFle ENNReal.ofReal_lt_top

/-- Along a path continuous on `[0, σ]` that stays above the limit there, wealth stays above some
`m > 0`. -/
lemma exists_pos_lower (habar : M.abar = 0) {σ : ℝ} {ω : Path} (hσ : 0 ≤ σ)
    (hcont : ContinuousOn (fun u => M.Xp t a j c u ω) (Icc 0 σ))
    (halive : M.Alive t a j c σ ω) : ∃ m > 0, ∀ u ∈ Icc 0 σ, m ≤ M.Xp t a j c u ω := by
  obtain ⟨u0, hu0, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hσ) hcont
  refine ⟨M.Xp t a j c u0 ω, ?_, fun u hu => hmin hu⟩
  have := halive u0 hu0
  rwa [habar] at this

/-! ## The integral of the generator up to the stopping time -/

/-- If `g ≤ 0` on `(0, θ')` and `0 ≤ θ ≤ θ'`, then `∫₀^{θ'} g ≤ ∫₀^θ g ≤ 0`. -/
lemma integral_anti_of_nonpos {g : ℝ → ℝ} {θ θ' : ℝ} (h0 : 0 ≤ θ) (hθθ' : θ ≤ θ')
    (hII : IntervalIntegrable g volume 0 θ') (hneg : ∀ u ∈ Ioo 0 θ', g u ≤ 0) :
    ∫ u in (0 : ℝ)..θ', g u ≤ ∫ u in (0 : ℝ)..θ, g u ∧ ∫ u in (0 : ℝ)..θ, g u ≤ 0 := by
  have hnonpos : ∀ {x y : ℝ}, 0 ≤ x → x ≤ y → y ≤ θ' → ∫ u in x..y, g u ≤ 0 := by
    intro x y hx hxy hy
    have h := intervalIntegral.integral_nonneg_of_ae_restrict (μ := volume) (f := fun u => -g u)
      hxy ?_
    · rw [intervalIntegral.integral_neg] at h; linarith
    · rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
      refine (ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ fun u hu => ?_)
      have := hneg u ⟨lt_of_le_of_lt hx hu.1, lt_of_lt_of_le hu.2 hy⟩
      change (0 : ℝ) ≤ -g u
      linarith
  have hθ'0 : 0 ≤ θ' := h0.trans hθθ'
  have hII1 : IntervalIntegrable g volume 0 θ :=
    hII.mono_set (by rw [uIcc_of_le h0, uIcc_of_le hθ'0]; exact Icc_subset_Icc le_rfl hθθ')
  have hII2 : IntervalIntegrable g volume θ θ' :=
    hII.mono_set (by rw [uIcc_of_le hθθ', uIcc_of_le hθ'0]; exact Icc_subset_Icc h0 le_rfl)
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hII1 hII2
  have h2 := hnonpos h0 hθθ' le_rfl
  have h3 := hnonpos le_rfl h0 hθθ'
  constructor
  · rw [← hsplit]; linarith
  · exact h3

/-- Along a path on which the discounted generator is integrable up to the later stopping time
and nonpositive above the limit before `T`, its integral up to the stopping time is nonpositive and
falls as `σ` grows. -/
lemma ival_anti (habar : M.abar = 0) (ht0 : 0 ≤ t) {f fa ft : Bool → ℝ → ℝ → ℝ}
    (hgen : ∀ i, ∀ p ∈ M.Dom, M.gen f fa ft i p.1 p.2 ≤ 0)
    {δ σ σ' : ℝ} {ω : Path} (hδ : 0 < δ) (hσ : 0 ≤ σ) (hσσ' : σ ≤ σ') (hσ' : σ' ≤ M.T - t)
    (hcont : ContinuousOn (fun u => M.Xp t a j c u ω) (Icc 0 (M.T - t)))
    (hII : IntervalIntegrable
      (fun u => M.Dsc t a j c u ω * M.along t a j c (M.gen f fa ft) u ω) volume 0
        (M.hit t a j c δ σ' ω)) :
    M.ival t a j c f fa ft δ σ' ω ≤ M.ival t a j c f fa ft δ σ ω ∧
      M.ival t a j c f fa ft δ σ ω ≤ 0 := by
  have hσ'0 : 0 ≤ σ' := hσ.trans hσσ'
  have hθm := hit_mem (M := M) (t := t) (a := a) (j := j) (c := c) (δ := δ) hσ ω
  have hθθ' : M.hit t a j c δ σ ω ≤ M.hit t a j c δ σ' ω :=
    hit_mono hσ hσσ' (hcont.mono (Icc_subset_Icc le_rfl hσ'))
  have hneg : ∀ u ∈ Ioo 0 (M.hit t a j c δ σ' ω),
      M.Dsc t a j c u ω * M.along t a j c (M.gen f fa ft) u ω ≤ 0 := fun u hu => by
    have hD := mem_Dom_of_lt_hit habar ht0 hδ ⟨hσ'0, hσ'⟩ hu
    have h1 := hgen (state j u ω) (M.Xp t a j c u ω, t + u) hD
    exact mul_nonpos_of_nonneg_of_nonpos (Dsc_pos u ω).le h1
  exact integral_anti_of_nonpos hθm.1 hθθ' hII hneg

/-! ## Bounds at a fixed `δ` -/

/-- The part of the stopped value along which wealth reaches `δ` is nonnegative and grows with the
horizon: for `0 ≤ σ ≤ σ' < T - t`, along almost every path,
`0 ≤ 1{reach δ by σ} · stopVal(σ) ≤ 1{reach δ by σ'} · stopVal(σ')`, because `f ≥ 0` at the state
where wealth first reaches `δ`, and reaching `δ` by `σ` fixes the stopping time. -/
lemma reachPart_mono (habar : M.abar = 0) (ht : t ∈ Ico 0 M.T) (hf : M.Feasible t a j c)
    {f : Bool → ℝ → ℝ → ℝ} (hfnn : ∀ i x s, M.abar < x → s ∈ Ico 0 M.T → 0 ≤ f i x s)
    {δ σ σ' : ℝ} (hδ : 0 < δ) (hδa : δ < a) (hσ : 0 ≤ σ) (hσσ' : σ ≤ σ')
    (hσ' : σ' < M.T - t) :
    ∀ᵐ ω ∂(M.P j), 0 ≤ {ω | M.Reach t a j c δ σ ω}.indicator (M.stopVal t a j c f δ σ) ω ∧
      {ω | M.Reach t a j c δ σ ω}.indicator (M.stopVal t a j c f δ σ) ω ≤
        {ω | M.Reach t a j c δ σ' ω}.indicator (M.stopVal t a j c f δ σ') ω := by
  have hH : 0 ≤ M.T - t := by linarith [ht.2]
  filter_upwards [ae_goodPath hf] with ω hω
  have hcontH := continuousOn_Xp (M := M) (t := t) (a := a) (j := j) hH hω
  -- the stopped value at a level reached by `σ₁ < T - t` is nonnegative
  have hpos : ∀ {σ1 : ℝ}, 0 ≤ σ1 → σ1 < M.T - t → M.Reach t a j c δ σ1 ω →
      0 ≤ M.stopVal t a j c f δ σ1 ω := fun {σ1} h0 h1 hr => by
    obtain ⟨hXθ, -⟩ := Xp_hit_eq h0 hδa (hcontH.mono (Icc_subset_Icc le_rfl h1.le)) hr
    have hθσ := (hit_mem (M := M) (t := t) (a := a) (j := j) (c := c) (δ := δ) h0 ω).2
    have hθ0 := (hit_mem (M := M) (t := t) (a := a) (j := j) (c := c) (δ := δ) h0 ω).1
    unfold stopVal along
    refine mul_nonneg (Dsc_pos _ ω).le (hfnn _ _ _ ?_ ⟨by linarith [ht.1], by linarith⟩)
    rw [hXθ, habar]; exact hδ
  have hσ'0 : 0 ≤ σ' := hσ.trans hσσ'
  by_cases hr : M.Reach t a j c δ σ ω
  · have hr' : M.Reach t a j c δ σ' ω :=
      let ⟨u, hu, hXu⟩ := hr; ⟨u, ⟨hu.1, hu.2.trans hσσ'⟩, hXu⟩
    have heqh : M.hit t a j c δ σ' ω = M.hit t a j c δ σ ω :=
      hit_eq_of_reach hσ hσσ' (hcontH.mono (Icc_subset_Icc le_rfl hσ'.le)) hr
    rw [indicator_of_mem (show ω ∈ {ω | M.Reach t a j c δ σ ω} from hr),
      indicator_of_mem (show ω ∈ {ω | M.Reach t a j c δ σ' ω} from hr')]
    refine ⟨hpos hσ (lt_of_le_of_lt hσσ' hσ') hr, le_of_eq ?_⟩
    unfold stopVal; rw [heqh]
  · rw [indicator_of_notMem (show ω ∉ {ω | M.Reach t a j c δ σ ω} from hr)]
    refine ⟨le_rfl, ?_⟩
    by_cases hr' : M.Reach t a j c δ σ' ω
    · rw [indicator_of_mem (show ω ∈ {ω | M.Reach t a j c δ σ' ω} from hr')]
      exact hpos hσ'0 hσ' hr'
    · rw [indicator_of_notMem (show ω ∉ {ω | M.Reach t a j c δ σ' ω} from hr')]

/-- Bounds at a fixed `δ ∈ (0, a)`, from Dynkin's formula for `f`: for `0 ≤ σ ≤ σ' < T - t`, the
part above `δ` at `σ'` is at most the part above `δ` at `σ` minus the fall of the integrated
generator from `σ` to `σ'`, the part above `δ` at `σ` is at most `f_j(a, t)`, and the integrated
generator falls. -/
lemma above_bounds (habar : M.abar = 0) (ht : t ∈ Ico 0 M.T) (hc : IsPlan c)
    (hf : M.Feasible t a j c) {f fa ft : Bool → ℝ → ℝ → ℝ}
    (hD : M.DynkinAt t a j c f fa ft)
    (hgen : ∀ i, ∀ p ∈ M.Dom, M.gen f fa ft i p.1 p.2 ≤ 0)
    (hfnn : ∀ i x s, M.abar < x → s ∈ Ico 0 M.T → 0 ≤ f i x s)
    {δ σ σ' : ℝ} (hδ : 0 < δ) (hδa : δ < a) (hσ : 0 ≤ σ) (hσσ' : σ ≤ σ')
    (hσ' : σ' < M.T - t) :
    Integrable (M.abovePart t a j c f δ σ) (M.P j) ∧
      ∫ ω, M.abovePart t a j c f δ σ' ω ∂(M.P j) ≤
        ∫ ω, M.abovePart t a j c f δ σ ω ∂(M.P j) -
          (∫ ω, M.ival t a j c f fa ft δ σ ω ∂(M.P j) -
            ∫ ω, M.ival t a j c f fa ft δ σ' ω ∂(M.P j)) ∧
      ∫ ω, M.abovePart t a j c f δ σ ω ∂(M.P j) ≤ f j a t ∧
      ∫ ω, M.ival t a j c f fa ft δ σ' ω ∂(M.P j) ≤ ∫ ω, M.ival t a j c f fa ft δ σ ω ∂(M.P j) := by
  have hH : 0 < M.T - t := by linarith [ht.2]
  have hσH : σ ∈ Ico 0 (M.T - t) := ⟨hσ, by linarith⟩
  have hσ'H : σ' ∈ Ico 0 (M.T - t) := ⟨hσ.trans hσσ', hσ'⟩
  obtain ⟨hII, hI2, hI3, heq⟩ := hD δ hδ hδa σ hσH
  obtain ⟨hII', hI2', hI3', heq'⟩ := hD δ hδ hδa σ' hσ'H
  obtain ⟨hab, hsplit⟩ := integral_stopVal_split hc hf ⟨hσH.1, hσH.2.le⟩ hI3
  obtain ⟨hab', hsplit'⟩ := integral_stopVal_split hc hf ⟨hσ'H.1, hσ'H.2.le⟩ hI3'
  have hind : Integrable ({ω | M.Reach t a j c δ σ ω}.indicator (M.stopVal t a j c f δ σ))
      (M.P j) := hI3.indicator₀ (nullMeasurableSet_reach hc hf ⟨hσH.1, hσH.2.le⟩)
  have hind' : Integrable ({ω | M.Reach t a j c δ σ' ω}.indicator
      (M.stopVal t a j c f δ σ')) (M.P j) :=
    hI3'.indicator₀ (nullMeasurableSet_reach hc hf ⟨hσ'H.1, hσ'H.2.le⟩)
  have hR := reachPart_mono habar ht hf hfnn hδ hδa hσ hσσ' hσ'
  have hle : ∫ ω, {ω | M.Reach t a j c δ σ ω}.indicator (M.stopVal t a j c f δ σ) ω ∂(M.P j) ≤
      ∫ ω, {ω | M.Reach t a j c δ σ' ω}.indicator (M.stopVal t a j c f δ σ') ω ∂(M.P j) :=
    integral_mono_ae hind hind' (hR.mono fun ω h => h.2)
  have h0 : 0 ≤ ∫ ω, {ω | M.Reach t a j c δ σ ω}.indicator (M.stopVal t a j c f δ σ) ω ∂(M.P j) :=
    integral_nonneg_of_ae (hR.mono fun ω h => h.1)
  -- the generator integrals fall from `σ` to `σ'` and are nonpositive
  have hival : ∀ᵐ ω ∂(M.P j), M.ival t a j c f fa ft δ σ' ω ≤ M.ival t a j c f fa ft δ σ ω ∧
      M.ival t a j c f fa ft δ σ ω ≤ 0 := by
    filter_upwards [ae_goodPath hf, hII'] with ω hω hII'ω
    exact ival_anti habar ht.1 hgen hδ hσ hσσ' hσ'H.2.le
      (continuousOn_Xp (M := M) (t := t) (a := a) (j := j) hH.le hω) hII'ω
  have hle1 : ∫ ω, M.ival t a j c f fa ft δ σ' ω ∂(M.P j) ≤
      ∫ ω, M.ival t a j c f fa ft δ σ ω ∂(M.P j) :=
    integral_mono_ae hI2' hI2 (hival.mono fun ω h => h.1)
  have hle2 : ∫ ω, M.ival t a j c f fa ft δ σ ω ∂(M.P j) ≤ 0 :=
    integral_nonpos_of_ae (hival.mono fun ω h => h.2)
  have hstop : ∫ ω, M.stopVal t a j c f δ σ ω ∂(M.P j) =
      f j a t + ∫ ω, M.ival t a j c f fa ft δ σ ω ∂(M.P j) := heq
  have hstop' : ∫ ω, M.stopVal t a j c f δ σ' ω ∂(M.P j) =
      f j a t + ∫ ω, M.ival t a j c f fa ft δ σ' ω ∂(M.P j) := heq'
  refine ⟨hab, ?_, ?_, hle1⟩
  · linarith
  · linarith

/-! ## The limit `δ → 0` -/

/-- The levels `δₙ = a/(n+2)`, in `(0, a)` and decreasing to `0`. -/
noncomputable def dseq (a : ℝ) (n : ℕ) : ℝ := a / (n + 2)

lemma dseq_pos (ha : 0 < a) (n : ℕ) : 0 < dseq a n := by unfold dseq; positivity

lemma dseq_lt (ha : 0 < a) (n : ℕ) : dseq a n < a := by
  unfold dseq
  rw [div_lt_iff₀ (by positivity)]
  nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

lemma dseq_anti (ha : 0 < a) : Antitone (dseq a) := fun n m hnm => by
  unfold dseq
  apply div_le_div_of_nonneg_left ha.le (by positivity)
  have : (n : ℝ) ≤ m := by exact_mod_cast hnm
  linarith

lemma tendsto_dseq (ha : 0 < a) : Tendsto (dseq a) atTop (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n => dseq_pos ha n⟩
  have h := (tendsto_const_div_atTop_nhds_zero_nat a).comp (tendsto_add_atTop_nat 2)
  refine h.congr fun n => ?_
  simp [dseq, Function.comp]

/-- The function whose expectation is the kernel: the discounted value of `f` at `σ` on the paths
along which the household stays above the limit on `[0, σ]`. -/
noncomputable def alivePart (M : Model) (t a : ℝ) (j : Bool) (c : ℝ → Path → ℝ)
    (f : Bool → ℝ → ℝ → ℝ) (σ : ℝ) (ω : Path) : ℝ :=
  {ω | M.Alive t a j c σ ω}.indicator (fun ω => M.Dsc t a j c σ ω * M.along t a j c f σ ω) ω

lemma gker_eq_alivePart (σ : ℝ) :
    M.Gker t a j c σ = ∫ ω, M.alivePart t a j c M.Nfun σ ω ∂(M.P j) := rfl

/-- The parts above `δₙ` increase to the alive part, along almost every path. -/
lemma above_tendsto (habar : M.abar = 0) (ht : t ∈ Ico 0 M.T) (ha : 0 < a)
    (hf : M.Feasible t a j c) {f : Bool → ℝ → ℝ → ℝ}
    (hfnn : ∀ i x s, M.abar < x → s ∈ Ico 0 M.T → 0 ≤ f i x s) {σ : ℝ}
    (hσ : σ ∈ Ico 0 (M.T - t)) :
    (∀ᵐ ω ∂(M.P j), Monotone fun n => M.abovePart t a j c f (dseq a n) σ ω) ∧
      (∀ᵐ ω ∂(M.P j), Tendsto (fun n => M.abovePart t a j c f (dseq a n) σ ω) atTop
        (𝓝 (M.alivePart t a j c f σ ω))) ∧
      (∀ n, 0 ≤ᵐ[M.P j] M.abovePart t a j c f (dseq a n) σ) ∧
      0 ≤ᵐ[M.P j] M.alivePart t a j c f σ := by
  have hH : 0 ≤ M.T - t := by linarith [ht.2]
  -- the value at `σ` is nonnegative when wealth at `σ` is above the limit
  have hval : ∀ ω, M.abar < M.Xp t a j c σ ω →
      0 ≤ M.Dsc t a j c σ ω * M.along t a j c f σ ω := fun ω hX =>
    mul_nonneg (Dsc_pos σ ω).le (hfnn _ _ _ hX ⟨by linarith [ht.1, hσ.1], by linarith [hσ.2]⟩)
  have habove_nn : ∀ n ω, 0 ≤ M.abovePart t a j c f (dseq a n) σ ω := fun n ω => by
    unfold abovePart
    refine indicator_nonneg (fun ω hω => hval ω ?_) ω
    have hX : ¬ M.Xp t a j c σ ω ≤ dseq a n := fun h => hω ⟨σ, ⟨hσ.1, le_rfl⟩, h⟩
    push Not at hX
    rw [habar]; exact (dseq_pos ha n).trans hX
  have halive_nn : ∀ ω, 0 ≤ M.alivePart t a j c f σ ω := fun ω => by
    unfold alivePart
    exact indicator_nonneg (fun ω hω => hval ω ((hω : M.Alive t a j c σ ω) σ ⟨hσ.1, le_rfl⟩)) ω
  refine ⟨?_, ?_, fun n => ae_of_all _ (habove_nn n), ae_of_all _ halive_nn⟩
  · refine ae_of_all _ fun ω n m hnm => ?_
    change M.abovePart t a j c f (dseq a n) σ ω ≤ M.abovePart t a j c f (dseq a m) σ ω
    by_cases hr : M.Reach t a j c (dseq a n) σ ω
    · unfold abovePart
      rw [indicator_of_notMem (show ω ∉ {ω | ¬ M.Reach t a j c (dseq a n) σ ω} from
        fun h => h hr)]
      exact habove_nn m ω
    · have hr' : ¬ M.Reach t a j c (dseq a m) σ ω := fun ⟨u, hu, hXu⟩ =>
        hr ⟨u, hu, hXu.trans (dseq_anti ha hnm)⟩
      unfold abovePart
      rw [indicator_of_mem (show ω ∈ {ω | ¬ M.Reach t a j c (dseq a n) σ ω} from hr),
        indicator_of_mem (show ω ∈ {ω | ¬ M.Reach t a j c (dseq a m) σ ω} from hr')]
  · filter_upwards [ae_goodPath hf] with ω hω
    have hcont := (continuousOn_Xp (M := M) (t := t) (a := a) (j := j) hH hω).mono
      (Icc_subset_Icc le_rfl hσ.2.le)
    by_cases hal : M.Alive t a j c σ ω
    · obtain ⟨m, hm, hlow⟩ := exists_pos_lower habar hσ.1 hcont hal
      have hev : ∀ᶠ n in atTop, dseq a n < m :=
        (tendsto_nhdsWithin_iff.mp (tendsto_dseq ha)).1.eventually (gt_mem_nhds hm)
      refine tendsto_const_nhds.congr' (hev.mono fun n hn => ?_)
      have hr : ¬ M.Reach t a j c (dseq a n) σ ω := fun ⟨u, hu, hXu⟩ =>
        absurd (hlow u hu) (by linarith)
      change M.alivePart t a j c f σ ω = M.abovePart t a j c f (dseq a n) σ ω
      unfold abovePart alivePart
      rw [indicator_of_mem (show ω ∈ {ω | ¬ M.Reach t a j c (dseq a n) σ ω} from hr),
        indicator_of_mem (show ω ∈ {ω | M.Alive t a j c σ ω} from hal)]
    · have hr : ∀ n, M.Reach t a j c (dseq a n) σ ω := fun n => by
        unfold Alive at hal
        push Not at hal
        obtain ⟨u, hu, hXu⟩ := hal
        exact ⟨u, hu, hXu.trans (by rw [habar]; exact (dseq_pos ha n).le)⟩
      refine tendsto_const_nhds.congr' (Eventually.of_forall fun n => ?_)
      change M.alivePart t a j c f σ ω = M.abovePart t a j c f (dseq a n) σ ω
      unfold abovePart alivePart
      rw [indicator_of_notMem (show ω ∉ {ω | ¬ M.Reach t a j c (dseq a n) σ ω} from
          fun h => h (hr n)),
        indicator_of_notMem (show ω ∉ {ω | M.Alive t a j c σ ω} from hal)]

/-- On the paths along which wealth stays above `δ` up to `σ'`, the fall of the integrated
generator from `σ` to `σ'` is `-∫_σ^{σ'} e^{-∫ξ} (generator of f)`. -/
lemma ival_sub_of_not_reach {f fa ft : Bool → ℝ → ℝ → ℝ} {δ σ σ' : ℝ} {ω : Path} (hσ : 0 ≤ σ)
    (hσσ' : σ ≤ σ') (hr : ¬ M.Reach t a j c δ σ' ω)
    (hII : IntervalIntegrable
      (fun u => M.Dsc t a j c u ω * M.along t a j c (M.gen f fa ft) u ω) volume 0
        (M.hit t a j c δ σ' ω)) :
    M.ival t a j c f fa ft δ σ ω - M.ival t a j c f fa ft δ σ' ω =
      -∫ u in σ..σ', M.Dsc t a j c u ω * M.along t a j c (M.gen f fa ft) u ω := by
  have hr0 : ¬ M.Reach t a j c δ σ ω := fun ⟨u, hu, hXu⟩ => hr ⟨u, ⟨hu.1, hu.2.trans hσσ'⟩, hXu⟩
  have e1 := hit_of_not_reach (M := M) (t := t) (a := a) (j := j) (c := c) hr
  have e0 := hit_of_not_reach (M := M) (t := t) (a := a) (j := j) (c := c) hr0
  rw [e1] at hII
  have hII1 : IntervalIntegrable
      (fun u => M.Dsc t a j c u ω * M.along t a j c (M.gen f fa ft) u ω) volume 0 σ :=
    hII.mono_set (by rw [uIcc_of_le hσ, uIcc_of_le (hσ.trans hσσ')]
                     exact Icc_subset_Icc le_rfl hσσ')
  have hII2 : IntervalIntegrable
      (fun u => M.Dsc t a j c u ω * M.along t a j c (M.gen f fa ft) u ω) volume σ σ' :=
    hII.mono_set (by rw [uIcc_of_le hσσ', uIcc_of_le (hσ.trans hσσ')]
                     exact Icc_subset_Icc hσ le_rfl)
  unfold ival
  rw [e0, e1, ← intervalIntegral.integral_add_adjacent_intervals hII1 hII2]
  ring

/-- **The kernel is nonnegative, nonincreasing, at most `f_j(a, t)`, and strictly decreasing
where the household may still be above the limit.** For a function `f` that is nonnegative above
the limit and whose generator is nonpositive above the limit before `T`, and for which Dynkin's
formula holds (`DynkinAt`), the expected discounted value of `f` on the paths alive at `σ` is, on
`[0, T - t)`: integrable, the limit of the parts above `δₙ`, between `0` and `f_j(a, t)`, and
nonincreasing in `σ`. If the generator is negative above the limit before `T`, it is strictly
decreasing on `[σ, σ']` whenever the household is alive at `σ'` with positive probability. The
proof uses only `f ≥ 0` at the date wealth first reaches `δ`, not that the discounted value of `f`
vanishes there. -/
theorem kernel_props (habar : M.abar = 0) (ht : t ∈ Ico 0 M.T) (ha : 0 < a) (hc : IsPlan c)
    (hf : M.Feasible t a j c) {f fa ft : Bool → ℝ → ℝ → ℝ}
    (hD : M.DynkinAt t a j c f fa ft)
    (hgen : ∀ i, ∀ p ∈ M.Dom, M.gen f fa ft i p.1 p.2 ≤ 0)
    (hfnn : ∀ i x s, M.abar < x → s ∈ Ico 0 M.T → 0 ≤ f i x s) :
    (∀ σ ∈ Ico 0 (M.T - t), Integrable (M.alivePart t a j c f σ) (M.P j) ∧
      Tendsto (fun n => ∫ ω, M.abovePart t a j c f (dseq a n) σ ω ∂(M.P j)) atTop
        (𝓝 (∫ ω, M.alivePart t a j c f σ ω ∂(M.P j))) ∧
      0 ≤ ∫ ω, M.alivePart t a j c f σ ω ∂(M.P j) ∧
      ∫ ω, M.alivePart t a j c f σ ω ∂(M.P j) ≤ f j a t) ∧
    AntitoneOn (fun σ => ∫ ω, M.alivePart t a j c f σ ω ∂(M.P j)) (Ico 0 (M.T - t)) ∧
    ((∀ i, ∀ p ∈ M.Dom, M.gen f fa ft i p.1 p.2 < 0) → ∀ σ σ', 0 ≤ σ → σ < σ' →
      σ' < M.T - t → 0 < M.P j {ω | M.Alive t a j c σ' ω} →
      ∫ ω, M.alivePart t a j c f σ' ω ∂(M.P j) < ∫ ω, M.alivePart t a j c f σ ω ∂(M.P j)) := by
  have hH : 0 < M.T - t := by linarith [ht.2]
  have part1 : ∀ σ ∈ Ico 0 (M.T - t), Integrable (M.alivePart t a j c f σ) (M.P j) ∧
      Tendsto (fun n => ∫ ω, M.abovePart t a j c f (dseq a n) σ ω ∂(M.P j)) atTop
        (𝓝 (∫ ω, M.alivePart t a j c f σ ω ∂(M.P j))) ∧
      0 ≤ ∫ ω, M.alivePart t a j c f σ ω ∂(M.P j) ∧
      ∫ ω, M.alivePart t a j c f σ ω ∂(M.P j) ≤ f j a t := by
    intro σ hσ
    have hb : ∀ n, Integrable (M.abovePart t a j c f (dseq a n) σ) (M.P j) ∧
        ∫ ω, M.abovePart t a j c f (dseq a n) σ ω ∂(M.P j) ≤ f j a t := fun n => by
      obtain ⟨h1, -, h3, -⟩ := above_bounds habar ht hc hf hD hgen hfnn (dseq_pos ha n)
        (dseq_lt ha n) hσ.1 le_rfl hσ.2
      exact ⟨h1, h3⟩
    obtain ⟨hmono, htend, hnn, hnn'⟩ := above_tendsto habar ht ha hf hfnn hσ
    have hint := integrable_of_monotone_bdd (fun n => (hb n).1) hnn hmono htend
      (fun n => (hb n).2)
    have hlim := integral_tendsto_of_tendsto_of_monotone (fun n => (hb n).1) hint hmono htend
    exact ⟨hint, hlim, integral_nonneg_of_ae hnn', le_of_tendsto' hlim fun n => (hb n).2⟩
  -- the comparison between `σ` and `σ'` at each level `δₙ`
  have hlevel : ∀ σ σ', 0 ≤ σ → σ ≤ σ' → σ' < M.T - t → ∀ n,
      ∫ ω, M.abovePart t a j c f (dseq a n) σ' ω ∂(M.P j) ≤
        ∫ ω, M.abovePart t a j c f (dseq a n) σ ω ∂(M.P j) -
          (∫ ω, M.ival t a j c f fa ft (dseq a n) σ ω ∂(M.P j) -
            ∫ ω, M.ival t a j c f fa ft (dseq a n) σ' ω ∂(M.P j)) ∧
        0 ≤ ∫ ω, M.ival t a j c f fa ft (dseq a n) σ ω ∂(M.P j) -
            ∫ ω, M.ival t a j c f fa ft (dseq a n) σ' ω ∂(M.P j) := fun σ σ' hσ hσσ' hσ' n => by
    obtain ⟨-, h2, -, h4⟩ := above_bounds habar ht hc hf hD hgen hfnn (dseq_pos ha n)
      (dseq_lt ha n) hσ hσσ' hσ'
    exact ⟨h2, sub_nonneg.mpr h4⟩
  refine ⟨part1, fun σ hσ σ' hσ' hσσ' => ?_, fun hneg σ σ' hσ hσσ' hσ' hpos => ?_⟩
  · -- nonincreasing
    have hb : ∀ n, ∫ ω, M.abovePart t a j c f (dseq a n) σ' ω ∂(M.P j) ≤
        ∫ ω, M.abovePart t a j c f (dseq a n) σ ω ∂(M.P j) := fun n => by
      obtain ⟨h1, h2⟩ := hlevel σ σ' hσ.1 hσσ' hσ'.2 n
      linarith
    exact le_of_tendsto_of_tendsto (part1 σ' hσ').2.1 (part1 σ hσ).2.1 (Eventually.of_forall hb)
  · -- strictly decreasing: on the paths that stay above `δₘ` up to `σ'`, the generator integral
    -- falls by a positive amount
    have hσ'0 : 0 ≤ σ' := hσ.trans hσσ'.le
    have hσ'H : σ' ∈ Ico 0 (M.T - t) := ⟨hσ'0, hσ'⟩
    -- the alive paths are the union of the paths that stay above `δₘ`
    have hcover : ∀ᵐ ω ∂(M.P j), M.Alive t a j c σ' ω →
        ∃ m, ¬ M.Reach t a j c (dseq a m) σ' ω := by
      filter_upwards [ae_goodPath hf] with ω hω hal
      have hcont := (continuousOn_Xp (M := M) (t := t) (a := a) (j := j) hH.le hω).mono
        (Icc_subset_Icc le_rfl hσ'.le)
      obtain ⟨μ0, hμ0, hlow⟩ := exists_pos_lower habar hσ'0 hcont hal
      obtain ⟨m, hm⟩ := ((tendsto_nhdsWithin_iff.mp (tendsto_dseq ha)).1.eventually
        (gt_mem_nhds hμ0)).exists
      exact ⟨m, fun ⟨u, hu, hXu⟩ => absurd (hlow u hu) (by linarith)⟩
    have hexists : ∃ m, 0 < M.P j {ω | ¬ M.Reach t a j c (dseq a m) σ' ω} := by
      by_contra hno
      push Not at hno
      have hnull : M.P j (⋃ m, {ω | ¬ M.Reach t a j c (dseq a m) σ' ω}) = 0 :=
        measure_iUnion_null fun m => nonpos_iff_eq_zero.mp (hno m)
      have hsub : {ω | M.Alive t a j c σ' ω} ≤ᵐ[M.P j]
          (⋃ m, {ω | ¬ M.Reach t a j c (dseq a m) σ' ω} : Set Path) := by
        filter_upwards [hcover] with ω hω hal
        obtain ⟨m, hm⟩ := hω hal
        exact mem_iUnion.mpr ⟨m, hm⟩
      have := measure_mono_ae hsub
      rw [hnull] at this
      exact absurd (nonpos_iff_eq_zero.mp this) hpos.ne'
    obtain ⟨m, hm⟩ := hexists
    set A := {ω | ¬ M.Reach t a j c (dseq a m) σ' ω} with hA
    have hAm : NullMeasurableSet A (M.P j) :=
      (nullMeasurableSet_reach hc hf ⟨hσ'0, hσ'.le⟩).compl
    obtain ⟨hII, hI2, -, -⟩ := hD (dseq a m) (dseq_pos ha m) (dseq_lt ha m) σ'
      ⟨hσ'0, hσ'⟩
    obtain ⟨-, hI2σ, -, -⟩ := hD (dseq a m) (dseq_pos ha m) (dseq_lt ha m) σ
      ⟨hσ, lt_trans hσσ' hσ'⟩
    -- the fall at level `m`, restricted to `A`
    set g : Path → ℝ := fun ω => M.ival t a j c f fa ft (dseq a m) σ ω -
      M.ival t a j c f fa ft (dseq a m) σ' ω with hg
    have hgint : Integrable g (M.P j) := hI2σ.sub hI2
    have hgnn : ∀ᵐ ω ∂(M.P j), 0 ≤ g ω := by
      filter_upwards [ae_goodPath hf, hII] with ω hω hIIω
      have := ival_anti habar ht.1 hgen (dseq_pos ha m) hσ hσσ'.le hσ'.le
        (continuousOn_Xp (M := M) (t := t) (a := a) (j := j) hH.le hω) hIIω
      simp only [hg]; linarith [this.1]
    have hgpos : ∀ᵐ ω ∂(M.P j), ω ∈ A → 0 < g ω := by
      filter_upwards [hII] with ω hIIω hωA
      have e := ival_sub_of_not_reach (f := f) (fa := fa) (ft := ft) hσ hσσ'.le hωA hIIω
      simp only [hg]
      rw [e, neg_pos]
      have e1 := hit_of_not_reach (M := M) (t := t) (a := a) (j := j) (c := c) hωA
      rw [e1] at hIIω
      have hII2 : IntervalIntegrable
          (fun u => M.Dsc t a j c u ω * M.along t a j c (M.gen f fa ft) u ω) volume σ σ' :=
        hIIω.mono_set (by rw [uIcc_of_le hσσ'.le, uIcc_of_le hσ'0]
                          exact Icc_subset_Icc hσ le_rfl)
      have hneg' : ∀ u ∈ Ioo σ σ',
          0 < -(M.Dsc t a j c u ω * M.along t a j c (M.gen f fa ft) u ω) := fun u hu => by
        have hu' : u ∈ Ioo 0 (M.hit t a j c (dseq a m) σ' ω) := by
          rw [e1]; exact ⟨lt_of_le_of_lt hσ hu.1, hu.2⟩
        have hD' := mem_Dom_of_lt_hit habar ht.1 (dseq_pos ha m) ⟨hσ'0, hσ'.le⟩ hu'
        have h1 := hneg (state j u ω) (M.Xp t a j c u ω, t + u) hD'
        have := mul_neg_of_pos_of_neg (Dsc_pos (M := M) (t := t) (a := a) (j := j) (c := c) u ω) h1
        unfold along; linarith
      have hII3 : IntervalIntegrable
          (fun u => -(M.Dsc t a j c u ω * M.along t a j c (M.gen f fa ft) u ω)) volume σ σ' :=
        hII2.neg
      have := intervalIntegral.intervalIntegral_pos_of_pos_on hII3 hneg' hσσ'
      rw [intervalIntegral.integral_neg] at this
      linarith
    -- `κ = E[g; A] > 0`
    have hκint : Integrable (A.indicator g) (M.P j) := hgint.indicator₀ hAm
    have hκnn : 0 ≤ᵐ[M.P j] A.indicator g := hgnn.mono fun ω h => by
      by_cases hω : ω ∈ A
      · rw [indicator_of_mem hω]; exact h
      · rw [indicator_of_notMem hω]; exact le_rfl
    have hκpos : 0 < ∫ ω, A.indicator g ω ∂(M.P j) := by
      rw [integral_pos_iff_support_of_nonneg_ae hκnn hκint]
      have hsub : A ≤ᵐ[M.P j] Function.support (A.indicator g) := by
        filter_upwards [hgpos] with ω hω hωA
        change A.indicator g ω ≠ 0
        rw [indicator_of_mem hωA]; exact (hω hωA).ne'
      exact lt_of_lt_of_le hm (measure_mono_ae hsub)
    -- at every level `n ≥ m`, the fall is at least `κ`
    have hfall : ∀ n, m ≤ n → ∫ ω, A.indicator g ω ∂(M.P j) ≤
        ∫ ω, M.ival t a j c f fa ft (dseq a n) σ ω ∂(M.P j) -
          ∫ ω, M.ival t a j c f fa ft (dseq a n) σ' ω ∂(M.P j) := by
      intro n hmn
      obtain ⟨hIIn, hI2n', -, -⟩ := hD (dseq a n) (dseq_pos ha n) (dseq_lt ha n) σ'
        ⟨hσ'0, hσ'⟩
      obtain ⟨-, hI2σn', -, -⟩ := hD (dseq a n) (dseq_pos ha n) (dseq_lt ha n) σ
        ⟨hσ, lt_trans hσσ' hσ'⟩
      have hI2n : Integrable (fun ω => M.ival t a j c f fa ft (dseq a n) σ' ω) (M.P j) := hI2n'
      have hI2σn : Integrable (fun ω => M.ival t a j c f fa ft (dseq a n) σ ω) (M.P j) := hI2σn'
      rw [← integral_sub hI2σn hI2n]
      refine integral_mono_ae hκint (hI2σn.sub hI2n) ?_
      filter_upwards [ae_goodPath hf, hII, hIIn] with ω hω hIIω hIInω
      by_cases hωA : ω ∈ A
      · rw [indicator_of_mem hωA]
        have hωA' : ¬ M.Reach t a j c (dseq a n) σ' ω := fun ⟨u, hu, hXu⟩ =>
          hωA ⟨u, hu, hXu.trans (dseq_anti ha hmn)⟩
        simp only [hg]
        rw [ival_sub_of_not_reach hσ hσσ'.le hωA hIIω,
          ival_sub_of_not_reach hσ hσσ'.le hωA' hIInω]
      · rw [indicator_of_notMem hωA]
        have := ival_anti habar ht.1 hgen (dseq_pos ha n) hσ hσσ'.le hσ'.le
          (continuousOn_Xp (M := M) (t := t) (a := a) (j := j) hH.le hω) hIInω
        change (0 : ℝ) ≤ M.ival t a j c f fa ft (dseq a n) σ ω -
          M.ival t a j c f fa ft (dseq a n) σ' ω
        linarith [this.1]
    -- pass to the limit
    have hb : ∀ᶠ n in atTop, ∫ ω, M.abovePart t a j c f (dseq a n) σ' ω ∂(M.P j) ≤
        ∫ ω, M.abovePart t a j c f (dseq a n) σ ω ∂(M.P j) -
          ∫ ω, A.indicator g ω ∂(M.P j) := by
      filter_upwards [eventually_ge_atTop m] with n hn
      have h1 := (hlevel σ σ' hσ hσσ'.le hσ' n).1
      have h2 := hfall n hn
      linarith
    have hlimσ := (part1 σ ⟨hσ, lt_trans hσσ' hσ'⟩).2.1
    have hle := le_of_tendsto_of_tendsto (part1 σ' hσ'H).2.1
      (hlimσ.sub tendsto_const_nhds) hb
    linarith

end Model

end MFG.Household
