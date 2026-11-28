import MFGExistence.Lemma15Kernel

/-!
# Lemma 15: the response of the marginal value to the rate path

The proof of Lemma 15 integrates the equation for `ζ`, the derivative of `μ = ∂ₐv` in the rate
path in a direction `h` that vanishes after `T' < T`, along the household's path: Dynkin's formula
(`DynkinAt`) with the equation `ξ ζ = ∂ₜζ + s ∂ₐζ + λ(ζ_{-j} - ζ_j) + h N`, the value `ζ = 0` from
`T'` on, and part (d) of Assumption 2 give `ζ(a, t) = E ∫_t^{τ ∧ T'} e^{-∫ξ} h N`, which is
`∫_t^T h(s) G_t(s) ds`.

Formally, at the levels `δₙ ↓ 0`: Dynkin's formula, stopped when wealth first reaches `δₙ` or at
`T'`, gives `ζ(a, t) = E[e^{-∫ξ} ζ]_{stop} + E ∫ e^{-∫ξ} h N` up to the stopping time; the first
term is at most the quantity of part (d) in absolute value (`abs_integral_stopVal_le`), so it
vanishes as `n → ∞`; by Fubini's theorem the second is
`∫₀^{T-t} h(t + σ) E[e^{-∫ξ} N(σ); X > δₙ on [0, σ]] dσ`, which tends to
`∫₀^{T-t} h(t + σ) G_t(t + σ) dσ` by dominated convergence (the kernel bounds of
`Lemma15Kernel.lean`).

The measurability of the path functionals uses that `∂ₐc` and `N` are continuous above the limit
before `T` (`measurable_indicator_of_continuousOn`).
-/

namespace MFG.Household

open MeasureTheory ProbabilityTheory Set Real Filter Topology

namespace Model

variable {M : Model} {t a : ℝ} {j : Bool} {c : ℝ → Path → ℝ}

/-! ## Measurability along the path -/

/-- A function continuous on an open set, extended by `0`, is measurable. -/
lemma measurable_indicator_of_continuousOn {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {g : ℝ × ℝ → ℝ} (hg : ContinuousOn g U) : Measurable (U.indicator g) := by
  refine measurable_of_isOpen fun V hV => ?_
  have e : U.indicator g ⁻¹' V = (U ∩ g ⁻¹' V) ∪ ((fun _ : ℝ × ℝ => (0 : ℝ)) ⁻¹' V \ U) := by
    ext p
    by_cases hp : p ∈ U
    · simp [indicator_of_mem hp, hp]
    · simp [indicator_of_notMem hp, hp]
  rw [e]
  exact (hg.isOpen_inter_preimage hU hV).measurableSet.union
    ((measurable_const hV.measurableSet).diff hU.measurableSet)

/-- `(u, ω) ↦ g_{j(u)}(X(u), t + u)`, with `g` counted above the limit before `T` only, is
measurable when each `g_b` is continuous there. -/
lemma measurable_along_dom (hc : Measurable (Function.uncurry c)) {g : Bool → ℝ → ℝ → ℝ}
    (hg : ∀ b, ContinuousOn (fun p : ℝ × ℝ => g b p.1 p.2) M.Dom) :
    Measurable fun q : ℝ × Path => M.Dom.indicator (fun p => g (state j q.1 q.2) p.1 p.2)
      (M.Xp t a j c q.1 q.2, t + q.1) := by
  have hb : ∀ b, Measurable fun q : ℝ × Path =>
      M.Dom.indicator (fun p => g b p.1 p.2) (M.Xp t a j c q.1 q.2, t + q.1) := fun b =>
    (measurable_indicator_of_continuousOn M.isOpen_Dom (hg b)).comp
      ((measurable_Xp hc).prodMk (measurable_const.add measurable_fst))
  exact measurable_bool_dep (f := fun b (q : ℝ × Path) =>
      M.Dom.indicator (fun p => g b p.1 p.2) (M.Xp t a j c q.1 q.2, t + q.1))
    (measurable_state j) hb

/-- The rate `ξ` along the path is jointly measurable. -/
lemma measurable_xip (hc : Measurable (Function.uncurry c))
    (hcd : ∀ b, ContinuousOn (fun p : ℝ × ℝ => M.cderiv b p.1 p.2) M.Dom) :
    Measurable (Function.uncurry (M.xip t a j c)) := by
  have h1 : Measurable fun q : ℝ × Path => M.ρ - M.r (t + q.1) :=
    measurable_const.sub (M.hr_meas.comp (measurable_const.add measurable_fst))
  have h2 := measurable_along_dom (M := M) (t := t) (a := a) (j := j) hc hcd
  exact h1.add h2

/-- The discount factor along the path is jointly measurable. -/
lemma measurable_Dsc (hc : Measurable (Function.uncurry c))
    (hcd : ∀ b, ContinuousOn (fun p : ℝ × ℝ => M.cderiv b p.1 p.2) M.Dom) :
    Measurable fun q : ℝ × Path => M.Dsc t a j c q.1 q.2 :=
  (measurable_intervalIntegral_param (measurable_xip hc hcd)).neg.exp

/-! ## The part above `δ` on the product of dates and paths -/

/-- The countable description of reaching `δ` within `[0, σ]`, as a set of pairs `(σ, ω)`. -/
def reachRat (M : Model) (t a : ℝ) (j : Bool) (c : ℝ → Path → ℝ) (δ : ℝ) : Set (ℝ × Path) :=
  {q | ∀ n : ℕ, ∃ r : ℚ, 0 ≤ (r : ℝ) ∧ (r : ℝ) ≤ q.1 ∧ M.Xp t a j c r q.2 < δ + 1 / (n + 1)}

/-- A measurable version of the part above `δ`, as a function of `(σ, ω)`. -/
noncomputable def aboveMeas (M : Model) (t a : ℝ) (j : Bool) (c : ℝ → Path → ℝ)
    (g : Bool → ℝ → ℝ → ℝ) (δ : ℝ) (q : ℝ × Path) : ℝ :=
  (M.reachRat t a j c δ)ᶜ.indicator (fun q => M.Dsc t a j c q.1 q.2 *
    M.Dom.indicator (fun p => g (state j q.1 q.2) p.1 p.2) (M.Xp t a j c q.1 q.2, t + q.1)) q

lemma measurable_aboveMeas (hc : Measurable (Function.uncurry c))
    (hcd : ∀ b, ContinuousOn (fun p : ℝ × ℝ => M.cderiv b p.1 p.2) M.Dom)
    {g : Bool → ℝ → ℝ → ℝ} (hg : ∀ b, ContinuousOn (fun p : ℝ × ℝ => g b p.1 p.2) M.Dom)
    (δ : ℝ) : Measurable (M.aboveMeas t a j c g δ) :=
  ((measurable_Dsc hc hcd).mul (measurable_along_dom hc hg)).indicator
    (measurableSet_reach_rat hc δ).compl

/-- Almost every date of `(0, T - t]` lies in `(0, T - t)`. -/
lemma ae_Ioo_of_restrict_Ioc {H : ℝ} : ∀ᵐ u ∂(volume.restrict (Ioc (0 : ℝ) H)), u ∈ Ioo 0 H := by
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  exact ae_restrict_mem measurableSet_Ioo

/-- On the product of the dates of `(0, T - t]` and the paths, the part above `δ` agrees almost
everywhere with its measurable version. -/
lemma ae_abovePart_eq (habar : M.abar = 0) (ht : t ∈ Ico 0 M.T) (hf : M.Feasible t a j c)
    {g : Bool → ℝ → ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ) :
    ∀ᵐ q ∂((volume.restrict (Ioc (0 : ℝ) (M.T - t))).prod (M.P j)),
      M.abovePart t a j c g δ q.1 q.2 = M.aboveMeas t a j c g δ q := by
  have hH : 0 ≤ M.T - t := by linarith [ht.2]
  have h1 : ∀ᵐ q ∂((volume.restrict (Ioc (0 : ℝ) (M.T - t))).prod (M.P j)),
      q.1 ∈ Ioo 0 (M.T - t) :=
    Measure.quasiMeasurePreserving_fst.ae ae_Ioo_of_restrict_Ioc
  have h2 : ∀ᵐ q ∂((volume.restrict (Ioc (0 : ℝ) (M.T - t))).prod (M.P j)),
      IntervalIntegrable (fun τ => c τ q.2) volume 0 (M.T - t) :=
    Measure.quasiMeasurePreserving_snd.ae (ae_goodPath hf)
  filter_upwards [h1, h2] with q hq1 hq2
  have hcont := (continuousOn_Xp (M := M) (t := t) (a := a) (j := j) hH hq2).mono
    (Icc_subset_Icc le_rfl hq1.2.le)
  have hiff := reach_iff_rat (M := M) (t := t) (a := a) (j := j) (c := c) (δ := δ) hq1.1.le hcont
  unfold abovePart aboveMeas
  by_cases hr : M.Reach t a j c δ q.1 q.2
  · rw [indicator_of_notMem (show q.2 ∉ {ω | ¬ M.Reach t a j c δ q.1 ω} from fun h => h hr),
      indicator_of_notMem (show q ∉ (M.reachRat t a j c δ)ᶜ from fun h => h (hiff.mp hr))]
  · rw [indicator_of_mem (show q.2 ∈ {ω | ¬ M.Reach t a j c δ q.1 ω} from hr),
      indicator_of_mem (show q ∈ (M.reachRat t a j c δ)ᶜ from fun h => hr (hiff.mpr h))]
    have hX : δ < M.Xp t a j c q.1 q.2 :=
      not_le.mp fun h => hr ⟨q.1, ⟨hq1.1.le, le_rfl⟩, h⟩
    have hD : (M.Xp t a j c q.1 q.2, t + q.1) ∈ M.Dom :=
      ⟨show M.abar < M.Xp t a j c q.1 q.2 by rw [habar]; linarith,
        show (0 : ℝ) < t + q.1 by linarith [ht.1, hq1.1],
        show t + q.1 < M.T by linarith [hq1.2]⟩
    rw [indicator_of_mem hD]
    rfl

/-- The part above `δ` is integrable on the product of the dates of `(0, T - t]` and the paths,
for a nonnegative `g` whose parts above `δ` are integrable with integrals in `[0, C]`. -/
lemma integrable_abovePart_prod (habar : M.abar = 0) (ht : t ∈ Ico 0 M.T) (hc : IsPlan c)
    (hf : M.Feasible t a j c)
    (hcd : ∀ b, ContinuousOn (fun p : ℝ × ℝ => M.cderiv b p.1 p.2) M.Dom)
    {g : Bool → ℝ → ℝ → ℝ} (hg : ∀ b, ContinuousOn (fun p : ℝ × ℝ => g b p.1 p.2) M.Dom)
    {δ C : ℝ} (hδ : 0 < δ)
    (hnn : ∀ σ ∈ Ico 0 (M.T - t), 0 ≤ᵐ[M.P j] M.abovePart t a j c g δ σ)
    (hb : ∀ σ ∈ Ico 0 (M.T - t), Integrable (M.abovePart t a j c g δ σ) (M.P j) ∧
      ∫ ω, M.abovePart t a j c g δ σ ω ∂(M.P j) ≤ C) :
    Integrable (fun q : ℝ × Path => M.abovePart t a j c g δ q.1 q.2)
      ((volume.restrict (Ioc (0 : ℝ) (M.T - t))).prod (M.P j)) := by
  have hmeas : AEStronglyMeasurable (fun q : ℝ × Path => M.abovePart t a j c g δ q.1 q.2)
      ((volume.restrict (Ioc (0 : ℝ) (M.T - t))).prod (M.P j)) :=
    (measurable_aboveMeas hc.meas hcd hg δ).aestronglyMeasurable.congr
      ((ae_abovePart_eq (g := g) habar ht hf hδ).mono fun q hq => hq.symm)
  rw [integrable_prod_iff hmeas]
  constructor
  · filter_upwards [ae_Ioo_of_restrict_Ioc] with u hu
    exact (hb u ⟨hu.1.le, hu.2⟩).1
  · have hm2 := hmeas.norm.integral_prod_right'
    refine (integrable_const C).mono' hm2 ?_
    filter_upwards [ae_Ioo_of_restrict_Ioc] with u hu
    have hu' : u ∈ Ico 0 (M.T - t) := ⟨hu.1.le, hu.2⟩
    have e : ∫ ω, ‖M.abovePart t a j c g δ u ω‖ ∂(M.P j) =
        ∫ ω, M.abovePart t a j c g δ u ω ∂(M.P j) :=
      integral_congr_ae ((hnn u hu').mono fun ω hω => by
        change ‖M.abovePart t a j c g δ u ω‖ = M.abovePart t a j c g δ u ω
        rw [Real.norm_eq_abs, abs_of_nonneg (by simpa using hω)])
    rw [Real.norm_eq_abs, e, abs_of_nonneg (integral_nonneg_of_ae (hnn u hu'))]
    exact (hb u hu').2

/-! ## The representation of `ζ` at a fixed level -/

/-- Along a path, the integral of the discounted generator of `ζ` up to the stopping time at
`σ₁` is `-∫₀^{T-t} h(t + u) (part of N above δ at u) du`, when `h` vanishes after `t + σ₁`. -/
lemma ival_zeta_eq (habar : M.abar = 0) (ht : t ∈ Ico 0 M.T)
    {ζ ζa ζt : Bool → ℝ → ℝ → ℝ} {h : ℝ → ℝ}
    (hgenζ : ∀ i, ∀ p ∈ M.Dom, M.gen ζ ζa ζt i p.1 p.2 = -(h p.2) * M.Nfun i p.1 p.2)
    {σ1 : ℝ} (hσ1 : σ1 ∈ Ico 0 (M.T - t)) (hh0 : ∀ u, σ1 ≤ u → h (t + u) = 0)
    {δ : ℝ} (hδ : 0 < δ) {ω : Path}
    (hcont : ContinuousOn (fun u => M.Xp t a j c u ω) (Icc 0 (M.T - t)))
    (hII : IntervalIntegrable
      (fun u => M.Dsc t a j c u ω * M.along t a j c (M.gen ζ ζa ζt) u ω) volume 0
        (M.hit t a j c δ σ1 ω)) :
    M.ival t a j c ζ ζa ζt δ σ1 ω =
      -∫ u in (0 : ℝ)..(M.T - t), h (t + u) * M.abovePart t a j c M.Nfun δ u ω := by
  have hH : 0 ≤ M.T - t := by linarith [ht.2]
  have hθ := hit_mem (M := M) (t := t) (a := a) (j := j) (c := c) (δ := δ) hσ1.1 ω
  set θ := M.hit t a j c δ σ1 ω with hθdef
  have hθH : θ ≤ M.T - t := hθ.2.trans hσ1.2.le
  -- before the stopping time, the integrands agree up to sign
  have heq1 : EqOn (fun u => M.Dsc t a j c u ω * M.along t a j c (M.gen ζ ζa ζt) u ω)
      (fun u => -(h (t + u) * M.abovePart t a j c M.Nfun δ u ω)) (uIoo 0 θ) := by
    intro u hu
    rw [uIoo_of_le hθ.1] at hu
    have hD := mem_Dom_of_lt_hit habar ht.1 hδ ⟨hσ1.1, hσ1.2.le⟩ hu
    have hnr : ¬ M.Reach t a j c δ u ω := fun ⟨v, hv, hXv⟩ => by
      have := Xp_gt_of_lt_hit (M := M) (t := t) (a := a) (j := j) (c := c) hσ1.1 hv.1
        (lt_of_le_of_lt hv.2 hu.2)
      linarith
    simp only
    unfold abovePart
    rw [indicator_of_mem (show ω ∈ {ω | ¬ M.Reach t a j c δ u ω} from hnr)]
    have hg := hgenζ (state j u ω) _ hD
    simp only at hg
    unfold along
    rw [hg]
    ring
  -- after the stopping time, the integrand vanishes
  have heq2 : EqOn (fun u => h (t + u) * M.abovePart t a j c M.Nfun δ u ω) (fun _ => (0 : ℝ))
      (uIoo θ (M.T - t)) := by
    intro u hu
    rw [uIoo_of_le hθH] at hu
    simp only
    by_cases hr1 : M.Reach t a j c δ σ1 ω
    · obtain ⟨-, hmem⟩ := hit_of_reach hσ1.1 (hcont.mono (Icc_subset_Icc le_rfl hσ1.2.le)) hr1
      have hr : M.Reach t a j c δ u ω := ⟨θ, ⟨hmem.1.1, hu.1.le⟩, hmem.2⟩
      unfold abovePart
      rw [indicator_of_notMem (show ω ∉ {ω | ¬ M.Reach t a j c δ u ω} from fun h => h hr),
        mul_zero]
    · have e := hit_of_not_reach (M := M) (t := t) (a := a) (j := j) (c := c) hr1
      rw [hh0 u (by rw [← e]; exact hu.1.le), zero_mul]
  have hII1 : IntervalIntegrable (fun u => h (t + u) * M.abovePart t a j c M.Nfun δ u ω)
      volume 0 θ := by
    refine (hII.neg).congr_uIoo fun u hu => ?_
    have := heq1 hu
    simp only [Pi.neg_apply] at this ⊢
    rw [this, neg_neg]
  have hII2 : IntervalIntegrable (fun u => h (t + u) * M.abovePart t a j c M.Nfun δ u ω)
      volume θ (M.T - t) :=
    (intervalIntegrable_const (c := (0 : ℝ))).congr_uIoo (fun u hu => (heq2 hu).symm)
  rw [← intervalIntegral.integral_add_adjacent_intervals hII1 hII2,
    intervalIntegral.integral_congr_uIoo heq2, intervalIntegral.integral_zero, add_zero]
  unfold ival
  rw [intervalIntegral.integral_congr_uIoo heq1, intervalIntegral.integral_neg]

/-! ## The representation of `ζ` -/

/-- **The stopped value of `ζ` and part (d) of Assumption 2.** If `ζ` vanishes at the dates of
`[t + σ₁, T)`, the discounted value of `ζ` at the stopping time at `σ₁ < T - t` vanishes unless
wealth reaches `δ` by `σ₁`, and its absolute expectation there is the quantity of part (d). -/
lemma abs_integral_stopVal_le (habar : M.abar = 0) (ht : t ∈ Ico 0 M.T) (hc : IsPlan c)
    (hf : M.Feasible t a j c) {ζ : Bool → ℝ → ℝ → ℝ} {σ1 : ℝ} (hσ1 : σ1 ∈ Ico 0 (M.T - t))
    (hzero : ∀ i x s, M.abar < x → t + σ1 ≤ s → s < M.T → ζ i x s = 0) {δ : ℝ} (hδ : 0 < δ)
    (hI3 : Integrable (M.stopVal t a j c ζ δ σ1) (M.P j)) :
    |∫ ω, M.stopVal t a j c ζ δ σ1 ω ∂(M.P j)| ≤ M.limTerm t a j c ζ δ := by
  have hH : 0 ≤ M.T - t := by linarith [ht.2]
  have hR := nullMeasurableSet_reach (M := M) (t := t) (a := a) (j := j) (δ := δ) hc hf
    ⟨hσ1.1, hσ1.2.le⟩
  -- the stopped value vanishes off reaching `δ` by `σ₁`
  have hoff : ∀ᵐ ω ∂(M.P j), M.stopVal t a j c ζ δ σ1 ω =
      {ω | M.Reach t a j c δ σ1 ω}.indicator (M.stopVal t a j c ζ δ σ1) ω := by
    filter_upwards [ae_goodPath hf] with ω hω
    by_cases hr : M.Reach t a j c δ σ1 ω
    · rw [indicator_of_mem (show ω ∈ {ω | M.Reach t a j c δ σ1 ω} from hr)]
    · rw [indicator_of_notMem (show ω ∉ {ω | M.Reach t a j c δ σ1 ω} from hr)]
      have hθ := hit_of_not_reach (M := M) (t := t) (a := a) (j := j) (c := c) hr
      have hX : δ < M.Xp t a j c σ1 ω := not_le.mp fun h => hr ⟨σ1, ⟨hσ1.1, le_rfl⟩, h⟩
      unfold stopVal along
      rw [hθ, hzero _ _ _ (by rw [habar]; linarith) le_rfl (by linarith [hσ1.2]), mul_zero]
  -- the quantity of part (d) is the absolute value of that part
  have hlim : M.limTerm t a j c ζ δ =
      ∫ ω, {ω | M.Reach t a j c δ σ1 ω}.indicator
        (fun ω => |M.stopVal t a j c ζ δ σ1 ω|) ω ∂(M.P j) := by
    unfold limTerm
    refine integral_congr_ae ?_
    filter_upwards [ae_goodPath hf] with ω hω
    have hcontH := continuousOn_Xp (M := M) (t := t) (a := a) (j := j) hH hω
    by_cases hr : M.Reach t a j c δ σ1 ω
    · have hrL : M.ReachLt t a j c δ ω :=
        let ⟨u, hu, hXu⟩ := hr; ⟨u, ⟨hu.1, lt_of_le_of_lt hu.2 hσ1.2⟩, hXu⟩
      have heqh : M.hit t a j c δ (M.T - t) ω = M.hit t a j c δ σ1 ω :=
        hit_eq_of_reach hσ1.1 hσ1.2.le hcontH hr
      rw [indicator_of_mem (show ω ∈ {ω | M.ReachLt t a j c δ ω} from hrL),
        indicator_of_mem (show ω ∈ {ω | M.Reach t a j c δ σ1 ω} from hr), heqh]
      unfold stopVal
      rw [abs_mul, abs_of_pos (Dsc_pos _ ω)]
    · rw [indicator_of_notMem (show ω ∉ {ω | M.Reach t a j c δ σ1 ω} from hr)]
      by_cases hrL : M.ReachLt t a j c δ ω
      · rw [indicator_of_mem (show ω ∈ {ω | M.ReachLt t a j c δ ω} from hrL)]
        have hrH : M.Reach t a j c δ (M.T - t) ω :=
          let ⟨u, hu, hXu⟩ := hrL; ⟨u, ⟨hu.1, hu.2.le⟩, hXu⟩
        have hδa : δ < a := by
          -- wealth starts at `a` and is still above `δ` before `σ₁`
          by_contra hle
          push Not at hle
          exact hr ⟨0, ⟨le_rfl, hσ1.1⟩, by rw [Xp_zero]; exact hle⟩
        obtain ⟨hXθ, -⟩ := Xp_hit_eq hH hδa hcontH hrH
        · -- wealth reaches `δ` after `σ₁`, at a date of `[t + σ₁, T)`
          obtain ⟨u, hu, hXu⟩ := hrL
          have hθu : M.hit t a j c δ (M.T - t) ω ≤ u := by
            obtain ⟨hinf, -⟩ := hit_of_reach hH hcontH hrH
            rw [hinf]
            exact csInf_le ⟨0, fun x hx => hx.1.1⟩ ⟨⟨hu.1, hu.2.le⟩, hXu⟩
          have hθσ1 : σ1 < M.hit t a j c δ (M.T - t) ω := by
            by_contra hle
            push Not at hle
            obtain ⟨-, hmem⟩ := hit_of_reach hH hcontH hrH
            exact hr ⟨_, ⟨hmem.1.1, hle⟩, hmem.2⟩
          unfold along
          rw [hzero _ _ _ (by rw [hXθ, habar]; exact hδ) (by linarith)
            (by linarith [hu.2]), abs_zero, mul_zero]
      · rw [indicator_of_notMem (show ω ∉ {ω | M.ReachLt t a j c δ ω} from hrL)]
  rw [hlim, integral_congr_ae hoff]
  calc |∫ ω, {ω | M.Reach t a j c δ σ1 ω}.indicator (M.stopVal t a j c ζ δ σ1) ω ∂(M.P j)|
      ≤ ∫ ω, |{ω | M.Reach t a j c δ σ1 ω}.indicator (M.stopVal t a j c ζ δ σ1) ω| ∂(M.P j) :=
        abs_integral_le_integral_abs
    _ = ∫ ω, {ω | M.Reach t a j c δ σ1 ω}.indicator
          (fun ω => |M.stopVal t a j c ζ δ σ1 ω|) ω ∂(M.P j) := by
        refine integral_congr_ae (ae_of_all _ fun ω => ?_)
        dsimp only
        by_cases hr : M.Reach t a j c δ σ1 ω
        · rw [indicator_of_mem (show ω ∈ {ω | M.Reach t a j c δ σ1 ω} from hr),
            indicator_of_mem (show ω ∈ {ω | M.Reach t a j c δ σ1 ω} from hr)]
        · rw [indicator_of_notMem (show ω ∉ {ω | M.Reach t a j c δ σ1 ω} from hr),
            indicator_of_notMem (show ω ∉ {ω | M.Reach t a j c δ σ1 ω} from hr), abs_zero]

/-- **The integrated equation for `ζ` (proof of Lemma 15).** Let `h` be bounded and vanish after
`T' ∈ (t, T)`, let `ζ` satisfy `ξ ζ = ∂ₜζ + s ∂ₐζ + λ(ζ_{-j} - ζ_j) + h N` above the limit before
`T` and vanish at the dates of `[T', T)`, and let Dynkin's formula hold for `ζ` and for `N`, whose
generator is nonpositive (the equation for `N`). If the quantity of part (d) of Assumption 2
vanishes as `δ → 0`, then `ζ_j(a, t) = ∫₀^{T-t} h(t + σ) G_t(t + σ) dσ`. -/
theorem zeta_repr (habar : M.abar = 0) (ht : t ∈ Ico 0 M.T) (ha : 0 < a) (hc : IsPlan c)
    (hf : M.Feasible t a j c)
    {ζ ζa ζt : Bool → ℝ → ℝ → ℝ} {h : ℝ → ℝ} (hh : Measurable h) {Kh : ℝ}
    (hKh : ∀ s, |h s| ≤ Kh) {T' : ℝ} (htT' : t < T') (hT'T : T' < M.T)
    (hhT' : ∀ s, T' ≤ s → h s = 0)
    (hgenζ : ∀ i, ∀ p ∈ M.Dom, M.gen ζ ζa ζt i p.1 p.2 = -(h p.2) * M.Nfun i p.1 p.2)
    (hzero : ∀ i x s, M.abar < x → T' ≤ s → s < M.T → ζ i x s = 0)
    (hDζ : M.DynkinAt t a j c ζ ζa ζt) (hVζ : Tendsto (M.limTerm t a j c ζ) (𝓝[>] 0) (𝓝 0))
    {Nt : Bool → ℝ → ℝ → ℝ} (hDN : M.DynkinAt t a j c M.Nfun M.Nda Nt)
    (hgenN : ∀ i, ∀ p ∈ M.Dom, M.gen M.Nfun M.Nda Nt i p.1 p.2 ≤ 0)
    (hNnn : ∀ i x s, M.abar < x → s ∈ Ico 0 M.T → 0 ≤ M.Nfun i x s)
    (hcd : ∀ b, ContinuousOn (fun p : ℝ × ℝ => M.cderiv b p.1 p.2) M.Dom)
    (hNc : ∀ b, ContinuousOn (fun p : ℝ × ℝ => M.Nfun b p.1 p.2) M.Dom) :
    ζ j a t = ∫ σ in (0 : ℝ)..(M.T - t), h (t + σ) * M.Gker t a j c σ := by
  have hH : 0 < M.T - t := by linarith [ht.2]
  set σ1 := T' - t with hσ1def
  have hσ1 : σ1 ∈ Ico 0 (M.T - t) := ⟨by linarith, by linarith⟩
  have hh0 : ∀ u, σ1 ≤ u → h (t + u) = 0 := fun u hu => hhT' _ (by linarith)
  have hzero' : ∀ i x s, M.abar < x → t + σ1 ≤ s → s < M.T → ζ i x s = 0 :=
    fun i x s hx hs hsT => hzero i x s hx (by linarith) hsT
  obtain ⟨hK1, -, -⟩ := kernel_props habar ht ha hc hf hDN hgenN hNnn
  set Gn : ℕ → ℝ → ℝ := fun n σ => ∫ ω, M.abovePart t a j c M.Nfun (dseq a n) σ ω ∂(M.P j)
    with hGn
  -- bounds on the parts above `δₙ`
  have hGb : ∀ n, ∀ σ ∈ Ico 0 (M.T - t),
      Integrable (M.abovePart t a j c M.Nfun (dseq a n) σ) (M.P j) ∧
      0 ≤ Gn n σ ∧ Gn n σ ≤ M.Nfun j a t := fun n σ hσ => by
    obtain ⟨h1, -, h3, -⟩ := above_bounds habar ht hc hf hDN hgenN hNnn (dseq_pos ha n)
      (dseq_lt ha n) hσ.1 le_rfl hσ.2
    exact ⟨h1, integral_nonneg_of_ae ((above_tendsto habar ht ha hf hNnn hσ).2.2.1 n), h3⟩
  -- the integrand on the product of dates and paths is integrable
  have hprodh : ∀ n, Integrable (fun q : ℝ × Path =>
      h (t + q.1) * M.abovePart t a j c M.Nfun (dseq a n) q.1 q.2)
      ((volume.restrict (Ioc (0 : ℝ) (M.T - t))).prod (M.P j)) := fun n => by
    have hprod := integrable_abovePart_prod habar ht hc hf hcd hNc (dseq_pos ha n)
      (fun σ hσ => (above_tendsto habar ht ha hf hNnn hσ).2.2.1 n)
      (fun σ hσ => ⟨(hGb n σ hσ).1, (hGb n σ hσ).2.2⟩)
    have hmh : AEStronglyMeasurable (fun q : ℝ × Path => h (t + q.1))
        ((volume.restrict (Ioc (0 : ℝ) (M.T - t))).prod (M.P j)) :=
      (hh.comp (measurable_const.add measurable_fst)).aestronglyMeasurable
    exact hprod.bdd_mul (c := Kh) hmh (ae_of_all _ fun q => by rw [Real.norm_eq_abs]; exact hKh _)
  -- the identity at each level
  have hlevel : ∀ n, ζ j a t = ∫ ω, M.stopVal t a j c ζ (dseq a n) σ1 ω ∂(M.P j) +
      ∫ σ in (0 : ℝ)..(M.T - t), h (t + σ) * Gn n σ := by
    intro n
    have hδ := dseq_pos ha n
    obtain ⟨hII, hI2, hI3, heq⟩ := hDζ (dseq a n) hδ (dseq_lt ha n) σ1 hσ1
    have heq' : ∫ ω, M.stopVal t a j c ζ (dseq a n) σ1 ω ∂(M.P j) =
        ζ j a t + ∫ ω, M.ival t a j c ζ ζa ζt (dseq a n) σ1 ω ∂(M.P j) := heq
    have hival : ∀ᵐ ω ∂(M.P j), M.ival t a j c ζ ζa ζt (dseq a n) σ1 ω =
        -∫ u in (0 : ℝ)..(M.T - t), h (t + u) * M.abovePart t a j c M.Nfun (dseq a n) u ω := by
      filter_upwards [ae_goodPath hf, hII] with ω hω hIIω
      exact ival_zeta_eq habar ht hgenζ hσ1 hh0 hδ
        (continuousOn_Xp (M := M) (t := t) (a := a) (j := j) hH.le hω) hIIω
    have hswap := integral_integral_swap
      (f := fun u ω => h (t + u) * M.abovePart t a j c M.Nfun (dseq a n) u ω) (hprodh n)
    have hival' : ∫ ω, M.ival t a j c ζ ζa ζt (dseq a n) σ1 ω ∂(M.P j) =
        -∫ σ in (0 : ℝ)..(M.T - t), h (t + σ) * Gn n σ := by
      rw [integral_congr_ae hival, integral_neg]
      congr 1
      simp_rw [intervalIntegral.integral_of_le hH.le]
      rw [← hswap]
      refine integral_congr_ae (ae_of_all _ fun σ => ?_)
      simp only [hGn]
      rw [integral_const_mul]
    rw [heq', hival']
    ring
  -- the stopped values vanish in the limit, by part (d)
  have hstop : Tendsto (fun n => ∫ ω, M.stopVal t a j c ζ (dseq a n) σ1 ω ∂(M.P j))
      atTop (𝓝 0) := by
    have hV := hVζ.comp (tendsto_dseq ha)
    refine squeeze_zero_norm (fun n => ?_) hV
    obtain ⟨-, -, hI3, -⟩ := hDζ (dseq a n) (dseq_pos ha n) (dseq_lt ha n) σ1 hσ1
    rw [Real.norm_eq_abs]
    exact abs_integral_stopVal_le habar ht hc hf hσ1 hzero' (dseq_pos ha n) hI3
  -- the integrals in time converge, by dominated convergence
  have hdom : Tendsto (fun n => ∫ σ in (0 : ℝ)..(M.T - t), h (t + σ) * Gn n σ) atTop
      (𝓝 (∫ σ in (0 : ℝ)..(M.T - t), h (t + σ) * M.Gker t a j c σ)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ => Kh * M.Nfun j a t) (Eventually.of_forall fun n => ?_)
      (Eventually.of_forall fun n => ?_) intervalIntegrable_const ?_
    · rw [uIoc_of_le hH.le]
      have hm := (hprodh n).1.integral_prod_right'
      refine hm.congr (ae_of_all _ fun σ => ?_)
      simp only [hGn]
      rw [integral_const_mul]
    · filter_upwards [Measure.ae_ne volume (M.T - t)] with σ hne hσ
      rw [uIoc_of_le hH.le] at hσ
      obtain ⟨-, h0, h1⟩ := hGb n σ ⟨hσ.1.le, lt_of_le_of_ne hσ.2 hne⟩
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h0]
      exact mul_le_mul (hKh _) h1 h0 (le_trans (abs_nonneg _) (hKh 0))
    · filter_upwards [Measure.ae_ne volume (M.T - t)] with σ hne hσ
      rw [uIoc_of_le hH.le] at hσ
      have hlim := (hK1 σ ⟨hσ.1.le, lt_of_le_of_ne hσ.2 hne⟩).2.1
      rw [← gker_eq_alivePart] at hlim
      exact hlim.const_mul (h (t + σ))
  have hsum := hstop.add hdom
  rw [zero_add] at hsum
  have hconst : Tendsto (fun n => ∫ ω, M.stopVal t a j c ζ (dseq a n) σ1 ω ∂(M.P j) +
      ∫ σ in (0 : ℝ)..(M.T - t), h (t + σ) * Gn n σ) atTop (𝓝 (ζ j a t)) :=
    tendsto_const_nhds.congr fun n => hlevel n
  exact tendsto_nhds_unique hconst hsum

end Model

end MFG.Household
