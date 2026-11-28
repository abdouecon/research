import MFGExistence.Prop11iFeedPop
import MFGExistence.Prop11iii

/-!
# Proposition 11 (iii) with the saving rule of part (i)

`prop11_iii_forward` (Prop11iii.lean) proves the forward equation for the law
`G(τ) = law of (a(τ), j(τ))` under any saving rule `s_j(a, τ)` that gives the drift of wealth along
almost every path (hypothesis `hfeed`). Here the hypothesis is discharged for the optimal plan with
the saving rule of part (i):

* `savingRule j a τ = y_j + r(τ) a - c_j(a, τ)` above the limit, where `c_j` is the consumption
  function `cfun` (on its domain `τ ∈ [0, T)`, `savingRule_eq`), and `savingRule j a̲ τ = 0` at the
  limit (`savingRule_limit`);
* `hfeed_opt`: for the optimal plan on `[0, ∞)`, the drift of wealth is `savingRule` at almost every
  date of `[0, T]` and along almost every path (`feedback_pop` above the limit,
  `consumption_at_limit_pop` at the limit);
* `prop11_iii_feedback`: **Proposition 11 (iii)**: `G` solves the forward equation (13) with the
  saving rule of part (i), from `G(0) = G₀`, in the time integrated measure valued sense.
-/

namespace MFG.Household

open MeasureTheory ProbabilityTheory Set Real Filter Topology

namespace Model

variable (M : Model)

/-- **The saving rule of Proposition 11 (i)**: `s_j(a, τ) = y_j + r(τ) a - c_j(a, τ)` above the
limit, and `s_j(a̲, τ) = 0` at the limit. -/
noncomputable def savingRule (j : Bool) (a τ : ℝ) : ℝ :=
  if M.abar < a then M.y j + M.r τ * a - M.cfunM j a τ else 0

lemma savingRule_eq (j : Bool) {a τ : ℝ} (ha : M.abar < a) (hτ : τ ∈ Ico 0 M.T) :
    M.savingRule j a τ = M.y j + M.r τ * a - M.cfun j a τ := by
  unfold savingRule; rw [ite_eq_left ha, M.cfunM_eq j ha hτ]

lemma savingRule_limit (j : Bool) (τ : ℝ) : M.savingRule j M.abar τ = 0 := by
  unfold savingRule; rw [ite_eq_right (lt_irrefl _)]

lemma measurable_savingRule (j : Bool) : Measurable (Function.uncurry (M.savingRule j)) := by
  change Measurable fun p : ℝ × ℝ =>
    if M.abar < p.1 then M.y j + M.r p.2 * p.1 - M.cfunM j p.1 p.2 else 0
  refine Measurable.ite (measurableSet_lt measurable_const measurable_fst) ?_ measurable_const
  exact (measurable_const.add ((M.hr_meas.comp measurable_snd).mul measurable_fst)).sub
    (M.measurable_cfunM j)

/-- **The drift of wealth under the optimal plan is the saving rule of part (i).** -/
theorem hfeed_opt (htail : M.Tail) {ν : Measure IState} [IsProbabilityMeasure ν] {A0 : ℝ}
    (hsupp : M.Supp ν A0) {c : ℝ → IState × Path → ℝ} (hc : IsPPlan c) (hf : M.PFeasI ν c)
    (hJb : M.JI ν c ≠ ⊥) (hopt : M.JI ν c = M.VI ν) :
    ∀ᵐ q ∂(M.pmeasI ν), q.1 ∈ Icc 0 M.T →
      M.y (state q.2.1.2 q.1 q.2.2) + M.r q.1 * M.pw c q.1 q.2 - c q.1 q.2 =
        M.savingRule (state q.2.1.2 q.1 q.2.2) (M.pw c q.1 q.2) q.1 := by
  obtain ⟨hF, hrB, hrV⟩ := M.optr_of_optI htail hsupp hc hf hJb hopt
  have hA := M.feedback_pop htail hsupp hc hF hrB hrV
  have hB := M.consumption_at_limit_pop hc hF
  -- from `[0, T]` to `[0, ∞)`
  have hS : MeasurableSet (Icc (0:ℝ) M.T ×ˢ (univ : Set (IState × Path))) :=
    measurableSet_Icc.prod MeasurableSet.univ
  have hTI : M.pmeasT ν = (M.pmeasI ν).restrict (Icc (0:ℝ) M.T ×ˢ univ) := by
    unfold pmeasT pmeasI
    rw [← Measure.restrict_prod_eq_prod_univ, Measure.restrict_restrict measurableSet_Icc,
      inter_eq_left.mpr Icc_subset_Ici_self]
  rw [hTI] at hA hB
  have hA' := (ae_restrict_iff' hS).mp hA
  have hB' := (ae_restrict_iff' hS).mp hB
  have hfl : ∀ᵐ q ∂(M.pmeasI ν), 0 ≤ q.1 → M.abar ≤ M.pw c q.1 q.2 := by
    have := st_ae_pmeasI_of_ae (M := M) (ν := ν)
      (P := fun p => ∀ σ, 0 ≤ σ → IntervalIntegrable (fun s => c s p) volume 0 σ ∧
        M.abar ≤ M.pw c σ p) hf
    filter_upwards [this] with q hq h0
    exact (hq q.1 h0).2
  -- the endpoints of `[0, T]` are null
  have hends : ∀ᵐ q ∂(M.pmeasI ν), q.1 ≠ 0 ∧ q.1 ≠ M.T := by
    have h1 : ∀ᵐ σ ∂(volume : Measure ℝ), σ ≠ 0 ∧ σ ≠ M.T := by
      have e : {σ : ℝ | ¬(σ ≠ 0 ∧ σ ≠ M.T)} ⊆ {0, M.T} := by
        intro σ hσ
        simp only [mem_ofPred_eq, not_and_or, not_not] at hσ
        rcases hσ with h | h
        · exact Or.inl h
        · exact Or.inr h
      rw [ae_iff]
      exact measure_mono_null e ((Set.toFinite _).measure_zero _)
    have hm : MeasurableSet {q : ℝ × (IState × Path) | q.1 ≠ 0 ∧ q.1 ≠ M.T} :=
      (measurable_fst (measurableSet_singleton (0:ℝ)).compl).inter
        (measurable_fst (measurableSet_singleton M.T).compl)
    unfold pmeasI
    rw [Measure.ae_prod_iff_ae_ae hm]
    filter_upwards [ae_restrict_of_ae h1] with σ hσ
    exact ae_of_all _ fun _ => hσ
  filter_upwards [hA', hB', hfl, hends] with q hqA hqB hqf hqe hqI
  have hqS : q ∈ Icc (0:ℝ) M.T ×ˢ (univ : Set (IState × Path)) := mk_mem_prod hqI (mem_univ _)
  have hqO : q.1 ∈ Ioo 0 M.T :=
    ⟨lt_of_le_of_ne hqI.1 (Ne.symm hqe.1), lt_of_le_of_ne hqI.2 hqe.2⟩
  rcases lt_or_eq_of_le (hqf hqI.1) with hlt | heq
  · rw [M.savingRule_eq _ hlt ⟨hqI.1, hqO.2⟩, hqA hqS hqO hlt]
  · rw [← heq, M.savingRule_limit, hqB hqS hqO heq.symm]
    ring

/-- **Proposition 11 (iii).** For the optimal plan of the population (on `[0, ∞)`, equivalently
the maximizer of `J_r`), the law `G(τ)` of `(a(τ), j(τ))` solves the forward equation (13) in the
time integrated measure valued sense, with the saving rule `s_j(a, τ) = y_j + r(τ) a - c_j(a, τ)`
of part (i) above the limit and `s_j(a̲, τ) = 0` at the limit, from `G(0) = G₀ = ν`: for every
pair of continuously differentiable test functions `φ_j` and every `t ∈ [0, T]`,
`∫ φ dG(t) = ∫ φ dG₀ + ∫₀ᵗ ∫ (φ'_j(a) s_j(a, τ) + λ_j (φ_{-j}(a) - φ_j(a))) dG(τ) dτ`. -/
theorem prop11_iii_feedback (htail : M.Tail) {ν : Measure IState} [IsProbabilityMeasure ν]
    {A0 : ℝ} (hsupp : M.Supp ν A0) {c : ℝ → IState × Path → ℝ} (hc : IsPPlan c)
    (hf : M.PFeasI ν c) (hJb : M.JI ν c ≠ ⊥) (hopt : M.JI ν c = M.VI ν)
    {φ : Bool → ℝ → ℝ} (hφ : ∀ b, ContDiff ℝ 1 (φ b)) {t : ℝ} (ht : t ∈ Icc 0 M.T) :
    ∫ z, φ z.2 z.1 ∂(M.lawG ν c t) = (∫ z, φ z.2 z.1 ∂ν) +
      ∫ τ in (0:ℝ)..t, ∫ z, (deriv (φ z.2) z.1 * M.savingRule z.2 z.1 τ +
        M.lam z.2 * (φ (!z.2) z.1 - φ z.2 z.1)) ∂(M.lawG ν c τ) :=
  M.prop11_iii_forward hsupp hc (st_cons_bound htail hsupp hc hf hJb hopt)
    M.measurable_savingRule (M.hfeed_opt htail hsupp hc hf hJb hopt) hφ ht

end Model

end MFG.Household
