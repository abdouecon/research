import MFGExistence.DPPUpper

/-!
# Step 3 of the proof of Lemma 25: the value is at least the right side of (18)

Fix `η > 0` and the grid `b_k = a̲ + k η`. For each grid point and income state `i`, take a plan
`P i k` from `(b_k, i)` at `t + h` whose payoff is within `ε` of the value. The glued plan follows
`c` on `[t, t + h]` and then `P i k`, where `i` is the income state at `t + h` and `k` the grid
index of wealth at `t + h`, along the path after `t + h`. It is a plan: the index and the state
depend only on the path up to `t + h`. It is feasible: after `t + h` its wealth exceeds the
wealth of `P i k` from `b_k`. Given the path up to `t + h`, its payoff after `t + h` is at least
the payoff of `P i k` from `b_k` (same consumption, higher terminal wealth), which is within `ε` of
`v_i(b_k, t + h) ≥ v_i(a_c(t + h), t + h) - L η` by Step 2. Taking expectations with the Markov
property gives `v_j(a, t) ≥` the right side of (18) minus `e^{-ρh}(L η + ε)` (`dpp_lower`).
-/

namespace MFG.Household

open MeasureTheory ProbabilityTheory Set Real Filter Topology
open scoped ENNReal

namespace Primitives

variable (M : Primitives)

/-! ### The Markov property for functions of the path before and after `h` -/

lemma markov_shift_lintegral (j : Bool) {h : ℝ} (hh : 0 ≤ h) {F : Path × Path → ℝ≥0∞}
    (hF : Measurable F) (hhist : ∀ ω ω', Nice ω → Nice ω' → F (glue h ω ω', ω') = F (ω, ω')) :
    ∫⁻ ω, F (ω, shift h ω) ∂(M.P j) = ∫⁻ ω, ∫⁻ ω', F (ω, ω') ∂(M.P (state j h ω)) ∂(M.P j) := by
  have hG : Measurable fun ω => F (ω, shift h ω) :=
    hF.comp (measurable_id.prodMk (measurable_shift h))
  rw [M.markov_lintegral j hh hG]
  refine lintegral_congr_ae ?_
  filter_upwards [M.ae_nice j] with ω hn
  refine lintegral_congr_ae ?_
  filter_upwards [M.ae_nice (state j h ω)] with ω' hn'
  rw [shift_glue hn hh hn', hhist ω ω' hn hn']

lemma markov_shift_integral (j : Bool) {h : ℝ} (hh : 0 ≤ h) {F : Path × Path → ℝ}
    (hhist : ∀ ω ω', Nice ω → Nice ω' → F (glue h ω ω', ω') = F (ω, ω'))
    (hint : Integrable (fun ω => F (ω, shift h ω)) (M.P j)) :
    ∫ ω, F (ω, shift h ω) ∂(M.P j) = ∫ ω, ∫ ω', F (ω, ω') ∂(M.P (state j h ω)) ∂(M.P j) := by
  rw [M.markov_integral j hh hint]
  refine integral_congr_ae ?_
  filter_upwards [M.ae_nice j] with ω hn
  refine integral_congr_ae ?_
  filter_upwards [M.ae_nice (state j h ω)] with ω' hn'
  rw [shift_glue hn hh hn', hhist ω ω' hn hn']

lemma markov_shift_integrable (j : Bool) {h : ℝ} (hh : 0 ≤ h) {F : Path × Path → ℝ}
    (hhist : ∀ ω ω', Nice ω → Nice ω' → F (glue h ω ω', ω') = F (ω, ω'))
    (hint : Integrable (fun ω => F (ω, shift h ω)) (M.P j)) :
    Integrable (fun ω => ∫ ω', F (ω, ω') ∂(M.P (state j h ω))) (M.P j) := by
  refine (M.markov_integrable j hh hint).2.congr ?_
  filter_upwards [M.ae_nice j] with ω hn
  refine integral_congr_ae ?_
  filter_upwards [M.ae_nice (state j h ω)] with ω' hn'
  rw [shift_glue hn hh hn', hhist ω ω' hn hn']

lemma integrable_shift_of_bound (j : Bool) {h : ℝ} (hh : 0 ≤ h) {F : Path × Path → ℝ}
    (hF : Measurable F) (hhist : ∀ ω ω', Nice ω → Nice ω' → F (glue h ω ω', ω') = F (ω, ω'))
    {B : ℝ} (hB : ∀ᵐ ω ∂(M.P j), ∫⁻ ω', ‖F (ω, ω')‖ₑ ∂(M.P (state j h ω)) ≤ ENNReal.ofReal B) :
    Integrable (fun ω => F (ω, shift h ω)) (M.P j) := by
  refine ⟨(hF.comp (measurable_id.prodMk (measurable_shift h))).aestronglyMeasurable, ?_⟩
  unfold HasFiniteIntegral
  have := M.markov_shift_lintegral j hh (F := fun p => ‖F p‖ₑ) hF.eNorm
    (fun ω ω' hn hn' => by simp only [hhist ω ω' hn hn'])
  rw [this]
  calc ∫⁻ ω, ∫⁻ ω', ‖F (ω, ω')‖ₑ ∂(M.P (state j h ω)) ∂(M.P j) ≤
        ∫⁻ _, ENNReal.ofReal B ∂(M.P j) := lintegral_mono_ae hB
    _ < ∞ := by simp

/-- If, from every state and grid index, a property holds for almost every path, then it holds for
the path after `h`, with the state and the index at `h`, for almost every path. -/
lemma ae_shift_of_ae (j : Bool) {h : ℝ} (hh : 0 ≤ h) {I : Path → Bool × ℕ} (hI : Measurable I)
    (hIst : ∀ ω, (I ω).1 = state j h ω)
    (hIhist : ∀ ω ω', Nice ω → Nice ω' → I (glue h ω ω') = I ω)
    {Good : Bool → ℕ → Path → Prop} (hG : ∀ i k, ∀ᵐ ω' ∂(M.P i), Good i k ω') :
    ∀ᵐ ω ∂(M.P j), Good (I ω).1 (I ω).2 (shift h ω) := by
  obtain ⟨B, hBdef⟩ : ∃ B : Bool × ℕ → Set Path,
      B = fun ik => toMeasurable (M.P ik.1) {ω' | ¬ Good ik.1 ik.2 ω'} := ⟨_, rfl⟩
  have hBm : ∀ ik, MeasurableSet (B ik) := fun ik => by
    rw [hBdef]; exact measurableSet_toMeasurable _ _
  have hB0 : ∀ ik, M.P ik.1 (B ik) = 0 := fun ik => by
    rw [hBdef]; simp only
    rw [measure_toMeasurable]; exact ae_iff.mp (hG ik.1 ik.2)
  have hS : MeasurableSet {p : Path × Path | p.2 ∈ B (I p.1)} := by
    have e : {p : Path × Path | p.2 ∈ B (I p.1)} = ⋃ ik : Bool × ℕ, (I ⁻¹' {ik}) ×ˢ B ik := by
      ext p
      simp only [mem_ofPred_eq, mem_iUnion, mem_prod, mem_preimage, mem_singleton_iff]
      exact ⟨fun hp => ⟨I p.1, rfl, hp⟩, fun ⟨ik, h1, h2⟩ => h1 ▸ h2⟩
    rw [e]
    exact MeasurableSet.iUnion fun ik => (hI (measurableSet_singleton ik)).prod (hBm ik)
  obtain ⟨F, hFdef⟩ : ∃ F : Path × Path → ℝ≥0∞,
      F = {p : Path × Path | p.2 ∈ B (I p.1)}.indicator 1 := ⟨_, rfl⟩
  have hF : Measurable F := by rw [hFdef]; exact measurable_one.indicator hS
  have hhist : ∀ ω ω', Nice ω → Nice ω' → F (glue h ω ω', ω') = F (ω, ω') := by
    intro ω ω' hn hn'
    rw [hFdef]
    have hiff : (glue h ω ω', ω') ∈ {p : Path × Path | p.2 ∈ B (I p.1)} ↔
        (ω, ω') ∈ {p : Path × Path | p.2 ∈ B (I p.1)} := by
      simp only [mem_ofPred_eq]; rw [hIhist ω ω' hn hn']
    by_cases hm : (ω, ω') ∈ {p : Path × Path | p.2 ∈ B (I p.1)}
    · rw [indicator_of_mem hm, indicator_of_mem (hiff.mpr hm)]; rfl
    · rw [indicator_of_notMem hm, indicator_of_notMem (fun h' => hm (hiff.mp h'))]
  have h0 : ∫⁻ ω, F (ω, shift h ω) ∂(M.P j) = 0 := by
    rw [M.markov_shift_lintegral j hh hF hhist]
    have : ∀ ω, ∫⁻ ω', F (ω, ω') ∂(M.P (state j h ω)) = 0 := fun ω => by
      have e : (fun ω' => F (ω, ω')) = (B (I ω)).indicator 1 := by
        funext ω'; rw [hFdef]; simp only [indicator, mem_ofPred_eq, Pi.one_apply]
      rw [e, lintegral_indicator_one (hBm _), ← hIst ω]
      exact hB0 (I ω)
    simp [this]
  have hG : Measurable fun ω => F (ω, shift h ω) :=
    hF.comp (measurable_id.prodMk (measurable_shift h))
  have hz := (lintegral_eq_zero_iff hG).mp h0
  filter_upwards [hz] with ω hω
  change F (ω, shift h ω) = 0 at hω
  by_contra hng
  have hmem : shift h ω ∈ B (I ω) := by
    rw [hBdef]; exact subset_toMeasurable _ _ hng
  have : F (ω, shift h ω) = 1 := by
    rw [hFdef]; simp only [indicator, mem_ofPred_eq, hmem, ite_true, Pi.one_apply]
  rw [this] at hω
  exact one_ne_zero hω

end Primitives

namespace Model

variable (M : Model)

/-! ### The glued plan -/

/-- The plan that follows `c` up to `h` and then `P i k`, where `(i, k) = I ω`, along the path
after `h`. -/
noncomputable def gluedPlan (h : ℝ) (c : ℝ → Path → ℝ) (P : Bool → ℕ → ℝ → Path → ℝ)
    (I : Path → Bool × ℕ) : ℝ → Path → ℝ :=
  fun σ ω => if σ ≤ h then c σ ω else P (I ω).1 (I ω).2 (σ - h) (shift h ω)

section Glued

variable {h : ℝ} {c : ℝ → Path → ℝ} {P : Bool → ℕ → ℝ → Path → ℝ} {I : Path → Bool × ℕ}

lemma gluedPlan_of_le {σ : ℝ} (hσ : σ ≤ h) (ω : Path) : gluedPlan h c P I σ ω = c σ ω := by
  simp [gluedPlan, hσ]

lemma gluedPlan_of_gt {σ : ℝ} (hσ : h < σ) (ω : Path) :
    gluedPlan h c P I σ ω = P (I ω).1 (I ω).2 (σ - h) (shift h ω) := by
  simp [gluedPlan, not_le.mpr hσ]

lemma gluedPlan_add {τ : ℝ} (hτ : 0 < τ) (ω : Path) :
    gluedPlan h c P I (h + τ) ω = P (I ω).1 (I ω).2 τ (shift h ω) := by
  rw [gluedPlan_of_gt (by linarith)]; congr 1; ring

lemma isPlan_gluedPlan (hh : 0 ≤ h) (hc : IsPlan c) (hP : ∀ i k, IsPlan (P i k))
    (hI : Measurable I) (hIhist : ∀ ω ω', Nice ω → Nice ω' → SameHist h ω ω' → I ω = I ω') :
    IsPlan (gluedPlan h c P I) := by
  refine ⟨?_, fun σ ω => ?_, fun σ hσ ω₁ ω₂ h₁ h₂ hs => ?_⟩
  · have hF : Measurable fun q : (Bool × ℕ) × (ℝ × Path) => P q.1.1 q.1.2 q.2.1 q.2.2 :=
      measurable_from_prod_countable_right fun ik => (hP ik.1 ik.2).meas
    have h2 : Measurable fun p : ℝ × Path => P (I p.2).1 (I p.2).2 (p.1 - h) (shift h p.2) :=
      hF.comp ((hI.comp measurable_snd).prodMk
        ((measurable_fst.sub_const h).prodMk ((measurable_shift h).comp measurable_snd)))
    exact Measurable.ite (measurableSet_le measurable_fst measurable_const) hc.meas h2
  · unfold gluedPlan
    split_ifs
    · exact hc.nonneg _ _
    · exact (hP _ _).nonneg _ _
  · rcases le_or_gt σ h with hσh | hσh
    · rw [gluedPlan_of_le hσh, gluedPlan_of_le hσh]
      exact hc.adapted σ hσ ω₁ ω₂ h₁ h₂ hs
    · rw [gluedPlan_of_gt hσh, gluedPlan_of_gt hσh,
        hIhist ω₁ ω₂ h₁ h₂ (sameHist_mono hs hσh.le)]
      have hs' : SameHist (h + (σ - h)) ω₁ ω₂ := by rw [add_sub_cancel]; exact hs
      exact (hP _ _).adapted (σ - h) (by linarith) _ _ (nice_shift h₁ hh) (nice_shift h₂ hh)
        (sameHist_shift h₁ h₂ hh (by linarith) hs')

lemma wealth_gluedPlan_le (y : Bool → ℝ) (D : ℝ → ℝ) (a : ℝ) (j : Bool) {σ : ℝ}
    (hσ : σ ∈ Icc 0 h) (ω : Path) :
    wealth y D a j (gluedPlan h c P I) σ ω = wealth y D a j c σ ω := by
  unfold wealth
  congr 2
  refine intervalIntegral.integral_congr fun τ hτ => ?_
  rw [uIcc_of_le hσ.1] at hτ
  rw [gluedPlan_of_le (le_trans hτ.2 hσ.2)]

lemma intervalIntegrable_gluedPlan (hh : 0 ≤ h) {H' : ℝ} (hH' : 0 ≤ H') {ω : Path}
    (hc : IntervalIntegrable (fun s => c s ω) volume 0 h)
    (hP : IntervalIntegrable (fun s => P (I ω).1 (I ω).2 s (shift h ω)) volume 0 H') :
    IntervalIntegrable (fun s => gluedPlan h c P I s ω) volume 0 (h + H') := by
  have h1 : IntervalIntegrable (fun s => gluedPlan h c P I s ω) volume 0 h := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hh] at hc ⊢
    exact hc.congr_fun (fun s hs => (gluedPlan_of_le hs.2 ω).symm) measurableSet_Ioc
  have h2 : IntervalIntegrable (fun s => gluedPlan h c P I s ω) volume h (h + H') := by
    have := hP.comp_sub_right h
    rw [zero_add, add_comm H' h] at this
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)] at this ⊢
    exact this.congr_fun (fun s hs => (gluedPlan_of_gt hs.1 ω).symm) measurableSet_Ioc
  exact h1.trans h2

end Glued

/-! ### Shifts back in time, and the glued plan after `h` -/

lemma integrableOn_unshift {g : ℝ → ℝ} {h H' : ℝ} (hH'0 : 0 ≤ H')
    (hg : IntegrableOn g (Icc 0 H')) : IntegrableOn (fun σ => g (σ - h)) (Icc h (h + H')) := by
  rw [← intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith : h ≤ h + H')]
  have := ((intervalIntegrable_iff_integrableOn_Icc_of_le hH'0).mpr hg).comp_sub_right h
  rw [zero_add, add_comm H' h] at this
  exact this

lemma ae_unshift {p : ℝ → Prop} {h H' : ℝ} (hp : ∀ᵐ τ ∂(volume.restrict (Icc 0 H')), p τ) :
    ∀ᵐ σ ∂(volume.restrict (Icc h (h + H'))), p (σ - h) := by
  have hmp := (measurePreserving_sub_right (volume : Measure ℝ) h).restrict_preimage
    (measurableSet_Icc (a := (0:ℝ)) (b := H'))
  have e : (fun σ : ℝ => σ - h) ⁻¹' Icc 0 H' = Icc h (h + H') := by
    ext σ
    simp only [mem_preimage, mem_Icc]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩
    · rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩
  rw [e] at hmp
  rw [← hmp.map_eq] at hp
  exact ae_of_ae_map hmp.measurable.aemeasurable hp

lemma wealth_gluedPlan_add {t a h τ : ℝ} (hh : 0 ≤ h) (hτ : 0 ≤ τ) {j : Bool}
    {c : ℝ → Path → ℝ} {P : Bool → ℕ → ℝ → Path → ℝ} {I : Path → Bool × ℕ} {ω : Path}
    (hn : Nice ω) (hIst : (I ω).1 = state j h ω)
    (hIC : IntervalIntegrable (fun s => gluedPlan h c P I s ω) volume 0 (h + τ)) :
    wealth M.y (M.Dt t) a j (gluedPlan h c P I) (h + τ) ω =
      wealth M.y (M.Dt (t + h)) (wealth M.y (M.Dt t) a j c h ω) (I ω).1
        (P (I ω).1 (I ω).2) τ (shift h ω) := by
  rw [M.wealth_split hh hτ hIC (i := (I ω).1) (c' := P (I ω).1 (I ω).2) (ω'' := shift h ω)
      (fun s hs => by rw [hIst]; exact state_shift hn hh j hs.1.le)
      (fun s hs => gluedPlan_add hs.1 ω),
    wealth_gluedPlan_le M.y (M.Dt t) a j ⟨hh, le_rfl⟩ ω]

lemma term_gluedPlan {t a h : ℝ} (hh : 0 ≤ h) (hth : t + h ≤ M.T) {j : Bool}
    {c : ℝ → Path → ℝ} {P : Bool → ℕ → ℝ → Path → ℝ} {I : Path → Bool × ℕ} {ω : Path}
    (hn : Nice ω) (hIst : (I ω).1 = state j h ω)
    (hIC : IntervalIntegrable (fun s => gluedPlan h c P I s ω) volume 0 (M.T - t)) :
    M.term t a j (gluedPlan h c P I) ω =
      M.term (t + h) (wealth M.y (M.Dt t) a j c h ω) (I ω).1 (P (I ω).1 (I ω).2)
        (shift h ω) := by
  have hH'0 : 0 ≤ M.T - (t + h) := by linarith
  have hHe : M.T - t = h + (M.T - (t + h)) := by ring
  rw [hHe] at hIC
  rw [M.term_eq, M.term_eq, hHe, state_shift hn hh j hH'0, ← hIst,
    M.wealth_gluedPlan_add hh hH'0 hn hIst hIC]

lemma wealth_h_le {t a h : ℝ} (ht : t ∈ Icc 0 M.T) (hh : 0 ≤ h) (hth : t + h ≤ M.T) {j : Bool}
    {c : ℝ → Path → ℝ} (hc : IsPlan c) {ω : Path}
    (hI : IntervalIntegrable (fun τ => c τ ω) volume 0 h)
    (hW : M.abar ≤ wealth M.y (M.Dt t) a j c h ω) :
    wealth M.y (M.Dt t) a j c h ω - M.abar ≤ exp (M.rhat * M.T) * ((a - M.abar) + M.K1) := by
  have hbud := M.budget_h ht hh hth (a := a) (j := j) hI
  have hDc : 0 ≤ ∫ τ in (0:ℝ)..h, exp (-M.Dt t τ) * c τ ω :=
    intervalIntegral.integral_nonneg hh fun τ _ => mul_nonneg (exp_pos _).le (hc.nonneg τ ω)
  have h1 : exp (-M.Dt t h) * (wealth M.y (M.Dt t) a j c h ω - M.abar) ≤
      (a - M.abar) + M.K1 := by linarith
  have h2 : exp (M.Dt t h) ≤ exp (M.rhat * M.T) := by
    refine exp_le_exp.mpr ?_
    have := M.Dt_abs_le t h hh
    have := le_abs_self (M.Dt t h)
    have : M.rhat * h ≤ M.rhat * M.T :=
      mul_le_mul_of_nonneg_left (by linarith [ht.1]) M.rhat_nonneg
    linarith
  have h3 : 0 ≤ (a - M.abar) + M.K1 := by
    have := mul_nonneg (exp_pos (-M.Dt t h)).le (sub_nonneg.mpr hW); linarith
  calc wealth M.y (M.Dt t) a j c h ω - M.abar =
        exp (M.Dt t h) * (exp (-M.Dt t h) * (wealth M.y (M.Dt t) a j c h ω - M.abar)) := by
        rw [← mul_assoc, ← exp_add, add_neg_cancel, exp_zero, one_mul]
    _ ≤ exp (M.Dt t h) * ((a - M.abar) + M.K1) := mul_le_mul_of_nonneg_left h1 (exp_pos _).le
    _ ≤ exp (M.rhat * M.T) * ((a - M.abar) + M.K1) := mul_le_mul_of_nonneg_right h2 h3

/-- A bound on the norm of one of countably many integrable functions with finitely many relevant
indices. -/
lemma lintegral_enorm_le_sum {G : Bool × ℕ → Path → ℝ}
    (hG : ∀ ik, Integrable (G ik) (M.P ik.1)) {K : ℕ} {ik : Bool × ℕ} (hk : ik.2 ≤ K) :
    ∫⁻ ω', ‖G ik ω'‖ₑ ∂(M.P ik.1) ≤
      ENNReal.ofReal (∑ i : Bool, ∑ k ∈ Finset.range (K + 1), ∫ ω', ‖G (i, k) ω'‖ ∂(M.P i)) := by
  rw [← ofReal_integral_norm_eq_lintegral_eNorm (hG ik)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : ∫ ω', ‖G ik ω'‖ ∂(M.P ik.1) ≤
      ∑ k ∈ Finset.range (K + 1), ∫ ω', ‖G (ik.1, k) ω'‖ ∂(M.P ik.1) := by
    have := Finset.single_le_sum (f := fun k => ∫ ω', ‖G (ik.1, k) ω'‖ ∂(M.P ik.1))
      (fun k _ => integral_nonneg fun _ => norm_nonneg _)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
    simpa using this
  have h2 : ∑ k ∈ Finset.range (K + 1), ∫ ω', ‖G (ik.1, k) ω'‖ ∂(M.P ik.1) ≤
      ∑ i : Bool, ∑ k ∈ Finset.range (K + 1), ∫ ω', ‖G (i, k) ω'‖ ∂(M.P i) :=
    Finset.single_le_sum (f := fun i => ∑ k ∈ Finset.range (K + 1), ∫ ω', ‖G (i, k) ω'‖ ∂(M.P i))
      (fun i _ => Finset.sum_nonneg fun k _ => integral_nonneg fun _ => norm_nonneg _)
      (Finset.mem_univ ik.1)
  linarith

/-! ### (18) -/

set_option maxHeartbeats 8000000 in
/-- **Step 3 of the proof of Lemma 25, (18).** For a plan that keeps wealth above the limit on
`[t, t + h]`, the value at `t + h` is integrable and the right side of (18) is at most
`v_j(a, t)`. -/
theorem dpp_lower {j : Bool} {a t h : ℝ} {c : ℝ → Path → ℝ} (ht : t ∈ Icc 0 M.T) (hh : 0 ≤ h)
    (hth : t + h ≤ M.T) (ha : M.abar ≤ a) (hc : IsPlan c) (hf : M.FeasibleOn t h a j c)
    (hpos : M.PosCons (M.meas j h) c) (hint : Integrable (M.run c) (M.meas j h)) :
    Integrable (M.contVal j a t h c) (M.P j) ∧ ((M.dppRhs j a t h c : ℝ) : EReal) ≤ M.v j a t := by
  have hcont := M.integrable_contVal ht hh hth hc hf
  refine ⟨hcont, ?_⟩
  obtain ⟨hvb, hvt⟩ := M.step1.1 j a t ha ht
  rw [← EReal.coe_toReal hvt hvb, EReal.coe_le_coe_iff]
  obtain ⟨-, L, hL0, hL⟩ := M.step2
  refine le_of_forall_pos_lt_add fun δ hδ => ?_
  have hH : 0 ≤ M.T - t := by linarith [ht.2]
  have hhH : h ≤ M.T - t := by linarith
  have hH'0 : 0 ≤ M.T - (t + h) := by linarith
  have hHe : M.T - t = h + (M.T - (t + h)) := by ring
  have hth' : t + h ∈ Icc 0 M.T := ⟨by linarith [ht.1], hth⟩
  obtain ⟨ε, hεdef⟩ : ∃ ε : ℝ, ε = δ / 4 := ⟨_, rfl⟩
  obtain ⟨η, hηdef⟩ : ∃ η : ℝ, η = δ / (4 * (L + 1)) := ⟨_, rfl⟩
  have hε : 0 < ε := by rw [hεdef]; positivity
  have hη : 0 < η := by rw [hηdef]; positivity
  have hLη : L * η ≤ δ / 4 := by
    rw [hηdef, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  -- nearly optimal plans from the grid points
  have hb : ∀ k : ℕ, M.abar ≤ M.abar + k * η := fun k => by
    have := Nat.cast_nonneg (α := ℝ) k; nlinarith
  choose P hPplan hPfeas hPbot hPopt using
    fun (i : Bool) (k : ℕ) => M.exists_near_opt i (hb k) hth' hε
  -- the state and the grid index at `h`
  set W : Path → ℝ := fun ω => wealth M.y (M.Dt t) a j c h ω with hWdef
  set I : Path → Bool × ℕ := fun ω => (state j h ω, ⌊(W ω - M.abar) / η⌋₊) with hIdef
  have hWm : Measurable W := M.measurable_wealth_at t a h j hc.meas
  have hIm : Measurable I :=
    (measurable_state_path j h).prodMk (((hWm.sub_const _).div_const _).nat_floor)
  have hIhist : ∀ ω ω', Nice ω → Nice ω' → SameHist h ω ω' → I ω = I ω' := by
    intro ω ω' hn hn' hs
    simp only [hIdef, hWdef]
    rw [state_eq_of_sameHist hs ⟨hh, le_rfl⟩, wealth_congr M.y (M.Dt t) a j hc hh hn hn' hs]
  have hIglue : ∀ ω ω', Nice ω → Nice ω' → I (glue h ω ω') = I ω := fun ω ω' hn hn' =>
    hIhist _ _ (nice_glue hn hh hn') hn (sameHist_glue hn hh hn')
  have hgrid : ∀ ω, M.abar ≤ W ω → M.abar + ((I ω).2 : ℝ) * η ≤ W ω ∧
      W ω - (M.abar + ((I ω).2 : ℝ) * η) ≤ η := by
    intro ω hW
    have h0 : 0 ≤ (W ω - M.abar) / η := div_nonneg (by linarith) hη.le
    have h1 := Nat.floor_le h0
    have h2 := Nat.lt_floor_add_one ((W ω - M.abar) / η)
    have e1 : (W ω - M.abar) / η * η = W ω - M.abar := div_mul_cancel₀ _ hη.ne'
    constructor
    · have := mul_le_mul_of_nonneg_right h1 hη.le
      show M.abar + (⌊(W ω - M.abar) / η⌋₊ : ℝ) * η ≤ W ω
      linarith
    · have := mul_lt_mul_of_pos_right h2 hη
      rw [add_mul, one_mul] at this
      show W ω - (M.abar + (⌊(W ω - M.abar) / η⌋₊ : ℝ) * η) ≤ η
      linarith
  -- the glued plan
  set C := gluedPlan h c P I with hCdef
  have hCP : IsPlan C := isPlan_gluedPlan hh hc hPplan hIm hIhist
  -- almost sure facts along the path up to `h` and along the path after `h`
  have hgood0 : ∀ᵐ ω ∂(M.P j), Nice ω ∧ IntervalIntegrable (fun s => c s ω) volume 0 h ∧
      (∀ σ ∈ Icc 0 h, M.abar ≤ wealth M.y (M.Dt t) a j c σ ω) ∧
      IntegrableOn (fun σ => M.run c (σ, ω)) (Icc 0 h) ∧
      (1 ≤ M.γ → ∀ᵐ σ ∂(volume.restrict (Icc 0 h)), 0 < c σ ω) := by
    filter_upwards [M.ae_nice j, hf, hint.prod_left_ae, M.posCons_ae hc hpos]
      with ω h1 h2 h3 h4
    exact ⟨h1, h2.1, h2.2, h3, h4⟩
  have hgP : ∀ i k, ∀ᵐ ω' ∂(M.P i), Nice ω' ∧
      (IntervalIntegrable (fun s => P i k s ω') volume 0 (M.T - (t + h)) ∧
        ∀ τ ∈ Icc 0 (M.T - (t + h)),
          M.abar ≤ wealth M.y (M.Dt (t + h)) (M.abar + k * η) i (P i k) τ ω') ∧
      IntegrableOn (fun τ => M.run (P i k) (τ, ω')) (Icc 0 (M.T - (t + h))) ∧
      (1 ≤ M.γ → ∀ᵐ τ ∂(volume.restrict (Icc 0 (M.T - (t + h)))), 0 < P i k τ ω') := by
    intro i k
    obtain ⟨hp, hi, -⟩ := M.obj_ne_bot (hPbot i k)
    filter_upwards [M.ae_nice i, hPfeas i k, hi.prod_left_ae, M.posCons_ae (hPplan i k) hp]
      with ω' h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  have hgS := M.ae_shift_of_ae j hh hIm (fun ω => rfl) hIglue hgP
  obtain ⟨Wb, hWbdef⟩ : ∃ Wb, Wb = exp (M.rhat * M.T) * ((a - M.abar) + M.K1) := ⟨_, rfl⟩
  obtain ⟨K, hKdef⟩ : ∃ K : ℕ, K = ⌊Wb / η⌋₊ := ⟨_, rfl⟩
  have hKb : ∀ᵐ ω ∂(M.P j), (I ω).2 ≤ K := by
    filter_upwards [hf] with ω ⟨hI, hw⟩
    have h1 := M.wealth_h_le ht hh hth hc hI (hw h ⟨hh, le_rfl⟩)
    rw [← hWbdef] at h1
    rw [hKdef]
    exact Nat.floor_mono (div_le_div_of_nonneg_right h1 hη.le)
  -- the glued plan along good paths
  have hF2 : ∀ᵐ ω ∂(M.P j), IntervalIntegrable (fun s => C s ω) volume 0 (M.T - t) := by
    filter_upwards [hgood0, hgS] with ω ⟨hn, hI0, _⟩ ⟨_, ⟨hIP, _⟩, _⟩
    rw [hHe]
    exact intervalIntegrable_gluedPlan hh hH'0 hI0 hIP
  have hCfeas : M.Feasible t a j C := by
    filter_upwards [hgood0, hgS, hF2] with ω ⟨hn, hI0, hw0, _⟩ ⟨hns, ⟨hIP, hwP⟩, _⟩ hIC
    refine ⟨hIC, fun σ hσ => ?_⟩
    rcases le_or_gt σ h with hσh | hσh
    · rw [wealth_gluedPlan_le M.y (M.Dt t) a j ⟨hσ.1, hσh⟩ ω]; exact hw0 σ ⟨hσ.1, hσh⟩
    · have hτ : σ - h ∈ Icc 0 (M.T - (t + h)) := ⟨by linarith, by linarith [hσ.2]⟩
      have hIC' : IntervalIntegrable (fun s => C s ω) volume 0 (h + (σ - h)) := by
        refine hIC.mono_set ?_
        rw [uIcc_of_le (by linarith), uIcc_of_le hH]
        exact Icc_subset_Icc le_rfl (by linarith [hσ.2])
      have e := M.wealth_gluedPlan_add (t := t) (a := a) hh hτ.1 hn rfl hIC'
      rw [show h + (σ - h) = σ by ring] at e
      rw [e, M.wealth_affine _ (M.abar + ((I ω).2 : ℝ) * η) (wealth M.y (M.Dt t) a j c h ω)]
      have hWω : M.abar ≤ W ω := hw0 h ⟨hh, le_rfl⟩
      have hg := hgrid ω hWω
      have h1 := hwP (σ - h) hτ
      have h2 := mul_nonneg (exp_pos (M.Dt (t + h) (σ - h))).le (sub_nonneg.mpr hg.1)
      linarith
  -- functions of the state and grid index at `h` and of the path after `h`
  have hGm : ∀ {G : Bool × ℕ → Path → ℝ}, (∀ ik, Measurable (G ik)) →
      Measurable fun p : Path × Path => G (I p.1) p.2 := by
    intro G hG
    have hF : Measurable fun q : (Bool × ℕ) × Path => G q.1 q.2 :=
      measurable_from_prod_countable_right hG
    exact hF.comp ((hIm.comp measurable_fst).prodMk measurable_snd)
  have hshift_int : ∀ {G : Bool × ℕ → Path → ℝ}, (∀ ik, Measurable (G ik)) →
      (∀ ik, Integrable (G ik) (M.P ik.1)) →
      Integrable (fun ω => G (I ω) (shift h ω)) (M.P j) := by
    intro G hGm' hGi
    refine M.integrable_shift_of_bound j hh (F := fun p : Path × Path => G (I p.1) p.2)
      (hGm hGm') (fun ω ω' hn hn' => by simp only [hIglue ω ω' hn hn'])
      (B := ∑ i : Bool, ∑ k ∈ Finset.range (K + 1), ∫ ω', ‖G (i, k) ω'‖ ∂(M.P i)) ?_
    filter_upwards [hKb] with ω hk
    exact M.lintegral_enorm_le_sum (ik := I ω) hGi hk
  have hint_ik : ∀ ik : Bool × ℕ,
      Integrable (M.run (P ik.1 ik.2)) (M.meas ik.1 (M.T - (t + h))) :=
    fun ik => (M.obj_ne_bot (hPbot ik.1 ik.2)).2.1
  have hterm_ik : ∀ ik : Bool × ℕ, Integrable
      (M.term (t + h) (M.abar + (ik.2 : ℝ) * η) ik.1 (P ik.1 ik.2)) (M.P ik.1) :=
    fun ik => (M.obj_ne_bot (hPbot ik.1 ik.2)).2.2
  obtain ⟨Gr, hGrdef⟩ : ∃ Gr : Bool × ℕ → Path → ℝ, Gr = fun ik ω' =>
      ∫ τ in Icc 0 (M.T - (t + h)), M.run (P ik.1 ik.2) (τ, ω') := ⟨_, rfl⟩
  obtain ⟨Gn, hGndef⟩ : ∃ Gn : Bool × ℕ → Path → ℝ, Gn = fun ik ω' =>
      ∫ τ in Icc 0 (M.T - (t + h)), ‖M.run (P ik.1 ik.2) (τ, ω')‖ := ⟨_, rfl⟩
  obtain ⟨Gt, hGtdef⟩ : ∃ Gt : Bool × ℕ → Path → ℝ, Gt = fun ik ω' =>
      M.term (t + h) (M.abar + (ik.2 : ℝ) * η) ik.1 (P ik.1 ik.2) ω' := ⟨_, rfl⟩
  have hGrm : ∀ ik, Measurable (Gr ik) := fun ik => by
    rw [hGrdef]
    exact ((M.measurable_run (hPplan ik.1 ik.2).meas).stronglyMeasurable.integral_prod_left'
      (μ := volume.restrict (Icc 0 (M.T - (t + h))))).measurable
  have hGnm : ∀ ik, Measurable (Gn ik) := fun ik => by
    rw [hGndef]
    exact ((M.measurable_run (hPplan ik.1 ik.2).meas).norm.stronglyMeasurable.integral_prod_left'
      (μ := volume.restrict (Icc 0 (M.T - (t + h))))).measurable
  have hGtm : ∀ ik, Measurable (Gt ik) := fun ik => by
    rw [hGtdef]; exact M.measurable_term (t + h) _ ik.1 (hPplan ik.1 ik.2).meas
  have hGri : ∀ ik, Integrable (Gr ik) (M.P ik.1) := fun ik => by
    rw [hGrdef]; exact (hint_ik ik).integral_prod_right
  have hGni : ∀ ik, Integrable (Gn ik) (M.P ik.1) := fun ik => by
    rw [hGndef]; exact (hint_ik ik).norm.integral_prod_right
  have hGti : ∀ ik, Integrable (Gt ik) (M.P ik.1) := fun ik => by
    rw [hGtdef]; exact hterm_ik ik
  have iRs := hshift_int hGrm hGri
  have iNs := hshift_int hGnm hGni
  have iTs := hshift_int hGtm hGti
  -- the utility of the glued plan along good paths
  have hrunC0 : ∀ σ ω, σ ≤ h → M.run C (σ, ω) = M.run c (σ, ω) := by
    intro σ ω hσ
    show exp (-(M.ρ * σ)) * util M.γ (C σ ω) = exp (-(M.ρ * σ)) * util M.γ (c σ ω)
    rw [hCdef, gluedPlan_of_le hσ]
  have hrunC : ∀ σ ω, h < σ → M.run C (σ, ω) =
      exp (-(M.ρ * h)) * M.run (P (I ω).1 (I ω).2) (σ - h, shift h ω) := by
    intro σ ω hσ
    show exp (-(M.ρ * σ)) * util M.γ (C σ ω) = exp (-(M.ρ * h)) *
      (exp (-(M.ρ * (σ - h))) * util M.γ (P (I ω).1 (I ω).2 (σ - h) (shift h ω)))
    rw [hCdef, gluedPlan_of_gt hσ, ← mul_assoc, ← exp_add]; congr 2; ring
  have hU : Icc 0 (M.T - t) = Icc 0 h ∪ Ioc h (M.T - t) := (Icc_union_Ioc_eq_Icc hh hhH).symm
  have hdisj : Disjoint (Icc 0 h) (Ioc h (M.T - t)) :=
    Set.disjoint_left.mpr fun x h1 h2 => by linarith [h1.2, h2.1]
  have hsub : Ioc h (M.T - t) ⊆ Icc h (h + (M.T - (t + h))) := by
    rw [← hHe]; exact Ioc_subset_Icc_self
  have hsecC : ∀ᵐ ω ∂(M.P j), IntegrableOn (fun σ => M.run C (σ, ω)) (Icc 0 (M.T - t)) ∧
      ∫ σ in Icc 0 (M.T - t), ‖M.run C (σ, ω)‖ ≤ (∫ σ in Icc 0 h, ‖M.run c (σ, ω)‖) +
        exp (-(M.ρ * h)) * Gn (I ω) (shift h ω) ∧
      (1 ≤ M.γ → ∀ᵐ σ ∂(volume.restrict (Icc 0 (M.T - t))), 0 < C σ ω) ∧
      ∫ σ in Icc 0 (M.T - t), M.run C (σ, ω) = (∫ σ in Icc 0 h, M.run c (σ, ω)) +
        exp (-(M.ρ * h)) * Gr (I ω) (shift h ω) := by
    filter_upwards [hgood0, hgS] with ω ⟨hn, hI0, hw0, hr0, hp0⟩ ⟨hns, _, hrP, hpP⟩
    have i1 : IntegrableOn (fun σ => M.run C (σ, ω)) (Icc 0 h) :=
      hr0.congr_fun (fun σ hσ => (hrunC0 σ ω hσ.2).symm) measurableSet_Icc
    have hPsh : IntegrableOn (fun σ => M.run (P (I ω).1 (I ω).2) (σ - h, shift h ω))
        (Icc h (h + (M.T - (t + h)))) :=
      integrableOn_unshift (g := fun τ => M.run (P (I ω).1 (I ω).2) (τ, shift h ω)) hH'0 hrP
    have i2 : IntegrableOn (fun σ => M.run C (σ, ω)) (Ioc h (M.T - t)) :=
      IntegrableOn.congr_fun ((hPsh.mono_set hsub).const_mul (exp (-(M.ρ * h))))
        (fun σ hσ => (hrunC σ ω hσ.1).symm) measurableSet_Ioc
    have hshiftI : ∀ (f : ℝ → ℝ), ∫ σ in Icc h (h + (M.T - (t + h))), f (σ - h) =
        ∫ τ in Icc 0 (M.T - (t + h)), f τ := by
      intro f
      rw [← integral_Icc_shift (fun σ => f (σ - h)) hH'0]
      simp only [add_sub_cancel_left]
    have hIocIcc : ∀ (f : ℝ → ℝ), ∫ σ in Ioc h (M.T - t), f σ =
        ∫ σ in Icc h (h + (M.T - (t + h))), f σ := by
      intro f; rw [← hHe, integral_Icc_eq_integral_Ioc]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hU]; exact i1.union i2
    · rw [hU, setIntegral_union hdisj measurableSet_Ioc i1.norm i2.norm]
      refine add_le_add (le_of_eq (setIntegral_congr_fun measurableSet_Icc fun σ hσ => ?_)) ?_
      · rw [hrunC0 σ ω hσ.2]
      · rw [setIntegral_congr_fun measurableSet_Ioc (g := fun σ => exp (-(M.ρ * h)) *
            ‖M.run (P (I ω).1 (I ω).2) (σ - h, shift h ω)‖) fun σ hσ => by
              simp only
              rw [hrunC σ ω hσ.1, norm_mul, Real.norm_eq_abs (exp _), abs_of_pos (exp_pos _)],
          integral_const_mul, hIocIcc, hshiftI (fun τ => ‖M.run (P (I ω).1 (I ω).2) (τ, shift h ω)‖),
          hGndef]
    · intro hγ
      rw [hU, ae_restrict_union_iff]
      constructor
      · filter_upwards [hp0 hγ, ae_restrict_mem measurableSet_Icc] with σ h1 h2
        rw [hCdef, gluedPlan_of_le h2.2]; exact h1
      · have h1 := ae_unshift (h := h) (hpP hγ)
        have h2 := ae_restrict_of_ae_restrict_of_subset hsub h1
        filter_upwards [h2, ae_restrict_mem measurableSet_Ioc] with σ h3 h4
        rw [hCdef, gluedPlan_of_gt h4.1]; exact h3
    · rw [hU, setIntegral_union hdisj measurableSet_Ioc i1 i2,
        setIntegral_congr_fun measurableSet_Icc (g := fun σ => M.run c (σ, ω))
          fun σ hσ => hrunC0 σ ω hσ.2,
        setIntegral_congr_fun measurableSet_Ioc (g := fun σ => exp (-(M.ρ * h)) *
          M.run (P (I ω).1 (I ω).2) (σ - h, shift h ω)) fun σ hσ => hrunC σ ω hσ.1,
        integral_const_mul, hIocIcc, hshiftI (fun τ => M.run (P (I ω).1 (I ω).2) (τ, shift h ω)),
        hGrdef]
  have hA0 : Integrable (fun ω => ∫ σ in Icc 0 h, ‖M.run c (σ, ω)‖) (M.P j) :=
    hint.norm.integral_prod_right
  have hA : Integrable (fun ω => ∫ σ in Icc 0 h, M.run c (σ, ω)) (M.P j) :=
    hint.integral_prod_right
  have hrunCint : Integrable (M.run C) (M.meas j (M.T - t)) :=
    M.integrable_run_of_sections hCP.meas (hA0.add (iNs.const_mul (exp (-(M.ρ * h)))))
      (hsecC.mono fun ω hω => ⟨hω.1, hω.2.1⟩)
  have hposC : M.PosCons (M.meas j (M.T - t)) C :=
    M.posCons_of_sections hCP.meas (hsecC.mono fun ω hω => hω.2.2.1)
  -- the terminal value of the glued plan
  have hexpH : exp (M.Dt (t + h) (M.T - (t + h))) ≤ exp (M.rhat * M.T) := by
    refine exp_le_exp.mpr ?_
    have := M.Dt_abs_le (t + h) (M.T - (t + h)) hH'0
    have := le_abs_self (M.Dt (t + h) (M.T - (t + h)))
    have : M.rhat * (M.T - (t + h)) ≤ M.rhat * M.T :=
      mul_le_mul_of_nonneg_left (by linarith [hth'.1]) M.rhat_nonneg
    linarith
  have htermC : ∀ᵐ ω ∂(M.P j), Gt (I ω) (shift h ω) ≤ M.term t a j C ω ∧
      M.term t a j C ω ≤ Gt (I ω) (shift h ω) + M.zlo ^ (-M.γ) * (exp (M.rhat * M.T) * η) := by
    filter_upwards [hgood0, hgS, hF2] with ω ⟨hn, hI0, hw0, _⟩ ⟨hns, ⟨hIP, hwP⟩, _⟩ hIC
    have hWω : M.abar ≤ W ω := hw0 h ⟨hh, le_rfl⟩
    obtain ⟨hg1, hg2⟩ := hgrid ω hWω
    rw [hCdef, M.term_gluedPlan hh hth hn rfl hIC, hGtdef]
    dsimp only
    rw [M.term_eq, M.term_eq,
      M.wealth_affine _ (M.abar + ((I ω).2 : ℝ) * η) (wealth M.y (M.Dt t) a j c h ω)]
    have hx := hwP _ ⟨hH'0, le_rfl⟩
    have hE0 : 0 ≤ exp (M.Dt (t + h) (M.T - (t + h))) *
        (wealth M.y (M.Dt t) a j c h ω - (M.abar + ((I ω).2 : ℝ) * η)) :=
      mul_nonneg (exp_pos _).le (by simp only [hWdef] at hg1; linarith)
    have hE1 : exp (M.Dt (t + h) (M.T - (t + h))) *
        (wealth M.y (M.Dt t) a j c h ω - (M.abar + ((I ω).2 : ℝ) * η)) ≤
        exp (M.rhat * M.T) * η :=
      mul_le_mul hexpH (by simp only [hWdef] at hg2; linarith) (by simp only [hWdef] at hg1; linarith)
        (exp_pos _).le
    constructor
    · exact M.termF_mono _ hx (by linarith)
    · have h1 := M.termF_lip (state (I ω).1 (M.T - (t + h)) (shift h ω)) hx
        (le_add_of_nonneg_right hE0)
      have hz := (rpow_pos_of_pos M.zlo_pos (-M.γ)).le
      have h2 := mul_le_mul_of_nonneg_left hE1 hz
      rw [add_sub_cancel_left] at h1
      linarith
  have htermCint : Integrable (M.term t a j C) (M.P j) := by
    refine (iTs.abs.add (integrable_const (M.zlo ^ (-M.γ) * (exp (M.rhat * M.T) * η)))).mono'
      (M.measurable_term t a j hCP.meas).aestronglyMeasurable ?_
    filter_upwards [htermC] with ω hω
    have hz : 0 ≤ M.zlo ^ (-M.γ) * (exp (M.rhat * M.T) * η) :=
      mul_nonneg (rpow_pos_of_pos M.zlo_pos _).le (mul_nonneg (exp_pos _).le hη.le)
    rw [Real.norm_eq_abs, abs_le]
    simp only [Pi.add_apply]
    constructor
    · have := neg_abs_le (Gt (I ω) (shift h ω)); linarith [hω.1]
    · have := le_abs_self (Gt (I ω) (shift h ω)); linarith [hω.2]
  -- the payoff of the glued plan
  have hobjC := M.obj_eq hposC hrunCint htermCint
  have hCb : M.obj t a j C ≠ ⊥ := by rw [hobjC]; exact EReal.coe_ne_bot _
  have hCv : (M.obj t a j C).toReal ≤ (M.v j a t).toReal :=
    EReal.toReal_le_toReal (M.obj_le_v hCP hCfeas) hCb hvt
  -- the payoff after `h` given the path up to `h`
  obtain ⟨Ξ, hΞdef⟩ : ∃ Ξ : Path × Path → ℝ, Ξ = fun p =>
      Gr (I p.1) p.2 + exp (-(M.ρ * (M.T - (t + h)))) * Gt (I p.1) p.2 := ⟨_, rfl⟩
  have hΞhist : ∀ ω ω', Nice ω → Nice ω' → Ξ (glue h ω ω', ω') = Ξ (ω, ω') := by
    intro ω ω' hn hn'; rw [hΞdef]; simp only [hIglue ω ω' hn hn']
  have hΞs : Integrable (fun ω => Ξ (ω, shift h ω)) (M.P j) := by
    rw [hΞdef]; exact iRs.add (iTs.const_mul _)
  have hΞin := M.markov_shift_integrable j hh hΞhist hΞs
  have hΞval : ∀ᵐ ω ∂(M.P j), M.contVal j a t h c ω - (L * η + ε) ≤
      ∫ ω', Ξ (ω, ω') ∂(M.P (state j h ω)) := by
    filter_upwards [hgood0] with ω ⟨hn, hI0, hw0, _⟩
    have hWω : M.abar ≤ W ω := hw0 h ⟨hh, le_rfl⟩
    obtain ⟨hg1, hg2⟩ := hgrid ω hWω
    obtain ⟨hp, hi, htm⟩ := M.obj_ne_bot (hPbot (I ω).1 (I ω).2)
    have hobjP := M.obj_eq hp hi htm
    have e1 : ∫ ω', Ξ (ω, ω') ∂(M.P (state j h ω)) =
        (M.obj (t + h) (M.abar + ((I ω).2 : ℝ) * η) (I ω).1 (P (I ω).1 (I ω).2)).toReal := by
      show ∫ ω', Ξ (ω, ω') ∂(M.P (I ω).1) = _
      rw [hobjP, EReal.toReal_coe, hΞdef]
      simp only
      rw [integral_add (hGri (I ω)) ((hGti (I ω)).const_mul _), integral_const_mul, hGrdef, hGtdef]
      simp only
      rw [meas, integral_prod_symm _ hi]
    rw [e1]
    have h1 := hPopt (I ω).1 (I ω).2
    have h2 := hL (I ω).1 _ _ (t + h) (hb (I ω).2) hg1 hth'
    have h3 : M.contVal j a t h c ω = (M.v (I ω).1 (W ω) (t + h)).toReal := rfl
    have h4 : L * (W ω - (M.abar + ((I ω).2 : ℝ) * η)) ≤ L * η := mul_le_mul_of_nonneg_left hg2 hL0
    linarith
  have hlow : ∫ ω, M.contVal j a t h c ω ∂(M.P j) - (L * η + ε) ≤
      ∫ ω, Ξ (ω, shift h ω) ∂(M.P j) := by
    rw [M.markov_shift_integral j hh hΞhist hΞs]
    have hsubI : Integrable (fun ω => M.contVal j a t h c ω - (L * η + ε)) (M.P j) :=
      hcont.sub (integrable_const _)
    have h1 := integral_mono_ae hsubI hΞin hΞval
    rw [integral_sub hcont (integrable_const _), integral_const, probReal_univ, one_smul] at h1
    exact h1
  -- the payoff of the glued plan, against the right side of (18)
  have hrunCeq : ∫ p, M.run C p ∂(M.meas j (M.T - t)) = (∫ p, M.run c p ∂(M.meas j h)) +
      exp (-(M.ρ * h)) * ∫ ω, Gr (I ω) (shift h ω) ∂(M.P j) := by
    rw [meas, integral_prod_symm _ hrunCint, integral_congr_ae (hsecC.mono fun ω hω => hω.2.2.2),
      integral_add hA (iRs.const_mul _), integral_const_mul, meas, integral_prod_symm _ hint]
  have htermle : ∫ ω, Gt (I ω) (shift h ω) ∂(M.P j) ≤ ∫ ω, M.term t a j C ω ∂(M.P j) :=
    integral_mono_ae iTs htermCint (htermC.mono fun ω hω => hω.1)
  have hΞint : ∫ ω, Ξ (ω, shift h ω) ∂(M.P j) = ∫ ω, Gr (I ω) (shift h ω) ∂(M.P j) +
      exp (-(M.ρ * (M.T - (t + h)))) * ∫ ω, Gt (I ω) (shift h ω) ∂(M.P j) := by
    rw [hΞdef]
    dsimp only
    rw [integral_add iRs (iTs.const_mul _), integral_const_mul]
  have hobjv : (M.obj t a j C).toReal = (∫ p, M.run C p ∂(M.meas j (M.T - t))) +
      exp (-(M.ρ * (M.T - t))) * ∫ ω, M.term t a j C ω ∂(M.P j) := by
    rw [hobjC, EReal.toReal_coe]
  have hexp : exp (-(M.ρ * (M.T - t))) =
      exp (-(M.ρ * h)) * exp (-(M.ρ * (M.T - (t + h)))) := by
    rw [← exp_add]; congr 1; rw [hHe]; ring
  have he1 : exp (-(M.ρ * h)) ≤ 1 := exp_le_one_iff.mpr (by nlinarith [M.hρ])
  have he0 : 0 < exp (-(M.ρ * h)) := exp_pos _
  have hH0 : 0 < exp (-(M.ρ * (M.T - (t + h)))) := exp_pos _
  have key : (∫ p, M.run c p ∂(M.meas j h)) +
      exp (-(M.ρ * h)) * ∫ ω, M.contVal j a t h c ω ∂(M.P j) -
        exp (-(M.ρ * h)) * (L * η + ε) ≤ (M.obj t a j C).toReal := by
    rw [hobjv, hrunCeq, hexp]
    have h1 := mul_le_mul_of_nonneg_left htermle (mul_pos he0 hH0).le
    have h2 := mul_le_mul_of_nonneg_left hlow he0.le
    rw [hΞint] at h2
    nlinarith
  have hδ' : exp (-(M.ρ * h)) * (L * η + ε) < δ := by
    have h1 : exp (-(M.ρ * h)) * (L * η + ε) ≤ L * η + ε :=
      mul_le_of_le_one_left (by have := mul_nonneg hL0 hη.le; linarith) he1
    rw [hεdef] at h1 ⊢
    linarith
  unfold dppRhs
  linarith

end Model

end MFG.Household
