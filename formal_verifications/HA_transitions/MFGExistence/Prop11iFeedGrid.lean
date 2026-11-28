import MFGExistence.Prop11iFeedState

/-!
# The population value is the average of the values of households

"Households solve separate problems, so a feasible plan maximizes `J_r` if and only if it is
optimal for almost every household." The direction needed here is the lower bound
`Vr ν ≥ ∫ v_j(a, 0) dν(a, j)` (`Vr_ge_integral_v`): households follow nearly optimal plans chosen
on a wealth grid, which loses at most `L η + ε` by the Lipschitz bound on the value (Step 2 of the
proof of Lemma 25); the construction is the one of `lk_grid` for the problem with horizon `T`.
-/

namespace MFG.Household

open MeasureTheory ProbabilityTheory Set Real Filter Topology

namespace Model

variable (M : Model)

lemma valF_bound {A0 : ℝ} : ∃ B : ℝ, ∀ j a, M.abar ≤ a → a ≤ A0 → |(M.v j a 0).toReal| ≤ B := by
  obtain ⟨-, C, ϑ, hC, hϑ0, hϑ1, hgrow⟩ := M.step1
  refine ⟨C * (1 + (max (A0 - M.abar) 0) ^ ϑ), fun j a ha haA => ?_⟩
  have h := hgrow j a 0 ha ⟨le_rfl, M.hT.le⟩
  refine le_trans h (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) hC)
  exact rpow_le_rpow (by linarith) (le_trans (by linarith) (le_max_left _ _)) hϑ0

lemma integrable_v0 {ν : Measure IState} [IsProbabilityMeasure ν] {A0 : ℝ} (hs : M.Supp ν A0) :
    Integrable (fun x : IState => (M.v x.2 x.1 0).toReal) ν := by
  have hm : Measurable fun x : IState => (M.v x.2 x.1 0).toReal := by
    have := (M.measurable_valF (s := 0) ⟨le_rfl, M.hT.le⟩).comp
      (measurable_snd.prodMk measurable_fst (α := IState))
    exact this
  obtain ⟨B, hB⟩ := M.valF_bound (A0 := A0)
  refine (integrable_const B).mono' hm.aestronglyMeasurable ?_
  filter_upwards [hs] with x hx
  rw [Real.norm_eq_abs]
  exact hB x.2 x.1 hx.1 hx.2

set_option maxHeartbeats 4000000 in
-- the grid construction keeps many integrability facts in context
/-- **The value of the population is at least the average value of its households.** -/
theorem Vr_ge_integral_v (htail : M.Tail) {ν : Measure IState} [IsProbabilityMeasure ν]
    {A0 : ℝ} (hs : M.Supp ν A0) :
    (∫ x, (M.v x.2 x.1 0).toReal ∂ν) ≤ (M.Vr ν).toReal := by
  have hVt : M.Vr ν ≠ ⊤ := by rw [M.Vr_eq_VI htail hs]; exact M.VI_ne_top htail hs
  obtain ⟨-, L, hL0, hL⟩ := M.step2
  have h0T : (0:ℝ) ∈ Icc 0 M.T := ⟨le_rfl, M.hT.le⟩
  have hT0 : M.T - 0 = M.T := sub_zero _
  refine le_of_forall_pos_lt_add fun δ hδ => ?_
  obtain ⟨ε, hεdef⟩ : ∃ ε : ℝ, ε = δ / 4 := ⟨_, rfl⟩
  obtain ⟨η, hηdef⟩ : ∃ η : ℝ, η = δ / (4 * (L + 1)) := ⟨_, rfl⟩
  have hε : 0 < ε := by rw [hεdef]; positivity
  have hη : 0 < η := by rw [hηdef]; positivity
  have hLη : L * η ≤ δ / 4 := by
    rw [hηdef, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hb : ∀ k : ℕ, M.abar ≤ M.abar + k * η := fun k => by
    have := Nat.cast_nonneg (α := ℝ) k; nlinarith
  -- nearly optimal plans from the grid points at date zero
  choose P hPplan hPfeas hPbot hPopt using
    fun (i : Bool) (k : ℕ) => M.exists_near_opt i (hb k) h0T hε
  have hPpos : ∀ i k, M.PosCons (M.meas i M.T) (P i k) ∧
      Integrable (M.run (P i k)) (M.meas i M.T) ∧
      Integrable (M.term 0 (M.abar + k * η) i (P i k)) (M.P i) := fun i k => by
    have := M.obj_ne_bot (hPbot i k); rwa [hT0] at this
  -- the grid index of initial wealth
  set I : IState → Bool × ℕ := fun x => (x.2, ⌊(x.1 - M.abar) / η⌋₊) with hIdef
  have hIm : Measurable I :=
    measurable_snd.prodMk (((measurable_fst.sub_const _).div_const _).nat_floor)
  have hI1 : ∀ x, (I x).1 = x.2 := fun _ => rfl
  have hgrid : ∀ x : IState, M.abar ≤ x.1 → M.abar + ((I x).2 : ℝ) * η ≤ x.1 ∧
      x.1 - (M.abar + ((I x).2 : ℝ) * η) ≤ η := by
    intro x hx
    have h0 : 0 ≤ (x.1 - M.abar) / η := div_nonneg (by linarith) hη.le
    have h1 := Nat.floor_le h0
    have h2 := Nat.lt_floor_add_one ((x.1 - M.abar) / η)
    have e1 : (x.1 - M.abar) / η * η = x.1 - M.abar := div_mul_cancel₀ _ hη.ne'
    constructor
    · have := mul_le_mul_of_nonneg_right h1 hη.le
      change M.abar + (⌊(x.1 - M.abar) / η⌋₊ : ℝ) * η ≤ x.1
      linarith
    · have := mul_lt_mul_of_pos_right h2 hη
      rw [add_mul, one_mul] at this
      change x.1 - (M.abar + (⌊(x.1 - M.abar) / η⌋₊ : ℝ) * η) ≤ η
      linarith
  obtain ⟨K, hKdef⟩ : ∃ K : ℕ, K = ⌊(A0 - M.abar) / η⌋₊ := ⟨_, rfl⟩
  have hKb : ∀ᵐ x ∂ν, (I x).2 ≤ K := by
    filter_upwards [hs] with x hx
    rw [hKdef]
    exact Nat.floor_mono (div_le_div_of_nonneg_right (by linarith [hx.2]) hη.le)
  -- the population plan
  set cG : ℝ → IState × Path → ℝ := fun σ p => P (I p.1).1 (I p.1).2 σ p.2 with hcGdef
  have hcGP : IsPPlan cG := by
    refine ⟨?_, fun σ p => (hPplan _ _).nonneg _ _,
      fun σ hσ x ω ω' hn hn' hsh => (hPplan (I x).1 (I x).2).adapted σ hσ ω ω' hn hn' hsh⟩
    have hF : Measurable fun z : (Bool × ℕ) × (ℝ × Path) => P z.1.1 z.1.2 z.2.1 z.2.2 :=
      measurable_from_prod_countable_right
        (f := fun z : (Bool × ℕ) × (ℝ × Path) => P z.1.1 z.1.2 z.2.1 z.2.2)
        fun ik => (hPplan ik.1 ik.2).meas
    exact hF.comp ((hIm.comp measurable_snd.fst).prodMk (measurable_fst.prodMk measurable_snd.snd))
  have hfam := M.lk_ae_family ν hIm hI1 (Good := fun i k ω =>
      IntervalIntegrable (fun τ => P i k τ ω) volume 0 (M.T - 0) ∧
        ∀ σ ∈ Icc 0 (M.T - 0), M.abar ≤ wealth M.y (M.Dt 0) (M.abar + k * η) i (P i k) σ ω)
    (fun i k => hPfeas i k)
  have hwG : ∀ p : IState × Path, M.abar ≤ p.1.1 → ∀ σ, 0 ≤ σ →
      M.pw cG σ p = wealth M.y (M.Dt 0) (M.abar + ((I p.1).2 : ℝ) * η) (I p.1).1
        (P (I p.1).1 (I p.1).2) σ p.2 + exp (M.Dt 0 σ) * (p.1.1 - (M.abar + ((I p.1).2 : ℝ) * η)) :=
    fun p _ σ _ => M.wealth_affine _ _ _ _ _ _ _
  have hcGF : M.PFeas ν cG := by
    filter_upwards [hfam, M.ae_popP_of_ae hs] with p hp hx
    rw [hT0] at hp
    refine ⟨hp.1, fun σ hσ => ?_⟩
    have hg := hgrid p.1 hx.1
    rw [hwG p hx.1 σ hσ.1]
    have := mul_nonneg (exp_pos (M.Dt 0 σ)).le (sub_nonneg.mpr hg.1)
    have := hp.2 σ hσ
    linarith
  have hposG : M.PPos (M.pmeasT ν) cG := by
    intro hγ
    have hf2 := M.lk_ae_family ν hIm hI1
      (Good := fun i k ω => ∀ᵐ σ ∂(volume.restrict (Icc (0:ℝ) M.T)), 0 < P i k σ ω)
      (fun i k => (M.posCons_ae (μ := volume.restrict (Icc (0:ℝ) M.T)) (hPplan i k)
        (hPpos i k).1).mono fun ω hω => hω hγ)
    have hmeas : MeasurableSet {q : ℝ × (IState × Path) | 0 < cG q.1 q.2} :=
      measurableSet_lt measurable_const hcGP.meas
    rw [pmeasT, Measure.ae_prod_iff_ae_ae hmeas]
    exact (Measure.ae_ae_comm (μ := volume.restrict (Icc (0:ℝ) M.T)) (ν := M.popP ν)
      (p := fun σ p => 0 < cG σ p) hmeas).mpr hf2
  have hsecI := M.lk_ae_family ν hIm hI1 (Good := fun i k ω =>
      Integrable (fun σ => M.run (P i k) (σ, ω)) (volume.restrict (Icc (0:ℝ) M.T)))
    (fun i k => (hPpos i k).2.1.prod_left_ae)
  have hGnm : ∀ ik : Bool × ℕ, Measurable fun ω =>
      ∫ σ, ‖M.run (P ik.1 ik.2) (σ, ω)‖ ∂(volume.restrict (Icc (0:ℝ) M.T)) := fun ik =>
    ((M.measurable_run (hPplan ik.1 ik.2).meas).norm.stronglyMeasurable.integral_prod_left'
      (μ := volume.restrict (Icc (0:ℝ) M.T))).measurable
  have hGni : ∀ ik : Bool × ℕ, Integrable (fun ω =>
      ∫ σ, ‖M.run (P ik.1 ik.2) (σ, ω)‖ ∂(volume.restrict (Icc (0:ℝ) M.T))) (M.P ik.1) :=
    fun ik => (hPpos ik.1 ik.2).2.1.norm.integral_prod_right
  have hGrm : ∀ ik : Bool × ℕ, Measurable fun ω =>
      ∫ σ, M.run (P ik.1 ik.2) (σ, ω) ∂(volume.restrict (Icc (0:ℝ) M.T)) := fun ik =>
    ((M.measurable_run (hPplan ik.1 ik.2).meas).stronglyMeasurable.integral_prod_left'
      (μ := volume.restrict (Icc (0:ℝ) M.T))).measurable
  have hGri : ∀ ik : Bool × ℕ, Integrable (fun ω =>
      ∫ σ, M.run (P ik.1 ik.2) (σ, ω) ∂(volume.restrict (Icc (0:ℝ) M.T))) (M.P ik.1) :=
    fun ik => (hPpos ik.1 ik.2).2.1.integral_prod_right
  have hintG : Integrable (M.prun cG) (M.pmeasT ν) := by
    refine (integrable_prod_iff' (M.measurable_prun hcGP.meas).aestronglyMeasurable).mpr
      ⟨hsecI, ?_⟩
    exact M.lk_integrable_family ν hIm hI1 hKb hGnm hGni
  have htermG := M.lk_integrable_pterm hs hcGP hcGF
  -- the payoff of the population plan
  obtain ⟨R, hRdef⟩ : ∃ R : Bool × ℕ → ℝ, R = fun ik =>
      ∫ ω, ∫ σ, M.run (P ik.1 ik.2) (σ, ω) ∂(volume.restrict (Icc (0:ℝ) M.T)) ∂(M.P ik.1) :=
    ⟨_, rfl⟩
  have hpopI : Integrable (fun p : IState × Path =>
      ∫ σ, M.run (P (I p.1).1 (I p.1).2) (σ, p.2) ∂(volume.restrict (Icc (0:ℝ) M.T)))
      (ν ⊗ₘ M.initKer) := M.lk_integrable_family ν hIm hI1 hKb hGrm hGri
  have hval : ∫ q, M.prun cG q ∂(M.pmeasT ν) = ∫ x, R (I x) ∂ν := by
    rw [pmeasT, integral_prod_symm _ hintG]
    have e : (fun p : IState × Path => ∫ σ, M.prun cG (σ, p) ∂(volume.restrict (Icc (0:ℝ) M.T))) =
        fun p : IState × Path =>
          ∫ σ, M.run (P (I p.1).1 (I p.1).2) (σ, p.2) ∂(volume.restrict (Icc (0:ℝ) M.T)) := rfl
    rw [e, popP, Measure.integral_compProd hpopI]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    rw [hRdef]
    rfl
  -- the terminal payoff is at least the one from the grid point
  obtain ⟨Tm, hTmdef⟩ : ∃ Tm : Bool × ℕ → Path → ℝ,
      Tm = fun ik ω => M.term 0 (M.abar + (ik.2 : ℝ) * η) ik.1 (P ik.1 ik.2) ω := ⟨_, rfl⟩
  have hTmm : ∀ ik, Measurable (Tm ik) := fun ik => by
    rw [hTmdef]; exact M.measurable_term 0 _ ik.1 (hPplan ik.1 ik.2).meas
  have hTmi : ∀ ik, Integrable (Tm ik) (M.P ik.1) := fun ik => by
    rw [hTmdef]; exact (hPpos ik.1 ik.2).2.2
  have hTpop := M.lk_integrable_family ν hIm hI1 hKb hTmm hTmi
  have hterm_ge : ∀ᵐ p ∂(M.popP ν), Tm (I p.1) p.2 ≤ M.pterm cG p := by
    filter_upwards [hfam, M.ae_popP_of_ae hs] with p hp hx
    rw [hT0] at hp
    have hg := hgrid p.1 hx.1
    have hwT := hp.2 M.T ⟨M.hT.le, le_rfl⟩
    rw [hTmdef]
    dsimp only
    unfold pterm
    rw [M.term_eq, hwG p hx.1 M.T M.hT.le, hT0]
    have := mul_nonneg (exp_pos (M.Dt 0 M.T)).le (sub_nonneg.mpr hg.1)
    exact M.termF_mono _ hwT (by linarith)
  have hTval : ∫ x, (∫ ω, Tm (I x) ω ∂(M.P x.2)) ∂ν ≤ ∫ p, M.pterm cG p ∂(M.popP ν) := by
    have h1 := integral_mono_ae hTpop htermG hterm_ge
    rw [popP, Measure.integral_compProd hTpop] at h1
    exact h1
  -- the objective of the grid plans
  have hobjG : ∀ ik : Bool × ℕ, (M.obj 0 (M.abar + (ik.2 : ℝ) * η) ik.1 (P ik.1 ik.2)).toReal =
      R ik + exp (-(M.ρ * M.T)) * ∫ ω, Tm ik ω ∂(M.P ik.1) := by
    intro ik
    have h := hPpos ik.1 ik.2
    have e := M.obj_eq (c := P ik.1 ik.2) (t := 0) (a := M.abar + (ik.2 : ℝ) * η) (j := ik.1)
      (by rw [hT0]; exact h.1) (by rw [hT0]; exact h.2.1) h.2.2
    rw [e, EReal.toReal_coe, hT0, hRdef, hTmdef]
    simp only
    rw [meas, integral_prod_symm _ (by have := h.2.1; rwa [meas] at this)]
  have hJG := M.Jr_eq hposG hintG htermG
  have hJle : (M.Jr ν cG).toReal ≤ (M.Vr ν).toReal :=
    EReal.toReal_le_toReal (M.Jr_le_Vr hcGP hcGF) (by rw [hJG]; exact EReal.coe_ne_bot _) hVt
  rw [hJG, EReal.toReal_coe, hval] at hJle
  -- the average value is close to the payoff of the grid plans
  have hRm : Measurable fun x : IState => R (I x) := (measurable_of_countable R).comp hIm
  have hRi : Integrable (fun x : IState => R (I x)) ν := by
    refine (integrable_const (∑ i : Bool, ∑ k ∈ Finset.range (K + 1), |R (i, k)|)).mono'
      hRm.aestronglyMeasurable ?_
    filter_upwards [hKb] with x hx
    rw [Real.norm_eq_abs]
    have h1 : |R (I x)| ≤ ∑ k ∈ Finset.range (K + 1), |R ((I x).1, k)| := by
      have := Finset.single_le_sum (f := fun k => |R ((I x).1, k)|) (fun k _ => abs_nonneg _)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hx))
      simpa using this
    have h2 : ∑ k ∈ Finset.range (K + 1), |R ((I x).1, k)| ≤
        ∑ i : Bool, ∑ k ∈ Finset.range (K + 1), |R (i, k)| :=
      Finset.single_le_sum (f := fun i => ∑ k ∈ Finset.range (K + 1), |R (i, k)|)
        (fun i _ => Finset.sum_nonneg fun k _ => abs_nonneg _) (Finset.mem_univ (I x).1)
    linarith
  have hTxi : Integrable (fun x : IState => ∫ ω, Tm (I x) ω ∂(M.P x.2)) ν := by
    have := hTpop.integral_compProd
    exact this
  have hvI := M.integrable_v0 hs
  have hlow : ∫ x, (M.v x.2 x.1 0).toReal ∂ν - (L * η + ε) ≤
      ∫ x, (R (I x) + exp (-(M.ρ * M.T)) * ∫ ω, Tm (I x) ω ∂(M.P x.2)) ∂ν := by
    have h1 : ∫ x, ((M.v x.2 x.1 0).toReal - (L * η + ε)) ∂ν ≤
        ∫ x, (R (I x) + exp (-(M.ρ * M.T)) * ∫ ω, Tm (I x) ω ∂(M.P x.2)) ∂ν := by
      refine integral_mono_ae (hvI.sub (integrable_const _)) (hRi.add (hTxi.const_mul _)) ?_
      filter_upwards [hs] with x hx
      obtain ⟨hg1, hg2⟩ := hgrid x hx.1
      have hopt := hPopt (I x).1 (I x).2
      rw [hobjG (I x)] at hopt
      have hlip := hL x.2 (M.abar + ((I x).2 : ℝ) * η) x.1 0 (hb (I x).2) hg1 h0T
      have hLd : L * (x.1 - (M.abar + ((I x).2 : ℝ) * η)) ≤ L * η :=
        mul_le_mul_of_nonneg_left hg2 hL0
      have e : (I x).1 = x.2 := rfl
      rw [e] at hopt
      linarith
    rw [integral_sub hvI (integrable_const _), integral_const, probReal_univ, one_smul] at h1
    exact h1
  have hsplit : ∫ x, (R (I x) + exp (-(M.ρ * M.T)) * ∫ ω, Tm (I x) ω ∂(M.P x.2)) ∂ν =
      (∫ x, R (I x) ∂ν) + exp (-(M.ρ * M.T)) * ∫ x, (∫ ω, Tm (I x) ω ∂(M.P x.2)) ∂ν := by
    rw [integral_add hRi (hTxi.const_mul _), integral_const_mul]
  rw [hsplit] at hlow
  have hTv := mul_le_mul_of_nonneg_left hTval (exp_pos (-(M.ρ * M.T))).le
  have : L * η + ε < δ := by rw [hεdef] at *; linarith
  linarith

end Model

end MFG.Household
