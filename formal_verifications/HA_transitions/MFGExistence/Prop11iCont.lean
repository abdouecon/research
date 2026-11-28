import MFGExistence.Prop11iLimit

/-!
# Proposition 11 (i): the continuation of an optimal plan, and the first order condition along
the path

The proof of Proposition 11 (i) derives the first order condition `u'(c*(t)) = ∂ₐ v_j(a*(t), t)`
at every date along the household's path. This file proves it in the following form.

* `obj_split`: the payoff of a feasible plan from `(a, j, t)` is the utility on `[0, h]` plus the
  discounted expected payoff of its continuation from the state at `t + h` (the computation in the
  proof of `dpp_upper`, kept as an equality);
* `cont_optimal`: **the continuation of an optimal plan is optimal** (Bellman's principle): for
  almost every path, the continuation after `h` is optimal from the state `(a*(t+h), j(t+h))` at
  `t + h` (from `obj_split` and both halves of the dynamic programming principle (18));
* `foc_along_path`: for every date `t + h < T`, along almost every path with `a*(t+h) > a̲`, the
  continuation of the optimal plan satisfies the first order condition of `foc_limit` at its
  starting date: its average marginal utility over `[0, τ]` tends to `∂ₐ v_{j(t+h)}(a*(t+h), t+h)`,
  that is, `u'(c*(t+h)) = u'(c_{j(t+h)}(a*(t+h), t+h))`.
-/

namespace MFG.Household

open MeasureTheory ProbabilityTheory Set Real Filter Topology

namespace Model

variable (M : Model)

-- the proof follows the long proof of `dpp_upper`, which needs the same limit
set_option maxHeartbeats 2000000 in
/-- **The payoff of a plan, split at `t + h`.** For a feasible plan with a finite payoff, along
almost every path the continuation after `h` is feasible from the state at `t + h`, has a finite
payoff at most the value there, and the payoff of the plan is the utility on `[0, h]` plus the
discounted expected payoff of the continuation. -/
theorem obj_split {j : Bool} {a t h : ℝ} {c : ℝ → Path → ℝ} (ht : t ∈ Icc 0 M.T) (hh : 0 ≤ h)
    (hth : t + h ≤ M.T) (hc : IsPlan c) (hf : M.Feasible t a j c) (hobj : M.obj t a j c ≠ ⊥) :
    (∀ᵐ ω ∂(M.P j), M.Feasible (t + h) (wealth M.y (M.Dt t) a j c h ω) (state j h ω)
        (contPlan h c ω) ∧
      M.obj (t + h) (wealth M.y (M.Dt t) a j c h ω) (state j h ω) (contPlan h c ω) ≠ ⊥ ∧
      (M.obj (t + h) (wealth M.y (M.Dt t) a j c h ω) (state j h ω) (contPlan h c ω)).toReal ≤
        M.contVal j a t h c ω) ∧
    Integrable (fun ω => (M.obj (t + h) (wealth M.y (M.Dt t) a j c h ω) (state j h ω)
      (contPlan h c ω)).toReal) (M.P j) ∧
    (M.obj t a j c).toReal = (∫ p, M.run c p ∂(M.meas j h)) +
      exp (-(M.ρ * h)) * ∫ ω, (M.obj (t + h) (wealth M.y (M.Dt t) a j c h ω) (state j h ω)
        (contPlan h c ω)).toReal ∂(M.P j) := by
  have hH : 0 ≤ M.T - t := by linarith [ht.2]
  have hhH : h ≤ M.T - t := by linarith
  have hH'0 : 0 ≤ M.T - (t + h) := by linarith
  have hHe : M.T - t = h + (M.T - (t + h)) := by ring
  have hth' : t + h ∈ Icc 0 M.T := ⟨by linarith [ht.1], hth⟩
  obtain ⟨hpos, hint, hterm⟩ := M.obj_ne_bot hobj
  have hint_h := M.integrable_run_mono hhH hint
  obtain ⟨eH, iH⟩ := M.integral_meas hH hint
  obtain ⟨eh, ih⟩ := M.integral_meas hh hint_h
  obtain ⟨Φ, hΦdef⟩ : ∃ Φ : Path → ℝ, Φ = fun ω => (∫ σ in (0:ℝ)..(M.T - t), M.run c (σ, ω)) -
      (∫ σ in (0:ℝ)..h, M.run c (σ, ω)) + exp (-(M.ρ * (M.T - t))) * M.term t a j c ω :=
    ⟨_, rfl⟩
  have hΦ : Integrable Φ (M.P j) := by rw [hΦdef]; exact (iH.sub ih).add (hterm.const_mul _)
  have hsubI : Integrable (fun ω => (∫ σ in (0:ℝ)..(M.T - t), M.run c (σ, ω)) -
      ∫ σ in (0:ℝ)..h, M.run c (σ, ω)) (M.P j) := iH.sub ih
  have hobj_eq : (M.obj t a j c).toReal =
      (∫ p, M.run c p ∂(M.meas j h)) + ∫ ω, Φ ω ∂(M.P j) := by
    rw [M.obj_eq hpos hint hterm, EReal.toReal_coe, eH, eh]
    simp only [hΦdef]
    rw [integral_add hsubI (hterm.const_mul _), integral_sub iH ih, integral_const_mul]
    ring
  obtain ⟨N, hNdef⟩ : ∃ N : Path → ℝ, N = fun ω => ∫ σ in Icc 0 (M.T - t), ‖M.run c (σ, ω)‖ :=
    ⟨_, rfl⟩
  have hN : Integrable N (M.P j) := by rw [hNdef]; exact hint.norm.integral_prod_right
  have hgood : ∀ᵐ ω ∂(M.P j), (IntervalIntegrable (fun τ => c τ ω) volume 0 (M.T - t) ∧
      ∀ σ ∈ Icc 0 (M.T - t), M.abar ≤ wealth M.y (M.Dt t) a j c σ ω) ∧
      IntegrableOn (fun σ => M.run c (σ, ω)) (Icc 0 (M.T - t)) ∧
      (1 ≤ M.γ → ∀ᵐ σ ∂(volume.restrict (Icc 0 (M.T - t))), 0 < c σ ω) := by
    filter_upwards [hf, hint.prod_left_ae, M.posCons_ae hc hpos] with ω h2 h3 h4
    exact ⟨h2, h3, h4⟩
  -- along almost every path: the continuation, its payoff, and the Markov property
  have key : ∀ᵐ ω ∂(M.P j),
      M.Feasible (t + h) (wealth M.y (M.Dt t) a j c h ω) (state j h ω) (contPlan h c ω) ∧
      M.obj (t + h) (wealth M.y (M.Dt t) a j c h ω) (state j h ω) (contPlan h c ω) ≠ ⊥ ∧
      (M.obj (t + h) (wealth M.y (M.Dt t) a j c h ω) (state j h ω) (contPlan h c ω)).toReal ≤
        M.contVal j a t h c ω ∧
      ∫ ω', Φ (glue h ω ω') ∂(M.P (state j h ω)) = exp (-(M.ρ * h)) *
        (M.obj (t + h) (wealth M.y (M.Dt t) a j c h ω) (state j h ω) (contPlan h c ω)).toReal := by
    filter_upwards [M.ae_nice j, hf, M.markov_ae j hh hgood, (M.markov_integrable j hh hΦ).1,
      (M.markov_integrable j hh hterm).1, (M.markov_integrable j hh hN).1]
      with ω hn hfω hgω hΦω htω hNω
    obtain ⟨i, hi⟩ : ∃ i, i = state j h ω := ⟨_, rfl⟩
    obtain ⟨W, hWdef⟩ : ∃ W, W = wealth M.y (M.Dt t) a j c h ω := ⟨_, rfl⟩
    have hW : M.abar ≤ W := by rw [hWdef]; exact hfω.2 h ⟨hh, hhH⟩
    rw [← hi, ← hWdef]
    rw [← hi] at hgω hΦω htω hNω
    have hcωP : IsPlan (contPlan h c ω) := isPlan_contPlan hh hc hn
    have hgood' : ∀ᵐ ω' ∂(M.P i), Nice ω' ∧
        (IntervalIntegrable (fun τ => c τ (glue h ω ω')) volume 0 (M.T - t) ∧
          ∀ σ ∈ Icc 0 (M.T - t), M.abar ≤ wealth M.y (M.Dt t) a j c σ (glue h ω ω')) ∧
        IntegrableOn (fun σ => M.run c (σ, glue h ω ω')) (Icc 0 (M.T - t)) ∧
        (1 ≤ M.γ → ∀ᵐ σ ∂(volume.restrict (Icc 0 (M.T - t))), 0 < c σ (glue h ω ω')) := by
      filter_upwards [hgω, M.ae_nice i] with ω' h1 h2 using ⟨h2, h1⟩
    have hsub : Icc h (h + (M.T - (t + h))) ⊆ Icc 0 (M.T - t) := by
      rw [← hHe]; exact Icc_subset_Icc hh le_rfl
    have hrunω : ∀ τ ω', M.run (contPlan h c ω) (τ, ω') =
        exp (M.ρ * h) * M.run c (h + τ, glue h ω ω') := by
      intro τ ω'
      change exp (-(M.ρ * τ)) * util M.γ (c (h + τ) (glue h ω ω')) =
        exp (M.ρ * h) * (exp (-(M.ρ * (h + τ))) * util M.γ (c (h + τ) (glue h ω ω')))
      rw [← mul_assoc, ← exp_add]; congr 2; ring
    have hsec : ∀ᵐ ω' ∂(M.P i),
        IntervalIntegrable (fun τ => contPlan h c ω τ ω') volume 0 (M.T - (t + h)) ∧
        (∀ τ ∈ Icc 0 (M.T - (t + h)),
          M.abar ≤ wealth M.y (M.Dt (t + h)) W i (contPlan h c ω) τ ω') ∧
        IntegrableOn (fun τ => M.run (contPlan h c ω) (τ, ω')) (Icc 0 (M.T - (t + h))) ∧
        ∫ τ in Icc 0 (M.T - (t + h)), ‖M.run (contPlan h c ω) (τ, ω')‖ ≤
          exp (M.ρ * h) * N (glue h ω ω') ∧
        (1 ≤ M.γ → ∀ᵐ τ ∂(volume.restrict (Icc 0 (M.T - (t + h)))),
          0 < contPlan h c ω τ ω') ∧
        M.term (t + h) W i (contPlan h c ω) ω' = M.term t a j c (glue h ω ω') ∧
        Φ (glue h ω ω') = exp (-(M.ρ * h)) *
          ((∫ τ in (0:ℝ)..(M.T - (t + h)), M.run (contPlan h c ω) (τ, ω')) +
            exp (-(M.ρ * (M.T - (t + h)))) * M.term (t + h) W i (contPlan h c ω) ω') := by
      filter_upwards [hgood'] with ω' ⟨hn', ⟨hI, hwg⟩, hrun, hposg⟩
      have hrunI : IntegrableOn (fun σ => M.run c (σ, glue h ω ω'))
          (Icc h (h + (M.T - (t + h)))) := hrun.mono_set hsub
      have hrunS := integrableOn_shift hH'0 hrunI
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · have h1 : IntervalIntegrable (fun s => c s (glue h ω ω')) volume h (M.T - t) := by
          refine hI.mono_set ?_
          rw [uIcc_of_le hhH, uIcc_of_le hH]; exact Icc_subset_Icc hh le_rfl
        have := h1.comp_add_left h
        rw [sub_self, show M.T - t - h = M.T - (t + h) by ring] at this
        exact this
      · intro τ hτ
        have hI'' : IntervalIntegrable (fun s => c s (glue h ω ω')) volume 0 (h + τ) := by
          refine hI.mono_set ?_
          rw [uIcc_of_le (by linarith [hτ.1]), uIcc_of_le hH]
          exact Icc_subset_Icc le_rfl (by linarith [hτ.2])
        rw [hi, hWdef, M.wealth_glue hc hn hn' hh hτ.1 hI'' (fun _ _ => rfl)]
        exact hwg (h + τ) ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
      · have e : (fun τ => M.run (contPlan h c ω) (τ, ω')) =
            fun τ => exp (M.ρ * h) * M.run c (h + τ, glue h ω ω') := funext fun τ => hrunω τ ω'
        rw [e]; exact hrunS.const_mul _
      · have e : (fun τ => ‖M.run (contPlan h c ω) (τ, ω')‖) =
            fun τ => exp (M.ρ * h) * ‖M.run c (h + τ, glue h ω ω')‖ := by
          funext τ; rw [hrunω, norm_mul, Real.norm_eq_abs (exp _), abs_of_pos (exp_pos _)]
        rw [e, integral_const_mul, hNdef]
        refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
        rw [integral_Icc_shift (fun σ => ‖M.run c (σ, glue h ω ω')‖) hH'0]
        exact setIntegral_mono_set hrun.norm (ae_of_all _ fun _ => norm_nonneg _)
          (Eventually.of_forall hsub)
      · intro hγ
        have h1 := ae_restrict_of_ae_restrict_of_subset hsub (hposg hγ)
        exact ae_shift h1
      · rw [hi, hWdef]
        exact (M.term_glue hc hn hn' hh hth hI (fun _ _ => rfl)).symm
      · have hrunI0 : IntervalIntegrable (fun σ => M.run c (σ, glue h ω ω')) volume 0
            (M.T - t) := (intervalIntegrable_iff_integrableOn_Icc_of_le hH).mpr hrun
        have hrunIh : IntervalIntegrable (fun σ => M.run c (σ, glue h ω ω')) volume 0 h :=
          (intervalIntegrable_iff_integrableOn_Icc_of_le hh).mpr
            (hrun.mono_set (Icc_subset_Icc le_rfl hhH))
        rw [hΦdef]
        simp only
        rw [intervalIntegral.integral_interval_sub_left hrunI0 hrunIh, hHe,
          M.run_glue hH'0 (C' := contPlan h c ω) (ω' := ω') (fun _ _ => rfl), ← hHe,
          hi, hWdef, M.term_glue (C' := contPlan h c ω) hc hn hn' hh hth hI (fun _ _ => rfl),
          hHe, mul_add, neg_add, exp_add]
        ring
    have hfeasω : M.Feasible (t + h) W i (contPlan h c ω) :=
      hsec.mono fun ω' hω' => ⟨hω'.1, hω'.2.1⟩
    have hposω : M.PosCons (M.meas i (M.T - (t + h))) (contPlan h c ω) :=
      M.posCons_of_sections hcωP.meas (hsec.mono fun ω' hω' => hω'.2.2.2.2.1)
    have hintω : Integrable (M.run (contPlan h c ω)) (M.meas i (M.T - (t + h))) :=
      M.integrable_run_of_sections hcωP.meas (hNω.const_mul (exp (M.ρ * h)))
        (hsec.mono fun ω' hω' => ⟨hω'.2.2.1, hω'.2.2.2.1⟩)
    have htermω : Integrable (M.term (t + h) W i (contPlan h c ω)) (M.P i) :=
      htω.congr (hsec.mono fun ω' hω' => hω'.2.2.2.2.2.1.symm)
    obtain ⟨eR, iR⟩ := M.integral_meas hH'0 hintω
    have hobjω := M.obj_eq hposω hintω htermω
    have hob : M.obj (t + h) W i (contPlan h c ω) ≠ ⊥ := by
      rw [hobjω]; exact EReal.coe_ne_bot _
    have hle : (M.obj (t + h) W i (contPlan h c ω)).toReal ≤ M.contVal j a t h c ω := by
      have h1 := M.obj_le_v hcωP hfeasω
      obtain ⟨-, hvt⟩ := M.step1.1 i W (t + h) hW hth'
      rw [M.contVal_eq_valF, ← hi, ← hWdef]
      exact EReal.toReal_le_toReal h1 hob hvt
    have heq : ∫ ω', Φ (glue h ω ω') ∂(M.P i) =
        exp (-(M.ρ * h)) * (M.obj (t + h) W i (contPlan h c ω)).toReal := by
      rw [integral_congr_ae (hsec.mono fun ω' hω' => hω'.2.2.2.2.2.2), integral_const_mul,
        integral_add iR (htermω.const_mul _), integral_const_mul, ← eR, hobjω, EReal.toReal_coe]
    exact ⟨hfeasω, hob, hle, heq⟩
  refine ⟨key.mono fun ω hω => ⟨hω.1, hω.2.1, hω.2.2.1⟩, ?_, ?_⟩
  · -- integrability of the continuation payoff
    have hI := (M.markov_integrable j hh hΦ).2
    refine (hI.const_mul (exp (M.ρ * h))).congr ?_
    filter_upwards [key] with ω hω
    rw [hω.2.2.2, ← mul_assoc, ← exp_add, add_neg_cancel, exp_zero, one_mul]
  · rw [hobj_eq, M.markov_integral j hh hΦ, ← integral_const_mul]
    congr 1
    exact integral_congr_ae (key.mono fun ω hω => hω.2.2.2)

/-- **Bellman's principle: the continuation of an optimal plan is optimal.** If `c` is optimal
from `(a, j, t)`, then for every `h` with `t + h ≤ T`, along almost every path the continuation
of `c` after `h` is optimal from the state `(a(t+h), j(t+h))` at `t + h`. -/
theorem cont_optimal {j : Bool} {a t h : ℝ} {c : ℝ → Path → ℝ} (ht : t ∈ Icc 0 M.T)
    (hh : 0 ≤ h) (hth : t + h ≤ M.T) (ha : M.abar ≤ a) (hc : IsPlan c)
    (hf : M.Feasible t a j c) (hopt : M.obj t a j c = M.v j a t) :
    ∀ᵐ ω ∂(M.P j), M.Feasible (t + h) (wealth M.y (M.Dt t) a j c h ω) (state j h ω)
        (contPlan h c ω) ∧
      M.obj (t + h) (wealth M.y (M.Dt t) a j c h ω) (state j h ω) (contPlan h c ω) =
        M.v (state j h ω) (wealth M.y (M.Dt t) a j c h ω) (t + h) := by
  obtain ⟨hvb, hvt⟩ := M.step1.1 j a t ha ht
  have hobj : M.obj t a j c ≠ ⊥ := by rw [hopt]; exact hvb
  obtain ⟨hpos, hint, -⟩ := M.obj_ne_bot hobj
  have hH : 0 ≤ M.T - t := by linarith [ht.2]
  have hhH : h ≤ M.T - t := by linarith
  have hth' : t + h ∈ Icc 0 M.T := ⟨by linarith [ht.1], hth⟩
  obtain ⟨hae, hGint, hsplit⟩ := M.obj_split ht hh hth hc hf hobj
  -- the right side of (18) is at most the value
  obtain ⟨hcont, hdpp⟩ := M.dpp_lower ht hh hth ha hc (M.feasibleOn_mono hh hhH hf)
    (M.posCons_mono hhH hpos) (M.integrable_run_mono hhH hint)
  rw [← EReal.coe_toReal hvt hvb, ← hopt, EReal.coe_le_coe_iff] at hdpp
  unfold dppRhs at hdpp
  rw [hsplit] at hdpp
  -- so the continuation payoff equals the value at `t + h` almost surely
  obtain ⟨G, hG⟩ : ∃ G : Path → ℝ, G = fun ω => (M.obj (t + h) (wealth M.y (M.Dt t) a j c h ω)
      (state j h ω) (contPlan h c ω)).toReal := ⟨_, rfl⟩
  rw [← hG] at hGint hdpp
  have hle : ∫ ω, M.contVal j a t h c ω ∂(M.P j) ≤ ∫ ω, G ω ∂(M.P j) := by
    have he := exp_pos (-(M.ρ * h))
    have : exp (-(M.ρ * h)) * ∫ ω, M.contVal j a t h c ω ∂(M.P j) ≤
        exp (-(M.ρ * h)) * ∫ ω, G ω ∂(M.P j) := by linarith
    exact le_of_mul_le_mul_left this he
  have haeG : ∀ᵐ ω ∂(M.P j), G ω ≤ M.contVal j a t h c ω :=
    hae.mono fun ω hω => by rw [hG]; exact hω.2.2
  have hnn : 0 ≤ᵐ[M.P j] fun ω => M.contVal j a t h c ω - G ω :=
    haeG.mono fun ω hω => sub_nonneg.mpr hω
  have hzero : ∫ ω, (M.contVal j a t h c ω - G ω) ∂(M.P j) = 0 := by
    rw [integral_sub hcont hGint]
    have := integral_mono_ae hGint hcont haeG
    linarith
  have hae0 := (integral_eq_zero_iff_of_nonneg_ae hnn (hcont.sub hGint)).mp hzero
  filter_upwards [hae, hae0, hf, M.ae_nice j] with ω hω h0 hfω hn
  refine ⟨hω.1, ?_⟩
  have hW : M.abar ≤ wealth M.y (M.Dt t) a j c h ω := hfω.2 h ⟨hh, hhH⟩
  obtain ⟨hvb', hvt'⟩ := M.step1.1 (state j h ω) _ (t + h) hW hth'
  have hle' := M.obj_le_v (isPlan_contPlan hh hc hn) hω.1
  have hot : M.obj (t + h) (wealth M.y (M.Dt t) a j c h ω) (state j h ω) (contPlan h c ω) ≠ ⊤ :=
    ne_top_of_le_ne_top hvt' hle'
  have h0' : M.contVal j a t h c ω = G ω := by
    have := h0
    simp only [Pi.zero_apply] at this
    linarith
  have e1 : (M.obj (t + h) (wealth M.y (M.Dt t) a j c h ω) (state j h ω)
      (contPlan h c ω)).toReal =
        (M.v (state j h ω) (wealth M.y (M.Dt t) a j c h ω) (t + h)).toReal := by
    rw [hG, M.contVal_eq_valF] at h0'
    simp only at h0'
    rw [← h0']
    rfl
  calc M.obj (t + h) (wealth M.y (M.Dt t) a j c h ω) (state j h ω) (contPlan h c ω)
      = ((M.obj (t + h) (wealth M.y (M.Dt t) a j c h ω) (state j h ω)
          (contPlan h c ω)).toReal : EReal) := (EReal.coe_toReal hot hω.2.1).symm
    _ = ((M.v (state j h ω) (wealth M.y (M.Dt t) a j c h ω) (t + h)).toReal : EReal) := by
        rw [e1]
    _ = M.v (state j h ω) (wealth M.y (M.Dt t) a j c h ω) (t + h) := EReal.coe_toReal hvt' hvb'

/-- **The first order condition along the path.** For an optimal plan `c*` from `(a, j, t)` and
a date `t + h < T`, along almost every path with `a*(t+h) > a̲` the continuation of `c*` after
`h` satisfies the first order condition at its starting date: its average marginal utility over
`[0, τ]` tends to `u'(c_{j(t+h)}(a*(t+h), t+h))` as `τ → 0`. In this sense the optimal plan is
generated by the feedback `c_j(a, t) = (u')⁻¹(∂ₐ v_j(a, t))` at every date. -/
theorem foc_along_path {j : Bool} {a t h : ℝ} {c : ℝ → Path → ℝ} (ht : t ∈ Icc 0 M.T)
    (hh : 0 ≤ h) (hth : t + h < M.T) (ha : M.abar ≤ a) (hc : IsPlan c)
    (hf : M.Feasible t a j c) (hopt : M.obj t a j c = M.v j a t) :
    ∀ᵐ ω ∂(M.P j), M.abar < wealth M.y (M.Dt t) a j c h ω →
      Tendsto (fun τ => (1 / τ) * ∫ p in Icc 0 τ ×ˢ univ, (contPlan h c ω p.1 p.2) ^ (-M.γ)
        ∂(M.meas (state j h ω) (M.T - (t + h)))) (𝓝[>] 0)
        (𝓝 ((M.cfun (state j h ω) (wealth M.y (M.Dt t) a j c h ω) (t + h)) ^ (-M.γ))) := by
  filter_upwards [M.cont_optimal ht hh hth.le ha hc hf hopt, M.ae_nice j] with ω ⟨hF, hO⟩ hn hW
  have h0 : 0 ≤ t + h := by linarith [ht.1]
  rw [M.util_deriv_cfun h0 hth hW]
  exact M.foc_limit h0 hth hW _ (isPlan_contPlan hh hc hn) hF hO

end Model

end MFG.Household
