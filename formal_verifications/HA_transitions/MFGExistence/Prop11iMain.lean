import MFGExistence.Prop11iDiff

/-!
# Proposition 11 (i): the value function is differentiable above the limit

* `prop11_i_differentiable`: for `t ∈ [0, T)` and `a > a̲`, `a ↦ v_j(a, t)` is differentiable at
  `a`, with derivative `(1/τ) E ∫₀^τ e^{-ρσ + R(t,t+σ)} u'(c*(σ)) dσ` for every small `τ > 0`,
  where `c*` is the optimal plan from `(a, j, t)`.
* `vderiv`, `cfun`: the marginal value of wealth `∂ₐ v_j(a, t)` and the consumption function
  `c_j(a, t) = (u')⁻¹(∂ₐ v_j(a, t))`; the marginal value is positive (`vderiv_pos`), so
  `u'(c_j(a, t)) = ∂ₐ v_j(a, t)` (`util_deriv_cfun`).
-/

namespace MFG.Household

open MeasureTheory ProbabilityTheory Set Real Filter Topology

namespace Model

variable (M : Model)

/-- `|h| < c̲ τ e^{-r̂τ}/2` keeps the perturbation within `c̲/2`. -/
lemma pert_small {τ cl h : ℝ} (hτ : 0 < τ) (hh : |h| ≤ cl * τ * exp (-(M.rhat * τ)) / 2) :
    |h| * (exp (M.rhat * τ) / τ) ≤ cl / 2 := by
  have h1 : |h| * (exp (M.rhat * τ) / τ) ≤
      (cl * τ * exp (-(M.rhat * τ)) / 2) * (exp (M.rhat * τ) / τ) :=
    mul_le_mul_of_nonneg_right hh (div_nonneg (exp_pos _).le hτ.le)
  have h2 : (cl * τ * exp (-(M.rhat * τ)) / 2) * (exp (M.rhat * τ) / τ) = cl / 2 := by
    have e : (cl * τ * exp (-(M.rhat * τ)) / 2) * (exp (M.rhat * τ) / τ) =
        (cl / 2) * (exp (-(M.rhat * τ)) * exp (M.rhat * τ)) * (τ / τ) := by ring
    rw [e, ← exp_add, neg_add_cancel, exp_zero, div_self hτ.ne']; ring
  linarith

lemma measurable_pertGain (t τ h : ℝ) {c : ℝ → Path → ℝ} (hc : IsPlan c) :
    Measurable (M.pertGain t τ h c) :=
  (M.measurable_run (M.isPlan_pertPlan t τ h hc).meas).sub (M.measurable_run hc.meas)

lemma measurable_pertGain' (t τ h : ℝ) {c : ℝ → Path → ℝ} (hc : IsPlan c) :
    Measurable (M.pertGain' t τ h c) := by
  have hw : Measurable fun p : ℝ × Path => M.pertW t τ p.1 :=
    (M.measurable_pertW t τ).comp measurable_fst
  unfold pertGain'
  exact (measurable_fst.const_mul M.ρ).neg.exp.mul
    (((hc.meas.add (measurable_const.mul hw)).pow_const _).mul hw)

lemma pertGain_zero (t τ : ℝ) {c : ℝ → Path → ℝ} (hc : IsPlan c) : M.pertGain t τ 0 c = 0 := by
  funext p; unfold pertGain; rw [M.pertPlan_zero t τ hc]; simp

/-- The derivative of the gain at `h = 0`, as `(1/τ) ∫_{[0,τ]} e^{-ρσ + R(t,t+σ)} u'(c)`. -/
lemma integral_pertGain'_zero (t : ℝ) {τ : ℝ} (c : ℝ → Path → ℝ) (μ : Measure (ℝ × Path)) :
    ∫ p, M.pertGain' t τ 0 c p ∂μ =
      (1 / τ) * ∫ p in Icc 0 τ ×ˢ univ, exp (-(M.ρ * p.1) + M.Dt t p.1) * (c p.1 p.2) ^ (-M.γ)
        ∂μ := by
  have e : M.pertGain' t τ 0 c = (Icc 0 τ ×ˢ (univ : Set Path)).indicator
      fun p => (1 / τ) * (exp (-(M.ρ * p.1) + M.Dt t p.1) * (c p.1 p.2) ^ (-M.γ)) := by
    funext p
    unfold pertGain' pertW
    by_cases hp : p.1 ∈ Icc 0 τ
    · rw [indicator_of_mem hp, indicator_of_mem (mk_mem_prod hp (mem_univ p.2)), exp_add]
      simp only [zero_mul, add_zero]
      ring
    · rw [indicator_of_notMem hp, indicator_of_notMem (fun h => hp (mem_prod.mp h).1)]
      ring
  rw [e, integral_indicator (measurableSet_Icc.prod MeasurableSet.univ), integral_const_mul]

/-- **Proposition 11 (i), differentiability.** For `t ∈ [0, T)` and `a > a̲`, `a ↦ v_j(a, t)` is
differentiable at `a`. With `c*` the optimal plan from `(a, j, t)`, for every `τ ∈ (0, τ₀]` the
derivative is `(1/τ) E ∫₀^τ e^{-ρσ + R(t,t+σ)} u'(c*(σ)) dσ`: the plan that adds
`h e^{R(t,t+σ)}/τ` on `[0, τ]` is feasible from `a + h` and gives a differentiable minorant of
`v_j(·, t)` that touches it at `a`. -/
theorem prop11_i_differentiable {t a : ℝ} (h0t : 0 ≤ t) (ht : t < M.T) (ha : M.abar < a)
    (j : Bool) :
    ∃ c : ℝ → Path → ℝ, IsPlan c ∧ M.Feasible t a j c ∧ M.obj t a j c = M.v j a t ∧
      ∃ τ₀ cl K : ℝ, 0 < τ₀ ∧ τ₀ ≤ M.T - t ∧ 0 < cl ∧ 0 < K ∧
        (∀ᵐ p ∂(M.meas j (M.T - t)), p.1 ∈ Icc 0 τ₀ → cl ≤ c p.1 p.2) ∧
        (∀ᵐ p ∂(M.meas j (M.T - t)), c p.1 p.2 ≤ K) ∧
        ∀ τ ∈ Ioc 0 τ₀, HasDerivAt (fun x => (M.v j x t).toReal)
          ((1 / τ) * ∫ p in Icc 0 τ ×ˢ univ, exp (-(M.ρ * p.1) + M.Dt t p.1) *
            (c p.1 p.2) ^ (-M.γ) ∂(M.meas j (M.T - t))) a := by
  obtain ⟨c', hcP, -, -, -, hcF, hcO, τ₀, cl, K, hτ₀, hτ₀T, hcl, hK, hfloor, hupper, hwealth⟩ :=
    M.opt_state_floor ht ha j
  set c := sec c' (a, j) with hcdef
  have hc : IsPlan c := hcP.isPlan_sec (a, j)
  refine ⟨c, hc, hcF, hcO, τ₀, cl, K, hτ₀, hτ₀T, hcl, hK, hfloor, hupper, fun τ hτ => ?_⟩
  rw [← M.integral_pertGain'_zero t c]
  set μ := M.meas j (M.T - t) with hμ
  set H := M.T - t with hH
  have hτ0 : 0 < τ := hτ.1
  have hτH : τ ≤ H := le_trans hτ.2 hτ₀T
  have htI : t ∈ Icc 0 M.T := ⟨h0t, ht.le⟩
  set b := a - M.abar with hb
  have hb0 : 0 < b := by rw [hb]; linarith
  set h₁ := cl * τ * exp (-(M.rhat * τ)) / 2 with hh₁
  have hh₁pos : 0 < h₁ := by rw [hh₁]; have := exp_pos (-(M.rhat * τ)); positivity
  set h₂ := min h₁ (b / 2 * exp (-(M.rhat * τ₀))) with hh₂
  have hh₂pos : 0 < h₂ := lt_min hh₁pos (by have := exp_pos (-(M.rhat * τ₀)); positivity)
  have hflτ : ∀ᵐ p ∂μ, p.1 ∈ Icc 0 τ → cl ≤ c p.1 p.2 := by
    filter_upwards [hfloor] with p hp hpτ
    exact hp ⟨hpτ.1, le_trans hpτ.2 hτ.2⟩
  -- the value of the problem from `(a, j, t)` is finite, and so is the objective of `c`
  obtain ⟨hvb, hvt⟩ := M.step1.1 j a t ha.le htI
  have hob : M.obj t a j c ≠ ⊥ := by rw [hcO]; exact hvb
  obtain ⟨hpos, hint, hterm⟩ := M.obj_ne_bot hob
  /- Step 1: the derivative of the gain at `h = 0` -/
  set B := (cl / 2) ^ (-M.γ) * (exp (M.rhat * τ) / τ) with hB
  have hderiv : HasDerivAt (fun h => ∫ p, M.pertGain t τ h c p ∂μ)
      (∫ p, M.pertGain' t τ 0 c p ∂μ) 0 := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (bound := fun _ => B)
      (F := fun h => M.pertGain t τ h c) (F' := fun h => M.pertGain' t τ h c)
      (Metric.ball_mem_nhds (0:ℝ) hh₁pos)
      (Eventually.of_forall fun h => (M.measurable_pertGain t τ h hc).aestronglyMeasurable)
      (by rw [M.pertGain_zero t τ hc]; exact integrable_zero _ _ _)
      (M.measurable_pertGain' t τ 0 hc).aestronglyMeasurable ?_ (integrable_const B) ?_).2
    · filter_upwards [hflτ, M.ae_meas_mem j H] with p hp hpH h hh
      rw [mem_ball_zero_iff] at hh
      have hsm := M.pert_small hτ0 hh.le
      have hw0 := M.pertW_nonneg t hτ0 p.1
      have hw1 := M.pertW_le t hτ0 p.1
      have hexp : exp (-(M.ρ * p.1)) ≤ 1 := exp_le_one_iff.mpr (by nlinarith [M.hρ, hpH.1])
      have hK2 : 0 ≤ (cl / 2) ^ (-M.γ) := (rpow_pos_of_pos (by linarith) _).le
      rw [Real.norm_eq_abs]
      unfold pertGain'
      by_cases hpτ : p.1 ∈ Icc 0 τ
      · obtain ⟨-, hlow⟩ := M.pertPlan_of_floor t hτ0 (hp hpτ) hcl hsm
        have hr : (c p.1 p.2 + h * M.pertW t τ p.1) ^ (-M.γ) ≤ (cl / 2) ^ (-M.γ) :=
          rpow_le_rpow_of_nonpos (by linarith) hlow (by linarith [M.hγ])
        have hr0 : 0 ≤ (c p.1 p.2 + h * M.pertW t τ p.1) ^ (-M.γ) :=
          (rpow_pos_of_pos (by linarith) _).le
        rw [abs_of_nonneg (by positivity)]
        calc exp (-(M.ρ * p.1)) * ((c p.1 p.2 + h * M.pertW t τ p.1) ^ (-M.γ) * M.pertW t τ p.1)
            ≤ 1 * ((cl / 2) ^ (-M.γ) * (exp (M.rhat * τ) / τ)) :=
              mul_le_mul hexp (mul_le_mul hr hw1 hw0 hK2) (by positivity) zero_le_one
          _ = B := by rw [one_mul]
      · rw [M.pertW_of_notMem t hpτ, mul_zero, mul_zero, abs_zero]; positivity
    · filter_upwards [hflτ] with p hp h hh
      rw [mem_ball_zero_iff] at hh
      exact M.hasDerivAt_pertGain t hτ0 hcl hc hp hh
  /- Step 2: the perturbed plans give a minorant of the value near `a` -/
  have hflω : ∀ᵐ ω ∂(M.P j), ∀ᵐ σ ∂(volume.restrict (Icc 0 H)), σ ∈ Icc 0 τ → cl ≤ c σ ω :=
    ae_ae_swap hflτ
  have hminor : ∀ h : ℝ, |h| < h₂ →
      (M.obj t a j c).toReal + ∫ p, M.pertGain t τ h c p ∂μ ≤ (M.v j (a + h) t).toReal := by
    intro h hh
    have hh1 : |h| < h₁ := lt_of_lt_of_le hh (min_le_left _ _)
    have hh2 : |h| < b / 2 * exp (-(M.rhat * τ₀)) := lt_of_lt_of_le hh (min_le_right _ _)
    have hsm := M.pert_small hτ0 hh1.le
    have hcp := M.isPlan_pertPlan t τ h hc
    -- the perturbation is exact along almost every path
    have hexact : ∀ᵐ ω ∂(M.P j), ∀ᵐ s ∂(volume.restrict (Icc 0 H)),
        M.pertPlan t τ h c s ω = c s ω + h * M.pertW t τ s := by
      filter_upwards [hflω] with ω hω
      filter_upwards [hω] with s hs
      by_cases hsτ : s ∈ Icc 0 τ
      · exact (M.pertPlan_of_floor t hτ0 (hs hsτ) hcl hsm).1
      · rw [M.pertPlan_of_notMem t τ h hc hsτ, M.pertW_of_notMem t hsτ, mul_zero, add_zero]
    have hwp : ∀ᵐ ω ∂(M.P j), ∀ σ ∈ Icc 0 H,
        wealth M.y (M.Dt t) (a + h) j (M.pertPlan t τ h c) σ ω =
          wealth M.y (M.Dt t) a j c σ ω + exp (M.Dt t σ) * (h * (1 - min σ τ / τ)) := by
      filter_upwards [hcF, hexact] with ω ⟨hI, _⟩ hex σ hσ
      exact M.wealth_pertPlan hτ0 hI hex hσ
    -- feasibility from `a + h`
    have hfeas : M.Feasible t (a + h) j (M.pertPlan t τ h c) := by
      filter_upwards [hcF, hexact, hwp, hwealth] with ω ⟨hI, hw⟩ hex hwq hwl
      refine ⟨?_, fun σ hσ => ?_⟩
      · have hI' : IntervalIntegrable (fun s => c s ω + h * M.pertW t τ s) volume 0 H := by
          refine hI.add (Integrable.intervalIntegrable ?_)
          refine Integrable.const_mul ?_ h
          refine (integrable_indicator_iff measurableSet_Icc).mpr ?_
          exact (((M.continuous_Dt t).rexp.div_const τ).continuousOn).integrableOn_compact
            isCompact_Icc
        rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith : (0:ℝ) ≤ H)] at hI' ⊢
        exact hI'.congr_fun_ae (by filter_upwards [hex] with s hs; exact hs.symm)
      · rw [hwq σ hσ]
        have hwσ := hw σ hσ
        by_cases hστ : τ ≤ σ
        · rw [min_eq_right hστ, div_self hτ0.ne', sub_self, mul_zero, mul_zero, add_zero]
          exact hwσ
        · push Not at hστ
          have hσ0 : σ ∈ Icc 0 τ₀ := ⟨hσ.1, le_trans hστ.le hτ.2⟩
          have hwl' := hwl σ hσ0
          rw [min_eq_left hστ.le]
          have hm0 : 0 ≤ 1 - σ / τ := by
            rw [sub_nonneg, div_le_one hτ0]; exact hστ.le
          have hm1 : 1 - σ / τ ≤ 1 := by
            have := div_nonneg hσ.1 hτ0.le; linarith
          have hE : exp (M.Dt t σ) ≤ exp (M.rhat * τ₀) :=
            exp_le_exp.mpr (le_trans (le_abs_self _) (le_trans (M.abs_Dt_le hσ.1)
              (mul_le_mul_of_nonneg_left hσ0.2 M.rhat_nonneg)))
          have hE' : exp (M.rhat * τ₀) * |h| ≤ b / 2 := by
            have := mul_lt_mul_of_pos_left hh2 (exp_pos (M.rhat * τ₀))
            rw [show exp (M.rhat * τ₀) * (b / 2 * exp (-(M.rhat * τ₀))) =
              b / 2 * (exp (M.rhat * τ₀) * exp (-(M.rhat * τ₀))) by ring, ← exp_add,
              add_neg_cancel, exp_zero, mul_one] at this
            exact this.le
          have hlow : -(exp (M.rhat * τ₀) * |h|) ≤ exp (M.Dt t σ) * (h * (1 - σ / τ)) := by
            have h1 : |exp (M.Dt t σ) * (h * (1 - σ / τ))| ≤ exp (M.rhat * τ₀) * |h| := by
              rw [abs_mul, abs_mul, abs_of_pos (exp_pos _), abs_of_nonneg hm0]
              calc exp (M.Dt t σ) * (|h| * (1 - σ / τ)) ≤ exp (M.rhat * τ₀) * (|h| * 1) :=
                    mul_le_mul hE (mul_le_mul_of_nonneg_left hm1 (abs_nonneg h))
                      (mul_nonneg (abs_nonneg h) hm0) (exp_pos _).le
                _ = exp (M.rhat * τ₀) * |h| := by ring
            exact (abs_le.mp h1).1
          rw [hb] at hE'
          linarith
    -- the terminal value is unchanged
    have hterm_eq : ∀ᵐ ω ∂(M.P j), M.term t (a + h) j (M.pertPlan t τ h c) ω =
        M.term t a j c ω := by
      filter_upwards [hwp] with ω hwq
      rw [M.term_eq, M.term_eq, hwq H ⟨by linarith, le_rfl⟩, min_eq_right hτH, div_self hτ0.ne',
        sub_self, mul_zero, mul_zero, add_zero]
    have hterm' : Integrable (M.term t (a + h) j (M.pertPlan t τ h c)) (M.P j) :=
      hterm.congr (hterm_eq.mono fun ω hω => hω.symm)
    -- the gain is integrable, so the utility of the perturbed plan is integrable
    have hgain_int : Integrable (M.pertGain t τ h c) μ := by
      refine (integrable_const (|h| * (exp (M.rhat * τ) / τ) * (cl / 2) ^ (-M.γ))).mono'
        (M.measurable_pertGain t τ h hc).aestronglyMeasurable ?_
      filter_upwards [hflτ, M.ae_meas_mem j H] with p hp hpH
      rw [Real.norm_eq_abs]
      exact M.abs_pertGain_le t hτ0 hcl hc hpH.1 hp hsm
    have hrun_eq : M.run (M.pertPlan t τ h c) = fun p => M.run c p + M.pertGain t τ h c p := by
      funext p; unfold pertGain; ring
    have hint' : Integrable (M.run (M.pertPlan t τ h c)) μ := by
      rw [hrun_eq]; exact hint.add hgain_int
    have hpos' : M.PosCons μ (M.pertPlan t τ h c) := by
      intro hγ
      filter_upwards [hpos hγ, hflτ] with p hp hfl
      by_cases hpτ : p.1 ∈ Icc 0 τ
      · have := (M.pertPlan_of_floor t hτ0 (hfl hpτ) hcl hsm)
        rw [this.1]; linarith [this.2]
      · rw [M.pertPlan_of_notMem t τ h hc hpτ]; exact hp
    have hobj := M.obj_eq hpos' hint' hterm'
    have hle := M.obj_le_v hcp hfeas
    rw [hobj] at hle
    have hb2 : |h| < b / 2 := by
      have hexp1 : exp (-(M.rhat * τ₀)) ≤ 1 :=
        exp_le_one_iff.mpr (by nlinarith [M.rhat_nonneg, hτ₀])
      have := mul_le_of_le_one_right (by linarith : (0:ℝ) ≤ b / 2) hexp1
      linarith
    have hah : M.abar ≤ a + h := by
      have := neg_abs_le h
      rw [hb] at hb2
      linarith
    have hvt' := (M.step1.1 j (a + h) t hah htI).2
    have hle' := EReal.toReal_le_toReal hle (EReal.coe_ne_bot _) hvt'
    rw [EReal.toReal_coe] at hle'
    rw [M.obj_eq hpos hint hterm, EReal.toReal_coe]
    have e1 : ∫ p, M.run (M.pertPlan t τ h c) p ∂μ = (∫ p, M.run c p ∂μ) +
        ∫ p, M.pertGain t τ h c p ∂μ := by
      rw [hrun_eq, integral_add hint hgain_int]
    have e2 : ∫ ω, M.term t (a + h) j (M.pertPlan t τ h c) ω ∂(M.P j) =
        ∫ ω, M.term t a j c ω ∂(M.P j) := integral_congr_ae hterm_eq
    rw [e1, e2] at hle'
    linarith
  /- Step 3: the Benveniste–Scheinkman lemma -/
  have hconc := M.v_concave j htI
  set g : ℝ → ℝ := fun x => (M.obj t a j c).toReal + ∫ p, M.pertGain t τ (x - a) c p ∂μ
    with hg
  have hgd : HasDerivAt g (∫ p, M.pertGain' t τ 0 c p ∂μ) a := by
    have h2 : HasDerivAt (fun h => ∫ p, M.pertGain t τ h c p ∂μ)
        (∫ p, M.pertGain' t τ 0 c p ∂μ) (a - a) := by
      rw [sub_self]; exact hderiv
    exact (h2.comp_sub_const a a).const_add (M.obj t a j c).toReal
  refine hasDerivAt_of_concave_minorant hconc (Ici_mem_nhds ha) ?_ ?_ hgd
  · have hball : Metric.ball a h₂ ∈ 𝓝 a := Metric.ball_mem_nhds a hh₂pos
    filter_upwards [hball] with x hx
    rw [Metric.mem_ball, Real.dist_eq] at hx
    have := hminor (x - a) hx
    rw [show a + (x - a) = x by ring] at this
    exact this
  · simp only [hg, sub_self, M.pertGain_zero t τ hc, Pi.zero_apply, integral_zero, add_zero]
    rw [hcO]

/-! ## The marginal value of wealth and the consumption function -/

/-- **The marginal value of wealth** `∂ₐ v_j(a, t)`. -/
noncomputable def vderiv (j : Bool) (a t : ℝ) : ℝ := deriv (fun x => (M.v j x t).toReal) a

/-- **The consumption function** `c_j(a, t) = (u')⁻¹(∂ₐ v_j(a, t)) = (∂ₐ v_j(a, t))^{-1/γ}`. -/
noncomputable def cfun (j : Bool) (a t : ℝ) : ℝ := (M.vderiv j a t) ^ (-1 / M.γ)

/-- The value function has derivative `vderiv` above the limit. -/
theorem hasDerivAt_v {t a : ℝ} (h0t : 0 ≤ t) (ht : t < M.T) (ha : M.abar < a) (j : Bool) :
    HasDerivAt (fun x => (M.v j x t).toReal) (M.vderiv j a t) a := by
  obtain ⟨c, -, -, -, τ₀, -, -, hτ₀, -, -, -, -, -, hd⟩ := M.prop11_i_differentiable h0t ht ha j
  exact (hd τ₀ ⟨hτ₀, le_rfl⟩).differentiableAt.hasDerivAt

/-- **The marginal value of wealth is positive** above the limit. -/
theorem vderiv_pos {t a : ℝ} (h0t : 0 ≤ t) (ht : t < M.T) (ha : M.abar < a) (j : Bool) :
    0 < M.vderiv j a t := by
  obtain ⟨c, hc, -, -, τ₀, cl, K, hτ₀, hτ₀T, hcl, hK, hfloor, hupper, hd⟩ :=
    M.prop11_i_differentiable h0t ht ha j
  have h := (hd τ₀ ⟨hτ₀, le_rfl⟩).deriv
  rw [vderiv, h]
  set μ := M.meas j (M.T - t) with hμ
  set S : Set (ℝ × Path) := Icc 0 τ₀ ×ˢ univ
  have hS : MeasurableSet S := measurableSet_Icc.prod MeasurableSet.univ
  set m := exp (-((M.ρ + M.rhat) * τ₀)) * K ^ (-M.γ) with hm
  have hm0 : 0 < m := mul_pos (exp_pos _) (rpow_pos_of_pos hK _)
  have hlow : ∀ᵐ p ∂(μ.restrict S), m ≤ exp (-(M.ρ * p.1) + M.Dt t p.1) * (c p.1 p.2) ^ (-M.γ) := by
    rw [ae_restrict_iff' hS]
    filter_upwards [hfloor, hupper] with p hp hpK hpS
    have hpτ : p.1 ∈ Icc 0 τ₀ := (mem_prod.mp hpS).1
    have hcp := hp hpτ
    have h1 : exp (-((M.ρ + M.rhat) * τ₀)) ≤ exp (-(M.ρ * p.1) + M.Dt t p.1) := by
      refine exp_le_exp.mpr ?_
      have := neg_abs_le (M.Dt t p.1)
      have := M.abs_Dt_le (t := t) hpτ.1
      have := mul_le_mul_of_nonneg_left hpτ.2 M.rhat_nonneg
      have := mul_le_mul_of_nonneg_left hpτ.2 M.hρ.le
      nlinarith
    have h2 : K ^ (-M.γ) ≤ (c p.1 p.2) ^ (-M.γ) :=
      rpow_le_rpow_of_nonpos (by linarith) hpK (by linarith [M.hγ])
    exact mul_le_mul h1 h2 (rpow_pos_of_pos hK _).le (exp_pos _).le
  have hμS : (μ.restrict S) univ = ENNReal.ofReal τ₀ := by
    rw [Measure.restrict_apply MeasurableSet.univ, univ_inter, hμ, meas, Measure.prod_prod,
      measure_univ, mul_one, Measure.restrict_apply measurableSet_Icc,
      inter_eq_left.mpr (Icc_subset_Icc le_rfl hτ₀T), Real.volume_Icc, sub_zero]
  have : IsFiniteMeasure (μ.restrict S) := ⟨by rw [hμS]; exact ENNReal.ofReal_lt_top⟩
  have hint : Integrable (fun p : ℝ × Path => exp (-(M.ρ * p.1) + M.Dt t p.1) *
      (c p.1 p.2) ^ (-M.γ)) (μ.restrict S) := by
    refine (integrable_const (exp (M.rhat * τ₀) * cl ^ (-M.γ))).mono' ?_ ?_
    · exact ((((measurable_fst.const_mul M.ρ).neg.add ((M.continuous_Dt t).measurable.comp
        measurable_fst)).exp).mul (hc.meas.pow_const _)).aestronglyMeasurable
    · rw [ae_restrict_iff' hS]
      filter_upwards [hfloor] with p hp hpS
      have hpτ : p.1 ∈ Icc 0 τ₀ := (mem_prod.mp hpS).1
      have hcp := hp hpτ
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (exp_pos _).le
        (rpow_pos_of_pos (by linarith) _).le)]
      have h1 : exp (-(M.ρ * p.1) + M.Dt t p.1) ≤ exp (M.rhat * τ₀) := by
        refine exp_le_exp.mpr ?_
        have := le_abs_self (M.Dt t p.1)
        have := M.abs_Dt_le (t := t) hpτ.1
        have := mul_le_mul_of_nonneg_left hpτ.2 M.rhat_nonneg
        have := mul_nonneg M.hρ.le hpτ.1
        linarith
      have h2 : (c p.1 p.2) ^ (-M.γ) ≤ cl ^ (-M.γ) :=
        rpow_le_rpow_of_nonpos hcl hcp (by linarith [M.hγ])
      exact mul_le_mul h1 h2 (rpow_pos_of_pos (by linarith) _).le (exp_pos _).le
  have hge : m * τ₀ ≤ ∫ p in S, exp (-(M.ρ * p.1) + M.Dt t p.1) * (c p.1 p.2) ^ (-M.γ) ∂μ := by
    have := integral_mono_ae (integrable_const m) hint hlow
    rwa [integral_const, Measure.real, hμS, ENNReal.toReal_ofReal hτ₀.le, smul_eq_mul,
      mul_comm] at this
  have : 0 < ∫ p in S, exp (-(M.ρ * p.1) + M.Dt t p.1) * (c p.1 p.2) ^ (-M.γ) ∂μ :=
    lt_of_lt_of_le (mul_pos hm0 hτ₀) hge
  exact mul_pos (one_div_pos.mpr hτ₀) this

/-- **The first order condition**, `u'(c_j(a, t)) = ∂ₐ v_j(a, t)`. -/
theorem util_deriv_cfun {t a : ℝ} (h0t : 0 ≤ t) (ht : t < M.T) (ha : M.abar < a) (j : Bool) :
    (M.cfun j a t) ^ (-M.γ) = M.vderiv j a t := by
  unfold cfun
  rw [← rpow_mul (M.vderiv_pos h0t ht ha j).le]
  rw [show -1 / M.γ * -M.γ = 1 by field_simp [M.hγ.ne']]
  exact rpow_one _

theorem cfun_pos {t a : ℝ} (h0t : 0 ≤ t) (ht : t < M.T) (ha : M.abar < a) (j : Bool) :
    0 < M.cfun j a t :=
  rpow_pos_of_pos (M.vderiv_pos h0t ht ha j) _

end Model

end MFG.Household
