import MFGExistence.Lemma25

/-!
# Step 4 of the proof of Lemma 25 (continuity in time), from the dynamic programming principle

The paper derives continuity in time from the stability Lemma 21 by a time shift. Here it follows
directly from (18) and Steps 1 and 2: over `[s, s + τ]`, consuming disposable income shows
`v(a, s) ≥ v(a, s + τ) - o(1)`, and nearly optimal plans with the dual bound
`u(c) ≤ H̃(ν) + ν c` show `v(a, s) ≤ v(a, s + τ) + o(1)`, uniformly in `s`. Together with the
Lipschitz bound in wealth this gives continuity on `[a̲, ∞) × [0, T]`.
-/

namespace MFG.Household

open MeasureTheory ProbabilityTheory Set Real Filter Topology

namespace Model

variable (M : Model)

attribute [local irreducible] Model.v

/-- The budget over `[0, h]`, at prices of the starting date. -/
lemma budget_h {t a h : ℝ} (ht : t ∈ Icc 0 M.T) (hh : 0 ≤ h) (hth : t + h ≤ M.T) {j : Bool}
    {c : ℝ → Path → ℝ} {ω : Path} (hcI : IntervalIntegrable (fun τ => c τ ω) volume 0 h) :
    (∫ τ in (0:ℝ)..h, exp (-M.Dt t τ) * c τ ω) +
      exp (-M.Dt t h) * (wealth M.y (M.Dt t) a j c h ω - M.abar) ≤ (a - M.abar) + M.K1 := by
  have h' := deflated_wealth_gen M.y (M.Dt t) a j c h ω
  have hDc : Continuous fun τ => exp (-M.Dt t τ) := by
    unfold Dt
    exact ((M.continuous_R.comp (continuous_const.add continuous_id)).sub continuous_const).neg.rexp
  have hEc : IntervalIntegrable (fun τ => exp (-M.Dt t τ) * c τ ω) volume 0 h :=
    hcI.continuousOn_mul hDc.continuousOn
  have hy : IntervalIntegrable (fun τ => M.y (state j τ ω)) volume 0 h := by
    refine (intervalIntegrable_const (c := M.y true)).mono_fun
      (M.measurable_y_state j ω).aestronglyMeasurable (ae_of_all _ fun τ => ?_)
    simp only [Real.norm_eq_abs]
    rw [abs_of_nonneg (M.y_nonneg _), abs_of_nonneg (M.y_nonneg _)]
    exact M.y_le _
  have hEy : IntervalIntegrable (fun τ => exp (-M.Dt t τ) * M.y (state j τ ω)) volume 0 h :=
    hy.continuousOn_mul hDc.continuousOn
  have hsplit : ∫ τ in (0:ℝ)..h, exp (-M.Dt t τ) * (M.y (state j τ ω) - c τ ω) =
      (∫ τ in (0:ℝ)..h, exp (-M.Dt t τ) * M.y (state j τ ω)) -
        ∫ τ in (0:ℝ)..h, exp (-M.Dt t τ) * c τ ω := by
    rw [← intervalIntegral.integral_sub hEy hEc]; congr 1; funext τ; ring
  rw [hsplit] at h'
  have hYle : ∫ τ in (0:ℝ)..h, exp (-M.Dt t τ) * M.y (state j τ ω) ≤
      M.y true * exp (M.rhat * M.T) * M.T := by
    have h1 := intervalIntegral.integral_mono_on hh hEy intervalIntegrable_const
      (fun τ hτ => by
        have := M.Dt_neg_le t ⟨hτ.1, by linarith [hτ.2]⟩ ht
        calc exp (-M.Dt t τ) * M.y (state j τ ω) ≤ exp (M.rhat * M.T) * M.y true :=
              mul_le_mul this (M.y_le _) (M.y_nonneg _) (exp_pos _).le
          _ = M.y true * exp (M.rhat * M.T) := by ring)
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h1
    have hHT : h ≤ M.T := by linarith [ht.1]
    have := mul_le_mul_of_nonneg_left hHT (mul_nonneg (M.y_nonneg true) (exp_pos (M.rhat * M.T)).le)
    linarith
  have hEH := M.Dt_neg_le t ⟨hh, by linarith⟩ ht
  have ha0 : 0 ≤ -M.abar := by linarith [M.habar]
  have : exp (-M.Dt t h) * (-M.abar) ≤ exp (M.rhat * M.T) * (-M.abar) :=
    mul_le_mul_of_nonneg_right hEH ha0
  have e : exp (-M.Dt t h) * (wealth M.y (M.Dt t) a j c h ω - M.abar) =
      exp (-M.Dt t h) * wealth M.y (M.Dt t) a j c h ω + exp (-M.Dt t h) * (-M.abar) := by ring
  rw [e, h']
  unfold K1
  linarith

/-- The income state switches on `[0, τ]` with probability at most `λ_j τ`. -/
lemma prob_switch_le (j : Bool) {τ : ℝ} (hτ : 0 ≤ τ) :
    (M.P j {ω | state j τ ω = !j}).toReal ≤ M.lam j * τ := by
  have h1 := M.prob_A1_add_A2 j hτ
  have h2 : 0 ≤ (M.P j {ω | ¬ τ < ω 0 ∧ state j τ ω = j}).toReal := ENNReal.toReal_nonneg
  have h3 := one_sub_exp_neg_le (M.lam j * τ)
  linarith

lemma integrable_run_dispT (t : ℝ) (j : Bool) (H : ℝ) :
    Integrable (M.run (M.dispT t j)) (M.meas j H) := by
  have hP := M.isPlan_dispT t j
  have hU : 0 ≤ M.Ud := by unfold Ud; positivity
  refine (integrable_const (μ := M.meas j H) M.Ud).mono'
    (((by fun_prop : Measurable fun p : ℝ × Path => exp (-(M.ρ * p.1))).mul
      ((measurable_util M.γ).comp hP.meas)).aestronglyMeasurable) ?_
  filter_upwards [M.ae_meas_mem j H] with p hp
  simp only [Primitives.run, Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)]
  have h1 : exp (-(M.ρ * p.1)) ≤ 1 :=
    exp_le_one_iff.mpr (by have := mul_nonneg M.hρ.le hp.1; linarith)
  have h2 := M.abs_util_dispT t j p.1 p.2
  calc exp (-(M.ρ * p.1)) * |util M.γ (M.dispT t j p.1 p.2)| ≤ 1 * M.Ud :=
        mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
    _ = M.Ud := one_mul _

lemma integral_run_dispT_ge (t : ℝ) (j : Bool) {H : ℝ} (hH : 0 ≤ H) :
    -(M.Ud * H) ≤ ∫ p, M.run (M.dispT t j) p ∂(M.meas j H) := by
  have hint := M.integrable_run_dispT t j H
  have hU : 0 ≤ M.Ud := by unfold Ud; positivity
  have h1 := abs_integral_le_integral_abs (f := M.run (M.dispT t j)) (μ := M.meas j H)
  have h2 : ∫ p, |M.run (M.dispT t j) p| ∂(M.meas j H) ≤ ∫ _p, M.Ud ∂(M.meas j H) := by
    refine integral_mono_ae hint.abs (integrable_const _) ?_
    filter_upwards [M.ae_meas_mem j H] with p hp
    simp only [Primitives.run, abs_mul, abs_of_pos (exp_pos _)]
    have h3 : exp (-(M.ρ * p.1)) ≤ 1 :=
      exp_le_one_iff.mpr (by have := mul_nonneg M.hρ.le hp.1; linarith)
    exact le_trans (mul_le_mul h3 (M.abs_util_dispT t j p.1 p.2) (abs_nonneg _) zero_le_one)
      (by rw [one_mul])
  rw [integral_const, M.meas_real_univ j hH, smul_eq_mul] at h2
  have h6 := neg_abs_le (∫ p, M.run (M.dispT t j) p ∂(M.meas j H))
  nlinarith

lemma Dt_abs_le (s τ : ℝ) (hτ : 0 ≤ τ) : |M.Dt s τ| ≤ M.rhat * τ := by
  have := M.R_lip (s + τ) s
  rwa [show s + τ - s = τ by ring, abs_of_nonneg hτ] at this

set_option maxHeartbeats 1000000 in
/-- **One side of Step 4.** `v(a, s + τ) - v(a, s)` is at most an explicit `o(1)` as `τ → 0`,
uniformly in `s`, by (18) for the plan that consumes disposable income. -/
theorem time_lower (h3 : M.Step3) {a C L : ℝ} (ha : M.abar ≤ a) (hL0 : 0 ≤ L)
    (hC : ∀ i t, t ∈ Icc 0 M.T → |(M.v i a t).toReal| ≤ C)
    (hL : ∀ i b b' t, M.abar ≤ b → b ≤ b' → t ∈ Icc 0 M.T →
      (M.v i b' t).toReal - (M.v i b t).toReal ≤ L * (b' - b))
    (hmono : ∀ i b b' t, M.abar ≤ b → b ≤ b' → t ∈ Icc 0 M.T →
      (M.v i b t).toReal ≤ (M.v i b' t).toReal)
    (hfin : ∀ i b t, M.abar ≤ b → t ∈ Icc 0 M.T → M.v i b t ≠ ⊥ ∧ M.v i b t ≠ ⊤)
    {j : Bool} {s τ : ℝ} (hs : s ∈ Icc 0 M.T) (hτ : 0 ≤ τ) (hsτ : s + τ ≤ M.T) :
    (M.v j a (s + τ)).toReal - ((1 - exp (-(M.ρ * τ))) * C + M.Ud * τ +
      L * (a - M.abar) * (M.rhat * τ) + 2 * C * (M.lam j * τ)) ≤ (M.v j a s).toReal := by
  set c := M.dispT s j with hcdef
  have hP := M.isPlan_dispT s j
  have hfeas : M.FeasibleOn s τ a j c := by
    refine ae_of_all _ fun ω => ⟨?_, fun σ _ => ?_⟩
    · exact intervalIntegrable_dispInc (M.measurable_r_t s) (M.r_t_bound s) ω 0 _
    · rw [hcdef, M.wealth_dispT]
      have := mul_nonneg (sub_nonneg.mpr ha) (exp_pos (M.Dt s σ)).le
      linarith
  have hpos : M.PosCons (M.meas j τ) c :=
    fun _ => ae_of_all _ fun p => lt_of_lt_of_le M.zlo_pos (M.dispT_bounds s j p.1 p.2).1
  have hint := M.integrable_run_dispT s j τ
  obtain ⟨hcont, hdpp⟩ := h3.1 j a s τ c hs hτ hsτ ha hP hfeas hpos hint
  have hsτ' : s + τ ∈ Icc 0 M.T := ⟨by linarith [hs.1], hsτ⟩
  obtain ⟨hvb, hvt⟩ := hfin j a s ha hs
  have hdpp' : M.dppRhs j a s τ c ≤ (M.v j a s).toReal := by
    have := EReal.toReal_le_toReal hdpp (EReal.coe_ne_bot _) hvt
    simpa using this
  have hrun := M.integral_run_dispT_ge s j hτ
  -- the value at `s + τ` along each path
  set A := M.abar + (a - M.abar) * exp (M.Dt s τ) with hAdef
  have hA : M.abar ≤ A := by
    have := mul_nonneg (sub_nonneg.mpr ha) (exp_pos (M.Dt s τ)).le; linarith
  have hcv : ∀ ω, M.contVal j a s τ c ω = (M.v (state j τ ω) A (s + τ)).toReal := by
    intro ω; unfold contVal; rw [hcdef, M.wealth_dispT]
  have hAa : ∀ i, (M.v i a (s + τ)).toReal - L * (a - M.abar) * (M.rhat * τ) ≤
      (M.v i A (s + τ)).toReal := by
    intro i
    rcases le_total a A with h | h
    · have := hmono i a A (s + τ) ha h hsτ'
      have : 0 ≤ L * (a - M.abar) * (M.rhat * τ) :=
        mul_nonneg (mul_nonneg hL0 (sub_nonneg.mpr ha)) (mul_nonneg M.rhat_nonneg hτ)
      linarith
    · have h1 := hL i A a (s + τ) hA h hsτ'
      have hD := (abs_le.mp (M.Dt_abs_le s τ hτ)).1
      have h2 : 1 - exp (M.Dt s τ) ≤ M.rhat * τ := by
        have := add_one_le_exp (M.Dt s τ); linarith
      have h3 : a - A = (a - M.abar) * (1 - exp (M.Dt s τ)) := by rw [hAdef]; ring
      have h4 : L * (a - A) ≤ L * (a - M.abar) * (M.rhat * τ) := by
        rw [h3, ← mul_assoc]
        exact mul_le_mul_of_nonneg_left h2 (mul_nonneg hL0 (sub_nonneg.mpr ha))
      linarith
  set A1 := {ω : Path | state j τ ω = !j} with hA1def
  have hm1 := measurableSet_A1 j τ
  set K0 := (M.v j a (s + τ)).toReal - L * (a - M.abar) * (M.rhat * τ) with hK0
  have hg : ∀ ω, K0 - 2 * C * A1.indicator (fun _ => (1:ℝ)) ω ≤ M.contVal j a s τ c ω := by
    intro ω
    rw [hcv ω]
    by_cases hω : ω ∈ A1
    · rw [indicator_of_mem hω]
      have hs1 : state j τ ω = !j := hω
      rw [hs1]
      have h1 := hAa (!j)
      have h2 := hC (!j) (s + τ) hsτ'
      have h3 := hC j (s + τ) hsτ'
      have := neg_abs_le (M.v (!j) a (s + τ)).toReal
      have := le_abs_self (M.v j a (s + τ)).toReal
      rw [hK0]; linarith
    · rw [indicator_of_notMem hω, mul_zero, sub_zero]
      have hs1 : state j τ ω = j := by
        rcases state_eq_or j τ ω with h | h
        · exact h
        · exact absurd h hω
      rw [hs1]; exact hAa j
  have hgI : Integrable (fun ω => K0 - 2 * C * A1.indicator (fun _ => (1:ℝ)) ω) (M.P j) :=
    (integrable_const K0).sub (((integrable_const (1:ℝ)).indicator hm1).const_mul (2 * C))
  have hind : ∫ ω, A1.indicator (fun _ => (1:ℝ)) ω ∂(M.P j) = (M.P j A1).toReal := by
    rw [integral_indicator_const _ hm1]; simp only [Measure.real, smul_eq_mul, mul_one]; rfl
  have hint_g : ∫ ω, (K0 - 2 * C * A1.indicator (fun _ => (1:ℝ)) ω) ∂(M.P j) =
      K0 - 2 * C * (M.P j A1).toReal := by
    rw [integral_sub (integrable_const K0) (((integrable_const (1:ℝ)).indicator hm1).const_mul
      (2 * C)), integral_const, probReal_univ, one_smul, integral_const_mul, hind]
  have hcvI := integral_mono hgI hcont hg
  rw [hint_g] at hcvI
  have hpr := M.prob_switch_le j hτ
  rw [← hA1def] at hpr
  have hC0 : 0 ≤ C := le_trans (abs_nonneg _) (hC j s hs)
  -- combine
  unfold dppRhs at hdpp'
  have hex := exp_pos (-(M.ρ * τ))
  have hex1 : exp (-(M.ρ * τ)) ≤ 1 := exp_le_one_iff.mpr (by have := mul_nonneg M.hρ.le hτ; linarith)
  have h1 : exp (-(M.ρ * τ)) * (K0 - 2 * C * (M.P j A1).toReal) ≤
      exp (-(M.ρ * τ)) * ∫ ω, M.contVal j a s τ c ω ∂(M.P j) := mul_le_mul_of_nonneg_left hcvI hex.le
  have hvC := hC j (s + τ) hsτ'
  have h2 : (M.v j a (s + τ)).toReal - (1 - exp (-(M.ρ * τ))) * C ≤
      exp (-(M.ρ * τ)) * (M.v j a (s + τ)).toReal := by
    have h3 : 0 ≤ 1 - exp (-(M.ρ * τ)) := by linarith
    have h4 := mul_le_mul_of_nonneg_left hvC h3
    have h5 := mul_le_mul_of_nonneg_left (le_abs_self (M.v j a (s + τ)).toReal) h3
    have e : exp (-(M.ρ * τ)) * (M.v j a (s + τ)).toReal =
        (M.v j a (s + τ)).toReal - (1 - exp (-(M.ρ * τ))) * (M.v j a (s + τ)).toReal := by ring
    linarith
  have hE0 : 0 ≤ L * (a - M.abar) * (M.rhat * τ) + 2 * C * (M.P j A1).toReal := by
    have := mul_nonneg (mul_nonneg hL0 (sub_nonneg.mpr ha)) (mul_nonneg M.rhat_nonneg hτ)
    have := mul_nonneg (mul_nonneg zero_le_two hC0) (ENNReal.toReal_nonneg : 0 ≤ (M.P j A1).toReal)
    linarith
  have h4 : exp (-(M.ρ * τ)) * (L * (a - M.abar) * (M.rhat * τ) + 2 * C * (M.P j A1).toReal) ≤
      L * (a - M.abar) * (M.rhat * τ) + 2 * C * (M.P j A1).toReal := mul_le_of_le_one_left hE0 hex1
  have h5 : 2 * C * (M.P j A1).toReal ≤ 2 * C * (M.lam j * τ) :=
    mul_le_mul_of_nonneg_left hpr (by linarith)
  have e : exp (-(M.ρ * τ)) * (K0 - 2 * C * (M.P j A1).toReal) =
      exp (-(M.ρ * τ)) * (M.v j a (s + τ)).toReal -
        exp (-(M.ρ * τ)) * (L * (a - M.abar) * (M.rhat * τ) + 2 * C * (M.P j A1).toReal) := by
    rw [hK0]; ring
  linarith

set_option maxHeartbeats 2000000 in
/-- **The other side of Step 4.** `v(a, s) - v(a, s + τ)` is at most an explicit bound, which is
small for small `ν` and then small `τ`, uniformly in `s`, by (18) with the reverse inequality for
nearly optimal plans. -/
theorem time_upper (h3 : M.Step3) {a C L ν : ℝ} (ha : M.abar ≤ a) (hL0 : 0 ≤ L) (hν : 0 < ν)
    (hC : ∀ i t, t ∈ Icc 0 M.T → |(M.v i a t).toReal| ≤ C)
    (hL : ∀ i b b' t, M.abar ≤ b → b ≤ b' → t ∈ Icc 0 M.T →
      (M.v i b' t).toReal - (M.v i b t).toReal ≤ L * (b' - b))
    (hmono : ∀ i b b' t, M.abar ≤ b → b ≤ b' → t ∈ Icc 0 M.T →
      (M.v i b t).toReal ≤ (M.v i b' t).toReal)
    (hfin : ∀ i b t, M.abar ≤ b → t ∈ Icc 0 M.T → M.v i b t ≠ ⊥ ∧ M.v i b t ≠ ⊤)
    {j : Bool} {s τ : ℝ} (hs : s ∈ Icc 0 M.T) (hτ : 0 ≤ τ) (hsτ : s + τ ≤ M.T) :
    (M.v j a s).toReal ≤ (M.v j a (s + τ)).toReal + ((1 - exp (-(M.ρ * τ))) * C +
      τ * max (hstar M.γ ν) 0 + ν * exp (M.rhat * M.T) * ((a - M.abar) + M.K1) +
      L * (|a| * (exp (M.rhat * τ) - 1) + exp (M.rhat * M.T) * (M.y true * exp (M.rhat * M.T) * τ)) +
      2 * C * (M.lam j * τ)) := by
  set eT := exp (M.rhat * M.T) with heTdef
  have heT : 1 ≤ eT := one_le_exp (mul_nonneg M.rhat_nonneg M.hT.le)
  set Hp := max (hstar M.γ ν) 0 with hHpdef
  have hHp : 0 ≤ Hp := le_max_right _ _
  set δ := |a| * (exp (M.rhat * τ) - 1) + eT * (M.y true * eT * τ) with hδdef
  have hsτ' : s + τ ∈ Icc 0 M.T := ⟨by linarith [hs.1], hsτ⟩
  have hτT : τ ≤ M.T - s := by linarith
  obtain ⟨hvb, hvt⟩ := hfin j a s ha hs
  have hC0 : 0 ≤ C := le_trans (abs_nonneg _) (hC j s hs)
  set B := (1 - exp (-(M.ρ * τ))) * C + τ * Hp + ν * eT * ((a - M.abar) + M.K1) + L * δ +
    2 * C * (M.lam j * τ) with hBdef
  obtain ⟨vs, hvsdef⟩ : ∃ x, x = (M.v j a s).toReal := ⟨_, rfl⟩
  rw [← hvsdef]
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  -- an `ε`-optimal plan
  have hlt : ((vs - ε : ℝ) : EReal) < M.v j a s := by
    calc ((vs - ε : ℝ) : EReal) < ((vs : ℝ) : EReal) := EReal.coe_lt_coe_iff.mpr (by linarith)
      _ = M.v j a s := by rw [hvsdef]; exact EReal.coe_toReal hvt hvb
  have hlt' := hlt
  unfold Model.v at hlt'
  rw [lt_iSup_iff] at hlt'
  obtain ⟨c, hc'⟩ := hlt'
  rw [lt_iSup_iff] at hc'
  obtain ⟨⟨hplan, hfeas⟩, hobj⟩ := hc'
  have hobj_le : M.obj s a j c ≤ M.v j a s := by
    unfold Model.v
    exact le_iSup₂_of_le (f := fun (c : ℝ → Path → ℝ) (_ : IsPlan c ∧ M.Feasible s a j c) =>
      M.obj s a j c) c ⟨hplan, hfeas⟩ le_rfl
  have hobj_bot : M.obj s a j c ≠ ⊥ := ne_bot_of_gt hobj
  have hobj_top : M.obj s a j c ≠ ⊤ := ne_top_of_le_ne_top hvt hobj_le
  have hobj_real : vs - ε < (M.obj s a j c).toReal := by
    rw [← EReal.coe_toReal hobj_top hobj_bot] at hobj
    exact EReal.coe_lt_coe_iff.mp hobj
  obtain ⟨hcont, hdpp⟩ := h3.2 j a s τ c hs hτ hsτ hplan hfeas hobj_bot
  obtain ⟨hpos0, hint0, -⟩ := M.obj_ne_bot hobj_bot
  have hint := M.integrable_run_mono (h := τ) (H := M.T - s) hτT hint0
  have hposc := M.posCons_mono (h := τ) (H := M.T - s) hτT hpos0
  obtain ⟨hdeq, hFint⟩ := M.dppRhs_eq_integral (t := s) (a := a) hint hcont
  have hok := M.pathOK_ae hplan hfeas hposc hint hτ hτT
  set A1 := {ω : Path | state j τ ω = !j} with hA1def
  have hm1 := measurableSet_A1 j τ
  set K0 := τ * Hp + ν * eT * ((a - M.abar) + M.K1) +
    exp (-(M.ρ * τ)) * ((M.v j a (s + τ)).toReal + L * δ) with hK0def
  have hb : ∀ᵐ ω ∂(M.P j), M.pathF s a τ j c ω ≤ K0 + 2 * C * A1.indicator (fun _ => (1:ℝ)) ω := by
    filter_upwards [hok] with ω hω
    -- utility on `[0, τ]`
    have hcI' : IntegrableOn (fun σ => c σ ω) (Icc 0 τ) := by
      rw [integrableOn_Icc_iff_integrableOn_Ioc]
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hτ).mp hω.int
    have hU : ∫ σ in Icc 0 τ, M.run c (σ, ω) ≤
        (hstar M.γ ν * ∫ σ in Icc 0 τ, exp (-(M.ρ * σ))) +
          ν * ∫ σ in Icc 0 τ, exp (-(M.ρ * σ)) * c σ ω :=
      integral_util_le M.hρ.le (fun σ => hplan.nonneg σ ω) hω.pos hcI' hω.intRun
        (fun c' hc0 hc' => util_sub_le_hstar M.hγ hν hc0 hc')
    obtain ⟨hI0, -, hIh⟩ := M.I_bounds hτ
    have hhs : hstar M.γ ν * (∫ σ in Icc 0 τ, exp (-(M.ρ * σ))) ≤ τ * Hp := by
      calc hstar M.γ ν * (∫ σ in Icc 0 τ, exp (-(M.ρ * σ))) ≤
            Hp * (∫ σ in Icc 0 τ, exp (-(M.ρ * σ))) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) hI0
        _ ≤ Hp * τ := mul_le_mul_of_nonneg_left hIh hHp
        _ = τ * Hp := by ring
    have hDc : Continuous fun τ' => exp (-M.Dt s τ') := by
      unfold Dt
      exact ((M.continuous_R.comp (continuous_const.add continuous_id)).sub continuous_const).neg.rexp
    have hJ : ∫ σ in Icc 0 τ, exp (-(M.ρ * σ)) * c σ ω ≤
        eT * ∫ τ' in (0:ℝ)..τ, exp (-M.Dt s τ') * c τ' ω := by
      have h1 : IntegrableOn (fun σ => exp (-(M.ρ * σ)) * c σ ω) (Icc 0 τ) := by
        refine hcI'.bdd_mul (c := 1) ?_ ?_
        · exact ((by fun_prop : Continuous fun σ : ℝ => exp (-(M.ρ * σ)))).aestronglyMeasurable
        · filter_upwards [ae_restrict_mem measurableSet_Icc] with σ hσ
          rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
          exact exp_le_one_iff.mpr (by have := mul_nonneg M.hρ.le hσ.1; linarith)
      have h2 : IntegrableOn (fun σ => eT * (exp (-M.Dt s σ) * c σ ω)) (Icc 0 τ) :=
        (hcI'.continuousOn_mul hDc.continuousOn isCompact_Icc).const_mul eT
      rw [← setIntegral_Icc_eq_intervalIntegral hτ, ← integral_const_mul]
      refine setIntegral_mono_on h1 h2 measurableSet_Icc fun σ hσ => ?_
      have h3 : exp (-(M.ρ * σ)) ≤ 1 :=
        exp_le_one_iff.mpr (by have := mul_nonneg M.hρ.le hσ.1; linarith)
      have h4 : 1 ≤ eT * exp (-M.Dt s σ) := by
        rw [heTdef, ← exp_add]
        exact one_le_exp (by linarith [exp_le_exp.mp (M.Dt_le s ⟨hσ.1, by linarith [hσ.2]⟩ hs)])
      have h5 := hplan.nonneg σ ω
      nlinarith
    -- the budget over `[0, τ]`
    have hbud := M.budget_h (a := a) (j := j) hs hτ hsτ hω.int
    have hWa : 0 ≤ wealth M.y (M.Dt s) a j c τ ω - M.abar := by linarith [hω.feas]
    have hJ' : ∫ τ' in (0:ℝ)..τ, exp (-M.Dt s τ') * c τ' ω ≤ (a - M.abar) + M.K1 := by
      have := mul_nonneg (exp_pos (-M.Dt s τ)).le hWa; linarith
    -- the value at `s + τ`
    set Aτ := wealth M.y (M.Dt s) a j c τ ω with hAτdef
    have hAτle : Aτ ≤ a + δ := by
      have hw := deflated_wealth_gen M.y (M.Dt s) a j c τ ω
      have hy : IntervalIntegrable (fun τ' => M.y (state j τ' ω)) volume 0 τ := by
        refine (intervalIntegrable_const (c := M.y true)).mono_fun
          (M.measurable_y_state j ω).aestronglyMeasurable (ae_of_all _ fun τ' => ?_)
        simp only [Real.norm_eq_abs]
        rw [abs_of_nonneg (M.y_nonneg _), abs_of_nonneg (M.y_nonneg _)]
        exact M.y_le _
      have hEy : IntervalIntegrable (fun τ' => exp (-M.Dt s τ') * M.y (state j τ' ω)) volume 0 τ :=
        hy.continuousOn_mul hDc.continuousOn
      have hEc : IntervalIntegrable (fun τ' => exp (-M.Dt s τ') * c τ' ω) volume 0 τ :=
        hω.int.continuousOn_mul hDc.continuousOn
      have hsplit : ∫ τ' in (0:ℝ)..τ, exp (-M.Dt s τ') * (M.y (state j τ' ω) - c τ' ω) =
          (∫ τ' in (0:ℝ)..τ, exp (-M.Dt s τ') * M.y (state j τ' ω)) -
            ∫ τ' in (0:ℝ)..τ, exp (-M.Dt s τ') * c τ' ω := by
        rw [← intervalIntegral.integral_sub hEy hEc]; congr 1; funext τ'; ring
      have hc0 : 0 ≤ ∫ τ' in (0:ℝ)..τ, exp (-M.Dt s τ') * c τ' ω :=
        intervalIntegral.integral_nonneg hτ fun τ' _ => mul_nonneg (exp_pos _).le (hplan.nonneg τ' ω)
      have hYle : ∫ τ' in (0:ℝ)..τ, exp (-M.Dt s τ') * M.y (state j τ' ω) ≤ M.y true * eT * τ := by
        have h1 := intervalIntegral.integral_mono_on hτ hEy intervalIntegrable_const
          (fun τ' hτ' => by
            have := M.Dt_neg_le s ⟨hτ'.1, by linarith [hτ'.2]⟩ hs
            calc exp (-M.Dt s τ') * M.y (state j τ' ω) ≤ eT * M.y true :=
                  mul_le_mul this (M.y_le _) (M.y_nonneg _) (exp_pos _).le
              _ = M.y true * eT := by ring)
        rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h1
        linarith
      have hY0 : 0 ≤ ∫ τ' in (0:ℝ)..τ, exp (-M.Dt s τ') * M.y (state j τ' ω) :=
        intervalIntegral.integral_nonneg hτ fun τ' _ => mul_nonneg (exp_pos _).le (M.y_nonneg _)
      rw [hsplit] at hw
      have hepe : exp (M.Dt s τ) * exp (-M.Dt s τ) = 1 := by rw [← exp_add]; simp
      have hAeq : Aτ = exp (M.Dt s τ) * (a + ((∫ τ' in (0:ℝ)..τ, exp (-M.Dt s τ') * M.y (state j τ' ω)) -
          ∫ τ' in (0:ℝ)..τ, exp (-M.Dt s τ') * c τ' ω)) := by
        rw [← hw, ← mul_assoc, hepe, one_mul]
      have hDabs := M.Dt_abs_le s τ hτ
      have hEτ : exp (M.Dt s τ) ≤ exp (M.rhat * τ) := exp_le_exp.mpr (le_trans (le_abs_self _) hDabs)
      have hEτT : exp (M.rhat * τ) ≤ eT :=
        exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [hs.1]) M.rhat_nonneg)
      have hlo : exp (-(M.rhat * τ)) ≤ exp (M.Dt s τ) := exp_le_exp.mpr (by linarith [neg_abs_le (M.Dt s τ)])
      have ha1 : exp (M.Dt s τ) * a ≤ a + |a| * (exp (M.rhat * τ) - 1) := by
        rcases le_total 0 a with h | h
        · rw [abs_of_nonneg h]; nlinarith
        · rw [abs_of_nonpos h]
          have := add_one_le_exp (-(M.rhat * τ))
          have h2 : 1 - M.rhat * τ ≤ exp (M.Dt s τ) := by linarith
          have h3 : M.rhat * τ ≤ exp (M.rhat * τ) - 1 := by have := add_one_le_exp (M.rhat * τ); linarith
          nlinarith
      have ha2 : exp (M.Dt s τ) * (∫ τ' in (0:ℝ)..τ, exp (-M.Dt s τ') * M.y (state j τ' ω)) ≤
          eT * (M.y true * eT * τ) :=
        mul_le_mul (le_trans hEτ hEτT) hYle hY0 (by linarith)
      have ha3 : 0 ≤ exp (M.Dt s τ) * ∫ τ' in (0:ℝ)..τ, exp (-M.Dt s τ') * c τ' ω :=
        mul_nonneg (exp_pos _).le hc0
      rw [hAeq, hδdef]
      have e : exp (M.Dt s τ) * (a + ((∫ τ' in (0:ℝ)..τ, exp (-M.Dt s τ') * M.y (state j τ' ω)) -
          ∫ τ' in (0:ℝ)..τ, exp (-M.Dt s τ') * c τ' ω)) =
          exp (M.Dt s τ) * a + exp (M.Dt s τ) * (∫ τ' in (0:ℝ)..τ, exp (-M.Dt s τ') * M.y (state j τ' ω)) -
            exp (M.Dt s τ) * ∫ τ' in (0:ℝ)..τ, exp (-M.Dt s τ') * c τ' ω := by ring
      linarith
    have hval : ∀ i, (M.v i Aτ (s + τ)).toReal ≤ (M.v i a (s + τ)).toReal + L * δ := by
      intro i
      have hδ0 : 0 ≤ δ := by
        rw [hδdef]
        have h1 : 0 ≤ exp (M.rhat * τ) - 1 := by
          have := one_le_exp (mul_nonneg M.rhat_nonneg hτ); linarith
        have := M.y_nonneg true
        positivity
      rcases le_total Aτ a with h | h
      · have := hmono i Aτ a (s + τ) hω.feas h hsτ'
        have : 0 ≤ L * δ := mul_nonneg hL0 hδ0
        linarith
      · have h1 := hL i a Aτ (s + τ) ha h hsτ'
        have h2 : L * (Aτ - a) ≤ L * δ := mul_le_mul_of_nonneg_left (by linarith) hL0
        linarith
    have hcv : M.contVal j a s τ c ω = (M.v (state j τ ω) Aτ (s + τ)).toReal := rfl
    have hex := exp_pos (-(M.ρ * τ))
    have hex1 : exp (-(M.ρ * τ)) ≤ 1 :=
      exp_le_one_iff.mpr (by have := mul_nonneg M.hρ.le hτ; linarith)
    have hsw : M.contVal j a s τ c ω ≤ (M.v j a (s + τ)).toReal + L * δ +
        2 * C * A1.indicator (fun _ => (1:ℝ)) ω := by
      rw [hcv]
      by_cases hω1 : ω ∈ A1
      · rw [indicator_of_mem hω1, mul_one]
        have hs1 : state j τ ω = !j := hω1
        rw [hs1]
        have h1 := hval (!j)
        have h2 := hC (!j) (s + τ) hsτ'
        have h3 := hC j (s + τ) hsτ'
        have := le_abs_self (M.v (!j) a (s + τ)).toReal
        have := neg_abs_le (M.v j a (s + τ)).toReal
        linarith
      · rw [indicator_of_notMem hω1, mul_zero, add_zero]
        have hs1 : state j τ ω = j := by
          rcases state_eq_or j τ ω with h | h
          · exact h
          · exact absurd h hω1
        rw [hs1]; exact hval j
    have h2C : 0 ≤ 2 * C * A1.indicator (fun _ => (1:ℝ)) ω := by
      have : 0 ≤ A1.indicator (fun _ => (1:ℝ)) ω := indicator_nonneg (fun _ _ => zero_le_one) ω
      positivity
    have hexc : exp (-(M.ρ * τ)) * M.contVal j a s τ c ω ≤
        exp (-(M.ρ * τ)) * ((M.v j a (s + τ)).toReal + L * δ) +
          2 * C * A1.indicator (fun _ => (1:ℝ)) ω := by
      have := mul_le_mul_of_nonneg_left hsw hex.le
      have := mul_le_of_le_one_left h2C hex1
      have e : exp (-(M.ρ * τ)) * ((M.v j a (s + τ)).toReal + L * δ +
          2 * C * A1.indicator (fun _ => (1:ℝ)) ω) = exp (-(M.ρ * τ)) * ((M.v j a (s + τ)).toReal + L * δ) +
            exp (-(M.ρ * τ)) * (2 * C * A1.indicator (fun _ => (1:ℝ)) ω) := by ring
      linarith
    unfold pathF
    have hνJ := mul_le_mul_of_nonneg_left hJ hν.le
    have hνJ' := mul_le_mul_of_nonneg_left hJ' (mul_nonneg hν.le (by linarith : (0:ℝ) ≤ eT))
    rw [hK0def]
    have e2 : ν * (eT * ∫ τ' in (0:ℝ)..τ, exp (-M.Dt s τ') * c τ' ω) =
        ν * eT * ∫ τ' in (0:ℝ)..τ, exp (-M.Dt s τ') * c τ' ω := by ring
    linarith
  -- integrate
  have hGI : Integrable (fun ω => K0 + 2 * C * A1.indicator (fun _ => (1:ℝ)) ω) (M.P j) :=
    (integrable_const K0).add (((integrable_const (1:ℝ)).indicator hm1).const_mul (2 * C))
  have hind : ∫ ω, A1.indicator (fun _ => (1:ℝ)) ω ∂(M.P j) = (M.P j A1).toReal := by
    rw [integral_indicator_const _ hm1]; simp only [Measure.real, smul_eq_mul, mul_one]; rfl
  have hint_G : ∫ ω, (K0 + 2 * C * A1.indicator (fun _ => (1:ℝ)) ω) ∂(M.P j) =
      K0 + 2 * C * (M.P j A1).toReal := by
    rw [integral_add (integrable_const K0) (((integrable_const (1:ℝ)).indicator hm1).const_mul
      (2 * C)), integral_const, probReal_univ, one_smul, integral_const_mul, hind]
  have hFG := integral_mono_ae hFint hGI hb
  rw [hint_G, ← hdeq] at hFG
  have hpr := M.prob_switch_le j hτ
  rw [← hA1def] at hpr
  have h5 : 2 * C * (M.P j A1).toReal ≤ 2 * C * (M.lam j * τ) :=
    mul_le_mul_of_nonneg_left hpr (by linarith)
  have hvC := hC j (s + τ) hsτ'
  have hex1 : exp (-(M.ρ * τ)) ≤ 1 := exp_le_one_iff.mpr (by have := mul_nonneg M.hρ.le hτ; linarith)
  have h6 : exp (-(M.ρ * τ)) * ((M.v j a (s + τ)).toReal + L * δ) ≤
      (M.v j a (s + τ)).toReal + (1 - exp (-(M.ρ * τ))) * C + L * δ := by
    have h3 : 0 ≤ 1 - exp (-(M.ρ * τ)) := by linarith
    have h4 := mul_le_mul_of_nonneg_left hvC h3
    have h7 := mul_le_mul_of_nonneg_left (neg_abs_le (M.v j a (s + τ)).toReal) h3
    have hδ0 : 0 ≤ L * δ := by
      refine mul_nonneg hL0 ?_
      rw [hδdef]
      have h1 : 0 ≤ exp (M.rhat * τ) - 1 := by
        have := one_le_exp (mul_nonneg M.rhat_nonneg hτ); linarith
      have := M.y_nonneg true
      positivity
    have h8 := mul_le_of_le_one_left hδ0 hex1
    have e : exp (-(M.ρ * τ)) * ((M.v j a (s + τ)).toReal + L * δ) =
        (M.v j a (s + τ)).toReal - (1 - exp (-(M.ρ * τ))) * (M.v j a (s + τ)).toReal +
          exp (-(M.ρ * τ)) * (L * δ) := by ring
    linarith
  have hobj_dpp := hdpp
  rw [hK0def] at hFG
  linarith

set_option maxHeartbeats 2000000 in
/-- **Step 4 of the proof of Lemma 25 (continuity).** Given the dynamic programming principle
(Step 3), the value is continuous on `[a̲, ∞) × [0, T]`. -/
theorem step4 (h3 : M.Step3) : M.Step4 := by
  intro j
  obtain ⟨hfin, Cg, ϑ, hCg, hϑ0, hϑ1, hgrow⟩ := M.step1
  obtain ⟨hmono', L, hL0, hL⟩ := M.step2
  have hmono : ∀ i b b' t, M.abar ≤ b → b ≤ b' → t ∈ Icc 0 M.T →
      (M.v i b t).toReal ≤ (M.v i b' t).toReal := fun i b b' t hb hbb ht =>
    EReal.toReal_le_toReal (hmono' i b b' t hb hbb ht) (hfin i b t hb ht).1
      (hfin i b' t (le_trans hb hbb) ht).2
  have hLabs : ∀ b b' t, M.abar ≤ b → M.abar ≤ b' → t ∈ Icc 0 M.T →
      |(M.v j b' t).toReal - (M.v j b t).toReal| ≤ L * |b' - b| := by
    intro b b' t hb hb' ht
    rcases le_total b b' with h | h
    · have h1 := hL j b b' t hb h ht
      have h2 := hmono j b b' t hb h ht
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; exact h1
    · have h1 := hL j b' b t hb' h ht
      have h2 := hmono j b' b t hb' h ht
      rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
  rw [Metric.continuousOn_iff]
  rintro ⟨a, t⟩ ⟨ha, ht⟩ ε hε
  simp only at ha ht
  set C := Cg * (1 + (a - M.abar) ^ ϑ) with hCdef
  have hC : ∀ i t', t' ∈ Icc 0 M.T → |(M.v i a t').toReal| ≤ C :=
    fun i t' ht' => hgrow i a t' ha ht'
  have hC0 : 0 ≤ C := le_trans (abs_nonneg _) (hC j t ht)
  set eT := exp (M.rhat * M.T) with heTdef
  have heT : 1 ≤ eT := one_le_exp (mul_nonneg M.rhat_nonneg M.hT.le)
  have hK1 := M.K1_nonneg
  set Q := eT * ((a - M.abar) + M.K1) with hQdef
  have hQ : 0 ≤ Q := by rw [hQdef]; have : 0 ≤ a - M.abar := by linarith
                        positivity
  set ν := ε / (8 * (Q + 1)) with hνdef
  have hν : 0 < ν := by positivity
  have hνQ : ν * eT * ((a - M.abar) + M.K1) ≤ ε / 8 := by
    have : ν * eT * ((a - M.abar) + M.K1) = ν * Q := by rw [hQdef]; ring
    rw [this, hνdef, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  -- the two time errors are continuous in `τ`
  set Hp := max (hstar M.γ ν) 0
  let El : ℝ → ℝ := fun τ => (1 - exp (-(M.ρ * τ))) * C + M.Ud * τ +
    L * (a - M.abar) * (M.rhat * τ) + 2 * C * (M.lam j * τ)
  let Eu : ℝ → ℝ := fun τ => (1 - exp (-(M.ρ * τ))) * C + τ * Hp +
    L * (|a| * (exp (M.rhat * τ) - 1) + eT * (M.y true * eT * τ)) + 2 * C * (M.lam j * τ)
  have hElc : ContinuousAt El 0 := by fun_prop
  have hEuc : ContinuousAt Eu 0 := by fun_prop
  have hEl0 : El 0 = 0 := by simp [El]
  have hEu0 : Eu 0 = 0 := by simp [Eu]
  obtain ⟨δ1, hδ1, hδ1'⟩ := Metric.continuousAt_iff.mp hElc (ε / 8) (by positivity)
  obtain ⟨δ2, hδ2, hδ2'⟩ := Metric.continuousAt_iff.mp hEuc (ε / 8) (by positivity)
  have htime : ∀ s τ, s ∈ Icc 0 M.T → 0 ≤ τ → s + τ ≤ M.T → τ < min δ1 δ2 →
      |(M.v j a (s + τ)).toReal - (M.v j a s).toReal| < ε / 4 := by
    intro s τ hs hτ hsτ hτδ
    have hl := M.time_lower h3 ha hL0 hC hL hmono hfin (j := j) hs hτ hsτ
    have hu := M.time_upper h3 ha hL0 hν hC hL hmono hfin (j := j) hs hτ hsτ
    have h1 := hδ1' (show dist τ 0 < δ1 by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hτ]; exact lt_of_lt_of_le hτδ (min_le_left _ _))
    have h2 := hδ2' (show dist τ 0 < δ2 by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hτ]; exact lt_of_lt_of_le hτδ (min_le_right _ _))
    rw [Real.dist_eq, hEl0, sub_zero] at h1
    rw [Real.dist_eq, hEu0, sub_zero] at h2
    have h1' := (abs_lt.mp h1).2
    have h2' := (abs_lt.mp h2).2
    simp only [El] at h1'
    simp only [Eu] at h2'
    rw [abs_lt]; constructor <;> linarith
  refine ⟨min (min δ1 δ2) (ε / (4 * (L + 1))), by positivity, ?_⟩
  rintro ⟨a', t'⟩ ⟨ha', ht'⟩ hd
  simp only at ha' ht'
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq] at hd
  have hda : |a' - a| < ε / (4 * (L + 1)) :=
    lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hd (min_le_right _ _))
  have hdt : |t' - t| < min δ1 δ2 :=
    lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hd (min_le_left _ _))
  rw [Real.dist_eq]
  have hw := hLabs a a' t' ha ha' ht'
  have hwL : L * |a' - a| ≤ ε / 4 := by
    have := mul_le_mul_of_nonneg_left hda.le hL0
    have e : L * (ε / (4 * (L + 1))) ≤ ε / 4 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    linarith
  have hti : |(M.v j a t').toReal - (M.v j a t).toReal| < ε / 4 := by
    rcases le_total t t' with h | h
    · have := htime t (t' - t) ht (by linarith) (by rw [add_sub_cancel]; exact ht'.2)
        (by rw [abs_of_nonneg (by linarith)] at hdt; exact hdt)
      rwa [add_sub_cancel] at this
    · have := htime t' (t - t') ht' (by linarith) (by rw [add_sub_cancel]; exact ht.2)
        (by rw [abs_of_nonpos (by linarith)] at hdt; linarith)
      rw [add_sub_cancel, abs_sub_comm] at this; exact this
  calc |(M.v j a' t').toReal - (M.v j a t).toReal|
      ≤ |(M.v j a' t').toReal - (M.v j a t').toReal| + |(M.v j a t').toReal - (M.v j a t).toReal| :=
        abs_sub_le _ _ _
    _ < ε := by linarith

end Model

end MFG.Household
