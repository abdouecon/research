import MFGExistence.HouseholdSetup

/-!
# The Hamiltonian of CRRA utility

`H̃(μ) = sup_{c ≥ 0} (u(c) - μ c)` for `u(c) = c^{1-γ}/(1-γ)` (`log c` when `γ = 1`).

* `util_le_tangent`: concavity, `u(c) ≤ u(d) + u'(d)(c - d)` with `u'(d) = d^{-γ}`.
* `Htilde_eq_hstar`: for `μ > 0`, `H̃(μ) = u(c*) - μ c*` with `c* = μ^{-1/γ}`; `continuousOn_hstar`.
* `Htilde_eq_top`: `H̃(μ) = +∞` for `μ < 0`, and for `μ = 0` when `γ ≤ 1`.
* `Htilde_zero_ne_top`: for `γ > 1`, `H̃(0)` is finite.
-/

namespace MFG.Household

open Set Real

lemma util_one (c : ℝ) : util 1 c = Real.log c := by simp [util]

lemma util_ne_one {γ : ℝ} (hγ : γ ≠ 1) (c : ℝ) : util γ c = c ^ (1 - γ) / (1 - γ) := by
  simp [util, hγ]

/-- Weighted AM–GM in the form `1 + p (x - 1) ≤ x^p` for `p < 0` and `x > 0`. -/
lemma one_add_mul_le_rpow_of_neg {p x : ℝ} (hp : p < 0) (hx : 0 < x) :
    1 + p * (x - 1) ≤ x ^ p := by
  have hq0 : 0 < -p := by linarith
  have h1q : 0 < 1 + -p := by linarith
  have hw1 : 0 ≤ 1 / (1 + -p) := by positivity
  have hw2 : 0 ≤ -p / (1 + -p) := by positivity
  have hw : 1 / (1 + -p) + -p / (1 + -p) = 1 := by field_simp
  have h := Real.geom_mean_le_arith_mean2_weighted hw1 hw2 (rpow_pos_of_pos hx p).le hx.le hw
  have hprod : (x ^ p) ^ (1 / (1 + -p)) * x ^ (-p / (1 + -p)) = 1 := by
    rw [← rpow_mul hx.le, ← rpow_add hx]
    have : p * (1 / (1 + -p)) + -p / (1 + -p) = 0 := by field_simp; ring
    rw [this, rpow_zero]
  rw [hprod] at h
  have e : 1 / (1 + -p) * x ^ p + -p / (1 + -p) * x = (x ^ p + -p * x) / (1 + -p) := by
    field_simp
  rw [e, le_div_iff₀ h1q] at h
  nlinarith

/-- Concavity of utility: the tangent line at `d > 0` lies above the graph. -/
lemma util_le_tangent {γ c d : ℝ} (hγ : 0 < γ) (hd : 0 < d) (hc : 0 ≤ c)
    (hc' : 1 ≤ γ → 0 < c) : util γ c ≤ util γ d + d ^ (-γ) * (c - d) := by
  by_cases h1 : γ = 1
  · subst h1
    have hc0 := hc' le_rfl
    rw [util_one, util_one, rpow_neg_one]
    have := Real.log_le_sub_one_of_pos (div_pos hc0 hd)
    rw [Real.log_div hc0.ne' hd.ne'] at this
    have e : c / d - 1 = d⁻¹ * (c - d) := by field_simp
    linarith
  · rw [util_ne_one h1, util_ne_one h1]
    set p := 1 - γ with hp
    have hdp : 0 < d ^ p := rpow_pos_of_pos hd p
    have hdγ : d ^ (-γ) = d ^ p / d := by
      rw [show -γ = p - 1 by rw [hp]; ring, rpow_sub_one hd.ne']
    set x := c / d with hx
    have hx0 : 0 ≤ x := div_nonneg hc hd.le
    have hcx : c = x * d := by rw [hx]; field_simp
    have hcp : c ^ p = x ^ p * d ^ p := by rw [hcx, mul_rpow hx0 hd.le]
    -- reduce to `x^p / p ≤ 1/p + x - 1`
    have key : x ^ p / p ≤ 1 / p + (x - 1) := by
      rcases lt_or_gt_of_ne h1 with hlt | hgt
      · -- `0 < p < 1`
        have hp0 : 0 < p := by rw [hp]; linarith
        have hp1 : p ≤ 1 := by rw [hp]; linarith
        have b := rpow_one_add_le_one_add_mul_self (s := x - 1) (by linarith) hp0.le hp1
        rw [show 1 + (x - 1) = x by ring] at b
        have hpne : p ≠ 0 := by linarith
        have e : x ^ p / p - (1 / p + (x - 1)) = (x ^ p - (1 + p * (x - 1))) / p := by
          field_simp
        have : (x ^ p - (1 + p * (x - 1))) / p ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (by linarith) hp0.le
        linarith
      · -- `p < 0`
        have hp0 : p < 0 := by rw [hp]; linarith
        have hxpos : 0 < x := div_pos (hc' hgt.le) hd
        have b := one_add_mul_le_rpow_of_neg hp0 hxpos
        have hpne : p ≠ 0 := by linarith
        have e : x ^ p / p - (1 / p + (x - 1)) = (x ^ p - (1 + p * (x - 1))) / p := by
          field_simp
        have : (x ^ p - (1 + p * (x - 1))) / p ≤ 0 :=
          div_nonpos_of_nonneg_of_nonpos (by linarith) hp0.le
        linarith
    rw [hcp, hdγ]
    have e1 : x ^ p * d ^ p / p = d ^ p * (x ^ p / p) := by ring
    have e2 : d ^ p / p + d ^ p / d * (c - d) = d ^ p * (1 / p + (x - 1)) := by
      rw [hcx]; field_simp
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_left key hdp.le

lemma util_mono {γ c c' : ℝ} (hγ : 0 < γ) (hc : 0 < c) (hcc : c ≤ c') :
    util γ c ≤ util γ c' := by
  have hc' : 0 < c' := lt_of_lt_of_le hc hcc
  have := util_le_tangent hγ hc hc'.le (fun _ => hc')
  have := util_le_tangent hγ hc' hc.le (fun _ => hc)
  have hd : 0 < c ^ (-γ) := rpow_pos_of_pos hc _
  have hd' : 0 < c' ^ (-γ) := rpow_pos_of_pos hc' _
  nlinarith

lemma continuousOn_util {γ : ℝ} : ContinuousOn (util γ) (Ioi 0) := by
  by_cases h1 : γ = 1
  · subst h1
    have e : util 1 = Real.log := funext util_one
    rw [e]
    exact Real.continuousOn_log.mono (fun x hx => ne_of_gt hx)
  · have e : util γ = fun c => c ^ (1 - γ) / (1 - γ) := funext (util_ne_one h1)
    rw [e]
    exact (ContinuousOn.rpow_const continuousOn_id (fun x hx => Or.inl (ne_of_gt hx))).div_const _

/-- The maximized Hamiltonian for `μ > 0`: `u(c*) - μ c*` with `c* = μ^{-1/γ}`. -/
noncomputable def hstar (γ μ : ℝ) : ℝ := util γ (μ ^ (-γ⁻¹)) - μ * μ ^ (-γ⁻¹)

lemma cstar_rpow {γ μ : ℝ} (hγ : 0 < γ) (hμ : 0 < μ) : (μ ^ (-γ⁻¹)) ^ (-γ) = μ := by
  rw [← rpow_mul hμ.le]
  have : -γ⁻¹ * -γ = 1 := by field_simp
  rw [this, rpow_one]

/-- The dual bound `u(c) ≤ H̃(μ) + μ c`. -/
lemma util_sub_le_hstar {γ μ c : ℝ} (hγ : 0 < γ) (hμ : 0 < μ) (hc : 0 ≤ c)
    (hc' : 1 ≤ γ → 0 < c) : util γ c - μ * c ≤ hstar γ μ := by
  have hd : 0 < μ ^ (-γ⁻¹) := rpow_pos_of_pos hμ _
  have := util_le_tangent hγ hd hc hc'
  rw [cstar_rpow hγ hμ] at this
  unfold hstar
  linarith

lemma continuousOn_hstar {γ : ℝ} : ContinuousOn (hstar γ) (Ioi 0) := by
  unfold hstar
  have h1 : ContinuousOn (fun μ : ℝ => μ ^ (-γ⁻¹)) (Ioi 0) :=
    ContinuousOn.rpow_const continuousOn_id (fun x hx => Or.inl (ne_of_gt hx))
  refine ContinuousOn.sub ?_ (continuousOn_id.mul h1)
  exact continuousOn_util.comp h1 (fun x hx => rpow_pos_of_pos hx _)

lemma Htilde_ge {γ μ c : ℝ} (hc : 0 ≤ c) (hc' : 1 ≤ γ → 0 < c) :
    ((util γ c - μ * c : ℝ) : EReal) ≤ Comparison.Htilde (utilE γ) μ := by
  unfold Comparison.Htilde
  refine le_iSup₂_of_le c hc ?_
  have : utilE γ c = (util γ c : EReal) := by
    unfold utilE
    split_ifs with h1
    · have := hc' h1.1; linarith [h1.2]
    · rfl
  rw [this, EReal.coe_sub]

lemma Htilde_le_of {γ μ : ℝ} {B : EReal}
    (h : ∀ c : ℝ, 0 ≤ c → (1 ≤ γ → 0 < c) → ((util γ c - μ * c : ℝ) : EReal) ≤ B) :
    Comparison.Htilde (utilE γ) μ ≤ B := by
  unfold Comparison.Htilde
  refine iSup₂_le fun c hc => ?_
  unfold utilE
  split_ifs with h1
  · simp
  · rw [← EReal.coe_sub]
    refine h c hc fun hγ => ?_
    by_contra hcon
    exact h1 ⟨hγ, not_lt.mp hcon⟩

lemma Htilde_eq_hstar {γ μ : ℝ} (hγ : 0 < γ) (hμ : 0 < μ) :
    Comparison.Htilde (utilE γ) μ = (hstar γ μ : EReal) := by
  apply le_antisymm
  · exact Htilde_le_of fun c hc hc' => EReal.coe_le_coe_iff.mpr (util_sub_le_hstar hγ hμ hc hc')
  · have hd : 0 < μ ^ (-γ⁻¹) := rpow_pos_of_pos hμ _
    have := Htilde_ge (γ := γ) (μ := μ) hd.le (fun _ => hd)
    unfold hstar
    exact this

lemma Htilde_eq_top {γ μ : ℝ} (hγ : 0 < γ) (h : μ < 0 ∨ (μ = 0 ∧ γ ≤ 1)) :
    Comparison.Htilde (utilE γ) μ = ⊤ := by
  rw [EReal.eq_top_iff_forall_lt]
  intro M
  rcases h with hμ | ⟨hμ, hγ1⟩
  · -- consume a lot: `u(c) - μ c ≥ u(1) + |μ| c`
    set c := max 1 ((M + 1 - util γ 1) / (-μ)) with hcdef
    have hc1 : 1 ≤ c := le_max_left _ _
    have hcM : (M + 1 - util γ 1) / (-μ) ≤ c := le_max_right _ _
    have hu := util_mono hγ one_pos hc1
    have : M + 1 - util γ 1 ≤ c * (-μ) := (div_le_iff₀ (by linarith)).mp hcM
    have hlt : M < util γ c - μ * c := by nlinarith
    exact lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr hlt)
      (Htilde_ge (by linarith) (fun _ => by linarith))
  · subst hμ
    rcases eq_or_lt_of_le hγ1 with h1 | h1
    · subst h1
      have hlt : M < util 1 (exp (M + 1)) - 0 * exp (M + 1) := by
        rw [util_one, Real.log_exp]; linarith
      exact lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr hlt)
        (Htilde_ge (exp_pos _).le (fun _ => exp_pos _))
    · -- `γ < 1`: `u(c) = c^{1-γ}/(1-γ)` is unbounded
      have hp : 0 < 1 - γ := by linarith
      set c := (max M 0 * (1 - γ) + 1) ^ (1 / (1 - γ)) with hcdef
      have hbase : 0 < max M 0 * (1 - γ) + 1 := by
        have := le_max_right M 0; positivity
      have hc : 0 < c := rpow_pos_of_pos hbase _
      have hcp : c ^ (1 - γ) = max M 0 * (1 - γ) + 1 := by
        rw [hcdef, ← rpow_mul hbase.le, one_div, inv_mul_cancel₀ hp.ne', rpow_one]
      have hlt : M < util γ c - 0 * c := by
        rw [util_ne_one (ne_of_lt h1), hcp, zero_mul, sub_zero, lt_div_iff₀ hp]
        have := le_max_left M 0
        nlinarith
      exact lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr hlt) (Htilde_ge hc.le (fun _ => hc))

lemma Htilde_zero_ne_top {γ : ℝ} (hγ : 1 < γ) : Comparison.Htilde (utilE γ) 0 ≠ ⊤ := by
  refine ne_top_of_le_ne_top (b := ((0 : ℝ) : EReal)) (EReal.coe_ne_top 0) ?_
  refine Htilde_le_of fun c hc hc' => EReal.coe_le_coe_iff.mpr ?_
  have hc0 := hc' hγ.le
  rw [util_ne_one (ne_of_gt hγ), zero_mul, sub_zero]
  exact div_nonpos_of_nonneg_of_nonpos (rpow_pos_of_pos hc0 _).le (by linarith)

lemma Htilde_ne_bot {γ μ : ℝ} : Comparison.Htilde (utilE γ) μ ≠ ⊥ :=
  ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) (Htilde_ge (γ := γ) (μ := μ) one_pos.le (fun _ => one_pos))

end MFG.Household
