import MFGExistence.Hamiltonian

/-!
# Sublinear growth from the dual bound

If a value `f` is at most `A H̃(ν)⁺ + ν (b + K)` for every `ν > 0`, where `b` is wealth above the
limit, then it grows less than linearly in `b` (`growth_of_dual`). The exponent is `1 - γ` when
`γ < 1` and `1/2` otherwise, in `(max(0, 1-γ), 1)` as in Step 1 of the proof of Lemma 25.
-/

namespace MFG.Household

open Set Real

lemma hstar_rpow {γ B : ℝ} (hγ : 0 < γ) (h1 : γ ≠ 1) (hB : 0 < B) :
    hstar γ (B ^ (-γ)) = B ^ (1 - γ) * γ / (1 - γ) := by
  unfold hstar
  have e1 : (B ^ (-γ)) ^ (-γ⁻¹) = B := by
    rw [← rpow_mul hB.le, show -γ * -γ⁻¹ = 1 by field_simp, rpow_one]
  rw [e1, util_ne_one h1]
  have e2 : B ^ (-γ) * B = B ^ (1 - γ) := by
    rw [show (1 - γ) = -γ + 1 by ring, rpow_add hB, rpow_one]
  rw [e2]
  have : (1 - γ) ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
  field_simp
  ring

lemma hstar_one_inv {B : ℝ} (hB : 0 < B) : hstar 1 B⁻¹ = Real.log B - 1 := by
  unfold hstar
  rw [inv_one, rpow_neg_one, inv_inv, util_one, inv_mul_cancel₀ hB.ne']

lemma hstar_nonpos {γ ν : ℝ} (hγ : 1 < γ) (hν : 0 < ν) : hstar γ ν ≤ 0 := by
  unfold hstar
  have hc : 0 < ν ^ (-γ⁻¹) := rpow_pos_of_pos hν _
  rw [util_ne_one (ne_of_gt hγ)]
  have h1 : (ν ^ (-γ⁻¹)) ^ (1 - γ) / (1 - γ) ≤ 0 :=
    div_nonpos_of_nonneg_of_nonpos (rpow_pos_of_pos hc _).le (by linarith)
  have h2 : 0 ≤ ν * ν ^ (-γ⁻¹) := (mul_pos hν hc).le
  linarith

/-- `(b + k)^p ≤ (2k)^p + 2^p b^p` for `p ≥ 0`. -/
lemma rpow_add_le' {b k p : ℝ} (hb : 0 ≤ b) (hk : 0 ≤ k) (hp : 0 ≤ p) :
    (b + k) ^ p ≤ (2 * k) ^ p + 2 ^ p * b ^ p := by
  have h1 : 0 ≤ (2 * k) ^ p := rpow_nonneg (by positivity) _
  have h2 : 0 ≤ 2 ^ p * b ^ p := by positivity
  rcases le_total b k with h | h
  · have := rpow_le_rpow (by positivity) (show b + k ≤ 2 * k by linarith) hp
    linarith
  · have := rpow_le_rpow (by positivity) (show b + k ≤ 2 * b by linarith) hp
    rw [mul_rpow (by norm_num) hb] at this
    linarith

lemma log_le_two_sqrt {x : ℝ} (hx : 0 < x) : Real.log x ≤ 2 * x ^ (1 / 2 : ℝ) := by
  have hs : 0 < x ^ (1 / 2 : ℝ) := rpow_pos_of_pos hx _
  have h1 := Real.log_le_sub_one_of_pos hs
  have h2 : Real.log (x ^ (1 / 2 : ℝ)) = 1 / 2 * Real.log x := Real.log_rpow hx _
  linarith

/-- **Growth from the dual bound.** If `L ≤ f ≤ A H̃(ν)⁺ + E ν (b + K)` for every `ν > 0`, then
`|f| ≤ C (1 + b^ϑ)` with `0 ≤ ϑ < 1`, for constants that do not depend on `b`. -/
theorem growth_of_dual {γ A K L E : ℝ} (hγ : 0 < γ) (hA : 0 ≤ A) (hK : 0 ≤ K) (hE : 0 < E) :
    ∃ C ϑ : ℝ, 0 ≤ C ∧ 0 ≤ ϑ ∧ ϑ < 1 ∧ ∀ b f : ℝ, 0 ≤ b → L ≤ f →
      (∀ ν > 0, f ≤ A * max (hstar γ ν) 0 + E * ν * (b + K)) → |f| ≤ C * (1 + b ^ ϑ) := by
  have habs : ∀ f U : ℝ, L ≤ f → f ≤ U → 0 ≤ U → |f| ≤ |L| + U := by
    intro f U h1 h2 h3
    rcases le_total 0 f with h | h
    · rw [abs_of_nonneg h]; linarith [abs_nonneg L]
    · rw [abs_of_nonpos h]; linarith [neg_abs_le L]
  rcases lt_trichotomy γ 1 with h1 | h1 | h1
  · -- `γ < 1`: exponent `1 - γ`
    set p := 1 - γ with hp
    have hp0 : 0 < p := by linarith
    have h1γ : 0 < 1 - γ := by linarith
    obtain ⟨D, hD⟩ : ∃ D, D = A * E ^ ((1 - γ) / γ) * γ / (1 - γ) + 1 := ⟨_, rfl⟩
    have hD0 : 0 ≤ D := by
      rw [hD]; have := rpow_pos_of_pos hE ((1 - γ) / γ); positivity
    refine ⟨|L| + D * ((2 * (K + 1)) ^ p + 2 ^ p), p, by positivity, hp0.le, by linarith,
      fun b f hb hLf hf => ?_⟩
    set B := b + K + 1 with hBdef
    have hB : 0 < B := by linarith
    set B' := E ^ γ⁻¹ * B with hB'def
    have hB' : 0 < B' := mul_pos (rpow_pos_of_pos hE _) hB
    have hν : 0 < B' ^ (-γ) := rpow_pos_of_pos hB' _
    have hfB := hf _ hν
    rw [hstar_rpow hγ (ne_of_lt h1) hB'] at hfB
    have hsn : 0 ≤ B' ^ (1 - γ) * γ / (1 - γ) := by
      have := rpow_pos_of_pos hB' (1 - γ); positivity
    rw [max_eq_left hsn] at hfB
    have hEB : E * B' ^ (-γ) = B ^ (-γ) := by
      rw [hB'def, mul_rpow (rpow_pos_of_pos hE _).le hB.le, ← rpow_mul hE.le,
        show γ⁻¹ * -γ = -1 by field_simp, rpow_neg_one]
      field_simp
    have hB'p : B' ^ (1 - γ) = E ^ ((1 - γ) / γ) * B ^ (1 - γ) := by
      rw [hB'def, mul_rpow (rpow_pos_of_pos hE _).le hB.le, ← rpow_mul hE.le]
      congr 2; field_simp
    have h2 : E * B' ^ (-γ) * (b + K) ≤ B ^ (1 - γ) := by
      rw [hEB]
      have : B ^ (-γ) * B = B ^ (1 - γ) := by
        rw [show (1 - γ) = -γ + 1 by ring, rpow_add hB, rpow_one]
      rw [← this]; exact mul_le_mul_of_nonneg_left (by linarith) (rpow_pos_of_pos hB _).le
    have hU : f ≤ D * B ^ p := by
      rw [hD, hp]
      have e : A * (B' ^ (1 - γ) * γ / (1 - γ)) =
          A * E ^ ((1 - γ) / γ) * γ / (1 - γ) * B ^ (1 - γ) := by rw [hB'p]; ring
      linarith
    have hBp : B ^ p ≤ (2 * (K + 1)) ^ p + 2 ^ p * b ^ p := by
      rw [hBdef, show b + K + 1 = b + (K + 1) by ring]
      exact rpow_add_le' hb (by linarith) hp0.le
    have hbp : 0 ≤ b ^ p := rpow_nonneg hb _
    have h2p : (1:ℝ) ≤ 2 ^ p := one_le_rpow (by norm_num) hp0.le
    have hfin := habs f (D * B ^ p) hLf hU (by positivity)
    have : D * B ^ p ≤ D * ((2 * (K + 1)) ^ p + 2 ^ p) * (1 + b ^ p) := by
      have : (2 * (K + 1)) ^ p + 2 ^ p * b ^ p ≤ ((2 * (K + 1)) ^ p + 2 ^ p) * (1 + b ^ p) := by
        have := rpow_nonneg (show (0:ℝ) ≤ 2 * (K + 1) by linarith) p
        nlinarith
      calc D * B ^ p ≤ D * ((2 * (K + 1)) ^ p + 2 ^ p * b ^ p) :=
            mul_le_mul_of_nonneg_left hBp hD0
        _ ≤ D * (((2 * (K + 1)) ^ p + 2 ^ p) * (1 + b ^ p)) := mul_le_mul_of_nonneg_left this hD0
        _ = _ := by ring
    have hL : |L| ≤ |L| * (1 + b ^ p) := le_mul_of_one_le_right (abs_nonneg L) (by linarith)
    nlinarith
  · -- `γ = 1`: logarithmic growth, exponent `1/2`
    subst h1
    refine ⟨|L| + 1 + A * |Real.log E| +
        2 * A * ((2 * (K + 1)) ^ (1 / 2 : ℝ) + 2 ^ (1 / 2 : ℝ)), 1 / 2, by positivity,
      by norm_num, by norm_num, fun b f hb hLf hf => ?_⟩
    set B := b + K + 1 with hBdef
    have hB : 0 < B := by linarith
    have hEB : 0 < E * B := mul_pos hE hB
    have hfB := hf (E * B)⁻¹ (inv_pos.mpr hEB)
    rw [hstar_one_inv hEB, Real.log_mul hE.ne' hB.ne'] at hfB
    have h2 : E * (E * B)⁻¹ * (b + K) ≤ 1 := by
      rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ hE.ne', one_mul, inv_mul_le_iff₀ hB]; linarith
    have hlog := log_le_two_sqrt hB
    have hm : max (Real.log E + Real.log B - 1) 0 ≤ |Real.log E| + 2 * B ^ (1 / 2 : ℝ) := by
      have := rpow_nonneg hB.le (1 / 2 : ℝ)
      have := le_abs_self (Real.log E)
      exact max_le (by linarith) (by positivity)
    have hU : f ≤ A * |Real.log E| + 2 * A * B ^ (1 / 2 : ℝ) + 1 := by
      have := mul_le_mul_of_nonneg_left hm hA
      linarith
    have hBp : B ^ (1 / 2 : ℝ) ≤ (2 * (K + 1)) ^ (1 / 2 : ℝ) + 2 ^ (1 / 2 : ℝ) * b ^ (1 / 2 : ℝ) := by
      rw [hBdef, show b + K + 1 = b + (K + 1) by ring]
      exact rpow_add_le' hb (by linarith) (by norm_num)
    have hbp : 0 ≤ b ^ (1 / 2 : ℝ) := rpow_nonneg hb _
    have h2p : (0:ℝ) ≤ 2 ^ (1 / 2 : ℝ) := by positivity
    have hk : (0:ℝ) ≤ (2 * (K + 1)) ^ (1 / 2 : ℝ) := rpow_nonneg (by linarith) _
    have hU0 : 0 ≤ A * |Real.log E| + 2 * A * B ^ (1 / 2 : ℝ) + 1 := by
      have := rpow_nonneg hB.le (1 / 2 : ℝ); positivity
    have hfin := habs f _ hLf hU hU0
    have : A * |Real.log E| + 2 * A * B ^ (1 / 2 : ℝ) + 1 ≤
        (1 + A * |Real.log E| + 2 * A * ((2 * (K + 1)) ^ (1 / 2 : ℝ) + 2 ^ (1 / 2 : ℝ))) *
          (1 + b ^ (1 / 2 : ℝ)) := by
      have h3 := mul_le_mul_of_nonneg_left hBp (show 0 ≤ 2 * A by linarith)
      have h4 : 0 ≤ A * (2 * (K + 1)) ^ (1 / 2 : ℝ) * b ^ (1 / 2 : ℝ) := by positivity
      have h5 : 0 ≤ A * 2 ^ (1 / 2 : ℝ) := by positivity
      have h6 : 0 ≤ A * |Real.log E| * b ^ (1 / 2 : ℝ) := by positivity
      have e : (1 + A * |Real.log E| + 2 * A * ((2 * (K + 1)) ^ (1 / 2 : ℝ) + 2 ^ (1 / 2 : ℝ))) *
            (1 + b ^ (1 / 2 : ℝ)) =
          1 + b ^ (1 / 2 : ℝ) + A * |Real.log E| + A * |Real.log E| * b ^ (1 / 2 : ℝ) +
            2 * (A * (2 * (K + 1)) ^ (1 / 2 : ℝ)) +
            2 * (A * (2 * (K + 1)) ^ (1 / 2 : ℝ) * b ^ (1 / 2 : ℝ)) + 2 * (A * 2 ^ (1 / 2 : ℝ)) +
            2 * (A * 2 ^ (1 / 2 : ℝ) * b ^ (1 / 2 : ℝ)) := by ring
      have e2 : 2 * A * ((2 * (K + 1)) ^ (1 / 2 : ℝ) + 2 ^ (1 / 2 : ℝ) * b ^ (1 / 2 : ℝ)) =
          2 * (A * (2 * (K + 1)) ^ (1 / 2 : ℝ)) + 2 * (A * 2 ^ (1 / 2 : ℝ) * b ^ (1 / 2 : ℝ)) := by
        ring
      linarith
    have hL : |L| ≤ |L| * (1 + b ^ (1 / 2 : ℝ)) :=
      le_mul_of_one_le_right (abs_nonneg L) (by linarith)
    nlinarith
  · -- `γ > 1`: the value is at most zero
    refine ⟨|L|, 1 / 2, abs_nonneg L, by norm_num, by norm_num, fun b f hb hLf hf => ?_⟩
    have hf0 : f ≤ 0 := by
      by_contra hpos
      push Not at hpos
      have hε : 0 < f / (2 * E * (b + K + 1)) := div_pos hpos (by positivity)
      have := hf _ hε
      rw [max_eq_right (hstar_nonpos h1 hε), mul_zero, zero_add] at this
      have e : E * (f / (2 * E * (b + K + 1))) * (b + K) ≤ f / 2 := by
        rw [show E * (f / (2 * E * (b + K + 1))) * (b + K) = f * (b + K) / (2 * (b + K + 1)) by
          field_simp]
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]
        nlinarith
      linarith
    rw [abs_of_nonpos hf0]
    have : 0 ≤ b ^ (1 / 2 : ℝ) := rpow_nonneg hb _
    have := neg_abs_le L
    nlinarith [abs_nonneg L]

end MFG.Household
