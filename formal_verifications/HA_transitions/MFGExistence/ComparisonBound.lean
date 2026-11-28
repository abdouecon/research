import MFGExistence.ComparisonDefs

/-!
# Step 1 of the proof of Theorem 23: the superlevel sets are bounded

Sublinear growth of `U` and `W` against the linear wealth penalty `β ψ(x)` and the quadratic
doubling penalty bounds wealth on the set where the auxiliary function is nonnegative, with
bounds that depend on `β` but not on `ε ≤ 1` or `δ`.
-/

namespace MFG.Comparison

open Real

theorem superlevel_bound {C1 C2 ϑ1 ϑ2 β : ℝ} (hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2)
    (hϑ10 : 0 ≤ ϑ1) (hϑ11 : ϑ1 < 1) (hϑ20 : 0 ≤ ϑ2) (hϑ21 : ϑ2 < 1) (hβ : 0 < β) :
    ∃ Yb Db : ℝ, ∀ y w ε : ℝ, 0 ≤ y → 0 ≤ w → 0 < ε → ε ≤ 1 →
      β * (1 + y) + ((w - y - ε) / ε) ^ 2 ≤ C1 * (1 + y ^ ϑ1) + C2 * (1 + w ^ ϑ2) →
      y ≤ Yb ∧ w ≤ y + 1 + Db := by
  set η := β / (4 * (C1 + C2 + 1)) with hη
  have hηpos : 0 < η := by positivity
  have hC1η : C1 * η ≤ β / 4 := by
    rw [hη, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hC2η : C2 * η ≤ β / 4 := by
    rw [hη, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  obtain ⟨K1, hK1⟩ := rpow_le_linear hϑ10 hϑ11 hηpos
  obtain ⟨K2, hK2⟩ := rpow_le_linear hϑ20 hϑ21 hηpos
  set a := C2 * η with ha
  have ha0 : 0 ≤ a := mul_nonneg hC2 hηpos.le
  set E0 := C1 + C1 * K1 + C2 + C2 * K2 + a with hE0
  refine ⟨2 * (|E0| + a ^ 2) / β, a + |E0| + 1, fun y w ε hy hw hε hε1 h => ?_⟩
  set D := w - y - ε with hD
  have hDsq : D ^ 2 ≤ ((w - y - ε) / ε) ^ 2 := by
    rw [div_pow, le_div_iff₀ (by positivity)]
    have : ε ^ 2 ≤ 1 := by nlinarith
    nlinarith [sq_nonneg D]
  have hw' : w ≤ y + 1 + |D| := by have := le_abs_self D; linarith
  have h1 := hK1 y hy
  have h2 := hK2 w hw
  have h1' : C1 * y ^ ϑ1 ≤ C1 * (η * y) + C1 * K1 := by nlinarith
  have h2' : C2 * w ^ ϑ2 ≤ C2 * (η * w) + C2 * K2 := by nlinarith
  have h3 : C2 * (η * w) ≤ a * (y + 1 + |D|) := by
    rw [ha, mul_assoc]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw' hηpos.le) hC2
  have h4 : C1 * (η * y) ≤ β / 4 * y := by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hC1η hy
  have h5 : a * y ≤ β / 4 * y := mul_le_mul_of_nonneg_right hC2η hy
  -- the key inequality: (β/2) y + D² - a|D| ≤ E0
  have key : β / 2 * y + D ^ 2 - a * |D| ≤ E0 := by nlinarith
  have hDabs : D ^ 2 = |D| ^ 2 := (sq_abs D).symm
  have hlow : -(a ^ 2) ≤ D ^ 2 - a * |D| := by nlinarith [sq_nonneg (|D| - a / 2)]
  constructor
  · rw [le_div_iff₀ hβ]
    nlinarith [le_abs_self E0]
  · have hDb : |D| ≤ a + |E0| + 1 := by
      by_contra hc
      push Not at hc
      have : |D| * (|D| - a) > |D| * (|E0| + 1) := by
        apply mul_lt_mul_of_pos_left _ (by linarith [abs_nonneg E0, ha0]); linarith
      have : |D| * (|E0| + 1) ≥ |E0| + 1 := by nlinarith [abs_nonneg E0, ha0]
      nlinarith [le_abs_self E0, mul_nonneg hβ.le hy]
    linarith

end MFG.Comparison
