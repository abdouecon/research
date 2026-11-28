import Mathlib

/-!
# Proposition 3 (debt overhang), aggregate step

With bonds in zero net supply, market clearing requires `∫₀ᵗ (Y - C) = 0` for every `t`.
The household layer (Lemma 2 and the repayment speed of debtors) gives a floor on
aggregate consumption near date zero. This file proves that such a floor above `Y(0)`
contradicts market clearing, and derives the floor in both cases of the proposition.
-/

namespace MFG

open Set intervalIntegral

/-- A floor on consumption near zero that exceeds income at zero rules out clearing. -/
theorem no_clearing_of_floor
    {Y C : ℝ → ℝ} {F0 t1 : ℝ} (ht1 : 0 < t1)
    (hY : ContinuousAt Y 0) (hF0 : Y 0 < F0)
    (hint : ∀ t ∈ Ioc 0 t1, IntervalIntegrable (fun s => Y s - C s) MeasureTheory.volume 0 t)
    (floor : ∀ ε > 0, ∃ δ > 0, ∀ s ∈ Icc 0 δ, F0 - ε ≤ C s)
    (clearing : ∀ t ∈ Ioc 0 t1, ∫ s in (0:ℝ)..t, (Y s - C s) = 0) : False := by
  set ε := (F0 - Y 0) / 3 with hε
  have hεpos : 0 < ε := by rw [hε]; linarith
  obtain ⟨δ1, hδ1, hfl⟩ := floor ε hεpos
  obtain ⟨δ2, hδ2, hYc⟩ := Metric.continuousAt_iff.mp hY ε hεpos
  set t := min t1 (min δ1 (δ2 / 2)) with ht
  have htpos : 0 < t := lt_min ht1 (lt_min hδ1 (by linarith))
  have htI : t ∈ Ioc 0 t1 := ⟨htpos, min_le_left _ _⟩
  have hbound : ∀ s ∈ Icc 0 t, Y s - C s ≤ -ε := by
    intro s hs
    have hsδ1 : s ≤ δ1 := le_trans hs.2 (le_trans (min_le_right _ _) (min_le_left _ _))
    have hsδ2 : s < δ2 := lt_of_le_of_lt (le_trans hs.2
      (le_trans (min_le_right _ _) (min_le_right _ _))) (by linarith)
    have h1 := hfl s ⟨hs.1, hsδ1⟩
    have h2 := hYc (show dist s 0 < δ2 by rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1]; exact hsδ2)
    rw [Real.dist_eq, abs_lt] at h2
    linarith
  have hle := integral_mono_on htpos.le (hint t htI) intervalIntegrable_const hbound
  rw [clearing t htI, intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hle
  nlinarith

/-- **Proposition 3, first claim.** With logarithmic utility and `B = 0`, if creditors hold
gross claims `W⁺(0)` with `ρ W⁺(0) > Y(0)`, no rate path clears the market. Inputs from the
household layer: aggregate consumption is at least `ρ W⁺` (Lemma 2), and gross claims fall
at most at the speed `K` at which debtors can repay (`K = y₂ + sup|r| |a̲|`). -/
theorem proposition3_creditors
    {Y C W : ℝ → ℝ} {ρ W0 K t1 : ℝ} (hρ : 0 < ρ) (ht1 : 0 < t1) (hK : 0 ≤ K)
    (hY : ContinuousAt Y 0) (hcond : ρ * W0 > Y 0)
    (hint : ∀ t ∈ Ioc 0 t1, IntervalIntegrable (fun s => Y s - C s) MeasureTheory.volume 0 t)
    (lemma2_aggregate : ∀ s ∈ Icc 0 t1, ρ * W s ≤ C s)
    (repayment : ∀ s ∈ Icc 0 t1, W0 - K * s ≤ W s)
    (clearing : ∀ t ∈ Ioc 0 t1, ∫ s in (0:ℝ)..t, (Y s - C s) = 0) : False := by
  refine no_clearing_of_floor ht1 hY hcond hint (fun ε hε => ?_) clearing
  refine ⟨min t1 (ε / (ρ * K + 1)), lt_min ht1 (by positivity), fun s hs => ?_⟩
  have hs1 : s ∈ Icc 0 t1 := ⟨hs.1, le_trans hs.2 (min_le_left _ _)⟩
  have hsε : s * (ρ * K + 1) ≤ ε := by
    have := le_trans hs.2 (min_le_right _ _)
    rwa [le_div_iff₀ (by positivity)] at this
  have h1 := lemma2_aggregate s hs1
  have h2 := repayment s hs1
  have : ρ * (W0 - K * s) ≤ ρ * W s := mul_le_mul_of_nonneg_left h2 hρ.le
  have hk : ρ * K * s ≤ ε := by nlinarith [hs.1]
  nlinarith

/-- **Proposition 3, second claim.** If a positive mass of low income households starts at
`a̲ < 0` and `ρ |a̲| > Y(0)`, no rate path clears the market. Input from the household layer:
aggregate consumption is at least `-ρ ℓ(s)`, where `ℓ` is the solvency path of households at
the limit, continuous with `ℓ(0) = a̲`. -/
theorem proposition3_limit
    {Y C ℓ : ℝ → ℝ} {ρ absA t1 : ℝ} (ht1 : 0 < t1)
    (hY : ContinuousAt Y 0) (hcond : ρ * absA > Y 0)
    (hℓ : ContinuousAt ℓ 0) (hℓ0 : ℓ 0 = -absA) (hρ : 0 < ρ)
    (hint : ∀ t ∈ Ioc 0 t1, IntervalIntegrable (fun s => Y s - C s) MeasureTheory.volume 0 t)
    (scaling_floor : ∀ s ∈ Icc 0 t1, -ρ * ℓ s ≤ C s)
    (clearing : ∀ t ∈ Ioc 0 t1, ∫ s in (0:ℝ)..t, (Y s - C s) = 0) : False := by
  refine no_clearing_of_floor ht1 hY hcond hint (fun ε hε => ?_) clearing
  obtain ⟨δ, hδ, hc⟩ := Metric.continuousAt_iff.mp hℓ (ε / ρ) (by positivity)
  refine ⟨min t1 (δ / 2), lt_min ht1 (by linarith), fun s hs => ?_⟩
  have hs1 : s ∈ Icc 0 t1 := ⟨hs.1, le_trans hs.2 (min_le_left _ _)⟩
  have hsδ : dist s 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
    linarith [le_trans hs.2 (min_le_right _ _)]
  have h := hc hsδ
  rw [Real.dist_eq, hℓ0, abs_lt, sub_neg_eq_add] at h
  have h1 := scaling_floor s hs1
  have : ρ * (ℓ s + absA) < ρ * (ε / ρ) := mul_lt_mul_of_pos_left h.2 hρ
  rw [mul_div_cancel₀ _ hρ.ne'] at this
  nlinarith

end MFG
