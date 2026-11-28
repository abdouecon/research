import Mathlib

/-!
# Conditions on primitives (Theorems 5 and 8, Corollaries 6 and 9, Remark 10)

The paper's proofs of these results combine the household bounds of Lemmas 20 and 7
with inequalities between numbers. This file proves those inequalities in full.
The household bounds enter as hypotheses whose names start with `lemma20_` or
`lemma7_`; they are the conclusions of those lemmas at a given date.
-/

namespace MFG

open Real

/-- The function `θ(x) = (ρ - (1-γ) x)/γ` of equation (3), written with
`p = (1-γ)/γ` as `θ(x) = ρ - p (x - ρ)`. -/
noncomputable def theta (ρ p x : ℝ) : ℝ := ρ - p * (x - ρ)

lemma theta_eq_crra {ρ γ x : ℝ} (hγ : 0 < γ) :
    theta ρ ((1 - γ) / γ) x = (ρ - (1 - γ) * x) / γ := by
  unfold theta; field_simp; ring

/-- Present value of a unit income stream with the constant rate `ϱ` for a remaining
horizon `τ`, followed by `r∞` (the function `P` of Section 4, in closed form). -/
noncomputable def PV (ϱ rinf τ : ℝ) : ℝ := (1 - exp (-ϱ * τ)) / ϱ + exp (-ϱ * τ) / rinf

/-- The closed form of `P` agrees with its definition as an integral. -/
lemma PV_eq_integral {ϱ rinf τ : ℝ} (hϱ : ϱ ≠ 0) :
    PV ϱ rinf τ = (∫ s in (0:ℝ)..τ, exp (-ϱ * s)) + exp (-ϱ * τ) / rinf := by
  have h : ∫ s in (0:ℝ)..τ, exp (-ϱ * s) = (1 - exp (-ϱ * τ)) / ϱ := by
    have hd : ∀ x ∈ Set.uIcc (0:ℝ) τ,
        HasDerivAt (fun s => -exp (-ϱ * s) / ϱ) (exp (-ϱ * x)) x := by
      intro x _
      have h1 : HasDerivAt (fun s => -ϱ * s) (-ϱ) x := by
        simpa using (hasDerivAt_id x).const_mul (-ϱ)
      convert (h1.exp.neg).div_const ϱ using 1
      field_simp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)]
    simp; field_simp; ring
  unfold PV; rw [h]

/-- `P(ϱ;t) ≤ 1/ϱ` when `0 < ϱ ≤ r∞` (used in Corollaries 1 and 2). -/
lemma PV_le_inv {ϱ rinf τ : ℝ} (hϱ : 0 < ϱ) (hle : ϱ ≤ rinf) :
    PV ϱ rinf τ ≤ 1 / ϱ := by
  unfold PV
  have he : 0 < exp (-ϱ * τ) := exp_pos _
  have h1 : exp (-ϱ * τ) / rinf ≤ exp (-ϱ * τ) / ϱ :=
    div_le_div_of_nonneg_left he.le hϱ hle
  have : (1 - exp (-ϱ * τ)) / ϱ + exp (-ϱ * τ) / ϱ = 1 / ϱ := by ring
  linarith

/-- The propensity `m(ϱ;t)` for a constant rate followed by `r∞`, in closed form:
`1/m = (1-w)/θ(ϱ) + w/θ(r∞)` with `w = exp(-θ(ϱ)(T-t))`. -/
noncomputable def mConst (a b τ : ℝ) : ℝ := 1 / ((1 - exp (-a * τ)) / a + exp (-a * τ) / b)

/-- `m(ϱ;t)` lies above `θ(ϱ)` when `θ(ϱ) ≤ θ(r∞)`. -/
lemma mConst_ge {a b τ : ℝ} (ha : 0 < a) (hab : a ≤ b) (hτ : 0 ≤ τ) : a ≤ mConst a b τ := by
  unfold mConst
  have hw : 0 < exp (-a * τ) := exp_pos _
  have hw1 : exp (-a * τ) ≤ 1 := exp_le_one_iff.mpr (by nlinarith)
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hden_le : (1 - exp (-a * τ)) / a + exp (-a * τ) / b ≤ 1 / a := by
    have : exp (-a * τ) / b ≤ exp (-a * τ) / a := div_le_div_of_nonneg_left hw.le ha hab
    have : (1 - exp (-a * τ)) / a + exp (-a * τ) / a = 1 / a := by ring
    linarith
  have hden_pos : 0 < (1 - exp (-a * τ)) / a + exp (-a * τ) / b := by
    have : 0 ≤ (1 - exp (-a * τ)) / a := div_nonneg (by linarith) ha.le
    have : 0 < exp (-a * τ) / b := div_pos hw hb
    linarith
  rw [le_div_iff₀ hden_pos]
  calc a * ((1 - exp (-a * τ)) / a + exp (-a * τ) / b) ≤ a * (1 / a) :=
        mul_le_mul_of_nonneg_left hden_le ha.le
    _ = 1 := by field_simp

/-- `m(ϱ;t)` lies below `θ(ϱ)` when `θ(r∞) ≤ θ(ϱ)`. -/
lemma mConst_le {a b τ : ℝ} (hb : 0 < b) (hba : b ≤ a) (hτ : 0 ≤ τ) : mConst a b τ ≤ a := by
  unfold mConst
  have ha : 0 < a := lt_of_lt_of_le hb hba
  have hw : 0 < exp (-a * τ) := exp_pos _
  have hw1 : exp (-a * τ) ≤ 1 := exp_le_one_iff.mpr (by nlinarith)
  have hden_ge : 1 / a ≤ (1 - exp (-a * τ)) / a + exp (-a * τ) / b := by
    have : exp (-a * τ) / a ≤ exp (-a * τ) / b := div_le_div_of_nonneg_left hw.le hb hba
    have : (1 - exp (-a * τ)) / a + exp (-a * τ) / a = 1 / a := by ring
    linarith
  have hpos : 0 < 1 / a := by positivity
  rw [div_le_iff₀ (lt_of_lt_of_le hpos hden_ge)]
  calc (1:ℝ) = a * (1 / a) := by field_simp
    _ ≤ a * ((1 - exp (-a * τ)) / a + exp (-a * τ) / b) := mul_le_mul_of_nonneg_left hden_ge ha.le

/-- The market clearing map (4) at a date, as a number. -/
noncomputable def phiAt (B m M C Y : ℝ) : ℝ := (C - Y - m * (M - B)) / B

/-- **Theorem 5, pointwise core.** If the bounds of Lemma 20 hold at a date, the
propensity lies in `[m̲, m̄]`, human wealth is at most `H̄`, and conditions (5) and (6)
hold, then the map (4) at that date lies in the band. -/
theorem theorem5_pointwise
    {B absA m M C H Y mlo mhi Hbar Ymin Ymax lo hi : ℝ}
    (hB : 0 < B) (habsA : 0 ≤ absA) (hH : 0 ≤ H)
    (hm_lo : mlo ≤ m) (hm_hi : m ≤ mhi) (hmlo : 0 ≤ mlo)
    (hHbar : H ≤ Hbar) (hYmin : Ymin ≤ Y) (hYmax : Y ≤ Ymax)
    (lemma20_lower : m * (M + absA) ≤ C) (lemma20_upper : C ≤ m * (M + H))
    (condL : mlo * (B + absA) - Ymax ≥ lo * B)
    (condU : mhi * (B + Hbar) - Ymin ≤ hi * B) :
    lo ≤ phiAt B m M C Y ∧ phiAt B m M C Y ≤ hi := by
  unfold phiAt
  constructor
  · rw [le_div_iff₀ hB]
    have h1 : mlo * (B + absA) ≤ m * (B + absA) := mul_le_mul_of_nonneg_right hm_lo (by linarith)
    nlinarith
  · rw [div_le_iff₀ hB]
    have h1 : m * (B + H) ≤ mhi * (B + H) := mul_le_mul_of_nonneg_right hm_hi (by linarith)
    have h2 : mhi * (B + H) ≤ mhi * (B + Hbar) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    nlinarith

/-- **Theorem 8, pointwise core** (an elasticity of at least one, `p ≥ 0`). -/
theorem theorem8_pointwise
    {B absA p m M C H Y mlo' mU HU Hbar Ymax lo hi : ℝ}
    (hB : 0 < B) (hp : 0 ≤ p) (hH : 0 ≤ H) (hm0 : 0 ≤ m)
    (hm_lo : mlo' ≤ m) (hm_hi : m ≤ mU) (hmlo : 0 ≤ mlo')
    (hHbar : H ≤ Hbar) (hHU : H ≤ HU) (hYmax : Y ≤ Ymax)
    (lemma7_lower : m * (M + absA - p * (H - absA)) ≤ C) (lemma20_upper : C ≤ m * (M + H))
    (sign : B + (1 + p) * absA - p * Hbar ≥ 0)
    (condL : mlo' * (B + (1 + p) * absA - p * Hbar) - Ymax ≥ lo * B)
    (condU : mU * (B + HU) - Y ≤ hi * B) :
    lo ≤ phiAt B m M C Y ∧ phiAt B m M C Y ≤ hi := by
  unfold phiAt
  constructor
  · rw [le_div_iff₀ hB]
    have h1 : m * (B + (1 + p) * absA - p * Hbar) ≤ m * (B + (1 + p) * absA - p * H) :=
      mul_le_mul_of_nonneg_left (by nlinarith) hm0
    have h2 : mlo' * (B + (1 + p) * absA - p * Hbar) ≤ m * (B + (1 + p) * absA - p * Hbar) :=
      mul_le_mul_of_nonneg_right hm_lo sign
    nlinarith
  · rw [div_le_iff₀ hB]
    have h1 : m * (B + H) ≤ mU * (B + H) := mul_le_mul_of_nonneg_right hm_hi (by linarith)
    have h2 : mU * (B + H) ≤ mU * (B + HU) :=
      mul_le_mul_of_nonneg_left (by linarith) (le_trans hm0 hm_hi)
    nlinarith

/-- **Corollary 6, the band.** With logarithmic utility (`m = ρ`), ergodic income `Y`,
and a stationary equilibrium rate `r∞` (which, by the stationary Lemma 20, satisfies
`Y + r∞ B ≥ ρ (B + |a̲|)`), the band `[r̲_B, r̄_B]` satisfies every requirement of
Theorem 5: it contains `r∞`, conditions (5) and (6) hold with `m̲ = m̄ = ρ` and
`H̄ = y₂ max_t P(r̲_B;t)`, for every horizon. -/
theorem corollary6_band
    {ρ y2 Y B absA rinf : ℝ}
    (hρ : 0 < ρ) (hB : 0 < B) (hY0 : 0 < Y) (hY : Y ≤ y2) (hrinf : rinf < ρ)
    (stationary_lemma20 : Y + rinf * B ≥ ρ * (B + absA))
    (hlo : 0 < ρ - (Y - ρ * absA) / B) :
    let lo := ρ - (Y - ρ * absA) / B
    let hi := ρ + (ρ * y2 / lo - Y) / B
    lo ≤ rinf ∧ rinf ≤ hi ∧
    ρ * (B + absA) - Y ≥ lo * B ∧
    (∀ τ : ℝ, ρ * (B + y2 * PV lo rinf τ) - Y ≤ hi * B) := by
  intro lo hi
  have hlo_le : lo ≤ rinf := by
    change ρ - (Y - ρ * absA) / B ≤ rinf
    have : ρ - rinf ≤ (Y - ρ * absA) / B := by rw [le_div_iff₀ hB]; nlinarith
    linarith
  have hlo_lt : lo < ρ := lt_of_le_of_lt hlo_le hrinf
  have hy2 : 0 ≤ y2 := by linarith
  refine ⟨hlo_le, ?_, ?_, ?_⟩
  · -- hi ≥ ρ > r∞ because ρ y2 / lo ≥ y2 ≥ Y
    have : ρ * y2 / lo ≥ y2 := by
      rw [ge_iff_le, le_div_iff₀ hlo]; nlinarith
    have : (ρ * y2 / lo - Y) / B ≥ 0 := div_nonneg (by linarith) hB.le
    change rinf ≤ ρ + (ρ * y2 / lo - Y) / B
    linarith
  · change ρ * (B + absA) - Y ≥ (ρ - (Y - ρ * absA) / B) * B
    rw [sub_mul, div_mul_cancel₀ _ hB.ne']; nlinarith
  · intro τ
    have hP : PV lo rinf τ ≤ 1 / lo := PV_le_inv hlo hlo_le
    have h1 : ρ * (B + y2 * PV lo rinf τ) ≤ ρ * (B + y2 * (1 / lo)) := by
      have := mul_le_mul_of_nonneg_left hP hy2; nlinarith
    change ρ * (B + y2 * PV lo rinf τ) - Y ≤ (ρ + (ρ * y2 / lo - Y) / B) * B
    rw [add_mul, div_mul_cancel₀ _ hB.ne']
    have : ρ * (B + y2 * (1 / lo)) = ρ * B + ρ * y2 / lo := by field_simp
    linarith

/-- **Corollary 9, first part.** Conditions (10) and (11) imply conditions (8) and (9)
of Theorem 8 at every date, for every horizon. The inputs `hmhi`, `hmlo` and `hP` are the
facts `m(r̄;t) ≥ θ(r̄)`, `m(r̲;t) ≤ θ(r̲)` and `P(r̲;t) ≤ 1/r̲`, proved in
`mConst_ge`, `mConst_le` and `PV_le_inv`. -/
theorem corollary9_conditions
    {ρ p B absA y2 Y lo hi mhi mlo P Hbar : ℝ}
    (hB : 0 < B) (hp : 0 ≤ p) (hlo : 0 < lo) (hY : 0 ≤ Y) (hy2 : 0 ≤ y2)
    (hthhi : 0 < theta ρ p hi) (hthlo : 0 ≤ theta ρ p lo)
    (hmhi : theta ρ p hi ≤ mhi) (hmlo : mlo ≤ theta ρ p lo) (hmlo0 : 0 ≤ mlo)
    (hP : P ≤ 1 / lo) (hP0 : 0 ≤ P) (hHbar : Hbar ≤ y2 * (1 / lo))
    (condLstar : theta ρ p hi * (B + (1 + p) * absA - p * y2 / lo) - Y ≥ lo * B)
    (condUstar : theta ρ p lo * (B + y2 / lo) - Y ≤ hi * B) :
    (B + (1 + p) * absA - p * Hbar ≥ 0) ∧
    (mhi * (B + (1 + p) * absA - p * Hbar) - Y ≥ lo * B) ∧
    (mlo * (B + y2 * P) - Y ≤ hi * B) := by
  have hbr' : 0 < B + (1 + p) * absA - p * y2 / lo := by
    by_contra h; simp only [not_lt, not_le] at h
    have : theta ρ p hi * (B + (1 + p) * absA - p * y2 / lo) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hthhi.le h
    nlinarith [mul_pos hlo hB]
  have hcmp : B + (1 + p) * absA - p * y2 / lo ≤ B + (1 + p) * absA - p * Hbar := by
    have : p * Hbar ≤ p * (y2 * (1 / lo)) := mul_le_mul_of_nonneg_left hHbar hp
    have : p * (y2 * (1 / lo)) = p * y2 / lo := by ring
    linarith
  refine ⟨by linarith, ?_, ?_⟩
  · have h1 : theta ρ p hi * (B + (1 + p) * absA - p * y2 / lo)
        ≤ theta ρ p hi * (B + (1 + p) * absA - p * Hbar) :=
      mul_le_mul_of_nonneg_left hcmp hthhi.le
    have h2 : theta ρ p hi * (B + (1 + p) * absA - p * Hbar)
        ≤ mhi * (B + (1 + p) * absA - p * Hbar) :=
      mul_le_mul_of_nonneg_right hmhi (by linarith)
    linarith
  · have hBP : B + y2 * P ≤ B + y2 / lo := by
      have := mul_le_mul_of_nonneg_left hP hy2
      have e : y2 * (1 / lo) = y2 / lo := by ring
      linarith
    have h1 : mlo * (B + y2 * P) ≤ mlo * (B + y2 / lo) :=
      mul_le_mul_of_nonneg_left hBP hmlo0
    have h2 : mlo * (B + y2 / lo) ≤ theta ρ p lo * (B + y2 / lo) :=
      mul_le_mul_of_nonneg_right hmlo (by positivity)
    linarith

/-- **Corollary 9, second part.** For the symmetric band `[ρ-δ, ρ+δ]` with `p < 1`,
`B ≥ B̄(δ)` implies conditions (10) and (11). -/
theorem corollary9_symmetric
    {ρ p δ B absA y2 Y : ℝ}
    (hp1 : p < 1) (hδ : 0 < δ) (hδρ : δ < ρ)
    (hB : max (Y - (ρ - p * δ) * ((1 + p) * absA - p * y2 / (ρ - δ)))
              ((ρ + p * δ) * y2 / (ρ - δ) - Y) / ((1 - p) * δ) ≤ B) :
    theta ρ p (ρ + δ) * (B + (1 + p) * absA - p * y2 / (ρ - δ)) - Y ≥ (ρ - δ) * B ∧
    theta ρ p (ρ - δ) * (B + y2 / (ρ - δ)) - Y ≤ (ρ + δ) * B := by
  have hk : 0 < (1 - p) * δ := mul_pos (by linarith) hδ
  rw [div_le_iff₀ hk] at hB
  have hNL := le_trans (le_max_left _ _) hB
  have hNU := le_trans (le_max_right _ _) hB
  unfold theta
  constructor
  · have e : (ρ - p * (ρ + δ - ρ)) = ρ - p * δ := by ring
    rw [e]; nlinarith
  · have e : (ρ - p * (ρ - δ - ρ)) = ρ + p * δ := by ring
    rw [e]
    have : (ρ + p * δ) * (B + y2 / (ρ - δ)) = (ρ + p * δ) * B + (ρ + p * δ) * y2 / (ρ - δ) := by
      ring
    nlinarith

/-- **Remark 10.** With `p ≥ 1` (an elasticity of two or more), conditions (10) and (11)
for a band with `0 < r̲ ≤ r∞ ≤ r̄`, `r∞ < ρ`, `θ(r̄) > 0` and `r̄` below the debt service
ceiling `y₁/|a̲|` require borrowing, `|a̲| > 0`, and `y₁/y₂ > p/(1+p) = 1-γ`. -/
theorem remark10
    {ρ p B absA y1 y2 Y lo hi : ℝ}
    (hp : 1 ≤ p) (hB : 0 < B) (hlo : 0 < lo) (hloρ : lo < ρ) (hhi : lo ≤ hi)
    (hY : 0 < Y) (hYy2 : Y < y2) (hy1 : 0 < y1)
    (hthhi : 0 < theta ρ p hi)
    (ceiling : absA = 0 ∨ (0 < absA ∧ hi * absA < y1))
    (condLstar : theta ρ p hi * (B + (1 + p) * absA - p * y2 / lo) - Y ≥ lo * B)
    (condUstar : theta ρ p lo * (B + y2 / lo) - Y ≤ hi * B) :
    0 < absA ∧ p / (1 + p) < y1 / y2 := by
  have hy2 : 0 < y2 := by linarith
  unfold theta at *
  -- Step 1: (11) forces r̄ > θ(r̲)
  have hthlo_ge : ρ - p * (lo - ρ) ≥ ρ := by nlinarith
  have hfrac : (ρ - p * (lo - ρ)) * y2 / lo > y2 := by
    rw [gt_iff_lt, lt_div_iff₀ hlo]; nlinarith
  have hhi_gt : hi > ρ - p * (lo - ρ) := by
    have e : (ρ - p * (lo - ρ)) * (B + y2 / lo) = (ρ - p * (lo - ρ)) * B
        + (ρ - p * (lo - ρ)) * y2 / lo := by ring
    by_contra h; simp only [not_lt, not_le] at h
    have : hi * B ≤ (ρ - p * (lo - ρ)) * B := mul_le_mul_of_nonneg_right h hB.le
    linarith
  -- Step 2: θ(r̄) < r̲
  have hth_lt : ρ - p * (hi - ρ) < lo := by
    have : p * (hi - ρ) > p * (ρ - p * (lo - ρ) - ρ) := by
      apply mul_lt_mul_of_pos_left _ (by linarith); linarith
    nlinarith
  -- Step 3: (10) then forces (1+p)|a̲| > p y₂ / r̲
  have hkey : (1 + p) * absA > p * y2 / lo := by
    by_contra h; simp only [not_lt, not_le] at h
    have h1 : (ρ - p * (hi - ρ)) * ((1 + p) * absA - p * y2 / lo) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hthhi.le (by linarith)
    have h2 : (ρ - p * (hi - ρ)) * B < lo * B := mul_lt_mul_of_pos_right hth_lt hB
    nlinarith
  have hpy : 0 < p * y2 / lo := by positivity
  rcases ceiling with h0 | ⟨hpos, hceil⟩
  · rw [h0] at hkey; linarith
  · refine ⟨hpos, ?_⟩
    -- y1 > r̄ |a̲| > r̄ p y₂ / ((1+p) r̲) ≥ p y₂ / (1+p)
    have hA : absA > p * y2 / (lo * (1 + p)) := by
      rw [gt_iff_lt, div_lt_iff₀ (by positivity)]
      have := hkey; rw [gt_iff_lt, div_lt_iff₀ hlo] at this; nlinarith
    have h1 : hi * absA ≥ lo * absA := mul_le_mul_of_nonneg_right hhi hpos.le
    have h2 : lo * absA > p * y2 / (1 + p) := by
      have := mul_lt_mul_of_pos_left hA hlo
      have e : lo * (p * y2 / (lo * (1 + p))) = p * y2 / (1 + p) := by field_simp
      linarith
    rw [div_lt_div_iff₀ (by positivity) hy2]
    have : p * y2 / (1 + p) < y1 := by linarith
    rw [div_lt_iff₀ (by positivity)] at this
    linarith

end MFG
