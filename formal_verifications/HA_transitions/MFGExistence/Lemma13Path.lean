import MFGExistence.Lemma13Real

/-!
# Lemma 13, Steps 2 and 3 along one path

Fix the clamped optimal plan `c` and a household `p`. Along an interval `V` of dates without an
income switch, in state `j`, write `Λ(s) = e^{-(ρ + λ_j) s + R(s)} c(s)^{-γ}` (`l13_lamC`). The Euler
inequalities of Steps 2 and 3 hold, for almost every household, at almost every pair of dates
(`L13GoodPath`, `l13_ae_goodPath`), and become, for dates `t < u` in `V`:

* `Λ(u) ≤ Λ(t)` (`l13_pair_ge`), so `Λ` is antitone on a set of full measure in `V`;
* `Λ(t) ≤ Λ(u) + L (u - t)` where wealth exceeds `2η` and `u - t` is small (`l13_pair_le`).

This file proves these pairwise statements, the bounds on `Λ`, and the continuity of wealth.
-/

namespace MFG.Household

open MeasureTheory ProbabilityTheory Set Real Filter Topology
open scoped ENNReal

namespace Model

variable {M : Model} {ν : Measure IState} {c : ℝ → IState × Path → ℝ} {K : ℝ}

variable (M) in
/-- `Λ_j(s) = e^{-(ρ + λ_j) s + R(s)} c(s)^{-γ}` along the path of `p`. -/
noncomputable def l13_lamC (c : ℝ → IState × Path → ℝ) (j : Bool) (p : IState × Path) (s : ℝ) : ℝ :=
  exp (-((M.ρ + M.lam j) * s) + M.R s) * c s p ^ (-M.γ)

variable (M) in
/-- The Euler inequality of Step 2 at the lag `d` and the date and household `q`. -/
def l13_E2 (c : ℝ → IState × Path → ℝ) (d : ℝ) (q : ℝ × (IState × Path)) : Prop :=
  d ∈ Ioc 0 M.T → q.1 ∈ Ioc 0 (M.T - d) →
    exp (-(M.ρ * (q.1 + d)) + (M.R (q.1 + d) - M.R q.1) -
        M.lam (state q.2.1.2 q.1 q.2.2) * d) * M.l13_calmC c d q ^ (-M.γ) ≤
      exp (-(M.ρ * q.1)) * c q.1 q.2 ^ (-M.γ)

/-- The levels of wealth of Step 3, `η_m = 1/(m+1)`. -/
noncomputable def l13_etaM (m : ℕ) : ℝ := 1 / ((m:ℝ) + 1)

variable (M) in
/-- The lags of Step 3 for the level `η_m`. -/
noncomputable def l13_dM (K : ℝ) (m : ℕ) : ℝ := min M.T (l13_etaM m / (K * exp (M.rhat * M.T) + 1))

variable (M) in
/-- The reverse Euler inequality of Step 3 at the level `η_m`, the lag `d` and `q`. -/
def l13_E3 (c : ℝ → IState × Path → ℝ) (K : ℝ) (m : ℕ) (d : ℝ) (q : ℝ × (IState × Path)) : Prop :=
  d ∈ Ioc 0 (M.l13_dM K m) → q.1 ∈ Ioc 0 (M.T - d) → 2 * l13_etaM m ≤ M.pw c q.1 q.2 →
    exp (-(M.ρ * q.1)) * c q.1 q.2 ^ (-M.γ) ≤
      exp (-(M.ρ * (q.1 + d)) + (M.R (q.1 + d) - M.R q.1)) *
        (exp (-(M.lam (state q.2.1.2 q.1 q.2.2) * d)) * M.l13_calmC c d q ^ (-M.γ) +
          (1 - exp (-(M.lam (state q.2.1.2 q.1 q.2.2) * d))) * M.l13_clow ^ (-M.γ))

lemma l13_etaM_pos (m : ℕ) : 0 < l13_etaM m := by unfold l13_etaM; positivity

lemma l13_setOf_imp3 {α : Type*} {A B C : α → Prop} :
    {z | A z → B z → C z} = {z | A z}ᶜ ∪ ({z | B z}ᶜ ∪ {z | C z}) := by
  ext z
  constructor
  · intro h
    by_cases h1 : A z
    · by_cases h2 : B z
      · exact Or.inr (Or.inr (h h1 h2))
      · exact Or.inr (Or.inl h2)
    · exact Or.inl h1
  · rintro (h | h | h) h1 h2
    · exact absurd h1 h
    · exact absurd h2 h
    · exact h

lemma l13_setOf_imp4 {α : Type*} {A B C D : α → Prop} :
    {z | A z → B z → C z → D z} = {z | A z}ᶜ ∪ ({z | B z}ᶜ ∪ ({z | C z}ᶜ ∪ {z | D z})) := by
  ext z
  constructor
  · intro h
    by_cases h1 : A z
    · by_cases h2 : B z
      · by_cases h3 : C z
        · exact Or.inr (Or.inr (Or.inr (h h1 h2 h3)))
        · exact Or.inr (Or.inr (Or.inl h3))
      · exact Or.inr (Or.inl h2)
    · exact Or.inl h1
  · rintro (h | h | h | h) h1 h2 h3
    · exact absurd h1 h
    · exact absurd h2 h
    · exact absurd h3 h
    · exact h

lemma l13_dM_pos (hK : 0 ≤ K) (m : ℕ) : 0 < M.l13_dM K m :=
  lt_min M.hT (div_pos (l13_etaM_pos m) (by positivity))

lemma l13_dM_bound (hK : 0 ≤ K) {m : ℕ} {d : ℝ} (hd0 : 0 ≤ d) (hd : d ≤ M.l13_dM K m) :
    d * exp (M.rhat * d) * K ≤ l13_etaM m := by
  have h1 : d ≤ M.T := le_trans hd (min_le_left _ _)
  have h2 : d ≤ l13_etaM m / (K * exp (M.rhat * M.T) + 1) := le_trans hd (min_le_right _ _)
  have h3 : exp (M.rhat * d) ≤ exp (M.rhat * M.T) :=
    exp_le_exp.mpr (mul_le_mul_of_nonneg_left h1 M.rhat_nonneg)
  have hE := exp_pos (M.rhat * M.T)
  have h4 : d * exp (M.rhat * d) * K ≤ d * (K * exp (M.rhat * M.T)) := by
    rw [mul_comm K]
    nlinarith [mul_le_mul_of_nonneg_left h3 (mul_nonneg hd0 hK)]
  have h5 : d * (K * exp (M.rhat * M.T)) ≤ l13_etaM m := by
    rw [le_div_iff₀ (by positivity)] at h2
    have := l13_etaM_pos m
    nlinarith [mul_nonneg hd0 (mul_nonneg hK hE.le)]
  linarith

lemma l13_measurable_E2 (hc : IsPPlan c) :
    MeasurableSet {z : ℝ × (ℝ × (IState × Path)) | M.l13_E2 c z.1 z.2} := by
  have hstm : Measurable fun z : ℝ × (ℝ × (IState × Path)) => state z.2.2.1.2 z.2.1 z.2.2.2 :=
    l13_measurable_state_dates.comp measurable_snd
  have hL : Measurable fun z : ℝ × (ℝ × (IState × Path)) =>
      exp (-(M.ρ * (z.2.1 + z.1)) + (M.R (z.2.1 + z.1) - M.R z.2.1) -
        M.lam (state z.2.2.1.2 z.2.1 z.2.2.2) * z.1) * M.l13_calmC c z.1 z.2 ^ (-M.γ) := by
    have h1 : Measurable fun z : ℝ × (ℝ × (IState × Path)) => z.2.1 + z.1 :=
      measurable_snd.fst.add measurable_fst
    have hA : Measurable fun z : ℝ × (ℝ × (IState × Path)) =>
        exp (-(M.ρ * (z.2.1 + z.1)) + (M.R (z.2.1 + z.1) - M.R z.2.1) -
          M.lam (state z.2.2.1.2 z.2.1 z.2.2.2) * z.1) :=
      (((h1.const_mul M.ρ).neg.add ((M.continuous_R.measurable.comp h1).sub
        (M.continuous_R.measurable.comp measurable_snd.fst))).sub
        (((measurable_from_top (f := M.lam)).comp hstm).mul measurable_fst)).exp
    have hB : Measurable fun z : ℝ × (ℝ × (IState × Path)) => M.l13_calmC c z.1 z.2 ^ (-M.γ) :=
      (l13_measurable_calmC_joint (M := M) hc.meas).pow_const _
    exact hA.mul hB
  have hR : Measurable fun z : ℝ × (ℝ × (IState × Path)) =>
      exp (-(M.ρ * z.2.1)) * c z.2.1 z.2.2 ^ (-M.γ) :=
    (measurable_snd.fst.const_mul M.ρ).neg.exp.mul ((hc.meas.comp measurable_snd).pow_const _)
  have e : {z : ℝ × (ℝ × (IState × Path)) | M.l13_E2 c z.1 z.2} =
      {z | z.1 ∈ Ioc 0 M.T}ᶜ ∪ ({z | z.2.1 ∈ Ioc 0 (M.T - z.1)}ᶜ ∪
        {z | exp (-(M.ρ * (z.2.1 + z.1)) + (M.R (z.2.1 + z.1) - M.R z.2.1) -
          M.lam (state z.2.2.1.2 z.2.1 z.2.2.2) * z.1) * M.l13_calmC c z.1 z.2 ^ (-M.γ) ≤
          exp (-(M.ρ * z.2.1)) * c z.2.1 z.2.2 ^ (-M.γ)}) := l13_setOf_imp3
  rw [e]
  refine (measurableSet_Ioc.preimage measurable_fst).compl.union
    (MeasurableSet.union ?_ (measurableSet_le hL hR))
  have h0 : MeasurableSet {z : ℝ × (ℝ × (IState × Path)) | 0 < z.2.1} :=
    measurableSet_lt measurable_const measurable_snd.fst
  have h1 : MeasurableSet {z : ℝ × (ℝ × (IState × Path)) | z.2.1 ≤ M.T - z.1} :=
    measurableSet_le measurable_snd.fst (measurable_const.sub measurable_fst)
  exact (h0.inter h1).compl

lemma l13_measurable_E3 (hc : IsPPlan c) (m : ℕ) :
    MeasurableSet {z : ℝ × (ℝ × (IState × Path)) | M.l13_E3 c K m z.1 z.2} := by
  have hstm : Measurable fun z : ℝ × (ℝ × (IState × Path)) => state z.2.2.1.2 z.2.1 z.2.2.2 :=
    l13_measurable_state_dates.comp measurable_snd
  have h1 : Measurable fun z : ℝ × (ℝ × (IState × Path)) => z.2.1 + z.1 :=
    measurable_snd.fst.add measurable_fst
  have hlam : Measurable fun z : ℝ × (ℝ × (IState × Path)) =>
      exp (-(M.lam (state z.2.2.1.2 z.2.1 z.2.2.2) * z.1)) :=
    (((measurable_from_top (f := M.lam)).comp hstm).mul measurable_fst).neg.exp
  have hR : Measurable fun z : ℝ × (ℝ × (IState × Path)) =>
      exp (-(M.ρ * (z.2.1 + z.1)) + (M.R (z.2.1 + z.1) - M.R z.2.1)) *
        (exp (-(M.lam (state z.2.2.1.2 z.2.1 z.2.2.2) * z.1)) * M.l13_calmC c z.1 z.2 ^ (-M.γ) +
          (1 - exp (-(M.lam (state z.2.2.1.2 z.2.1 z.2.2.2) * z.1))) * M.l13_clow ^ (-M.γ)) := by
    have hB : Measurable fun z : ℝ × (ℝ × (IState × Path)) => M.l13_calmC c z.1 z.2 ^ (-M.γ) :=
      (l13_measurable_calmC_joint (M := M) hc.meas).pow_const _
    have hC : Measurable fun z : ℝ × (ℝ × (IState × Path)) =>
        exp (-(M.lam (state z.2.2.1.2 z.2.1 z.2.2.2) * z.1)) * M.l13_calmC c z.1 z.2 ^ (-M.γ) +
          (1 - exp (-(M.lam (state z.2.2.1.2 z.2.1 z.2.2.2) * z.1))) * M.l13_clow ^ (-M.γ) :=
      (hlam.mul hB).add ((measurable_const.sub hlam).mul measurable_const)
    have hA : Measurable fun z : ℝ × (ℝ × (IState × Path)) =>
        exp (-(M.ρ * (z.2.1 + z.1)) + (M.R (z.2.1 + z.1) - M.R z.2.1)) :=
      ((h1.const_mul M.ρ).neg.add ((M.continuous_R.measurable.comp h1).sub
        (M.continuous_R.measurable.comp measurable_snd.fst))).exp
    exact hA.mul hC
  have hL : Measurable fun z : ℝ × (ℝ × (IState × Path)) =>
      exp (-(M.ρ * z.2.1)) * c z.2.1 z.2.2 ^ (-M.γ) :=
    (measurable_snd.fst.const_mul M.ρ).neg.exp.mul ((hc.meas.comp measurable_snd).pow_const _)
  have hpw : Measurable fun z : ℝ × (ℝ × (IState × Path)) => M.pw c z.2.1 z.2.2 :=
    (M.measurable_pw_joint hc.meas).comp measurable_snd
  have e : {z : ℝ × (ℝ × (IState × Path)) | M.l13_E3 c K m z.1 z.2} =
      {z | z.1 ∈ Ioc 0 (M.l13_dM K m)}ᶜ ∪ ({z | z.2.1 ∈ Ioc 0 (M.T - z.1)}ᶜ ∪
        ({z | 2 * l13_etaM m ≤ M.pw c z.2.1 z.2.2}ᶜ ∪
        {z | exp (-(M.ρ * z.2.1)) * c z.2.1 z.2.2 ^ (-M.γ) ≤
          exp (-(M.ρ * (z.2.1 + z.1)) + (M.R (z.2.1 + z.1) - M.R z.2.1)) *
            (exp (-(M.lam (state z.2.2.1.2 z.2.1 z.2.2.2) * z.1)) * M.l13_calmC c z.1 z.2 ^ (-M.γ) +
              (1 - exp (-(M.lam (state z.2.2.1.2 z.2.1 z.2.2.2) * z.1))) *
                M.l13_clow ^ (-M.γ))})) := l13_setOf_imp4
  rw [e]
  have h0 : MeasurableSet {z : ℝ × (ℝ × (IState × Path)) | 0 < z.2.1} :=
    measurableSet_lt measurable_const measurable_snd.fst
  have h2 : MeasurableSet {z : ℝ × (ℝ × (IState × Path)) | z.2.1 ≤ M.T - z.1} :=
    measurableSet_le measurable_snd.fst (measurable_const.sub measurable_fst)
  exact (measurableSet_Ioc.preimage measurable_fst).compl.union ((h0.inter h2).compl.union
    ((measurableSet_le measurable_const hpw).compl.union (measurableSet_le hL hR)))

lemma l13_ae_E2 (htail : M.Tail) [IsProbabilityMeasure ν] (hO : M.L13OptB ν c K) (d : ℝ) :
    ∀ᵐ q ∂(M.pmeasI ν), M.l13_E2 c d q := by
  by_cases hd : d ∈ Ioc 0 M.T
  · filter_upwards [l13_euler_ge htail hO hd.1 hd.2] with q hq _ hq1 using hq hq1
  · exact ae_of_all _ fun q h => absurd h hd

lemma l13_ae_E3 (htail : M.Tail) [IsProbabilityMeasure ν] (hO : M.L13OptB ν c K) (m : ℕ) (d : ℝ) :
    ∀ᵐ q ∂(M.pmeasI ν), M.l13_E3 c K m d q := by
  by_cases hd : d ∈ Ioc 0 (M.l13_dM K m)
  · have hdT : d ≤ M.T := le_trans hd.2 (min_le_left _ _)
    filter_upwards [l13_euler_le htail hO hd.1 hdT (l13_etaM_pos m)
      (l13_dM_bound hO.K_pos.le hd.1.le hd.2)] with q hq _ hq1 hq2 using hq hq1 hq2
  · exact ae_of_all _ fun q h => absurd h hd

variable (M) (ν) (c) (K) in
/-- A household along whose path the conclusions of Steps 2 and 3 hold at almost every pair of
dates. -/
structure L13GoodPath (p : IState × Path) : Prop where
  nice : Nice p.2
  feas : ∀ σ, 0 ≤ σ → IntervalIntegrable (fun s => c s p) volume 0 σ ∧ M.abar ≤ M.pw c σ p
  e2 : ∀ᵐ w ∂((volume : Measure ℝ).prod volume), 0 ≤ w.1 → M.l13_E2 c (w.2 - w.1) (w.1, p)
  e3 : ∀ m : ℕ, ∀ᵐ w ∂((volume : Measure ℝ).prod volume), 0 ≤ w.1 →
    M.l13_E3 c K m (w.2 - w.1) (w.1, p)

/-- Almost every household is good. -/
theorem l13_ae_goodPath (htail : M.Tail) [IsProbabilityMeasure ν] (hO : M.L13OptB ν c K) :
    ∀ᵐ p ∂(M.popP ν), M.L13GoodPath c K p := by
  have h2 := l13_ae_pairs (l13_measurable_E2 (M := M) hO.plan) (l13_ae_E2 htail hO)
  have h3 : ∀ᵐ p ∂(M.popP ν), ∀ m : ℕ, ∀ᵐ w ∂((volume : Measure ℝ).prod volume),
      0 ≤ w.1 → M.l13_E3 c K m (w.2 - w.1) (w.1, p) := by
    rw [ae_all_iff]
    exact fun m => l13_ae_pairs (l13_measurable_E3 (M := M) hO.plan m) (l13_ae_E3 htail hO m)
  filter_upwards [M.lk_ae_nice ν, hO.feas, h2, h3] with p hn hf he2 he3
  exact ⟨hn, hf, he2, he3⟩

/-! ## The pairwise inequalities along an interval without a switch -/

/-- `e^{-ρ u + R(u) - R(t) - λ (u - t)} c(u)^{-γ} ≤ e^{-ρ t} c(t)^{-γ}` is `Λ(u) ≤ Λ(t)`. -/
lemma l13_lamC_le_of {j : Bool} {p : IState × Path} {t u : ℝ}
    (h : exp (-(M.ρ * u) + (M.R u - M.R t) - M.lam j * (u - t)) * c u p ^ (-M.γ) ≤
      exp (-(M.ρ * t)) * c t p ^ (-M.γ)) : M.l13_lamC c j p u ≤ M.l13_lamC c j p t := by
  unfold l13_lamC
  have he := exp_pos (M.R t - M.lam j * t)
  have := mul_le_mul_of_nonneg_left h he.le
  have e1 : exp (M.R t - M.lam j * t) * (exp (-(M.ρ * u) + (M.R u - M.R t) - M.lam j * (u - t)) *
      c u p ^ (-M.γ)) = exp (-((M.ρ + M.lam j) * u) + M.R u) * c u p ^ (-M.γ) := by
    rw [← mul_assoc, ← exp_add]; congr 2; ring
  have e2 : exp (M.R t - M.lam j * t) * (exp (-(M.ρ * t)) * c t p ^ (-M.γ)) =
      exp (-((M.ρ + M.lam j) * t) + M.R t) * c t p ^ (-M.γ) := by
    rw [← mul_assoc, ← exp_add]; congr 2; ring
  rw [e1, e2] at this; exact this

/-- On an interval `(a, b) ⊆ (0, T)` without a switch, `Λ(u) ≤ Λ(t)` for almost every pair
`t < u`. -/
lemma l13_pair_ge (hO : M.L13OptB ν c K) {p : IState × Path} (hp : M.L13GoodPath c K p) {a b : ℝ}
    (ha : 0 ≤ a) (hb : b ≤ M.T) {n0 : ℕ} (hV : ∀ s ∈ Ioo a b, njumps s p.2 = n0) :
    ∀ᵐ w ∂((volume : Measure ℝ).prod volume), w.1 < w.2 → w.1 ∈ Ioo a b → w.2 ∈ Ioo a b →
      M.l13_lamC c (xor p.1.2 n0.bodd) p w.2 ≤ M.l13_lamC c (xor p.1.2 n0.bodd) p w.1 := by
  filter_upwards [hp.e2] with w hw h12 h1 h2
  have hw1 : 0 < w.1 := lt_of_le_of_lt ha h1.1
  have hE := hw hw1.le ⟨by linarith, by linarith [h2.2]⟩ ⟨hw1, by linarith [h2.2]⟩
  simp only at hE
  have he : w.1 + (w.2 - w.1) = w.2 := by ring
  have hst : state p.1.2 w.1 p.2 = xor p.1.2 n0.bodd := by unfold state; rw [hV _ h1]
  have hns : l13_nsw w.1 (w.1 + (w.2 - w.1)) p.2 = 1 := by
    unfold l13_nsw; rw [he, hV _ h1, hV _ h2]; simp
  have hcalm := l13_calmC_eq hO.plan (by linarith) (by linarith [h2.2]) hw1.le hp.nice hns
  rw [he] at hcalm
  rw [← hcalm, he, hst] at hE
  exact l13_lamC_le_of hE

/-- The constant of Step 3 along a path in state `j`. -/
noncomputable def l13_L3 (M : Model) (j : Bool) : ℝ := exp (M.rhat * M.T) * M.lam j * M.l13_clow ^ (-M.γ)

lemma l13_L3_nonneg (j : Bool) : 0 ≤ M.l13_L3 j := by
  unfold l13_L3
  exact mul_nonneg (mul_nonneg (exp_pos _).le (M.hlam j).le) (rpow_nonneg l13_clow_pos.le _)

/-- On an interval `(a, b) ⊆ (0, T)` without a switch on which wealth is at least `2 η_m`,
`Λ(t) ≤ Λ(u) + L (u - t)` for almost every pair `t < u` with `u - t ≤ d_m`. -/
lemma l13_pair_le (hO : M.L13OptB ν c K) {p : IState × Path} (hp : M.L13GoodPath c K p) {a b : ℝ}
    (ha : 0 ≤ a) (hb : b ≤ M.T) {n0 : ℕ} (hV : ∀ s ∈ Ioo a b, njumps s p.2 = n0) (m : ℕ)
    (hw : ∀ s ∈ Ioo a b, 2 * l13_etaM m ≤ M.pw c s p) :
    ∀ᵐ w ∂((volume : Measure ℝ).prod volume), w.1 < w.2 → w.2 - w.1 ≤ M.l13_dM K m →
      w.1 ∈ Ioo a b → w.2 ∈ Ioo a b →
      M.l13_lamC c (xor p.1.2 n0.bodd) p w.1 ≤
        M.l13_lamC c (xor p.1.2 n0.bodd) p w.2 + M.l13_L3 (xor p.1.2 n0.bodd) * (w.2 - w.1) := by
  filter_upwards [hp.e3 m] with w hw' h12 hd h1 h2
  have hw1 : 0 < w.1 := lt_of_le_of_lt ha h1.1
  have hE := hw' hw1.le ⟨by linarith, hd⟩ ⟨hw1, by linarith [h2.2]⟩ (hw _ h1)
  simp only at hE
  have he : w.1 + (w.2 - w.1) = w.2 := by ring
  have hst : state p.1.2 w.1 p.2 = xor p.1.2 n0.bodd := by unfold state; rw [hV _ h1]
  have hns : l13_nsw w.1 (w.1 + (w.2 - w.1)) p.2 = 1 := by
    unfold l13_nsw; rw [he, hV _ h1, hV _ h2]; simp
  have hdT : w.2 - w.1 ≤ M.T := le_trans hd (min_le_left _ _)
  have hcalm := l13_calmC_eq hO.plan (by linarith) hdT hw1.le hp.nice hns
  rw [he] at hcalm
  rw [← hcalm, he, hst] at hE
  -- multiply by `e^{R(t) - λ t}`
  obtain ⟨j, hj⟩ : ∃ j, j = xor p.1.2 n0.bodd := ⟨_, rfl⟩
  rw [← hj] at hE ⊢
  obtain ⟨t, ht⟩ : ∃ t, t = w.1 := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u, u = w.2 := ⟨_, rfl⟩
  rw [← ht, ← hu] at hE ⊢
  have hT1 : t ∈ Icc 0 M.T := ⟨by rw [ht]; exact hw1.le, by rw [ht]; linarith [h1.2]⟩
  have hT2 : u ∈ Icc 0 M.T := ⟨by rw [hu]; linarith [h2.1], by rw [hu]; linarith [h2.2]⟩
  have htu : t < u := by rw [ht, hu]; exact h12
  have hex := exp_pos (M.R t - M.lam j * t)
  have h3 := mul_le_mul_of_nonneg_left hE hex.le
  have e1 : exp (M.R t - M.lam j * t) * (exp (-(M.ρ * t)) * c t p ^ (-M.γ)) =
      M.l13_lamC c j p t := by
    unfold l13_lamC; rw [← mul_assoc, ← exp_add]; congr 2; ring
  have e2 : exp (M.R t - M.lam j * t) * (exp (-(M.ρ * u) + (M.R u - M.R t)) *
      (exp (-(M.lam j * (u - t))) * c u p ^ (-M.γ) +
        (1 - exp (-(M.lam j * (u - t)))) * M.l13_clow ^ (-M.γ))) =
      M.l13_lamC c j p u + exp (-(M.ρ * u) + M.R u - M.lam j * t) *
        ((1 - exp (-(M.lam j * (u - t)))) * M.l13_clow ^ (-M.γ)) := by
    unfold l13_lamC
    have e3 : exp (M.R t - M.lam j * t) * exp (-(M.ρ * u) + (M.R u - M.R t)) =
        exp (-(M.ρ * u) + M.R u - M.lam j * t) := by rw [← exp_add]; congr 1; ring
    have e4 : exp (-(M.ρ * u) + M.R u - M.lam j * t) * exp (-(M.lam j * (u - t))) =
        exp (-((M.ρ + M.lam j) * u) + M.R u) := by rw [← exp_add]; congr 1; ring
    rw [← mul_assoc, e3, mul_add, ← mul_assoc, e4]
  rw [e1, e2] at h3
  -- the bound on the extra term
  have hb1 : exp (-(M.ρ * u) + M.R u - M.lam j * t) ≤ exp (M.rhat * M.T) := by
    refine exp_le_exp.mpr ?_
    have := M.R_le u hT2.1
    have := mul_le_mul_of_nonneg_left hT2.2 M.rhat_nonneg
    have := M.hlam j
    nlinarith [M.hρ, hT1.1, hT2.1]
  have hb2 : 1 - exp (-(M.lam j * (u - t))) ≤ M.lam j * (u - t) := by
    linarith [add_one_le_exp (-(M.lam j * (u - t)))]
  have hb3 : 0 ≤ 1 - exp (-(M.lam j * (u - t))) := by
    have := exp_le_one_iff.mpr (show -(M.lam j * (u - t)) ≤ 0 by
      nlinarith [M.hlam j])
    linarith
  have hc0 : 0 ≤ M.l13_clow ^ (-M.γ) := rpow_nonneg l13_clow_pos.le _
  have h4 : exp (-(M.ρ * u) + M.R u - M.lam j * t) *
      ((1 - exp (-(M.lam j * (u - t)))) * M.l13_clow ^ (-M.γ)) ≤ M.l13_L3 j * (u - t) := by
    unfold l13_L3
    calc exp (-(M.ρ * u) + M.R u - M.lam j * t) * ((1 - exp (-(M.lam j * (u - t)))) *
          M.l13_clow ^ (-M.γ))
        ≤ exp (M.rhat * M.T) * ((M.lam j * (u - t)) * M.l13_clow ^ (-M.γ)) :=
          mul_le_mul hb1 (mul_le_mul_of_nonneg_right hb2 hc0) (mul_nonneg hb3 hc0)
            (exp_pos _).le
      _ = exp (M.rhat * M.T) * M.lam j * M.l13_clow ^ (-M.γ) * (u - t) := by ring
  linarith

/-! ## Bounds and continuity -/

/-- The weight `φ(s) = e^{-(ρ + λ_j) s + R(s)}` of `Λ`. -/
lemma l13_continuous_phiJ (j : Bool) : Continuous fun s => exp (-((M.ρ + M.lam j) * s) + M.R s) :=
  ((continuous_const.mul continuous_id).neg.add M.continuous_R).rexp

/-- `Λ` is bounded on `[0, T]`. -/
lemma l13_lamC_bounds (hO : M.L13OptB ν c K) (j : Bool) (p : IState × Path) {s : ℝ}
    (hs : s ∈ Icc 0 M.T) :
    exp (-((M.ρ + M.lam j + M.rhat) * M.T)) * K ^ (-M.γ) ≤ M.l13_lamC c j p s ∧
      M.l13_lamC c j p s ≤ exp (M.rhat * M.T) * M.l13_clow ^ (-M.γ) := by
  unfold l13_lamC
  have hc1 := hO.lo s hs p
  have hc2 := hO.hi s hs p
  have hcp := hO.pos hs p
  have hneg : -M.γ ≤ 0 := by linarith [M.hγ]
  have h1 : K ^ (-M.γ) ≤ c s p ^ (-M.γ) := rpow_le_rpow_of_nonpos hcp hc2 hneg
  have h2 : c s p ^ (-M.γ) ≤ M.l13_clow ^ (-M.γ) := rpow_le_rpow_of_nonpos l13_clow_pos hc1 hneg
  have hR1 := M.R_le s hs.1
  have hR2 := M.neg_R_le s hs.1
  have hl := (M.hlam j).le
  have hr := M.rhat_nonneg
  have hρ := M.hρ.le
  have e1 : exp (-((M.ρ + M.lam j + M.rhat) * M.T)) ≤ exp (-((M.ρ + M.lam j) * s) + M.R s) := by
    refine exp_le_exp.mpr ?_
    have : (M.ρ + M.lam j + M.rhat) * s ≤ (M.ρ + M.lam j + M.rhat) * M.T :=
      mul_le_mul_of_nonneg_left hs.2 (by linarith)
    nlinarith
  have e2 : exp (-((M.ρ + M.lam j) * s) + M.R s) ≤ exp (M.rhat * M.T) := by
    refine exp_le_exp.mpr ?_
    have : M.rhat * s ≤ M.rhat * M.T := mul_le_mul_of_nonneg_left hs.2 hr
    nlinarith [mul_nonneg (by linarith : 0 ≤ M.ρ + M.lam j) hs.1]
  constructor
  · exact mul_le_mul e1 h1 (rpow_nonneg (le_trans hO.K_pos.le le_rfl) _) (exp_pos _).le
  · exact mul_le_mul e2 h2 (rpow_nonneg hcp.le _) (exp_pos _).le

/-- Consumption from `Λ`: `c(s) = (Λ(s) / φ(s))^{-1/γ}` on `[0, T]`. -/
lemma l13_c_eq_of_lamC (hO : M.L13OptB ν c K) (j : Bool) (p : IState × Path) {s : ℝ}
    (hs : s ∈ Icc 0 M.T) :
    c s p = (M.l13_lamC c j p s / exp (-((M.ρ + M.lam j) * s) + M.R s)) ^ (-M.γ⁻¹) := by
  unfold l13_lamC
  rw [mul_div_cancel_left₀ _ (exp_pos _).ne', ← rpow_mul (hO.pos hs p).le, neg_mul_neg,
    mul_inv_cancel₀ M.hγ.ne', rpow_one]

/-- Wealth is continuous along a feasible path. -/
lemma l13_continuousAt_pw {p : IState × Path}
    (hI : ∀ σ, 0 ≤ σ → IntervalIntegrable (fun s => c s p) volume 0 σ) {t0 : ℝ} (ht0 : 0 < t0) :
    ContinuousAt (fun σ => M.pw c σ p) t0 := by
  have e : (fun σ => M.pw c σ p) = fun σ => exp (M.R σ) *
      (p.1.1 + ∫ τ in (0:ℝ)..σ, exp (-M.R τ) * (M.y (state p.1.2 τ p.2) - c τ p)) := by
    funext σ; exact M.pw_eq c σ p
  rw [e]
  have hint : IntegrableOn (fun τ => exp (-M.R τ) * (M.y (state p.1.2 τ p.2) - c τ p))
      (uIcc 0 (t0 + 1)) := by
    have h1 := (M.intervalIntegrable_ey p.1.2 p.2 0 (t0 + 1)).sub
      ((hI (t0 + 1) (by linarith)).continuousOn_mul M.continuous_R.neg.rexp.continuousOn)
    have h2 : IntervalIntegrable (fun τ => exp (-M.R τ) * (M.y (state p.1.2 τ p.2) - c τ p))
        volume 0 (t0 + 1) := h1.congr (fun τ _ => by simp only [Pi.neg_apply]; ring)
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)).mp h2 |>.mono_set
      (by rw [uIcc_of_le (by linarith)])
  have hc := intervalIntegral.continuousOn_primitive_interval (μ := volume) hint
  have hcat : ContinuousAt (fun σ => ∫ τ in (0:ℝ)..σ, exp (-M.R τ) *
      (M.y (state p.1.2 τ p.2) - c τ p)) t0 :=
    hc.continuousAt (by
      rw [uIcc_of_le (by linarith)]; exact Icc_mem_nhds ht0 (by linarith))
  exact (M.continuous_R.rexp.continuousAt).mul (continuousAt_const.add hcat)

/-! ## At the limit: the budget -/

/-- The integrand of wealth after `t` is integrable on `[t, σ]`. -/
lemma l13_intervalIntegrable_wealth_from {p : IState × Path}
    (hI : ∀ σ, 0 ≤ σ → IntervalIntegrable (fun s => c s p) volume 0 σ) {t σ : ℝ} (ht : 0 ≤ t)
    (htσ : t ≤ σ) :
    IntervalIntegrable (fun s => exp (-(M.R s - M.R t)) * (M.y (state p.1.2 s p.2) - c s p))
      volume t σ := by
  have h1 : IntervalIntegrable (fun s => c s p) volume t σ :=
    (hI σ (le_trans ht htσ)).mono_set (by
      rw [uIcc_of_le htσ, uIcc_of_le (le_trans ht htσ)]; exact Icc_subset_Icc ht le_rfl)
  have h2 : IntervalIntegrable (fun s => M.y (state p.1.2 s p.2)) volume t σ := by
    refine l13_intervalIntegrable_of_bdd ((measurable_from_top (f := M.y)).comp
      (measurable_state_time p.1.2 p.2)) (C := M.y true) (fun s => ?_) t σ
    show |M.y (state p.1.2 s p.2)| ≤ M.y true
    rw [abs_of_nonneg (M.y_nonneg _)]; exact M.y_le _
  have h3 : Continuous fun s => exp (-(M.R s - M.R t)) :=
    (M.continuous_R.sub continuous_const).neg.rexp
  exact (h2.sub h1).continuousOn_mul h3.continuousOn

/-- **At the limit, consumption just after a date is at most income**: otherwise wealth would
become negative. -/
lemma l13_budget_right (habar : M.abar = 0) {p : IState × Path} (hp : M.L13GoodPath c K p)
    {t0 h0 κ : ℝ} (ht0 : 0 ≤ t0) (hh0 : 0 < h0) (hκ : 0 < κ) (hpw : M.pw c t0 p = 0)
    {j : Bool} (hst : ∀ s ∈ Ioo t0 (t0 + h0), state p.1.2 s p.2 = j)
    (hc : ∀ᵐ s ∂volume, s ∈ Ioo t0 (t0 + h0) → M.y j + κ ≤ c s p) : False := by
  have hI := fun σ hσ => (hp.feas σ hσ).1
  have hsplit := M.pw_split ht0 (by linarith) hI (p := p) (S := t0 + h0)
  rw [hpw, zero_add] at hsplit
  have hint := l13_intervalIntegrable_wealth_from (M := M) hI ht0 (show t0 ≤ t0 + h0 by linarith)
  have hne : ∀ᵐ s ∂(volume : Measure ℝ), s ≠ t0 + h0 :=
    measure_eq_zero_iff_ae_notMem.mp (measure_singleton _)
  have hle : ∫ s in t0..(t0 + h0), exp (-(M.R s - M.R t0)) * (M.y (state p.1.2 s p.2) - c s p) ≤
      ∫ s in t0..(t0 + h0), -(κ * exp (-(M.rhat * h0))) := by
    have hne0 : ∀ᵐ s ∂(volume : Measure ℝ), s ≠ t0 :=
      measure_eq_zero_iff_ae_notMem.mp (measure_singleton _)
    refine intervalIntegral.integral_mono_ae_restrict (by linarith) hint intervalIntegrable_const ?_
    rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hc, hne, hne0] with s hs hs' hs0 hsI
    have hsI' : s ∈ Ioo t0 (t0 + h0) :=
      ⟨lt_of_le_of_ne hsI.1 (Ne.symm hs0), lt_of_le_of_ne hsI.2 hs'⟩
    have h1 := hs hsI'
    rw [hst s hsI'] at *
    have h2 : exp (-(M.rhat * h0)) ≤ exp (-(M.R s - M.R t0)) := by
      refine exp_le_exp.mpr ?_
      have := M.R_lip s t0
      rw [abs_le] at this
      have h3 : |s - t0| ≤ h0 := by rw [abs_of_nonneg (by linarith [hsI'.1])]; linarith [hsI'.2]
      have h4 : M.rhat * |s - t0| ≤ M.rhat * h0 := mul_le_mul_of_nonneg_left h3 M.rhat_nonneg
      linarith [this.2]
    have h5 : M.y j - c s p ≤ -κ := by linarith
    nlinarith [exp_pos (-(M.R s - M.R t0)), exp_pos (-(M.rhat * h0))]
  rw [intervalIntegral.integral_const, smul_eq_mul] at hle
  have hneg : (t0 + h0 - t0) * -(κ * exp (-(M.rhat * h0))) < 0 := by
    have := mul_pos hh0 (mul_pos hκ (exp_pos (-(M.rhat * h0))))
    nlinarith
  have hw := (hp.feas (t0 + h0) (by linarith)).2
  rw [habar] at hw
  have := mul_nonneg (exp_pos (-(M.R (t0 + h0) - M.R t0))).le hw
  linarith

/-- **At the limit, consumption just before a date is at least income**: otherwise wealth would
be positive at the date. -/
lemma l13_budget_left (habar : M.abar = 0) {p : IState × Path} (hp : M.L13GoodPath c K p)
    {t0 h0 κ : ℝ} (hh0 : 0 < h0) (ht0 : h0 ≤ t0) (hκ : 0 < κ) (hpw : M.pw c t0 p = 0)
    {j : Bool} (hst : ∀ s ∈ Ioo (t0 - h0) t0, state p.1.2 s p.2 = j)
    (hc : ∀ᵐ s ∂volume, s ∈ Ioo (t0 - h0) t0 → c s p + κ ≤ M.y j) : False := by
  have hI := fun σ hσ => (hp.feas σ hσ).1
  have ht : 0 ≤ t0 - h0 := by linarith
  have hsplit := M.pw_split ht (by linarith) hI (p := p) (S := t0)
  rw [hpw, mul_zero] at hsplit
  have hint := l13_intervalIntegrable_wealth_from (M := M) hI ht (show t0 - h0 ≤ t0 by linarith)
  have hne : ∀ᵐ s ∂(volume : Measure ℝ), s ≠ t0 :=
    measure_eq_zero_iff_ae_notMem.mp (measure_singleton _)
  have hge : ∫ s in (t0 - h0)..t0, κ * exp (-(M.rhat * h0)) ≤
      ∫ s in (t0 - h0)..t0, exp (-(M.R s - M.R (t0 - h0))) *
        (M.y (state p.1.2 s p.2) - c s p) := by
    have hne0 : ∀ᵐ s ∂(volume : Measure ℝ), s ≠ t0 - h0 :=
      measure_eq_zero_iff_ae_notMem.mp (measure_singleton _)
    refine intervalIntegral.integral_mono_ae_restrict (by linarith) intervalIntegrable_const hint ?_
    rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hc, hne, hne0] with s hs hs' hs0 hsI
    have hsI' : s ∈ Ioo (t0 - h0) t0 :=
      ⟨lt_of_le_of_ne hsI.1 (Ne.symm hs0), lt_of_le_of_ne hsI.2 hs'⟩
    have h1 := hs hsI'
    rw [hst s hsI'] at *
    have h2 : exp (-(M.rhat * h0)) ≤ exp (-(M.R s - M.R (t0 - h0))) := by
      refine exp_le_exp.mpr ?_
      have := M.R_lip s (t0 - h0)
      rw [abs_le] at this
      have h3 : |s - (t0 - h0)| ≤ h0 := by
        rw [abs_of_nonneg (by linarith [hsI'.1])]; linarith [hsI'.2]
      have h4 : M.rhat * |s - (t0 - h0)| ≤ M.rhat * h0 :=
        mul_le_mul_of_nonneg_left h3 M.rhat_nonneg
      linarith [this.2]
    have h5 : κ ≤ M.y j - c s p := by linarith
    nlinarith [exp_pos (-(M.R s - M.R (t0 - h0))), exp_pos (-(M.rhat * h0))]
  rw [intervalIntegral.integral_const, smul_eq_mul] at hge
  have hpos : 0 < (t0 - (t0 - h0)) * (κ * exp (-(M.rhat * h0))) := by
    have := mul_pos hκ (exp_pos (-(M.rhat * h0)))
    nlinarith
  have hw := (hp.feas (t0 - h0) ht).2
  rw [habar] at hw
  linarith

/-! ## Limits of consumption from limits of `Λ` -/

/-- A limit of `Λ` along a set of dates in `[0, T]` gives a limit of consumption. -/
lemma l13_tendsto_c_of_lamC (hO : M.L13OptB ν c K) (j : Bool) (p : IState × Path) {S : Set ℝ}
    (hS : S ⊆ Icc 0 M.T) {t0 L : ℝ} (hL0 : 0 < L)
    (hL : Tendsto (M.l13_lamC c j p) (𝓝[S] t0) (𝓝 L)) :
    Tendsto (fun s => c s p) (𝓝[S] t0)
      (𝓝 ((L / exp (-((M.ρ + M.lam j) * t0) + M.R t0)) ^ (-M.γ⁻¹))) := by
  have hφ := (l13_continuous_phiJ (M := M) j).continuousAt (x := t0)
  have h1 : Tendsto (fun s => M.l13_lamC c j p s / exp (-((M.ρ + M.lam j) * s) + M.R s)) (𝓝[S] t0)
      (𝓝 (L / exp (-((M.ρ + M.lam j) * t0) + M.R t0))) :=
    hL.div (hφ.tendsto.mono_left nhdsWithin_le_nhds) (exp_pos _).ne'
  have h2 := h1.rpow_const (p := -M.γ⁻¹) (Or.inl (div_pos hL0 (exp_pos _)).ne')
  refine h2.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact (l13_c_eq_of_lamC hO j p (hS hs)).symm

/-- From a limit along a set of full measure near `t₀` to the essential limit within `[0, T]`. -/
lemma l13_essLim_of_tendsto {f : ℝ → ℝ} {S : Set ℝ} {t0 L : ℝ} (hf : Tendsto f (𝓝[S] t0) (𝓝 L))
    {δV : ℝ} (hδV : 0 < δV) (hS : ∀ᵐ s ∂volume, s ∈ Icc 0 M.T → |s - t0| < δV → s ∈ S) :
    ∀ ε > 0, ∃ δ > 0, ∀ᵐ s ∂volume, s ∈ Icc 0 M.T → |s - t0| < δ → |f s - L| ≤ ε := by
  intro ε hε
  rw [Metric.tendsto_nhdsWithin_nhds] at hf
  obtain ⟨δ1, hδ1, h1⟩ := hf ε hε
  refine ⟨min δ1 δV, lt_min hδ1 hδV, ?_⟩
  filter_upwards [hS] with s hs hsT hsd
  have hsS := hs hsT (lt_of_lt_of_le hsd (min_le_right _ _))
  have := h1 hsS (by rw [Real.dist_eq]; exact lt_of_lt_of_le hsd (min_le_left _ _))
  rw [Real.dist_eq] at this
  exact this.le


/-! ## The essential limit along one path -/

set_option maxHeartbeats 8000000 in
-- the case analysis at the date elaborates slowly
/-- **Steps 2 and 3 of the proof of Lemma 13 along one path.** With `a̲ = 0`, along a good path,
at a date `t₀ ∈ [0, T]` at which income does not switch, consumption has an essential limit
within `[0, T]`: it is continuous at `t₀` up to a null set of dates. Between switches `Λ` is
antitone (Step 2); where wealth is positive its decrease is at most proportional to the time
elapsed (Step 3), and at the limit consumption is at most income just after `t₀` and at least
income just before (the budget), so `Λ` has no jump. -/
theorem l13_essLim (habar : M.abar = 0) (hO : M.L13OptB ν c K) {p : IState × Path}
    (hp : M.L13GoodPath c K p) {t0 : ℝ} (ht0 : t0 ∈ Icc 0 M.T)
    (hns : ∃ δ > 0, ∀ s, |s - t0| < δ → njumps s p.2 = njumps t0 p.2) :
    ∃ L, ∀ ε > 0, ∃ δ > 0, ∀ᵐ s ∂volume, s ∈ Icc 0 M.T → |s - t0| < δ → |c s p - L| ≤ ε := by
  obtain ⟨δ0, hδ0, hδ0s⟩ := hns
  obtain ⟨n0, hn0⟩ : ∃ n0, n0 = njumps t0 p.2 := ⟨_, rfl⟩
  obtain ⟨j, hj⟩ : ∃ j, j = xor p.1.2 n0.bodd := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, a = max (t0 - δ0) 0 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = min (t0 + δ0) M.T := ⟨_, rfl⟩
  have ha0 : 0 ≤ a := by rw [ha]; exact le_max_right _ _
  have hbT : b ≤ M.T := by rw [hb]; exact min_le_right _ _
  have hat : a ≤ t0 := by rw [ha]; exact max_le (by linarith) ht0.1
  have htb : t0 ≤ b := by rw [hb]; exact le_min (by linarith) ht0.2
  have hab : a < b := by
    rw [ha, hb]
    exact max_lt (lt_min (by linarith) (by linarith [ht0.2])) (lt_min (by linarith [ht0.1]) M.hT)
  have hV : ∀ s ∈ Ioo a b, njumps s p.2 = n0 := by
    intro s hs
    rw [hn0]
    apply hδ0s
    rw [abs_lt]
    have h1 : t0 - δ0 ≤ a := by rw [ha]; exact le_max_left _ _
    have h2 : b ≤ t0 + δ0 := by rw [hb]; exact min_le_left _ _
    constructor <;> linarith [hs.1, hs.2]
  have hstV : ∀ s ∈ Ioo a b, state p.1.2 s p.2 = j := by
    intro s hs; unfold state; rw [hV s hs, hj]
  obtain ⟨G, hGV, hGae, hGanti⟩ := l13_antitoneOn_ae (l13_pair_ge hO hp ha0 hbT hV)
  rw [← hj] at hGanti
  -- bounds on `Λ`
  obtain ⟨Lmin, hLmin⟩ : ∃ L, L = exp (-((M.ρ + M.lam j + M.rhat) * M.T)) * K ^ (-M.γ) :=
    ⟨_, rfl⟩
  obtain ⟨Lmax, hLmax⟩ : ∃ L, L = exp (M.rhat * M.T) * M.l13_clow ^ (-M.γ) := ⟨_, rfl⟩
  have hLmin0 : 0 < Lmin := by
    rw [hLmin]; exact mul_pos (exp_pos _) (rpow_pos_of_pos hO.K_pos _)
  have hVT : ∀ s ∈ Ioo a b, s ∈ Icc 0 M.T := fun s hs =>
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hgb : ∀ s ∈ G, Lmin ≤ M.l13_lamC c j p s ∧ M.l13_lamC c j p s ≤ Lmax := by
    intro s hs; rw [hLmin, hLmax]; exact l13_lamC_bounds hO j p (hVT s (hGV hs))
  -- a set of full measure has points in every subinterval
  have hGex : ∀ u v, a ≤ u → u < v → v ≤ b → ∃ s ∈ G, u < s ∧ s < v := by
    intro u v hu huv hv
    have hpos : (volume : Measure ℝ) (Ioo u v) ≠ 0 := by rw [Real.volume_Ioo]; simp [huv]
    have hall : ∀ᵐ s ∂(volume.restrict (Ioo u v)), s ∈ Ioo u v ∧ s ∈ G := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae hGae] with s hs hsG
      exact ⟨hs, hsG ⟨lt_of_le_of_lt hu hs.1, lt_of_lt_of_le hs.2 hv⟩⟩
    have hne : (ae (volume.restrict (Ioo u v))).NeBot :=
      ae_neBot.mpr (fun h0 => hpos (Measure.restrict_eq_zero.mp h0))
    obtain ⟨s, hs, hsG⟩ := hall.exists
    exact ⟨s, hsG, hs.1, hs.2⟩
  -- the conclusion from a limit of `Λ` along a subset of `G`
  have hfin : ∀ S : Set ℝ, S ⊆ G → ∀ L, 0 < L → Tendsto (M.l13_lamC c j p) (𝓝[S] t0) (𝓝 L) →
      (∃ δV > 0, ∀ᵐ s ∂volume, s ∈ Icc 0 M.T → |s - t0| < δV → s ∈ S) →
      ∃ L, ∀ ε > 0, ∃ δ > 0, ∀ᵐ s ∂volume, s ∈ Icc 0 M.T → |s - t0| < δ →
        |c s p - L| ≤ ε := by
    intro S hS L hL0 hL ⟨δV, hδV, hSae⟩
    have hc := l13_tendsto_c_of_lamC hO j p (fun s hs => hVT s (hGV (hS hs))) hL0 hL
    exact ⟨_, l13_essLim_of_tendsto hc hδV hSae⟩
  have hne_t0 : ∀ᵐ s ∂(volume : Measure ℝ), s ≠ t0 :=
    measure_eq_zero_iff_ae_notMem.mp (measure_singleton _)
  -- the one-sided limits
  have hright : t0 < b → Tendsto (M.l13_lamC c j p) (𝓝[G ∩ Ioi t0] t0)
      (𝓝 (sSup (M.l13_lamC c j p '' (G ∩ Ioi t0)))) ∧ Lmin ≤ sSup (M.l13_lamC c j p '' (G ∩ Ioi t0)) := by
    intro htb'
    obtain ⟨s1, hs1, hs1a, -⟩ := hGex t0 b hat htb' le_rfl
    have hbdd : BddAbove (M.l13_lamC c j p '' (G ∩ Ioi t0)) := ⟨Lmax, by
      rintro _ ⟨x, hx, rfl⟩; exact (hgb x hx.1).2⟩
    exact ⟨l13_tendsto_right hGanti ⟨s1, hs1, hs1a⟩ hbdd,
      le_trans (hgb s1 hs1).1 (le_csSup hbdd ⟨s1, ⟨hs1, hs1a⟩, rfl⟩)⟩
  have hleft : a < t0 → Tendsto (M.l13_lamC c j p) (𝓝[G ∩ Iio t0] t0)
      (𝓝 (sInf (M.l13_lamC c j p '' (G ∩ Iio t0)))) ∧ Lmin ≤ sInf (M.l13_lamC c j p '' (G ∩ Iio t0)) := by
    intro hat'
    obtain ⟨s1, hs1, -, hs1b⟩ := hGex a t0 le_rfl hat' htb
    have hbdd : BddBelow (M.l13_lamC c j p '' (G ∩ Iio t0)) := ⟨Lmin, by
      rintro _ ⟨x, hx, rfl⟩; exact (hgb x hx.1).1⟩
    exact ⟨l13_tendsto_left hGanti ⟨s1, hs1, hs1b⟩ hbdd,
      le_csInf ⟨_, ⟨s1, ⟨hs1, hs1b⟩, rfl⟩⟩ (by rintro _ ⟨x, hx, rfl⟩; exact (hgb x hx.1).1)⟩
  rcases eq_or_lt_of_le ht0.1 with h0 | h0
  · -- `t₀ = 0`: the right limit
    have hta : a = t0 := by rw [ha, ← h0]; simp [hδ0.le]
    have htb' : t0 < b := by
      rw [hb, ← h0]; exact lt_min (by linarith) M.hT
    obtain ⟨hlim, hpos⟩ := hright htb'
    refine hfin _ inter_subset_left _ (lt_of_lt_of_le hLmin0 hpos) hlim ⟨b - t0, by linarith, ?_⟩
    filter_upwards [hGae, hne_t0] with s hsG hs0 hsT hsd
    rw [abs_lt] at hsd
    have hs1 : t0 < s := lt_of_le_of_ne (by rw [← h0]; exact hsT.1) (Ne.symm hs0)
    exact ⟨hsG ⟨by rw [hta]; exact hs1, by linarith [hsd.2]⟩, hs1⟩
  rcases eq_or_lt_of_le ht0.2 with hT | hT
  · -- `t₀ = T`: the left limit
    have htb' : b = t0 := by rw [hb, hT]; simp [hδ0.le]
    have hat' : a < t0 := by
      rw [ha, hT]; exact max_lt (by linarith) M.hT
    obtain ⟨hlim, hpos⟩ := hleft hat'
    refine hfin _ inter_subset_left _ (lt_of_lt_of_le hLmin0 hpos) hlim ⟨t0 - a, by linarith, ?_⟩
    filter_upwards [hGae, hne_t0] with s hsG hs0 hsT hsd
    rw [abs_lt] at hsd
    have hs1 : s < t0 := lt_of_le_of_ne (by rw [hT]; exact hsT.2) hs0
    exact ⟨hsG ⟨by linarith [hsd.1], by rw [htb']; exact hs1⟩, hs1⟩
  -- `0 < t₀ < T`: no jump
  have hat' : a < t0 := by rw [ha]; exact max_lt (by linarith) h0
  have htb' : t0 < b := by rw [hb]; exact lt_min (by linarith) hT
  have hjump : ∀ ε > 0, ∃ t ∈ G, ∃ u ∈ G, t < t0 ∧ t0 < u ∧
      M.l13_lamC c j p t ≤ M.l13_lamC c j p u + ε := by
    have hpw0 : 0 ≤ M.pw c t0 p := by have := (hp.feas t0 h0.le).2; rwa [habar] at this
    rcases eq_or_lt_of_le hpw0 with hpw | hpw
    · -- at the limit: the budget
      obtain ⟨hLp, hLp0⟩ := hright htb'
      obtain ⟨hLm, hLm0⟩ := hleft hat'
      obtain ⟨Lp, hLpd⟩ : ∃ L, L = sSup (M.l13_lamC c j p '' (G ∩ Ioi t0)) := ⟨_, rfl⟩
      obtain ⟨Lm, hLmd⟩ : ∃ L, L = sInf (M.l13_lamC c j p '' (G ∩ Iio t0)) := ⟨_, rfl⟩
      rw [← hLpd] at hLp hLp0
      rw [← hLmd] at hLm hLm0
      have hφ0 := exp_pos (-((M.ρ + M.lam j) * t0) + M.R t0)
      have hle : Lm ≤ Lp := by
        by_contra hlt
        push Not at hlt
        have hcp := l13_tendsto_c_of_lamC hO j p
          (fun s (hs : s ∈ G ∩ Ioi t0) => hVT s (hGV hs.1)) (lt_of_lt_of_le hLmin0 hLp0) hLp
        have hcm := l13_tendsto_c_of_lamC hO j p
          (fun s (hs : s ∈ G ∩ Iio t0) => hVT s (hGV hs.1)) (lt_of_lt_of_le hLmin0 hLm0) hLm
        obtain ⟨cp, hcpd⟩ : ∃ x, x = (Lp / exp (-((M.ρ + M.lam j) * t0) + M.R t0)) ^ (-M.γ⁻¹) :=
          ⟨_, rfl⟩
        obtain ⟨cm, hcmd⟩ : ∃ x, x = (Lm / exp (-((M.ρ + M.lam j) * t0) + M.R t0)) ^ (-M.γ⁻¹) :=
          ⟨_, rfl⟩
        rw [← hcpd] at hcp
        rw [← hcmd] at hcm
        have hcmp : cm < cp := by
          rw [hcpd, hcmd]
          exact rpow_lt_rpow_of_neg (div_pos (lt_of_lt_of_le hLmin0 hLp0) hφ0)
            (div_lt_div_of_pos_right hlt hφ0) (by have := inv_pos.mpr M.hγ; linarith)
        rw [Metric.tendsto_nhdsWithin_nhds] at hcp hcm
        by_cases hy : M.y j < cp
        · obtain ⟨δ3, hδ3, h3⟩ := hcp ((cp - M.y j) / 2) (by linarith)
          refine l13_budget_right habar hp h0.le (lt_min hδ3 (by linarith : 0 < b - t0))
            (by linarith : 0 < (cp - M.y j) / 2) hpw.symm (j := j) (fun s hs => hstV s
              ⟨by linarith [hs.1], by linarith [hs.2, min_le_right δ3 (b - t0)]⟩) ?_
          filter_upwards [hGae] with s hsG hs
          have hsV : s ∈ Ioo a b := ⟨by linarith [hs.1], by linarith [hs.2, min_le_right δ3 (b - t0)]⟩
          have := h3 ⟨hsG hsV, hs.1⟩ (by
            rw [Real.dist_eq, abs_lt]
            constructor <;> linarith [hs.1, hs.2, min_le_left δ3 (b - t0)])
          rw [Real.dist_eq, abs_lt] at this
          linarith [this.1]
        · push Not at hy
          obtain ⟨δ3, hδ3, h3⟩ := hcm ((M.y j - cm) / 2) (by linarith)
          refine l13_budget_left habar hp (t0 := t0) (lt_min hδ3 (by linarith : 0 < t0 - a))
            (le_trans (min_le_right _ _) (by linarith)) (by linarith : 0 < (M.y j - cm) / 2)
            hpw.symm
            (j := j) (fun s hs => hstV s ⟨by linarith [hs.1, min_le_right δ3 (t0 - a)],
              by linarith [hs.2]⟩) ?_
          filter_upwards [hGae] with s hsG hs
          have hsV : s ∈ Ioo a b :=
            ⟨by linarith [hs.1, min_le_right δ3 (t0 - a)], by linarith [hs.2]⟩
          have := h3 ⟨hsG hsV, hs.2⟩ (by
            rw [Real.dist_eq, abs_lt]
            constructor <;> linarith [hs.1, hs.2, min_le_left δ3 (t0 - a)])
          rw [Real.dist_eq, abs_lt] at this
          linarith [this.2]
      intro ε hε
      obtain ⟨s1, hs1, -, hs1b⟩ := hGex a t0 le_rfl hat' htb
      obtain ⟨s2, hs2, hs2a, -⟩ := hGex t0 b hat htb' le_rfl
      have hbddA : BddAbove (M.l13_lamC c j p '' (G ∩ Ioi t0)) := ⟨Lmax, by
        rintro _ ⟨x, hx, rfl⟩; exact (hgb x hx.1).2⟩
      have hbddB : BddBelow (M.l13_lamC c j p '' (G ∩ Iio t0)) := ⟨Lmin, by
        rintro _ ⟨x, hx, rfl⟩; exact (hgb x hx.1).1⟩
      obtain ⟨_, ⟨u, hu, rfl⟩, hu2⟩ := exists_lt_of_lt_csSup
        (s := M.l13_lamC c j p '' (G ∩ Ioi t0)) ⟨M.l13_lamC c j p s2, s2, ⟨hs2, hs2a⟩, rfl⟩
        (show Lp - ε / 2 < sSup (M.l13_lamC c j p '' (G ∩ Ioi t0)) by rw [← hLpd]; linarith)
      obtain ⟨_, ⟨t, ht, rfl⟩, ht2⟩ := exists_lt_of_csInf_lt
        (s := M.l13_lamC c j p '' (G ∩ Iio t0)) ⟨M.l13_lamC c j p s1, s1, ⟨hs1, hs1b⟩, rfl⟩
        (show sInf (M.l13_lamC c j p '' (G ∩ Iio t0)) < Lm + ε / 2 by rw [← hLmd]; linarith)
      exact ⟨t, ht.1, u, hu.1, ht.2, hu.2, by linarith⟩
    · -- above the limit: Step 3
      obtain ⟨m, hm⟩ := exists_nat_gt (4 / M.pw c t0 p)
      have hη : 4 * l13_etaM m < M.pw c t0 p := by
        unfold l13_etaM
        rw [div_lt_iff₀ hpw] at hm
        rw [mul_one_div, div_lt_iff₀ (by positivity)]
        linarith
      have hcont := l13_continuousAt_pw (M := M) (fun σ hσ => (hp.feas σ hσ).1) h0
      rw [Metric.continuousAt_iff] at hcont
      obtain ⟨δ1, hδ1, h1⟩ := hcont (M.pw c t0 p - 2 * l13_etaM m) (by linarith [l13_etaM_pos m])
      obtain ⟨a', ha'⟩ : ∃ x, x = max a (t0 - δ1) := ⟨_, rfl⟩
      obtain ⟨b', hb'⟩ : ∃ x, x = min b (t0 + δ1) := ⟨_, rfl⟩
      have ha'0 : 0 ≤ a' := by rw [ha']; exact le_trans ha0 (le_max_left _ _)
      have hb'T : b' ≤ M.T := by rw [hb']; exact le_trans (min_le_left _ _) hbT
      have hat'' : a' < t0 := by rw [ha']; exact max_lt hat' (by linarith)
      have htb'' : t0 < b' := by rw [hb']; exact lt_min htb' (by linarith)
      have hsub : ∀ s ∈ Ioo a' b', s ∈ Ioo a b := fun s hs =>
        ⟨lt_of_le_of_lt (by rw [ha']; exact le_max_left _ _) hs.1,
          lt_of_lt_of_le hs.2 (by rw [hb']; exact min_le_left _ _)⟩
      have hV' : ∀ s ∈ Ioo a' b', njumps s p.2 = n0 := fun s hs => hV s (hsub s hs)
      have hw' : ∀ s ∈ Ioo a' b', 2 * l13_etaM m ≤ M.pw c s p := by
        intro s hs
        have hs1 : t0 - δ1 < s := lt_of_le_of_lt (by rw [ha']; exact le_max_right _ _) hs.1
        have hs2 : s < t0 + δ1 := lt_of_lt_of_le hs.2 (by rw [hb']; exact min_le_right _ _)
        have := h1 (show dist s t0 < δ1 by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
        rw [Real.dist_eq, abs_lt] at this
        linarith [this.1]
      have hpl := l13_pair_le hO hp ha'0 hb'T hV' m hw'
      rw [← hj] at hpl
      have hL3 := l13_L3_nonneg (M := M) j
      have hdM := l13_dM_pos (M := M) hO.K_pos.le m
      intro ε hε
      obtain ⟨δ2, hδ2⟩ : ∃ x, x = min (min (t0 - a') (b' - t0))
          (min (M.l13_dM K m / 2) (ε / (2 * (M.l13_L3 j + 1)))) := ⟨_, rfl⟩
      have hδ2p : 0 < δ2 := by
        rw [hδ2]
        exact lt_min (lt_min (by linarith) (by linarith)) (lt_min (by linarith) (by positivity))
      have hδ2a : δ2 ≤ t0 - a' := by
        rw [hδ2]; exact le_trans (min_le_left _ _) (min_le_left _ _)
      have hδ2b : δ2 ≤ b' - t0 := by
        rw [hδ2]; exact le_trans (min_le_left _ _) (min_le_right _ _)
      have hδ2c : δ2 ≤ M.l13_dM K m / 2 := by
        rw [hδ2]; exact le_trans (min_le_right _ _) (min_le_left _ _)
      have hδ2d : δ2 ≤ ε / (2 * (M.l13_L3 j + 1)) := by
        rw [hδ2]; exact le_trans (min_le_right _ _) (min_le_right _ _)
      -- a good pair in the rectangle
      obtain ⟨R, hR⟩ : ∃ R : Set (ℝ × ℝ), R = Ioo (t0 - δ2) t0 ×ˢ Ioo t0 (t0 + δ2) := ⟨_, rfl⟩
      have hRpos : ((volume : Measure ℝ).prod volume) R ≠ 0 := by
        rw [hR, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo]
        simp [hδ2p]
      have hG1 : ∀ᵐ w ∂((volume : Measure ℝ).prod (volume : Measure ℝ)),
          w.1 ∈ Ioo a b → w.1 ∈ G :=
        (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure ℝ))
          (ν := (volume : Measure ℝ))).ae hGae
      have hG2 : ∀ᵐ w ∂((volume : Measure ℝ).prod (volume : Measure ℝ)),
          w.2 ∈ Ioo a b → w.2 ∈ G :=
        (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure ℝ))
          (ν := (volume : Measure ℝ))).ae hGae
      have hall : ∀ᵐ w ∂(((volume : Measure ℝ).prod volume).restrict R), w ∈ R ∧
          (w.1 ∈ Ioo a b → w.1 ∈ G) ∧ (w.2 ∈ Ioo a b → w.2 ∈ G) ∧
          (w.1 < w.2 → w.2 - w.1 ≤ M.l13_dM K m → w.1 ∈ Ioo a' b' → w.2 ∈ Ioo a' b' →
            M.l13_lamC c j p w.1 ≤ M.l13_lamC c j p w.2 + M.l13_L3 j * (w.2 - w.1)) := by
        filter_upwards [ae_restrict_mem (by rw [hR]; exact measurableSet_Ioo.prod measurableSet_Ioo),
          ae_restrict_of_ae hG1, ae_restrict_of_ae hG2, ae_restrict_of_ae hpl] with w h1 h2 h3 h4
        exact ⟨h1, h2, h3, h4⟩
      have hne : (ae (((volume : Measure ℝ).prod volume).restrict R)).NeBot :=
        ae_neBot.mpr (fun h0 => hRpos (Measure.restrict_eq_zero.mp h0))
      obtain ⟨w, hwR, hw1, hw2, hw3⟩ := hall.exists
      rw [hR] at hwR
      obtain ⟨⟨hwa, hwb⟩, ⟨hwc, hwd⟩⟩ := hwR
      have hw1V : w.1 ∈ Ioo a' b' := ⟨by linarith, by linarith⟩
      have hw2V : w.2 ∈ Ioo a' b' := ⟨by linarith, by linarith⟩
      have hineq := hw3 (by linarith) (by linarith) hw1V hw2V
      have hbd : M.l13_L3 j * (w.2 - w.1) ≤ ε := by
        have h5 : w.2 - w.1 ≤ 2 * δ2 := by linarith
        have h6 : M.l13_L3 j * (w.2 - w.1) ≤ M.l13_L3 j * (2 * δ2) := mul_le_mul_of_nonneg_left h5 hL3
        have h7 : M.l13_L3 j * (2 * δ2) ≤ M.l13_L3 j * (2 * (ε / (2 * (M.l13_L3 j + 1)))) :=
          mul_le_mul_of_nonneg_left (by linarith) hL3
        have h8 : M.l13_L3 j * (2 * (ε / (2 * (M.l13_L3 j + 1)))) ≤ ε := by
          rw [show M.l13_L3 j * (2 * (ε / (2 * (M.l13_L3 j + 1)))) = ε * (M.l13_L3 j / (M.l13_L3 j + 1)) by
            field_simp]
          have : M.l13_L3 j / (M.l13_L3 j + 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
          nlinarith
        linarith
      exact ⟨w.1, hw1 (hsub _ hw1V), w.2, hw2 (hsub _ hw2V), hwb, hwc, by linarith⟩
  obtain ⟨L, ⟨u, hu, huL⟩, hlim⟩ := l13_tendsto_of_noJump hGanti hjump
  refine hfin G subset_rfl L (lt_of_lt_of_le hLmin0 (le_trans (hgb u hu).1 huL)) hlim
    ⟨min (t0 - a) (b - t0), lt_min (by linarith) (by linarith), ?_⟩
  filter_upwards [hGae] with s hsG hsT hsd
  rw [abs_lt] at hsd
  exact hsG ⟨by linarith [hsd.1, min_le_left (t0 - a) (b - t0)],
    by linarith [hsd.2, min_le_right (t0 - a) (b - t0)]⟩


end Model

end MFG.Household
