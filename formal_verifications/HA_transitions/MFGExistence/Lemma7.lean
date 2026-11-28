import MFGExistence.Lemma20Lower

/-!
# Lemma 7: consumption with an elasticity of at least one

With `γ < 1` the value of the future is positive, and the scaling argument of
`MFGExistence/Lemma20Lower.lean` needs an upper bound on it. As in Step 1 of the paper's proof,
the future is worth at most what a household with complete markets and the same expected present
value of resources, `z = a + H_{j,r}`, obtains: along each path, the tangent line of `u` at the
profile `m_r z ψ_τ` of a household without income bounds utility by a linear function of
consumption (`tail_cm_path`); the budget from `τ` and the Markov property at `τ` replace realized
income by human wealth (`tail_cm`). This gives
`c ≥ m_r b (b/(a + H))^p ≥ m_r (b - p (H - |a̲|))` with `b = a - a̲` and `p = (1-γ)/γ`.
-/

namespace MFG.Household

open MeasureTheory ProbabilityTheory Set Real Filter Topology
open scoped ENNReal

namespace Model

variable {M : Model}
variable {E : Set (ℝ × (IState × Path))} {c : ℝ → IState × Path → ℝ} {β η K2 : ℝ}

/-! ## A lower bound on the propensity -/

lemma Th_sub_ge_neg (M : Model) {t s : ℝ} (hts : t ≤ s) : -(M.Lth * (s - t)) ≤ M.Th s - M.Th t := by
  rw [← M.integral_theta]
  calc -(M.Lth * (s - t)) = ∫ _u in t..s, -M.Lth := by
        rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    _ ≤ ∫ u in t..s, PathBounds.thetaCRRA M.ρ M.γ (M.r u) :=
        intervalIntegral.integral_mono_on hts intervalIntegrable_const
          (M.intervalIntegrable_theta t s)
          (fun u _ => (abs_le.mp (M.theta_bound (M.hr_lo u) (M.hr_hi u))).1)

/-- `θ(r∞) > 0`. -/
noncomputable def thInf (M : Model) : ℝ := PathBounds.thetaCRRA M.ρ M.γ M.rinf

lemma thInf_pos (M : Model) : 0 < M.thInf := PathBounds.thetaCRRA_pos M.hγ M.hrinf M.hrinfρ

lemma Th_tail (M : Model) (htail : M.Tail) {s : ℝ} (hs : M.T ≤ s) :
    M.Th s = M.Th M.T + M.thInf * (s - M.T) := by
  have hγ := M.hγ.ne'
  unfold Th thInf PathBounds.thetaCRRA
  rw [M.R_tail htail hs]
  field_simp; ring

lemma Th_sub_ge (M : Model) (htail : M.Tail) {t s : ℝ} (ht : t ∈ Icc 0 M.T) (hts : t ≤ s) :
    M.thInf * (s - t) - (M.Lth + M.thInf) * M.T ≤ M.Th s - M.Th t := by
  have hθ := M.thInf_pos
  have hL := M.Lth_pos
  rcases le_total s M.T with h | h
  · have := M.Th_sub_ge_neg hts
    have h1 : M.Lth * (s - t) ≤ M.Lth * M.T := mul_le_mul_of_nonneg_left (by linarith [ht.1]) hL.le
    have h2 : M.thInf * (s - t) ≤ M.thInf * M.T := mul_le_mul_of_nonneg_left (by linarith [ht.1])
      hθ.le
    nlinarith
  · rw [M.Th_tail htail h]
    have := M.Th_sub_ge_neg ht.2
    have h1 : M.Lth * (M.T - t) ≤ M.Lth * M.T := mul_le_mul_of_nonneg_left (by linarith [ht.1])
      hL.le
    have h2 : M.thInf * (s - t) ≤ M.thInf * (s - M.T) + M.thInf * M.T := by
      nlinarith [ht.1]
    nlinarith

/-- **The propensity is bounded below** on `[0, T]`: `m_r(t) ≥ θ(r∞) e^{-(L_θ + θ(r∞)) T}`. -/
lemma mr_ge (M : Model) (htail : M.Tail) {t : ℝ} (ht : t ∈ Icc 0 M.T) :
    M.thInf * exp (-((M.Lth + M.thInf) * M.T)) ≤ M.mr t := by
  rw [M.mr_eq]
  have hθ := M.thInf_pos
  have hI := integrableOn_exp_Th htail ht
  have hle : ∫ s in Ioi t, exp (-(M.Th s - M.Th t)) ≤
      exp ((M.Lth + M.thInf) * M.T) * (1 / M.thInf) := by
    rw [← integral_exp_neg_Ioi' hθ (t := t), ← integral_const_mul]
    refine setIntegral_mono_on hI ?_ measurableSet_Ioi (fun s hs => ?_)
    · rw [← integrableOn_Ioi_shift]
      have h0 : IntegrableOn (fun u : ℝ => exp ((M.Lth + M.thInf) * M.T) *
          exp (-(M.thInf * u))) (Ioi 0) :=
        ((integrableOn_Ici_exp_neg hθ).mono_set Ioi_subset_Ici_self).const_mul _
      refine h0.congr_fun (fun u _ => ?_) measurableSet_Ioi
      simp only [add_sub_cancel_left]
    · rw [← exp_add]
      exact exp_le_exp.mpr (by linarith [M.Th_sub_ge htail ht (le_of_lt hs)])
  have hpos : 0 < ∫ s in Ioi t, exp (-(M.Th s - M.Th t)) := by
    rw [M.integral_exp_Th t]; exact inv_pos.mpr (mr_pos htail ht)
  calc M.thInf * exp (-((M.Lth + M.thInf) * M.T)) =
      (exp ((M.Lth + M.thInf) * M.T) * (1 / M.thInf))⁻¹ := by
        rw [exp_neg]; field_simp
    _ ≤ (∫ s in Ioi t, exp (-(M.Th s - M.Th t)))⁻¹ := inv_anti₀ hpos hle

/-! ## The value of the future with complete markets -/

/-- **Along a path, the future is worth at most what complete markets give**: for any `z > 0`,
`∫_τ^∞ e^{-ρs} c^{1-γ} ≤ γ e^{-ρτ} m^{-γ} z^{1-γ} + (1-γ) e^{-ρτ} (m z)^{-γ} (a(τ) + ∫_τ^∞ e^{-R(τ,s)} y)`,
by the tangent line of `u` at `m z ψ_τ` and the budget from `τ`. -/
lemma tail_cm_path (htail : M.Tail) (hγ1 : M.γ < 1) {τ : ℝ} (hτ : τ ∈ Icc 0 M.T)
    {p : IState × Path} (hc0 : ∀ s, 0 ≤ c s p)
    (hI : ∀ σ, 0 ≤ σ → IntervalIntegrable (fun s => c s p) volume 0 σ)
    (hw : ∀ σ, 0 ≤ σ → M.abar ≤ M.pw c σ p) {z : ℝ} (hz : 0 < z) :
    M.tailC c (τ, p) ≤ M.γ * exp (-(M.ρ * τ)) * (M.mr τ ^ (-M.γ) * z ^ (1 - M.γ)) +
      (1 - M.γ) * exp (-(M.ρ * τ)) * (M.mr τ * z) ^ (-M.γ) * (M.pw c τ p + M.pvInc τ p) := by
  have hm := mr_pos htail hτ
  have hmz : 0 < M.mr τ * z := mul_pos hm hz
  have hg1 : 0 < 1 - M.γ := by linarith
  obtain ⟨hPVi, hPV⟩ := budget_from htail hτ hc0 hI hw
  have hThI := integrableOn_exp_Th htail hτ
  -- the pointwise bound
  have hpt : ∀ s, exp (-(M.ρ * s)) * c s p ^ (1 - M.γ) ≤
      M.γ * (M.mr τ * z) ^ (1 - M.γ) * exp (-(M.ρ * τ)) * exp (-(M.Th s - M.Th τ)) +
        (1 - M.γ) * (M.mr τ * z) ^ (-M.γ) * exp (-(M.ρ * τ)) *
          (exp (-(M.R s - M.R τ)) * c s p) := by
    intro s
    have hψ := M.psi_pos τ s
    have hx0 : 0 < M.mr τ * z * M.psi τ s := mul_pos hmz hψ
    have ht := util_le_tangent M.hγ hx0 (hc0 s) (fun h => absurd h (by linarith))
    have h1 : c s p ^ (1 - M.γ) ≤ M.γ * (M.mr τ * z * M.psi τ s) ^ (1 - M.γ) +
        (1 - M.γ) * ((M.mr τ * z * M.psi τ s) ^ (-M.γ) * c s p) := by
      have e1 := one_sub_mul_util (γ := M.γ) (x := c s p) hγ1.ne
      have e2 := one_sub_mul_util (γ := M.γ) (x := M.mr τ * z * M.psi τ s) hγ1.ne
      have e3 := rpow_neg_mul_self (γ := M.γ) hx0
      have h2 := mul_le_mul_of_nonneg_left ht hg1.le
      rw [e1] at h2
      have e4 : (1 - M.γ) * (util M.γ (M.mr τ * z * M.psi τ s) +
          (M.mr τ * z * M.psi τ s) ^ (-M.γ) * (c s p - M.mr τ * z * M.psi τ s)) =
          M.γ * (M.mr τ * z * M.psi τ s) ^ (1 - M.γ) +
            (1 - M.γ) * ((M.mr τ * z * M.psi τ s) ^ (-M.γ) * c s p) := by
        rw [mul_add, e2, mul_sub, e3]; ring
      linarith
    have hA : exp (-(M.ρ * s)) * (M.mr τ * z * M.psi τ s) ^ (1 - M.γ) =
        (M.mr τ * z) ^ (1 - M.γ) * (exp (-(M.ρ * τ)) * exp (-(M.Th s - M.Th τ))) := by
      rw [Real.mul_rpow hmz.le hψ.le, ← M.exp_rho_psi_one_sub]; ring
    have hB : exp (-(M.ρ * s)) * (M.mr τ * z * M.psi τ s) ^ (-M.γ) =
        (M.mr τ * z) ^ (-M.γ) * (exp (-(M.ρ * τ)) * exp (-(M.R s - M.R τ))) := by
      rw [Real.mul_rpow hmz.le hψ.le, ← M.exp_rho_psi_neg]; ring
    have he := exp_pos (-(M.ρ * s))
    have h3 := mul_le_mul_of_nonneg_left h1 he.le
    have e5 : exp (-(M.ρ * s)) * (M.γ * (M.mr τ * z * M.psi τ s) ^ (1 - M.γ) +
        (1 - M.γ) * ((M.mr τ * z * M.psi τ s) ^ (-M.γ) * c s p)) =
        M.γ * (exp (-(M.ρ * s)) * (M.mr τ * z * M.psi τ s) ^ (1 - M.γ)) +
          (1 - M.γ) * (exp (-(M.ρ * s)) * (M.mr τ * z * M.psi τ s) ^ (-M.γ)) * c s p := by ring
    rw [e5, hA, hB] at h3
    linarith
  -- integrate
  have hRi : IntegrableOn (fun s => M.γ * (M.mr τ * z) ^ (1 - M.γ) * exp (-(M.ρ * τ)) *
      exp (-(M.Th s - M.Th τ)) + (1 - M.γ) * (M.mr τ * z) ^ (-M.γ) * exp (-(M.ρ * τ)) *
        (exp (-(M.R s - M.R τ)) * c s p)) (Ioi τ) :=
    (hThI.const_mul _).add (hPVi.const_mul _)
  have hmono := integral_mono_of_nonneg (ae_of_all _ fun s => mul_nonneg (exp_pos _).le
    (Real.rpow_nonneg (hc0 s) _)) hRi (ae_of_all _ hpt)
  have hint : ∫ s in Ioi τ, (M.γ * (M.mr τ * z) ^ (1 - M.γ) * exp (-(M.ρ * τ)) *
      exp (-(M.Th s - M.Th τ)) + (1 - M.γ) * (M.mr τ * z) ^ (-M.γ) * exp (-(M.ρ * τ)) *
        (exp (-(M.R s - M.R τ)) * c s p)) =
      M.γ * (M.mr τ * z) ^ (1 - M.γ) * exp (-(M.ρ * τ)) * (M.mr τ)⁻¹ +
        (1 - M.γ) * (M.mr τ * z) ^ (-M.γ) * exp (-(M.ρ * τ)) *
          ∫ s in Ioi τ, exp (-(M.R s - M.R τ)) * c s p := by
    rw [integral_add (hThI.const_mul _) (hPVi.const_mul _), integral_const_mul,
      integral_const_mul, M.integral_exp_Th τ]
  have hle := mul_le_mul_of_nonneg_left hPV (mul_nonneg (mul_nonneg hg1.le
    (Real.rpow_nonneg hmz.le (-M.γ))) (exp_pos (-(M.ρ * τ))).le)
  have e : (M.mr τ * z) ^ (1 - M.γ) * (M.mr τ)⁻¹ = M.mr τ ^ (-M.γ) * z ^ (1 - M.γ) := by
    rw [Real.mul_rpow hm.le hz.le, ← rpow_neg_mul_self (γ := M.γ) hm]
    field_simp
  calc M.tailC c (τ, p) ≤ _ := hmono
    _ = _ := hint
    _ = M.γ * exp (-(M.ρ * τ)) * ((M.mr τ * z) ^ (1 - M.γ) * (M.mr τ)⁻¹) +
          (1 - M.γ) * (M.mr τ * z) ^ (-M.γ) * exp (-(M.ρ * τ)) *
            ∫ s in Ioi τ, exp (-(M.R s - M.R τ)) * c s p := by ring
    _ ≤ _ := by rw [e]; nlinarith

/-! ## Integrating over households -/

/-- Resources with complete markets: wealth plus human wealth, `z = a + H_{j(t),r}(t)`. -/
noncomputable def zH (M : Model) (c : ℝ → IState × Path → ℝ) (q : ℝ × (IState × Path)) : ℝ :=
  M.pw c q.1 q.2 + M.Hum (state q.2.1.2 q.1 q.2.2) q.1

lemma measurable_zH (hc : IsPPlan c) : Measurable (M.zH c) :=
  (M.measurable_pw_joint hc.meas).add M.measurable_Hum_pop

lemma zH_adapted (hc : IsPPlan c) {τ : ℝ} (hτ : 0 ≤ τ) (x : IState) {ω ω' : Path} (hn : Nice ω)
    (hn' : Nice ω') (hs : SameHist τ ω ω') : M.zH c (τ, (x, ω)) = M.zH c (τ, (x, ω')) := by
  unfold zH
  simp only
  rw [M.pw_adapted hc hτ x hn hn' hs, state_eq_of_sameHist hs ⟨hτ, le_rfl⟩ x.2]

/-- A function bounded on `E` has an integrable restriction to `E`. -/
lemma integrable_ind_bdd (hE : M.LowSet c β η K2 E) {ν : Measure IState} [IsProbabilityMeasure ν]
    {f : ℝ × (IState × Path) → ℝ} (hfm : Measurable f) {B : ℝ} (hB : ∀ q ∈ E, |f q| ≤ B) :
    Integrable (E.indicator f) (M.pmeasI ν) := by
  refine Integrable.mono' ((M.integrable_exp_pmeasI (ν := ν)).const_mul
    (max B 0 * exp (M.ρ * M.T))) (hfm.indicator hE.meas).aestronglyMeasurable
    (ae_of_all _ fun q => ?_)
  by_cases hq : q ∈ E
  · rw [indicator_of_mem hq, Real.norm_eq_abs]
    have hτ := hE.dates q hq
    have hexp : 1 ≤ exp (M.ρ * M.T) * exp (-(M.ρ * q.1)) := by
      rw [← exp_add]; exact one_le_exp (by nlinarith [M.hρ, hτ.2])
    calc |f q| ≤ max B 0 := le_trans (hB q hq) (le_max_left _ _)
      _ ≤ max B 0 * (exp (M.ρ * M.T) * exp (-(M.ρ * q.1))) :=
          le_mul_of_one_le_right (le_max_right _ _) hexp
      _ = _ := by ring
  · rw [indicator_of_notMem hq, norm_zero]
    exact mul_nonneg (mul_nonneg (le_max_right _ _) (exp_pos _).le) (exp_pos _).le

/-- Lower bound for `z` on a scaling set. -/
lemma zH_ge (htail : M.Tail) (hE : M.LowSet c M.abar η K2 E) {q : ℝ × (IState × Path)}
    (hq : q ∈ E) : η ≤ M.zH c q := by
  have hτ := hE.dates q hq
  have hw := (hE.wealth q hq).1
  have := M.add_Hum_pos htail hτ (state q.2.1.2 q.1 q.2.2) le_rfl
  unfold zH; linarith

lemma zH_le (htail : M.Tail) (hE : M.LowSet c M.abar η K2 E) {q : ℝ × (IState × Path)}
    (hq : q ∈ E) : M.zH c q ≤ M.abar + K2 + M.y true * (M.KR / M.rinf) := by
  have hτ := hE.dates q hq
  have hw := (hE.wealth q hq).2
  have h1 := le_trans (Hum_le htail hτ (state q.2.1.2 q.1 q.2.2))
    (mul_le_mul_of_nonneg_left (M.pvUnitM_le htail hτ) (M.y_nonneg true))
  unfold zH; linarith

/-- The lower bound on the propensity on `[0, T]`. -/
noncomputable def mmin (M : Model) : ℝ := M.thInf * exp (-((M.Lth + M.thInf) * M.T))

lemma mmin_pos (M : Model) : 0 < M.mmin := mul_pos M.thInf_pos (exp_pos _)

/-- **The value of the future on `E` is at most that with complete markets** (`γ < 1`):
`E ∫_E ∫_τ^∞ e^{-ρs} c^{1-γ} ≤ E ∫_E e^{-ρτ} m_r^{-γ} (a + H)^{1-γ}`. -/
theorem tail_cm (htail : M.Tail) (hγ1 : M.γ < 1) {ν : Measure IState} [IsProbabilityMeasure ν]
    (hE : M.LowSet c M.abar η K2 E) (hc : IsPPlan c) (hf : M.PFeasI ν c) :
    ∫ q, E.indicator (M.tailC c) q ∂(M.pmeasI ν) ≤
      ∫ q, E.indicator (fun q => exp (-(M.ρ * q.1)) * (M.mr q.1 ^ (-M.γ) *
        M.zH c q ^ (1 - M.γ))) q ∂(M.pmeasI ν) := by
  have hg1 : 0 < 1 - M.γ := by linarith
  have hmm := M.mmin_pos
  have hzm := measurable_zH (M := M) hc
  have hmr : Measurable fun q : ℝ × (IState × Path) => M.mr q.1 :=
    M.measurable_mr.comp measurable_fst
  have hpw := M.measurable_pw_joint hc.meas
  obtain ⟨zmax, hzmax⟩ : ∃ zmax, zmax = M.abar + K2 + M.y true * (M.KR / M.rinf) := ⟨_, rfl⟩
  have hY : 0 ≤ M.y true * (M.KR / M.rinf) :=
    mul_nonneg (M.y_nonneg true) (div_nonneg (exp_pos _).le M.hrinf.le)
  -- bounds on `E`
  have hbm : ∀ q ∈ E, M.mmin ≤ M.mr q.1 := fun q hq => M.mr_ge htail (hE.dates q hq)
  have hbz : ∀ q ∈ E, η ≤ M.zH c q ∧ M.zH c q ≤ zmax := fun q hq =>
    ⟨zH_ge htail hE hq, hzmax ▸ zH_le htail hE hq⟩
  have hmz_le : ∀ q ∈ E, (M.mr q.1 * M.zH c q) ^ (-M.γ) ≤ (M.mmin * η) ^ (-M.γ) := by
    intro q hq
    exact Real.rpow_le_rpow_of_nonpos (mul_pos hmm hE.pos)
      (mul_le_mul (hbm q hq) (hbz q hq).1 hE.pos.le (mr_pos htail (hE.dates q hq)).le)
      (by linarith [M.hγ])
  -- the weight of the Markov step
  obtain ⟨G, hG⟩ : ∃ G : ℝ × (IState × Path) → ℝ, G = E.indicator fun q =>
      (1 - M.γ) * exp (-(M.ρ * q.1)) * (M.mr q.1 * M.zH c q) ^ (-M.γ) := ⟨_, rfl⟩
  have hGfun_m : Measurable fun q : ℝ × (IState × Path) =>
      (1 - M.γ) * exp (-(M.ρ * q.1)) * (M.mr q.1 * M.zH c q) ^ (-M.γ) :=
    (measurable_const.mul (measurable_fst.const_mul M.ρ).neg.exp).mul ((hmr.mul hzm).pow_const _)
  have hGm : Measurable G := by rw [hG]; exact hGfun_m.indicator hE.meas
  have hGb : ∀ q, |G q| ≤ (1 - M.γ) * (M.mmin * η) ^ (-M.γ) := by
    intro q
    rw [hG]
    by_cases hq : q ∈ E
    · rw [indicator_of_mem hq]
      have hτ := hE.dates q hq
      have hc1 : exp (-(M.ρ * q.1)) ≤ 1 := exp_le_one_iff.mpr (by nlinarith [M.hρ, hτ.1])
      have h0 : 0 ≤ (M.mr q.1 * M.zH c q) ^ (-M.γ) := Real.rpow_nonneg
        (mul_pos (mr_pos htail hτ) (lt_of_lt_of_le hE.pos (hbz q hq).1)).le _
      rw [abs_of_nonneg (by positivity)]
      calc (1 - M.γ) * exp (-(M.ρ * q.1)) * (M.mr q.1 * M.zH c q) ^ (-M.γ)
          ≤ (1 - M.γ) * 1 * (M.mmin * η) ^ (-M.γ) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hc1 hg1.le) (hmz_le q hq) h0 (by positivity)
        _ = _ := by ring
    · rw [indicator_of_notMem hq, abs_zero]
      exact mul_nonneg hg1.le (Real.rpow_nonneg (mul_pos hmm hE.pos).le _)
  have hG0 : ∀ q, q.1 ∉ Icc 0 M.T → G q = 0 := fun q hq => by
    rw [hG, indicator_of_notMem]; exact fun h => hq (hE.dates q h)
  have hGad : ∀ τ, 0 ≤ τ → ∀ x ω ω', Nice ω → Nice ω' → SameHist τ ω ω' →
      G (τ, (x, ω)) = G (τ, (x, ω')) := by
    intro τ hτ x ω ω' hn hn' hs
    rw [hG]
    by_cases hq : (τ, (x, ω)) ∈ E
    · have hq' := (hE.adapted τ hτ x ω ω' hn hn' hs).mp hq
      rw [indicator_of_mem hq, indicator_of_mem hq']
      simp only
      rw [zH_adapted hc hτ x hn hn' hs]
    · have hq' : (τ, (x, ω')) ∉ E := fun h => hq ((hE.adapted τ hτ x ω ω' hn hn' hs).mpr h)
      rw [indicator_of_notMem hq, indicator_of_notMem hq']
  have hmk := integral_markov htail (ν := ν) hGm hGb hG0 hGad
  -- integrability of the pieces
  obtain ⟨Am, hAm⟩ : ∃ Am : ℝ × (IState × Path) → ℝ, Am = fun q =>
      exp (-(M.ρ * q.1)) * (M.mr q.1 ^ (-M.γ) * M.zH c q ^ (1 - M.γ)) := ⟨_, rfl⟩
  have hAmm : Measurable Am := by
    rw [hAm]; exact (measurable_fst.const_mul M.ρ).neg.exp.mul ((hmr.pow_const _).mul
      (hzm.pow_const _))
  have hAb : ∀ q ∈ E, |Am q| ≤ M.mmin ^ (-M.γ) * zmax ^ (1 - M.γ) := by
    intro q hq
    have hτ := hE.dates q hq
    have hm := mr_pos htail hτ
    have hz := lt_of_lt_of_le hE.pos (hbz q hq).1
    have hc1 : exp (-(M.ρ * q.1)) ≤ 1 := exp_le_one_iff.mpr (by nlinarith [M.hρ, hτ.1])
    have h1 : M.mr q.1 ^ (-M.γ) ≤ M.mmin ^ (-M.γ) :=
      Real.rpow_le_rpow_of_nonpos hmm (hbm q hq) (by linarith [M.hγ])
    have h2 : M.zH c q ^ (1 - M.γ) ≤ zmax ^ (1 - M.γ) :=
      Real.rpow_le_rpow hz.le (hbz q hq).2 hg1.le
    rw [hAm, abs_of_nonneg (by positivity)]
    calc exp (-(M.ρ * q.1)) * (M.mr q.1 ^ (-M.γ) * M.zH c q ^ (1 - M.γ))
        ≤ 1 * (M.mmin ^ (-M.γ) * zmax ^ (1 - M.γ)) :=
          mul_le_mul hc1 (mul_le_mul h1 h2 (Real.rpow_nonneg hz.le _)
            (Real.rpow_nonneg hmm.le _)) (by positivity) zero_le_one
      _ = _ := one_mul _
  have hAi := integrable_ind_bdd hE (ν := ν) hAmm hAb
  obtain ⟨g, hg⟩ : ∃ g : ℝ × (IState × Path) → ℝ, g = fun q =>
      (1 - M.γ) * exp (-(M.ρ * q.1)) * (M.mr q.1 * M.zH c q) ^ (-M.γ) := ⟨_, rfl⟩
  have hGg : G = E.indicator g := by rw [hG, hg]
  have hgm : Measurable g := by rw [hg]; exact hGfun_m
  have hgb : ∀ q ∈ E, |g q| ≤ (1 - M.γ) * (M.mmin * η) ^ (-M.γ) := fun q hq => by
    have := hGb q; rwa [hGg, indicator_of_mem hq] at this
  have hind : ∀ f : ℝ × (IState × Path) → ℝ, (fun q => G q * f q) = E.indicator (fun q => g q * f q) := by
    intro f; funext q; rw [hGg]
    by_cases hq : q ∈ E
    · simp only [indicator_of_mem hq]
    · simp only [indicator_of_notMem hq, zero_mul]
  have hGpw : Integrable (fun q => G q * M.pw c q.1 q.2) (M.pmeasI ν) := by
    rw [hind (fun q => M.pw c q.1 q.2)]
    have hm' : Measurable fun q : ℝ × (IState × Path) => g q * M.pw c q.1 q.2 := hgm.mul hpw
    refine integrable_ind_bdd hE hm' (B := (1 - M.γ) * (M.mmin * η) ^ (-M.γ) * (|M.abar| + K2))
      (fun q hq => ?_)
    rw [abs_mul]
    refine mul_le_mul (hgb q hq) ?_ (abs_nonneg _) (le_trans (abs_nonneg _) (hgb q hq))
    obtain ⟨h1, h2⟩ := hE.wealth q hq
    rw [abs_le]; constructor
    · nlinarith [neg_abs_le M.abar, le_abs_self M.abar, hE.pos]
    · nlinarith [neg_abs_le M.abar, le_abs_self M.abar, hE.pos]
  have hGpv : Integrable (fun q => G q * M.pvInc q.1 q.2) (M.pmeasI ν) := by
    rw [hind (fun q => M.pvInc q.1 q.2)]
    have hm' : Measurable fun q : ℝ × (IState × Path) => g q * M.pvInc q.1 q.2 :=
      hgm.mul M.measurable_pvInc_joint
    refine integrable_ind_bdd hE hm'
      (B := (1 - M.γ) * (M.mmin * η) ^ (-M.γ) * (M.y true * (M.KR / M.rinf))) (fun q hq => ?_)
    have hτ := hE.dates q hq
    rw [abs_mul, abs_of_nonneg (M.pvInc_nonneg _ _)]
    exact mul_le_mul (hgb q hq) (le_trans (pvInc_le htail hτ _) (mul_le_mul_of_nonneg_left
      (M.pvUnitM_le htail hτ) (M.y_nonneg true))) (M.pvInc_nonneg _ _)
      (le_trans (abs_nonneg _) (hgb q hq))
  have hGH : Integrable (fun q => G q * M.Hum (state q.2.1.2 q.1 q.2.2) q.1) (M.pmeasI ν) := by
    rw [hind (fun q => M.Hum (state q.2.1.2 q.1 q.2.2) q.1)]
    have hm' : Measurable fun q : ℝ × (IState × Path) =>
        g q * M.Hum (state q.2.1.2 q.1 q.2.2) q.1 := hgm.mul M.measurable_Hum_pop
    refine integrable_ind_bdd hE hm'
      (B := (1 - M.γ) * (M.mmin * η) ^ (-M.γ) * (M.y true * (M.KR / M.rinf))) (fun q hq => ?_)
    have hτ := hE.dates q hq
    rw [abs_mul, abs_of_nonneg (M.Hum_nonneg _ _)]
    exact mul_le_mul (hgb q hq) (le_trans (Hum_le htail hτ _) (mul_le_mul_of_nonneg_left
      (M.pvUnitM_le htail hτ) (M.y_nonneg true))) (M.Hum_nonneg _ _)
      (le_trans (abs_nonneg _) (hgb q hq))
  have hAγ : Integrable (fun q => M.γ * E.indicator Am q) (M.pmeasI ν) := hAi.const_mul _
  have hRi : Integrable (fun q => M.γ * E.indicator Am q + G q * M.pw c q.1 q.2 +
      G q * M.pvInc q.1 q.2) (M.pmeasI ν) := (hAγ.add hGpw).add hGpv
  -- the pointwise bound
  have hLm : Measurable (E.indicator (M.tailC c)) := (measurable_tailC hc).indicator hE.meas
  have hRm : Measurable fun q => M.γ * E.indicator Am q + G q * M.pw c q.1 q.2 +
      G q * M.pvInc q.1 q.2 :=
    ((measurable_const.mul (hAmm.indicator hE.meas)).add (hGm.mul hpw)).add
      (hGm.mul M.measurable_pvInc_joint)
  have hpt : ∀ᵐ q ∂(M.pmeasI ν), E.indicator (M.tailC c) q ≤
      M.γ * E.indicator Am q + G q * M.pw c q.1 q.2 + G q * M.pvInc q.1 q.2 := by
    rw [pmeasI, Measure.ae_prod_iff_ae_ae (measurableSet_le hLm hRm)]
    refine ae_of_all _ fun τ => ?_
    filter_upwards [hf] with p hp
    show E.indicator (M.tailC c) (τ, p) ≤ M.γ * E.indicator Am (τ, p) +
      G (τ, p) * M.pw c τ p + G (τ, p) * M.pvInc τ p
    by_cases hq : (τ, p) ∈ E
    · have hτ := hE.dates _ hq
      have hz := lt_of_lt_of_le hE.pos (hbz _ hq).1
      have h := tail_cm_path htail hγ1 hτ (fun s => hc.nonneg s p) (fun σ hσ => (hp σ hσ).1)
        (fun σ hσ => (hp σ hσ).2) hz
      rw [hG, indicator_of_mem hq, indicator_of_mem hq, indicator_of_mem hq, hAm]
      simp only
      unfold zH at h ⊢
      linarith
    · rw [hG, indicator_of_notMem hq, indicator_of_notMem hq, indicator_of_notMem hq]
      simp
  have hmono := integral_mono_of_nonneg (ae_of_all _ fun q => indicator_nonneg
    (fun q _ => setIntegral_nonneg measurableSet_Ioi fun s _ => mul_nonneg (exp_pos _).le
      (Real.rpow_nonneg (hc.nonneg _ _) _)) q) hRi hpt
  refine le_trans hmono (le_of_eq ?_)
  have hid : ∀ q, M.γ * E.indicator Am q + G q * M.pw c q.1 q.2 +
      G q * M.Hum (state q.2.1.2 q.1 q.2.2) q.1 = E.indicator Am q := by
    intro q
    rw [hG]
    by_cases hq : q ∈ E
    · simp only [indicator_of_mem hq]
      have hτ := hE.dates q hq
      have hm := mr_pos htail hτ
      have hz := lt_of_lt_of_le hE.pos (hbz q hq).1
      have e : (M.mr q.1 * M.zH c q) ^ (-M.γ) * M.zH c q =
          M.mr q.1 ^ (-M.γ) * M.zH c q ^ (1 - M.γ) := by
        rw [Real.mul_rpow hm.le hz.le, mul_assoc, rpow_neg_mul_self hz]
      have e2 : M.pw c q.1 q.2 + M.Hum (state q.2.1.2 q.1 q.2.2) q.1 = M.zH c q := rfl
      rw [hAm]
      simp only
      linear_combination (1 - M.γ) * exp (-(M.ρ * q.1)) * e +
        (1 - M.γ) * exp (-(M.ρ * q.1)) * (M.mr q.1 * M.zH c q) ^ (-M.γ) * e2
    · simp only [indicator_of_notMem hq]; ring
  have hS1 : Integrable (fun q => M.γ * E.indicator Am q + G q * M.pw c q.1 q.2)
      (M.pmeasI ν) := hAγ.add hGpw
  rw [integral_add hS1 hGpv, hmk, ← integral_add hS1 hGH]
  refine integral_congr_ae (ae_of_all _ fun q => ?_)
  simp only [Pi.add_apply]
  rw [hid q, hAm]

/-! ## Lemma 7 -/

/-- The algebra of the bound: if `c < m b (b/z)^p` with `p = (1-γ)/γ`, then
`m^{-γ} z^{1-γ} < b c^{-γ}`. -/
lemma bd_lt_of_lt {γ m b z c : ℝ} (hγ : 0 < γ) (hm : 0 < m) (hb : 0 < b) (hz : 0 < z)
    (hc : 0 < c) (hlt : c < m * b * (b / z) ^ ((1 - γ) / γ)) :
    m ^ (-γ) * z ^ (1 - γ) < b * c ^ (-γ) := by
  set p := (1 - γ) / γ with hp
  have hbz : 0 < b / z := div_pos hb hz
  have hX : 0 < m * b * (b / z) ^ p := by positivity
  have h1 := Real.rpow_lt_rpow_of_neg hc hlt (by linarith : -γ < 0)
  have e : b * (m * b * (b / z) ^ p) ^ (-γ) = m ^ (-γ) * z ^ (1 - γ) := by
    rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow hm.le hb.le,
      ← Real.rpow_mul hbz.le, Real.div_rpow hb.le hz.le]
    have hpγ : p * -γ = -(1 - γ) := by rw [hp]; field_simp
    rw [hpγ, Real.rpow_neg hz.le, Real.rpow_neg hb.le (1 - γ)]
    have hb1 : b * b ^ (-γ) = b ^ (1 - γ) := by
      rw [show (1 - γ) = 1 + -γ by ring, Real.rpow_add hb, Real.rpow_one]
    have hbne : b ^ (1 - γ) ≠ 0 := (Real.rpow_pos_of_pos hb _).ne'
    have hzne : z ^ (1 - γ) ≠ 0 := (Real.rpow_pos_of_pos hz _).ne'
    calc b * (m ^ (-γ) * b ^ (-γ) * ((b ^ (1 - γ))⁻¹ / (z ^ (1 - γ))⁻¹))
        = m ^ (-γ) * (b * b ^ (-γ)) * z ^ (1 - γ) / b ^ (1 - γ) := by field_simp
      _ = m ^ (-γ) * z ^ (1 - γ) := by rw [hb1]; field_simp
  rw [← e]
  exact mul_lt_mul_of_pos_left h1 hb

/-- Bernoulli: `b - p (z - b) ≤ b (b/z)^p` for `b, z > 0` and `p > 0`. -/
lemma bernoulli_bz {p b z : ℝ} (hp : 0 < p) (hb : 0 < b) (hz : 0 < z) :
    b - p * (z - b) ≤ b * (b / z) ^ p := by
  have h := rpow_neg_tangent (γ := p) (x := 1) (y := z / b) hp one_pos (div_pos hz hb)
  simp only [Real.one_rpow, mul_one] at h
  have e : (z / b) ^ (-p) = (b / z) ^ p := by
    rw [Real.rpow_neg (div_pos hz hb).le, ← Real.inv_rpow (div_pos hz hb).le, inv_div]
  rw [e] at h
  have := mul_le_mul_of_nonneg_left h hb.le
  have e2 : b * (1 + p - p * (z / b)) = b - p * (z - b) := by field_simp; ring
  linarith

/-- **Lemma 7 (consumption with an elasticity of at least one).** With `γ < 1`, `p = (1-γ)/γ`,
for almost every date `t ∈ [0, T]` and almost every household, with `b = a - a̲` and
`z = a + H_{j(t),r}(t)`,
`c ≥ m_r b (b/z)^p ≥ m_r (b - p (H_{j(t),r}(t) - |a̲|))`. -/
theorem lemma7 (htail : M.Tail) {ν : Measure IState} [IsProbabilityMeasure ν] {A0 : ℝ}
    (hsupp : M.Supp ν A0) (hγ1 : M.γ < 1) (hc : IsPPlan c) (hf : M.PFeasI ν c)
    (hJb : M.JI ν c ≠ ⊥) (hopt : M.JI ν c = M.VI ν) :
    ∀ᵐ q ∂(M.pmeasI ν), q.1 ∈ Icc 0 M.T →
      M.mr q.1 * (M.pw c q.1 q.2 - M.abar) *
          ((M.pw c q.1 q.2 - M.abar) / M.zH c q) ^ ((1 - M.γ) / M.γ) ≤ c q.1 q.2 ∧
      M.mr q.1 * ((M.pw c q.1 q.2 - M.abar) - (1 - M.γ) / M.γ *
          (M.Hum (state q.2.1.2 q.1 q.2.2) q.1 - (-M.abar))) ≤ c q.1 q.2 := by
  have hp0 : 0 < (1 - M.γ) / M.γ := div_pos (by linarith) M.hγ
  have hpw := M.measurable_pw_joint hc.meas
  have hzm := measurable_zH (M := M) hc
  have hmr : Measurable fun q : ℝ × (IState × Path) => M.mr q.1 :=
    M.measurable_mr.comp measurable_fst
  obtain ⟨L, hL⟩ : ∃ L : ℝ × (IState × Path) → ℝ, L = fun q => M.mr q.1 *
      (M.pw c q.1 q.2 - M.abar) * ((M.pw c q.1 q.2 - M.abar) / M.zH c q) ^ ((1 - M.γ) / M.γ) :=
    ⟨_, rfl⟩
  have hLm : Measurable L := by
    rw [hL]
    exact (hmr.mul (hpw.sub measurable_const)).mul
      (((hpw.sub measurable_const).div hzm).pow_const _)
  have hLad : ∀ τ, 0 ≤ τ → ∀ x ω ω', Nice ω → Nice ω' → SameHist τ ω ω' →
      L (τ, (x, ω)) = L (τ, (x, ω')) := by
    intro τ hτ x ω ω' hn hn' hs
    rw [hL]
    simp only
    rw [M.pw_adapted hc hτ x hn hn' hs, zH_adapted hc hτ x hn hn' hs]
  have h := lower_ae (β := M.abar) (L := L) htail hc hf hLm hLad (by
    intro η K2 E hE hEbad
    obtain ⟨zmax, hzmax⟩ : ∃ zmax, zmax = M.abar + K2 + M.y true * (M.KR / M.rinf) :=
      ⟨_, rfl⟩
    have hmm := M.mmin_pos
    refine null_of_tail htail hsupp hE hc hf hJb hopt
      (fun s j => (M.dispInc_pos j (M.hr_hi s)).le) le_rfl
      (Bd := fun q => M.mr q.1 ^ (-M.γ) * M.zH c q ^ (1 - M.γ))
      ((hmr.pow_const _).mul (hzm.pow_const _))
      (fun q hq => mul_nonneg (Real.rpow_nonneg (mr_nonneg _) _)
        (Real.rpow_nonneg (le_trans hE.pos.le (zH_ge htail hE hq)) _)) ?_
      (tail_cm htail hγ1 hE hc hf) ?_
    · refine integrable_ind_bdd hE ((measurable_fst.const_mul M.ρ).neg.exp.mul
        ((hmr.pow_const _).mul (hzm.pow_const _))) (B := M.mmin ^ (-M.γ) * zmax ^ (1 - M.γ))
        (fun q hq => ?_)
      have hτ := hE.dates q hq
      have hm := mr_pos htail hτ
      have hz := lt_of_lt_of_le hE.pos (zH_ge htail hE hq)
      have hc1 : exp (-(M.ρ * q.1)) ≤ 1 := exp_le_one_iff.mpr (by nlinarith [M.hρ, hτ.1])
      have h1 : M.mr q.1 ^ (-M.γ) ≤ M.mmin ^ (-M.γ) :=
        Real.rpow_le_rpow_of_nonpos hmm (M.mr_ge htail hτ) (by linarith [M.hγ])
      have h2 : M.zH c q ^ (1 - M.γ) ≤ zmax ^ (1 - M.γ) :=
        Real.rpow_le_rpow hz.le (hzmax ▸ zH_le htail hE hq) (by linarith)
      rw [abs_of_nonneg (by positivity)]
      calc exp (-(M.ρ * q.1)) * (M.mr q.1 ^ (-M.γ) * M.zH c q ^ (1 - M.γ))
          ≤ 1 * (M.mmin ^ (-M.γ) * zmax ^ (1 - M.γ)) :=
            mul_le_mul hc1 (mul_le_mul h1 h2 (Real.rpow_nonneg hz.le _)
              (Real.rpow_nonneg hmm.le _)) (by positivity) zero_le_one
        _ = _ := one_mul _
    · intro q hq hcpos
      have hτ := hE.dates q hq
      have hbad := hEbad q hq
      rw [hL] at hbad
      exact bd_lt_of_lt M.hγ (mr_pos htail hτ) (lt_of_lt_of_le hE.pos (hE.wealth q hq).1)
        (lt_of_lt_of_le hE.pos (zH_ge htail hE hq)) hcpos hbad)
  -- wealth is above the limit almost everywhere
  have hN : ∀ᵐ q ∂(M.pmeasI ν), 0 ≤ q.1 → M.abar ≤ M.pw c q.1 q.2 := by
    have hm : MeasurableSet {q : ℝ × (IState × Path) | 0 ≤ q.1 → M.abar ≤ M.pw c q.1 q.2} := by
      have e : {q : ℝ × (IState × Path) | 0 ≤ q.1 → M.abar ≤ M.pw c q.1 q.2} =
          {q | q.1 < 0} ∪ {q | M.abar ≤ M.pw c q.1 q.2} := by
        ext q
        simp only [mem_ofPred_eq, mem_union]
        constructor
        · intro h
          by_cases h0 : 0 ≤ q.1
          · exact Or.inr (h h0)
          · exact Or.inl (not_le.mp h0)
        · rintro (h | h) h0
          · exact absurd h0 (not_le.mpr h)
          · exact h
      rw [e]
      exact (measurableSet_lt measurable_fst measurable_const).union
        (measurableSet_le measurable_const hpw)
    rw [pmeasI, Measure.ae_prod_iff_ae_ae hm]
    refine ae_of_all _ fun σ => ?_
    filter_upwards [hf] with p hp hσ using (hp σ hσ).2
  filter_upwards [h, hN] with q hq hw hτ
  have hm := mr_pos htail hτ
  have hb0 : 0 ≤ M.pw c q.1 q.2 - M.abar := by linarith [hw hτ.1]
  have hzpos : 0 < M.zH c q := by
    have := M.add_Hum_pos htail hτ (state q.2.1.2 q.1 q.2.2) (hw hτ.1); unfold zH; exact this
  have hHpos : 0 < M.Hum (state q.2.1.2 q.1 q.2.2) q.1 - -M.abar := by
    have := M.add_Hum_pos htail hτ (state q.2.1.2 q.1 q.2.2) le_rfl; linarith
  rcases eq_or_lt_of_le hb0 with hb | hb
  · -- wealth at the limit
    rw [← hb, mul_zero, zero_mul, zero_sub]
    refine ⟨hc.nonneg _ _, le_trans ?_ (hc.nonneg _ _)⟩
    exact mul_nonpos_of_nonneg_of_nonpos hm.le (by nlinarith [mul_pos hp0 hHpos])
  · have h1 := hq hτ hb
    rw [hL] at h1
    simp only at h1
    refine ⟨h1, le_trans ?_ h1⟩
    have hz : M.zH c q - (M.pw c q.1 q.2 - M.abar) =
        M.Hum (state q.2.1.2 q.1 q.2.2) q.1 - -M.abar := by unfold zH; ring
    rw [mul_assoc, ← hz]
    exact mul_le_mul_of_nonneg_left (bernoulli_bz hp0 hb hzpos) hm.le

end Model

end MFG.Household
