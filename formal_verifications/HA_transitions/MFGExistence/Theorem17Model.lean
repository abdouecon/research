import MFGExistence.Theorem17Compare
import MFGExistence.Theorem14Equilibrium
import MFGExistence.Assumption2Facts

/-!
# Theorem 17 (equilibria cannot separate in an ordered way), for the model

With `a̲ = 0`, `γ ≤ 1` and Assumption 2, let `r¹` and `r²` be equilibrium rate paths that coincide
on `[0, t₀]` and satisfy `R²(t₀, t) ≥ R¹(t₀, t)` on `[t₀, T]`. Then `r¹ = r²`.

The proof follows the paper (v13), with the last coincidence date `t₁ ≥ t₀`:

* Lemma 13 replaces the equilibrium rate paths by continuous versions.
* Step 1 (`step1_pop`): at every date `t ≤ t₁`, Proposition 16 makes consumption weakly lower
  under `r²` at every state; with the feedback rules of Proposition 11 (i) and the behavior at the
  limit (`limit_foc`), wealth is weakly higher under `r²` along every path, and clearing makes it
  equal: the economies reach `t₁` with the same distribution, and consumption agrees on `[0, t₁]`.
* Step 2 when `t₁ > 0` (`step2_pos`): at a household with positive wealth at `t₁`, consumption
  just before `t₁` is the same in both economies, so, by continuity of the consumption functions
  (Assumption 2 (a)), `c_j(a, t₁; r²) = c_j(a, t₁; r¹)`, which contradicts the strict
  Proposition 16 at `t₁`.
* Step 2 when `t₁ = 0` (`step2_zero`): aggregate consumption just after `0` is the integral over
  the initial law of `c_j(a, 0; rⁱ)` for households above the limit and of `min(y_j, c_j(0, 0; rⁱ))`
  for households at the limit (`corner_limit`, with the consumption function continuous at the
  limit by part (a) of Assumption 2, the clause v14 adds); it is strictly lower under `r²`, while
  clearing and `r²(0) ≥ r¹(0)` make it weakly higher.
-/

namespace MFG.Household

open MeasureTheory ProbabilityTheory Set Real Filter Topology MFG.Band
open scoped ENNReal

namespace Model

/-! ## Models with the same primitives and returns -/

section SameR

variable {M1 M2 : Model}

lemma t17_pterm_congrR (h : M1.toPrimitives = M2.toPrimitives) (hR : ∀ t, M1.R t = M2.R t)
    (c : ℝ → IState × Path → ℝ) : M1.pterm c = M2.pterm c := by
  funext p
  have hpw := l13_pw_congrR h hR c M1.T p
  unfold pterm
  rw [hpw]
  have hT : M1.T = M2.T := by rw [show M1.T = M1.toPrimitives.T from rfl, h]
  have hF : M1.termF = M2.termF := by
    rw [show M1.termF = M1.toPrimitives.termF from rfl, h]
  rw [hF, hT]

lemma t17_pmeasT_congr (h : M1.toPrimitives = M2.toPrimitives) (ν : Measure IState) :
    M1.pmeasT ν = M2.pmeasT ν := by
  have hT : M1.T = M2.T := by rw [show M1.T = M1.toPrimitives.T from rfl, h]
  unfold pmeasT; rw [st_popP_congr h ν, hT]

lemma t17_Jr_congrR (h : M1.toPrimitives = M2.toPrimitives) (hR : ∀ t, M1.R t = M2.R t)
    (ν : Measure IState) (c : ℝ → IState × Path → ℝ) : M1.Jr ν c = M2.Jr ν c := by
  have hT : M1.T = M2.T := by rw [show M1.T = M1.toPrimitives.T from rfl, h]
  have hρ : M1.ρ = M2.ρ := by rw [show M1.ρ = M1.toPrimitives.ρ from rfl, h]
  have hPP : M1.PPos (M1.pmeasT ν) c ↔ M2.PPos (M2.pmeasT ν) c := by
    have hγ : M1.γ = M2.γ := by rw [show M1.γ = M1.toPrimitives.γ from rfl, h]
    unfold PPos; rw [hγ, t17_pmeasT_congr h ν]
  unfold Jr
  rw [t17_pmeasT_congr h ν, st_popP_congr h ν, t17_pterm_congrR h hR c, st_prun_congr h c, hT, hρ]
  simp only [t17_pmeasT_congr h ν] at hPP
  by_cases hc : M2.PPos (M2.pmeasT ν) c ∧ Integrable (M2.prun c) (M2.pmeasT ν) ∧
      Integrable (M2.pterm c) (M2.popP ν)
  · rw [ite_eq_left hc, ite_eq_left ⟨hPP.mpr hc.1, hc.2⟩]
  · rw [ite_eq_right hc, ite_eq_right (fun h' => hc ⟨hPP.mp h'.1, h'.2⟩)]

lemma t17_pfeas_congrR (h : M1.toPrimitives = M2.toPrimitives) (hR : ∀ t, M1.R t = M2.R t)
    (ν : Measure IState) (c : ℝ → IState × Path → ℝ) : M1.PFeas ν c ↔ M2.PFeas ν c := by
  have hT : M1.T = M2.T := by rw [show M1.T = M1.toPrimitives.T from rfl, h]
  have habar : M1.abar = M2.abar := by rw [show M1.abar = M1.toPrimitives.abar from rfl, h]
  unfold PFeas
  rw [st_popP_congr h ν, hT, habar]
  simp only [l13_pw_congrR h hR]

lemma t17_Vr_congrR (h : M1.toPrimitives = M2.toPrimitives) (hR : ∀ t, M1.R t = M2.R t)
    (ν : Measure IState) : M1.Vr ν = M2.Vr ν := by
  unfold Vr
  simp_rw [t17_pfeas_congrR h hR ν, t17_Jr_congrR h hR ν]

end SameR

/-! ## Consequences of Assumption 2 -/

/-- Under Assumption 2, the consumption function at a fixed wealth level is continuous in time on
`[0, T)`. -/
lemma continuousOn_cfun_time_of_A2 {P : Primitives} (A2 : Assumption2 P) {M : Model}
    (hP : M.toPrimitives.SameEcon P) (hM : M.ContPath) (j : Bool) {b : ℝ} (hb : M.abar < b) :
    ContinuousOn (fun τ => M.cfun j b τ) (Ico 0 M.T) := by
  have h := continuousOn_cfun_of_A2 A2 hP hM j
  have hmap : MapsTo (fun τ : ℝ => ((b, τ) : ℝ × ℝ)) (Ico 0 M.T) M.DomC :=
    fun τ hτ => ⟨hb, hτ⟩
  have hpair : ContinuousOn (fun τ : ℝ => ((b, τ) : ℝ × ℝ)) (Ico 0 M.T) :=
    (continuous_const.prodMk continuous_id).continuousOn
  have h3 := h.comp hpair hmap
  simp only [Function.comp_def] at h3
  exact h3

/-! ## Households at the limit, for the population -/

/-- **`limit_foc` for the population.** For a maximizer of `J_r` under a rate path along which the
consumption function is continuous in time, at almost every date at which a household is at the
limit, `y_j ≤ c_j(b, t)` for every `b > 0`. -/
theorem limit_foc_pop {M : Model} (habar : M.abar = 0) (hγ1 : M.γ ≤ 1) (htail : M.Tail)
    (hcc : ∀ i b, 0 < b → ContinuousOn (fun τ => M.cfun i b τ) (Ico 0 M.T))
    {ν : Measure IState} [IsProbabilityMeasure ν] {A0 : ℝ} (hsupp : M.Supp ν A0)
    {c : ℝ → IState × Path → ℝ} (hc : IsPPlan c) (hf : M.PFeas ν c) (hJb : M.Jr ν c ≠ ⊥)
    (hopt : M.Jr ν c = M.Vr ν) :
    ∀ᵐ p ∂(M.popP ν), ∀ᵐ σ ∂(volume.restrict (Ioo 0 M.T)), M.pw c σ p = 0 → ∀ b, 0 < b →
      M.y (state p.1.2 σ p.2) ≤ M.cfun (state p.1.2 σ p.2) b σ := by
  have hT0 : M.T - 0 = M.T := sub_zero _
  -- consumption is bounded on `[0, T]`
  obtain ⟨d, hdP, hdF, hdV, -, -, -, -, hu, -⟩ := M.lemma19_ii htail hsupp
  have he := hu c hc hf hopt
  have hdB : M.JI ν d ≠ ⊥ := by rw [hdV]; exact M.VI_ne_bot hsupp
  have hcb := st_cons_bound htail hsupp hdP hdF hdB hdV
  set K := max (M.Cbar A0) 0 with hKdef
  have hK0 : 0 ≤ K := le_max_right _ _
  have hTI : M.pmeasT ν = (M.pmeasI ν).restrict (Icc (0:ℝ) M.T ×ˢ univ) := by
    unfold pmeasT pmeasI
    rw [← Measure.restrict_prod_eq_prod_univ, Measure.restrict_restrict measurableSet_Icc,
      inter_eq_left.mpr Icc_subset_Ici_self]
  have hcK : ∀ᵐ q ∂(M.pmeasT ν), c q.1 q.2 ≤ K := by
    have h1 : ∀ᵐ q ∂(M.pmeasT ν), q.1 ∈ Icc 0 M.T → d q.1 q.2 ≤ M.Cbar A0 := by
      rw [hTI]; exact ae_restrict_of_ae hcb
    have h2 : ∀ᵐ q ∂(M.pmeasT ν), q.1 ∈ Icc 0 M.T := by
      rw [hTI]
      exact (ae_restrict_iff' (measurableSet_Icc.prod MeasurableSet.univ)).mpr
        (ae_of_all _ fun q hq => hq.1)
    filter_upwards [h1, h2, he] with q h1 h2 h3
    rw [h3]; exact (h1 h2).trans (le_max_left _ _)
  -- the bound household by household
  have hKm : MeasurableSet {q : ℝ × (IState × Path) | c q.1 q.2 ≤ K} :=
    measurableSet_le hc.meas measurable_const
  have hKhh : ∀ᵐ x ∂ν, ∀ᵐ q ∂(M.meas x.2 (M.T - 0)), sec c x q.1 q.2 ≤ K := by
    unfold pmeasT at hcK
    have h1 := (Measure.ae_prod_iff_ae_ae hKm).mp hcK
    have h2 := (Measure.ae_ae_comm (p := fun σ p => c σ p ≤ K) hKm).mp h1
    have h3 := Measure.ae_ae_of_ae_compProd (μ := ν) (κ := M.initKer)
      (p := fun p : IState × Path => ∀ᵐ σ ∂(volume.restrict (Icc 0 M.T)), c σ p ≤ K) h2
    filter_upwards [h3] with x hx
    have hm : MeasurableSet {q : ℝ × Path | sec c x q.1 q.2 ≤ K} :=
      measurableSet_le (hc.isPlan_sec x).meas measurable_const
    rw [hT0]
    unfold meas
    rw [Measure.ae_prod_iff_ae_ae hm]
    refine (Measure.ae_ae_comm (p := fun σ ω => sec c x σ ω ≤ K) hm).mpr ?_
    exact hx
  -- the claim household by household, with rational levels
  set Q : ℝ → IState × Path → Prop := fun σ p => M.pw c σ p = 0 →
    ∀ q : ℚ, 0 < (q:ℝ) → M.y (state p.1.2 σ p.2) ≤ M.cfunM (state p.1.2 σ p.2) q σ with hQdef
  have hst := measurable_state_q
  have hpw := M.measurable_pw_joint hc.meas
  have hQm : MeasurableSet {r : ℝ × (IState × Path) | Q r.1 r.2} := by
    have e : {r : ℝ × (IState × Path) | Q r.1 r.2} = {r | M.pw c r.1 r.2 = 0}ᶜ ∪
        ⋂ (q : ℚ), {r | 0 < (q:ℝ) → M.y (state r.2.1.2 r.1 r.2.2) ≤
          M.cfunM (state r.2.1.2 r.1 r.2.2) q r.1} := by
      ext r; simp only [hQdef, mem_setOf_eq, mem_union, mem_compl_iff, mem_iInter]; tauto
    rw [e]
    refine (measurableSet_eq_fun hpw measurable_const).compl.union
      (MeasurableSet.iInter fun q => ?_)
    have hy : Measurable fun r : ℝ × (IState × Path) => M.y (state r.2.1.2 r.1 r.2.2) :=
      (measurable_from_top (f := M.y)).comp hst
    have hcf : Measurable fun r : ℝ × (IState × Path) =>
        M.cfunM (state r.2.1.2 r.1 r.2.2) q r.1 :=
      measurable_bool_dep (f := fun b (r : ℝ × (IState × Path)) => M.cfunM b q r.1) hst
        fun b => (M.measurable_cfunM b).comp (measurable_const.prodMk measurable_fst)
    by_cases hq : 0 < (q:ℝ)
    · have e2 : {r : ℝ × (IState × Path) | 0 < (q:ℝ) → M.y (state r.2.1.2 r.1 r.2.2) ≤
          M.cfunM (state r.2.1.2 r.1 r.2.2) q r.1} = {r | M.y (state r.2.1.2 r.1 r.2.2) ≤
          M.cfunM (state r.2.1.2 r.1 r.2.2) q r.1} := by
        ext r; simp only [mem_setOf_eq]; exact ⟨fun h => h hq, fun h _ => h⟩
      rw [e2]; exact measurableSet_le hy hcf
    · have e2 : {r : ℝ × (IState × Path) | 0 < (q:ℝ) → M.y (state r.2.1.2 r.1 r.2.2) ≤
          M.cfunM (state r.2.1.2 r.1 r.2.2) q r.1} = univ := by
        ext r; simp only [mem_setOf_eq, mem_univ, iff_true]; intro h; exact absurd h hq
      rw [e2]; exact MeasurableSet.univ
  have hhh : ∀ᵐ x ∂ν, ∀ᵐ ω ∂(M.initKer x), ∀ᵐ σ ∂(volume.restrict (Ioo 0 M.T)),
      Q σ (x, ω) := by
    filter_upwards [M.opt_household htail hsupp hc hf hJb hopt, hKhh, hsupp] with x hx hxK hxs
    have hx0 : 0 ≤ x.1 := by rw [← habar]; exact hxs.1
    have hlim := M.limit_foc habar hγ1 hcc (t := 0) (a := x.1) (j0 := x.2) ⟨le_rfl, M.hT⟩ hx0
      (hc.isPlan_sec x) hx.1 hx.2 hK0 hxK
    rw [initKer_apply]
    filter_upwards [hlim] with ω hω
    rw [hT0] at hω
    filter_upwards [hω, ae_restrict_mem measurableSet_Ioo] with σ hσ hσI hX q hq
    have hτ : σ ∈ Ico 0 M.T := ⟨hσI.1.le, hσI.2⟩
    have hq' : M.abar < (q:ℝ) := by rw [habar]; exact hq
    have hX' : M.Xp 0 x.1 x.2 (sec c x) σ ω = 0 := hX
    have := hσ hX' q hq
    rw [zero_add] at this
    rw [M.cfunM_eq _ hq' hτ]
    exact this
  have hS : MeasurableSet {p : IState × Path | ∀ᵐ σ ∂(volume.restrict (Ioo 0 M.T)), Q σ p} := by
    have hU : MeasurableSet {r : ℝ × (IState × Path) | ¬ Q r.1 r.2} := hQm.compl
    have hmeas := measurable_measure_prodMk_right (μ := volume.restrict (Ioo 0 M.T)) hU
    have e : {p : IState × Path | ∀ᵐ σ ∂(volume.restrict (Ioo 0 M.T)), Q σ p} =
        (fun p => (volume.restrict (Ioo 0 M.T))
          ((fun σ => (σ, p)) ⁻¹' {r : ℝ × (IState × Path) | ¬ Q r.1 r.2})) ⁻¹' {0} := by
      ext p
      simp only [mem_setOf_eq, mem_preimage, mem_singleton_iff]
      exact ae_iff
    rw [e]; exact hmeas (measurableSet_singleton 0)
  have hpop : ∀ᵐ p ∂(M.popP ν), ∀ᵐ σ ∂(volume.restrict (Ioo 0 M.T)), Q σ p :=
    Measure.ae_compProd_of_ae_ae hS hhh
  filter_upwards [hpop] with p hp
  filter_upwards [hp, ae_restrict_mem measurableSet_Ioo] with σ hσ hσI hX b hb
  by_contra hlt
  push Not at hlt
  obtain ⟨q, hq0, hqb⟩ := exists_rat_btwn hb
  have hq' : M.abar < (q:ℝ) := by rw [habar]; exact hq0
  have hτ : σ ∈ Ico 0 M.T := ⟨hσI.1.le, hσI.2⟩
  have hmono := M.cfun_monotone hτ.1 hτ.2 (state p.1.2 σ p.2) (mem_Ioi.mpr hq')
    (mem_Ioi.mpr (by rw [habar]; exact hb)) hqb.le
  have := hσ hX q hq0
  rw [M.cfunM_eq _ hq' hτ] at this
  linarith

/-! ## Step 2 -/

/-- A property that holds at almost every date of `(t₁ - η, t₁)` holds along a sequence of such
dates converging to `t₁`. -/
lemma exists_seq_left_of_ae {t1 η : ℝ} (hη : 0 < η) {Pr : ℝ → Prop}
    (h : ∀ᵐ σ ∂volume, σ ∈ Ioo (t1 - η) t1 → Pr σ) :
    ∃ σ : ℕ → ℝ, (∀ n, σ n ∈ Ioo (t1 - η) t1 ∧ Pr (σ n)) ∧ Tendsto σ atTop (𝓝 t1) := by
  have hex : ∀ n : ℕ, ∃ x, x ∈ Ioo (max (t1 - η) (t1 - 1 / ((n:ℝ) + 1))) t1 ∧ Pr x := by
    intro n
    set I := Ioo (max (t1 - η) (t1 - 1 / ((n:ℝ) + 1))) t1 with hI
    have hpos : max (t1 - η) (t1 - 1 / ((n:ℝ) + 1)) < t1 := by
      have : (0:ℝ) < 1 / ((n:ℝ) + 1) := by positivity
      exact max_lt (by linarith) (by linarith)
    have hvol : (volume : Measure ℝ) I ≠ 0 := by
      rw [hI, Real.volume_Ioo]; exact (ENNReal.ofReal_pos.mpr (by linarith)).ne'
    have hne : (ae (volume.restrict I)).NeBot :=
      ae_neBot.mpr (fun h0 => hvol (Measure.restrict_eq_zero.mp h0))
    have hall : ∀ᵐ x ∂(volume.restrict I), x ∈ I ∧ Pr x := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae h] with x hx hPr
      exact ⟨hx, hPr ⟨lt_of_le_of_lt (le_max_left _ _) hx.1, hx.2⟩⟩
    obtain ⟨x, hx⟩ := hall.exists
    exact ⟨x, hx⟩
  choose σ hσI hσP using hex
  refine ⟨σ, fun n => ⟨⟨lt_of_le_of_lt (le_max_left _ _) (hσI n).1, (hσI n).2⟩, hσP n⟩, ?_⟩
  have h1 : Tendsto (fun n : ℕ => t1 - 1 / ((n:ℝ) + 1)) atTop (𝓝 t1) := by
    have h2 : Tendsto (fun n : ℕ => 1 / ((n:ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have := h2.const_sub t1
    rwa [sub_zero] at this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le h1 tendsto_const_nhds
    (fun n => (le_max_right _ _).trans (hσI n).1.le) (fun n => (hσI n).2.le)

/-- With the same wealth path on `[0, t₁]` and the same rate path there, the two plans consume
the same at almost every date of `(0, t₁)`. -/
lemma cons_eq_of_wealth_eq {N1 N2 : Model} (hP : N1.toPrimitives = N2.toPrimitives) {t1 : ℝ}
    (ht1 : 0 ≤ t1) (hr : ∀ s ∈ Icc 0 t1, N1.r s = N2.r s) {c1 c2 : ℝ → IState × Path → ℝ}
    {p : IState × Path} (hI1 : IntervalIntegrable (fun s => c1 s p) volume 0 t1)
    (hI2 : IntervalIntegrable (fun s => c2 s p) volume 0 t1)
    (hW : ∀ σ ∈ Icc 0 t1, N1.pw c1 σ p = N2.pw c2 σ p) :
    ∀ᵐ σ ∂volume, σ ∈ Ioo 0 t1 → c1 σ p = c2 σ p := by
  have hy : N2.y = N1.y := by rw [show N2.y = N2.toPrimitives.y from rfl, ← hP]
  have hjsm : Measurable (fun u => state p.1.2 u p.2) := measurable_state_time p.1.2 p.2
  obtain ⟨-, hder1⟩ := N1.wpath_ac p.1.1 hjsm hI1
  obtain ⟨-, hder2⟩ := N2.wpath_ac p.1.1 hjsm hI2
  filter_upwards [hder1, hder2] with σ hd1 hd2 hσ
  have hσu : σ ∈ uIcc 0 t1 := by rw [uIcc_of_le ht1]; exact ⟨hσ.1.le, hσ.2.le⟩
  have h1 := hd1 hσu
  have h2 := hd2 hσu
  have hnear : (N1.wpath p.1.1 (fun u => state p.1.2 u p.2) fun u => c1 u p) =ᶠ[𝓝 σ]
      (N2.wpath p.1.1 (fun u => state p.1.2 u p.2) fun u => c2 u p) := by
    filter_upwards [Ioo_mem_nhds hσ.1 hσ.2] with x hx
    rw [← N1.pw_eq_wpath c1 x p, ← N2.pw_eq_wpath c2 x p]
    exact hW x ⟨hx.1.le, hx.2.le⟩
  have h1' := h1.congr_of_eventuallyEq hnear.symm
  have heq := h1'.unique h2
  simp only [wdrift] at heq
  rw [← N1.pw_eq_wpath c1 σ p, ← N2.pw_eq_wpath c2 σ p, hW σ ⟨hσ.1.le, hσ.2.le⟩,
    hr σ ⟨hσ.1.le, hσ.2.le⟩, hy] at heq
  linarith

/-- **Step 2 of the proof of Theorem 17 when `t₁ > 0`.** If the two economies have the same
wealth paths on `[0, t₁]`, then at a household with positive wealth at `t₁`, consumption just
before `t₁` is the same in both economies, and continuity of the consumption functions gives
`c_j(a, t₁; r²) = c_j(a, t₁; r¹)`, which contradicts the strict Proposition 16 at `t₁`. -/
theorem step2_pos {N1 N2 : Model} (hP : N1.toPrimitives = N2.toPrimitives)
    (habar : N1.abar = 0) (htl1 : N1.Tail) (htl2 : N2.Tail) {ν : Measure IState}
    [IsProbabilityMeasure ν] {A0 : ℝ} (hsupp : N1.Supp ν A0)
    {c1 c2 : ℝ → IState × Path → ℝ}
    (hc1 : IsPPlan c1) (hf1 : N1.PFeas ν c1) (hb1 : N1.Jr ν c1 ≠ ⊥) (ho1 : N1.Jr ν c1 = N1.Vr ν)
    (hc2 : IsPPlan c2) (hf2 : N2.PFeas ν c2) (hb2 : N2.Jr ν c2 ≠ ⊥) (ho2 : N2.Jr ν c2 = N2.Vr ν)
    {B : ℝ} (hB : 0 < B) (hcl1 : ∀ σ ∈ Icc 0 N1.T, N1.aggW ν c1 σ = B)
    {t1 : ℝ} (ht1 : t1 ∈ Ioo 0 N1.T) (hr : ∀ s ∈ Icc 0 t1, N1.r s = N2.r s)
    (hW : ∀ᵐ p ∂(N1.popP ν), ∀ σ ∈ Icc 0 t1, N1.pw c1 σ p = N2.pw c2 σ p)
    (hcont1 : ∀ j, ContinuousOn (fun q : ℝ × ℝ => N1.cfun j q.1 q.2) N1.DomC)
    (hcont2 : ∀ j, ContinuousOn (fun q : ℝ × ℝ => N2.cfun j q.1 q.2) N2.DomC)
    (hstrict : ∀ j a, 0 < a → N2.cfun j a t1 < N1.cfun j a t1) : False := by
  have hT : N2.T = N1.T := by rw [show N2.T = N2.toPrimitives.T from rfl, ← hP]
  have habar2 : N2.abar = 0 := by
    rw [show N2.abar = N2.toPrimitives.abar from rfl, ← hP]; exact habar
  have hpop : N2.popP ν = N1.popP ν := st_popP_congr hP.symm ν
  have hsupp2 : N2.Supp ν A0 := st_Supp_congr hP hsupp
  have ht1c : t1 ∈ Icc 0 N1.T := ⟨ht1.1.le, ht1.2.le⟩
  -- a positive mass of households has positive wealth at `t₁`
  have hfb1 := ae_feedback_path htl1 hsupp hc1 hf1 hb1 ho1
  have hfb2 := ae_feedback_path htl2 hsupp2 hc2 hf2 hb2 ho2
  rw [hpop] at hfb2
  have hf2' : ∀ᵐ p ∂(N1.popP ν), IntervalIntegrable (fun s => c2 s p) volume 0 N2.T ∧
      ∀ σ ∈ Icc 0 N2.T, N2.abar ≤ N2.pw c2 σ p := by
    have := hf2; unfold PFeas at this; rw [hpop] at this; exact this
  have hpos : ¬ ∀ᵐ p ∂(N1.popP ν), N1.pw c1 t1 p ≤ 0 := by
    intro h0
    have hint := N1.integrable_pw_T hsupp hc1 hf1 ht1c
    have hz : ∀ᵐ p ∂(N1.popP ν), N1.pw c1 t1 p = 0 := by
      filter_upwards [h0, hf1] with p hp hp1
      have := hp1.2 t1 ht1c
      rw [habar] at this
      linarith
    have : N1.aggW ν c1 t1 = 0 := by
      unfold aggW
      rw [integral_congr_ae hz]; simp
    rw [hcl1 t1 ht1c] at this
    linarith
  -- a good household with positive wealth at `t₁`
  have hgood : ∀ᵐ p ∂(N1.popP ν), (∀ σ ∈ Icc 0 t1, N1.pw c1 σ p = N2.pw c2 σ p) ∧
      (IntervalIntegrable (fun s => c1 s p) volume 0 N1.T ∧
        ∀ σ ∈ Icc 0 N1.T, N1.abar ≤ N1.pw c1 σ p) ∧
      (IntervalIntegrable (fun s => c2 s p) volume 0 N2.T ∧
        ∀ σ ∈ Icc 0 N2.T, N2.abar ≤ N2.pw c2 σ p) ∧
      (∀ᵐ σ ∂(volume.restrict (Icc 0 N1.T)), σ ∈ Ioo 0 N1.T → N1.abar < N1.pw c1 σ p →
        c1 σ p = N1.cfunM (state p.1.2 σ p.2) (N1.pw c1 σ p) σ) ∧
      (∀ᵐ σ ∂(volume.restrict (Icc 0 N2.T)), σ ∈ Ioo 0 N2.T → N2.abar < N2.pw c2 σ p →
        c2 σ p = N2.cfunM (state p.1.2 σ p.2) (N2.pw c2 σ p) σ) ∧
      Nice p.2 ∧ (∀ k : ℕ, jt (k + 1) p.2 ≠ t1) := by
    filter_upwards [hW, hf1, hf2', hfb1, hfb2, N1.lk_ae_nice ν,
      l13_ae_no_switch_at (M := N1) (ν := ν) t1] with p h1 h2 h3 h4 h5 h6 h7
    exact ⟨h1, h2, h3, h4, h5, h6, h7⟩
  obtain ⟨p, ⟨hpW, hp1, hp2, hpf1, hpf2, hpn, hpns⟩, hpX⟩ :
      ∃ p, ((∀ σ ∈ Icc 0 t1, N1.pw c1 σ p = N2.pw c2 σ p) ∧
      (IntervalIntegrable (fun s => c1 s p) volume 0 N1.T ∧
        ∀ σ ∈ Icc 0 N1.T, N1.abar ≤ N1.pw c1 σ p) ∧
      (IntervalIntegrable (fun s => c2 s p) volume 0 N2.T ∧
        ∀ σ ∈ Icc 0 N2.T, N2.abar ≤ N2.pw c2 σ p) ∧
      (∀ᵐ σ ∂(volume.restrict (Icc 0 N1.T)), σ ∈ Ioo 0 N1.T → N1.abar < N1.pw c1 σ p →
        c1 σ p = N1.cfunM (state p.1.2 σ p.2) (N1.pw c1 σ p) σ) ∧
      (∀ᵐ σ ∂(volume.restrict (Icc 0 N2.T)), σ ∈ Ioo 0 N2.T → N2.abar < N2.pw c2 σ p →
        c2 σ p = N2.cfunM (state p.1.2 σ p.2) (N2.pw c2 σ p) σ) ∧
      Nice p.2 ∧ (∀ k : ℕ, jt (k + 1) p.2 ≠ t1)) ∧ 0 < N1.pw c1 t1 p := by
    by_contra hcon
    push Not at hcon
    apply hpos
    filter_upwards [hgood] with p hp
    exact hcon p hp
  rw [hT] at hp2 hpf2
  -- the date `t₁` and the state there
  set a := N1.pw c1 t1 p with hadef
  set j := state p.1.2 t1 p.2 with hjdef
  obtain ⟨δ, hδ, hδns⟩ := l13_no_switch_near hpn ht1.1 hpns
  have hI1 : IntervalIntegrable (fun s => c1 s p) volume 0 t1 := hp1.1.mono_set (by
    rw [uIcc_of_le ht1.1.le, uIcc_of_le (ht1.1.le.trans ht1.2.le)]
    exact Icc_subset_Icc le_rfl ht1.2.le)
  have hI2 : IntervalIntegrable (fun s => c2 s p) volume 0 t1 := hp2.1.mono_set (by
    rw [uIcc_of_le ht1.1.le, uIcc_of_le (ht1.1.le.trans ht1.2.le)]
    exact Icc_subset_Icc le_rfl ht1.2.le)
  have hX1c : ContinuousOn (fun s => N1.pw c1 s p) (Icc 0 t1) := by
    have := (N1.wpath_ac p.1.1 (measurable_state_time p.1.2 p.2) hI1).1.continuousOn
    rw [uIcc_of_le ht1.1.le] at this
    exact this.congr fun s _ => N1.pw_eq_wpath c1 s p
  -- wealth stays positive just before `t₁`
  obtain ⟨η1, hη1, hη1t, hη1X⟩ : ∃ η > 0, η ≤ t1 ∧ ∀ σ ∈ Icc (t1 - η) t1, 0 < N1.pw c1 σ p := by
    have hcw := (hX1c t1 ⟨ht1.1.le, le_rfl⟩)
    rw [Metric.continuousWithinAt_iff] at hcw
    obtain ⟨ε, hε, hεX⟩ := hcw (a / 2) (by have : 0 < a := hpX; linarith)
    refine ⟨min (ε / 2) t1, lt_min (by linarith) ht1.1, min_le_right _ _, fun σ hσ => ?_⟩
    have hσ0 : 0 ≤ σ := by linarith [hσ.1, min_le_right (ε / 2) t1]
    have hd : dist σ t1 < ε := by
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hσ.1, hσ.2, min_le_left (ε / 2) t1]
    have := hεX ⟨hσ0, hσ.2⟩ hd
    rw [Real.dist_eq, abs_lt] at this
    have : 0 < a := hpX
    linarith [this]
  set η := min η1 δ with hηdef
  have hη : 0 < η := lt_min hη1 hδ
  have hηη1 : η ≤ η1 := min_le_left _ _
  have hηδ : η ≤ δ := min_le_right _ _
  -- consumption is the same, and given by the feedback rules, just before `t₁`
  have hceq := cons_eq_of_wealth_eq hP ht1.1.le hr hI1 hI2 hpW
  have hfb1' := (ae_restrict_iff' measurableSet_Icc).mp hpf1
  have hfb2' := (ae_restrict_iff' measurableSet_Icc).mp hpf2
  have hprop : ∀ᵐ σ ∂volume, σ ∈ Ioo (t1 - η) t1 →
      N1.cfun j (N1.pw c1 σ p) σ = N2.cfun j (N1.pw c1 σ p) σ := by
    filter_upwards [hceq, hfb1', hfb2'] with σ h1 h2 h3 hσ
    have hσI : σ ∈ Ioo 0 t1 := ⟨by linarith [hσ.1], hσ.2⟩
    have hσT : σ ∈ Ioo 0 N1.T := ⟨hσI.1, hσI.2.trans ht1.2⟩
    have hσTc : σ ∈ Icc 0 N1.T := ⟨hσT.1.le, hσT.2.le⟩
    have hXpos : 0 < N1.pw c1 σ p := hη1X σ ⟨by linarith [hσ.1], hσ.2.le⟩
    have hst : state p.1.2 σ p.2 = j := by
      have hn := hδns σ (by rw [abs_lt]; constructor <;> linarith [hσ.1, hσ.2])
      simp only [hjdef, state, hn]
    have hX2 : N2.pw c2 σ p = N1.pw c1 σ p := (hpW σ ⟨hσI.1.le, hσI.2.le⟩).symm
    have hσI1 : σ ∈ Ico 0 N1.T := ⟨hσT.1.le, hσT.2⟩
    have hσI2 : σ ∈ Ico 0 N2.T := by rw [hT]; exact hσI1
    have e1 := h2 hσTc hσT (by rw [habar]; exact hXpos)
    have e2 := h3 hσTc hσT (by rw [habar2, hX2]; exact hXpos)
    rw [hst, N1.cfunM_eq j (by rw [habar]; exact hXpos) hσI1] at e1
    rw [hst, hX2, N2.cfunM_eq j (by rw [habar2]; exact hXpos) hσI2] at e2
    rw [← e1, ← e2]
    exact h1 hσI
  obtain ⟨σs, hσs, hσlim⟩ := exists_seq_left_of_ae hη hprop
  -- pass to the limit with the continuity of the consumption functions
  have hapos : 0 < a := hpX
  have hσs0 : ∀ n, σs n ∈ Icc 0 t1 := fun n => ⟨by linarith [(hσs n).1.1], (hσs n).1.2.le⟩
  have hXlim : Tendsto (fun n => N1.pw c1 (σs n) p) atTop (𝓝 a) := by
    have hcw := (hX1c t1 ⟨ht1.1.le, le_rfl⟩).tendsto
    exact hcw.comp (tendsto_nhdsWithin_iff.mpr ⟨hσlim, Eventually.of_forall hσs0⟩)
  have hqlim : Tendsto (fun n => ((N1.pw c1 (σs n) p, σs n) : ℝ × ℝ)) atTop (𝓝 (a, t1)) :=
    hXlim.prodMk_nhds hσlim
  have hmem1 : ∀ n, ((N1.pw c1 (σs n) p, σs n) : ℝ × ℝ) ∈ N1.DomC := fun n =>
    ⟨by rw [habar]; exact hη1X (σs n) ⟨by linarith [(hσs n).1.1], (hσs n).1.2.le⟩,
      (hσs0 n).1, (hσs n).1.2.trans ht1.2⟩
  have hmem2 : ∀ n, ((N1.pw c1 (σs n) p, σs n) : ℝ × ℝ) ∈ N2.DomC := fun n => by
    have h := hmem1 n
    refine ⟨?_, h.2.1, ?_⟩
    · change N2.abar < _; rw [habar2]; have := h.1; change N1.abar < _ at this
      rwa [habar] at this
    · change σs n < N2.T; rw [hT]; exact h.2.2
  have ha1 : ((a, t1) : ℝ × ℝ) ∈ N1.DomC := ⟨by rw [habar]; exact hapos, ht1.1.le, ht1.2⟩
  have ha2 : ((a, t1) : ℝ × ℝ) ∈ N2.DomC := by
    refine ⟨?_, ht1.1.le, ?_⟩
    · change N2.abar < a; rw [habar2]; exact hapos
    · change t1 < N2.T; rw [hT]; exact ht1.2
  have hqw1 : Tendsto (fun n => ((N1.pw c1 (σs n) p, σs n) : ℝ × ℝ)) atTop (𝓝[N1.DomC] (a, t1)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hqlim, Eventually.of_forall hmem1⟩
  have hqw2 : Tendsto (fun n => ((N1.pw c1 (σs n) p, σs n) : ℝ × ℝ)) atTop (𝓝[N2.DomC] (a, t1)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hqlim, Eventually.of_forall hmem2⟩
  have hl1 := ((hcont1 j) (a, t1) ha1).tendsto.comp hqw1
  have hl2 := ((hcont2 j) (a, t1) ha2).tendsto.comp hqw2
  simp only [Function.comp_def] at hl1 hl2
  have heq : N1.cfun j a t1 = N2.cfun j a t1 := by
    refine tendsto_nhds_unique hl1 ?_
    exact hl2.congr fun n => ((hσs n).2).symm
  exact absurd heq (ne_of_gt (hstrict j a hapos))

/-- A property that holds at almost every date of `(0, η)` holds along a sequence of such dates
converging to `0` from the right. -/
lemma exists_seq_right_of_ae {η : ℝ} (hη : 0 < η) {Pr : ℝ → Prop}
    (h : ∀ᵐ σ ∂volume, σ ∈ Ioo 0 η → Pr σ) :
    ∃ σ : ℕ → ℝ, (∀ n, σ n ∈ Ioo 0 η ∧ Pr (σ n)) ∧ Tendsto σ atTop (𝓝[>] 0) := by
  have hex : ∀ n : ℕ, ∃ x, x ∈ Ioo 0 (min η (1 / ((n:ℝ) + 1))) ∧ Pr x := by
    intro n
    set I := Ioo 0 (min η (1 / ((n:ℝ) + 1))) with hI
    have hpos : 0 < min η (1 / ((n:ℝ) + 1)) := lt_min hη (by positivity)
    have hvol : (volume : Measure ℝ) I ≠ 0 := by
      rw [hI, Real.volume_Ioo]; exact (ENNReal.ofReal_pos.mpr (by linarith)).ne'
    have hne : (ae (volume.restrict I)).NeBot :=
      ae_neBot.mpr (fun h0 => hvol (Measure.restrict_eq_zero.mp h0))
    have hall : ∀ᵐ x ∂(volume.restrict I), x ∈ I ∧ Pr x := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae h] with x hx hPr
      exact ⟨hx, hPr ⟨hx.1, lt_of_lt_of_le hx.2 (min_le_left _ _)⟩⟩
    obtain ⟨x, hx⟩ := hall.exists
    exact ⟨x, hx⟩
  choose σ hσI hσP using hex
  refine ⟨σ, fun n => ⟨⟨(hσI n).1, lt_of_lt_of_le (hσI n).2 (min_le_left _ _)⟩, hσP n⟩, ?_⟩
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n => (hσI n).1⟩
  have h2 : Tendsto (fun n : ℕ => 1 / ((n:ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2
    (fun n => (hσI n).1.le) (fun n => (hσI n).2.le.trans (min_le_right _ _))

/-- **Consumption right after date `0` of a household that starts at the limit.** Let `W` be
its wealth and `cs` its consumption on `[0, δ]`, without an income switch (state `j`): `W` starts
at `0`, stays nonnegative, moves by `r W + y_j - cs`, consumption follows the feedback rule above
the limit, and at almost every date at the limit `y_j ≤ c_j(b, t)` for every `b > 0`
(`limit_foc`). If `c_j(a, t) → L` as `(a, t) → (0, 0)` above the limit, then the consumption the
feedback rule and the limit prescribe, `c_j(W(t), t)` above the limit and `y_j` at it, tends to
`min(y_j, L)` as `t → 0⁺`: the household leaves the limit at once if `L < y_j`, stays at it if
`L > y_j`, and both give `y_j` if `L = y_j`. -/
lemma corner_limit (M : Model) (habar : M.abar = 0) {j : Bool} {W cs : ℝ → ℝ} {L δ : ℝ}
    (hδ : 0 < δ) (hδT : δ < M.T) (hW0 : W 0 = 0) (hWnn : ∀ σ ∈ Icc 0 δ, 0 ≤ W σ)
    (hWc : ContinuousOn W (Icc 0 δ))
    (hftc : ∀ σ2 σ1, 0 ≤ σ2 → σ2 ≤ σ1 → σ1 ≤ δ →
      IntervalIntegrable (fun s => M.r s * W s + M.y j - cs s) volume σ2 σ1 ∧
      W σ1 - W σ2 = ∫ s in σ2..σ1, (M.r s * W s + M.y j - cs s))
    (hfeed : ∀ᵐ σ ∂volume, σ ∈ Ioo 0 δ → 0 < W σ → cs σ = M.cfun j (W σ) σ)
    (hfoc : ∀ᵐ σ ∂volume, σ ∈ Ioo 0 δ → W σ = 0 → ∀ b, 0 < b → M.y j ≤ M.cfun j b σ)
    (hL : Tendsto (fun q : ℝ × ℝ => M.cfun j q.1 q.2) (𝓝[M.DomC] (0, 0)) (𝓝 L)) :
    Tendsto (fun σ => if 0 < W σ then M.cfun j (W σ) σ else M.y j) (𝓝[>] 0)
      (𝓝 (min (M.y j) L)) := by
  -- consumption near the corner
  have hball : ∀ U : Set ℝ, U ∈ 𝓝 L → ∃ ε > 0, ∀ x s, 0 < x → 0 ≤ s → s < M.T → x < ε →
      s < ε → M.cfun j x s ∈ U := by
    intro U hU
    have h1 := hL hU
    rw [Filter.mem_map, Metric.mem_nhdsWithin_iff] at h1
    obtain ⟨ε, hε, hsub⟩ := h1
    refine ⟨ε, hε, fun x s hx hs0 hsT hxε hsε => ?_⟩
    have hmem : ((x, s) : ℝ × ℝ) ∈ Metric.ball ((0 : ℝ), (0 : ℝ)) ε ∩ M.DomC := by
      refine ⟨?_, ?_⟩
      · rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero,
          abs_of_pos hx, abs_of_nonneg hs0]
        exact max_lt hxε hsε
      · exact ⟨show M.abar < x by rw [habar]; exact hx, hs0, hsT⟩
    have h2 : ((x, s) : ℝ × ℝ) ∈ (fun q : ℝ × ℝ => M.cfun j q.1 q.2) ⁻¹' U := hsub hmem
    exact h2
  -- wealth is small near date `0`
  have hW0c : ∀ ε > 0, ∃ σ0 > 0, σ0 ≤ δ ∧ ∀ σ ∈ Icc 0 σ0, W σ < ε := by
    intro ε hε
    have hcw := hWc 0 ⟨le_rfl, hδ.le⟩
    rw [Metric.continuousWithinAt_iff] at hcw
    obtain ⟨η, hη, hηW⟩ := hcw ε hε
    refine ⟨min (η / 2) δ, lt_min (by linarith) hδ, min_le_right _ _, fun σ hσ => ?_⟩
    have hσδ : σ ∈ Icc 0 δ := ⟨hσ.1, hσ.2.trans (min_le_right _ _)⟩
    have hd : dist σ 0 < η := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hσ.1]
      linarith [hσ.2, min_le_left (η / 2) δ]
    have := hηW hσδ hd
    rw [Real.dist_eq, hW0, sub_zero, abs_lt] at this
    exact this.2
  have hrh := M.rhat_nonneg
  -- `W` tends to `0`
  have hWlim : Tendsto W (𝓝[>] 0) (𝓝 0) := by
    have h1 := (hWc 0 ⟨le_rfl, hδ.le⟩).tendsto
    rw [hW0] at h1
    refine h1.mono_left (nhdsWithin_le_iff.mpr ?_)
    filter_upwards [Ioo_mem_nhdsGT hδ] with s hs using ⟨hs.1.le, hs.2.le⟩
  -- the integral of a function bounded below (above) on an interval
  have hlow : ∀ σ2 σ1 (k : ℝ), 0 ≤ σ2 → σ2 ≤ σ1 → σ1 ≤ δ →
      (∀ᵐ u ∂volume, u ∈ Ioo σ2 σ1 → k ≤ M.r u * W u + M.y j - cs u) →
      k * (σ1 - σ2) ≤ W σ1 - W σ2 := by
    intro σ2 σ1 k h0 h21 h1 hk
    obtain ⟨hII, heq⟩ := hftc σ2 σ1 h0 h21 h1
    rw [heq]
    have hle : ∫ _ in σ2..σ1, k ≤ ∫ u in σ2..σ1, (M.r u * W u + M.y j - cs u) := by
      refine intervalIntegral.integral_mono_ae_restrict h21 intervalIntegrable_const hII ?_
      rw [EventuallyLE, ← Measure.restrict_congr_set Ioo_ae_eq_Icc,
        ae_restrict_iff' measurableSet_Ioo]
      exact hk
    rw [intervalIntegral.integral_const, smul_eq_mul] at hle
    linarith
  have hupp : ∀ σ2 σ1 (k : ℝ), 0 ≤ σ2 → σ2 ≤ σ1 → σ1 ≤ δ →
      (∀ᵐ u ∂volume, u ∈ Ioo σ2 σ1 → M.r u * W u + M.y j - cs u ≤ k) →
      W σ1 - W σ2 ≤ k * (σ1 - σ2) := by
    intro σ2 σ1 k h0 h21 h1 hk
    obtain ⟨hII, heq⟩ := hftc σ2 σ1 h0 h21 h1
    rw [heq]
    have hle : ∫ u in σ2..σ1, (M.r u * W u + M.y j - cs u) ≤ ∫ _ in σ2..σ1, k := by
      refine intervalIntegral.integral_mono_ae_restrict h21 hII intervalIntegrable_const ?_
      rw [EventuallyLE, ← Measure.restrict_congr_set Ioo_ae_eq_Icc,
        ae_restrict_iff' measurableSet_Ioo]
      exact hk
    rw [intervalIntegral.integral_const, smul_eq_mul] at hle
    linarith
  -- `r W` is small where `W` is small
  have hrW : ∀ (u k : ℝ), 0 < k → 0 ≤ W u → W u * (2 * M.rhat + 2) < k →
      -(k / 2) ≤ M.r u * W u ∧ M.r u * W u ≤ k / 2 := by
    intro u k hk hW hWk
    have h3 := abs_le.mp (M.abs_r_le u)
    constructor <;> nlinarith
  rcases lt_trichotomy L (M.y j) with hLy | hLy | hLy
  · -- `L < y_j`: the household leaves the limit at once
    set κ := (M.y j - L) / 2 with hκ
    have hκ0 : 0 < κ := by rw [hκ]; linarith
    obtain ⟨ε, hε, hεP⟩ := hball (Iio (M.y j - κ)) (Iio_mem_nhds (by rw [hκ]; linarith))
    obtain ⟨σ0, hσ0, hσ0δ, hWs⟩ := hW0c (min ε (κ / (2 * M.rhat + 2)))
      (lt_min hε (by positivity))
    set σ1 := min σ0 (ε / 2) with hσ1
    have hσ1pos : 0 < σ1 := lt_min hσ0 (by linarith)
    have hσ1σ0 : σ1 ≤ σ0 := min_le_left _ _
    have hσ1ε : σ1 < ε := lt_of_le_of_lt (min_le_right _ _) (by linarith)
    have hD : ∀ᵐ u ∂volume, u ∈ Ioo 0 σ1 → κ / 2 ≤ M.r u * W u + M.y j - cs u := by
      filter_upwards [hfeed, hfoc] with u h1 h2 hu
      have huδ : u ∈ Ioo 0 δ := ⟨hu.1, lt_of_lt_of_le hu.2 (hσ1σ0.trans hσ0δ)⟩
      have huT : u < M.T := huδ.2.trans hδT
      have huε : u < ε := hu.2.trans hσ1ε
      have hWu := hWs u ⟨hu.1.le, hu.2.le.trans hσ1σ0⟩
      have hWpos : 0 < W u := by
        rcases (hWnn u ⟨hu.1.le, huδ.2.le⟩).lt_or_eq with h | h
        · exact h
        · exfalso
          have hb := h2 huδ h.symm (ε / 2) (by linarith)
          have hc := hεP (ε / 2) u (by linarith) hu.1.le huT (by linarith) huε
          simp only [mem_Iio] at hc
          linarith
      have hc := hεP (W u) u hWpos hu.1.le huT (lt_of_lt_of_le hWu (min_le_left _ _)) huε
      simp only [mem_Iio] at hc
      have hk := (hrW u κ hκ0 hWpos.le (by
        have := lt_of_lt_of_le hWu (min_le_right _ _)
        rwa [lt_div_iff₀ (by positivity)] at this)).1
      rw [h1 huδ hWpos]
      linarith
    have hWpos : ∀ σ ∈ Ioc 0 σ1, 0 < W σ := by
      intro σ hσ
      have h := hlow 0 σ (κ / 2) le_rfl hσ.1.le (hσ.2.trans (hσ1σ0.trans hσ0δ))
        (hD.mono fun u hu hu' => hu ⟨hu'.1, lt_of_lt_of_le hu'.2 hσ.2⟩)
      rw [hW0, sub_zero, sub_zero] at h
      have : 0 < κ / 2 * σ := by have := hσ.1; positivity
      linarith
    rw [min_eq_right hLy.le]
    have hev : (fun σ => M.cfun j (W σ) σ) =ᶠ[𝓝[>] 0]
        fun σ => if 0 < W σ then M.cfun j (W σ) σ else M.y j := by
      filter_upwards [Ioc_mem_nhdsGT hσ1pos] with σ hσ
      simp only [hWpos σ hσ, ↓reduceIte]
    have h2 : Tendsto (fun σ : ℝ => σ) (𝓝[>] 0) (𝓝 0) :=
      tendsto_nhdsWithin_iff.mp tendsto_id |>.1
    have hmemD : ∀ᶠ σ in 𝓝[>] (0:ℝ), ((W σ, σ) : ℝ × ℝ) ∈ M.DomC := by
      filter_upwards [Ioc_mem_nhdsGT hσ1pos] with σ hσ
      exact ⟨show M.abar < W σ by rw [habar]; exact hWpos σ hσ, hσ.1.le,
        lt_of_le_of_lt (hσ.2.trans (hσ1σ0.trans hσ0δ)) hδT⟩
    have hpair : Tendsto (fun σ : ℝ => ((W σ, σ) : ℝ × ℝ)) (𝓝[>] 0) (𝓝[M.DomC] (0, 0)) :=
      tendsto_nhdsWithin_iff.mpr ⟨hWlim.prodMk_nhds h2, hmemD⟩
    have hcomp := hL.comp hpair
    simp only [Function.comp_def] at hcomp
    exact hcomp.congr' hev
  · -- `L = y_j`: both branches tend to `y_j`
    subst hLy
    rw [min_self, Metric.tendsto_nhds]
    intro ε' hε'
    obtain ⟨ε, hε, hεP⟩ := hball (Metric.ball (M.y j) ε') (Metric.ball_mem_nhds _ hε')
    obtain ⟨σ0, hσ0, hσ0δ, hWs⟩ := hW0c ε hε
    set σ1 := min σ0 (ε / 2) with hσ1
    have hσ1pos : 0 < σ1 := lt_min hσ0 (by linarith)
    filter_upwards [Ioo_mem_nhdsGT hσ1pos] with σ hσ
    have hσσ0 : σ ≤ σ0 := hσ.2.le.trans (min_le_left _ _)
    split_ifs with h
    · exact hεP (W σ) σ h hσ.1.le (lt_of_le_of_lt (hσσ0.trans hσ0δ) hδT)
        (hWs σ ⟨hσ.1.le, hσσ0⟩) (lt_of_lt_of_le hσ.2 ((min_le_right _ _).trans (by linarith)))
    · rw [dist_self]; exact hε'
  · -- `L > y_j`: the household stays at the limit
    set κ := (L - M.y j) / 2 with hκ
    have hκ0 : 0 < κ := by rw [hκ]; linarith
    obtain ⟨ε, hε, hεP⟩ := hball (Ioi (M.y j + κ)) (Ioi_mem_nhds (by rw [hκ]; linarith))
    obtain ⟨σ0, hσ0, hσ0δ, hWs⟩ := hW0c (min ε (κ / (2 * M.rhat + 2)))
      (lt_min hε (by positivity))
    set σ1 := min σ0 (ε / 2) with hσ1
    have hσ1pos : 0 < σ1 := lt_min hσ0 (by linarith)
    have hσ1σ0 : σ1 ≤ σ0 := min_le_left _ _
    have hσ1ε : σ1 < ε := lt_of_le_of_lt (min_le_right _ _) (by linarith)
    have hWzero : ∀ σ ∈ Icc 0 σ1, W σ = 0 := by
      intro σ hσ
      by_contra hne
      have hσδ : σ ≤ δ := hσ.2.trans (hσ1σ0.trans hσ0δ)
      have hpos : 0 < W σ := lt_of_le_of_ne (hWnn σ ⟨hσ.1, hσδ⟩) (Ne.symm hne)
      set Z := {u ∈ Icc 0 σ | W u = 0} with hZ
      have hZne : Z.Nonempty := ⟨0, ⟨le_rfl, hσ.1⟩, hW0⟩
      have hZbdd : BddAbove Z := ⟨σ, fun u hu => hu.1.2⟩
      have hZcl : IsClosed Z := by
        have hc : ContinuousOn W (Icc 0 σ) := hWc.mono (Icc_subset_Icc le_rfl hσδ)
        exact hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
      set σ2 := sSup Z with hσ2
      have hσ2Z : σ2 ∈ Z := hZcl.csSup_mem hZne hZbdd
      have hσ2lt : σ2 < σ := by
        refine lt_of_le_of_ne hσ2Z.1.2 fun h => hne ?_
        have := hσ2Z.2; rwa [h] at this
      have hWpos' : ∀ u ∈ Ioc σ2 σ, 0 < W u := by
        intro u hu
        rcases (hWnn u ⟨hσ2Z.1.1.trans hu.1.le, hu.2.trans hσδ⟩).lt_or_eq with h | h
        · exact h
        · exfalso
          have hmem : u ∈ Z := ⟨⟨hσ2Z.1.1.trans hu.1.le, hu.2⟩, h.symm⟩
          have := le_csSup hZbdd hmem
          linarith [hu.1]
      have hD : ∀ᵐ u ∂volume, u ∈ Ioo σ2 σ → M.r u * W u + M.y j - cs u ≤ -(κ / 2) := by
        filter_upwards [hfeed] with u h1 hu
        have hu0 : 0 < u := lt_of_le_of_lt hσ2Z.1.1 hu.1
        have huσ1 : u < σ1 := lt_of_lt_of_le hu.2 hσ.2
        have huδ : u ∈ Ioo 0 δ := ⟨hu0, lt_of_lt_of_le huσ1 (hσ1σ0.trans hσ0δ)⟩
        have hWu := hWs u ⟨hu0.le, huσ1.le.trans hσ1σ0⟩
        have hWp := hWpos' u ⟨hu.1, hu.2.le⟩
        have hc := hεP (W u) u hWp hu0.le (huδ.2.trans hδT)
          (lt_of_lt_of_le hWu (min_le_left _ _)) (huσ1.trans hσ1ε)
        simp only [mem_Ioi] at hc
        have hk := (hrW u κ hκ0 hWp.le (by
          have := lt_of_lt_of_le hWu (min_le_right _ _)
          rwa [lt_div_iff₀ (by positivity)] at this)).2
        rw [h1 huδ hWp]
        linarith
      have h := hupp σ2 σ (-(κ / 2)) hσ2Z.1.1 hσ2lt.le hσδ hD
      rw [hσ2Z.2, sub_zero] at h
      have : 0 < κ / 2 * (σ - σ2) := by have := sub_pos.mpr hσ2lt; positivity
      linarith
    rw [min_eq_left hLy.le]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioc_mem_nhdsGT hσ1pos] with σ hσ
    have hn : ¬ (0 < W σ) := by rw [hWzero σ ⟨hσ.1.le, hσ.2⟩]; exact lt_irrefl 0
    simp only [hn, ↓reduceIte]

/-- The consumption of a household with initial state `x` just after date `0`: `c_j(a, 0)` above
the limit, and `min(y_j, L_j)` at it, where `L_j` is the limit of `c_j` at the corner `(0, 0)`. -/
noncomputable def kap0 (M : Model) (L : Bool → ℝ) (p : IState × Path) : ℝ :=
  if 0 < p.1.1 then M.cfunM p.1.2 p.1.1 0 else min (M.y p.1.2) (L p.1.2)

/-- **Aggregate consumption just after date `0`.** For a maximizer of `J_r` under a rate path
along which the consumption function is jointly continuous, has the limit `L_j` at the corner
`(0, 0)`, and prescribes at least income at almost every date spent at the limit
(`limit_foc_pop`), aggregate consumption at almost every date `σ > 0` is the expectation of a
function `g(σ, ·)` that tends, as `σ → 0⁺`, to the expectation of `kap0 L`: `c_{j₀}(a₀, 0)` for
households that start above the limit, and `min(y_{j₀}, L_{j₀})` for those that start at it
(`corner_limit`). -/
lemma aggC_lim_zero {M : Model} (habar : M.abar = 0) (htail : M.Tail) {ν : Measure IState}
    [IsProbabilityMeasure ν] {A0 : ℝ} (hsupp : M.Supp ν A0)
    {c : ℝ → IState × Path → ℝ} (hc : IsPPlan c) (hf : M.PFeas ν c) (hJb : M.Jr ν c ≠ ⊥)
    (hopt : M.Jr ν c = M.Vr ν)
    (hcont : ∀ j, ContinuousOn (fun q : ℝ × ℝ => M.cfun j q.1 q.2) M.DomC)
    {L : Bool → ℝ}
    (hL : ∀ j, Tendsto (fun q : ℝ × ℝ => M.cfun j q.1 q.2) (𝓝[M.DomC] (0, 0)) (𝓝 (L j)))
    (hfoc : ∀ᵐ p ∂(M.popP ν), ∀ᵐ σ ∂(volume.restrict (Ioo 0 M.T)), M.pw c σ p = 0 →
      ∀ b, 0 < b → M.y (state p.1.2 σ p.2) ≤ M.cfun (state p.1.2 σ p.2) b σ) :
    ∃ g : ℝ → IState × Path → ℝ,
      (∀ᵐ σ ∂volume, σ ∈ Ioo 0 M.T → M.aggC ν c σ = ∫ p, g σ p ∂(M.popP ν)) ∧
      Tendsto (fun σ => ∫ p, g σ p ∂(M.popP ν)) (𝓝[>] 0)
        (𝓝 (∫ p, M.kap0 L p ∂(M.popP ν))) := by
  have hpw := M.measurable_pw_joint hc.meas
  set g : ℝ → IState × Path → ℝ := fun σ p => if 0 < M.pw c σ p then
    M.cfunM (state p.1.2 σ p.2) (M.pw c σ p) σ else M.y (state p.1.2 σ p.2) with hgdef
  refine ⟨g, ?_, ?_⟩
  · -- the identity at almost every date
    have hA := M.feedback_pop htail hsupp hc hf hJb hopt
    have hB := M.consumption_at_limit_pop hc hf
    have hF : ∀ᵐ q ∂(M.pmeasT ν), ∀ σ ∈ Icc 0 M.T, M.abar ≤ M.pw c σ q.2 := by
      have h1 : ∀ᵐ p ∂(M.popP ν), ∀ σ ∈ Icc 0 M.T, M.abar ≤ M.pw c σ p := by
        filter_upwards [hf] with p hp using hp.2
      unfold pmeasT
      exact Measure.quasiMeasurePreserving_snd.ae h1
    have hprod : ∀ᵐ q ∂(M.pmeasT ν), q.1 ∈ Ioo 0 M.T → c q.1 q.2 = g q.1 q.2 := by
      filter_upwards [hA, hB, hF] with q h1 h2 h3 hq
      have hq0 := h3 q.1 ⟨hq.1.le, hq.2.le⟩
      rw [habar] at hq0
      simp only [hgdef]
      split_ifs with hpos
      · rw [h1 hq (by rw [habar]; exact hpos), M.cfunM_eq _ (by rw [habar]; exact hpos)
          ⟨hq.1.le, hq.2⟩]
      · have h0 : M.pw c q.1 q.2 = M.abar := by rw [habar]; linarith
        rw [h2 hq h0, habar, mul_zero, add_zero]
    unfold pmeasT at hprod
    have h2 := Measure.ae_ae_of_ae_prod hprod
    have h3 := (ae_restrict_iff' measurableSet_Icc).mp h2
    filter_upwards [h3] with σ hσ hσI
    unfold aggC
    refine integral_congr_ae ?_
    filter_upwards [hσ ⟨hσI.1.le, hσI.2.le⟩] with p hp
    exact hp hσI
  · -- the limit
    have hT2 : 0 < M.T / 2 := by linarith [M.hT]
    obtain ⟨Wm, hWm⟩ : ∃ Wm, Wm = max 1 (exp (M.rhat * M.T) * (max A0 0 + M.y true * M.T)) :=
      ⟨_, rfl⟩
    have hWm1 : (1:ℝ) ≤ Wm := by rw [hWm]; exact le_max_left _ _
    have hWbound : ∀ᵐ p ∂(M.popP ν), ∀ σ ∈ Icc 0 M.T, M.pw c σ p ≤ Wm := by
      filter_upwards [hf, M.ae_popP_of_ae hsupp] with p hp hA σ hσ
      rw [hWm]
      exact ((M.lemma19_i_path (A0 := max A0 0) (le_max_right _ _)
        (le_trans hA.2 (le_max_left _ _)) (j := p.1.2) (c := sec c p.1) (ω := p.2)
        (fun s => hc.nonneg s _) hp.1).1 σ hσ).trans (le_max_right _ _)
    -- a bound on consumption at wealth `Wm` on `[0, T/2]`
    have hbnd : ∀ j, ∃ Cj, ∀ σ ∈ Icc 0 (M.T / 2), |M.cfun j Wm σ| ≤ Cj := by
      intro j
      have hcj : ContinuousOn (fun σ => M.cfun j Wm σ) (Icc 0 (M.T / 2)) := by
        have hmap : MapsTo (fun τ : ℝ => ((Wm, τ) : ℝ × ℝ)) (Icc 0 (M.T / 2)) M.DomC :=
          fun τ hτ => ⟨show M.abar < Wm by rw [habar]; linarith, hτ.1,
            show τ < M.T by linarith [hτ.2, M.hT]⟩
        have hpair : ContinuousOn (fun τ : ℝ => ((Wm, τ) : ℝ × ℝ)) (Icc 0 (M.T / 2)) :=
          (continuous_const.prodMk continuous_id).continuousOn
        have h3 := (hcont j).comp hpair hmap
        simp only [Function.comp_def] at h3
        exact h3
      obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcj
      exact ⟨C, fun σ hσ => by have := hC σ hσ; rwa [Real.norm_eq_abs] at this⟩
    obtain ⟨C1, hC1⟩ := hbnd true
    obtain ⟨C0, hC0⟩ := hbnd false
    set C := max (M.y true) (max C1 C0) with hCdef
    have hgbound : ∀ᶠ σ in 𝓝[>] (0:ℝ), ∀ᵐ p ∂(M.popP ν), ‖g σ p‖ ≤ C := by
      filter_upwards [Ioo_mem_nhdsGT hT2] with σ hσ
      filter_upwards [hWbound] with p hp
      have hσT : σ ∈ Ioo 0 M.T := ⟨hσ.1, by linarith [hσ.2]⟩
      rw [Real.norm_eq_abs]
      simp only [hgdef]
      split_ifs with hpos
      · have hpwI : M.pw c σ p ≤ Wm := hp σ ⟨hσT.1.le, hσT.2.le⟩
        rw [M.cfunM_eq _ (by rw [habar]; exact hpos) ⟨hσT.1.le, hσT.2⟩]
        have hcpos := M.cfun_pos hσT.1.le hσT.2 (by rw [habar]; exact hpos) (state p.1.2 σ p.2)
        rw [abs_of_pos hcpos]
        have hmono := M.cfun_monotone hσT.1.le hσT.2 (state p.1.2 σ p.2)
          (mem_Ioi.mpr (by rw [habar]; exact hpos)) (mem_Ioi.mpr (by rw [habar]; linarith))
          hpwI
        have hb : M.cfun (state p.1.2 σ p.2) Wm σ ≤ max C1 C0 := by
          cases hst : state p.1.2 σ p.2
          · exact (le_abs_self _).trans ((hC0 σ ⟨hσ.1.le, hσ.2.le⟩).trans (le_max_right _ _))
          · exact (le_abs_self _).trans ((hC1 σ ⟨hσ.1.le, hσ.2.le⟩).trans (le_max_left _ _))
        exact hmono.trans (hb.trans (le_max_right _ _))
      · rw [abs_of_nonneg (M.y_nonneg _)]
        exact (M.y_le _).trans (le_max_left _ _)
    have hgmeas : ∀ᶠ σ in 𝓝[>] (0:ℝ), AEStronglyMeasurable (g σ) (M.popP ν) := by
      refine Eventually.of_forall fun σ => ?_
      have hst : Measurable fun p : IState × Path => state p.1.2 σ p.2 :=
        measurable_bool_dep (f := fun b (p : IState × Path) => state b σ p.2) measurable_fst.snd
          fun b => (measurable_state_path b σ).comp measurable_snd
      have hpwσ : Measurable fun p : IState × Path => M.pw c σ p := by
        have := hpw.comp (measurable_const.prodMk measurable_id
          (f := fun _ : IState × Path => σ))
        simpa only [Function.comp_def, id] using this
      have hcf : Measurable fun p : IState × Path =>
          M.cfunM (state p.1.2 σ p.2) (M.pw c σ p) σ :=
        measurable_bool_dep (f := fun b (p : IState × Path) => M.cfunM b (M.pw c σ p) σ) hst
          fun b => (M.measurable_cfunM b).comp (hpwσ.prodMk measurable_const)
      have hy : Measurable fun p : IState × Path => M.y (state p.1.2 σ p.2) :=
        (measurable_from_top (f := M.y)).comp hst
      exact (Measurable.ite (measurableSet_lt measurable_const hpwσ) hcf hy).aestronglyMeasurable
    have hfeedP := ae_feedback_path htail hsupp hc hf hJb hopt
    have hlim : ∀ᵐ p ∂(M.popP ν), Tendsto (fun σ => g σ p) (𝓝[>] 0) (𝓝 (M.kap0 L p)) := by
      filter_upwards [hf, M.lk_ae_nice ν, M.ae_popP_of_ae hsupp, hfoc, hfeedP]
        with p hp hn hsp hfp hfdp
      have hI := hp.1
      have hcontW : ContinuousOn (fun s => M.pw c s p) (Icc 0 M.T) := by
        have := (M.wpath_ac p.1.1 (measurable_state_time p.1.2 p.2) hI).1.continuousOn
        rw [uIcc_of_le M.hT.le] at this
        exact this.congr fun s _ => M.pw_eq_wpath c s p
      have hW0 : M.pw c 0 p = p.1.1 := by rw [M.pw_eq_wpath, M.wpath_zero]
      have hWlim : Tendsto (fun s => M.pw c s p) (𝓝[>] 0) (𝓝 p.1.1) := by
        have h1 := (hcontW 0 ⟨le_rfl, M.hT.le⟩).tendsto
        rw [hW0] at h1
        refine h1.mono_left ?_
        refine nhdsWithin_le_iff.mpr ?_
        filter_upwards [Ioo_mem_nhdsGT M.hT] with s hs using ⟨hs.1.le, hs.2.le⟩
      obtain ⟨δ0, hδ0, hns⟩ := l13_no_switch_start hn
      by_cases ha : 0 < p.1.1
      swap
      · -- the household starts at the limit: `corner_limit`
        have ha0 : p.1.1 = 0 :=
          le_antisymm (not_lt.mp ha) (by have := hsp.1; rwa [habar] at this)
        set δ := min δ0 (M.T / 2) with hδdef
        have hδ : 0 < δ := lt_min hδ0 (by linarith [M.hT])
        have hδT : δ < M.T := lt_of_le_of_lt (min_le_right _ _) (by linarith [M.hT])
        have hst : ∀ σ, σ < δ → state p.1.2 σ p.2 = p.1.2 := fun σ hσ => by
          simp only [state, hns σ (lt_of_lt_of_le hσ (min_le_left _ _)), Nat.bodd_zero,
            Bool.xor_false]
        have hftc : ∀ σ2 σ1, 0 ≤ σ2 → σ2 ≤ σ1 → σ1 ≤ δ →
            IntervalIntegrable (fun s => M.r s * M.pw c s p + M.y p.1.2 - c s p) volume σ2 σ1 ∧
            M.pw c σ1 p - M.pw c σ2 p =
              ∫ s in σ2..σ1, (M.r s * M.pw c s p + M.y p.1.2 - c s p) := by
          intro σ2 σ1 h0 h21 h1
          have hσ1T : σ1 ≤ M.T := h1.trans hδT.le
          have hcI : IntervalIntegrable (fun u => c u p) volume 0 σ1 :=
            hI.mono_set (by
              rw [uIcc_of_le (h0.trans h21), uIcc_of_le M.hT.le]
              exact Icc_subset_Icc le_rfl hσ1T)
          obtain ⟨hII, heq⟩ := M.wpath_chain (φ := id) contDiff_id p.1.1
            (measurable_state_time p.1.2 p.2) h0 h21 hcI
          have hEq : EqOn (fun s => deriv id (M.wpath p.1.1 (fun u => state p.1.2 u p.2)
                (fun u => c u p) s) *
              M.wdrift p.1.1 (fun u => state p.1.2 u p.2) (fun u => c u p) s)
              (fun s => M.r s * M.pw c s p + M.y p.1.2 - c s p) (uIoo σ2 σ1) := by
            intro s hs
            rw [uIoo_of_le h21] at hs
            simp only [deriv_id, one_mul, wdrift]
            rw [hst s (lt_of_lt_of_le hs.2 h1), ← M.pw_eq_wpath c s p]
          refine ⟨hII.congr_uIoo hEq, ?_⟩
          rw [← intervalIntegral.integral_congr_uIoo hEq, ← heq]
          simp only [id, M.pw_eq_wpath]
        have hfeed : ∀ᵐ σ ∂volume, σ ∈ Ioo 0 δ → 0 < M.pw c σ p →
            c σ p = M.cfun p.1.2 (M.pw c σ p) σ := by
          have h1 := (ae_restrict_iff' measurableSet_Icc).mp hfdp
          filter_upwards [h1] with σ hσ hσδ hpos
          have hσT : σ ∈ Ioo 0 M.T := ⟨hσδ.1, hσδ.2.trans hδT⟩
          rw [hσ ⟨hσT.1.le, hσT.2.le⟩ hσT (by rw [habar]; exact hpos), hst σ hσδ.2,
            M.cfunM_eq _ (by rw [habar]; exact hpos) ⟨hσT.1.le, hσT.2⟩]
        have hfoc' : ∀ᵐ σ ∂volume, σ ∈ Ioo 0 δ → M.pw c σ p = 0 → ∀ b, 0 < b →
            M.y p.1.2 ≤ M.cfun p.1.2 b σ := by
          have h1 := (ae_restrict_iff' measurableSet_Ioo).mp hfp
          filter_upwards [h1] with σ hσ hσδ h0 b hb
          have := hσ ⟨hσδ.1, hσδ.2.trans hδT⟩ h0 b hb
          rwa [hst σ hσδ.2] at this
        have hcorner := corner_limit M habar (j := p.1.2) (W := fun σ => M.pw c σ p)
          (cs := fun σ => c σ p) (L := L p.1.2) hδ hδT (by rw [hW0, ha0])
          (fun σ hσ => by
            have := hp.2 σ ⟨hσ.1, hσ.2.trans hδT.le⟩; rwa [habar] at this)
          (hcontW.mono (Icc_subset_Icc le_rfl hδT.le)) hftc hfeed hfoc' (hL p.1.2)
        have hk : M.kap0 L p = min (M.y p.1.2) (L p.1.2) := by
          unfold kap0; simp only [ha, ↓reduceIte]
        rw [hk]
        refine hcorner.congr' ?_
        filter_upwards [Ioo_mem_nhdsGT hδ] with σ hσ
        simp only [hgdef]
        rw [hst σ hσ.2]
        split_ifs with h
        · rw [M.cfunM_eq _ (by rw [habar]; exact h) ⟨hσ.1.le, hσ.2.trans hδT⟩]
        · rfl
      have hev : ∀ᶠ σ in 𝓝[>] (0:ℝ), 0 < M.pw c σ p ∧ state p.1.2 σ p.2 = p.1.2 ∧
          σ ∈ Ioo 0 M.T := by
        filter_upwards [hWlim.eventually (lt_mem_nhds ha), Ioo_mem_nhdsGT (lt_min hδ0 M.hT)]
          with σ h1 h2
        refine ⟨h1, ?_, ⟨h2.1, lt_of_lt_of_le h2.2 (min_le_right _ _)⟩⟩
        simp only [state, hns σ (lt_of_lt_of_le h2.2 (min_le_left _ _)), Nat.bodd_zero,
          Bool.xor_false]
      have hcq : Tendsto (fun σ => ((M.pw c σ p, σ) : ℝ × ℝ)) (𝓝[>] 0) (𝓝[M.DomC] (p.1.1, 0)) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨hWlim.prodMk_nhds ?_, ?_⟩
        · exact tendsto_nhdsWithin_iff.mp tendsto_id |>.1
        · filter_upwards [hev] with σ h
          exact ⟨by rw [habar]; exact h.1, h.2.2.1.le, h.2.2.2⟩
      have hmem : ((p.1.1, 0) : ℝ × ℝ) ∈ M.DomC := ⟨by rw [habar]; exact ha, le_rfl, M.hT⟩
      have hc0 := ((hcont p.1.2) (p.1.1, 0) hmem).tendsto.comp hcq
      have hcM : M.cfunM p.1.2 p.1.1 0 = M.cfun p.1.2 p.1.1 0 :=
        M.cfunM_eq _ (by rw [habar]; exact ha) ⟨le_rfl, M.hT⟩
      have hk : M.kap0 L p = M.cfunM p.1.2 p.1.1 0 := by
        unfold kap0; simp only [ha, ↓reduceIte]
      rw [hk, hcM]
      refine hc0.congr' ?_
      filter_upwards [hev] with σ h
      simp only [Function.comp_apply, hgdef, if_pos h.1, h.2.1]
      rw [M.cfunM_eq _ (by rw [habar]; exact h.1) ⟨h.2.2.1.le, h.2.2.2⟩]
    exact tendsto_integral_filter_of_dominated_convergence (fun _ => C) hgmeas hgbound
      (integrable_const C) hlim

/-- **Step 2 of the proof of Theorem 17 when `t₁ = 0`.** Aggregate consumption just after `0` is
the integral of `kap0 Lⁱ` over the initial law: `c_j(a, 0; rⁱ)` for households above the limit,
strictly lower under `r²` (Proposition 16, strict), and `min(y_j, Lⁱ_j)` for households at the
limit, weakly lower under `r²` because `L²_j ≤ L¹_j` (Proposition 16 and continuity at the
corner). Since mean wealth is `B > 0`, a positive mass of households starts above the limit, so
aggregate consumption just after `0` is strictly lower under `r²`, while clearing (Lemma 13) and
`r²(0) ≥ r¹(0)` make it weakly higher. -/
theorem step2_zero {N1 N2 : Model} (hP : N1.toPrimitives = N2.toPrimitives)
    (habar : N1.abar = 0) (htl1 : N1.Tail) (htl2 : N2.Tail) {ν : Measure IState}
    [IsProbabilityMeasure ν] {A0 : ℝ} (hsupp : N1.Supp ν A0)
    {c1 c2 : ℝ → IState × Path → ℝ}
    (hc1 : IsPPlan c1) (hf1 : N1.PFeas ν c1) (hb1 : N1.Jr ν c1 ≠ ⊥) (ho1 : N1.Jr ν c1 = N1.Vr ν)
    (hc2 : IsPPlan c2) (hf2 : N2.PFeas ν c2) (hb2 : N2.Jr ν c2 ≠ ⊥) (ho2 : N2.Jr ν c2 = N2.Vr ν)
    {B : ℝ} (hB : 0 < B) (hcl1 : ∀ σ ∈ Icc 0 N1.T, N1.aggW ν c1 σ = B)
    (hcl2 : ∀ σ ∈ Icc 0 N1.T, N2.aggW ν c2 σ = B)
    (hrc1 : ContinuousOn N1.r (Icc 0 N1.T)) (hrc2 : ContinuousOn N2.r (Icc 0 N1.T))
    (hr0 : N1.r 0 ≤ N2.r 0)
    (hcont1 : ∀ j, ContinuousOn (fun q : ℝ × ℝ => N1.cfun j q.1 q.2) N1.DomC)
    (hcont2 : ∀ j, ContinuousOn (fun q : ℝ × ℝ => N2.cfun j q.1 q.2) N2.DomC)
    {L1 L2 : Bool → ℝ}
    (hL1 : ∀ j, Tendsto (fun q : ℝ × ℝ => N1.cfun j q.1 q.2) (𝓝[N1.DomC] (0, 0)) (𝓝 (L1 j)))
    (hL2 : ∀ j, Tendsto (fun q : ℝ × ℝ => N2.cfun j q.1 q.2) (𝓝[N2.DomC] (0, 0)) (𝓝 (L2 j)))
    (hfoc1 : ∀ᵐ p ∂(N1.popP ν), ∀ᵐ σ ∂(volume.restrict (Ioo 0 N1.T)), N1.pw c1 σ p = 0 →
      ∀ b, 0 < b → N1.y (state p.1.2 σ p.2) ≤ N1.cfun (state p.1.2 σ p.2) b σ)
    (hfoc2 : ∀ᵐ p ∂(N2.popP ν), ∀ᵐ σ ∂(volume.restrict (Ioo 0 N2.T)), N2.pw c2 σ p = 0 →
      ∀ b, 0 < b → N2.y (state p.1.2 σ p.2) ≤ N2.cfun (state p.1.2 σ p.2) b σ)
    (hstrict : ∀ j a, 0 < a → N2.cfun j a 0 < N1.cfun j a 0) : False := by
  have hT : N2.T = N1.T := by rw [show N2.T = N2.toPrimitives.T from rfl, ← hP]
  have habar2 : N2.abar = 0 := by
    rw [show N2.abar = N2.toPrimitives.abar from rfl, ← hP]; exact habar
  have hy2 : N2.y = N1.y := by rw [show N2.y = N2.toPrimitives.y from rfl, ← hP]
  have hpop : N2.popP ν = N1.popP ν := st_popP_congr hP.symm ν
  have hsupp2 : N2.Supp ν A0 := st_Supp_congr hP hsupp
  obtain ⟨g1, hg1, hl1⟩ := aggC_lim_zero habar htl1 hsupp hc1 hf1 hb1 ho1 hcont1 hL1 hfoc1
  obtain ⟨g2, hg2, hl2⟩ := aggC_lim_zero habar2 htl2 hsupp2 hc2 hf2 hb2 ho2 hcont2 hL2 hfoc2
  rw [hpop] at hl2
  -- Lemma 13: aggregate consumption is `Y + r B` at almost every date
  obtain ⟨rt1, C1, -, -, hrt1, hC1, hCY1⟩ := lemma13_Jr habar htl1 hsupp hc1 hf1 ho1 hB hcl1
  obtain ⟨rt2, C2, -, -, hrt2, hC2, hCY2⟩ := lemma13_Jr habar2 htl2 hsupp2 hc2 hf2 ho2 hB
    (by rw [hT]; exact hcl2)
  have hid : ∀ᵐ σ ∂volume, σ ∈ Ioo 0 N1.T →
      (∫ p, g2 σ p ∂(N1.popP ν)) - ∫ p, g1 σ p ∂(N1.popP ν) = (N2.r σ - N1.r σ) * B := by
    filter_upwards [hg1, hg2, hrt1, hrt2, hC1, hC2] with σ e1 e2 e3 e4 e5 e6 hσ
    have hσc : σ ∈ Icc 0 N1.T := ⟨hσ.1.le, hσ.2.le⟩
    have hσc2 : σ ∈ Icc 0 N2.T := by rw [hT]; exact hσc
    have hσ2 : σ ∈ Ioo 0 N2.T := by rw [hT]; exact hσ
    have a1 := e1 hσ
    have a2 := e2 hσ2
    rw [hpop] at a2
    rw [← a1, ← a2, ← e5 hσc, ← e6 hσc2, hCY1 σ hσc, hCY2 σ hσc2, e3 hσc, e4 hσc2,
      l13_aggY_congrP hP.symm ν σ]
    ring
  obtain ⟨σs, hσs, hσlim⟩ := exists_seq_right_of_ae N1.hT hid
  have hK1 := hl1.comp hσlim
  have hK2 := hl2.comp hσlim
  have hσlim' : Tendsto σs atTop (𝓝[Icc 0 N1.T] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_nhdsWithin_iff.mp hσlim |>.1,
      Eventually.of_forall fun n => ⟨(hσs n).1.1.le, (hσs n).1.2.le⟩⟩
  have hrl1 := (hrc1 0 ⟨le_rfl, N1.hT.le⟩).tendsto.comp hσlim'
  have hrl2 := (hrc2 0 ⟨le_rfl, N1.hT.le⟩).tendsto.comp hσlim'
  set K1 := ∫ p, N1.kap0 L1 p ∂(N1.popP ν) with hK1def
  set K2 := ∫ p, N2.kap0 L2 p ∂(N1.popP ν) with hK2def
  have heq : K2 - K1 = (N2.r 0 - N1.r 0) * B := by
    refine tendsto_nhds_unique (hK2.sub hK1) ?_
    have := (hrl2.sub hrl1).mul_const B
    refine this.congr fun n => ?_
    simp only [Function.comp_apply]
    exact ((hσs n).2).symm
  have hge : 0 ≤ K2 - K1 := by rw [heq]; nlinarith
  -- the corner values are ordered: `L²_j ≤ L¹_j`
  have hT0 : (0:ℝ) < N1.T := N1.hT
  have hLle : ∀ j, L2 j ≤ L1 j := by
    intro j
    have hpath : ∀ (M : Model), M.abar = 0 → 0 < M.T →
        Tendsto (fun a : ℝ => ((a, 0) : ℝ × ℝ)) (𝓝[>] 0) (𝓝[M.DomC] (0, 0)) := by
      intro M hMa hMT
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · exact ((continuous_id.prodMk continuous_const).tendsto 0).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with a ha
        exact ⟨show M.abar < a by rw [hMa]; exact ha, le_rfl, hMT⟩
    have h1 := (hL1 j).comp (hpath N1 habar hT0)
    have h2 := (hL2 j).comp (hpath N2 habar2 (by rw [hT]; exact hT0))
    refine le_of_tendsto_of_tendsto h2 h1 ?_
    filter_upwards [self_mem_nhdsWithin] with a ha
    simp only [Function.comp_apply]
    exact (hstrict j a ha).le
  have hL1nn : ∀ j, 0 ≤ L1 j := by
    intro j
    have hpath : Tendsto (fun a : ℝ => ((a, 0) : ℝ × ℝ)) (𝓝[>] 0) (𝓝[N1.DomC] (0, 0)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · exact ((continuous_id.prodMk continuous_const).tendsto 0).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with a ha
        exact ⟨show N1.abar < a by rw [habar]; exact ha, le_rfl, hT0⟩
    refine ge_of_tendsto ((hL1 j).comp hpath) ?_
    filter_upwards [self_mem_nhdsWithin] with a ha
    exact (N1.cfun_pos le_rfl hT0 (by rw [habar]; exact ha) j).le
  have hL2nn : ∀ j, 0 ≤ L2 j := by
    intro j
    have hT02 : (0:ℝ) < N2.T := by rw [hT]; exact hT0
    have hpath : Tendsto (fun a : ℝ => ((a, 0) : ℝ × ℝ)) (𝓝[>] 0) (𝓝[N2.DomC] (0, 0)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · exact ((continuous_id.prodMk continuous_const).tendsto 0).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with a ha
        exact ⟨show N2.abar < a by rw [habar2]; exact ha, le_rfl, hT02⟩
    refine ge_of_tendsto ((hL2 j).comp hpath) ?_
    filter_upwards [self_mem_nhdsWithin] with a ha
    exact (N2.cfun_pos le_rfl hT02 (by rw [habar2]; exact ha) j).le
  -- bounds and integrability of `kap0`
  set A1 := max A0 1 with hA1
  have hA1pos : 0 < A1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  set K := max (max (max (N1.cfun true A1 0) (N1.cfun false A1 0))
    (max (N2.cfun true A1 0) (N2.cfun false A1 0))) (N1.y true) with hKdef
  have hbound : ∀ (M : Model) (L : Bool → ℝ), M.toPrimitives = N1.toPrimitives →
      (∀ j, 0 ≤ L j) → (M.cfun true A1 0 ≤ K ∧ M.cfun false A1 0 ≤ K) →
      ∀ᵐ p ∂(N1.popP ν), 0 ≤ M.kap0 L p ∧ M.kap0 L p ≤ K := by
    intro M L hM hLnn hMK
    have hMabar : M.abar = 0 := by
      rw [show M.abar = M.toPrimitives.abar from rfl, hM]; exact habar
    have hMT : M.T = N1.T := by rw [show M.T = M.toPrimitives.T from rfl, hM]
    have hMy : M.y = N1.y := by rw [show M.y = M.toPrimitives.y from rfl, hM]
    filter_upwards [N1.ae_popP_of_ae hsupp] with p hp
    unfold kap0
    split_ifs with hpos
    · have hp0 : M.abar < p.1.1 := by rw [hMabar]; exact hpos
      have h0T : (0:ℝ) ∈ Ico 0 M.T := ⟨le_rfl, by rw [hMT]; exact hT0⟩
      rw [M.cfunM_eq _ hp0 h0T]
      refine ⟨(M.cfun_pos le_rfl h0T.2 hp0 _).le, ?_⟩
      have hmono := M.cfun_monotone le_rfl h0T.2 p.1.2 (mem_Ioi.mpr hp0)
        (mem_Ioi.mpr (by rw [hMabar]; exact hA1pos)) (hp.2.trans (le_max_left _ _))
      refine hmono.trans ?_
      cases p.1.2
      · exact hMK.2
      · exact hMK.1
    · refine ⟨le_min (M.y_nonneg _) (hLnn _), (min_le_left _ _).trans ?_⟩
      rw [hMy]
      exact (N1.y_le _).trans (le_max_right _ _)
  have hb1 := hbound N1 L1 rfl hL1nn ⟨((le_max_left _ _).trans (le_max_left _ _)).trans
    (le_max_left _ _), ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)⟩
  have hb2 := hbound N2 L2 hP.symm hL2nn ⟨((le_max_left _ _).trans (le_max_right _ _)).trans
    (le_max_left _ _), ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)⟩
  have hmeas : ∀ (M : Model) (L : Bool → ℝ), Measurable fun p : IState × Path => M.kap0 L p := by
    intro M L
    have h1 : Measurable fun p : IState × Path => M.cfunM p.1.2 p.1.1 0 :=
      measurable_bool_dep (f := fun b (p : IState × Path) => M.cfunM b p.1.1 0)
        measurable_fst.snd fun b => (M.measurable_cfunM b).comp
          (measurable_fst.fst.prodMk measurable_const)
    have h2 : Measurable fun p : IState × Path => min (M.y p.1.2) (L p.1.2) :=
      ((measurable_from_top (f := M.y)).comp measurable_fst.snd).min
        ((measurable_from_top (f := L)).comp measurable_fst.snd)
    exact Measurable.ite (measurableSet_lt measurable_const measurable_fst.fst) h1 h2
  have hint : ∀ (M : Model) (L : Bool → ℝ),
      (∀ᵐ p ∂(N1.popP ν), 0 ≤ M.kap0 L p ∧ M.kap0 L p ≤ K) →
      Integrable (fun p : IState × Path => M.kap0 L p) (N1.popP ν) := by
    intro M L hMb
    refine Integrable.of_bound (hmeas M L).aestronglyMeasurable K ?_
    filter_upwards [hMb] with p hp
    rw [Real.norm_eq_abs, abs_of_nonneg hp.1]; exact hp.2
  have hi1 := hint N1 L1 hb1
  have hi2 := hint N2 L2 hb2
  -- `kap0` is weakly lower under `r²`, strictly above the limit
  have hdiff : ∀ᵐ p ∂(N1.popP ν), 0 ≤ N1.kap0 L1 p - N2.kap0 L2 p ∧
      (0 < p.1.1 → 0 < N1.kap0 L1 p - N2.kap0 L2 p) := by
    filter_upwards [N1.ae_popP_of_ae hsupp] with p hp
    unfold kap0
    split_ifs with hpos
    · have h0T1 : (0:ℝ) ∈ Ico 0 N1.T := ⟨le_rfl, hT0⟩
      have h0T2 : (0:ℝ) ∈ Ico 0 N2.T := ⟨le_rfl, by rw [hT]; exact hT0⟩
      rw [N1.cfunM_eq _ (by rw [habar]; exact hpos) h0T1,
        N2.cfunM_eq _ (by rw [habar2]; exact hpos) h0T2]
      have := hstrict p.1.2 p.1.1 hpos
      exact ⟨by linarith, fun _ => by linarith⟩
    · rw [hy2]
      exact ⟨sub_nonneg.mpr (min_le_min_left _ (hLle _)), fun h => absurd h hpos⟩
  -- a positive mass of households starts above the limit, since mean wealth is `B > 0`
  have hmass : 0 < N1.popP ν {p | 0 < p.1.1} := by
    by_contra hz
    push Not at hz
    have hz0 : N1.popP ν {p | 0 < p.1.1} = 0 := nonpos_iff_eq_zero.mp hz
    have hae0 : ∀ᵐ p ∂(N1.popP ν), p.1.1 = 0 := by
      have h1 : ∀ᵐ p ∂(N1.popP ν), ¬ (0 < p.1.1) := by
        rw [ae_iff]; simpa using hz0
      filter_upwards [h1, N1.ae_popP_of_ae hsupp] with p hp hs
      have := hs.1; rw [habar] at this
      exact le_antisymm (not_lt.mp hp) this
    have hW := hcl1 0 ⟨le_rfl, hT0.le⟩
    unfold aggW at hW
    have hzero : ∫ p, N1.pw c1 0 p ∂(N1.popP ν) = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hae0] with p hp
      rw [N1.pw_eq_wpath, N1.wpath_zero]; exact hp
    linarith
  have hlt : 0 < K1 - K2 := by
    rw [hK1def, hK2def, ← integral_sub hi1 hi2]
    have hnn : 0 ≤ᵐ[N1.popP ν] fun p => N1.kap0 L1 p - N2.kap0 L2 p :=
      hdiff.mono fun p hp => hp.1
    rw [integral_pos_iff_support_of_nonneg_ae hnn (hi1.sub hi2)]
    refine lt_of_lt_of_le hmass (measure_mono_ae ?_)
    filter_upwards [hdiff] with p hp hpos
    exact (hp.2 hpos).ne'
  linarith

/-! ## Theorem 17 -/

/-- A continuous function whose integrals from `a` vanish on `[a, b]` vanishes on `(a, b)`. -/
lemma eq_zero_of_integral_zero {f : ℝ → ℝ} {a b : ℝ} (hf : ContinuousOn f (Icc a b))
    (h : ∀ s ∈ Icc a b, ∫ u in a..s, f u = 0) : ∀ u ∈ Ioo a b, f u = 0 := by
  intro u hu
  have hcu : ContinuousAt f u := hf.continuousAt (Icc_mem_nhds hu.1 hu.2)
  have hmeas : StronglyMeasurableAtFilter f (𝓝 u) :=
    (hf.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo u hu
  have hint : IntervalIntegrable f volume a u :=
    (hf.mono (Icc_subset_Icc le_rfl hu.2.le)).intervalIntegrable_of_Icc hu.1.le
  have hd := intervalIntegral.integral_hasDerivAt_right hint hmeas hcu
  have hz : HasDerivAt (fun s => ∫ x in a..s, f x) 0 u := by
    refine (hasDerivAt_const u (0:ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hu.1 hu.2] with s hs
    exact h s ⟨hs.1.le, hs.2.le⟩
  exact hd.unique hz

/-- **Theorem 17 for models with continuous rate paths.** Let `N₁` and `N₂` carry the primitives
`P` (with `a̲ = 0`, `γ ≤ 1` and Assumption 2) and rate paths continuous on `[0, T]` and equal to
`r∞` after `T`, with maximizers of `J_r` from the same initial law that clear the bond market with
supply `B > 0`. If the rate paths coincide on `[0, t₀)` and `R²(t₀, t) ≥ R¹(t₀, t)` on `[t₀, T]`,
they coincide on `[0, T]`. -/
theorem theorem17_models {P : Primitives} (habar : P.abar = 0) (hγ1 : P.γ ≤ 1)
    (A2 : Assumption2 P) (P16 : Prop16Stmt P) {N1 N2 : Model} (h1 : N1.toPrimitives = P)
    (h2 : N2.toPrimitives = P) (hcp1 : N1.ContPath) (hcp2 : N2.ContPath)
    {ν : Measure IState} [IsProbabilityMeasure ν] {A0 : ℝ} (hsupp : N1.Supp ν A0)
    {c1 c2 : ℝ → IState × Path → ℝ}
    (hc1 : IsPPlan c1) (hf1 : N1.PFeas ν c1) (hb1 : N1.Jr ν c1 ≠ ⊥) (ho1 : N1.Jr ν c1 = N1.Vr ν)
    (hc2 : IsPPlan c2) (hf2 : N2.PFeas ν c2) (hb2 : N2.Jr ν c2 ≠ ⊥) (ho2 : N2.Jr ν c2 = N2.Vr ν)
    {B : ℝ} (hB : 0 < B) (hcl1 : ∀ σ ∈ Icc 0 P.T, N1.aggW ν c1 σ = B)
    (hcl2 : ∀ σ ∈ Icc 0 P.T, N2.aggW ν c2 σ = B)
    {t0 : ℝ} (ht0 : t0 ∈ Icc 0 P.T) (hco : ∀ s ∈ Ico 0 t0, N1.r s = N2.r s)
    (hord : ∀ s ∈ Icc t0 P.T, ∫ u in t0..s, N1.r u ≤ ∫ u in t0..s, N2.r u) :
    ∀ s ∈ Icc 0 P.T, N1.r s = N2.r s := by
  have hP : N1.toPrimitives = N2.toPrimitives := h1.trans h2.symm
  have hT1 : N1.T = P.T := by rw [show N1.T = N1.toPrimitives.T from rfl, h1]
  have hT2 : N2.T = P.T := by rw [show N2.T = N2.toPrimitives.T from rfl, h2]
  have habar1 : N1.abar = 0 := by rw [show N1.abar = N1.toPrimitives.abar from rfl, h1]; exact habar
  have habar2 : N2.abar = 0 := by rw [show N2.abar = N2.toPrimitives.abar from rfl, h2]; exact habar
  have hγ1' : N2.γ ≤ 1 := by rw [show N2.γ = N2.toPrimitives.γ from rfl, h2]; exact hγ1
  have hse1 : N1.toPrimitives.SameEcon P := by rw [h1]; exact Primitives.SameEcon.refl P
  have hse2 : N2.toPrimitives.SameEcon P := by rw [h2]; exact Primitives.SameEcon.refl P
  have hTpos : 0 < P.T := by rw [← hT1]; exact N1.hT
  have hrc : ContinuousOn (fun s => N1.r s - N2.r s) (Icc 0 P.T) := by
    rw [← hT1]; exact hcp1.2.sub (by rw [hT1, ← hT2]; exact hcp2.2)
  have hrc1 : ContinuousOn N1.r (Icc 0 P.T) := by rw [← hT1]; exact hcp1.2
  have hrc2 : ContinuousOn N2.r (Icc 0 P.T) := by rw [← hT2]; exact hcp2.2
  have hrI1 : ∀ a b, IntervalIntegrable N1.r volume a b := N1.intervalIntegrable_r
  have hrI2 : ∀ a b, IntervalIntegrable N2.r volume a b := N2.intervalIntegrable_r
  -- equality at a positive date from equality before it
  have hlimeq : ∀ u ∈ Ioc 0 P.T, (∀ s ∈ Ico 0 u, N1.r s = N2.r s) → N1.r u = N2.r u := by
    intro u hu heq
    have hcw := (hrc u ⟨hu.1.le, hu.2⟩).tendsto
    have hseq : Tendsto (fun n : ℕ => u - u / ((n:ℝ) + 2)) atTop (𝓝[Icc 0 P.T] u) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n => ?_⟩
      · have h2 : Tendsto (fun n : ℕ => u / ((n:ℝ) + 2)) atTop (𝓝 0) := by
          have := tendsto_const_div_atTop_nhds_zero_nat u
          have h3 := this.comp (tendsto_add_atTop_nat 2)
          refine h3.congr fun n => ?_
          simp [Function.comp_def]
        have := h2.const_sub u; rwa [sub_zero] at this
      · have hpos : 0 < u / ((n:ℝ) + 2) := div_pos hu.1 (by positivity)
        have hle : u / ((n:ℝ) + 2) ≤ u := div_le_self hu.1.le (by
          have := (Nat.cast_nonneg (α := ℝ) n); linarith)
        exact ⟨by linarith, by linarith [hu.2]⟩
    have hval : ∀ n : ℕ, N1.r (u - u / ((n:ℝ) + 2)) - N2.r (u - u / ((n:ℝ) + 2)) = 0 := by
      intro n
      have hpos : 0 < u / ((n:ℝ) + 2) := div_pos hu.1 (by positivity)
      have hle : u / ((n:ℝ) + 2) ≤ u := div_le_self hu.1.le (by
        have := (Nat.cast_nonneg (α := ℝ) n); linarith)
      rw [heq _ ⟨by linarith, by linarith⟩, sub_self]
    have hl := hcw.comp hseq
    simp only [Function.comp_def, hval] at hl
    have := tendsto_nhds_unique tendsto_const_nhds hl
    linarith
  -- the last date up to which the rate paths coincide
  set S : Set ℝ := {s | s ∈ Icc t0 P.T ∧ ∀ u ∈ Ico 0 s, N1.r u = N2.r u} with hSdef
  have hSne : S.Nonempty := ⟨t0, ⟨le_rfl, ht0.2⟩, hco⟩
  have hSbdd : BddAbove S := ⟨P.T, fun s hs => hs.1.2⟩
  set t1 := sSup S with ht1def
  have ht0t1 : t0 ≤ t1 := le_csSup hSbdd ⟨⟨le_rfl, ht0.2⟩, hco⟩
  have ht1T : t1 ≤ P.T := csSup_le hSne fun s hs => hs.1.2
  have hco1 : ∀ u ∈ Ico 0 t1, N1.r u = N2.r u := by
    intro u hu
    obtain ⟨s, hs, hus⟩ := exists_lt_of_lt_csSup hSne hu.2
    exact hs.2 u ⟨hu.1, hus⟩
  -- the case `t₁ = T`
  by_cases htT : t1 = P.T
  · intro s hs
    rcases eq_or_lt_of_le hs.2 with hsT | hsT
    · rw [hsT]; exact hlimeq P.T ⟨hTpos, le_rfl⟩ (by rw [← htT]; exact hco1)
    · exact hco1 s ⟨hs.1, by rw [htT]; exact hsT⟩
  exfalso
  have ht1T' : t1 < P.T := lt_of_le_of_ne ht1T htT
  have ht10 : 0 ≤ t1 := ht0.1.trans ht0t1
  -- equality on `[0, t₁]` when `t₁ > 0`
  have hco1' : 0 < t1 → ∀ u ∈ Icc 0 t1, N1.r u = N2.r u := fun ht1 u hu => by
    rcases eq_or_lt_of_le hu.2 with h | h
    · rw [h]; exact hlimeq t1 ⟨ht1, ht1T⟩ hco1
    · exact hco1 u ⟨hu.1, h⟩
  -- the ordering from `t₁`
  have hint_eq : ∀ a b, a ≤ b → b ≤ t1 → 0 ≤ a →
      ∫ u in a..b, N1.r u = ∫ u in a..b, N2.r u := by
    intro a b hab hbt ha
    refine intervalIntegral.integral_congr_ae ?_
    have hne : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ t1 := Measure.ae_ne volume t1
    filter_upwards [hne] with x hx hxI
    rw [uIoc_of_le hab] at hxI
    exact hco1 x ⟨by linarith [hxI.1], lt_of_le_of_ne (hxI.2.trans hbt) hx⟩
  have hord1 : ∀ s ∈ Icc t1 P.T, ∫ u in t1..s, N1.r u ≤ ∫ u in t1..s, N2.r u := by
    intro s hs
    have h := hord s ⟨ht0t1.trans hs.1, hs.2⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals (hrI1 t0 t1) (hrI1 t1 s),
      ← intervalIntegral.integral_add_adjacent_intervals (hrI2 t0 t1) (hrI2 t1 s),
      hint_eq t0 t1 ht0t1 le_rfl ht0.1] at h
    linarith
  -- equality at a date from equality just after it
  have hlimeqR : ∀ u ∈ Ico 0 P.T, ∀ ε > 0, (∀ s ∈ Ioo u (u + ε), N1.r s = N2.r s) →
      N1.r u = N2.r u := by
    intro u hu ε hε heq
    have hcw := (hrc u ⟨hu.1, hu.2.le⟩).tendsto
    set ε' := min ε (P.T - u) with hε'def
    have hε' : 0 < ε' := lt_min hε (by linarith [hu.2])
    have hε'1 : ε' ≤ ε := min_le_left _ _
    have hε'2 : ε' ≤ P.T - u := min_le_right _ _
    have hseq : Tendsto (fun n : ℕ => u + ε' / ((n:ℝ) + 2)) atTop (𝓝[Icc 0 P.T] u) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n => ?_⟩
      · have h2 : Tendsto (fun n : ℕ => ε' / ((n:ℝ) + 2)) atTop (𝓝 0) := by
          have := tendsto_const_div_atTop_nhds_zero_nat ε'
          have h3 := this.comp (tendsto_add_atTop_nat 2)
          refine h3.congr fun n => ?_
          simp [Function.comp_def]
        have := h2.const_add u; rwa [add_zero] at this
      · have hpos : 0 < ε' / ((n:ℝ) + 2) := div_pos hε' (by positivity)
        have hle : ε' / ((n:ℝ) + 2) ≤ ε' := div_le_self hε'.le (by
          have := (Nat.cast_nonneg (α := ℝ) n); linarith)
        exact ⟨by linarith [hu.1], by linarith⟩
    have hval : ∀ n : ℕ, N1.r (u + ε' / ((n:ℝ) + 2)) - N2.r (u + ε' / ((n:ℝ) + 2)) = 0 := by
      intro n
      have hpos : 0 < ε' / ((n:ℝ) + 2) := div_pos hε' (by positivity)
      have hle : ε' / ((n:ℝ) + 2) < ε' := div_lt_self hε' (by
        have := (Nat.cast_nonneg (α := ℝ) n); linarith)
      rw [heq _ ⟨by linarith, by linarith⟩, sub_self]
    have hl := hcw.comp hseq
    simp only [Function.comp_def, hval] at hl
    have := tendsto_nhds_unique tendsto_const_nhds hl
    linarith
  -- the paths differ at dates arbitrarily close after `t₁`
  have hstr : ∀ η > 0, ∃ s ∈ Ioo t1 (t1 + η), ∫ u in t1..s, N1.r u < ∫ u in t1..s, N2.r u := by
    intro η hη
    by_contra hcon
    push Not at hcon
    set η' := min η (P.T - t1) with hη'def
    have hη' : 0 < η' := lt_min hη (by linarith)
    have hη'η : η' ≤ η := min_le_left _ _
    have hη'T : η' ≤ P.T - t1 := min_le_right _ _
    set b := t1 + η' / 2 with hbdef
    have hzero : ∀ s ∈ Icc t1 b, ∫ u in t1..s, (N1.r u - N2.r u) = 0 := by
      intro s hs
      rw [intervalIntegral.integral_sub (hrI1 t1 s) (hrI2 t1 s)]
      rcases eq_or_lt_of_le hs.1 with hst | hst
      · rw [← hst]; simp
      · have hle := hord1 s ⟨hs.1, by linarith [hs.2]⟩
        have hge := hcon s ⟨hst, by linarith [hs.2]⟩
        linarith
    have hcont : ContinuousOn (fun u => N1.r u - N2.r u) (Icc t1 b) :=
      hrc.mono (Icc_subset_Icc ht10 (by linarith))
    have hzer := eq_zero_of_integral_zero hcont hzero
    have hb1 : ∀ u ∈ Ioo t1 (t1 + η' / 2), N1.r u = N2.r u := fun u hu => by
      have := hzer u hu; linarith
    have ht1eq : N1.r t1 = N2.r t1 := hlimeqR t1 ⟨ht10, ht1T'⟩ (η' / 2) (by linarith) hb1
    have hmem : t1 + η' / 4 ∈ S := by
      refine ⟨⟨by linarith, by linarith⟩, fun u hu => ?_⟩
      rcases lt_trichotomy u t1 with h | h | h
      · exact hco1 u ⟨hu.1, h⟩
      · rw [h]; exact ht1eq
      · exact hb1 u ⟨h, by linarith [hu.2]⟩
    have := le_csSup hSbdd hmem
    linarith
  -- Proposition 16 at the dates up to `t₁`, and strictly at `t₁`
  have hord_at : ∀ σ ∈ Icc 0 t1, ∀ s ∈ Icc σ P.T, ∫ u in σ..s, N1.r u ≤ ∫ u in σ..s, N2.r u := by
    intro σ hσ s hs
    rcases le_total s t1 with hst | hst
    · exact (hint_eq σ s hs.1 hst hσ.1).le
    · rw [← intervalIntegral.integral_add_adjacent_intervals (hrI1 σ t1) (hrI1 t1 s),
        ← intervalIntegral.integral_add_adjacent_intervals (hrI2 σ t1) (hrI2 t1 s),
        hint_eq σ t1 hσ.2 le_rfl hσ.1]
      linarith [hord1 s ⟨hst, hs.2⟩]
  have hP16w : ∀ σ ∈ Ioo 0 t1, ∀ j b, 0 < b → N2.cfun j b σ ≤ N1.cfun j b σ := fun σ hσ =>
    (P16 N1 N2 hse1 hse2 hcp1 hcp2 σ ⟨hσ.1.le, by linarith [hσ.2]⟩
      (hord_at σ ⟨hσ.1.le, hσ.2.le⟩)).1
  have hstrict : ∀ j a, 0 < a → N2.cfun j a t1 < N1.cfun j a t1 :=
    (P16 N1 N2 hse1 hse2 hcp1 hcp2 t1 ⟨ht10, ht1T'⟩ hord1).2 hstr
  -- continuity of the consumption functions, and households at the limit
  have hcont1 : ∀ j, ContinuousOn (fun q : ℝ × ℝ => N1.cfun j q.1 q.2) N1.DomC :=
    fun j => continuousOn_cfun_of_A2 A2 hse1 hcp1 j
  have hcont2 : ∀ j, ContinuousOn (fun q : ℝ × ℝ => N2.cfun j q.1 q.2) N2.DomC :=
    fun j => continuousOn_cfun_of_A2 A2 hse2 hcp2 j
  have hcc2 : ∀ i b, 0 < b → ContinuousOn (fun τ => N2.cfun i b τ) (Ico 0 N2.T) := fun i b hb =>
    continuousOn_cfun_time_of_A2 A2 hse2 hcp2 i (by rw [habar2]; exact hb)
  have hsupp2 : N2.Supp ν A0 := st_Supp_congr hP hsupp
  have hpop : N2.popP ν = N1.popP ν := st_popP_congr hP.symm ν
  have hy : N2.y = N1.y := by rw [show N2.y = N2.toPrimitives.y from rfl, ← hP]
  have hfoc := limit_foc_pop habar2 hγ1' hcp2.1 hcc2 hsupp2 hc2 hf2 hb2 ho2
  have hfoc' : ∀ᵐ p ∂(N1.popP ν), ∀ᵐ σ ∂(volume.restrict (Ioo 0 N1.T)), N2.pw c2 σ p = 0 →
      ∀ b, 0 < b → N1.y (state p.1.2 σ p.2) ≤ N2.cfun (state p.1.2 σ p.2) b σ := by
    rw [← hpop, hT1, ← hT2, ← hy]; exact hfoc
  have hcl1' : ∀ σ ∈ Icc 0 N1.T, N1.aggW ν c1 σ = B := by rw [hT1]; exact hcl1
  have hcl2' : ∀ σ ∈ Icc 0 N1.T, N2.aggW ν c2 σ = B := by rw [hT1]; exact hcl2
  rcases eq_or_lt_of_le ht10 with ht1z | ht1pos
  · -- `t₁ = 0`: Step 2 at date zero
    have hr0 : N1.r 0 ≤ N2.r 0 := by
      by_contra hlt
      push Not at hlt
      have hcw := hrc 0 ⟨le_rfl, hTpos.le⟩
      rw [Metric.continuousWithinAt_iff] at hcw
      obtain ⟨ε, hε, hεr⟩ := hcw ((N1.r 0 - N2.r 0) / 2) (by linarith)
      set ε' := min (ε / 2) P.T with hε'def
      have hε' : 0 < ε' := lt_min (by linarith) hTpos
      have hpos : 0 < ∫ u in (0:ℝ)..ε', (N1.r u - N2.r u) := by
        refine intervalIntegral.intervalIntegral_pos_of_pos_on ((hrI1 0 ε').sub (hrI2 0 ε'))
          (fun u hu => ?_) hε'
        have hd : dist u 0 < ε := by
          rw [Real.dist_eq, sub_zero, abs_lt]
          constructor <;> linarith [hu.1, hu.2, min_le_left (ε / 2) P.T]
        have := hεr ⟨hu.1.le, by linarith [hu.2, min_le_right (ε / 2) P.T]⟩ hd
        rw [Real.dist_eq, abs_lt] at this
        linarith [this.1]
      rw [intervalIntegral.integral_sub (hrI1 0 ε') (hrI2 0 ε')] at hpos
      have := hord1 ε' ⟨by rw [← ht1z]; exact hε'.le, min_le_right _ _⟩
      rw [← ht1z] at this
      linarith
    have hstrict0 : ∀ j a, 0 < a → N2.cfun j a 0 < N1.cfun j a 0 := by
      intro j a ha
      have := hstrict j a ha
      rwa [← ht1z] at this
    -- consumption at the corner `(0, 0)`, from part (a) of Assumption 2
    have hk1 := fun j => cfun_corner_of_A2 A2 hse1 hcp1 habar1 j
    have hk2 := fun j => cfun_corner_of_A2 A2 hse2 hcp2 habar2 j
    choose L1 _ hL1 using hk1
    choose L2 _ hL2 using hk2
    have hγ1'' : N1.γ ≤ 1 := by rw [show N1.γ = N1.toPrimitives.γ from rfl, h1]; exact hγ1
    have hcc1 : ∀ i b, 0 < b → ContinuousOn (fun τ => N1.cfun i b τ) (Ico 0 N1.T) :=
      fun i b hb => continuousOn_cfun_time_of_A2 A2 hse1 hcp1 i (by rw [habar1]; exact hb)
    have hfoc1 := limit_foc_pop habar1 hγ1'' hcp1.1 hcc1 hsupp hc1 hf1 hb1 ho1
    exact step2_zero hP habar1 hcp1.1 hcp2.1 hsupp hc1 hf1 hb1 ho1 hc2 hf2 hb2 ho2 hB
      hcl1' hcl2' (by rw [hT1]; exact hrc1) (by rw [hT1]; exact hrc2) hr0 hcont1 hcont2
      hL1 hL2 hfoc1 hfoc hstrict0
  · -- `t₁ > 0`: Step 1, then Step 2
    have hW := step1_pop hP habar1 hcp1.1 hcp2.1 hsupp hc1 hf1 hb1 ho1 hc2 hf2 hb2 ho2
      hcl1' hcl2' ⟨ht10, by rw [hT1]; exact ht1T⟩ (hco1' ht1pos) hP16w hfoc'
    exact step2_pos hP habar1 hcp1.1 hcp2.1 hsupp hc1 hf1 hb1 ho1 hc2 hf2 hb2 ho2 hB hcl1'
      ⟨ht1pos, by rw [hT1]; exact ht1T'⟩ (hco1' ht1pos) hW hcont1 hcont2 hstrict

/-- **Theorem 17 (equilibria cannot separate in an ordered way), for the model**, from
Proposition 16 (`Prop16Stmt`, proved in `Prop16Model.lean`). With `a̲ = 0`, `γ ≤ 1` and
Assumption 2, let `g₁` and `g₂` be equilibrium rate paths in the sense of Definition 1 with bond
supply `B > 0`, coinciding (almost everywhere) on `[0, t₀)`, with `R²(t₀, t) ≥ R¹(t₀, t)` for all
`t ∈ [t₀, T]`. Then `g₁ = g₂`.

The paper's `t₀` is the last date up to which the paths coincide; any coincidence date `t₀` with
the ordering works, and the proof passes to the last one. -/
theorem theorem17_of_prop16 (M : Model) (habar : M.abar = 0) (hγ1 : M.γ ≤ 1)
    (A2 : Assumption2 M.toPrimitives) (P16 : Prop16Stmt M.toPrimitives)
    {ν : Measure IState} [IsProbabilityMeasure ν] {A0 B : ℝ} (hsupp : M.Supp ν A0) (hB : 0 < B)
    {g1 g2 : LinftyW (lebesgueOn M.T)} (h1 : M.IsEquilibrium ν B g1)
    (h2 : M.IsEquilibrium ν B g2) {t0 : ℝ} (ht0 : t0 ∈ Icc 0 M.T)
    (hco : ∀ᵐ t ∂volume, t ∈ Ico 0 t0 → ofW (lebesgueOn M.T) g1 t = ofW (lebesgueOn M.T) g2 t)
    (hord : ∀ s ∈ Icc t0 M.T, ∫ u in t0..s, ofW (lebesgueOn M.T) g1 u ≤
      ∫ u in t0..s, ofW (lebesgueOn M.T) g2 u) : g1 = g2 := by
  obtain ⟨hr1, c1, hc1, hf1, hb1, ho1, hcl1⟩ := h1
  obtain ⟨hr2, c2, hc2, hf2, hb2, ho2, hcl2⟩ := h2
  have htl1 := rateModel_tail (M := M) g1
  have htl2 := rateModel_tail (M := M) g2
  have hs1 : (M.rateModel g1).Supp ν A0 := hsupp
  have hs2 : (M.rateModel g2).Supp ν A0 := hsupp
  have ha1 : (M.rateModel g1).abar = 0 := habar
  have ha2 : (M.rateModel g2).abar = 0 := habar
  obtain ⟨rt1, -, hrt1c, -, hrt1ae, -, -⟩ := lemma13_Jr ha1 htl1 hs1 hc1 hf1 ho1 hB hcl1
  obtain ⟨rt2, -, hrt2c, -, hrt2ae, -, -⟩ := lemma13_Jr ha2 htl2 hs2 hc2 hf2 ho2 hB hcl2
  have hb1' := l13_mem_band_of_version hrt1c hrt1ae
  have hb2' := l13_mem_band_of_version hrt2c hrt2ae
  obtain ⟨N1, hN1⟩ : ∃ N, N = (M.rateModel g1).l13_withRate rt1 hrt1c hb1' := ⟨_, rfl⟩
  obtain ⟨N2, hN2⟩ : ∃ N, N = (M.rateModel g2).l13_withRate rt2 hrt2c hb2' := ⟨_, rfl⟩
  have hp1 : N1.toPrimitives = (M.rateModel g1).toPrimitives := by rw [hN1]; rfl
  have hp2 : N2.toPrimitives = (M.rateModel g2).toPrimitives := by rw [hN2]; rfl
  have hP1 : N1.toPrimitives = M.toPrimitives := hp1
  have hP2 : N2.toPrimitives = M.toPrimitives := hp2
  have hR1 : ∀ t, N1.R t = (M.rateModel g1).R t := fun t => by
    rw [hN1]; exact l13_withRate_R hrt1ae t
  have hR2 : ∀ t, N2.R t = (M.rateModel g2).R t := fun t => by
    rw [hN2]; exact l13_withRate_R hrt2ae t
  have hcp1 : N1.ContPath := by
    rw [hN1]; exact ⟨l13_withRate_tail htl1, l13_withRate_continuousOn⟩
  have hcp2 : N2.ContPath := by
    rw [hN2]; exact ⟨l13_withRate_tail htl2, l13_withRate_continuousOn⟩
  -- the plans are optimal for the models with continuous rate paths
  have hfN1 : N1.PFeas ν c1 := (t17_pfeas_congrR hp1 hR1 ν c1).mpr hf1
  have hfN2 : N2.PFeas ν c2 := (t17_pfeas_congrR hp2 hR2 ν c2).mpr hf2
  have hJN1 := t17_Jr_congrR hp1 hR1 ν c1
  have hJN2 := t17_Jr_congrR hp2 hR2 ν c2
  have hVN1 := t17_Vr_congrR hp1 hR1 ν
  have hVN2 := t17_Vr_congrR hp2 hR2 ν
  have hbN1 : N1.Jr ν c1 ≠ ⊥ := by rw [hJN1]; exact hb1
  have hbN2 : N2.Jr ν c2 ≠ ⊥ := by rw [hJN2]; exact hb2
  have hoN1 : N1.Jr ν c1 = N1.Vr ν := by rw [hJN1, hVN1]; exact ho1
  have hoN2 : N2.Jr ν c2 = N2.Vr ν := by rw [hJN2, hVN2]; exact ho2
  have hclN1 : ∀ σ ∈ Icc 0 M.T, N1.aggW ν c1 σ = B := fun σ hσ => by
    rw [l13_aggW_congrR hp1 hR1]; exact hcl1 σ hσ
  have hclN2 : ∀ σ ∈ Icc 0 M.T, N2.aggW ν c2 σ = B := fun σ hσ => by
    rw [l13_aggW_congrR hp2 hR2]; exact hcl2 σ hσ
  have hsN1 : N1.Supp ν A0 := st_Supp_congr hP1.symm hsupp
  -- the rate paths of the new models are the equilibrium rate paths almost everywhere
  have hT1 : (M.rateModel g1).T = M.T := rfl
  have hNr1 : ∀ᵐ t ∂volume, t ∈ Icc 0 M.T → N1.r t = ofW (lebesgueOn M.T) g1 t := by
    have hr1' := (ae_restrict_iff' measurableSet_Icc).mp hr1
    filter_upwards [hrt1ae, hr1'] with t e1 e2 ht
    rw [hN1, l13_withRate_r_of_mem (M := M.rateModel g1) ht, e1 ht]; exact e2 ht
  have hNr2 : ∀ᵐ t ∂volume, t ∈ Icc 0 M.T → N2.r t = ofW (lebesgueOn M.T) g2 t := by
    have hr2' := (ae_restrict_iff' measurableSet_Icc).mp hr2
    filter_upwards [hrt2ae, hr2'] with t e1 e2 ht
    rw [hN2, l13_withRate_r_of_mem (M := M.rateModel g2) ht, e1 ht]; exact e2 ht
  have hNT1 : N1.T = M.T := by rw [show N1.T = N1.toPrimitives.T from rfl, hP1]
  have hNT2 : N2.T = M.T := by rw [show N2.T = N2.toPrimitives.T from rfl, hP2]
  have hrc1 : ContinuousOn N1.r (Icc 0 M.T) := by rw [← hNT1]; exact hcp1.2
  have hrc2 : ContinuousOn N2.r (Icc 0 M.T) := by rw [← hNT2]; exact hcp2.2
  -- the hypotheses for the continuous rate paths
  have hco' : ∀ s ∈ Ico 0 t0, N1.r s = N2.r s := by
    intro s hs
    have ht0pos : 0 < t0 := lt_of_le_of_lt hs.1 hs.2
    have hsub : Icc 0 t0 ⊆ Icc 0 M.T := Icc_subset_Icc le_rfl ht0.2
    refine l13_eqOn_of_ae_eq ht0pos (hrc1.mono hsub) (hrc2.mono hsub) ?_ s ⟨hs.1, hs.2.le⟩
    have hne : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ t0 := Measure.ae_ne volume t0
    filter_upwards [hco, hNr1, hNr2, hne] with t e e1 e2 hne ht
    rw [e1 (hsub ht), e2 (hsub ht)]
    exact e ⟨ht.1, lt_of_le_of_ne ht.2 hne⟩
  have hord' : ∀ s ∈ Icc t0 M.T, ∫ u in t0..s, N1.r u ≤ ∫ u in t0..s, N2.r u := by
    intro s hs
    have e1 : ∫ u in t0..s, N1.r u = ∫ u in t0..s, ofW (lebesgueOn M.T) g1 u := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [hNr1] with u hu huI
      rw [uIoc_of_le hs.1] at huI
      exact hu ⟨by linarith [huI.1, ht0.1], huI.2.trans hs.2⟩
    have e2 : ∫ u in t0..s, N2.r u = ∫ u in t0..s, ofW (lebesgueOn M.T) g2 u := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [hNr2] with u hu huI
      rw [uIoc_of_le hs.1] at huI
      exact hu ⟨by linarith [huI.1, ht0.1], huI.2.trans hs.2⟩
    rw [e1, e2]; exact hord s hs
  have heq := theorem17_models habar hγ1 A2 P16 hP1 hP2 hcp1 hcp2 hsN1 hc1 hfN1 hbN1 hoN1
    hc2 hfN2 hbN2 hoN2 hB hclN1 hclN2 ht0 hco' hord'
  apply (ofW (lebesgueOn M.T)).injective
  apply Lp.ext
  filter_upwards [ae_restrict_of_ae hNr1, ae_restrict_of_ae hNr2,
    ae_restrict_mem measurableSet_Icc] with t e1 e2 ht
  rw [← e1 ht, ← e2 ht]
  exact heq t ht

end Model

end MFG.Household
