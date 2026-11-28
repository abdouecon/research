import MFGExistence.Schwarz
import MFGExistence.Lemma15PDE
import MFGExistence.HJBClassical
import MFGExistence.Prop11iLimit

/-!
# Consequences of Assumption 2

The pointwise steps of the proof of Lemma 15 (`Lemma15PDE.lean`, `HJBClassical.lean`) work with the
regularity bundle `Regular` and the facts `MixedDeriv` and `ThirdDeriv`. This file derives all of
them from Assumption 2 as stated in the paper (v13):

* `contDiffOn_v_of_A2`: `v_j` is continuously differentiable on `(a̲, ∞) × (0, T)`, because its
  partial derivatives `∂ₐv` and `∂ₜv` exist and are continuous there (part (a));
* `regular_of_A2`: the bundle `Regular`;
* `mixedDeriv_of_A2`: `∂ₐ∂ₜv = ∂ₜ∂ₐv`, by Schwarz's theorem from part (a);
* `thirdDeriv_of_A2`: `∂ₐ∂ₜμ = ∂ₜ∂ₐμ`, by Schwarz's theorem applied to `μ = ∂ₐv`;
* `continuousOn_cfun_of_A2`, `continuousOn_cderiv_of_A2`, `continuousOn_Nfun_of_A2`:
  consumption, the marginal propensity to consume and `N` are continuous on `(a̲, ∞) × [0, T)`;
* `cderiv_pos_of_A2`: `∂ₐc > 0` above the limit (part (b), `∂ₐ²v < 0`).

It also proves that the value at a date depends only on the rate path from that date on
(`v_congr_tail`), which gives `ζ = 0` at the dates after which a direction vanishes.
-/

namespace MFG.Household

open MeasureTheory ProbabilityTheory Set Real Filter Topology

namespace Model

/-! ## The value at a date depends only on the later rates -/

/-- The cumulative return from `s` over `[s, s + σ]` depends only on the rates on `[s, s + σ]`. -/
lemma Dt_eq_of_eqOn {M1 M2 : Model} {s : ℝ} (hr : ∀ u, s ≤ u → M1.r u = M2.r u) {σ : ℝ}
    (hσ : 0 ≤ σ) : M1.Dt s σ = M2.Dt s σ := by
  unfold Dt
  rw [M1.R_sub, M2.R_sub]
  refine intervalIntegral.integral_congr fun u hu => ?_
  rw [uIcc_of_le (by linarith)] at hu
  exact hr u hu.1

/-- Wealth at an elapsed time `σ ≥ 0` depends only on the cumulative return on `[0, σ]`. -/
lemma wealth_congr_D {y : Bool → ℝ} {D1 D2 : ℝ → ℝ} (hD : ∀ σ, 0 ≤ σ → D1 σ = D2 σ) (a : ℝ)
    (j : Bool) (c : ℝ → Path → ℝ) {σ : ℝ} (hσ : 0 ≤ σ) (ω : Path) :
    wealth y D1 a j c σ ω = wealth y D2 a j c σ ω := by
  unfold wealth
  rw [hD σ hσ]
  congr 2
  refine intervalIntegral.integral_congr fun τ hτ => ?_
  rw [uIcc_of_le hσ] at hτ
  simp only [hD τ hτ.1]

/-- Feasibility from date `s` depends on the rate path only through the cumulative return from
`s`. -/
lemma feasible_congr_Dt {M1 M2 : Model} (hP : M1.toPrimitives = M2.toPrimitives) {s : ℝ}
    (hD : ∀ σ, 0 ≤ σ → M1.Dt s σ = M2.Dt s σ) (a : ℝ) (j : Bool) (c : ℝ → Path → ℝ) :
    M1.Feasible s a j c ↔ M2.Feasible s a j c := by
  have hPj : M1.P j = M2.P j := congrArg (fun Q : Primitives => Q.P j) hP
  have hT : M1.T = M2.T := congrArg Primitives.T hP
  have hab : M1.abar = M2.abar := congrArg Primitives.abar hP
  have hy : M1.y = M2.y := congrArg Primitives.y hP
  unfold Feasible FeasibleOn
  rw [hPj, hT, hab, hy]
  refine Filter.eventually_congr (ae_of_all _ fun ω => and_congr_right fun _ => ?_)
  refine forall₂_congr fun σ hσ => ?_
  rw [wealth_congr_D hD a j c hσ.1 ω]

/-- The terminal payoff from date `s ≤ T` depends on the rate path only through the cumulative
return from `s`. -/
lemma term_congr_Dt {M1 M2 : Model} (hP : M1.toPrimitives = M2.toPrimitives) {s : ℝ}
    (hs : s ≤ M1.T) (hD : ∀ σ, 0 ≤ σ → M1.Dt s σ = M2.Dt s σ) (a : ℝ) (j : Bool)
    (c : ℝ → Path → ℝ) : M1.term s a j c = M2.term s a j c := by
  have hT : M1.T = M2.T := congrArg Primitives.T hP
  have hy : M1.y = M2.y := congrArg Primitives.y hP
  have hvinf : M1.vinf = M2.vinf := congrArg Primitives.vinf hP
  funext ω
  unfold term
  rw [wealth_congr_D hD a j c (by linarith) ω, hT, hy, hvinf]

/-- The objective from date `s ≤ T` depends on the rate path only through the cumulative return
from `s`. -/
lemma obj_congr_Dt {M1 M2 : Model} (hP : M1.toPrimitives = M2.toPrimitives) {s : ℝ}
    (hs : s ≤ M1.T) (hD : ∀ σ, 0 ≤ σ → M1.Dt s σ = M2.Dt s σ) (a : ℝ) (j : Bool)
    (c : ℝ → Path → ℝ) : M1.obj s a j c = M2.obj s a j c := by
  have hterm := term_congr_Dt hP hs hD a j c
  have hmeas : M1.meas = M2.meas := by
    funext j H; unfold meas; rw [congrArg Primitives.P hP]
  have hrun : M1.run = M2.run := congrArg Primitives.run hP
  have hpos : M1.PosCons = M2.PosCons := congrArg Primitives.PosCons hP
  have hT : M1.T = M2.T := congrArg Primitives.T hP
  have hρ : M1.ρ = M2.ρ := congrArg Primitives.ρ hP
  have hPj : M1.P j = M2.P j := congrArg (fun Q : Primitives => Q.P j) hP
  unfold obj
  rw [hterm, hmeas, hrun, hpos, hT, hρ, hPj]

/-- **The value at date `s ≤ T` depends only on the rate path from `s` on.** -/
theorem v_congr_tail {M1 M2 : Model} (hP : M1.toPrimitives = M2.toPrimitives) {s : ℝ}
    (hs : s ≤ M1.T) (hr : ∀ u, s ≤ u → M1.r u = M2.r u) (j : Bool) (a : ℝ) :
    M1.v j a s = M2.v j a s := by
  have hD : ∀ σ, 0 ≤ σ → M1.Dt s σ = M2.Dt s σ := fun σ hσ => Dt_eq_of_eqOn hr hσ
  unfold v
  refine iSup_congr fun c => ?_
  rw [obj_congr_Dt hP hs hD a j c]
  exact iSup_congr_Prop (and_congr_right fun _ => feasible_congr_Dt hP hD a j c) fun _ => rfl

/-! ## Assumption 2 and the regularity bundle -/

variable {P : Primitives}

/-- Under Assumption 2, `v_j` is continuously differentiable on `(a̲, ∞) × (0, T)`: its partial
derivatives exist and are continuous there (part (a) and Proposition 11 (i)). -/
theorem contDiffOn_v_of_A2 (A2 : Assumption2 P) {M : Model} (hP : M.toPrimitives.SameEcon P)
    (hM : M.ContPath) (j : Bool) :
    ContDiffOn ℝ 1 (fun p : ℝ × ℝ => (M.v j p.1 p.2).toReal) M.Dom := by
  obtain ⟨vt, _vat, _va2t, hder, hvt, -, -⟩ := A2.deriv_t M hP hM j
  have hcv := (A2.cont_a M hP hM j).1
  refine contDiffOn_of_partials (f := fun x s => (M.v j x s).toReal) (f1 := M.vderiv j)
    (f2 := vt) M.isOpen_Dom (fun q hq => ?_) (fun q hq => (hder q hq).1)
    (hcv.mono M.Dom_subset_DomC) (hvt.mono M.Dom_subset_DomC)
  exact M.hasDerivAt_v hq.2.1.le hq.2.2 hq.1 j

/-- **The regularity bundle from Assumption 2**, for every set of primitives with the economy of
`P`. -/
theorem regular_of_A2 (A2 : Assumption2 P) {Q : Primitives} (hQ : Q.SameEcon P) : Regular Q where
  twice := fun M hMQ hM j a t ha ht => by
    subst hMQ
    exact (A2.deriv_a M hQ hM j (a, t) ⟨ha, ht⟩).1
  smooth := fun M hMQ hM j => by
    subst hMQ
    exact ⟨contDiffOn_v_of_A2 A2 hQ hM j,
      (A2.cont_a M hQ hM j).2.1.mono M.Dom_subset_DomC⟩
  concave := fun M hMQ hM j t ht => by
    subst hMQ
    exact A2.concave M hQ hM j t ht
  rate := fun M hMQ hM hin h hd hh j a t ha ht => by
    subst hMQ
    obtain ⟨ζ, ζa, ζt, hζ⟩ := A2.rate M hQ hM h hd
    have hμ := ((hζ j).1 (a, t) ⟨ha, ht⟩).1
    -- the perturbations in the band of `M` and in the widened band agree near `ε = 0`
    have hev : ∀ᶠ ε in 𝓝 (0 : ℝ), (M.perturb h hh ε).vderiv j a t =
        (M.pert h hd.meas ε).vderiv j a t := by
      filter_upwards [M.eventually_perturb_r hin hh hd.bdd,
        M.widen.eventually_perturb_r M.widen_inner hd.meas hd.bdd] with ε h1 h2
      have hr : (M.perturb h hh ε).r = (M.pert h hd.meas ε).r := by
        funext s; rw [h1 s]; unfold pert; rw [h2 s]; rfl
      rw [vderiv_congr_econ (M1 := M.perturb h hh ε) (M2 := M.pert h hd.meas ε)
        M.widen_sameEcon.symm hr]
    have hμ' : HasDerivAt (fun ε => (M.perturb h hh ε).vderiv j a t) (ζ j a t) 0 :=
      hμ.congr_of_eventuallyEq hev
    have hpos : 0 < (M.perturb h hh 0).vderiv j a t := by
      rw [perturb_zero]; exact M.vderiv_pos ht.1 ht.2 ha j
    exact (hμ'.rpow_const (p := -1 / M.γ) (Or.inl hpos.ne')).differentiableAt

/-- **The mixed derivative, from part (a) by Schwarz's theorem**: `∂ₐ∂ₜv = ∂ₜ∂ₐv` above the limit
before `T`. -/
theorem mixedDeriv_of_A2 (A2 : Assumption2 P) {Q : Primitives} (hQ : Q.SameEcon P) :
    MixedDeriv Q := by
  intro M hMQ hM j p hp
  subst hMQ
  obtain ⟨vt, vat, _va2t, hder, -, hvat, -⟩ := A2.deriv_t M hQ hM j
  have hvm : ∀ q ∈ M.Dom, M.vmixed j q.1 q.2 = vat q.1 q.2 := fun q hq =>
    (hder q hq).2.1.deriv
  have hvtime : ∀ q ∈ M.Dom, M.vtime j q.1 q.2 = vt q.1 q.2 := fun q hq =>
    (hder q hq).1.deriv
  refine ⟨by rw [hvm p hp]; exact (hder p hp).2.1, ?_⟩
  have hc : ContinuousAt (fun q : ℝ × ℝ => vat q.1 q.2) p :=
    hvat.continuousAt (mem_of_superset (M.isOpen_Dom.mem_nhds hp) M.Dom_subset_DomC)
  have hS := MFG.hasDerivAt_mixed_of_continuousAt (f := fun x s => (M.v j x s).toReal)
    (f1 := M.vderiv j) (f2 := M.vtime j) (f12 := vat) M.isOpen_Dom hp
    (fun q hq => M.hasDerivAt_v hq.2.1.le hq.2.2 hq.1 j)
    (fun q hq => by rw [hvtime q hq]; exact (hder q hq).1)
    (fun q hq => (hder q hq).2.1) hc
  rw [hvm p hp]
  exact hS

/-- **The mixed derivatives of `μ = ∂ₐv`, from part (a) by Schwarz's theorem**:
`∂ₐ∂ₜμ = ∂ₜ∂ₐμ` above the limit before `T`, and `∂ₐ³v` exists. -/
theorem thirdDeriv_of_A2 (A2 : Assumption2 P) {Q : Primitives} (hQ : Q.SameEcon P) :
    ThirdDeriv Q := by
  intro M hMQ hM j p hp
  subst hMQ
  obtain ⟨_vt, vat, va2t, hder, -, -, hva2t⟩ := A2.deriv_t M hQ hM j
  have hvm : ∀ q ∈ M.Dom, M.vmixed j q.1 q.2 = vat q.1 q.2 := fun q hq =>
    (hder q hq).2.1.deriv
  have hc : ContinuousAt (fun q : ℝ × ℝ => va2t q.1 q.2) p :=
    hva2t.continuousAt (mem_of_superset (M.isOpen_Dom.mem_nhds hp) M.Dom_subset_DomC)
  have hS := MFG.hasDerivAt_mixed_of_continuousAt (f := M.vderiv j) (f1 := M.vderiv2 j)
    (f2 := M.vmixed j) (f12 := va2t) M.isOpen_Dom hp
    (fun q hq => (A2.deriv_a M hQ hM j q (M.Dom_subset_DomC hq)).1)
    (fun q hq => by rw [hvm q hq]; exact (hder q hq).2.1)
    (fun q hq => (hder q hq).2.2) hc
  have hm2 : M.vmixed2 j p.1 p.2 = va2t p.1 p.2 := hS.deriv
  refine ⟨(A2.deriv_a M hQ hM j p (M.Dom_subset_DomC hp)).2, ?_, ?_⟩
  · rw [hm2]; exact hS
  · rw [hm2]; exact (hder p hp).2.2

/-! ## Continuity of consumption, of `∂ₐc` and of `N` -/

/-- Under Assumption 2, consumption is continuous on `(a̲, ∞) × [0, T)`. -/
theorem continuousOn_cfun_of_A2 (A2 : Assumption2 P) {M : Model} (hP : M.toPrimitives.SameEcon P)
    (hM : M.ContPath) (j : Bool) :
    ContinuousOn (fun p : ℝ × ℝ => M.cfun j p.1 p.2) M.DomC := by
  have hv := (A2.cont_a M hP hM j).1
  exact hv.rpow_const fun p hp => Or.inl (M.vderiv_pos hp.2.1 hp.2.2 hp.1 j).ne'

/-- Under Assumption 2, `∂ₐc` is continuous on `(a̲, ∞) × [0, T)`. -/
theorem continuousOn_cderiv_of_A2 (A2 : Assumption2 P) {M : Model}
    (hP : M.toPrimitives.SameEcon P) (hM : M.ContPath) (j : Bool) :
    ContinuousOn (fun p : ℝ × ℝ => M.cderiv j p.1 p.2) M.DomC := by
  obtain ⟨hv, hv2, -⟩ := A2.cont_a M hP hM j
  have hexpr : ContinuousOn (fun p : ℝ × ℝ =>
      -1 / M.γ * M.vderiv j p.1 p.2 ^ (-1 / M.γ - 1) * M.vderiv2 j p.1 p.2) M.DomC :=
    (continuousOn_const.mul (hv.rpow_const fun p hp =>
      Or.inl (M.vderiv_pos hp.2.1 hp.2.2 hp.1 j).ne')).mul hv2
  refine hexpr.congr fun p hp => ?_
  exact M.cderiv_eq hp.2.1 hp.2.2 hp.1 (A2.deriv_a M hP hM j p hp).1

/-- Under Assumption 2, `N = μ + a ∂ₐμ` is continuous on `(a̲, ∞) × [0, T)`. -/
theorem continuousOn_Nfun_of_A2 (A2 : Assumption2 P) {M : Model} (hP : M.toPrimitives.SameEcon P)
    (hM : M.ContPath) (j : Bool) :
    ContinuousOn (fun p : ℝ × ℝ => M.Nfun j p.1 p.2) M.DomC := by
  obtain ⟨hv, hv2, -⟩ := A2.cont_a M hP hM j
  exact hv.add (continuousOn_fst.mul hv2)

/-- Under Assumption 2, `∂ₐN = 2 ∂ₐμ + a ∂ₐ²μ` is continuous on `(a̲, ∞) × [0, T)`. -/
theorem continuousOn_Nda_of_A2 (A2 : Assumption2 P) {M : Model} (hP : M.toPrimitives.SameEcon P)
    (hM : M.ContPath) (j : Bool) :
    ContinuousOn (fun p : ℝ × ℝ => M.Nda j p.1 p.2) M.DomC := by
  obtain ⟨-, hv2, hv3⟩ := A2.cont_a M hP hM j
  exact (continuousOn_const.mul hv2).add (continuousOn_fst.mul hv3)

/-- **The marginal propensity to consume is positive** under part (b) of Assumption 2:
`∂ₐc = ∂ₐ²v / u''(c) > 0`. -/
theorem cderiv_pos_of_A2 (A2 : Assumption2 P) {M : Model} (hP : M.toPrimitives.SameEcon P)
    (hM : M.ContPath) {j : Bool} {p : ℝ × ℝ} (hp : p ∈ M.DomC) : 0 < M.cderiv j p.1 p.2 := by
  have hd := (A2.deriv_a M hP hM j p hp).1
  rw [M.cderiv_eq hp.2.1 hp.2.2 hp.1 hd]
  have hμ := M.vderiv_pos hp.2.1 hp.2.2 hp.1 j
  have h1 : -1 / M.γ < 0 := div_neg_of_neg_of_pos (by norm_num) M.hγ
  have h2 : 0 < M.vderiv j p.1 p.2 ^ (-1 / M.γ - 1) := rpow_pos_of_pos hμ _
  exact mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos h1 h2) (A2.neg_a2 M hP hM j p hp)

/-- **Consumption at the corner** under Assumption 2 (with `a̲ = 0`): `c_j(a, t)` has a limit
`L ≥ 0` as `(a, t) → (0, 0)` above the limit, because `∂ₐv_j` extends continuously to the limit
(part (a)) and the extension is positive there. -/
theorem cfun_corner_of_A2 (A2 : Assumption2 P) {M : Model} (hP : M.toPrimitives.SameEcon P)
    (hM : M.ContPath) (habar : M.abar = 0) (j : Bool) :
    ∃ L : ℝ, 0 ≤ L ∧ Tendsto (fun q : ℝ × ℝ => M.cfun j q.1 q.2) (𝓝[M.DomC] (0, 0)) (𝓝 L) := by
  obtain ⟨m, hmc, hmeq⟩ := A2.ext_a M hP hM j
  have hT := M.hT
  have h0 : ((0 : ℝ), (0 : ℝ)) ∈ Ici M.abar ×ˢ Ico 0 M.T :=
    ⟨show M.abar ≤ 0 by rw [habar], le_rfl, hT⟩
  -- the extension is positive at the corner
  have hm0 : 0 < m 0 0 := by
    have hcw := (hmc (0, 0) h0).tendsto
    have hseq : Tendsto (fun a : ℝ => ((a, 0) : ℝ × ℝ)) (𝓝[>] 0)
        (𝓝[Ici M.abar ×ˢ Ico 0 M.T] (0, 0)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · exact ((continuous_id.prodMk continuous_const).tendsto 0).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with a ha
        exact ⟨show M.abar ≤ a by rw [habar]; exact (mem_Ioi.mp ha).le, le_rfl, hT⟩
    have hlim := hcw.comp hseq
    have hpos1 : 0 < M.vderiv j 1 0 :=
      M.vderiv_pos le_rfl hT (by rw [habar]; exact one_pos) j
    refine lt_of_lt_of_le hpos1 (ge_of_tendsto hlim ?_)
    filter_upwards [Ioo_mem_nhdsGT (one_pos : (0 : ℝ) < 1)] with a ha
    simp only [Function.comp_apply]
    rw [hmeq (a, 0) ⟨show M.abar < a by rw [habar]; exact ha.1, le_rfl, hT⟩]
    exact M.vderiv_antitone le_rfl hT j (show M.abar < a by rw [habar]; exact ha.1)
      (show M.abar < 1 by rw [habar]; exact one_pos) ha.2.le
  refine ⟨m 0 0 ^ (-1 / M.γ), (rpow_pos_of_pos hm0 _).le, ?_⟩
  have hcont : ContinuousWithinAt (fun q : ℝ × ℝ => m q.1 q.2 ^ (-1 / M.γ))
      (Ici M.abar ×ˢ Ico 0 M.T) (0, 0) :=
    (hmc (0, 0) h0).rpow_const (Or.inl hm0.ne')
  have hsub : M.DomC ⊆ Ici M.abar ×ˢ Ico 0 M.T := prod_mono Ioi_subset_Ici_self subset_rfl
  have ht := (hcont.mono hsub).tendsto
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with q hq
  change m q.1 q.2 ^ (-1 / M.γ) = M.vderiv j q.1 q.2 ^ (-1 / M.γ)
  rw [hmeq q hq]

end Model

end MFG.Household
