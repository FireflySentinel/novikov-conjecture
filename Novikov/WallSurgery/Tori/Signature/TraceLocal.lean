module

public import Novikov.WallSurgery.Tori.Signature.TraceInterior
public import Novikov.WallSurgery.Tori.Signature.TraceProfile
public import Novikov.StableHomeomorphism.End.Cut.Disc

@[expose] public section

noncomputable section

open Set Function Metric Topology Filter TopologicalSpace
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Tori.SurgeryTrace

open SmoothCobordism (closedModel)

theorem exists_chart_eqOn {E H E' H' M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'} [TopologicalSpace M]
    [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace H' N] {f : M → N} {x : M}
    (hf : IsLocalDiffeomorphAt I J ∞ f x) :
    ∃ Φ : PartialDiffeomorph I J M N ∞, x ∈ Φ.source ∧ EqOn f Φ Φ.source := by
  refine ⟨hf.localInverse.symm, hf.localInverse_mem_target, fun y hy => ?_⟩
  have h₁ : hf.localInverse (hf.localInverse.symm y) = y :=
    hf.localInverse.toPartialEquiv.right_inv hy
  have h₂ := hf.localInverse_eqOn_right (hf.localInverse.toPartialEquiv.map_target hy)
  change f (hf.localInverse (hf.localInverse.symm y)) = hf.localInverse.symm y at h₂
  rwa [h₁] at h₂

theorem isLocalDiffeomorphAt_of_comp {E H E' H' E'' H'' M N P : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] [NormedAddCommGroup E''] [NormedSpace ℝ E''] [TopologicalSpace H'']
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
    {K : ModelWithCorners ℝ E'' H''} [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N]
    [ChartedSpace H' N] [TopologicalSpace P] [ChartedSpace H'' P] {g : M → N} {f : N → P} {x : M}
    (hg : IsLocalDiffeomorphAt I J ∞ g x) (h : IsLocalDiffeomorphAt I K ∞ (f ∘ g) x) :
    IsLocalDiffeomorphAt J K ∞ f (g x) := by
  have back : hg.localInverse (g x) = x := hg.localInverse_left_inv hg.localInverse_mem_target
  have second : IsLocalDiffeomorphAt I K ∞ (f ∘ g) (hg.localInverse (g x)) := by rwa [back]
  refine isLocalDiffeomorphAt_congr (IsLocalDiffeomorphAt.comp (K := K) (P := P)
    hg.localInverse_isLocalDiffeomorphAt second) ?_
  filter_upwards [hg.localInverse_eventuallyEq_right] with y hy
  exact (congrArg f hy).symm

variable {m r q : ℕ}

theorem isLocalDiffeomorphAt_cylMap {M N : Type} [TopologicalSpace M]
    [ChartedSpace (Fin (m + 1) → ℝ) M] [IsManifold (closedModel (m + 1)) ∞ M]
    [TopologicalSpace N] [ChartedSpace (Fin (m + 1) → ℝ) N] [IsManifold (closedModel (m + 1)) ∞ N]
    {f : M → N} {x : M}
    (hf : IsLocalDiffeomorphAt (closedModel (m + 1)) (closedModel (m + 1)) ∞ f x) (c τ : ℝ) {k : ℝ}
    (hk : k ≠ 0) :
    IsLocalDiffeomorphAt (closedModel (m + 1 + 1)) (closedModel (m + 1 + 1)) ∞
      (fun p : Cyl M => (cylMk (c + k * cylHeight p) (f (cylBase p)) : Cyl N)) (cylMk τ x) := by
  obtain ⟨Φ, hx, he⟩ := exists_chart_eqOn hf
  refine isLocalDiffeomorphAt_of_inverse
    (g := fun p : Cyl N => (cylMk ((cylHeight p - c) / k) (Φ.symm (cylBase p)) : Cyl M))
    (S := cylBase ⁻¹' Φ.source) (T := cylBase ⁻¹' Φ.target)
    (Φ.open_source.preimage continuous_cylBase) (Φ.open_target.preimage continuous_cylBase) hx
    (fun p hp => ?_) (fun p hp => ?_) ?_ ?_
  · have e : f (cylBase p) = Φ (cylBase p) := he hp
    refine ⟨show f (cylBase p) ∈ Φ.target from e ▸ Φ.map_source' hp, ?_⟩
    change (cylMk ((c + k * cylHeight p - c) / k) (Φ.symm (f (cylBase p))) : Cyl M) = p
    rw [e, add_sub_cancel_left, mul_div_cancel_left₀ _ hk,
      show Φ.symm (Φ (cylBase p)) = cylBase p from Φ.left_inv' hp, cylMk_eta]
  · have s : Φ.symm (cylBase p) ∈ Φ.source := Φ.map_target' hp
    refine ⟨s, ?_⟩
    change (cylMk (c + k * ((cylHeight p - c) / k)) (f (Φ.symm (cylBase p))) : Cyl N) = p
    rw [mul_div_cancel₀ _ hk, add_sub_cancel, he s,
      show Φ (Φ.symm (cylBase p)) = cylBase p from Φ.right_inv' hp, cylMk_eta]
  · intro p hp
    refine ContMDiffAt.contMDiffWithinAt ?_
    have l : ContDiff ℝ ∞ fun t : ℝ => c + k * t :=
      contDiff_const.add (contDiff_const.mul contDiff_id)
    have base : ContMDiffAt (closedModel (m + 1)) (closedModel (m + 1)) ∞ f (cylBase p) :=
      (Φ.contMDiffOn_toFun.contMDiffAt (Φ.open_source.mem_nhds hp)).congr_of_eventuallyEq
        (he.eventuallyEq_of_mem (Φ.open_source.mem_nhds hp))
    exact contMDiffAt_cylMk (l.contMDiff.contMDiffAt.comp p contMDiff_cylHeight.contMDiffAt)
      (base.comp p contMDiff_cylBase.contMDiffAt)
  · intro p hp
    refine ContMDiffAt.contMDiffWithinAt ?_
    have l : ContDiff ℝ ∞ fun t : ℝ => (t - c) / k :=
      (contDiff_id.sub contDiff_const).div_const k
    have base : ContMDiffAt (closedModel (m + 1)) (closedModel (m + 1)) ∞ Φ.symm (cylBase p) :=
      Φ.contMDiffOn_invFun.contMDiffAt (Φ.open_target.mem_nhds hp)
    exact contMDiffAt_cylMk (l.contMDiff.contMDiffAt.comp p contMDiff_cylHeight.contMDiffAt)
      (base.comp p contMDiff_cylBase.contMDiffAt)

abbrev Box (r q : ℕ) := (Fin r → ℝ) × (EuclideanSpace ℝ (Fin q) × ℝ)

theorem isLocalDiffeomorphAt_boxCyl {M : Type} [TopologicalSpace M]
    [ChartedSpace (Fin (m + 1) → ℝ) M] [IsManifold (closedModel (m + 1)) ∞ M]
    {g : (Fin r → ℝ) × EuclideanSpace ℝ (Fin q) → M} {t : Fin r → ℝ}
    {w : EuclideanSpace ℝ (Fin q)}
    (hg : IsLocalDiffeomorphAt (𝓘(ℝ, Fin r → ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin q)))
      (closedModel (m + 1)) ∞ g (t, w)) (h : ℝ) :
    IsLocalDiffeomorphAt 𝓘(ℝ, Box r q) (closedModel (m + 1 + 1)) ∞
      (fun v : Box r q => (cylMk v.2.2 (g (v.1, v.2.1)) : Cyl M)) (t, w, h) := by
  obtain ⟨Φ, hx, he⟩ := exists_chart_eqOn hg
  have split : ContMDiff 𝓘(ℝ, Box r q) (𝓘(ℝ, Fin r → ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin q))) ∞
      fun v : Box r q => (v.1, v.2.1) :=
    contDiff_fst.contMDiff.prodMk (contDiff_fst.comp contDiff_snd).contMDiff
  have position : Continuous fun v : Box r q => (v.1, v.2.1) :=
    continuous_fst.prodMk (continuous_fst.comp continuous_snd)
  refine isLocalDiffeomorphAt_of_inverse
    (g := fun p : Cyl M => (((Φ.symm (cylBase p)).1, (Φ.symm (cylBase p)).2, cylHeight p) :
      Box r q))
    (S := (fun v : Box r q => (v.1, v.2.1)) ⁻¹' Φ.source) (T := cylBase ⁻¹' Φ.target)
    (Φ.open_source.preimage position) (Φ.open_target.preimage continuous_cylBase) hx
    (fun v hv => ?_) (fun p hp => ?_) ?_ ?_
  · have e : g (v.1, v.2.1) = Φ (v.1, v.2.1) := he hv
    refine ⟨show g (v.1, v.2.1) ∈ Φ.target from e ▸ Φ.map_source' hv, ?_⟩
    have back : Φ.symm (g (v.1, v.2.1)) = (v.1, v.2.1) := by
      rw [e]
      exact Φ.left_inv' hv
    change ((Φ.symm (g (v.1, v.2.1))).1, (Φ.symm (g (v.1, v.2.1))).2, v.2.2) = v
    rw [back]
  · have s : Φ.symm (cylBase p) ∈ Φ.source := Φ.map_target' hp
    refine ⟨s, ?_⟩
    change (cylMk (cylHeight p) (g (Φ.symm (cylBase p))) : Cyl M) = p
    rw [he s, show Φ (Φ.symm (cylBase p)) = cylBase p from Φ.right_inv' hp, cylMk_eta]
  · intro v hv
    refine ContMDiffAt.contMDiffWithinAt ?_
    have base : ContMDiffAt (𝓘(ℝ, Fin r → ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin q)))
        (closedModel (m + 1)) ∞ g (v.1, v.2.1) :=
      (Φ.contMDiffOn_toFun.contMDiffAt (Φ.open_source.mem_nhds hv)).congr_of_eventuallyEq
        (he.eventuallyEq_of_mem (Φ.open_source.mem_nhds hv))
    exact contMDiffAt_cylMk (contDiff_snd.comp contDiff_snd).contMDiff.contMDiffAt
      (base.comp v split.contMDiffAt)
  · intro p hp
    refine ContMDiffAt.contMDiffWithinAt ?_
    have base : ContMDiffAt (closedModel (m + 1 + 1))
        (𝓘(ℝ, Fin r → ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin q))) ∞
        (fun p : Cyl M => Φ.symm (cylBase p)) p :=
      ContMDiffAt.comp (g := Φ.symm) p
        (Φ.contMDiffOn_invFun.contMDiffAt (Φ.open_target.mem_nhds hp))
        contMDiff_cylBase.contMDiffAt
    exact (contMDiffAt_fst.comp p base).prodMk_space
      ((contMDiffAt_snd.comp p base).prodMk_space contMDiff_cylHeight.contMDiffAt)

def bend (v : Box r q) : Box r q :=
  (v.1, (radius (neckCoordinate ‖v.2.1‖) (v.2.2 / 2) / ‖v.2.1‖) • v.2.1,
    1 - depth (neckCoordinate ‖v.2.1‖) (v.2.2 / 2))

theorem contDiffOn_bend : ContDiffOn ℝ ∞ (bend (r := r) (q := q)) {v | 0 < ‖v.2.1‖} := by
  intro v hv
  refine ContDiffAt.contDiffWithinAt ?_
  have pos : 0 < ‖v.2.1‖ := hv
  have w : ContDiffAt ℝ ∞ (fun u : Box r q => u.2.1) v :=
    (contDiff_fst.comp contDiff_snd).contDiffAt
  have N : ContDiffAt ℝ ∞ (fun u : Box r q => ‖u.2.1‖) v := w.norm ℝ (norm_pos_iff.1 pos)
  have a : ContDiffAt ℝ ∞ (fun u : Box r q => neckCoordinate ‖u.2.1‖) v :=
    ContDiffAt.comp (g := neckCoordinate) v (contDiffAt_neckCoordinate pos.ne') N
  have s : ContDiffAt ℝ ∞ (fun u : Box r q => u.2.2 / 2) v :=
    ((contDiff_snd.comp contDiff_snd).div_const 2).contDiffAt
  have damp : ContDiffAt ℝ ∞ (fun u : Box r q => damping (neckCoordinate ‖u.2.1‖)) v :=
    ContDiffAt.comp (g := damping) v contDiff_damping.contDiffAt a
  have slant : ContDiffAt ℝ ∞ (fun u : Box r q => slope (neckCoordinate ‖u.2.1‖)) v :=
    ContDiffAt.comp (g := slope) v contDiff_slope.contDiffAt a
  have R : ContDiffAt ℝ ∞ (fun u : Box r q => radius (neckCoordinate ‖u.2.1‖) (u.2.2 / 2)) v :=
    (contDiffAt_const.add (a.pow 2)).sub (damp.mul (s.pow 2))
  exact contDiff_fst.contDiffAt.prodMk (((R.div N pos.ne').smul w).prodMk
    (contDiffAt_const.sub (s.mul slant)))

theorem injective_fderiv_bend (t : Fin r → ℝ) {w : EuclideanSpace ℝ (Fin q)} {τ : ℝ}
    (hw : Real.sqrt 2 ≤ ‖w‖) (hτ : 0 < τ) (hτ' : τ < 1) :
    Injective (fderiv ℝ (bend (r := r) (q := q)) (t, w, τ)) := by
  set p : Box r q := (t, w, τ) with hp
  have pos : 0 < ‖w‖ := lt_of_lt_of_le (Real.sqrt_pos.2 two_pos) hw
  set N : Box r q → ℝ := fun v => ‖v.2.1‖ with hNdef
  set s : Box r q → ℝ := fun v => v.2.2 / 2 with hsdef
  set f : Box r q → ℝ := fun v => neckCoordinate (N v) with hfdef
  set R : Box r q → ℝ := fun v => radius (f v) (s v) with hRdef
  set D : Box r q → ℝ := fun v => depth (f v) (s v) with hDdef
  set W : Box r q → EuclideanSpace ℝ (Fin q) := fun v => (R v / N v) • v.2.1 with hWdef
  have a0 : 0 ≤ f p := by
    change 0 ≤ neckCoordinate ‖w‖
    rw [← neckCoordinate_sqrt_two]
    exact strictMonoOn_neckCoordinate.monotoneOn (Real.sqrt_pos.2 two_pos) pos hw
  have s0 : 0 < s p := by
    change 0 < τ / 2
    linarith
  have s1 : s p ≤ 1 / 2 := by
    change τ / 2 ≤ 1 / 2
    linarith
  have Rp : 0 < R p := radius_pos _ s0.le s1
  have w' : DifferentiableAt ℝ (fun u : Box r q => u.2.1) p :=
    (differentiableAt_snd.fst)
  have hN : HasFDerivAt N (fderiv ℝ N p) p :=
    (w'.norm ℝ (show p.2.1 ≠ 0 from norm_pos_iff.1 pos)).hasFDerivAt
  set DN := fderiv ℝ N p with hDN
  set α' := deriv neckCoordinate (N p) with hα
  have αpos : 0 < α' := deriv_neckCoordinate_pos hw
  have hf : HasFDerivAt f (α' • DN) p :=
    HasDerivAt.comp_hasFDerivAt (h₂ := neckCoordinate) p
      ((contDiffAt_neckCoordinate pos.ne').differentiableAt (by simp)).hasDerivAt hN
  set G : Box r q →L[ℝ] ℝ :=
    (2 : ℝ)⁻¹ • (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin q)) ℝ).comp
      (ContinuousLinearMap.snd ℝ (Fin r → ℝ) (EuclideanSpace ℝ (Fin q) × ℝ)) with hG
  have hs : HasFDerivAt s G p :=
    ((ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin q)) ℝ).comp
      (ContinuousLinearMap.snd ℝ (Fin r → ℝ) (EuclideanSpace ℝ (Fin q) × ℝ))).hasFDerivAt.mul_const
        (2 : ℝ)⁻¹
  have hdamp : HasFDerivAt (fun v => damping (f v)) (deriv damping (f p) • (α' • DN)) p :=
    HasDerivAt.comp_hasFDerivAt (h₂ := damping) p
      (contDiff_damping.differentiable (by simp) (f p)).hasDerivAt hf
  have hslope : HasFDerivAt (fun v => slope (f v)) (deriv slope (f p) • (α' • DN)) p :=
    HasDerivAt.comp_hasFDerivAt (h₂ := slope) p
      (contDiff_slope.differentiable (by simp) (f p)).hasDerivAt hf
  have hR := ((hf.pow 2).const_add 1).sub (hdamp.mul (hs.pow 2))
  have hD := hs.mul hslope
  change HasFDerivAt R _ p at hR
  change HasFDerivAt D _ p at hD
  have Nne : N p ≠ 0 := pos.ne'
  have hW : DifferentiableAt ℝ W p :=
    (hR.differentiableAt.mul (hN.differentiableAt.inv Nne)).smul w'
  have total : HasFDerivAt (bend (r := r) (q := q)) _ p :=
    (hasFDerivAt_fst (𝕜 := ℝ) (p := p)).prodMk (hW.hasFDerivAt.prodMk (hD.const_sub 1))
  rw [total.fderiv]
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  have v1 : v.1 = 0 := congrArg Prod.fst hv
  have vW : fderiv ℝ W p v = 0 := congrArg (fun u : Box r q => u.2.1) hv
  have vD := congrArg (fun u : Box r q => u.2.2) hv
  replace vD := neg_eq_zero.1 vD
  have near : ∀ᶠ u in 𝓝 p, 0 < R u ∧ 0 < N u :=
    (hR.continuousAt.eventually_const_lt Rp).and
      (hN.continuousAt.eventually_const_lt (show 0 < N p from pos))
  have Wne : W p ≠ 0 := smul_ne_zero (div_ne_zero Rp.ne' Nne) (norm_pos_iff.1 pos)
  have length : HasFDerivAt (fun u => ‖W u‖) ((fderiv ℝ (fun z => ‖z‖) (W p)).comp
      (fderiv ℝ W p)) p :=
    HasFDerivAt.comp (g := fun z : EuclideanSpace ℝ (Fin q) => ‖z‖) p
      (differentiableAt_id.norm ℝ Wne).hasFDerivAt hW.hasFDerivAt
  have same : R =ᶠ[𝓝 p] fun u => ‖W u‖ := by
    filter_upwards [near] with u hu
    change R u = ‖(R u / ‖u.2.1‖) • u.2.1‖
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hu.1.le (norm_nonneg _)),
      div_mul_cancel₀ (b := ‖u.2.1‖) _ hu.2.ne']
  have vR := congrArg (fun L : Box r q →L[ℝ] ℝ => L v)
    (hR.unique (length.congr_of_eventuallyEq same))
  simp only [ContinuousLinearMap.comp_apply, vW, map_zero] at vR
  have system₁ : (2 * f p - deriv damping (f p) * s p ^ 2) * (α' * DN v) -
      2 * damping (f p) * s p * G v = 0 := by
    rw [← vR]
    simp only [_root_.sub_apply, _root_.add_apply, FunLike.coe_smul, Pi.smul_apply,
      smul_eq_mul, nsmul_eq_mul]
    push_cast
    ring
  have system₂ : s p * deriv slope (f p) * (α' * DN v) + slope (f p) * G v = 0 := by
    have e : (s p • (deriv slope (f p) • (α' • DN)) + slope (f p) • G) v = 0 := vD
    simp only [_root_.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul] at e
    linear_combination e
  obtain ⟨x0, y0⟩ := eq_zero_of_derivative_system a0 s0 system₁ system₂
  have DN0 : DN v = 0 := (mul_eq_zero.1 x0).resolve_left αpos.ne'
  have vτ : v.2.2 = 0 := by
    have : (2 : ℝ)⁻¹ * v.2.2 = 0 := y0
    linarith
  have Rne : R p ≠ 0 := Rp.ne'
  have ratio : HasFDerivAt (fun u => N u * (R u)⁻¹)
      (N p • ((-(R p ^ 2)⁻¹) • fderiv ℝ R p) + (R p)⁻¹ • DN) p :=
    hN.mul (HasDerivAt.comp_hasFDerivAt (h₂ := fun z : ℝ => z⁻¹) p (hasDerivAt_inv Rne)
      hR.differentiableAt.hasFDerivAt)
  have back : (fun u : Box r q => u.2.1) =ᶠ[𝓝 p] fun u => (N u * (R u)⁻¹) • W u := by
    filter_upwards [near] with u hu
    change u.2.1 = (‖u.2.1‖ * (R u)⁻¹) • ((R u / ‖u.2.1‖) • u.2.1)
    have h₁ : ‖u.2.1‖ ≠ 0 := hu.2.ne'
    have h₂ : R u ≠ 0 := hu.1.ne'
    rw [smul_smul, show ‖u.2.1‖ * (R u)⁻¹ * (R u / ‖u.2.1‖) = 1 by field_simp, one_smul]
  have second : HasFDerivAt (fun u : Box r q => u.2.1) ((ContinuousLinearMap.fst ℝ
      (EuclideanSpace ℝ (Fin q)) ℝ).comp (ContinuousLinearMap.snd ℝ (Fin r → ℝ)
        (EuclideanSpace ℝ (Fin q) × ℝ))) p :=
    ((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin q)) ℝ).comp (ContinuousLinearMap.snd ℝ
      (Fin r → ℝ) (EuclideanSpace ℝ (Fin q) × ℝ))).hasFDerivAt
  have vw := congrArg (fun L : Box r q →L[ℝ] EuclideanSpace ℝ (Fin q) => L v)
    (second.unique ((ratio.smul hW.hasFDerivAt).congr_of_eventuallyEq back))
  have vR' : fderiv ℝ R p v = 0 := by
    rw [hR.fderiv]
    exact vR
  simp only [ContinuousLinearMap.comp_apply, _root_.add_apply,
    FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.smulRight_apply, vW, vR',
    DN0, smul_zero, add_zero, zero_smul] at vw
  change v.2.1 = 0 at vw
  exact Prod.ext v1 (Prod.ext vw vτ)

theorem isLocalDiffeomorphAt_bend (t : Fin r → ℝ) {w : EuclideanSpace ℝ (Fin q)} {τ : ℝ}
    (hw : Real.sqrt 2 ≤ ‖w‖) (hτ : 0 < τ) (hτ' : τ < 1) :
    IsLocalDiffeomorphAt 𝓘(ℝ, Box r q) 𝓘(ℝ, Box r q) ∞ (bend (r := r) (q := q)) (t, w, τ) :=
  EndCollar.isLocalDiffeomorphAt_of_injective_fderiv rfl
    (isOpen_lt continuous_const (continuous_fst.comp continuous_snd).norm) contDiffOn_bend
    (lt_of_lt_of_le (Real.sqrt_pos.2 two_pos) hw) (injective_fderiv_bend t hw hτ hτ')

end Novikov.WallSurgery.Tori.SurgeryTrace
