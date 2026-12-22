module

public import Novikov.HomotopySphere.Framed.Cobordant.MainBase

@[expose] public section

noncomputable section

open Set Function Metric Topology Filter Module
open scoped Manifold ContDiff RealInnerProductSpace
open CategoryTheory AlgebraicTopology
open OAI.Topology.SingularHomology
open OAI.AlgebraicGeometry.CycleClass.Geometric

namespace Novikov.HomotopySphere

universe u


open SmoothCobordism (closedModel CompactManifold IsSmoothOpenEmbedding)

namespace CobordantStep

set_option maxHeartbeats 40000000

theorem hpositive {n : ℕ} {M₀ M₁ : OrientedHomotopySphere.{u} n} (c : HCobordism M₀ M₁)
    (F : FramedEmbedding M₀ (n + 2)) :
    haveI : NeZero (n + (n + 2)) := ⟨by omega⟩;
    ∀ (_ : (∞ : WithTop ℕ∞) ≠ 0),
    let i₀ : M₀.space → c.total := (⇑c.inl);
    let i₁ : M₁.space → c.total := (⇑c.inr);
    let j₀ : M₀.space → Fin (n + (n + 2)) → ℝ := (fun x => F.cubeTube (x, 0));
    ∀ (E : Framed.CollaredEmbedding n (n + (n + 2)) i₀ i₁ j₀),
    let T : ((Fin (n + (n + 2)) → ℝ) × ℝ) ≃L[ℝ] (AmbientSpace (n + (n + 2))) := (ambientEquiv (n + (n + 2)));
    let yV : (AmbientSpace (n + (n + 2))) →L[ℝ] (Fin (n + (n + 2)) → ℝ) := ((ContinuousLinearMap.fst ℝ _ ℝ).comp (T.symm : (AmbientSpace (n + (n + 2))) →L[ℝ] (Fin (n + (n + 2)) → ℝ) × ℝ));
    let ek : EuclideanSpace ℝ (Fin (n + 2)) ≃L[ℝ] (Fin (n + 2) → ℝ) := (EuclideanSpace.equiv (Fin (n + 2)) ℝ);
    ∀ (B : c.total → EuclideanSpace ℝ (Fin (n + 2)) →L[ℝ] (AmbientSpace (n + (n + 2)))),
    let b₁ : M₁.space → (Fin (n + 2) → ℝ) →L[ℝ] (Fin (n + (n + 2)) → ℝ) := (fun x =>
    yV.comp ((B (i₁ x)).comp
      (ek.symm : (Fin (n + 2) → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (n + 2)))));
    let S := (appendCoordinates n (n + 2));
    ∀ (b' : M₁.space → (Fin (n + 2) → ℝ) →L[ℝ] (Fin (n + (n + 2)) → ℝ)),
    ∀ (ρ : ℝ),
    ∀ (_ : ContMDiff (closedModel n) 𝓘(ℝ, (Fin (n + 2) → ℝ) →L[ℝ] (Fin (n + (n + 2)) → ℝ)) ∞ b'),
    ∀ (_ : 0 < ρ),
    ∀ (_ : ∀ x, ∀ φ ∈ IsManifold.maximalAtlas (closedModel n) ∞ M₁.space, x ∈ φ.source → ∀ t ∈ Icc (0 : ℝ) 1,
      Framed.splitDet S (Framed.chartDeriv E.j₁ φ x) (b₁ x + t • (b' x - b₁ x)) ≠ 0),
    let Ψ : M₁.space × (Fin (n + 2) → ℝ) → Fin (n + (n + 2)) → ℝ := (fun p =>
    E.j₁ p.1 + b' p.1 (Framed.cubeBox (n + 2) 0 ρ p.2));
    let cc := ((isOpenEmbedding_cubeCoords (n + (n + 2))).toOpenPartialHomeomorph
    (cubeCoords (n + (n + 2))));
    ∀ (_ : ∀ y ∈ Framed.cubeInterior (n + (n + 2)), cubeCoords (n + (n + 2)) (cc.symm y) = y),
    let tube : M₁.space × (Fin (n + 2) → ℝ) → Fin (n + (n + 2)) → ℝ := (fun p => cc.symm (Ψ p));
    ∀ (_ : ∀ y ∈ Framed.cubeInterior (n + (n + 2)), ContDiffAt ℝ ∞ cc.symm y),
    let e₁ : M₁.space ≃ₜ range E.j₁ := ((E.contMDiff_j₁.continuous.isClosedEmbedding E.injective_j₁).isEmbedding.toHomeomorph);
    haveI : CompactSpace (range E.j₁) := e₁.compactSpace;
    let N₁ := (transported M₁ e₁);
    let γu : ℤ := (relativeGeneratorSign.{u} n);
    ∀ (_ : γu * γu = 1),
    let s₁ : M₁.space → ℤ := (fun x =>
    chartSign N₁ (transportChart M₁ e₁ (chartAt (Fin n → ℝ) x)) (e₁ x)
        (mem_transportChart_source M₁ e₁ (mem_chart_source _ x)) *
      (SignType.sign (Framed.splitDet S (Framed.chartDeriv E.j₁ (chartAt (Fin n → ℝ) x) x)
        (b₁ x)) : ℤ));
    ∀ (_ : ∀ φ ∈ IsManifold.maximalAtlas (closedModel n) ∞ M₁.space, ∀ (x : M₁.space)
      (hx : x ∈ φ.source), s₁ x =
        chartSign N₁ (transportChart M₁ e₁ φ) (e₁ x) (mem_transportChart_source M₁ e₁ hx) *
          (SignType.sign (Framed.splitDet S (Framed.chartDeriv E.j₁ φ x) (b₁ x)) : ℤ)),
    ∀ (_ : ∀ φ ∈ IsManifold.maximalAtlas (closedModel n) ∞ M₁.space, ∀ x ∈ φ.source,
      Framed.splitDet S (Framed.chartDeriv E.j₁ φ x) (b₁ x) ≠ 0),
    ∀ (_ : ∀ x, s₁ x = γu),
    ∀ (_ : ∀ x : M₁.space, ∃ φ ∈ IsManifold.maximalAtlas (closedModel n) ∞ M₁.space,
      x ∈ φ.source ∧ ∀ (y : M₁.space) (hy : y ∈ φ.source),
        chartSign N₁ (transportChart M₁ e₁ φ) (e₁ y) (mem_transportChart_source M₁ e₁ hy) =
          γu),
    ∀ x : M₁.space, ∃ φ ∈ IsManifold.maximalAtlas (closedModel n) ∞ M₁.space,
      x ∈ φ.source ∧ IsPositiveChart M₁ φ ∧
        0 < (fderiv ℝ (tubeInChart tube φ) (Fin.append (φ x) 0)).det := by
  have : NeZero (n + (n + 2)) := ⟨by omega⟩
  intro h1inf _ _ _ E T _ _ _ b₁ S b' ρ hb's hρ hline Ψ cc hccright tube hccs e₁ _ γu hγ2 _ hs₁φ hΔ₁
    hs₁γ hposchart
  have : CompactSpace (range E.j₁) := e₁.compactSpace
  have htube : tube = (fun p => cc.symm (Ψ p)) := rfl
  set f : c.total → (AmbientSpace (n + (n + 2))) := fun w => T (E.embed w)
  intro x
  obtain ⟨φ, hφ, hx, hsign⟩ := hposchart x
  refine ⟨φ, hφ, hx, isPositiveChart_of_chartSign M₁ e₁ φ hsign, ?_⟩
  have hb₁pos : 0 < Framed.splitDet S (Framed.chartDeriv E.j₁ φ x) (b₁ x) := by
    have h := hs₁φ φ hφ x hx
    rw [hs₁γ, hsign x hx] at h
    have h' : (SignType.sign (Framed.splitDet S (Framed.chartDeriv E.j₁ φ x) (b₁ x)) : ℤ) = 1 := by
      have h2 := congrArg (γu * ·) h
      simp only [← mul_assoc, hγ2, one_mul] at h2
      exact h2.symm
    rcases lt_or_gt_of_ne (hΔ₁ φ hφ x hx) with h | h
    · rw [sign_neg h] at h'
      exact absurd h' (by decide)
    · exact h
  have hb'pos : 0 < Framed.splitDet S (Framed.chartDeriv E.j₁ φ x) (b' x) := by
    have hc : Continuous fun t : ℝ => Framed.splitDet S (Framed.chartDeriv E.j₁ φ x)
        (b₁ x + t • (b' x - b₁ x)) := by
      refine continuousOn_univ.1 (Framed.continuousOn_splitDet continuousOn_const ?_)
      exact (continuous_const.add (continuous_id.smul continuous_const)).continuousOn
    have h := Framed.pos_mul_of_continuous_of_ne_zero (s := Icc (0 : ℝ) 1)
      isPreconnected_Icc hc.continuousOn (fun t ht => hline x φ hφ hx t ht)
      (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) (c := 1) (by
        rw [one_mul, zero_smul, add_zero]
        exact hb₁pos)
    rwa [one_mul, one_smul, add_sub_cancel] at h
  set box := Framed.cubeBox (n + 2) 0 ρ with hbox
  set Ψc : (Fin n → ℝ) × (Fin (n + 2) → ℝ) → Fin (n + (n + 2)) → ℝ :=
    fun q => Ψ (φ.symm q.1, q.2) with hΨc'
  have hbox0 : box 0 = 0 := Framed.cubeBox_zero _ _
  have hΨd' : HasFDerivAt Ψc ((Framed.chartDeriv E.j₁ φ x).coprod
      ((b' x).comp (Framed.cubeBoxDeriv ρ 0))) (φ x, 0) := by
    have h1 : HasFDerivAt (fun q : (Fin n → ℝ) × (Fin (n + 2) → ℝ) => E.j₁ (φ.symm q.1))
        ((Framed.chartDeriv E.j₁ φ x).comp (ContinuousLinearMap.fst ℝ _ _)) (φ x, 0) := by
      have h := (((Framed.contDiffOn_comp_chart_symm E.contMDiff_j₁ hφ).contDiffAt
        (φ.open_target.mem_nhds (φ.map_source hx))).differentiableAt h1inf).hasFDerivAt
      exact h.comp (f := Prod.fst) (φ x, (0 : Fin (n + 2) → ℝ)) hasFDerivAt_fst
    have h2 : DifferentiableAt ℝ (b' ∘ φ.symm) (φ x) := by
      have h : ContDiffOn ℝ ∞ (b' ∘ φ.symm) φ.target := contMDiffOn_iff_contDiffOn.1
        (hb's.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas hφ))
      exact (h.contDiffAt (φ.open_target.mem_nhds (φ.map_source hx))).differentiableAt h1inf
    have h3 := (h2.hasFDerivAt.comp (f := Prod.fst) (φ x, (0 : Fin (n + 2) → ℝ))
      hasFDerivAt_fst).clm_apply
      ((Framed.hasFDerivAt_cubeBox (0 : Fin (n + 2) → ℝ) ρ 0).comp
        (φ x, (0 : Fin (n + 2) → ℝ)) hasFDerivAt_snd)
    refine (h1.add h3).congr_fderiv (ContinuousLinearMap.ext fun q => ?_)
    change Framed.chartDeriv E.j₁ φ x q.1 + (b' (φ.symm (φ x)) (Framed.cubeBoxDeriv ρ 0 q.2) +
      (fderiv ℝ (b' ∘ φ.symm) (φ x) q.1) (box 0)) =
      Framed.chartDeriv E.j₁ φ x q.1 + b' x (Framed.cubeBoxDeriv ρ 0 q.2)
    rw [φ.left_inv hx, hbox0, map_zero, add_zero]
  have hΨc0 : Ψc (φ x, 0) = E.j₁ x := by
    change E.j₁ (φ.symm (φ x)) + b' (φ.symm (φ x)) (box 0) = E.j₁ x
    rw [φ.left_inv hx, hbox0, map_zero, add_zero]
  have hy : E.j₁ x ∈ Framed.cubeInterior (n + (n + 2)) := E.j₁_mem x
  set Dci := fderiv ℝ cc.symm (E.j₁ x) with hDci
  have hDcipos : 0 < Dci.det := by
    have h1 : cubeCoords (n + (n + 2)) ∘ cc.symm =ᶠ[𝓝 (E.j₁ x)] id := by
      filter_upwards [Framed.isOpen_cubeInterior.mem_nhds hy] with w hw
      exact hccright w hw
    have h2 := ((contDiff_cubeCoords (n + (n + 2))).differentiable h1inf
      (cc.symm (E.j₁ x))).hasFDerivAt.comp (E.j₁ x)
        ((hccs _ hy).differentiableAt h1inf).hasFDerivAt
    have h3 := h2.unique ((hasFDerivAt_id (E.j₁ x)).congr_of_eventuallyEq h1)
    have h4 := congrArg (fun L : (Fin (n + (n + 2)) → ℝ) →L[ℝ] (Fin (n + (n + 2)) → ℝ) =>
      L.det) h3
    rw [show fderiv ℝ (cubeCoords (n + (n + 2))) (cc.symm (E.j₁ x)) =
      cubeCoordsDeriv (n + (n + 2)) (cc.symm (E.j₁ x)) from
      (hasFDerivAt_cubeCoords _ _).fderiv] at h4
    change LinearMap.det ((cubeCoordsDeriv (n + (n + 2)) (cc.symm (E.j₁ x))).toLinearMap ∘ₗ
      Dci.toLinearMap) = LinearMap.det LinearMap.id at h4
    rw [LinearMap.det_comp, LinearMap.det_id] at h4
    have h5 := det_cubeCoordsDeriv_pos (n + (n + 2)) (cc.symm (E.j₁ x))
    exact pos_of_mul_pos_right (h4 ▸ one_pos : 0 < (cubeCoordsDeriv (n + (n + 2))
      (cc.symm (E.j₁ x))).det * Dci.det) h5.le
  have htube : tubeInChart tube φ = cc.symm ∘ Ψc ∘ (S.symm :
      (Fin (n + (n + 2)) → ℝ) →L[ℝ] (Fin n → ℝ) × (Fin (n + 2) → ℝ)) := rfl
  have hSapp : S.symm (Fin.append (φ x) 0) = (φ x, 0) := by
    rw [← show S (φ x, 0) = Fin.append (φ x) 0 from rfl, S.symm_apply_apply]
  have hfd : fderiv ℝ (tubeInChart tube φ) (Fin.append (φ x) 0) =
      Dci.comp (((Framed.chartDeriv E.j₁ φ x).coprod
        ((b' x).comp (Framed.cubeBoxDeriv ρ 0))).comp (S.symm :
        (Fin (n + (n + 2)) → ℝ) →L[ℝ] (Fin n → ℝ) × (Fin (n + 2) → ℝ))) := by
    rw [htube]
    refine HasFDerivAt.fderiv ?_
    have h1 := (S.symm : (Fin (n + (n + 2)) → ℝ) →L[ℝ]
      (Fin n → ℝ) × (Fin (n + 2) → ℝ)).hasFDerivAt (x := Fin.append (φ x) 0)
    have h2 : HasFDerivAt Ψc ((Framed.chartDeriv E.j₁ φ x).coprod
        ((b' x).comp (Framed.cubeBoxDeriv ρ 0)))
        ((S.symm : (Fin (n + (n + 2)) → ℝ) →L[ℝ] (Fin n → ℝ) × (Fin (n + 2) → ℝ))
          (Fin.append (φ x) 0)) := by
      change HasFDerivAt Ψc _ (S.symm (Fin.append (φ x) 0))
      rw [hSapp]
      exact hΨd'
    have h3 : HasFDerivAt cc.symm Dci ((Ψc ∘ (S.symm : (Fin (n + (n + 2)) → ℝ) →L[ℝ]
        (Fin n → ℝ) × (Fin (n + 2) → ℝ))) (Fin.append (φ x) 0)) := by
      change HasFDerivAt cc.symm Dci (Ψc (S.symm (Fin.append (φ x) 0)))
      rw [hSapp, hΨc0]
      exact ((hccs _ hy).differentiableAt h1inf).hasFDerivAt
    exact h3.comp _ (h2.comp _ h1)
  rw [hfd]
  change 0 < LinearMap.det (Dci.toLinearMap ∘ₗ (((Framed.chartDeriv E.j₁ φ x).coprod
    ((b' x).comp (Framed.cubeBoxDeriv ρ 0))).comp (S.symm :
      (Fin (n + (n + 2)) → ℝ) →L[ℝ] (Fin n → ℝ) × (Fin (n + 2) → ℝ))).toLinearMap)
  rw [LinearMap.det_comp]
  refine mul_pos hDcipos ?_
  set Z := (Framed.chartDeriv E.j₁ φ x).coprod ((b' x).comp (Framed.cubeBoxDeriv ρ 0)) with hZ
  have e : (Z.comp (S.symm : (Fin (n + (n + 2)) → ℝ) →L[ℝ]
        (Fin n → ℝ) × (Fin (n + 2) → ℝ))).toLinearMap =
      (S.toLinearEquiv : (Fin n → ℝ) × (Fin (n + 2) → ℝ) →ₗ[ℝ] (Fin (n + (n + 2)) → ℝ)) ∘ₗ
        ((S.symm : (Fin (n + (n + 2)) → ℝ) →L[ℝ] (Fin n → ℝ) × (Fin (n + 2) → ℝ)).comp
          Z).toLinearMap ∘ₗ
        (S.toLinearEquiv.symm : (Fin (n + (n + 2)) → ℝ) →ₗ[ℝ]
          (Fin n → ℝ) × (Fin (n + 2) → ℝ)) := by
    refine LinearMap.ext fun q => ?_
    change Z (S.symm q) = S (S.symm (Z (S.symm q)))
    rw [S.apply_symm_apply]
  rw [e, LinearMap.det_conj]
  change 0 < Framed.splitDet S (Framed.chartDeriv E.j₁ φ x)
    ((b' x).comp (Framed.cubeBoxDeriv ρ 0))
  rw [Framed.splitDet_comp_right]
  exact mul_pos hb'pos (Framed.det_cubeBoxDeriv_pos hρ 0)

end CobordantStep

end Novikov.HomotopySphere
