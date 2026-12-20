module
public import Novikov.CollapseAdSimplex

@[expose] public section
noncomputable section

open Set Function Filter CategoryTheory CategoryTheory.Limits Matrix
  OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains OAI.Analysis
  OAI.AlgebraicGeometry.CycleClass.Geometric
  OAI.AlgebraicGeometry.CycleClass.Geometric.RealLocalHomology.Cycles
open scoped Simplicial Classical Topology ContDiff Manifold

namespace Novikov

attribute [local instance] ClosedOrientedManifold.charts

theorem projection_fundamentalClass {d : ℕ} (M : ClosedOrientedManifold.{0} d)
    (e : OpenPartialHomeomorph M.space (Fin d → ℝ)) (x : M.space) (hx : x ∈ e.source) :
    have := M.hausdorff
    (supportedComplex ℤ ({x}ᶜ : Set M.space)).projection.homologyMap d
        (integralAbsoluteHomologyEquiv M.space d M.fundamentalClass) =
      chartSign M e x hx •
        relativeEquivChains M.space ({x}ᶜ : Set M.space) d (chartLocalClass d e x hx) := by
  have := M.hausdorff
  refine (integralLocalHomologyEquiv_projection M.space x d M.fundamentalClass).symm.trans ?_
  have h : integralLocalHomologyEquiv M.space x d
        (localIntegralHomologyMap M.space x d M.fundamentalClass) =
      localEquivRelative M.space x d (manifoldLocalClass M x) := by
    unfold localEquivRelative manifoldLocalClass
    refine congrArg (integralLocalHomologyEquiv M.space x d) ?_
    exact (ConcreteCategory.congr_hom ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ)
      (ComplexShape.down ℕ) d).mapIso
        (RealLocalHomology.Cycles.localChainsIso M.space x)).inv_hom_id _).symm
  rw [h, manifoldLocalClass_eq_chartSign_smul M e x hx, map_zsmul,
    relativeEquivChains_eq_local]

theorem TransverseAdSimplex.isOrientedZeroChain {q k m r : ℕ} {Y : Type} [TopologicalSpace Y]
    (X : TransverseAdSimplex q k Y m) (F : ⦋r⦌ₛ ⟶ ⦋m⦌ₛ) (p : ℕ) :
    IsOrientedZeroChain X.simplex F p (X.cycle F p) := by
  intro hr x e ε hx H
  subst hr
  exact X.cycle_oriented F x e ε hx H

theorem collapse_orientation_frame {r m q : ℕ} (M : ClosedOrientedManifold.{0} (m+1))
    [IsManifold 𝓘(ℝ, Fin (m+1) → ℝ) ∞ M.space] {Y : Type} [TopologicalSpace Y]
    (T : TubularEmbedding M.space (m+1) (r+2+m+1)) (f : C(M.space, Y))
    (γ : C(M.space, OrientedPlane (r+2+m+1) (r+2)))
    (hγ : ∀ y, (γ y).projection = T.normalProjection (T.embed y))
    (cc : M.space → OpenPartialHomeomorph M.space (Fin (m+1) → ℝ)) (s : M.space → ℤ)
    (hcc : ∀ y, y ∈ (cc y).source)
    (hatlas : ∀ y, cc y ∈ IsManifold.maximalAtlas 𝓘(ℝ, Fin (m+1) → ℝ) ∞ M.space)
    (hs : ∀ y, IsUnit (s y))
    (hchart : ∀ y w (hw : w ∈ (cc y).source), chartSign M (cc y) w hw = s y)
    (horient : ∀ y w, w ∈ (cc y).source → ∀ A : Frame (r+2+m+1) (r+2),
      γ w = Quotient.mk (frameSetoid _ _) A →
        0 < (s y : ℝ) * (normalMatrix (show r+2+m+1 = (m+1)+(r+2) by omega)
          (T.chartDerivative (cc y) w) A.1).det)
    (E : Matrix (Fin q) (Fin (r+2+m+1)) ℝ) (hE : E.transpose * E = 1)
    (X : TransverseAdSimplex q (r+2) Y (r+2+m+1))
    (ψ : M.space ≃ₜ zeroSet X.simplex (𝟙 ⦋r+2+m+1⦌ₛ))
    (hψ : ∀ y, simplexCoordinates (ψ y).1 = T.embed y)
    (ε : ℝ) (hε : 0 < ε) (O : Set (Fin (r+2+m+1) → ℝ)) (hO : IsOpen O)
    (hOsub : O ⊆ openCoordinates (r+2+m+1) ∩ T.neighbourhood)
    (hOemb : ∀ y, T.embed y ∈ O)
    (hX : ∀ y : closedCoordinates (r+2+m+1), y.1 ∈ O → ∀ B : Frame (r+2+m+1) (r+2),
      γ (T.proj y.1) = Quotient.mk (frameSetoid _ _) B → ∀ A : Frame q (r+2), A.1 = E * B.1 →
        X.simplex (coordinatePoint y) = ThomSpace.point (Quotient.mk (frameSetoid _ _) A)
          (frameMap E (ε⁻¹ • T.section' y.1)) (f (T.proj y.1))) :
    ∃ (c : Chains ℤ M.space (m+1)) (hc : c ∈ (singularComplex ℤ M.space).cycles (m+1)),
      integralAbsoluteHomologyEquiv M.space (m+1) M.fundamentalClass =
        (singularComplex ℤ M.space).cycleClass c hc ∧
      X.cycle (𝟙 ⦋r+2+m+1⦌ₛ) (m+1) =
        push ℤ (ψ : C(M.space, zeroSet X.simplex (𝟙 ⦋r+2+m+1⦌ₛ))) (m+1)
          (orientationSign (m+1) • c) := by
  have := M.hausdorff
  have := M.compact
  have hr : r+2+m+1 = (m+1)+(r+2) := by omega
  let zs := zeroSet X.simplex (𝟙 ⦋r+2+m+1⦌ₛ)
  have : T2Space zs := inferInstanceAs (T2Space (zeroSet X.simplex (𝟙 ⦋r+2+m+1⦌ₛ)))
  have hco (y : M.space) : T.embed y ∈ openCoordinates (r+2+m+1) := (hOsub (hOemb y)).1
  have hpt (y : M.space) : (ψ y).1 = coordinatesSimplex (T.embed y) := by
    have h := coordinatesSimplex_of_mem (hco y)
    have hb : (ψ y).1.1 = barycentric (T.embed y) := by
      rw [← hψ y]
      exact (barycentric_simplexTail (ψ y).1).symm
    rw [h]
    exact Subtype.ext hb
  have hpos (y : M.space) (i : Fin (r+2+m+1+1)) : 0 < (ψ y).1.1 i := by
    have h := mem_openCoordinates_iff.mp (hco y) i
    have hb : (ψ y).1.1 = barycentric (T.embed y) := by
      rw [← hψ y]
      exact (barycentric_simplexTail (ψ y).1).symm
    rw [hb]
    exact h
  have hfaces (i : Fin (r+2+m+2)) :
      IsEmpty (zeroSet X.simplex (facetMorphism i ≫ 𝟙 ⦋r+2+m+1⦌ₛ)) := by
    refine ⟨fun a => ?_⟩
    let b := zeroInclusion X.simplex (𝟙 ⦋r+2+m+1⦌ₛ) (facetMorphism i) a
    have h₀ : b.1.1 i = 0 := by
      change (facet i a.1).1 i = 0
      exact facet_apply_self i a.1
    have h₁ := hpos (ψ.symm b) i
    rw [ψ.apply_symm_apply] at h₁
    exact h₁.ne' h₀
  have hcyc : boundary ℤ m (X.cycle (𝟙 ⦋r+2+m+1⦌ₛ) (m+1)) = 0 := by
    have h := X.cycle_boundary (r := r+2+m) (𝟙 ⦋r+2+m+1⦌ₛ) m
    refine h.trans (Finset.sum_eq_zero fun i _ => ?_)
    have := hfaces i
    have h₀ : X.cycle (facetMorphism i ≫ 𝟙 ⦋r+2+m+1⦌ₛ) m = 0 :=
      (subsingleton_chains_of_isEmpty _ _).elim _ _
    rw [h₀, map_zero, smul_zero]
  let c' : Chains ℤ M.space (m+1) :=
    push ℤ (ψ.symm : C(zs, M.space)) (m+1) (X.cycle (𝟙 ⦋r+2+m+1⦌ₛ) (m+1))
  have hc' : c' ∈ (singularComplex ℤ M.space).cycles (m+1) := by
    refine (inducedMap ℤ (ψ.symm : C(zs, M.space))).maps_cycles ?_
    exact ((singularComplex ℤ zs).mem_cycles_succ m _).mpr hcyc
  obtain ⟨u, hu⟩ := isUnit_orientationSign (m+1)
  have huu : orientationSign (m+1) * orientationSign (m+1) = 1 := by
    rw [← hu]
    exact congrArg Units.val (Int.units_mul_self u)
  let c : Chains ℤ M.space (m+1) := orientationSign (m+1) • c'
  have hc : c ∈ (singularComplex ℤ M.space).cycles (m+1) := Submodule.smul_mem _ _ hc'
  have hpush : X.cycle (𝟙 ⦋r+2+m+1⦌ₛ) (m+1) =
      push ℤ (ψ : C(M.space, zs)) (m+1) (orientationSign (m+1) • c) := by
    change _ = push ℤ (ψ : C(M.space, zs)) (m+1)
      (orientationSign (m+1) • (orientationSign (m+1) • c'))
    rw [smul_smul, huu, one_smul]
    change _ = push ℤ (ψ : C(M.space, zs)) (m+1) (push ℤ (ψ.symm : C(zs, M.space)) (m+1) _)
    rw [push_comp]
    have e : (ψ : C(M.space, zs)).comp (ψ.symm : C(zs, M.space)) = ContinuousMap.id zs :=
      ContinuousMap.ext ψ.apply_symm_apply
    rw [e, push_id]
  refine ⟨c, hc, ?_, hpush⟩
  have hlocal (x : M.space) :
      (supportedComplex ℤ ({x}ᶜ : Set M.space)).projection.homologyMap (m+1)
        (integralAbsoluteHomologyEquiv M.space (m+1) M.fundamentalClass) =
      pointClass (m+1) c hc x := by
    obtain ⟨σ, hσ⟩ := hs x
    have hσσ : s x * s x = 1 := by
      rw [← hσ]
      exact congrArg Units.val (Int.units_mul_self σ)
    let e₁ : OpenPartialHomeomorph zs (Fin (m+1) → ℝ) :=
      ψ.symm.toOpenPartialHomeomorph.trans (cc x)
    have he₁x : e₁ (ψ x) = cc x x := congrArg (cc x) (ψ.symm_apply_apply x)
    have he₁s : ψ x ∈ e₁.source := by
      refine ⟨mem_univ _, ?_⟩
      change ψ.symm (ψ x) ∈ (cc x).source
      rw [ψ.symm_apply_apply]
      exact hcc x
    have hcoords : (fun u => simplexCoordinates (e₁.symm u).1) = T.embed ∘ (cc x).symm :=
      funext fun u => hψ ((cc x).symm u)
    have H₁ : IsFrameParametrization X.simplex (𝟙 ⦋r+2+m+1⦌ₛ) hr (ψ x) e₁ σ := by
      refine ⟨he₁s, ?_, fun A hA => ?_⟩
      · rw [hcoords]
        exact (T.contDiffOn_embed_symm (hatlas x)).mono fun u hu => hu.1
      rw [hcoords, he₁x]
      obtain ⟨y₀, hy₀⟩ := hA
      obtain ⟨B₀, hB₀⟩ := Quotient.exists_rep (γ x)
      have hsec : T.section' (T.embed x) = 0 := T.section_embed x
      have hproj : T.proj (T.embed x) = x := by
        refine T.isEmbedding.injective ?_
        rw [T.embed_proj _ (T.embed_mem_neighbourhood x), T.retraction_embed]
      have hyc : T.embed x ∈ closedCoordinates (r+2+m+1) :=
        openCoordinates_subset (hco x)
      have hframeE (B : Frame (r+2+m+1) (r+2)) : (E * B.1).transpose * (E * B.1) = 1 := by
        rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc E.transpose, hE, Matrix.one_mul,
          B.2]
      let B₁ : Frame q (r+2) := ⟨E * B₀.1, hframeE B₀⟩
      have hτ : X.simplex (simplexFace (𝟙 ⦋r+2+m+1⦌ₛ) (ψ x).1) =
          ThomSpace.point (Quotient.mk (frameSetoid _ _) B₁) 0 (f x) := by
        have h₁ : (ψ x).1 = coordinatePoint ⟨T.embed x, hyc⟩ := by
          rw [hpt x, coordinatesSimplex_of_mem (hco x)]
        rw [simplexFace_id, h₁, hX ⟨T.embed x, hyc⟩ (hOemb x) B₀
          ((congrArg γ hproj).trans hB₀.symm) B₁ rfl]
        change ThomSpace.point (Quotient.mk (frameSetoid _ _) B₁)
          (frameMap E (ε⁻¹ • T.section' (T.embed x))) (f (T.proj (T.embed x))) = _
        rw [hproj, hsec, smul_zero, map_zero]
      have hclamp : clampToBall (frameMap B₁.1.transpose
          (0 : EuclideanSpace ℝ (Fin q))) = 0 := by
        rw [map_zero]
        unfold clampToBall
        rw [smul_zero]
      have hplane : (Quotient.mk (frameSetoid _ _) (⟨A.1, A.2⟩ : Frame q (r+2))) =
          Quotient.mk (frameSetoid _ _) B₁ := by
        have h₁ : (ThomSpace.mk (Sum.inl (⟨(A.1, 0), A.2, by simp⟩, y₀)) :
              ThomSpace q (r+2) Y) =
            ThomSpace.mk (ThomSpace.pointRep B₁ 0 (f x)) := hy₀.symm.trans hτ
        have h₂ := congrArg ThomSpace.plane? h₁
        have hn₁ : ¬ ThomRep.IsBase (Sum.inl (⟨(A.1, 0), A.2, by simp⟩, y₀) :
            ThomRep q (r+2) Y) := by
          change ¬ ‖(0 : EuclideanSpace ℝ (Fin (r+2)))‖ = 1
          rw [norm_zero]
          exact zero_ne_one
        have hn₂ : ¬ (ThomSpace.pointRep B₁ 0 (f x)).IsBase := by
          change ¬ ‖clampToBall (frameMap B₁.1.transpose (0 : EuclideanSpace ℝ (Fin q)))‖ = 1
          rw [hclamp, norm_zero]
          exact zero_ne_one
        have h₃ : ∀ a : ThomRep q (r+2) Y, ¬ a.IsBase →
            ThomSpace.plane? (ThomSpace.mk a) = ThomSpace.repPlane a := fun a ha => ite_eq_right ha
        rw [h₃ _ hn₁, h₃ _ hn₂] at h₂
        exact Option.some.inj h₂
      obtain ⟨g, hg, hgA⟩ := Quotient.exact hplane
      have hgo := (mem_orthogonalGroup_iff (Fin (r+2)) ℝ).mp
        (mem_specialOrthogonalGroup_iff.mp hg).1
      have hAS : A.1.transpose * E = g * B₀.1.transpose := by
        have h₁ : A.1 = (E * B₀.1) * g.transpose := by
          change B₁.1 = A.1 * g at hgA
          change A.1 = B₁.1 * g.transpose
          rw [hgA, Matrix.mul_assoc, hgo, Matrix.mul_one]
        rw [h₁, transpose_mul, transpose_mul, transpose_transpose, Matrix.mul_assoc,
          Matrix.mul_assoc, hE, Matrix.mul_one]
      have hBP : frameMap B₀.1.transpose ∘L T.normalProjection (T.embed x) =
          frameMap B₀.1.transpose := by
        have h₁ : T.normalProjection (T.embed x) = frameProjection B₀.1 := by
          rw [← hγ x, ← hB₀]
          rfl
        have h₂ : frameMap B₀.1.transpose ∘L frameProjection B₀.1 = frameMap B₀.1.transpose := by
          unfold frameProjection
          rw [← ContinuousLinearMap.comp_assoc, ← frameMap_mul, B₀.2, frameMap_one,
            ContinuousLinearMap.id_comp]
        rw [h₁, h₂]
      have hev : coordinateVector X.simplex (𝟙 ⦋r+2+m+1⦌ₛ) =ᶠ[𝓝 (T.embed x)]
          fun c => frameMap E (ε⁻¹ • T.section' c) := by
        have hsc : ContinuousAt T.section' (T.embed x) :=
          (T.contDiffOn_section.continuousOn.continuousAt
            (T.isOpen_neighbourhood.mem_nhds (T.embed_mem_neighbourhood x)))
        have hsmall : ∀ᶠ c in 𝓝 (T.embed x), ‖ε⁻¹ • T.section' c‖ < 1 := by
          have h : ContinuousAt (fun c => ‖ε⁻¹ • T.section' c‖) (T.embed x) :=
            (hsc.const_smul ε⁻¹).norm
          refine h.eventually_lt_const ?_
          change ‖ε⁻¹ • T.section' (T.embed x)‖ < 1
          rw [hsec, smul_zero, norm_zero]
          exact one_pos
        filter_upwards [hO.mem_nhds (hOemb x), hsmall] with c hcO hcs
        have hcc' : c ∈ openCoordinates (r+2+m+1) := (hOsub hcO).1
        have hcl := openCoordinates_subset hcc'
        have hcn : c ∈ T.neighbourhood := (hOsub hcO).2
        have hplane' : (γ (T.proj c)).projection (ε⁻¹ • T.section' c) = ε⁻¹ • T.section' c := by
          rw [map_smul, hγ]
          have h₁ : T.normalProjection (T.embed (T.proj c)) = T.normalProjection c := by
            unfold TubularEmbedding.normalProjection
            rw [T.embed_proj c hcn, T.retraction_retraction]
          rw [h₁]
          exact congrArg _ (DFunLike.congr_fun (T.normalProjection_data c).1 _)
        obtain ⟨B, hB⟩ := Quotient.exists_rep (γ (T.proj c))
        let B' : Frame q (r+2) := ⟨E * B.1, hframeE B⟩
        have hEE : frameMap E.transpose ∘L frameMap E = ContinuousLinearMap.id ℝ _ := by
          rw [← frameMap_mul, hE, frameMap_one]
        have hplane'' : OrientedPlane.projection (Quotient.mk (frameSetoid _ _) B' : OrientedPlane q (r+2))
            (frameMap E (ε⁻¹ • T.section' c)) = frameMap E (ε⁻¹ • T.section' c) := by
          have h₁ : frameProjection B'.1 ∘L frameMap E = frameMap E ∘L frameProjection B.1 := by
            unfold frameProjection
            change (frameMap (E * B.1) ∘L frameMap (E * B.1).transpose) ∘L frameMap E = _
            rw [transpose_mul, frameMap_mul, frameMap_mul]
            simp only [ContinuousLinearMap.comp_assoc]
            rw [hEE, ContinuousLinearMap.comp_id]
          refine (DFunLike.congr_fun h₁ (ε⁻¹ • T.section' c)).trans (congrArg (frameMap E) ?_)
          rw [← hB] at hplane'
          exact hplane'
        have hnorm : ‖frameMap E (ε⁻¹ • T.section' c)‖ < 1 := by
          rw [norm_frameMap hE]
          exact hcs
        unfold coordinateVector
        rw [coordinatesSimplex_of_mem hcc', simplexFace_id, hX ⟨c, hcl⟩ hcO B hB.symm B' rfl]
        exact ((ThomSpace.exists_point hplane'' hnorm.le (f (T.proj c))).2.2.1 hnorm).2
      have hsd : HasFDerivAt T.section' (fderiv ℝ T.section' (T.embed x)) (T.embed x) :=
        ((T.contDiffOn_section.contDiffAt (T.isOpen_neighbourhood.mem_nhds
          (T.embed_mem_neighbourhood x))).differentiableAt (by simp)).hasFDerivAt
      have hvd : HasFDerivAt (coordinateVector X.simplex (𝟙 ⦋r+2+m+1⦌ₛ))
          ((frameMap E).comp (ε⁻¹ • fderiv ℝ T.section' (T.embed x)))
          (T.embed x) :=
        ((frameMap E).hasFDerivAt.comp (T.embed x)
          (hsd.const_smul ε⁻¹)).congr_of_eventuallyEq hev
      have hsx : simplexCoordinates (ψ x).1 = T.embed x := hψ x
      have hframe : zeroFrame X.simplex (𝟙 ⦋r+2+m+1⦌ₛ) (simplexCoordinates (ψ x).1) A.1 =
          ε⁻¹ • (g * B₀.1.transpose) := by
        rw [hsx]
        unfold zeroFrame
        rw [hvd.fderiv]
        refine Matrix.toLin'.injective ?_
        rw [toLin'_toMatrix']
        refine LinearMap.ext fun w => ?_
        have h₁ : fderiv ℝ T.section' (T.embed x) w =
            T.normalProjection (T.embed x) (TubularEmbedding.toVector w) :=
          T.fderiv_section x w
        have h₂ : frameMap A.1.transpose (frameMap E
              (ε⁻¹ • T.normalProjection (T.embed x) (TubularEmbedding.toVector w))) =
            ε⁻¹ • frameMap g (frameMap B₀.1.transpose (TubularEmbedding.toVector w)) := by
          have h₃ : (frameMap A.1.transpose).comp (frameMap E) =
              (frameMap g).comp (frameMap B₀.1.transpose) := by
            rw [← frameMap_mul, ← frameMap_mul, hAS]
          have h₄ := DFunLike.congr_fun h₃
            (ε⁻¹ • T.normalProjection (T.embed x) (TubularEmbedding.toVector w))
          refine h₄.trans ?_
          change frameMap g (frameMap B₀.1.transpose
              (ε⁻¹ • T.normalProjection (T.embed x) (TubularEmbedding.toVector w))) = _
          rw [map_smul, map_smul]
          exact congrArg _ (congrArg _ (DFunLike.congr_fun hBP (TubularEmbedding.toVector w)))
        change (EuclideanSpace.equiv (Fin (r+2)) ℝ) (frameMap A.1.transpose
            (frameMap E (ε⁻¹ • fderiv ℝ T.section' (T.embed x) w))) =
          (ε⁻¹ • (g * B₀.1.transpose)) *ᵥ w
        rw [h₁, h₂, map_smul, smul_mulVec, ← mulVec_mulVec]
        rfl
      change 0 < ((σ : ℤ) : ℝ) * (normalMatrix hr (T.chartDerivative (cc x) x)
        (zeroFrame X.simplex (𝟙 ⦋r+2+m+1⦌ₛ) (simplexCoordinates (ψ x).1) A.1).transpose).det
      have hT : (ε⁻¹ • (g * B₀.1.transpose)).transpose = B₀.1 * (ε⁻¹ • g.transpose) := by
        rw [transpose_smul, transpose_mul, transpose_transpose, Matrix.mul_smul]
      rw [hframe, hT, det_normalMatrix_mul, det_smul, det_transpose,
        (mem_specialOrthogonalGroup_iff.mp hg).2, mul_one, ← mul_assoc, hσ]
      exact mul_pos (horient x x (hcc x) B₀ hB₀.symm) (pow_pos (inv_pos.mpr hε) _)
    obtain ⟨ρ, hρ, g₀, hg₀, hg0, hgval, hgmem, hm, hcl⟩ :=
      exists_box_parametrization (cc x) x (hcc x) univ isOpen_univ (mem_univ _)
    let h : C(Fin (m+1) → ℝ, zs) := (ψ : C(M.space, zs)).comp g₀
    have hh : Topology.IsOpenEmbedding h := ψ.isOpenEmbedding.comp hg₀
    have h0 : h 0 = ψ x := congrArg ψ hg0
    have hval (u : Fin (m+1) → ℝ) : h u = e₁.symm (boxBall (e₁ (ψ x)) ρ u) := by
      rw [he₁x]
      exact congrArg ψ (hgval u)
    have hmem (u : Fin (m+1) → ℝ) : boxBall (e₁ (ψ x)) ρ u ∈ e₁.target := by
      rw [he₁x]
      exact ⟨(hgmem u).2, mem_univ _⟩
    have H₂ := H₁.comp_box hρ h hh h0 hval hmem
    have hL := X.isOrientedZeroChain (𝟙 ⦋r+2+m+1⦌ₛ) (m+1) hr (ψ x) _ σ (hpos x) H₂
    obtain ⟨hcy, heq⟩ := hL
    have hmh : MapsTo h ({0}ᶜ : Set (Fin (m+1) → ℝ)) ({ψ x}ᶜ : Set zs) := fun u hu he =>
      hm hu (ψ.injective he)
    have hmψ : MapsTo (ψ.symm : C(zs, M.space)) ({ψ x}ᶜ : Set zs) ({x}ᶜ : Set M.space) :=
      fun z hz (he : ψ.symm z = x) => hz (by
        change z = ψ x
        rw [← he, ψ.apply_symm_apply])
    rw [relativeEquivChains_embedding h hh (ψ x) h0 hmh] at heq
    have h₁ := congrArg ((Relative.inducedMap ℤ ({ψ x}ᶜ : Set zs) ({x}ᶜ : Set M.space)
      (ψ.symm : C(zs, M.space)) hmψ).homologyMap (m+1)) heq
    have e : (ψ.symm : C(zs, M.space)).comp h = g₀ :=
      ContinuousMap.ext fun u => ψ.symm_apply_apply (g₀ u)
    have h₂ : (Relative.inducedMap ℤ ({ψ x}ᶜ : Set zs) ({x}ᶜ : Set M.space)
          (ψ.symm : C(zs, M.space)) hmψ).homologyMap (m+1)
          ((Relative.inducedMap ℤ ({0}ᶜ : Set (Fin (m+1) → ℝ)) ({ψ x}ᶜ : Set zs) h
            hmh).homologyMap (m+1) (localStandardClass (m+1))) =
        relativeEquivChains M.space ({x}ᶜ : Set M.space) (m+1)
          (chartLocalClass (m+1) (cc x) x (hcc x)) := by
      refine (relativeInducedMap_comp h (ψ.symm : C(zs, M.space)) hmh hmψ (m+1) _).trans ?_
      refine Eq.trans ?_ hcl.symm
      have key : ∀ (a : C(Fin (m+1) → ℝ, M.space)) (ha : a = g₀)
          (haa : MapsTo a ({0}ᶜ : Set (Fin (m+1) → ℝ)) ({x}ᶜ : Set M.space)),
          (Relative.inducedMap ℤ ({0}ᶜ : Set (Fin (m+1) → ℝ)) ({x}ᶜ : Set M.space) a
            haa).homologyMap (m+1) (localStandardClass (m+1)) =
          (Relative.inducedMap ℤ ({0}ᶜ : Set (Fin (m+1) → ℝ)) ({x}ᶜ : Set M.space) g₀
            hm).homologyMap (m+1) (localStandardClass (m+1)) := by
        rintro a rfl haa
        rfl
      exact key _ e _
    have h₃ : (Relative.inducedMap ℤ ({ψ x}ᶜ : Set zs) ({x}ᶜ : Set M.space)
          (ψ.symm : C(zs, M.space)) hmψ).homologyMap (m+1)
          ((Relative.complex ℤ ({ψ x}ᶜ : Set zs)).cycleClass _ hcy) =
        pointClass (m+1) ((orientationSign (m+1) * (σ : ℤ)) • c') (Submodule.smul_mem _ _ hc')
          x := by
      unfold pointClass
      erw [ChainMap.homologyMap_cycleClass, ChainMap.homologyMap_cycleClass]
      refine congrArg ((Relative.complex ℤ ({x}ᶜ : Set M.space)).quotientMap (m+1))
        (Subtype.ext ?_)
      change (supportedComplex ℤ ({x}ᶜ : Set M.space)).projection.f (m+1)
          (push ℤ (ψ.symm : C(zs, M.space)) (m+1)
            ((orientationSign (m+1) * (σ : ℤ)) • X.cycle (𝟙 ⦋r+2+m+1⦌ₛ) (m+1))) =
        (supportedComplex ℤ ({x}ᶜ : Set M.space)).projection.f (m+1)
          ((orientationSign (m+1) * (σ : ℤ)) • c')
      rw [map_zsmul (push ℤ (ψ.symm : C(zs, M.space)) (m+1))]
    have h₄ : pointClass (m+1) ((orientationSign (m+1) * (σ : ℤ)) • c')
          (Submodule.smul_mem _ _ hc') x =
        relativeEquivChains M.space ({x}ᶜ : Set M.space) (m+1)
          (chartLocalClass (m+1) (cc x) x (hcc x)) :=
      h₃.symm.trans (h₁.trans h₂)
    have h₅ : pointClass (m+1) c hc x = s x • relativeEquivChains M.space ({x}ᶜ : Set M.space)
        (m+1) (chartLocalClass (m+1) (cc x) x (hcc x)) := by
      have h₆ : c = s x • ((orientationSign (m+1) * (σ : ℤ)) • c') := by
        change orientationSign (m+1) • c' = _
        rw [smul_smul, hσ]
        congr 1
        rw [mul_left_comm, hσσ, mul_one]
      have h₇ : pointClass (m+1) c hc x = s x • pointClass (m+1)
          ((orientationSign (m+1) * (σ : ℤ)) • c') (Submodule.smul_mem _ _ hc') x := by
        unfold pointClass
        rw [← map_zsmul]
        refine congrArg _ ?_
        refine (congrArg ((singularComplex ℤ M.space).quotientMap (m+1))
          (Subtype.ext h₆ : (⟨c, hc⟩ : (singularComplex ℤ M.space).cycles (m+1)) =
            s x • ⟨_, Submodule.smul_mem _ _ hc'⟩)).trans ?_
        exact map_zsmul ((singularComplex ℤ M.space).quotientMap (m+1)) (s x) _
      rw [h₇, h₄]
    rw [h₅, projection_fundamentalClass M (cc x) x (hcc x), hchart x x (hcc x)]
  obtain ⟨cF, hcF, hF⟩ := (singularComplex ℤ M.space).exists_representative (m+1)
    (integralAbsoluteHomologyEquiv M.space (m+1) M.fundamentalClass)
  change Chains ℤ M.space (m+1) at cF
  obtain ⟨b, hb⟩ := exists_boundary_of_pointClass_eq (m+1) cF c hcF hc fun x => by
    have h := hlocal x
    rw [← hF] at h
    exact h
  rw [← hF]
  refine ((singularComplex ℤ M.space).cycleClass_eq_iff hcF hc).mpr ?_
  have e : boundary ℤ (m+1) b = cF - c :=
    eq_sub_of_add_eq' hb.symm
  exact ⟨b, e⟩

theorem collapse_orientation {r m : ℕ} (M : ClosedOrientedManifold.{0} (m+1))
    [IsManifold 𝓘(ℝ, Fin (m+1) → ℝ) ∞ M.space] {Y : Type} [TopologicalSpace Y]
    (T : TubularEmbedding M.space (m+1) (r+2+m+1)) (f : C(M.space, Y))
    (γ : C(M.space, OrientedPlane (r+2+m+1) (r+2)))
    (hγ : ∀ y, (γ y).projection = T.normalProjection (T.embed y))
    (cc : M.space → OpenPartialHomeomorph M.space (Fin (m+1) → ℝ)) (s : M.space → ℤ)
    (hcc : ∀ y, y ∈ (cc y).source)
    (hatlas : ∀ y, cc y ∈ IsManifold.maximalAtlas 𝓘(ℝ, Fin (m+1) → ℝ) ∞ M.space)
    (hs : ∀ y, IsUnit (s y))
    (hchart : ∀ y w (hw : w ∈ (cc y).source), chartSign M (cc y) w hw = s y)
    (horient : ∀ y w, w ∈ (cc y).source → ∀ A : Frame (r+2+m+1) (r+2),
      γ w = Quotient.mk (frameSetoid _ _) A →
        0 < (s y : ℝ) * (normalMatrix (show r+2+m+1 = (m+1)+(r+2) by omega)
          (T.chartDerivative (cc y) w) A.1).det)
    (X : TransverseAdSimplex (r+2+m+2) (r+2) Y (r+2+m+1))
    (ψ : M.space ≃ₜ zeroSet X.simplex (𝟙 ⦋r+2+m+1⦌ₛ))
    (hψ : ∀ y, simplexCoordinates (ψ y).1 = T.embed y)
    (ε : ℝ) (hε : 0 < ε) (O : Set (Fin (r+2+m+1) → ℝ)) (hO : IsOpen O)
    (hOsub : O ⊆ openCoordinates (r+2+m+1) ∩ T.neighbourhood)
    (hOemb : ∀ y, T.embed y ∈ O)
    (hX : ∀ y : closedCoordinates (r+2+m+1), y.1 ∈ O → X.simplex (coordinatePoint y) =
      ThomSpace.stabilize (r+2+m+1) (r+2) Y
        (ThomSpace.point (γ (T.proj y.1)) (ε⁻¹ • T.section' y.1) (f (T.proj y.1)))) :
    ∃ (c : Chains ℤ M.space (m+1)) (hc : c ∈ (singularComplex ℤ M.space).cycles (m+1)),
      integralAbsoluteHomologyEquiv M.space (m+1) M.fundamentalClass =
        (singularComplex ℤ M.space).cycleClass c hc ∧
      X.cycle (𝟙 ⦋r+2+m+1⦌ₛ) (m+1) =
        push ℤ (ψ : C(M.space, zeroSet X.simplex (𝟙 ⦋r+2+m+1⦌ₛ))) (m+1)
          (orientationSign (m+1) • c) := by
  refine collapse_orientation_frame M T f γ hγ cc s hcc hatlas hs hchart horient
    (stabilizationFrame (r+2+m+1)).1 (stabilizationFrame (r+2+m+1)).2 X ψ hψ ε hε O hO hOsub
    hOemb fun y hy B hB A hA => ?_
  rw [hX y hy, hB, ThomSpace.stabilize_point]
  have e : planeInclusionFrame B = A := by
    refine Subtype.ext (Eq.trans ?_ hA.symm)
    ext i j
    rw [planeInclusionFrame_val]
  rw [← e]
  rfl

end Novikov

end
