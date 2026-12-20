module

public import Novikov.OrbitProjectiveSpectrum
public import Novikov.ProjectiveStableHurewicz
public import Novikov.ProjectiveAdEdgeComparison
public import Novikov.ReducedOrbitRationalDiagram

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits Opposite
open scoped Classical Simplicial TensorProduct

namespace Novikov

open AdditiveAdjoint

universe v

section ProjectiveAd

variable {C D : Type v} [Category.{v} C] [Category.{v} D] [Preadditive C] [Preadditive D]
    (F : C ⥤ D) [F.Additive] (d : AdditiveAdjoint C) (d' : AdditiveAdjoint D)
    (h : ∀ {X Y : C} (f : X ⟶ Y), F.map (d.adj X Y f) = d'.adj (F.obj X) (F.obj Y) (F.map f))
    (valid : ∀ {k : ℤ} {S : SemiSimplexCategory} (A : d.matrixAdjointData.ProjectiveAd k S),
      (mapProjectiveAdData F d d' h A.val).IsAd d'.matrixAdjointData)

def projectiveAdPiZeroMap (k : ℤ) :
    projectiveCobordismPiZero d.matrixAdjointData k → projectiveCobordismPiZero d'.matrixAdjointData k :=
  Quot.lift (fun A => Quot.mk _ ⟨mapProjectiveAdData F d d' h A.val,valid A⟩)
    (by
      intro A B hAB
      obtain ⟨E,hA,hB⟩ := hAB
      apply Quot.sound
      refine ⟨⟨mapProjectiveAdData F d d' h E.val,valid E⟩,?_,?_⟩
      · change (mapProjectiveAdData F d d' h E.val).restrict d'.matrixAdjointData (edgeVertex 0) =
          mapProjectiveAdData F d d' h A.val
        exact (mapProjectiveAdData_restrict F d d' h (edgeVertex 0) E.val).symm.trans
          (congrArg (mapProjectiveAdData F d d' h) hA)
      · change (mapProjectiveAdData F d d' h E.val).restrict d'.matrixAdjointData (edgeVertex 1) =
          mapProjectiveAdData F d d' h B.val
        exact (mapProjectiveAdData_restrict F d d' h (edgeVertex 1) E.val).symm.trans
          (congrArg (mapProjectiveAdData F d d' h) hB))

theorem projectiveStableMapOfValidity_hurewicz (k : ℤ)
    (x : projectiveCobordismPiZero d.matrixAdjointData k) :
    HomologicalComplex.homologyMap (projectiveStableMapOfValidity F d d' h valid) (-k)
      (projectiveStableHurewiczAt d.matrixAdjointData (canonicalZeroProjectiveChain C)
        (canonicalZeroProjectiveChain_isZero C) k x) =
    projectiveStableHurewiczAt d'.matrixAdjointData (canonicalZeroProjectiveChain D)
      (canonicalZeroProjectiveChain_isZero D) k (projectiveAdPiZeroMap F d d' h valid k x) := by
  induction x using Quot.ind with
  | mk A =>
    let P := canonicalProjectiveStableData d
    let Q := canonicalProjectiveStableData d'
    let B : d'.matrixAdjointData.ProjectiveAd k ⦋0⦌ₛ := ⟨mapProjectiveAdData F d d' h A.val,valid A⟩
    change HomologicalComplex.homologyMap (projectiveStableMapOfValidity F d d' h valid) (-k)
      (P.stableVertexHurewicz k A) = Q.stableVertexHurewicz k B
    apply P.stableVertexHurewicz_natural Q
    obtain ⟨B',hB',hmap⟩ := projectiveStableMapOfValidity_spec F d d' h valid k 0 A
    have hB : B' = B := Subtype.ext hB'
    subst B'
    have hDegree (j : ℤ) (e : (0 : ℤ)-k=j) :
        (projectiveStableMapOfValidity F d d' h valid).f j (P.stableGenerator k 0 j e A) =
          Q.stableGenerator k 0 j e B := by
      subst j
      exact hmap
    exact hDegree (-k) (zero_sub k)

theorem projectiveAdPiZeroMap_toL (k : ℤ) (x : projectiveCobordismPiZero d.matrixAdjointData k) :
    projectiveCobordismPiZeroToL d'.matrixAdjointData k (projectiveAdPiZeroMap F d d' h valid k x) =
      projectiveSymmetricLMap F d d' h (-k) (projectiveCobordismPiZeroToL d.matrixAdjointData k x) := by
  induction x using Quot.ind with
  | mk A =>
    let B : d'.matrixAdjointData.ProjectiveAd k ⦋0⦌ₛ := ⟨mapProjectiveAdData F d d' h A.val,valid A⟩
    let P := projectiveAdVertexComplex d.matrixAdjointData k A
    let Q := projectiveAdVertexComplex d'.matrixAdjointData k B
    let e : ((⦋0⦌ₛ.len : ℤ)-k) = -k := by change (0:ℤ)-k = -k; omega
    have hA₀ (E : (properSimplexFaces ⦋0⦌ₛ).FullSubcategory) : IsZero (A.val.chain.obj E.obj) :=
      (Nat.not_lt_zero _ E.property).elim
    have hB₀ (E : (properSimplexFaces ⦋0⦌ₛ).FullSubcategory) : IsZero (B.val.chain.obj E.obj) :=
      (Nat.not_lt_zero _ E.property).elim
    let P₀ := projectiveAdClosedComplex d.matrixAdjointData A hA₀
    let Q₀ := projectiveAdClosedComplex d'.matrixAdjointData B hB₀
    have hA₁ : P.chain = A.val.chain.obj (projectiveAdTop ⦋0⦌ₛ) :=
      (castPoincareComplex_chain d.matrixAdjointData e P₀).trans
        (projectiveAdClosedComplex_chain d.matrixAdjointData A hA₀)
    have hB₁ : Q.chain = B.val.chain.obj (projectiveAdTop ⦋0⦌ₛ) :=
      (castPoincareComplex_chain d'.matrixAdjointData e Q₀).trans
        (projectiveAdClosedComplex_chain d'.matrixAdjointData B hB₀)
    have hA₂ : HEq (quasiOfSymmetric d.matrixAdjointData P.structureData)
        (A.val.pairing (projectiveAdTop ⦋0⦌ₛ)) :=
      (castPoincareComplex_pairing d.matrixAdjointData e P₀).trans
        (projectiveAdClosedComplex_pairing d.matrixAdjointData A hA₀)
    have hB₂ : HEq (quasiOfSymmetric d'.matrixAdjointData Q.structureData)
        (B.val.pairing (projectiveAdTop ⦋0⦌ₛ)) :=
      (castPoincareComplex_pairing d'.matrixAdjointData e Q₀).trans
        (projectiveAdClosedComplex_pairing d'.matrixAdjointData B hB₀)
    change symmetricLClass d'.matrixAdjointData Q =
      projectiveSymmetricLMap F d d' h (-k) (symmetricLClass d.matrixAdjointData P)
    have hClass : symmetricLClass d'.matrixAdjointData Q =
        symmetricLClass d'.matrixAdjointData (mapSymmetricPoincareComplex F d d' h P) := by
      apply symmetricLClass_of_same_pairing
      · exact hB₁.trans (congrArg (projectiveChainMapFunctor F).obj hA₁).symm
      · exact hB₂.trans ((mapQuasiSymmetric_heq F d d' h hA₁ e.symm hA₂).symm.trans
          (heq_of_eq (mapQuasiSymmetric_ofSymmetric F d d' h P.structureData)))
    exact hClass.trans (projectiveSymmetricLMap_class F d d' h P).symm

end ProjectiveAd

section Reduced

open Bost Bost.CrossedProduct HomologicalComplex

variable {G R : Type} [Group G] [NonUnitalCStarAlgebra R]
    (validTransport : StrictProjectiveAdTransport) (γ : IsometricAction ℂ G R) [γ.PreservesStar] (n : ℤ)

variable
  (e : ∀ K : Orbit G, ((transportOrbitProjectiveSpectrum validTransport (cstarUnitizationAction γ)).obj K).homology n ≃ₗ[ℚ]
    (ℚ ⊗[ℤ] TransportProjectiveL (S:=G ⧸ K.subgroup) (cstarUnitizationAction γ) n))
  (e₀ : ∀ K : Orbit G, ((transportOrbitProjectiveSpectrum validTransport (AlgebraicTransport.trivialAction (G:=G))).obj K).homology n ≃ₗ[ℚ]
    (ℚ ⊗[ℤ] TransportProjectiveL (S:=G ⧸ K.subgroup) (AlgebraicTransport.trivialAction (G:=G)) n))
  (hAug : ∀ (K : Orbit G) (x : ((transportOrbitProjectiveSpectrum validTransport (cstarUnitizationAction γ)).obj K).homology n),
    e₀ K (homologyMap ((transportOrbitAugmentationSpectrumMap validTransport γ).app K) n x) =
      transportAugmentationLMap (S:=G ⧸ K.subgroup) γ n (e K x))

def reducedOrbitHomologyLinearEquiv (K : Orbit G) :
    ((reducedOrbitRationalSpectrumDiagram validTransport γ).obj K).homology n ≃ₗ[ℚ]
      ReducedTransportLQ (S:=G ⧸ K.subgroup) γ n := by
  let a := (transportOrbitAugmentationSpectrumMap validTransport γ).app K
  let s := (transportOrbitScalarSpectrumMap validTransport γ).app K
  have hs : s ≫ a = 𝟙 _ := congrArg (fun η => η.app K) (transportOrbitAugmentationSpectrum_split validTransport γ)
  let k := Banach.splitKernelHomologyEquiv a s hs n
  let T := ReducedTransportLQ (S:=G ⧸ K.subgroup) γ n
  let g : LinearMap.ker (homologyMap a n).hom →ₗ[ℚ] T := {
    toFun := fun x => ⟨e K x.val,by
      have hx : homologyMap a n x.val = 0 := x.property
      exact (hAug K x.val).symm.trans ((congrArg (e₀ K) hx).trans (map_zero (e₀ K)))⟩
    map_add' := fun x y => Subtype.ext (map_add (e K) x.val y.val)
    map_smul' := fun r x => Subtype.ext (map_smul (e K) r x.val) }
  refine k.trans (LinearEquiv.ofBijective g ⟨?_,?_⟩)
  · intro x y hxy
    apply Subtype.ext
    apply (e K).injective
    exact congrArg Subtype.val hxy
  · intro y
    let x := (e K).symm y.val
    have hx : homologyMap a n x = 0 := by
      apply (e₀ K).injective
      exact (hAug K x).trans ((congrArg (transportAugmentationLMap (S:=G ⧸ K.subgroup) γ n)
        ((e K).apply_symm_apply y.val)).trans (y.property.trans (map_zero (e₀ K)).symm))
    exact ⟨⟨x,hx⟩,Subtype.ext ((e K).apply_symm_apply y.val)⟩

private theorem reducedOrbitHomologyLinearEquiv_apply (K : Orbit G)
    (x : ((reducedOrbitRationalSpectrumDiagram validTransport γ).obj K).homology n) :
    (reducedOrbitHomologyLinearEquiv validTransport γ n e e₀ hAug K x).val =
      e K (homologyMap (kernel.ι ((transportOrbitAugmentationSpectrumMap validTransport γ).app K)) n x) := rfl

def reducedOrbitSpectrumHomologyIsoOfTransport
    (hMap : ∀ {K L : Orbit G} (f : K ⟶ L)
        (x : ((transportOrbitProjectiveSpectrum validTransport (cstarUnitizationAction γ)).obj K).homology n),
      e L (homologyMap ((transportOrbitProjectiveSpectrum validTransport (cstarUnitizationAction γ)).map f) n x) =
        rationalTransportLMap (cstarUnitizationAction γ) f n (e K x)) :
    reducedOrbitRationalSpectrumDiagram validTransport γ ⋙ homologyFunctor (ModuleCat.{1} ℚ) (ComplexShape.down ℤ) n ≅
      reducedOrbitLQDiagram γ n :=
  NatIso.ofComponents (fun K => (reducedOrbitHomologyLinearEquiv validTransport γ n e e₀ hAug K).toModuleIso)
    (by
      intro K L f
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      let a := transportOrbitAugmentationSpectrumMap validTransport γ
      let u := transportOrbitProjectiveSpectrum validTransport (cstarUnitizationAction γ)
      let r := reducedOrbitRationalSpectrumDiagram validTransport γ
      change (r.obj K).homology n at x
      change (reducedOrbitHomologyLinearEquiv validTransport γ n e e₀ hAug L (homologyMap (r.map f) n x)).val =
        rationalTransportLMap (cstarUnitizationAction γ) f n
          (reducedOrbitHomologyLinearEquiv validTransport γ n e e₀ hAug K x).val
      have hSquare : r.map f ≫ kernel.ι (a.app L) = kernel.ι (a.app K) ≫ u.map f :=
        reducedOrbitRationalSpectrumDiagram_map_ι validTransport γ f
      have hH : homologyMap (r.map f) n ≫ homologyMap (kernel.ι (a.app L)) n =
          homologyMap (kernel.ι (a.app K)) n ≫ homologyMap (u.map f) n := by
        let H := homologyFunctor (ModuleCat.{1} ℚ) (ComplexShape.down ℤ) n
        exact (H.map_comp (r.map f) (kernel.ι (a.app L))).symm.trans
          ((H.congr_map hSquare).trans (H.map_comp (kernel.ι (a.app K)) (u.map f)))
      have hx : homologyMap (kernel.ι (a.app L)) n (homologyMap (r.map f) n x) =
          homologyMap (u.map f) n (homologyMap (kernel.ι (a.app K)) n x) :=
        ConcreteCategory.congr_hom hH x
      exact (reducedOrbitHomologyLinearEquiv_apply validTransport γ n e e₀ hAug L
        (homologyMap (r.map f) n x)).trans ((congrArg (e L) hx).trans
          ((hMap f (homologyMap (kernel.ι (a.app K)) n x)).trans
            (congrArg (rationalTransportLMap (cstarUnitizationAction γ) f n)
              (reducedOrbitHomologyLinearEquiv_apply validTransport γ n e e₀ hAug K x).symm))))

end Reduced

end Novikov
