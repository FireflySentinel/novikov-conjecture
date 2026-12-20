module

public import Novikov.TransverseAdHurewicz
public import Novikov.BorelLabelTransport
public import Novikov.AssemblyOrbitReduction
public import Novikov.RealizationModel

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite
open scoped Simplicial

namespace Novikov

namespace RationalStableSemiSimplicialData

universe u

variable {K K' K'' : SemiSimplexCategoryᵒᵖ ⥤ Type u}

theorem shiftedSetChainMap_id (k : ℤ) : shiftedSetChainMap (𝟙 K) k = 𝟙 _ := by
  have h : semiSimplicialModuleChainMap (Functor.whiskerRight (𝟙 K) stableRationalFree.{u}) =
      𝟙 _ := by
    refine HomologicalComplex.Hom.ext (funext fun n => ?_)
    exact stableRationalFree.{u}.map_id _
  unfold shiftedSetChainMap
  rw [h, extendMap_id]

theorem shiftedSetChainMap_comp (φ : K ⟶ K') (ψ : K' ⟶ K'') (k : ℤ) :
    shiftedSetChainMap (φ ≫ ψ) k = shiftedSetChainMap φ k ≫ shiftedSetChainMap ψ k := by
  have h : semiSimplicialModuleChainMap (Functor.whiskerRight (φ ≫ ψ) stableRationalFree.{u}) =
      semiSimplicialModuleChainMap (Functor.whiskerRight φ stableRationalFree.{u}) ≫
        semiSimplicialModuleChainMap (Functor.whiskerRight ψ stableRationalFree.{u}) := by
    refine HomologicalComplex.Hom.ext (funext fun n => ?_)
    exact stableRationalFree.{u}.map_comp _ _
  unfold shiftedSetChainMap
  rw [h, extendMap_comp]

end RationalStableSemiSimplicialData

open RationalStableSemiSimplicialData

variable (G : Type) [Group G]

def orbitBorelLabelling (S : Type) [MulAction G S] :
    BorelLabelling G S (borelOrbitSpace G S) where
  model := borelOrbitProjection G S
  label := borelOrbitLabel G S
  label_path γ := borelOrbitLabel_path G S γ

def classifyingBorelLabelling :
    BorelLabelling G (G ⧸ (⊤ : Subgroup G)) (classifyingSpace G) where
  model := (realizationModelIso (groupNerve G)).hom.hom
  label _ := ((1:G) : G ⧸ (⊤ : Subgroup G))
  label_path _ := by
    have : Subsingleton (G ⧸ (⊤ : Subgroup G)) := QuotientGroup.subsingleton_quotient_top
    exact Subsingleton.elim _ _

def borelBasePoint : RealizationModel (groupNerve G) :=
  universalGroupProjection G
    (realizationModelMk (tupleSimplicial G) ⦋0⦌ (fun _ => 1) (Convexity.StdSimplex.single 0))

def pointBorelLabelling : BorelLabelling G G PUnit where
  model := ContinuousMap.const PUnit (borelBasePoint G)
  label _ := (1:G)
  label_path {y z} γ := by
    have h : borelDeck G (γ.map (ContinuousMap.const PUnit (borelBasePoint G))) = 1 := by
      induction γ using Quotient.ind with
      | _ γ =>
        exact (congrArg (fun p => borelDeck G (Path.Homotopic.Quotient.mk p))
          (Path.ext (funext fun _ => rfl) :
            γ.map (ContinuousMap.const PUnit (borelBasePoint G)).continuous =
              Path.refl (borelBasePoint G))).trans (borelDeck_refl G _)
    exact (congrArg (fun g : G => g⁻¹ • (1:G)) h).trans (by rw [inv_one, one_smul])

theorem borelChainMap_natural {S T Y Y' : Type} [MulAction G S] [MulAction G T]
    [TopologicalSpace Y] [TopologicalSpace Y']
    (L : BorelLabelling G S Y) (L' : BorelLabelling G T Y') (φ : S →[G] T) (g : C(Y, Y'))
    (hm : L'.model.comp g = L.model) (hl : ∀ y, L'.label (g y) = φ (L.label y)) :
    L.chainMap ≫ algebraicTransportProjectiveChainMap strictProjectiveAdTransport φ =
      pathStableMap g ≫ L'.chainMap := by
  refine (projectiveStableMap_comp strictProjectiveAdTransport L.functor (pathLinearAdjoint Y)
    (algebraicAdjointData G S) (fun f => L.functor_adj f)
    (AlgebraicTransport.mapObjects φ) (algebraicAdjointData G T)
    (algebraicTransportObjectsAdjoint φ)).symm.trans (Eq.trans ?_
      (projectiveStableMap_comp strictProjectiveAdTransport (pathLinearMap g)
        (pathLinearAdjoint Y) (pathLinearAdjoint Y') (fun a => pathLinearMap_adj g a) L'.functor
        (algebraicAdjointData G T) (fun f => L'.functor_adj f)))
  exact projectiveStableMap_congr strictProjectiveAdTransport
    (pathLinearMap_comp_functor L L' φ g hm hl) _ _ _ _

theorem orbitBorelLabelling_augment_functor (S : Type) [MulAction G S] :
    (orbitBorelLabelling G S).functor ⋙ algebraicAugmentFree (G:=G) (S:=S) =
      pathLinearMap (ContinuousMap.const (borelOrbitSpace G S) PUnit.unit) ⋙
        (pointBorelLabelling G).functor := by
  let L := orbitBorelLabelling G S
  let g := ContinuousMap.const (borelOrbitSpace G S) PUnit.unit
  have key : ∀ (x x' : FundamentalGroupoid (borelOrbitSpace G S)) (f : (x ⟶ x') →₀ ℂ),
      ((algebraicAugmentFree (G:=G) (S:=S)).map
          (L.functor.map (X := CategoryTheory.Free.of ℂ x) (Y := CategoryTheory.Free.of ℂ x') f)).val =
        ((pointBorelLabelling G).functor.map ((pathLinearMap g).map
          (X := CategoryTheory.Free.of ℂ x) (Y := CategoryTheory.Free.of ℂ x') f)).val := by
    intro x x' f
    induction f using Finsupp.induction_linear with
    | zero =>
      exact (congrArg Subtype.val ((congrArg (algebraicAugmentFree (G:=G) (S:=S)).map
          (Functor.map_zero L.functor _ _)).trans (Functor.map_zero _ _ _))).trans
        ((congrArg Subtype.val ((congrArg ((pointBorelLabelling G).functor.map)
          (Functor.map_zero (pathLinearMap g) _ _)).trans
          (Functor.map_zero (pointBorelLabelling G).functor _ _))).symm)
    | add a b ha hb =>
      refine (congrArg Subtype.val ((congrArg (algebraicAugmentFree (G:=G) (S:=S)).map
          L.functor.map_add).trans (algebraicAugmentFree (G:=G) (S:=S)).map_add)).trans
        (Eq.trans ?_ (congrArg Subtype.val
          ((congrArg ((pointBorelLabelling G).functor.map) (pathLinearMap g).map_add).trans
            (pointBorelLabelling G).functor.map_add)).symm)
      exact congrArg₂ (· + ·) ha hb
    | single a c =>
      have hd : borelDeck G (Path.Homotopic.Quotient.map (Path.Homotopic.Quotient.map a g)
          (pointBorelLabelling G).model) = 1 := by
        induction a using Quotient.ind with
        | _ a =>
          exact (congrArg (fun p => borelDeck G (Path.Homotopic.Quotient.mk p))
            (Path.ext (funext fun _ => rfl) :
              (a.map g.continuous).map (pointBorelLabelling G).model.continuous =
                Path.refl (borelBasePoint G))).trans (borelDeck_refl G _)
      refine (congrArg (fun m => ((algebraicAugmentFree (G:=G) (S:=S)).map m).val)
          (L.functor_single a c)).trans (Eq.trans ?_ (congrArg Subtype.val
        ((congrArg ((pointBorelLabelling G).functor.map) (pathLinearMap_single g a c)).trans
          ((pointBorelLabelling G).functor_single _ c))).symm)
      change MonoidAlgebra.single (1:G) (groupRingAugmentation
        (MonoidAlgebra.single (borelDeck G (Path.Homotopic.Quotient.map a L.model))⁻¹ c)) =
          MonoidAlgebra.single (borelDeck G (Path.Homotopic.Quotient.map
            (Path.Homotopic.Quotient.map a g) (pointBorelLabelling G).model))⁻¹ c
      rw [groupRingAugmentation_single, hd, inv_one]
  have hobj : ∀ X : PathLinear (borelOrbitSpace G S),
      ((orbitBorelLabelling G S).functor ⋙ algebraicAugmentFree (G:=G) (S:=S)).obj X =
        (pathLinearMap g ⋙ (pointBorelLabelling G).functor).obj X := fun _ => rfl
  refine CategoryTheory.Functor.ext hobj fun X Z f => ?_
  refine Subtype.ext ((key _ _ f).trans ?_)
  change _ = ((eqToHom (hobj Z).symm).val *
      ((pointBorelLabelling G).functor.map ((pathLinearMap g).map f)).val) * (eqToHom (hobj X)).val
  rw [algebraicTransport_eqToHom_val, algebraicTransport_eqToHom_val, one_mul, mul_one]
  rfl

theorem borelChainMap_augmentation (S : Type) [MulAction G S] :
    (orbitBorelLabelling G S).chainMap ≫
        algebraicTransportRegularAugmentation (G:=G) (S:=S) strictProjectiveAdTransport =
      pathStableMap (ContinuousMap.const (borelOrbitSpace G S) PUnit.unit) ≫
        (pointBorelLabelling G).chainMap := by
  let g := ContinuousMap.const (borelOrbitSpace G S) PUnit.unit
  refine (projectiveStableMap_comp strictProjectiveAdTransport (orbitBorelLabelling G S).functor
    (pathLinearAdjoint (borelOrbitSpace G S)) (algebraicAdjointData G S)
    (fun f => (orbitBorelLabelling G S).functor_adj f)
    (algebraicAugmentFree (G:=G) (S:=S)) (algebraicAdjointData G G)
    algebraicAugmentFree_adjoint).symm.trans (Eq.trans ?_
      (projectiveStableMap_comp strictProjectiveAdTransport (pathLinearMap g)
        (pathLinearAdjoint (borelOrbitSpace G S)) (pathLinearAdjoint PUnit)
        (fun a => pathLinearMap_adj g a) (pointBorelLabelling G).functor
        (algebraicAdjointData G G) (fun f => (pointBorelLabelling G).functor_adj f)))
  exact projectiveStableMap_congr strictProjectiveAdTransport
    (orbitBorelLabelling_augment_functor G S) _ _ _ _

def borelOrbitToClassifying (S : Type) [MulAction G S] :
    C(borelOrbitSpace G S, classifyingSpace G) :=
  (realizationModelIso (groupNerve G)).inv.hom.comp (borelOrbitProjection G S)

theorem classifyingBorelLabelling_model_comp (S : Type) [MulAction G S] :
    (classifyingBorelLabelling G).model.comp (borelOrbitToClassifying G S) =
      (orbitBorelLabelling G S).model := by
  refine ContinuousMap.ext fun y => ?_
  exact ConcreteCategory.congr_hom (realizationModelIso (groupNerve G)).inv_hom_id
    (borelOrbitProjection G S y)

theorem borelOrbitMap_id (S : Type) [MulAction G S] :
    borelOrbitMap G S (MulActionHom.id G : S →[G] S) = ContinuousMap.id _ := by
  refine ContinuousMap.ext fun y => ?_
  induction y using Quotient.ind with
  | _ x => rfl

theorem borelOrbitMap_comp {S T U : Type} [MulAction G S] [MulAction G T] [MulAction G U]
    (φ : S →[G] T) (ψ : T →[G] U) :
    borelOrbitMap G S (ψ.comp φ) = (borelOrbitMap G T ψ).comp (borelOrbitMap G S φ) := by
  refine ContinuousMap.ext fun y => ?_
  induction y using Quotient.ind with
  | _ x => rfl

theorem borelOrbitToClassifying_map {S T : Type} [MulAction G S] [MulAction G T] (φ : S →[G] T) :
    (borelOrbitToClassifying G T).comp (borelOrbitMap G S φ) = borelOrbitToClassifying G S := by
  refine ContinuousMap.ext fun y => ?_
  exact congrArg (realizationModelIso (groupNerve G)).inv.hom (borelOrbitProjection_map G S φ y)

variable (q k : ℕ)

def borelTransverseFamily :
    (Orbit.TrivialOrbits G).FullSubcategory ⥤ ChainComplex (ModuleCat.{1} ℚ) ℤ where
  obj K := transverseAdChains q k (borelOrbitSpace G (G ⧸ K.obj.subgroup))
  map m := shiftedSetChainMap (TransverseAdSimplex.levelMap q k (borelOrbitMap G _ m.hom)) (k:ℤ)
  map_id K := by
    have h : borelOrbitMap G (G ⧸ K.obj.subgroup) (𝟙 K : K ⟶ K).hom = ContinuousMap.id _ :=
      borelOrbitMap_id G _
    rw [h, TransverseAdSimplex.levelMap_id, shiftedSetChainMap_id]
  map_comp {K K' K''} m m' := by
    have h : borelOrbitMap G (G ⧸ K.obj.subgroup) (m ≫ m').hom =
        (borelOrbitMap G _ m'.hom).comp (borelOrbitMap G _ m.hom) :=
      borelOrbitMap_comp G m.hom m'.hom
    rw [h, TransverseAdSimplex.levelMap_comp, shiftedSetChainMap_comp]

def borelTransverseToTotal :
    borelTransverseFamily G q k ⟶
      (Functor.const _).obj (transverseAdChains q k (classifyingSpace G)) where
  app K := shiftedSetChainMap
    (TransverseAdSimplex.levelMap q k (borelOrbitToClassifying G (G ⧸ K.obj.subgroup))) (k:ℤ)
  naturality K K' m := by
    refine Eq.trans ?_ (Category.comp_id _).symm
    change shiftedSetChainMap (TransverseAdSimplex.levelMap q k (borelOrbitMap G _ m.hom)) (k:ℤ) ≫
      shiftedSetChainMap (TransverseAdSimplex.levelMap q k (borelOrbitToClassifying G _)) (k:ℤ) = _
    rw [← shiftedSetChainMap_comp, ← TransverseAdSimplex.levelMap_comp,
      borelOrbitToClassifying_map]

def borelTransverseToPoint :
    borelTransverseFamily G q k ⟶ (Functor.const _).obj (transverseAdChains q k PUnit) where
  app K := shiftedSetChainMap (TransverseAdSimplex.levelMap q k
    (ContinuousMap.const (borelOrbitSpace G (G ⧸ K.obj.subgroup)) PUnit.unit)) (k:ℤ)
  naturality K K' m := by
    refine Eq.trans ?_ (Category.comp_id _).symm
    change shiftedSetChainMap (TransverseAdSimplex.levelMap q k (borelOrbitMap G _ m.hom)) (k:ℤ) ≫
      shiftedSetChainMap (TransverseAdSimplex.levelMap q k (ContinuousMap.const _ PUnit.unit))
        (k:ℤ) = _
    rw [← shiftedSetChainMap_comp, ← TransverseAdSimplex.levelMap_comp]
    rfl

def borelTransverseComparison :
    borelTransverseFamily G q k ⟶
      (Orbit.TrivialOrbits G).ι ⋙ algebraicOrbitProjectiveSpectrum strictProjectiveAdTransport G where
  app K := transverseAdStableMap q k (borelOrbitSpace G (G ⧸ K.obj.subgroup)) ≫
    (orbitBorelLabelling G (G ⧸ K.obj.subgroup)).chainMap
  naturality K K' m := by
    change shiftedSetChainMap (TransverseAdSimplex.levelMap q k (borelOrbitMap G _ m.hom)) (k:ℤ) ≫
        transverseAdStableMap q k _ ≫ (orbitBorelLabelling G (G ⧸ K'.obj.subgroup)).chainMap =
      (transverseAdStableMap q k _ ≫ (orbitBorelLabelling G (G ⧸ K.obj.subgroup)).chainMap) ≫
        algebraicTransportProjectiveChainMap strictProjectiveAdTransport m.hom
    rw [← Category.assoc, transverseAdStableMap_natural, Category.assoc, Category.assoc,
      borelChainMap_natural G (orbitBorelLabelling G _) (orbitBorelLabelling G _) m.hom
        (borelOrbitMap G _ m.hom)
        (ContinuousMap.ext fun y => borelOrbitProjection_map G _ m.hom y)
        (fun y => borelOrbitLabel_map G _ m.hom y)]

def transverseAdTotalComparison :
    transverseAdChains q k (classifyingSpace G) ⟶
      (algebraicOrbitProjectiveSpectrum strictProjectiveAdTransport G).obj (Orbit.terminal G) :=
  transverseAdStableMap q k (classifyingSpace G) ≫ (classifyingBorelLabelling G).chainMap

def transverseAdPointComparison :
    transverseAdChains q k PUnit ⟶ algebraicTransportProjectiveChains G G :=
  transverseAdStableMap q k PUnit ≫ (pointBorelLabelling G).chainMap

theorem borelTransverseComparison_total (K : (Orbit.TrivialOrbits G).FullSubcategory) :
    (borelTransverseToTotal G q k).app K ≫ transverseAdTotalComparison G q k =
      (borelTransverseComparison G q k).app K ≫
        (algebraicOrbitProjectiveSpectrum strictProjectiveAdTransport G).map
          (Orbit.terminalIsTerminal.from K.obj) := by
  let φ : (G ⧸ K.obj.subgroup) →[G] (G ⧸ (⊤ : Subgroup G)) := Orbit.terminalIsTerminal.from K.obj
  change shiftedSetChainMap (TransverseAdSimplex.levelMap q k (borelOrbitToClassifying G _)) (k:ℤ) ≫
      transverseAdStableMap q k _ ≫ (classifyingBorelLabelling G).chainMap =
    (transverseAdStableMap q k _ ≫ (orbitBorelLabelling G (G ⧸ K.obj.subgroup)).chainMap) ≫
      algebraicTransportProjectiveChainMap strictProjectiveAdTransport φ
  rw [← Category.assoc, transverseAdStableMap_natural, Category.assoc, Category.assoc,
    borelChainMap_natural G (orbitBorelLabelling G _) (classifyingBorelLabelling G) φ
      (borelOrbitToClassifying G _) (classifyingBorelLabelling_model_comp G _)
      (fun y => by
        have : Subsingleton (G ⧸ (⊤ : Subgroup G)) := QuotientGroup.subsingleton_quotient_top
        exact Subsingleton.elim _ _)]

theorem borelTransverseComparison_point (K : (Orbit.TrivialOrbits G).FullSubcategory) :
    (borelTransverseComparison G q k).app K ≫
        algebraicTransportRegularAugmentation (G:=G) (S:=G ⧸ K.obj.subgroup)
          strictProjectiveAdTransport =
      (borelTransverseToPoint G q k).app K ≫ transverseAdPointComparison G q k := by
  change (transverseAdStableMap q k _ ≫ (orbitBorelLabelling G (G ⧸ K.obj.subgroup)).chainMap) ≫
      algebraicTransportRegularAugmentation strictProjectiveAdTransport =
    shiftedSetChainMap (TransverseAdSimplex.levelMap q k
        (ContinuousMap.const (borelOrbitSpace G (G ⧸ K.obj.subgroup)) PUnit.unit)) (k:ℤ) ≫
      transverseAdStableMap q k PUnit ≫ (pointBorelLabelling G).chainMap
  rw [Category.assoc, borelChainMap_augmentation, ← Category.assoc, ← Category.assoc,
    transverseAdStableMap_natural]

theorem assemblyGeometricLHomologyClass_of_transverseAd
    (h : ∀ K : (Orbit.TrivialOrbits G).FullSubcategory,
      QuasiIso (algebraicTransportRegularAugmentation (G:=G) (S:=G ⧸ K.obj.subgroup)
        strictProjectiveAdTransport))
    (e : ∀ j : ℤ, (algebraicTransportProjectiveChains G G).homology j ≅ augmentationModule G j)
    {d : ℕ} (M : ClosedOrientedManifold d) (L : ∀ i : ℕ, rationalCohomology M.space (4*i))
    (f : M.space ⟶ classifyingSpace G)
    (w : (rationalSpectrumBarTotal (borelTransverseFamily G q k)).homology (d:ℤ))
    (hclass : homologyMap (rationalSpectrumBarNatMap
          ((Functor.const (Orbit.TrivialOrbits G).FullSubcategory).map
            (transverseAdPointComparison G q k))) (d:ℤ)
          (homologyMap (rationalSpectrumBarNatMap (borelTransverseToPoint G q k)) (d:ℤ) w) =
        homologyMap (spectrumFamilyAugmentation
            (algebraicOrbitProjectiveSpectrum strictProjectiveAdTransport G)
            (algebraicOrbitRegularAugmentation strictProjectiveAdTransport G)
            (Orbit.TrivialOrbits G)) (d:ℤ)
          ((trivialOrbitSpectrumHomologyEquiv strictProjectiveAdTransport G h e d).symm
            (fourToTwoPeriodicHomology (classifyingSpace G) d
              (rationalPeriodicHomologyMap f 4 (d:ℤ) (geometricLHomologyClass M L))))) :
    homologyMap (transverseAdTotalComparison G q k ≫
          (terminalAlgebraicTransportSpectrumIso strictProjectiveAdTransport G).hom) (d:ℤ)
        (homologyMap (rationalSpectrumBarAugmentation (borelTransverseFamily G q k)
          (borelTransverseToTotal G q k)) (d:ℤ) w) =
      assemblyGeometricLHomologyClass strictProjectiveAdTransport G h e M L f :=
  assemblyGeometricLHomologyClass_of_orbit_squares strictProjectiveAdTransport G h e M L f
    (borelTransverseFamily G q k) (borelTransverseToTotal G q k) (borelTransverseToPoint G q k)
    (borelTransverseComparison G q k) (transverseAdTotalComparison G q k)
    (transverseAdPointComparison G q k) (borelTransverseComparison_total G q k)
    (borelTransverseComparison_point G q k) w hclass

end Novikov
