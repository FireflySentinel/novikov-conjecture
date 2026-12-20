module

public import Novikov.ProductSignatureFormula
public import Novikov.ComplexProjectiveIntegralChern
public import Novikov.CupNaturality
public import Novikov.HirzebruchClass
public import Novikov.SingularHomotopy
public import NovikovDefinitions.SmoothHirzebruchClass
public import Mathlib.AlgebraicTopology.SingularHomology.HomologyZero

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex AlgebraicTopology
open scoped Simplicial Manifold ContDiff

namespace Novikov

abbrev pointSpace : TopCat.{0} := TopCat.of PUnit.{1}

def pointSimplex : (TopCat.toSSet.obj pointSpace) _⦋0⦌ :=
  (pointSpace.toSSetObjEquiv (.op ⦋0⦌)).symm (ContinuousMap.const _ PUnit.unit)

def pointIntegralCycle : integralCoefficient.{0} ⟶ integralHomology pointSpace 0 :=
  (integralSingularChainFunctor.obj pointSpace).liftCycles
      ((TopCat.toSSet.obj pointSpace).ιChainComplex pointSimplex (R := integralCoefficient.{0})) 0 (by simp) (by simp) ≫
    (integralSingularChainFunctor.obj pointSpace).homologyπ 0

def pointAugmentation : integralHomology pointSpace 0 ⟶ integralCoefficient.{0} :=
  (TopCat.toSSet.obj pointSpace).homology₀ε integralCoefficient.{0}

theorem pointAugmentation_cycle : pointIntegralCycle ≫ pointAugmentation=𝟙 _ :=
  (Category.assoc _ _ _).trans
    ((TopCat.toSSet.obj pointSpace).liftCycles_ιChainComplex_homologyπ_homology₀ε integralCoefficient.{0} pointSimplex)

instance pointAugmentation_isIso : IsIso pointAugmentation :=
  inferInstanceAs (IsIso (pointSpace.singularHomology₀ε integralCoefficient.{0}))

theorem pointPuncturedChain_isZero (x : pointSpace) :
    IsZero (integralSingularChainFunctor.obj (TopCat.of ({x}ᶜ : Set pointSpace))) := by
  have : IsEmpty (TopCat.of ({x}ᶜ : Set pointSpace)) :=
    ⟨fun y => y.property (Subsingleton.elim (α := PUnit.{1}) _ _)⟩
  have := empty_singularSimplex (TopCat.of ({x}ᶜ : Set pointSpace))
  rw [IsZero.iff_id_eq_zero]
  refine HomologicalComplex.hom_ext _ _ fun n => ?_
  apply SSet.chainComplex_hom_ext
  intro s
  exact isEmptyElim s

instance pointLocalProjection_isIso (x : pointSpace) :
    IsIso (cokernel.π (integralSingularChainFunctor.map (puncturedSpaceInclusion pointSpace x))) := by
  rw [(pointPuncturedChain_isZero x).eq_of_src (integralSingularChainFunctor.map (puncturedSpaceInclusion pointSpace x)) 0]
  infer_instance

def pointClosedOrientedManifold : ClosedOrientedManifold.{0} 0 where
  space := pointSpace
  hausdorff := inferInstanceAs (T2Space PUnit.{1})
  compact := inferInstanceAs (CompactSpace PUnit.{1})
  secondCountable := inferInstanceAs (SecondCountableTopology PUnit.{1})
  charts := (Homeomorph.homeomorphOfUnique (Fin 0 → ℝ) PUnit.{1}).chartedSpace
  fundamentalClass := pointIntegralCycle (ULift.up 1)
  localOrientation x := by
    let p := homologyMap (cokernel.π (integralSingularChainFunctor.map (puncturedSpaceInclusion pointSpace x))) 0
    refine ⟨(asIso p).toLinearEquiv.symm.trans ((asIso pointAugmentation).toLinearEquiv.trans ULift.moduleEquiv),?_⟩
    have h₁ : (asIso p).toLinearEquiv.symm
        (localIntegralHomologyMap pointSpace x 0 (pointIntegralCycle (ULift.up 1)))=pointIntegralCycle (ULift.up 1) :=
      (asIso p).toLinearEquiv.symm_apply_apply _
    have h₂ : pointAugmentation (pointIntegralCycle (ULift.up 1))=ULift.up 1 :=
      ConcreteCategory.congr_hom pointAugmentation_cycle (ULift.up 1)
    exact (congrArg (fun y => ULift.down (pointAugmentation y)) h₁).trans (congrArg ULift.down h₂)

theorem pointClosedOrientedManifold_smooth : PontryaginDef.IsSmoothAtlas pointClosedOrientedManifold := by
  let := pointClosedOrientedManifold.charts
  refine isManifold_of_contDiffOn _ _ _ fun e e' _ _ => ?_
  exact (contDiffOn_const (c := (0 : Fin 0 → ℝ))).congr fun _ _ => Subsingleton.elim _ _

def pointFreeCycle : LinearMap.ker (chainDegreeShortComplex
    (freeSimplicialComplex (TopCat.toSSet.obj pointSpace)) 0).g.hom :=
  ⟨Finsupp.single pointSimplex 1,by
    change (freeSimplicialComplex (TopCat.toSSet.obj pointSpace)).d 0 0 (Finsupp.single pointSimplex 1)=0
    rw [(freeSimplicialComplex (TopCat.toSSet.obj pointSpace)).shape 0 0 (by simp)]
    rfl⟩

def pointRationalClass : rationalHomology pointSpace 0 :=
  (freeSingularHomologyIso pointSpace 0).hom (chainClass _ 0 pointFreeCycle)

theorem pointClosedOrientedManifold_rationalFundamentalClass :
    pointClosedOrientedManifold.rationalFundamentalClass=pointRationalClass := by
  let K := integralSingularChainFunctor.obj pointSpace
  let L := rationalSingularChainFunctor.obj pointSpace
  let k := (TopCat.toSSet.obj pointSpace).ιChainComplex pointSimplex (R := integralCoefficient.{0})
  let x : K.X 0 := k (ULift.up 1)
  have hx : (K.sc 0).g x=0 := by
    change K.d 0 ((ComplexShape.down ℕ).next 0) x=0
    rw [K.shape 0 _ (by simp)]
    rfl
  let e := simpChainFreeComplexIso (TopCat.toSSet.obj pointSpace)
  let z := shortComplexCycleMap ((shortComplexFunctor' _ _ (0+1) 0 (0-1)).map e.inv) pointFreeCycle
  let w : L.X 0 := freeToSimpChain (TopCat.toSSet.obj pointSpace) 0 (Finsupp.single pointSimplex 1)
  have hw : (L.sc 0).g w=0 := by
    change L.d 0 ((ComplexShape.down ℕ).next 0) w=0
    rw [L.shape 0 _ (by simp)]
    rfl
  have hfund : pointIntegralCycle (ULift.up 1)=K.homologyπ 0 (shortComplexCycleElement (K.sc 0) x hx) := by
    have h : K.liftCycles k 0 (by simp) (by simp) (ULift.up 1)=shortComplexCycleElement (K.sc 0) x hx :=
      (ModuleCat.mono_iff_injective (K.iCycles 0)).mp inferInstance (by
        rw [← ConcreteCategory.comp_apply,K.liftCycles_i]
        exact (shortComplexCycleElement_i (K.sc 0) x hx).symm)
    exact congrArg (K.homologyπ 0) h
  have hrat : integralToRationalChainDegree pointSpace 0 x=w := by
    have h := ConcreteCategory.congr_hom (show k ≫ integralToRationalChainDegree pointSpace 0 =
        integralToRationalCoefficient ≫ rationalScalarRestriction.map
          ((TopCat.toSSet.obj pointSpace).ιChainComplex pointSimplex (R := rationalCoefficient.{0})) from
      Sigma.ι_comp_desc _ _) (ULift.up 1)
    change integralToRationalChainDegree pointSpace 0 x =
      (TopCat.toSSet.obj pointSpace).ιChainComplex pointSimplex (R := rationalCoefficient.{0})
        (ULift.up ((1:ℤ) • (1:ℚ))) at h
    rw [one_smul] at h
    exact h.trans (by
      change _=freeToSimpChain (TopCat.toSSet.obj pointSpace) 0 (Finsupp.single pointSimplex 1)
      rw [freeToSimpChain_single])
  have h₁ := integralToRationalHomology_cycle pointSpace 0 x hx w hw hrat
  have h₂ : pointRationalClass=L.homologyπ 0 (shortComplexCycleElement (L.sc 0) w hw) := by
    refine (chainClass_natural e.inv 0 pointFreeCycle).trans ?_
    exact rationalChainClass_eq_homologyπ L 0 _
  exact (congrArg (integralToRationalHomology pointSpace 0) hfund).trans (h₁.trans h₂.symm)

theorem rationalCohomologyUnit_pointRationalClass :
    rationalCohomologyUnit pointSpace pointRationalClass=1 := by
  let e := simpChainFreeComplexIso (TopCat.toSSet.obj pointSpace)
  let z := shortComplexCycleMap ((shortComplexFunctor' _ _ (0+1) 0 (0-1)).map e.inv) pointFreeCycle
  have h : pointRationalClass=rationalHomologyClass pointSpace 0 z := chainClass_natural e.inv 0 pointFreeCycle
  rw [h,rationalCohomologyUnit,rationalCohomologyClass_eval_homologyClass]
  have hz : z.1=(TopCat.toSSet.obj pointSpace).ιChainComplex pointSimplex (R := rationalCoefficient.{0})
      (ULift.up 1) := by
    change freeToSimpChain (TopCat.toSSet.obj pointSpace) 0 (Finsupp.single pointSimplex 1)=_
    rw [freeToSimpChain_single]
  rw [hz]
  change simplicialCochainValues _ 0 (simplicialCochainOfValues (TopCat.toSSet.obj pointSpace) 0 (fun _ => 1))
    pointSimplex=1
  rw [simplicialCochainValues_ofValues]

theorem pointCrossProduct_snd (Y : TopCat.{0}) (n : ℕ) (b : rationalHomology Y n) :
    rationalHomologyMap (topologicalProductSnd pointSpace Y) n
      (rationalHomologyCrossProductAt pointSpace Y 0 n n (Nat.zero_add n) pointRationalClass b)=b := by
  refine rationalHomology_eq_of_pairings_eq _ _ fun β => ?_
  change rationalCohomologyMap (topologicalProductSnd pointSpace Y) n β
    (rationalHomologyCrossProductAt pointSpace Y 0 n n (Nat.zero_add n) pointRationalClass b)=β b
  have h : rationalCohomologyMap (topologicalProductSnd pointSpace Y) n β =
      rationalCrossProductAt pointSpace Y 0 n n (Nat.zero_add n) (rationalCohomologyUnit pointSpace) β := by
    unfold rationalCrossProductAt
    rw [rationalCohomologyUnit_pullback,rationalCupProduct_unit_left]
  rw [h,rationalCrossProduct_pairingAt,rationalCohomologyUnit_pointRationalClass,one_mul]

theorem complexSymmetricSignature_eq_ordinarySignature_smul_point {G : Type} [Group G] {l : ℕ}
    (N : ClosedOrientedManifold.{0} (4*l)) (x : classifyingSpace G) :
    complexSymmetricSignature N (TopCat.ofHom (ContinuousMap.const N.space x)) =
      ordinarySignature N • linearPeriodicityTransport (RingProjectiveL (MonoidAlgebra ℂ G))
        (show ((0:ℕ):ℤ)+2*(2*(l:ℤ))=((4*l : ℕ):ℤ) by push_cast; ring)
        (linearPeriodicityIterate (RingProjectiveL (MonoidAlgebra ℂ G))
          (fun n => (complexRingLPeriodicity (MonoidAlgebra ℂ G) n).toIntLinearEquiv) ((0:ℕ):ℤ) (2*(l:ℤ))
          (complexSymmetricSignature pointClosedOrientedManifold
            (TopCat.ofHom (ContinuousMap.const pointClosedOrientedManifold.space x)))) := by
  have key : ∀ m : ℕ, m=4*l → ∃ (P : ClosedOrientedManifold.{0} m)
      (e : P.space ≃ₜ topologicalProduct pointSpace N.space),
      (∀ h : 0+4*l=m, rationalHomologyMap (TopCat.ofHom (e : C(P.space,topologicalProduct pointSpace N.space))) m
          P.rationalFundamentalClass =
        rationalHomologyCrossProductAt pointSpace N.space 0 (4*l) m h pointRationalClass
          N.rationalFundamentalClass) ∧
      ∀ h : (m:ℤ)=((4*l : ℕ):ℤ), linearPeriodicityTransport (RingProjectiveL (MonoidAlgebra ℂ G)) h
          (complexSymmetricSignature P (TopCat.ofHom (ContinuousMap.const P.space x))) =
        complexSymmetricSignature N (TopCat.ofHom (ContinuousMap.const N.space x)) := by
    intro m hm
    subst hm
    let e : N.space ≃ₜ topologicalProduct pointSpace N.space := (Homeomorph.punitProd N.space).symm
    refine ⟨N,e,fun h => ?_,fun _ => rfl⟩
    have hb := pointCrossProduct_snd N.space (4*l) N.rationalFundamentalClass
    have hid : topologicalProductSnd pointSpace N.space ≫
        TopCat.ofHom (e : C(N.space,topologicalProduct pointSpace N.space))=𝟙 _ := by
      apply TopCat.ext
      intro y
      rfl
    have hc := congrArg (fun φ => φ (rationalHomologyCrossProductAt pointSpace N.space 0 (4*l) (4*l) h
      pointRationalClass N.rationalFundamentalClass))
      (rationalHomologyMap_comp (topologicalProductSnd pointSpace N.space)
        (TopCat.ofHom (e : C(N.space,topologicalProduct pointSpace N.space))) (4*l))
    rw [hid,rationalHomologyMap_id] at hc
    exact (congrArg (rationalHomologyMap (TopCat.ofHom (e : C(N.space,topologicalProduct pointSpace N.space)))
      (4*l)) hb.symm).trans hc.symm
  obtain ⟨P,e,h₁,h₂⟩ := key (0+4*l) (Nat.zero_add _)
  have hf : rationalHomologyMap (TopCat.ofHom (e : C(P.space,topologicalProduct pointSpace N.space))) (0+4*l)
      P.rationalFundamentalClass=productRationalFundamentalClass pointClosedOrientedManifold N := by
    refine (h₁ rfl).trans ?_
    unfold productRationalFundamentalClass
    rw [pointClosedOrientedManifold_rationalFundamentalClass]
    rfl
  have h := complexSymmetricSignature_product (G := G) N pointClosedOrientedManifold P e hf
    (TopCat.ofHom (ContinuousMap.const pointClosedOrientedManifold.space x))
  have hn : (((0+4*l : ℕ)):ℤ)=((4*l : ℕ):ℤ) := by rw [Nat.zero_add]
  refine (h₂ hn).symm.trans ((congrArg (linearPeriodicityTransport (RingProjectiveL (MonoidAlgebra ℂ G)) hn) h).trans ?_)
  rw [map_zsmul]
  congr 1
  generalize linearPeriodicityIterate (RingProjectiveL (MonoidAlgebra ℂ G))
    (fun n => (complexRingLPeriodicity (MonoidAlgebra ℂ G) n).toIntLinearEquiv) ((0:ℕ):ℤ) (2*(l:ℤ))
    (complexSymmetricSignature pointClosedOrientedManifold
      (TopCat.ofHom (ContinuousMap.const pointClosedOrientedManifold.space x))) = y
  have htrans : ∀ {i j k : ℤ} (a : i=j) (b : j=k) (z : RingProjectiveL (MonoidAlgebra ℂ G) i),
      linearPeriodicityTransport (RingProjectiveL (MonoidAlgebra ℂ G)) b
        (linearPeriodicityTransport (RingProjectiveL (MonoidAlgebra ℂ G)) a z) =
      linearPeriodicityTransport (RingProjectiveL (MonoidAlgebra ℂ G)) (a.trans b) z := by
    intro i j k a b z
    subst a b
    rfl
  exact htrans _ hn y

end Novikov
