module

public import Novikov.RelativeHomologySequence
public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.MapHomologicalComplex
public import Mathlib.Algebra.Category.ModuleCat.Descent
public import Mathlib.RingTheory.Flat.Localization
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.CategoryTheory.Preadditive.LeftExact

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex MonoidalCategory TensorProduct
open scoped Classical Simplicial BigOperators TensorProduct ChangeOfRings

namespace Novikov

universe u

abbrev rationalizationFunctor : ModuleCat.{u} ℤ ⥤ ModuleCat.{u} ℚ := ModuleCat.extendScalars (Int.castRingHom ℚ)

instance rationalizationAdditive : rationalizationFunctor.{u}.Additive where
  map_add {_ _ f g} := by
    apply ModuleCat.ExtendScalars.hom_ext
    intro x
    change (1 : ℚ) ⊗ₜ[ℤ] (f x + g x) = (1 : ℚ) ⊗ₜ[ℤ] f x + (1 : ℚ) ⊗ₜ[ℤ] g x
    exact TensorProduct.tmul_add _ _ _

set_option backward.isDefEq.respectTransparency false in
instance rationalizationPreservesKernels {M N : ModuleCat.{u} ℤ} (f : M ⟶ N) :
    PreservesLimit (parallelPair f 0) rationalizationFunctor.{u} := by
  have : Module.Flat ℤ ℚ := IsLocalization.flat ℚ (nonZeroDivisors ℤ)
  have hi : Function.Injective (kernel.ι f) := (ModuleCat.mono_iff_injective _).mp inferInstance
  have hi' : Function.Injective (rationalizationFunctor.{u}.map (kernel.ι f)) := by
    change Function.Injective ((kernel.ι f).hom.lTensor ℚ)
    exact Module.Flat.lTensor_preserves_injective_linearMap _ hi
  have he : Function.Exact (kernel.ι f) f := by
    have hs := ShortComplex.exact_of_f_is_kernel (ShortComplex.mk (kernel.ι f) f (kernel.condition f)) (kernelIsKernel f)
    exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp hs
  have he' : Function.Exact (rationalizationFunctor.{u}.map (kernel.ι f)) (rationalizationFunctor.{u}.map f) := by
    change Function.Exact ((kernel.ι f).hom.lTensor ℚ) (f.hom.lTensor ℚ)
    exact Module.Flat.lTensor_exact ℚ he
  apply preservesLimit_of_preserves_limit_cone (kernelIsKernel f)
  exact (isLimitMapConeForkEquiv' rationalizationFunctor.{u} (kernel.condition f)).symm (ModuleCat.isLimitKernelFork _ _ he' hi')

instance rationalizationPreservesFiniteLimits : PreservesFiniteLimits rationalizationFunctor.{u} :=
  Functor.preservesFiniteLimits_of_preservesKernels _

def rationalizedIntegralCoefficientIso : rationalizationFunctor.{u}.obj integralCoefficient.{u} ≅ rationalCoefficient.{u} :=
  (show ℚ ⊗[ℤ] ULift.{u} ℤ ≃ₗ[ℚ] ULift.{u} ℚ from
    ((AlgebraTensorModule.congr (LinearEquiv.refl ℚ ℚ) ULift.moduleEquiv).trans
      ((AlgebraTensorModule.rid ℤ ℚ ℚ).trans ULift.moduleEquiv.symm))).toModuleIso

def rationalizedIntegralSingularChainIso : integralSingularChainFunctor.{u} ⋙ rationalizationFunctor.{u}.mapHomologicalComplex (ComplexShape.down ℕ) ≅
    rationalSingularChainFunctor.{u} :=
  (Functor.associator _ _ _) ≪≫ Functor.isoWhiskerLeft _ (SSet.chainComplexFunctorObjCompMapIso rationalizationFunctor.{u} integralCoefficient.{u}) ≪≫
    Functor.isoWhiskerLeft _ ((SSet.chainComplexFunctor (ModuleCat.{u} ℚ)).mapIso rationalizedIntegralCoefficientIso.{u})

def rationalizedComplexHomologyIso (C : ChainComplex (ModuleCat.{u} ℤ) ℕ) (n : ℕ) :
    rationalizationFunctor.{u}.obj (C.homology n) ≅ ((rationalizationFunctor.{u}.mapHomologicalComplex (ComplexShape.down ℕ)).obj C).homology n :=
  ((C.sc n).mapHomologyIso rationalizationFunctor.{u}).symm

def integralRationalHomologyIso (X : TopCat.{u}) (n : ℕ) :
    rationalizationFunctor.{u}.obj (integralHomology X n) ≅ rationalHomology X n :=
  rationalizedComplexHomologyIso (integralSingularChainFunctor.obj X) n ≪≫
    (homologyFunctor (ModuleCat.{u} ℚ) (ComplexShape.down ℕ) n).mapIso (rationalizedIntegralSingularChainIso.app X)

abbrev rationalizationComplexFunctor := rationalizationFunctor.{u}.mapHomologicalComplex (ComplexShape.down ℕ)

instance rationalizationComplexPreservesParallelPair :
    PreservesColimitsOfShape WalkingParallelPair rationalizationComplexFunctor.{u} := by
  apply HomologicalComplex.preservesColimitsOfShape_of_eval
  intro n
  change PreservesColimitsOfShape WalkingParallelPair (HomologicalComplex.eval (ModuleCat.{u} ℤ) (ComplexShape.down ℕ) n ⋙ rationalizationFunctor.{u})
  infer_instance

def relativeSingularCokernelIso (X : TopCat.{u}) (A : Set X) :
    cokernel (singularSubspaceChainMap A) ≅ relativeSingularComplex A :=
  IsColimit.coconePointUniqueUpToIso (cokernelIsCokernel _) (relativeSingularShortExact A).gIsCokernel

def rationalizedLocalIntegralChainIso (X : TopCat.{u}) (x : X) :
    rationalizationComplexFunctor.{u}.obj (localIntegralChainComplex X x) ≅ relativeSingularComplex ({x}ᶜ : Set X) :=
  PreservesCokernel.iso rationalizationComplexFunctor.{u} (integralSingularChainFunctor.map (puncturedSpaceInclusion X x)) ≪≫
    cokernel.mapIso _ _ (rationalizedIntegralSingularChainIso.app (TopCat.of ({x}ᶜ : Set X))) (rationalizedIntegralSingularChainIso.app X)
      (rationalizedIntegralSingularChainIso.hom.naturality (puncturedSpaceInclusion X x)) ≪≫
    cokernel.mapIso _ _ (simpChainFreeComplexIso (TopCat.toSSet.obj (TopCat.of ({x}ᶜ : Set X)))) (simpChainFreeComplexIso (TopCat.toSSet.obj X))
      (simpChainFreeComplexIso_natural (TopCat.toSSet.map (puncturedSpaceInclusion X x))) ≪≫ relativeSingularCokernelIso X ({x}ᶜ : Set X)

def integralRationalLocalHomologyIso (X : TopCat.{u}) (x : X) (n : ℕ) :
    rationalizationFunctor.{u}.obj (localIntegralHomology X x n) ≅ (relativeSingularComplex ({x}ᶜ : Set X)).homology n :=
  rationalizedComplexHomologyIso (localIntegralChainComplex X x) n ≪≫
    (homologyFunctor (ModuleCat.{u} ℚ) (ComplexShape.down ℕ) n).mapIso (rationalizedLocalIntegralChainIso X x)

lemma relativeSingularCokernelIso_projection (X : TopCat.{u}) (A : Set X) :
    cokernel.π (singularSubspaceChainMap A) ≫ (relativeSingularCokernelIso X A).hom = relativeSingularComplexProjection A :=
  IsColimit.comp_coconePointUniqueUpToIso_hom (cokernelIsCokernel _) (relativeSingularShortExact A).gIsCokernel WalkingParallelPair.one

set_option backward.isDefEq.respectTransparency false in
lemma rationalizedLocalIntegralChainIso_projection (X : TopCat.{u}) (x : X) :
    rationalizationComplexFunctor.{u}.map (cokernel.π (integralSingularChainFunctor.map (puncturedSpaceInclusion X x))) ≫
      (rationalizedLocalIntegralChainIso X x).hom = (rationalizedIntegralSingularChainIso.app X).hom ≫
        (simpChainFreeComplexIso (TopCat.toSSet.obj X)).hom ≫ relativeSingularComplexProjection ({x}ᶜ : Set X) := by
  let f := integralSingularChainFunctor.map (puncturedSpaceInclusion X x)
  let g := rationalSingularChainFunctor.map (puncturedSpaceInclusion X x)
  let h := freeSimplicialComplexMap (TopCat.toSSet.map (puncturedSpaceInclusion X x))
  let α := PreservesCokernel.iso rationalizationComplexFunctor.{u} f
  let β := cokernel.mapIso (rationalizationComplexFunctor.{u}.map f) g
    (rationalizedIntegralSingularChainIso.app (TopCat.of ({x}ᶜ : Set X))) (rationalizedIntegralSingularChainIso.app X)
    (rationalizedIntegralSingularChainIso.hom.naturality (puncturedSpaceInclusion X x))
  let γ := cokernel.mapIso g h (simpChainFreeComplexIso (TopCat.toSSet.obj (TopCat.of ({x}ᶜ : Set X))))
    (simpChainFreeComplexIso (TopCat.toSSet.obj X)) (simpChainFreeComplexIso_natural (TopCat.toSSet.map (puncturedSpaceInclusion X x)))
  change rationalizationComplexFunctor.{u}.map (cokernel.π f) ≫ (α.hom ≫ β.hom ≫ γ.hom ≫ (relativeSingularCokernelIso X ({x}ᶜ : Set X)).hom) = _
  rw [←Category.assoc,PreservesCokernel.π_iso_hom]
  simp [β,γ,cokernel.map]
  exact relativeSingularCokernelIso_projection X ({x}ᶜ : Set X)

@[reassoc] lemma rationalizedComplexHomologyIso_natural {C D : ChainComplex (ModuleCat.{u} ℤ) ℕ} (f : C ⟶ D) (n : ℕ) :
    rationalizationFunctor.{u}.map (homologyMap f n) ≫ (rationalizedComplexHomologyIso D n).hom =
      (rationalizedComplexHomologyIso C n).hom ≫ homologyMap (rationalizationComplexFunctor.{u}.map f) n :=
  ShortComplex.mapHomologyIso_inv_naturality ((shortComplexFunctor _ _ n).map f) rationalizationFunctor.{u}

def rationalizedIntegralLocalClass (X : TopCat.{u}) (x : X) (n : ℕ) (c : integralHomology X n) :
    (relativeSingularComplex ({x}ᶜ : Set X)).homology n :=
  (integralRationalLocalHomologyIso X x n).hom ((1:ℚ) ⊗ₜ[ℤ,Int.castRingHom ℚ] (localIntegralHomologyMap X x n c))

set_option backward.isDefEq.respectTransparency false in
lemma rationalizedIntegralLocalClass_projection (X : TopCat.{u}) (x : X) (n : ℕ) (c : integralHomology X n) :
    rationalizedIntegralLocalClass X x n c =
      homologyMap (relativeSingularComplexProjection ({x}ᶜ : Set X)) n
        ((homologyMap (simpChainFreeComplexIso (TopCat.toSSet.obj X)).hom n)
          ((integralRationalHomologyIso X n).hom ((1:ℚ) ⊗ₜ[ℤ,Int.castRingHom ℚ] c))) := by
  have h : rationalizationFunctor.{u}.map (homologyMap (cokernel.π (integralSingularChainFunctor.map (puncturedSpaceInclusion X x))) n) ≫
      (integralRationalLocalHomologyIso X x n).hom = (integralRationalHomologyIso X n).hom ≫
        homologyMap (simpChainFreeComplexIso (TopCat.toSSet.obj X)).hom n ≫ homologyMap (relativeSingularComplexProjection ({x}ᶜ : Set X)) n := by
    change rationalizationFunctor.{u}.map (homologyMap (cokernel.π (integralSingularChainFunctor.map (puncturedSpaceInclusion X x))) n) ≫
      ((rationalizedComplexHomologyIso (localIntegralChainComplex X x) n).hom ≫ homologyMap (rationalizedLocalIntegralChainIso X x).hom n) =
      ((rationalizedComplexHomologyIso (integralSingularChainFunctor.obj X) n).hom ≫ homologyMap (rationalizedIntegralSingularChainIso.app X).hom n) ≫
      homologyMap (simpChainFreeComplexIso (TopCat.toSSet.obj X)).hom n ≫ homologyMap (relativeSingularComplexProjection ({x}ᶜ : Set X)) n
    let p : integralSingularChainFunctor.obj X ⟶ localIntegralChainComplex X x := cokernel.π (integralSingularChainFunctor.map (puncturedSpaceInclusion X x))
    change rationalizationFunctor.{u}.map (homologyMap p n) ≫ (rationalizedComplexHomologyIso (localIntegralChainComplex X x) n).hom ≫ _ = _
    rw [rationalizedComplexHomologyIso_natural_assoc p n,Category.assoc]
    change _ ≫ homologyMap (rationalizationComplexFunctor.{u}.map (cokernel.π (integralSingularChainFunctor.map (puncturedSpaceInclusion X x)))) n ≫
      homologyMap (rationalizedLocalIntegralChainIso X x).hom n = _
    rw [←homologyMap_comp, rationalizedLocalIntegralChainIso_projection,homologyMap_comp,homologyMap_comp]
  exact ConcreteCategory.congr_hom h ((1:ℚ) ⊗ₜ[ℤ,Int.castRingHom ℚ] c)

def integralLocalOrientationLift {d : ℕ} (M : ClosedOrientedManifold.{u} d) (x : M.space) :
    localIntegralHomology M.space x d ≅ integralCoefficient.{u} :=
  ((Classical.choose (M.localOrientation x)).trans (ULift.moduleEquiv : ULift.{u} ℤ ≃ₗ[ℤ] ℤ).symm).toModuleIso

def rationalizedFundamentalLocalEquiv {d : ℕ} (M : ClosedOrientedManifold.{u} d) (x : M.space) :
    (relativeSingularComplex ({x}ᶜ : Set M.space)).homology d ≃ₗ[ℚ] ℚ :=
  (integralRationalLocalHomologyIso M.space x d).symm.toLinearEquiv.trans
    ((rationalizationFunctor.{u}.mapIso (integralLocalOrientationLift M x)).toLinearEquiv.trans
      (rationalizedIntegralCoefficientIso.{u}.toLinearEquiv.trans ULift.moduleEquiv))

set_option backward.isDefEq.respectTransparency false in
lemma rationalizedIntegralCoefficientIso_tmul (a : ℚ) (b : ℤ) :
    rationalizedIntegralCoefficientIso.{u}.hom (a ⊗ₜ[ℤ,Int.castRingHom ℚ] ULift.up b) = ULift.up (b • a) := by
  change (ULift.moduleEquiv.symm : ℚ ≃ₗ[ℚ] ULift.{u} ℚ)
    ((AlgebraTensorModule.rid ℤ ℚ ℚ) (AlgebraTensorModule.congr (LinearEquiv.refl ℚ ℚ) (ULift.moduleEquiv : ULift.{u} ℤ ≃ₗ[ℤ] ℤ) (a ⊗ₜ[ℤ] ULift.up b))) = _
  rw [AlgebraTensorModule.congr_tmul,AlgebraTensorModule.rid_tmul]
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem rationalizedFundamentalLocalEquiv_one {d : ℕ} (M : ClosedOrientedManifold.{u} d) (x : M.space) :
    rationalizedFundamentalLocalEquiv M x (rationalizedIntegralLocalClass M.space x d M.fundamentalClass) = 1 := by
  unfold rationalizedFundamentalLocalEquiv rationalizedIntegralLocalClass
  rw [LinearEquiv.trans_apply,LinearEquiv.trans_apply,LinearEquiv.trans_apply]
  change ULift.moduleEquiv (rationalizedIntegralCoefficientIso.{u}.hom ((rationalizationFunctor.{u}.map (integralLocalOrientationLift M x).hom)
    ((integralRationalLocalHomologyIso M.space x d).toLinearEquiv.symm ((integralRationalLocalHomologyIso M.space x d).toLinearEquiv
      ((1:ℚ) ⊗ₜ[ℤ,Int.castRingHom ℚ] (localIntegralHomologyMap M.space x d M.fundamentalClass)))))) = 1
  rw [LinearEquiv.symm_apply_apply,ModuleCat.ExtendScalars.map_tmul]
  change ULift.moduleEquiv (rationalizedIntegralCoefficientIso.{u}.hom ((1:ℚ) ⊗ₜ[ℤ,Int.castRingHom ℚ]
    (ULift.up ((Classical.choose (M.localOrientation x)) (localIntegralHomologyMap M.space x d M.fundamentalClass))))) = 1
  rw [Classical.choose_spec (M.localOrientation x),rationalizedIntegralCoefficientIso_tmul,one_smul]
  rfl

abbrev rationalizationUnit : 𝟭 (ModuleCat.{u} ℤ) ⟶ rationalizationFunctor.{u} ⋙ rationalScalarRestriction.{u} :=
  (ModuleCat.extendRestrictScalarsAdj (Int.castRingHom ℚ)).unit

lemma integralRationalCoefficientUnit : integralToRationalCoefficient.{u} =
    rationalizationUnit.{u}.app integralCoefficient.{u} ≫ rationalScalarRestriction.{u}.map rationalizedIntegralCoefficientIso.{u}.hom := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  rcases x with ⟨x⟩
  change ULift.up (x • (1:ℚ)) = (rationalizedIntegralCoefficientIso.{u}.hom) ((1:ℚ) ⊗ₜ[ℤ,Int.castRingHom ℚ] ULift.up x)
  exact (rationalizedIntegralCoefficientIso_tmul 1 x).symm

lemma rationalizedIntegralSingularChainIso_generator (X : TopCat.{u}) (n : ℕ)
    (s : (TopCat.toSSet.obj X) _⦋n⦌) :
    rationalizationFunctor.{u}.map ((TopCat.toSSet.obj X).ιChainComplex s (R := integralCoefficient.{u})) ≫
      ((rationalizedIntegralSingularChainIso.app X).hom).f n = rationalizedIntegralCoefficientIso.{u}.hom ≫
        (TopCat.toSSet.obj X).ιChainComplex s (R := rationalCoefficient.{u}) := by
  change rationalizationFunctor.{u}.map ((TopCat.toSSet.obj X).ιChainComplex s (R := integralCoefficient.{u})) ≫
    (((SSet.chainComplexFunctorObjCompMapIso rationalizationFunctor.{u} integralCoefficient.{u}).hom.app (TopCat.toSSet.obj X)) ≫
      (((SSet.chainComplexFunctor (ModuleCat.{u} ℚ)).map rationalizedIntegralCoefficientIso.{u}.hom).app (TopCat.toSSet.obj X))).f n = _
  rw [HomologicalComplex.comp_f,←Category.assoc,SSet.map_ιChainComplex_chainComplexFunctorObjCompMapIso_hom_app_f]
  simp [SSet.ιChainComplex,SSet.chainComplexFunctor]

set_option backward.isDefEq.respectTransparency false in
lemma integralToRationalChainMap_unit (X : TopCat.{u}) : integralToRationalChainMap X =
    (rationalizationUnit.{u}.mapHomologicalComplex (ComplexShape.down ℕ)).app (integralSingularChainFunctor.obj X) ≫
      (rationalScalarRestriction.{u}.mapHomologicalComplex (ComplexShape.down ℕ)).map (rationalizedIntegralSingularChainIso.app X).hom := by
  ext n : 1
  apply SSet.chainComplex_hom_ext
  intro s
  change (TopCat.toSSet.obj X).ιChainComplex s (R := integralCoefficient.{u}) ≫ integralToRationalChainDegree X n =
    (TopCat.toSSet.obj X).ιChainComplex s (R := integralCoefficient.{u}) ≫
      rationalizationUnit.{u}.app ((integralSingularChainFunctor.obj X).X n) ≫
      rationalScalarRestriction.{u}.map ((rationalizedIntegralSingularChainIso.app X).hom.f n)
  rw [ι_integralToRationalChainDegree,integralRationalCoefficientUnit,Category.assoc,←Functor.map_comp]
  rw [←Category.assoc ((TopCat.toSSet.obj X).ιChainComplex s (R := integralCoefficient.{u}))]
  have hn := rationalizationUnit.{u}.naturality ((TopCat.toSSet.obj X).ιChainComplex s (R := integralCoefficient.{u}))
  change (TopCat.toSSet.obj X).ιChainComplex s (R := integralCoefficient.{u}) ≫ rationalizationUnit.{u}.app ((integralSingularChainFunctor.obj X).X n) =
    rationalizationUnit.{u}.app integralCoefficient.{u} ≫ rationalScalarRestriction.{u}.map (rationalizationFunctor.{u}.map ((TopCat.toSSet.obj X).ιChainComplex s (R := integralCoefficient.{u}))) at hn
  rw [hn,Category.assoc,←Functor.map_comp,rationalizedIntegralSingularChainIso_generator]

set_option backward.isDefEq.respectTransparency false in
lemma rationalizationMapHomologyIso_comp (S : ShortComplex (ModuleCat.{u} ℤ)) :
    (S.mapHomologyIso (rationalizationFunctor.{u} ⋙ rationalScalarRestriction.{u})).hom =
      ((S.map rationalizationFunctor.{u}).mapHomologyIso rationalScalarRestriction.{u}).hom ≫
        rationalScalarRestriction.{u}.map (S.mapHomologyIso rationalizationFunctor.{u}).hom := by
  let hl := S.homologyData.left
  rw [hl.mapHomologyIso_eq (rationalizationFunctor.{u} ⋙ rationalScalarRestriction.{u}),
    (hl.map rationalizationFunctor.{u}).mapHomologyIso_eq rationalScalarRestriction.{u},hl.mapHomologyIso_eq rationalizationFunctor.{u}]
  change ((hl.map (rationalizationFunctor.{u} ⋙ rationalScalarRestriction.{u})).homologyIso.hom ≫
    (rationalizationFunctor.{u} ⋙ rationalScalarRestriction.{u}).map hl.homologyIso.inv) =
      (((hl.map rationalizationFunctor.{u}).map rationalScalarRestriction.{u}).homologyIso.hom ≫
        rationalScalarRestriction.{u}.map (hl.map rationalizationFunctor.{u}).homologyIso.inv) ≫
        rationalScalarRestriction.{u}.map ((hl.map rationalizationFunctor.{u}).homologyIso.hom ≫ rationalizationFunctor.{u}.map hl.homologyIso.inv)
  simp only [Category.assoc,←Functor.map_comp]
  congr 1
  · apply (cancel_epi ((S.map rationalizationFunctor.{u}).map rationalScalarRestriction.{u}).homologyπ).mp
    rw [((hl.map rationalizationFunctor.{u}).map rationalScalarRestriction.{u}).homologyπ_comp_homologyIso_hom]
    change (S.map (rationalizationFunctor.{u} ⋙ rationalScalarRestriction.{u})).homologyπ ≫ (hl.map (rationalizationFunctor.{u} ⋙ rationalScalarRestriction.{u})).homologyIso.hom = _
    rw [(hl.map (rationalizationFunctor.{u} ⋙ rationalScalarRestriction.{u})).homologyπ_comp_homologyIso_hom]
    congr 1
    apply (cancel_mono ((hl.map rationalizationFunctor.{u}).map rationalScalarRestriction.{u}).i).mp
    rw [((hl.map rationalizationFunctor.{u}).map rationalScalarRestriction.{u}).cyclesIso_hom_comp_i]
    exact (hl.map (rationalizationFunctor.{u} ⋙ rationalScalarRestriction.{u})).cyclesIso_hom_comp_i
  · rw [Iso.inv_hom_id_assoc]
    rfl

set_option backward.isDefEq.respectTransparency false in
lemma rationalizationMapHomologyIso_id (S : ShortComplex (ModuleCat.{u} ℤ)) :
    (S.mapHomologyIso (𝟭 (ModuleCat.{u} ℤ))).inv = 𝟙 _ := by
  let hl := S.homologyData.left
  rw [hl.mapHomologyIso_eq (𝟭 (ModuleCat.{u} ℤ))]
  change hl.homologyIso.hom ≫ (hl.map (𝟭 (ModuleCat.{u} ℤ))).homologyIso.inv = 𝟙 _
  have he : (hl.map (𝟭 (ModuleCat.{u} ℤ))).homologyIso.hom = hl.homologyIso.hom := by
    apply (cancel_epi S.homologyπ).mp
    rw [hl.homologyπ_comp_homologyIso_hom]
    change (S.map (𝟭 (ModuleCat.{u} ℤ))).homologyπ ≫ (hl.map (𝟭 (ModuleCat.{u} ℤ))).homologyIso.hom = _
    rw [(hl.map (𝟭 (ModuleCat.{u} ℤ))).homologyπ_comp_homologyIso_hom]
    congr 1
    apply (cancel_mono hl.i).mp
    rw [hl.cyclesIso_hom_comp_i]
    exact (hl.map (𝟭 (ModuleCat.{u} ℤ))).cyclesIso_hom_comp_i
  rw [←he,Iso.hom_inv_id]

set_option backward.isDefEq.respectTransparency false in
lemma rationalizationHomologyUnit (C : ChainComplex (ModuleCat.{u} ℤ) ℕ) (n : ℕ) :
    rationalizationUnit.{u}.app (C.homology n) ≫ rationalScalarRestriction.{u}.map (rationalizedComplexHomologyIso C n).hom =
      homologyMap ((rationalizationUnit.{u}.mapHomologicalComplex (ComplexShape.down ℕ)).app C) n ≫
        ((((rationalizationComplexFunctor.{u}).obj C).sc n).mapHomologyIso rationalScalarRestriction.{u}).hom := by
  have h := NatTrans.app_homology rationalizationUnit.{u} (C.sc n)
  rw [rationalizationMapHomologyIso_id,rationalizationMapHomologyIso_comp,Category.id_comp] at h
  change rationalizationUnit.{u}.app (C.homology n) =
    homologyMap ((rationalizationUnit.{u}.mapHomologicalComplex (ComplexShape.down ℕ)).app C) n ≫
      ((((rationalizationComplexFunctor.{u}).obj C).sc n).mapHomologyIso rationalScalarRestriction.{u}).hom ≫
      rationalScalarRestriction.{u}.map ((C.sc n).mapHomologyIso rationalizationFunctor.{u}).hom at h
  rw [h,Category.assoc,Category.assoc,←Functor.map_comp, show ((C.sc n).mapHomologyIso rationalizationFunctor.{u}).hom ≫ (rationalizedComplexHomologyIso C n).hom = 𝟙 _ from ((C.sc n).mapHomologyIso rationalizationFunctor.{u}).hom_inv_id]
  have hm := CategoryTheory.Functor.map_id rationalScalarRestriction.{u} ((C.sc n).map rationalizationFunctor.{u}).homology
  rw [hm]
  rfl

set_option backward.isDefEq.respectTransparency false in
lemma integralToRationalHomology_unit (X : TopCat.{u}) (n : ℕ) : integralToRationalHomology X n =
    rationalizationUnit.{u}.app (integralHomology X n) ≫ rationalScalarRestriction.{u}.map (integralRationalHomologyIso X n).hom := by
  unfold integralToRationalHomology
  rw [integralToRationalChainMap_unit,homologyMap_comp,Category.assoc]
  have hnat := ShortComplex.mapHomologyIso_hom_naturality ((shortComplexFunctor _ _ n).map (rationalizedIntegralSingularChainIso.app X).hom) rationalScalarRestriction.{u}
  change homologyMap ((rationalScalarRestriction.{u}.mapHomologicalComplex (ComplexShape.down ℕ)).map (rationalizedIntegralSingularChainIso.app X).hom) n ≫
    (((rationalSingularChainFunctor.obj X).sc n).mapHomologyIso rationalScalarRestriction.{u}).hom =
      ((((rationalizationComplexFunctor.{u}).obj (integralSingularChainFunctor.obj X)).sc n).mapHomologyIso rationalScalarRestriction.{u}).hom ≫
        rationalScalarRestriction.{u}.map (homologyMap (rationalizedIntegralSingularChainIso.app X).hom n) at hnat
  rw [hnat,←Category.assoc,←rationalizationHomologyUnit,Category.assoc,←Functor.map_comp]
  rfl

theorem manifoldRationalFundamentalClass_local_orientation {d : ℕ} (M : ClosedOrientedManifold.{u} d) (x : M.space) :
    rationalizedFundamentalLocalEquiv M x (homologyMap (relativeSingularComplexProjection ({x}ᶜ : Set M.space)) d
      (homologyMap (simpChainFreeComplexIso (TopCat.toSSet.obj M.space)).hom d M.rationalFundamentalClass)) = 1 := by
  rw [show M.rationalFundamentalClass = (integralRationalHomologyIso M.space d).hom ((1:ℚ) ⊗ₜ[ℤ,Int.castRingHom ℚ] M.fundamentalClass) by
    change integralToRationalHomology M.space d M.fundamentalClass = _
    rw [integralToRationalHomology_unit]
    rfl]
  rw [←rationalizedIntegralLocalClass_projection]
  exact rationalizedFundamentalLocalEquiv_one M x

end Novikov
