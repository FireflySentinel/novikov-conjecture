module

public import Novikov.IntegralSmallCover
public import Novikov.IntegralSingularComparison
public import Novikov.ProjectiveFirstChernNonzero

@[expose] public section

noncomputable section

open Set CategoryTheory Opposite HomologicalComplex
open scoped Simplicial

namespace Novikov

open OAI.Topology.SingularHomology

def oaiSmallSimplexEquiv {X I : Type} [TopologicalSpace X] (U : I → Set X) (n : ℕ) :
    (smallSingularSubcomplex (TopCat.of X) U : SSet) _⦋n⦌ ≃ oaiCoverSimplices U n := by
  refine (integralSingularSimplexEquiv (TopCat.of X) n).subtypeEquiv ?_
  intro s
  constructor
  · rintro ⟨i,hi⟩
    exact ⟨i,fun x => hi (Set.mem_range_self ((singularFunctionSimplexHomeomorph n).symm x))⟩
  · rintro ⟨i,hi⟩
    refine ⟨i,?_⟩
    rintro x ⟨y,rfl⟩
    have hy := hi (singularFunctionSimplexHomeomorph n y)
    change ((TopCat.of X).toSSetObjEquiv (op ⦋n⦌) s)
      ((singularFunctionSimplexHomeomorph n).symm (singularFunctionSimplexHomeomorph n y)) ∈ U i at hy
    rw [Homeomorph.symm_apply_apply] at hy
    exact hy

def integerCoverChainCoordinates {X I : Type} [TopologicalSpace X] (U : I → Set X) (n : ℕ) :
    (oaiCoverComplex ℤ U).chains n ≃ₗ[ℤ]
      ((smallSingularSubcomplex (TopCat.of X) U : SSet) _⦋n⦌ →₀ ℤ) :=
  (Finsupp.supportedEquivFinsupp (R:=ℤ) (M:=ℤ) (oaiCoverSimplices U n)).trans
    (Finsupp.domLCongr (oaiSmallSimplexEquiv U n).symm)

lemma integerCoverChainCoordinates_symm_single {X I : Type} [TopologicalSpace X]
    (U : I → Set X) (n : ℕ) (s : (smallSingularSubcomplex (TopCat.of X) U : SSet) _⦋n⦌) (a : ℤ) :
    ((integerCoverChainCoordinates U n).symm (Finsupp.single s a)).val =
      Finsupp.single (oaiSmallSimplexEquiv U n s).val a := by
  change ((Finsupp.supportedEquivFinsupp (R:=ℤ) (M:=ℤ) (oaiCoverSimplices U n)).symm
    (Finsupp.domLCongr (R:=ℤ) (M:=ℤ) (oaiSmallSimplexEquiv U n) (Finsupp.single s a))).val = _
  rw [Finsupp.domLCongr_single,Finsupp.supportedEquivFinsupp_symm_single]

def integerFreeChainToRational {S : SSet.{0}} (n : ℕ) :
    (S _⦋n⦌ →₀ ℤ) →ₗ[ℤ] freeSimplicialChain S n :=
  Finsupp.mapRange.linearMap ((Int.castAddHom ℚ).toIntLinearMap)

lemma integerFreeChainToRational_injective {S : SSet.{0}} (n : ℕ) :
    Function.Injective (integerFreeChainToRational (S:=S) n) := by
  intro a b h
  ext i
  exact Int.cast_injective (α:=ℚ) (congrArg (fun z : freeSimplicialChain S n => z i) h)

@[simp] lemma integerFreeChainToRational_single {S : SSet.{0}} (n : ℕ) (s : S _⦋n⦌) (a : ℤ) :
    integerFreeChainToRational n (Finsupp.single s a) = Finsupp.single s (a : ℚ) := by
  exact Finsupp.mapRange_single (hf:=map_zero (Int.castAddHom ℚ).toIntLinearMap)

def integerFreeBoundary (S : SSet.{0}) (n : ℕ) : (S _⦋n+1⦌ →₀ ℤ) →ₗ[ℤ] (S _⦋n⦌ →₀ ℤ) :=
  Finsupp.lsum (R:=ℤ) ℤ (fun s => ∑ j : Fin (n+2), (-1:ℤ)^j.val • Finsupp.lsingle (S.δ j s))

@[simp] lemma integerFreeBoundary_single (S : SSet.{0}) (n : ℕ) (s : S _⦋n+1⦌) (a : ℤ) :
    integerFreeBoundary S n (Finsupp.single s a) = ∑ j : Fin (n+2), (-1:ℤ)^j.val • Finsupp.single (S.δ j s) a := by
  simp [integerFreeBoundary,Finsupp.lsum_single,LinearMap.sum_apply]

lemma integerFreeChainToRational_boundary {S : SSet.{0}} (n : ℕ) (x : S _⦋n+1⦌ →₀ ℤ) :
    integerFreeChainToRational n (integerFreeBoundary S n x) =
      freeSimplicialBoundary S n (integerFreeChainToRational (n+1) x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add,hx,hy]
  | single s a =>
    simp only [integerFreeBoundary_single,integerFreeChainToRational_single,freeSimplicialBoundary_single,
      map_sum,map_smul]
    apply Finset.sum_congr rfl
    intro j _
    rw [← Int.cast_smul_eq_zsmul ℚ,Int.cast_pow,Int.cast_neg,Int.cast_one]

def integerCoverChainToRational {X I : Type} [TopologicalSpace X] (U : I → Set X) (n : ℕ) :
    (oaiCoverComplex ℤ U).chains n →ₗ[ℤ] freeSimplicialChain (smallSingularSubcomplex (TopCat.of X) U) n :=
  (integerFreeChainToRational n).comp (integerCoverChainCoordinates U n).toLinearMap

lemma oaiSmallSimplexEquiv_face {X I : Type} [TopologicalSpace X] (U : I → Set X) (n : ℕ)
    (s : (smallSingularSubcomplex (TopCat.of X) U : SSet) _⦋n+1⦌) (j : Fin (n+2)) :
    (oaiSmallSimplexEquiv U n ((smallSingularSubcomplex (TopCat.of X) U : SSet).δ j s)).val =
      (oaiSmallSimplexEquiv U (n+1) s).val.comp (facet j) :=
  integralSingularSimplexEquiv_face (TopCat.of X) n j s.val

theorem integerCoverChainToRational_boundary {X I : Type} [TopologicalSpace X] (U : I → Set X) (n : ℕ)
    (c : (oaiCoverComplex ℤ U).chains (n+1)) :
    integerCoverChainToRational U n ((oaiCoverComplex ℤ U).complex.d n c) =
      freeSimplicialBoundary (smallSingularSubcomplex (TopCat.of X) U) n (integerCoverChainToRational U (n+1) c) := by
  let S := (smallSingularSubcomplex (TopCat.of X) U : SSet)
  let f := (integerCoverChainToRational U n).comp ((oaiCoverComplex ℤ U).complex.d n)
  let g := ((freeSimplicialBoundary S n).restrictScalars ℤ).comp (integerCoverChainToRational U (n+1))
  change f c = g c
  obtain ⟨x,rfl⟩ := (integerCoverChainCoordinates U (n+1)).symm.surjective c
  let E := (integerCoverChainCoordinates U (n+1)).symm
  induction x using Finsupp.induction_linear with
  | zero => exact (congrArg f E.map_zero).trans (f.map_zero.trans (g.map_zero.symm.trans (congrArg g E.map_zero).symm))
  | add x y hx hy =>
    exact (congrArg f (E.map_add x y)).trans ((f.map_add (E x) (E y)).trans
      ((congrArg₂ (·+·) hx hy).trans ((g.map_add (E x) (E y)).symm.trans (congrArg g (E.map_add x y)).symm)))
  | single s a =>
    let e := integerCoverChainCoordinates U n
    let e' := integerCoverChainCoordinates U (n+1)
    have h : (oaiCoverComplex ℤ U).complex.d n (e'.symm (Finsupp.single s a)) =
        ∑ j : Fin (n+2), (-1:ℤ)^j.val • e.symm (Finsupp.single (S.δ j s) a) := by
      apply Subtype.ext
      change Chains.boundary ℤ n ((e'.symm (Finsupp.single s a)).val) = _
      rw [integerCoverChainCoordinates_symm_single]
      rw [show Finsupp.single (oaiSmallSimplexEquiv U (n+1) s).val a =
        a • Chains.generator (oaiSmallSimplexEquiv U (n+1) s).val by simp [Chains.generator]]
      rw [map_smul,Chains.boundary_generator,Finset.smul_sum]
      simp only [Submodule.coe_sum]
      apply Finset.sum_congr rfl
      intro j _
      change _ = (-1:ℤ)^j.val • ((integerCoverChainCoordinates U n).symm (Finsupp.single (S.δ j s) a)).val
      rw [integerCoverChainCoordinates_symm_single U n (S.δ j s) a,oaiSmallSimplexEquiv_face,smul_comm]
      exact congrArg (fun x : Chains ℤ X n => (-1:ℤ)^j.val • x)
        (Finsupp.smul_single_one ((oaiSmallSimplexEquiv U (n+1) s).val.comp (facet j)) a)
    change integerCoverChainToRational U n ((oaiCoverComplex ℤ U).complex.d n (e'.symm (Finsupp.single s a))) = _
    rw [h]
    change _ = freeSimplicialBoundary S n (integerCoverChainToRational U (n+1) (e'.symm (Finsupp.single s a)))
    dsimp only [e,e']
    simp only [integerCoverChainToRational,LinearMap.comp_apply,LinearEquiv.coe_coe,map_sum,map_smul,
      LinearEquiv.apply_symm_apply,integerFreeChainToRational_single,freeSimplicialBoundary_single]
    apply Finset.sum_congr rfl
    intro j _
    rw [← Int.cast_smul_eq_zsmul ℚ,Int.cast_pow,Int.cast_neg,Int.cast_one]

def projectiveIntegralEquatorSimplex (i : Fin 2) : SingularSimplex (complexProjectiveChartDomain 2 i) 1 :=
  integralSingularSimplexEquiv (TopCat.of (complexProjectiveChartDomain 2 i)) 1
    (projectiveEquatorChartEdge i).val

lemma projectiveIntegralEquatorSimplex_apply (i : Fin 2) (x : Simplex 1) :
    projectiveIntegralEquatorSimplex i x =
      projectiveEquatorChartPath i ((singularFunctionSimplexHomeomorph 1).symm x) := by
  change ((TopCat.of (complexProjectiveChartDomain 2 i)).toSSetObjEquiv (op ⦋1⦌)
    (projectiveEquatorChartEdge i).val) ((singularFunctionSimplexHomeomorph 1).symm x) = _
  rw [show (TopCat.of (complexProjectiveChartDomain 2 i)).toSSetObjEquiv (op ⦋1⦌)
    (projectiveEquatorChartEdge i).val = projectiveEquatorChartPath i from Equiv.apply_symm_apply _ _]

lemma projectiveIntegralEquatorSimplex_small (i : Fin 2) :
    projectiveIntegralEquatorSimplex i ∈ oaiCoverSimplices (projectiveChartSmallCover i) 1 := by
  refine ⟨0,fun x => ?_⟩
  rw [projectiveIntegralEquatorSimplex_apply]
  exact ⟨projectiveEquatorBasePath_mem 0 _,projectiveEquatorBasePath_mem 1 _⟩

lemma projectiveIntegralEquatorSimplex_cycle (i : Fin 2) :
    Chains.boundary ℤ 0 (Chains.generator (projectiveIntegralEquatorSimplex i)) = 0 := by
  let X := TopCat.of (complexProjectiveChartDomain 2 i)
  let t := (projectiveEquatorChartEdge i).val
  have h : (TopCat.toSSet.obj X).δ 0 t = (TopCat.toSSet.obj X).δ 1 t :=
    congrArg Subtype.val (projectiveEquatorChartEdge_faces i)
  have he : (projectiveIntegralEquatorSimplex i).comp (facet 0) =
      (projectiveIntegralEquatorSimplex i).comp (facet 1) := by
    change (integralSingularSimplexEquiv X 1 t).comp (facet 0) =
      (integralSingularSimplexEquiv X 1 t).comp (facet 1)
    rw [← integralSingularSimplexEquiv_face X 0 0 t,
      ← integralSingularSimplexEquiv_face X 0 1 t,h]
  rw [Chains.boundary_generator,Fin.sum_univ_two,he]
  simp

theorem projectiveIntegralChartFill_exists (i : Fin 2) :
    ∃ a : Chains ℤ (complexProjectiveChartDomain 2 i) 2,
      a ∈ (oaiCoverComplex ℤ (projectiveChartSmallCover i)).chains 2 ∧
        Chains.boundary ℤ 1 a = Chains.generator (projectiveIntegralEquatorSimplex i) := by
  let : ContractibleSpace (complexProjectiveChartDomain 2 i) := (complexProjectiveAffineChart i).contractibleSpace
  exact oaiCoverComplex_fills ℤ (projectiveChartSmallCover i) (projectiveChartSmallCover_open i)
    (projectiveChartSmallCover_cover i) 0 _ (Chains.generator_mem_supported (projectiveIntegralEquatorSimplex_small i))
    (projectiveIntegralEquatorSimplex_cycle i)

def projectiveIntegerChartFill (i : Fin 2) : (oaiCoverComplex ℤ (projectiveChartSmallCover i)).chains 2 :=
  ⟨(projectiveIntegralChartFill_exists i).choose,(projectiveIntegralChartFill_exists i).choose_spec.1⟩

lemma projectiveIntegerChartFill_boundary (i : Fin 2) :
    freeSimplicialBoundary (projectiveChartSmall i) 1
      (integerCoverChainToRational (projectiveChartSmallCover i) 2 (projectiveIntegerChartFill i)) =
        Finsupp.single (projectiveEquatorChartEdge i) 1 := by
  rw (transparency:=.default) [← integerCoverChainToRational_boundary (projectiveChartSmallCover i) 1]
  have h : (oaiCoverComplex ℤ (projectiveChartSmallCover i)).complex.d 1 (projectiveIntegerChartFill i) =
      (integerCoverChainCoordinates (projectiveChartSmallCover i) 1).symm
        (Finsupp.single (projectiveEquatorChartEdge i) 1) := by
    apply Subtype.ext
    change Chains.boundary ℤ 1 (projectiveIntegerChartFill i).val = _
    exact (projectiveIntegralChartFill_exists i).choose_spec.2.trans
      (integerCoverChainCoordinates_symm_single (projectiveChartSmallCover i) 1 (projectiveEquatorChartEdge i) 1).symm
  rw [h]
  simp [integerCoverChainToRational]
  exact integerFreeChainToRational_single 1 (projectiveEquatorChartEdge i) 1

def integerFreeChainMap {S T : SSet.{0}} (f : S ⟶ T) (n : ℕ) :
    (S _⦋n⦌ →₀ ℤ) →ₗ[ℤ] (T _⦋n⦌ →₀ ℤ) :=
  Finsupp.lmapDomain _ _ (f.app _)

lemma integerFreeChainToRational_map {S T : SSet.{0}} (f : S ⟶ T) (n : ℕ) (x : S _⦋n⦌ →₀ ℤ) :
    integerFreeChainToRational n (integerFreeChainMap f n x) = freeSimplicialMap f n (integerFreeChainToRational n x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add,hx,hy]
  | single x a => simp [integerFreeChainMap,Finsupp.lmapDomain_apply,Finsupp.mapDomain_single]

lemma integerFreeChainMap_boundary {S T : SSet.{0}} (f : S ⟶ T) (n : ℕ) (x : S _⦋n+1⦌ →₀ ℤ) :
    integerFreeBoundary T n (integerFreeChainMap f (n+1) x) =
      integerFreeChainMap f n (integerFreeBoundary S n x) := by
  apply integerFreeChainToRational_injective n
  rw [integerFreeChainToRational_boundary,integerFreeChainToRational_map,integerFreeChainToRational_map,
    integerFreeChainToRational_boundary,freeSimplicialMap_boundary]

def integerFreeChainToOAI (X : TopCat.{0}) (n : ℕ) :
    ((TopCat.toSSet.obj X) _⦋n⦌ →₀ ℤ) ≃ₗ[ℤ] Chains ℤ X n :=
  Finsupp.domLCongr (integralSingularSimplexEquiv X n)

theorem integerFreeChainToOAI_map {X Y : TopCat.{0}} (a : X ⟶ Y) (n : ℕ)
    (c : (TopCat.toSSet.obj X) _⦋n⦌ →₀ ℤ) :
    integerFreeChainToOAI Y n (integerFreeChainMap (TopCat.toSSet.map a) n c) =
      Chains.push ℤ a.hom n (integerFreeChainToOAI X n c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | single x b =>
    rw [integerFreeChainMap,Finsupp.lmapDomain_apply,Finsupp.mapDomain_single]
    simp only [integerFreeChainToOAI,Finsupp.domLCongr_single,integralSingularSimplexEquiv_natural]
    rw [show Finsupp.single (integralSingularSimplexEquiv X n x) b =
      b • (Chains.generator (integralSingularSimplexEquiv X n x) : Chains ℤ X n) by
      simp [Chains.generator,Finsupp.smul_single],map_smul,Chains.push_generator]
    simp [Chains.generator,Finsupp.smul_single]

lemma integerFreeChainToOAI_small {X I : Type} [TopologicalSpace X] (U : I → Set X) (n : ℕ)
    (z : (oaiCoverComplex ℤ U).chains n) :
    integerFreeChainToOAI (TopCat.of X) n (integerFreeChainMap (smallSingularSubcomplex (TopCat.of X) U).ι n
      (integerCoverChainCoordinates U n z)) = z.val := by
  obtain ⟨x,rfl⟩ := (integerCoverChainCoordinates U n).symm.surjective z
  rw [LinearEquiv.apply_symm_apply]
  induction x using Finsupp.induction_linear with
  | zero => simp; rfl
  | add x y hx hy => simp only [map_add,Submodule.coe_add,hx,hy]; rfl
  | single s a =>
    simp only [integerFreeChainMap,Finsupp.lmapDomain_apply,Finsupp.mapDomain_single,
      integerFreeChainToOAI,Finsupp.domLCongr_single,integerCoverChainCoordinates_symm_single]
    rfl

theorem integerFreeChainToOAI_boundary (X : TopCat.{0}) (n : ℕ) (x : (TopCat.toSSet.obj X) _⦋n+1⦌ →₀ ℤ) :
    integerFreeChainToOAI X n (integerFreeBoundary (TopCat.toSSet.obj X) n x) =
      Chains.boundary ℤ n (integerFreeChainToOAI X (n+1) x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | single s a =>
    rw [integerFreeBoundary_single,map_sum]
    simp only [integerFreeChainToOAI,map_smul,Finsupp.domLCongr_single,integralSingularSimplexEquiv_face]
    rw [show Finsupp.single (integralSingularSimplexEquiv X (n+1) s) a =
      a • Chains.generator (integralSingularSimplexEquiv X (n+1) s) by simp [Chains.generator]]
    rw [map_smul,Chains.boundary_generator,Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [smul_comm]
    simp [Chains.generator]

lemma integralToRationalCoefficient_apply (a : ℤ) :
    integralToRationalCoefficient (ULift.up a) = ULift.up (a : ℚ) := by
  apply ULift.ext
  change (a : ℤ) • (1 : ℚ) = (a : ℚ)
  rw [← Int.cast_smul_eq_zsmul ℚ,smul_eq_mul,mul_one]

lemma integralToRationalChainDegree_ι_apply (X : TopCat.{0}) (n : ℕ) (s : (TopCat.toSSet.obj X) _⦋n⦌) (a : ℤ) :
    integralToRationalChainDegree X n ((TopCat.toSSet.obj X).ιChainComplex s (R:=integralCoefficient) (ULift.up a)) =
      (TopCat.toSSet.obj X).ιChainComplex s (R:=rationalCoefficient) (ULift.up (a:ℚ)) := by
  have h : (TopCat.toSSet.obj X).ιChainComplex s (R:=integralCoefficient) ≫ integralToRationalChainDegree X n =
      integralToRationalCoefficient ≫ rationalScalarRestriction.map ((TopCat.toSSet.obj X).ιChainComplex s (R:=rationalCoefficient)) :=
    Limits.Sigma.ι_comp_desc _ _
  have he := ConcreteCategory.congr_hom h (ULift.up a)
  change _ = (TopCat.toSSet.obj X).ιChainComplex s (R:=rationalCoefficient)
    (integralToRationalCoefficient (ULift.up a)) at he
  rw [integralToRationalCoefficient_apply] at he
  exact he

lemma integerFreeChainToRational_integralToRational (X : TopCat.{0}) (n : ℕ)
    (x : (TopCat.toSSet.obj X) _⦋n⦌ →₀ ℤ) :
    integralToRationalChainDegree X n (oaiToIntegralSingular X n (integerFreeChainToOAI X n x)) =
      freeToSimpChain (TopCat.toSSet.obj X) n (integerFreeChainToRational n x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp; rfl
  | add x y hx hy => simp only [map_add,hx,hy]; rfl
  | single s a =>
    rw [integerFreeChainToOAI,Finsupp.domLCongr_single,oaiToIntegralSingular_single,Equiv.symm_apply_apply,
      integralToRationalChainDegree_ι_apply,integerFreeChainToRational_single,freeToSimpChain_single]

lemma rationalRestriction_homologyπ (S : ShortComplex (ModuleCat ℚ)) :
    (S.map rationalScalarRestriction).homologyπ ≫ (S.mapHomologyIso rationalScalarRestriction).hom =
      (S.mapCyclesIso rationalScalarRestriction).hom ≫ rationalScalarRestriction.map S.homologyπ := by
  rw (transparency:=.default) [S.leftHomologyData.mapHomologyIso_eq rationalScalarRestriction,Iso.trans_hom,← Category.assoc,
    ShortComplex.LeftHomologyData.homologyπ_comp_homologyIso_hom,Category.assoc,
    ShortComplex.LeftHomologyData.homologyIso_leftHomologyData]
  change (S.mapCyclesIso rationalScalarRestriction).hom ≫
    rationalScalarRestriction.map S.leftHomologyπ ≫ rationalScalarRestriction.map S.leftHomologyIso.hom = _
  rw [← Functor.map_comp,ShortComplex.homologyπ]

def shortComplexCycleElement {R : Type} [CommRing R] (S : ShortComplex (ModuleCat R))
    (x : S.X₂) (hx : S.g x = 0) : S.cycles :=
  (S.liftCycles (ModuleCat.ofHom (LinearMap.toSpanSingleton R _ x)) (by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    change S.g (a • x) = 0
    rw [map_smul,hx,smul_zero])) (1:R)

lemma shortComplexCycleElement_i {R : Type} [CommRing R] (S : ShortComplex (ModuleCat R))
    (x : S.X₂) (hx : S.g x = 0) : S.iCycles (shortComplexCycleElement S x hx) = x := by
  have he := ConcreteCategory.congr_hom (S.liftCycles_i (ModuleCat.ofHom (LinearMap.toSpanSingleton R _ x))
    (by apply ModuleCat.hom_ext; apply LinearMap.ext; intro a; change S.g (a • x) = 0; rw [map_smul,hx,smul_zero])) (1:R)
  exact he.trans (one_smul _ _)

lemma integralChainClass_cycle_condition {R : Type} [CommRing R] (C : ChainComplex (ModuleCat R) ℕ)
    (n : ℕ) (z : LinearMap.ker (integralChainDegreeShortComplex C n).g.hom) : (C.sc n).g z.val = 0 := by
  change C.d n ((ComplexShape.down ℕ).next n) z.val = 0
  rw [show (ComplexShape.down ℕ).next n = n-1 by cases n <;> simp]
  exact z.property

lemma integralChainClass_eq_homologyπ {R : Type} [CommRing R] (C : ChainComplex (ModuleCat R) ℕ)
    (n : ℕ) (z : LinearMap.ker (integralChainDegreeShortComplex C n).g.hom) :
    integralChainClass C n z = C.homologyπ n (shortComplexCycleElement (C.sc n) z.val
      (integralChainClass_cycle_condition C n z)) := by
  let S := integralChainDegreeShortComplex C n
  let T := C.sc n
  let f : S ⟶ T := (C.isoSc' (n+1) n (n-1) (by simp) (by cases n <;> simp)).inv
  let v := S.moduleCatCyclesIso.inv z
  have hi : (ShortComplex.cyclesMap f) v = shortComplexCycleElement T z.val (integralChainClass_cycle_condition C n z) := by
    apply (ModuleCat.mono_iff_injective T.iCycles).mp inferInstance
    have h := ConcreteCategory.congr_hom (ShortComplex.cyclesMap_i f) v
    change T.iCycles ((ShortComplex.cyclesMap f) v) = S.iCycles v at h
    have hv : S.iCycles v = z.val := ConcreteCategory.congr_hom S.moduleCatCyclesIso_inv_iCycles z
    have hT : T.iCycles (shortComplexCycleElement T z.val (integralChainClass_cycle_condition C n z)) = z.val :=
      shortComplexCycleElement_i T z.val (integralChainClass_cycle_condition C n z)
    exact h.trans (hv.trans hT.symm)
  have hp : S.homologyπ v = integralShortComplexHomologyClass S z :=
    ConcreteCategory.congr_hom S.moduleCatCyclesIso_inv_π z
  have h := ConcreteCategory.congr_hom (ShortComplex.homologyπ_naturality f) v
  change ShortComplex.homologyMap f (S.homologyπ v) = T.homologyπ ((ShortComplex.cyclesMap f) v) at h
  rw [hp,hi] at h
  exact h

lemma rationalChainClass_eq_homologyπ (C : ChainComplex (ModuleCat ℚ) ℕ)
    (n : ℕ) (z : LinearMap.ker (chainDegreeShortComplex C n).g.hom) :
    chainClass C n z = C.homologyπ n (shortComplexCycleElement (C.sc n) z.val
      (integralChainClass_cycle_condition C n z)) :=
  integralChainClass_eq_homologyπ C n z

lemma integralToRationalHomology_cycle (X : TopCat.{0}) (n : ℕ)
    (x : (integralSingularChainFunctor.obj X).X n) (hx : ((integralSingularChainFunctor.obj X).sc n).g x = 0)
    (w : (rationalSingularChainFunctor.obj X).X n) (hw : ((rationalSingularChainFunctor.obj X).sc n).g w = 0)
    (h : integralToRationalChainDegree X n x = w) :
    integralToRationalHomology X n ((integralSingularChainFunctor.obj X).homologyπ n
      (shortComplexCycleElement ((integralSingularChainFunctor.obj X).sc n) x hx)) =
      (rationalSingularChainFunctor.obj X).homologyπ n
        (shortComplexCycleElement ((rationalSingularChainFunctor.obj X).sc n) w hw) := by
  let S := (integralSingularChainFunctor.obj X).sc n
  let T := (rationalSingularChainFunctor.obj X).sc n
  let F := rationalScalarRestriction
  let τ : S ⟶ T.map F := (shortComplexFunctor (ModuleCat ℤ) (ComplexShape.down ℕ) n).map (integralToRationalChainMap X)
  let z := shortComplexCycleElement S x hx
  let y := shortComplexCycleElement T w hw
  have hmap : S.homologyπ ≫ (ShortComplex.homologyMap τ ≫ (T.mapHomologyIso F).hom) =
      ShortComplex.cyclesMap τ ≫ (T.mapCyclesIso F).hom ≫ F.map T.homologyπ := by
    rw [← Category.assoc,ShortComplex.homologyπ_naturality,Category.assoc,rationalRestriction_homologyπ]
  have hpoint : (T.mapCyclesIso F).hom (ShortComplex.cyclesMap τ z) = y := by
    apply (ModuleCat.mono_iff_injective (F.map T.iCycles)).mp inferInstance
    have he : (ShortComplex.cyclesMap τ) ≫ (T.mapCyclesIso F).hom ≫ F.map T.iCycles = S.iCycles ≫ τ.τ₂ := by
      rw [ShortComplex.mapCyclesIso_hom_iCycles,ShortComplex.cyclesMap_i]
    have hv := ConcreteCategory.congr_hom he z
    change F.map T.iCycles ((T.mapCyclesIso F).hom (ShortComplex.cyclesMap τ z)) =
      integralToRationalChainDegree X n (S.iCycles z) at hv
    change _ = T.iCycles y
    apply hv.trans
    rw [show S.iCycles z = x from shortComplexCycleElement_i S x hx,
      show T.iCycles y = w from shortComplexCycleElement_i T w hw,h]
  have hv := ConcreteCategory.congr_hom hmap z
  change _ = T.homologyπ ((T.mapCyclesIso F).hom (ShortComplex.cyclesMap τ z)) at hv
  rw [hpoint] at hv
  exact hv

lemma integralAbsoluteHomologyEquiv_cycle (X : TopCat.{0}) (n : ℕ) (x : Chains ℤ X (n+1))
    (hx : Chains.boundary ℤ n x = 0) :
    (integralAbsoluteHomologyEquiv X (n+1)).symm
      ((singularComplex ℤ X).cycleClass x ((singularComplex ℤ X).mem_cycles_succ n x |>.mpr hx)) =
    integralChainClass (integralSingularChainFunctor.obj X) (n+1)
      (integralShortComplexCycleMap ((shortComplexFunctor' _ _ (n+2) (n+1) n).map (integralSingularOAI_iso X).inv)
        ⟨x,by change (oaiIntegralChain (singularComplex ℤ X)).d (n+1) n x = 0; rw [oaiIntegralChain_d]; exact hx⟩) := by
  let A := singularComplex ℤ X
  let zi : LinearMap.ker (integralChainDegreeShortComplex (oaiIntegralChain A) (n+1)).g.hom := ⟨x,by
    change (oaiIntegralChain A).d (n+1) n x = 0
    rw [oaiIntegralChain_d]
    exact hx⟩
  have he := oaiIntegralHomologyEquiv_class A (n+1) zi
  change oaiIntegralHomologyEquiv A (n+1) (integralChainClass (oaiIntegralChain A) (n+1) zi) = _ at he
  have hv : (oaiIntegralCyclesEquiv A (n+1) zi).val = x := rfl
  have ht : A.cycleClass (oaiIntegralCyclesEquiv A (n+1) zi).val (oaiIntegralCyclesEquiv A (n+1) zi).property =
      A.cycleClass x ((singularComplex ℤ X).mem_cycles_succ n x |>.mpr hx) := by
    apply congrArg (A.quotientMap (n+1))
    exact Subtype.ext hv
  rw [ht] at he
  change homologyMap (integralSingularOAI_iso X).inv (n+1)
    ((oaiIntegralHomologyEquiv A (n+1)).symm (A.cycleClass x _)) = _
  rw [← he,LinearEquiv.symm_apply_apply]
  exact integralChainClass_natural (integralSingularOAI_iso X).inv (n+1) zi

theorem integerFreeCycle_rationalization {S : SSet.{0}} (X : TopCat.{0})
    (f : S ⟶ TopCat.toSSet.obj X) (n : ℕ) (x : S _⦋n+1⦌ →₀ ℤ) (hx : integerFreeBoundary S n x = 0) :
    let zi := integerFreeChainToOAI X (n+1) (integerFreeChainMap f (n+1) x)
    let hi : zi ∈ (singularComplex ℤ X).cycles (n+1) := (singularComplex ℤ X).mem_cycles_succ n zi |>.mpr (by
      change Chains.boundary ℤ n (integerFreeChainToOAI X (n+1) (integerFreeChainMap f (n+1) x)) = 0
      rw [← integerFreeChainToOAI_boundary,integerFreeChainMap_boundary,hx,map_zero,map_zero])
    let zr : LinearMap.ker (chainDegreeShortComplex (freeSimplicialComplex S) (n+1)).g.hom := ⟨integerFreeChainToRational (n+1) x,by
      change (freeSimplicialComplex S).d (n+1) n (integerFreeChainToRational (n+1) x) = 0
      rw [freeSimplicialComplex_d]
      change freeSimplicialBoundary S n (integerFreeChainToRational (n+1) x) = 0
      rw [← integerFreeChainToRational_boundary,hx,map_zero]⟩
    integralToRationalHomology X (n+1) ((integralAbsoluteHomologyEquiv X (n+1)).symm
      ((singularComplex ℤ X).cycleClass zi hi)) =
        homologyMap (freeSimplicialComplexMap f ≫ (simpChainFreeComplexIso (TopCat.toSSet.obj X)).inv) (n+1)
          (chainClass _ (n+1) zr) := by
  let y := integerFreeChainToOAI X (n+1) (integerFreeChainMap f (n+1) x)
  have hy : Chains.boundary ℤ n y = 0 := by
    dsimp only [y]
    rw [← integerFreeChainToOAI_boundary,integerFreeChainMap_boundary,hx,map_zero,map_zero]
  change integralToRationalHomology X (n+1) ((integralAbsoluteHomologyEquiv X (n+1)).symm
    ((singularComplex ℤ X).cycleClass y ((singularComplex ℤ X).mem_cycles_succ n y |>.mpr hy))) = _
  rw [integralAbsoluteHomologyEquiv_cycle X n y hy,chainClass_natural]
  rw [integralChainClass_eq_homologyπ,rationalChainClass_eq_homologyπ]
  apply integralToRationalHomology_cycle
  change integralToRationalChainDegree X (n+1)
      (oaiToIntegralSingular X (n+1) (integerFreeChainToOAI X (n+1) (integerFreeChainMap f (n+1) x))) =
    freeToSimpChain (TopCat.toSSet.obj X) (n+1)
      (freeSimplicialMap f (n+1) (integerFreeChainToRational (n+1) x))
  rw [integerFreeChainToRational_integralToRational,integerFreeChainToRational_map]

def projectiveIntegralDecoratedCycle : projectiveDecoratedSimplicialSet _⦋2⦌ →₀ ℤ :=
  integerFreeChainMap (projectiveChartDecorate 0) 2
      (integerCoverChainCoordinates (projectiveChartSmallCover 0) 2 (projectiveIntegerChartFill 0)) -
    integerFreeChainMap (projectiveChartDecorate 1) 2
      (integerCoverChainCoordinates (projectiveChartSmallCover 1) 2 (projectiveIntegerChartFill 1)) +
    (Finsupp.single projectivePrismTriangleP 1 - Finsupp.single projectivePrismTriangleQ 1)

lemma projectiveIntegralDecoratedCycle_rationalize :
    integerFreeChainToRational 2 projectiveIntegralDecoratedCycle =
      freeSimplicialMap (projectiveChartDecorate 0) 2
          (integerCoverChainToRational (projectiveChartSmallCover 0) 2 (projectiveIntegerChartFill 0)) -
        freeSimplicialMap (projectiveChartDecorate 1) 2
          (integerCoverChainToRational (projectiveChartSmallCover 1) 2 (projectiveIntegerChartFill 1)) +
        (Finsupp.single projectivePrismTriangleP 1 - Finsupp.single projectivePrismTriangleQ 1) := by
  simp only [projectiveIntegralDecoratedCycle,map_add,map_sub,
    integerCoverChainToRational,LinearMap.comp_apply,LinearEquiv.coe_coe,integerFreeChainToRational_single,Int.cast_one]
  have h₀ := integerFreeChainToRational_map (projectiveChartDecorate 0) 2
    (integerCoverChainCoordinates (projectiveChartSmallCover 0) 2 (projectiveIntegerChartFill 0))
  have h₁ := integerFreeChainToRational_map (projectiveChartDecorate 1) 2
    (integerCoverChainCoordinates (projectiveChartSmallCover 1) 2 (projectiveIntegerChartFill 1))
  exact congrArg (fun c => c + (Finsupp.single projectivePrismTriangleP 1 - Finsupp.single projectivePrismTriangleQ 1))
    (congrArg₂ (·-·) h₀ h₁)

lemma projectiveIntegralDecoratedCycle_closed : freeSimplicialBoundary projectiveDecoratedSimplicialSet 1
    (integerFreeChainToRational 2 projectiveIntegralDecoratedCycle) = 0 := by
  rw [projectiveIntegralDecoratedCycle_rationalize,map_add,map_sub]
  rw (transparency := .default) [freeSimplicialMap_boundary (projectiveChartDecorate 0) 1,
    freeSimplicialMap_boundary (projectiveChartDecorate 1) 1]
  rw [projectiveIntegerChartFill_boundary,projectiveIntegerChartFill_boundary,
    freeSimplicialMap_single,freeSimplicialMap_single,projectiveChartDecorate_edge,projectiveChartDecorate_edge,map_sub,
    freeSimplicialBoundary_single,freeSimplicialBoundary_single,Fin.sum_univ_three,Fin.sum_univ_three]
  simp only [projectivePrismTriangleP_faces,projectivePrismTriangleQ_faces]
  norm_num
  rw [projectivePrismEndpointEdge_equal]
  abel

lemma projectiveIntegralDecoratedCycle_closed_integral :
    integerFreeBoundary projectiveDecoratedSimplicialSet 1 projectiveIntegralDecoratedCycle = 0 := by
  apply integerFreeChainToRational_injective 1
  rw [integerFreeChainToRational_boundary,projectiveIntegralDecoratedCycle_closed,map_zero]

def projectiveIntegralChernCycle : Chains ℤ (ComplexProjectiveSpace 2) 2 :=
  integerFreeChainToOAI (complexProjectiveTop 1) 2
    (integerFreeChainMap (projectiveLineCover.decoratedBase ≫ projectiveLineCover.small.ι) 2
      projectiveIntegralDecoratedCycle)

lemma projectiveIntegralChernCycle_closed : Chains.boundary ℤ 1 projectiveIntegralChernCycle = 0 := by
  unfold projectiveIntegralChernCycle
  rw [← integerFreeChainToOAI_boundary (complexProjectiveTop 1) 1,integerFreeChainMap_boundary,
    projectiveIntegralDecoratedCycle_closed_integral,map_zero,map_zero]

def projectiveIntegralChernClass : integralHomology (complexProjectiveTop 1) 2 :=
  (integralAbsoluteHomologyEquiv (complexProjectiveTop 1) 2).symm
    ((singularComplex ℤ (ComplexProjectiveSpace 2)).cycleClass projectiveIntegralChernCycle
      ((singularComplex ℤ (ComplexProjectiveSpace 2)).mem_cycles_succ 1 _ |>.mpr projectiveIntegralChernCycle_closed))

lemma projectiveIntegerChartFill_eval (i : Fin 2) :
    simplicialFreeEval firstChernCochain
      (freeSimplicialMap projectiveLineCover.decoratedClassify 2 (freeSimplicialMap (projectiveChartDecorate i) 2
        (integerCoverChainToRational (projectiveChartSmallCover i) 2 (projectiveIntegerChartFill i)))) =
          firstChernCochain firstChernZeroBarSimplex := by
  rw (transparency:=.default) [simplicialFreeEval_pullback,simplicialFreeEval_pullback]
  have h : (fun s : (projectiveChartSmall i : SSet.{0}) _⦋2⦌ => firstChernCochain
      (projectiveLineCover.decoratedClassify.app _ ((projectiveChartDecorate i).app _ s)))=
      fun _ => firstChernCochain firstChernZeroBarSimplex :=
    funext fun s => congrArg firstChernCochain (projectiveChartDecorate_classify i s)
  rw [h]
  let c := integerCoverChainToRational (projectiveChartSmallCover i) 2 (projectiveIntegerChartFill i)
  have hsum : simplicialFreeEval (fun _ : (projectiveChartSmall i : SSet) _⦋2⦌ => (1:ℚ)) c = 1 := by
    calc
      _ = simplicialFreeEval (fun _ : (projectiveChartSmall i : SSet) _⦋1⦌ => (1:ℚ))
        (freeSimplicialBoundary (projectiveChartSmall i) 1 c) :=
          (freeSimplicialEval_constant_boundary (projectiveChartSmall i) c).symm
      _ = 1 := by rw [projectiveIntegerChartFill_boundary,simplicialFreeEval_single,mul_one]
  exact (simpFreeEval_constant (projectiveChartSmall i) 2 (firstChernCochain firstChernZeroBarSimplex) c).trans
    (by rw [hsum,mul_one])

theorem projectiveIntegralDecoratedCycle_eval : simplicialFreeEval firstChernCochain
    (freeSimplicialMap projectiveLineCover.decoratedClassify 2 (integerFreeChainToRational 2 projectiveIntegralDecoratedCycle)) = -1 := by
  rw [projectiveIntegralDecoratedCycle_rationalize]
  simp only [map_add,map_sub,projectiveIntegerChartFill_eval,sub_self,zero_add,freeSimplicialMap_single,
    simplicialFreeEval_single,one_mul]
  rw [projectivePrismTriangleP_classify,projectivePrismTriangleQ_classify]
  linarith [firstChernCochain_pair]

theorem firstChernCochain_eval_integer
    (x : (additiveBarSimplicialSet RealCircle) _⦋2⦌ →₀ ℤ) :
    ∃ a : ℤ, (a : ℚ) = simplicialFreeEval firstChernCochain (integerFreeChainToRational 2 x) := by
  induction x using Finsupp.induction_linear with
  | zero => exact ⟨0,by simp⟩
  | add x y hx hy =>
    obtain ⟨a,ha⟩ := hx
    obtain ⟨b,hb⟩ := hy
    exact ⟨a+b,by rw [Int.cast_add,ha,hb,map_add,map_add]⟩
  | single s a =>
    refine ⟨a * ∑ j : Fin 3, (-1:ℤ)^j.val * circleChernFaceInteger s j,?_⟩
    simp [firstChernCochain]

def CircleAtlas.OpenCover.integerCycleToRational {X I κ : Type} [TopologicalSpace X]
    {A : CircleAtlas X I} (C : A.OpenCover κ) (z : (oaiCoverComplex ℤ C.sets).chains 2)
    (hz : (oaiCoverComplex ℤ C.sets).complex.d 1 z = 0) :
    LinearMap.ker (chainDegreeShortComplex (freeSimplicialComplex C.small) 2).g.hom :=
  ⟨integerCoverChainToRational C.sets 2 z,by
    apply LinearMap.mem_ker.mpr
    change (freeSimplicialComplex C.small).d 2 1 (integerCoverChainToRational C.sets 2 z) = 0
    rw [freeSimplicialComplex_d]
    change freeSimplicialBoundary (smallSingularSubcomplex (TopCat.of X) C.sets) 1 (integerCoverChainToRational C.sets 2 z) = 0
    rw [← integerCoverChainToRational_boundary C.sets 1 z,hz]
    exact (integerCoverChainToRational C.sets 1).map_zero⟩

theorem CircleAtlas.OpenCover.firstChern_integerCycle {X I κ : Type} [TopologicalSpace X]
    {A : CircleAtlas X I} (C : A.OpenCover κ) (z : (oaiCoverComplex ℤ C.sets).chains 2)
    (hz : (oaiCoverComplex ℤ C.sets).complex.d 1 z = 0) :
    ∃ a : ℤ, (a : ℚ) = C.firstChern ((C.homologyIso 2).hom
      (chainClass _ 2 (C.integerCycleToRational z hz))) := by
  let y := C.integerCycleToRational z hz
  have hy : (C.homologyIso 2).inv ((C.homologyIso 2).hom (chainClass _ 2 y)) = chainClass _ 2 y :=
    ConcreteCategory.congr_hom (C.homologyIso 2).hom_inv_id (chainClass _ 2 y)
  have h : C.firstChern ((C.homologyIso 2).hom (chainClass _ 2 y)) =
      simplicialFreeEval firstChernCochain (freeSimplicialMap C.classifying 2 y.val) := by
    unfold CircleAtlas.OpenCover.firstChern CircleAtlas.OpenCover.classifyingHomology
    change firstChernSimplicialClass (homologyMap (simpChainFreeComplexIso (additiveBarSimplicialSet RealCircle)).inv 2
      (homologyMap (freeSimplicialComplexMap C.classifying) 2 ((C.homologyIso 2).inv ((C.homologyIso 2).hom (chainClass _ 2 y))))) = _
    rw [hy,chainClass_natural,firstChernSimplicialClass_eval_free]
    rfl
  change ∃ a : ℤ, (a : ℚ) = C.firstChern ((C.homologyIso 2).hom (chainClass _ 2 y))
  rw [h]
  change ∃ a : ℤ, (a : ℚ) = simplicialFreeEval firstChernCochain (freeSimplicialMap C.classifying 2
    (integerFreeChainToRational 2 (integerCoverChainCoordinates C.sets 2 z)))
  let x := integerCoverChainCoordinates C.sets 2 z
  obtain ⟨a,ha⟩ := firstChernCochain_eval_integer (integerFreeChainMap C.classifying 2 x)
  exact ⟨a,ha.trans (congrArg (simplicialFreeEval firstChernCochain) (integerFreeChainToRational_map C.classifying 2 x))⟩

theorem CircleAtlas.OpenCover.firstChern_integralHomology {X I κ : Type} [TopologicalSpace X]
    {A : CircleAtlas X I} (C : A.OpenCover κ) (a : integralHomology (TopCat.of X) 2) :
    ∃ m : ℤ, (m : ℚ) = C.firstChern (integralToRationalHomology (TopCat.of X) 2 a) := by
  let T := TopCat.of X
  let K := oaiCoverComplex ℤ C.sets
  let e := K.inclusion.homologyEquiv (oaiCoverComplex_quasiIso ℤ C.sets C.open_sets C.cover) 2
  obtain ⟨b,hb⟩ := e.surjective (integralAbsoluteHomologyEquiv T 2 a)
  obtain ⟨z,hz,hz'⟩ := K.complex.exists_representative 2 b
  rw [← hz'] at hb
  change K.inclusion.homologyMap 2 (K.complex.cycleClass z hz) = integralAbsoluteHomologyEquiv T 2 a at hb
  rw [ChainMap.homologyMap_cycleClass] at hb
  have hz0 := (K.complex.mem_cycles_succ 1 z).mp hz
  let x : (C.small : SSet) _⦋2⦌ →₀ ℤ := integerCoverChainCoordinates C.sets 2 z
  have hx : integerFreeBoundary (C.small : SSet) 1 x = 0 := by
    apply integerFreeChainToRational_injective 1
    rw (transparency:=.default) [integerFreeChainToRational_boundary,map_zero]
    change freeSimplicialBoundary (smallSingularSubcomplex (TopCat.of X) C.sets) 1
      (integerCoverChainToRational C.sets 2 z) = 0
    rw [← integerCoverChainToRational_boundary C.sets 1 z,hz0]
    exact (integerCoverChainToRational C.sets 1).map_zero
  have he := integerFreeCycle_rationalization T C.small.ι 1 x hx
  have hxz : integerFreeChainToOAI T 2 (integerFreeChainMap C.small.ι 2 x) = K.inclusion.f 2 z :=
    integerFreeChainToOAI_small C.sets 2 z
  have ha : (integralAbsoluteHomologyEquiv T 2).symm ((singularComplex ℤ X).cycleClass
      (integerFreeChainToOAI T 2 (integerFreeChainMap C.small.ι 2 x)) (by rw [hxz]; exact K.inclusion.maps_cycles hz)) = a := by
    apply (integralAbsoluteHomologyEquiv T 2).injective
    rw [LinearEquiv.apply_symm_apply]
    exact (congrArg ((singularComplex ℤ X).quotientMap 2) (Subtype.ext hxz)).trans hb
  change integralToRationalHomology T 2 ((integralAbsoluteHomologyEquiv T 2).symm _) = _ at he
  rw [ha,homologyMap_comp] at he
  have he' : integralToRationalHomology T 2 a = (C.homologyIso 2).hom
      (chainClass (freeSimplicialComplex C.small) 2 (C.integerCycleToRational z hz0)) := he
  rw [he']
  exact C.firstChern_integerCycle z hz0

theorem projectiveIntegralChernClass_eval : complexProjectiveFirstChernClass 1
    (integralToRationalHomology (complexProjectiveTop 1) 2 projectiveIntegralChernClass) = -1 := by
  let C := projectiveLineCover
  let x := projectiveIntegralDecoratedCycle
  let z : LinearMap.ker (chainDegreeShortComplex (freeSimplicialComplex C.decorated) 2).g.hom :=
    ⟨integerFreeChainToRational 2 x, by
      change (freeSimplicialComplex C.decorated).d 2 1 (integerFreeChainToRational 2 x) = 0
      rw [freeSimplicialComplex_d]
      exact projectiveIntegralDecoratedCycle_closed⟩
  have h := integerFreeCycle_rationalization (complexProjectiveTop 1) (C.decoratedBase ≫ C.small.ι) 1 x
    projectiveIntegralDecoratedCycle_closed_integral
  change integralToRationalHomology (complexProjectiveTop 1) 2 projectiveIntegralChernClass =
    homologyMap (freeSimplicialComplexMap (C.decoratedBase ≫ C.small.ι) ≫
      (simpChainFreeComplexIso _).inv) 2 (chainClass _ 2 z) at h
  rw [freeSimplicialComplexMap_comp_exact,homologyMap_comp,homologyMap_comp] at h
  have he : integralToRationalHomology (complexProjectiveTop 1) 2 projectiveIntegralChernClass =
      (C.homologyIso 2).hom (homologyMap (freeSimplicialComplexMap C.decoratedBase) 2 (chainClass _ 2 z)) := h
  rw [← projectiveLineCover_firstChern,he,C.eval_decorated]
  exact projectiveIntegralDecoratedCycle_eval

theorem projectiveLineFirstChern_ne_zero : complexProjectiveFirstChernClass 1 ≠ 0 := by
  intro h
  have he := projectiveIntegralChernClass_eval
  rw [h] at he
  change (0:ℚ) = -1 at he
  norm_num at he

end Novikov
