module

public import Novikov.ComplexSymmetricSignature
public import Novikov.CoverCompactCapComparison
public import Novikov.RealizationHomology
public import Novikov.RelativeAssemblyBar
public import Novikov.SingularCohomologyKunneth
public import Novikov.FinitePolyhedralClassifyingMap
public import Novikov.LFundamentalClass
public import Novikov.SymmetricSignatureClassifyingHomotopy

@[expose] public section

noncomputable section

open CategoryTheory Opposite Representation
open scoped Classical Simplicial TensorProduct

namespace Novikov

universe u

theorem map_factors_finite_realization {S : SSet.{u}} {Y : TopCat.{u}} [CompactSpace Y]
    (f : Y ⟶ SSet.toTop.obj S) :
    ∃ A : S.Subcomplex, SSet.Finite A ∧ ∃ g : Y ⟶ SSet.toTop.obj A,
      g ≫ SSet.toTop.map A.ι=f := by
  have hc : Continuous (fun y : Y => realizationToModel S (f y)) :=
    (realizationToModel S).hom.continuous.comp f.hom.continuous
  obtain ⟨A,hA,hrange⟩ := realizationModel_compact_finite_subcomplex S (isCompact_range hc)
  have h (y : Y) : ∃ z : SSet.toTop.obj A, SSet.toTop.map A.ι z=f y := by
    obtain ⟨z,hz⟩ := hrange ⟨y,rfl⟩
    refine ⟨realizationFromModel A z,?_⟩
    rw [←realizationModel_naturality,hz]
    exact ConcreteCategory.congr_hom (realizationFromModel_toModel S) (f y)
  choose g hg using h
  have hcont : Continuous g := (realization_mono_closedEmbedding A.ι).isEmbedding.continuous_iff.mpr
    (by simpa only [Function.comp_def,hg] using f.hom.continuous)
  exact ⟨A,hA,TopCat.ofHom ⟨g,hcont⟩,by ext y; exact hg y⟩

theorem symmetricSignature_finitePolyhedralFactor {G : Type} [Group G] {n : ℕ}
    (M : ClosedOrientedManifold n) (f : M.space ⟶ classifyingSpace G) :
    let _ : CompactSpace M.space := M.compact
    ∃ A : FiniteClassifyingTrivialization f,
      let g := TopCat.ofHom A.orderComplexRealizationMap ≫ A.orderComplexClassifyingMap
      rationalComplexSymmetricSignature M f = rationalComplexSymmetricSignature M g ∧
        rationalPeriodicHomologyMap f 4 (n : ℤ) = rationalPeriodicHomologyMap g 4 (n : ℤ) := by
  let : CompactSpace M.space := M.compact
  let : T2Space M.space := M.hausdorff
  obtain ⟨A,⟨H⟩⟩ := FiniteClassifyingTrivialization.exists_finitePolyhedralClassifyingHomotopy f
  exact ⟨A,rationalComplexSymmetricSignature_classifyingHomotopy H,rationalPeriodicHomologyMap_homotopy H 4 (n : ℤ)⟩

variable {G : Type u} [Group G]

def rationalGroupRingAugmentation : MonoidAlgebra ℚ G →ₐ[ℚ] ℚ :=
  MonoidAlgebra.lift ℚ ℚ G (1 : G →* ℚ)

@[simp] theorem rationalGroupRingAugmentation_single (g : G) (a : ℚ) :
    rationalGroupRingAugmentation (MonoidAlgebra.single g a) = a := by
  simp [rationalGroupRingAugmentation,MonoidAlgebra.lift_single,smul_eq_mul]

theorem rationalGroupRingAugmentation_star (a : MonoidAlgebra ℚ G) :
    rationalGroupRingAugmentation (star a) = rationalGroupRingAugmentation a := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp [star_add,map_add,ha,hb]
  | single g a => simp

section Cap

variable {S T : SSet.{u}} {A : SimplicialGroupAction G S} {f : S ⟶ T}
    (P : FreeSimplicialOrbit A f)

include P in
theorem freeSimplicialMap_groupRingAction (q : ℕ) (a : MonoidAlgebra ℚ G)
    (z : freeSimplicialChain S q) :
    freeSimplicialMap f q (groupRingChainAction A q a z) =
      rationalGroupRingAugmentation a • freeSimplicialMap f q z := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp [map_add,LinearMap.add_apply,ha,hb,add_smul]
  | single g a =>
    rw [show groupRingChainAction A q (MonoidAlgebra.single g a) = a • equivariantChainRep A q g
      from Representation.asAlgebraHom_single _ _ _,LinearMap.smul_apply,map_smul,
      rationalGroupRingAugmentation_single]
    congr 1
    induction z using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp [map_add,hx,hy]
    | single x r => rw [equivariantChainRep_single,freeSimplicialMap_single,freeSimplicialMap_single,P.equivariant]

def augmentedCochainValues (q : ℕ) (φ : groupRingCochain A q) : simplicialCochains T q :=
  fun x => rationalGroupRingAugmentation (groupRingCochainValue A q φ (orbitSection P q x))

theorem augmentedCochainValues_project (q : ℕ) (φ : groupRingCochain A q) (x : S _⦋q⦌) :
    augmentedCochainValues P q φ (f.app _ x) =
      rationalGroupRingAugmentation (groupRingCochainValue A q φ x) := by
  obtain ⟨g,hg⟩ := P.orbit q x (orbitSection P q (f.app _ x)) (orbitSection_apply P q _).symm
  unfold augmentedCochainValues
  conv_rhs => rw [←hg]
  rw [groupRingCochainValue_equivariant,map_mul,rationalGroupRingAugmentation_single,one_mul]

theorem augmentedCochainValues_coboundary (q : ℕ) (φ : groupRingCochain A q) :
    augmentedCochainValues P (q+1) (groupRingCoboundary A q φ) =
      simplicialCoboundary (augmentedCochainValues P q φ) := by
  funext x
  let y := orbitSection P (q+1) x
  change rationalGroupRingAugmentation (groupRingCochainValue A (q+1) (groupRingCoboundary A q φ) y) = _
  rw [groupRingCochainValue_coboundary,map_sum]
  unfold simplicialCoboundary
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul]
  rw [←augmentedCochainValues_project P q φ (S.δ i y),SSet.δ_naturality_apply,show f.app _ y=x from orbitSection_apply P (q+1) x,smul_eq_mul]

theorem groupRingCapPair_augmentation (p q : ℕ) (φ : groupRingCochain A p)
    (z : S _⦋p⦌ × S _⦋q⦌) :
    freeSimplicialMap f q (groupRingCapPair A p q φ z) =
      augmentedCochainValues P p φ (f.app _ z.1) • Finsupp.single (f.app _ z.2) 1 := by
  unfold groupRingCapPair
  rw [freeSimplicialMap_groupRingAction P,rationalGroupRingAugmentation_star,
    freeSimplicialMap_single,augmentedCochainValues_project]

theorem augmentedCochainValues_eval (q : ℕ) (φ : groupRingCochain A q) (z : freeSimplicialChain S q) :
    rationalGroupRingAugmentation (φ.hom z) =
      simplicialFreeEval (augmentedCochainValues P q φ) (freeSimplicialMap f q z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add,hx,hy]
  | single x r =>
    have hs : Finsupp.single x r = r • (Finsupp.single x 1 : freeSimplicialChain S q) := by
      rw [Finsupp.smul_single,smul_eq_mul,mul_one]
    rw [freeSimplicialMap_single,simplicialFreeEval_single,augmentedCochainValues_project,hs,map_smul,map_smul]
    rfl

theorem groupRingCap_augmentation_cup (p q : ℕ) (φ : groupRingCochain A p) (ψ : groupRingCochain A q)
    (z : freeSimplicialChain T (p+q)) :
    rationalGroupRingAugmentation (ψ.hom (groupRingCap P p q (p+q) rfl φ z)) =
      simplicialFreeEval (simplicialCup (augmentedCochainValues P p φ) (augmentedCochainValues P q ψ)) z := by
  rw [augmentedCochainValues_eval P]
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add,hx,hy]
  | single x r =>
    simp only [groupRingCap,LinearMap.comp_apply,orbitAlexanderWhitneyComponent,Finsupp.lmapDomain_apply,
      Finsupp.mapDomain_single,groupRingOrbitCap_single,map_smul,groupRingCapPair_augmentation P,
      simplicialFreeEval_single,smul_eq_mul,one_mul]
    let s := orbitSection P (p+q) x
    change r * (augmentedCochainValues P p φ (f.app _ (simplexRestriction S 0 p (p+q) (by omega) s)) *
      augmentedCochainValues P q ψ (f.app _ (simplexRestriction S p q (p+q) (by omega) s))) =
      r * simplicialCup (augmentedCochainValues P p φ) (augmentedCochainValues P q ψ) x
    rw [simplexRestriction_natural,simplexRestriction_natural,orbitSection_apply P (p+q) x]
    rfl

end Cap

variable {X : TopCat.{u}} (f : X ⟶ classifyingSpace G)

def augmentedCoverCochain (q : ℕ) (φ : groupRingCochain (classifyingCoverSingularAction f) q) :
    (rationalCochainComplex X).X q :=
  simplicialCochainOfValues (TopCat.toSSet.obj X) q
    (augmentedCochainValues (classifyingCoverSingularFreeOrbit f) q φ)

set_option backward.isDefEq.respectTransparency false in
theorem augmentedCoverCochain_comm (q : ℕ)
    (φ : groupRingCochain (classifyingCoverSingularAction f) q) :
    augmentedCoverCochain f (q+1) (groupRingCoboundary (classifyingCoverSingularAction f) q φ) =
      (rationalCochainComplex X).d q (q+1) (augmentedCoverCochain f q φ) := by
  let S := TopCat.toSSet.obj X
  let P := classifyingCoverSingularFreeOrbit f
  apply simplicialCochainValues_injective S (q+1)
  change simplicialCochainValues S (q+1) (augmentedCoverCochain f (q+1) _) =
    simplicialCochainValues S (q+1) (((S.chainComplex rationalCoefficient.{u}).d (q+1) q).hom.dualMap
      (augmentedCoverCochain f q φ))
  rw [simplicialCochainValues_coboundary]
  change simplicialCochainValues S (q+1) (simplicialCochainOfValues S (q+1) _) =
    simplicialCoboundary (simplicialCochainValues S q (simplicialCochainOfValues S q _))
  rw [simplicialCochainValues_ofValues,simplicialCochainValues_ofValues]
  exact augmentedCochainValues_coboundary P q φ

set_option backward.isDefEq.respectTransparency false in
def augmentedCoverCocycle (q : ℕ) (φ : groupRingCochain (classifyingCoverSingularAction f) q)
    (hφ : simplicialCoboundary (augmentedCochainValues (classifyingCoverSingularFreeOrbit f) q φ) = 0) :
    rationalCocycle X q := by
  let S := TopCat.toSSet.obj X
  let P := classifyingCoverSingularFreeOrbit f
  refine ⟨augmentedCoverCochain f q φ,LinearMap.mem_ker.mpr ?_⟩
  change (rationalCochainComplex X).d q (q+1) (augmentedCoverCochain f q φ)=0
  apply simplicialCochainValues_injective S (q+1)
  change simplicialCochainValues S (q+1) (((S.chainComplex rationalCoefficient.{u}).d (q+1) q).hom.dualMap
    (simplicialCochainOfValues S q (augmentedCochainValues P q φ))) = _
  rw [simplicialCochainValues_coboundary,simplicialCochainValues_ofValues,hφ]
  rfl

theorem augmentedCoverCochain_cap (p q : ℕ) (φ : groupRingCochain (classifyingCoverSingularAction f) q)
    (z : freeSimplicialChain (TopCat.toSSet.obj X) (p+q)) :
    freeSimplicialMap (classifyingCoverSingularProjection f) p
      (coverCompactSwappedCap f p q (p+q) rfl φ z) =
        freeSingularCap X p q (augmentedCoverCochain f q φ) z := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add,hx,hy]
  | single x r =>
    rw [coverCompactSwappedCap_single,map_smul,
      groupRingCapPair_augmentation (classifyingCoverSingularFreeOrbit f),
      freeSingularCap_single,augmentedCoverCochain,simplicialCochainValues_ofValues]
    let P := classifyingCoverSingularFreeOrbit f
    let σ := orbitSection P (p+q) x
    let π := classifyingCoverSingularProjection f
    have hσ : π.app _ σ=x := orbitSection_apply P (p+q) x
    change r • (augmentedCochainValues P q φ
      (π.app _ (simplexRestriction _ p q (p+q) (by omega) σ)) •
      Finsupp.single (π.app _ (simplexRestriction _ 0 p (p+q) (by omega) σ)) 1) =
      (r * augmentedCochainValues P q φ (simplexRestriction _ p q (p+q) (by omega) x)) •
      Finsupp.single (simplexRestriction _ 0 p (p+q) (by omega) x) 1
    rw [simplexRestriction_natural,simplexRestriction_natural,hσ,smul_smul]


section MatrixAugmentation

open CategoryTheory.Idempotents

abbrev rationalAugmentationFunctor (G : Type) [Group G] : SingleObj (MonoidAlgebra ℚ G) ⥤ SingleObj ℚ :=
  ringFunctor (R:=MonoidAlgebra ℚ G) (S:=ℚ) (rationalGroupRingAugmentation (G:=G)).toRingHom

abbrev augmentProjectiveMatrix (G : Type) [Group G] :=
  completedProjectiveFunctor (rationalAugmentationFunctor G)

variable {Γ : Type} [Group Γ]

theorem rationalAugmentationFunctor_adjoint (a : MonoidAlgebra ℚ Γ) :
    rationalGroupRingAugmentation (star a) = star (rationalGroupRingAugmentation a) := by
  rw [rationalGroupRingAugmentation_star,star_trivial]

set_option backward.isDefEq.respectTransparency false in
theorem rationalMatrixAugment_map_vector {X Y : CoverMatrixCategory Γ} (f : X ⟶ Y)
    (x : X.ι → MonoidAlgebra ℚ Γ) (j : Y.ι) :
    rationalGroupRingAugmentation ((matrixLeftModuleFunctor (MonoidAlgebra ℚ Γ)).map f x j) =
      (matrixLeftModuleFunctor ℚ).map ((rationalAugmentationFunctor Γ).mapMat_.map f)
        (fun i => rationalGroupRingAugmentation (x i)) j := by
  let a : X.ι → Y.ι → MonoidAlgebra ℚ Γ := f
  calc
    _ = rationalGroupRingAugmentation (∑ i : X.ι, x i * star (a i j)) := by
      exact congrArg rationalGroupRingAugmentation (matrixLeftModuleFunctor_apply f x j)
    _ = ∑ i : X.ι, rationalGroupRingAugmentation (x i) * star (rationalGroupRingAugmentation (a i j)) := by
      rw [map_sum]
      exact Finset.sum_congr rfl (fun i _ => by rw [map_mul,rationalAugmentationFunctor_adjoint])
    _ = _ := (matrixLeftModuleFunctor_apply ((rationalAugmentationFunctor Γ).mapMat_.map f)
      (fun i => rationalGroupRingAugmentation (x i)) j).symm

def rationalProjectiveAugmentVector (P : Karoubi (CoverMatrixCategory Γ))
    (x : matrixProjectiveModule (MonoidAlgebra ℚ Γ) P) :
    matrixProjectiveModule ℚ ((augmentProjectiveMatrix Γ).obj P) :=
  (matrixProjectiveProjection ℚ ((augmentProjectiveMatrix Γ).obj P)).hom
    (fun i => rationalGroupRingAugmentation (x.val i))

set_option backward.isDefEq.respectTransparency false in
theorem rationalProjectiveAugmentVector_val (P : Karoubi (CoverMatrixCategory Γ))
    (x : matrixProjectiveModule (MonoidAlgebra ℚ Γ) P) (j : P.X.ι) :
    (rationalProjectiveAugmentVector P x).val j=rationalGroupRingAugmentation (x.val j) := by
  change (matrixLeftModuleFunctor ℚ).map ((rationalAugmentationFunctor Γ).mapMat_.map P.p)
    (fun i => rationalGroupRingAugmentation (x.val i)) j = _
  exact (rationalMatrixAugment_map_vector P.p x.val j).symm.trans
    (congrArg (fun z : P.X.ι → MonoidAlgebra ℚ Γ => rationalGroupRingAugmentation (z j))
      (matrixProjectiveVector_fixed _ P x))

set_option backward.isDefEq.respectTransparency false in
theorem rationalProjectiveAugmentVector_natural {P Q : Karoubi (CoverMatrixCategory Γ)} (f : P ⟶ Q)
    (x : matrixProjectiveModule (MonoidAlgebra ℚ Γ) P) :
    rationalProjectiveAugmentVector Q ((matrixProjectiveModuleFunctor (MonoidAlgebra ℚ Γ)).map f x) =
      (matrixProjectiveModuleFunctor ℚ).map ((augmentProjectiveMatrix Γ).map f)
        (rationalProjectiveAugmentVector P x) := by
  apply Subtype.ext
  funext j
  calc
    _ = rationalGroupRingAugmentation ((matrixLeftModuleFunctor (MonoidAlgebra ℚ Γ)).map f.f x.val j) := by
      rw [rationalProjectiveAugmentVector_val,matrixProjectiveMap_val]
    _ = (matrixLeftModuleFunctor ℚ).map ((rationalAugmentationFunctor Γ).mapMat_.map f.f)
      (fun i => rationalGroupRingAugmentation (x.val i)) j := rationalMatrixAugment_map_vector f.f x.val j
    _ = (matrixLeftModuleFunctor ℚ).map ((rationalAugmentationFunctor Γ).mapMat_.map f.f)
      (rationalProjectiveAugmentVector P x).val j := by
      have h := funext (rationalProjectiveAugmentVector_val P x)
      exact congrArg (fun v => (matrixLeftModuleFunctor ℚ).map ((rationalAugmentationFunctor Γ).mapMat_.map f.f) v j) h.symm
    _ = _ := (congrFun (matrixProjectiveMap_val ℚ ((augmentProjectiveMatrix Γ).map f)
      (rationalProjectiveAugmentVector P x)) j).symm

abbrev coverProjectiveRepresentation (P : Karoubi (CoverMatrixCategory Γ)) :=
  (matrixCoverRepFunctor (G:=Γ)).obj P

set_option backward.isDefEq.respectTransparency false in
def rationalProjectiveAugmentLinear (P : Karoubi (CoverMatrixCategory Γ)) :
    coverProjectiveRepresentation P →ₗ[ℚ] matrixProjectiveModule ℚ ((augmentProjectiveMatrix Γ).obj P) where
  toFun := rationalProjectiveAugmentVector P
  map_add' x y := by
    apply Subtype.ext
    funext j
    change _ = (rationalProjectiveAugmentVector P x).val j + (rationalProjectiveAugmentVector P y).val j
    rw [rationalProjectiveAugmentVector_val,rationalProjectiveAugmentVector_val,rationalProjectiveAugmentVector_val]
    exact map_add rationalGroupRingAugmentation (x.val j) (y.val j)
  map_smul' a x := by
    apply Subtype.ext
    funext j
    change _ = a * (rationalProjectiveAugmentVector P x).val j
    rw [rationalProjectiveAugmentVector_val,rationalProjectiveAugmentVector_val]
    change rationalGroupRingAugmentation (algebraMap ℚ (MonoidAlgebra ℚ Γ) a * x.val j) =
      a * rationalGroupRingAugmentation (x.val j)
    rw [map_mul,AlgHom.commutes]
    rfl

set_option backward.isDefEq.respectTransparency false in
theorem rationalProjectiveAugmentLinear_invariant (P : Karoubi (CoverMatrixCategory Γ)) (g : Γ) :
    (rationalProjectiveAugmentLinear P).comp ((coverProjectiveRepresentation P).ρ g) =
      rationalProjectiveAugmentLinear P := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  funext j
  change (rationalProjectiveAugmentVector P ((coverProjectiveRepresentation P).ρ g x)).val j =
    (rationalProjectiveAugmentVector P x).val j
  rw [rationalProjectiveAugmentVector_val,rationalProjectiveAugmentVector_val]
  calc
    _ = rationalGroupRingAugmentation (MonoidAlgebra.single g 1 * x.val j) := by
      exact congrArg (fun v : coverProjectiveRepresentation P => rationalGroupRingAugmentation (v.val j))
        (coverModuleInverse_action (matrixProjectiveModule (MonoidAlgebra ℚ Γ) P) g x)
    _ = _ := by rw [map_mul,rationalGroupRingAugmentation_single,one_mul]

def rationalProjectiveAugmentCoinvariants (P : Karoubi (CoverMatrixCategory Γ)) :
    (coverProjectiveRepresentation P).ρ.Coinvariants →ₗ[ℚ]
      matrixProjectiveModule ℚ ((augmentProjectiveMatrix Γ).obj P) :=
  Coinvariants.lift _ (rationalProjectiveAugmentLinear P) (rationalProjectiveAugmentLinear_invariant P)

theorem rationalProjectiveAugmentCoinvariants_mk (P : Karoubi (CoverMatrixCategory Γ))
    (x : coverProjectiveRepresentation P) :
    rationalProjectiveAugmentCoinvariants P (Coinvariants.mk (coverProjectiveRepresentation P).ρ x) =
      rationalProjectiveAugmentLinear P x :=
  Coinvariants.lift_mk _ _ _ _

set_option backward.isDefEq.respectTransparency false in
theorem rationalProjectiveAugmentLinear_surjective (P : Karoubi (CoverMatrixCategory Γ)) :
    Function.Surjective (rationalProjectiveAugmentLinear P) := by
  intro v
  let x : P.X.ι → MonoidAlgebra ℚ Γ := fun j => MonoidAlgebra.single 1 (v.val j)
  let y := (matrixProjectiveProjection (MonoidAlgebra ℚ Γ) P) x
  refine ⟨y,?_⟩
  apply Subtype.ext
  funext j
  change (rationalProjectiveAugmentVector P y).val j=v.val j
  rw [rationalProjectiveAugmentVector_val]
  change rationalGroupRingAugmentation ((matrixLeftModuleFunctor (MonoidAlgebra ℚ Γ)).map P.p x j) =
    v.val j
  have hx : (fun j => rationalGroupRingAugmentation (x j))=v.val := by
    funext j
    exact rationalGroupRingAugmentation_single 1 (v.val j)
  calc
    _ = (matrixLeftModuleFunctor ℚ).map ((rationalAugmentationFunctor Γ).mapMat_.map P.p)
      (fun i => rationalGroupRingAugmentation (x i)) j := rationalMatrixAugment_map_vector P.p x j
    _ = _ := (congrArg (fun z : P.X.ι → ℚ =>
      (matrixLeftModuleFunctor ℚ).map ((rationalAugmentationFunctor Γ).mapMat_.map P.p) z j) hx).trans
      (congrFun (matrixProjectiveVector_fixed ℚ ((augmentProjectiveMatrix Γ).obj P) v) j)

theorem rationalProjectiveAugmentCoinvariants_surjective (P : Karoubi (CoverMatrixCategory Γ)) :
    Function.Surjective (rationalProjectiveAugmentCoinvariants P) := by
  intro v
  obtain ⟨x,hx⟩ := rationalProjectiveAugmentLinear_surjective P v
  exact ⟨Coinvariants.mk _ x,(rationalProjectiveAugmentCoinvariants_mk P x).trans hx⟩

set_option backward.isDefEq.respectTransparency false in
def rationalCoinvariantProjection (P : Karoubi (CoverMatrixCategory Γ)) :
    (P.X.ι → MonoidAlgebra ℚ Γ) →ₗ[ℚ] (coverProjectiveRepresentation P).ρ.Coinvariants := by
  let R := MonoidAlgebra ℚ Γ
  let E := (matrixProjectiveProjection R P).hom
  let F : (P.X.ι → R) →ₗ[ℚ] coverProjectiveRepresentation P := {
    toFun := fun z => show coverProjectiveRepresentation P from E z
    map_add' := fun a b => E.map_add a b
    map_smul' := fun a b => by
      change E (a • b) = (algebraMap ℚ R a) • E b
      have h : a • b = (algebraMap ℚ R a) • b := by
        funext j
        exact Algebra.smul_def a (b j)
      rw [h]
      exact E.map_smul _ b }
  exact (Coinvariants.mk (coverProjectiveRepresentation P).ρ).comp F

set_option backward.isDefEq.respectTransparency false in
theorem rationalCoinvariantProjection_apply (P : Karoubi (CoverMatrixCategory Γ))
    (z : P.X.ι → MonoidAlgebra ℚ Γ) :
    rationalCoinvariantProjection P z = Coinvariants.mk (coverProjectiveRepresentation P).ρ
      (matrixProjectiveProjection (MonoidAlgebra ℚ Γ) P z) := rfl

set_option backward.isDefEq.respectTransparency false in
theorem rationalCoinvariantProjection_single (P : Karoubi (CoverMatrixCategory Γ)) (i : P.X.ι)
    (g : Γ) (a : ℚ) :
    rationalCoinvariantProjection P (Pi.single i (MonoidAlgebra.single g a)) =
    rationalCoinvariantProjection P (Pi.single i (MonoidAlgebra.single 1 a)) := by
  let E := (matrixProjectiveProjection (MonoidAlgebra ℚ Γ) P).hom
  let z : P.X.ι → MonoidAlgebra ℚ Γ := Pi.single i (MonoidAlgebra.single (1 : Γ) a)
  have h : (MonoidAlgebra.single g 1 : MonoidAlgebra ℚ Γ) • z =
      Pi.single i (MonoidAlgebra.single g a) := by
    funext j
    by_cases e : j=i
    · subst j
      simp [z,Pi.smul_apply,smul_eq_mul,MonoidAlgebra.single_mul_single]
    · simp [z,Pi.smul_apply,Pi.single_eq_of_ne e]
  let t : coverProjectiveRepresentation P := E z
  have hs := coverModuleInverse_action (matrixProjectiveModule (MonoidAlgebra ℚ Γ) P) g t
  have he : (coverProjectiveRepresentation P).ρ g t = E (Pi.single i (MonoidAlgebra.single g a)) :=
    hs.trans ((E.map_smul (MonoidAlgebra.single g 1) z).symm.trans (congrArg E h))
  rw [rationalCoinvariantProjection_apply,rationalCoinvariantProjection_apply]
  exact (congrArg (Coinvariants.mk (coverProjectiveRepresentation P).ρ) he.symm).trans
    (Coinvariants.mk_self_apply (coverProjectiveRepresentation P).ρ g t)

theorem rationalCoinvariantProjection_augment_single (P : Karoubi (CoverMatrixCategory Γ)) (i : P.X.ι)
    (a : MonoidAlgebra ℚ Γ) :
    rationalCoinvariantProjection P (Pi.single i a) =
      rationalCoinvariantProjection P (Pi.single i (MonoidAlgebra.single 1 (rationalGroupRingAugmentation a))) := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb =>
    rw [map_add,MonoidAlgebra.single_add,Pi.single_add,Pi.single_add,map_add,map_add,ha,hb]
  | single g a =>
    rw [rationalGroupRingAugmentation_single]
    exact rationalCoinvariantProjection_single P i g a

theorem rationalCoinvariantProjection_augment (P : Karoubi (CoverMatrixCategory Γ))
    (x : P.X.ι → MonoidAlgebra ℚ Γ) :
    rationalCoinvariantProjection P x =
      rationalCoinvariantProjection P (fun i => MonoidAlgebra.single 1 (rationalGroupRingAugmentation (x i))) := by
  have h (y : P.X.ι → MonoidAlgebra ℚ Γ) : (∑ i, Pi.single i (y i))=y := by
    funext j
    rw [Finset.sum_apply]
    exact Fintype.sum_pi_single j y
  nth_rw 1 [←h x]
  rw [←h (fun i => MonoidAlgebra.single 1 (rationalGroupRingAugmentation (x i))),map_sum,map_sum]
  exact Finset.sum_congr rfl (fun i _ => rationalCoinvariantProjection_augment_single P i (x i))

set_option backward.isDefEq.respectTransparency false in
theorem rationalCoinvariantProjection_inclusion (P : Karoubi (CoverMatrixCategory Γ))
    (x : coverProjectiveRepresentation P) :
    rationalCoinvariantProjection P x.val=Coinvariants.mk _ x := by
  rw [rationalCoinvariantProjection_apply]
  have h := matrixProjectiveVector_fixed (MonoidAlgebra ℚ Γ) P x
  have he : (matrixProjectiveProjection (MonoidAlgebra ℚ Γ) P) x.val = x := Subtype.ext h
  exact congrArg (Coinvariants.mk (coverProjectiveRepresentation P).ρ) he

set_option backward.isDefEq.respectTransparency false in
theorem rationalProjectiveAugmentCoinvariants_injective (P : Karoubi (CoverMatrixCategory Γ)) :
    Function.Injective (rationalProjectiveAugmentCoinvariants P) := by
  intro a b hab
  obtain ⟨x,rfl⟩ := Coinvariants.mk_surjective _ a
  obtain ⟨y,rfl⟩ := Coinvariants.mk_surjective _ b
  rw [rationalProjectiveAugmentCoinvariants_mk,rationalProjectiveAugmentCoinvariants_mk] at hab
  have hxy (i : P.X.ι) : rationalGroupRingAugmentation (x.val i)=rationalGroupRingAugmentation (y.val i) := by
    have hy := congrArg (fun t : matrixProjectiveModule ℚ ((augmentProjectiveMatrix Γ).obj P) => t.val i) hab
    change (rationalProjectiveAugmentVector P x).val i=(rationalProjectiveAugmentVector P y).val i at hy
    simpa only [rationalProjectiveAugmentVector_val] using hy
  rw [←rationalCoinvariantProjection_inclusion P x,←rationalCoinvariantProjection_inclusion P y,
    rationalCoinvariantProjection_augment P x.val,rationalCoinvariantProjection_augment P y.val]
  exact congrArg (rationalCoinvariantProjection P) (funext fun i => congrArg (MonoidAlgebra.single 1) (hxy i))

def rationalProjectiveCoinvariantsEquiv (P : Karoubi (CoverMatrixCategory Γ)) :
    (coverProjectiveRepresentation P).ρ.Coinvariants ≃ₗ[ℚ]
      matrixProjectiveModule ℚ ((augmentProjectiveMatrix Γ).obj P) :=
  LinearEquiv.ofBijective (rationalProjectiveAugmentCoinvariants P)
    ⟨rationalProjectiveAugmentCoinvariants_injective P,rationalProjectiveAugmentCoinvariants_surjective P⟩

theorem rationalProjectiveCoinvariantsEquiv_mk (P : Karoubi (CoverMatrixCategory Γ))
    (x : coverProjectiveRepresentation P) :
    rationalProjectiveCoinvariantsEquiv P (Coinvariants.mk (coverProjectiveRepresentation P).ρ x) =
      rationalProjectiveAugmentLinear P x := rationalProjectiveAugmentCoinvariants_mk P x

set_option backward.isDefEq.respectTransparency false in
def rationalProjectiveCoinvariantsIso :
    matrixCoverRepFunctor (G:=Γ) ⋙ Rep.coinvariantsFunctor ℚ Γ ≅
      augmentProjectiveMatrix Γ ⋙ matrixProjectiveModuleFunctor ℚ :=
  NatIso.ofComponents (fun P => (rationalProjectiveCoinvariantsEquiv P).toModuleIso) (by
    intro P Q φ
    apply ModuleCat.hom_ext
    apply Coinvariants.hom_ext
    apply LinearMap.ext
    intro x
    let F := matrixCoverRepFunctor (G:=Γ)
    change rationalProjectiveCoinvariantsEquiv Q (Coinvariants.map _ _ (F.map φ).hom
      (Coinvariants.mk (F.obj P).ρ x)) = (matrixProjectiveModuleFunctor ℚ).map ((augmentProjectiveMatrix Γ).map φ)
      (rationalProjectiveCoinvariantsEquiv P (Coinvariants.mk (F.obj P).ρ x))
    rw [Coinvariants.map_mk,rationalProjectiveCoinvariantsEquiv_mk,rationalProjectiveCoinvariantsEquiv_mk]
    change rationalProjectiveAugmentVector Q ((matrixProjectiveModuleFunctor (MonoidAlgebra ℚ Γ)).map φ x) =
      (matrixProjectiveModuleFunctor ℚ).map ((augmentProjectiveMatrix Γ).map φ)
        (rationalProjectiveAugmentVector P x)
    exact rationalProjectiveAugmentVector_natural φ x)

def augmentedCoverMatrixChain {n : ℕ} {M : ClosedOrientedManifold n}
    {f : M.space ⟶ classifyingSpace Γ} (P : MatrixCoverModel M f) :
    ChainComplex (ModuleCat ℚ) ℕ :=
  (((augmentProjectiveMatrix Γ ⋙ matrixProjectiveModuleFunctor ℚ).mapHomologicalComplex (.down ℕ)).obj P.K)

set_option backward.isDefEq.respectTransparency false in
def coverMatrixAugmentEquiv {n : ℕ} {M : ClosedOrientedManifold n}
    {f : M.space ⟶ classifyingSpace Γ} (P : MatrixCoverModel M f) :
    HomotopyEquiv (augmentedCoverMatrixChain P) (freeSimplicialComplex (TopCat.toSSet.obj M.space)) := by
  let F := Rep.coinvariantsFunctor ℚ Γ
  let e : augmentedCoverMatrixChain P ≅
      (F.mapHomologicalComplex (.down ℕ)).obj (matrixCoverRepChain P.K) :=
    HomologicalComplex.Hom.isoOfComponents
      (fun j => ((rationalProjectiveCoinvariantsIso (Γ:=Γ)).app (P.K.X j)).symm)
      (by
        intro i j _
        exact ((rationalProjectiveCoinvariantsIso (Γ:=Γ)).inv.naturality (P.K.d i j)).symm)
  exact (HomotopyEquiv.ofIso e).trans
    ((F.mapHomotopyEquiv P.equivalence).trans
      (HomotopyEquiv.ofIso (orbitComplexIso (classifyingCoverSingularFreeOrbit f))))

set_option backward.isDefEq.respectTransparency false in
theorem rationalMatrixFunctional_augmentation (P : Karoubi (CoverMatrixCategory Γ))
    (x : matrixProjectiveModule (MonoidAlgebra ℚ Γ) (matrixDualProjective (MonoidAlgebra ℚ Γ) P))
    (y : matrixProjectiveModule (MonoidAlgebra ℚ Γ) P) :
    rationalGroupRingAugmentation (matrixProjectiveFunctional (MonoidAlgebra ℚ Γ) P x y) =
      matrixCoordinateFunctional (fun j => rationalGroupRingAugmentation (x.val j))
        (rationalProjectiveAugmentVector P y).val := by
  change rationalGroupRingAugmentation (∑ j : P.X.ι, y.val j * star (x.val j)) =
     ∑ j : P.X.ι, (rationalProjectiveAugmentVector P y).val j * star (rationalGroupRingAugmentation (x.val j))
  simp only [rationalProjectiveAugmentVector_val]
  rw [map_sum]
  exact Finset.sum_congr rfl (fun j _ => by rw [map_mul,rationalAugmentationFunctor_adjoint])

end MatrixAugmentation

section MatrixDiagonal

open CategoryTheory.Idempotents AdditiveAdjoint

set_option backward.isDefEq.respectTransparency false in
theorem rationalMatrixFunctional_augmentation_transpose {Γ : Type} [Group Γ]
    {U V : Karoubi (CoverMatrixCategory Γ)} (b : projectiveDualObj (coverAdjoint Γ) U ⟶ V)
    (x : coverProjectiveRepresentation (projectiveDualObj (coverAdjoint Γ) V))
    (y : coverProjectiveRepresentation (projectiveDualObj (coverAdjoint Γ) U)) :
    rationalGroupRingAugmentation (matrixProjectiveFunctional (MonoidAlgebra ℚ Γ) U y
      (((matrixCoverRepFunctor (G:=Γ)).map (pairingTranspose (coverAdjoint Γ) b)).hom x)) =
    rationalGroupRingAugmentation (matrixProjectiveFunctional (MonoidAlgebra ℚ Γ) V x
      (((matrixCoverRepFunctor (G:=Γ)).map b).hom y)) := by
  let R := MonoidAlgebra ℚ Γ
  let F := matrixProjectiveModuleFunctor R
  have hswap (a c : U.X.ι → R) : matrixCoordinateFunctional a c=star (matrixCoordinateFunctional c a) := by
    change (∑ j : U.X.ι, c j * star (a j)) = star (∑ j : U.X.ι, a j * star (c j))
    rw [star_sum]
    simp only [star_mul,star_star]
  change rationalGroupRingAugmentation (matrixCoordinateFunctional y.val
    (F.map (pairingTranspose (coverAdjoint Γ) b) x).val) =
    rationalGroupRingAugmentation (matrixCoordinateFunctional x.val (F.map b y).val)
  rw [matrixProjectiveMap_val,matrixProjectiveMap_val]
  change rationalGroupRingAugmentation (matrixCoordinateFunctional y.val
    ((matrixLeftModuleFunctor R).map (matrixConjugateTranspose b.f) x.val)) =
    rationalGroupRingAugmentation (matrixCoordinateFunctional x.val ((matrixLeftModuleFunctor R).map b.f y.val))
  let a : U.X.ι → R := y.val
  let c : V.X.ι → R := x.val
  let w := (matrixLeftModuleFunctor R).map (matrixConjugateTranspose b.f) c
  exact (congrArg rationalGroupRingAugmentation (hswap a w)).trans
    ((rationalGroupRingAugmentation_star (matrixCoordinateFunctional w a)).trans
      (congrArg rationalGroupRingAugmentation (matrixCoordinateFunctional_adjoint b.f c a)))

variable {Γ : Type} [Group Γ] {n : ℕ} {M : ClosedOrientedManifold n}
    {f : M.space ⟶ classifyingSpace Γ} (P : MatrixCoverModel M f)

set_option backward.isDefEq.respectTransparency false in
theorem coverVertexDual_coboundary (p : ℕ)
    (x : coverProjectiveRepresentation (projectiveDualObj (coverAdjoint Γ) ((matrixCoverModelExtended P).X p))) :
    groupRingCoboundary (classifyingCoverSingularAction f) p (coverVertexDual P p x) =
      coverVertexDual P (p+1) (((matrixCoverRepFunctor (G:=Γ)).map
        (projectiveAdjoint (coverAdjoint Γ) ((matrixCoverModelExtended P).d (p+1 : ℕ) p))).hom x) := by
  let F := matrixCoverRepFunctor (G:=Γ)
  let U := matrixCoverModelExtended P
  let A := classifyingCoverSingularAction f
  let D := U.d (p+1 : ℕ) p
  let φ := (coverMatrixDualRepIso (U.X p)).hom.hom x
  let y := (F.map (projectiveAdjoint (coverAdjoint Γ) D)).hom x
  have hy : (coverMatrixDualRepIso (U.X (p+1 : ℕ))).hom.hom y=F.map D ≫ φ :=
    ConcreteCategory.congr_hom (coverMatrixDualRepIso_natural D) x
  apply Rep.hom_ext
  apply IntertwiningMap.ext
  apply Finsupp.lhom_ext
  intro s r
  rw [←Finsupp.smul_single_one s r,map_smul,map_smul]
  change r • groupRingCochainValue A (p+1) (groupRingCoboundary A p (coverVertexDual P p x)) s =
    r • groupRingCochainValue A (p+1) (coverVertexDual P (p+1) y) s
  rw [groupRingCochainValue_coboundary]
  congr 1
  change ∑ i : Fin (p+2), (-1:ℚ)^i.val • φ.hom (coverVertexValue P p ((classifyingCoverSingular f).δ i s)) =
    ((coverMatrixDualRepIso (U.X (p+1 : ℕ))).hom.hom y).hom (coverVertexValue P (p+1) s)
  rw [hy]
  change _ = φ.hom ((F.map D).hom (coverVertexValue P (p+1) s))
  rw [coverVertexValue_boundary]
  simp only [map_sum,map_smul]

set_option backward.isDefEq.respectTransparency false in
theorem coverMatrixDiagonal_augmentation_cup (p q : ℕ) (h : p+q=n)
    (x : coverProjectiveRepresentation (projectiveDualObj (coverAdjoint Γ) ((matrixCoverModelExtended P).X p)))
    (y : coverProjectiveRepresentation (projectiveDualObj (coverAdjoint Γ) ((matrixCoverModelExtended P).X q))) :
    rationalGroupRingAugmentation (matrixProjectiveFunctional (MonoidAlgebra ℚ Γ) ((matrixCoverModelExtended P).X q) y
      (((matrixCoverRepFunctor (G:=Γ)).map ((coverMatrixDiagonal P) ⟨(p,q),by omega⟩)).hom x)) =
      simplicialFreeEval (simplicialCup
        (augmentedCochainValues (classifyingCoverSingularFreeOrbit f) p (coverVertexDual P p x))
        (augmentedCochainValues (classifyingCoverSingularFreeOrbit f) q (coverVertexDual P q y)))
          (cast (congrArg (freeSimplicialChain (TopCat.toSSet.obj M.space)) h.symm) M.fundamentalFreeCycle) := by
  subst n
  let T := classifyingCoverSingularFreeOrbit f
  let A := classifyingCoverSingularAction f
  let d := coverAdjoint Γ
  let e := coverExtendedRepDegreeIso P q
  let w := orbitAlexanderWhitneyComponent T p q (p+q) rfl M.fundamentalFreeCycle
  let t := diagonalOrbitToPairing A d (matrixCoverEquivariantPath P) p q w
  have ht : (coverMatrixDiagonal P) ⟨(p,q),by omega⟩ = t :=
    projectiveDiagonalComponent_nat A d (matrixCoverEquivariantPath P) T p q _ rfl M.fundamentalFreeCycle
  rw [ht]
  rw [←groupRingCap_augmentation_cup T p q (coverVertexDual P p x) (coverVertexDual P q y)]
  have hy := congrArg e.inv.hom (coverOrbitPairing_cap_formula P p q w x)
  change e.inv.hom (e.hom.hom (((matrixCoverRepFunctor (G:=Γ)).map t).hom x)) =
    e.inv.hom ((P.equivalence.inv.f q).hom (groupRingOrbitCap A p q (coverVertexDual P p x) w)) at hy
  rw [Rep.inv_hom_apply] at hy
  rw [hy]
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem coverMatrixDiagonal_augmentation_fundamental_pairing (p q : ℕ) (h : p+q=n)
    (x : coverProjectiveRepresentation (projectiveDualObj (coverAdjoint Γ) ((matrixCoverModelExtended P).X p)))
    (y : coverProjectiveRepresentation (projectiveDualObj (coverAdjoint Γ) ((matrixCoverModelExtended P).X q)))
    (hx : simplicialCoboundary (augmentedCochainValues (classifyingCoverSingularFreeOrbit f) p (coverVertexDual P p x))=0)
    (hy : simplicialCoboundary (augmentedCochainValues (classifyingCoverSingularFreeOrbit f) q (coverVertexDual P q y))=0) :
    rationalGroupRingAugmentation (matrixProjectiveFunctional (MonoidAlgebra ℚ Γ) ((matrixCoverModelExtended P).X q) y
      (((matrixCoverRepFunctor (G:=Γ)).map ((coverMatrixDiagonal P) ⟨(p,q),by omega⟩)).hom x)) =
      rationalCupProduct M.space p q n h
        (rationalCohomologyClass M.space p (augmentedCoverCocycle f p (coverVertexDual P p x) hx))
        (rationalCohomologyClass M.space q (augmentedCoverCocycle f q (coverVertexDual P q y) hy))
        M.rationalFundamentalClass := by
  subst n
  rw [coverMatrixDiagonal_augmentation_cup P p q rfl]
  let S := TopCat.toSSet.obj M.space
  let T := classifyingCoverSingularFreeOrbit f
  let a := augmentedCoverCocycle f p (coverVertexDual P p x) hx
  let b := augmentedCoverCocycle f q (coverVertexDual P q y) hy
  have ha : simplicialCochainValues S p a.val = augmentedCochainValues T p (coverVertexDual P p x) :=
    simplicialCochainValues_ofValues S p _
  have hb : simplicialCochainValues S q b.val = augmentedCochainValues T q (coverVertexDual P q y) :=
    simplicialCochainValues_ofValues S q _
  have hc : simplicialCochainValues S (p+q) (rationalCupCochainsAt M.space p q (p+q) rfl a.val b.val) =
      simplicialCup (augmentedCochainValues T p (coverVertexDual P p x))
        (augmentedCochainValues T q (coverVertexDual P q y)) := by
    change simplicialCochainValues S (p+q) (simplicialCochainOfValues S (p+q) _) = _
    rw [simplicialCochainValues_ofValues]
    change simplicialCup (simplicialCochainValues S p a.val) (simplicialCochainValues S q b.val) = _
    rw [ha,hb]
  rw [←hc,simplicialFreeEval_of_values]
  let z := rationalHomologyRepresentative M.space (p+q) M.rationalFundamentalClass
  have hz : freeToSimpChain S (p+q) M.fundamentalFreeCycle = z.val :=
    ConcreteCategory.congr_hom (simpChainFreeIso S (p+q)).hom_inv_id z.val
  have he := rationalCohomologyClass_eval_homologyClass M.space (p+q)
    (rationalCupCocyclesAt M.space p q (p+q) rfl a b) z
  rw [←rationalCupProduct_classes,rationalHomologyClass_representative] at he
  exact (congrArg (fun c : (rationalSingularChains M.space).X (p+q) =>
    rationalCupCochainsAt M.space p q (p+q) rfl a.val b.val c) hz).trans he.symm

end MatrixDiagonal

section MiddlePairing

open CategoryTheory.Idempotents AdditiveAdjoint

variable {Γ : Type} [Group Γ] {k : ℕ} {M : ClosedOrientedManifold (4*k)}
    {f : M.space ⟶ classifyingSpace Γ} (P : MatrixCoverModel M f)

set_option backward.isDefEq.respectTransparency false in
theorem actualCoverSymmetricStructure_augmentation_intersection
    (x y : coverProjectiveRepresentation (projectiveDualObj (coverAdjoint Γ) ((matrixCoverModelExtended P).X (2*k : ℕ))))
    (hx : simplicialCoboundary (augmentedCochainValues (classifyingCoverSingularFreeOrbit f) (2*k) (coverVertexDual P (2*k) x))=0)
    (hy : simplicialCoboundary (augmentedCochainValues (classifyingCoverSingularFreeOrbit f) (2*k) (coverVertexDual P (2*k) y))=0) :
    rationalGroupRingAugmentation (matrixProjectiveFunctional (MonoidAlgebra ℚ Γ) ((matrixCoverModelExtended P).X (2*k : ℕ)) y
      (((matrixCoverRepFunctor (G:=Γ)).map ((actualCoverSymmetricStructure P).leading ⟨((2*k:ℕ),(2*k:ℕ)),by push_cast; omega⟩)).hom x)) =
    rationalIntersectionForm M (2*k) (by omega)
      (rationalCohomologyClass M.space (2*k) (augmentedCoverCocycle f (2*k) (coverVertexDual P (2*k) x) hx))
      (rationalCohomologyClass M.space (2*k) (augmentedCoverCocycle f (2*k) (coverVertexDual P (2*k) y) hy)) := by
  let d := coverAdjoint Γ
  let X := matrixCoverModelExtended P
  let F := matrixProjectiveModuleFunctor (MonoidAlgebra ℚ Γ)
  let t : GradingIndex (↑(4*k : ℕ)) := ⟨((2*k:ℕ),(2*k:ℕ)),by push_cast; omega⟩
  let D := coverMatrixDiagonal P
  let E := (actualCoverSymmetricStructure P).leading
  let e (b : projectiveDualObj d (X.X (2*k : ℕ)) ⟶ X.X (2*k : ℕ)) :=
    rationalGroupRingAugmentation (matrixProjectiveFunctional (MonoidAlgebra ℚ Γ) (X.X (2*k : ℕ)) y (F.map b x))
  have hE : E t + E t = D t + pairingTranspose d (D t) := by
    have he := congrFun (halfPairing_double d coverUniqueHalf X (↑(4*k : ℕ)) (D+gradedTranspose d X _ D)) t
    change E t + E t = D t + orientationSign ((↑(2*k : ℕ) : ℤ) * ↑(2*k : ℕ)) • pairingTranspose d (D t) at he
    have hs : Even ((↑(2*k : ℕ) : ℤ) * ↑(2*k : ℕ)) := ⟨2*(k:ℤ)*k,by push_cast; ring⟩
    rw [orientationSign_even _ hs,one_zsmul] at he
    exact he
  have he' (a b : projectiveDualObj d (X.X (2*k : ℕ)) ⟶ X.X (2*k : ℕ)) : e (a+b)=e a+e b := by
    simp only [e,Functor.map_add,ModuleCat.hom_add,LinearMap.add_apply,map_add]
  have hpair := congrArg e hE
  rw [he',he'] at hpair
  let a := rationalCohomologyClass M.space (2*k) (augmentedCoverCocycle f (2*k) (coverVertexDual P (2*k) x) hx)
  let b := rationalCohomologyClass M.space (2*k) (augmentedCoverCocycle f (2*k) (coverVertexDual P (2*k) y) hy)
  have hxy : e (D t) = rationalIntersectionForm M (2*k) (by omega) a b :=
    coverMatrixDiagonal_augmentation_fundamental_pairing P (2*k) (2*k) (by omega) x y hx hy
  have hyx : e (pairingTranspose d (D t)) = rationalIntersectionForm M (2*k) (by omega) b a :=
    (rationalMatrixFunctional_augmentation_transpose (D t) x y).trans
      (coverMatrixDiagonal_augmentation_fundamental_pairing P (2*k) (2*k) (by omega) y x hy hx)
  rw [hxy,hyx,(rationalIntersectionForm_symmetric M).eq b a] at hpair
  change e (E t)=rationalIntersectionForm M (2*k) (by omega) a b
  linear_combination (1/2 : ℚ) * hpair

end MiddlePairing

section CoefficientChange

variable {Γ : Type} [Group Γ]

theorem rationalComplexGroupRingAugmentation_comp :
    (groupRingAugmentation (G:=Γ)).toRingHom.comp (rationalGroupRingComplexification Γ) =
      (Rat.castHom ℂ).comp (rationalGroupRingAugmentation (G:=Γ)).toRingHom := by
  apply RingHom.ext
  intro a
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simpa only [map_add] using congrArg₂ (·+·) ha hb
  | single g a =>
    simp only [RingHom.comp_apply,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,
      rationalGroupRingComplexification,MonoidAlgebra.mapRingHom_single,
      groupRingAugmentation_single,rationalGroupRingAugmentation_single]

theorem rationalComplexSignature_augmentation {n : ℕ} (M : ClosedOrientedManifold n)
    (f : M.space ⟶ classifyingSpace Γ) :
    rationalProjectiveRingLMap (groupRingAugmentation (G:=Γ)).toRingHom groupRingAugmentation_star n
      (rationalComplexSymmetricSignature M f) =
    rationalProjectiveRingLMap (Rat.castHom ℂ) (fun a => by simp) n
      (rationalProjectiveRingLMap (rationalGroupRingAugmentation (G:=Γ)).toRingHom
        rationalAugmentationFunctor_adjoint n ((1:ℚ) ⊗ₜ[ℤ] actualSymmetricSignature M f)) := by
  unfold rationalComplexSymmetricSignature complexSymmetricSignature
  let x : rationalProjectiveRingL (MonoidAlgebra ℚ Γ) n :=
    (1:ℚ) ⊗ₜ[ℤ] actualSymmetricSignature M f
  change ((rationalProjectiveRingLMap (groupRingAugmentation (G:=Γ)).toRingHom groupRingAugmentation_star n).comp
    (rationalProjectiveRingLMap (rationalGroupRingComplexification Γ)
      rationalGroupRingComplexification_star n)) x = _
  change _ = ((rationalProjectiveRingLMap (Rat.castHom ℂ) (fun a => by simp) n).comp
    (rationalProjectiveRingLMap (rationalGroupRingAugmentation (G:=Γ)).toRingHom
      rationalAugmentationFunctor_adjoint n)) x
  rw [←rationalProjectiveRingLMap_comp,←rationalProjectiveRingLMap_comp]
  exact congrArg (fun m : rationalProjectiveRingL (MonoidAlgebra ℚ Γ) n →ₗ[ℤ]
    rationalProjectiveRingL ℂ n => m x)
    (rationalProjectiveRingLMap_congr rationalComplexGroupRingAugmentation_comp _ _ n)

end CoefficientChange

end Novikov
