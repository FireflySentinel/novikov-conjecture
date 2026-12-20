module

public import Novikov.SingularHomotopy

@[expose] public section

noncomputable section

open CategoryTheory Opposite ShortComplex
open scoped Simplicial

namespace Novikov

universe u

variable {X Y : TopCat.{u}}

attribute [local implicit_reducible] HomologicalComplex.shortComplexFunctor ShortComplex.moduleCatLeftHomologyData

def rationalCocyclePullback (f : X ⟶ Y) (n : ℕ) : rationalCocycle Y n →ₗ[ℚ] rationalCocycle X n :=
  shortComplexCycleMap ((HomologicalComplex.shortComplexFunctor' (ModuleCat.{u} ℚ) (.up ℕ) (n-1) n (n+1)).map
    (rationalCochainPullback f))

set_option backward.isDefEq.respectTransparency false in
lemma rationalCohomologyClass_pullback (f : X ⟶ Y) (n : ℕ) (c : rationalCocycle Y n) :
    rationalCohomologyClass X n (rationalCocyclePullback f n c) =
      rationalCohomologyMap f n (rationalCohomologyClass Y n c) := by
  let e := HomologicalComplex.natIsoSc' (ModuleCat.{u} ℚ) (.up ℕ) (n-1) n (n+1) (by cases n <;> simp) (by simp)
  let K := rationalCochainComplex X
  let L := rationalCochainComplex Y
  let F := rationalCochainPullback f
  let Q := HomologicalComplex.shortComplexFunctor' (ModuleCat.{u} ℚ) (.up ℕ) (n-1) n (n+1)
  change rationalCohomologyEquiv X n (ShortComplex.homologyMap (e.inv.app K)
      (shortComplexHomologyClass (Q.obj K) (shortComplexCycleMap (Q.map F) c))) =
    rationalCohomologyMap f n (rationalCohomologyEquiv Y n (ShortComplex.homologyMap (e.inv.app L)
      (shortComplexHomologyClass (Q.obj L) c)))
  rw [←shortComplexHomologyClass_natural,←CategoryTheory.comp_apply,←ShortComplex.homologyMap_comp]
  rw [e.inv.naturality F,ShortComplex.homologyMap_comp,CategoryTheory.comp_apply]
  exact rationalCohomologyEquiv_natural f n _

set_option backward.isDefEq.respectTransparency false in
lemma simplicialCochainValues_pullback (f : X ⟶ Y) (n : ℕ) (c : (rationalCochainComplex Y).X n) :
    simplicialCochainValues (TopCat.toSSet.obj X) n ((rationalCochainPullback f).f n c) =
      fun x => simplicialCochainValues (TopCat.toSSet.obj Y) n c ((TopCat.toSSet.map f).app _ x) := by
  funext x
  let S := TopCat.toSSet.obj X
  let T := TopCat.toSSet.obj Y
  let g := TopCat.toSSet.map f
  have h := ConcreteCategory.congr_hom (SSet.ι_chainComplexMap_f S T g rationalCoefficient.{u} x) (ULift.up 1)
  change (SSet.chainComplexMap g rationalCoefficient.{u}).f n (S.ιChainComplex x (R := rationalCoefficient.{u}) (ULift.up 1)) =
    T.ιChainComplex (g.app _ x) (R := rationalCoefficient.{u}) (ULift.up 1) at h
  exact congrArg c h

lemma simplexRestriction_map {S T : SSet.{u}} (f : S ⟶ T) (a l n : ℕ) (h : a+l≤n) (x : S _⦋n⦌) :
    f.app _ (simplexRestriction S a l n h x) = simplexRestriction T a l n h (f.app _ x) := by
  exact ConcreteCategory.congr_hom (f.naturality (simplexInterval a l n h).op) x

set_option backward.isDefEq.respectTransparency false in
lemma rationalCupCocycle_pullback (f : X ⟶ Y) (p q r : ℕ) (h : p+q=r)
    (a : rationalCocycle Y p) (b : rationalCocycle Y q) :
    rationalCocyclePullback f r (rationalCupCocyclesAt Y p q r h a b) =
      rationalCupCocyclesAt X p q r h (rationalCocyclePullback f p a) (rationalCocyclePullback f q b) := by
  apply Subtype.ext
  apply simplicialCochainValues_injective (TopCat.toSSet.obj X) r
  change simplicialCochainValues _ r ((rationalCochainPullback f).f r (rationalCupCochainsAt Y p q r h a.1 b.1)) =
    simplicialCochainValues _ r (rationalCupCochainsAt X p q r h ((rationalCochainPullback f).f p a.1)
      ((rationalCochainPullback f).f q b.1))
  rw [simplicialCochainValues_pullback]
  unfold rationalCupCochainsAt
  simp only [simplicialCochainValues_ofValues]
  funext x
  rw [congrFun (simplicialCochainValues_pullback f p a.1) (simplexRestriction (TopCat.toSSet.obj X) 0 p r (by omega) x),
    congrFun (simplicialCochainValues_pullback f q b.1) (simplexRestriction (TopCat.toSSet.obj X) p q r (by omega) x),
    simplexRestriction_map,simplexRestriction_map]

theorem rationalCupProduct_pullback (f : X ⟶ Y) (p q r : ℕ) (h : p+q=r)
    (a : rationalCohomology Y p) (b : rationalCohomology Y q) :
    rationalCohomologyMap f r (rationalCupProduct Y p q r h a b) =
      rationalCupProduct X p q r h (rationalCohomologyMap f p a) (rationalCohomologyMap f q b) := by
  obtain ⟨a,rfl⟩ := rationalCohomologyClass_surjective Y p a
  obtain ⟨b,rfl⟩ := rationalCohomologyClass_surjective Y q b
  rw [rationalCupProduct_classes,←rationalCohomologyClass_pullback,←rationalCohomologyClass_pullback,
    ←rationalCohomologyClass_pullback,rationalCupCocycle_pullback,rationalCupProduct_classes]

theorem cupCharacteristicNumber_factor {d p q : ℕ} {G H : Type u} [Group G] [Group H]
    (M : ClosedOrientedManifold.{u} d) (f : M.space ⟶ classifyingSpace H)
    (ϕ : H →* G) (h : p+q=d) (x : rationalCohomology (classifyingSpace G) p) (c : rationalCohomology M.space q) :
    cupCharacteristicNumber M (f ≫ classifyingSpaceMap ϕ) p q h x c =
      cupCharacteristicNumber M f p q h (rationalCohomologyMap (classifyingSpaceMap ϕ) p x) c := by
  have hmap : rationalCohomologyMap (f ≫ classifyingSpaceMap ϕ) p x =
      rationalCohomologyMap f p (rationalCohomologyMap (classifyingSpaceMap ϕ) p x) := by
    ext z
    simp [rationalCohomologyMap_apply,rationalHomologyMap_comp]
  rw [cupCharacteristicNumber,cupCharacteristicNumber,hmap]

set_option backward.isDefEq.respectTransparency false in
lemma rationalCupCocyclesAt_add_left (X : TopCat.{u}) (p q r : ℕ) (h : p+q=r)
    (a b : rationalCocycle X p) (c : rationalCocycle X q) :
    rationalCupCocyclesAt X p q r h (a+b) c =
      rationalCupCocyclesAt X p q r h a c + rationalCupCocyclesAt X p q r h b c := by
  apply Subtype.ext
  apply simplicialCochainValues_injective (TopCat.toSSet.obj X) r
  change simplicialCochainValues _ r (simplicialCochainOfValues _ r _) =
    (fun x => simplicialCochainValues _ r (simplicialCochainOfValues _ r _) x +
      simplicialCochainValues _ r (simplicialCochainOfValues _ r _) x)
  simp only [simplicialCochainValues_ofValues]
  funext x
  exact add_mul _ _ _

set_option backward.isDefEq.respectTransparency false in
lemma rationalCupCocyclesAt_add_right (X : TopCat.{u}) (p q r : ℕ) (h : p+q=r)
    (a : rationalCocycle X p) (b c : rationalCocycle X q) :
    rationalCupCocyclesAt X p q r h a (b+c) =
      rationalCupCocyclesAt X p q r h a b + rationalCupCocyclesAt X p q r h a c := by
  apply Subtype.ext
  apply simplicialCochainValues_injective (TopCat.toSSet.obj X) r
  change simplicialCochainValues _ r (simplicialCochainOfValues _ r _) =
    (fun x => simplicialCochainValues _ r (simplicialCochainOfValues _ r _) x +
      simplicialCochainValues _ r (simplicialCochainOfValues _ r _) x)
  simp only [simplicialCochainValues_ofValues]
  funext x
  exact mul_add _ _ _

set_option backward.isDefEq.respectTransparency false in
lemma rationalCupCocyclesAt_smul_left (X : TopCat.{u}) (p q r : ℕ) (h : p+q=r)
    (a : rationalCocycle X p) (b : rationalCocycle X q) (t : ℚ) :
    rationalCupCocyclesAt X p q r h (t • a) b = t • rationalCupCocyclesAt X p q r h a b := by
  apply Subtype.ext
  apply simplicialCochainValues_injective (TopCat.toSSet.obj X) r
  change simplicialCochainValues _ r (simplicialCochainOfValues _ r _) =
    (fun x => t * simplicialCochainValues _ r (simplicialCochainOfValues _ r _) x)
  simp only [simplicialCochainValues_ofValues]
  funext x
  exact mul_assoc _ _ _

set_option backward.isDefEq.respectTransparency false in
lemma rationalCupCocyclesAt_smul_right (X : TopCat.{u}) (p q r : ℕ) (h : p+q=r)
    (a : rationalCocycle X p) (b : rationalCocycle X q) (t : ℚ) :
    rationalCupCocyclesAt X p q r h a (t • b) = t • rationalCupCocyclesAt X p q r h a b := by
  apply Subtype.ext
  apply simplicialCochainValues_injective (TopCat.toSSet.obj X) r
  change simplicialCochainValues _ r (simplicialCochainOfValues _ r _) =
    (fun x => t * simplicialCochainValues _ r (simplicialCochainOfValues _ r _) x)
  simp only [simplicialCochainValues_ofValues]
  funext x
  exact mul_left_comm _ _ _

lemma rationalCupProduct_add_left (X : TopCat.{u}) (p q r : ℕ) (h : p+q=r)
    (a b : rationalCohomology X p) (c : rationalCohomology X q) :
    rationalCupProduct X p q r h (a+b) c = rationalCupProduct X p q r h a c + rationalCupProduct X p q r h b c := by
  obtain ⟨a,rfl⟩ := rationalCohomologyClass_surjective X p a
  obtain ⟨b,rfl⟩ := rationalCohomologyClass_surjective X p b
  obtain ⟨c,rfl⟩ := rationalCohomologyClass_surjective X q c
  rw [←map_add,rationalCupProduct_classes,rationalCupCocyclesAt_add_left,map_add,rationalCupProduct_classes,rationalCupProduct_classes]

lemma rationalCupProduct_add_right (X : TopCat.{u}) (p q r : ℕ) (h : p+q=r)
    (a : rationalCohomology X p) (b c : rationalCohomology X q) :
    rationalCupProduct X p q r h a (b+c) = rationalCupProduct X p q r h a b + rationalCupProduct X p q r h a c := by
  obtain ⟨a,rfl⟩ := rationalCohomologyClass_surjective X p a
  obtain ⟨b,rfl⟩ := rationalCohomologyClass_surjective X q b
  obtain ⟨c,rfl⟩ := rationalCohomologyClass_surjective X q c
  rw [←map_add,rationalCupProduct_classes,rationalCupCocyclesAt_add_right,map_add,rationalCupProduct_classes,rationalCupProduct_classes]

lemma rationalCupProduct_smul_left (X : TopCat.{u}) (p q r : ℕ) (h : p+q=r)
    (a : rationalCohomology X p) (b : rationalCohomology X q) (t : ℚ) :
    rationalCupProduct X p q r h (t • a) b = t • rationalCupProduct X p q r h a b := by
  obtain ⟨a,rfl⟩ := rationalCohomologyClass_surjective X p a
  obtain ⟨b,rfl⟩ := rationalCohomologyClass_surjective X q b
  rw [←map_smul,rationalCupProduct_classes,rationalCupCocyclesAt_smul_left,map_smul,rationalCupProduct_classes]

lemma rationalCupProduct_smul_right (X : TopCat.{u}) (p q r : ℕ) (h : p+q=r)
    (a : rationalCohomology X p) (b : rationalCohomology X q) (t : ℚ) :
    rationalCupProduct X p q r h a (t • b) = t • rationalCupProduct X p q r h a b := by
  obtain ⟨a,rfl⟩ := rationalCohomologyClass_surjective X p a
  obtain ⟨b,rfl⟩ := rationalCohomologyClass_surjective X q b
  rw [←map_smul,rationalCupProduct_classes,rationalCupCocyclesAt_smul_right,map_smul,rationalCupProduct_classes]

def rationalCupBilinear (X : TopCat.{u}) (p q r : ℕ) (h : p+q=r) :
    rationalCohomology X p →ₗ[ℚ] rationalCohomology X q →ₗ[ℚ] rationalCohomology X r where
  toFun a :=
    { toFun := rationalCupProduct X p q r h a
      map_add' := rationalCupProduct_add_right X p q r h a
      map_smul' := fun t b => rationalCupProduct_smul_right X p q r h a b t }
  map_add' a b := by apply LinearMap.ext; intro c; exact rationalCupProduct_add_left X p q r h a b c
  map_smul' t a := by apply LinearMap.ext; intro c; exact rationalCupProduct_smul_left X p q r h a c t

def rationalIntersectionForm {d : ℕ} (M : ClosedOrientedManifold.{u} d) (m : ℕ) (h : m+m=d) :
    LinearMap.BilinForm ℚ (rationalCohomology M.space m) where
  toFun a := (Module.Dual.eval ℚ (rationalHomology M.space d) M.rationalFundamentalClass).comp (rationalCupBilinear M.space m m d h a)
  map_add' a b := by ext c; exact congrArg (fun ψ => ψ M.rationalFundamentalClass) (rationalCupProduct_add_left _ _ _ _ h a b c)
  map_smul' t a := by ext c; exact congrArg (fun ψ => ψ M.rationalFundamentalClass) (rationalCupProduct_smul_left _ _ _ _ h a c t)

theorem rationalIntersectionForm_homotopyEquiv {d m : ℕ} (M M' : ClosedOrientedManifold.{u} d)
    (h : m+m=d) (ψ : ContinuousMap.HomotopyEquiv M'.space M.space) (hψ : OrientationPreserving M M' ψ)
    (a b : rationalCohomology M.space m) :
    rationalIntersectionForm M' m h (rationalCohomologyEquivOfHomotopy ψ m a) (rationalCohomologyEquivOfHomotopy ψ m b) =
      rationalIntersectionForm M m h a b := by
  simp only [rationalCohomologyEquivOfHomotopy_apply]
  change rationalCupProduct M'.space m m d h (rationalCohomologyMap (TopCat.ofHom ψ.toFun) m a)
      (rationalCohomologyMap (TopCat.ofHom ψ.toFun) m b) M'.rationalFundamentalClass =
    rationalCupProduct M.space m m d h a b M.rationalFundamentalClass
  rw [←rationalCupProduct_pullback,rationalCohomologyMap_apply,M.orientationPreserving_rational M' ψ hψ]

lemma simplexInterval_comp_interval (a b l m n : ℕ) (h₁ : b+l≤m) (h₂ : a+m≤n) :
    simplexInterval b l m h₁ ≫ simplexInterval a m n h₂ = simplexInterval (a+b) l n (by omega) := by
  apply ConcreteCategory.hom_ext _ _
  intro i
  apply Fin.ext
  change a + (b+i.val) = (a+b)+i.val
  omega

lemma simplexRestriction_comp_interval (S : SSet.{u}) (a b l m n : ℕ) (h₁ : b+l≤m) (h₂ : a+m≤n) (x : S _⦋n⦌) :
    simplexRestriction S b l m h₁ (simplexRestriction S a m n h₂ x) =
      simplexRestriction S (a+b) l n (by omega) x := by
  unfold simplexRestriction
  rw [←CategoryTheory.comp_apply,←Functor.map_comp,←op_comp,simplexInterval_comp_interval]

set_option backward.isDefEq.respectTransparency false in
lemma rationalCupCocyclesAt_assoc (X : TopCat.{u}) (p q r : ℕ)
    (a : rationalCocycle X p) (b : rationalCocycle X q) (c : rationalCocycle X r) :
    rationalCupCocyclesAt X (p+q) r (p+q+r) rfl (rationalCupCocyclesAt X p q (p+q) rfl a b) c =
      rationalCupCocyclesAt X p (q+r) (p+q+r) (by omega) a (rationalCupCocyclesAt X q r (q+r) rfl b c) := by
  apply Subtype.ext
  apply simplicialCochainValues_injective (TopCat.toSSet.obj X) (p+q+r)
  change simplicialCochainValues _ _ (simplicialCochainOfValues _ _ _) =
    simplicialCochainValues _ _ (simplicialCochainOfValues _ _ _)
  simp only [simplicialCochainValues_ofValues,rationalCupCocyclesAt,rationalCupCochainsAt]
  simp only [simplexRestriction_comp_interval,zero_add,add_zero]
  funext x
  exact mul_assoc _ _ _

theorem rationalCupProduct_assoc (X : TopCat.{u}) (p q r : ℕ)
    (a : rationalCohomology X p) (b : rationalCohomology X q) (c : rationalCohomology X r) :
    rationalCupProduct X (p+q) r (p+q+r) rfl (rationalCupProduct X p q (p+q) rfl a b) c =
      rationalCupProduct X p (q+r) (p+q+r) (by omega) a (rationalCupProduct X q r (q+r) rfl b c) := by
  obtain ⟨a,rfl⟩ := rationalCohomologyClass_surjective X p a
  obtain ⟨b,rfl⟩ := rationalCohomologyClass_surjective X q b
  obtain ⟨c,rfl⟩ := rationalCohomologyClass_surjective X r c
  rw [rationalCupProduct_classes,rationalCupProduct_classes,rationalCupProduct_classes,rationalCupProduct_classes,
    rationalCupCocyclesAt_assoc]

set_option backward.isDefEq.respectTransparency false in
theorem rationalCupProduct_unit_left (X : TopCat.{u}) (p : ℕ) (a : rationalCohomology X p) :
    rationalCupProduct X 0 p p (by omega) (rationalCohomologyUnit X) a = a := by
  obtain ⟨c,rfl⟩ := rationalCohomologyClass_surjective X p a
  rw [rationalCohomologyUnit,rationalCupProduct_classes]
  congr 1
  apply Subtype.ext
  let S := TopCat.toSSet.obj X
  apply simplicialCochainValues_injective S p
  change simplicialCochainValues S p (simplicialCochainOfValues S p
    (fun x => simplicialCochainValues S 0 (simplicialCochainOfValues S 0 (fun _ => 1))
        (simplexRestriction S 0 0 p (by omega) x) *
      simplicialCochainValues S p c.1 (simplexRestriction S 0 p p (by omega) x))) = simplicialCochainValues S p c.1
  rw [simplicialCochainValues_ofValues,simplicialCochainValues_ofValues]
  funext x
  simp [simplexRestriction,simplexInterval_id]

end Novikov
