module

public import Novikov.SplitProjectiveComplex
public import Novikov.SurgeryDualHomotopy
public import Mathlib.RepresentationTheory.Maschke
public import Mathlib.LinearAlgebra.Matrix.ToLin

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive Matrix
open scoped Classical Matrix

namespace Novikov

universe u

variable {R : Type u} [Ring R] [StarRing R]

def singleObjMatrixLinearMap {X Y : Mat_ (SingleObj R)} (f : X ⟶ Y) : (X.ι → R) →ₗ[R] Y.ι → R :=
  Matrix.toLinearMapRight' (fun i j => star (f i j : R))

theorem singleObjMatrixLinearMap_injective {X Y : Mat_ (SingleObj R)} :
    Function.Injective (singleObjMatrixLinearMap (X := X) (Y := Y)) := by
  intro f g h
  have hh : (fun i j => star (f i j : R)) = (fun i j => star (g i j : R)) :=
    Matrix.toLinearMapRight'.injective h
  apply Mat_.hom_ext
  intro i j
  exact star_injective (congrFun (congrFun hh i) j)

theorem singleObjMatrixLinearMap_surjective {X Y : Mat_ (SingleObj R)} :
    Function.Surjective (singleObjMatrixLinearMap (X := X) (Y := Y)) := by
  intro f
  let m := Matrix.toLinearMapRight'.symm f
  refine ⟨fun i j => star (m i j),?_⟩
  change Matrix.toLinearMapRight' (fun i j => star (star (m i j))) = f
  have hm : (fun i j => star (star (m i j))) = m := by
    funext i j
    exact star_star _
  rw [hm]
  exact Matrix.toLinearMapRight'.apply_symm_apply f

theorem singleObjMatrixLinearMap_comp {X Y Z : Mat_ (SingleObj R)} (f : X ⟶ Y) (g : Y ⟶ Z) :
    singleObjMatrixLinearMap (f≫g) = (singleObjMatrixLinearMap g).comp (singleObjMatrixLinearMap f) := by
  let a : Matrix X.ι Y.ι R := fun i j => star (f i j : R)
  let b : Matrix Y.ι Z.ι R := fun i j => star (g i j : R)
  have h : (fun i j => star ((f≫g) i j : R)) = a*b := by
    ext i j
    change star (∑ k : Y.ι, g k j*f i k) = ∑ k : Y.ι, star (f i k : R)*star (g k j : R)
    rw [star_sum]
    apply Finset.sum_congr rfl
    exact fun _ _ => star_mul _ _
  exact (congrArg Matrix.toLinearMapRight' h).trans (Matrix.toLinearMapRight'_mul a b)

variable [IsSemisimpleRing R]

omit [StarRing R] in
theorem semisimpleLinearMap_split {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (f : M →ₗ[R] N) : ∃ g : N →ₗ[R] M, f.comp (g.comp f) = f := by
  obtain ⟨a,ha⟩ := IsSemisimpleModule.extension_property (LinearMap.range f).subtype
    (LinearMap.range f).subtype_injective LinearMap.id
  obtain ⟨b,hb⟩ := IsSemisimpleModule.lifting_property f.rangeRestrict
    f.surjective_rangeRestrict LinearMap.id
  refine ⟨b.comp a,?_⟩
  ext x
  have hx : a (f x) = f.rangeRestrict x := DFunLike.congr_fun ha (f.rangeRestrict x)
  change f (b (a (f x)))=f x
  rw [hx]
  exact congrArg Subtype.val (DFunLike.congr_fun hb (f.rangeRestrict x))

theorem semisimpleMatMorphism_split {X Y : Mat_ (SingleObj R)} (f : X ⟶ Y) :
    ∃ g : Y ⟶ X, f≫g≫f=f := by
  obtain ⟨m,hm⟩ := semisimpleLinearMap_split (singleObjMatrixLinearMap f)
  obtain ⟨g,hg⟩ := singleObjMatrixLinearMap_surjective (X := Y) m
  refine ⟨g,singleObjMatrixLinearMap_injective ?_⟩
  rw [singleObjMatrixLinearMap_comp,singleObjMatrixLinearMap_comp,hg,LinearMap.comp_assoc,hm]

theorem semisimpleProjectiveMorphism_split {X Y : Karoubi (Mat_ (SingleObj R))} (f : X ⟶ Y) :
    ∃ g : Y ⟶ X, f≫g≫f=f := by
  obtain ⟨g,hg⟩ := semisimpleMatMorphism_split f.f
  let z : Y ⟶ X := ⟨Y.p≫g≫X.p,by
    simp only [Category.assoc,← Category.assoc Y.p Y.p,Y.idem, X.idem]⟩
  refine ⟨z,?_⟩
  apply Karoubi.hom_ext
  change f.f ≫ (Y.p ≫ g ≫ X.p) ≫ f.f = f.f
  simp only [Category.assoc]
  rw [← Category.assoc f.f Y.p,Karoubi.comp_p,Karoubi.p_comp,hg]

def semisimpleProjectiveDifferentialSplittings (X : AdditiveAdjoint.ProjectiveChain (C := Mat_ (SingleObj R))) :
    DifferentialSplittings X where
  inverse i j := Classical.choose (semisimpleProjectiveMorphism_split (X.d i j))
  inner i j := Classical.choose_spec (semisimpleProjectiveMorphism_split (X.d i j))

theorem semisimpleProjectiveChain_split (X : AdditiveAdjoint.ProjectiveChain (C := Mat_ (SingleObj R))) :
    ∃ H : AdditiveAdjoint.ProjectiveChain (C := Mat_ (SingleObj R)),
      (∀ i j, H.d i j = 0) ∧ Nonempty (HomotopyEquiv X H) :=
  ⟨_,fun _ _ => rfl,⟨(semisimpleProjectiveDifferentialSplittings X).homologyChainEquiv⟩⟩

theorem finiteGroupProjectiveChain_split {G : Type u} [Group G] [Finite G]
    (X : AdditiveAdjoint.ProjectiveChain (C := Mat_ (SingleObj (MonoidAlgebra ℂ G)))) :
    ∃ H : AdditiveAdjoint.ProjectiveChain (C := Mat_ (SingleObj (MonoidAlgebra ℂ G))),
      (∀ i j, H.d i j = 0) ∧ Nonempty (HomotopyEquiv X H) := by
  let : NeZero (Nat.card G : ℂ) := ⟨by exact_mod_cast (Nat.card_pos (α := G)).ne'⟩
  exact semisimpleProjectiveChain_split X

namespace AdditiveAdjoint

variable {C : Type u} [Category C] [Preadditive C] (d : AdditiveAdjoint C)

theorem pushSymmetricStructure_chainMap {X Y : ProjectiveChain (C := C)} {n : ℤ}
    (f : X ⟶ Y) (p : SymmetricStructure d X n) :
    (pushSymmetricStructure d f p).chainMap d =
      projectiveDualChainMap d n f ≫ p.chainMap d ≫ f := rfl

set_option backward.isDefEq.respectTransparency false in
def pushPoincareComplex {n : ℤ} (p : SymmetricPoincareComplex d n) {Y : ProjectiveChain (C := C)}
    (e : HomotopyEquiv p.chain Y) (hY : boundedProjectiveChain Y) : SymmetricPoincareComplex d n := by
  let h : HomotopyEquiv (projectiveDualChain d n p.chain) p.chain :=
    ⟨p.structureData.chainMap d,p.homotopyInverse,p.formInv,p.invForm⟩
  let h' := (projectiveDualChainHomotopyEquiv d n e).trans (h.trans e)
  have he : h'.hom = (pushSymmetricStructure d e.hom p.structureData).chainMap d := rfl
  let h'' := h'.copy (Homotopy.ofEq he)
  exact {
    chain := Y
    bounded := hY
    structureData := pushSymmetricStructure d e.hom p.structureData
    homotopyInverse := h''.inv
    formInv := h''.homotopyHomInvId
    invForm := h''.homotopyInvHomId }

theorem pushPoincareComplex_equivalent {n : ℤ} (p : SymmetricPoincareComplex d n) {Y : ProjectiveChain (C := C)}
    (e : HomotopyEquiv p.chain Y) (hY : boundedProjectiveChain Y) :
    p.equivalent d (pushPoincareComplex d p e hY) :=
  ⟨e,structureHomotopic_refl d (pushSymmetricStructure d e.hom p.structureData)⟩

theorem zeroDifferentialPoincare_chainMap_isIso {n : ℤ} (p : SymmetricPoincareComplex d n)
    (h : ∀ i j, p.chain.d i j=0) : IsIso (p.structureData.chainMap d) := by
  have h' : ∀ i j, (projectiveDualChain d n p.chain).d i j=0 := by
    intro i j
    change orientationSign (n-i+1) • projectiveAdjoint d (p.chain.d (n-j) (n-i)) = 0
    rw [h,projectiveAdjoint_zero,smul_zero]
  have hl : p.structureData.chainMap d ≫ p.homotopyInverse = 𝟙 _ := by
    apply HomologicalComplex.Hom.ext
    funext i
    have hi : (ComplexShape.down ℤ).Rel i (i-1) := by change i-1+1=i; omega
    have hj : (ComplexShape.down ℤ).Rel (i+1) i := rfl
    simpa only [dNext_eq _ hi,prevD_eq _ hj,h',zero_comp,comp_zero,add_zero,zero_add] using p.formInv.comm i
  have hr : p.homotopyInverse ≫ p.structureData.chainMap d = 𝟙 _ := by
    apply HomologicalComplex.Hom.ext
    funext i
    have hi : (ComplexShape.down ℤ).Rel i (i-1) := by change i-1+1=i; omega
    have hj : (ComplexShape.down ℤ).Rel (i+1) i := rfl
    simpa only [dNext_eq _ hi,prevD_eq _ hj,h,zero_comp,comp_zero,add_zero,zero_add] using p.invForm.comm i
  exact (show _ ≅ _ from ⟨p.structureData.chainMap d,p.homotopyInverse,hl,hr⟩).isIso_hom

end AdditiveAdjoint

end Novikov
