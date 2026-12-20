module

public import Novikov.ProjectiveCentralSplit
public import Novikov.LTheoryAlgebra
public import Mathlib.LinearAlgebra.TensorProduct.Prod

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Preadditive
open scoped Classical TensorProduct

namespace Novikov.ProjectiveLFunctor

universe u

abbrev RingFree (R : Type*) [Ring R] := Mat_ (SingleObj R)

abbrev ringAdjoint (R : Type*) [Ring R] [StarRing R] :=
  (singleObjAdjointData R).matrixAdjointData

abbrev RingL (R : Type*) [Ring R] [StarRing R] (n : ℤ) :=
  (ringAdjoint R).ProjectiveSymmetricL n

variable {R S T : Type u} [Ring R] [StarRing R] [Ring S] [StarRing S] [Ring T] [StarRing T]

set_option backward.isDefEq.respectTransparency false in
def entrywiseAdjointMap (f : R →⋆ₙ+* S) : AdjointMap (ringAdjoint R) (ringAdjoint S) where
  obj X := ⟨X.ι,X.X⟩
  map :=
    { toFun := fun g i j => f (g i j)
      map_zero' := by
        apply Mat_.hom_ext
        intro i j
        exact map_zero f
      map_add' := fun g h => by
        apply Mat_.hom_ext
        intro i j
        exact map_add f (g i j) (h i j) }
  map_comp g h := by
    apply Mat_.hom_ext
    intro i j
    change f (∑ k, (h k j : R)*(g i k : R))=∑ k, f (h k j)*f (g i k)
    rw [map_sum]
    exact Finset.sum_congr rfl (fun k _ => map_mul f (h k j) (g i k))
  map_adj g := by
    apply Mat_.hom_ext
    intro i j
    exact map_star f (g j i)

def ringLMap (f : R →⋆ₙ+* S) (n : ℤ) : RingL R n →+ RingL S n :=
  projectiveSymmetricLMap (entrywiseAdjointMap f).duality n

theorem ringLMap_comp (f : R →⋆ₙ+* S) (g : S →⋆ₙ+* T) (n : ℤ) :
    ringLMap (g.comp f) n=(ringLMap g n).comp (ringLMap f n) :=
  (entrywiseAdjointMap f).projectiveSymmetricLMap_comp (entrywiseAdjointMap g) n

def ringIdentityInclusion : (entrywiseAdjointMap (NonUnitalStarRingHom.id R)).UnitaryInclusion where
  inclusion X := 𝟙 X
  isometric X := by
    change 𝟙 X ≫ (ringAdjoint R).adj X X (𝟙 X)=𝟙 X
    rw [Category.id_comp, AdditiveAdjoint.adj_id]
  compresses f := by
    change (ringAdjoint R).adj _ _ (𝟙 _) ≫ f ≫ 𝟙 _=f
    rw [AdditiveAdjoint.adj_id, Category.id_comp, Category.comp_id]

theorem ringLMap_id (n : ℤ) : ringLMap (NonUnitalStarRingHom.id R) n=AddMonoidHom.id (RingL R n) := by
  unfold ringLMap
  rw [← projectiveSymmetricLMap_unitaryNatIso (DualityCompatibility.identity (ringAdjoint R))
    (entrywiseAdjointMap (NonUnitalStarRingHom.id R)).duality (ringIdentityInclusion (R:=R)).naturalIso
    (fun f => ringIdentityInclusion.naturalIso_pairing f), projectiveSymmetricLMap_identity]

def rationalRingLMap (f : R →⋆ₙ+* S) (n : ℤ) :
    (ℚ ⊗[ℤ] RingL R n) →ₗ[ℤ] ℚ ⊗[ℤ] RingL S n :=
  TensorProduct.map LinearMap.id (ringLMap f n).toIntLinearMap

theorem rationalRingLMap_comp (f : R →⋆ₙ+* S) (g : S →⋆ₙ+* T) (n : ℤ) :
    rationalRingLMap (g.comp f) n=(rationalRingLMap g n).comp (rationalRingLMap f n) := by
  apply TensorProduct.ext'
  intro a x
  change a ⊗ₜ[ℤ] ringLMap (g.comp f) n x=a ⊗ₜ[ℤ] ringLMap g n (ringLMap f n x)
  rw [ringLMap_comp, AddMonoidHom.comp_apply]

theorem rationalRingLMap_id (n : ℤ) : rationalRingLMap (NonUnitalStarRingHom.id R) n=LinearMap.id := by
  apply TensorProduct.ext'
  intro a x
  change a ⊗ₜ[ℤ] ringLMap (NonUnitalStarRingHom.id R) n x=a ⊗ₜ[ℤ] x
  rw [ringLMap_id, AddMonoidHom.id_apply]

def rationalRingLEquiv (e : R ≃⋆+* S) (n : ℤ) :
    (ℚ ⊗[ℤ] RingL R n) ≃ₗ[ℤ] ℚ ⊗[ℤ] RingL S n :=
  LinearEquiv.ofLinearMap (rationalRingLMap e.toNonUnitalStarRingHom n)
    (rationalRingLMap e.symm.toNonUnitalStarRingHom n)
    (by
      rw [← rationalRingLMap_comp]
      have h : e.toNonUnitalStarRingHom.comp e.symm.toNonUnitalStarRingHom=NonUnitalStarRingHom.id S := by
        ext x
        exact e.apply_symm_apply x
      rw [h,rationalRingLMap_id])
    (by
      rw [← rationalRingLMap_comp]
      have h : e.symm.toNonUnitalStarRingHom.comp e.toNonUnitalStarRingHom=NonUnitalStarRingHom.id R := by
        ext x
        exact e.symm_apply_apply x
      rw [h,rationalRingLMap_id])

theorem ringLMap_zero (n : ℤ) : ringLMap (0 : R →⋆ₙ+* S) n=0 := by
  apply (ringAdjoint R).symmetricLClass_hom_ext
  intro p
  change projectiveSymmetricLMap (entrywiseAdjointMap (0 : R →⋆ₙ+* S)).duality n
    ((ringAdjoint R).symmetricLClass p)=0
  rw [projectiveSymmetricLMap_class]
  let q := mapSymmetricPoincareComplex (entrywiseAdjointMap (0 : R →⋆ₙ+* S)).duality p
  let d := ringAdjoint S
  have hobj (i : ℤ) : 𝟙 (q.chain.X i)=0 := by
    apply Karoubi.hom_ext
    apply Mat_.hom_ext
    intro a b
    rfl
  have hchain : 𝟙 q.chain=0 := HomologicalComplex.hom_ext _ _ hobj
  have hhom {i j : ℤ} (a b : d.projectiveDualObj (q.chain.X i) ⟶ q.chain.X j) : a=b := by
    have hzero (f : d.projectiveDualObj (q.chain.X i) ⟶ q.chain.X j) : f=0 := by
      rw [← Category.comp_id f, hobj]
      simp
    exact (hzero a).trans (hzero b).symm
  have hs : q.orthogonalSum d q q := by
    refine ⟨0,0,0,0,by simp [hchain],by simp [hchain],by simp,by simp,by simp [hchain],?_⟩
    have he : d.addSymmetricStructures (d.pushSymmetricStructure 0 q.structureData)
        (d.pushSymmetricStructure 0 q.structureData)=q.structureData := by
      apply symmetricStructure_eq
      · funext t
        exact hhom _ _
      · funext k t
        exact hhom _ _
    rw [he]
    exact d.structureHomotopic_refl _
  have h := d.symmetricLClass_sum q q q hs
  have he : d.symmetricLClass q + d.symmetricLClass q=d.symmetricLClass q+0 := by
    rw [← h,add_zero]
  exact add_left_cancel he

theorem rationalRingLMap_zero (n : ℤ) : rationalRingLMap (0 : R →⋆ₙ+* S) n=0 := by
  apply TensorProduct.ext'
  intro a x
  change a ⊗ₜ[ℤ] ringLMap (0 : R →⋆ₙ+* S) n x=0
  rw [ringLMap_zero, AddMonoidHom.zero_apply, TensorProduct.tmul_zero]

section Product

local notation "E" => (R×S)

def firstCoordinateProjection (X : RingFree E) : X ⟶ X :=
  fun i j => if i=j then ((1:R),(0:S)) else 0

omit [StarRing R] [StarRing S] in
theorem firstCoordinateProjection_comp {X Y : RingFree E} (f : X ⟶ Y) (i : X.ι) (j : Y.ι) :
    (firstCoordinateProjection X ≫ f) i j=((f i j : E).1,0) := by
  let a (k : X.ι) : E := f k j
  change (∑ k : X.ι, a k*(if i=k then ((1:R),(0:S)) else 0))=((a i).1,0)
  simp [mul_ite]
  exact Prod.ext (mul_one _) (mul_zero _)

omit [StarRing R] [StarRing S] in
theorem comp_firstCoordinateProjection {X Y : RingFree E} (f : X ⟶ Y) (i : X.ι) (j : Y.ι) :
    (f ≫ firstCoordinateProjection Y) i j=((f i j : E).1,0) := by
  let a (k : Y.ι) : E := f i k
  change (∑ k : Y.ι, (if k=j then ((1:R),(0:S)) else 0)*a k)=((a j).1,0)
  simp [ite_mul]
  exact Prod.ext (one_mul _) (zero_mul _)

def firstCentralProjection : CentralProjection (ringAdjoint E) where
  component := firstCoordinateProjection
  commutes f := by
    apply Mat_.hom_ext
    intro i j
    exact (firstCoordinateProjection_comp f i j).trans (comp_firstCoordinateProjection f i j).symm
  idem X := by
    apply Mat_.hom_ext
    intro i j
    rw [comp_firstCoordinateProjection]
    change ((if i=j then ((1:R),(0:S)) else 0 : E).1,0)=(if i=j then ((1:R),(0:S)) else 0)
    split_ifs <;> rfl
  selfAdjoint X := by
    apply Mat_.hom_ext
    intro i j
    change star (if j=i then ((1:R),(0:S)) else 0 : E)=(if i=j then ((1:R),(0:S)) else 0)
    by_cases h : i=j
    · subst j
      simp only [ite_true]
      exact Prod.ext (star_one _) (star_zero _)
    · simp [h,Ne.symm h]

private theorem adjointMap_eq_of_entries {A B : Type*} [Category.{u} A] [Preadditive A]
    [Category.{u} B] [Preadditive B]
    {d : AdditiveAdjoint A} {d' : AdditiveAdjoint B} (M N : AdjointMap d d')
    (hobj : M.obj=N.obj) (hmap : ∀ X Y, HEq (@M.map X Y) (@N.map X Y)) : M=N := by
  cases M with
  | mk Mobj Mmap Mcomp Madj =>
    cases N with
    | mk Nobj Nmap Ncomp Nadj =>
      change Mobj=Nobj at hobj
      subst Nobj
      have hm : @Mmap=@Nmap := by
        funext X Y
        exact eq_of_heq (hmap X Y)
      subst Nmap
      rfl

theorem firstCentralProjection_adjointMap :
    (firstCentralProjection (R:=R) (S:=S)).adjointMap =
      (entrywiseAdjointMap (LTheory.firstStar R S)).comp (entrywiseAdjointMap (LTheory.intoFirstStar R S)) := by
  refine adjointMap_eq_of_entries _ _ ?_ ?_
  · rfl
  intro X Y
  apply heq_of_eq
  apply AddMonoidHom.ext
  intro f
  apply Mat_.hom_ext
  intro i j
  exact comp_firstCoordinateProjection f i j

theorem firstCentralProjection_complement_adjointMap :
    (firstCentralProjection (R:=R) (S:=S)).complement.adjointMap =
      (entrywiseAdjointMap (LTheory.secondStar R S)).comp (entrywiseAdjointMap (LTheory.intoSecondStar R S)) := by
  refine adjointMap_eq_of_entries _ _ ?_ ?_
  · rfl
  intro X Y
  apply heq_of_eq
  apply AddMonoidHom.ext
  intro f
  have h : f ≫ (𝟙 Y - firstCoordinateProjection Y)=f-f ≫ firstCoordinateProjection Y := by
    rw [comp_sub, Category.comp_id]
  change f ≫ (𝟙 Y - firstCoordinateProjection Y)=_
  rw [h]
  apply Mat_.hom_ext
  intro i j
  change (f i j : E) - (f ≫ firstCoordinateProjection Y) i j=(0,(f i j : E).2)
  rw [comp_firstCoordinateProjection]
  exact Prod.ext (sub_self _) (sub_zero _)

theorem ringLMap_product_split (n : ℤ) :
    (ringLMap (LTheory.intoFirstStar R S) n).comp (ringLMap (LTheory.firstStar R S) n) +
      (ringLMap (LTheory.intoSecondStar R S) n).comp (ringLMap (LTheory.secondStar R S) n) =
        AddMonoidHom.id (RingL E n) := by
  have h := (firstCentralProjection (R:=R) (S:=S)).projectiveSymmetricLMap_split n
  rw [firstCentralProjection_adjointMap, firstCentralProjection_complement_adjointMap,
    AdjointMap.projectiveSymmetricLMap_comp, AdjointMap.projectiveSymmetricLMap_comp] at h
  exact h

def projectiveProductEquiv (n : ℤ) : RingL E n ≃+ RingL R n × RingL S n where
  toFun x := (ringLMap (LTheory.firstStar R S) n x,ringLMap (LTheory.secondStar R S) n x)
  invFun x := ringLMap (LTheory.intoFirstStar R S) n x.1 + ringLMap (LTheory.intoSecondStar R S) n x.2
  left_inv x := DFunLike.congr_fun (ringLMap_product_split (R:=R) (S:=S) n) x
  right_inv x := by
    apply Prod.ext
    · simp only [map_add, ← AddMonoidHom.comp_apply, ← ringLMap_comp, LTheory.first_intoFirst,
        LTheory.first_intoSecond, ringLMap_id, ringLMap_zero, AddMonoidHom.id_apply,
        AddMonoidHom.zero_apply, add_zero]
    · simp only [map_add, ← AddMonoidHom.comp_apply, ← ringLMap_comp, LTheory.second_intoFirst,
        LTheory.second_intoSecond, ringLMap_id, ringLMap_zero, AddMonoidHom.id_apply,
        AddMonoidHom.zero_apply, zero_add]
  map_add' x y := Prod.ext (map_add (ringLMap (LTheory.firstStar R S) n) x y)
    (map_add (ringLMap (LTheory.secondStar R S) n) x y)

def rationalProjectiveProductEquiv (n : ℤ) :
    (ℚ ⊗[ℤ] RingL E n) ≃ₗ[ℤ] (ℚ ⊗[ℤ] RingL R n) × (ℚ ⊗[ℤ] RingL S n) :=
  (TensorProduct.congr (LinearEquiv.refl ℤ ℚ) (projectiveProductEquiv n).toIntLinearEquiv).trans
    (TensorProduct.prodRight ℤ ℤ ℚ (RingL R n) (RingL S n))

theorem rationalProjectiveProductEquiv_snd (n : ℤ) :
    (LinearMap.snd ℤ (ℚ ⊗[ℤ] RingL R n) (ℚ ⊗[ℤ] RingL S n)).comp
      (rationalProjectiveProductEquiv n).toLinearMap=rationalRingLMap (LTheory.secondStar R S) n := by
  apply TensorProduct.ext'
  intro a x
  rfl

theorem rationalProjectiveProductEquiv_fst (n : ℤ) :
    (LinearMap.fst ℤ (ℚ ⊗[ℤ] RingL R n) (ℚ ⊗[ℤ] RingL S n)).comp
      (rationalProjectiveProductEquiv n).toLinearMap=rationalRingLMap (LTheory.firstStar R S) n := by
  apply TensorProduct.ext'
  intro a x
  rfl

end Product

section Unitization

variable {A : Type} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]

def rationalUnitizationProduct (n : ℤ) :
    (ℚ ⊗[ℤ] RingL (Unitization ℂ A) n) ≃ₗ[ℤ] (ℚ ⊗[ℤ] RingL A n) × (ℚ ⊗[ℤ] RingL ℂ n) :=
  (rationalRingLEquiv (LTheory.unitizationProductEquiv A) n).trans (rationalProjectiveProductEquiv n)

theorem rationalUnitizationProduct_snd (n : ℤ) (x : ℚ ⊗[ℤ] RingL (Unitization ℂ A) n) :
    (rationalUnitizationProduct n x).2=rationalRingLMap (augmentation A) n x := by
  change (rationalProjectiveProductEquiv n (rationalRingLMap
    (LTheory.unitizationProductEquiv A).toNonUnitalStarRingHom n x)).2=_
  rw [show (rationalProjectiveProductEquiv n (rationalRingLMap
      (LTheory.unitizationProductEquiv A).toNonUnitalStarRingHom n x)).2 =
      rationalRingLMap (LTheory.secondStar A ℂ) n
        (rationalRingLMap (LTheory.unitizationProductEquiv A).toNonUnitalStarRingHom n x) from
    DFunLike.congr_fun (rationalProjectiveProductEquiv_snd (R:=A) (S:=ℂ) n) _]
  rw [← LinearMap.comp_apply, ← rationalRingLMap_comp, LTheory.unitizationProduct_augmentation]

def rationalProjectiveUnitizationEquiv (n : ℤ) :
    LinearMap.ker (rationalRingLMap (augmentation A) n) ≃ₗ[ℤ] (ℚ ⊗[ℤ] RingL A n) where
  toFun x := (rationalUnitizationProduct n x.val).1
  invFun x := ⟨(rationalUnitizationProduct n).symm (x,0), by
    apply LinearMap.mem_ker.mpr
    rw [← rationalUnitizationProduct_snd, LinearEquiv.apply_symm_apply]⟩
  left_inv x := by
    apply Subtype.ext
    apply (rationalUnitizationProduct n).injective
    change rationalUnitizationProduct n ((rationalUnitizationProduct n).symm
      ((rationalUnitizationProduct n x.val).1,0))=rationalUnitizationProduct n x.val
    rw [LinearEquiv.apply_symm_apply]
    refine Prod.ext rfl ?_
    rw [rationalUnitizationProduct_snd]
    exact (LinearMap.mem_ker.mp x.property).symm
  right_inv x := congrArg Prod.fst ((rationalUnitizationProduct n).apply_symm_apply (x,0))
  map_add' x y := congrArg Prod.fst (map_add (rationalUnitizationProduct n) x.val y.val)
  map_smul' z x := congrArg Prod.fst (map_smul (rationalUnitizationProduct n) z x.val)

def unitizationInclusion : A →⋆ₙ+* Unitization ℂ A :=
  NonUnitalStarRingHom.ofClass (Unitization.inrNonUnitalStarAlgHom ℂ A)

theorem unitizationProduct_inclusion :
    (LTheory.unitizationProductEquiv A).toNonUnitalStarRingHom.comp (unitizationInclusion (A:=A))=
      LTheory.intoFirstStar A ℂ := by
  apply NonUnitalStarRingHom.ext
  intro x
  apply Prod.ext
  · change algebraMap ℂ A 0 + x=x
    rw [map_zero,zero_add]
  · rfl

theorem rationalProjectiveUnitizationEquiv_symm_val (n : ℤ) (x : ℚ ⊗[ℤ] RingL A n) :
    ((rationalProjectiveUnitizationEquiv n).symm x).val = rationalRingLMap (unitizationInclusion (A:=A)) n x := by
  apply (rationalUnitizationProduct n).injective
  change rationalUnitizationProduct n ((rationalUnitizationProduct n).symm (x,0))=
    rationalUnitizationProduct n (rationalRingLMap unitizationInclusion n x)
  rw [LinearEquiv.apply_symm_apply]
  have h : rationalUnitizationProduct n (rationalRingLMap unitizationInclusion n x)=
      rationalProjectiveProductEquiv n (rationalRingLMap (LTheory.intoFirstStar A ℂ) n x) := by
    change rationalProjectiveProductEquiv n (rationalRingLMap
      (LTheory.unitizationProductEquiv A).toNonUnitalStarRingHom n
        (rationalRingLMap unitizationInclusion n x))=_
    rw [← LinearMap.comp_apply, ← rationalRingLMap_comp, unitizationProduct_inclusion]
  rw [h]
  apply Prod.ext
  · have h₁ := DFunLike.congr_fun (rationalProjectiveProductEquiv_fst (R:=A) (S:=ℂ) n)
      (rationalRingLMap (LTheory.intoFirstStar A ℂ) n x)
    change (rationalProjectiveProductEquiv n (rationalRingLMap (LTheory.intoFirstStar A ℂ) n x)).1 =
      rationalRingLMap (LTheory.firstStar A ℂ) n (rationalRingLMap (LTheory.intoFirstStar A ℂ) n x) at h₁
    rw [← LinearMap.comp_apply, ← rationalRingLMap_comp, LTheory.first_intoFirst, rationalRingLMap_id,
      LinearMap.id_apply] at h₁
    exact h₁.symm
  · have h₂ := DFunLike.congr_fun (rationalProjectiveProductEquiv_snd (R:=A) (S:=ℂ) n)
      (rationalRingLMap (LTheory.intoFirstStar A ℂ) n x)
    change (rationalProjectiveProductEquiv n (rationalRingLMap (LTheory.intoFirstStar A ℂ) n x)).2 =
      rationalRingLMap (LTheory.secondStar A ℂ) n (rationalRingLMap (LTheory.intoFirstStar A ℂ) n x) at h₂
    rw [← LinearMap.comp_apply, ← rationalRingLMap_comp, LTheory.second_intoFirst] at h₂
    rw [h₂, rationalRingLMap_zero, LinearMap.zero_apply]

end Unitization

end Novikov.ProjectiveLFunctor
