module

public import Novikov.ReducedProduct

@[expose] public section

noncomputable section

open scoped Classical

namespace Novikov

section Maps

variable {A B : Type*} [NonUnitalRing A] [StarRing A] [Module ℂ A]
  [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [StarModule ℂ A]
  [NonUnitalRing B] [StarRing B] [Module ℂ B] [IsScalarTower ℂ B B] [SMulCommClass ℂ B B] [StarModule ℂ B]

@[simp] theorem reducedRationalWittMap_id :
    reducedRationalWittMap (NonUnitalStarAlgHom.id ℂ A) = AddMonoidHom.id (ReducedRationalWitt A) := by
  apply AddMonoidHom.ext
  intro x
  apply Subtype.ext
  have h : unitizationStarMap (NonUnitalStarAlgHom.id ℂ A) = NonUnitalStarRingHom.id (Unitization ℂ A) := by
    apply NonUnitalStarRingHom.ext
    intro t
    induction t using Unitization.ind with
    | inl_add_inr r a =>
      change Unitization.starMap (NonUnitalStarAlgHom.id ℂ A) (Unitization.inl r + Unitization.inr a) = _
      rw [map_add, Unitization.starMap_inl, Unitization.starMap_inr, Unitization.algebraMap_eq_inl]
      rfl
  change RationalWitt.map (unitizationStarMap (NonUnitalStarAlgHom.id ℂ A)) x.val = x.val
  rw [h, RationalWitt.map_id, LinearMap.id_apply]

@[simp] theorem reducedRationalWittMap_zero :
    reducedRationalWittMap (0 : A →⋆ₙₐ[ℂ] B) = 0 := by
  apply AddMonoidHom.ext
  intro x
  apply Subtype.ext
  have h : unitizationStarMap (0 : A →⋆ₙₐ[ℂ] B) = (scalarSection B).comp (augmentation A) := by
    apply NonUnitalStarRingHom.ext
    intro t
    apply Unitization.ext <;>
      simp [unitizationStarMap, scalarSection, augmentation, Unitization.algebraMap_eq_inl] <;> rfl
  change RationalWitt.map (unitizationStarMap (0 : A →⋆ₙₐ[ℂ] B)) x.val = 0
  rw [h, RationalWitt.map_comp, LinearMap.comp_apply, LinearMap.mem_ker.mp x.property, map_zero]


theorem reducedWittMap_of_id (f : A →⋆ₙₐ[ℂ] A) (h : f = NonUnitalStarAlgHom.id ℂ A)
    (a : ReducedRationalWitt A) : reducedRationalWittMap f a = a := by
  rw [h, reducedRationalWittMap_id, AddMonoidHom.id_apply]

variable {C D : Type*} [NonUnitalRing C] [StarRing C] [Module ℂ C]
  [IsScalarTower ℂ C C] [SMulCommClass ℂ C C] [StarModule ℂ C]
  [NonUnitalRing D] [StarRing D] [Module ℂ D] [IsScalarTower ℂ D D] [SMulCommClass ℂ D D] [StarModule ℂ D]

theorem reducedWittMap_comp_eq (f : A →⋆ₙₐ[ℂ] B) (g : B →⋆ₙₐ[ℂ] C) (e : A →⋆ₙₐ[ℂ] C)
    (h : g.comp f = e) : (reducedRationalWittMap g).comp (reducedRationalWittMap f) = reducedRationalWittMap e := by
  rw [← reducedRationalWittMap_comp, h]

theorem reducedWittMap_comp_apply_eq (f : A →⋆ₙₐ[ℂ] B) (g : B →⋆ₙₐ[ℂ] C) (e : A →⋆ₙₐ[ℂ] C)
    (h : g.comp f = e) (a : ReducedRationalWitt A) :
    reducedRationalWittMap g (reducedRationalWittMap f a) = reducedRationalWittMap e a := by
  rw [← AddMonoidHom.comp_apply, ← reducedRationalWittMap_comp, h]

theorem reducedWittMap_square_apply (f : A →⋆ₙₐ[ℂ] B) (g : B →⋆ₙₐ[ℂ] D)
    (f' : A →⋆ₙₐ[ℂ] C) (g' : C →⋆ₙₐ[ℂ] D) (h : g.comp f = g'.comp f') (a : ReducedRationalWitt A) :
    reducedRationalWittMap g (reducedRationalWittMap f a) = reducedRationalWittMap g' (reducedRationalWittMap f' a) := by
  rw [← AddMonoidHom.comp_apply, ← reducedRationalWittMap_comp, h,
    reducedRationalWittMap_comp, AddMonoidHom.comp_apply]

end Maps

section Product

variable {I : Type*} [Fintype I] (F : I → Type*) [∀ i, NonUnitalRing (F i)]
  [∀ i, StarRing (F i)] [∀ i, Module ℂ (F i)] [∀ i, IsScalarTower ℂ (F i) (F i)]
  [∀ i, SMulCommClass ℂ (F i) (F i)] [∀ i, StarModule ℂ (F i)]

def supportedPiKernelEquivInsert (s : Finset I) (i : I) (hi : i ∉ s) :
    LTheory.nonUnitalKernel (supportedPiEval F (insert i s) i) ≃⋆ₐ[ℂ] supportedPi F s where
  toFun a := ⟨a.val.val, fun j hj => by
    by_cases h : j = i
    · subst j
      exact a.property
    · exact a.val.property j (by
        intro hj'
        exact (Finset.mem_insert.mp hj').elim h hj)⟩
  invFun a := ⟨⟨a.val, fun j hj => a.property j (by
      intro hj'
      exact hj (Finset.mem_insert_of_mem hj'))⟩, a.property i hi⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_star' _ := rfl
  map_smul' _ _ := rfl

omit [Fintype I] in
private theorem supportedPiKernel_eval (s : Finset I) (i j : I) (hi : i ∉ s)
    (y : ReducedRationalWitt (LTheory.nonUnitalKernel (supportedPiEval F (insert i s) i))) :
    reducedRationalWittMap (supportedPiEval F s j) (reducedRationalWittEquiv (supportedPiKernelEquivInsert F s i hi) y) =
      reducedRationalWittMap (supportedPiEval F (insert i s) j)
        (reducedRationalWittMap (LTheory.nonUnitalKernelInclusion (supportedPiEval F (insert i s) i)) y) := by
  let K := LTheory.nonUnitalKernel (supportedPiEval F (insert i s) i)
  let red : K →⋆ₙₐ[ℂ] supportedPi F s := (supportedPiKernelEquivInsert F s i hi).toNonUnitalStarAlgHom
  let inclusion : K →⋆ₙₐ[ℂ] supportedPi F (insert i s) :=
    LTheory.nonUnitalKernelInclusion (supportedPiEval F (insert i s) i)
  let eval := supportedPiEval F (insert i s) j
  have he : (supportedPiEval F s j).comp red = eval.comp inclusion := by
    apply NonUnitalStarAlgHom.ext
    intro a
    rfl
  exact reducedWittMap_square_apply (A := K) (B := supportedPi F s) (C := supportedPi F (insert i s))
    (D := F j) red (supportedPiEval F s j) inclusion eval he y

private theorem eq_zero_of_map_equiv {A B C : Type*} [AddZeroClass A] [AddZeroClass B] [AddZeroClass C]
    (f : A →+ B) (e : A ≃+ C) {x : B} {y : A} (hy : f y = x) (hzero : e y = 0) : x = 0 := by
  have hz : y = 0 := e.injective (hzero.trans e.map_zero.symm)
  exact hy.symm.trans ((congrArg f hz).trans f.map_zero)

omit [Fintype I] in
theorem supportedPiWitt_eval_zero (s : Finset I) (x : ReducedRationalWitt (supportedPi F s))
    (h : ∀ i ∈ s, reducedRationalWittMap (supportedPiEval F s i) x = 0) : x = 0 := by
  induction s using Finset.induction_on with
  | empty =>
    let : Subsingleton (supportedPi F ∅) := ⟨fun a b => Subtype.ext (funext fun i =>
      (a.property i (by simp)).trans (b.property i (by simp)).symm)⟩
    let : Subsingleton (ReducedRationalWitt (supportedPi F ∅)) := reducedWitt_subsingleton_of_subsingleton
    exact Subsingleton.elim _ _
  | insert i s hi hs =>
    have hz := h i (Finset.mem_insert_self i s)
    obtain ⟨y, hy⟩ := (LTheory.nonUnital_rational_kernel_exact _
      (supportedPiEval_surjective F (Finset.mem_insert_self i s)) x).mp hz
    let e := supportedPiKernelEquivInsert F s i hi
    let z := reducedRationalWittEquiv e y
    have hz' : z = 0 := by
      apply hs z
      intro j hj
      let inclusion := LTheory.nonUnitalKernelInclusion (supportedPiEval F (insert i s) i)
      let eval := supportedPiEval F (insert i s) j
      calc
        reducedRationalWittMap (supportedPiEval F s j) z =
            reducedRationalWittMap eval (reducedRationalWittMap inclusion y) :=
          supportedPiKernel_eval F s i j hi y
        _ = reducedRationalWittMap eval x := congrArg (reducedRationalWittMap eval) hy
        _ = 0 := h j (Finset.mem_insert_of_mem hj)
    exact eq_zero_of_map_equiv
      (reducedRationalWittMap (LTheory.nonUnitalKernelInclusion (supportedPiEval F (insert i s) i)))
      (reducedRationalWittEquiv e) hy hz'

def piWittEval (i : I) : (∀ i, F i) →⋆ₙₐ[ℂ] F i where
  toFun a := a i
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_smul' _ _ := rfl
  map_star' _ := rfl

def piWittSingle (i : I) : F i →⋆ₙₐ[ℂ] (∀ i, F i) where
  toFun a := Pi.single i a
  map_zero' := by funext j; by_cases h : j = i <;> simp [h, Pi.single]
  map_add' a b := by
    funext j
    by_cases h : j = i
    · subst j; simp
    · simp [Pi.single_eq_of_ne h]
  map_mul' a b := by
    funext j
    by_cases h : j = i
    · subst j; simp
    · simp [Pi.single_eq_of_ne h]
  map_smul' r a := by
    funext j
    by_cases h : j = i
    · subst j; simp
    · simp [Pi.single_eq_of_ne h]
  map_star' a := by
    funext j
    by_cases h : j = i
    · subst j; simp
    · simp [Pi.single_eq_of_ne h]

omit [Fintype I] [∀ i, IsScalarTower ℂ (F i) (F i)] [∀ i, SMulCommClass ℂ (F i) (F i)]
  [∀ i, StarModule ℂ (F i)] in
theorem piWittEval_single (i : I) : (piWittEval F i).comp (piWittSingle F i) = NonUnitalStarAlgHom.id ℂ (F i) := by
  apply NonUnitalStarAlgHom.ext
  intro x
  exact Pi.single_eq_same _ _

omit [Fintype I] [∀ i, IsScalarTower ℂ (F i) (F i)] [∀ i, SMulCommClass ℂ (F i) (F i)]
  [∀ i, StarModule ℂ (F i)] in
theorem piWittEval_single_zero {i j : I} (h : j ≠ i) :
    (piWittEval F j).comp (piWittSingle F i) = 0 := by
  apply NonUnitalStarAlgHom.ext
  intro x
  exact Pi.single_eq_of_ne h _

def reducedWittPiMap : ReducedRationalWitt (∀ i, F i) →+ (∀ i, ReducedRationalWitt (F i)) where
  toFun x i := reducedRationalWittMap (piWittEval F i) x
  map_zero' := funext fun _ => map_zero _
  map_add' _ _ := funext fun _ => map_add _ _ _

def reducedWittPiEquiv : ReducedRationalWitt (∀ i, F i) ≃+ (∀ i, ReducedRationalWitt (F i)) := by
  apply AddEquiv.ofBijective (reducedWittPiMap F)
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    let e := supportedPiUnivEquiv F
    let y := reducedRationalWittEquiv e.symm x
    have hy : y = 0 := by
      apply supportedPiWitt_eval_zero F Finset.univ y
      intro i _
      have h : (supportedPiEval F Finset.univ i).comp e.symm.toNonUnitalStarAlgHom = piWittEval F i := by
        apply NonUnitalStarAlgHom.ext
        intro a
        rfl
      change reducedRationalWittMap (supportedPiEval F Finset.univ i)
        (reducedRationalWittMap e.symm.toNonUnitalStarAlgHom x) = 0
      rw [← AddMonoidHom.comp_apply, ← reducedRationalWittMap_comp, h]
      exact congrFun hx i
    exact (reducedRationalWittEquiv e.symm).injective (hy.trans ((reducedRationalWittEquiv e.symm).map_zero).symm)
  · intro x
    refine ⟨∑ i, reducedRationalWittMap (piWittSingle F i) (x i), ?_⟩
    funext j
    change reducedRationalWittMap (piWittEval F j) (∑ i, reducedRationalWittMap (piWittSingle F i) (x i)) = x j
    rw [map_sum, Finset.sum_eq_single j]
    · rw [← AddMonoidHom.comp_apply, ← reducedRationalWittMap_comp, piWittEval_single,
        reducedRationalWittMap_id, AddMonoidHom.id_apply]
    · intro i _ hi
      rw [← AddMonoidHom.comp_apply, ← reducedRationalWittMap_comp, piWittEval_single_zero F hi.symm,
        reducedRationalWittMap_zero, AddMonoidHom.zero_apply]
    · simp

end Product

end Novikov
