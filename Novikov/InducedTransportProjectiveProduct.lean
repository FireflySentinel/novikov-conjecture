module

public import Novikov.InducedTransportProjectiveFunctor
public import Novikov.ReducedFormationExactness

@[expose] public section

noncomputable section

open scoped Classical

namespace Novikov.InducedTransportProjective

open LTheory

section Product

variable {I : Type} [Fintype I] (F : I → Type)
  [∀ i, NonUnitalNormedRing (F i)] [∀ i, NormedSpace ℂ (F i)] [completeF : ∀ i, CompleteSpace (F i)]
  [∀ i, StarRing (F i)] [starF : ∀ i, ContinuousStar (F i)]
  [∀ i, IsScalarTower ℂ (F i) (F i)] [∀ i, SMulCommClass ℂ (F i) (F i)] [∀ i, StarModule ℂ (F i)]

local instance supportedComplete (s : Finset I) : CompleteSpace (supportedPi F s) := by
  have hs : IsClosed (supportedPi F s : Set (∀ i, F i)) := by
    change IsClosed {a : ∀ i, F i | ∀ i ∉ s, a i=0}
    have he : {a : ∀ i, F i | ∀ i ∉ s, a i=0} = ⋂ i, ⋂ (_ : i∉s), {a | a i=0} := by
      ext a
      simp
    rw [he]
    exact isClosed_iInter fun i => isClosed_iInter fun _ =>
      isClosed_singleton.preimage (continuous_apply i)
  exact hs.isComplete.completeSpace_coe

local instance supportedStar (s : Finset I) : ContinuousStar (supportedPi F s) :=
  ⟨(continuous_star.comp continuous_subtype_val).subtype_mk _⟩

def supportedSection (s : Finset I) (i : I) (hi : i∈s) :
    F i →⋆ₙₐ[ℂ] supportedPi F s where
  toFun a := ⟨piWittSingle F i a,fun j hj => Pi.single_eq_of_ne (fun e : j=i => hj (e.symm ▸ hi)) a⟩
  map_zero' := Subtype.ext (map_zero (piWittSingle F i))
  map_add' a b := Subtype.ext (map_add (piWittSingle F i) a b)
  map_mul' a b := Subtype.ext (map_mul (piWittSingle F i) a b)
  map_smul' r a := Subtype.ext (map_smul (piWittSingle F i) r a)
  map_star' a := Subtype.ext (map_star (piWittSingle F i) a)

omit [Fintype I] [∀ i, CompleteSpace (F i)] [∀ i, ContinuousStar (F i)]
  [∀ i, IsScalarTower ℂ (F i) (F i)] [∀ i, SMulCommClass ℂ (F i) (F i)] [∀ i, StarModule ℂ (F i)] in
theorem supportedSection_split (s : Finset I) (i : I) (hi : i∈s) :
    (supportedPiEval F s i).comp (supportedSection F s i hi)=NonUnitalStarAlgHom.id ℂ (F i) := by
  apply NonUnitalStarAlgHom.ext
  intro a
  exact Pi.single_eq_same _ _

omit [Fintype I] [∀ i, CompleteSpace (F i)] [∀ i, ContinuousStar (F i)] in
private theorem supportedKernel_eval (s : Finset I) (i j : I) (hi : i∉s) (n : ℤ)
    (y : ReducedProjectiveRationalL (nonUnitalKernel (supportedPiEval F (insert i s) i)) n) :
    reducedProjectiveRationalLMap (supportedPiEval F s j) n
        (mapEquiv (supportedPiKernelEquivInsert F s i hi) n y)=
      reducedProjectiveRationalLMap (supportedPiEval F (insert i s) j) n
        (reducedProjectiveRationalLMap (nonUnitalKernelInclusion (supportedPiEval F (insert i s) i)) n y) := by
  let Z := nonUnitalKernel (supportedPiEval F (insert i s) i)
  let R := supportedPi F s
  let T := supportedPi F (insert i s)
  let u : Z →⋆ₙₐ[ℂ] R := (supportedPiKernelEquivInsert F s i hi).toNonUnitalStarAlgHom
  let v : Z →⋆ₙₐ[ℂ] T := nonUnitalKernelInclusion (supportedPiEval F (insert i s) i)
  let p : R →⋆ₙₐ[ℂ] F j := supportedPiEval F s j
  let q : T →⋆ₙₐ[ℂ] F j := supportedPiEval F (insert i s) j
  have h : p.comp u=q.comp v := by
    apply NonUnitalStarAlgHom.ext
    intro a
    rfl
  exact map_square_apply (A:=Z) (B:=R) (C:=T) (D:=F j) u p v q h n y

private theorem supportedPi_eval_zero_insert (s : Finset I) (i : I) (hi : i∉s) (n : ℤ)
    (x : ReducedProjectiveRationalL (supportedPi F (insert i s)) n)
    (h : ∀ j ∈ insert i s, reducedProjectiveRationalLMap (supportedPiEval F (insert i s) j) n x=0)
    (ih : ∀ z : ReducedProjectiveRationalL (supportedPi F s) n,
      (∀ j ∈ s, reducedProjectiveRationalLMap (supportedPiEval F s j) n z=0) → z=0) : x=0 := by
  let T := supportedPi F (insert i s)
  let R := supportedPi F s
  let f : T →⋆ₙₐ[ℂ] F i := supportedPiEval F (insert i s) i
  let Z := nonUnitalKernel f
  let v : Z →⋆ₙₐ[ℂ] T := nonUnitalKernelInclusion f
  let e : Z ≃⋆ₐ[ℂ] R := supportedPiKernelEquivInsert F s i hi
  let E := mapEquiv e n
  have hi' : i∈insert i s := Finset.mem_insert_self i s
  obtain ⟨y,hy⟩ := (reducedProjectiveL_split_kernel_exact f (supportedSection F (insert i s) i hi')
    (supportedSection_split F (insert i s) i hi') n x).mp (h i hi')
  have hz : E y=0 := by
    apply ih (E y)
    intro j hj
    calc
      _ = reducedProjectiveRationalLMap (supportedPiEval F (insert i s) j) n
        (reducedProjectiveRationalLMap v n y) := supportedKernel_eval F s i j hi n y
      _ = reducedProjectiveRationalLMap (supportedPiEval F (insert i s) j) n x :=
        congrArg (reducedProjectiveRationalLMap (supportedPiEval F (insert i s) j) n) hy
      _ = 0 := h j (Finset.mem_insert_of_mem hj)
  exact eq_zero_of_eq_map v n hy (E.map_eq_zero_iff.mp hz)

theorem supportedPi_eval_zero (s : Finset I) (n : ℤ) (x : ReducedProjectiveRationalL (supportedPi F s) n)
    (h : ∀ i ∈ s, reducedProjectiveRationalLMap (supportedPiEval F s i) n x=0) : x=0 := by
  induction s using Finset.induction_on with
  | empty =>
    have hz : NonUnitalStarAlgHom.id ℂ (supportedPi F ∅)=0 := by
      apply NonUnitalStarAlgHom.ext
      intro a
      apply Subtype.ext
      funext i
      exact a.property i (by simp)
    have hid : reducedProjectiveRationalLMap (NonUnitalStarAlgHom.id ℂ (supportedPi F ∅)) n=0 := by
      rw [hz]
      exact map_zero_hom n
    rw [reducedProjectiveRationalLMap_id] at hid
    exact DFunLike.congr_fun hid x
  | insert i s hi ih => exact supportedPi_eval_zero_insert F s i hi n x h ih

def piProjectiveMap (n : ℤ) : ReducedProjectiveRationalL (∀ i, F i) n →ₗ[ℤ]
    (∀ i, ReducedProjectiveRationalL (F i) n) where
  toFun a i := reducedProjectiveRationalLMap (piWittEval F i) n a
  map_add' a b := funext fun i => (reducedProjectiveRationalLMap (piWittEval F i) n).map_add a b
  map_smul' r a := funext fun i => (reducedProjectiveRationalLMap (piWittEval F i) n).map_smul r a

def piProjectiveEquiv (n : ℤ) : ReducedProjectiveRationalL (∀ i, F i) n ≃ₗ[ℤ]
    (∀ i, ReducedProjectiveRationalL (F i) n) := by
  apply LinearEquiv.ofBijective (piProjectiveMap F n)
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    let e := supportedPiUnivEquiv F
    let E := mapEquiv e.symm n
    let y := E x
    have hy : y=0 := by
      apply supportedPi_eval_zero F Finset.univ n y
      intro i _
      have h : (supportedPiEval F Finset.univ i).comp e.symm.toNonUnitalStarAlgHom=piWittEval F i := by
        ext a
        rfl
      exact (map_comp_apply_eq _ _ _ h n x).trans (congrFun hx i)
    exact E.map_eq_zero_iff.mp hy
  · intro a
    refine ⟨∑ i, reducedProjectiveRationalLMap (piWittSingle F i) n (a i),?_⟩
    funext j
    change reducedProjectiveRationalLMap (piWittEval F j) n
      (∑ i, reducedProjectiveRationalLMap (piWittSingle F i) n (a i))=a j
    rw [map_sum,Finset.sum_eq_single j]
    · rw [← LinearMap.comp_apply,← reducedProjectiveRationalLMap_comp,piWittEval_single,
        reducedProjectiveRationalLMap_id,LinearMap.id_apply]
    · intro i _ hi
      rw [← LinearMap.comp_apply,← reducedProjectiveRationalLMap_comp,piWittEval_single_zero F hi.symm,
        map_zero_hom,LinearMap.zero_apply]
    · simp

end Product
end Novikov.InducedTransportProjective
