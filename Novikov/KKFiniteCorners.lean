module

public import Novikov.ReducedWittStableContinuity
public import Novikov.ReducedMoritaAlgebra
public import Novikov.KKMatrixFamily

@[expose] public section

noncomputable section

open scoped Classical Matrix
open Matrix Set Topology

namespace Novikov.KK

variable {A B ι : Type*}
  [NonUnitalNormedRing A] [NormedSpace ℂ A] [StarRing A] [IsScalarTower ℂ A A]
  [SMulCommClass ℂ A A] [StarModule ℂ A]
  [NonUnitalNormedRing B] [NormedSpace ℂ B] [StarRing B] [IsScalarTower ℂ B B]
  [SMulCommClass ℂ B B] [StarModule ℂ B]

namespace StarMatrixFamily

variable (F : MatrixFamily ℂ A B ι)
  (ha : ∀ i j (a : A), star (F.includeEntry i j a)=F.includeEntry j i (star a))

def matrixStarHom {n : ℕ} (e : Fin n ↪ ι) : Matrix (Fin n) (Fin n) A →⋆ₙₐ[ℂ] B where
  __ := F.matrixHom e
  map_star' a := by
    change F.assemble e aᴴ = star (F.assemble e a)
    simp only [MatrixFamily.assemble,Matrix.conjTranspose_apply,star_sum,ha]
    rw [Finset.sum_comm]

def corner (p : ι) : A →⋆ₙₐ[ℂ] B where
  __ := F.atCorner p
  map_star' a := (ha p p a).symm

def stage (p : ι) (s : Finset ι) : NonUnitalStarSubalgebra ℂ B :=
  (matrixStarHom F ha (MatrixFamily.index p s)).range

def stageEquiv (p : ι) (s : Finset ι) :
    Matrix (Fin (MatrixFamily.size p s)) (Fin (MatrixFamily.size p s)) A ≃⋆ₐ[ℂ] stage F ha p s :=
  StarAlgEquiv.ofInjective' (matrixStarHom F ha (MatrixFamily.index p s)) (F.closed_matrixHom (MatrixFamily.index p s)).injective

omit [StarModule ℂ A] [StarModule ℂ B] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [IsScalarTower ℂ B B] [SMulCommClass ℂ B B] in
theorem stage_closed (p : ι) (s : Finset ι) : IsClosed (stage F ha p s : Set B) :=
  (F.closed_matrixHom (MatrixFamily.index p s)).isClosed_range

omit [StarModule ℂ A] [StarModule ℂ B] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [IsScalarTower ℂ B B] [SMulCommClass ℂ B B] in
theorem stage_mono (p : ι) : Monotone (stage F ha p) := F.range_index_mono p

omit [StarModule ℂ A] [StarModule ℂ B] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [IsScalarTower ℂ B B] [SMulCommClass ℂ B B] in
theorem stage_dense (p : ι) (h : F.Spans) : Dense (⋃ s, (stage F ha p s : Set B)) :=
  F.dense_matrixHom p h

def stageCorner (p : ι) (s : Finset ι) : A →⋆ₙₐ[ℂ] stage F ha p s :=
  (NonUnitalStarAlgHom.ofClass (stageEquiv F ha p s)).comp (nonUnitalCorner (0 : Fin (MatrixFamily.size p s)))

omit [StarModule ℂ A] [StarModule ℂ B] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [IsScalarTower ℂ B B] [SMulCommClass ℂ B B] in
theorem stageCorner_comp (p : ι) (s : Finset ι) :
    (nonUnitalStageInclusion (stage F ha p) s).comp (stageCorner F ha p s) = corner F ha p := by
  apply NonUnitalStarAlgHom.ext
  intro a
  change F.matrixHom (MatrixFamily.index p s) (Matrix.single 0 0 a)=F.includeEntry p p a
  rw [F.matrixHom_single,MatrixFamily.index_zero]

omit [StarModule ℂ A] [StarModule ℂ B] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [IsScalarTower ℂ B B] [SMulCommClass ℂ B B] in
theorem stageCorner_transition (p : ι) {s t : Finset ι} (h : stage F ha p s ≤ stage F ha p t) :
    (nonUnitalStageTransition (stage F ha p) h).comp (stageCorner F ha p s) = stageCorner F ha p t := by
  apply NonUnitalStarAlgHom.ext
  intro a
  apply Subtype.ext
  exact (DFunLike.congr_fun (stageCorner_comp F ha p s) a).trans
    (DFunLike.congr_fun (stageCorner_comp F ha p t) a).symm

variable [CompleteSpace A] [CompleteSpace B] [ContinuousStar A] [ContinuousStar B]

omit [CompleteSpace B] [ContinuousStar B] in
theorem stageCorner_bijective (p : ι) (s : Finset ι) :
    Function.Bijective (reducedRationalWittMap (stageCorner F ha p s)) := by
  rw [stageCorner,reducedRationalWittMap_comp]
  exact (reducedRationalWittEquiv (stageEquiv F ha p s)).bijective.comp
    (reducedMatrixCornerEquiv (D:=A) (0 : Fin (MatrixFamily.size p s))).bijective

theorem corner_bijective (p : ι) (h : F.Spans) :
    Function.Bijective (reducedRationalWittMap (corner F ha p)) := by
  let S := stage F ha p
  have hD : Directed (·≤·) S :=
    fun s t=>⟨s∪t,stage_mono F ha p Finset.subset_union_left,stage_mono F ha p Finset.subset_union_right⟩
  have hDense := stage_dense F ha p h
  have hClosed := stage_closed F ha p
  have hcomp (s : Finset ι) (x : ReducedRationalWitt A) :
      reducedRationalWittMap (nonUnitalStageInclusion S s) (reducedRationalWittMap (stageCorner F ha p s) x) =
        reducedRationalWittMap (corner F ha p) x := by
    rw [← AddMonoidHom.comp_apply,← reducedRationalWittMap_comp,stageCorner_comp]
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    obtain ⟨t,ht,hz⟩ := ReducedRationalWitt.exists_stage_zero_of_map_zero S hD hDense hClosed ∅
      (reducedRationalWittMap (stageCorner F ha p ∅) x) ((hcomp ∅ x).trans hx)
    rw [← AddMonoidHom.comp_apply,← reducedRationalWittMap_comp,stageCorner_transition F ha p ht] at hz
    exact (stageCorner_bijective F ha p t).1 (hz.trans (map_zero _).symm)
  · intro x
    obtain ⟨s,y,hy⟩ := ReducedRationalWitt.exists_stage_lift S hD hDense hClosed x
    obtain ⟨z,rfl⟩ := (stageCorner_bijective F ha p s).2 y
    exact ⟨z,(hcomp s z).symm.trans hy⟩

end StarMatrixFamily

end Novikov.KK
