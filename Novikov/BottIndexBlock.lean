module

public import Novikov.BottIndexPair
public import Novikov.BottExchange

@[expose] public section

noncomputable section

open scoped Classical Matrix Matrix.Norms.Operator TensorProduct
open Matrix Bost

namespace Novikov.BottIndex

set_option backward.isDefEq.respectTransparency false

section Block

variable {R ι κ : Type*} [Ring R] [StarRing R] [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

local notation "A" => Matrix ι ι R
local notation "B" => Matrix κ κ R
local notation "D" => Matrix (ι⊕κ) (ι⊕κ) R

def blockRingHom : A × B →+* D where
  toFun a := blockPair a.1 a.2
  map_zero' := by simp [blockPair]
  map_one' := by simp [blockPair]
  map_add' a b := by ext (i|i) (j|j) <;> simp [blockPair]
  map_mul' a b := by simp [blockPair,fromBlocks_multiply]

theorem blockRingHom_star (a : A×B) : blockRingHom (ι:=ι) (κ:=κ) (star a)=star (blockRingHom a) := by
  change fromBlocks a.1ᴴ 0 0 a.2ᴴ=(fromBlocks a.1 0 0 a.2)ᴴ
  simp [Matrix.fromBlocks_conjTranspose]

def leftCornerStar : A →⋆ₙ+* D :=
  (ringStarHom (blockRingHom (R:=R) (ι:=ι) (κ:=κ)) blockRingHom_star).comp (LTheory.intoFirstStar _ _)

def rightCornerStar : B →⋆ₙ+* D :=
  (ringStarHom (blockRingHom (R:=R) (ι:=ι) (κ:=κ)) blockRingHom_star).comp (LTheory.intoSecondStar _ _)

theorem blockLeft_corner (k : ι) :
    (leftCornerStar (R:=R) (κ:=κ)).comp (cornerHom k)=cornerHom (Sum.inl k) := by
  apply NonUnitalStarRingHom.ext
  intro r
  change blockPair (Matrix.single k k r) 0=Matrix.single (Sum.inl k) (Sum.inl k) r
  ext (i|i) (j|j) <;> simp [blockPair,Matrix.single]

theorem blockRight_corner (k : κ) :
    (rightCornerStar (R:=R) (ι:=ι)).comp (cornerHom k)=cornerHom (Sum.inr k) := by
  apply NonUnitalStarRingHom.ext
  intro r
  change blockPair 0 (Matrix.single k k r)=Matrix.single (Sum.inr k) (Sum.inr k) r
  ext (i|i) (j|j) <;> simp [blockPair,Matrix.single]

private theorem witt_empty_matrix_zero {d : Type*} [Fintype d] [IsEmpty d] [DecidableEq d] (x : Witt (Matrix d d R)) : x=0 := by
  have h : AddMonoidHom.id (Witt (Matrix d d R))=0 := by
    apply Witt.hom_ext
    intro b
    have he : b.data=HermitianFormData.zeroForm _ :=
      HermitianFormData.ext' (Subsingleton.elim _ _) (Subsingleton.elim _ _) (Subsingleton.elim _ _)
    simp only [AddMonoidHom.id_apply,AddMonoidHom.zero_apply]
    rw [← Witt.ofData_fin b,he,Witt.ofData_zeroForm]
  exact DFunLike.congr_fun h x

theorem flatten_blockLeft (x : Witt A) :
    Witt.flatten R (ι⊕κ) (Witt.map (leftCornerStar (R:=R) (ι:=ι) (κ:=κ)) x)=Witt.flatten R ι x := by
  cases isEmpty_or_nonempty ι with
  | inl h => rw [witt_empty_matrix_zero x,map_zero,map_zero,map_zero]
  | inr h =>
    let k : ι := Classical.choice h
    have h : Witt.map (cornerHom k) (Witt.flatten R ι x)=x :=
      DFunLike.congr_fun (Witt.corner_comp_flatten (R:=R) k) x
    nth_rw 1 [← h]
    rw [← AddMonoidHom.comp_apply (Witt.map (leftCornerStar (R:=R) (ι:=ι) (κ:=κ))),← Witt.map_comp,blockLeft_corner,
      ← AddMonoidHom.comp_apply,Witt.flatten_comp_corner,AddMonoidHom.id_apply]

theorem flatten_blockRight (x : Witt B) :
    Witt.flatten R (ι⊕κ) (Witt.map (rightCornerStar (R:=R) (ι:=ι) (κ:=κ)) x)=Witt.flatten R κ x := by
  cases isEmpty_or_nonempty κ with
  | inl h => rw [witt_empty_matrix_zero x,map_zero,map_zero,map_zero]
  | inr h =>
    let k : κ := Classical.choice h
    have h : Witt.map (cornerHom k) (Witt.flatten R κ x)=x :=
      DFunLike.congr_fun (Witt.corner_comp_flatten (R:=R) k) x
    nth_rw 1 [← h]
    rw [← AddMonoidHom.comp_apply (Witt.map (rightCornerStar (R:=R) (ι:=ι) (κ:=κ))),← Witt.map_comp,blockRight_corner,
      ← AddMonoidHom.comp_apply,Witt.flatten_comp_corner,AddMonoidHom.id_apply]

end Block

section Index

variable {R ι κ : Type*} [NormedRing R] [NormedAlgebra ℂ R] [NormedAlgebra ℝ R] [CompleteSpace R]
    [StarRing R] [StarModule ℂ R] [StarModule ℝ R] [ContinuousStar R]
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

local notation "A" => Matrix ι ι R
local notation "B" => Matrix κ κ R
local notation "D" => Matrix (ι⊕κ) (ι⊕κ) R

local instance matrixNormTopology (d : Type*) [Fintype d] [DecidableEq d] : TopologicalSpace (Matrix d d R) :=
  (@UniformSpace.toTopologicalSpace _ (@PseudoMetricSpace.toUniformSpace _
    (@SeminormedRing.toPseudoMetricSpace _ (@NormedRing.toSeminormedRing _
      (Matrix.linftyOpNormedRing : NormedRing (Matrix d d R))))))

local instance matrixNormStar (d : Type*) [Fintype d] [DecidableEq d] : ContinuousStar (Matrix d d R) :=
  inferInstanceAs (@ContinuousStar (Matrix d d R) instTopologicalSpaceMatrix inferInstance)


omit [NormedAlgebra ℂ R] [NormedAlgebra ℝ R] [CompleteSpace R] [StarRing R] [StarModule ℂ R] [StarModule ℝ R] [ContinuousStar R] in
theorem blockRingHom_bound : ∃ C : ℝ,∀ x : A×B, ‖blockRingHom x‖≤C*‖x‖ := by
  refine ⟨1,fun x => ?_⟩
  rw [one_mul]
  apply norm_le_of_row_sum _ (norm_nonneg _)
  intro i
  rcases i with i|i
  · rw [Fintype.sum_sum_type]
    change (∑ j : ι, ‖x.1 i j‖)+(∑ _j : κ, ‖(0:R)‖)≤ max ‖x.1‖ ‖x.2‖
    simp only [norm_zero,Finset.sum_const_zero,add_zero]
    exact (row_sum_le x.1 i).trans (le_max_left _ _)
  · rw [Fintype.sum_sum_type]
    change (∑ _j : ι, ‖(0:R)‖)+(∑ j : κ, ‖x.2 i j‖)≤ max ‖x.1‖ ‖x.2‖
    simp only [norm_zero,Finset.sum_const_zero,zero_add]
    exact (row_sum_le x.2 i).trans (le_max_right _ _)

omit [NormedAlgebra ℂ R] [CompleteSpace R] [StarRing R] [StarModule ℂ R] [StarModule ℝ R] [ContinuousStar R] in
theorem blockRingHom_smul (r : ℝ) (x : A×B) : blockRingHom (r • x)=r • blockRingHom x := by
  ext (i|i) (j|j)
  · rfl
  · change (0:R)=r • (0:R)
    rw [Algebra.smul_def,mul_zero]
  · change (0:R)=r • (0:R)
    rw [Algebra.smul_def,mul_zero]
  · rfl

def blockLaurent (a : Laurent A) (b : Laurent B) : Laurent D :=
  ringLaurentMap blockRingHom blockRingHom_bound (pairLaurent a b)

theorem finiteIndexClass_block (m : ℕ) (J : A) (K : B)
    (hJ : Jᴴ=J) (hJJ : J*J=1) (hK : Kᴴ=K) (hKK : K*K=1)
    (a : Laurent A) (b : Laurent B) (ha : indexAdmissible m J a) (hb : indexAdmissible m K b)
    (h : indexAdmissible m (J,K) (pairLaurent a b))
    (hc : indexAdmissible m (blockPair J K) (blockLaurent a b)) :
    Witt.flatten R (ι⊕κ) (finiteIndexClass m (blockPair J K)
      (by change (blockPair J K)ᴴ=blockPair J K; simp [blockPair,Matrix.fromBlocks_conjTranspose,hJ,hK])
      (by simp [blockPair,Matrix.fromBlocks_multiply,hJJ,hKK]) (blockLaurent a b) hc)=
      Witt.flatten R ι (finiteIndexClass m J hJ hJJ a ha)+
      Witt.flatten R κ (finiteIndexClass m K hK hKK b hb) := by
  have he := finiteIndexClass_map (blockRingHom (R:=R) (ι:=ι) (κ:=κ)) blockRingHom_star
    blockRingHom_bound blockRingHom_smul m (J,K) (Prod.ext hJ hK) (Prod.ext hJJ hKK)
    (show (blockPair J K)ᴴ=blockPair J K by simp [blockPair,Matrix.fromBlocks_conjTranspose,hJ,hK])
    (show blockPair J K*blockPair J K=1 by simp [blockPair,Matrix.fromBlocks_multiply,hJJ,hKK])
    (pairLaurent a b) h hc
  change Witt.map (ringStarHom blockRingHom blockRingHom_star)
      (finiteIndexClass m (J,K) (Prod.ext hJ hK) (Prod.ext hJJ hKK) (pairLaurent a b) h)=
    finiteIndexClass m (blockPair J K) _ _ (blockLaurent a b) hc at he
  rw [← he,finiteIndexClass_pair m J K hJ hJJ hK hKK a b ha hb h,map_add,map_add]
  let f := ringStarHom (blockRingHom (R:=R) (ι:=ι) (κ:=κ)) blockRingHom_star
  have h₁ : Witt.map f (Witt.map (LTheory.intoFirstStar A B) (finiteIndexClass m J hJ hJJ a ha))=
      Witt.map (leftCornerStar (R:=R) (ι:=ι) (κ:=κ)) (finiteIndexClass m J hJ hJJ a ha) :=
    (DFunLike.congr_fun (Witt.map_comp (LTheory.intoFirstStar A B) f) (finiteIndexClass m J hJ hJJ a ha)).symm
  have h₂ : Witt.map f (Witt.map (LTheory.intoSecondStar A B) (finiteIndexClass m K hK hKK b hb))=
      Witt.map (rightCornerStar (R:=R) (ι:=ι) (κ:=κ)) (finiteIndexClass m K hK hKK b hb) :=
    (DFunLike.congr_fun (Witt.map_comp (LTheory.intoSecondStar A B) f) (finiteIndexClass m K hK hKK b hb)).symm
  rw [h₁,h₂]
  change Witt.flatten R (ι⊕κ) (Witt.map leftCornerStar (finiteIndexClass m J hJ hJJ a ha))+
    Witt.flatten R (ι⊕κ) (Witt.map rightCornerStar (finiteIndexClass m K hK hKK b hb))=_
  rw [flatten_blockLeft,flatten_blockRight]

end Index

end Novikov.BottIndex
