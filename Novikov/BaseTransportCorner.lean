module

public import Novikov.ResolvedStageNaturality

@[expose] public section

noncomputable section

open Matrix Bost Bost.CrossedProduct
open scoped Classical Matrix

namespace Novikov

variable {G A S : Type*} [Group G] [NonUnitalCStarAlgebra A] [MulAction G S]
variable (H : Subgroup G) (β : IsometricAction ℂ H A) [β.PreservesStar]
variable {ι κ : Type*} [Fintype ι] [Fintype κ]


omit [Fintype ι] in
theorem baseTransportMatrix_matches (x : ι → S) {M : Matrix ι ι (CrossedProduct β)} (hM : Matches β x M) :
    Matches (inducedAction H β) x (M.map (cornerCrossedStarAlgMap H β)) := by
  intro i j g hg
  change cornerCrossedMap H β (M i j) g = 0
  by_cases hm : g ∈ H
  · let h : H := ⟨g,hm⟩
    have hh : h • x j ≠ x i := hg
    change cornerCrossedMap H β (M i j) (h : G) = 0
    rw [cornerCrossedMap_apply_in, hM i j h hh, map_zero]
  · exact cornerCrossedMap_apply_out H β (M i j) hm

def baseTransportMatrixMap (x : ι → S) :
    matchingAlgebra β x →⋆ₙₐ[ℂ] matchingAlgebra (inducedAction H β) x where
  toFun M := ⟨M.val.map (cornerCrossedStarAlgMap H β), baseTransportMatrix_matches H β x M.property⟩
  map_zero' := Subtype.ext (Matrix.map_zero _ (map_zero _))
  map_add' M N := Subtype.ext (Matrix.ext fun i j => map_add (cornerCrossedStarAlgMap H β) (M.val i j) (N.val i j))
  map_mul' _ _ := Subtype.ext (Matrix.map_mul (f := cornerCrossedStarAlgMap H β))
  map_smul' c M := Subtype.ext (Matrix.ext fun i j => map_smul (cornerCrossedStarAlgMap H β) c (M.val i j))
  map_star' M := Subtype.ext (Matrix.ext fun i j => map_star (cornerCrossedStarAlgMap H β) (M.val j i))

theorem baseTransportMatrix_natural (e : ι ↪ κ) {x : ι → S} {y : κ → S} (h : ∀ i, y (e i) = x i) :
    (baseTransportMatrixMap H β y).comp (matchingCornerMap β e h) =
      (matchingCornerMap (inducedAction H β) e h).comp (baseTransportMatrixMap H β x) := by
  apply NonUnitalStarAlgHom.ext
  intro M
  apply Subtype.ext
  apply Matrix.ext
  intro k l
  change cornerCrossedStarAlgMap H β (extendMatrix e M.val k l) =
    extendMatrix e (M.val.map (cornerCrossedStarAlgMap H β)) k l
  by_cases hk : k ∈ Set.range e
  · obtain ⟨i,rfl⟩ := hk
    by_cases hl : l ∈ Set.range e
    · obtain ⟨j,rfl⟩ := hl
      rw [extendMatrix_apply, extendMatrix_apply]
      rfl
    · rw [extendMatrix_right_zero _ _ _ _ hl, extendMatrix_right_zero _ _ _ _ hl, map_zero]
  · rw [extendMatrix_left_zero _ _ _ _ hk, extendMatrix_left_zero _ _ _ _ hk, map_zero]

def baseCosetEmbedding : ι ↪ ι × CosetIndex H ({coset H 1} : Finset (DiscreteCosets H)) where
  toFun i := (i,⟨coset H 1,Finset.mem_singleton_self _⟩)
  inj' := by intro i j h; exact congrArg Prod.fst h

theorem reducedPoint_base (s : S) : reducedPoint H (s,coset H 1) = s := by
  unfold reducedPoint
  rw [representative_one, inv_one, one_smul]

def baseResolvedStageMap (x : ι → S) : matchingAlgebra β x →⋆ₙₐ[ℂ]
    matchingAlgebra β (reducedPoint H ∘ positionedCosets H x {coset H 1}) :=
  matchingCornerMap β (baseCosetEmbedding H) (fun i => reducedPoint_base H (x i))

omit [MulAction G S] [β.PreservesStar] in
theorem resolvedEmbedding_base (s t : S) (a : CrossedProduct β) :
    resolvedEmbedding H β (s,coset H 1) (t,coset H 1) a = cornerCrossedMap H β a := by
  apply CrossedProduct.ext
  intro g
  rw [resolvedEmbedding_apply]
  simp [representative_one]

theorem baseResolvedStageMap_eq (x : ι → S) :
    (resolvedCornerStageMap H β x {coset H 1}).comp (baseResolvedStageMap H β x) =
      baseTransportMatrixMap H β x := by
  apply NonUnitalStarAlgHom.ext
  intro M
  apply Subtype.ext
  apply Matrix.ext
  intro i j
  let c : CosetIndex H ({coset H 1} : Finset (DiscreteCosets H)) := ⟨coset H 1,Finset.mem_singleton_self _⟩
  have : Unique (CosetIndex H ({coset H 1} : Finset (DiscreteCosets H))) :=
    { default := c, uniq := fun d => Subtype.ext (Finset.mem_singleton.mp d.property) }
  change (∑ u : CosetIndex H ({coset H 1} : Finset (DiscreteCosets H)),
    ∑ v : CosetIndex H ({coset H 1} : Finset (DiscreteCosets H)),
      resolvedEmbedding H β (x j,v.val) (x i,u.val)
        (extendMatrix (baseCosetEmbedding H) M.val (i,u) (j,v))) = cornerCrossedMap H β (M.val i j)
  simp only [Fintype.sum_unique]
  have hd : (default : CosetIndex H ({coset H 1} : Finset (DiscreteCosets H))) = c :=
    Subtype.ext (Finset.mem_singleton.mp (default : CosetIndex H ({coset H 1} : Finset (DiscreteCosets H))).property)
  rw [hd]
  change resolvedEmbedding H β (x j,coset H 1) (x i,coset H 1)
    (extendMatrix (baseCosetEmbedding H) M.val (baseCosetEmbedding H i) (baseCosetEmbedding H j)) = _
  rw [extendMatrix_apply, resolvedEmbedding_base]


def baseCosetEmbeddingOfMem (L : Finset (DiscreteCosets H)) (h : coset H 1 ∈ L) : ι ↪ ι × CosetIndex H L where
  toFun i := (i,⟨coset H 1,h⟩)
  inj' := by intro i j h; exact congrArg Prod.fst h

def baseResolvedStageMapOfMem (x : ι → S) (L : Finset (DiscreteCosets H)) (h : coset H 1 ∈ L) :
    matchingAlgebra β x →⋆ₙₐ[ℂ] matchingAlgebra β (reducedPoint H ∘ positionedCosets H x L) :=
  matchingCornerMap β (baseCosetEmbeddingOfMem H L h) (fun i => reducedPoint_base H (x i))

theorem baseResolvedStageMapOfMem_transition (x : ι → S) (L : Finset (DiscreteCosets H)) (h : coset H 1 ∈ L) :
    (resolvedStageTransition H β x (K := {coset H 1}) (L := L) (by
      intro c hc; exact (Finset.mem_singleton.mp hc).symm ▸ h)).comp (baseResolvedStageMap H β x) =
        baseResolvedStageMapOfMem H β x L h := by
  apply NonUnitalStarAlgHom.ext
  intro M
  apply Subtype.ext
  change extendMatrix (positionedCosetEmbedding H (K := {coset H 1}) (L := L) _)
    (extendMatrix (baseCosetEmbedding H) M.val) = extendMatrix (baseCosetEmbeddingOfMem H L h) M.val
  rw [extendMatrix_comp]
  rfl

theorem baseResolvedStageMapOfMem_eq (x : ι → S) (L : Finset (DiscreteCosets H)) (h : coset H 1 ∈ L) :
    (resolvedCornerStageMap H β x L).comp (baseResolvedStageMapOfMem H β x L h) =
      baseTransportMatrixMap H β x := by
  rw [← baseResolvedStageMapOfMem_transition H β x L h]
  rw [← NonUnitalStarAlgHom.comp_assoc, resolvedStage_natural, baseResolvedStageMap_eq]

end Novikov
