module

public import Novikov.FiniteResolvedWitt
public import Novikov.MatchingOrbitMorita
public import Novikov.ResolvedWittSystem
public import Novikov.BaseTransportCorner

@[expose] public section

noncomputable section

open Bost Bost.CrossedProduct
open scoped Classical Matrix.Norms.Operator

namespace Novikov

variable {G A S : Type*} [Group G] [NonUnitalCStarAlgebra A] [MulAction G S]
    (H : Subgroup G) (β : IsometricAction ℂ H A) [β.PreservesStar]
    {ι κ : Type*} [Fintype ι] [Fintype κ]

def resolvedRowEmbedding (e : ι ↪ κ) (L : Finset (DiscreteCosets H)) :
    ι × CosetIndex H L ↪ κ × CosetIndex H L where
  toFun a := (e a.1,a.2)
  inj' := by
    intro a b h
    exact Prod.ext (e.injective (congrArg Prod.fst h)) (congrArg (fun p : κ × CosetIndex H L => p.2) h)

def resolvedRowCorner (e : ι ↪ κ) (y : κ → S) (L : Finset (DiscreteCosets H)) :
    matchingAlgebra β (reducedPoint H ∘ positionedCosets H (y ∘ e) L) →⋆ₙₐ[ℂ]
      matchingAlgebra β (reducedPoint H ∘ positionedCosets H y L) :=
  matchingCornerMap β (resolvedRowEmbedding H e L) (fun _=>rfl)

theorem resolvedCornerStageMap_row_natural (e : ι ↪ κ) (y : κ → S) (L : Finset (DiscreteCosets H)) :
    (resolvedCornerStageMap H β y L).comp (resolvedRowCorner H β e y L)=
      (matchingCornerMap (inducedAction H β) e (x:=y ∘ e) (y:=y) (fun _=>rfl)).comp
        (resolvedCornerStageMap H β (y ∘ e) L) := by
  apply NonUnitalStarAlgHom.ext
  intro M
  apply Subtype.ext
  apply Matrix.ext
  intro i j
  let E := resolvedRowEmbedding H e L
  change (∑ u : CosetIndex H L, ∑ v : CosetIndex H L,
    resolvedEmbedding H β (y j,v.val) (y i,u.val) (extendMatrix E M.val (i,u) (j,v)))=
    extendMatrix e (resolvedCornerStageMap H β (y ∘ e) L M).val i j
  by_cases hi : i∈Set.range e
  · obtain ⟨i,rfl⟩ := hi
    by_cases hj : j∈Set.range e
    · obtain ⟨j,rfl⟩ := hj
      rw [extendMatrix_apply]
      apply Finset.sum_congr rfl
      intro u _
      apply Finset.sum_congr rfl
      intro v _
      change resolvedEmbedding H β _ _ (extendMatrix E M.val (E (i,u)) (E (j,v)))=_
      rw [extendMatrix_apply]
      rfl
    · rw [extendMatrix_right_zero _ _ _ _ hj]
      apply Finset.sum_eq_zero
      intro u _
      apply Finset.sum_eq_zero
      intro v _
      rw [extendMatrix_right_zero,map_zero]
      rintro ⟨a,ha⟩
      exact hj ⟨a.1,congrArg Prod.fst ha⟩
  · rw [extendMatrix_left_zero _ _ _ _ hi]
    apply Finset.sum_eq_zero
    intro u _
    apply Finset.sum_eq_zero
    intro v _
    rw [extendMatrix_left_zero,map_zero]
    rintro ⟨a,ha⟩
    exact hi ⟨a.1,congrArg Prod.fst ha⟩

section DirectedStage

variable {I V : Type*} [Preorder I] [DecidableEq I] [IsDirectedOrder I] [AddCommGroup V]
    (F : I → Type*) [∀ i, AddCommGroup (F i)]
    (t : ∀ i j, i≤j → F i →+ F j) [DirectedSystem F (fun i j h=>t i j h)]

theorem directedStage_zero (E : AddCommGroup.DirectLimit F t ≃+ V) (i : I) (a : F i)
    (h : E (AddCommGroup.DirectLimit.of F t i a)=0) :
    ∃ j, ∃ hij : i≤j, t i j hij a=0 := by
  have hz : AddCommGroup.DirectLimit.of F t i a=0 := by
    apply E.injective
    exact h.trans (map_zero E).symm
  exact AddCommGroup.DirectLimit.of.zero_exact i a hz

theorem directedBase_zero_stage {U : Type*} [AddCommGroup U] (i₀ : I) (P : I → Prop)
    (hP : ∀ (i : I), (i₀ ≤ i) → P i) (g : ∀ (i : I), P i → (U →+ F i))
    (htrans : ∀ (i : I) (h : i₀ ≤ i) (a : U), t i₀ i h (g i₀ (hP i₀ le_rfl) a)=g i (hP i h) a)
    (E : AddCommGroup.DirectLimit F t ≃+ V) (a : U)
    (h : E (AddCommGroup.DirectLimit.of F t i₀ (g i₀ (hP i₀ le_rfl) a))=0) :
    ∃ j, ∃ hj : P j, g j hj a=0 := by
  obtain ⟨j,hij,hz⟩ := directedStage_zero F t E i₀ (g i₀ (hP i₀ le_rfl) a) h
  exact ⟨j,hP j hij,(htrans j hij a).symm.trans hz⟩

end DirectedStage

abbrev ResolvedWittStageGroup (x : ι → S) (L : Finset (DiscreteCosets H)) : Type _ :=
  ReducedRationalWitt (matchingAlgebra β (reducedPoint H ∘ positionedCosets H x L))

theorem resolvedWittStage_zero (x : ι → S) (L : Finset (DiscreteCosets H))
    (a : ResolvedWittStageGroup H β x L)
    (h : reducedRationalWittMap (resolvedCornerStageMap H β x L) a=0) :
    ∃ K, ∃ hLK : L⊆K, resolvedWittStageTransition H β x L K hLK a=0 := by
  have he : resolvedWittLimitEquiv H β x
      (AddCommGroup.DirectLimit.of (ResolvedWittStageGroup H β x)
        (resolvedWittStageTransition H β x) L a)=0 :=
    (resolvedWittLimitEquiv_of H β x L a).trans h
  exact directedStage_zero (ResolvedWittStageGroup H β x) (resolvedWittStageTransition H β x)
    (resolvedWittLimitEquiv H β x) L a he

theorem baseTransportMatrixMap_zero_stage (x : ι → S)
    (a : ReducedRationalWitt (matchingAlgebra β x))
    (h : reducedRationalWittMap (baseTransportMatrixMap H β x) a=0) :
    ∃ L : Finset (DiscreteCosets H), ∃ hbase : coset H 1∈L,
      reducedRationalWittMap (baseResolvedStageMapOfMem H β x L hbase) a=0 := by
  let L₀ : Finset (DiscreteCosets H) := {coset H 1}
  let hP (L : Finset (DiscreteCosets H)) (hL : L₀⊆L) : coset H 1∈L := hL (Finset.mem_singleton_self _)
  let g (L : Finset (DiscreteCosets H)) (hL : coset H 1∈L) :=
    reducedRationalWittMap (baseResolvedStageMapOfMem H β x L hL)
  have htrans (L : Finset (DiscreteCosets H)) (hL : L₀⊆L)
      (b : ReducedRationalWitt (matchingAlgebra β x)) :
      resolvedWittStageTransition H β x L₀ L hL (g L₀ (Finset.mem_singleton_self _) b)=g L (hP L hL) b :=
    reducedWittMap_comp_apply_eq (baseResolvedStageMap H β x)
      (resolvedStageTransition H β x hL) (baseResolvedStageMapOfMem H β x L (hP L hL))
      (baseResolvedStageMapOfMem_transition H β x L (hP L hL)) b
  have hz : resolvedWittLimitEquiv H β x
      (AddCommGroup.DirectLimit.of (ResolvedWittStageGroup H β x) (resolvedWittStageTransition H β x)
        L₀ (g L₀ (Finset.mem_singleton_self _) a))=0 :=
    (resolvedWittLimitEquiv_of H β x L₀ (g L₀ (Finset.mem_singleton_self _) a)).trans
      ((reducedWittMap_comp_apply_eq (baseResolvedStageMap H β x)
      (resolvedCornerStageMap H β x L₀) (baseTransportMatrixMap H β x)
      (baseResolvedStageMap_eq H β x) a).trans h)
  exact directedBase_zero_stage (ResolvedWittStageGroup H β x) (resolvedWittStageTransition H β x)
    L₀ (fun L => coset H 1∈L) hP g htrans (resolvedWittLimitEquiv H β x) a hz

end Novikov
