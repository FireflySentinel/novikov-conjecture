module

public import Novikov.ResolvedRowNaturality

@[expose] public section

noncomputable section

open Bost Bost.CrossedProduct
open scoped Classical Matrix.Norms.Operator

namespace Novikov

variable {G A S : Type*} [Group G] [NonUnitalCStarAlgebra A] [MulAction G S]
    (H : Subgroup G) (β : IsometricAction ℂ H A) [β.PreservesStar]
    {ι : Type*} [Fintype ι]

theorem injective_of_product_components {U V I J : Type*} {P : I → Type*} {Q : J → Type*}
    (a : U ≃ (∀ i, P i)) (b : V ≃ (∀ j, Q j)) (e : I → J)
    (g : ∀ i, P i → Q (e i)) (hg : ∀ i, Function.Injective (g i))
    (f : U → V) (h : ∀ x i, b (f x) (e i)=g i (a x i)) : Function.Injective f := by
  intro x y hxy
  apply a.injective
  funext i
  apply hg i
  rw [← h,← h,hxy]

theorem matchingCorner_injective {κ : Type*} [Fintype κ] (e : ι ↪ κ) (x : ι → S) (y : κ → S)
    (h : ∀ i, y (e i)=x i) :
    Function.Injective (reducedRationalWittMap (matchingCornerMap β e h)) :=
  injective_of_product_components (orbitWittEquiv β x).toEquiv (orbitWittEquiv β y).toEquiv
    (cornerComponent e x y h)
    (fun c => reducedRationalWittMap (componentCorner β e x y h c))
    (fun c => (componentCorner_bijective β e x y h c).injective)
    (reducedRationalWittMap (matchingCornerMap β e h)) (fun a c => orbitWittEquiv_corner β e x y h a c)

theorem baseTransportMatrixMap_injective (x : ι → S) :
    Function.Injective (reducedRationalWittMap (baseTransportMatrixMap H β x)) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro a h
  obtain ⟨L,hL,hz⟩ := baseTransportMatrixMap_zero_stage H β x a h
  have hinj := matchingCorner_injective H β (baseCosetEmbeddingOfMem H L hL) x
    (reducedPoint H ∘ positionedCosets H x L) (fun i=>reducedPoint_base H (x i))
  exact hinj (hz.trans (map_zero _).symm)

def inductionExtraLabels (x : ι → S) (L : Finset (DiscreteCosets H)) :
    ι ⊕ (ι × CosetIndex H L) → S :=
  Sum.elim x (reducedPoint H ∘ positionedCosets H x L)

def inductionIntermediateLabels (x : ι → S) (L : Finset (DiscreteCosets H)) :
    (ι × CosetIndex H L) ⊕ (ι × CosetIndex H L) → S :=
  Sum.elim (reducedPoint H ∘ positionedCosets H x L) (reducedPoint H ∘ positionedCosets H x L)

def inductionBaseEmbedding (L : Finset (DiscreteCosets H)) (h : coset H 1∈L) :
    ι ⊕ (ι × CosetIndex H L) ↪ (ι × CosetIndex H L) ⊕ (ι × CosetIndex H L) where
  toFun := Sum.elim (fun i => Sum.inl (i,⟨coset H 1,h⟩)) Sum.inr
  inj' := by
    rintro (i|i) (j|j) h
    · exact congrArg Sum.inl (congrArg Prod.fst (Sum.inl.inj h))
    · cases h
    · cases h
    · exact congrArg Sum.inr (Sum.inr.inj h)

def inductionIntermediateEmbedding (L : Finset (DiscreteCosets H)) (h : coset H 1∈L) :
    (ι × CosetIndex H L) ⊕ (ι × CosetIndex H L) ↪ (ι ⊕ (ι × CosetIndex H L)) × CosetIndex H L where
  toFun := Sum.elim (fun a => (Sum.inl a.1,a.2)) (fun a => (Sum.inr a,⟨coset H 1,h⟩))
  inj' := by
    rintro (i|i) (j|j) h
    · exact congrArg Sum.inl (Prod.ext (Sum.inl.inj (congrArg Prod.fst h)) (congrArg (fun p : (ι ⊕ (ι × CosetIndex H L)) × CosetIndex H L => p.2) h))
    · cases (congrArg Prod.fst h)
    · cases (congrArg Prod.fst h)
    · exact congrArg Sum.inr (Sum.inr.inj (congrArg Prod.fst h))

omit [Fintype ι] in
theorem inductionBaseEmbedding_label (x : ι → S) (L : Finset (DiscreteCosets H)) (h : coset H 1∈L)
    (i : ι ⊕ (ι × CosetIndex H L)) :
    inductionIntermediateLabels H x L (inductionBaseEmbedding H L h i)=inductionExtraLabels H x L i := by
  rcases i with i|i
  · exact reducedPoint_base H (x i)
  · rfl

omit [Fintype ι] in
theorem inductionIntermediateEmbedding_label (x : ι → S) (L : Finset (DiscreteCosets H))
    (h : coset H 1∈L) (i : (ι × CosetIndex H L) ⊕ (ι × CosetIndex H L)) :
    (reducedPoint H ∘ positionedCosets H (inductionExtraLabels H x L) L)
      (inductionIntermediateEmbedding H L h i)=inductionIntermediateLabels H x L i := by
  rcases i with i|i
  · rfl
  · exact reducedPoint_base H (reducedPoint H (x i.1,i.2.val))

omit [Fintype ι] in
theorem inductionBaseEmbedding_comp (L : Finset (DiscreteCosets H)) (h : coset H 1∈L) :
    (inductionBaseEmbedding H L h : ι ⊕ (ι × CosetIndex H L) ↪ _).trans
      (inductionIntermediateEmbedding H L h)=baseCosetEmbeddingOfMem H L h := by
  apply Function.Embedding.ext
  intro i
  cases i <;> rfl

omit [Fintype ι] in
theorem inductionIntermediateEmbedding_comp (L : Finset (DiscreteCosets H)) (h : coset H 1∈L) :
    (Function.Embedding.inl : ι × CosetIndex H L ↪ (ι × CosetIndex H L) ⊕ (ι × CosetIndex H L)).trans
      (inductionIntermediateEmbedding H L h)=resolvedRowEmbedding H Function.Embedding.inl L := rfl

theorem inductionBaseEmbedding_bijective (x : ι → S) (L : Finset (DiscreteCosets H)) (h : coset H 1∈L) :
    Function.Bijective (reducedRationalWittMap (matchingCornerMap β (inductionBaseEmbedding H L h)
      (inductionBaseEmbedding_label H x L h))) := by
  apply matchingCorner_bijective β (inductionBaseEmbedding H L h) (inductionExtraLabels H x L)
    (inductionIntermediateLabels H x L) (inductionBaseEmbedding_label H x L h)
  rintro (i|i) <;> exact ⟨Sum.inr i,1,one_smul _ _⟩

def inductionBaseStageCorner (x : ι → S) (L : Finset (DiscreteCosets H)) (h : coset H 1∈L) :
    matchingAlgebra β (inductionExtraLabels H x L) →⋆ₙₐ[ℂ]
      matchingAlgebra β (inductionIntermediateLabels H x L) :=
  matchingCornerMap β (inductionBaseEmbedding H L h) (inductionBaseEmbedding_label H x L h)

def inductionIntermediateStageCorner (x : ι → S) (L : Finset (DiscreteCosets H)) (h : coset H 1∈L) :
    matchingAlgebra β (inductionIntermediateLabels H x L) →⋆ₙₐ[ℂ]
      matchingAlgebra β (reducedPoint H ∘ positionedCosets H (inductionExtraLabels H x L) L) :=
  matchingCornerMap β (inductionIntermediateEmbedding H L h) (inductionIntermediateEmbedding_label H x L h)

def inductionOldStageCorner (x : ι → S) (L : Finset (DiscreteCosets H)) :
    matchingAlgebra β (reducedPoint H ∘ positionedCosets H x L) →⋆ₙₐ[ℂ]
      matchingAlgebra β (inductionIntermediateLabels H x L) :=
  matchingCornerMap β Function.Embedding.inl (fun _=>rfl)

theorem inductionBaseStageCorner_comp (x : ι → S) (L : Finset (DiscreteCosets H)) (h : coset H 1∈L) :
    (inductionIntermediateStageCorner H β x L h).comp (inductionBaseStageCorner H β x L h)=
      baseResolvedStageMapOfMem H β (inductionExtraLabels H x L) L h := by
  apply NonUnitalStarAlgHom.ext
  intro M
  apply Subtype.ext
  change extendMatrix (inductionIntermediateEmbedding H L h) (extendMatrix (inductionBaseEmbedding H L h) M.val)=
    extendMatrix (baseCosetEmbeddingOfMem H L h) M.val
  rw [extendMatrix_comp,inductionBaseEmbedding_comp]

theorem inductionOldStageCorner_comp (x : ι → S) (L : Finset (DiscreteCosets H)) (h : coset H 1∈L) :
    (inductionIntermediateStageCorner H β x L h).comp (inductionOldStageCorner H β x L)=
      resolvedRowCorner H β Function.Embedding.inl (inductionExtraLabels H x L) L := by
  apply NonUnitalStarAlgHom.ext
  intro M
  apply Subtype.ext
  change extendMatrix (inductionIntermediateEmbedding H L h) (extendMatrix Function.Embedding.inl M.val)=
    extendMatrix (resolvedRowEmbedding H Function.Embedding.inl L) M.val
  rw [extendMatrix_comp,inductionIntermediateEmbedding_comp]

theorem inductionStage_lift_resolved (x : ι → S) (L : Finset (DiscreteCosets H))
    (h : coset H 1∈L) (a : ReducedRationalWitt (matchingAlgebra β
      (reducedPoint H ∘ positionedCosets H x L))) :
    ∃ b : ReducedRationalWitt (matchingAlgebra β (inductionExtraLabels H x L)),
      reducedRationalWittMap (baseTransportMatrixMap H β (inductionExtraLabels H x L)) b=
        reducedRationalWittMap
          (matchingCornerMap (inducedAction H β) Function.Embedding.inl
            (x:=x) (y:=inductionExtraLabels H x L) (fun _=>rfl))
          (reducedRationalWittMap (resolvedCornerStageMap H β x L) a) := by
  let y := inductionExtraLabels H x L
  let B := inductionBaseStageCorner H β x L h
  let W := inductionIntermediateStageCorner H β x L h
  let I := inductionOldStageCorner H β x L
  let C := resolvedCornerStageMap H β y L
  let v := reducedRationalWittMap I a
  have hv : ∃ b, reducedRationalWittMap B b=v :=
    (inductionBaseEmbedding_bijective H β x L h).surjective v
  let b := Classical.choose hv
  have hb := Classical.choose_spec hv
  refine ⟨b,?_⟩
  calc
    _ = reducedRationalWittMap C
      (reducedRationalWittMap (baseResolvedStageMapOfMem H β y L h) b) :=
      (reducedWittMap_comp_apply_eq (baseResolvedStageMapOfMem H β y L h) C
        (baseTransportMatrixMap H β y) (baseResolvedStageMapOfMem_eq H β y L h) b).symm
    _ = reducedRationalWittMap C (reducedRationalWittMap W (reducedRationalWittMap B b)) :=
      congrArg (reducedRationalWittMap C) ((reducedWittMap_comp_apply_eq B W
        (baseResolvedStageMapOfMem H β y L h) (inductionBaseStageCorner_comp H β x L h) b).symm)
    _ = reducedRationalWittMap C (reducedRationalWittMap W (reducedRationalWittMap I a)) :=
      congrArg (fun z => reducedRationalWittMap C (reducedRationalWittMap W z)) hb
    _ = reducedRationalWittMap C (reducedRationalWittMap (resolvedRowCorner H β Function.Embedding.inl y L) a) :=
      congrArg (reducedRationalWittMap C) (reducedWittMap_comp_apply_eq I W
        (resolvedRowCorner H β Function.Embedding.inl y L) (inductionOldStageCorner_comp H β x L h) a)
    _ = _ := reducedWittMap_square_apply _ _ _ _
      (resolvedCornerStageMap_row_natural H β Function.Embedding.inl y L) a

theorem baseTransportMatrixMap_stage_surjective (x : ι → S)
    (a : ReducedRationalWitt (matchingAlgebra (inducedAction H β) x)) :
    ∃ L : Finset (DiscreteCosets H), ∃ b : ReducedRationalWitt (matchingAlgebra β (inductionExtraLabels H x L)),
      reducedRationalWittMap (baseTransportMatrixMap H β (inductionExtraLabels H x L)) b=
        reducedRationalWittMap
          (matchingCornerMap (inducedAction H β) Function.Embedding.inl
            (x:=x) (y:=inductionExtraLabels H x L) (fun _=>rfl)) a := by
  let Hlift := finiteTransportRationalWittLift H β x a
  let K := Classical.choose Hlift
  let c := Classical.choose (Classical.choose_spec Hlift)
  have hc := Classical.choose_spec (Classical.choose_spec Hlift)
  let L := K ∪ {coset H 1}
  have hKL : K⊆L := Finset.subset_union_left
  have hbase : coset H 1∈L := Finset.mem_union_right _ (Finset.mem_singleton_self _)
  let d := reducedRationalWittMap (resolvedStageTransition H β x hKL) c
  have hd : reducedRationalWittMap (resolvedCornerStageMap H β x L) d=a :=
    (reducedWittMap_comp_apply_eq (resolvedStageTransition H β x hKL)
      (resolvedCornerStageMap H β x L) (resolvedCornerStageMap H β x K)
      (resolvedStage_natural H β x hKL) c).trans hc
  let Hstage := inductionStage_lift_resolved H β x L hbase d
  let b := Classical.choose Hstage
  have hb := Classical.choose_spec Hstage
  exact ⟨L,b,hb.trans (congrArg _ hd)⟩

end Novikov
