module

public import Novikov.InducedTransportProjectiveLift
public import Novikov.ReducedFormationContinuity

@[expose] public section

noncomputable section

open Bost Bost.CrossedProduct
open scoped Classical Matrix.Norms.Operator

namespace Novikov.InducedTransportProjective

section Monotone

variable {U : Type} [NonUnitalNormedRing U] [NormedSpace ℂ U] [completeU : CompleteSpace U]
    [StarRing U] [starU : ContinuousStar U] [IsScalarTower ℂ U U] [SMulCommClass ℂ U U] [StarModule ℂ U]
    {J : Type} [SemilatticeSup J] [Nonempty J]

private theorem monotoneStage_zero (C : J → NonUnitalStarSubalgebra ℂ U) (hM : Monotone C)
    (hDense : Dense (⋃ J, (C J : Set U))) (hClosed : ∀ J, IsClosed (C J : Set U))
    (n : ℤ) (i : J) (b : ReducedProjectiveRationalL (C i) n)
    (hb : reducedProjectiveRationalLMap (nonUnitalStageInclusion C i) n b=0) :
    ∃ l, ∃ hil : i≤l, reducedProjectiveRationalLMap (nonUnitalStageTransition C (hM hil)) n b=0 := by
  have hD : Directed (· ≤ ·) C := fun j k => ⟨j⊔k,hM le_sup_left,hM le_sup_right⟩
  obtain ⟨j,hij,hj⟩ := ReducedProjectiveRationalL.exists_stage_zero_of_map_zero
    (completeA:=completeU) (starA:=starU) C hD hDense hClosed n i b hb
  let l := i ⊔ j
  have hil : i≤l := le_sup_left
  have hjl : j≤l := le_sup_right
  let f := nonUnitalStageTransition C hij
  let g := nonUnitalStageTransition C (hM hjl)
  let t := nonUnitalStageTransition C (hM hil)
  have ht : g.comp f=t := by
    apply NonUnitalStarAlgHom.ext
    intro a
    rfl
  refine ⟨l,hil,?_⟩
  calc
    _ = reducedProjectiveRationalLMap g n (reducedProjectiveRationalLMap f n b) :=
      (map_comp_apply_eq f g t ht n b).symm
    _ = reducedProjectiveRationalLMap g n 0 := congrArg (reducedProjectiveRationalLMap g n) hj
    _ = 0 := (reducedProjectiveRationalLMap g n).map_zero

end Monotone

variable {G A S : Type} [Group G] [NonUnitalCStarAlgebra A] [MulAction G S]
    (H : Subgroup G) (β : IsometricAction ℂ H A) [β.PreservesStar]
    {ι : Type} [Fintype ι]

private theorem collapsedStage_zero (x : ι → S) (L : Finset (DiscreteCosets H)) (n : ℤ)
    (b : ReducedProjectiveRationalL (collapsedAlgebra H β x L) n)
    (hb : reducedProjectiveRationalLMap (nonUnitalStageInclusion (collapsedAlgebra H β x) L) n b=0) :
    ∃ T, ∃ hLT : L⊆T, reducedProjectiveRationalLMap
      (nonUnitalStageTransition (collapsedAlgebra H β x) (collapsedAlgebra_mono H β x hLT)) n b=0 := by
  let U := ↥(matchingAlgebra (inducedAction H β) x)
  let C : Finset (DiscreteCosets H) → NonUnitalStarSubalgebra ℂ U := collapsedAlgebra H β x
  have hcomplete : CompleteSpace U := inducedMatchingComplete H β x
  have hstar : ContinuousStar U := inducedMatchingStar H β x
  have hM : Monotone C := fun _ _ h => collapsedAlgebra_mono H β x h
  have hDense : Dense (⋃ J, (C J : Set U)) := collapsedAlgebra_dense H β x
  have hClosed : ∀ J, IsClosed (C J : Set U) := collapsedAlgebra_closed H β x
  exact monotoneStage_zero (U:=U) (completeU:=hcomplete) (starU:=hstar) C hM hDense hClosed n L b hb

private theorem resolvedStageCollapse_zero (x : ι → S) (L : Finset (DiscreteCosets H)) (n : ℤ)
    (a : ReducedProjectiveRationalL (matchingAlgebra β (reducedPoint H ∘ positionedCosets H x L)) n)
    (ha : reducedProjectiveRationalLMap (resolvedCornerStageMap H β x L) n a=0) :
    reducedProjectiveRationalLMap (nonUnitalStageInclusion (collapsedAlgebra H β x) L) n
      (mapEquiv (resolvedStageEquiv H β x L) n a)=0 := by
  let C := collapsedAlgebra H β x
  let R := matchingAlgebra β (reducedPoint H ∘ positionedCosets H x L)
  let U := matchingAlgebra (inducedAction H β) x
  let e : R ≃⋆ₐ[ℂ] C L := resolvedStageEquiv H β x L
  let j : C L →⋆ₙₐ[ℂ] U := nonUnitalStageInclusion C L
  let m : R →⋆ₙₐ[ℂ] U := resolvedCornerStageMap H β x L
  have he : j.comp e.toNonUnitalStarAlgHom=m := resolvedStageEquiv_inclusion H β x L
  have hpa := mapEquiv_comp_apply_eq (A:=R) (B:=C L) (C:=U) e j m he n a
  exact hpa.trans ha

private theorem resolvedStageTransition_zero (x : ι → S) {L T : Finset (DiscreteCosets H)}
    (hLT : L⊆T) (n : ℤ)
    (a : ReducedProjectiveRationalL (matchingAlgebra β (reducedPoint H ∘ positionedCosets H x L)) n)
    (ha : reducedProjectiveRationalLMap
      (nonUnitalStageTransition (collapsedAlgebra H β x) (collapsedAlgebra_mono H β x hLT)) n
      (mapEquiv (resolvedStageEquiv H β x L) n a)=0) :
    reducedProjectiveRationalLMap (resolvedStageTransition H β x hLT) n a=0 := by
  let C := collapsedAlgebra H β x
  let R (J : Finset (DiscreteCosets H)) := matchingAlgebra β (reducedPoint H ∘ positionedCosets H x J)
  let e : R L ≃⋆ₐ[ℂ] C L := resolvedStageEquiv H β x L
  let e' : R T ≃⋆ₐ[ℂ] C T := resolvedStageEquiv H β x T
  let f : R L →⋆ₙₐ[ℂ] R T := resolvedStageTransition H β x hLT
  let g : C L →⋆ₙₐ[ℂ] C T := nonUnitalStageTransition C (collapsedAlgebra_mono H β x hLT)
  have hsq : e'.toNonUnitalStarAlgHom.comp f=g.comp e.toNonUnitalStarAlgHom :=
    resolvedStageEquiv_natural H β x hLT
  exact map_zero_via_equiv_square (A:=R L) (B:=R T) (C:=C L) (D:=C T) e e' f g hsq n a ha

theorem resolvedStage_zero (x : ι → S) (L : Finset (DiscreteCosets H)) (n : ℤ)
    (a : ReducedProjectiveRationalL (matchingAlgebra β (reducedPoint H ∘ positionedCosets H x L)) n)
    (ha : reducedProjectiveRationalLMap (resolvedCornerStageMap H β x L) n a=0) :
    ∃ K, ∃ hLK : L⊆K, reducedProjectiveRationalLMap (resolvedStageTransition H β x hLK) n a=0 := by
  let b := mapEquiv (resolvedStageEquiv H β x L) n a
  let Hzero := collapsedStage_zero H β x L n b (resolvedStageCollapse_zero H β x L n a ha)
  let T := Classical.choose Hzero
  let hLT : L⊆T := Classical.choose (Classical.choose_spec Hzero)
  have hT := Classical.choose_spec (Classical.choose_spec Hzero)
  exact ⟨T,hLT,resolvedStageTransition_zero H β x hLT n a hT⟩

theorem baseTransportMatrixMap_injective (x : ι → S) (n : ℤ) :
    Function.Injective (reducedProjectiveRationalLMap (baseTransportMatrixMap H β x) n) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro a ha
  let L : Finset (DiscreteCosets H) := {coset H 1}
  have hb : reducedProjectiveRationalLMap (resolvedCornerStageMap H β x L) n
      (reducedProjectiveRationalLMap (baseResolvedStageMap H β x) n a)=0 :=
    (map_comp_apply_eq (baseResolvedStageMap H β x) (resolvedCornerStageMap H β x L)
      (baseTransportMatrixMap H β x) (baseResolvedStageMap_eq H β x) n a).trans ha
  obtain ⟨K,hLK,hz⟩ := resolvedStage_zero H β x L n
    (reducedProjectiveRationalLMap (baseResolvedStageMap H β x) n a) hb
  have hbase : coset H 1∈K := hLK (Finset.mem_singleton_self _)
  have hz' : reducedProjectiveRationalLMap (baseResolvedStageMapOfMem H β x K hbase) n a=0 :=
    (map_comp_apply_eq (baseResolvedStageMap H β x) (resolvedStageTransition H β x hLK)
      (baseResolvedStageMapOfMem H β x K hbase) (baseResolvedStageMapOfMem_transition H β x K hbase) n a).symm.trans hz
  have hinj := matchingCorner_injective β (baseCosetEmbeddingOfMem H K hbase) x
    (reducedPoint H ∘ positionedCosets H x K) (fun i=>reducedPoint_base H (x i)) n
  exact hinj (hz'.trans (map_zero _).symm)

end Novikov.InducedTransportProjective
