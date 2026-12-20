module

public import Novikov.MatchingCorner
public import Novikov.ReducedWittStableContinuity

@[expose] public section

noncomputable section

open Bost Bost.CrossedProduct
open scoped Matrix.Norms.Operator

namespace Novikov

variable {G A S : Type*} [Group G] [NonUnitalCStarAlgebra A] [MulAction G S]
variable (H : Subgroup G) (β : IsometricAction ℂ H A) [β.PreservesStar]
variable {ι : Type*} [Fintype ι]

def cosetIndexEmbedding {K L : Finset (DiscreteCosets H)} (h : K ⊆ L) :
    CosetIndex H K ↪ CosetIndex H L where
  toFun c := ⟨c.val, h c.property⟩
  inj' := by
    intro a b hab
    apply Subtype.ext
    exact congrArg (fun c : CosetIndex H L => c.val) hab

def positionedCosetEmbedding {K L : Finset (DiscreteCosets H)} (h : K ⊆ L) :
    ι × CosetIndex H K ↪ ι × CosetIndex H L where
  toFun ic := (ic.1, cosetIndexEmbedding H h ic.2)
  inj' := by
    intro a b hab
    apply Prod.ext
    · exact congrArg (fun q : ι × CosetIndex H L => q.1) hab
    · exact (cosetIndexEmbedding H h).injective (congrArg (fun q : ι × CosetIndex H L => q.2) hab)

def resolvedStageTransition (x : ι → S) {K L : Finset (DiscreteCosets H)} (h : K ⊆ L) :
    matchingAlgebra β (reducedPoint H ∘ positionedCosets H x K) →⋆ₙₐ[ℂ]
      matchingAlgebra β (reducedPoint H ∘ positionedCosets H x L) :=
  matchingCornerMap β (positionedCosetEmbedding H h) (fun _ => rfl)

theorem resolvedStage_natural (x : ι → S) {K L : Finset (DiscreteCosets H)} (h : K ⊆ L) :
    (resolvedCornerStageMap H β x L).comp (resolvedStageTransition H β x h) =
      resolvedCornerStageMap H β x K := by
  classical
  apply NonUnitalStarAlgHom.ext
  intro M
  apply Subtype.ext
  apply Matrix.ext
  intro i j
  let e := cosetIndexEmbedding H h
  let e' : ι × CosetIndex H K ↪ ι × CosetIndex H L := positionedCosetEmbedding H h
  let f (c d : CosetIndex H K) := resolvedEmbedding H β (x j,d.val) (x i,c.val) (M.val (i,c) (j,d))
  let F (c d : CosetIndex H L) := resolvedEmbedding H β (x j,d.val) (x i,c.val)
    (extendMatrix e' M.val (i,c) (j,d))
  change (∑ c : CosetIndex H L, ∑ d : CosetIndex H L, F c d) = ∑ c : CosetIndex H K, ∑ d : CosetIndex H K, f c d
  have hF (c d : CosetIndex H K) : F (e c) (e d) = f c d := by
    dsimp [F, f, e]
    change resolvedEmbedding H β _ _ (extendMatrix e' M.val (e' (i,c)) (e' (j,d))) = _
    rw [extendMatrix_apply]
    rfl
  have hleft (c d : CosetIndex H L) (hc : c ∉ Set.range e) : F c d = 0 := by
    dsimp [F]
    rw [extendMatrix_left_zero, map_zero]
    rintro ⟨a, ha⟩
    exact hc ⟨a.2, congrArg Prod.snd ha⟩
  have hright (c d : CosetIndex H L) (hd : d ∉ Set.range e) : F c d = 0 := by
    dsimp [F]
    rw [extendMatrix_right_zero, map_zero]
    rintro ⟨a, ha⟩
    exact hd ⟨a.2, congrArg Prod.snd ha⟩
  have hsum (c : CosetIndex H K) :
      (∑ d : CosetIndex H L, F (e c) d) = ∑ d : CosetIndex H K, f c d := by
    calc
      _ = ∑ d ∈ Finset.univ.map e, F (e c) d := by
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro d _ hd
        apply hright
        rintro ⟨a, rfl⟩
        exact hd (Finset.mem_map.mpr ⟨a, Finset.mem_univ _, rfl⟩)
      _ = _ := by rw [Finset.sum_map]; simp only [hF]
  calc
    _ = ∑ c ∈ Finset.univ.map e, ∑ d : CosetIndex H L, F c d := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro c _ hc
      apply Finset.sum_eq_zero
      intro d _
      apply hleft
      rintro ⟨a, rfl⟩
      exact hc (Finset.mem_map.mpr ⟨a, Finset.mem_univ _, rfl⟩)
    _ = _ := by rw [Finset.sum_map]; simp only [hsum]

def resolvedStageEquiv (x : ι → S) (L : Finset (DiscreteCosets H)) :
    matchingAlgebra β (reducedPoint H ∘ positionedCosets H x L) ≃⋆ₐ[ℂ] collapsedAlgebra H β x L :=
  (resolvedMatrixAlgEquiv H β (positionedCosets H x L)).trans (collapsedAlgebraEquiv H β x L)

theorem resolvedStageEquiv_inclusion (x : ι → S) (L : Finset (DiscreteCosets H)) :
    (nonUnitalStageInclusion (collapsedAlgebra H β x) L).comp (resolvedStageEquiv H β x L).toNonUnitalStarAlgHom =
      resolvedCornerStageMap H β x L := by
  apply NonUnitalStarAlgHom.ext
  intro M
  rfl

theorem resolvedStageEquiv_natural (x : ι → S) {K L : Finset (DiscreteCosets H)} (h : K ⊆ L) :
    (resolvedStageEquiv H β x L).toNonUnitalStarAlgHom.comp (resolvedStageTransition H β x h) =
      (nonUnitalStageTransition (collapsedAlgebra H β x) (collapsedAlgebra_mono H β x h)).comp
        (resolvedStageEquiv H β x K).toNonUnitalStarAlgHom := by
  apply NonUnitalStarAlgHom.ext
  intro M
  apply Subtype.ext
  change resolvedCornerStageMap H β x L (resolvedStageTransition H β x h M) =
    resolvedCornerStageMap H β x K M
  exact DFunLike.congr_fun (resolvedStage_natural H β x h) M

end Novikov
