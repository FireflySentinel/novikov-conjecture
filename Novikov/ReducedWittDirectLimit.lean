module

public import Novikov.ReducedWittMonotoneLimit

@[expose] public section

noncomputable section

namespace Novikov

variable {A : Type*} [NonUnitalNormedRing A] [NormedSpace ℂ A]
  [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [StarRing A] [StarModule ℂ A] [ContinuousStar A]
  [CompleteSpace A]
variable {I : Type*} [Nonempty I] (S : I → NonUnitalStarSubalgebra ℂ A)

abbrev ReducedWittStage := Set.range S

instance : Nonempty (ReducedWittStage S) := by
  obtain ⟨i⟩ := (inferInstance : Nonempty I)
  exact ⟨⟨S i, ⟨i, rfl⟩⟩⟩

noncomputable instance : DecidableEq (ReducedWittStage S) := Classical.decEq _

abbrev ReducedWittStageLimit := MonotoneReducedWittLimit (fun i : ReducedWittStage S => i.val) (fun _ _ h => h)

omit [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [StarModule ℂ A]
  [ContinuousStar A] [CompleteSpace A] [Nonempty I] in
theorem directed_reducedWittStage (hD : Directed (· ≤ ·) S) :
    Directed (· ≤ ·) (fun i : ReducedWittStage S => i.val) := by
  rintro ⟨_, i, rfl⟩ ⟨_, j, rfl⟩
  obtain ⟨k, hik, hjk⟩ := hD i j
  exact ⟨⟨S k, ⟨k, rfl⟩⟩, hik, hjk⟩

omit [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [StarModule ℂ A]
  [ContinuousStar A] [CompleteSpace A] [Nonempty I] in
theorem reducedWittStage_union :
    (⋃ i : ReducedWittStage S, (i.val : Set A)) = ⋃ i, (S i : Set A) := by
  ext a
  constructor
  · intro ha
    obtain ⟨⟨_, i, rfl⟩, hi⟩ := Set.mem_iUnion.mp ha
    exact Set.mem_iUnion.mpr ⟨i, hi⟩
  · intro ha
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp ha
    exact Set.mem_iUnion.mpr ⟨⟨S i, ⟨i, rfl⟩⟩, hi⟩

def reducedWittStageLimitEquiv (hD : Directed (· ≤ ·) S)
    (hDense : Dense (⋃ i, (S i : Set A))) (hClosed : ∀ i, IsClosed (S i : Set A)) :
    ReducedWittStageLimit S ≃+ ReducedRationalWitt A := by
  let T (i : ReducedWittStage S) := i.val
  have hD' : Directed (· ≤ ·) T := directed_reducedWittStage S hD
  have hDense' : Dense (⋃ i, (T i : Set A)) := by
    change Dense (⋃ i : ReducedWittStage S, (i.val : Set A))
    rwa [reducedWittStage_union]
  have hClosed' (i : ReducedWittStage S) : IsClosed (T i : Set A) := by
    obtain ⟨i, j, rfl⟩ := i
    exact hClosed j
  letI : IsDirectedOrder (ReducedWittStage S) := ⟨hD'⟩
  exact monotoneReducedWittLimitEquiv T (fun _ _ h => h) hDense' hClosed'

end Novikov
