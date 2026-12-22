module

public import Novikov.WallSurgery.Odd.Defs
public import Novikov.WallSurgery.Odd.Homotopy
public import Novikov.WallSurgery.Odd.Algebra

@[expose] public section

noncomputable section

open Set Function Topology MulOpposite
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Odd

open Novikov.Wall
open Novikov.WallSurgery.Normal
open Novikov.WallSurgery.Even (UniversalCover Cover surgeryKernel)
open Novikov.SmoothCobordism (HandleSphere)

universe u v

section Tube

variable {π : Type} [Group π] {Y : Type v} [TopologicalSpace Y] {M : Type u} [TopologicalSpace M]
  {U : UniversalCover π Y} {φ : C(M, Y)} {k r : ℕ}

theorem LiesOver.unique {ι : Type*} {f : ι → FramedTube U φ k} {i : ι}
    {c : C(HandleSphere (k + 1), HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1)))}
    {g g' : C(HandleSphere (k + 1), Cover U (coreComplementMap f))} (h : LiesOver f i c g)
    (h' : LiesOver f i c g') : g = g' :=
  ContinuousMap.ext fun z => Subtype.ext (Prod.ext
    (Subtype.ext ((h z).1.trans (h' z).1.symm)) ((h z).2.trans (h' z).2.symm))

end Tube

section Choice

variable {n : ℕ} {w : Multiplicative (Fin n → ℤ) →* ℤˣ} {Y : Type v} [TopologicalSpace Y]
  {M : Type u} [TopologicalSpace M] {U : UniversalCover (Multiplicative (Fin n → ℤ)) Y}
  {φ : C(M, Y)} {k r : ℕ}

theorem oddClass_eq_of_tubes {f : Fin r → FramedTube U φ k}
    {m m' p p' : Fin r → C(HandleSphere (k + 1), Cover U (coreComplementMap f))}
    (hm : ∀ i, LiesOver f i (meridian k) (m i)) (hm' : ∀ i, LiesOver f i (meridian k) (m' i))
    (hp : ∀ i, LiesOver f i (parallel k) (p i)) (hp' : ∀ i, LiesOver f i (parallel k) (p' i))
    {A B : SU w k r}
    (hA : ∀ x : Fin r ⊕ Fin r → OrientedGroupRing w,
      ((∑ i, op (x (.inl i)) • (sphereImage (m i) :
          Homology ℤ (Cover U (coreComplementMap f)) k)) +
        ∑ i, op (x (.inr i)) • (sphereImage (p i) :
          Homology ℤ (Cover U (coreComplementMap f)) k)) = 0 ↔
        ∃ y : Fin r → OrientedGroupRing w, x = Matrix.mulVec (blockMatrix A.1) (Sum.elim y 0))
    (hB : ∀ x : Fin r ⊕ Fin r → OrientedGroupRing w,
      ((∑ i, op (x (.inl i)) • (sphereImage (m' i) :
          Homology ℤ (Cover U (coreComplementMap f)) k)) +
        ∑ i, op (x (.inr i)) • (sphereImage (p' i) :
          Homology ℤ (Cover U (coreComplementMap f)) k)) = 0 ↔
        ∃ y : Fin r → OrientedGroupRing w, x = Matrix.mulVec (blockMatrix B.1) (Sum.elim y 0)) :
    OddLGroup.mk A = OddLGroup.mk B := by
  obtain rfl : m = m' := funext fun i => (hm i).unique (hm' i)
  obtain rfl : p = p' := funext fun i => (hp i).unique (hp' i)
  exact oddClass_eq_of_lagrangian A B fun x => (hA x).symm.trans (hB x)

end Choice

section Zero

variable {n : ℕ} {w : Multiplicative (Fin n → ℤ) →* ℤˣ} {Y : Type v} [TopologicalSpace Y]
  {A : Set Y} {U : UniversalCover (Multiplicative (Fin n → ℤ)) Y} {ξ : ProjectionBundle Y}
  {k : ℕ} {z : Chains ℤ U.space (2 * k + 1)}

theorem DegreeOneNormalMap.hasInvariant_zero_of_homotopyEquiv
    (P : DegreeOneNormalMap.{u} w U A ξ k z) (e : ContinuousMap.HomotopyEquiv P.manifold Y)
    (he : ⇑e.toFun = P.map) : P.HasInvariant 0 := by
  have h : e.toFun = P.map := DFunLike.coe_injective he
  refine ⟨h ▸ isConnectedMap_of_homotopyEquiv e k, 0, 1, ?_, oddClass_one.symm⟩
  have hf : coreUnion (fun i : Fin 0 => (i.elim0 : FramedTube U P.map k)) = ∅ :=
    iUnion_of_empty _
  refine ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, ?_, fun i => i.elim0,
    fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun x => ?_⟩
  · rw [range_eq_empty, Submodule.span_empty, ← h]
    exact surgeryKernel_eq_bot U w e k
  · refine ⟨fun _ => ⟨fun i => i.elim0, funext fun i => ?_⟩, fun _ => ?_⟩
    · rcases i with i | i <;> exact i.elim0
    · simp

end Zero

end Novikov.WallSurgery.Odd
