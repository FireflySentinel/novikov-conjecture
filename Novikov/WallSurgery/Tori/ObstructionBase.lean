module

public import Novikov.WallSurgery.Tori.PoincarePair
public import Novikov.WallSurgery.Odd.Statements

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Tori

open _root_.Novikov.Wall (EvenLGroup OddLGroup)
open _root_.Novikov.WallSurgery.Normal (NormalMap)
open _root_.Novikov.WallSurgery.Even (IsPoincarePair DegreeOneData IsFramingOrientation)

def targetChain (j n N : ℕ) : Chains ℤ (targetCover j n).space (N + 1) :=
  Classical.epsilon fun z => IsPoincarePair (1 : FreeAbelian n →* ℤˣ) (targetCover j n)
    (targetBoundary j n : Set (Target j n)) N z

theorem isPoincarePair_targetChain {j n N : ℕ} (hj : 0 < j) (h : N + 1 = j + n) :
    IsPoincarePair (1 : FreeAbelian n →* ℤˣ) (targetCover j n)
      (targetBoundary j n : Set (Target j n)) N (targetChain j n N) :=
  Classical.epsilon_spec (exists_isPoincarePair_target hj h)

section WallGroups

variable (π : Type) [Group π]

def evenCast {a b : ℕ} (h : a = b) :
    EvenLGroup (1 : π →* ℤˣ) a ≃+ EvenLGroup (1 : π →* ℤˣ) b := by
  subst h
  exact AddEquiv.refl _

def oddCast {a b : ℕ} (h : a = b) :
    OddLGroup (1 : π →* ℤˣ) a ≃+ OddLGroup (1 : π →* ℤˣ) b := by
  subst h
  exact AddEquiv.refl _

def wallEven : (j i : ℕ) → EvenLGroup (1 : π →* ℤˣ) (i + j) ≃+ WallLAux π (2 * j) i
  | 0, i => AddEquiv.refl (EvenLGroup (1 : π →* ℤˣ) i)
  | j + 1, i => (evenCast π (Nat.add_right_comm i j 1)).trans (wallEven j (i + 1))

def wallOdd : (j i : ℕ) → OddLGroup (1 : π →* ℤˣ) (i + j) ≃+ WallLAux π (2 * j + 1) i
  | 0, i => AddEquiv.refl (OddLGroup (1 : π →* ℤˣ) i)
  | j + 1, i => (oddCast π (Nat.add_right_comm i j 1)).trans (wallOdd j (i + 1))

def evenWall {m j : ℕ} (h : m = 2 * j) : EvenLGroup (1 : π →* ℤˣ) j ≃+ WallL π m := by
  subst h
  exact (evenCast π (Nat.zero_add j).symm).trans (wallEven π j 0)

def oddWall {m j : ℕ} (h : m = 2 * j + 1) : OddLGroup (1 : π →* ℤˣ) j ≃+ WallL π m := by
  subst h
  exact (oddCast π (Nat.zero_add j).symm).trans (wallOdd π j 0)

end WallGroups

section Obstruction

variable {k n : ℕ}

def LData.normalMap (d : LData k n) : NormalMap.{0} d.1.1.bundle (k + 1 + n) where
  manifold := d.1.2.manifold
  map := d.1.2.map
  stab := d.1.2.stab
  framing := d.1.2.framing

end Obstruction

end Novikov.WallSurgery.Tori
