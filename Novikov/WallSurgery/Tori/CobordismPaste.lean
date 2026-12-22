module

public import Novikov.WallSurgery.Tori.CobordismFace

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Tori

open _root_.Novikov.WallSurgery.Normal (StableFraming)

variable {k n : ℕ} {y y' y'' : StructureRep k n}

def cornerSet (k n : ℕ) : Set (Target (k + 1) n) :=
  {z | ‖(z.1 : EuclideanSpace ℝ (Fin (k + 1)))‖ = 1 ∧
    (z.1 : EuclideanSpace ℝ (Fin (k + 1))) (Fin.last k) = 0}

structure Cobordism.PastedSide {a b : StructureRep k n} (c : Cobordism a b) (d : Cobordism y y'')
    where
  incl : C(c.data.2.manifold, d.data.2.manifold)
  isLocalDiffeomorphAt_incl : ∀ w ∉ c.boundarySet,
    IsLocalDiffeomorphAt (manifoldModel (k + 1 + n)) (manifoldModel (k + 1 + n)) ∞ incl w
  fold : C(Target (k + 1) n, Target (k + 1) n)
  homotopic_fold : fold.Homotopic (ContinuousMap.id _)
  map_incl : ∀ w, d.data.2.map (incl w) = fold (c.data.2.map w)
  torus_fold : ∀ z, (fold z).2 = z.2
  coefficient : Coefficient (k + 1) n (equatorBand k)
  stab : ℕ
  framing : StableFraming (manifoldModel (k + 1 + n))
    (coefficient.bundle.pullback c.data.2.map) stab
  framingIso : FramingIso c.data.2.framing framing
  stab_eq : d.data.2.stab = stab
  amb_eq : d.data.1.bundle.amb = coefficient.bundle.amb
  rank_eq : d.data.1.bundle.rank = coefficient.bundle.rank
  frame : unitInterval × c.data.2.manifold →
    (Fin (k + 1 + n) → ℝ) →L[ℝ] (Fin (k + 1 + n) → ℝ)
  continuousOn_frame : ContinuousOn frame {p | p.2 ∉ c.boundarySet}
  frame_zero : ∀ w ∉ c.boundarySet, frame (0, w) = ContinuousLinearMap.id ℝ _
  det_frame : ∀ t, ∀ w ∉ c.boundarySet, (frame (t, w)).det ≠ 0
  shift : C(Target (k + 1) n,
    (Fin d.data.1.bundle.amb → ℝ) →L[ℝ] (Fin coefficient.bundle.amb → ℝ))
  bijOn_shift : ∀ z, BijOn (shift z) {v | d.data.1.bundle.proj (fold z) v = v}
    {v | coefficient.bundle.proj z v = v}
  proj_shift : ∀ z v, coefficient.bundle.proj z (shift z v) =
    shift z (d.data.1.bundle.proj (fold z) v)
  framing_incl : ∀ w ∉ c.boundarySet, ∀ (v : TangentSpace (manifoldModel (k + 1 + n)) w) b u,
    let z := framing.toFun w (v, shift (c.data.2.map w) b, u ∘ Fin.cast stab_eq.symm)
    d.data.2.framing.toFun (incl w)
        (mfderiv (manifoldModel (k + 1 + n)) (manifoldModel (k + 1 + n)) incl w v, b, u) =
      (frame (1, w) z.1, z.2.1 ∘ Fin.cast rank_eq, z.2.2 ∘ Fin.cast stab_eq)

structure Cobordism.Pasting {c : Cobordism y y'} {c' : Cobordism y' y''} {d : Cobordism y y''}
    (m : c.Marking) (m' : c'.Marking) (md : d.Marking) where
  left : c.PastedSide d
  right : c'.PastedSide d
  injective_left : Injective left.incl
  injective_right : Injective right.incl
  range_union : range left.incl ∪ range right.incl = univ
  eq_iff : ∀ p p', left.incl p = right.incl p' ↔ ∃ q, p = m.upper q ∧ p' = m'.lower q
  lower_eq : ∀ q, md.lower q = left.incl (m.lower q)
  upper_eq : ∀ q, md.upper q = right.incl (m'.upper q)

end Novikov.WallSurgery.Tori
