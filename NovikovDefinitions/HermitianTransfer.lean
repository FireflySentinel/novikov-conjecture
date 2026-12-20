module

public import NovikovDefinitions.BlockNorm
public import NovikovDefinitions.Correction
public import NovikovDefinitions.GradedPairing
public import NovikovDefinitions.Propagation
public import NovikovDefinitions.Witt

@[expose] public section

noncomputable section

open Filter Bost WithLp
open scoped Matrix Matrix.Norms.Operator Topology

namespace Novikov.Cut

universe u v

variable {G : Type u} {A : Type v} [Group G] [NonUnitalCStarAlgebra A]
  {α : IsometricAction ℂ G A} {d : Type} [Fintype d] [DecidableEq d]

abbrev TransferMatrix (α : IsometricAction ℂ G A) (X : Type*) (d : Type*) :=
  Matrix (X × X) (X × X) (Matrix d d (CutAlgebra α))

def isScalar {X d : Type*} (a : TransferMatrix α X d) : Prop :=
  ∀ i j k l, (ofLp (a i j k l)).snd = 0

def atPairs {X : Type*} (μ : X → EFin G) (i : (X × X) × d) : EFin G :=
  average (μ i.1.1) (μ i.1.2)

structure TransferStage (α : IsometricAction ℂ G A) (d : Type) where
  X : Type u
  [finite : Fintype X]
  [decEq : DecidableEq X]
  degree : X → ZMod 2
  μ : X → EFin G
  w : TransferMatrix α X d
  E₀ : TransferMatrix α X d

attribute [instance] TransferStage.finite TransferStage.decEq

namespace TransferStage

variable (s : TransferStage α d)

def prop : ℝ :=
  propagation (atPairs s.μ) (Matrix.compRingEquiv _ _ _ s.w)

def norm : ℝ := pairNorm s.w

def error : ℝ := pairNorm (s.w * s.w - s.w)

variable [α.PreservesStar]

def hasClass (Jc : Matrix d d ℂ)
    (m : ℕ) (b : HermitianForm (CutAlgebra α)) : Prop :=
  let J := transferPairing α s.degree Jc
  (∀ x, (s.μ x).val.support.ncard ≤ m) ∧
  isScalar s.E₀ ∧
  propagation (atPairs s.μ) (Matrix.compRingEquiv _ _ _ s.E₀) = 0 ∧
  ∃ (_hw : star s.w * J = J * s.w)
    (hp : idemFix s.w * idemFix s.w = idemFix s.w)
    (hE : s.E₀ * s.E₀ = s.E₀)
    (ho : star s.E₀ * J = J * s.E₀)
    (hJs : star J = J) (hJJs : J * J = 1)
    (hfix : star (idemFix s.w) * J = J * idemFix s.w),
    blockClass (idemFix s.w) J hp hJs hJJs hfix -
      blockClass s.E₀ J hE hJs hJJs ho = 2 • Witt.of b

end TransferStage

variable [α.PreservesStar]

def HermitianTransfer (b : HermitianForm (CutAlgebra α)) : Prop :=
  ∃ (d : Type) (_ : Fintype d) (_ : DecidableEq d)
    (Jc : Matrix d d ℂ) (_hJ : Jcᴴ = Jc) (_hJJ : Jc * Jc = 1)
    (m : ℕ) (s : ℕ → TransferStage α d),
    (∀ᶠ n in atTop, (s n).hasClass Jc m b) ∧
    Tendsto (fun n => (s n).prop) atTop (𝓝 0) ∧
    (∃ C : ℝ, ∀ᶠ n in atTop, (s n).norm ≤ Real.exp (C * n)) ∧
    ∀ c : ℝ, 0 < c → Asymptotics.IsLittleO atTop (fun n => (s n).error)
      (fun n : ℕ => Real.exp (-c * n))

end Novikov.Cut
