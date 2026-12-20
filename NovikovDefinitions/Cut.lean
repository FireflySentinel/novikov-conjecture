module

public import Mathlib
public import NovikovDefinitions.HermitianTransfer
public import NovikovDefinitions.Domination
public import NovikovDefinitions.BottCoordinate
public import NovikovDefinitions.BottSupport

@[expose] public section

noncomputable section

open Filter Asymptotics Bost WithLp
open scoped Classical Matrix Matrix.Norms.Operator Novikov.Cut Topology TensorProduct

namespace Novikov

section CorrectedClass

variable {X d R : Type*} [Fintype X] [DecidableEq X] [Fintype d] [DecidableEq d]
  [NormedRing R] [StarRing R] [CompleteSpace R] [NormedAlgebra ℝ R] [StarModule ℝ R] [ContinuousStar R]

local notation "P" => Matrix (X × X) (X × X) (Matrix d d R)

def correctedClass (a J : P) (_hd : 4 * domNorm (a - a * a) < 1)
    (hJ : star J = J) (hJJ : J * J = 1) (_ho : star a * J = J * a) : Witt R :=
  if h : idemFix a * idemFix a = idemFix a ∧ star (idemFix a) * J = J * idemFix a then
    blockClass (idemFix a) J h.1 hJ hJJ h.2
  else 0

end CorrectedClass

end Novikov

namespace Novikov.Cut

variable {G A X : Type*} {d : Type} [Group G] [NonUnitalCStarAlgebra A]
  {α : IsometricAction ℂ G A} [α.PreservesStar] [Fintype X] [DecidableEq X]
  [Fintype d] [DecidableEq d]

local notation "B" => CutAlgebra α

def flatPairing (deg : X→ZMod 2) (Jc : Matrix d d ℂ) :
    Matrix ((X×X)×d) ((X×X)×d) B :=
  Matrix.compRingEquiv _ _ _ (transferPairing α deg Jc)

structure CutProjectionData (α : IsometricAction ℂ G A) [α.PreservesStar] (ι : Type*) [Fintype ι] [DecidableEq ι]
    (m : ℕ) (z : ι→EFin G) (J : Matrix ι ι (CutAlgebra α)) where
  form : HermitianFormData C(Fin m→Sphere,CutAlgebra α) (IndexCopies ι m)
  pairing : Matrix (IndexCopies ι m) (IndexCopies ι m) C(Fin m→Sphere,CutAlgebra α)
  pairing_eq : pairing=constantMatrix (blockPairing J m) _
  idem_form : form.gram=pairing*form.projection
  orthogonal : form.projectionᴴ*pairing=pairing*form.projection
  pairing_respects : ∀ i k : IndexCopies ι m, z (original m i) ≠ z (original m k) → pairing i k=0
  matching : ∀ ξ t : ℕ→ℝ,
    MatrixSupported (MatchSet (fun i=>z (original m i)) (m := m) t)
      (form.projection.map (BottPeriodicity.evaluationStar _ _
        (fun k : Fin m => (((ξ (k.val+1),t (k.val+1)):ℝ×ℝ):Sphere))))
  scalarLow : ∀ ξ t : ℕ→ℝ, (∀ j∈Finset.Icc 1 m, t j ≤ 6*delta m) →
    ∀ i k, (ofLp (form.projection i k (fun j : Fin m => (((ξ (j.val+1),t (j.val+1)):ℝ×ℝ):Sphere)))).snd=0
  scalarInfinity : ∀ x : Fin m→Sphere, (∃ j, x j=OnePoint.infty) →
    ∀ i k, (ofLp (form.projection i k x)).snd=0

end Novikov.Cut
