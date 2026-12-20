module

public import Novikov.ComplexProjectiveOrientation
public import Novikov.ComplexProjectiveSignature
public import Novikov.SignatureOrientation

@[expose] public section

noncomputable section

open CategoryTheory
open scoped Classical

namespace Novikov

lemma closedOrientedManifold_cast_space {d e : ℕ} (h : d=e)
    (M : ClosedOrientedManifold.{0} d) : (h ▸ M : ClosedOrientedManifold.{0} e).space = M.space := by
  subst e
  rfl

def complexProjectiveForSignature (k : ℕ) : ClosedOrientedManifold.{0} (4*(k+1)) :=
  (show 2*k+1+1+(2*k+1+1) = 4*(k+1) by omega) ▸ orientedComplexProjectiveSpace (2*k+1)

lemma complexProjectiveForSignature_space (k : ℕ) :
    (complexProjectiveForSignature k).space = complexProjectiveTop (2*(k+1)) := by
  unfold complexProjectiveForSignature
  rw [closedOrientedManifold_cast_space]
  change complexProjectiveTop (2*k+1+1) = complexProjectiveTop (2*(k+1))
  exact congrArg complexProjectiveTop (by omega)

def complexProjectiveForSignatureHomeomorph (k : ℕ) :
    (complexProjectiveForSignature k).space ≃ₜ complexProjectiveTop (2*(k+1)) := by
  rw [complexProjectiveForSignature_space]
  exact Homeomorph.refl _

def positivelyOrientedComplexProjective (k : ℕ) : ClosedOrientedManifold.{0} (4*(k+1)) :=
  if ordinarySignature (complexProjectiveForSignature k) = 1 then complexProjectiveForSignature k
  else reverseClosedOrientation (complexProjectiveForSignature k)

lemma positivelyOrientedComplexProjective_space (k : ℕ) :
    (positivelyOrientedComplexProjective k).space = complexProjectiveTop (2*(k+1)) := by
  unfold positivelyOrientedComplexProjective
  split_ifs
  · exact complexProjectiveForSignature_space k
  · exact complexProjectiveForSignature_space k

def positivelyOrientedComplexProjectiveHomeomorph (k : ℕ) :
    (positivelyOrientedComplexProjective k).space ≃ₜ complexProjectiveTop (2*(k+1)) := by
  rw [positivelyOrientedComplexProjective_space]
  exact Homeomorph.refl _

theorem ordinarySignature_positivelyOrientedComplexProjective (k : ℕ) :
    ordinarySignature (positivelyOrientedComplexProjective k) = 1 := by
  have h := ordinarySignature_complexProjective_abs (complexProjectiveForSignature k) (complexProjectiveForSignatureHomeomorph k)
  unfold positivelyOrientedComplexProjective
  split_ifs with h'
  · exact h'
  · simp [ordinarySignature_reverseOrientation,h.resolve_left h']

end Novikov
