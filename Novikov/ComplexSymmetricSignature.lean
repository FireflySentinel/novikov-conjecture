module

public import Novikov.ActualSymmetricSignature
public import Novikov.GroupRingComplexification
public import NovikovDefinitions.ReducedProjectiveL

@[expose] public section

noncomputable section

open CategoryTheory
open scoped TensorProduct

namespace Novikov

variable {G : Type} [Group G]

abbrev rationalGroupRingComplexification (G : Type) [Group G] :
    MonoidAlgebra ℚ G →+* MonoidAlgebra ℂ G :=
  MonoidAlgebra.mapRingHom G (Rat.castHom ℂ)

theorem rationalGroupRingComplexification_star (a : MonoidAlgebra ℚ G) :
    rationalGroupRingComplexification G (star a)=star (rationalGroupRingComplexification G a) :=
  complexificationGroupRing_star (Rat.castHom ℂ) (fun r => by simp) a

def complexSymmetricSignature {n : ℕ} (M : ClosedOrientedManifold n)
    (f : M.space ⟶ classifyingSpace G) : RingProjectiveL (MonoidAlgebra ℂ G) n :=
  projectiveRingLMap (rationalGroupRingComplexification G)
    rationalGroupRingComplexification_star n (actualSymmetricSignature M f)

def rationalComplexSymmetricSignature {n : ℕ} (M : ClosedOrientedManifold n)
    (f : M.space ⟶ classifyingSpace G) : rationalProjectiveRingL (MonoidAlgebra ℂ G) n :=
  (1:ℚ) ⊗ₜ[ℤ] complexSymmetricSignature M f

end Novikov
