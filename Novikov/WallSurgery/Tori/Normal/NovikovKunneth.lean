module

public import Novikov.WallSurgery.Tori.Normal.NovikovSphere

@[expose] public section

noncomputable section

open CategoryTheory Set Function Module
open Novikov.PontryaginDef
open scoped TensorProduct

namespace Novikov.WallSurgery.Tori

open SmoothCobordism (HandleSphere)

abbrev torusTop (n : ℕ) : TopCat.{0} := TopCat.of (Torus n)

abbrev sphereTop (k : ℕ) : TopCat.{0} := TopCat.of (HandleSphere (k+1))

abbrev kunnethFamily (n m a b : ℕ) : Type :=
  rationalCohomology (torusTop n) a ⊗[ℚ] rationalCohomology (sphereTop (m+1)) b

theorem bidegreeTotal_eq_sum (A : ℕ → ℕ → Type) [∀ p q, AddCommGroup (A p q)]
    [∀ p q, Module ℚ (A p q)] (n : ℕ) (φ : gradedBidegreeTotal A n) :
    φ = ∑ i : Fin (n+1), gradedBidegreeInsert A n i.val (n - i.val) (by omega)
      (φ i.val (n - i.val) ⟨by omega⟩) := by
  funext p q h
  have hpq := h.down
  rw [Finset.sum_apply, Finset.sum_apply, Finset.sum_apply,
    Finset.sum_eq_single (⟨p, by omega⟩ : Fin (n+1))]
  · have hq : q = n - p := by omega
    subst q
    exact (gradedBidegreeInsert_same A n p (n - p) _ _).symm
  · intro i _ hi
    exact gradedBidegreeInsert_off A n i.val (n - i.val) p q _ hpq
      (fun e => hi (Fin.ext e)) _
  · exact fun h => absurd (Finset.mem_univ _) h

theorem finiteDimensional_torus_homology (n p : ℕ) :
    FiniteDimensional ℚ (rationalHomology (torusTop n) p) :=
  (torusManifold n).rationalHomology_finiteDimensional p

theorem kunneth_insert (m n i j q : ℕ) (h : i + j = q)
    [∀ p, FiniteDimensional ℚ (rationalHomology (torusTop n) p)]
    [∀ p, FiniteDimensional ℚ (rationalHomology (sphereTop (m+1)) p)]
    (a : rationalCohomology (torusTop n) i) (w : rationalCohomology (sphereTop (m+1)) j) :
    singularCohomologyKunnethEquiv (torusTop n) (sphereTop (m+1)) q
      (gradedBidegreeInsert (kunnethFamily n m) q i j h (a ⊗ₜ[ℚ] w)) =
      rationalCrossProductAt (torusTop n) (sphereTop (m+1)) i j q h a w := by
  subst h
  exact singularCohomologyKunnethEquiv_cross (torusTop n) (sphereTop (m+1)) i j a w

end Novikov.WallSurgery.Tori
