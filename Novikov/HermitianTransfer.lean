module

public import Novikov.TransferConstruction

@[expose] public section

namespace Novikov

open Bost Cut Filter
open scoped Matrix Matrix.Norms.Operator Novikov.Cut Classical Topology

universe u v

theorem transfer_of_finitely_generated {G : Type u} {A : Type v} [Group G] [NonUnitalCStarAlgebra A]
    {α : IsometricAction ℂ G A} [α.PreservesStar] [Group.FG G] (b : HermitianForm (CutAlgebra α)) :
    HermitianTransfer b := by
  obtain ⟨r,Q,⟨P⟩⟩ := exists_initialProjection b
  exact transfer_from_initial Q b P

theorem hermitianTransfer {G : Type u} {A : Type v} [Group G] [NonUnitalCStarAlgebra A]
    [TopologicalSpace.SeparableSpace A]
    {α : IsometricAction ℂ G A} [α.PreservesStar] [Group.FG G] (b : HermitianForm (CutAlgebra α)) :
    ∃ (d : Type) (_ : Fintype d) (_ : DecidableEq d)
      (Jc : Matrix d d ℂ) (_hJ : Jcᴴ = Jc) (_hJJ : Jc * Jc = 1)
      (m₀ : ℕ) (s : ℕ → TransferStage α d),
      (∀ᶠ n in atTop,
        let E := s n
        let J := transferPairing α E.degree Jc
        (∀ x, (E.μ x).val.support.ncard ≤ m₀) ∧
        isScalar E.E₀ ∧
        propagation (atPairs E.μ) (Matrix.compRingEquiv _ _ _ E.E₀) = 0 ∧
        ∃ (_hw : star E.w * J = J * E.w)
          (hp : idemFix E.w * idemFix E.w = idemFix E.w)
          (hE : E.E₀ * E.E₀ = E.E₀)
          (ho : star E.E₀ * J = J * E.E₀)
          (hJs : star J = J) (hJJs : J * J = 1)
          (hfix : star (idemFix E.w) * J = J * idemFix E.w),
          blockClass (idemFix E.w) J hp hJs hJJs hfix -
            blockClass E.E₀ J hE hJs hJJs ho = 2 • Witt.of b) ∧
      Tendsto (fun n => propagation (atPairs (s n).μ)
        (Matrix.compRingEquiv _ _ _ (s n).w)) atTop (𝓝 0) ∧
      (∃ C : ℝ, ∀ᶠ n in atTop, pairNorm (s n).w ≤ Real.exp (C*n)) ∧
      ∀ c : ℝ, 0 < c → Asymptotics.IsLittleO atTop
        (fun n => pairNorm ((s n).w * (s n).w - (s n).w))
        (fun n : ℕ => Real.exp (-c*n)) :=
  transfer_of_finitely_generated b

end Novikov
