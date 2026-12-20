module

public import Novikov.PairChainCone

@[expose] public section

noncomputable section

open CategoryTheory Opposite
open scoped Classical Simplicial

namespace Novikov

universe u

def pairTotalCone (m n : ℕ) (z : pairTotal (Δ[m] : SSet.{u}) n) :
    pairTotal (Δ[m] : SSet.{u}) (n+1) := by
  intro p q h
  cases p with
  | zero =>
    cases q with
    | zero => exact False.elim (by have := h.down; omega)
    | succ q => exact pairConeRight m 0 q (pairVertexLeft m q (z 0 q ⟨by have := h.down; omega⟩))
  | succ p => exact pairConeLeft m p q (z p q ⟨by have := h.down; omega⟩)

lemma pairTotalCone_succ (m n p q : ℕ) (z : pairTotal (Δ[m] : SSet.{u}) n) (h : PLift (p+1+q=n+1)) :
    pairTotalCone m n z (p+1) q h = pairConeLeft m p q (z p q ⟨by have := h.down; omega⟩) := rfl

lemma pairTotalCone_zero_succ (m n q : ℕ) (z : pairTotal (Δ[m] : SSet.{u}) n) (h : PLift (0+(q+1)=n+1)) :
    pairTotalCone m n z 0 (q+1) h = pairConeRight m 0 q (pairVertexLeft m q (z 0 q ⟨by have := h.down; omega⟩)) := rfl

lemma pairTotalCone_homotopy_succ (m n : ℕ) (z : pairTotal (Δ[m] : SSet.{u}) (n+1)) :
    pairTotalBoundary Δ[m] (n+1) (pairTotalCone m (n+1) z) +
      pairTotalCone m n (pairTotalBoundary Δ[m] n z) = z := by
  funext p q h
  have hn := h.down
  cases p with
  | zero =>
    have hq : q = n+1 := by omega
    subst q
    change diagonalLeftBoundary Δ[m] 0 (n+1) (pairTotalCone m (n+1) z 1 (n+1) ⟨by omega⟩) +
      (-1 : ℚ)^0 • diagonalRightBoundary Δ[m] 0 (n+1) (pairTotalCone m (n+1) z 0 (n+2) ⟨by omega⟩) +
      pairTotalCone m n (pairTotalBoundary Δ[m] n z) 0 (n+1) ⟨by omega⟩ = _
    rw [pairTotalCone_succ,pairTotalCone_zero_succ,pairTotalCone_zero_succ,pow_zero,one_smul]
    change diagonalLeftBoundary Δ[m] 0 (n+1) (pairConeLeft m 0 (n+1) (z 0 (n+1) ⟨by omega⟩)) +
      diagonalRightBoundary Δ[m] 0 (n+1) (pairConeRight m 0 (n+1) (pairVertexLeft m (n+1) (z 0 (n+1) ⟨by omega⟩))) +
      pairConeRight m 0 n (pairVertexLeft m n (diagonalLeftBoundary Δ[m] 0 n (z 1 n ⟨by omega⟩) +
        (-1 : ℚ)^0 • diagonalRightBoundary Δ[m] 0 n (z 0 (n+1) ⟨by omega⟩))) = _
    rw [pow_zero,one_smul,map_add,pairVertexLeft_boundary]
    have he : (0 : simplicialPairChains (Δ[m] : SSet.{u}) 0 n) +
        pairVertexLeft m n (diagonalRightBoundary Δ[m] 0 n (z 0 (n+1) ⟨by omega⟩)) =
      pairVertexLeft m n (diagonalRightBoundary Δ[m] 0 n (z 0 (n+1) ⟨by omega⟩)) := zero_add _
    rw [he,←pairVertexLeft_rightBoundary,add_assoc,pairConeRight_homotopy_succ,pairConeLeft_homotopy_zero]
  | succ p =>
    change diagonalLeftBoundary Δ[m] (p+1) q (pairTotalCone m (n+1) z (p+2) q ⟨by omega⟩) +
      (-1 : ℚ)^(p+1) • diagonalRightBoundary Δ[m] (p+1) q (pairTotalCone m (n+1) z (p+1) (q+1) ⟨by omega⟩) +
      pairTotalCone m n (pairTotalBoundary Δ[m] n z) (p+1) q h = _
    rw [pairTotalCone_succ,pairTotalCone_succ,pairTotalCone_succ]
    change diagonalLeftBoundary Δ[m] (p+1) q (pairConeLeft m (p+1) q (z (p+1) q ⟨by omega⟩)) +
      (-1 : ℚ)^(p+1) • diagonalRightBoundary Δ[m] (p+1) q (pairConeLeft m p (q+1) (z p (q+1) ⟨by omega⟩)) +
      pairConeLeft m p q (diagonalLeftBoundary Δ[m] p q (z (p+1) q ⟨by omega⟩) +
        (-1 : ℚ)^p • diagonalRightBoundary Δ[m] p q (z p (q+1) ⟨by omega⟩)) = _
    rw [map_add,map_smul,pairConeLeft_rightBoundary,pow_succ,mul_neg_one,neg_smul]
    calc
      _ = diagonalLeftBoundary Δ[m] (p+1) q (pairConeLeft m (p+1) q (z (p+1) q ⟨by omega⟩)) +
        pairConeLeft m p q (diagonalLeftBoundary Δ[m] p q (z (p+1) q ⟨by omega⟩)) := by abel
      _ = _ := pairConeLeft_homotopy_succ m p q _

lemma pairTotalCone_fills_cycle (m n : ℕ) (z : pairTotal (Δ[m] : SSet.{u}) (n+1))
    (hz : pairTotalBoundary Δ[m] n z = 0) : pairTotalBoundary Δ[m] (n+1) (pairTotalCone m (n+1) z) = z := by
  have he := pairTotalCone_homotopy_succ m n z
  rw [hz] at he
  have hz' : pairTotalCone m n 0 = 0 := by
    funext p q h
    cases p with
    | zero =>
      cases q with
      | zero => exact False.elim (by have := h.down; omega)
      | succ q => rw [pairTotalCone_zero_succ]; exact (map_zero (pairConeRight m 0 q)).trans (by simp)
    | succ p => rw [pairTotalCone_succ]; exact map_zero _
  rw [hz',add_zero] at he
  exact he

end Novikov
