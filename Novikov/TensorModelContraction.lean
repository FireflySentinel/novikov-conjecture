module

public import Novikov.TensorTotalModels

@[expose] public section

noncomputable section

open CategoryTheory Opposite
open scoped Classical Simplicial

namespace Novikov

universe u

def simplexFaceEmbed {m n : ℕ} (h : m ≤ n) : ⦋m⦌ ⟶ ⦋n⦌ := SimplexCategory.Hom.mk
  (Fin.castLEOrderEmb (Nat.succ_le_succ h)).toOrderHom

def simplexFaceRetract (m n : ℕ) : ⦋n⦌ ⟶ ⦋m⦌ := SimplexCategory.mkHom ⟨fun i => ⟨min i.val m,by exact Nat.lt_succ_of_le (min_le_right _ _)⟩,by
  intro i j hij
  change min i.val m ≤ min j.val m
  exact min_le_min_right m hij⟩

lemma simplexFaceEmbed_retract {m n : ℕ} (h : m ≤ n) : simplexFaceEmbed h ≫ simplexFaceRetract m n = 𝟙 ⦋m⦌ := by
  apply SimplexCategory.Hom.ext
  ext i
  change Fin (m+1) at i
  change min i.val m = i.val
  have hi := i.isLt
  change i.val < m+1 at hi
  exact min_eq_left (by omega)

def standardTensorCone (m l n : ℕ) (z : tensorTotal (Δ[m] : SSet.{u}) (Δ[l] : SSet.{u}) n) : tensorTotal (Δ[m] : SSet.{u}) (Δ[l] : SSet.{u}) (n+1) :=
  let a : (Δ[m] : SSet.{u}) ⟶ Δ[max m l] := SSet.stdSimplex.map (simplexFaceEmbed (le_max_left m l))
  let b : (Δ[l] : SSet.{u}) ⟶ Δ[max m l] := SSet.stdSimplex.map (simplexFaceEmbed (le_max_right m l))
  let a' : (Δ[max m l] : SSet.{u}) ⟶ Δ[m] := SSet.stdSimplex.map (simplexFaceRetract m (max m l))
  let b' : (Δ[max m l] : SSet.{u}) ⟶ Δ[l] := SSet.stdSimplex.map (simplexFaceRetract l (max m l))
  tensorTotalMap a' b' (n+1) (pairTotalCone (max m l) n (tensorTotalMap a b n z))

lemma standardTensorCone_homotopy_succ (m l n : ℕ) (z : tensorTotal (Δ[m] : SSet.{u}) (Δ[l] : SSet.{u}) (n+1)) :
    tensorTotalBoundary Δ[m] Δ[l] (n+1) (standardTensorCone m l (n+1) z) +
      standardTensorCone m l n (tensorTotalBoundary Δ[m] Δ[l] n z) = z := by
  let N := max m l
  let a : (Δ[m] : SSet.{u}) ⟶ Δ[N] := SSet.stdSimplex.map (simplexFaceEmbed (le_max_left m l))
  let b : (Δ[l] : SSet.{u}) ⟶ Δ[N] := SSet.stdSimplex.map (simplexFaceEmbed (le_max_right m l))
  let a' : (Δ[N] : SSet.{u}) ⟶ Δ[m] := SSet.stdSimplex.map (simplexFaceRetract m N)
  let b' : (Δ[N] : SSet.{u}) ⟶ Δ[l] := SSet.stdSimplex.map (simplexFaceRetract l N)
  change tensorTotalBoundary Δ[m] Δ[l] (n+1) (tensorTotalMap a' b' (n+2) (pairTotalCone N (n+1) (tensorTotalMap a b (n+1) z))) +
    tensorTotalMap a' b' (n+1) (pairTotalCone N n (tensorTotalMap a b n (tensorTotalBoundary Δ[m] Δ[l] n z))) = z
  rw [←tensorTotalMap_boundary a' b' (n+1),tensorTotalMap_boundary a b n,tensorTotalBoundary_same,tensorTotalBoundary_same,←map_add,pairTotalCone_homotopy_succ,←tensorTotalMap_comp]
  have ha : a ≫ a' = 𝟙 (Δ[m] : SSet.{u}) := by unfold a a'; rw [←Functor.map_comp,simplexFaceEmbed_retract]; exact (SSet.stdSimplex.{u}).map_id _
  have hb : b ≫ b' = 𝟙 (Δ[l] : SSet.{u}) := by unfold b b'; rw [←Functor.map_comp,simplexFaceEmbed_retract]; exact (SSet.stdSimplex.{u}).map_id _
  rw [ha,hb,tensorTotalMap_id]

lemma standardTensorCone_zero (m l n : ℕ) : standardTensorCone m l n 0 = (0 : tensorTotal (Δ[m] : SSet.{u}) (Δ[l] : SSet.{u}) (n+1)) := by
  unfold standardTensorCone
  dsimp only
  rw [map_zero]
  have h : pairTotalCone (max m l) n (0 : pairTotal (Δ[max m l] : SSet.{u}) n) = 0 := by
    funext p q h
    cases p with
    | zero =>
      cases q with
      | zero => exact False.elim (by have := h.down; omega)
      | succ q => rw [pairTotalCone_zero_succ]; exact (map_zero (pairConeRight (max m l) 0 q)).trans (by simp)
    | succ p => rw [pairTotalCone_succ]; exact map_zero _
  rw [h,map_zero]

lemma standardTensorCone_fills_cycle (m l n : ℕ) (z : tensorTotal (Δ[m] : SSet.{u}) (Δ[l] : SSet.{u}) (n+1))
    (hz : tensorTotalBoundary Δ[m] Δ[l] n z = 0) : tensorTotalBoundary Δ[m] Δ[l] (n+1) (standardTensorCone m l (n+1) z) = z := by
  have h := standardTensorCone_homotopy_succ m l n z
  rw [hz,standardTensorCone_zero,add_zero] at h
  exact h

end Novikov
