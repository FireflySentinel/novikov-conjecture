module

public import Novikov.WallSurgery.Tori.Laurent.EvenSectionData
public import Novikov.WallSurgery.Tori.Laurent.EvenVZero

@[expose] public section

noncomputable section

namespace Novikov.WallSurgery.Tori.EvenResidue

open _root_.Novikov.Wall
open Matrix
open scoped Matrix

theorem paramMatrix_alpha {n r N : ℕ} (Φ Ψ κ : Matrix (Fin r) (Fin r) (LaurentCoeff (n + 1))) :
    paramMatrix (N := N) (Φ.map (alpha n)) (Ψ.map (alpha n)) (κ.map (alpha n)) =
      residueMatrix Φ Ψ κ N := by
  have mv (M : Matrix (Fin r) (Fin r) (LaurentCoeff (n + 1)))
      (x : Fin r → LaurentCoeff (n + 1)) :
      M.map (alpha n) *ᵥ (fun i => alpha n (x i)) = fun i => alpha n ((M *ᵥ x) i) :=
    (alpha_mulVec M x).symm
  have mvH (M : Matrix (Fin r) (Fin r) (LaurentCoeff (n + 1)))
      (x : Fin r → LaurentCoeff (n + 1)) :
      (M.map (alpha n))ᴴ *ᵥ (fun i => alpha n (x i)) = fun i => alpha n ((Mᴴ *ᵥ x) i) := by
    rw [← map_alpha_conjTranspose, mv]
  have Q (i : Fin r × Fin N) :
      basisQ (n := n) N i = fun t => alpha n (polyHom N (Pi.single i 1) t) := by
    change poly N (Pi.single i 1) = fun t => alpha n (poly N (Pi.single i 1) t)
    rw [alpha_poly]
    congr 1
    funext p
    rw [Pi.single_apply, Pi.single_apply, apply_ite (incl n), map_one, map_zero]
  have U (i : Fin r × Fin N) :
      basisU (Φ.map (alpha n)) i = fun t => alpha n (lowHom Φ N (Pi.single i 1) t) := by
    change Φ.map (alpha n) *ᵥ basisQ N i - tr 0 (Φ.map (alpha n) *ᵥ basisQ N i) =
      fun t => alpha n ((Φ *ᵥ polyHom N (Pi.single i 1) -
        tr 0 (Φ *ᵥ polyHom N (Pi.single i 1))) t)
    rw [Q, mv, ← alpha_tr]
    funext t
    rw [Pi.sub_apply, Pi.sub_apply, map_sub]
  unfold paramMatrix residueMatrix
  congr 1
  · refine Matrix.ext fun i j => ?_
    change -cpair (basisQ N i) ((κ.map (alpha n))ᴴ *ᵥ basisQ N j) = incl n (lamQ κ N i j)
    rw [Q, Q, mvH, cpair_alpha]
    exact (map_neg (incl n) _).symm
  · congr 2
    refine Matrix.ext fun i j => ?_
    change cpair (basisQ N i) (Ψ.map (alpha n) *ᵥ basisU (Φ.map (alpha n)) j) =
      incl n (mixed Φ Ψ N i j)
    rw [Q, U, mv, cpair_alpha]
    rfl
  · congr 1
    refine Matrix.ext fun i j => ?_
    change -cpair (basisU (Φ.map (alpha n)) i) ((κ.map (alpha n))ᴴ *ᵥ basisU (Φ.map (alpha n)) j) =
      incl n (lamU Φ κ N i j)
    rw [U, U, mvH, cpair_alpha]
    exact (map_neg (incl n) _).symm

theorem exists_include_of_residueEven_eq_zero (n k : ℕ)
    (c : EvenLGroup (1 : FreeAbelian (n + 1) →* ℤˣ) (k + 1)) (hc : residueEven n k c = 0) :
    ∃ a, EvenLGroup.map (untwisted (freeIncl n)) a = c := by
  induction c using Quot.ind with | _ a =>
  change evenResidueFun a = 0 at hc
  obtain ⟨Ψ, κ, U', ΦΨ, ΨΦ, -, -, κsum, -, U'mk, hparam⟩ := exists_paramData a
  obtain ⟨N₀, hN₀⟩ := residue_evenResidueFun (k := k) a
  obtain ⟨m, hm⟩ := exists_boundedInverse ΦΨ ΨΦ
  set N := max N₀ m with hN
  have bounded : IsBoundedInverse N a.form.gram Ψ :=
    ⟨hm.left, hm.right, hm.bound.mono (by omega), hm.boundInv.mono (by omega)⟩
  have hclass : IsStableClass k (lagL a.form.gram N) (0 : OddLGroup (1 : FreeAbelian n →* ℤˣ) k) :=
    hc ▸ hN₀ N (le_max_left _ _)
  obtain ⟨ψ, herm⟩ := (isEvenMatrix_gram (k := k) a.isNonsingular).lift
  obtain ⟨hn, hz⟩ := residueForm_zero bounded herm κsum hclass
  have key : residueOdd (n + 1) (k + 1) (OddLGroup.map (untwisted (swapLast n))
      (residueSection (n + 1) (k + 1) (EvenLGroup.mk a))) = 0 := by
    rw [U'mk]
    refine (residueOdd_param (hparam N bounded.bound) ⟨_, _, hn.reindex _⟩
      (Fintype.equivFin _) ?_).trans hz
    rw [paramMatrix_alpha]
  have back : OddLGroup.map (untwisted (swapLast n))
      (OddLGroup.map (untwisted (swapLast n))
        (residueSection (n + 1) (k + 1) (EvenLGroup.mk a))) =
      residueSection (n + 1) (k + 1) (EvenLGroup.mk a) := by
    have h : (untwisted (swapLast n)).comp (untwisted (swapLast n)) =
        OrientedHom.id (1 : FreeAbelian (n + 2) →* ℤˣ) := by
      have e : (swapLast n).comp (swapLast n) = MonoidHom.id _ :=
        MonoidHom.ext swapLast_swapLast
      unfold OrientedHom.comp OrientedHom.id untwisted
      congr
    rw [OddLGroup.map_map, h, OddLGroup.map_id]
  obtain ⟨w, hw⟩ := exists_include_of_residueOdd_eq_zero (n + 1) (k + 1) _ key
  refine ⟨residueOdd n (k + 1) w, ?_⟩
  have h₁ := congrArg (OddLGroup.map (untwisted (swapLast n))) hw
  rw [back, OddLGroup.map_map] at h₁
  have h₂ : (untwisted (swapLast n)).comp (untwisted (freeIncl (n + 1))) =
      untwisted (freeStabilize (freeIncl n)) := by
    have e : (swapLast n).comp (freeIncl (n + 1)) = freeStabilize (freeIncl n) :=
      MonoidHom.ext swapLast_freeIncl
    unfold OrientedHom.comp untwisted
    congr
  rw [h₂] at h₁
  have h₃ := congrArg (residueOdd (n + 1) (k + 1)) h₁
  rw [residueOdd_map, residueOdd_residueSection] at h₃
  exact h₃

end Novikov.WallSurgery.Tori.EvenResidue
