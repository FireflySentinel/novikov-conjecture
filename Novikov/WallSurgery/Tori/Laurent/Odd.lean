module

public import Novikov.WallSurgery.Tori.Laurent.OddNatural
public import Novikov.WallSurgery.Tori.Laurent.OddExact

@[expose] public section

noncomputable section

namespace Novikov.WallSurgery.Tori

open _root_.Novikov.Wall
open Matrix
open scoped Matrix

def residueOdd (n k : ℕ) :
    OddLGroup (1 : FreeAbelian (n + 1) →* ℤˣ) k →+ EvenLGroup (1 : FreeAbelian n →* ℤˣ) k :=
  resOdd n k

theorem residueOdd_mk {n k r : ℕ} (U : SU (1 : FreeAbelian (n + 1) →* ℤˣ) k r) (N : ℕ)
    (hN : ∀ v : Fin r ⊕ Fin r → LaurentCoeff (n + 1),
      HasDegreeGE N v → HasDegreeGE 0 ((U⁻¹).1.val *ᵥ v))
    (b : SimpleHermitianForm (1 : FreeAbelian n →* ℤˣ) k)
    (g : (Fin b.rank → LaurentCoeff n) →+ (Fin r ⊕ Fin r → LaurentCoeff (n + 1)))
    (hg_smul : ∀ a v, g (a • v) = incl n a • g v)
    (hg_injective : Function.Injective g)
    (hg_range : ∀ x, x ∈ Set.range g ↔
      HasDegreeGE 0 ((U⁻¹).1.val *ᵥ x) ∧ HasDegreeLT N x)
    (hg_pairing : ∀ u v, b.form.pairing u v = coef n 0
      ((HermitianForm.hyperbolic (1 : FreeAbelian (n + 1) →* ℤˣ) k r).pairing (g u) (g v)))
    (hg_selfInt : ∀ v ν, QuadraticQuotient.mk ν =
        (HermitianForm.hyperbolic (1 : FreeAbelian (n + 1) →* ℤˣ) k r).selfInt (g v) →
      b.form.selfInt v = QuadraticQuotient.mk (coef n 0 ν)) :
    residueOdd n k (OddLGroup.mk U) = EvenLGroup.mk b := by
  have hbound : MatDegreeGE (-(N : ℤ)) (uInv U) := by
    intro i j d hd
    have h1 : HasDegreeGE N (zMon n N • (Pi.single j 1 : Fin r ⊕ Fin r → LaurentCoeff (n + 1))) := by
      intro l e he
      rw [Pi.smul_apply, smul_eq_mul, coef_zMon_mul]
      rcases eq_or_ne l j with rfl | hl
      · rw [Pi.single_eq_same, ← map_one (incl n), coef_incl, ite_eq_right (by omega)]
      · rw [Pi.single_eq_of_ne hl, map_zero]
    have h2 := hN _ h1 i (d + N) (by omega)
    rw [mulVec_smul, Pi.smul_apply, smul_eq_mul, coef_zMon_mul, mulVec_single_one,
      add_sub_cancel_right] at h2
    exact h2
  set gm : Matrix (Fin r ⊕ Fin r) (Fin b.rank) (LaurentCoeff (n + 1)) :=
    Matrix.of fun i j => g (Pi.single j 1) i with hgm
  have gmv (v : Fin b.rank → LaurentCoeff n) : gm *ᵥ (incl n ∘ v) = g v := by
    have hv : v = ∑ j, v j • (Pi.single j 1 : Fin b.rank → LaurentCoeff n) := by
      refine funext fun i => ?_
      rw [Finset.sum_apply, Finset.sum_eq_single i]
      · simp
      · intro j _ hj
        simp [Pi.single_eq_of_ne hj.symm]
      · simp
    conv_rhs => rw [hv]
    rw [_root_.map_sum g]
    refine funext fun i => ?_
    rw [Finset.sum_apply]
    change ∑ j, gm i j * incl n (v j) = _
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hg_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
    rfl
  have one : (1 : Matrix (Fin b.rank) (Fin b.rank) (LaurentCoeff n)).map (incl n) = 1 :=
    Matrix.map_one _ (map_zero _) (map_one _)
  set m : LatticeModel (resLattice U N) :=
    { I := Fin b.rank
      g := gm
      e := 1
      idem := Matrix.one_mul _
      g_mul := by rw [one, Matrix.mul_one]
      mem := fun v => by
        rw [gmv]
        exact (hg_range _).1 ⟨v, rfl⟩
      surj := fun x hx => by
        obtain ⟨v, rfl⟩ := (hg_range x).2 hx
        exact ⟨v, gmv v⟩
      ker := fun v hv => by
        rw [gmv] at hv
        rw [one_mulVec]
        exact hg_injective (hv.trans (map_zero g).symm) }
  have hb : b.form = HermitianForm.ofMatrix k (m.psi (hyp (n + 1) r)) := by
    refine HermitianForm.ext' (fun u v => ?_) fun v => ?_
    · have h : symm k (m.psi (hyp (n + 1) r)) =
          (gmᴴ * symm k (hyp (n + 1) r) * gm).map (coef n 0) := by
        rw [← symm_conj, coefZero_symm]
        rfl
      change _ = star u ⬝ᵥ symm k (m.psi (hyp (n + 1) r)) *ᵥ v
      rw [hg_pairing, h, ← coefZero_dot, ← gmv u, ← gmv v]
      change coef n 0 (star (gm *ᵥ (incl n ∘ u)) ⬝ᵥ symm k (hyp (n + 1) r) *ᵥ
        (gm *ᵥ (incl n ∘ v))) = _
      rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec]
    · rw [hg_selfInt v (star (g v) ⬝ᵥ hyp (n + 1) r *ᵥ g v) rfl]
      change _ = QuadraticQuotient.mk (star v ⬝ᵥ m.psi (hyp (n + 1) r) *ᵥ v)
      have h : m.psi (hyp (n + 1) r) = (gmᴴ * hyp (n + 1) r * gm).map (coef n 0) := rfl
      rw [h, ← coefZero_dot, ← gmv v, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec,
        mulVec_mulVec]
  rw [show residueOdd n k (OddLGroup.mk U) = resSU U from rfl, resSU_eq hbound,
    ← cls_eq_resClass hbound m]
  exact projClass_free b hb

theorem residueOdd_map {n m : ℕ} (k : ℕ) (f : FreeAbelian n →* FreeAbelian m)
    (c : OddLGroup (1 : FreeAbelian (n + 1) →* ℤˣ) k) :
    residueOdd m k (OddLGroup.map (untwisted (freeStabilize f)) c) =
      EvenLGroup.map (untwisted f) (residueOdd n k c) :=
  resOdd_map k f c

theorem residueOdd_transfer (n k : ℕ) (l : Fin (n + 1) → ℕ) (hl : ∀ i, l i ≠ 0)
    (c : OddLGroup (1 : FreeAbelian (n + 1) →* ℤˣ) k) :
    residueOdd n k ((transferRep l hl).oddMap k c) =
      (transferRep (Fin.init l) (fun i => hl i.castSucc)).evenMap k (residueOdd n k c) :=
  resOdd_transfer n k l hl c

theorem residueOdd_include (n k : ℕ) (a : OddLGroup (1 : FreeAbelian n →* ℤˣ) k) :
    residueOdd n k (OddLGroup.map (untwisted (freeIncl n)) a) = 0 := by
  obtain ⟨r, U, rfl⟩ := OddLGroup.exists_mk a
  rw [OddLGroup.map_mk]
  exact resSU_const (X := uMat (n := n) (suMap (untwisted (freeIncl n)) k r U) |>.map (aug n))
    (Y := U.1⁻¹.val) (by
      refine Matrix.ext fun i j => ?_
      change incl n (U.1.val i j) = incl n (aug n (incl n (U.1.val i j)))
      rw [aug_incl]) rfl

theorem exists_include_of_residueOdd_eq_zero (n k : ℕ)
    (c : OddLGroup (1 : FreeAbelian (n + 1) →* ℤˣ) k) (h : residueOdd n k c = 0) :
    ∃ a, OddLGroup.map (untwisted (freeIncl n)) a = c :=
  exists_include_of_resOdd_eq_zero n k c h

end Novikov.WallSurgery.Tori
