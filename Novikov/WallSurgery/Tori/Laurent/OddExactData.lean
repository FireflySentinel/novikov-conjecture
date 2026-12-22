module

public import Novikov.WallSurgery.Tori.Laurent.OddResidueHom

@[expose] public section

noncomputable section

namespace Novikov.WallSurgery.Tori

open _root_.Novikov.Wall
open Matrix
open scoped Matrix

variable {n k r s N₀ : ℕ}

local notation "A" => LaurentCoeff n
local notation "Λ" => LaurentCoeff (n + 1)

abbrev HigherPlanes (s N₀ : ℕ) := (Fin s × Fin N₀) ⊕ (Fin s × Fin N₀)

variable (n s N₀) in
def constantColumns : Matrix (Planes s) (HigherPlanes s N₀) (LaurentCoeff (n + 1)) :=
  Matrix.of fun j d => Sum.elim
    (fun p : Fin s × Fin N₀ => if j = Sum.inl p.1 then zMon n ((p.2 : ℤ) + 1) else 0)
    (fun p : Fin s × Fin N₀ => if j = Sum.inr p.1 then zMon n ((p.2 : ℤ) + 1) else 0) d

variable (n s N₀) in
def constantModel : Matrix (Planes s) (Planes s ⊕ HigherPlanes s N₀) (LaurentCoeff (n + 1)) :=
  fromCols 1 (constantColumns n s N₀)

theorem coef_constantModel_mulVec (h : Planes s ⊕ HigherPlanes s N₀ → A) (j : Planes s) (e : ℤ) :
    coef n e ((constantModel n s N₀ *ᵥ (incl n ∘ h)) j) =
      (if e = 0 then h (Sum.inl j) else 0) +
        ∑ a : Fin N₀, if e = (a : ℤ) + 1 then
          Sum.elim (fun t => h (Sum.inr (Sum.inl (t, a))))
            (fun t => h (Sum.inr (Sum.inr (t, a)))) j else 0 := by
  have expand : (constantModel n s N₀ *ᵥ (incl n ∘ h)) j =
      incl n (h (Sum.inl j)) + ∑ a : Fin N₀, zMon n ((a : ℤ) + 1) *
        incl n (Sum.elim (fun t => h (Sum.inr (Sum.inl (t, a))))
          (fun t => h (Sum.inr (Sum.inr (t, a)))) j) := by
    rw [constantModel, fromCols_mulVec, one_mulVec, Pi.add_apply]
    congr 1
    change ∑ d, constantColumns n s N₀ j d * incl n (h (Sum.inr d)) = _
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
    rcases j with j | j
    · have z : ∑ t : Fin s, ∑ a : Fin N₀, constantColumns n s N₀ (Sum.inl j) (Sum.inr (t, a)) *
          incl n (h (Sum.inr (Sum.inr (t, a)))) = 0 :=
        Finset.sum_eq_zero fun t _ => Finset.sum_eq_zero fun a _ => by
          rw [constantColumns, Matrix.of_apply, Sum.elim_inr, ite_eq_right Sum.inl_ne_inr,
            zero_mul]
      rw [z, add_zero, Finset.sum_eq_single j]
      · exact Finset.sum_congr rfl fun a _ => by
          rw [constantColumns, Matrix.of_apply, Sum.elim_inl, ite_eq_left rfl, Sum.elim_inl]
      · intro t _ ht
        exact Finset.sum_eq_zero fun a _ => by
          rw [constantColumns, Matrix.of_apply, Sum.elim_inl,
            ite_eq_right fun e => ht (Sum.inl_injective e).symm, zero_mul]
      · simp
    · have z : ∑ t : Fin s, ∑ a : Fin N₀, constantColumns n s N₀ (Sum.inr j) (Sum.inl (t, a)) *
          incl n (h (Sum.inr (Sum.inl (t, a)))) = 0 :=
        Finset.sum_eq_zero fun t _ => Finset.sum_eq_zero fun a _ => by
          rw [constantColumns, Matrix.of_apply, Sum.elim_inl, ite_eq_right Sum.inr_ne_inl,
            zero_mul]
      rw [z, zero_add, Finset.sum_eq_single j]
      · exact Finset.sum_congr rfl fun a _ => by
          rw [constantColumns, Matrix.of_apply, Sum.elim_inr, ite_eq_left rfl, Sum.elim_inr]
      · intro t _ ht
        exact Finset.sum_eq_zero fun a _ => by
          rw [constantColumns, Matrix.of_apply, Sum.elim_inr,
            ite_eq_right fun e => ht (Sum.inr_injective e).symm, zero_mul]
      · simp
  rw [expand, map_add, coef_incl, _root_.map_sum]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [coef_zMon_mul, coef_incl]
  exact if_congr sub_eq_zero rfl rfl

theorem constantModel_mem (h : Planes s ⊕ HigherPlanes s N₀ → A) :
    HasDegreeGE 0 (constantModel n s N₀ *ᵥ (incl n ∘ h)) ∧
      HasDegreeLT ((N₀ + 1 : ℕ) : ℤ) (constantModel n s N₀ *ᵥ (incl n ∘ h)) := by
  constructor
  · intro j e he
    rw [coef_constantModel_mulVec, ite_eq_right (by omega), zero_add]
    exact Finset.sum_eq_zero fun a _ => ite_eq_right (by omega)
  · intro j e he
    rw [coef_constantModel_mulVec, ite_eq_right (by omega), zero_add]
    exact Finset.sum_eq_zero fun a _ => ite_eq_right (by omega)

theorem exists_constantModel_eq {y : Planes s → Λ} (h1 : HasDegreeGE 0 y)
    (h2 : HasDegreeLT ((N₀ + 1 : ℕ) : ℤ) y) :
    ∃ h : Planes s ⊕ HigherPlanes s N₀ → A, constantModel n s N₀ *ᵥ (incl n ∘ h) = y := by
  refine ⟨Sum.elim (fun j => coef n 0 (y j))
    (Sum.elim (fun p : Fin s × Fin N₀ => coef n ((p.2 : ℤ) + 1) (y (Sum.inl p.1)))
      fun p : Fin s × Fin N₀ => coef n ((p.2 : ℤ) + 1) (y (Sum.inr p.1))),
    funext fun j => laurent_ext fun e => ?_⟩
  rw [coef_constantModel_mulVec]
  have hsum (a : Fin N₀) : Sum.elim
      (fun t => Sum.elim (fun j => coef n 0 (y j))
        (Sum.elim (fun p : Fin s × Fin N₀ => coef n ((p.2 : ℤ) + 1) (y (Sum.inl p.1)))
          fun p : Fin s × Fin N₀ => coef n ((p.2 : ℤ) + 1) (y (Sum.inr p.1)))
            (Sum.inr (Sum.inl (t, a))))
      (fun t => Sum.elim (fun j => coef n 0 (y j))
        (Sum.elim (fun p : Fin s × Fin N₀ => coef n ((p.2 : ℤ) + 1) (y (Sum.inl p.1)))
          fun p : Fin s × Fin N₀ => coef n ((p.2 : ℤ) + 1) (y (Sum.inr p.1)))
            (Sum.inr (Sum.inr (t, a)))) j =
      coef n ((a : ℤ) + 1) (y j) := by
    rcases j with j | j <;> rfl
  simp only [hsum, Sum.elim_inl]
  by_cases h0 : e = 0
  · subst h0
    rw [ite_eq_left rfl, Finset.sum_eq_zero fun a _ => ite_eq_right (by omega), add_zero]
  rw [ite_eq_right h0, zero_add]
  by_cases he : 0 < e ∧ e ≤ N₀
  · have hlt : (e - 1).toNat < N₀ := by omega
    have hv : (((⟨(e - 1).toNat, hlt⟩ : Fin N₀) : ℕ) : ℤ) + 1 = e := by
      change (((e - 1).toNat : ℕ) : ℤ) + 1 = e
      omega
    rw [Finset.sum_eq_single (⟨(e - 1).toNat, hlt⟩ : Fin N₀)]
    · rw [ite_eq_left hv.symm, hv]
    · intro a _ ha
      refine ite_eq_right fun h => ha (Fin.ext ?_)
      change (a : ℕ) = (e - 1).toNat
      omega
    · simp
  · rw [Finset.sum_eq_zero fun a _ => ite_eq_right (by omega)]
    rcases not_and_or.1 he with h | h
    · exact (h1 j e (by omega)).symm
    · exact (h2 j e (by omega)).symm

theorem coefZero_constantModel :
    ((constantModel n s N₀)ᴴ * hyp (n + 1) s * constantModel n s N₀).map (coef n 0) =
      Matrix.fromBlocks (hyp n s) 0 0 (Matrix.fromBlocks 0 1 0 0) := by
  set G := constantModel n s N₀ with hG
  have entry (d d') : (Gᴴ * hyp (n + 1) s * G) d d' =
      ∑ t : Fin s, star (G (Sum.inl t) d) * G (Sum.inr t) d' := by
    rw [Matrix.mul_assoc, Matrix.mul_apply, Fintype.sum_sum_type]
    have h1 (t : Fin s) : (hyp (n + 1) s * G) (Sum.inl t) d' = G (Sum.inr t) d' := by
      rw [Matrix.mul_apply, Fintype.sum_sum_type,
        Finset.sum_eq_zero fun x _ => by
          rw [hyp, fromBlocks_apply₁₁, Matrix.zero_apply, zero_mul], zero_add,
        Finset.sum_eq_single t]
      · rw [hyp, fromBlocks_apply₁₂, one_apply_eq, one_mul]
      · intro x _ hx
        rw [hyp, fromBlocks_apply₁₂, one_apply_ne hx.symm, zero_mul]
      · simp
    have h2 (t : Fin s) : (hyp (n + 1) s * G) (Sum.inr t) d' = 0 := by
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun x _ => ?_
      rcases x with x | x <;> simp [hyp]
    have z : ∑ t : Fin s, Gᴴ d (Sum.inr t) * (hyp (n + 1) s * G) (Sum.inr t) d' = 0 :=
      Finset.sum_eq_zero fun t _ => by rw [h2 t, mul_zero]
    rw [z, add_zero]
    exact Finset.sum_congr rfl fun t _ => by rw [h1]; rfl
  have col (j : Planes s) (d : Planes s) :
      G j (Sum.inl d) = zMon n 0 * incl n (if j = d then 1 else 0) := by
    rw [zMon_zero, one_mul, hG, constantModel, fromCols_apply_inl, one_apply]
    split_ifs
    · rw [map_one]
    · rw [map_zero]
  have colL (j : Planes s) (p : Fin s × Fin N₀) : G j (Sum.inr (Sum.inl p)) =
      zMon n ((p.2 : ℤ) + 1) * incl n (if j = Sum.inl p.1 then 1 else 0) := by
    change (if j = Sum.inl p.1 then zMon n ((p.2 : ℤ) + 1) else 0) = _
    split_ifs
    · rw [map_one, mul_one]
    · rw [map_zero, mul_zero]
  have colR (j : Planes s) (p : Fin s × Fin N₀) : G j (Sum.inr (Sum.inr p)) =
      zMon n ((p.2 : ℤ) + 1) * incl n (if j = Sum.inr p.1 then 1 else 0) := by
    change (if j = Sum.inr p.1 then zMon n ((p.2 : ℤ) + 1) else 0) = _
    split_ifs
    · rw [map_one, mul_one]
    · rw [map_zero, mul_zero]
  have prod (i j : ℤ) (a b : A) : coef n 0 (star (zMon n i * incl n a) * (zMon n j * incl n b)) =
      if i = j then star a * b else 0 := by
    have h : star (zMon n i * incl n a) * (zMon n j * incl n b) =
        zMon n (j - i) * incl n (star a * b) := by
      rw [star_mul', star_zMon, ← incl_star, map_mul, sub_eq_add_neg, zMon_add]
      ring
    rw [h, coef_zMon_mul, coef_incl]
    exact if_congr (by omega) rfl rfl
  refine Matrix.ext fun d d' => ?_
  rw [Matrix.map_apply, entry, _root_.map_sum]
  rcases d with d | (p | p) <;> rcases d' with d' | (q | q)
  · simp only [col, prod, ite_true]
    rcases d with d | d <;> rcases d' with d' | d' <;>
      simp [hyp, one_apply, eq_comm]
    all_goals split_ifs <;> simp
  · simp only [col, colL, prod]
    rw [fromBlocks_apply₁₂, Matrix.zero_apply]
    exact Finset.sum_eq_zero fun t _ => ite_eq_right (by omega)
  · simp only [col, colR, prod]
    rw [fromBlocks_apply₁₂, Matrix.zero_apply]
    exact Finset.sum_eq_zero fun t _ => ite_eq_right (by omega)
  · simp only [col, colL, prod]
    rw [fromBlocks_apply₂₁, Matrix.zero_apply]
    exact Finset.sum_eq_zero fun t _ => ite_eq_right (by omega)
  · simp only [colL, prod]
    rw [fromBlocks_apply₂₂, fromBlocks_apply₁₁, Matrix.zero_apply]
    exact Finset.sum_eq_zero fun t _ => by simp
  · simp only [colL, colR, prod]
    rw [fromBlocks_apply₂₂, fromBlocks_apply₁₂, one_apply]
    obtain ⟨t0, a0⟩ := p
    obtain ⟨t1, a1⟩ := q
    rw [Finset.sum_eq_single t0]
    · simp only [Sum.inr.injEq, ite_true, star_one, one_mul, Prod.mk.injEq]
      by_cases ha : a0 = a1
      · subst ha
        simp
      · rw [ite_eq_right fun h => ha (Fin.ext (by omega)), ite_eq_right fun h => ha h.2]
    · intro t _ ht
      simp [ht]
    · simp
  · simp only [col, colR, prod]
    rw [fromBlocks_apply₂₁, Matrix.zero_apply]
    exact Finset.sum_eq_zero fun t _ => ite_eq_right (by omega)
  · simp only [colR, colL, prod]
    rw [fromBlocks_apply₂₂, fromBlocks_apply₂₁, Matrix.zero_apply]
    exact Finset.sum_eq_zero fun t _ => by simp
  · simp only [colR, prod]
    rw [fromBlocks_apply₂₂, fromBlocks_apply₂₂, Matrix.zero_apply]
    exact Finset.sum_eq_zero fun t _ => by simp

theorem exists_exact_data (α : SU (1 : FreeAbelian (n + 1) →* ℤˣ) k r) (h : resSU α = 0) :
    ∃ (s N : ℕ) (I : Type) (_ : Fintype I) (_ : DecidableEq I)
      (f : Matrix (Planes (r + s)) (I ⊕ I) (LaurentCoeff (n + 1))),
      MatDegreeGE (-(N : ℤ)) (uInv (sumSU α (1 : SU _ k s))) ∧
      (∀ c : I ⊕ I → A, resLattice (sumSU α (1 : SU _ k s)) N (f *ᵥ (incl n ∘ c))) ∧
      QEquiv k ((fᴴ * hyp (n + 1) (r + s) * f).map (coef n 0)) (Matrix.fromBlocks 0 1 0 0) ∧
      ∀ x, resLattice (sumSU α (1 : SU _ k s)) N x → ∃ c, f *ᵥ (incl n ∘ c) = x := by
  obtain ⟨N₁, h₁⟩ := exists_matDegreeGE (uInv α)
  have hN₁ : MatDegreeGE (-((N₁ : ℕ) : ℤ)) (uInv α) := h₁
  obtain ⟨M, hM⟩ := exists_matDegreeGE (uMat α)
  have bound (N : ℕ) (hN : N₁ ≤ N) : MatDegreeGE (-(N : ℤ)) (uInv α) := fun i j d hd =>
    h₁ i j d (by omega)
  have zero (N : ℕ) (hN : N₁ ≤ N) : projClass k
      ((windowModel (bound N hN) hM).psi (hyp (n + 1) r)) (windowModel (bound N hN) hM).e = 0 := by
    change (windowModel (bound N hN) hM).cls k (hyp (n + 1) r) = 0
    rw [cls_eq_resClass (bound N hN), ← resSU_eq (bound N hN), h]
  have sumBound (N : ℕ) (hN : N₁ ≤ N) (s : ℕ) :
      MatDegreeGE (-(N : ℤ)) (uInv (sumSU α (1 : SU (1 : FreeAbelian (n + 1) →* ℤˣ) k s))) := by
    have e : uInv (sumSU α (1 : SU (1 : FreeAbelian (n + 1) →* ℤˣ) k s)) =
        leftCoord n r s * uInv α * (leftCoord n r s)ᴴ +
          rightCoord n r s * (rightCoord n r s)ᴴ := by
      have d := sumCoords α (1 : SU (1 : FreeAbelian (n + 1) →* ℤˣ) k s)
      have one : uInv (1 : SU (1 : FreeAbelian (n + 1) →* ℤˣ) k s) = 1 := by
        change ((1 : SU _ k s).1⁻¹).val = 1
        rw [OneMemClass.coe_one, inv_one, Units.val_one]
      have h1 := d.uInv_left
      have h2 := d.uInv_right
      rw [one, Matrix.mul_one] at h2
      conv_lhs => rw [← Matrix.mul_one (uInv _), ← d.complete]
      rw [Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h1, h2]
    rw [e]
    have c (Y X : Type) [Fintype X] [DecidableEq X] (a : Y → X) [DecidableEq Y] :
        MatDegreeGE 0 (coordMatrix Λ a) ∧ MatDegreeGE 0 (coordMatrix Λ a)ᴴ := by
      have e1 : coordMatrix Λ a = (coordMatrix A a).map (incl n) := (coordMatrix_map _ _).symm
      rw [e1, map_incl_conjTranspose]
      exact ⟨matDegreeGE_map_incl _, matDegreeGE_map_incl _⟩
    have h1 := ((c _ _ ((leftPlanes r s).sumMap (leftPlanes r s))).1.mul (bound N hN)).mul
      (c _ _ ((leftPlanes r s).sumMap (leftPlanes r s))).2
    have h2 := (c _ _ ((rightPlanes r s).sumMap (rightPlanes r s))).1.mul
      (c _ _ ((rightPlanes r s).sumMap (rightPlanes r s))).2
    intro i j d hd
    have h3 := h1 i j d (by omega)
    have h4 := h2 i j d (by omega)
    change coef n d ((_ : Λ) + _) = 0
    rw [map_add]
    rw [leftCoord, rightCoord, h3, h4, add_zero]
  set N₀ := N₁ with hN₀
  set N := N₀ + 1 with hN
  have hNN : N₁ ≤ N := by omega
  set m₀ := windowModel (bound N hNN) hM with hm₀
  obtain ⟨s, m, X, Y, hXY, hYX, hq⟩ := exists_hyperbolic_of_projClass_eq_zero m₀.idem
    (windowModel_nonsingular (bound N hNN) hM) (zero N hNN)
  set g₀ := m₀.g with hg₀
  set g₁ := constantModel n s N₀ with hg₁
  have d := sumCoords α (1 : SU (1 : FreeAbelian (n + 1) →* ℤˣ) k s)
  have one_lattice (y : Planes s → Λ) :
      resLattice (1 : SU (1 : FreeAbelian (n + 1) →* ℤˣ) k s) N y ↔
        HasDegreeGE 0 y ∧ HasDegreeLT N y := by
    have one : uInv (1 : SU (1 : FreeAbelian (n + 1) →* ℤˣ) k s) = 1 := by
      change ((1 : SU _ k s).1⁻¹).val = 1
      rw [OneMemClass.coe_one, inv_one, Units.val_one]
    rw [resLattice, one, one_mulVec]
  set G := fromCols (leftCoord n r s * g₀) (rightCoord n r s * g₁) with hG
  set Z := (Matrix.fromBlocks X 0 0 (1 : Matrix (HigherPlanes s N₀) (HigherPlanes s N₀) A)).submatrix
    (Equiv.sumAssoc m₀.I (Planes s) (HigherPlanes s N₀)).symm id with hZ
  set I := Fin m ⊕ (Fin s × Fin N₀)
  set eI : I ⊕ I ≃ (Fin m ⊕ Fin m) ⊕ HigherPlanes s N₀ := Equiv.sumSumSumComm _ _ _ _ with heI
  set f := (G * Z.map (incl n)).submatrix id eI with hf
  have fv (c : I ⊕ I → A) : f *ᵥ (incl n ∘ c) =
      leftCoord n r s *ᵥ (g₀ *ᵥ (incl n ∘ ((Z *ᵥ (c ∘ eI.symm)) ∘ Sum.inl))) +
        rightCoord n r s *ᵥ (g₁ *ᵥ (incl n ∘ ((Z *ᵥ (c ∘ eI.symm)) ∘ Sum.inr))) := by
    have h1 : f *ᵥ (incl n ∘ c) = (G * Z.map (incl n)) *ᵥ (incl n ∘ (c ∘ eI.symm)) := by
      rw [hf, submatrix_mulVec_equiv]
      rfl
    have h2 : Z.map (incl n) *ᵥ (incl n ∘ (c ∘ eI.symm)) = incl n ∘ (Z *ᵥ (c ∘ eI.symm)) :=
      funext fun a => (RingHom.map_mulVec (incl n) Z _ a).symm
    rw [h1, ← mulVec_mulVec, h2, hG, fromCols_mulVec, mulVec_mulVec, mulVec_mulVec]
    rfl
  refine ⟨s, N, I, inferInstance, inferInstance, f, sumBound N hNN s, fun c => ?_, ?_,
    fun x hx => ?_⟩
  · rw [fv, d.range]
    exact ⟨_, _, m₀.mem _, (one_lattice _).2 (constantModel_mem _), rfl⟩
  · have hcross : (Gᴴ * hyp (n + 1) (r + s) * G).map (coef n 0) =
        Matrix.fromBlocks (m₀.psi (hyp (n + 1) r)) 0 0
          (Matrix.fromBlocks (hyp n s) 0 0 (Matrix.fromBlocks 0 1 0 0)) := by
      have e : Gᴴ * hyp (n + 1) (r + s) * G = Matrix.fromBlocks
          (g₀ᴴ * hyp (n + 1) r * g₀) 0 0 (g₁ᴴ * hyp (n + 1) s * g₁) := by
        have block {a b : Type} [Fintype a] [Fintype b]
            (P : Matrix (Planes (r + s)) a Λ) (Q : Matrix (Planes (r + s)) b Λ) :
            (fromCols P Q)ᴴ * hyp (n + 1) (r + s) * fromCols P Q =
              Matrix.fromBlocks (Pᴴ * hyp (n + 1) (r + s) * P) (Pᴴ * hyp (n + 1) (r + s) * Q)
                (Qᴴ * hyp (n + 1) (r + s) * P) (Qᴴ * hyp (n + 1) (r + s) * Q) := by
          rw [conjTranspose_fromCols_eq_fromRows_conjTranspose, fromRows_mul,
            fromRows_mul_fromCols]
        have quad {a b p q : Type} [Fintype a] [Fintype b] [Fintype p] [Fintype q]
            (T : Matrix (Planes (r + s)) p Λ) (T' : Matrix (Planes (r + s)) q Λ)
            (P : Matrix p a Λ) (Q : Matrix q b Λ) :
            (T * P)ᴴ * hyp (n + 1) (r + s) * (T' * Q) = Pᴴ * (Tᴴ * hyp (n + 1) (r + s) * T') * Q := by
          simp only [conjTranspose_mul, Matrix.mul_assoc]
        rw [hG, block, quad, quad, quad, quad, d.left_hyp, d.right_hyp, d.left_right,
          d.right_left]
        simp only [Matrix.mul_zero, Matrix.zero_mul]
      rw [e, fromBlocks_map, Matrix.map_zero _ (map_zero _), Matrix.map_zero _ (map_zero _),
        hg₁, coefZero_constantModel]
      rfl
    have e1 : (fᴴ * hyp (n + 1) (r + s) * f).map (coef n 0) =
        (Zᴴ * (Gᴴ * hyp (n + 1) (r + s) * G).map (coef n 0) * Z).submatrix eI eI := by
      rw [← coefZero_conj_incl, submatrix_map, hf, conjTranspose_submatrix]
      congr 1
      have h1 : ((G * Z.map (incl n))ᴴ).submatrix (⇑eI) id * hyp (n + 1) (r + s) *
          (G * Z.map (incl n)).submatrix id ⇑eI =
          ((G * Z.map (incl n))ᴴ * hyp (n + 1) (r + s) * (G * Z.map (incl n))).submatrix eI eI := by
        rw [submatrix_mul _ _ eI id eI Function.bijective_id,
          submatrix_mul _ _ eI id id Function.bijective_id, submatrix_id_id]
      rw [h1]
      simp only [conjTranspose_mul, Matrix.mul_assoc]
    have e2 : Zᴴ * (Gᴴ * hyp (n + 1) (r + s) * G).map (coef n 0) * Z = Matrix.fromBlocks
        (Xᴴ * Matrix.fromBlocks (m₀.psi (hyp (n + 1) r)) 0 0 (hyp n s) * X) 0 0
          (Matrix.fromBlocks 0 1 0 0) := by
      have assoc : (Matrix.fromBlocks (m₀.psi (hyp (n + 1) r)) 0 0
          (Matrix.fromBlocks (hyp n s) 0 0 (Matrix.fromBlocks 0 1 0 0 :
            Matrix (HigherPlanes s N₀) (HigherPlanes s N₀) A))) =
          (Matrix.fromBlocks (Matrix.fromBlocks (m₀.psi (hyp (n + 1) r)) 0 0 (hyp n s)) 0 0
            (Matrix.fromBlocks 0 1 0 0)).submatrix
              (Equiv.sumAssoc m₀.I (Planes s) (HigherPlanes s N₀)).symm
              (Equiv.sumAssoc m₀.I (Planes s) (HigherPlanes s N₀)).symm := by
        refine Matrix.ext fun a b => ?_
        rcases a with a | (a | a) <;> rcases b with b | (b | b) <;> rfl
      rw [hcross, assoc, hZ, conjTranspose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv,
        submatrix_id_id, fromBlocks_conjTranspose, fromBlocks_multiply, fromBlocks_multiply]
      simp only [conjTranspose_zero, conjTranspose_one, Matrix.mul_zero, Matrix.zero_mul,
        add_zero, zero_add, Matrix.one_mul, Matrix.mul_one]
    have e3 : (Matrix.fromBlocks
        (Matrix.fromBlocks 0 1 0 0 : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) A) 0 0
        (Matrix.fromBlocks 0 1 0 0 :
          Matrix (HigherPlanes s N₀) (HigherPlanes s N₀) A)).submatrix eI eI =
        (Matrix.fromBlocks 0 1 0 0 : Matrix (I ⊕ I) (I ⊕ I) A) := by
      refine Matrix.ext fun a b => ?_
      have h1 (x : Fin m) : eI (Sum.inl (Sum.inl x)) = Sum.inl (Sum.inl x) := rfl
      have h2 (x : Fin s × Fin N₀) : eI (Sum.inl (Sum.inr x)) = Sum.inr (Sum.inl x) := rfl
      have h3 (x : Fin m) : eI (Sum.inr (Sum.inl x)) = Sum.inl (Sum.inr x) := rfl
      have h4 (x : Fin s × Fin N₀) : eI (Sum.inr (Sum.inr x)) = Sum.inr (Sum.inr x) := rfl
      rcases a with (a | a) | (a | a) <;> rcases b with (b | b) | (b | b) <;>
        simp only [submatrix_apply, h1, h2, h3, h4, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
          fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.zero_apply, one_apply, Sum.inl.injEq,
          Sum.inr.injEq, reduceCtorEq, ite_false]
    rw [e1, e2, ← e3]
    obtain ⟨χ, hχ⟩ := QEquiv.fromBlocks hq (QEquiv.refl (k := k)
      (Matrix.fromBlocks 0 1 0 0 : Matrix (HigherPlanes s N₀) (HigherPlanes s N₀) A))
    refine ⟨χ.submatrix eI eI, ?_⟩
    rw [hχ, conjTranspose_submatrix]
    rfl
  · obtain ⟨x₁, x₂, hx₁, hx₂, rfl⟩ := (d.range _ _).1 hx
    obtain ⟨w, hw⟩ := m₀.surj x₁ hx₁
    obtain ⟨hy₁, hy₂⟩ := (one_lattice _).1 hx₂
    obtain ⟨t, ht⟩ := exists_constantModel_eq (N₀ := N₀) hy₁ hy₂
    set w' := m₀.e *ᵥ w with hw'
    have gw : g₀ *ᵥ (incl n ∘ w') = x₁ := by
      have h1 : incl n ∘ w' = m₀.e.map (incl n) *ᵥ (incl n ∘ w) :=
        funext fun a => RingHom.map_mulVec (incl n) m₀.e w a
      rw [h1, mulVec_mulVec, hg₀, m₀.g_mul, hw]
    set c₁ := Y *ᵥ Sum.elim w' (t ∘ Sum.inl) with hc₁
    have hX : X *ᵥ c₁ = Sum.elim w' (t ∘ Sum.inl) := by
      rw [hc₁, mulVec_mulVec, hXY, fromBlocks_mulVec]
      simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, zero_mulVec, add_zero, zero_add,
        one_mulVec]
      rw [hw', mulVec_mulVec, m₀.idem]
    set c : I ⊕ I → A := Sum.elim c₁ (t ∘ Sum.inr) ∘ eI with hc
    have hZc : Z *ᵥ (c ∘ eI.symm) = Sum.elim w' t := by
      have h1 : c ∘ eI.symm = Sum.elim c₁ (t ∘ Sum.inr) := by
        rw [hc, Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id]
      rw [h1, hZ]
      change (Matrix.fromBlocks X 0 0 1 *ᵥ Sum.elim c₁ (t ∘ Sum.inr)) ∘ _ = _
      rw [fromBlocks_mulVec]
      simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, zero_mulVec, add_zero, zero_add,
        one_mulVec]
      rw [hX]
      refine funext fun a => ?_
      rcases a with a | (a | a) <;> rfl
    refine ⟨c, ?_⟩
    rw [fv, hZc, Sum.elim_comp_inl, Sum.elim_comp_inr, gw, hg₁, ht]

end Novikov.WallSurgery.Tori
