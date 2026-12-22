module

public import Novikov.WallSurgery.Tori.Laurent.Lattice
public import Mathlib.Data.Matrix.Block

@[expose] public section

noncomputable section

namespace Novikov.WallSurgery.Tori

open _root_.Novikov.Wall
open Matrix
open scoped Matrix

variable {n k r : ℕ}

local notation "A" => LaurentCoeff n
local notation "Λ" => LaurentCoeff (n + 1)

section Degrees

variable {J J' J'' : Type*} [Fintype J] [Fintype J']

def trGE (N : ℤ) (v : J → LaurentCoeff (n + 1)) : J → LaurentCoeff (n + 1) :=
  fun i => truncGE n N (v i)

def MatDegreeGE (d : ℤ) (T : Matrix J' J (LaurentCoeff (n + 1))) : Prop :=
  ∀ i j, ∀ e < d, coef n e (T i j) = 0

def MatDegreeLE (d : ℤ) (T : Matrix J' J (LaurentCoeff (n + 1))) : Prop :=
  ∀ i j e, d < e → coef n e (T i j) = 0

omit [Fintype J'] in
theorem hasDegreeGE_mulVec {d N : ℤ} {T : Matrix J' J Λ} (hT : MatDegreeGE d T) {v : J → Λ}
    (hv : HasDegreeGE N v) : HasDegreeGE (N + d) (T *ᵥ v) := by
  intro i e he
  change coef n e (∑ j, T i j * v j) = 0
  rw [_root_.map_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [coef_mul e (T i j) (v j) subset_rfl]
  refine Finset.sum_eq_zero fun b _ => ?_
  by_cases hb : b < N
  · rw [hv j b hb, mul_zero]
  · rw [hT i j (e - b) (by omega), zero_mul]

omit [Fintype J'] in
theorem hasDegreeLT_mulVec {d N : ℤ} {T : Matrix J' J Λ} (hT : MatDegreeLE d T) {v : J → Λ}
    (hv : HasDegreeLT N v) : HasDegreeLT (N + d) (T *ᵥ v) := by
  intro i e he
  change coef n e (∑ j, T i j * v j) = 0
  rw [_root_.map_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [coef_mul e (T i j) (v j) subset_rfl]
  refine Finset.sum_eq_zero fun b _ => ?_
  by_cases hb : N ≤ b
  · rw [hv j b hb, mul_zero]
  · rw [hT i j (e - b) (by omega), zero_mul]

omit [Fintype J'] in
theorem MatDegreeGE.mul {d d' : ℤ} {T : Matrix J'' J Λ} {S : Matrix J J' Λ}
    (hT : MatDegreeGE d T) (hS : MatDegreeGE d' S) : MatDegreeGE (d + d') (T * S) := by
  intro i l e he
  have := hasDegreeGE_mulVec hT (v := fun j => S j l) (N := d') (fun j b hb => hS j l b hb)
  exact this i e (by omega)

omit [Fintype J'] in
theorem MatDegreeLE.mul {d d' : ℤ} {T : Matrix J'' J Λ} {S : Matrix J J' Λ}
    (hT : MatDegreeLE d T) (hS : MatDegreeLE d' S) : MatDegreeLE (d + d') (T * S) := by
  intro i l e he
  have := hasDegreeLT_mulVec hT (v := fun j => S j l) (N := d' + 1)
    (fun j b hb => hS j l b (by omega))
  exact this i e (by omega)

omit [Fintype J] [Fintype J'] in
theorem MatDegreeGE.conjTranspose {d : ℤ} {T : Matrix J' J Λ} (hT : MatDegreeGE d T) :
    MatDegreeLE (-d) Tᴴ := by
  intro i j e he
  rw [conjTranspose_apply, coef_star, hT j i (-e) (by omega), star_zero]

omit [Fintype J] [Fintype J'] in
theorem matDegreeGE_map_incl (X : Matrix J' J A) : MatDegreeGE 0 (X.map (incl n)) := by
  intro i j e he
  rw [Matrix.map_apply, coef_incl, ite_eq_right he.ne]

omit [Fintype J] [Fintype J'] in
theorem matDegreeLE_map_incl (X : Matrix J' J A) : MatDegreeLE 0 (X.map (incl n)) := by
  intro i j e he
  rw [Matrix.map_apply, coef_incl, ite_eq_right he.ne']

theorem exists_matDegreeGE (T : Matrix J' J Λ) : ∃ N : ℕ, MatDegreeGE (-(N : ℤ)) T := by
  refine ⟨Finset.univ.sup fun p : J' × J => (zSupport (T p.1 p.2)).sup fun e => (-e).toNat,
    fun i j e he => not_not.1 fun h => ?_⟩
  have h1 := Finset.le_sup (f := fun e => (-e).toNat) (mem_zSupport_of_coef_ne_zero h)
  have h2 := Finset.le_sup (f := fun p : J' × J => (zSupport (T p.1 p.2)).sup fun e => (-e).toNat)
    (Finset.mem_univ (i, j))
  have := h1.trans h2
  omega

omit [Fintype J] in
theorem coef_trGE (N e : ℤ) (v : J → Λ) (i : J) :
    coef n e (trGE N v i) = if N ≤ e then coef n e (v i) else 0 :=
  coef_truncGE N e (v i)

omit [Fintype J] in
theorem hasDegreeGE_trGE (N : ℤ) (v : J → Λ) : HasDegreeGE N (trGE N v) := by
  intro i e he
  rw [coef_trGE, ite_eq_right (by omega)]

omit [Fintype J] in
theorem hasDegreeLT_sub_trGE (N : ℤ) (v : J → Λ) : HasDegreeLT N (v - trGE N v) := by
  intro i e he
  rw [Pi.sub_apply, _root_.map_sub, coef_trGE, ite_eq_left he, sub_self]

omit [Fintype J] in
theorem trGE_of_hasDegreeGE {N : ℤ} {v : J → Λ} (h : HasDegreeGE N v) : trGE N v = v := by
  refine funext fun i => laurent_ext fun e => ?_
  rw [coef_trGE]
  split_ifs with he
  · rfl
  · rw [h i e (by omega)]

omit [Fintype J] in
theorem trGE_add (N : ℤ) (u v : J → Λ) : trGE N (u + v) = trGE N u + trGE N v :=
  funext fun i => _root_.map_add (truncGE n N) (u i) (v i)

omit [Fintype J] in
theorem trGE_smul (N : ℤ) (a : A) (v : J → Λ) : trGE N (incl n a • v) = incl n a • trGE N v := by
  refine funext fun i => laurent_ext fun e => ?_
  rw [coef_trGE, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, coef_incl_mul,
    coef_incl_mul, coef_trGE]
  split_ifs
  · rfl
  · rw [mul_zero]

theorem coef_zero_star_mul_eq_zero {a b : Λ} (h : ∀ j, coef n j a = 0 ∨ coef n j b = 0) :
    coef n 0 (star a * b) = 0 := by
  rw [coef_mul 0 (star a) b subset_rfl]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [coef_star, zero_sub, neg_neg]
  rcases h j with h | h
  · rw [h, star_zero, zero_mul]
  · rw [h, mul_zero]

theorem coef_zero_pair_eq_zero {N : ℤ} {x y : J → Λ} (hx : HasDegreeLT N x)
    (hy : HasDegreeGE N y) (X : Matrix J J A) :
    coef n 0 (star x ⬝ᵥ X.map (incl n) *ᵥ y) = 0 := by
  have h := hasDegreeGE_mulVec (matDegreeGE_map_incl X) hy
  rw [add_zero] at h
  change coef n 0 (∑ i, star (x i) * (X.map (incl n) *ᵥ y) i) = 0
  rw [_root_.map_sum]
  refine Finset.sum_eq_zero fun i _ => coef_zero_star_mul_eq_zero fun j => ?_
  by_cases hj : j < N
  · exact Or.inr (h i j hj)
  · exact Or.inl (hx i j (by omega))

theorem coef_zero_pair_eq_zero' {N : ℤ} {x y : J → Λ} (hx : HasDegreeGE N x)
    (hy : HasDegreeLT N y) (X : Matrix J J A) :
    coef n 0 (star x ⬝ᵥ X.map (incl n) *ᵥ y) = 0 := by
  have h := hasDegreeLT_mulVec (matDegreeLE_map_incl X) hy
  rw [add_zero] at h
  change coef n 0 (∑ i, star (x i) * (X.map (incl n) *ᵥ y) i) = 0
  rw [_root_.map_sum]
  refine Finset.sum_eq_zero fun i _ => coef_zero_star_mul_eq_zero fun j => ?_
  by_cases hj : j < N
  · exact Or.inl (hx i j hj)
  · exact Or.inr (h i j (by omega))

end Degrees

section Unitary

abbrev Planes (r : ℕ) := Fin r ⊕ Fin r

abbrev uMat (α : SU (1 : FreeAbelian (n + 1) →* ℤˣ) k r) :
    Matrix (Planes r) (Planes r) (LaurentCoeff (n + 1)) := α.1.val

abbrev uInv (α : SU (1 : FreeAbelian (n + 1) →* ℤˣ) k r) :
    Matrix (Planes r) (Planes r) (LaurentCoeff (n + 1)) := (α.1⁻¹).val

variable (α β : SU (1 : FreeAbelian (n + 1) →* ℤˣ) k r)

theorem uMat_mul_uInv : uMat α * uInv α = 1 := α.1.mul_inv

theorem uInv_mul_uMat : uInv α * uMat α = 1 := α.1.inv_mul

theorem uMat_mul_uInv_mulVec (x : Planes r → Λ) : uMat α *ᵥ (uInv α *ᵥ x) = x := by
  rw [mulVec_mulVec, uMat_mul_uInv, one_mulVec]

theorem uInv_mul_uMat_mulVec (x : Planes r → Λ) : uInv α *ᵥ (uMat α *ᵥ x) = x := by
  rw [mulVec_mulVec, uInv_mul_uMat, one_mulVec]

theorem symm_hyp_map_incl :
    (symm k (hyp n r)).map (incl n) = symm k (hyp (n + 1) r) := by
  rw [symm_hyp, symm_hyp, fromBlocks_map, Matrix.map_zero _ (map_zero _),
    Matrix.map_one _ (map_zero _) (map_one _), Matrix.map_smul _ _ (map_zsmul _ _),
    Matrix.map_one _ (map_zero _) (map_one _)]

theorem qEquiv_uMat : QEquiv k ((uMat α)ᴴ * hyp (n + 1) r * uMat α) (hyp (n + 1) r) :=
  HermitianForm.ofMatrix_eq_ofMatrix_iff.1
    (HermitianForm.mem_unitaryGroup_ofMatrix_iff.1 α.2.1)

theorem uMat_isometry :
    (uMat α)ᴴ * (symm k (hyp n r)).map (incl n) * uMat α = (symm k (hyp n r)).map (incl n) := by
  rw [symm_hyp_map_incl, ← symm_conj]
  exact (qEquiv_uMat α).symm_eq

theorem pair_uMat (x y : Planes r → Λ) :
    star (uMat α *ᵥ x) ⬝ᵥ (symm k (hyp n r)).map (incl n) *ᵥ (uMat α *ᵥ y) =
      star x ⬝ᵥ (symm k (hyp n r)).map (incl n) *ᵥ y := by
  rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, uMat_isometry]

theorem uMat_eq_conj_uInv :
    uMat α = (Matrix.fromBlocks 0 (sign k • 1) 1 0 : Matrix (Planes r) (Planes r) A).map (incl n) *
      ((uInv α)ᴴ * (symm k (hyp n r)).map (incl n)) := by
  have h : (symm k (hyp n r)).map (incl n) * uMat α =
      (uInv α)ᴴ * (symm k (hyp n r)).map (incl n) := by
    have e := congrArg ((uInv α)ᴴ * ·) (uMat_isometry α)
    simp only [← Matrix.mul_assoc] at e
    rwa [← conjTranspose_mul, uMat_mul_uInv, conjTranspose_one, Matrix.one_mul] at e
  have h' : (Matrix.fromBlocks 0 (sign k • 1) 1 0 : Matrix (Planes r) (Planes r) A) *
      symm k (hyp n r) = 1 := mul_eq_one_comm.1 (symm_hyp_mul_inverse r)
  rw [← h, ← Matrix.mul_assoc, ← Matrix.map_mul, h', Matrix.map_one _ (map_zero _) (map_one _),
    Matrix.one_mul]

theorem matDegreeLE_uMat {N : ℤ} (h : MatDegreeGE (-N) (uInv α)) : MatDegreeLE N (uMat α) := by
  have h1 := (h.conjTranspose).mul (matDegreeLE_map_incl (n := n) (symm k (hyp n r)))
  have h2 := (matDegreeLE_map_incl (n := n)
    (Matrix.fromBlocks 0 (sign k • 1) 1 0 : Matrix (Planes r) (Planes r) A)).mul h1
  rw [← uMat_eq_conj_uInv, neg_neg, add_zero, zero_add] at h2
  exact h2

end Unitary

theorem coefZero_symm {I : Type} (X : Matrix I I Λ) :
    (symm k X).map (coef n 0) = symm k (X.map (coef n 0)) := by
  unfold symm
  rw [Matrix.map_add _ (_root_.map_add _), Matrix.map_smul _ _ (map_zsmul _ _),
    coefZero_conjTranspose]

section Window

variable (α : SU (1 : FreeAbelian (n + 1) →* ℤˣ) k r) (N M : ℕ)

def resLattice (x : Planes r → Λ) : Prop :=
  HasDegreeGE 0 (uInv α *ᵥ x) ∧ HasDegreeLT N x

def resProj (x : Planes r → Λ) : Planes r → Λ :=
  uMat α *ᵥ trGE 0 (uInv α *ᵥ x) - trGE N (uMat α *ᵥ trGE 0 (uInv α *ᵥ x))

theorem resProj_add (x y : Planes r → Λ) :
    resProj α N (x + y) = resProj α N x + resProj α N y := by
  simp only [resProj, mulVec_add, trGE_add]
  abel

theorem resProj_smul (a : A) (x : Planes r → Λ) :
    resProj α N (incl n a • x) = incl n a • resProj α N x := by
  simp only [resProj, mulVec_smul, trGE_smul, smul_sub]

variable {α N M}

theorem resProj_mem (hN : MatDegreeGE (-(N : ℤ)) (uInv α)) (x : Planes r → Λ) :
    resLattice α N (resProj α N x) := by
  refine ⟨?_, hasDegreeLT_sub_trGE _ _⟩
  rw [resProj, mulVec_sub, uInv_mul_uMat_mulVec]
  intro i e he
  have h := hasDegreeGE_mulVec hN (hasDegreeGE_trGE (N : ℤ)
    (uMat α *ᵥ trGE 0 (uInv α *ᵥ x)))
  rw [add_neg_cancel] at h
  rw [Pi.sub_apply, _root_.map_sub, hasDegreeGE_trGE 0 _ i e he, h i e he, sub_self]

theorem resProj_of_mem {x : Planes r → Λ} (hx : resLattice α N x) : resProj α N x = x := by
  rw [resProj, trGE_of_hasDegreeGE hx.1, uMat_mul_uInv_mulVec]
  have h : trGE (N : ℤ) x = 0 := by
    refine funext fun i => laurent_ext fun e => ?_
    rw [coef_trGE, Pi.zero_apply, map_zero]
    split_ifs with he
    · exact hx.2 i e he
    · rfl
  rw [h, sub_zero]

theorem coef_pair_resProj (x : Planes r → Λ) {q : Planes r → Λ} (hq : resLattice α N q) :
    coef n 0 (star (resProj α N x) ⬝ᵥ (symm k (hyp n r)).map (incl n) *ᵥ q) =
      coef n 0 (star x ⬝ᵥ (symm k (hyp n r)).map (incl n) *ᵥ q) := by
  set t := trGE 0 (uInv α *ᵥ x) with ht
  have h : x - resProj α N x =
      uMat α *ᵥ (uInv α *ᵥ x - t) + trGE N (uMat α *ᵥ t) := by
    rw [resProj, ← ht, mulVec_sub, uMat_mul_uInv_mulVec]
    abel
  have h0 : coef n 0 (star (x - resProj α N x) ⬝ᵥ (symm k (hyp n r)).map (incl n) *ᵥ q) =
      0 := by
    rw [h, star_add, add_dotProduct, _root_.map_add]
    have h1 := pair_uMat α (uInv α *ᵥ x - t) (uInv α *ᵥ q)
    rw [uMat_mul_uInv_mulVec] at h1
    rw [h1, coef_zero_pair_eq_zero (hasDegreeLT_sub_trGE 0 _) hq.1,
      coef_zero_pair_eq_zero' (hasDegreeGE_trGE _ _) hq.2, add_zero]
  rw [star_sub, sub_dotProduct, _root_.map_sub, sub_eq_zero] at h0
  exact h0.symm

theorem resLattice_hasDegreeGE (hM : MatDegreeGE (-(M : ℤ)) (uMat α)) {x : Planes r → Λ}
    (hx : resLattice α N x) : HasDegreeGE (-(M : ℤ)) x := by
  have h := hasDegreeGE_mulVec hM hx.1
  rwa [uMat_mul_uInv_mulVec, zero_add] at h

theorem resLattice_sub {x y : Planes r → Λ} (hx : resLattice α N x) (hy : resLattice α N y) :
    resLattice α N (x - y) := by
  constructor
  · intro i e he
    rw [mulVec_sub, Pi.sub_apply, _root_.map_sub, hx.1 i e he, hy.1 i e he, sub_self]
  · intro i e he
    rw [Pi.sub_apply, _root_.map_sub, hx.2 i e he, hy.2 i e he, sub_self]

variable (n r N M) in
def windowE : Matrix (Planes r) (Planes r × Fin (M + N)) (LaurentCoeff (n + 1)) :=
  Matrix.of fun i w => if i = w.1 then zMon n ((w.2 : ℤ) - M) else 0

variable (N M) in
def windowCoords (x : Planes r → Λ) : Planes r × Fin (M + N) → A :=
  fun w => coef n ((w.2 : ℤ) - M) (x w.1)

theorem coef_windowE_mulVec (c : Planes r × Fin (M + N) → A) (i : Planes r) (e : ℤ) :
    coef n e ((windowE n r N M *ᵥ (incl n ∘ c)) i) =
      ∑ a : Fin (M + N), if e = (a : ℤ) - M then c (i, a) else 0 := by
  have h : (windowE n r N M *ᵥ (incl n ∘ c)) i =
      ∑ a : Fin (M + N), zMon n ((a : ℤ) - M) * incl n (c (i, a)) := by
    change ∑ w, windowE n r N M i w * incl n (c w) = _
    rw [Fintype.sum_prod_type, Finset.sum_eq_single i]
    · exact Finset.sum_congr rfl fun a _ => by rw [windowE, Matrix.of_apply, ite_eq_left rfl]
    · intro j _ hj
      exact Finset.sum_eq_zero fun a _ => by
        rw [windowE, Matrix.of_apply, ite_eq_right (Ne.symm hj), zero_mul]
    · simp
  rw [h, _root_.map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [coef_zMon_mul, coef_incl]
  exact if_congr sub_eq_zero rfl rfl

theorem windowE_windowCoords {x : Planes r → Λ} (h1 : HasDegreeGE (-(M : ℤ)) x)
    (h2 : HasDegreeLT N x) : windowE n r N M *ᵥ (incl n ∘ windowCoords N M x) = x := by
  refine funext fun i => laurent_ext fun e => ?_
  rw [coef_windowE_mulVec]
  by_cases he : -(M : ℤ) ≤ e ∧ e < N
  · have hlt : (e + M).toNat < M + N := by omega
    rw [Finset.sum_eq_single ⟨(e + M).toNat, hlt⟩]
    · have h : ((e + M).toNat : ℤ) - M = e := by omega
      rw [ite_eq_left h.symm, windowCoords, h]
    · intro a _ ha
      refine ite_eq_right fun h => ha (Fin.ext ?_)
      change (a : ℕ) = (e + M).toNat
      omega
    · simp
  · rw [Finset.sum_eq_zero fun a _ => ite_eq_right fun h => he (by omega)]
    rcases not_and_or.1 he with h | h
    · exact (h1 i e (by omega)).symm
    · exact (h2 i e (by omega)).symm

variable (α N M) in
def windowG : Matrix (Planes r) (Planes r × Fin (M + N)) (LaurentCoeff (n + 1)) :=
  Matrix.of fun i w => resProj α N (fun i' => windowE n r N M i' w) i

variable (α N M) in
def windowIdem : Matrix (Planes r × Fin (M + N)) (Planes r × Fin (M + N)) (LaurentCoeff n) :=
  Matrix.of fun w w' => windowCoords N M (fun i => windowG α N M i w') w

theorem windowG_mulVec (c : Planes r × Fin (M + N) → A) :
    windowG α N M *ᵥ (incl n ∘ c) = resProj α N (windowE n r N M *ᵥ (incl n ∘ c)) := by
  set f : (Planes r → Λ) →+ (Planes r → Λ) := AddMonoidHom.mk' (resProj α N) (resProj_add α N)
  have expand {κ : Type} [Fintype κ] (X : Matrix (Planes r) κ Λ) (d : κ → A) :
      X *ᵥ (incl n ∘ d) = ∑ w, incl n (d w) • fun i => X i w := by
    refine funext fun i => ?_
    rw [Finset.sum_apply]
    exact Finset.sum_congr rfl fun w _ => mul_comm _ _
  rw [expand, expand (windowE n r N M)]
  change _ = f (∑ w, incl n (c w) • fun i => windowE n r N M i w)
  rw [_root_.map_sum]
  exact Finset.sum_congr rfl fun w _ => (resProj_smul α N _ _).symm

theorem windowIdem_mulVec (c : Planes r × Fin (M + N) → A) :
    windowIdem α N M *ᵥ c = windowCoords N M (windowG α N M *ᵥ (incl n ∘ c)) := by
  refine funext fun w => ?_
  change ∑ w', coef n ((w.2 : ℤ) - M) (windowG α N M w.1 w') * c w' =
    coef n ((w.2 : ℤ) - M) (∑ w', windowG α N M w.1 w' * incl n (c w'))
  rw [_root_.map_sum]
  exact Finset.sum_congr rfl fun w' _ => (coef_mul_incl _ _ _).symm

theorem windowE_coords_of_mem (hM : MatDegreeGE (-(M : ℤ)) (uMat α)) {x : Planes r → Λ}
    (hx : resLattice α N x) : windowE n r N M *ᵥ (incl n ∘ windowCoords N M x) = x :=
  windowE_windowCoords (resLattice_hasDegreeGE hM hx) hx.2

theorem windowG_mem (hN : MatDegreeGE (-(N : ℤ)) (uInv α)) (c : Planes r × Fin (M + N) → A) :
    resLattice α N (windowG α N M *ᵥ (incl n ∘ c)) := by
  rw [windowG_mulVec]
  exact resProj_mem hN _

theorem windowG_coords (hM : MatDegreeGE (-(M : ℤ)) (uMat α)) {x : Planes r → Λ}
    (hx : resLattice α N x) : windowG α N M *ᵥ (incl n ∘ windowCoords N M x) = x := by
  rw [windowG_mulVec, windowE_coords_of_mem hM hx, resProj_of_mem hx]

theorem windowG_idem (hN : MatDegreeGE (-(N : ℤ)) (uInv α))
    (hM : MatDegreeGE (-(M : ℤ)) (uMat α)) (c : Planes r × Fin (M + N) → A) :
    windowG α N M *ᵥ (incl n ∘ (windowIdem α N M *ᵥ c)) = windowG α N M *ᵥ (incl n ∘ c) := by
  rw [windowIdem_mulVec, windowG_coords hM (windowG_mem hN c)]

def windowModel (hN : MatDegreeGE (-(N : ℤ)) (uInv α))
    (hM : MatDegreeGE (-(M : ℤ)) (uMat α)) : LatticeModel (resLattice α N) where
  I := Planes r × Fin (M + N)
  g := windowG α N M
  e := windowIdem α N M
  idem := by
    refine Matrix.toLin'.injective (LinearMap.ext fun c => ?_)
    rw [toLin'_apply, toLin'_apply, ← mulVec_mulVec, windowIdem_mulVec (windowIdem α N M *ᵥ c),
      windowG_idem hN hM, ← windowIdem_mulVec]
  g_mul := by
    refine Matrix.ext fun i w => ?_
    have h := congrFun (windowG_idem hN hM (Pi.single w 1)) i
    have e1 : incl n ∘ (Pi.single w (1 : A)) = Pi.single w 1 :=
      funext fun j => by
        rcases eq_or_ne j w with rfl | hj
        · simp
        · simp [Pi.single_eq_of_ne hj]
    rw [e1, mulVec_single_one, mulVec_single_one] at h
    exact h
  mem := windowG_mem hN
  surj x hx := ⟨_, windowG_coords hM hx⟩
  ker c hc := by
    rw [windowIdem_mulVec, hc]
    refine funext fun w => ?_
    exact map_zero _

theorem windowModel_nonsingular (hN : MatDegreeGE (-(N : ℤ)) (uInv α))
    (hM : MatDegreeGE (-(M : ℤ)) (uMat α)) :
    (windowModel hN hM).Nonsingular k (hyp (n + 1) r) := by
  set m := windowModel hN hM with hm
  set E := windowE n r N M with hE
  set e := windowIdem α N M with he
  set g := windowG α N M with hg
  set M0 := (symm k (hyp n r)).map (incl n) with hM0
  set Mm : Matrix (Planes r × Fin (M + N)) (Planes r × Fin (M + N)) A :=
    symm k (m.psi (hyp (n + 1) r)) with hMm
  have hMg : Mm = (gᴴ * M0 * g).map (coef n 0) := by
    rw [hMm, hM0, symm_hyp_map_incl, ← symm_conj, coefZero_symm]
    rfl
  set Mw := blockDiagonal fun _ : Fin (M + N) => symm k (hyp n r) with hMw
  set Mw' := blockDiagonal fun _ : Fin (M + N) =>
    (Matrix.fromBlocks 0 (sign k • 1) 1 0 : Matrix (Planes r) (Planes r) A) with hMw'
  have hMwE : (Eᴴ * M0 * E).map (coef n 0) = Mw := by
    refine Matrix.ext fun ⟨i, a⟩ ⟨j, b⟩ => ?_
    have h : (Eᴴ * M0 * E) (i, a) (j, b) =
        zMon n ((b : ℤ) - (a : ℤ)) * incl n (symm k (hyp n r) i j) := by
      have col (l : Planes r) : E l (j, b) = if l = j then zMon n ((b : ℤ) - M) else 0 := rfl
      have row (l : Planes r) : Eᴴ (i, a) l = if l = i then zMon n (-((a : ℤ) - M)) else 0 := by
        rw [conjTranspose_apply, hE, windowE, Matrix.of_apply]
        split_ifs
        · exact star_zMon _
        · exact star_zero _
      rw [Matrix.mul_apply, Finset.sum_eq_single j]
      · rw [Matrix.mul_apply, Finset.sum_eq_single i]
        · rw [row, col, ite_eq_left rfl, ite_eq_left rfl, hM0, Matrix.map_apply, mul_right_comm,
            ← zMon_add]
          congr 2
          omega
        · intro l _ hl
          rw [row, ite_eq_right hl, zero_mul]
        · simp
      · intro l _ hl
        rw [col, ite_eq_right hl, mul_zero]
      · simp
    rw [Matrix.map_apply, h, coef_zMon_mul, coef_incl, hMw, blockDiagonal_apply]
    refine if_congr ⟨fun h => ?_, fun h => ?_⟩ rfl rfl
    · change a = b
      exact Fin.ext (by omega)
    · have := congrArg Fin.val (show a = b from h)
      omega
  have hMwMw' : Mw * Mw' = 1 := by
    rw [hMw, hMw', ← blockDiagonal_mul, ← blockDiagonal_one]
    exact congrArg _ (funext fun _ => symm_hyp_mul_inverse r)
  have gE : g = E * e.map (incl n) := by
    refine Matrix.ext fun i w => ?_
    have h : E *ᵥ (incl n ∘ windowCoords N M (fun i => g i w)) = fun i => g i w := by
      refine windowE_coords_of_mem hM ?_
      exact resProj_mem hN _
    exact (congrFun h i).symm
  have perp : (gᴴ * M0 * g).map (coef n 0) = (Eᴴ * M0 * g).map (coef n 0) := by
    refine Matrix.ext fun w w' => ?_
    have h := coef_pair_resProj (α := α) (N := N) (fun i => E i w)
      (q := fun i => g i w') (resProj_mem hN _)
    rw [Matrix.map_apply, Matrix.map_apply, Matrix.mul_assoc, Matrix.mul_assoc]
    exact h
  have hM1 : Mm = Mw * e := by
    rw [hMg, perp]
    conv_lhs => rw [gE, ← Matrix.mul_assoc]
    have := coefZero_incl_mul_mul_incl (n := n) (1 : Matrix (Planes r × Fin (M + N)) _ A)
      (Eᴴ * M0 * E) e
    rwa [Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul, Matrix.one_mul, hMwE] at this
  have hMmH : Mmᴴ = sign k • Mm := conjTranspose_symm _
  have hMwH : Mwᴴ = sign k • Mw := by
    rw [hMw, blockDiagonal_conjTranspose, ← blockDiagonal_smul]
    exact congrArg _ (funext fun _ => conjTranspose_symm _)
  have hM2 : Mm = eᴴ * Mw := by
    have h := congrArg conjTranspose hM1
    rw [hMmH, conjTranspose_mul, hMwH, Matrix.mul_smul] at h
    have h' := congrArg (sign k • ·) h
    simpa only [smul_smul, QuadraticQuotient.sign_mul_sign, one_smul] using h'
  have hee : e * e = e := (windowModel hN hM).idem
  have heMe : eᴴ * Mm * e = Mm := by
    have h1 : eᴴ * eᴴ = eᴴ := by rw [← conjTranspose_mul, hee]
    calc eᴴ * Mm * e = eᴴ * (eᴴ * Mw) * e := by rw [← hM2]
      _ = eᴴ * Mw * e := by rw [← Matrix.mul_assoc eᴴ, h1]
      _ = Mm * e := by rw [← hM2]
      _ = Mm := by rw [hM1, Matrix.mul_assoc, hee]
  have hMw'Mw : Mw' * Mw = 1 := mul_eq_one_comm.1 hMwMw'
  have hswap : e * Mw' = Mw' * eᴴ := by
    have h : Mw * e = eᴴ * Mw := hM1.symm.trans hM2
    calc e * Mw' = Mw' * Mw * (e * Mw') := by rw [hMw'Mw, Matrix.one_mul]
      _ = Mw' * (Mw * e) * Mw' := by simp only [Matrix.mul_assoc]
      _ = Mw' * eᴴ := by
          rw [h]
          simp only [Matrix.mul_assoc, hMwMw', Matrix.mul_one]
  change IsNonsingularProjective (I := Planes r × Fin (M + N)) k (m.psi (hyp (n + 1) r)) e
  refine ⟨e * Mw', ?_, ?_, ?_, ?_⟩
  · rw [← Matrix.mul_assoc, hee]
  · rw [hswap, Matrix.mul_assoc, ← conjTranspose_mul, hee]
  · rw [← hMm, heMe, hM1, Matrix.mul_assoc, ← Matrix.mul_assoc Mw', hMw'Mw, Matrix.one_mul, hee]
  · have h : Mw * e = eᴴ * Mw := hM1.symm.trans hM2
    have h1 : eᴴ * eᴴ = eᴴ := by rw [← conjTranspose_mul, hee]
    rw [← hMm, heMe, hM2]
    calc eᴴ * Mw * (e * Mw') = eᴴ * (Mw * e) * Mw' := by simp only [Matrix.mul_assoc]
      _ = eᴴ := by
          rw [h, ← Matrix.mul_assoc eᴴ, h1, Matrix.mul_assoc, hMwMw', Matrix.mul_one]

end Window

end Novikov.WallSurgery.Tori
