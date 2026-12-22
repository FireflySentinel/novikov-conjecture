module

public import Novikov.WallSurgery.Tori.Laurent.OddResidueClass

@[expose] public section

noncomputable section

namespace Novikov.WallSurgery.Tori

open _root_.Novikov.Wall
open Matrix
open scoped Matrix

variable {n k r s : ℕ}

local notation "A" => LaurentCoeff n
local notation "Λ" => LaurentCoeff (n + 1)

section Coordinates

variable {R : Type*} [CommRing R] [StarRing R] {I J K : Type*} [Fintype I] [DecidableEq I]
  [DecidableEq J] [DecidableEq K]

def coordMatrix (R : Type*) [CommRing R] {I J : Type*} [DecidableEq I] (f : J → I) :
    Matrix I J R :=
  (1 : Matrix I I R).submatrix id f

omit [DecidableEq J] [DecidableEq K] in
theorem coordMatrix_conjTranspose_mul_mul (M : Matrix I I R) (f : J → I) (g : K → I) :
    (coordMatrix R f)ᴴ * M * coordMatrix R g = M.submatrix f g := by
  have h : (coordMatrix R f)ᴴ = (1 : Matrix I I R).submatrix f id := by
    rw [coordMatrix, conjTranspose_submatrix, conjTranspose_one]
  rw [h, coordMatrix, ← Equiv.coe_refl, one_submatrix_mul, mul_submatrix_one]
  rfl

omit [StarRing R] [DecidableEq J] [DecidableEq K] [Fintype I] in
theorem coordMatrix_map {S : Type*} [CommRing S] (φ : R →+* S) (f : J → I) :
    (coordMatrix R f).map φ = coordMatrix S f := by
  rw [coordMatrix, coordMatrix, ← submatrix_map, Matrix.map_one _ (map_zero φ) (map_one φ)]

omit [StarRing R] in
theorem extendMatrix_mul_coordMatrix {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]
    [DecidableEq J] (f : J ↪ I) (X : Matrix J J R) :
    extendMatrix f X * coordMatrix R f = coordMatrix R f * X := by
  classical
  refine Matrix.ext fun i j => ?_
  have h : (extendMatrix f X * coordMatrix R f) i j = extendMatrix f X i (f j) := by
    rw [coordMatrix, ← Equiv.coe_refl, mul_submatrix_one]
    rfl
  rw [h, Matrix.mul_apply]
  by_cases hi : i ∈ Set.range f
  · obtain ⟨a, rfl⟩ := hi
    rw [extendMatrix_apply, Finset.sum_eq_single a]
    · rw [coordMatrix, submatrix_apply, id_eq, one_apply_eq, one_mul]
    · intro b _ hb
      rw [coordMatrix, submatrix_apply, id_eq, one_apply_ne (f.injective.ne hb.symm), zero_mul]
    · simp
  · rw [extendMatrix_apply_left f X hi, one_apply_ne fun e => hi ⟨j, e.symm⟩]
    refine (Finset.sum_eq_zero fun b _ => ?_).symm
    rw [coordMatrix, submatrix_apply, id_eq, one_apply_ne fun e => hi ⟨b, e.symm⟩, zero_mul]

omit [StarRing R] in
theorem extendMatrix_mul_coordMatrix_of_disjoint {I J K : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] (f : J ↪ I) (X : Matrix J J R) (g : K → I)
    (h : ∀ a b, f a ≠ g b) : extendMatrix f X * coordMatrix R g = coordMatrix R g := by
  refine Matrix.ext fun i j => ?_
  have e : (extendMatrix f X * coordMatrix R g) i j = extendMatrix f X i (g j) := by
    rw [coordMatrix, ← Equiv.coe_refl, mul_submatrix_one]
    rfl
  rw [e, extendMatrix_apply_right f X i fun ⟨a, ha⟩ => h a j ha]
  rfl

end Coordinates

theorem coefZero_dot {I : Type*} [Fintype I]
    (X : Matrix I I (LaurentCoeff (n + 1))) (u v : I → LaurentCoeff n) :
    coef n 0 (star (incl n ∘ u) ⬝ᵥ X *ᵥ (incl n ∘ v)) = star u ⬝ᵥ X.map (coef n 0) *ᵥ v := by
  change coef n 0 (∑ i, star (incl n (u i)) * ∑ j, X i j * incl n (v j)) =
    ∑ i, star (u i) * ∑ j, coef n 0 (X i j) * v j
  rw [_root_.map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← incl_star, coef_incl_mul, _root_.map_sum]
  exact congrArg _ (Finset.sum_congr rfl fun j _ => coef_mul_incl _ _ _)

def leftCoord (n r s : ℕ) : Matrix (Planes (r + s)) (Planes r) (LaurentCoeff (n + 1)) :=
  coordMatrix (LaurentCoeff (n + 1)) ((leftPlanes r s).sumMap (leftPlanes r s))

def rightCoord (n r s : ℕ) : Matrix (Planes (r + s)) (Planes s) (LaurentCoeff (n + 1)) :=
  coordMatrix (LaurentCoeff (n + 1)) ((rightPlanes r s).sumMap (rightPlanes r s))

structure SumCoords (α : SU (1 : FreeAbelian (n + 1) →* ℤˣ) k r)
    (β : SU (1 : FreeAbelian (n + 1) →* ℤˣ) k s) : Prop where
  left_left : (leftCoord n r s)ᴴ * leftCoord n r s = 1
  right_right : (rightCoord n r s)ᴴ * rightCoord n r s = 1
  left_hyp : (leftCoord n r s)ᴴ * hyp (n + 1) (r + s) * leftCoord n r s = hyp (n + 1) r
  right_hyp : (rightCoord n r s)ᴴ * hyp (n + 1) (r + s) * rightCoord n r s = hyp (n + 1) s
  left_right : (leftCoord n r s)ᴴ * hyp (n + 1) (r + s) * rightCoord n r s = 0
  right_left : (rightCoord n r s)ᴴ * hyp (n + 1) (r + s) * leftCoord n r s = 0
  cross : (leftCoord n r s)ᴴ * symm k (hyp (n + 1) (r + s)) * rightCoord n r s = 0
  left_right_one : (leftCoord n r s)ᴴ * rightCoord n r s = 0
  right_left_one : (rightCoord n r s)ᴴ * leftCoord n r s = 0
  complete : leftCoord n r s * (leftCoord n r s)ᴴ + rightCoord n r s * (rightCoord n r s)ᴴ = 1
  uInv_left : uInv (sumSU α β) * leftCoord n r s = leftCoord n r s * uInv α
  uInv_right : uInv (sumSU α β) * rightCoord n r s = rightCoord n r s * uInv β
  range : ∀ (N : ℕ) z, resLattice (sumSU α β) N z ↔ ∃ x y, resLattice α N x ∧
    resLattice β N y ∧ leftCoord n r s *ᵥ x + rightCoord n r s *ᵥ y = z

theorem sumCoords (α : SU (1 : FreeAbelian (n + 1) →* ℤˣ) k r)
    (β : SU (1 : FreeAbelian (n + 1) →* ℤˣ) k s) : SumCoords α β := by
  set f := (leftPlanes r s).sumMap (leftPlanes r s) with hf
  set g := (rightPlanes r s).sumMap (rightPlanes r s) with hg
  have finj : Function.Injective f := f.injective
  have ginj : Function.Injective g := g.injective
  have fg : ∀ a b, f a ≠ g b := by
    intro a b h
    have d := disjoint_leftPlanes_rightPlanes r s
    rcases a with a | a <;> rcases b with b | b
    · exact Set.disjoint_left.1 d ⟨a, rfl⟩ ⟨b, (Sum.inl_injective h).symm⟩
    · exact Sum.inl_ne_inr h
    · exact Sum.inr_ne_inl h
    · exact Set.disjoint_left.1 d ⟨a, rfl⟩ ⟨b, (Sum.inr_injective h).symm⟩
  set T₁ : Matrix (Planes (r + s)) (Planes r) Λ := coordMatrix Λ f with hT₁
  set T₂ : Matrix (Planes (r + s)) (Planes s) Λ := coordMatrix Λ g with hT₂
  have eT₁ : leftCoord n r s = T₁ := rfl
  have eT₂ : rightCoord n r s = T₂ := rfl
  set T := fromCols T₁ T₂ with hT
  set e : Planes r ⊕ Planes s ≃ Planes (r + s) :=
    (Equiv.sumSumSumComm _ _ _ _).trans (finSumFinEquiv.sumCongr finSumFinEquiv) with he
  have ef (a) : e (Sum.inl a) = f a := by rcases a with a | a <;> rfl
  have eg (a) : e (Sum.inr a) = g a := by rcases a with a | a <;> rfl
  have Te : T = (1 : Matrix (Planes (r + s)) (Planes (r + s)) Λ).submatrix id e := by
    refine Matrix.ext fun i j => ?_
    rcases j with j | j
    · change (1 : Matrix (Planes (r + s)) (Planes (r + s)) Λ) i (f j) = _
      rw [submatrix_apply, ef]
      rfl
    · change (1 : Matrix (Planes (r + s)) (Planes (r + s)) Λ) i (g j) = _
      rw [submatrix_apply, eg]
      rfl
  have TTH : T * Tᴴ = 1 := by
    rw [Te, conjTranspose_submatrix, conjTranspose_one, submatrix_mul_equiv, Matrix.mul_one,
      submatrix_id_id]
  have complete : T₁ * T₁ᴴ + T₂ * T₂ᴴ = 1 := by
    rw [← TTH, hT, conjTranspose_fromCols_eq_fromRows_conjTranspose, fromCols_mul_fromRows]
  have orth (M : Matrix (Planes (r + s)) (Planes (r + s)) Λ) {X Y : Type} [DecidableEq X]
      [DecidableEq Y] (a : X → Planes (r + s)) (b : Y → Planes (r + s)) :
      (coordMatrix Λ a)ᴴ * M * coordMatrix Λ b = M.submatrix a b :=
    coordMatrix_conjTranspose_mul_mul M a b
  have T11 : T₁ᴴ * T₁ = 1 := by
    have h := orth 1 f f
    rwa [Matrix.mul_one, submatrix_one _ finj] at h
  have T22 : T₂ᴴ * T₂ = 1 := by
    have h := orth 1 g g
    rwa [Matrix.mul_one, submatrix_one _ ginj] at h
  have T12 : T₁ᴴ * T₂ = 0 := by
    have h := orth 1 f g
    rw [Matrix.mul_one] at h
    rw [hT₁, hT₂, h]
    exact Matrix.ext fun a b => one_apply_ne (fg a b)
  have T21 : T₂ᴴ * T₁ = 0 := by
    have h := congrArg conjTranspose T12
    rwa [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_zero] at h
  have hU₁ : uMat (sumSU α β) * T₁ = T₁ * uMat α := by
    change extendMatrix f α.1.val * extendMatrix g β.1.val * T₁ = T₁ * α.1.val
    rw [Matrix.mul_assoc, extendMatrix_mul_coordMatrix_of_disjoint g _ f (fun a b => (fg b a).symm),
      extendMatrix_mul_coordMatrix]
  have hU₂ : uMat (sumSU α β) * T₂ = T₂ * uMat β := by
    change extendMatrix f α.1.val * extendMatrix g β.1.val * T₂ = T₂ * β.1.val
    rw [Matrix.mul_assoc, extendMatrix_mul_coordMatrix, ← Matrix.mul_assoc,
      extendMatrix_mul_coordMatrix_of_disjoint f _ g fg]
  have inverse {t : ℕ} (γ : SU (1 : FreeAbelian (n + 1) →* ℤˣ) k t)
      (X : Matrix (Planes (r + s)) (Planes t) Λ) (h : uMat (sumSU α β) * X = X * uMat γ) :
      uInv (sumSU α β) * X = X * uInv γ := by
    have h1 : uInv (sumSU α β) * X * uMat γ = X := by
      rw [Matrix.mul_assoc, ← h, ← Matrix.mul_assoc, uInv_mul_uMat, Matrix.one_mul]
    have h2 := congrArg (· * uInv γ) h1
    simp only [Matrix.mul_assoc, uMat_mul_uInv, Matrix.mul_one] at h2
    exact h2
  have hV₁ := inverse α T₁ hU₁
  have hV₂ := inverse β T₂ hU₂
  have left₁ : T₁ᴴ * uInv (sumSU α β) = uInv α * T₁ᴴ := by
    calc T₁ᴴ * uInv (sumSU α β)
        = T₁ᴴ * (uInv (sumSU α β) * (T₁ * T₁ᴴ + T₂ * T₂ᴴ)) := by rw [complete, Matrix.mul_one]
      _ = uInv α * T₁ᴴ := by
          rw [Matrix.mul_add, ← Matrix.mul_assoc _ T₁, ← Matrix.mul_assoc _ T₂, hV₁, hV₂,
            Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
            ← Matrix.mul_assoc, T11, T12, Matrix.one_mul, Matrix.zero_mul, Matrix.zero_mul,
            add_zero]
  have left₂ : T₂ᴴ * uInv (sumSU α β) = uInv β * T₂ᴴ := by
    calc T₂ᴴ * uInv (sumSU α β)
        = T₂ᴴ * (uInv (sumSU α β) * (T₁ * T₁ᴴ + T₂ * T₂ᴴ)) := by rw [complete, Matrix.mul_one]
      _ = uInv β * T₂ᴴ := by
          rw [Matrix.mul_add, ← Matrix.mul_assoc _ T₁, ← Matrix.mul_assoc _ T₂, hV₁, hV₂,
            Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
            ← Matrix.mul_assoc, T21, T22, Matrix.one_mul, Matrix.zero_mul, Matrix.zero_mul,
            zero_add]
  have constGE {X Y : Type} [Fintype X] [DecidableEq X] [DecidableEq Y] (a : Y → X) :
      MatDegreeGE 0 (coordMatrix Λ a) ∧ MatDegreeLE 0 (coordMatrix Λ a) := by
    rw [← coordMatrix_map (incl n)]
    exact ⟨matDegreeGE_map_incl _, matDegreeLE_map_incl _⟩
  have constGE' {X Y : Type} [Fintype X] [DecidableEq X] [DecidableEq Y] (a : Y → X) :
      MatDegreeGE 0 (coordMatrix Λ a)ᴴ ∧ MatDegreeLE 0 (coordMatrix Λ a)ᴴ := by
    have h : (coordMatrix Λ a)ᴴ = ((coordMatrix A a)ᴴ).map (incl n) := by
      rw [← map_incl_conjTranspose, coordMatrix_map]
    rw [h]
    exact ⟨matDegreeGE_map_incl _, matDegreeLE_map_incl _⟩
  have iso {X Y : Type} [DecidableEq X] [DecidableEq Y] (a : X → Planes (r + s))
      (b : Y → Planes (r + s)) :
      (coordMatrix Λ a)ᴴ * symm k (hyp (n + 1) (r + s)) * coordMatrix Λ b =
        (symm k (hyp (n + 1) (r + s))).submatrix a b :=
    orth _ a b
  have hyp_sub {t : ℕ} (a : Fin t ↪ Fin (r + s)) :
      (hyp (n + 1) (r + s)).submatrix (a.sumMap a) (a.sumMap a) = hyp (n + 1) t := by
    refine Matrix.ext fun i j => ?_
    rcases i with i | i <;> rcases j with j | j <;>
      simp [hyp, one_apply, a.injective.eq_iff]
  have hT₁q : T₁ᴴ * hyp (n + 1) (r + s) * T₁ = hyp (n + 1) r :=
    (orth _ f f).trans (hyp_sub (leftPlanes r s))
  have hT₂q : T₂ᴴ * hyp (n + 1) (r + s) * T₂ = hyp (n + 1) s :=
    (orth _ g g).trans (hyp_sub (rightPlanes r s))
  have neLR (a : Fin r) (b : Fin s) : leftPlanes r s a ≠ rightPlanes r s b := fun h =>
    Set.disjoint_left.1 (disjoint_leftPlanes_rightPlanes r s) ⟨a, rfl⟩ ⟨b, h.symm⟩
  have h12 : T₁ᴴ * hyp (n + 1) (r + s) * T₂ = 0 := by
    rw [orth _ f g]
    refine Matrix.ext fun i j => ?_
    rcases i with i | i <;> rcases j with j | j <;> simp [hf, hg, hyp, one_apply, neLR]
  have h21 : T₂ᴴ * hyp (n + 1) (r + s) * T₁ = 0 := by
    rw [orth _ g f]
    refine Matrix.ext fun i j => ?_
    rcases i with i | i <;> rcases j with j | j <;>
      simp [hf, hg, hyp, one_apply, fun a b => (neLR a b).symm]
  have cross : T₁ᴴ * symm k (hyp (n + 1) (r + s)) * T₂ = 0 := by
    rw [iso f g]
    have d := disjoint_leftPlanes_rightPlanes r s
    have ne (a : Fin r) (b : Fin s) : leftPlanes r s a ≠ rightPlanes r s b := fun h =>
      Set.disjoint_left.1 d ⟨a, rfl⟩ ⟨b, h.symm⟩
    refine Matrix.ext fun i j => ?_
    rw [symm_hyp]
    rcases i with i | i <;> rcases j with j | j <;> simp [hf, hg, one_apply, ne]
    exact diagonal_apply_ne _ (ne _ _)
  have degGE {X Y : Type} [Fintype X] {d : ℤ} (Z : Matrix Y X Λ) (hZ : MatDegreeGE 0 Z)
      (v : X → Λ) (hv : HasDegreeGE d v) : HasDegreeGE d (Z *ᵥ v) := by
    have h := hasDegreeGE_mulVec hZ hv
    rwa [add_zero] at h
  have degLT {X Y : Type} [Fintype X] {d : ℤ} (Z : Matrix Y X Λ) (hZ : MatDegreeLE 0 Z)
      (v : X → Λ) (hv : HasDegreeLT d v) : HasDegreeLT d (Z *ᵥ v) := by
    have h := hasDegreeLT_mulVec hZ hv
    rwa [add_zero] at h
  have range : ∀ (N : ℕ) z, resLattice (sumSU α β) N z ↔
      ∃ x y, resLattice α N x ∧ resLattice β N y ∧ T₁ *ᵥ x + T₂ *ᵥ y = z := by
    intro N z
    constructor
    · intro hz
      refine ⟨T₁ᴴ *ᵥ z, T₂ᴴ *ᵥ z, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
      · rw [mulVec_mulVec, ← left₁, ← mulVec_mulVec]
        exact degGE _ (constGE' f).1 _ hz.1
      · exact degLT _ (constGE' f).2 _ hz.2
      · rw [mulVec_mulVec, ← left₂, ← mulVec_mulVec]
        exact degGE _ (constGE' g).1 _ hz.1
      · exact degLT _ (constGE' g).2 _ hz.2
      · rw [mulVec_mulVec, mulVec_mulVec, ← add_mulVec, complete, one_mulVec]
    · rintro ⟨x, y, hx, hy, rfl⟩
      constructor
      · rw [mulVec_add, mulVec_mulVec, mulVec_mulVec, hV₁, hV₂, ← mulVec_mulVec,
          ← mulVec_mulVec]
        exact hasDegreeGE_add (degGE _ (constGE f).1 _ hx.1) (degGE _ (constGE g).1 _ hy.1)
      · exact hasDegreeLT_add (degLT _ (constGE f).2 _ hx.2) (degLT _ (constGE g).2 _ hy.2)
  exact ⟨T11, T22, hT₁q, hT₂q, h12, h21, cross, T12, T21, complete, hV₁, hV₂,
    fun N z => range N z⟩

theorem resSU_sumSU (α : SU (1 : FreeAbelian (n + 1) →* ℤˣ) k r)
    (β : SU (1 : FreeAbelian (n + 1) →* ℤˣ) k s) :
    resSU (sumSU α β) = resSU α + resSU β := by
  have d := sumCoords α β
  obtain ⟨N₁, h₁⟩ := exists_matDegreeGE (uInv α)
  obtain ⟨N₂, h₂⟩ := exists_matDegreeGE (uInv β)
  obtain ⟨N₃, h₃⟩ := exists_matDegreeGE (uInv (sumSU α β))
  set N := max N₁ (max N₂ N₃)
  have hN₁ : MatDegreeGE (-(N : ℤ)) (uInv α) := fun i j d hd => h₁ i j d (by omega)
  have hN₂ : MatDegreeGE (-(N : ℤ)) (uInv β) := fun i j d hd => h₂ i j d (by omega)
  have hN₃ : MatDegreeGE (-(N : ℤ)) (uInv (sumSU α β)) := fun i j d hd => h₃ i j d (by omega)
  have inj : ∀ x y, resLattice α N x → resLattice β N y →
      leftCoord n r s *ᵥ x + rightCoord n r s *ᵥ y = 0 → x = 0 ∧ y = 0 := by
    intro x y _ _ h
    have h1 := congrArg ((leftCoord n r s)ᴴ *ᵥ ·) h
    have h2 := congrArg ((rightCoord n r s)ᴴ *ᵥ ·) h
    simp only [mulVec_add, mulVec_mulVec, d.left_left, d.left_right_one, d.right_left_one,
      d.right_right, one_mulVec, zero_mulVec, add_zero, zero_add, mulVec_zero] at h1 h2
    exact ⟨h1, h2⟩
  have perp : ∀ x y, resLattice α N x → resLattice β N y →
      coef n 0 (star (leftCoord n r s *ᵥ x) ⬝ᵥ symm k (hyp (n + 1) (r + s)) *ᵥ
        (rightCoord n r s *ᵥ y)) = 0 := by
    intro x y _ _
    rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, d.cross, zero_mulVec,
      dotProduct_zero, map_zero]
  set m₁ := windowModel hN₁ (exists_matDegreeGE (uMat α)).choose_spec
  set m₂ := windowModel hN₂ (exists_matDegreeGE (uMat β)).choose_spec
  set m := windowModel hN₃ (exists_matDegreeGE (uMat (sumSU α β))).choose_spec
  have h := (LatticeModel.cls_sum (k := k) m₁ m₂ m (Ψ := hyp (n + 1) (r + s))
    (windowModel_nonsingular hN₁ _) (windowModel_nonsingular hN₂ _) (leftCoord n r s)
    (rightCoord n r s) (QEquiv.of_eq d.left_hyp) (QEquiv.of_eq d.right_hyp) perp (d.range N)
    inj).2
  rw [resSU_eq hN₃, resSU_eq hN₁, resSU_eq hN₂]
  exact h

theorem suInclusion_eq_sumSU (t : ℕ) (U : SU (1 : FreeAbelian (n + 1) →* ℤˣ) k r) :
    suInclusion _ k (Nat.le_add_right r t) U = sumSU U (1 : SU _ k t) := by
  have h : sumSU U (1 : SU (1 : FreeAbelian (n + 1) →* ℤˣ) k t) =
      embSU _ k (leftPlanes r t) U := by
    rw [sumSU, map_one, mul_one]
  rw [h]
  refine Subtype.ext (Units.ext ?_)
  change extendMatrix (planeEmbedding (Nat.le_add_right r t)) U.1.val =
    extendMatrix ((leftPlanes r t).sumMap (leftPlanes r t)) U.1.val
  congr 2

theorem resSU_suInclusion {t : ℕ} (h : r ≤ t) (U : SU (1 : FreeAbelian (n + 1) →* ℤˣ) k r) :
    resSU (suInclusion _ k h U) = resSU U := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [suInclusion_eq_sumSU, resSU_sumSU, resSU_TU (one_mem _), add_zero]

def resStable (n k : ℕ) : StableSU (1 : FreeAbelian (n + 1) →* ℤˣ) k →*
    Multiplicative (EvenLGroup (1 : FreeAbelian n →* ℤˣ) k) where
  toFun := DirectLimit.lift (fun _ _ h => suInclusion _ k h)
    (fun _ U => Multiplicative.ofAdd (resSU U)) fun _ _ h U =>
      congrArg Multiplicative.ofAdd (resSU_suInclusion h U).symm
  map_one' := by
    rw [← map_one (StableSU.of _ k 0)]
    change Multiplicative.ofAdd (resSU (1 : SU (1 : FreeAbelian (n + 1) →* ℤˣ) k 0)) = 1
    rw [resSU_TU (one_mem _), ofAdd_zero]
  map_mul' x y := by
    obtain ⟨r, U, V, rfl, rfl⟩ := StableSU.exists_of₂ x y
    rw [← map_mul]
    change Multiplicative.ofAdd (resSU (U * V)) =
      Multiplicative.ofAdd (resSU U) * Multiplicative.ofAdd (resSU V)
    rw [resSU_mul, add_comm, ofAdd_add]

theorem RU_le_ker_resStable (n k : ℕ) :
    RU (1 : FreeAbelian (n + 1) →* ℤˣ) k ≤ (resStable n k).ker := by
  refine (Subgroup.closure_le _).2 ?_
  rintro x (hx | hx)
  · obtain ⟨r, U, hU, rfl⟩ := Set.mem_iUnion.1 hx
    change Multiplicative.ofAdd (resSU U) = 1
    rw [resSU_TU hU, ofAdd_zero]
  · obtain rfl := hx
    change Multiplicative.ofAdd (resSU (sigma (1 : FreeAbelian (n + 1) →* ℤˣ) k)) = 1
    have h : uMat (sigma (1 : FreeAbelian (n + 1) →* ℤˣ) k) =
        (Matrix.fromBlocks 0 1 (sign k • 1) 0 : Matrix (Planes 1) (Planes 1) (LaurentCoeff n)).map (incl n) := by
      change Matrix.fromBlocks 0 1 (sign k • 1) 0 = _
      rw [fromBlocks_map, Matrix.map_zero _ (map_zero _), Matrix.map_one _ (map_zero _) (map_one _),
        Matrix.map_smul _ _ (map_zsmul _ _), Matrix.map_one _ (map_zero _) (map_one _)]
    have h' : uInv (sigma (1 : FreeAbelian (n + 1) →* ℤˣ) k) =
        (Matrix.fromBlocks 0 (sign k • 1) 1 0 : Matrix (Planes 1) (Planes 1) (LaurentCoeff n)).map (incl n) := by
      change Matrix.fromBlocks 0 (sign k • 1) 1 0 = _
      rw [fromBlocks_map, Matrix.map_zero _ (map_zero _), Matrix.map_one _ (map_zero _) (map_one _),
        Matrix.map_smul _ _ (map_zsmul _ _), Matrix.map_one _ (map_zero _) (map_one _)]
    rw [resSU_const h h', ofAdd_zero]

def resOdd (n k : ℕ) :
    OddLGroup (1 : FreeAbelian (n + 1) →* ℤˣ) k →+ EvenLGroup (1 : FreeAbelian n →* ℤˣ) k :=
  MonoidHom.toAdditiveLeft (QuotientGroup.lift (RU _ k) (resStable n k) (RU_le_ker_resStable n k))

theorem resOdd_mk (U : SU (1 : FreeAbelian (n + 1) →* ℤˣ) k r) :
    resOdd n k (OddLGroup.mk U) = resSU U := rfl

end Novikov.WallSurgery.Tori
