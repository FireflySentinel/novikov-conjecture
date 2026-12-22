module

public import Novikov.WallSurgery.Tori.Laurent.OddExactData
public import Novikov.WallSurgery.Tori.Laurent.Elementary

@[expose] public section

noncomputable section

namespace Novikov.WallSurgery.Tori

open _root_.Novikov.Wall
open Matrix
open scoped Matrix

variable {n k R : ℕ}

local notation "A" => LaurentCoeff n
local notation "Λ" => LaurentCoeff (n + 1)

section Vectors

variable {J K : Type*}

theorem hasDegreeGE_neg {N : ℤ} {v : J → Λ} (h : HasDegreeGE N v) : HasDegreeGE N (-v) := by
  intro i e he
  rw [Pi.neg_apply, map_neg, h i e he, neg_zero]

theorem hasDegreeLT_neg {N : ℤ} {v : J → Λ} (h : HasDegreeLT N v) : HasDegreeLT N (-v) := by
  intro i e he
  rw [Pi.neg_apply, map_neg, h i e he, neg_zero]

theorem hasDegreeGE_sub {N : ℤ} {u v : J → Λ} (hu : HasDegreeGE N u) (hv : HasDegreeGE N v) :
    HasDegreeGE N (u - v) := by
  rw [sub_eq_add_neg]
  exact hasDegreeGE_add hu (hasDegreeGE_neg hv)

theorem hasDegreeGE_zsmul {N : ℤ} {v : J → Λ} (h : HasDegreeGE N v) (c : ℤ) :
    HasDegreeGE N (c • v) := by
  intro i e he
  rw [Pi.smul_apply, map_zsmul, h i e he, smul_zero]

theorem hasDegreeLT_zsmul {N : ℤ} {v : J → Λ} (h : HasDegreeLT N v) (c : ℤ) :
    HasDegreeLT N (c • v) := by
  intro i e he
  rw [Pi.smul_apply, map_zsmul, h i e he, smul_zero]

theorem hasDegreeGE_mono {N N' : ℤ} {v : J → Λ} (h : HasDegreeGE N v) (hN : N' ≤ N) :
    HasDegreeGE N' v := fun i e he => h i e (by omega)

theorem hasDegreeLT_mono {N N' : ℤ} {v : J → Λ} (h : HasDegreeLT N v) (hN : N ≤ N') :
    HasDegreeLT N' v := fun i e he => h i e (by omega)

theorem hasDegreeGE_sumElim {N : ℤ} {u : J → Λ} {v : K → Λ} (hu : HasDegreeGE N u)
    (hv : HasDegreeGE N v) : HasDegreeGE N (Sum.elim u v) := by
  intro i e he
  rcases i with i | i
  · exact hu i e he
  · exact hv i e he

theorem hasDegreeLT_sumElim {N : ℤ} {u : J → Λ} {v : K → Λ} (hu : HasDegreeLT N u)
    (hv : HasDegreeLT N v) : HasDegreeLT N (Sum.elim u v) := by
  intro i e he
  rcases i with i | i
  · exact hu i e he
  · exact hv i e he

theorem hasDegreeGE_comp {N : ℤ} {v : J → Λ} (h : HasDegreeGE N v) (f : K → J) :
    HasDegreeGE N (v ∘ f) := fun i e he => h (f i) e he

theorem hasDegreeLT_comp {N : ℤ} {v : J → Λ} (h : HasDegreeLT N v) (f : K → J) :
    HasDegreeLT N (v ∘ f) := fun i e he => h (f i) e he

theorem hasDegreeGE_incl (c : J → A) : HasDegreeGE 0 (incl n ∘ c) := by
  intro i e he
  rw [Function.comp_apply, coef_incl, ite_eq_right he.ne]

theorem hasDegreeLT_incl (c : J → A) : HasDegreeLT 1 (incl n ∘ c) := by
  intro i e he
  rw [Function.comp_apply, coef_incl, ite_eq_right (by omega)]

end Vectors

section Matrices

variable {J K : Type*}

theorem matDegreeGE_conjTranspose_of_LE {d : ℤ} {T : Matrix J K Λ} (h : MatDegreeLE d T) :
    MatDegreeGE (-d) Tᴴ := by
  intro i j e he
  rw [conjTranspose_apply, coef_star, h j i (-e) (by omega), star_zero]

theorem truncGE_zero_eq (x : Λ) : truncGE n 0 x = truncGE n 1 x + incl n (coef n 0 x) := by
  refine laurent_ext fun e => ?_
  rw [map_add, coef_truncGE, coef_truncGE, coef_incl]
  by_cases h : e = 0
  · subst h
    rw [ite_eq_left le_rfl, ite_eq_right (by omega), ite_eq_left rfl, zero_add]
  · rw [ite_eq_right h, add_zero]
    exact if_congr (by omega) rfl rfl

end Matrices

theorem oddClass_inv {π : Type*} [Group π] {w : π →* ℤˣ} {r : ℕ} (U : SU w k r) :
    OddLGroup.mk U⁻¹ = -OddLGroup.mk U := by
  refine eq_neg_of_add_eq_zero_left ?_
  rw [← Odd.oddClass_mul, inv_mul_cancel, Odd.oddClass_one]

theorem oddClass_suInclusion {π : Type*} [Group π] {w : π →* ℤˣ} {r s : ℕ} (h : r ≤ s)
    (U : SU w k r) : OddLGroup.mk (suInclusion w k h U) = OddLGroup.mk U := by
  unfold OddLGroup.mk
  rw [StableSU.of_suInclusion]

section Vec

variable {s : ℕ}

def blockVec (q : Planes R → Λ) (p : Planes s → Λ) : Planes (R + s) → Λ :=
  Sum.elim q p ∘ (hypSumEquiv R s).symm

theorem leftCoord_add_rightCoord (q : Planes R → Λ) (p : Planes s → Λ) :
    leftCoord n R s *ᵥ q + rightCoord n R s *ᵥ p = blockVec q p := by
  have h : fromCols (leftCoord n R s) (rightCoord n R s) =
      (1 : Matrix (Planes (R + s)) (Planes (R + s)) Λ).submatrix id (hypSumEquiv R s) := by
    refine Matrix.ext fun i j => ?_
    rcases j with j | j
    · have e : hypSumEquiv R s (Sum.inl j) = (leftPlanes R s).sumMap (leftPlanes R s) j := by
        rcases j with j | j <;> rfl
      rw [fromCols_apply_inl, submatrix_apply, e]
      rfl
    · have e : hypSumEquiv R s (Sum.inr j) = (rightPlanes R s).sumMap (rightPlanes R s) j := by
        rcases j with j | j <;> rfl
      rw [fromCols_apply_inr, submatrix_apply, e]
      rfl
  rw [← fromCols_mulVec_sumElim, h]
  have h1 := submatrix_mulVec_equiv (1 : Matrix (Planes (R + s)) (Planes (R + s)) Λ)
    (Sum.elim q p) id (hypSumEquiv R s)
  rw [h1, one_mulVec]
  rfl

theorem uInv_sumSU_one_mulVec (α : SU (1 : FreeAbelian (n + 1) →* ℤˣ) k R) (q : Planes R → Λ)
    (p : Planes s → Λ) :
    uInv (sumSU α (1 : SU _ k s)) *ᵥ blockVec q p = blockVec (uInv α *ᵥ q) p := by
  have d := sumCoords α (1 : SU (1 : FreeAbelian (n + 1) →* ℤˣ) k s)
  have one : uInv (1 : SU (1 : FreeAbelian (n + 1) →* ℤˣ) k s) = 1 := by
    change ((1 : SU _ k s).1⁻¹).val = 1
    rw [OneMemClass.coe_one, inv_one, Units.val_one]
  rw [← leftCoord_add_rightCoord, ← leftCoord_add_rightCoord, mulVec_add, mulVec_mulVec,
    mulVec_mulVec, d.uInv_left, d.uInv_right, one, Matrix.mul_one, ← mulVec_mulVec]

end Vec

theorem mem_range_include_of_exact_data (α : SU (1 : FreeAbelian (n + 1) →* ℤˣ) k R) (N : ℕ)
    (hbound : MatDegreeGE (-(N : ℤ)) (uInv α)) {I : Type} [Fintype I] [DecidableEq I]
    (F : Matrix (Planes R) (I ⊕ I) Λ)
    (f1 : ∀ c : I ⊕ I → A, resLattice α N (F *ᵥ (incl n ∘ c)))
    (f2 : QEquiv k ((Fᴴ * hyp (n + 1) R * F).map (coef n 0)) (Matrix.fromBlocks 0 1 0 0))
    (f3 : ∀ x, resLattice α N x → ∃ c, F *ᵥ (incl n ∘ c) = x) :
    ∃ a, OddLGroup.map (untwisted (freeIncl n)) a = OddLGroup.mk α := by
  set Ψ := hyp (n + 1) R with hΨ
  set M := symm k Ψ with hM
  set Φ := Fᴴ * Ψ * F with hΦ
  set ψ : Matrix (I ⊕ I) (I ⊕ I) Λ := Matrix.fromBlocks 0 1 0 0 with hψ
  set Φp : Matrix (I ⊕ I) (I ⊕ I) Λ := Φ.map (truncGE n 1) with hΦp
  set Φn : Matrix (I ⊕ I) (I ⊕ I) Λ := Φ - Φ.map (truncGE n 0) with hΦn
  set T : Matrix (I ⊕ I) (I ⊕ I) Λ := Φp + sign k • Φnᴴ with hT
  set θ := T + ψ with hθ
  set ζ : Matrix (I ⊕ I) (I ⊕ I) Λ := Matrix.fromBlocks 1 0 0 (zMon n 1 • 1) with hζ
  set F' := F * ζ with hF'
  set Θ := ζᴴ * θ * ζ with hΘ
  set η : Matrix (I ⊕ I) (I ⊕ I) Λ :=
    Matrix.fromBlocks 0 (-(sign k • (zMon n 1 • 1))) (zMon n (-1) • 1) 0 with hη
  have hθΦ : QEquiv k θ Φ := by
    obtain ⟨χ, hχ⟩ := f2
    set χi := χ.map (incl n) with hχi
    set Φ0 := (Φ.map (coef n 0)).map (incl n) with hΦ0
    have h0 : Φ0 = ψ + (χi - sign k • χiᴴ) := by
      rw [hΦ0, hχ, hχi, map_incl_conjTranspose, hψ,
        Matrix.map_add _ (_root_.map_add _), Matrix.map_sub _ (_root_.map_sub _),
        Matrix.map_smul _ _ (map_zsmul _ _), fromBlocks_map, Matrix.map_zero _ (map_zero _),
        Matrix.map_one _ (map_zero _) (map_one _)]
    have split : Φ = Φp + Φ0 + Φn := by
      have e : Φ.map (truncGE n 0) = Φp + Φ0 :=
        Matrix.ext fun i j => truncGE_zero_eq (Φ i j)
      rw [hΦn, e]
      abel
    refine ⟨-Φn - χi, ?_⟩
    clear_value Φn
    have key : θ = (Φp + Φ0 + Φn) + (-Φn - χi - sign k • (-Φn - χi)ᴴ) := by
      rw [hθ, hT, h0, conjTranspose_sub, conjTranspose_neg, smul_sub, smul_neg]
      abel
    rwa [← split] at key
  have sθ : θ + sign k • θᴴ = Fᴴ * M * F := by
    have h := hθΦ.symm_eq
    rw [hΦ, symm_conj, ← hM] at h
    exact h
  have FP : MatDegreeGE 0 (uInv α * F) := by
    intro i j e he
    have h := (f1 (Pi.single j 1)).1 i e he
    have e1 : incl n ∘ (Pi.single j (1 : A)) = Pi.single j 1 :=
      funext fun a => by
        rcases eq_or_ne a j with rfl | ha
        · simp
        · simp [Pi.single_eq_of_ne ha]
    rwa [e1, mulVec_mulVec, mulVec_single_one] at h
  have FLT : MatDegreeLE ((N : ℤ) - 1) F := by
    intro i j e he
    have h := (f1 (Pi.single j 1)).2 i e (by omega)
    have e1 : incl n ∘ (Pi.single j (1 : A)) = Pi.single j 1 :=
      funext fun a => by
        rcases eq_or_ne a j with rfl | ha
        · simp
        · simp [Pi.single_eq_of_ne ha]
    rwa [e1, mulVec_single_one] at h
  have pGE : MatDegreeGE 1 Φp := by
    intro i j e he
    rw [hΦp, Matrix.map_apply, coef_truncGE, ite_eq_right (by omega)]
  have nLE : MatDegreeLE (-1) Φn := by
    intro i j e he
    rw [hΦn, Matrix.sub_apply, Matrix.map_apply, _root_.map_sub, coef_truncGE,
      ite_eq_left (by omega), sub_self]
  have TGE : MatDegreeGE 1 T := by
    intro i j e he
    have h := matDegreeGE_conjTranspose_of_LE nLE i j e (by omega)
    rw [hT, Matrix.add_apply, Matrix.smul_apply, _root_.map_add, map_zsmul, pGE i j e he, h,
      smul_zero, add_zero]
  have TLE : MatDegreeLE (-1) Tᴴ := by
    intro i j e he
    rw [conjTranspose_apply, coef_star, TGE j i (-e) (by omega), star_zero]
  have mGE {J K : Type} [Fintype K] {d N' d' : ℤ} {X : Matrix J K Λ} (hX : MatDegreeGE d X)
      {v : K → Λ} (hv : HasDegreeGE N' v) (h : d' ≤ N' + d) : HasDegreeGE d' (X *ᵥ v) :=
    hasDegreeGE_mono (hasDegreeGE_mulVec hX hv) h
  have mLT {J K : Type} [Fintype K] {d N' d' : ℤ} {X : Matrix J K Λ} (hX : MatDegreeLE d X)
      {v : K → Λ} (hv : HasDegreeLT N' v) (h : N' + d ≤ d') : HasDegreeLT d' (X *ᵥ v) :=
    hasDegreeLT_mono (hasDegreeLT_mulVec hX hv) h
  have Mmap : M = (symm k (hyp n R)).map (incl n) := symm_hyp_map_incl.symm
  have MGE : MatDegreeGE 0 M := by
    rw [Mmap]
    exact matDegreeGE_map_incl _
  have MLE : MatDegreeLE 0 M := by
    rw [Mmap]
    exact matDegreeLE_map_incl _
  have ζv (v : I ⊕ I → Λ) : ζ *ᵥ v =
      Sum.elim (v ∘ Sum.inl) (zMon n 1 • (v ∘ Sum.inr)) := by
    rw [hζ, fromBlocks_mulVec]
    simp only [one_mulVec, zero_mulVec, add_zero, zero_add, smul_mulVec]
  have ζHv (v : I ⊕ I → Λ) : ζᴴ *ᵥ v =
      Sum.elim (v ∘ Sum.inl) (zMon n (-1) • (v ∘ Sum.inr)) := by
    rw [hζ, fromBlocks_conjTranspose]
    simp only [conjTranspose_one, conjTranspose_zero, conjTranspose_smul, star_zMon]
    rw [fromBlocks_mulVec]
    simp only [one_mulVec, zero_mulVec, add_zero, zero_add, smul_mulVec]
  have ηv (v : I ⊕ I → Λ) : η *ᵥ v =
      Sum.elim (-(sign k • (zMon n 1 • (v ∘ Sum.inr)))) (zMon n (-1) • (v ∘ Sum.inl)) := by
    rw [hη, fromBlocks_mulVec]
    simp only [zero_mulVec, add_zero, zero_add, neg_mulVec, smul_mulVec, one_mulVec]
  have ψv (v : I ⊕ I → Λ) : ψ *ᵥ v = Sum.elim (v ∘ Sum.inr) (0 : I → Λ) := by
    rw [hψ, fromBlocks_mulVec]
    simp only [zero_mulVec, one_mulVec, zero_add, add_zero]
  have ψHv (v : I ⊕ I → Λ) : ψᴴ *ᵥ v = Sum.elim (0 : I → Λ) (v ∘ Sum.inl) := by
    rw [hψ, fromBlocks_conjTranspose]
    simp only [conjTranspose_zero, conjTranspose_one]
    rw [fromBlocks_mulVec]
    simp only [zero_mulVec, one_mulVec, add_zero]
  set W : (Planes R → Λ) → (I ⊕ I → Λ) → (I ⊕ I → Λ) :=
    fun x p => F'ᴴ *ᵥ (M *ᵥ x) - Θ *ᵥ p with hW
  set Aq : (Planes R → Λ) → (I ⊕ I → Λ) → (Planes R → Λ) :=
    fun x p => uInv α *ᵥ (x - F' *ᵥ p) with hAq
  set Bq : (Planes R → Λ) → (I ⊕ I → Λ) → (I ⊕ I → Λ) :=
    fun x p => p + η *ᵥ W x p with hBq
  have Wadd (x x' : Planes R → Λ) (p p' : I ⊕ I → Λ) :
      W (x + x') (p + p') = W x p + W x' p' := by
    simp only [hW, mulVec_add]
    abel
  have Aadd (x x' : Planes R → Λ) (p p' : I ⊕ I → Λ) :
      Aq (x + x') (p + p') = Aq x p + Aq x' p' := by
    simp only [hAq, mulVec_add, mulVec_sub]
    abel
  have Badd (x x' : Planes R → Λ) (p p' : I ⊕ I → Λ) :
      Bq (x + x') (p + p') = Bq x p + Bq x' p' := by
    simp only [hBq, Wadd, mulVec_add]
    abel
  have Wζ (x : Planes R → Λ) (p : I ⊕ I → Λ) :
      W x p = ζᴴ *ᵥ (Fᴴ *ᵥ (M *ᵥ x) - θ *ᵥ (ζ *ᵥ p)) := by
    simp only [hW, hF', hΘ, conjTranspose_mul, mulVec_sub, mulVec_mulVec, Matrix.mul_assoc]
  have F'ζ (p : I ⊕ I → Λ) : F' *ᵥ p = F *ᵥ (ζ *ᵥ p) := by rw [hF', mulVec_mulVec]
  have claim1 (x : Planes R → Λ) (p : I ⊕ I → Λ) (hx : HasDegreeGE N x) (hp : HasDegreeGE 0 p) :
      HasDegreeGE 0 (Aq x p) ∧ HasDegreeGE 0 (Bq x p) ∧ HasDegreeGE 0 (W x p) := by
    have z1 : HasDegreeGE 1 (zMon n 1 • (p ∘ Sum.inr)) := by
      have h := hasDegreeGE_zMon_smul (hasDegreeGE_comp hp (Sum.inr (α := I))) 1
      rwa [zero_add] at h
    have up : HasDegreeGE 0 (ζ *ᵥ p) := by
      rw [ζv]
      exact hasDegreeGE_sumElim (hasDegreeGE_comp hp _) (hasDegreeGE_mono z1 (by omega))
    set e := Fᴴ *ᵥ (M *ᵥ x) - θ *ᵥ (ζ *ᵥ p) with he
    have eGE : HasDegreeGE 1 e := by
      refine hasDegreeGE_sub ?_ ?_
      · exact mGE (matDegreeGE_conjTranspose_of_LE FLT) (mGE MGE hx (d' := N) (by omega))
          (by omega)
      · rw [hθ, add_mulVec]
        refine hasDegreeGE_add (mGE TGE up (by omega)) ?_
        rw [ψv, ζv, Sum.elim_comp_inr]
        exact hasDegreeGE_sumElim z1 fun i e _ => by rw [Pi.zero_apply, map_zero]
    have Wv : W x p = Sum.elim (e ∘ Sum.inl) (zMon n (-1) • (e ∘ Sum.inr)) := by
      rw [Wζ, ← he, ζHv]
    have w1 : HasDegreeGE 1 (W x p ∘ Sum.inl) := by
      rw [Wv, Sum.elim_comp_inl]
      exact hasDegreeGE_comp eGE _
    have w2 : HasDegreeGE 0 (W x p ∘ Sum.inr) := by
      rw [Wv, Sum.elim_comp_inr]
      have h := hasDegreeGE_zMon_smul (hasDegreeGE_comp eGE (Sum.inr (α := I))) (-1)
      rwa [add_neg_cancel] at h
    have wGE : HasDegreeGE 0 (W x p) := by
      rw [← Sum.elim_comp_inl_inr (W x p)]
      exact hasDegreeGE_sumElim (hasDegreeGE_mono w1 (by omega)) w2
    refine ⟨?_, ?_, wGE⟩
    · simp only [hAq]
      rw [mulVec_sub, F'ζ, mulVec_mulVec]
      exact hasDegreeGE_sub (mGE hbound hx (by omega)) (mGE FP up (by omega))
    · have e : Bq x p = Sum.elim
          (p ∘ Sum.inl + -(sign k • (zMon n 1 • (W x p ∘ Sum.inr))))
          (p ∘ Sum.inr + zMon n (-1) • (W x p ∘ Sum.inl)) := by
        refine funext fun i => ?_
        simp only [hBq]
        rw [ηv]
        rcases i with i | i <;> rfl
      rw [e]
      refine hasDegreeGE_sumElim (hasDegreeGE_add (hasDegreeGE_comp hp _) ?_)
        (hasDegreeGE_add (hasDegreeGE_comp hp _) ?_)
      · refine hasDegreeGE_neg (hasDegreeGE_zsmul ?_ _)
        exact hasDegreeGE_mono (hasDegreeGE_zMon_smul w2 1) (by omega)
      · have h := hasDegreeGE_zMon_smul w1 (-1)
        rwa [add_neg_cancel] at h
  have claim2 (x : Planes R → Λ) (p : I ⊕ I → Λ) (hx : HasDegreeLT N x) (hp : HasDegreeLT 0 p) :
      ∃ pc : I ⊕ I → Λ, (HasDegreeGE 0 (Aq 0 pc) ∧ HasDegreeGE 0 (Bq 0 pc) ∧
        HasDegreeGE 0 (W 0 pc)) ∧ HasDegreeLT 0 (Aq x (p - pc)) ∧
          HasDegreeLT 0 (Bq x (p - pc)) ∧ HasDegreeLT 0 (W x (p - pc)) := by
    set u := ζ *ᵥ p with hu
    have p1 : HasDegreeLT 0 (p ∘ Sum.inl) := hasDegreeLT_comp hp _
    have p2 : HasDegreeLT 0 (p ∘ Sum.inr) := hasDegreeLT_comp hp _
    have uLT : HasDegreeLT 1 u := by
      rw [hu, ζv]
      refine hasDegreeLT_sumElim (hasDegreeLT_mono p1 (by omega)) ?_
      have h := hasDegreeLT_zMon_smul p2 1
      rwa [zero_add] at h
    set v := F *ᵥ u - x with hv
    have vLT : HasDegreeLT N v :=
      hasDegreeLT_sub (mLT FLT uLT (by omega)) hx
    obtain ⟨c, hc⟩ := f3 _ (resProj_mem hbound v)
    set c' : I ⊕ I → Λ := incl n ∘ c with hc'
    set pc : I ⊕ I → Λ :=
      Sum.elim (c' ∘ Sum.inl) (zMon n (-1) • (c' ∘ Sum.inr)) with hpc
    have c0 : HasDegreeGE 0 c' := hasDegreeGE_incl c
    have c1' : HasDegreeLT 1 c' := hasDegreeLT_incl c
    have ζpc : ζ *ᵥ pc = c' := by
      rw [ζv, hpc, Sum.elim_comp_inl, Sum.elim_comp_inr, smul_smul, ← zMon_add, add_neg_cancel,
        zMon_zero, one_smul, Sum.elim_comp_inl_inr]
    refine ⟨pc, ?_, ?_⟩
    · set t := T *ᵥ c' with ht
      have tGE : HasDegreeGE 1 t := mGE TGE c0 (by omega)
      have θc : θ *ᵥ c' = t + Sum.elim (c' ∘ Sum.inr) 0 := by
        rw [hθ, add_mulVec, ψv]
      have Wv : W 0 pc = Sum.elim (-((θ *ᵥ c') ∘ Sum.inl))
          (zMon n (-1) • -((θ *ᵥ c') ∘ Sum.inr)) := by
        rw [Wζ, mulVec_zero, mulVec_zero, zero_sub, ζpc, ζHv]
        rfl
      have i1 : (θ *ᵥ c') ∘ Sum.inl = t ∘ Sum.inl + c' ∘ Sum.inr := by
        rw [θc]
        exact funext fun i => rfl
      have i2 : (θ *ᵥ c') ∘ Sum.inr = t ∘ Sum.inr := by
        rw [θc]
        exact funext fun i => add_zero _
      have w1 : W 0 pc ∘ Sum.inl = -(t ∘ Sum.inl + c' ∘ Sum.inr) := by
        rw [Wv, Sum.elim_comp_inl, i1]
      have w2 : HasDegreeGE 0 (W 0 pc ∘ Sum.inr) := by
        rw [Wv, Sum.elim_comp_inr, i2]
        have h := hasDegreeGE_zMon_smul (hasDegreeGE_neg (hasDegreeGE_comp tGE (Sum.inr (α := I))))
          (-1)
        rwa [add_neg_cancel] at h
      have wGE : HasDegreeGE 0 (W 0 pc) := by
        rw [← Sum.elim_comp_inl_inr (W 0 pc), w1]
        exact hasDegreeGE_sumElim (hasDegreeGE_neg (hasDegreeGE_add
          (hasDegreeGE_mono (hasDegreeGE_comp tGE _) (by omega)) (hasDegreeGE_comp c0 _))) w2
      refine ⟨?_, ?_, wGE⟩
      · simp only [hAq]
        rw [F'ζ, ζpc, zero_sub, mulVec_neg, mulVec_mulVec]
        exact hasDegreeGE_neg (mGE FP c0 (by omega))
      · have e : Bq 0 pc = Sum.elim
            (c' ∘ Sum.inl - sign k • (zMon n 1 • (W 0 pc ∘ Sum.inr)))
            (-(zMon n (-1) • (t ∘ Sum.inl))) := by
          simp only [hBq]
          rw [ηv, w1, hpc, ← Sum.elim_add_add, ← sub_eq_add_neg]
          congr 1
          rw [smul_neg, smul_add]
          abel
        rw [e]
        refine hasDegreeGE_sumElim (hasDegreeGE_sub (hasDegreeGE_comp c0 _)
          (hasDegreeGE_zsmul (hasDegreeGE_mono (hasDegreeGE_zMon_smul w2 1) (by omega)) _))
          (hasDegreeGE_neg ?_)
        have h := hasDegreeGE_zMon_smul (hasDegreeGE_comp tGE (Sum.inl (β := I))) (-1)
        rwa [add_neg_cancel] at h
    · set v' := v - resProj α N v with hv'
      set y' := uInv α *ᵥ v - trGE 0 (uInv α *ᵥ v) with hy'
      have y'LT : HasDegreeLT 0 y' := hasDegreeLT_sub_trGE _ _
      have v'y : v' = uMat α *ᵥ y' := by
        have h1 : uMat α *ᵥ trGE 0 (uInv α *ᵥ v) = v - uMat α *ᵥ y' := by
          rw [hy', mulVec_sub (uMat α), uMat_mul_uInv_mulVec, sub_sub_cancel]
        have h2 : trGE (N : ℤ) (v - uMat α *ᵥ y') = 0 := by
          have h : HasDegreeLT N (v - uMat α *ᵥ y') :=
            hasDegreeLT_sub vLT (mLT (matDegreeLE_uMat α hbound) y'LT (by omega))
          refine funext fun i => laurent_ext fun e => ?_
          rw [coef_trGE, Pi.zero_apply, map_zero]
          split_ifs with he
          · exact h i e he
          · rfl
        rw [hv', resProj, h1, h2, sub_zero, sub_sub_cancel]
      have uInvv' : uInv α *ᵥ v' = y' := by rw [v'y, uInv_mul_uMat_mulVec]
      set p'' := p - pc with hp''
      have ζp'' : ζ *ᵥ p'' = u - c' := by rw [hp'', mulVec_sub, ← hu, ζpc]
      have key : F *ᵥ (u - c') - x = v' := by
        rw [mulVec_sub, hc', hc, hv', hv]
        abel
      have Av : Aq x p'' = -y' := by
        simp only [hAq]
        have e : x - F' *ᵥ p'' = -v' := by
          rw [F'ζ, ζp'', ← key, neg_sub]
        rw [e, mulVec_neg, uInvv']
      set e := Fᴴ *ᵥ (M *ᵥ x) - θ *ᵥ (u - c') with he
      set E0 := -(Fᴴ *ᵥ (M *ᵥ v')) + sign k • (Tᴴ *ᵥ (u - c')) with hE0
      have eE : e = E0 + sign k • Sum.elim (0 : I → Λ) (p ∘ Sum.inl - c' ∘ Sum.inl) := by
        have θs : θ = Fᴴ * M * F - sign k • θᴴ := by
          rw [← sθ, add_sub_cancel_right]
        have h1 : θ *ᵥ (u - c') = Fᴴ *ᵥ (M *ᵥ (F *ᵥ (u - c'))) -
            sign k • (θᴴ *ᵥ (u - c')) := by
          conv_lhs => rw [θs]
          rw [sub_mulVec, smul_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
        have h2 : θᴴ *ᵥ (u - c') = Tᴴ *ᵥ (u - c') +
            Sum.elim (0 : I → Λ) (p ∘ Sum.inl - c' ∘ Sum.inl) := by
          have e1 : (u - c') ∘ Sum.inl = p ∘ Sum.inl - c' ∘ Sum.inl := by
            rw [hu, ζv]
            exact funext fun i => rfl
          rw [hθ, conjTranspose_add, add_mulVec, ψHv, e1]
        have h3 : F *ᵥ (u - c') = v' + x := by rw [← key, sub_add_cancel]
        rw [he, h1, h2, h3, hE0, mulVec_add, mulVec_add, smul_add]
        abel
      have E0LT : HasDegreeLT 0 E0 := by
        have h1 : Fᴴ *ᵥ (M *ᵥ v') = (uInv α * F)ᴴ *ᵥ (M *ᵥ y') := by
          have hF : F = uMat α * (uInv α * F) := by
            rw [← Matrix.mul_assoc, uMat_mul_uInv, Matrix.one_mul]
          have iso : (uMat α)ᴴ * M * uMat α = M := by
            rw [Mmap]
            exact uMat_isometry α
          conv_lhs => rw [hF, v'y]
          rw [conjTranspose_mul, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec]
          congr 1
          calc (uInv α * F)ᴴ * (uMat α)ᴴ * M * uMat α
              = (uInv α * F)ᴴ * ((uMat α)ᴴ * M * uMat α) := by simp only [Matrix.mul_assoc]
            _ = (uInv α * F)ᴴ * M := by rw [iso]
        rw [hE0, h1]
        refine hasDegreeLT_add (hasDegreeLT_neg ?_) (hasDegreeLT_zsmul ?_ _)
        · exact mLT FP.conjTranspose (mLT MLE y'LT (d' := 0) (by omega)) (by omega)
        · exact mLT TLE (hasDegreeLT_sub uLT c1') (by omega)
      have Wv : W x p'' = Sum.elim (E0 ∘ Sum.inl) (zMon n (-1) •
          (E0 ∘ Sum.inr + sign k • (p ∘ Sum.inl - c' ∘ Sum.inl))) := by
        rw [Wζ, ζp'', ← he, ζHv, eE]
        congr 1
        exact funext fun i => by simp
      have dLT : HasDegreeLT 1 (p ∘ Sum.inl - c' ∘ Sum.inl) :=
        hasDegreeLT_sub (hasDegreeLT_mono p1 (by omega)) (hasDegreeLT_comp c1' _)
      have w1 : HasDegreeLT 0 (W x p'' ∘ Sum.inl) := by
        rw [Wv, Sum.elim_comp_inl]
        exact hasDegreeLT_comp E0LT _
      have w2 : HasDegreeLT 0 (W x p'' ∘ Sum.inr) := by
        rw [Wv, Sum.elim_comp_inr]
        have h := hasDegreeLT_zMon_smul (hasDegreeLT_add (hasDegreeLT_mono
          (hasDegreeLT_comp E0LT (Sum.inr (α := I))) (by omega : (0 : ℤ) ≤ 1))
          (hasDegreeLT_zsmul dLT (sign k))) (-1)
        rwa [add_neg_cancel] at h
      refine ⟨by rw [Av]; exact hasDegreeLT_neg y'LT, ?_, ?_⟩
      · have zw : zMon n 1 • (W x p'' ∘ Sum.inr) =
            E0 ∘ Sum.inr + sign k • (p ∘ Sum.inl - c' ∘ Sum.inl) := by
          rw [Wv, Sum.elim_comp_inr, smul_smul, ← zMon_add, add_neg_cancel, zMon_zero, one_smul]
        have pv : p'' = Sum.elim (p ∘ Sum.inl - c' ∘ Sum.inl)
            (p ∘ Sum.inr - zMon n (-1) • (c' ∘ Sum.inr)) := by
          rw [hp'', hpc]
          exact funext fun i => by rcases i with i | i <;> rfl
        have e : Bq x p'' = Sum.elim (-(sign k • (E0 ∘ Sum.inr)))
            (p ∘ Sum.inr - zMon n (-1) • (c' ∘ Sum.inr) +
              zMon n (-1) • (W x p'' ∘ Sum.inl)) := by
          have e1 : Bq x p'' = p'' + Sum.elim
              (-(sign k • (E0 ∘ Sum.inr + sign k • (p ∘ Sum.inl - c' ∘ Sum.inl))))
              (zMon n (-1) • (W x p'' ∘ Sum.inl)) := by
            simp only [hBq]
            rw [ηv, zw]
          rw [e1]
          conv_lhs => arg 1; rw [pv]
          rw [← Sum.elim_add_add]
          congr 1
          rw [smul_add, smul_smul, QuadraticQuotient.sign_mul_sign, one_smul]
          abel
        rw [e]
        refine hasDegreeLT_sumElim (hasDegreeLT_neg (hasDegreeLT_zsmul
          (hasDegreeLT_comp E0LT _) _)) (hasDegreeLT_add (fun i d hd => ?_) ?_)
        · have h := hasDegreeLT_zMon_smul (hasDegreeLT_comp c1' (Sum.inr (α := I))) (-1)
          exact hasDegreeLT_sub p2 (hasDegreeLT_mono h (by omega)) i d hd
        · exact hasDegreeLT_mono (hasDegreeLT_zMon_smul w1 (-1)) (by omega)
      · rw [← Sum.elim_comp_inl_inr (W x p'')]
        exact hasDegreeLT_sumElim w1 w2
  set sP := Fintype.card (I ⊕ I) with hsP
  set σ : Fin sP ≃ I ⊕ I := (Fintype.equivFin (I ⊕ I)).symm with hσ
  set F'' := F'.submatrix id σ with hF''
  set Θ'' := Θ.submatrix σ σ with hΘ''
  set η'' := η.submatrix σ σ with hη''
  have hq1 : QEquiv k Θ'' (F''ᴴ * Ψ * F'') := by
    have h : QEquiv k Θ (F'ᴴ * Ψ * F') := by
      have e : F'ᴴ * Ψ * F' = ζᴴ * Φ * ζ := by
        rw [hF', hΦ, conjTranspose_mul]
        simp only [Matrix.mul_assoc]
      rw [e, hΘ]
      exact hθΦ.conj ζ
    obtain ⟨χ, hχ⟩ := h
    refine ⟨χ.submatrix σ σ, ?_⟩
    have e : F''ᴴ * Ψ * F'' = (F'ᴴ * Ψ * F').submatrix σ σ := by
      rw [hF'', conjTranspose_submatrix,
        submatrix_mul _ _ σ id σ Function.bijective_id,
        submatrix_mul _ _ σ id id Function.bijective_id, submatrix_id_id]
    rw [hΘ'', hχ, e, conjTranspose_submatrix]
    rfl
  have hq2 : QEquiv k η''ᴴ 0 := by
    have h : QEquiv k ηᴴ 0 := by
      refine ⟨Matrix.fromBlocks 0 (zMon n 1 • 1) 0 0, ?_⟩
      rw [zero_add, hη, fromBlocks_conjTranspose, fromBlocks_conjTranspose]
      simp only [conjTranspose_zero, conjTranspose_neg, conjTranspose_smul,
        conjTranspose_one, star_zMon, star_trivial, neg_neg]
      rw [fromBlocks_smul, sub_eq_add_neg, fromBlocks_neg, fromBlocks_add]
      simp only [smul_zero, neg_zero, add_zero, zero_add]
    obtain ⟨χ, hχ⟩ := h
    refine ⟨χ.submatrix σ σ, ?_⟩
    rw [hη'', conjTranspose_submatrix, hχ, zero_add, zero_add, conjTranspose_submatrix]
    rfl
  obtain ⟨E₁, hE₁, hz₁⟩ := exists_transvection F'' Θ'' hq1
  obtain ⟨E₂, hE₂, hz₂⟩ := exists_shear (r := R) η'' hq2
  set h := E₂ * E₁ with hh
  set α'' := sumSU α (1 : SU (1 : FreeAbelian (n + 1) →* ℤˣ) k sP) with hα''
  set γ := α''⁻¹ * h with hγ
  have blockMul (B : Matrix (Planes R ⊕ Planes sP) (Planes R ⊕ Planes sP) Λ)
      (v : Planes R ⊕ Planes sP → Λ) :
      B.submatrix (hypSumEquiv R sP).symm (hypSumEquiv R sP).symm *ᵥ
        (v ∘ (hypSumEquiv R sP).symm) = (B *ᵥ v) ∘ (hypSumEquiv R sP).symm := by
    rw [submatrix_mulVec_equiv, Equiv.symm_symm, Function.comp_assoc, Equiv.symm_comp_self,
      Function.comp_id]
  have act (q : Planes R → Λ) (π : I ⊕ I → Λ) :
      γ.1.val *ᵥ blockVec q (Sum.elim (π ∘ σ) 0) =
        blockVec (Aq q π) (Sum.elim (Bq q π ∘ σ) (W q π ∘ σ)) := by
    have Fσ : F'' *ᵥ (π ∘ σ) = F' *ᵥ π := by
      rw [hF'', submatrix_mulVec_equiv, Function.comp_assoc, Equiv.self_comp_symm,
        Function.comp_id]
      rfl
    have Θσ : Θ'' *ᵥ (π ∘ σ) = (Θ *ᵥ π) ∘ σ := by
      rw [hΘ'', submatrix_mulVec_equiv, Function.comp_assoc, Equiv.self_comp_symm,
        Function.comp_id]
    have ησ (v : I ⊕ I → Λ) : η'' *ᵥ (v ∘ σ) = (η *ᵥ v) ∘ σ := by
      rw [hη'', submatrix_mulVec_equiv, Function.comp_assoc, Equiv.self_comp_symm,
        Function.comp_id]
    have FHσ : F''ᴴ *ᵥ (M *ᵥ q) = (F'ᴴ *ᵥ (M *ᵥ q)) ∘ σ := by
      rw [hF'', conjTranspose_submatrix]
      rfl
    have w : F''ᴴ *ᵥ (M *ᵥ q) - Θ'' *ᵥ (π ∘ σ) = W q π ∘ σ := by
      rw [FHσ, Θσ]
      rfl
    have s1 : E₁.1.val *ᵥ blockVec q (Sum.elim (π ∘ σ) 0) =
        blockVec (q - F' *ᵥ π) (Sum.elim (π ∘ σ) (W q π ∘ σ)) := by
      rw [hE₁, blockVec, blockMul, blockVec]
      refine congrArg (fun v => v ∘ (hypSumEquiv R sP).symm) ?_
      rw [fromBlocks_mulVec]
      simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, one_mulVec, fromCols_mulVec_sumElim,
        fromRows_mulVec, zero_mulVec, neg_mulVec, add_zero, mulVec_zero]
      congr 1
      · rw [Fσ, sub_eq_add_neg]
      · have e : (Matrix.fromBlocks 1 0 (-Θ'') 1 :
            Matrix (Planes sP) (Planes sP) Λ) *ᵥ Sum.elim (π ∘ σ) 0 =
            Sum.elim (π ∘ σ) (-(Θ'' *ᵥ (π ∘ σ))) := by
          rw [fromBlocks_mulVec]
          simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, one_mulVec, mulVec_zero,
            add_zero, neg_mulVec]
        rw [e, ← Sum.elim_add_add, zero_add, ← mulVec_mulVec, ← sub_eq_add_neg, w]
    have s2 (q' : Planes R → Λ) : E₂.1.val *ᵥ blockVec q' (Sum.elim (π ∘ σ) (W q π ∘ σ)) =
        blockVec q' (Sum.elim (Bq q π ∘ σ) (W q π ∘ σ)) := by
      rw [hE₂, blockVec, blockMul, blockVec]
      refine congrArg (fun v => v ∘ (hypSumEquiv R sP).symm) ?_
      rw [fromBlocks_mulVec]
      simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, one_mulVec, zero_mulVec, add_zero,
        zero_add]
      congr 1
      rw [fromBlocks_mulVec]
      simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, one_mulVec, zero_mulVec, zero_add]
      congr 1
      rw [ησ]
      rfl
    have e : γ.1.val = uInv α'' * (E₂.1.val * E₁.1.val) := rfl
    rw [e, ← mulVec_mulVec, ← mulVec_mulVec, s1, s2, hα'', uInv_sumSU_one_mulVec]
  have std (x : Fin R → Λ) (pr : Fin sP → Λ) :
      Sum.elim (Fin.append x pr) 0 =
        blockVec (Sum.elim x 0) (Sum.elim pr 0) := by
    refine funext fun i => ?_
    obtain ⟨j, rfl⟩ := (hypSumEquiv R sP).surjective i
    rw [blockVec, Function.comp_apply, Equiv.symm_apply_apply]
    rcases j with (a | a) | (a | a)
    · change Fin.append x pr (Fin.castAdd sP a) = x a
      exact Fin.append_left _ _ _
    · rfl
    · change Fin.append x pr (Fin.natAdd R a) = pr a
      exact Fin.append_right _ _ _
    · rfl
  have preserved : ∀ y : Fin (R + sP) → Λ, ∃ y' : Fin (R + sP) → Λ,
      (fun i => truncGE n 0 ((γ.1.val *ᵥ Sum.elim y 0) i)) = γ.1.val *ᵥ Sum.elim y' 0 := by
    intro y
    set x : Fin R → Λ := fun i => y (Fin.castAdd sP i) with hx
    set pr : Fin sP → Λ := fun i => y (Fin.natAdd R i) with hpr
    have hy : y = Fin.append x pr := (Fin.append_castAdd_natAdd (f := y)).symm
    set q : Planes R → Λ := Sum.elim x 0 with hq
    set π : I ⊕ I → Λ := pr ∘ σ.symm with hπ
    have hπσ : π ∘ σ = pr := by
      rw [hπ, Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id]
    set qp := trGE (N : ℤ) q with hqp
    set qm := q - qp with hqm
    set πp := trGE 0 π with hπp
    set πm := π - πp with hπm
    obtain ⟨pc, ⟨a1, b1, c1⟩, a2, b2, c2⟩ := claim2 qm πm (hasDegreeLT_sub_trGE _ _)
      (hasDegreeLT_sub_trGE _ _)
    obtain ⟨a0, b0, c0⟩ := claim1 qp πp (hasDegreeGE_trGE _ _) (hasDegreeGE_trGE _ _)
    set q' := qp with hq'
    set π' := πp + pc with hπ'
    refine ⟨Fin.append (q' ∘ Sum.inl) (π' ∘ σ), ?_⟩
    have q'F : Sum.elim (q' ∘ Sum.inl) 0 = q' := by
      refine funext fun i => ?_
      rcases i with i | i
      · rfl
      · change (0 : Λ) = truncGE n N (q (Sum.inr i))
        rw [hq, Sum.elim_inr, Pi.zero_apply, map_zero]
    have lhs : γ.1.val *ᵥ Sum.elim y 0 =
        blockVec (Aq q π) (Sum.elim (Bq q π ∘ σ) (W q π ∘ σ)) := by
      rw [hy, std, ← hπσ, ← hq, act]
    have rhs : γ.1.val *ᵥ Sum.elim (Fin.append (q' ∘ Sum.inl) (π' ∘ σ)) 0 =
        blockVec (Aq q' π') (Sum.elim (Bq q' π' ∘ σ) (W q' π' ∘ σ)) := by
      rw [std, q'F, act]
    have q0 : q = (qp + 0) + qm := by rw [add_zero, hqm, add_sub_cancel]
    have π0 : π = (πp + pc) + (πm - pc) := by
      rw [hπm]
      abel
    have q1 : q' = qp + 0 := (add_zero _).symm
    have split {X : Type} (T : (Planes R → Λ) → (I ⊕ I → Λ) → (X → Λ))
        (hT : ∀ x x' p p', T (x + x') (p + p') = T x p + T x' p')
        (g1 : HasDegreeGE 0 (T qp πp)) (g2 : HasDegreeGE 0 (T 0 pc))
        (l : HasDegreeLT 0 (T qm (πm - pc))) : trGE 0 (T q π) = T q' π' := by
      have e : T q π = T q' π' + T qm (πm - pc) := by
        rw [q1, hπ', ← hT, ← q0, ← π0]
      have g : HasDegreeGE 0 (T q' π') := by
        rw [q1, hπ', hT]
        exact hasDegreeGE_add g1 g2
      have z : trGE 0 (T qm (πm - pc)) = 0 := by
        refine funext fun i => laurent_ext fun d => ?_
        rw [coef_trGE, Pi.zero_apply, map_zero]
        split_ifs with hd
        · exact l i d hd
        · rfl
      rw [e, trGE_add, trGE_of_hasDegreeGE g, z, add_zero]
    have tA := split Aq Aadd a0 a1 a2
    have tB := split Bq Badd b0 b1 b2
    have tW := split W Wadd c0 c1 c2
    rw [lhs, rhs, ← tA, ← tB, ← tW]
    refine funext fun i => ?_
    obtain ⟨j, rfl⟩ := (hypSumEquiv R sP).surjective i
    change truncGE n 0 (Sum.elim _ _ ((hypSumEquiv R sP).symm _)) =
      Sum.elim _ _ ((hypSumEquiv R sP).symm _)
    rw [Equiv.symm_apply_apply]
    rcases j with a | (a | a) <;> rfl
  have key := oddClass_eq_include_aug_of_trunc γ preserved
  have hγc : OddLGroup.mk γ = -OddLGroup.mk α := by
    have h0 : OddLGroup.mk h = 0 := by
      rw [hh, Odd.oddClass_mul, hz₂, hz₁, add_zero]
    have h1 : OddLGroup.mk α'' = OddLGroup.mk α := by
      rw [hα'', ← suInclusion_eq_sumSU, oddClass_suInclusion]
    rw [hγ, Odd.oddClass_mul, oddClass_inv, h0, h1, add_zero]
  refine ⟨-OddLGroup.map (untwisted (freeInit n)) (OddLGroup.mk γ), ?_⟩
  rw [map_neg, ← key, hγc, neg_neg]

theorem exists_include_of_resOdd_eq_zero (n k : ℕ)
    (c : OddLGroup (1 : FreeAbelian (n + 1) →* ℤˣ) k) (h : resOdd n k c = 0) :
    ∃ a, OddLGroup.map (untwisted (freeIncl n)) a = c := by
  obtain ⟨r, α, rfl⟩ := OddLGroup.exists_mk c
  rw [resOdd_mk] at h
  obtain ⟨s, N, I, _, _, f, hb, f1, f2, f3⟩ := exists_exact_data α h
  obtain ⟨a, ha⟩ := mem_range_include_of_exact_data (sumSU α (1 : SU _ k s)) N hb f f1 f2 f3
  refine ⟨a, ha.trans ?_⟩
  rw [← suInclusion_eq_sumSU, oddClass_suInclusion]

end Novikov.WallSurgery.Tori
