module

public import Novikov.WallSurgery.Tori.Laurent.OddResidue

@[expose] public section

noncomputable section

namespace Novikov.WallSurgery.Tori

open _root_.Novikov.Wall
open Matrix
open scoped Matrix

variable {n k r s : ℕ}

local notation "A" => LaurentCoeff n
local notation "Λ" => LaurentCoeff (n + 1)

section Vectors

variable {J : Type*}

theorem hasDegreeGE_zMon_smul {N : ℤ} {v : J → Λ} (h : HasDegreeGE N v) (m : ℤ) :
    HasDegreeGE (N + m) (zMon n m • v) := by
  intro i e he
  rw [Pi.smul_apply, smul_eq_mul, coef_zMon_mul]
  exact h i _ (by omega)

theorem hasDegreeLT_zMon_smul {N : ℤ} {v : J → Λ} (h : HasDegreeLT N v) (m : ℤ) :
    HasDegreeLT (N + m) (zMon n m • v) := by
  intro i e he
  rw [Pi.smul_apply, smul_eq_mul, coef_zMon_mul]
  exact h i _ (by omega)

theorem zMon_neg_smul_zMon_smul (m : ℤ) (v : J → Λ) : zMon n (-m) • zMon n m • v = v := by
  rw [smul_smul, ← zMon_add, neg_add_cancel, zMon_zero, one_smul]

theorem zMon_smul_zMon_neg_smul (m : ℤ) (v : J → Λ) : zMon n m • zMon n (-m) • v = v := by
  rw [smul_smul, ← zMon_add, add_neg_cancel, zMon_zero, one_smul]

theorem eq_zero_of_degree {N : ℤ} {v : J → Λ} (h1 : HasDegreeGE N v) (h2 : HasDegreeLT N v) :
    v = 0 := by
  refine funext fun i => laurent_ext fun e => ?_
  rw [Pi.zero_apply, map_zero]
  by_cases h : e < N
  · exact h1 i e h
  · exact h2 i e (by omega)

theorem hasDegreeGE_add {N : ℤ} {u v : J → Λ} (hu : HasDegreeGE N u) (hv : HasDegreeGE N v) :
    HasDegreeGE N (u + v) := by
  intro i e he
  rw [Pi.add_apply, _root_.map_add, hu i e he, hv i e he, add_zero]

theorem hasDegreeLT_add {N : ℤ} {u v : J → Λ} (hu : HasDegreeLT N u) (hv : HasDegreeLT N v) :
    HasDegreeLT N (u + v) := by
  intro i e he
  rw [Pi.add_apply, _root_.map_add, hu i e he, hv i e he, add_zero]

theorem hasDegreeLT_sub {N : ℤ} {u v : J → Λ} (hu : HasDegreeLT N u) (hv : HasDegreeLT N v) :
    HasDegreeLT N (u - v) := by
  intro i e he
  rw [Pi.sub_apply, _root_.map_sub, hu i e he, hv i e he, sub_self]

end Vectors

variable (α β : SU (1 : FreeAbelian (n + 1) →* ℤˣ) k r)

def resClass (N : ℕ) (hN : MatDegreeGE (-(N : ℤ)) (uInv α)) :
    EvenLGroup (1 : FreeAbelian n →* ℤˣ) k :=
  (windowModel hN (exists_matDegreeGE (uMat α)).choose_spec).cls k (hyp (n + 1) r)

variable {α β}

theorem cls_eq_resClass {N : ℕ} (hN : MatDegreeGE (-(N : ℤ)) (uInv α))
    (m : LatticeModel (resLattice α N)) : m.cls k (hyp (n + 1) r) = resClass α N hN := by
  set w := windowModel hN (exists_matDegreeGE (uMat α)).choose_spec
  have h : w.Nonsingular k (hyp (n + 1) r) := windowModel_nonsingular hN _
  have one : QEquiv k ((1 : Matrix (Planes r) (Planes r) Λ)ᴴ * hyp (n + 1) r * 1)
      (hyp (n + 1) r) :=
    QEquiv.of_eq (by rw [conjTranspose_one, Matrix.one_mul, Matrix.mul_one])
  exact (LatticeModel.cls_eq_of_isometry w m h 1 one (fun x _ e => by rwa [one_mulVec] at e)
    (fun y => ⟨fun hy => ⟨y, hy, one_mulVec _⟩, fun ⟨x, hx, e⟩ => by
      rw [one_mulVec] at e
      exact e ▸ hx⟩)
    fun x y hx hy => resLattice_sub hx hy).2.symm

theorem uInv_mul : uInv (α * β) = uInv β * uInv α := rfl

theorem matDegreeGE_uInv_mul {N K : ℕ} (hN : MatDegreeGE (-(N : ℤ)) (uInv α))
    (hK : MatDegreeGE (-(K : ℤ)) (uInv β)) :
    MatDegreeGE (-((N + K : ℕ) : ℤ)) (uInv (α * β)) := by
  have h := hK.mul hN
  rw [uInv_mul]
  intro i j e he
  exact h i j e (by omega)

theorem qEquiv_zMon_smul (m : ℤ) :
    QEquiv k ((zMon n m • (1 : Matrix (Planes r) (Planes r) Λ))ᴴ * hyp (n + 1) r *
      (zMon n m • (1 : Matrix (Planes r) (Planes r) Λ))) (hyp (n + 1) r) := by
  refine QEquiv.of_eq ?_
  rw [conjTranspose_smul, conjTranspose_one, star_zMon, Matrix.smul_mul, Matrix.one_mul,
    Matrix.mul_smul, Matrix.mul_one, smul_smul, ← zMon_add, add_neg_cancel, zMon_zero, one_smul]

theorem resClass_mul {N K : ℕ} (hN : MatDegreeGE (-(N : ℤ)) (uInv α))
    (hK : MatDegreeGE (-(K : ℤ)) (uInv β)) :
    resClass (α * β) (N + K) (matDegreeGE_uInv_mul hN hK) =
      resClass β K hK + resClass α N hN := by
  set m₁ := windowModel hK (exists_matDegreeGE (uMat β)).choose_spec
  set m₂ := windowModel hN (exists_matDegreeGE (uMat α)).choose_spec
  set m := windowModel (matDegreeGE_uInv_mul hN hK)
    (exists_matDegreeGE (uMat (α * β))).choose_spec
  set T : Matrix (Planes r) (Planes r) Λ := zMon n K • 1 with hT
  have Tv (y : Planes r → Λ) : T *ᵥ y = zMon n K • y := by
    rw [hT, smul_mulVec, one_mulVec]
  have hUN := matDegreeLE_uMat α hN
  have range : ∀ z, resLattice (α * β) (N + K : ℕ) z ↔
      ∃ x y, resLattice β K x ∧ resLattice α N y ∧ uMat α *ᵥ x + T *ᵥ y = z := by
    intro z
    constructor
    · intro hz
      set w := uInv α *ᵥ z with hw
      have hVw : HasDegreeGE 0 (uInv β *ᵥ w) := by
        rw [hw, mulVec_mulVec]
        exact hz.1
      set x := resProj β K w with hx
      set t := zMon n (-(K : ℤ)) • trGE K w with ht
      have hxw : x = w - trGE K w := by
        rw [hx, resProj, trGE_of_hasDegreeGE hVw, uMat_mul_uInv_mulVec]
      have hxt : x + zMon n K • t = w := by
        rw [ht, zMon_smul_zMon_neg_smul, hxw, sub_add_cancel]
      have hxP : resLattice β K x := resProj_mem hK w
      have hsum : uMat α *ᵥ x + T *ᵥ (uMat α *ᵥ t) = z := by
        rw [Tv, ← mulVec_smul, ← mulVec_add, hxt, hw, uMat_mul_uInv_mulVec]
      refine ⟨x, uMat α *ᵥ t, hxP, ⟨?_, ?_⟩, hsum⟩
      · rw [uInv_mul_uMat_mulVec, ht]
        have h := hasDegreeGE_zMon_smul (hasDegreeGE_trGE (K : ℤ) w) (-(K : ℤ))
        rwa [add_neg_cancel] at h
      · have h1 : HasDegreeLT (N + K : ℕ) (zMon n K • (uMat α *ᵥ t)) := by
          have e : zMon n K • (uMat α *ᵥ t) = z - uMat α *ᵥ x := by
            rw [← hsum, Tv, add_sub_cancel_left]
          rw [e]
          refine hasDegreeLT_sub hz.2 ?_
          have h := hasDegreeLT_mulVec hUN hxP.2
          intro i d hd
          exact h i d (by omega)
        have h2 := hasDegreeLT_zMon_smul h1 (-(K : ℤ))
        rw [zMon_neg_smul_zMon_smul] at h2
        intro i d hd
        exact h2 i d (by omega)
    · rintro ⟨x, y, hx, hy, rfl⟩
      constructor
      · have e : uInv (α * β) *ᵥ (uMat α *ᵥ x + T *ᵥ y) =
            uInv β *ᵥ x + uInv β *ᵥ (zMon n K • (uInv α *ᵥ y)) := by
          rw [uInv_mul, ← mulVec_mulVec, mulVec_add, uInv_mul_uMat_mulVec, Tv, mulVec_smul,
            mulVec_add]
        rw [e]
        refine hasDegreeGE_add hx.1 ?_
        have h := hasDegreeGE_mulVec hK (hasDegreeGE_zMon_smul hy.1 (K : ℤ))
        intro i d hd
        exact h i d (by omega)
      · rw [Tv]
        refine hasDegreeLT_add (fun i d hd => ?_) fun i d hd => ?_
        · exact hasDegreeLT_mulVec hUN hx.2 i d (by omega)
        · exact hasDegreeLT_zMon_smul hy.2 (K : ℤ) i d (by omega)
  have inj : ∀ x y, resLattice β K x → resLattice α N y → uMat α *ᵥ x + T *ᵥ y = 0 →
      x = 0 ∧ y = 0 := by
    intro x y hx hy e
    have e' := congrArg (uInv α *ᵥ ·) e
    simp only [mulVec_add, uInv_mul_uMat_mulVec, mulVec_zero, Tv, mulVec_smul] at e'
    have h1 : HasDegreeGE (K : ℤ) x := by
      rw [eq_neg_of_add_eq_zero_left e']
      intro i d hd
      rw [Pi.neg_apply, map_neg, neg_eq_zero]
      exact hasDegreeGE_zMon_smul hy.1 (K : ℤ) i d (by omega)
    have x0 := eq_zero_of_degree h1 hx.2
    rw [x0, zero_add] at e'
    have h2 := congrArg (zMon n (-(K : ℤ)) • ·) e'
    simp only [zMon_neg_smul_zMon_smul, smul_zero] at h2
    refine ⟨x0, ?_⟩
    rw [← uMat_mul_uInv_mulVec α y, h2, mulVec_zero]
  have perp : ∀ x y, resLattice β K x → resLattice α N y →
      coef n 0 (star (uMat α *ᵥ x) ⬝ᵥ symm k (hyp (n + 1) r) *ᵥ (T *ᵥ y)) = 0 := by
    intro x y hx hy
    have e : T *ᵥ y = uMat α *ᵥ (zMon n K • (uInv α *ᵥ y)) := by
      rw [Tv, mulVec_smul, uMat_mul_uInv_mulVec]
    rw [e, ← symm_hyp_map_incl, pair_uMat]
    have h := hasDegreeGE_zMon_smul hy.1 (K : ℤ)
    rw [zero_add] at h
    exact coef_zero_pair_eq_zero hx.2 h _
  have h := (LatticeModel.cls_sum (k := k) m₁ m₂ m (Ψ := hyp (n + 1) r)
    (windowModel_nonsingular hK _) (windowModel_nonsingular hN _) (uMat α) T (qEquiv_uMat α)
    (qEquiv_zMon_smul _) perp range inj).2
  exact h

theorem resClass_TU (hτ : α ∈ TU _ k r) {N : ℕ} (hN : MatDegreeGE (-(N : ℤ)) (uInv α)) :
    resClass α N hN = 0 := by
  have hM := (exists_matDegreeGE (uMat α)).choose_spec
  set M := (exists_matDegreeGE (uMat α)).choose
  set m := windowModel hN hM
  have hns : m.Nonsingular k (hyp (n + 1) r) := windowModel_nonsingular hN hM
  set E := windowE n r N M
  set e := windowIdem α N M with he
  set g := windowG α N M with hg
  set ψ : Matrix (Planes r × Fin (M + N)) (Planes r × Fin (M + N)) A :=
    m.psi (hyp (n + 1) r) with hψ
  set πF : Matrix (Planes r × Fin (M + N)) (Planes r × Fin (M + N)) A :=
    diagonal fun w => Sum.elim (fun _ => (1 : A)) (fun _ => 0) w.1 with hπ
  set ℓ := e * πF with hℓ
  have hee : e * e = e := m.idem
  have blockU : ∀ i j, uMat α (Sum.inr i) (Sum.inl j) = 0 := fun i j =>
    congrFun (congrFun hτ.1 i) j
  have blockV : ∀ i j, uInv α (Sum.inr i) (Sum.inl j) = 0 := fun i j =>
    congrFun (congrFun (inv_mem hτ).1 i) j
  have preserve (X : Matrix (Planes r) (Planes r) Λ)
      (hX : ∀ i j, X (Sum.inr i) (Sum.inl j) = 0) (x : Planes r → Λ)
      (hx : ∀ j, x (Sum.inr j) = 0) (i : Fin r) : (X *ᵥ x) (Sum.inr i) = 0 := by
    change ∑ j, X (Sum.inr i) j * x j = 0
    rw [Fintype.sum_sum_type]
    rw [Finset.sum_eq_zero fun j _ => by rw [hX, zero_mul],
      Finset.sum_eq_zero fun j _ => by rw [hx, mul_zero], add_zero]
  have trF (d : ℤ) (x : Planes r → Λ) (hx : ∀ j, x (Sum.inr j) = 0) (j : Fin r) :
      trGE d x (Sum.inr j) = 0 := by
    change truncGE n d (x (Sum.inr j)) = 0
    rw [hx, map_zero]
  have projF (x : Planes r → Λ) (hx : ∀ j, x (Sum.inr j) = 0) (i : Fin r) :
      resProj α N x (Sum.inr i) = 0 := by
    have h := preserve _ blockU _ (trF 0 _ (preserve _ blockV x hx))
    rw [resProj, Pi.sub_apply, h, trF N _ h, sub_zero]
  have πc (c : Planes r × Fin (M + N) → A) (i : Fin r) (a : Fin (M + N)) :
      (πF *ᵥ c) (Sum.inr i, a) = 0 := by
    rw [hπ, mulVec_diagonal]
    exact zero_mul _
  have πfix (c : Planes r × Fin (M + N) → A) (hc : ∀ i a, c (Sum.inr i, a) = 0) :
      πF *ᵥ c = c := by
    refine funext fun ⟨x, a⟩ => ?_
    rw [hπ, mulVec_diagonal]
    rcases x with i | i
    · exact one_mul _
    · change (0 : A) * _ = c (Sum.inr i, a)
      rw [zero_mul, hc]
  have coordsF (x : Planes r → Λ) (hx : ∀ j, x (Sum.inr j) = 0) (i : Fin r) (a : Fin (M + N)) :
      windowCoords N M x (Sum.inr i, a) = 0 := by
    change coef n _ (x (Sum.inr i)) = 0
    rw [hx, map_zero]
  have EF (c : Planes r × Fin (M + N) → A) (hc : ∀ i a, c (Sum.inr i, a) = 0) (j : Fin r) :
      (E *ᵥ (incl n ∘ c)) (Sum.inr j) = 0 := by
    refine laurent_ext fun d => ?_
    rw [coef_windowE_mulVec, map_zero]
    exact Finset.sum_eq_zero fun a _ => by rw [hc, ite_self]
  have gF (c : Planes r × Fin (M + N) → A) (hc : ∀ i a, c (Sum.inr i, a) = 0) (j : Fin r) :
      (g *ᵥ (incl n ∘ c)) (Sum.inr j) = 0 := by
    rw [hg, windowG_mulVec]
    exact projF _ (EF c hc) j
  have eF (c : Planes r × Fin (M + N) → A) (hc : ∀ i a, c (Sum.inr i, a) = 0) (i : Fin r)
      (a : Fin (M + N)) : (e *ᵥ c) (Sum.inr i, a) = 0 := by
    rw [he, windowIdem_mulVec]
    exact coordsF _ (gF c hc) i a
  have hℓv (c : Planes r × Fin (M + N) → A) : ℓ *ᵥ c = e *ᵥ (πF *ᵥ c) := by
    rw [hℓ, mulVec_mulVec]
  have mat_ext (X Y : Matrix (Planes r × Fin (M + N)) (Planes r × Fin (M + N)) A)
      (h : ∀ c, X *ᵥ c = Y *ᵥ c) : X = Y :=
    Matrix.toLin'.injective (LinearMap.ext fun c => by rw [toLin'_apply, toLin'_apply, h])
  have ℓℓ : ℓ * ℓ = ℓ := by
    refine mat_ext _ _ fun c => ?_
    rw [← mulVec_mulVec, hℓv, hℓv, πfix _ (eF _ (πc c)), mulVec_mulVec, hee]
  have eℓ : e * ℓ = ℓ := by rw [hℓ, ← Matrix.mul_assoc, hee]
  have gℓF (c : Planes r × Fin (M + N) → A) (j : Fin r) :
      (g *ᵥ (incl n ∘ (ℓ *ᵥ c))) (Sum.inr j) = 0 := by
    have h : g *ᵥ (incl n ∘ (ℓ *ᵥ c)) = g *ᵥ (incl n ∘ (πF *ᵥ c)) := by
      rw [hℓv]
      exact windowG_idem hN hM _
    rw [h]
    exact gF _ (πc c) j
  have iso : QEquiv k (ℓᴴ * ψ * ℓ) 0 := by
    refine QEquiv.of_eq ?_
    have h0 : hyp (n + 1) r * (g * ℓ.map (incl n)) = 0 := by
      refine Matrix.ext fun i c => ?_
      have hc : incl n ∘ (Pi.single c (1 : A)) = Pi.single c 1 :=
        funext fun j => by
          rcases eq_or_ne j c with rfl | hj
          · simp
          · simp [Pi.single_eq_of_ne hj]
      have hr (j : Fin r) : (g * ℓ.map (incl n)) (Sum.inr j) c = 0 := by
        have h := gℓF (Pi.single c 1) j
        have e1 : incl n ∘ (ℓ *ᵥ Pi.single c 1) = ℓ.map (incl n) *ᵥ Pi.single c 1 := by
          rw [← hc]
          exact funext fun a => RingHom.map_mulVec (incl n) ℓ _ a
        rwa [e1, mulVec_mulVec, mulVec_single_one] at h
      change ∑ a, hyp (n + 1) r i a * (g * ℓ.map (incl n)) a c = 0
      refine Finset.sum_eq_zero fun a _ => ?_
      rcases a with a | a
      · rcases i with i | i <;> simp [hyp]
      · rw [hr, mul_zero]
    rw [hψ]
    change ℓᴴ * (gᴴ * hyp (n + 1) r * g).map (coef n 0) * ℓ = 0
    rw [← coefZero_conj_incl]
    have h1 : (ℓ.map (incl n))ᴴ * (gᴴ * hyp (n + 1) r * g) * ℓ.map (incl n) =
        (g * ℓ.map (incl n))ᴴ * (hyp (n + 1) r * (g * ℓ.map (incl n))) := by
      simp only [conjTranspose_mul, Matrix.mul_assoc]
    rw [h1, h0, Matrix.mul_zero, Matrix.map_zero _ (map_zero _)]
  have pairing (a b : Planes r × Fin (M + N) → A) :
      coef n 0 (star (g *ᵥ (incl n ∘ a)) ⬝ᵥ (symm k (hyp n r)).map (incl n) *ᵥ
        (g *ᵥ (incl n ∘ b))) = star a ⬝ᵥ symm k ψ *ᵥ b := by
    have h1 : star (g *ᵥ (incl n ∘ a)) ⬝ᵥ (symm k (hyp n r)).map (incl n) *ᵥ
        (g *ᵥ (incl n ∘ b)) = star (incl n ∘ a) ⬝ᵥ
          (gᴴ * (symm k (hyp n r)).map (incl n) * g) *ᵥ (incl n ∘ b) := by
      rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec]
    have h2 : symm k ψ = (gᴴ * (symm k (hyp n r)).map (incl n) * g).map (coef n 0) := by
      rw [symm_hyp_map_incl, ← symm_conj, coefZero_symm]
      rfl
    rw [h1, h2]
    change coef n 0 (∑ i, star (incl n (a i)) * ∑ j, _ * incl n (b j)) =
      ∑ i, star (a i) * ∑ j, coef n 0 _ * b j
    rw [_root_.map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← incl_star, coef_incl_mul, _root_.map_sum]
    exact congrArg _ (Finset.sum_congr rfl fun j _ => coef_mul_incl _ _ _)
  have perp : ∀ x : Planes r × Fin (M + N) → A, e *ᵥ x = x → (ℓᴴ * symm k ψ) *ᵥ x = 0 →
      ℓ *ᵥ x = x := by
    intro x hex hx
    set v := g *ᵥ (incl n ∘ x) with hv
    have hvP : resLattice α N v := windowG_mem hN x
    set u := uInv α *ᵥ v with hu
    have uF (i : Fin r) : u (Sum.inr i) = 0 := by
      refine laurent_ext fun d => ?_
      rw [map_zero]
      by_cases hd : d < 0
      · exact hvP.1 _ d hd
      set f : Planes r → Λ := zMon n d • Pi.single (Sum.inl i) 1 with hf
      set a := uMat α *ᵥ f with ha
      have fF (j : Fin r) : f (Sum.inr j) = 0 := by
        rw [hf, Pi.smul_apply, Pi.single_eq_of_ne Sum.inr_ne_inl, smul_zero]
      have aF : ∀ j : Fin r, a (Sum.inr j) = 0 := preserve _ blockU f fF
      have fGE : HasDegreeGE 0 (uInv α *ᵥ a) := by
        rw [ha, uInv_mul_uMat_mulVec, hf]
        intro j c hc
        rw [Pi.smul_apply, smul_eq_mul, coef_zMon_mul]
        rcases eq_or_ne j (Sum.inl i) with rfl | hj
        · rw [Pi.single_eq_same, ← map_one (incl n), coef_incl, ite_eq_right (by omega)]
        · rw [Pi.single_eq_of_ne hj, map_zero]
      set l := resProj α N a with hl
      have hla : l = a - trGE N a := by
        rw [hl, resProj, trGE_of_hasDegreeGE fGE, uMat_mul_uInv_mulVec]
      have hlP : resLattice α N l := resProj_mem hN a
      have lF (j : Fin r) : l (Sum.inr j) = 0 := projF a aF j
      have hgl : g *ᵥ (incl n ∘ windowCoords N M l) = l := windowG_coords hM hlP
      have hℓl : ℓ *ᵥ windowCoords N M l = windowCoords N M l := by
        rw [hℓv, πfix _ (coordsF l lF), he, windowIdem_mulVec, ← hg, hgl]
      have vl : coef n 0 (star v ⬝ᵥ (symm k (hyp n r)).map (incl n) *ᵥ l) = 0 := by
        rw [← hgl, hv, pairing, ← hℓl]
        have h1 : (symm k ψ)ᴴ = sign k • symm k ψ := conjTranspose_symm _
        have h2 : star x ᵥ* (symm k ψ * ℓ) = 0 := by
          have h3 : star x ᵥ* (symm k ψ)ᴴ ᵥ* ℓ = 0 := by
            have := congrArg star hx
            rwa [star_mulVec, conjTranspose_mul, conjTranspose_conjTranspose, star_zero,
              ← vecMul_vecMul] at this
          rw [h1, vecMul_smul, smul_vecMul, vecMul_vecMul] at h3
          have h4 := congrArg (sign k • ·) h3
          simpa only [smul_smul, QuadraticQuotient.sign_mul_sign, one_smul, smul_zero] using h4
        rw [mulVec_mulVec, dotProduct_mulVec, h2, zero_dotProduct]
      have va : coef n 0 (star v ⬝ᵥ (symm k (hyp n r)).map (incl n) *ᵥ a) = 0 := by
        have e1 : a = l + trGE N a := by rw [hla, sub_add_cancel]
        rw [e1, mulVec_add, dotProduct_add, _root_.map_add, vl,
          coef_zero_pair_eq_zero hvP.2 (hasDegreeGE_trGE _ _), add_zero]
      have key : star v ⬝ᵥ (symm k (hyp n r)).map (incl n) *ᵥ a =
          star u ⬝ᵥ (symm k (hyp n r)).map (incl n) *ᵥ f := by
        rw [← uMat_mul_uInv_mulVec α v, ← hu, ha, pair_uMat]
      have col : star u ⬝ᵥ (symm k (hyp n r)).map (incl n) *ᵥ f =
          zMon n d * (star (u (Sum.inr i)) * incl n (sign k)) := by
        rw [hf, mulVec_smul, dotProduct_smul, smul_eq_mul, mulVec_single_one]
        congr 1
        change ∑ j, star (u j) * (symm k (hyp n r)).map (incl n) j (Sum.inl i) = _
        rw [Fintype.sum_sum_type, symm_hyp]
        rw [Finset.sum_eq_zero fun j _ => by
          rw [Matrix.map_apply, fromBlocks_apply₁₁, Matrix.zero_apply, map_zero, mul_zero],
          zero_add, Finset.sum_eq_single i]
        · rw [Matrix.map_apply, fromBlocks_apply₂₁, Matrix.smul_apply, one_apply_eq, zsmul_one]
        · intro j _ hj
          rw [Matrix.map_apply, fromBlocks_apply₂₁, Matrix.smul_apply, one_apply_ne hj,
            smul_zero, map_zero, mul_zero]
        · simp
      rw [key, col, coef_zMon_mul, coef_mul_incl, coef_star, zero_sub, neg_neg] at va
      have h := congrArg (fun y : A => star (y * (sign k : A))) va
      simpa only [mul_assoc, ← Int.cast_mul, QuadraticQuotient.sign_mul_sign, Int.cast_one,
        mul_one, zero_mul, star_star, star_zero] using h
    have vF (j : Fin r) : v (Sum.inr j) = 0 := by
      rw [← uMat_mul_uInv_mulVec α v, ← hu]
      exact preserve _ blockU u uF j
    have hxv : x = windowCoords N M v := by
      rw [hv, hg, ← windowIdem_mulVec, ← he, hex]
    have hπx : πF *ᵥ x = x := πfix x fun i a => by
      rw [hxv]
      exact coordsF v vF i a
    rw [hℓv, hπx, hex]
  exact projClass_eq_zero_of_lagrangian hee hns ℓℓ eℓ iso perp

theorem resClass_const {X : Matrix (Planes r) (Planes r) A} (hX : uMat α = X.map (incl n))
    {N : ℕ} (hN : MatDegreeGE (-(N : ℤ)) (uInv α))
    (h0 : N = 0) : resClass α N hN = 0 := by
  subst h0
  have hM : MatDegreeGE (-((0 : ℕ) : ℤ)) (uMat α) := by
    rw [hX, Nat.cast_zero, neg_zero]
    exact matDegreeGE_map_incl X
  set m := windowModel hN hM
  rw [← cls_eq_resClass hN m]
  have : IsEmpty (Fin (0 + 0)) := inferInstanceAs (IsEmpty (Fin 0))
  have empty : IsEmpty m.I := inferInstanceAs (IsEmpty (Planes r × Fin (0 + 0)))
  refine projClass_eq_zero_of_lagrangian (ℓ := 0) m.idem (windowModel_nonsingular hN hM)
    (Matrix.zero_mul _) (Matrix.mul_zero _) (QEquiv.of_eq ?_) fun x _ _ =>
    funext fun i => (empty.false i).elim
  rw [Matrix.mul_zero]

theorem resClass_add_bound {N : ℕ} (hN : MatDegreeGE (-(N : ℤ)) (uInv α)) (K : ℕ)
    (hNK : MatDegreeGE (-((N + K : ℕ) : ℤ)) (uInv α)) :
    resClass α (N + K) hNK = resClass α N hN := by
  have hK : MatDegreeGE (-(K : ℤ)) (uInv (1 : SU (1 : FreeAbelian (n + 1) →* ℤˣ) k r)) := by
    have e : uInv (1 : SU (1 : FreeAbelian (n + 1) →* ℤˣ) k r) =
        (1 : Matrix (Planes r) (Planes r) A).map (incl n) := by
      rw [Matrix.map_one _ (map_zero _) (map_one _)]
      change ((1 : SU _ k r).1⁻¹).val = 1
      rw [OneMemClass.coe_one, inv_one, Units.val_one]
    intro i j d hd
    rw [e]
    exact matDegreeGE_map_incl _ i j d (by omega)
  have h := resClass_mul (α := α) (β := 1) hN hK
  rw [resClass_TU (one_mem _) hK, zero_add] at h
  rw [← h]
  congr 1
  exact (mul_one α).symm

theorem resClass_indep {N N' : ℕ} (hN : MatDegreeGE (-(N : ℤ)) (uInv α))
    (hN' : MatDegreeGE (-(N' : ℤ)) (uInv α)) : resClass α N hN = resClass α N' hN' := by
  have h : MatDegreeGE (-((N + N' : ℕ) : ℤ)) (uInv α) := fun i j d hd =>
    hN i j d (by omega)
  have h' : MatDegreeGE (-((N' + N : ℕ) : ℤ)) (uInv α) := fun i j d hd =>
    hN i j d (by omega)
  rw [← resClass_add_bound hN N' h, ← resClass_add_bound hN' N h']
  congr 1
  exact Nat.add_comm _ _

variable (α) in
def resSU : EvenLGroup (1 : FreeAbelian n →* ℤˣ) k :=
  resClass α _ (exists_matDegreeGE (uInv α)).choose_spec

theorem resSU_eq {N : ℕ} (hN : MatDegreeGE (-(N : ℤ)) (uInv α)) : resSU α = resClass α N hN :=
  resClass_indep _ hN

theorem resSU_mul : resSU (α * β) = resSU β + resSU α := by
  obtain ⟨N, hN⟩ := exists_matDegreeGE (uInv α)
  obtain ⟨K, hK⟩ := exists_matDegreeGE (uInv β)
  rw [resSU_eq (matDegreeGE_uInv_mul hN hK), resClass_mul hN hK, resSU_eq hN, resSU_eq hK]

theorem resSU_TU (hτ : α ∈ TU _ k r) : resSU α = 0 :=
  resClass_TU hτ _

theorem resSU_const {X Y : Matrix (Planes r) (Planes r) A} (hX : uMat α = X.map (incl n))
    (hY : uInv α = Y.map (incl n)) : resSU α = 0 := by
  have h : MatDegreeGE (-((0 : ℕ) : ℤ)) (uInv α) := by
    rw [hY, Nat.cast_zero, neg_zero]
    exact matDegreeGE_map_incl Y
  rw [resSU_eq h]
  exact resClass_const hX h rfl

end Novikov.WallSurgery.Tori
