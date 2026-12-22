module

public import Novikov.WallSurgery.Tori.Laurent.EvenMap

@[expose] public section

noncomputable section

namespace Novikov.WallSurgery.Tori.EvenResidue

open _root_.Novikov.Wall
open Matrix
open scoped Matrix

variable {n k : ℕ} {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

local notation "A" => LaurentCoeff n

local notation "R" => LaurentCoeff (n + 1)

local notation "W" => (1 : FreeAbelian n →* ℤˣ)

local notation "Wz" => (1 : FreeAbelian (n + 1) →* ℤˣ)

omit [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] in
theorem bounded_map (M : Matrix ι κ A) : Bounded 0 (M.map (incl n)) := by
  intro i j d hd
  rw [map_apply, coef_incl] at hd
  split_ifs at hd with h
  · omega
  · exact absurd rfl hd

theorem isEvenMatrix_gram {a : Wall.HermitianForm Wz (k + 1) ι} (ha : a.IsNonsingular) :
    IsEvenMatrix k a.gram := by
  obtain ⟨ψ, hψ⟩ := a.exists_ofMatrix
  obtain ⟨P, -, hP⟩ := ha
  refine ⟨⟨ψ, ⟨?_⟩⟩, (P⁻¹).val, ?_, ?_⟩
  · conv_lhs => rw [hψ]
    exact Wall.HermitianForm.gram_ofMatrix ψ
  · rw [← hP]
    exact P.mul_inv
  · rw [← hP]
    exact P.inv_mul

theorem residue_isometric {a : Wall.HermitianForm Wz (k + 1) ι} {b : Wall.HermitianForm Wz (k + 1) κ}
    (h : a.IsIsometric b) (hb : IsEvenMatrix k b.gram) {θ : OddLGroup W k}
    (hθ : Residue k b.gram θ) : Residue k a.gram θ := by
  obtain ⟨e, P, -, hp, -⟩ := h
  have e₁ : a.gram = ((P.valᴴ * b.gram * P.val).submatrix e e) := by
    refine Matrix.ext fun i j => ?_
    have s (i : ι) : (Pi.single i 1 : ι → LaurentCoeff (n + 1)) ∘ e.symm = Pi.single (e i) 1 := by
      funext q
      rw [Function.comp_apply, Pi.single_apply, Pi.single_apply]
      exact if_congr e.symm_apply_eq rfl rfl
    change a.pairing (Pi.single i 1) (Pi.single j 1) = (P.valᴴ * b.gram * P.val) (e i) (e j)
    have h₂ := hp (Pi.single i 1) (Pi.single j 1)
    rw [s, s, b.pairing_eq_dotProduct] at h₂
    refine h₂.symm.trans ?_
    change star (P.val *ᵥ Pi.single (e i) 1) ⬝ᵥ b.gram *ᵥ (P.val *ᵥ Pi.single (e j) 1) = _
    rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, ← Pi.single_star,
      star_one, single_one_dotProduct, mulVec_single_one, col_apply]
  have h₃ := hθ.change hb (P := P.val) (Q := (P⁻¹).val) P.mul_inv P.inv_mul
  have h₄ := h₃.submatrix e.symm
  rw [Equiv.symm_symm, ← e₁] at h₄
  exact h₄

theorem isEvenMatrix_hyperbolic (r : ℕ) :
    IsEvenMatrix k (Wall.HermitianForm.hyperbolic Wz (k + 1) r).gram ∧
      Residue k (Wall.HermitianForm.hyperbolic Wz (k + 1) r).gram (0 : OddLGroup W k) := by
  set Φ := (Wall.HermitianForm.hyperbolic Wz (k + 1) r).gram with hΦ
  set ψ : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) (LaurentCoeff (n + 1)) :=
    fromBlocks 0 1 0 0 with hψ
  have lift : IsHermitianLift k Φ ψ := ⟨Wall.HermitianForm.gram_ofMatrix (w := Wz) ψ⟩
  have val : Φ = fromBlocks 0 1 (sign (k + 1) • 1) 0 := by
    rw [lift.eq, hψ, fromBlocks_conjTranspose, fromBlocks_smul, fromBlocks_add]
    simp
  set Ψ : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) (LaurentCoeff (n + 1)) :=
    fromBlocks 0 (sign (k + 1) • 1) 1 0 with hΨ
  have inv₁ : Φ * Ψ = 1 := by
    rw [val, hΨ, fromBlocks_multiply]
    simp [← Int.cast_mul, QuadraticQuotient.sign_mul_sign]
  have inv₂ : Ψ * Φ = 1 := by
    rw [val, hΨ, fromBlocks_multiply]
    simp [← Int.cast_mul, QuadraticQuotient.sign_mul_sign]
  have m₁ : Φ = (fromBlocks 0 1 (sign (k + 1) • 1) 0 :
      Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) A).map (incl n) := by
    rw [val]
    refine Matrix.ext fun i j => ?_
    rcases i with i | i <;> rcases j with j | j <;>
      simp [← Matrix.diagonal_intCast, diagonal_apply, one_apply, apply_ite (incl n)]
  have m₂ : Ψ = (fromBlocks 0 (sign (k + 1) • 1) 1 0 :
      Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) A).map (incl n) := by
    rw [hΨ]
    refine Matrix.ext fun i j => ?_
    rcases i with i | i <;> rcases j with j | j <;>
      simp [← Matrix.diagonal_intCast, diagonal_apply, one_apply, apply_ite (incl n)]
  have bounded : IsBoundedInverse 0 Φ Ψ :=
    ⟨inv₁, inv₂, m₁ ▸ bounded_map _, m₂ ▸ bounded_map _⟩
  exact ⟨⟨⟨ψ, lift⟩, Ψ, inv₁, inv₂⟩, residue_of_constant lift bounded⟩

theorem IsEvenMatrix.fromBlocks {Φ : Matrix ι ι R} {Φ' : Matrix κ κ R}
    (h : IsEvenMatrix k Φ) (h' : IsEvenMatrix k Φ') :
    IsEvenMatrix k (Matrix.fromBlocks Φ 0 0 Φ') := by
  obtain ⟨ψ, hψ⟩ := h.lift
  obtain ⟨ψ', hψ'⟩ := h'.lift
  obtain ⟨Ψ, h₁, h₂⟩ := h.inverse
  obtain ⟨Ψ', h₁', h₂'⟩ := h'.inverse
  refine ⟨⟨Matrix.fromBlocks ψ 0 0 ψ', ⟨?_⟩⟩, Matrix.fromBlocks Ψ 0 0 Ψ', ?_, ?_⟩
  · rw [hψ.eq, hψ'.eq, fromBlocks_conjTranspose, fromBlocks_smul, fromBlocks_add]
    simp
  · rw [fromBlocks_multiply]
    simp [h₁, h₁', fromBlocks_one]
  · rw [fromBlocks_multiply]
    simp [h₂, h₂', fromBlocks_one]

def evenResidueFun (a : SimpleHermitianForm Wz (k + 1)) : OddLGroup W k :=
  (exists_residue (isEvenMatrix_gram a.isNonsingular)).choose

theorem residue_evenResidueFun (a : SimpleHermitianForm Wz (k + 1)) :
    Residue k a.form.gram (evenResidueFun a) :=
  (exists_residue (isEvenMatrix_gram a.isNonsingular)).choose_spec

theorem residue_stabilized (a : SimpleHermitianForm Wz (k + 1)) (r : ℕ) :
    IsEvenMatrix k (a.form.sum (Wall.HermitianForm.hyperbolic Wz (k + 1) r)).gram ∧
      Residue k (a.form.sum (Wall.HermitianForm.hyperbolic Wz (k + 1) r)).gram (evenResidueFun a) := by
  obtain ⟨h₁, h₂⟩ := isEvenMatrix_hyperbolic (n := n) (k := k) r
  rw [Wall.HermitianForm.gram_sum]
  refine ⟨(isEvenMatrix_gram a.isNonsingular).fromBlocks h₁, ?_⟩
  have h := (residue_evenResidueFun a).fromBlocks h₂
  rwa [add_zero] at h

theorem evenResidueFun_congr {a b : SimpleHermitianForm Wz (k + 1)}
    (h : IsStablyIsometric a b) : evenResidueFun a = evenResidueFun b := by
  obtain ⟨r, s, h⟩ := h
  obtain ⟨-, ha⟩ := residue_stabilized a r
  obtain ⟨hb, hb'⟩ := residue_stabilized b s
  exact ha.unique (residue_isometric h hb hb')

def residueEven (n k : ℕ) :
    EvenLGroup (1 : FreeAbelian (n + 1) →* ℤˣ) (k + 1) →+
      OddLGroup (1 : FreeAbelian n →* ℤˣ) k :=
  AddMonoidHom.mk' (Quot.lift evenResidueFun fun _ _ h => evenResidueFun_congr h) fun x y => by
    induction x using Quot.ind with | _ a =>
    induction y using Quot.ind with | _ b =>
    change evenResidueFun (a.add b) = evenResidueFun a + evenResidueFun b
    have h₁ := (isEvenMatrix_gram a.isNonsingular).fromBlocks (isEvenMatrix_gram b.isNonsingular)
    have h₂ := (residue_evenResidueFun a).fromBlocks (residue_evenResidueFun b)
    rw [← Wall.HermitianForm.gram_sum] at h₁ h₂
    have iso : (a.add b).form.IsIsometric (a.form.sum b.form) :=
      (Wall.HermitianForm.isIsometric_reindex _ finSumFinEquiv).symm
    exact (residue_evenResidueFun (a.add b)).unique (residue_isometric iso h₁ h₂)

section Transfer

variable (l : Fin (n + 1) → ℕ) (hl : ∀ i, l i ≠ 0)

def cosetSplit : Fin (l (Fin.last n)) × Fin (∏ i, Fin.init l i) ≃ Fin (∏ i, l i) :=
  ((Equiv.refl _).prodCongr finPiFinEquiv.symm).trans
    ((Fin.snocEquiv fun i => Fin (l i)).trans finPiFinEquiv)

theorem coef_transfer (a : R) (j : ℤ) (s : Fin (l (Fin.last n)))
    (u : Fin (∏ i, Fin.init l i)) :
    coef n j (transferRingHom l hl a (cosetSplit l (s, u)) (zeroCoset l hl)) =
      transferRingHom (Fin.init l) (fun i => hl i.castSucc)
        (coef n (j * l (Fin.last n) + (s : ℕ)) a) u
        (zeroCoset (Fin.init l) fun i => hl i.castSucc) := by
  obtain ⟨u, rfl⟩ := finPiFinEquiv.surjective u
  let v : (i : Fin n) → Fin (l i.castSucc) := u
  have e : cosetSplit l (s, finPiFinEquiv u) =
      finPiFinEquiv (Fin.snoc (α := fun i => Fin (l i)) v s) :=
    congrArg finPiFinEquiv (congrArg (fun w => (Fin.snocEquiv fun i => Fin (l i)) (s, w))
      (finPiFinEquiv.symm_apply_apply u))
  rw [e]
  refine OrientedGroupRing.toGroupRing.injective (MonoidAlgebra.ext (Finsupp.ext fun h => ?_))
  obtain ⟨h, rfl⟩ := Multiplicative.ofAdd.surjective h
  refine (coeff_coef _ _ _).trans ((coeff_transferRingHom l hl _ _ _).trans ?_)
  refine Eq.trans ?_ (coeff_transferRingHom (Fin.init l) (fun i => hl i.castSucc) _ _ _).symm
  refine Eq.trans ?_ (coeff_coef _ _ _).symm
  refine congrArg _ (congrArg Multiplicative.ofAdd (funext fun i => ?_))
  induction i using Fin.lastCases with
  | last =>
    have h₁ : Fin.snoc (α := fun i => Fin (l i)) v s (Fin.last n) = s :=
      Fin.snoc_last (α := fun i => Fin (l i)) s v
    rw [h₁]
    simp only [Fin.snoc_last, toAdd_ofAdd]
    ring
  | cast i =>
    have h₁ : Fin.snoc (α := fun i => Fin (l i)) v s i.castSucc = v i :=
      Fin.snoc_castSucc (α := fun i => Fin (l i)) s v i
    rw [h₁]
    simp only [Fin.snoc_castSucc, toAdd_ofAdd]
    rfl

def levelIndex (ι : Type) (N : ℕ) :
    (ι × Fin (N * l (Fin.last n))) × Fin (∏ i, Fin.init l i) ≃ (ι × Fin (∏ i, l i)) × Fin N where
  toFun q := ((q.1.1, cosetSplit l ((finProdFinEquiv.symm q.1.2).2, q.2)),
    (finProdFinEquiv.symm q.1.2).1)
  invFun q := ((q.1.1, finProdFinEquiv (q.2, ((cosetSplit l).symm q.1.2).1)),
    ((cosetSplit l).symm q.1.2).2)
  left_inv q := by
    simp only [Equiv.symm_apply_apply, Prod.mk.eta, Equiv.apply_symm_apply]
  right_inv q := by
    simp only [Equiv.symm_apply_apply, Prod.mk.eta, Equiv.apply_symm_apply]

include hl in
omit [Fintype ι] [DecidableEq ι] in
theorem deg_transfer (x : ι → R) (N : ℕ) :
    (HasDegreeGE 0 (tau (transferRep l hl) (zeroCoset l hl) x) ↔ HasDegreeGE 0 x) ∧
      (HasDegreeLT (N : ℤ) (tau (transferRep l hl) (zeroCoset l hl) x) ↔
        HasDegreeLT ((N * l (Fin.last n) : ℕ) : ℤ) x) := by
  set ℓ := l (Fin.last n) with hℓ
  have pos : (0 : ℤ) < ℓ := by
    have := hl (Fin.last n)
    omega
  have key (i : ι) (j : ℤ) (s : Fin ℓ) (u : Fin (∏ i, Fin.init l i)) :
      coef n j (tau (transferRep l hl) (zeroCoset l hl) x (i, cosetSplit l (s, u))) =
        transferRingHom (Fin.init l) (fun i => hl i.castSucc) (coef n (j * ℓ + (s : ℕ)) (x i)) u
          (zeroCoset (Fin.init l) fun i => hl i.castSucc) :=
    coef_transfer l hl (x i) j s u
  have zero (i : ι) (d : ℤ) (h : ∀ u, coef n (d / ℓ) (tau (transferRep l hl) (zeroCoset l hl) x
      (i, cosetSplit l (⟨(d % ℓ).toNat, by
        have := Int.emod_lt_of_pos d pos
        omega⟩, u))) = 0) : coef n d (x i) = 0 := by
    refine eq_zero_of_transferRingHom (Fin.init l) (fun i => hl i.castSucc) _ fun u => ?_
    have h' := h u
    rw [key] at h'
    have e : d / (ℓ : ℤ) * ℓ + (((d % ℓ).toNat : ℕ) : ℤ) = d := by
      rw [Int.toNat_of_nonneg (Int.emod_nonneg _ pos.ne'), mul_comm]
      exact Int.mul_ediv_add_emod d ℓ
    rwa [e] at h'
  refine ⟨⟨fun h i d hd => zero i d fun u => h _ _ (Int.ediv_neg_of_neg_of_pos hd pos),
      fun h q j hj => ?_⟩,
    ⟨fun h i d hd => zero i d fun u => h _ _ ?_, fun h q j hj => ?_⟩⟩
  · obtain ⟨i, v⟩ := q
    obtain ⟨⟨s, u⟩, rfl⟩ := (cosetSplit l).surjective v
    have neg : j * ℓ + (s : ℕ) < 0 := by
      have := s.isLt
      nlinarith
    rw [key, h i _ neg, map_zero]
    rfl
  · refine (Int.le_ediv_iff_mul_le pos).2 ?_
    push_cast at hd
    exact hd
  · obtain ⟨i, v⟩ := q
    obtain ⟨⟨s, u⟩, rfl⟩ := (cosetSplit l).surjective v
    have big : ((N * ℓ : ℕ) : ℤ) ≤ j * ℓ + (s : ℕ) := by
      push_cast
      nlinarith
    rw [key, h i _ big, map_zero]
    rfl

omit [DecidableEq ι] in
theorem lagL_transfer (Φ : Matrix ι ι R) (N : ℕ) :
    lagL ((transferRep l hl).mat Φ) N =
      lagReindex (levelIndex l ι N) (rescale (Fin.init l) (fun i => hl i.castSucc)
        (lagL Φ (N * l (Fin.last n)))) := by
  set T := tau (κ := ι) (transferRep l hl) (zeroCoset l hl) with hT
  have mv (x : ι → R) : (transferRep l hl).mat Φ *ᵥ T x = T (Φ *ᵥ x) :=
    mat_mulVec_tau _ _ _ _
  have inL (x : ι → R) : InL ((transferRep l hl).mat Φ) N (T x) ↔
      InL Φ (N * l (Fin.last n)) x := by
    constructor
    · intro h
      refine ⟨(deg_transfer l hl x N).1.1 h.ge, (deg_transfer l hl _ N).2.1 ?_⟩
      rw [← hT, ← mv]
      exact h.lt
    · intro h
      refine ⟨(deg_transfer l hl x N).1.2 h.ge, ?_⟩
      rw [mv]
      exact (deg_transfer l hl _ N).2.2 h.lt
  have coords_transfer (x : ι → R) :
      coords N (T x) ∘ levelIndex l ι N =
        tau (transferRep (Fin.init l) fun i => hl i.castSucc)
          (zeroCoset (Fin.init l) fun i => hl i.castSucc) (coords (N * l (Fin.last n)) x) := by
    funext q
    obtain ⟨⟨i, t⟩, u⟩ := q
    obtain ⟨⟨m, s⟩, rfl⟩ := finProdFinEquiv.surjective t
    change coef n ((finProdFinEquiv.symm (finProdFinEquiv (m, s))).1 : ℕ)
        (T x (i, cosetSplit l ((finProdFinEquiv.symm (finProdFinEquiv (m, s))).2, u))) = _
    rw [Equiv.symm_apply_apply]
    refine (coef_transfer l hl (x i) _ s u).trans ?_
    have e : ((m : ℕ) : ℤ) * l (Fin.last n) + (s : ℕ) = ((finProdFinEquiv (m, s) : ℕ) : ℤ) := by
      change _ = (((s : ℕ) + l (Fin.last n) * (m : ℕ) : ℕ) : ℤ)
      push_cast
      ring
    rw [e]
    rfl
  set f := levelIndex l ι N with hf
  have beta_transfer (x : ι → R) : beta ((transferRep l hl).mat Φ) N (T x) ∘ f.sumCongr f =
      Sum.elim
        (tau (transferRep (Fin.init l) fun i => hl i.castSucc)
          (zeroCoset (Fin.init l) fun i => hl i.castSucc)
          (beta Φ (N * l (Fin.last n)) x ∘ Sum.inl))
        (tau (transferRep (Fin.init l) fun i => hl i.castSucc)
          (zeroCoset (Fin.init l) fun i => hl i.castSucc)
          (beta Φ (N * l (Fin.last n)) x ∘ Sum.inr)) := by
    funext q
    rcases q with q | q
    · exact congrFun (coords_transfer x) q
    · change coords N ((transferRep l hl).mat Φ *ᵥ T x) (f q) = _
      rw [mv]
      exact congrFun (coords_transfer (Φ *ᵥ x)) q
  ext v
  rw [mem_lagReindex]
  change _ ↔ ∃ w ∈ lagL Φ (N * l (Fin.last n)), v ∘ f.sumCongr f = Sum.elim
    (tau (transferRep (Fin.init l) fun i => hl i.castSucc)
      (zeroCoset (Fin.init l) fun i => hl i.castSucc) (w ∘ Sum.inl))
    (tau (transferRep (Fin.init l) fun i => hl i.castSucc)
      (zeroCoset (Fin.init l) fun i => hl i.castSucc) (w ∘ Sum.inr))
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨x, rfl⟩ : ∃ x, T x = y := tau_surjective l hl y
    exact ⟨_, ⟨x, (inL x).1 hy, rfl⟩, beta_transfer x⟩
  · rintro ⟨w, ⟨x, hx, rfl⟩, h⟩
    refine ⟨T x, (inL x).2 hx, (f.sumCongr f).surjective.injective_comp_right ?_⟩
    exact h.trans (beta_transfer x).symm

theorem Residue.transfer {Φ : Matrix ι ι R} {θ : OddLGroup W k} (h : Residue k Φ θ) :
    Residue k ((transferRep l hl).mat Φ)
      ((transferRep (Fin.init l) fun i => hl i.castSucc).oddMap k θ) := by
  obtain ⟨N₀, hN₀⟩ := h
  refine ⟨N₀, fun N hN => ?_⟩
  rw [lagL_transfer]
  have le : N₀ ≤ N * l (Fin.last n) :=
    hN.trans (Nat.le_mul_of_pos_right N (Nat.pos_of_ne_zero (hl _)))
  exact (isStableClass_rescale (Fin.init l) (fun i => hl i.castSucc) (hN₀ _ le)).reindex _

theorem residueEven_transfer
    (c : EvenLGroup (1 : FreeAbelian (n + 1) →* ℤˣ) (k + 1)) :
    residueEven n k ((transferRep l hl).evenMap (k + 1) c) =
      (transferRep (Fin.init l) fun i => hl i.castSucc).oddMap k (residueEven n k c) := by
  induction c using Quot.ind with | _ a =>
  change evenResidueFun ((transferRep l hl).simple a) =
    (transferRep (Fin.init l) fun i => hl i.castSucc).oddMap k (evenResidueFun a)
  set ρ := transferRep l hl with hρ
  have gram : (ρ.form a.form).gram = ρ.mat a.form.gram := by
    obtain ⟨ψ, hψ⟩ := a.form.exists_ofMatrix
    rw [hψ, MatrixRep.form_ofMatrix, Wall.HermitianForm.gram_ofMatrix,
      Wall.HermitianForm.gram_ofMatrix, MatrixRep.mat_add, MatrixRep.mat_zsmul,
      MatrixRep.mat_conjTranspose]
  have h₁ := (residue_evenResidueFun a).transfer l hl
  rw [← hρ, ← gram] at h₁
  have h₂ : IsEvenMatrix k (ρ.form a.form).gram :=
    isEvenMatrix_gram (ρ.form_isNonsingular a.isNonsingular)
  exact (residue_evenResidueFun (ρ.simple a)).unique
    (residue_isometric (ρ.isIsometric_simple a).symm h₂ h₁)

end Transfer

end Novikov.WallSurgery.Tori.EvenResidue
