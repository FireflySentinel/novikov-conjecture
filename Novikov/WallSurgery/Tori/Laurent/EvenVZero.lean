module

public import Novikov.WallSurgery.Tori.Laurent.EvenV

@[expose] public section

noncomputable section

namespace Novikov.WallSurgery.Tori.EvenResidue

open _root_.Novikov.Wall
open Novikov.WallSurgery.Odd (planes simpleGL_eq_top)
open Matrix
open scoped Matrix

variable {n k r N : ℕ}

local notation "B" => LaurentCoeff n

local notation "C" => LaurentCoeff (n + 1)

local notation "W" => (1 : FreeAbelian n →* ℤˣ)

local notation "Wz" => (1 : FreeAbelian (n + 1) →* ℤˣ)

theorem isNonsingular_of_isometric {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] {a : Wall.HermitianForm Wz (k + 1) ι} {b : Wall.HermitianForm Wz (k + 1) κ}
    (h : a.IsIsometric b) (hb : b.IsNonsingular) : a.IsNonsingular := by
  obtain ⟨e, P, -, hp, -⟩ := h
  obtain ⟨G, -, hG⟩ := hb
  have e₁ : a.gram = (P.valᴴ * b.gram * P.val).submatrix e e := by
    refine Matrix.ext fun i j => ?_
    have s (i : ι) : (Pi.single i 1 : ι → C) ∘ e.symm = Pi.single (e i) 1 := by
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
  set Pu : GL κ C := P with hPu
  have star_unit : IsUnit (Pu.valᴴ) := by
    rw [← Matrix.star_eq_conjTranspose]
    exact Pu.isUnit.star
  have unit : IsUnit (Pu.valᴴ * b.gram * Pu.val) := by
    refine (star_unit.mul ?_).mul Pu.isUnit
    rw [← hG]
    exact G.isUnit
  have unit' : IsUnit a.gram := by
    rw [e₁]
    exact (isUnit_submatrix_equiv e e).2 unit
  refine ⟨unit'.unit, ?_, rfl⟩
  rw [simpleGL_eq_top]
  trivial

theorem residueForm_zero {Φ Ψ ψ κ : Matrix (Fin r) (Fin r) (LaurentCoeff (n + 1))}
    (h : IsBoundedInverse N Φ Ψ) (herm : IsHermitianLift k Φ ψ)
    (hκ : κ + sign (k + 1) • κᴴ = Ψ) (hclass : IsStableClass k (lagL Φ N) (0 : OddLGroup W k)) :
    ∃ hn : (Wall.HermitianForm.ofMatrix (w := Wz) (k + 1)
        (residueMatrix Φ Ψ κ N)).IsNonsingular,
      EvenLGroup.mk (w := Wz) (k := k + 1)
        ⟨_, (Wall.HermitianForm.ofMatrix (w := Wz) (k + 1) (residueMatrix Φ Ψ κ N)).reindex
          (Fintype.equivFin _), hn.reindex _⟩ = 0 := by
  set J := Fin r × Fin N with hJ
  obtain ⟨s, U, hU, hUc⟩ := hclass
  set Ls := lagSum (lagL Φ N) (lagG n (Fin s)) with hLs
  set Ks := lagSum (lagK Φ N) (lagF n (Fin s)) with hKs
  have iL : IsIsotropic k Ls := (isIsotropic_lagL herm N).sum isIsotropic_lagG
  have iK : IsIsotropic k Ks := (isIsotropic_lagK herm N).sum isIsotropic_lagF
  have sup : Ks ⊔ Ls = ⊤ :=
    lagSum_sup (lagK_sup_lagL h le_rfl) (by rw [lagF_sup_lagG])
  have inf (x) (hxL : x ∈ Ls) (hxK : x ∈ Ks) : x = 0 :=
    eq_zero_of_mem_of_sup iK iL sup hxK hxL
  set M := Ks.comap (mulVecLin U.1.val) with hM
  have Uinv (x : (J ⊕ Fin s) ⊕ (J ⊕ Fin s) → B) :
      U.1.val *ᵥ ((U⁻¹).1.val *ᵥ x) = x := by
    have e : U.1.val * (U⁻¹).1.val = 1 := Units.mul_inv U.1
    rw [mulVec_mulVec, e, one_mulVec]
  have iM : IsIsotropic k M := by
    refine ⟨fun x hx y hy => ?_, fun x hx => ?_⟩
    · rw [← U.2.1]
      exact iK.pairing _ hx _ hy
    · rw [← U.2.2]
      exact iK.selfInt _ hx
  have supM : M ⊔ lagF n (J ⊕ Fin s) = ⊤ := by
    refine eq_top_iff.2 fun x _ => ?_
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1
      (sup ▸ Submodule.mem_top : U.1.val *ᵥ x ∈ Ks ⊔ Ls)
    obtain ⟨y, rfl⟩ := (hU b).1 hb
    refine Submodule.mem_sup.2 ⟨x - Sum.elim y 0, ?_, Sum.elim y 0,
      (mem_lagF_iff _).2 ⟨y, rfl⟩, sub_add_cancel _ _⟩
    change U.1.val *ᵥ (x - Sum.elim y 0) ∈ Ks
    rw [mulVec_sub, ← hab, add_sub_cancel_right]
    exact ha
  have dM : ∀ x ∈ M, x ∈ lagF n (J ⊕ Fin s) → x = 0 := by
    intro x hx hxF
    obtain ⟨y, rfl⟩ := (mem_lagF_iff _).1 hxF
    have h0 : U.1.val *ᵥ Sum.elim y 0 = 0 := inf _ ((hU _).2 ⟨y, rfl⟩) hx
    have e : (U⁻¹).1.val * U.1.val = 1 := Units.inv_mul U.1
    have h' := congrArg (fun t => (U⁻¹).1.val *ᵥ t) h0
    simpa only [mulVec_mulVec, e, one_mulVec, mulVec_zero] using h'
  obtain ⟨X, χ, hχ, hMX⟩ := exists_graph iM supM dM
  set Wu := U * upperUnitary X χ hχ with hWu
  set V : PlaneUnitary n k (J ⊕ Fin s) :=
    (sigmaUnitary n k _)⁻¹ * Wu⁻¹ * sigmaUnitary n k _ with hV
  have Vclass : unitaryClass V = 0 := by
    have hw : unitaryClass Wu = 0 := by
      rw [hWu, unitaryClass_mul, ← hUc, unitaryClass_upper, add_zero]
    rw [hV, unitaryClass_mul, unitaryClass_mul, unitaryClass_inv, unitaryClass_inv, hw,
      neg_zero, add_zero, neg_add_cancel]
  have WF (y : J ⊕ Fin s → B) : Wu.1.val *ᵥ Sum.elim y 0 ∈ Ls := by
    refine (hU _).2 ⟨y, ?_⟩
    change (U.1.val * (upperUnitary X χ hχ).1.val) *ᵥ Sum.elim y 0 = _
    rw [← mulVec_mulVec, upperUnitary_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
      mulVec_zero, add_zero]
  have WG (y : J ⊕ Fin s → B) : Wu.1.val *ᵥ Sum.elim 0 y ∈ Ks := by
    have hm : (upperUnitary X χ hχ).1.val *ᵥ Sum.elim 0 y ∈ M := by
      rw [hMX]
      exact ⟨Sum.elim 0 y, (mem_lagG _).2 (Sum.elim_comp_inl _ _), rfl⟩
    change (U.1.val * (upperUnitary X χ hχ).1.val) *ᵥ Sum.elim 0 y ∈ Ks
    rw [← mulVec_mulVec]
    exact hm
  have WσV (x : (J ⊕ Fin s) ⊕ (J ⊕ Fin s) → B) :
      Wu.1.val *ᵥ ((sigmaUnitary n k _).1.val *ᵥ (V.1.val *ᵥ x)) =
        (sigmaUnitary n k _).1.val *ᵥ x := by
    have e : Wu * sigmaUnitary n k (J ⊕ Fin s) * V = sigmaUnitary n k (J ⊕ Fin s) := by
      have cancel (a b : PlaneUnitary n k (J ⊕ Fin s)) : b * a * (a⁻¹ * b⁻¹ * a) = a := by
        group
      rw [hV]
      exact cancel _ _
    have e' := congrArg (fun g : PlaneUnitary n k (J ⊕ Fin s) => g.1.val) e
    change Wu.1.val * (sigmaUnitary n k (J ⊕ Fin s)).1.val * V.1.val =
      (sigmaUnitary n k (J ⊕ Fin s)).1.val at e'
    rw [mulVec_mulVec, mulVec_mulVec, e']
  set V11 := V.1.val.toBlocks₁₁ with hV11
  set V12 := V.1.val.toBlocks₁₂ with hV12
  set V21 := V.1.val.toBlocks₂₁ with hV21
  set V22 := V.1.val.toBlocks₂₂ with hV22
  have Vblocks : V.1.val = fromBlocks V11 V12 V21 V22 := (fromBlocks_toBlocks _).symm
  have split (q c₁ c₂ : J ⊕ Fin s → B) (kv lv : (J ⊕ Fin s) ⊕ (J ⊕ Fin s) → B)
      (x : (J ⊕ Fin s) ⊕ (J ⊕ Fin s) → B) (hx : V.1.val *ᵥ x = Sum.elim c₁ c₂)
      (hk : kv ∈ Ks) (hl : lv ∈ Ls) (hs : kv + lv = (sigmaUnitary n k _).1.val *ᵥ x) :
      kv = Wu.1.val *ᵥ Sum.elim (0 : J ⊕ Fin s → B) (sign k • c₁) ∧
        lv = Wu.1.val *ᵥ Sum.elim c₂ (0 : J ⊕ Fin s → B) := by
    have h₁ := WσV x
    rw [hx, sigmaUnitary_mulVec (z := Sum.elim c₁ c₂), Sum.elim_comp_inl, Sum.elim_comp_inr]
      at h₁
    have e : (Sum.elim c₂ (sign k • c₁) : (J ⊕ Fin s) ⊕ (J ⊕ Fin s) → B) =
        Sum.elim c₂ (0 : J ⊕ Fin s → B) + Sum.elim (0 : J ⊕ Fin s → B) (sign k • c₁) := by
      rw [← Sum.elim_add_add, add_zero, zero_add]
    rw [e, mulVec_add, ← hs] at h₁
    have d : kv - Wu.1.val *ᵥ Sum.elim (0 : J ⊕ Fin s → B) (sign k • c₁) =
        Wu.1.val *ᵥ Sum.elim c₂ (0 : J ⊕ Fin s → B) - lv := by
      rw [sub_eq_sub_iff_add_eq_add, h₁, add_comm]
    have z := inf _ (d ▸ sub_mem (WF c₂) hl) (sub_mem hk (WG _))
    have z' : Wu.1.val *ᵥ Sum.elim c₂ (0 : J ⊕ Fin s → B) - lv = 0 := d ▸ z
    exact ⟨sub_eq_zero.1 z, (sub_eq_zero.1 z').symm⟩
  have pairW (a c : J ⊕ Fin s → B) :
      (planes W k (J ⊕ Fin s)).pairing (Wu.1.val *ᵥ Sum.elim (0 : J ⊕ Fin s → B) (sign k • a))
        (Wu.1.val *ᵥ Sum.elim c (0 : J ⊕ Fin s → B)) = star a ⬝ᵥ c := by
    rw [Wu.2.1, planes_pairing, Sum.elim_comp_inl, Sum.elim_comp_inr, Sum.elim_comp_inr,
      Sum.elim_comp_inl, star_zero, zero_dotProduct, zero_add, star_zsmul, smul_dotProduct,
      smul_smul, QuadraticQuotient.sign_mul_sign, one_smul]
  set Q1 : (J ⊕ Fin s → B) → (Fin r → C) := fun q => poly N (q ∘ Sum.inl) with hQ1
  set kq : (J ⊕ Fin s → B) → (J ⊕ Fin s) ⊕ (J ⊕ Fin s) → B := fun q =>
    sumVec (gamma Φ N (sign k • (Ψ *ᵥ Q1 q - tr (N : ℤ) (Ψ *ᵥ Q1 q)))) 0 with hkq
  set lq : (J ⊕ Fin s → B) → (J ⊕ Fin s) ⊕ (J ⊕ Fin s) → B := fun q =>
    sumVec (beta Φ N (sign k • tr 0 (Ψ *ᵥ Q1 q))) (Sum.elim 0 (sign k • (q ∘ Sum.inr)))
    with hlq
  set up : (J ⊕ Fin s → B) → (Fin r → C) := fun p =>
    Φ *ᵥ Q1 p - tr 0 (Φ *ᵥ Q1 p) with hup
  set kp : (J ⊕ Fin s → B) → (J ⊕ Fin s) ⊕ (J ⊕ Fin s) → B := fun p =>
    sumVec (gamma Φ N (-(Ψ *ᵥ tr 0 (Φ *ᵥ Q1 p)))) (Sum.elim (p ∘ Sum.inr) 0) with hkp
  set lp : (J ⊕ Fin s → B) → (J ⊕ Fin s) ⊕ (J ⊕ Fin s) → B := fun p =>
    sumVec (beta Φ N (tr 0 (Ψ *ᵥ up p))) 0 with hlp
  have Qge (q : J ⊕ Fin s → B) : HasDegreeGE 0 (Q1 q) := degGE_poly _ _
  have Qlt (q : J ⊕ Fin s → B) : HasDegreeLT (N : ℤ) (Q1 q) := degLT_poly _ _
  have mems (x : J ⊕ J → B) (y : Fin s ⊕ Fin s → B) :
      sumVec x y ∘ leftPlane J (Fin s) = x ∧ sumVec x y ∘ rightPlane J (Fin s) = y :=
    ⟨sumVec_left _ _, sumVec_right _ _⟩
  have zeroK : (0 : Fin s ⊕ Fin s → B) ∈ lagF n (Fin s) := zero_mem _
  have zeroL : (0 : Fin s ⊕ Fin s → B) ∈ lagG n (Fin s) := zero_mem _
  have vec (a b : (J ⊕ J → B)) (c d : Fin s ⊕ Fin s → B) :
      sumVec a c + sumVec b d = sumVec (a + b) (c + d) := by
    funext i
    rcases i with (i | i) | (i | i) <;> rfl
  have decq (q : J ⊕ Fin s → B) : kq q ∈ Ks ∧ lq q ∈ Ls ∧
      kq q + lq q = (sigmaUnitary n k _).1.val *ᵥ Sum.elim q 0 := by
    obtain ⟨hx, hy, hsum⟩ := first_split (k := k) h (Q1 q) (Qge q) (Qlt q)
    refine ⟨?_, ?_, ?_⟩
    · rw [mem_lagSum, (mems _ _).1, (mems _ _).2]
      exact ⟨⟨_, hy, rfl⟩, zeroK⟩
    · rw [mem_lagSum, (mems _ _).1, (mems _ _).2]
      exact ⟨⟨_, hx, rfl⟩, (mem_lagG _).2 (Sum.elim_comp_inl _ _)⟩
    · rw [sigmaUnitary_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, hkq, hlq]
      dsimp only
      rw [vec, hsum, zero_add, coords_poly]
      funext i
      rcases i with (i | i) | (i | i) <;> simp [sumVec]
  have decp (p : J ⊕ Fin s → B) : kp p ∈ Ks ∧ lp p ∈ Ls ∧
      kp p + lp p = (sigmaUnitary n k _).1.val *ᵥ Sum.elim 0 p := by
    obtain ⟨hx, hy, hsum⟩ := second_split h (Q1 p) (Qge p) (Qlt p)
    refine ⟨?_, ?_, ?_⟩
    · rw [mem_lagSum, (mems _ _).1, (mems _ _).2]
      exact ⟨⟨_, hy, rfl⟩, (mem_lagF _).2 (Sum.elim_comp_inr _ _)⟩
    · rw [mem_lagSum, (mems _ _).1, (mems _ _).2]
      exact ⟨⟨_, hx, rfl⟩, zeroL⟩
    · rw [sigmaUnitary_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, smul_zero, hkp, hlp]
      dsimp only
      rw [vec, hsum, add_zero, coords_poly]
      funext i
      rcases i with (i | i) | (i | i) <;> simp [sumVec]
  have Vq (q : J ⊕ Fin s → B) : V.1.val *ᵥ Sum.elim q 0 =
      Sum.elim (V11 *ᵥ q) (V21 *ᵥ q) := by
    rw [Vblocks, fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, mulVec_zero,
      mulVec_zero, add_zero, add_zero]
  have Vp (p : J ⊕ Fin s → B) : V.1.val *ᵥ Sum.elim 0 p =
      Sum.elim (V12 *ᵥ p) (V22 *ᵥ p) := by
    rw [Vblocks, fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, mulVec_zero,
      mulVec_zero, zero_add, zero_add]
  have Sq (q : J ⊕ Fin s → B) := split q (V11 *ᵥ q) (V21 *ᵥ q) (kq q) (lq q) _ (Vq q)
    (decq q).1 (decq q).2.1 (decq q).2.2
  have Sp (p : J ⊕ Fin s → B) := split p (V12 *ᵥ p) (V22 *ᵥ p) (kp p) (lp p) _ (Vp p)
    (decp p).1 (decp p).2.1 (decp p).2.2
  have mat (M : Matrix (J ⊕ Fin s) (J ⊕ Fin s) B) (N' : Matrix (J ⊕ Fin s) (J ⊕ Fin s) B)
      (q p : J ⊕ Fin s → B) : star (M *ᵥ q) ⬝ᵥ (N' *ᵥ p) = star q ⬝ᵥ (Mᴴ * N') *ᵥ p := by
    rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec]
  have pr (q p : J ⊕ Fin s → B) :
      star q ⬝ᵥ (V11ᴴ * V21) *ᵥ p = (planes W k (J ⊕ Fin s)).pairing (kq q) (lq p) := by
    rw [(Sq q).1, (Sq p).2, pairW, mat]
  have pm (q p : J ⊕ Fin s → B) :
      star q ⬝ᵥ (V11ᴴ * V22) *ᵥ p = (planes W k (J ⊕ Fin s)).pairing (kq q) (lp p) := by
    rw [(Sq q).1, (Sp p).2, pairW, mat]
  have pl (q p : J ⊕ Fin s → B) :
      star q ⬝ᵥ (V12ᴴ * V22) *ᵥ p = (planes W k (J ⊕ Fin s)).pairing (kp q) (lp p) := by
    rw [(Sp q).1, (Sp p).2, pairW, mat]
  have pz (x : J ⊕ J → B) (y : Fin s ⊕ Fin s → B) (x' : J ⊕ J → B) (y' : Fin s ⊕ Fin s → B) :
      (planes W k (J ⊕ Fin s)).pairing (sumVec x y) (sumVec x' y') =
        (planes W k J).pairing x x' + (planes W k (Fin s)).pairing y y' := by
    rw [pairing_sum, sumVec_left, sumVec_left, sumVec_right, sumVec_right]
  have zsmulG (t : ℤ) (x : Fin r → C) (Ph : Matrix (Fin r) (Fin r) C) :
      Ph *ᵥ (t • x) = t • (Ph *ᵥ x) := mulVec_smul _ _ _
  have ss : sign k * sign k = 1 := QuadraticQuotient.sign_mul_sign
  have v11 (q p : J ⊕ Fin s → B) :
      star q ⬝ᵥ (V11ᴴ * V21) *ᵥ p = -(sign (k + 1) • cpair (Q1 q) (Ψ *ᵥ Q1 p)) := by
    have zz : (planes W k (Fin s)).pairing 0 (Sum.elim 0 (sign k • (p ∘ Sum.inr))) = 0 :=
      Wall.HermitianForm.pairing_zero_left _ _
    rw [pr, hkq, hlq]
    dsimp only
    obtain ⟨hx, -, -⟩ := first_split (k := k) h (Q1 p) (Qge p) (Qlt p)
    obtain ⟨-, hy, -⟩ := first_split (k := k) h (Q1 q) (Qge q) (Qlt q)
    rw [pz, zz, add_zero, pair_gamma_beta herm h.bound hx hy, mulVec_smul, cpair_zsmul, ss,
      one_smul, value_first h herm (Q1 q) (Q1 p) (Qlt p) (Qge q)]
  have mixedval (q p : J ⊕ Fin s → B) :
      star q ⬝ᵥ (V11ᴴ * V22) *ᵥ p = cpair (Q1 q) (Ψ *ᵥ up p) := by
    have zz : (planes W k (Fin s)).pairing 0 0 = 0 := Wall.HermitianForm.pairing_zero_left _ _
    rw [pm, hkq, hlp]
    dsimp only
    obtain ⟨hx, -, -⟩ := second_split h (Q1 p) (Qge p) (Qlt p)
    obtain ⟨-, hy, -⟩ := first_split (k := k) h (Q1 q) (Qge q) (Qlt q)
    rw [pz, zz, add_zero, pair_gamma_beta herm h.bound hx hy, cpair_sign_left h herm (Q1 q)
      (up p) (degLT_sub_tr _ _) (Qge q)]
  have v22 (q p : J ⊕ Fin s → B) :
      star q ⬝ᵥ (V12ᴴ * V22) *ᵥ p = -(sign (k + 1) • cpair (up q) (Ψ *ᵥ up p)) := by
    have zz : (planes W k (Fin s)).pairing (Sum.elim (q ∘ Sum.inr) 0) 0 = 0 :=
      Wall.HermitianForm.pairing_zero_right _ _
    rw [pl, hkp, hlp]
    dsimp only
    obtain ⟨hx, -, -⟩ := second_split h (Q1 p) (Qge p) (Qlt p)
    obtain ⟨-, hy, -⟩ := second_split h (Q1 q) (Qge q) (Qlt q)
    rw [pz, zz, add_zero, pair_gamma_beta herm h.bound hx hy, value_second h herm (Q1 q) (Q1 p)
      (Qge q)]
  set lam : Matrix (J ⊕ Fin s) (J ⊕ Fin s) B := fromBlocks (lamQ κ N) 0 0 0 with hlam
  set lam1 : Matrix (J ⊕ Fin s) (J ⊕ Fin s) B := fromBlocks (lamU Φ κ N) 0 0 0 with hlam1
  set mx : Matrix (J ⊕ Fin s) (J ⊕ Fin s) B := fromBlocks (mixed Φ Ψ N) 0 0 0 with hmx
  have compq (F : (J → B) →+ (Fin r → C)) : ∀ (hF : ∀ (c : B) (p), F (c • p) = incl n c • F p),
      ∀ c p, F.comp (AddMonoidHom.mk' (fun q : J ⊕ Fin s → B => q ∘ Sum.inl)
        fun _ _ => rfl) (c • p) =
        incl n c • F.comp (AddMonoidHom.mk' (fun q : J ⊕ Fin s → B => q ∘ Sum.inl)
          fun _ _ => rfl) p := fun hF c p => hF c (p ∘ Sum.inl)
  have blockdot (M : Matrix J J B) (q p : J ⊕ Fin s → B) :
      star q ⬝ᵥ (fromBlocks M 0 0 0 : Matrix (J ⊕ Fin s) (J ⊕ Fin s) B) *ᵥ p =
        star (q ∘ Sum.inl) ⬝ᵥ M *ᵥ (p ∘ Sum.inl) := by
    rw [fromBlocks_mulVec, zero_mulVec, zero_mulVec, zero_mulVec, add_zero, add_zero,
      ← Sum.elim_comp_inl_inr (star q), sumElim_dotProduct_sumElim, dotProduct_zero, add_zero]
    rfl
  have blockH (M : Matrix J J B) : (fromBlocks M 0 0 0 : Matrix (J ⊕ Fin s) (J ⊕ Fin s) B) -
      sign k • (fromBlocks M 0 0 0)ᴴ = fromBlocks (M - sign k • Mᴴ) 0 0 0 := by
    rw [fromBlocks_conjTranspose, fromBlocks_smul, sub_eq_add_neg, fromBlocks_neg,
      fromBlocks_add]
    simp [sub_eq_add_neg]
  have hlamrel : V11ᴴ * V21 = lam - sign k • lamᴴ := by
    rw [hlam, blockH]
    refine matrix_ext_dot fun q p => ?_
    have rel := relation_of_sesq (r := r) (n := n) (k := k) (polyHom N) polyHom_smul (κ := κ) hκ
      (Matrix.of fun i j : J => (V11ᴴ * V21) (Sum.inl i) (Sum.inl j)) (fun q' p' => by
        have e := v11 (Sum.elim q' 0) (Sum.elim p' 0)
        have z : star (Sum.elim q' (0 : Fin s → B)) ⬝ᵥ
            (V11ᴴ * V21) *ᵥ Sum.elim p' 0 = star q' ⬝ᵥ
            (Matrix.of fun i j : J => (V11ᴴ * V21) (Sum.inl i) (Sum.inl j)) *ᵥ p' := by
          rw [← fromBlocks_toBlocks (V11ᴴ * V21), fromBlocks_mulVec,
            ← Sum.elim_comp_inl_inr (star (Sum.elim q' (0 : Fin s → B))),
            sumElim_dotProduct_sumElim]
          simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, mulVec_zero, add_zero]
          rw [show (star (Sum.elim q' (0 : Fin s → B))) ∘ Sum.inr = 0 from
            funext fun _ => star_zero _, zero_dotProduct, add_zero]
          rfl
        rw [← z, e]
        rfl)
    have off (q p : J ⊕ Fin s → B) : star q ⬝ᵥ (V11ᴴ * V21) *ᵥ p =
        star (q ∘ Sum.inl) ⬝ᵥ
          (Matrix.of fun i j : J => (V11ᴴ * V21) (Sum.inl i) (Sum.inl j)) *ᵥ (p ∘ Sum.inl) := by
      have e₁ := v11 q p
      have e₂ := v11 (Sum.elim (q ∘ Sum.inl) 0) (Sum.elim (p ∘ Sum.inl) 0)
      have e : ∀ q : J ⊕ Fin s → B, Q1 (Sum.elim (q ∘ Sum.inl) 0) = Q1 q := fun _ => rfl
      rw [e, e, ← e₁] at e₂
      rw [← e₂, ← fromBlocks_toBlocks (V11ᴴ * V21), fromBlocks_mulVec,
        ← Sum.elim_comp_inl_inr (star (Sum.elim (q ∘ Sum.inl) (0 : Fin s → B))),
        sumElim_dotProduct_sumElim]
      simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, mulVec_zero, add_zero]
      rw [show (star (Sum.elim (q ∘ Sum.inl) (0 : Fin s → B))) ∘ Sum.inr = 0 from
        funext fun _ => star_zero _, zero_dotProduct, add_zero]
      rfl
    rw [off, blockdot, rel]
    rfl
  have hlam1rel : V12ᴴ * V22 = lam1 - sign k • lam1ᴴ := by
    rw [hlam1, blockH]
    refine matrix_ext_dot fun q p => ?_
    have rel := relation_of_sesq (r := r) (n := n) (k := k) (lowHom Φ N) (lowHom_smul Φ) (κ := κ)
      hκ (Matrix.of fun i j : J => (V12ᴴ * V22) (Sum.inl i) (Sum.inl j)) (fun q' p' => by
        have e := v22 (Sum.elim q' 0) (Sum.elim p' 0)
        have z : star (Sum.elim q' (0 : Fin s → B)) ⬝ᵥ
            (V12ᴴ * V22) *ᵥ Sum.elim p' 0 = star q' ⬝ᵥ
            (Matrix.of fun i j : J => (V12ᴴ * V22) (Sum.inl i) (Sum.inl j)) *ᵥ p' := by
          rw [← fromBlocks_toBlocks (V12ᴴ * V22), fromBlocks_mulVec,
            ← Sum.elim_comp_inl_inr (star (Sum.elim q' (0 : Fin s → B))),
            sumElim_dotProduct_sumElim]
          simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, mulVec_zero, add_zero]
          rw [show (star (Sum.elim q' (0 : Fin s → B))) ∘ Sum.inr = 0 from
            funext fun _ => star_zero _, zero_dotProduct, add_zero]
          rfl
        rw [← z, e]
        rfl)
    have off (q p : J ⊕ Fin s → B) : star q ⬝ᵥ (V12ᴴ * V22) *ᵥ p =
        star (q ∘ Sum.inl) ⬝ᵥ
          (Matrix.of fun i j : J => (V12ᴴ * V22) (Sum.inl i) (Sum.inl j)) *ᵥ (p ∘ Sum.inl) := by
      have e₁ := v22 q p
      have e₂ := v22 (Sum.elim (q ∘ Sum.inl) 0) (Sum.elim (p ∘ Sum.inl) 0)
      have e : ∀ q : J ⊕ Fin s → B, up (Sum.elim (q ∘ Sum.inl) 0) = up q := fun _ => rfl
      rw [e, e, ← e₁] at e₂
      rw [← e₂, ← fromBlocks_toBlocks (V12ᴴ * V22), fromBlocks_mulVec,
        ← Sum.elim_comp_inl_inr (star (Sum.elim (q ∘ Sum.inl) (0 : Fin s → B))),
        sumElim_dotProduct_sumElim]
      simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, mulVec_zero, add_zero]
      rw [show (star (Sum.elim (q ∘ Sum.inl) (0 : Fin s → B))) ∘ Sum.inr = 0 from
        funext fun _ => star_zero _, zero_dotProduct, add_zero]
      rfl
    rw [off, blockdot, rel]
    rfl
  have hmixed : V11ᴴ * V22 = mx := by
    refine matrix_ext_dot fun q p => ?_
    have Ψup : ∀ (c : B) (p : J → B), mulHom Ψ (lowHom Φ N) (c • p) =
        incl n c • mulHom Ψ (lowHom Φ N) p := mulHom_smul _ _ (lowHom_smul Φ)
    rw [mixedval, hmx, blockdot, mixed, dot_sesq (polyHom N) (mulHom Ψ (lowHom Φ N))
      polyHom_smul Ψup]
    rfl
  have m0 : J ⊕ Fin s ≃ Fin (Fintype.card (J ⊕ Fin s)) := Fintype.equivFin _
  set e := Fintype.equivFin (J ⊕ Fin s) with he
  set m := Fintype.card (J ⊕ Fin s) with hm
  set V' := suOf e V with hV'
  have V'class : OddLGroup.mk V' = 0 := by
    rw [hV', ← unitaryClass_eq e]
    exact Vclass
  have V'val : V'.1.val = V.1.val.submatrix (e.sumCongr e).symm (e.sumCongr e).symm :=
    val_reindexGL (e.sumCongr e) V.1
  have b11 : V'.1.val.toBlocks₁₁ = V11.submatrix e.symm e.symm := by rw [V'val]; rfl
  have b12 : V'.1.val.toBlocks₁₂ = V12.submatrix e.symm e.symm := by rw [V'val]; rfl
  have b21 : V'.1.val.toBlocks₂₁ = V21.submatrix e.symm e.symm := by rw [V'val]; rfl
  have b22 : V'.1.val.toBlocks₂₂ = V22.submatrix e.symm e.symm := by rw [V'val]; rfl
  have c1 : (V'.1.val.toBlocks₁₁)ᴴ * V'.1.val.toBlocks₂₁ =
      lam.submatrix e.symm e.symm - sign k • (lam.submatrix e.symm e.symm)ᴴ := by
    rw [b11, b21, conjTranspose_submatrix, submatrix_mul_equiv, hlamrel, conjTranspose_submatrix]
    rfl
  have c2 : (V'.1.val.toBlocks₁₂)ᴴ * V'.1.val.toBlocks₂₂ =
      lam1.submatrix e.symm e.symm - sign k • (lam1.submatrix e.symm e.symm)ᴴ := by
    rw [b12, b22, conjTranspose_submatrix, submatrix_mul_equiv, hlam1rel,
      conjTranspose_submatrix]
    rfl
  have zero := bbar_eq_zero V' V'class _ _ c1 c2
  set bm := bbarMatrix V' (lam.submatrix e.symm e.symm) (lam1.submatrix e.symm e.symm) with hbm
  set H : Matrix (Fin s ⊕ Fin s) (Fin s ⊕ Fin s) C := fromBlocks 0 (-1) 0 0 with hH
  set Θ := residueMatrix Φ Ψ κ N with hΘ
  set f : (J ⊕ J) ⊕ (Fin s ⊕ Fin s) ≃ Fin m ⊕ Fin m :=
    (Equiv.sumSumSumComm J J (Fin s) (Fin s)).trans (e.sumCongr e) with hf
  have shape : (Wall.HermitianForm.ofMatrix (w := Wz) (k + 1) bm).reindex f.symm =
      (Wall.HermitianForm.ofMatrix (w := Wz) (k + 1) Θ).sum
        (Wall.HermitianForm.ofMatrix (w := Wz) (k + 1) H) := by
    rw [Wall.HermitianForm.ofMatrix_sum, Wall.HermitianForm.ofMatrix_reindex, Equiv.symm_symm]
    refine congrArg _ (Matrix.ext fun x y => ?_)
    have mxval : (V'.1.val.toBlocks₁₁)ᴴ * V'.1.val.toBlocks₂₂ = mx.submatrix e.symm e.symm := by
      rw [b11, b22, conjTranspose_submatrix, submatrix_mul_equiv, hmixed]
    have val : bm = (fromBlocks (lam.map (incl n)) ((1 - zMon n 1) • mx.map (incl n) - 1) 0
        (((1 - zMon n 1) * (1 - zMon n (-1))) • lam1.map (incl n))).submatrix
          (e.sumCongr e).symm (e.sumCongr e).symm := by
      rw [hbm, bbarMatrix, mxval]
      refine Matrix.ext fun a b => ?_
      rcases a with a | a <;> rcases b with b | b
      · rfl
      · change (1 - zMon n 1) * incl n (mx (e.symm a) (e.symm b)) -
            (1 : Matrix (Fin m) (Fin m) C) a b =
          (1 - zMon n 1) * incl n (mx (e.symm a) (e.symm b)) -
            (1 : Matrix (J ⊕ Fin s) (J ⊕ Fin s) C) (e.symm a) (e.symm b)
        rw [one_apply, one_apply]
        simp only [e.symm.injective.eq_iff]
      · rfl
      · rfl
    rw [val]
    simp only [submatrix_apply, hf, Equiv.trans_apply]
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, hΘ, residueMatrix, hH, hlam, hlam1, hmx]
    rcases x with (x | x) | (x | x) <;> rcases y with (y | y) | (y | y) <;>
      simp [Equiv.sumSumSumComm, one_apply]
  have nbm := bbar_isNonsingular V' _ _ c1 c2
  have iso : ((Wall.HermitianForm.ofMatrix (w := Wz) (k + 1) Θ).sum
      (Wall.HermitianForm.ofMatrix (w := Wz) (k + 1) H)).IsIsometric
      (Wall.HermitianForm.ofMatrix (w := Wz) (k + 1) bm) := by
    rw [← shape]
    exact (Wall.HermitianForm.isIsometric_reindex _ _).symm
  have nsum := isNonsingular_of_isometric iso nbm
  have hHiso : (Wall.HermitianForm.ofMatrix (w := Wz) (k + 1) H).IsIsometric
      (Wall.HermitianForm.hyperbolic Wz (k + 1) s) := by
    have e₁ : Wall.HermitianForm.ofMatrix (w := Wz) (k + 1) H =
        (Wall.HermitianForm.hyperbolic Wz (k + 1) s).comp
          (blockGL (1 : GL (Fin s) (OrientedGroupRing Wz)) (diagonalSignGL fun _ => -1)).val := by
      have hm : (diagonalSignGL (fun _ => -1) : GL (Fin s) (OrientedGroupRing Wz)).val = -1 := by
        change diagonal _ = _
        rw [← diagonal_one, diagonal_neg]
        simp
      rw [Wall.HermitianForm.hyperbolic, Wall.HermitianForm.ofMatrix_comp, val_blockGL, hm,
        fromBlocks_conjTranspose, fromBlocks_multiply, fromBlocks_multiply, hH]
      congr 1
      simp
    rw [e₁]
    exact Wall.HermitianForm.isIsometric_comp _ (by rw [simpleGL_eq_top]; trivial)
  have nΘ : (Wall.HermitianForm.ofMatrix (w := Wz) (k + 1) Θ).IsNonsingular := by
    obtain ⟨G, -, hG⟩ := nsum
    rw [Wall.HermitianForm.gram_sum] at hG
    set g := (Wall.HermitianForm.ofMatrix (w := Wz) (k + 1) Θ).gram with hg
    set h' := (Wall.HermitianForm.ofMatrix (w := Wz) (k + 1) H).gram with hh'
    have m₁ := G.mul_inv
    have m₂ := G.inv_mul
    rw [hG] at m₁ m₂
    set I := G⁻¹.val with hI
    rw [← fromBlocks_toBlocks I, fromBlocks_multiply, ← fromBlocks_one] at m₁ m₂
    have r₁ := congrArg toBlocks₁₁ m₁
    have r₂ := congrArg toBlocks₁₁ m₂
    simp only [toBlocks_fromBlocks₁₁, Matrix.zero_mul, Matrix.mul_zero, add_zero] at r₁ r₂
    refine ⟨⟨g, I.toBlocks₁₁, r₁, r₂⟩, ?_, rfl⟩
    rw [simpleGL_eq_top]
    trivial
  refine ⟨nΘ, Eq.trans (EvenLGroup.mk_eq_mk ?_) zero⟩
  refine ⟨s, 0, ?_⟩
  have h₁ : ((Wall.HermitianForm.ofMatrix (w := Wz) (k + 1) Θ).reindex
      (Fintype.equivFin ((J ⊕ J)))).sum (Wall.HermitianForm.hyperbolic Wz (k + 1) s)
      |>.IsIsometric ((Wall.HermitianForm.ofMatrix (w := Wz) (k + 1) bm).reindex
        finSumFinEquiv) := by
    refine ((Wall.HermitianForm.isIsometric_reindex _ _).symm.sum hHiso.symm).trans ?_
    exact iso.trans (Wall.HermitianForm.isIsometric_reindex _ _)
  exact h₁.trans (Wall.HermitianForm.isIsometric_sum_of_isEmpty _ _)

end Novikov.WallSurgery.Tori.EvenResidue
