module

public import Novikov.WallSurgery.Tori.Laurent.EvenExactData
public import Novikov.WallSurgery.Tori.Laurent.Odd

@[expose] public section

noncomputable section

namespace Novikov.WallSurgery.Tori.EvenResidue

open _root_.Novikov.Wall
open Matrix
open scoped Matrix

variable {n k r N : ℕ}

local notation "C" => LaurentCoeff (n + 1)

local notation "D" => LaurentCoeff (n + 2)

structure ParamData (k r N : ℕ) (Φ Ψ κ : Matrix (Fin r) (Fin r) (LaurentCoeff (n + 2)))
    (U : SU (1 : FreeAbelian (n + 2) →* ℤˣ) (k + 1) r) : Prop where
  ΦΨ : Φ * Ψ = 1
  ΨΦ : Ψ * Φ = 1
  ΦH : Φᴴ = sign (k + 1) • Φ
  ΨH : Ψᴴ = sign (k + 1) • Ψ
  κsum : κ + sign (k + 1) • κᴴ = Ψ
  κnonneg : ∀ i j, ∀ d < 0, coef (n + 1) d (κ i j) = 0
  bound : Bounded (N : ℤ) Φ
  valInv : (U⁻¹).1.val = fromBlocks (1 - κ * Φ) (κ * Φ) Φ (-Φ) *
    fromBlocks 1 0 0 (incl (n + 1) (zMon n (-1)) • 1) * fromBlocks 1 κ 1 (κ - Ψ)

def basisQ (N : ℕ) (i : Fin r × Fin N) : Fin r → LaurentCoeff (n + 2) :=
  poly N (Pi.single i 1)

def basisU (Φ : Matrix (Fin r) (Fin r) (LaurentCoeff (n + 2))) (i : Fin r × Fin N) :
    Fin r → LaurentCoeff (n + 2) :=
  Φ *ᵥ basisQ N i - tr 0 (Φ *ᵥ basisQ N i)

def paramMatrix (Φ Ψ κ : Matrix (Fin r) (Fin r) (LaurentCoeff (n + 2))) :
    Matrix ((Fin r × Fin N) ⊕ (Fin r × Fin N)) ((Fin r × Fin N) ⊕ (Fin r × Fin N))
      (LaurentCoeff (n + 1)) :=
  fromBlocks (Matrix.of fun i j => -cpair (basisQ N i) (κᴴ *ᵥ basisQ N j))
    ((1 - zMon n 1) • (Matrix.of fun i j => cpair (basisQ N i) (Ψ *ᵥ basisU Φ j)) - 1) 0
    (((1 - zMon n 1) * (1 - zMon n (-1))) •
      Matrix.of fun i j => -cpair (basisU Φ i) (κᴴ *ᵥ basisU Φ j))

theorem eq_zero_of_one_sub_zMon_mul (c : LaurentCoeff (n + 1))
    (h : (1 - zMon n 1) * c = 0) : c = 0 := by
  have h1 : zMon n 1 * c = c := by
    rw [sub_mul, one_mul] at h
    exact (sub_eq_zero.1 h).symm
  have step (j : ℤ) : coef n (j - 1) c = coef n j c := by
    have e := congrArg (coef n j) h1
    rwa [coef_zMon_mul] at e
  have shift (j : ℤ) (m : ℕ) : coef n (j - m) c = coef n j c := by
    induction m with
    | zero => rw [Nat.cast_zero, sub_zero]
    | succ m ih =>
      rw [Nat.cast_succ, ← sub_sub, step, ih]
  refine laurent_ext fun j => ?_
  rw [map_zero]
  obtain ⟨b, hb⟩ := (zSupport c).bddBelow
  have hm : j - ((j - b).toNat + 1 : ℕ) ∉ zSupport c := by
    intro hmem
    have := hb (Finset.mem_coe.2 hmem)
    omega
  rw [← shift j ((j - b).toNat + 1)]
  exact coef_eq_zero_of_notMem hm

theorem starDot_conjTranspose {I J : Type*} [Fintype I] [Fintype J]
    (X : Matrix I J (LaurentCoeff (n + 1))) (u : J → LaurentCoeff (n + 1))
    (v : I → LaurentCoeff (n + 1)) : star u ⬝ᵥ Xᴴ *ᵥ v = star (star v ⬝ᵥ X *ᵥ u) := by
  rw [star_dotProduct v, star_star, star_mulVec, ← dotProduct_mulVec]

theorem residueOdd_param {Φ Ψ κ : Matrix (Fin r) (Fin r) (LaurentCoeff (n + 2))}
    {U : SU (1 : FreeAbelian (n + 2) →* ℤˣ) (k + 1) r} (h : ParamData k r N Φ Ψ κ U)
    (b : SimpleHermitianForm (1 : FreeAbelian (n + 1) →* ℤˣ) (k + 1))
    (e : (Fin r × Fin N) ⊕ (Fin r × Fin N) ≃ Fin b.rank)
    (hb : b.form = (Wall.HermitianForm.ofMatrix (k + 1) (paramMatrix (N := N) Φ Ψ κ)).reindex e) :
    residueOdd (n + 1) (k + 1) (OddLGroup.mk U) = EvenLGroup.mk b := by
  set e0 : C := ((sign (k + 1) : ℤ) : LaurentCoeff (n + 1)) with he0
  have ee : e0 * e0 = 1 := by
    rw [he0, ← Int.cast_mul, QuadraticQuotient.sign_mul_sign, Int.cast_one]
  have estar : star e0 = e0 := star_intCast _
  have incl_e0 : incl (n + 1) e0 = ((sign (k + 1) : ℤ) : D) := map_intCast _ _
  set w : C := 1 - zMon n 1 with hw
  set w' : D := incl (n + 1) w with hw'
  set ζ : D := incl (n + 1) (zMon n 1) with hζ
  set ζi : D := incl (n + 1) (zMon n (-1)) with hζi
  have ζζi : ζ * ζi = 1 := by
    rw [hζ, hζi, ← map_mul, ← zMon_add, add_neg_cancel, zMon_zero, map_one]
  have w'ζ : w' = 1 - ζ := by rw [hw', hw, map_sub, map_one]
  have κGE : MatDegreeGE 0 κ := h.κnonneg
  have signsmul {a b : Type} (X : Matrix a b D) : sign (k + 1) • X = incl (n + 1) e0 • X := by
    rw [incl_e0, Int.cast_smul_eq_zsmul]
  set Qm : ((Fin r × Fin N) → C) →+ (Fin r → D) :=
    AddMonoidHom.mk' (poly N) (poly_add N) with hQm
  set Um : ((Fin r × Fin N) → C) →+ (Fin r → D) := AddMonoidHom.mk'
    (fun a => Φ *ᵥ poly N a - tr 0 (Φ *ᵥ poly N a)) (fun a b => by
      rw [poly_add, mulVec_add, tr_add]
      abel) with hUm
  have Qs (c : C) (x : (Fin r × Fin N) → C) : Qm (c • x) = incl (n + 1) c • Qm x := poly_smul N c x
  have Us (c : C) (x : (Fin r × Fin N) → C) : Um (c • x) = incl (n + 1) c • Um x := by
    change Φ *ᵥ poly N (c • x) - tr 0 (Φ *ᵥ poly N (c • x)) = _
    rw [poly_smul, mulVec_smul, tr_smul, ← smul_sub]
    rfl
  set T : ((Fin r × Fin N) ⊕ (Fin r × Fin N) → C) → (Fin r → D) := fun x =>
    w' • Um (e0 • (x ∘ Sum.inr)) - Qm (x ∘ Sum.inl) with hT
  set S : ((Fin r × Fin N) ⊕ (Fin r × Fin N) → C) → (Fin r → D) := fun x =>
    (Qm (e0 • (x ∘ Sum.inr)) - κ *ᵥ T x) - tr N (Qm (e0 • (x ∘ Sum.inr)) - κ *ᵥ T x) with hS
  have Tadd (x y : (Fin r × Fin N) ⊕ (Fin r × Fin N) → C) : T (x + y) = T x + T y := by
    have e1 : (x + y) ∘ Sum.inl = x ∘ Sum.inl + y ∘ Sum.inl := rfl
    have e2 : (x + y) ∘ Sum.inr = x ∘ Sum.inr + y ∘ Sum.inr := rfl
    simp only [hT, e1, e2, smul_add, map_add]
    abel
  have Sadd (x y : (Fin r × Fin N) ⊕ (Fin r × Fin N) → C) : S (x + y) = S x + S y := by
    have e2 : (x + y) ∘ Sum.inr = x ∘ Sum.inr + y ∘ Sum.inr := rfl
    simp only [hS, e2, smul_add, map_add, Tadd, mulVec_add, tr_sub, tr_add]
    abel
  have Tsmul (c : C) (x : (Fin r × Fin N) ⊕ (Fin r × Fin N) → C) : T (c • x) = incl (n + 1) c • T x := by
    have e1 : (c • x) ∘ Sum.inl = c • (x ∘ Sum.inl) := rfl
    have e2 : (c • x) ∘ Sum.inr = c • (x ∘ Sum.inr) := rfl
    simp only [hT, e1, e2, Us, Qs, smul_sub, smul_comm w']
    rw [smul_comm (incl (n + 1) e0) (incl (n + 1) c)]
  have Ssmul (c : C) (x : (Fin r × Fin N) ⊕ (Fin r × Fin N) → C) : S (c • x) = incl (n + 1) c • S x := by
    have e2 : (c • x) ∘ Sum.inr = c • (x ∘ Sum.inr) := rfl
    simp only [hS, e2, Qs, Tsmul, mulVec_smul]
    rw [smul_comm (incl (n + 1) e0) (incl (n + 1) c), ← smul_sub, tr_smul, ← smul_sub]
  set G : ((Fin r × Fin N) ⊕ (Fin r × Fin N) → C) → (Fin r ⊕ Fin r → D) := fun x => Sum.elim (S x) (T x) with hG
  set g : (Fin b.rank → C) →+ (Fin r ⊕ Fin r → D) := AddMonoidHom.mk'
    (fun u => G (u ∘ e)) (fun u v => by
      have e1 : (u + v) ∘ e = u ∘ e + v ∘ e := rfl
      simp only [hG, e1, Sadd, Tadd]
      exact funext fun i => by rcases i with i | i <;> rfl) with hg
  have Uact (s t : Fin r → D) : (U⁻¹).1.val *ᵥ Sum.elim s t = Sum.elim
      ((s + κ *ᵥ t) - κ *ᵥ (Φ *ᵥ ((s + κ *ᵥ t) - ζi • ((s + κ *ᵥ t) - Ψ *ᵥ t))))
      (Φ *ᵥ ((s + κ *ᵥ t) - ζi • ((s + κ *ᵥ t) - Ψ *ᵥ t))) := by
    set w1 := s + κ *ᵥ t with hw1
    have m3 : fromBlocks 1 κ 1 (κ - Ψ) *ᵥ Sum.elim s t = Sum.elim w1 (w1 - Ψ *ᵥ t) := by
      rw [fromBlocks_mulVec]
      simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, one_mulVec, sub_mulVec]
      rw [hw1, add_sub_assoc]
    have m2 : fromBlocks 1 0 0 (ζi • (1 : Matrix (Fin r) (Fin r) D)) *ᵥ
        Sum.elim w1 (w1 - Ψ *ᵥ t) = Sum.elim w1 (ζi • (w1 - Ψ *ᵥ t)) := by
      rw [fromBlocks_mulVec]
      simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, one_mulVec, zero_mulVec, add_zero,
        zero_add, smul_mulVec]
    have m1 (a c : Fin r → D) : fromBlocks (1 - κ * Φ) (κ * Φ) Φ (-Φ) *ᵥ Sum.elim a c =
        Sum.elim (a - κ *ᵥ (Φ *ᵥ (a - c))) (Φ *ᵥ (a - c)) := by
      rw [fromBlocks_mulVec]
      simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, sub_mulVec, one_mulVec, neg_mulVec,
        ← mulVec_mulVec, mulVec_sub]
      congr 1
      · abel
      · rw [sub_eq_add_neg]
    rw [h.valInv, ← mulVec_mulVec, ← mulVec_mulVec, m3, m2, m1]
  have τζ (s t : Fin r → D) : ζ • (Φ *ᵥ ((s + κ *ᵥ t) - ζi • ((s + κ *ᵥ t) - Ψ *ᵥ t))) =
      t - w' • (Φ *ᵥ (s + κ *ᵥ t)) := by
    rw [mulVec_sub, mulVec_smul, mulVec_sub, mulVec_mulVec, h.ΦΨ, one_mulVec, smul_sub,
      smul_smul, ζζi, one_smul, w'ζ, sub_smul, one_smul]
    abel
  have unζ {v : Fin r → D} {d : ℤ} (hv : HasDegreeGE d (ζ • v)) : HasDegreeGE d v := by
    have h1 : v = ζi • (ζ • v) := by rw [smul_smul, mul_comm, ζζi, one_smul]
    rw [h1, hζi]
    exact degGE_smul hv _
  have hUN : ∀ v : Fin r ⊕ Fin r → D, HasDegreeGE N v →
      HasDegreeGE 0 ((U⁻¹).1.val *ᵥ v) := by
    intro v hv
    set s := v ∘ Sum.inl with hs
    set t := v ∘ Sum.inr with ht
    have sGE : HasDegreeGE (N : ℤ) s := fun i d hd => hv _ d hd
    have tGE : HasDegreeGE (N : ℤ) t := fun i d hd => hv _ d hd
    have w1GE : HasDegreeGE (N : ℤ) (s + κ *ᵥ t) := by
      refine degGE_add sGE ?_
      have h1 := hasDegreeGE_mulVec κGE tGE
      rwa [add_zero] at h1
    have τGE : HasDegreeGE 0 (Φ *ᵥ ((s + κ *ᵥ t) - ζi • ((s + κ *ᵥ t) - Ψ *ᵥ t))) := by
      refine unζ ?_
      rw [τζ, hw']
      exact degGE_sub (degGE_mono tGE (by omega))
        (degGE_smul (degGE_mulVec h.bound w1GE (by omega)) _)
    have e1 : v = Sum.elim s t := (Sum.elim_comp_inl_inr v).symm
    rw [e1, Uact]
    intro i d hd
    rcases i with i | i
    · have h1 := hasDegreeGE_mulVec κGE τGE
      rw [add_zero] at h1
      exact degGE_sub (degGE_mono w1GE (by omega)) h1 i d hd
    · exact τGE i d hd
  have trNQ (a : (Fin r × Fin N) → C) : tr (N : ℤ) (Qm a) = 0 := tr_of_degLT (degLT_poly N a)
  have w1eq (x : (Fin r × Fin N) ⊕ (Fin r × Fin N) → C) : S x + κ *ᵥ T x =
      Qm (e0 • (x ∘ Sum.inr)) + tr N (κ *ᵥ T x) := by
    simp only [hS, tr_sub, trNQ, zero_sub, sub_neg_eq_add]
    abel
  have UmLT (a : (Fin r × Fin N) → C) : HasDegreeLT 0 (Um a) := degLT_sub_tr 0 _
  have QGE (a : (Fin r × Fin N) → C) : HasDegreeGE 0 (Qm a) := degGE_poly N a
  have QLT (a : (Fin r × Fin N) → C) : HasDegreeLT (N : ℤ) (Qm a) := degLT_poly N a
  have wUmLT (a : (Fin r × Fin N) → C) : HasDegreeLT 0 (w' • Um a) := degLT_smul (UmLT a) w
  have TLT (x : (Fin r × Fin N) ⊕ (Fin r × Fin N) → C) : HasDegreeLT (N : ℤ) (T x) :=
    degLT_sub (degLT_mono (wUmLT _) (by omega)) (QLT _)
  have SLT (x : (Fin r × Fin N) ⊕ (Fin r × Fin N) → C) : HasDegreeLT (N : ℤ) (S x) := degLT_sub_tr _ _
  have range : ∀ x : Fin r ⊕ Fin r → D, x ∈ Set.range g ↔
      HasDegreeGE 0 ((U⁻¹).1.val *ᵥ x) ∧ HasDegreeLT N x := by
    intro x
    constructor
    · rintro ⟨u, rfl⟩
      change HasDegreeGE 0 ((U⁻¹).1.val *ᵥ Sum.elim (S (u ∘ e)) (T (u ∘ e))) ∧
        HasDegreeLT N (Sum.elim (S (u ∘ e)) (T (u ∘ e)))
      set y := u ∘ e with hy
      refine ⟨?_, fun i d hd => ?_⟩
      swap
      · rcases i with i | i
        · exact SLT y i d hd
        · exact TLT y i d hd
      set a := e0 • (y ∘ Sum.inr) with ha
      set hi := tr (N : ℤ) (κ *ᵥ T y) with hhi
      have hiGE : HasDegreeGE (N : ℤ) hi := degGE_tr _ _
      have w1v : S y + κ *ᵥ T y = Qm a + hi := w1eq y
      have w1GE : HasDegreeGE 0 (S y + κ *ᵥ T y) := by
        rw [w1v]
        exact degGE_add (QGE a) (degGE_mono hiGE (by omega))
      have ΦhiGE : HasDegreeGE 0 (Φ *ᵥ hi) := degGE_mulVec h.bound hiGE (by omega)
      have τGE : HasDegreeGE 0 (Φ *ᵥ ((S y + κ *ᵥ T y) -
          ζi • ((S y + κ *ᵥ T y) - Ψ *ᵥ T y))) := by
        refine unζ ?_
        rw [τζ]
        have e1 : T y - w' • (Φ *ᵥ (S y + κ *ᵥ T y)) =
            -(w' • tr 0 (Φ *ᵥ Qm a)) - w' • (Φ *ᵥ hi) - Qm (y ∘ Sum.inl) := by
          have e2 : T y = w' • (Φ *ᵥ Qm a - tr 0 (Φ *ᵥ Qm a)) - Qm (y ∘ Sum.inl) := rfl
          rw [w1v, mulVec_add, e2, smul_sub, smul_add]
          abel
        rw [e1, hw']
        refine degGE_sub (degGE_sub ?_ (degGE_smul ΦhiGE _)) (QGE _)
        intro i d hd
        rw [Pi.neg_apply, map_neg, degGE_smul (degGE_tr 0 _) w i d hd, neg_zero]
      rw [Uact]
      intro i d hd
      rcases i with i | i
      · have h1 := hasDegreeGE_mulVec κGE τGE
        rw [add_zero] at h1
        exact degGE_sub w1GE h1 i d hd
      · exact τGE i d hd
    · rintro ⟨hx0, hxN⟩
      set x1 := x ∘ Sum.inl with hx1
      set x2 := x ∘ Sum.inr with hx2
      have ex : x = Sum.elim x1 x2 := (Sum.elim_comp_inl_inr x).symm
      have x1LT : HasDegreeLT (N : ℤ) x1 := fun i d hd => hxN _ d hd
      have x2LT : HasDegreeLT (N : ℤ) x2 := fun i d hd => hxN _ d hd
      rw [ex, Uact] at hx0
      set w1 := x1 + κ *ᵥ x2 with hw1
      set τ := Φ *ᵥ (w1 - ζi • (w1 - Ψ *ᵥ x2)) with hτ
      have τGE : HasDegreeGE 0 τ := fun i d hd => hx0 (Sum.inr i) d hd
      have w1GE : HasDegreeGE 0 w1 := by
        have h1 : HasDegreeGE 0 (w1 - κ *ᵥ τ) := fun i d hd => hx0 (Sum.inl i) d hd
        have h2 := hasDegreeGE_mulVec κGE τGE
        rw [add_zero] at h2
        have h3 := degGE_add h1 h2
        rwa [sub_add_cancel] at h3
      set a := coords N w1 with ha
      have Qa : Qm a = w1 - tr N w1 := by
        change poly N (coords N w1) = _
        rw [poly_coords, tr_of_degGE w1GE]
      set Y := w' • Um a with hY
      have ζτ : ζ • τ = x2 - w' • (Φ *ᵥ w1) := τζ x1 x2
      have dGE : HasDegreeGE 0 (Y - x2) := by
        have e1 : Y - x2 = -(ζ • τ) - w' • (Φ *ᵥ tr N w1) - w' • tr 0 (Φ *ᵥ Qm a) := by
          have e2 : Y = w' • (Φ *ᵥ Qm a - tr 0 (Φ *ᵥ Qm a)) := rfl
          rw [ζτ, e2, Qa, mulVec_sub, smul_sub, smul_sub]
          abel
        rw [e1, hw', hζ]
        refine degGE_sub (degGE_sub ?_
          (degGE_smul (degGE_mulVec h.bound (degGE_tr (N : ℤ) _) (by omega)) _))
          (degGE_smul (degGE_tr 0 _) _)
        intro i d hd
        rw [Pi.neg_apply, map_neg, degGE_smul τGE _ i d hd, neg_zero]
      have dLT : HasDegreeLT (N : ℤ) (Y - x2) :=
        degLT_sub (degLT_mono (wUmLT _) (by omega)) x2LT
      set q := coords N (Y - x2) with hq
      have Qq : Qm q = Y - x2 := poly_coords_of_deg dGE dLT
      set y : (Fin r × Fin N) ⊕ (Fin r × Fin N) → C := Sum.elim q (e0 • a) with hy
      have ya : e0 • (y ∘ Sum.inr) = a := by
        rw [hy, Sum.elim_comp_inr, smul_smul, ee, one_smul]
      have Ty : T y = x2 := by
        have e1 : T y = w' • Um (e0 • (y ∘ Sum.inr)) - Qm (y ∘ Sum.inl) := rfl
        rw [e1, ya, hy, Sum.elim_comp_inl, Qq, hY, sub_sub_cancel]
      have Sy : S y = x1 := by
        have e1 : S y = (Qm (e0 • (y ∘ Sum.inr)) - κ *ᵥ T y) -
            tr N (Qm (e0 • (y ∘ Sum.inr)) - κ *ᵥ T y) := rfl
        have e2 : Qm a - κ *ᵥ x2 = x1 - tr N w1 := by
          rw [Qa, hw1]
          abel
        rw [e1, ya, Ty, e2, tr_sub, tr_of_degLT x1LT, tr_of_degGE (degGE_tr (N : ℤ) w1),
          zero_sub, sub_neg_eq_add, sub_add_cancel]
      refine ⟨y ∘ e.symm, ?_⟩
      change G ((y ∘ e.symm) ∘ e) = x
      rw [Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id, ex]
      change Sum.elim (S y) (T y) = _
      rw [Sy, Ty]
  have injective : Function.Injective g := by
    refine (injective_iff_map_eq_zero g).2 fun u hu => ?_
    set y := u ∘ e with hy
    have hS0 : S y = 0 := funext fun i => congrFun hu (Sum.inl i)
    have hT0 : T y = 0 := funext fun i => congrFun hu (Sum.inr i)
    set a := e0 • (y ∘ Sum.inr) with ha
    have eq1 : w' • Um a = Qm (y ∘ Sum.inl) := sub_eq_zero.1 hT0
    have Q0 : Qm (y ∘ Sum.inl) = 0 := by
      refine funext fun i => laurent_ext fun d => ?_
      rw [Pi.zero_apply, map_zero]
      by_cases hd : d < 0
      · exact QGE _ i d hd
      · rw [← eq1]
        exact wUmLT a i d (by omega)
    have q0 : y ∘ Sum.inl = 0 := by
      have h1 := coords_poly N (y ∘ Sum.inl)
      rw [show poly N (y ∘ Sum.inl) = 0 from Q0, coords_zero] at h1
      exact h1.symm
    have U0 : Um a = 0 := by
      refine funext fun i => laurent_ext fun d => ?_
      rw [Pi.zero_apply, map_zero]
      refine eq_zero_of_one_sub_zMon_mul _ ?_
      rw [← hw, ← coef_incl_mul, ← hw']
      have h1 := congrFun (eq1.trans Q0) i
      rw [Pi.smul_apply, smul_eq_mul] at h1
      rw [h1, Pi.zero_apply, map_zero]
    have Qa0 : Qm a = 0 := by
      have e1 : S y = (Qm a - κ *ᵥ T y) - tr N (Qm a - κ *ᵥ T y) := rfl
      rw [hS0, hT0, mulVec_zero, sub_zero, trNQ, sub_zero] at e1
      exact e1.symm
    have a0 : a = 0 := by
      have h1 := coords_poly N a
      rw [show poly N a = 0 from Qa0, coords_zero] at h1
      exact h1.symm
    have p0 : y ∘ Sum.inr = 0 := by
      have h1 := congrArg (e0 • ·) a0
      simpa only [ha, smul_smul, ee, one_smul, smul_zero] using h1
    have y0 : y = 0 := by
      rw [← Sum.elim_comp_inl_inr y, q0, p0]
      exact Sum.elim_zero_zero
    refine funext fun i => ?_
    have := congrFun y0 (e.symm i)
    rwa [hy, Function.comp_apply, Equiv.apply_symm_apply] at this
  have κΨ : κᴴ + incl (n + 1) e0 • κ = incl (n + 1) e0 • Ψ := by
    have h1 := congrArg (incl (n + 1) e0 • ·) h.κsum
    simp only [signsmul, smul_add, smul_smul, ← map_mul, ee, map_one, one_smul] at h1
    rw [add_comm (κᴴ)]
    exact h1
  have κpair (u v : Fin r → D) :
      cpair u (κᴴ *ᵥ v) + e0 * cpair u (κ *ᵥ v) = e0 * cpair u (Ψ *ᵥ v) := by
    have h1 (M : Matrix (Fin r) (Fin r) D) :
        cpair u ((incl (n + 1) e0 • M) *ᵥ v) = e0 * cpair u (M *ᵥ v) := by
      have h2 := cpair_smul (1 : C) e0 u (M *ᵥ v)
      rw [map_one, one_smul, star_one, one_mul] at h2
      rw [smul_mulVec, h2, mul_comm]
    rw [← h1, ← h1, ← cpair_add_right, ← add_mulVec, κΨ]
  have scal (c d : C) (u v : Fin r → D) (M : Matrix (Fin r) (Fin r) D) :
      cpair (incl (n + 1) c • u) (M *ᵥ (incl (n + 1) d • v)) =
        star c * cpair u (M *ᵥ v) * d := by
    rw [mulVec_smul, cpair_smul]
  have scalL (c : C) (u v : Fin r → D) : cpair (incl (n + 1) c • u) v = star c * cpair u v := by
    have h1 := cpair_smul c 1 u v
    rwa [map_one, one_smul, mul_one] at h1
  have scalR (c : C) (u v : Fin r → D) : cpair u (incl (n + 1) c • v) = cpair u v * c := by
    have h1 := cpair_smul 1 c u v
    rwa [map_one, one_smul, star_one, one_mul] at h1
  have QQ (a c : (Fin r × Fin N) → C) : cpair (Qm a) (Qm c) = star a ⬝ᵥ c := by
    change coef (n + 1) 0 (star (poly N a) ⬝ᵥ poly N c) = _
    rw [← dot_coords, coords_poly]
  have ΨT (u v : Fin r → D) : cpair u (Ψ *ᵥ v) = e0 * cpair (Ψ *ᵥ u) v := by
    rw [cpair_mulVec, h.ΨH, signsmul, smul_mulVec, scalL, estar]
  set KH : ((Fin r × Fin N) → C) →+ (Fin r → D) :=
    (mulVecLin κᴴ).toAddMonoidHom.comp Qm with hKH
  set PU : ((Fin r × Fin N) → C) →+ (Fin r → D) := (mulVecLin Ψ).toAddMonoidHom.comp Um with hPU
  set KU : ((Fin r × Fin N) → C) →+ (Fin r → D) := (mulVecLin κᴴ).toAddMonoidHom.comp Um with hKU
  have KHs (c : C) (x : (Fin r × Fin N) → C) : KH (c • x) = incl (n + 1) c • KH x := by
    change κᴴ *ᵥ Qm (c • x) = incl (n + 1) c • (κᴴ *ᵥ Qm x)
    rw [Qs, mulVec_smul]
  have PUs (c : C) (x : (Fin r × Fin N) → C) : PU (c • x) = incl (n + 1) c • PU x := by
    change Ψ *ᵥ Um (c • x) = incl (n + 1) c • (Ψ *ᵥ Um x)
    rw [Us, mulVec_smul]
  have KUs (c : C) (x : (Fin r × Fin N) → C) : KU (c • x) = incl (n + 1) c • KU x := by
    change κᴴ *ᵥ Um (c • x) = incl (n + 1) c • (κᴴ *ᵥ Um x)
    rw [Us, mulVec_smul]
  set P := paramMatrix (N := N) Φ Ψ κ with hP
  have blocks : P = fromBlocks (-sesq Qm KH) (w • sesq Qm PU - 1) 0
      ((w * star w) • -sesq Um KU) := by
    have sw : star w = 1 - zMon n (-1) := by rw [hw, star_sub, star_one, star_zMon]
    rw [sw]
    rfl
  have sym : symm (k + 1) P = fromBlocks
      (-sesq Qm KH + e0 • (-sesq Qm KH)ᴴ) (w • sesq Qm PU - 1)
      (e0 • (w • sesq Qm PU - 1)ᴴ)
      ((w * star w) • -sesq Um KU + e0 • ((w * star w) • -sesq Um KU)ᴴ) := by
    have h1 (a b : Type) (M : Matrix a b C) : sign (k + 1) • M = e0 • M := by
      rw [he0, Int.cast_smul_eq_zsmul]
    rw [symm, h1, blocks, fromBlocks_conjTranspose, fromBlocks_smul, fromBlocks_add,
      conjTranspose_zero, smul_zero, add_zero, zero_add]
  have expand (x y : (Fin r × Fin N) ⊕ (Fin r × Fin N) → C) (M₁₁ M₁₂ M₂₁ M₂₂ : Matrix (Fin r × Fin N) (Fin r × Fin N) C) :
      star x ⬝ᵥ fromBlocks M₁₁ M₁₂ M₂₁ M₂₂ *ᵥ y =
        star (x ∘ Sum.inl) ⬝ᵥ M₁₁ *ᵥ (y ∘ Sum.inl) +
          star (x ∘ Sum.inl) ⬝ᵥ M₁₂ *ᵥ (y ∘ Sum.inr) +
          (star (x ∘ Sum.inr) ⬝ᵥ M₂₁ *ᵥ (y ∘ Sum.inl) +
            star (x ∘ Sum.inr) ⬝ᵥ M₂₂ *ᵥ (y ∘ Sum.inr)) := by
    rw [fromBlocks_mulVec]
    conv_lhs => rw [← Sum.elim_comp_inl_inr (star x)]
    rw [sumElim_dotProduct_sumElim, dotProduct_add, dotProduct_add]
    rfl
  have d11 (q q' : (Fin r × Fin N) → C) : star q ⬝ᵥ sesq Qm KH *ᵥ q' = cpair (Qm q) (κᴴ *ᵥ Qm q') :=
    dot_sesq Qm KH Qs KHs q q'
  have d12 (q p : (Fin r × Fin N) → C) : star q ⬝ᵥ sesq Qm PU *ᵥ p = cpair (Qm q) (Ψ *ᵥ Um p) :=
    dot_sesq Qm PU Qs PUs q p
  have d22 (p p' : (Fin r × Fin N) → C) : star p ⬝ᵥ sesq Um KU *ᵥ p' = cpair (Um p) (κᴴ *ᵥ Um p') :=
    dot_sesq Um KU Us KUs p p'
  have swapH (M : Matrix (Fin r) (Fin r) D) (u v : Fin r → D) :
      star (cpair u (Mᴴ *ᵥ v)) = cpair v (M *ᵥ u) := by
    rw [cpair_star, cpair_mulVec M v u]
  have TQ (x : (Fin r × Fin N) ⊕ (Fin r × Fin N) → C) : T x =
      incl (n + 1) (w * e0) • Um (x ∘ Sum.inr) - Qm (x ∘ Sum.inl) := by
    have e1 : T x = w' • Um (e0 • (x ∘ Sum.inr)) - Qm (x ∘ Sum.inl) := rfl
    rw [e1, Us, smul_smul, hw', ← map_mul]
  have cross0 (a c : (Fin r × Fin N) → C) : cpair (Qm a) (Um c) = 0 :=
    cpair_eq_zero (Or.inr ⟨QGE a, UmLT c⟩)
  have cross1 (a c : (Fin r × Fin N) → C) : cpair (Um c) (Qm a) = 0 :=
    cpair_eq_zero (Or.inl ⟨UmLT c, QGE a⟩)
  have STpair (x y : (Fin r × Fin N) ⊕ (Fin r × Fin N) → C) : cpair (S x) (T y) =
      cpair (Qm (e0 • (x ∘ Sum.inr))) (T y) - cpair (T x) (κᴴ *ᵥ T y) := by
    have e1 : S x = Qm (e0 • (x ∘ Sum.inr)) + tr N (κ *ᵥ T x) - κ *ᵥ T x := by
      rw [← w1eq, add_sub_cancel_right]
    have h0 : cpair (tr (N : ℤ) (κ *ᵥ T x)) (T y) = 0 :=
      cpair_eq_zero (Or.inr ⟨degGE_tr _ _, TLT y⟩)
    have h1 : cpair (κ *ᵥ T x) (T y) = cpair (T x) (κᴴ *ᵥ T y) := by
      rw [cpair_mulVec, conjTranspose_conjTranspose]
    have h2 (u v z : Fin r → D) : cpair (u + v) z = cpair u z + cpair v z := by
      rw [cpair, cpair, cpair, star_add, add_dotProduct, map_add]
    rw [e1, cpair_sub_left, h2, h0, add_zero, h1]
  have TSpair (x y : (Fin r × Fin N) ⊕ (Fin r × Fin N) → C) : cpair (T x) (S y) =
      cpair (T x) (Qm (e0 • (y ∘ Sum.inr))) - cpair (T x) (κ *ᵥ T y) := by
    have e1 : S y = Qm (e0 • (y ∘ Sum.inr)) + tr N (κ *ᵥ T y) - κ *ᵥ T y := by
      rw [← w1eq, add_sub_cancel_right]
    have h0 : cpair (T x) (tr (N : ℤ) (κ *ᵥ T y)) = 0 :=
      cpair_eq_zero (Or.inl ⟨TLT x, degGE_tr _ _⟩)
    rw [e1, cpair_sub_right, cpair_add_right, h0, add_zero]
  have pairing (x y : (Fin r × Fin N) ⊕ (Fin r × Fin N) → C) :
      cpair (S x) (T y) + e0 * cpair (T x) (S y) = star x ⬝ᵥ symm (k + 1) P *ᵥ y := by
    have lhs : cpair (S x) (T y) + e0 * cpair (T x) (S y) =
        cpair (Qm (e0 • (x ∘ Sum.inr))) (T y) + e0 * cpair (T x) (Qm (e0 • (y ∘ Sum.inr))) -
          e0 * cpair (T x) (Ψ *ᵥ T y) := by
      rw [STpair, TSpair, ← κpair]
      ring
    set q := x ∘ Sum.inl with hq
    set p := x ∘ Sum.inr with hp
    set q' := y ∘ Sum.inl with hq'
    set p' := y ∘ Sum.inr with hp'
    have m11 : star q ⬝ᵥ (-sesq Qm KH + e0 • (-sesq Qm KH)ᴴ) *ᵥ q' =
        -(e0 * cpair (Qm q) (Ψ *ᵥ Qm q')) := by
      rw [add_mulVec, dotProduct_add, smul_mulVec, dotProduct_smul, starDot_conjTranspose,
        neg_mulVec, neg_mulVec, dotProduct_neg, dotProduct_neg, d11, d11, star_neg, swapH,
        ← κpair, smul_eq_mul]
      ring
    have m12 : star q ⬝ᵥ (w • sesq Qm PU - 1) *ᵥ p' =
        w * cpair (Qm q) (Ψ *ᵥ Um p') - star q ⬝ᵥ p' := by
      rw [sub_mulVec, dotProduct_sub, one_mulVec, smul_mulVec, dotProduct_smul, d12,
        smul_eq_mul]
    have m21 : star p ⬝ᵥ (e0 • (w • sesq Qm PU - 1)ᴴ) *ᵥ q' =
        e0 * (star w * cpair (Ψ *ᵥ Um p) (Qm q') - star p ⬝ᵥ q') := by
      have h1 : star (star q' ⬝ᵥ p) = star p ⬝ᵥ q' := by
        rw [star_dotProduct q' p, star_star]
      rw [smul_mulVec, dotProduct_smul, starDot_conjTranspose, sub_mulVec, dotProduct_sub,
        one_mulVec, smul_mulVec, dotProduct_smul, d12, star_sub, smul_eq_mul, smul_eq_mul,
        star_mul', cpair_star, h1]
    have m22 : star p ⬝ᵥ ((w * star w) • -sesq Um KU +
          e0 • ((w * star w) • -sesq Um KU)ᴴ) *ᵥ p' =
        -(e0 * (w * star w) * cpair (Um p) (Ψ *ᵥ Um p')) := by
      have sw : star (w * star w) = w * star w := by rw [star_mul', star_star, mul_comm]
      rw [add_mulVec, dotProduct_add, smul_mulVec e0, dotProduct_smul, starDot_conjTranspose,
        smul_mulVec, smul_mulVec, dotProduct_smul, dotProduct_smul, neg_mulVec, neg_mulVec,
        dotProduct_neg, dotProduct_neg, d22, d22, smul_eq_mul, smul_eq_mul, smul_eq_mul,
        star_mul', sw, star_neg, swapH]
      linear_combination (-(w * star w)) * κpair (Um p) (Um p')
    rw [lhs, sym, expand, ← hq, ← hp, ← hq', ← hp', m11, m12, m21, m22, TQ x, TQ y, ← hq,
      ← hp, ← hq', ← hp']
    have Qep : Qm (e0 • p) = incl (n + 1) e0 • Qm p := Qs _ _
    have Qep' : Qm (e0 • p') = incl (n + 1) e0 • Qm p' := Qs _ _
    have s1 : star (w * e0) = star w * e0 := by rw [star_mul', estar]
    have t1 : cpair (Qm (e0 • p)) (incl (n + 1) (w * e0) • Um p' - Qm q') =
        -(e0 * (star p ⬝ᵥ q')) := by
      rw [Qep, cpair_sub_right, scalL, scalL, scalR, cross0, estar, QQ]
      ring
    have t2 : cpair (incl (n + 1) (w * e0) • Um p - Qm q) (Qm (e0 • p')) =
        -(e0 * (star q ⬝ᵥ p')) := by
      rw [Qep', cpair_sub_left, scalR, scalR, scalL, cross1, QQ]
      ring
    have t3 : cpair (incl (n + 1) (w * e0) • Um p - Qm q)
        (Ψ *ᵥ (incl (n + 1) (w * e0) • Um p' - Qm q')) =
        star (w * e0) * cpair (Um p) (Ψ *ᵥ Um p') * (w * e0) -
          star (w * e0) * cpair (Um p) (Ψ *ᵥ Qm q') -
          cpair (Qm q) (Ψ *ᵥ Um p') * (w * e0) + cpair (Qm q) (Ψ *ᵥ Qm q') := by
      rw [mulVec_sub, cpair_sub_left, cpair_sub_right, cpair_sub_right, scal, scalL, mulVec_smul,
        scalR]
      ring
    rw [t1, t2, t3, s1, ΨT (Um p) (Qm q')]
    rcases sign_cases (k + 1) with hs | hs <;> rw [he0, hs] <;> push_cast <;> ring
  have selfEq (x : (Fin r × Fin N) ⊕ (Fin r × Fin N) → C) :
      QuadraticQuotient.mk (w := (1 : FreeAbelian (n + 1) →* ℤˣ)) (k := k + 1)
        (cpair (S x) (T x)) = QuadraticQuotient.mk (star x ⬝ᵥ P *ᵥ x) := by
    set q := x ∘ Sum.inl with hq
    set p := x ∘ Sum.inr with hp
    set ρ : C := star q ⬝ᵥ p + star w * e0 * cpair (Um p) (κᴴ *ᵥ Qm q) with hρ
    refine (QuotientAddGroup.eq_iff_sub_mem).2 ⟨ρ, ?_⟩
    change ρ - sign (k + 1) • star ρ = cpair (S x) (T x) - star x ⬝ᵥ P *ᵥ x
    have h1 : sign (k + 1) • star ρ = e0 * star ρ := by
      rw [he0, ← zsmul_eq_mul]
    have h2 : star (star q ⬝ᵥ p) = star p ⬝ᵥ q := by rw [star_dotProduct q p, star_star]
    have h3 : star ρ = star p ⬝ᵥ q + w * e0 * cpair (Qm q) (κ *ᵥ Um p) := by
      rw [hρ, star_add, h2, star_mul', star_mul', star_star, estar, swapH]
    have m11 : star q ⬝ᵥ (-sesq Qm KH) *ᵥ q = -cpair (Qm q) (κᴴ *ᵥ Qm q) := by
      rw [neg_mulVec, dotProduct_neg, d11]
    have m12 : star q ⬝ᵥ (w • sesq Qm PU - 1) *ᵥ p =
        w * cpair (Qm q) (Ψ *ᵥ Um p) - star q ⬝ᵥ p := by
      rw [sub_mulVec, dotProduct_sub, one_mulVec, smul_mulVec, dotProduct_smul, d12,
        smul_eq_mul]
    have m22 : star p ⬝ᵥ ((w * star w) • -sesq Um KU) *ᵥ p =
        -(w * star w * cpair (Um p) (κᴴ *ᵥ Um p)) := by
      rw [smul_mulVec, dotProduct_smul, neg_mulVec, dotProduct_neg, d22, smul_eq_mul, mul_neg]
    have m21 : star p ⬝ᵥ (0 : Matrix (Fin r × Fin N) (Fin r × Fin N) C) *ᵥ q = 0 := by rw [zero_mulVec, dotProduct_zero]
    have Qep : Qm (e0 • p) = incl (n + 1) e0 • Qm p := Qs _ _
    have s1 : star (w * e0) = star w * e0 := by rw [star_mul', estar]
    have t1 : cpair (Qm (e0 • p)) (incl (n + 1) (w * e0) • Um p - Qm q) =
        -(e0 * (star p ⬝ᵥ q)) := by
      rw [Qep, cpair_sub_right, scalL, scalL, scalR, cross0, estar, QQ]
      ring
    have t3 : cpair (incl (n + 1) (w * e0) • Um p - Qm q)
        (κᴴ *ᵥ (incl (n + 1) (w * e0) • Um p - Qm q)) =
        star (w * e0) * cpair (Um p) (κᴴ *ᵥ Um p) * (w * e0) -
          star (w * e0) * cpair (Um p) (κᴴ *ᵥ Qm q) -
          cpair (Qm q) (κᴴ *ᵥ Um p) * (w * e0) + cpair (Qm q) (κᴴ *ᵥ Qm q) := by
      rw [mulVec_sub, cpair_sub_left, cpair_sub_right, cpair_sub_right, scal, scalL, mulVec_smul,
        scalR]
      ring
    have k1 : cpair (Qm q) (Ψ *ᵥ Um p) =
        e0 * cpair (Qm q) (κᴴ *ᵥ Um p) + cpair (Qm q) (κ *ᵥ Um p) := by
      linear_combination (-e0) * κpair (Qm q) (Um p) +
        (cpair (Qm q) (κ *ᵥ Um p) - cpair (Qm q) (Ψ *ᵥ Um p)) * ee
    rw [h1, h3, hρ, STpair, TQ x, ← hq, ← hp, t1, t3, s1, blocks, expand, ← hq, ← hp, m11, m12,
      m21, m22, k1]
    linear_combination (-(w * cpair (Qm q) (κ *ᵥ Um p)) +
      star w * w * cpair (Um p) (κᴴ *ᵥ Um p) - w * cpair (Qm q) (κᴴ *ᵥ Um p) * e0 +
      w * cpair (Qm q) (κᴴ *ᵥ Um p) * e0) * ee
  have gsmul (a : C) (v : Fin b.rank → C) : g (a • v) = incl (n + 1) a • g v := by
    have e1 : (a • v) ∘ e = a • (v ∘ e) := rfl
    change G ((a • v) ∘ e) = incl (n + 1) a • G (v ∘ e)
    rw [e1]
    refine funext fun i => ?_
    rcases i with i | i
    · exact congrFun (Ssmul a (v ∘ e)) i
    · exact congrFun (Tsmul a (v ∘ e)) i
  refine residueOdd_mk U N hUN b g gsmul injective range (fun u v => ?_) fun v ν hν => ?_
  · have hb1 : b.form.pairing u v = star (u ∘ e) ⬝ᵥ symm (k + 1) P *ᵥ (v ∘ e) := by
      rw [hb]
      rfl
    have hyp1 : (Wall.HermitianForm.hyperbolic (1 : FreeAbelian (n + 2) →* ℤˣ) (k + 1) r).pairing
        (g u) (g v) = star (S (u ∘ e)) ⬝ᵥ T (v ∘ e) +
          sign (k + 1) • (star (T (u ∘ e)) ⬝ᵥ S (v ∘ e)) := by
      have h1 : (Wall.HermitianForm.hyperbolic (1 : FreeAbelian (n + 2) →* ℤˣ) (k + 1) r).pairing
          (g u) (g v) = star (g u) ⬝ᵥ symm (k + 1) (hyp (n + 2) r) *ᵥ g v := rfl
      have h2 : star (g u) = Sum.elim (star (S (u ∘ e))) (star (T (u ∘ e))) :=
        funext fun i => by rcases i with i | i <;> rfl
      have h3 : g v = Sum.elim (S (v ∘ e)) (T (v ∘ e)) := rfl
      rw [h1, h2, h3, symm_hyp, fromBlocks_mulVec, sumElim_dotProduct_sumElim]
      simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, zero_mulVec, zero_add, add_zero,
        one_mulVec, smul_mulVec, dotProduct_smul]
    rw [hb1, ← pairing, hyp1, map_add, map_zsmul, zsmul_eq_mul]
    rfl
  · have h1 : (Wall.HermitianForm.hyperbolic (1 : FreeAbelian (n + 2) →* ℤˣ) (k + 1) r).selfInt
        (g v) = QuadraticQuotient.mk (star (S (v ∘ e)) ⬝ᵥ T (v ∘ e)) := by
      have h2 : (Wall.HermitianForm.hyperbolic (1 : FreeAbelian (n + 2) →* ℤˣ) (k + 1) r).selfInt
          (g v) = QuadraticQuotient.mk (star (g v) ⬝ᵥ hyp (n + 2) r *ᵥ g v) := rfl
      have h3 : star (g v) = Sum.elim (star (S (v ∘ e))) (star (T (v ∘ e))) :=
        funext fun i => by rcases i with i | i <;> rfl
      have h4 : g v = Sum.elim (S (v ∘ e)) (T (v ∘ e)) := rfl
      rw [h2, h3, h4, hyp, fromBlocks_mulVec, sumElim_dotProduct_sumElim]
      simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, zero_mulVec, zero_add, add_zero,
        one_mulVec, dotProduct_zero]
    have hb2 : b.form.selfInt v = QuadraticQuotient.mk (star (v ∘ e) ⬝ᵥ P *ᵥ (v ∘ e)) := by
      rw [hb]
      rfl
    rw [hb2, ← selfEq]
    rw [h1] at hν
    obtain ⟨ρ, hρ⟩ := (QuotientAddGroup.eq_iff_sub_mem).1 hν
    refine Eq.symm ((QuotientAddGroup.eq_iff_sub_mem).2 ⟨coef (n + 1) 0 ρ, ?_⟩)
    change coef (n + 1) 0 ρ - sign (k + 1) • star (coef (n + 1) 0 ρ) =
      coef (n + 1) 0 ν - cpair (S (v ∘ e)) (T (v ∘ e))
    have h5 : ρ - sign (k + 1) • star ρ = ν - star (S (v ∘ e)) ⬝ᵥ T (v ∘ e) := hρ
    have h6 := congrArg (coef (n + 1) 0) h5
    rw [map_sub, map_sub, map_zsmul, coef_star, neg_zero] at h6
    exact h6

end Novikov.WallSurgery.Tori.EvenResidue
