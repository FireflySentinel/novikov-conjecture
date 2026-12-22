module

public import Novikov.HomotopySphere.EvenSurgery.Assembly

@[expose] public section

namespace Novikov.Wall

open Module Submodule Novikov.HomotopySphere.EvenSurgery

universe u

structure IsUnimodularForm {H : Type u} [AddCommGroup H] (B : LinearMap.BilinForm ℤ H) :
    Prop where
  symm : B.IsSymm
  bijective : Function.Bijective B

structure DiagonalBasis {H : Type u} [AddCommGroup H] (B : LinearMap.BilinForm ℤ H) (n : ℕ) where
  basis : Basis (Fin n) ℤ H
  sign : Fin n → ℤ
  sign_sq : ∀ i, sign i * sign i = 1
  gram : ∀ i j, B (basis i) (basis j) = if i = j then sign i else 0

variable {H : Type u} [AddCommGroup H] {B : LinearMap.BilinForm ℤ H}

theorem IsUnimodularForm.eq_zero (hB : IsUnimodularForm B) {x : H} (h : ∀ y, B x y = 0) :
    x = 0 :=
  hB.bijective.1 (by
    rw [map_zero]
    exact LinearMap.ext h)

def complementForm (B : LinearMap.BilinForm ℤ H) (u : H) :
    LinearMap.BilinForm ℤ (LinearMap.ker (B u)) :=
  B.compl₁₂ (LinearMap.ker (B u)).subtype (LinearMap.ker (B u)).subtype

theorem complementForm_apply (u : H) (x y : LinearMap.ker (B u)) :
    complementForm B u x y = B x y := rfl

theorem sub_smul_mem_ker {u : H} (hu : B u u * B u u = 1) (x : H) :
    x - (B u u * B u x) • u ∈ LinearMap.ker (B u) := by
  rw [LinearMap.mem_ker, map_sub, map_zsmul, smul_eq_mul]
  linear_combination -(B u x) * hu

theorem isUnimodularForm_complement (hB : IsUnimodularForm B) {u : H} (hu : B u u * B u u = 1) :
    IsUnimodularForm (complementForm B u) := by
  have hs (x y : H) : B x y = B y x := hB.symm.eq x y
  refine ⟨⟨fun x y => hs x y⟩, ?_, ?_⟩
  · refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
    refine Subtype.ext (hB.eq_zero fun y => ?_)
    have hxu : B x u = 0 := (hs _ _).trans x.2
    have h := LinearMap.congr_fun hx ⟨_, sub_smul_mem_ker hu y⟩
    change B x (y - (B u u * B u y) • u) = 0 at h
    rwa [map_sub, map_zsmul, hxu, smul_zero, sub_zero] at h
  · intro f
    let p : H →ₗ[ℤ] LinearMap.ker (B u) :=
      LinearMap.codRestrict _ (LinearMap.id - (B u u • B u).smulRight u)
        fun x => sub_smul_mem_ker hu x
    have pu : p u = 0 := by
      refine Subtype.ext ?_
      change u - (B u u * B u u) • u = 0
      rw [hu, one_smul, sub_self]
    have pk (x : LinearMap.ker (B u)) : p x = x := by
      refine Subtype.ext ?_
      change (x : H) - (B u u * B u x) • u = x
      rw [x.2, mul_zero, zero_smul, sub_zero]
    obtain ⟨z, hz⟩ := hB.bijective.2 (f ∘ₗ p)
    have hzu : B u z = 0 := by
      rw [hs, hz, LinearMap.comp_apply, pu, map_zero]
    refine ⟨⟨z, hzu⟩, LinearMap.ext fun x => ?_⟩
    change B z x = f x
    rw [hz, LinearMap.comp_apply, pk]

theorem nonempty_diagonalBasis_of_complement [Module.Finite ℤ H] (hB : IsUnimodularForm B) {u : H}
    (hu : B u u * B u u = 1) {n : ℕ} (d : DiagonalBasis (complementForm B u) n) :
    Nonempty (DiagonalBasis B (n + 1)) := by
  have hs (x y : H) : B x y = B y x := hB.symm.eq x y
  have hli : ∀ c : ℤ, ∀ x ∈ LinearMap.ker (B u), c • u + x = 0 → c = 0 := by
    intro c x hx h
    have := congrArg (B u) h
    rw [map_add, map_zsmul, hx, add_zero, map_zero, smul_eq_mul] at this
    rcases mul_eq_zero.1 this with h | h
    · exact h
    · rw [h, mul_zero] at hu
      exact absurd hu zero_ne_one
  have hsp : ∀ z : H, ∃ c : ℤ, z + c • u ∈ LinearMap.ker (B u) := fun z =>
    ⟨-(B u u * B u z), by
      rw [neg_smul, ← sub_eq_add_neg]
      exact sub_smul_mem_ker hu z⟩
  have orth (i : Fin n) : B u (d.basis i) = 0 := (d.basis i).2
  refine ⟨⟨Basis.mkFinCons u d.basis hli hsp, Fin.cons (B u u) d.sign, fun i => ?_,
    fun i j => ?_⟩⟩
  · induction i using Fin.cases with
    | zero => exact hu
    | succ i => simpa using d.sign_sq i
  · rw [Basis.coe_mkFinCons]
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => simp
      | succ j => simp [orth, (Fin.succ_ne_zero j).symm]
    | succ i =>
      induction j using Fin.cases with
      | zero => simp [hs _ u, orth, Fin.succ_ne_zero i]
      | succ j => simpa [complementForm_apply] using d.gram i j

theorem finrank_complement [Module.Free ℤ H] [Module.Finite ℤ H] {u : H}
    (hu : B u u * B u u = 1) : finrank ℤ (LinearMap.ker (B u)) + 1 = finrank ℤ H := by
  have h := LinearMap.finrank_range_add_finrank_ker (B u)
  have hr : LinearMap.range (B u) = ⊤ := by
    refine LinearMap.range_eq_top.2 fun t => ⟨(t * B u u) • u, ?_⟩
    rw [map_zsmul, smul_eq_mul, mul_assoc, hu, mul_one]
  rw [hr, finrank_top, finrank_self] at h
  omega

theorem sigPos_pos_of_apply_pos [Module.Free ℤ H] [Module.Finite ℤ H] {x : H} (h : 0 < B x x) :
    0 < sigPos B.toQuadraticMap := by
  have hx : x ≠ 0 := fun hx => by simp [hx] at h
  have hle : finrank ℤ (span ℤ {x}) ≤ sigPos B.toQuadraticMap := by
    refine le_sigPos_of_posDef _ fun y hy => ?_
    obtain ⟨a, ha⟩ := mem_span_singleton.1 y.2
    have ha0 : a ≠ 0 := fun ha0 => hy (Subtype.ext (by rw [← ha, ha0, zero_smul]; rfl))
    change 0 < B.toQuadraticMap (y : H)
    rw [← ha, QuadraticMap.map_smul]
    exact mul_pos (mul_self_pos.2 ha0) h
  rw [finrank_span_int_singleton hx] at hle
  omega

theorem sigNeg_pos_of_apply_neg [Module.Free ℤ H] [Module.Finite ℤ H] {x : H} (h : B x x < 0) :
    0 < sigNeg B.toQuadraticMap := by
  rw [sigNeg_eq_sigPos_neg]
  exact sigPos_pos_of_apply_pos (B := -B) (x := x) (neg_pos.2 h)

theorem exists_apply_self_ne_zero [Module.Finite ℤ H] (hB : IsUnimodularForm B) [Nontrivial H] :
    ∃ x : H, B x x ≠ 0 := by
  by_contra! h
  obtain ⟨x, hx⟩ := exists_ne (0 : H)
  refine hx (hB.eq_zero fun y => ?_)
  have h' := h (x + y)
  simp only [map_add, LinearMap.add_apply, h x, h y, hB.symm.eq y x] at h'
  omega

theorem exists_orthogonal_pm_one [Module.Free ℤ H] [Module.Finite ℤ H]
    (hB : IsUnimodularForm B)
    (odd : ∃ t : H, Odd (B t t)) (pos : ∃ x : H, 0 < B x x) (neg : ∃ x : H, B x x < 0) :
    ∃ e₁ e₂ : H, B e₁ e₁ = 1 ∧ B e₂ e₂ = -1 ∧ B e₁ e₂ = 0 := by
  have hs (x y : H) : B x y = B y x := hB.symm.eq x y
  obtain ⟨p, hp⟩ := pos
  obtain ⟨q, hq⟩ := neg
  obtain ⟨x, hx, hxx⟩ := Novikov.QuadraticForms.exists_isotropic_of_indefinite_unimodular B
    hB.symm hB.bijective (sigPos_pos_of_apply_pos hp)
    (sigNeg_pos_of_apply_neg hq)
  obtain ⟨s⟩ := nonempty_isotropicSplitting (ε := 1) (one_mul 1)
    (fun a b => by rw [one_mul, hs]) hB.bijective hx hxx
  obtain ⟨t, ht⟩ := odd
  obtain ⟨y, hxy, m, hm⟩ : ∃ y : H, B s.lam y = 1 ∧ Odd (B y y) := by
    rcases Int.even_or_odd (B s.mu s.mu) with he | ho
    swap
    · exact ⟨s.mu, s.lam_mu, ho⟩
    refine ⟨t + (1 - B s.lam t) • s.mu, ?_, ?_⟩
    · rw [map_add, map_zsmul, s.lam_mu, smul_eq_mul, mul_one]
      ring
    have h : B (t + (1 - B s.lam t) • s.mu) (t + (1 - B s.lam t) • s.mu) =
        B t t + (2 * ((1 - B s.lam t) * B t s.mu) +
          (1 - B s.lam t) * (1 - B s.lam t) * B s.mu s.mu) := by
      simp only [map_add, map_zsmul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
        hs s.mu t]
      ring
    rw [h]
    exact ht.add_even ((even_two_mul _).add (he.mul_left _))
  have hyx : B y s.lam = 1 := by rw [hs, hxy]
  have ll := s.lam_lam
  refine ⟨y - m • s.lam, y - (m + 1) • s.lam, ?_, ?_, ?_⟩ <;>
    simp only [map_sub, map_zsmul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, hxy,
      hyx, ll, hm] <;>
    ring

theorem exists_diagonalBasis_of_odd_indefinite
    [Module.Free ℤ H] [Module.Finite ℤ H] (hB : IsUnimodularForm B)
    (odd : ∃ t : H, Odd (B t t)) (pos : ∃ x : H, 0 < B x x) (neg : ∃ x : H, B x x < 0) :
    ∃ n, Nonempty (DiagonalBasis B n) := by
  induction hr : finrank ℤ H using Nat.strong_induction_on generalizing H with
  | _ r ih =>
    have hs (x y : H) : B x y = B y x := hB.symm.eq x y
    obtain ⟨e₁, e₂, h₁, h₂, h₁₂⟩ := exists_orthogonal_pm_one hB odd pos neg
    have h₂₁ : B e₂ e₁ = 0 := by rw [hs, h₁₂]
    have u₁ : B e₁ e₁ * B e₁ e₁ = 1 := by rw [h₁, one_mul]
    have u₂ : B e₂ e₂ * B e₂ e₂ = 1 := by rw [h₂, neg_mul_neg, one_mul]
    have step (u : H) (hu : B u u * B u u = 1)
        (odd : ∃ t : LinearMap.ker (B u), Odd (complementForm B u t t))
        (pos : ∃ x : LinearMap.ker (B u), 0 < complementForm B u x x)
        (neg : ∃ x : LinearMap.ker (B u), complementForm B u x x < 0) :
        ∃ n, Nonempty (DiagonalBasis B n) := by
      have hlt : finrank ℤ (LinearMap.ker (B u)) < r := by
        have := finrank_complement hu
        omega
      obtain ⟨n, ⟨d⟩⟩ := ih _ hlt (isUnimodularForm_complement hB hu) odd pos neg rfl
      exact ⟨n + 1, nonempty_diagonalBasis_of_complement hB hu d⟩
    have o₁ : ∃ t : LinearMap.ker (B e₂), Odd (complementForm B e₂ t t) :=
      ⟨⟨e₁, h₂₁⟩, by
        rw [complementForm_apply, h₁]
        exact odd_one⟩
    have p₁ : ∃ x : LinearMap.ker (B e₂), 0 < complementForm B e₂ x x :=
      ⟨⟨e₁, h₂₁⟩, by
        rw [complementForm_apply, h₁]
        exact one_pos⟩
    have o₂ : ∃ t : LinearMap.ker (B e₁), Odd (complementForm B e₁ t t) :=
      ⟨⟨e₂, h₁₂⟩, by
        rw [complementForm_apply, h₂]
        exact odd_neg_one⟩
    have n₂ : ∃ x : LinearMap.ker (B e₁), complementForm B e₁ x x < 0 :=
      ⟨⟨e₂, h₁₂⟩, by
        rw [complementForm_apply, h₂]
        exact neg_one_lt_zero⟩
    have hC := isUnimodularForm_complement hB u₁
    set f₂ : LinearMap.ker (B e₁) := ⟨e₂, h₁₂⟩
    have f₂u : complementForm B e₁ f₂ f₂ * complementForm B e₁ f₂ f₂ = 1 := u₂
    have hF := isUnimodularForm_complement hC f₂u
    rcases subsingleton_or_nontrivial (LinearMap.ker (complementForm B e₁ f₂)) with hsub | hnt
    · have d₀ : DiagonalBasis (complementForm (complementForm B e₁) f₂) 0 :=
        { basis := Basis.empty _
          sign := Fin.elim0
          sign_sq := fun i => i.elim0
          gram := fun i => i.elim0 }
      obtain ⟨d₁⟩ := nonempty_diagonalBasis_of_complement hC f₂u d₀
      exact ⟨_, nonempty_diagonalBasis_of_complement hB u₁ d₁⟩
    obtain ⟨y, hy⟩ := exists_apply_self_ne_zero hF
    have y₁ : B e₁ ((y : LinearMap.ker (B e₁)) : H) = 0 := y.1.2
    have y₂ : B e₂ ((y : LinearMap.ker (B e₁)) : H) = 0 := y.2
    rcases lt_or_gt_of_ne hy with h | h
    · exact step e₂ u₂ o₁ p₁ ⟨⟨_, y₂⟩, h⟩
    · exact step e₁ u₁ o₂ ⟨y.1, h⟩ n₂

namespace DiagonalBasis

variable {n : ℕ}

noncomputable def characteristic (d : DiagonalBasis B n) : H := ∑ i, d.basis i

theorem apply_eq_sum (d : DiagonalBasis B n) (x y : H) :
    B x y = ∑ i, d.sign i * (d.basis.repr x i * d.basis.repr y i) := by
  conv_lhs => rw [← d.basis.sum_repr x, ← d.basis.sum_repr y]
  simp only [map_sum, map_zsmul, LinearMap.sum_apply, LinearMap.smul_apply, d.gram, smul_eq_mul,
    mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem even_apply_characteristic_sub (d : DiagonalBasis B n) (x : H) :
    Even (B d.characteristic x - B x x) := by
  have h (i : Fin n) : d.basis.repr d.characteristic i = 1 := by
    rw [characteristic, map_sum, Finsupp.finsetSum_apply]
    simp [Finsupp.single_apply]
  rw [d.apply_eq_sum d.characteristic, d.apply_eq_sum x, ← Finset.sum_sub_distrib]
  refine Finset.even_sum _ fun i _ => ?_
  rw [h, one_mul, ← mul_sub]
  refine Even.mul_left ?_ _
  have e : d.basis.repr x i - d.basis.repr x i * d.basis.repr x i =
      -(d.basis.repr x i * (d.basis.repr x i - 1)) := by ring
  rw [e]
  exact (Int.even_mul_pred_self _).neg

theorem apply_characteristic_self (d : DiagonalBasis B n) :
    B d.characteristic d.characteristic = ∑ i, d.sign i := by
  have h (i : Fin n) : d.basis.repr d.characteristic i = 1 := by
    rw [characteristic, map_sum, Finsupp.finsetSum_apply]
    simp [Finsupp.single_apply]
  rw [d.apply_eq_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [h, mul_one, mul_one]

theorem card_le_sigPos [Module.Finite ℤ H] (d : DiagonalBasis B n) :
    (Finset.univ.filter fun i => d.sign i = 1).card ≤ sigPos B.toQuadraticMap := by
  set s := Finset.univ.filter fun i => d.sign i = 1
  set v : s → H := fun i => d.basis i
  have hv : LinearIndependent ℤ v := d.basis.linearIndependent.comp _ Subtype.val_injective
  have h := le_sigPos_of_posDef B.toQuadraticMap (V := span ℤ (Set.range v)) fun y hy => by
    obtain ⟨c, hc⟩ := (mem_span_range_iff_exists_fun ℤ).1 y.2
    have val : B (y : H) y = ∑ i, c i * c i := by
      rw [← hc]
      simp only [map_sum, map_zsmul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, v,
        d.gram, Subtype.val_inj, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [(Finset.mem_filter.1 i.2).2, mul_one]
    change 0 < B (y : H) y
    rw [val]
    obtain ⟨i, hi⟩ : ∃ i, c i ≠ 0 := by
      by_contra! h
      exact hy (Subtype.ext (by simp [← hc, h]))
    exact Finset.sum_pos' (fun j _ => mul_self_nonneg _)
      ⟨i, Finset.mem_univ _, mul_self_pos.2 hi⟩
  rwa [finrank_span_eq_card hv, Fintype.card_coe] at h

def neg (d : DiagonalBasis B n) : DiagonalBasis (-B) n where
  basis := d.basis
  sign i := -d.sign i
  sign_sq i := by rw [neg_mul_neg, d.sign_sq]
  gram i j := by
    rw [LinearMap.neg_apply, LinearMap.neg_apply, d.gram]
    split <;> simp

theorem signature_eq [Module.Free ℤ H] [Module.Finite ℤ H] (hB : IsUnimodularForm B)
    (d : DiagonalBasis B n) : signature B = ∑ i, d.sign i := by
  have h₁ := d.card_le_sigPos
  have h₂ := d.neg.card_le_sigPos
  rw [show (-B).toQuadraticMap = -B.toQuadraticMap from rfl, ← sigNeg_eq_sigPos_neg] at h₂
  have h := sigPos_add_sigNeg_eq_finrank B hB.symm fun x hx => hB.eq_zero hx
  rw [finrank_eq_card_basis d.basis, Fintype.card_fin] at h
  have sign (i : Fin n) : d.sign i = 1 ∨ d.sign i = -1 := mul_self_eq_one_iff.1 (d.sign_sq i)
  have hneg : (Finset.univ.filter fun i => d.neg.sign i = 1) =
      Finset.univ.filter fun i => ¬d.sign i = 1 := by
    refine Finset.filter_congr fun i _ => ?_
    change -d.sign i = 1 ↔ ¬d.sign i = 1
    rcases sign i with hi | hi <;> simp [hi]
  have hc := Finset.card_filter_add_card_filter_not (s := Finset.univ) fun i => d.sign i = 1
  rw [Finset.card_univ, Fintype.card_fin] at hc
  have hsum : ∑ i, d.sign i = (Finset.univ.filter fun i => d.sign i = 1).card -
      (Finset.univ.filter fun i => ¬d.sign i = 1).card := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => d.sign i = 1),
      Finset.sum_congr rfl fun i hi => (Finset.mem_filter.1 hi).2,
      Finset.sum_congr rfl fun i hi =>
        (sign i).resolve_left (Finset.mem_filter.1 hi).2]
    simp [sub_eq_add_neg]
  rw [hneg] at h₂
  rw [signature, hsum]
  omega

end DiagonalBasis

theorem emod_eight_apply_self_of_characteristic (hB : IsUnimodularForm B) {w w' : H}
    (hw : ∀ x, Even (B w x - B x x)) (hw' : ∀ x, Even (B w' x - B x x)) :
    (8 : ℤ) ∣ B w' w' - B w w := by
  have hs (x y : H) : B x y = B y x := hB.symm.eq x y
  have half (x : H) : ∃ c, B (w' - w) x = 2 * c := by
    have h := (hw' x).sub (hw x)
    rw [sub_sub_sub_cancel_right, ← LinearMap.sub_apply, ← map_sub] at h
    exact h.two_dvd
  choose c hc using half
  have cadd (x y : H) : c (x + y) = c x + c y := by
    have := hc (x + y)
    rw [map_add, hc x, hc y] at this
    omega
  obtain ⟨z, hz⟩ := hB.bijective.2 (AddMonoidHom.mk' c cadd).toIntLinearMap
  have e : w' = w + (2 : ℤ) • z := by
    refine eq_add_of_sub_eq' (sub_eq_zero.1 (hB.eq_zero fun x => ?_))
    have hzx : B z x = c x := LinearMap.congr_fun hz x
    rw [map_sub, LinearMap.sub_apply, map_zsmul, LinearMap.smul_apply, hc, hzx, smul_eq_mul,
      sub_self]
  have h := (hw z).two_dvd
  have expand : B w' w' - B w w = 4 * (B w z - B z z) + 8 * B z z := by
    rw [e]
    simp only [map_add, map_zsmul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      hs z w]
    ring
  rw [expand]
  omega

theorem eight_dvd_signature [Module.Free ℤ H]
    [Module.Finite ℤ H] (hB : IsUnimodularForm B) (even : ∀ x, Even (B x x)) :
    (8 : ℤ) ∣ signature B := by
  let J : LinearMap.BilinForm ℤ (ULift.{u} (ℤ × ℤ)) :=
    (LinearMap.mul ℤ ℤ).compl₁₂ (LinearMap.fst ℤ ℤ ℤ ∘ₗ ULift.moduleEquiv.toLinearMap)
        (LinearMap.fst ℤ ℤ ℤ ∘ₗ ULift.moduleEquiv.toLinearMap) -
      (LinearMap.mul ℤ ℤ).compl₁₂ (LinearMap.snd ℤ ℤ ℤ ∘ₗ ULift.moduleEquiv.toLinearMap)
        (LinearMap.snd ℤ ℤ ℤ ∘ₗ ULift.moduleEquiv.toLinearMap)
  have Japply (p q : ULift.{u} (ℤ × ℤ)) : J p q = p.down.1 * q.down.1 - p.down.2 * q.down.2 :=
    rfl
  have hJ : IsUnimodularForm J := by
    refine ⟨⟨fun p q => ?_⟩, ?_, ?_⟩
    · change J p q = J q p
      rw [Japply, Japply]
      ring
    · refine (injective_iff_map_eq_zero _).2 fun p hp => ?_
      have h₁ := LinearMap.congr_fun hp ⟨(1, 0)⟩
      have h₂ := LinearMap.congr_fun hp ⟨(0, 1)⟩
      rw [Japply] at h₁ h₂
      simp only [mul_one, mul_zero, sub_zero, zero_sub, LinearMap.zero_apply,
        neg_eq_zero] at h₁ h₂
      exact ULift.down_injective (Prod.ext h₁ h₂)
    · intro f
      refine ⟨⟨(f ⟨(1, 0)⟩, -f ⟨(0, 1)⟩)⟩, LinearMap.ext fun p => ?_⟩
      have hp : p = p.down.1 • (⟨(1, 0)⟩ : ULift.{u} (ℤ × ℤ)) + p.down.2 • ⟨(0, 1)⟩ := by
        refine ULift.down_injective (Prod.ext ?_ ?_) <;> simp
      rw [Japply]
      conv_rhs => rw [hp, map_add, map_zsmul, map_zsmul]
      simp only [smul_eq_mul]
      ring
  have hE : IsUnimodularForm (sumForm B J) := by
    refine ⟨⟨fun x y => ?_⟩, ?_, ?_⟩
    · change sumForm B J x y = sumForm B J y x
      rw [sumForm_apply, sumForm_apply, hB.symm.eq, hJ.symm.eq]
    · refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
      refine Prod.ext (hB.eq_zero fun y => ?_) (hJ.eq_zero fun y => ?_)
      · simpa [sumForm_apply] using LinearMap.congr_fun hx (y, 0)
      · simpa [sumForm_apply] using LinearMap.congr_fun hx (0, y)
    · intro f
      obtain ⟨a, ha⟩ := hB.bijective.2 (f ∘ₗ LinearMap.inl ℤ _ _)
      obtain ⟨b, hb⟩ := hJ.bijective.2 (f ∘ₗ LinearMap.inr ℤ _ _)
      refine ⟨(a, b), LinearMap.ext fun x => ?_⟩
      rw [sumForm_apply, ha, hb, LinearMap.comp_apply, LinearMap.comp_apply, ← map_add]
      simp
  set ep : H × ULift.{u} (ℤ × ℤ) := (0, ⟨(1, 0)⟩)
  set em : H × ULift.{u} (ℤ × ℤ) := (0, ⟨(0, 1)⟩)
  have hp : sumForm B J ep ep = 1 := by simp [ep, sumForm_apply, Japply]
  have hm : sumForm B J em em = -1 := by simp [em, sumForm_apply, Japply]
  obtain ⟨n, ⟨d⟩⟩ := exists_diagonalBasis_of_odd_indefinite hE
    ⟨ep, by rw [hp]; exact odd_one⟩ ⟨ep, by rw [hp]; exact one_pos⟩
    ⟨em, by rw [hm]; exact neg_one_lt_zero⟩
  have hw : ∀ x, Even (sumForm B J (ep + em) x - sumForm B J x x) := by
    intro x
    have h : sumForm B J (ep + em) x = x.2.down.1 - x.2.down.2 := by
      simp [ep, em, sumForm_apply, Japply, sub_eq_add_neg]
    rw [h, sumForm_apply, Japply]
    have h₁ := Int.even_mul_pred_self x.2.down.1
    have h₂ := Int.even_mul_pred_self x.2.down.2
    have e : x.2.down.1 - x.2.down.2 - (B x.1 x.1 + (x.2.down.1 * x.2.down.1 -
        x.2.down.2 * x.2.down.2)) = -(x.2.down.1 * (x.2.down.1 - 1)) +
        x.2.down.2 * (x.2.down.2 - 1) - B x.1 x.1 := by ring
    rw [e]
    exact (h₁.neg.add h₂).sub (even x.1)
  have hww : sumForm B J (ep + em) (ep + em) = 0 := by
    simp [ep, em, sumForm_apply, Japply]
  have h8 := emod_eight_apply_self_of_characteristic hE hw d.even_apply_characteristic_sub
  rw [hww, sub_zero, d.apply_characteristic_self, ← d.signature_eq hE] at h8
  have hJsig : signature J = 0 := by
    let e : ULift.{u} (ℤ × ℤ) ≃ₗ[ℤ] ULift.{u} (ℤ × ℤ) :=
      { toFun := fun p => ⟨p.down.swap⟩
        invFun := fun p => ⟨p.down.swap⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have h := signature_congr (B := J) (B₁ := -J) e fun a b => by
      rw [LinearMap.neg_apply, LinearMap.neg_apply, Japply, Japply]
      change _ = -(a.down.2 * b.down.2 - a.down.1 * b.down.1)
      ring
    rw [signature_neg] at h
    omega
  rwa [signature_sumForm hB.symm hJ.symm (fun _ h => hB.eq_zero h) (fun _ h => hJ.eq_zero h),
    hJsig, add_zero] at h8

end Novikov.Wall
