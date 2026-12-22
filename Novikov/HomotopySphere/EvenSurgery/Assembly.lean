module

public import Novikov.HomotopySphere.EvenSurgery.ArfLattice

@[expose] public section

namespace Novikov.HomotopySphere.EvenSurgery

open Submodule Module AddSubgroup Function

universe u v w

theorem finite_isAddCyclic_closure_of_invariant {A : Type w} [AddCommGroup A] {F : Type v}
    (d : F → A) (σ : F → ℤ) (hsum : ∀ x y, ∃ z, d z = d x + d y ∧ σ z = σ x + σ y)
    (hneg : ∀ x, ∃ z, d z = -d x ∧ σ z = -σ x) (hzero : ∀ x, σ x = 0 → d x = 0)
    (hne : ∃ x, d x = 0 ∧ σ x ≠ 0) :
    Finite (closure (Set.range d)) ∧ IsAddCyclic (closure (Set.range d)) := by
  obtain ⟨x₀, hd₀, hσ₀⟩ := hne
  have h0 : ∃ z, d z = 0 ∧ σ z = 0 := by
    obtain ⟨y, hy, hy'⟩ := hneg x₀
    obtain ⟨z, hz, hz'⟩ := hsum x₀ y
    exact ⟨z, by rw [hz, hy, add_neg_cancel], by rw [hz', hy', add_neg_cancel]⟩
  let G : AddSubgroup (ℤ × A) :=
    { carrier := Set.range fun x => (σ x, d x)
      add_mem' := by
        rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
        obtain ⟨z, hz, hz'⟩ := hsum x y
        exact ⟨z, Prod.ext hz' hz⟩
      zero_mem' := by
        obtain ⟨z, hz, hz'⟩ := h0
        exact ⟨z, Prod.ext hz' hz⟩
      neg_mem' := by
        rintro _ ⟨x, rfl⟩
        obtain ⟨z, hz, hz'⟩ := hneg x
        exact ⟨z, Prod.ext hz' hz⟩ }
  let S : AddSubgroup ℤ := G.map (AddMonoidHom.fst ℤ A)
  have key : ∀ x y, σ x = σ y → d x = d y := fun x y h => by
    have hmem : (σ x, d x) - (σ y, d y) ∈ G := G.sub_mem ⟨x, rfl⟩ ⟨y, rfl⟩
    obtain ⟨z, hz⟩ := hmem
    have h₁ : σ z = 0 := (congrArg Prod.fst hz).trans (sub_eq_zero.2 h)
    exact sub_eq_zero.1 ((congrArg Prod.snd hz).symm.trans (hzero z h₁))
  have hS : ∀ s : S, ∃ x, σ x = s := by
    rintro ⟨s, p, ⟨x, rfl⟩, rfl⟩
    exact ⟨x, rfl⟩
  choose r hr using hS
  have hmemS : ∀ x, σ x ∈ S := fun x => ⟨_, ⟨x, rfl⟩, rfl⟩
  let f : S →+ A := AddMonoidHom.mk' (fun s => d (r s)) fun a b => by
    obtain ⟨z, hz, hz'⟩ := hsum (r a) (r b)
    rw [← hz]
    refine key _ _ ?_
    rw [hr, hz', hr, hr, AddSubgroup.coe_add]
  have hf : ∀ x, f ⟨σ x, hmemS x⟩ = d x := fun x => key _ _ (hr _)
  have hrange : closure (Set.range d) = f.range := by
    refine le_antisymm ((closure_le _).2 ?_) ?_
    · rintro _ ⟨x, rfl⟩
      exact ⟨_, hf x⟩
    · rintro _ ⟨s, rfl⟩
      exact subset_closure ⟨r s, rfl⟩
  have hcyc : IsAddCyclic f.range :=
    isAddCyclic_of_surjective f.rangeRestrict f.rangeRestrict_surjective
  have hfin : Finite f.range := by
    obtain ⟨g, hg⟩ := IsAddCyclic.exists_generator (α := f.range)
    obtain ⟨t, ht⟩ := g.2
    have htor : σ x₀ • f t = 0 := by
      have e : σ x₀ • t = (t : ℤ) • (⟨σ x₀, hmemS x₀⟩ : S) := by
        apply Subtype.ext
        simp [mul_comm]
      rw [← map_zsmul, e, map_zsmul, hf, hd₀, smul_zero]
    have hg0 : IsOfFinAddOrder g := by
      refine isOfFinAddOrder_iff_zsmul_eq_zero.2 ⟨σ x₀, hσ₀, Subtype.ext ?_⟩
      rw [AddSubgroup.coe_zsmul, ← ht, htor, ZeroMemClass.coe_zero]
    have htop : zmultiples g = ⊤ := eq_top_iff.2 fun y _ => hg y
    have := hg0.finite_zmultiples
    rw [htop] at this
    exact Finite.of_equiv _ AddSubgroup.topEquiv.toEquiv
  rw [hrange]
  exact ⟨hfin, hcyc⟩

section Signature

variable {H : Type u} [AddCommGroup H] [Module.Free ℤ H] [Module.Finite ℤ H]

theorem finrank_span_int_singleton {v : H} (hv : v ≠ 0) : finrank ℤ (span ℤ {v}) = 1 := by
  have h := finrank_span_eq_card (R := ℤ)
    (LinearIndependent.of_subsingleton (v := fun _ : Fin 1 => v) 0 hv)
  rwa [Set.range_const, Fintype.card_fin] at h

theorem finrank_sup_of_disjoint {P N : Submodule ℤ H} (h : Disjoint P N) :
    finrank ℤ (P ⊔ N : Submodule ℤ H) = finrank ℤ P + finrank ℤ N := by
  have hinj : Injective (P.subtype.coprod N.subtype) := by
    refine LinearMap.ker_eq_bot.1 ?_
    rw [LinearMap.ker_coprod_of_disjoint_range _ _ (by simpa using h), Submodule.ker_subtype,
      Submodule.ker_subtype, Submodule.prod_bot]
  have he := LinearMap.finrank_range_of_inj hinj
  rwa [LinearMap.range_coprod, Submodule.range_subtype, Submodule.range_subtype,
    finrank_prod] at he

theorem sigPos_add_sigNeg_eq_finrank (B : LinearMap.BilinForm ℤ H) (hB : B.IsSymm)
    (hnd : ∀ x, (∀ y, B x y = 0) → x = 0) :
    sigPos B.toQuadraticMap + sigNeg B.toQuadraticMap = finrank ℤ H := by
  set Q := B.toQuadraticMap with hQ
  have hQv : ∀ v, Q v = B v v := fun v => rfl
  obtain ⟨P, hP, hPpos⟩ := exists_finrank_eq_sigPos_and_posDef (Q := Q)
  have disj : ∀ N : Submodule ℤ H, (∀ v ∈ N, v ≠ 0 → Q v < 0) → Disjoint P N := by
    refine fun N hN => disjoint_def.2 fun v hvP hvN => ?_
    by_contra hv
    have h₁ : 0 < Q v := hPpos ⟨v, hvP⟩ (by simpa using hv)
    exact absurd (hN v hvN hv) (not_lt.2 h₁.le)
  have dim : ∀ N : Submodule ℤ H, Disjoint P N →
      finrank ℤ (P ⊔ N : Submodule ℤ H) = finrank ℤ P + finrank ℤ N := fun N h =>
    finrank_sup_of_disjoint h
  have upper : sigPos Q + sigNeg Q ≤ finrank ℤ H := by
    obtain ⟨N, hN, hNneg⟩ := exists_finrank_eq_sigNeg_and_negDef (Q := Q)
    have hdis : Disjoint P N := disj N fun v hv hv0 => by
      have h : 0 < -Q v := hNneg ⟨v, hv⟩ (by simpa using hv0)
      omega
    rw [← hP, ← hN, ← dim N hdis]
    exact Submodule.finrank_le _
  let b := Module.finBasis ℤ P
  let φ : H →ₗ[ℤ] (Fin (finrank ℤ P) → ℤ) := LinearMap.pi fun i => B (b i)
  set N := LinearMap.ker φ with hNdef
  have horth : ∀ v ∈ N, ∀ p ∈ P, B p v = 0 := by
    intro v hv p hp
    have h : (B.flip v).comp P.subtype = 0 := by
      refine b.ext fun i => ?_
      exact congrFun (LinearMap.mem_ker.1 hv) i
    exact LinearMap.congr_fun h ⟨p, hp⟩
  have hNrank : finrank ℤ H ≤ finrank ℤ P + finrank ℤ N := by
    have h₁ := φ.finrank_range_add_finrank_ker
    have h₂ : finrank ℤ (LinearMap.range φ) ≤ finrank ℤ P :=
      (Submodule.finrank_le _).trans (finrank_fin_fun ℤ).le
    rw [hNdef]
    omega
  have hle : ∀ v ∈ N, Q v ≤ 0 := by
    intro v hv
    by_contra! hc
    have hv0 : v ≠ 0 := fun h => by simp [h] at hc
    have hdis : Disjoint P (span ℤ {v}) := by
      refine disjoint_def.2 fun x hxP hx => ?_
      obtain ⟨a, rfl⟩ := mem_span_singleton.1 hx
      have h := horth v hv _ hxP
      rw [map_smul, LinearMap.smul_apply, smul_eq_mul, ← hQv] at h
      rw [(mul_eq_zero.1 h).resolve_right hc.ne', zero_smul]
    have h1 : finrank ℤ (span ℤ {v}) = 1 := finrank_span_int_singleton hv0
    have h2 : finrank ℤ (P ⊔ span ℤ {v} : Submodule ℤ H) ≤ sigPos Q := by
      refine le_sigPos_of_posDef Q (V := P ⊔ span ℤ {v}) fun y hy => ?_
      obtain ⟨p, hp, q, hq, hpq⟩ := mem_sup.1 y.2
      obtain ⟨a, rfl⟩ := mem_span_singleton.1 hq
      have hy0 : (y : H) ≠ 0 := fun h => hy (Subtype.ext h)
      have e : Q (y : H) = Q p + a * a * Q v := by
        have h₁ := horth v hv p hp
        have h₂ : B v p = 0 := (hB.eq _ _).trans h₁
        rw [← hpq]
        simp only [hQv, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
          smul_eq_mul, h₁, h₂]
        ring
      change 0 < Q (y : H)
      rw [e]
      by_cases hp0 : p = 0
      · have ha : a ≠ 0 := fun h => hy0 (by rw [← hpq, hp0, h, zero_smul, add_zero])
        rw [hp0, QuadraticMap.map_zero, zero_add]
        exact mul_pos (mul_self_pos.2 ha) hc
      · have h₁ : 0 < Q p := hPpos ⟨p, hp⟩ (by simpa using hp0)
        exact add_pos_of_pos_of_nonneg h₁ (mul_nonneg (mul_self_nonneg a) hc.le)
    rw [dim _ hdis, h1, hP] at h2
    omega
  have hneg : ∀ v ∈ N, v ≠ 0 → Q v < 0 := by
    intro v hv hv0
    refine lt_of_le_of_ne (hle v hv) fun h0 => hv0 (hnd v fun h => ?_)
    have h1 : ∀ w ∈ N, B v w = 0 := by
      intro w hw
      have key : ∀ t : ℤ, 2 * t * B v w + B w w ≤ 0 := by
        intro t
        have h₁ := hle _ (N.add_mem (N.smul_mem t hv) hw)
        have h₂ : B v v = 0 := h0
        have e : Q (t • v + w) = 2 * t * B v w + B w w := by
          simp only [hQv, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
            smul_eq_mul, h₂, hB.eq w v]
          ring
        rwa [e] at h₁
      by_contra hc
      have h₁ := key (|B w w| * B v w + B v w)
      have h₂ := neg_abs_le (B w w)
      have h₃ : 1 ≤ B v w * B v w := by
        have := mul_self_pos.2 hc
        omega
      have h₄ : |B w w| + 1 ≤ (|B w w| + 1) * (B v w * B v w) :=
        le_mul_of_one_le_right (by positivity) h₃
      have h₅ : (|B w w| * B v w + B v w) * B v w = (|B w w| + 1) * (B v w * B v w) := by ring
      nlinarith [abs_nonneg (B w w)]
    have hdis : Disjoint P N := by
      refine disjoint_def.2 fun x hxP hxN => ?_
      by_contra hx
      have h₁ : 0 < Q x := hPpos ⟨x, hxP⟩ (by simpa using hx)
      exact absurd (hle x hxN) (not_le.2 h₁)
    have hfull : finrank ℤ (P ⊔ N : Submodule ℤ H) = finrank ℤ H :=
      le_antisymm (Submodule.finrank_le _) (hNrank.trans (dim N hdis).ge)
    obtain ⟨a, ha, hah⟩ : ∃ a : ℤ, a ≠ 0 ∧ a • h ∈ P ⊔ N := by
      by_contra! hc
      have hd : Disjoint (P ⊔ N) (span ℤ {h}) := by
        refine disjoint_def.2 fun x hx hx' => ?_
        obtain ⟨a, rfl⟩ := mem_span_singleton.1 hx'
        by_contra h0'
        exact hc a (fun ha => h0' (by rw [ha, zero_smul])) hx
      have hh : h ≠ 0 := fun e => hc 1 one_ne_zero (by simp [e])
      have h₁ := finrank_sup_of_disjoint hd
      rw [finrank_span_int_singleton hh, hfull] at h₁
      have h₂ := Submodule.finrank_le (P ⊔ N ⊔ span ℤ {h})
      omega
    obtain ⟨p, hp, n, hn, hpn⟩ := mem_sup.1 hah
    have h₂ : B v p = 0 := (hB.eq _ _).trans (horth v hv p hp)
    have h₃ : a * B v h = 0 := by
      rw [← smul_eq_mul, ← map_smul, ← hpn, map_add, h₂, h1 n hn, add_zero]
    exact (mul_eq_zero.1 h₃).resolve_left ha
  have lower : finrank ℤ N ≤ sigNeg Q := by
    refine le_sigNeg_of_negDef Q (V := N) fun y hy => ?_
    have h : Q (y : H) < 0 := hneg y y.2 fun h => hy (Subtype.ext h)
    change 0 < -Q (y : H)
    omega
  omega

variable {H₁ H₂ : Type u} [AddCommGroup H₁] [Module.Free ℤ H₁] [Module.Finite ℤ H₁]
  [AddCommGroup H₂] [Module.Free ℤ H₂] [Module.Finite ℤ H₂]

noncomputable def signature (B : LinearMap.BilinForm ℤ H) : ℤ :=
  sigPos B.toQuadraticMap - sigNeg B.toQuadraticMap

omit [Module.Free ℤ H] [Module.Finite ℤ H] [Module.Free ℤ H₁] [Module.Finite ℤ H₁] in
theorem signature_congr {B : LinearMap.BilinForm ℤ H} {B₁ : LinearMap.BilinForm ℤ H₁}
    (e : H ≃ₗ[ℤ] H₁) (h : ∀ a b, B a b = B₁ (e a) (e b)) : signature B = signature B₁ := by
  have he : QuadraticMap.Equivalent B.toQuadraticMap B₁.toQuadraticMap :=
    ⟨{ e with map_app' := fun a => (h a a).symm }⟩
  rw [signature, signature, he.sigPos_eq, he.sigNeg_eq]

omit [Module.Free ℤ H] in
theorem signature_neg (B : LinearMap.BilinForm ℤ H) : signature (-B) = -signature B := by
  have e : (-B).toQuadraticMap = -B.toQuadraticMap := rfl
  rw [signature, signature, sigNeg_eq_sigPos_neg, sigNeg_eq_sigPos_neg, e, neg_neg, neg_sub]

theorem le_sigPos_sumForm (B₁ : LinearMap.BilinForm ℤ H₁) (B₂ : LinearMap.BilinForm ℤ H₂) :
    sigPos B₁.toQuadraticMap + sigPos B₂.toQuadraticMap ≤
      sigPos (sumForm B₁ B₂).toQuadraticMap := by
  obtain ⟨P₁, hP₁, h₁⟩ := exists_finrank_eq_sigPos_and_posDef (Q := B₁.toQuadraticMap)
  obtain ⟨P₂, hP₂, h₂⟩ := exists_finrank_eq_sigPos_and_posDef (Q := B₂.toQuadraticMap)
  let f : P₁ × P₂ →ₗ[ℤ] H₁ × H₂ := P₁.subtype.prodMap P₂.subtype
  have hf : Injective f := Prod.map_injective.2 ⟨P₁.injective_subtype, P₂.injective_subtype⟩
  have h := le_sigPos_of_posDef (sumForm B₁ B₂).toQuadraticMap (V := LinearMap.range f)
    (by
      rintro ⟨_, p, rfl⟩ hp
      have hp0 : p ≠ 0 := fun h => hp (Subtype.ext (show f p = 0 by rw [h, map_zero]))
      have nonneg₁ : 0 ≤ B₁ (p.1 : H₁) p.1 := by
        rcases eq_or_ne p.1 0 with h | h
        · simp [h]
        · exact (h₁ p.1 h).le
      have nonneg₂ : 0 ≤ B₂ (p.2 : H₂) p.2 := by
        rcases eq_or_ne p.2 0 with h | h
        · simp [h]
        · exact (h₂ p.2 h).le
      change 0 < B₁ (p.1 : H₁) p.1 + B₂ (p.2 : H₂) p.2
      rcases eq_or_ne p.1 0 with h | h
      · have h' : p.2 ≠ 0 := fun h' => hp0 (Prod.ext h h')
        exact add_pos_of_nonneg_of_pos nonneg₁ (h₂ p.2 h')
      · exact add_pos_of_pos_of_nonneg (h₁ p.1 h) nonneg₂)
  rw [LinearMap.finrank_range_of_inj hf, finrank_prod, hP₁, hP₂] at h
  exact h

theorem signature_sumForm {B₁ : LinearMap.BilinForm ℤ H₁} {B₂ : LinearMap.BilinForm ℤ H₂}
    (s₁ : B₁.IsSymm) (s₂ : B₂.IsSymm) (n₁ : ∀ x, (∀ y, B₁ x y = 0) → x = 0)
    (n₂ : ∀ x, (∀ y, B₂ x y = 0) → x = 0) :
    signature (sumForm B₁ B₂) = signature B₁ + signature B₂ := by
  have s : (sumForm B₁ B₂).IsSymm := ⟨fun x y => by
    rw [sumForm_apply, sumForm_apply, s₁.eq, s₂.eq]⟩
  have n : ∀ x, (∀ y, sumForm B₁ B₂ x y = 0) → x = 0 := fun x hx =>
    Prod.ext (n₁ _ fun y => by simpa [sumForm_apply] using hx (y, 0))
      (n₂ _ fun y => by simpa [sumForm_apply] using hx (0, y))
  have hp := le_sigPos_sumForm B₁ B₂
  have hn : sigNeg B₁.toQuadraticMap + sigNeg B₂.toQuadraticMap ≤
      sigNeg (sumForm B₁ B₂).toQuadraticMap := by
    have e : (sumForm (-B₁) (-B₂)).toQuadraticMap = -(sumForm B₁ B₂).toQuadraticMap := by
      ext x
      change -B₁ x.1 x.1 + -B₂ x.2 x.2 = -(B₁ x.1 x.1 + B₂ x.2 x.2)
      rw [neg_add]
    have h := le_sigPos_sumForm (-B₁) (-B₂)
    rwa [e, ← sigNeg_eq_sigPos_neg, show (-B₁).toQuadraticMap = -B₁.toQuadraticMap from rfl,
      show (-B₂).toQuadraticMap = -B₂.toQuadraticMap from rfl, ← sigNeg_eq_sigPos_neg,
      ← sigNeg_eq_sigPos_neg] at h
  have h := sigPos_add_sigNeg_eq_finrank _ s n
  have h₁ := sigPos_add_sigNeg_eq_finrank _ s₁ n₁
  have h₂ := sigPos_add_sigNeg_eq_finrank _ s₂ n₂
  rw [finrank_prod] at h
  simp only [signature]
  omega

end Signature

section Reductions

variable {A : Type w} [AddCommGroup A] {F : Type v} (d : F → A) {H : F → Type u}
  [∀ x, AddCommGroup (H x)] [∀ x, Module.Free ℤ (H x)] [∀ x, Module.Finite ℤ (H x)]
  (B : ∀ x, LinearMap.BilinForm ℤ (H x))

theorem eq_zero_of_signature_zero
    (hsymm : ∀ x, (B x).IsSymm) (hunim : ∀ x, Bijective (B x))
    (surgery : ∀ x (s : IsotropicSplitting (B x) 1), ∃ y, d y = d x ∧
      ∃ e : H y ≃ₗ[ℤ] s.rest, ∀ a b, B y a b = s.restForm (e a) (e b))
    (base : ∀ x, Subsingleton (H x) → d x = 0) (x : F) (hσ : signature (B x) = 0) : d x = 0 := by
  induction hr : finrank ℤ (H x) using Nat.strong_induction_on generalizing x with
  | _ r ih =>
    cases subsingleton_or_nontrivial (H x) with
    | inl h => exact base x h
    | inr h =>
      have hσ' : sigPos (B x).toQuadraticMap = sigNeg (B x).toQuadraticMap := by
        rw [signature] at hσ
        omega
      obtain ⟨n, ⟨b⟩⟩ := exists_hyperbolicBasis_of_signature_zero (B x) (hsymm x)
        (hunim x) hσ'
      cases n with
      | zero =>
        have htop := b.span_eq_top
        rw [Set.range_eq_empty, Set.range_eq_empty, Set.union_empty, span_empty] at htop
        exact absurd htop bot_ne_top
      | succ n =>
        have hsym : ∀ x_1 y, B x y x_1 = 1 * B x x_1 y := fun a c => by
          rw [one_mul, (hsymm x).eq]
        let s : IsotropicSplitting (B x) 1 :=
          ⟨b.lam 0, b.mu 0, b.lam_lam 0 0, by simp [b.lam_mu], by
            rw [hsym, one_mul, b.lam_mu]
            simp⟩
        obtain ⟨y, hy, e, he⟩ := surgery x s
        rw [← hy]
        have h₁ := s.sigPos_restForm_add_one hsym
        have h₂ := s.sigNeg_restForm_add_one hsym
        have h₃ := s.finrank_rest (one_mul 1)
        refine ih _ (by rw [e.finrank_eq]; omega) y ?_ rfl
        rw [signature_congr e he, signature]
        omega

end Reductions

section Restrict

variable {H : Type u} [AddCommGroup H] {H' : Type*} [AddCommGroup H']
  {B : LinearMap.BilinForm ℤ H} {B' : LinearMap.BilinForm ℤ H'} {ι : Type*} [DecidableEq ι]

def SymplecticBasis.comap (b : SymplecticBasis B' ι) (e : H ≃ₗ[ℤ] H')
    (h : ∀ a c, B a c = B' (e a) (e c)) : SymplecticBasis B ι where
  lam i := e.symm (b.lam i)
  mu i := e.symm (b.mu i)
  lam_lam i j := by simp [h, b.lam_lam]
  lam_mu i j := by simp [h, b.lam_mu]
  mu_mu i j := by simp [h, b.mu_mu]
  span_eq_top := by
    have himage : Set.range (fun i => e.symm (b.lam i)) ∪ Set.range (fun i => e.symm (b.mu i)) =
        e.symm.toLinearMap '' (Set.range b.lam ∪ Set.range b.mu) := by
      rw [Set.image_union, ← Set.range_comp, ← Set.range_comp]
      rfl
    rw [himage, span_image, b.span_eq_top, Submodule.map_top, LinearEquiv.range]

def SymplecticBasis.restrict {n : ℕ} (b : SymplecticBasis B (Fin (n + 1)))
    (s : IsotropicSplitting B (-1)) (hl : s.lam = b.lam 0) (hm : s.mu = b.mu 0)
    (hB : B.IsAlt) : SymplecticBasis s.restForm (Fin n) :=
  have hlam (i : Fin n) : b.lam i.succ ∈ s.rest := by
    refine ⟨?_, ?_⟩
    · change B s.lam (b.lam i.succ) = 0
      rw [hl, b.lam_lam]
    · change B s.mu (b.lam i.succ) = 0
      rw [hm, b.pairing_mu_lam hB, ite_eq_right (Fin.succ_ne_zero i), neg_zero]
  have hmu (i : Fin n) : b.mu i.succ ∈ s.rest := by
    refine ⟨?_, ?_⟩
    · change B s.lam (b.mu i.succ) = 0
      rw [hl, b.lam_mu, ite_eq_right (Fin.succ_ne_zero i).symm]
    · change B s.mu (b.mu i.succ) = 0
      rw [hm, b.mu_mu]
  { lam := fun i => ⟨b.lam i.succ, hlam i⟩
    mu := fun i => ⟨b.mu i.succ, hmu i⟩
    lam_lam := fun i j => b.lam_lam _ _
    lam_mu := fun i j => by
      change B (b.lam i.succ) (b.mu j.succ) = _
      simp [b.lam_mu]
    mu_mu := fun i j => b.mu_mu _ _
    span_eq_top := by
      refine eq_top_iff.2 fun x _ => ?_
      set S := span ℤ (Set.range (fun i => (⟨b.lam i.succ, hlam i⟩ : s.rest)) ∪
        Set.range fun i => ⟨b.mu i.succ, hmu i⟩) with hS
      have hε : (-1 : ℤ) * -1 = 1 := by norm_num
      let p : H →ₗ[ℤ] s.rest := s.proj.codRestrict s.rest (s.proj_mem hε)
      have hp : ∀ y : s.rest, p y = y := fun y => Subtype.ext (s.proj_of_mem y.2)
      have key : span ℤ (Set.range b.lam ∪ Set.range b.mu) ≤ S.comap p := by
        refine span_le.2 ?_
        rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
        · induction i using Fin.cases with
          | zero =>
            have e : p (b.lam 0) = 0 := Subtype.ext (by rw [← hl]; exact s.proj_lam hε)
            exact show p (b.lam 0) ∈ S from e ▸ S.zero_mem
          | succ i =>
            exact show p (b.lam i.succ) ∈ S from
              hp ⟨_, hlam i⟩ ▸ subset_span (Or.inl ⟨i, rfl⟩)
        · induction i using Fin.cases with
          | zero =>
            have e : p (b.mu 0) = 0 := Subtype.ext (by rw [← hm]; exact s.proj_mu)
            exact show p (b.mu 0) ∈ S from e ▸ S.zero_mem
          | succ i =>
            exact show p (b.mu i.succ) ∈ S from
              hp ⟨_, hmu i⟩ ▸ subset_span (Or.inr ⟨i, rfl⟩)
      rw [b.span_eq_top] at key
      exact hp x ▸ key (Submodule.mem_top (x := (x : H))) }

end Restrict

section ArfReductions

variable {A : Type w} [AddCommGroup A] {F : Type v} (d : F → A) {H : F → Type u}
  [∀ x, AddCommGroup (H x)] {B : ∀ x, LinearMap.BilinForm ℤ (H x)}
  (ψ : ∀ x, IntegralRefinement (B x))

theorem eq_zero_of_isotropic_basis
    (surgery : ∀ x (s : IsotropicSplitting (B x) (-1)), (ψ x).toFun s.lam = 0 → ∃ y, d y = d x ∧
      ∃ e : H y ≃ₗ[ℤ] s.rest, (∀ a b, B y a b = s.restForm (e a) (e b)) ∧
        ∀ a, (ψ y).toFun a = (ψ x).toFun (e a))
    (base : ∀ x, Subsingleton (H x) → d x = 0) {n : ℕ} (x : F)
    (b : SymplecticBasis (B x) (Fin n)) (h : ∀ i, (ψ x).toFun (b.lam i) = 0) : d x = 0 := by
  induction n generalizing x with
  | zero =>
    refine base x (subsingleton_of_forall_eq 0 fun a => ?_)
    have htop := b.span_eq_top
    rw [Set.range_eq_empty, Set.range_eq_empty, Set.union_empty, span_empty] at htop
    exact (mem_bot ℤ).1 (htop ▸ Submodule.mem_top)
  | succ n ih =>
    have hB := (ψ x).isAlt
    let s : IsotropicSplitting (B x) (-1) :=
      ⟨b.lam 0, b.mu 0, b.lam_lam 0 0, by simp [b.lam_mu], by
        rw [b.pairing_mu_lam hB]
        simp⟩
    obtain ⟨y, hy, e, hBe, hψ⟩ := surgery x s (h 0)
    rw [← hy]
    refine ih y ((b.restrict s rfl rfl hB).comap e hBe) fun i => ?_
    rw [hψ]
    change (ψ x).toFun (e (e.symm _)) = 0
    rw [e.apply_symm_apply]
    exact h i.succ

end ArfReductions

end Novikov.HomotopySphere.EvenSurgery
