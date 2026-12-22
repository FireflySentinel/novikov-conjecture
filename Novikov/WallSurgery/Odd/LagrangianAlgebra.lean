module

public import Novikov.WallSurgery.Odd.Lagrangians

@[expose] public section

noncomputable section

open Set Function Matrix MulOpposite
open scoped Matrix

namespace Novikov.WallSurgery.Odd

open Novikov.Wall

variable {d k : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

local notation "w" => (1 : Multiplicative (Fin d → ℤ) →* ℤˣ)

local notation "Λ" => OrientedGroupRing w

theorem coeff_star (s : Λ) (g : Multiplicative (Fin d → ℤ)) :
    (OrientedGroupRing.toGroupRing (star s)).coeff g =
      (OrientedGroupRing.toGroupRing s).coeff g⁻¹ := by
  suffices h : ∀ b : MonoidAlgebra ℤ (Multiplicative (Fin d → ℤ)),
      (OrientedGroupRing.bar w b).unop.coeff g = b.coeff g⁻¹ from h s
  intro b
  induction b using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy =>
    simp only [map_add, unop_add, MonoidAlgebra.coeff_add, Finsupp.add_apply, hx, hy]
  | single a n =>
    classical
    rw [OrientedGroupRing.bar_single, MulOpposite.unop_op, MonoidHom.one_apply, Units.val_one,
      one_mul,
      MonoidAlgebra.coeff_single, MonoidAlgebra.coeff_single, Finsupp.single_apply,
      Finsupp.single_apply]
    exact if_congr inv_eq_iff_eq_inv rfl rfl

theorem mem_formRelations_of_add_star (s : Λ) (h : s + Wall.sign k • star s = 0)
    (he : Odd k → Even ((OrientedGroupRing.toGroupRing s).coeff 1)) :
    s ∈ formRelations w k := by
  classical
  set c := (OrientedGroupRing.toGroupRing s).coeff with hc
  set P : Multiplicative (Fin d → ℤ) → Prop := fun g => 0 < toLex (Multiplicative.toAdd g)
  set t : Λ := OrientedGroupRing.toGroupRing.symm
    (MonoidAlgebra.ofCoeff (c.filter P + Finsupp.single 1 (c 1 / 2 * if Odd k then 1 else 0)))
    with ht
  refine ⟨t, ?_⟩
  change t - Wall.sign k • star t = s
  have hsym : ∀ g, c g + Wall.sign k * c g⁻¹ = 0 := by
    intro g
    have e := congrArg (fun a : Λ => (OrientedGroupRing.toGroupRing a).coeff g) h
    simp only [map_add, map_zsmul, MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_smul,
      Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, coeff_star, map_zero,
      MonoidAlgebra.coeff_zero, Finsupp.zero_apply] at e
    exact e
  have htc : ∀ g, (OrientedGroupRing.toGroupRing t).coeff g =
      c.filter P g + Finsupp.single (1 : Multiplicative (Fin d → ℤ))
        (c 1 / 2 * if Odd k then 1 else 0) g := by
    intro g
    rw [ht, RingEquiv.apply_symm_apply]
    rfl
  have hinj : Injective fun a : Λ => (OrientedGroupRing.toGroupRing a).coeff := fun a b hab =>
    OrientedGroupRing.toGroupRing.injective (MonoidAlgebra.coeff_injective hab)
  refine hinj (Finsupp.ext fun g => ?_)
  change (OrientedGroupRing.toGroupRing (t - Wall.sign k • star t)).coeff g =
    (OrientedGroupRing.toGroupRing s).coeff g
  rw [map_sub, map_zsmul, MonoidAlgebra.coeff_sub, MonoidAlgebra.coeff_smul, Finsupp.sub_apply,
    Finsupp.smul_apply, smul_eq_mul, coeff_star, htc, htc, ← hc]
  have hlex : ∀ g : Multiplicative (Fin d → ℤ),
      toLex (Multiplicative.toAdd g⁻¹) = -toLex (Multiplicative.toAdd g) := fun _ => rfl
  rcases lt_trichotomy (toLex (Multiplicative.toAdd g)) 0 with hg | hg | hg
  · have h1 : g ≠ 1 := by
      rintro rfl
      exact lt_irrefl _ hg
    have h2 : g⁻¹ ≠ 1 := fun e => h1 (inv_eq_one.1 e)
    have n1 : ¬P g := fun hp => lt_asymm hp hg
    have p2 : P g⁻¹ := by
      change 0 < toLex (Multiplicative.toAdd g⁻¹)
      rw [hlex]
      exact neg_pos.2 hg
    rw [Finsupp.filter_apply_neg _ _ n1, Finsupp.filter_apply_pos _ _ p2,
      Finsupp.single_eq_of_ne h1, Finsupp.single_eq_of_ne h2]
    have := hsym g
    linear_combination -this
  · have h1 : g = 1 := by
      have : Multiplicative.toAdd g = 0 := toLex.injective hg
      exact Multiplicative.toAdd.injective this
    subst h1
    have n1 : ¬P 1 := lt_irrefl _
    rw [inv_one, Finsupp.filter_apply_neg _ _ n1, Finsupp.single_eq_same, zero_add]
    rcases Nat.even_or_odd k with hk | hk
    · have hs : Wall.sign k = 1 := hk.neg_one_pow
      have := hsym 1
      rw [inv_one, hs, one_mul] at this
      rw [ite_eq_right (Nat.not_odd_iff_even.2 hk), mul_zero, mul_zero, sub_zero]
      omega
    · have hs : Wall.sign k = -1 := hk.neg_one_pow
      rw [ite_eq_left hk, mul_one, hs]
      obtain ⟨m, hm⟩ := he hk
      rw [hm]
      omega
  · have h1 : g ≠ 1 := by
      rintro rfl
      exact lt_irrefl _ hg
    have h2 : g⁻¹ ≠ 1 := fun e => h1 (inv_eq_one.1 e)
    have p1 : P g := hg
    have n2 : ¬P g⁻¹ := by
      intro hp
      change 0 < toLex (Multiplicative.toAdd g⁻¹) at hp
      rw [hlex, neg_pos] at hp
      exact lt_asymm hg hp
    rw [Finsupp.filter_apply_pos _ _ p1, Finsupp.filter_apply_neg _ _ n2,
      Finsupp.single_eq_of_ne h1, Finsupp.single_eq_of_ne h2]
    ring

theorem planes_pairing (x y : ι ⊕ ι → Λ) :
    (planes w k ι).pairing x y =
      (∑ i, star (x (.inl i)) * y (.inr i)) +
        Wall.sign k • ∑ i, star (x (.inr i)) * y (.inl i) := by
  have hψ : (fromBlocks 0 1 0 0 : Matrix (ι ⊕ ι) (ι ⊕ ι) Λ) +
      Wall.sign k • (fromBlocks 0 1 0 0)ᴴ = fromBlocks 0 1 (Wall.sign k • 1) 0 := by
    rw [fromBlocks_conjTranspose, fromBlocks_smul, fromBlocks_add]
    simp
  change star x ⬝ᵥ (fromBlocks 0 1 0 0 + Wall.sign k • (fromBlocks 0 1 0 0)ᴴ :
    Matrix (ι ⊕ ι) (ι ⊕ ι) Λ) *ᵥ y = _
  rw [hψ, fromBlocks_mulVec]
  conv_lhs => rw [show star x = Sum.elim (star (x ∘ Sum.inl)) (star (x ∘ Sum.inr)) from by
    ext (i | i) <;> rfl]
  rw [sumElim_dotProduct_sumElim, zero_mulVec, zero_add, one_mulVec, zero_mulVec, add_zero,
    smul_mulVec, one_mulVec, dotProduct_smul]
  rfl

theorem planes_selfInt (x : ι ⊕ ι → Λ) :
    (planes w k ι).selfInt x =
      QuadraticQuotient.mk (∑ i, star (x (.inl i)) * x (.inr i)) := by
  change QuadraticQuotient.mk (star x ⬝ᵥ (fromBlocks 0 1 0 0 :
    Matrix (ι ⊕ ι) (ι ⊕ ι) Λ) *ᵥ x) = _
  rw [fromBlocks_mulVec]
  conv_lhs => rw [show star x = Sum.elim (star (x ∘ Sum.inl)) (star (x ∘ Sum.inr)) from by
    ext (i | i) <;> rfl]
  rw [sumElim_dotProduct_sumElim, zero_mulVec, zero_add, one_mulVec, zero_mulVec, add_zero,
    dotProduct_zero, add_zero]
  rfl

theorem planes_selfInt_eq_zero (x : ι ⊕ ι → Λ) (hx : (planes w k ι).pairing x x = 0)
    (he : Odd k → Even ((OrientedGroupRing.toGroupRing
      (∑ i, star (x (.inl i)) * x (.inr i) : Λ)).coeff 1)) :
    (planes w k ι).selfInt x = 0 := by
  rw [planes_selfInt]
  refine (QuotientAddGroup.eq_zero_iff _).2 (mem_formRelations_of_add_star _ ?_ he)
  have e : star (∑ i, star (x (.inl i)) * x (.inr i) : Λ) =
      ∑ i, star (x (.inr i)) * x (.inl i) := by
    rw [star_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [star_mul, star_star]
  rw [e, ← planes_pairing]
  exact hx

theorem exists_stablyFree_quotient_of_perfect (L : Submodule Λᵐᵒᵖ (ι ⊕ ι → Λ))
    (hiso : ∀ x ∈ L, ∀ y ∈ L, (planes w k ι).pairing x y = 0)
    (hperp : ∀ y, (∀ x ∈ L, (planes w k ι).pairing x y = 0) → y ∈ L)
    (hext : ∀ g : L →ₗ[Λᵐᵒᵖ] Λ, ∃ y, ∀ x : L, (planes w k ι).pairing y x.1 = g x)
    (hfree : ∃ p q : ℕ, Nonempty ((L × (Fin p → Λ)) ≃ₗ[Λᵐᵒᵖ] (Fin q → Λ))) :
    ∃ p q : ℕ,
      Nonempty ((((ι ⊕ ι → Λ) ⧸ L) × (Fin p → Λ)) ≃ₗ[Λᵐᵒᵖ] (Fin q → Λ)) := by
  classical
  obtain ⟨p, q, ⟨f⟩⟩ := hfree
  set F := planes w k ι with hF
  have hswap : ∀ x y, F.pairing x y = 0 → F.pairing y x = 0 := fun x y h => by
    rw [F.pairing_swap, h, star_zero, smul_zero]
  have haddl : ∀ a b y, F.pairing (a + b) y = F.pairing a y + F.pairing b y := fun a b y => by
    rw [F.pairing_swap y, F.pairing_add_right, star_add, smul_add, ← F.pairing_swap,
      ← F.pairing_swap]
  have hsmull : ∀ (a : Λ) y x, F.pairing (op a • y) x = star a * F.pairing y x := fun a y x => by
    rw [F.pairing_swap x, F.pairing_smul_right, star_mul, ← mul_smul_comm, ← F.pairing_swap]
  have hop : ∀ (a b : Λ), (op a : Λᵐᵒᵖ) • b = b * a := fun _ _ => rfl
  let H : (ι ⊕ ι → Λ) → (Fin p → Λ) → (L × (Fin p → Λ)) →ₗ[Λᵐᵒᵖ] Λ := fun y c =>
    { toFun := fun m => F.pairing y m.1.1 + ∑ i, star (c i) * m.2 i
      map_add' := fun a b => by
        simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, F.pairing_add_right,
          Pi.add_apply, mul_add, Finset.sum_add_distrib]
        abel
      map_smul' := fun a m => by
        rw [RingHom.id_apply]
        obtain ⟨b, rfl⟩ : ∃ b, a = op b := ⟨a.unop, rfl⟩
        rw [hop, add_mul, Finset.sum_mul]
        refine congrArg₂ (· + ·) (F.pairing_smul_right _ _ _) (Finset.sum_congr rfl fun i _ => ?_)
        exact (mul_assoc _ _ _).symm }
  have Hval : ∀ y c m, H y c m = F.pairing y m.1.1 + ∑ i, star (c i) * m.2 i :=
    fun _ _ _ => rfl
  have Hadd : ∀ y y' c c', H (y + y') (c + c') = H y c + H y' c' := by
    intro y y' c c'
    refine LinearMap.ext fun m => ?_
    simp only [LinearMap.add_apply, Hval, haddl, Pi.add_apply, star_add, add_mul,
      Finset.sum_add_distrib]
    abel
  have Hsmul : ∀ (a : Λ) y c m, H (op a • y) (op a • c) m = star a * H y c m := by
    intro a y c m
    rw [Hval, Hval, hsmull, mul_add, Finset.mul_sum]
    refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun i _ => ?_)
    change star (c i * a) * m.2 i = star a * (star (c i) * m.2 i)
    rw [star_mul, mul_assoc]
  have Hzero : ∀ y c, y ∈ L → H y 0 = 0 ∧ H (y + 0) c = H 0 c := by
    intro y c hy
    constructor
    · refine LinearMap.ext fun m => ?_
      rw [Hval, hiso y hy _ m.1.2]
      simp
    · refine LinearMap.ext fun m => ?_
      rw [add_zero, Hval, Hval, hiso y hy _ m.1.2]
      have : F.pairing 0 m.1.1 = 0 := by
        have h := haddl 0 0 m.1.1
        rw [add_zero] at h
        exact left_eq_add.1 h
      rw [this]
  let e : Fin q → L × (Fin p → Λ) := fun j => f.symm (Pi.single j 1)
  let Φ₀ : ((ι ⊕ ι → Λ) × (Fin p → Λ)) →+ (Fin q → Λ) :=
    AddMonoidHom.mk' (fun z j => star (H z.1 z.2 (e j))) fun a b => by
      funext j
      rw [Pi.add_apply, ← star_add, ← LinearMap.add_apply, ← Hadd]
      rfl
  have Φs : ∀ (a : Λ) z, Φ₀ (op a • z) = op a • Φ₀ z := by
    intro a z
    funext j
    change star (H (op a • z.1) (op a • z.2) (e j)) = star (H z.1 z.2 (e j)) * a
    rw [Hsmul, star_mul, star_star]
  let Φ₁ : ((ι ⊕ ι → Λ) × (Fin p → Λ)) →ₗ[Λᵐᵒᵖ] (Fin q → Λ) :=
    { toFun := Φ₀
      map_add' := Φ₀.map_add
      map_smul' := fun a z => by
        obtain ⟨b, rfl⟩ : ∃ b, a = op b := ⟨a.unop, rfl⟩
        exact Φs b z }
  have hgen : ∀ h : (L × (Fin p → Λ)) →ₗ[Λᵐᵒᵖ] Λ, (∀ j, h (e j) = 0) → h = 0 := by
    intro h hz
    have h1 : h ∘ₗ f.symm.toLinearMap = 0 := by
      refine LinearMap.ext fun v => ?_
      have hv : v = ∑ j, op (v j) • (Pi.single j 1 : Fin q → Λ) := by
        conv_lhs => rw [← Finset.univ_sum_single v]
        refine Finset.sum_congr rfl fun j _ => ?_
        funext i
        change (Pi.single j (v j) : Fin q → Λ) i = (Pi.single j (1 : Λ) : Fin q → Λ) i * v j
        rcases eq_or_ne i j with rfl | hij
        · rw [Pi.single_eq_same, Pi.single_eq_same, one_mul]
        · rw [Pi.single_eq_of_ne hij, Pi.single_eq_of_ne hij, zero_mul]
      rw [LinearMap.comp_apply, LinearMap.zero_apply, hv, map_sum, map_sum]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [map_smul, map_smul]
      exact (congrArg (op (v j) • ·) (hz j)).trans (smul_zero _)
    refine LinearMap.ext fun m => ?_
    have h2 := LinearMap.congr_fun h1 (f m)
    rwa [LinearMap.comp_apply, LinearEquiv.coe_coe, f.symm_apply_apply] at h2
  have hker : LinearMap.ker Φ₁ = L.prod ⊥ := by
    refine Submodule.ext fun z => ?_
    rw [LinearMap.mem_ker, Submodule.mem_prod, Submodule.mem_bot]
    constructor
    · intro hz
      have hH : H z.1 z.2 = 0 := hgen _ fun j => by
        have h := congrFun hz j
        exact star_eq_zero.1 h
      refine ⟨hperp _ fun x hx => hswap _ _ ?_, funext fun i => ?_⟩
      · have h := LinearMap.congr_fun hH (⟨x, hx⟩, 0)
        rw [Hval] at h
        simpa using h
      · have h := LinearMap.congr_fun hH (0, Pi.single i 1)
        rw [Hval] at h
        have h0 : F.pairing z.1 ((0 : L) : ι ⊕ ι → Λ) = 0 := by
          have h' := F.pairing_add_right z.1 0 0
          rw [add_zero] at h'
          exact left_eq_add.1 h'
        change F.pairing z.1 ((0 : L) : ι ⊕ ι → Λ) +
          ∑ j, star (z.2 j) * (Pi.single i (1 : Λ) : Fin p → Λ) j = 0 at h
        rw [h0, zero_add, Finset.sum_eq_single i
          (fun j _ hj => by rw [Pi.single_eq_of_ne hj, mul_zero])
          (fun hi => (hi (Finset.mem_univ i)).elim), Pi.single_eq_same, mul_one] at h
        exact star_eq_zero.1 h
    · rintro ⟨hz₁, hz₂⟩
      funext j
      change star (H z.1 z.2 (e j)) = 0
      rw [hz₂, (Hzero z.1 0 hz₁).1, LinearMap.zero_apply, star_zero]
  have hsurj : Surjective Φ₁ := by
    intro v
    let h : (L × (Fin p → Λ)) →ₗ[Λᵐᵒᵖ] Λ :=
      (∑ j, star (v j) • (LinearMap.proj j : (Fin q → Λ) →ₗ[Λᵐᵒᵖ] Λ)) ∘ₗ f.toLinearMap
    obtain ⟨y, hy⟩ := hext (h ∘ₗ LinearMap.inl Λᵐᵒᵖ L (Fin p → Λ))
    refine ⟨(y, fun i => star (h (0, Pi.single i 1))), ?_⟩
    have hH : H y (fun i => star (h (0, Pi.single i 1))) = h := by
      refine LinearMap.ext fun m => ?_
      have hm : m = (m.1, 0) + ∑ i, op (m.2 i) • ((0 : L), (Pi.single i 1 : Fin p → Λ)) := by
        refine Prod.ext ?_ ?_
        · rw [Prod.fst_add, Prod.fst_sum]
          simp
        · rw [Prod.snd_add, Prod.snd_sum, zero_add]
          conv_lhs => rw [← Finset.univ_sum_single m.2]
          refine Finset.sum_congr rfl fun i _ => ?_
          funext j
          change (Pi.single i (m.2 i) : Fin p → Λ) j = (Pi.single i (1 : Λ) : Fin p → Λ) j * m.2 i
          rcases eq_or_ne j i with rfl | hij
          · rw [Pi.single_eq_same, Pi.single_eq_same, one_mul]
          · rw [Pi.single_eq_of_ne hij, Pi.single_eq_of_ne hij, zero_mul]
      conv_rhs => rw [hm, map_add, map_sum]
      rw [Hval]
      refine congrArg₂ (· + ·) (hy m.1) (Finset.sum_congr rfl fun i _ => ?_)
      rw [star_star, map_smul]
      rfl
    funext j
    change star (H y (fun i => star (h (0, Pi.single i 1))) (e j)) = v j
    rw [hH]
    have hfe : h (e j) = star (v j) := by
      change (∑ j' : Fin q, star (v j') • (LinearMap.proj j' : (Fin q → Λ) →ₗ[Λᵐᵒᵖ] Λ))
        (f (f.symm (Pi.single j 1))) = _
      rw [f.apply_symm_apply, LinearMap.sum_apply]
      rw [Finset.sum_eq_single j]
      · change star (v j) * (Pi.single j (1 : Λ) : Fin q → Λ) j = _
        rw [Pi.single_eq_same, mul_one]
      · intro i _ hi
        change star (v i) * (Pi.single j (1 : Λ) : Fin q → Λ) i = 0
        rw [Pi.single_eq_of_ne hi, mul_zero]
      · exact fun hj => (hj (Finset.mem_univ j)).elim
    rw [hfe, star_star]
  have E : (((ι ⊕ ι → Λ) × (Fin p → Λ)) ⧸ L.prod (⊥ : Submodule Λᵐᵒᵖ (Fin p → Λ)))
      ≃ₗ[Λᵐᵒᵖ] (Fin q → Λ) :=
    (Submodule.quotEquivOfEq _ _ hker.symm).trans (Φ₁.quotKerEquivOfSurjective hsurj)
  let T : (((ι ⊕ ι → Λ) ⧸ L) × (Fin p → Λ)) ≃ₗ[Λᵐᵒᵖ]
      (((ι ⊕ ι → Λ) × (Fin p → Λ)) ⧸ L.prod (⊥ : Submodule Λᵐᵒᵖ (Fin p → Λ))) := by
    let g : ((ι ⊕ ι → Λ) × (Fin p → Λ)) →ₗ[Λᵐᵒᵖ] (((ι ⊕ ι → Λ) ⧸ L) × (Fin p → Λ)) :=
      L.mkQ.prodMap LinearMap.id
    have hg : LinearMap.ker g = L.prod ⊥ := by
      rw [LinearMap.ker_prodMap, Submodule.ker_mkQ, LinearMap.ker_id]
    have hs : Surjective g := (Submodule.mkQ_surjective L).prodMap surjective_id
    exact ((Submodule.quotEquivOfEq _ _ hg.symm).trans (g.quotKerEquivOfSurjective hs)).symm
  exact ⟨p, q, ⟨T.trans E⟩⟩

theorem isLagrangian_of_perfect (L : Submodule Λᵐᵒᵖ (ι ⊕ ι → Λ))
    (hiso : ∀ x ∈ L, ∀ y ∈ L, (planes w k ι).pairing x y = 0)
    (hperp : ∀ y, (∀ x ∈ L, (planes w k ι).pairing x y = 0) → y ∈ L)
    (hext : ∀ g : L →ₗ[Λᵐᵒᵖ] Λ, ∃ y, ∀ x : L, (planes w k ι).pairing y x.1 = g x)
    (hfree : ∃ p q : ℕ, Nonempty ((L × (Fin p → Λ)) ≃ₗ[Λᵐᵒᵖ] (Fin q → Λ)))
    (heven : Odd k → ∀ x ∈ L, Even ((OrientedGroupRing.toGroupRing
      (∑ i, star (x (.inl i)) * x (.inr i) : Λ)).coeff 1)) :
    (∀ x ∈ L, ∀ y ∈ L, (planes w k ι).pairing x y = 0) ∧
      (∀ x ∈ L, (planes w k ι).selfInt x = 0) ∧
      (∀ y, (∀ x ∈ L, (planes w k ι).pairing x y = 0) → y ∈ L) ∧
      (∃ p q : ℕ, Nonempty ((L × (Fin p → Λ)) ≃ₗ[Λᵐᵒᵖ] (Fin q → Λ))) ∧
      ∃ p q : ℕ,
        Nonempty ((((ι ⊕ ι → Λ) ⧸ L) × (Fin p → Λ)) ≃ₗ[Λᵐᵒᵖ] (Fin q → Λ)) :=
  ⟨hiso, fun x hx => planes_selfInt_eq_zero x (hiso x hx x hx) fun hk => heven hk x hx, hperp,
    hfree, exists_stablyFree_quotient_of_perfect L hiso hperp hext hfree⟩

end Novikov.WallSurgery.Odd
