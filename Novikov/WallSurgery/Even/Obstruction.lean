module

public import Novikov.WallSurgery.Even.Defs
public import Novikov.WhiteheadGroup.BassHellerSwan

@[expose] public section

noncomputable section

open Set Function Topology MulOpposite Matrix
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Even

open Novikov.Wall Novikov.WhiteheadGroup
open Novikov.WallSurgery.Normal

universe u v

section FreeAbelian

variable {r : ℕ} {w : Multiplicative (Fin r → ℤ) →* ℤˣ}

local notation "π" => Multiplicative (Fin r → ℤ)

local notation "Λ" => OrientedGroupRing w

local instance : CommRing Λ := inferInstanceAs (CommRing (MonoidAlgebra ℤ π))

theorem mem_simpleGL_freeAbelian {ι : Type*} [Fintype ι] [DecidableEq ι] (A : GL ι Λ) :
    A ∈ simpleGL ι :=
  (mem_simpleGL_iff_mk (Fintype.equivFin ι) A).2 (freeAbelian_eq_zero r _)

theorem isIsometric_of_linearEquiv {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] {k : ℕ} {a : Wall.HermitianForm w k ι} {b : Wall.HermitianForm w k κ}
    (L : (ι → Λ) ≃ₗ[Λᵐᵒᵖ] (κ → Λ)) (hp : ∀ x y, b.pairing (L x) (L y) = a.pairing x y)
    (hs : ∀ x, b.selfInt (L x) = a.selfInt x) : a.IsIsometric b := by
  have hrank : Fintype.card ι = Fintype.card κ := by
    let L' : (ι → Λ) ≃ₗ[Λ] (κ → Λ) :=
      { L.toAddEquiv with
        map_smul' := fun c x => by
          have e₁ : c • x = op c • x := funext fun i => mul_comm c (x i)
          have e₂ : c • L x = op c • L x := funext fun i => mul_comm c (L x i)
          change L (c • x) = c • L x
          rw [e₁, e₂, map_smul] }
    have : Nontrivial Λ := inferInstanceAs (Nontrivial (MonoidAlgebra ℤ π))
    have h := L'.finrank_eq
    rwa [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card] at h
  let e : ι ≃ κ := Fintype.equivOfCardEq hrank
  let M : (κ → Λ) ≃ₗ[Λᵐᵒᵖ] (κ → Λ) := (LinearEquiv.funCongrLeft Λᵐᵒᵖ Λ e).trans L
  have hlin : ∀ (N : (κ → Λ) ≃ₗ[Λᵐᵒᵖ] (κ → Λ)) (v : κ → Λ),
      Matrix.of (fun i j => N (Pi.single j 1) i) *ᵥ v = N v := by
    intro N v
    have hv : v = ∑ j, op (v j) • (Pi.single j 1 : κ → Λ) := Wall.HermitianForm.eq_sum_single v
    conv_rhs => rw [hv, map_sum]
    refine funext fun i => ?_
    rw [Finset.sum_apply]
    change ∑ j, N (Pi.single j 1) i * v j = _
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul]
    rfl
  set P : Matrix κ κ Λ := Matrix.of (fun i j => M (Pi.single j 1) i) with hP
  set Q : Matrix κ κ Λ := Matrix.of (fun i j => M.symm (Pi.single j 1) i) with hQ
  have hPQ : P * Q = 1 := by
    refine Matrix.ext_of_mulVec_single fun i => ?_
    rw [← mulVec_mulVec, hlin M.symm, hlin M, M.apply_symm_apply, one_mulVec]
  have hQP : Q * P = 1 := mul_eq_one_comm.1 hPQ
  have hx : ∀ x : ι → Λ, P *ᵥ (x ∘ e.symm) = L x := by
    intro x
    rw [hlin M]
    change L (fun i => x (e.symm (e i))) = L x
    simp only [e.symm_apply_apply]
  refine ⟨e, ⟨P, Q, hPQ, hQP⟩, mem_simpleGL_freeAbelian _, fun x y => ?_, fun x => ?_⟩
  · change b.pairing (P *ᵥ (x ∘ e.symm)) (P *ᵥ (y ∘ e.symm)) = _
    rw [hx, hx, hp]
  · change b.selfInt (P *ᵥ (x ∘ e.symm)) = _
    rw [hx, hs]

theorem exists_hyperbolic_pairing_eq (k s : ℕ) (f : (Fin s ⊕ Fin s → Λ) →+ Λ)
    (hf : ∀ y (c : Λ), f (op c • y) = f y * c) :
    ∃ x, ∀ y, (Wall.HermitianForm.hyperbolic w k s).pairing x y = f y := by
  set ψ : Matrix (Fin s ⊕ Fin s) (Fin s ⊕ Fin s) Λ := fromBlocks 0 1 0 0 with hψ
  set G := ψ + Wall.sign k • ψᴴ with hG
  have hG' : G = fromBlocks 0 1 (Wall.sign k • 1) 0 := by
    rw [hG, hψ, fromBlocks_conjTranspose, conjTranspose_zero, conjTranspose_one,
      fromBlocks_smul, fromBlocks_add]
    simp
  have hinv : fromBlocks 0 (Wall.sign k • 1) 1 0 * G = 1 := by
    rw [hG', fromBlocks_multiply]
    simp
    rw [← Int.cast_mul, QuadraticQuotient.sign_mul_sign, Int.cast_one, fromBlocks_one]
  set c : Fin s ⊕ Fin s → Λ := fun j => f (Pi.single j 1) with hc
  refine ⟨star (c ᵥ* fromBlocks 0 (Wall.sign k • 1) 1 0), fun y => ?_⟩
  change star (star (c ᵥ* fromBlocks 0 (Wall.sign k • 1) 1 0)) ⬝ᵥ G *ᵥ y = f y
  rw [star_star, dotProduct_mulVec, vecMul_vecMul, hinv, vecMul_one]
  conv_rhs => rw [Wall.HermitianForm.eq_sum_single y, map_sum]
  exact Finset.sum_congr rfl fun j _ => (hf _ _).symm

end FreeAbelian

section Obstruction

variable {r : ℕ} {w : Multiplicative (Fin r → ℤ) →* ℤˣ} {Y : Type v} [TopologicalSpace Y]
  {M : Type u} [TopologicalSpace M] {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {J : ModelWithCorners ℝ E H} [ChartedSpace H M] [IsManifold J ∞ M]
  {U : UniversalCover (Multiplicative (Fin r → ℤ)) Y} {φ : C(M, Y)} {ξ : ProjectionBundle Y}
  {s j : ℕ} {F : StableFraming J (ξ.pullback φ) s} {o : Orientation J w U φ}
  {e : (Fin (j + 1 + (j + 1)) → ℝ) ≃L[ℝ] E}

local notation "π" => Multiplicative (Fin r → ℤ)

local notation "Λ" => OrientedGroupRing w

local instance : CommRing Λ := inferInstanceAs (CommRing (MonoidAlgebra ℤ π))

theorem IsIntersectionForm.unique {lam mu lam' mu'} (h : IsIntersectionForm F o e lam mu)
    (h' : IsIntersectionForm F o e lam' mu') : lam = lam' ∧ mu = mu' := by
  refine ⟨funext fun x => funext fun y => ?_, funext fun x => ?_⟩
  · obtain ⟨f, g, hf, hg, -, -, ht⟩ := h.exists_representatives x y
    rw [h.pairing_eq x y f g hf hg ht, h'.pairing_eq x y f g hf hg ht]
  · obtain ⟨f, -, hf, -, hgf, -, -⟩ := h.exists_representatives x x
    rw [h.selfInt_eq x f hf hgf, h'.selfInt_eq x f hf hgf]

theorem exists_hasObstruction_of_isIntersectionForm {lam mu}
    (h : IsIntersectionForm F o e lam mu)
    (hsf : ∃ p q : ℕ, Nonempty ((surgeryKernel w U φ (j + 1) × (Fin p → Λ))
      ≃ₗ[Λᵐᵒᵖ] (Fin q → Λ))) :
    ∃ a, HasObstruction F o e a := by
  obtain ⟨p, q, ⟨e₀⟩⟩ := hsf
  let split : (Fin p ⊕ Fin p → Λ) ≃ₗ[Λᵐᵒᵖ] (Fin p → Λ) × (Fin p → Λ) :=
    LinearEquiv.sumArrowLequivProdArrow (Fin p) (Fin p) Λᵐᵒᵖ Λ
  let join : ((Fin q → Λ) × (Fin p → Λ)) ≃ₗ[Λᵐᵒᵖ] (Fin (q + p) → Λ) :=
    (LinearEquiv.sumArrowLequivProdArrow (Fin q) (Fin p) Λᵐᵒᵖ Λ).symm.trans
      (LinearEquiv.funCongrLeft Λᵐᵒᵖ Λ finSumFinEquiv.symm)
  let b : (Fin (q + p) → Λ) ≃ₗ[Λᵐᵒᵖ] surgeryKernel w U φ (j + 1) × (Fin p ⊕ Fin p → Λ) :=
    (((((LinearEquiv.refl Λᵐᵒᵖ (surgeryKernel w U φ (j + 1))).prodCongr split).trans
      (LinearEquiv.prodAssoc Λᵐᵒᵖ (surgeryKernel w U φ (j + 1)) (Fin p → Λ) (Fin p → Λ)).symm).trans
        (e₀.prodCongr (LinearEquiv.refl Λᵐᵒᵖ (Fin p → Λ)))).trans join).symm
  set hyp := Wall.HermitianForm.hyperbolic w (j + 1) p with hhyp
  let form : Wall.HermitianForm w (j + 1) (Fin (q + p)) :=
    { pairing := fun x y => lam (b x).1 (b y).1 + hyp.pairing (b x).2 (b y).2
      selfInt := fun x => mu (b x).1 + hyp.selfInt (b x).2
      pairing_add_right := fun x y z => by
        rw [map_add, Prod.fst_add, Prod.snd_add, h.pairing_add_right, hyp.pairing_add_right]
        abel
      pairing_smul_right := fun x y a => by
        rw [map_smul, Prod.smul_fst, Prod.smul_snd, h.pairing_smul_right,
          hyp.pairing_smul_right, add_mul]
      pairing_swap := fun x y => by
        rw [h.pairing_swap (b x).1, hyp.pairing_swap (b x).2, star_add, smul_add]
      pairing_self := fun x => by rw [h.pairing_self, hyp.pairing_self, map_add]
      selfInt_add := fun x y => by
        rw [map_add, Prod.fst_add, Prod.snd_add, h.selfInt_add, hyp.selfInt_add, map_add]
        abel
      selfInt_smul := fun x a => by
        rw [map_smul, Prod.smul_fst, Prod.smul_snd, h.selfInt_smul, hyp.selfInt_smul, map_add] }
  have hsurj : ∀ t : Fin (q + p), ∃ x, ∀ y, form.pairing x y = y t := by
    intro t
    let g : surgeryKernel w U φ (j + 1) × (Fin p ⊕ Fin p → Λ) →+ Λ :=
      (AddMonoidHom.mk' (fun y : Fin (q + p) → Λ => y t) fun _ _ => rfl).comp
        b.symm.toAddEquiv.toAddMonoidHom
    have hg : ∀ z (c : Λ), g (op c • z) = g z * c := fun z c => by
      change b.symm (op c • z) t = b.symm z t * c
      rw [map_smul]
      rfl
    obtain ⟨x₁, hx₁⟩ := h.exists_pairing_eq (g.comp (AddMonoidHom.inl _ _)) fun y c => by
      change g (op c • y, 0) = g (y, 0) * c
      rw [← hg, Prod.smul_mk, smul_zero]
    obtain ⟨x₂, hx₂⟩ := exists_hyperbolic_pairing_eq (w := w) (j + 1) p
      (g.comp (AddMonoidHom.inr _ _)) fun y c => by
        change g (0, op c • y) = g (0, y) * c
        rw [← hg, Prod.smul_mk, smul_zero]
    refine ⟨b.symm (x₁, x₂), fun y => ?_⟩
    change lam (b (b.symm (x₁, x₂))).1 (b y).1 + hyp.pairing (b (b.symm (x₁, x₂))).2 (b y).2 = _
    rw [b.apply_symm_apply, hx₁, hhyp, hx₂]
    change g ((b y).1, 0) + g (0, (b y).2) = y t
    rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
    change b.symm (b y) t = y t
    rw [b.symm_apply_apply]
  have hns : form.IsNonsingular := by
    choose x hx using hsurj
    have h1 : (Matrix.of fun t i => star (x t i)) * form.gram = 1 := by
      refine Matrix.ext fun t i => ?_
      have h2 := hx t (Pi.single i 1)
      rw [form.pairing_eq_dotProduct, mulVec_single_one] at h2
      rw [Matrix.one_apply, ← Pi.single_apply]
      exact h2
    exact ⟨⟨form.gram, _, mul_eq_one_comm.1 h1, h1⟩, mem_simpleGL_freeAbelian _, rfl⟩
  exact ⟨⟨q + p, form, hns⟩, lam, mu, h, p, b, fun _ _ => rfl, fun _ => rfl⟩

theorem HasObstruction.mk_eq {a b : SimpleHermitianForm w (j + 1)} (ha : HasObstruction F o e a)
    (hb : HasObstruction F o e b) :
    (EvenLGroup.mk a : EvenLGroup w (j + 1)) = EvenLGroup.mk b := by
  obtain ⟨lam, mu, h, r₁, b₁, hp₁, hs₁⟩ := ha
  obtain ⟨lam', mu', h', r₂, b₂, hp₂, hs₂⟩ := hb
  obtain ⟨rfl, rfl⟩ := h.unique h'
  refine EvenLGroup.mk_eq_mk ⟨r₂, r₁, ?_⟩
  let H₁ := Fin r₁ ⊕ Fin r₁ → Λ
  let H₂ := Fin r₂ ⊕ Fin r₂ → Λ
  let L : (Fin a.rank ⊕ (Fin r₂ ⊕ Fin r₂) → Λ) ≃ₗ[Λᵐᵒᵖ] (Fin b.rank ⊕ (Fin r₁ ⊕ Fin r₁) → Λ) :=
    (((((LinearEquiv.sumArrowLequivProdArrow (Fin a.rank) (Fin r₂ ⊕ Fin r₂) Λᵐᵒᵖ Λ).trans
      (b₁.prodCongr (LinearEquiv.refl Λᵐᵒᵖ H₂))).trans
        (LinearEquiv.prodAssoc Λᵐᵒᵖ (surgeryKernel w U φ (j + 1)) H₁ H₂)).trans
          (((LinearEquiv.refl Λᵐᵒᵖ (surgeryKernel w U φ (j + 1))).prodCongr (LinearEquiv.prodComm Λᵐᵒᵖ H₁ H₂)).trans
            (LinearEquiv.prodAssoc Λᵐᵒᵖ (surgeryKernel w U φ (j + 1)) H₂ H₁).symm)).trans
              (b₂.symm.prodCongr (LinearEquiv.refl Λᵐᵒᵖ H₁))).trans
      (LinearEquiv.sumArrowLequivProdArrow (Fin b.rank) (Fin r₁ ⊕ Fin r₁) Λᵐᵒᵖ Λ).symm
  have hl : ∀ x, (L x) ∘ Sum.inl = b₂.symm ((b₁ (x ∘ Sum.inl)).1, x ∘ Sum.inr) := fun _ => rfl
  have hr : ∀ x, (L x) ∘ Sum.inr = (b₁ (x ∘ Sum.inl)).2 := fun _ => rfl
  refine isIsometric_of_linearEquiv L (fun x y => ?_) fun x => ?_
  · change b.form.pairing (L x ∘ Sum.inl) (L y ∘ Sum.inl) +
        (Wall.HermitianForm.hyperbolic w (j + 1) r₁).pairing (L x ∘ Sum.inr) (L y ∘ Sum.inr) =
      a.form.pairing (x ∘ Sum.inl) (y ∘ Sum.inl) +
        (Wall.HermitianForm.hyperbolic w (j + 1) r₂).pairing (x ∘ Sum.inr) (y ∘ Sum.inr)
    rw [hl, hl, hr, hr, hp₂, hp₁, b₂.apply_symm_apply, b₂.apply_symm_apply]
    change lam (b₁ (x ∘ Sum.inl)).1 (b₁ (y ∘ Sum.inl)).1 +
        (Wall.HermitianForm.hyperbolic w (j + 1) r₂).pairing (x ∘ Sum.inr) (y ∘ Sum.inr) + _ = _
    abel
  · change b.form.selfInt (L x ∘ Sum.inl) +
        (Wall.HermitianForm.hyperbolic w (j + 1) r₁).selfInt (L x ∘ Sum.inr) =
      a.form.selfInt (x ∘ Sum.inl) +
        (Wall.HermitianForm.hyperbolic w (j + 1) r₂).selfInt (x ∘ Sum.inr)
    rw [hl, hr, hs₂, hs₁, b₂.apply_symm_apply]
    change mu (b₁ (x ∘ Sum.inl)).1 +
        (Wall.HermitianForm.hyperbolic w (j + 1) r₂).selfInt (x ∘ Sum.inr) + _ = _
    abel

end Obstruction

end Novikov.WallSurgery.Even
