module

public import Novikov.WallSurgery.Tori.Laurent.LagrangianStable

@[expose] public section

noncomputable section

namespace Novikov.WallSurgery.Tori.EvenResidue

open _root_.Novikov.Wall
open Novikov.WallSurgery.Odd (planes adjoinPlanes IsClassOf)
open Matrix MulOpposite
open scoped Matrix

variable {d k : ℕ} {ι κ μ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype μ] [DecidableEq μ]

local notation "Λ" => LaurentCoeff d

local notation "W" => (1 : FreeAbelian d →* ℤˣ)

structure IsIsotropic (k : ℕ) (L : Submodule (LaurentCoeff d) (ι ⊕ ι → LaurentCoeff d)) :
    Prop where
  pairing : ∀ x ∈ L, ∀ y ∈ L, (planes (1 : FreeAbelian d →* ℤˣ) k ι).pairing x y = 0
  selfInt : ∀ x ∈ L, (planes (1 : FreeAbelian d →* ℤˣ) k ι).selfInt x = 0

theorem pairing_add_left (x y z : ι ⊕ ι → Λ) :
    (planes W k ι).pairing (x + y) z =
      (planes W k ι).pairing x z + (planes W k ι).pairing y z := by
  rw [(planes W k ι).pairing_swap z, (planes W k ι).pairing_swap z x,
    (planes W k ι).pairing_swap z y, (planes W k ι).pairing_add_right, star_add, smul_add]

theorem eq_zero_of_pairing (y : ι ⊕ ι → Λ) (h : ∀ x, (planes W k ι).pairing x y = 0) :
    y = 0 := by
  have h₁ : y ∘ Sum.inr = 0 := by
    refine dotProduct_eq_zero _ fun v => ?_
    have := h (Sum.elim (star v) 0)
    rw [planes_pairing, Sum.elim_comp_inl, Sum.elim_comp_inr, star_star, star_zero,
      zero_dotProduct, smul_zero, add_zero] at this
    rw [dotProduct_comm]
    exact this
  have h₂ : y ∘ Sum.inl = 0 := by
    refine dotProduct_eq_zero _ fun v => ?_
    have := h (Sum.elim 0 (star v))
    rw [planes_pairing, Sum.elim_comp_inl, Sum.elim_comp_inr, star_star, star_zero,
      zero_dotProduct, zero_add] at this
    have h' := congrArg (fun t => sign k • t) this
    simp only [smul_smul, QuadraticQuotient.sign_mul_sign, one_smul, smul_zero] at h'
    rw [dotProduct_comm]
    exact h'
  rw [← Sum.elim_comp_inl_inr y, h₁, h₂, Sum.elim_zero_zero]

theorem eq_zero_of_mem_of_sup {L K : Submodule Λ (ι ⊕ ι → Λ)} (hL : IsIsotropic k L)
    (hK : IsIsotropic k K) (hs : L ⊔ K = ⊤) {x : ι ⊕ ι → Λ} (hxL : x ∈ L) (hxK : x ∈ K) :
    x = 0 := by
  refine eq_zero_of_pairing (k := k) x fun y => ?_
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 (hs ▸ Submodule.mem_top : y ∈ L ⊔ K)
  rw [pairing_add_left, hL.pairing a ha x hxL, hK.pairing b hb x hxK, add_zero]

def upperUnitary (X : Matrix ι ι Λ) (χ : Matrix ι ι Λ) (h : Xᴴ = χ - sign k • χᴴ) :
    PlaneUnitary d k ι :=
  ⟨upperGL (w := W) X, by
    refine Wall.HermitianForm.mem_unitaryGroup_ofMatrix_iff.2
      (Wall.HermitianForm.ofMatrix_eq_ofMatrix_iff.2 ⟨fromBlocks 0 0 0 χ, ?_⟩)
    change (fromBlocks 1 X 0 1)ᴴ * fromBlocks 0 1 0 0 * fromBlocks 1 X 0 1 = _
    have e : (fromBlocks 0 0 0 χ : Matrix (ι ⊕ ι) (ι ⊕ ι) Λ) -
        sign k • (fromBlocks 0 0 0 χ)ᴴ = fromBlocks 0 0 0 (χ - sign k • χᴴ) := by
      rw [fromBlocks_conjTranspose, fromBlocks_smul, sub_eq_add_neg, fromBlocks_neg,
        fromBlocks_add]
      simp [sub_eq_add_neg]
    rw [e, ← h, fromBlocks_conjTranspose, fromBlocks_multiply, fromBlocks_multiply,
      fromBlocks_add]
    simp⟩

theorem upperUnitary_mulVec (X χ : Matrix ι ι Λ) (h : Xᴴ = χ - sign k • χᴴ)
    (z : ι ⊕ ι → Λ) : (upperUnitary X χ h).1.val *ᵥ z =
      Sum.elim (z ∘ Sum.inl + X *ᵥ (z ∘ Sum.inr)) (z ∘ Sum.inr) := by
  change fromBlocks 1 X 0 1 *ᵥ z = _
  rw [fromBlocks_mulVec, one_mulVec, zero_mulVec, one_mulVec, zero_add]

theorem unitaryClass_upper (X χ : Matrix ι ι Λ) (h : Xᴴ = χ - sign k • χᴴ) :
    unitaryClass (upperUnitary X χ h) = 0 := by
  refine unitaryClass_eq_zero_of_preserves _ fun y => ⟨y, ?_⟩
  rw [upperUnitary_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, mulVec_zero, add_zero]

theorem exists_graph {M : Submodule Λ (ι ⊕ ι → Λ)} (hM : IsIsotropic k M)
    (hs : M ⊔ lagF d ι = ⊤) (hd : ∀ x ∈ M, x ∈ lagF d ι → x = 0) :
    ∃ (X χ : Matrix ι ι Λ) (h : Xᴴ = χ - sign k • χᴴ),
      M = (lagG d ι).map (mulVecLin (upperUnitary X χ h).1.val) := by
  have ex (f : ι → Λ) : ∃ a : ι → Λ, Sum.elim a f ∈ M := by
    obtain ⟨m, hm, b, hb, h⟩ := Submodule.mem_sup.1
      (hs ▸ Submodule.mem_top : Sum.elim (0 : ι → Λ) f ∈ M ⊔ lagF d ι)
    refine ⟨m ∘ Sum.inl, ?_⟩
    have e : m ∘ Sum.inr = f := by
      have h' := congrArg (fun t => t ∘ Sum.inr) h
      rw [mem_lagF] at hb
      change m ∘ Sum.inr + b ∘ Sum.inr = f at h'
      rwa [hb, add_zero] at h'
    rwa [← e, Sum.elim_comp_inl_inr]
  have un {a a' f : ι → Λ} (h : Sum.elim a f ∈ M) (h' : Sum.elim a' f ∈ M) : a = a' := by
    have hm : Sum.elim (a - a') (0 : ι → Λ) ∈ M := by
      have e : Sum.elim (a - a') (0 : ι → Λ) = Sum.elim a f - Sum.elim a' f := by
        rw [← Sum.elim_sub_sub, sub_self]
      rw [e]
      exact sub_mem h h'
    have h0 := hd _ hm ((mem_lagF _).2 (Sum.elim_comp_inr _ _))
    exact sub_eq_zero.1 (funext fun i => congrFun h0 (Sum.inl i))
  choose a ha using ex
  let T : (ι → Λ) →ₗ[Λ] (ι → Λ) :=
    { toFun := a
      map_add' := fun f g => un (ha (f + g)) (by
        have e : Sum.elim (a f + a g) (f + g) = Sum.elim (a f) f + Sum.elim (a g) g :=
          Sum.elim_add_add _ _ _ _
        rw [e]
        exact add_mem (ha f) (ha g))
      map_smul' := fun c f => un (ha (c • f)) (by
        have e : Sum.elim (c • a f) (c • f) = c • Sum.elim (a f) f := by
          funext i
          rcases i with i | i <;> rfl
        change Sum.elim (c • a f) (c • f) ∈ M
        rw [e]
        exact M.smul_mem _ (ha f)) }
  set X : Matrix ι ι Λ := LinearMap.toMatrix' T with hX
  have hXa (f : ι → Λ) : X *ᵥ f = a f := by
    rw [hX, LinearMap.toMatrix'_mulVec]
    rfl
  have hmem (f : ι → Λ) : Sum.elim (X *ᵥ f) f ∈ M := by
    rw [hXa]
    exact ha f
  have h0 : Wall.HermitianForm.ofMatrix (w := W) k Xᴴ = Wall.HermitianForm.ofMatrix k 0 := by
    have e₁ (f g : ι → Λ) : star f ⬝ᵥ (Xᴴ + sign k • Xᴴᴴ) *ᵥ g = 0 := by
      have := hM.pairing _ (hmem f) _ (hmem g)
      rw [planes_pairing, Sum.elim_comp_inl, Sum.elim_comp_inr, Sum.elim_comp_inr,
        Sum.elim_comp_inl] at this
      rw [conjTranspose_conjTranspose, add_mulVec, dotProduct_add, smul_mulVec, dotProduct_smul,
        dotProduct_mulVec, ← star_mulVec]
      exact this
    have e₂ (f : ι → Λ) : QuadraticQuotient.mk (w := W) (k := k) (star f ⬝ᵥ Xᴴ *ᵥ f) = 0 := by
      have := hM.selfInt _ (hmem f)
      rw [planes_selfInt, Sum.elim_comp_inl, Sum.elim_comp_inr] at this
      rwa [dotProduct_mulVec, ← star_mulVec]
    refine Wall.HermitianForm.ext' (fun x y => ?_) fun x => ?_
    · change star x ⬝ᵥ (Xᴴ + sign k • Xᴴᴴ) *ᵥ y = star x ⬝ᵥ (0 + sign k • 0ᴴ) *ᵥ y
      rw [e₁, conjTranspose_zero, smul_zero, add_zero, zero_mulVec, dotProduct_zero]
    · change QuadraticQuotient.mk (star x ⬝ᵥ Xᴴ *ᵥ x) = QuadraticQuotient.mk (star x ⬝ᵥ 0 *ᵥ x)
      rw [e₂, zero_mulVec, dotProduct_zero, map_zero]
  obtain ⟨χ, hχ⟩ := Wall.HermitianForm.ofMatrix_eq_ofMatrix_iff.1 h0
  rw [zero_add] at hχ
  refine ⟨X, χ, hχ, ?_⟩
  ext x
  constructor
  · intro hx
    refine ⟨Sum.elim 0 (x ∘ Sum.inr), (mem_lagG _).2 (Sum.elim_comp_inl _ _), ?_⟩
    rw [mulVecLin_apply, upperUnitary_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, zero_add]
    have e : X *ᵥ (x ∘ Sum.inr) = x ∘ Sum.inl :=
      un (hmem _) (by rwa [Sum.elim_comp_inl_inr])
    rw [e, Sum.elim_comp_inl_inr]
  · rintro ⟨y, hy, rfl⟩
    rw [SetLike.mem_coe, mem_lagG] at hy
    rw [mulVecLin_apply, upperUnitary_mulVec, hy, zero_add]
    exact hmem _

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem lagSum_sup {L L' : Submodule Λ (ι ⊕ ι → Λ)} {M M' : Submodule Λ (κ ⊕ κ → Λ)}
    (h : L ⊔ L' = ⊤) (h' : M ⊔ M' = ⊤) : lagSum L M ⊔ lagSum L' M' = ⊤ := by
  refine eq_top_iff.2 fun x _ => ?_
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1
    (h ▸ Submodule.mem_top : x ∘ leftPlane ι κ ∈ L ⊔ L')
  obtain ⟨c, hc, e, he, hce⟩ := Submodule.mem_sup.1
    (h' ▸ Submodule.mem_top : x ∘ rightPlane ι κ ∈ M ⊔ M')
  refine Submodule.mem_sup.2 ⟨sumVec a c, ?_, sumVec b e, ?_, ?_⟩
  · rw [mem_lagSum, sumVec_left, sumVec_right]
    exact ⟨ha, hc⟩
  · rw [mem_lagSum, sumVec_left, sumVec_right]
    exact ⟨hb, he⟩
  · have h₁ : sumVec a c + sumVec b e = sumVec (a + b) (c + e) := by
      funext i
      rcases i with (i | i) | (i | i) <;> rfl
    rw [h₁, hab, hce, sumVec_eta]

theorem IsIsotropic.sum {L : Submodule Λ (ι ⊕ ι → Λ)} {M : Submodule Λ (κ ⊕ κ → Λ)}
    (h : IsIsotropic k L) (h' : IsIsotropic k M) : IsIsotropic k (lagSum L M) := by
  refine ⟨fun x hx y hy => ?_, fun x hx => ?_⟩
  · exact (pairing_sum x y).trans ((congrArg₂ (· + ·) (h.pairing _ hx.1 _ hy.1)
      (h'.pairing _ hx.2 _ hy.2)).trans (add_zero _))
  · exact (selfInt_sum x).trans ((congrArg₂ (· + ·) (h.selfInt _ hx.1)
      (h'.selfInt _ hx.2)).trans (add_zero _))

theorem isIsotropic_lagF : IsIsotropic k (lagF d ι) := by
  refine ⟨fun x hx y hy => ?_, fun x hx => ?_⟩
  · rw [mem_lagF] at hx hy
    rw [planes_pairing, hx, hy, dotProduct_zero, star_zero, zero_dotProduct, smul_zero, add_zero]
  · rw [mem_lagF] at hx
    rw [planes_selfInt, hx, dotProduct_zero, map_zero]

theorem isIsotropic_lagG : IsIsotropic k (lagG d ι) := by
  refine ⟨fun x hx y hy => ?_, fun x hx => ?_⟩
  · rw [mem_lagG] at hx hy
    rw [planes_pairing, hx, hy, dotProduct_zero, star_zero, zero_dotProduct, smul_zero, add_zero]
  · rw [mem_lagG] at hx
    rw [planes_selfInt, hx, star_zero, zero_dotProduct, map_zero]

omit [Fintype ι] [DecidableEq ι] in
theorem lagF_sup_lagG : lagF d ι ⊔ lagG d ι = ⊤ := by
  refine eq_top_iff.2 fun x _ => Submodule.mem_sup.2
    ⟨Sum.elim (x ∘ Sum.inl) 0, (mem_lagF _).2 (Sum.elim_comp_inr _ _),
      Sum.elim 0 (x ∘ Sum.inr), (mem_lagG _).2 (Sum.elim_comp_inl _ _), ?_⟩
  funext i
  rcases i with i | i
  · exact add_zero _
  · exact zero_add _

theorem map_one_sigma (L : Submodule Λ (ι ⊕ ι → Λ)) :
    (lagSum L (lagF d κ)).map (mulVecLin (planeSum (1 : PlaneUnitary d k ι)
      (sigmaUnitary d k κ)).1.val) = lagSum L (lagG d κ) := by
  have h1 : ((1 : PlaneUnitary d k ι).1.val) = 1 := rfl
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [mulVecLin_apply, planeSum_mulVec, mem_lagSum, sumVec_left, sumVec_right, h1, one_mulVec,
      ← map_sigma_lagF (k := k)]
    exact ⟨hy.1, _, hy.2, rfl⟩
  · intro hx
    have h2 := hx.2
    rw [← map_sigma_lagF (k := k)] at h2
    obtain ⟨l, hl, hxl⟩ := h2
    refine ⟨sumVec (x ∘ leftPlane ι κ) l, ?_, ?_⟩
    · rw [SetLike.mem_coe, mem_lagSum, sumVec_left, sumVec_right]
      exact ⟨hx.1, hl⟩
    · rw [mulVecLin_apply] at hxl
      rw [mulVecLin_apply, planeSum_mulVec, sumVec_left, sumVec_right, h1, one_mulVec, hxl]
      exact sumVec_eta _

theorem IsStableClass.of_complement {L K : Submodule Λ (ι ⊕ ι → Λ)} {θ : OddLGroup W k}
    (hL : IsIsotropic k L) (hK : IsIsotropic k K) (hs : K ⊔ L = ⊤) (h : IsStableClass k K θ) :
    IsStableClass k L θ := by
  obtain ⟨s, U, hU, rfl⟩ := h
  set K' := lagSum K (lagG d (Fin s)) with hK'
  set L' := lagSum L (lagF d (Fin s)) with hL'
  have iK : IsIsotropic k K' := hK.sum isIsotropic_lagG
  have iL : IsIsotropic k L' := hL.sum isIsotropic_lagF
  have sup : K' ⊔ L' = ⊤ := lagSum_sup hs (by rw [sup_comm, lagF_sup_lagG])
  set M := L'.comap (mulVecLin U.1.val) with hM
  have inv₁ (x : (ι ⊕ Fin s) ⊕ (ι ⊕ Fin s) → Λ) : U.1.val *ᵥ ((U⁻¹).1.val *ᵥ x) = x := by
    have e : U.1.val * (U⁻¹).1.val = 1 := Units.mul_inv U.1
    rw [mulVec_mulVec, e, one_mulVec]
  have iM : IsIsotropic k M := by
    refine ⟨fun x hx y hy => ?_, fun x hx => ?_⟩
    · rw [← U.2.1]
      exact iL.pairing _ hx _ hy
    · rw [← U.2.2]
      exact iL.selfInt _ hx
  have supM : M ⊔ lagF d (ι ⊕ Fin s) = ⊤ := by
    refine eq_top_iff.2 fun x _ => ?_
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1
      (sup ▸ Submodule.mem_top : U.1.val *ᵥ x ∈ K' ⊔ L')
    obtain ⟨y, rfl⟩ := (hU a).1 ha
    refine Submodule.mem_sup.2 ⟨x - Sum.elim y 0, ?_, Sum.elim y 0,
      (mem_lagF_iff _).2 ⟨y, rfl⟩, sub_add_cancel _ _⟩
    change U.1.val *ᵥ (x - Sum.elim y 0) ∈ L'
    rw [mulVec_sub, ← hab, add_sub_cancel_left]
    exact hb
  have dM : ∀ x ∈ M, x ∈ lagF d (ι ⊕ Fin s) → x = 0 := by
    intro x hx hxF
    obtain ⟨y, rfl⟩ := (mem_lagF_iff _).1 hxF
    have h0 : U.1.val *ᵥ Sum.elim y 0 = 0 :=
      eq_zero_of_mem_of_sup iK iL sup ((hU _).2 ⟨y, rfl⟩) hx
    have e : (U⁻¹).1.val * U.1.val = 1 := Units.inv_mul U.1
    have h' := congrArg (fun t => (U⁻¹).1.val *ᵥ t) h0
    simpa only [mulVec_mulVec, e, one_mulVec, mulVec_zero] using h'
  obtain ⟨X, χ, hχ, hMX⟩ := exists_graph iM supM dM
  have hL'U : L' = M.map (mulVecLin U.1.val) := by
    ext x
    constructor
    · intro hx
      refine ⟨(U⁻¹).1.val *ᵥ x, ?_, inv₁ x⟩
      change U.1.val *ᵥ ((U⁻¹).1.val *ᵥ x) ∈ L'
      rwa [inv₁]
    · rintro ⟨y, hy, rfl⟩
      exact hy
  have hc := ((isLagClass_lagG (d := d) (k := k) (ι := ι ⊕ Fin s)).map
    (upperUnitary X χ hχ)).map U
  rw [← hMX, ← hL'U, unitaryClass_upper, add_zero, add_zero] at hc
  have hf := hc.map (planeSum (1 : PlaneUnitary d k ι) (sigmaUnitary d k (Fin s)))
  rw [hL', map_one_sigma, unitaryClass_planeSum, unitaryClass_one, unitaryClass_sigma, add_zero,
    zero_add] at hf
  exact ⟨s, hf⟩

omit [Fintype ι] [DecidableEq ι] in
theorem lagReindex_lagSum_lagG (L : Submodule Λ (ι ⊕ ι → Λ)) (s t : ℕ) :
    lagReindex ((Equiv.sumAssoc ι (Fin s) (Fin t)).trans
        ((Equiv.refl ι).sumCongr finSumFinEquiv))
      (lagSum (lagSum L (lagG d (Fin s))) (lagG d (Fin t))) = lagSum L (lagG d (Fin (s + t))) := by
  set f : (ι ⊕ Fin s) ⊕ Fin t ≃ ι ⊕ Fin (s + t) :=
    (Equiv.sumAssoc ι (Fin s) (Fin t)).trans ((Equiv.refl ι).sumCongr finSumFinEquiv) with hf
  ext x
  have h₁ : ((x ∘ f.sumCongr f) ∘ leftPlane (ι ⊕ Fin s) (Fin t)) ∘ leftPlane ι (Fin s) =
      x ∘ leftPlane ι (Fin (s + t)) := by
    funext i
    rcases i with i | i <;> rfl
  have h₂ : (((x ∘ f.sumCongr f) ∘ leftPlane (ι ⊕ Fin s) (Fin t)) ∘ rightPlane ι (Fin s)) ∘
      Sum.inl = fun i => (x ∘ rightPlane ι (Fin (s + t))) (Sum.inl (Fin.castAdd t i)) := rfl
  have h₃ : ((x ∘ f.sumCongr f) ∘ rightPlane (ι ⊕ Fin s) (Fin t)) ∘ Sum.inl =
      fun i => (x ∘ rightPlane ι (Fin (s + t))) (Sum.inl (Fin.natAdd s i)) := rfl
  rw [mem_lagReindex, mem_lagSum, mem_lagSum, mem_lagSum, mem_lagG, mem_lagG, mem_lagG, h₁,
    h₂, h₃, and_assoc]
  refine and_congr_right fun _ => ?_
  constructor
  · rintro ⟨h4, h5⟩
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · exact congrFun h4 j
    · exact congrFun h5 j
  · intro h4
    exact ⟨funext fun i => congrFun h4 _, funext fun i => congrFun h4 _⟩

theorem IsStableClass.of_lagSum_lagF_lagG {L : Submodule Λ (ι ⊕ ι → Λ)} {θ : OddLGroup W k}
    {a b : ℕ} (h : IsStableClass k (lagSum (lagSum L (lagF d (Fin a))) (lagG d (Fin b))) θ) :
    IsStableClass k L θ := by
  obtain ⟨s, hs⟩ := h
  have h1 := hs.map (planeSum (planeSum (planeSum (1 : PlaneUnitary d k ι)
    (sigmaUnitary d k (Fin a))) 1) 1)
  rw [unitaryClass_planeSum_one, unitaryClass_planeSum_one, unitaryClass_planeSum,
    unitaryClass_one, unitaryClass_sigma, add_zero, zero_add] at h1
  have one (ν : Type) [Fintype ν] [DecidableEq ν] : ((1 : PlaneUnitary d k ν).1.val) = 1 := rfl
  have pass {α β : Type _} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
      (g : PlaneUnitary d k α) (M M' : Submodule Λ (α ⊕ α → Λ))
      (N : Submodule Λ (β ⊕ β → Λ)) (hg : M.map (mulVecLin g.1.val) = M')
      (h1 : ((1 : PlaneUnitary d k β).1.val) = 1) :
      (lagSum M N).map (mulVecLin (planeSum g (1 : PlaneUnitary d k β)).1.val) =
        lagSum M' N := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [mulVecLin_apply, planeSum_mulVec, mem_lagSum, sumVec_left, sumVec_right, h1,
        one_mulVec, ← hg]
      exact ⟨⟨_, hy.1, rfl⟩, hy.2⟩
    · intro hx
      have h2 := hx.1
      rw [← hg] at h2
      obtain ⟨l, hl, hxl⟩ := h2
      refine ⟨sumVec l (x ∘ rightPlane α β), ?_, ?_⟩
      · rw [SetLike.mem_coe, mem_lagSum, sumVec_left, sumVec_right]
        exact ⟨hl, hx.2⟩
      · rw [mulVecLin_apply] at hxl
        rw [mulVecLin_apply, planeSum_mulVec, sumVec_left, sumVec_right, h1, one_mulVec, hxl]
        exact sumVec_eta _
  rw [pass _ _ _ _ (pass _ _ _ _ (map_one_sigma (k := k) L) (one (Fin b))) (one (Fin s))] at h1
  have h2 := h1.reindex ((Equiv.sumAssoc (ι ⊕ Fin a) (Fin b) (Fin s)).trans
    ((Equiv.refl (ι ⊕ Fin a)).sumCongr finSumFinEquiv))
  rw [lagReindex_lagSum_lagG] at h2
  have h3 := h2.reindex ((Equiv.sumAssoc ι (Fin a) (Fin (b + s))).trans
    ((Equiv.refl ι).sumCongr finSumFinEquiv))
  rw [lagReindex_lagSum_lagG] at h3
  exact ⟨_, h3⟩

theorem IsStableClass.lagSum_lagF_lagG {L : Submodule Λ (ι ⊕ ι → Λ)} {θ : OddLGroup W k}
    (h : IsStableClass k L θ) (a b : ℕ) :
    IsStableClass k (lagSum (lagSum L (lagF d (Fin a))) (lagG d (Fin b))) θ := by
  have h' := (h.sum (isLagClass_lagF (d := d) (k := k) (ι := Fin a)).isStableClass).sum
    (isLagClass_lagG (d := d) (k := k) (ι := Fin b)).isStableClass
  rwa [add_zero, add_zero] at h'

def hypLin (M : Matrix μ κ Λ) (N : Matrix κ μ Λ) : (κ ⊕ κ → Λ) →ₗ[Λ] (μ ⊕ μ → Λ) :=
  mulVecLin (fromBlocks M 0 0 Nᴴ)

omit [DecidableEq κ] [Fintype μ] [DecidableEq μ] in
theorem hypLin_apply (M : Matrix μ κ Λ) (N : Matrix κ μ Λ) (x : κ ⊕ κ → Λ) :
    hypLin M N x = Sum.elim (M *ᵥ (x ∘ Sum.inl)) (Nᴴ *ᵥ (x ∘ Sum.inr)) := by
  rw [hypLin, mulVecLin_apply, fromBlocks_mulVec, zero_mulVec, zero_mulVec, add_zero, zero_add]

theorem IsLagClass.hyp {L : Submodule Λ (κ ⊕ κ → Λ)} {θ : OddLGroup W k}
    (h : IsLagClass k L θ) (M : Matrix μ κ Λ) (N : Matrix κ μ Λ) (hMN : M * N = 1)
    (hNM : N * M = 1) : IsLagClass k (L.map (hypLin M N)) θ := by
  have : Nontrivial Λ :=
    inferInstanceAs (Nontrivial (MonoidAlgebra ℤ (FreeAbelian d)))
  have card : Fintype.card κ = Fintype.card μ := by
    let T : (κ → Λ) ≃ₗ[Λ] (μ → Λ) :=
      LinearEquiv.ofLinearMap (mulVecLin M) (mulVecLin N)
        (by rw [← mulVecLin_mul, hMN, mulVecLin_one])
        (by rw [← mulVecLin_mul, hNM, mulVecLin_one])
    have h := T.finrank_eq
    rwa [Module.finrank_pi, Module.finrank_pi] at h
  obtain ⟨e⟩ := Fintype.card_eq.1 card
  let C : GL μ Λ := ⟨M.submatrix id e.symm, N.submatrix e.symm id, by
    rw [submatrix_mul_equiv, hMN, submatrix_id_id], by
    have h : N.submatrix e.symm id * M.submatrix id e.symm =
        (N * M).submatrix e.symm e.symm := rfl
    rw [h, hNM, submatrix_one_equiv]⟩
  let g : PlaneUnitary d k μ := ⟨hyperbolicGL (w := W) C, by
    refine Wall.HermitianForm.mem_unitaryGroup_ofMatrix_iff.2 (congrArg _ ?_)
    rw [hyperbolicGL, val_blockGL, fromBlocks_conjTranspose, fromBlocks_multiply,
      fromBlocks_multiply]
    have h : (C : Matrix μ μ Λ)ᴴ * ((star (C : GL μ (OrientedGroupRing W)))⁻¹ :
        GL μ (OrientedGroupRing W)).val = 1 :=
      Units.mul_inv (star (C : GL μ (OrientedGroupRing W)))
    simp only [conjTranspose_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
      Matrix.mul_one, h]⟩
  have gval (z : μ ⊕ μ → Λ) : g.1.val *ᵥ z = Sum.elim (C.val *ᵥ (z ∘ Sum.inl))
      ((N.submatrix e.symm id)ᴴ *ᵥ (z ∘ Sum.inr)) := by
    have hinv : (((star (C : GL μ (OrientedGroupRing W)))⁻¹ : GL μ (OrientedGroupRing W))).val =
        (N.submatrix e.symm id)ᴴ := by
      refine Units.inv_eq_of_mul_eq_one_right ?_
      change (M.submatrix id e.symm)ᴴ * (N.submatrix e.symm id)ᴴ = 1
      rw [← conjTranspose_mul]
      have h : N.submatrix e.symm id * M.submatrix id e.symm =
          (N * M).submatrix e.symm e.symm := rfl
      rw [h, hNM, submatrix_one_equiv, conjTranspose_one]
    change (hyperbolicGL (w := W) C).val *ᵥ z = _
    rw [hyperbolicGL, blockGL_mulVec, hinv]
  have hg : unitaryClass g = 0 := by
    refine unitaryClass_eq_zero_of_preserves _ fun y => ⟨C.val *ᵥ y, ?_⟩
    rw [gval, Sum.elim_comp_inl, Sum.elim_comp_inr, mulVec_zero]
  have h' := (h.reindex e).map g
  rw [hg, zero_add] at h'
  have key (z : κ ⊕ κ → Λ) : g.1.val *ᵥ (z ∘ (e.sumCongr e).symm) = hypLin M N z := by
    rw [gval, hypLin_apply]
    have h₁ : (z ∘ (e.sumCongr e).symm) ∘ Sum.inl = (z ∘ Sum.inl) ∘ e.symm := rfl
    have h₂ : (z ∘ (e.sumCongr e).symm) ∘ Sum.inr = (z ∘ Sum.inr) ∘ e.symm := rfl
    have h₃ : C.val *ᵥ ((z ∘ Sum.inl) ∘ e.symm) = M *ᵥ (z ∘ Sum.inl) := by
      change M.submatrix id e.symm *ᵥ _ = _
      rw [submatrix_mulVec_equiv, Equiv.symm_symm, Function.comp_assoc, Equiv.symm_comp_self,
        Function.comp_id, Function.comp_id]
    have h₄ : (N.submatrix e.symm id)ᴴ *ᵥ ((z ∘ Sum.inr) ∘ e.symm) = Nᴴ *ᵥ (z ∘ Sum.inr) := by
      rw [conjTranspose_submatrix, submatrix_mulVec_equiv, Equiv.symm_symm, Function.comp_assoc,
        Equiv.symm_comp_self, Function.comp_id, Function.comp_id]
    rw [h₁, h₂, h₃, h₄]
  have cancel (v : κ ⊕ κ → Λ) : (v ∘ (e.sumCongr e).symm) ∘ e.sumCongr e = v := by
    rw [Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id]
  have eq : (lagReindex e L).map (mulVecLin g.1.val) = L.map (hypLin M N) := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      refine ⟨y ∘ e.sumCongr e, hy, ?_⟩
      rw [mulVecLin_apply, ← key, Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id]
    · rintro ⟨z, hz, rfl⟩
      refine ⟨z ∘ (e.sumCongr e).symm, ?_, key z⟩
      rw [SetLike.mem_coe, mem_lagReindex, cancel]
      exact hz
  rwa [eq] at h'

theorem IsStableClass.hyp {L : Submodule Λ (κ ⊕ κ → Λ)} {θ : OddLGroup W k}
    (h : IsStableClass k L θ) (M : Matrix μ κ Λ) (N : Matrix κ μ Λ) (hMN : M * N = 1)
    (hNM : N * M = 1) : IsStableClass k (L.map (hypLin M N)) θ := by
  obtain ⟨s, hs⟩ := h
  refine ⟨s, ?_⟩
  have h' := hs.hyp (fromBlocks M 0 0 (1 : Matrix (Fin s) (Fin s) Λ)) (fromBlocks N 0 0 1)
    (by rw [fromBlocks_multiply]; simp [hMN, fromBlocks_one])
    (by rw [fromBlocks_multiply]; simp [hNM, fromBlocks_one])
  have key (z : (κ ⊕ Fin s) ⊕ (κ ⊕ Fin s) → Λ) :
      hypLin (fromBlocks M 0 0 (1 : Matrix (Fin s) (Fin s) Λ)) (fromBlocks N 0 0 1) z =
        sumVec (hypLin M N (z ∘ leftPlane κ (Fin s))) (z ∘ rightPlane κ (Fin s)) := by
    rw [hypLin_apply, hypLin_apply, fromBlocks_conjTranspose, fromBlocks_mulVec,
      fromBlocks_mulVec]
    simp only [conjTranspose_zero, conjTranspose_one, zero_mulVec, one_mulVec, add_zero, zero_add]
    funext i
    rcases i with (i | i) | (i | i) <;> rfl
  have eq : (lagSum L (lagG d (Fin s))).map (hypLin (fromBlocks M 0 0 1) (fromBlocks N 0 0 1)) =
      lagSum (L.map (hypLin M N)) (lagG d (Fin s)) := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [key, mem_lagSum, sumVec_left, sumVec_right]
      exact ⟨⟨_, hy.1, rfl⟩, hy.2⟩
    · intro hx
      obtain ⟨l, hl, hxl⟩ := hx.1
      refine ⟨sumVec l (x ∘ rightPlane μ (Fin s) ), ?_, ?_⟩
      · rw [SetLike.mem_coe, mem_lagSum, sumVec_left, sumVec_right]
        exact ⟨hl, hx.2⟩
      · rw [key, sumVec_left, sumVec_right, hxl]
        exact sumVec_eta _
  rwa [eq] at h'

end Novikov.WallSurgery.Tori.EvenResidue
