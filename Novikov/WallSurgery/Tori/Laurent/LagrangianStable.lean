module

public import Novikov.WallSurgery.Tori.Laurent.LagrangianClass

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

def IsLagClass (k : ℕ) (L : Submodule (LaurentCoeff d) (ι ⊕ ι → LaurentCoeff d))
    (θ : OddLGroup (1 : FreeAbelian d →* ℤˣ) k) : Prop :=
  ∃ U : PlaneUnitary d k ι,
    (∀ x, x ∈ L ↔ ∃ y : ι → LaurentCoeff d, x = U.1.val *ᵥ Sum.elim y 0) ∧ θ = unitaryClass U

theorem IsLagClass.unique {L : Submodule Λ (ι ⊕ ι → Λ)} {θ θ' : OddLGroup W k}
    (h : IsLagClass k L θ) (h' : IsLagClass k L θ') : θ = θ' := by
  obtain ⟨U, hU, rfl⟩ := h
  obtain ⟨V, hV, rfl⟩ := h'
  exact unitaryClass_eq_of_lagrangian U V fun x => (hU x).symm.trans (hV x)

theorem IsLagClass.map {L : Submodule Λ (ι ⊕ ι → Λ)} {θ : OddLGroup W k}
    (h : IsLagClass k L θ) (g : PlaneUnitary d k ι) :
    IsLagClass k (L.map (mulVecLin g.1.val)) (unitaryClass g + θ) := by
  obtain ⟨U, hU, rfl⟩ := h
  refine ⟨g * U, fun x => ?_, (unitaryClass_mul g U).symm⟩
  have e : ∀ y : ι → Λ, (g * U).1.val *ᵥ Sum.elim y 0 = g.1.val *ᵥ (U.1.val *ᵥ Sum.elim y 0) :=
    fun y => (mulVec_mulVec _ _ _).symm
  constructor
  · rintro ⟨l, hl, rfl⟩
    obtain ⟨y, rfl⟩ := (hU l).1 hl
    exact ⟨y, (e y).symm⟩
  · rintro ⟨y, rfl⟩
    exact ⟨_, (hU _).2 ⟨y, rfl⟩, (e y).symm⟩

theorem isLagClass_lagF : IsLagClass k (lagF d ι) (0 : OddLGroup W k) := by
  refine ⟨1, fun x => ?_, unitaryClass_one.symm⟩
  have e : ∀ y : ι → Λ, (1 : PlaneUnitary d k ι).1.val *ᵥ Sum.elim y 0 = Sum.elim y 0 :=
    fun y => one_mulVec _
  simp only [mem_lagF_iff, e]

theorem map_sigma_lagF :
    (lagF d ι).map (mulVecLin (sigmaUnitary d k ι).1.val) = lagG d ι := by
  ext x
  rw [mem_lagG]
  constructor
  · rintro ⟨l, hl, rfl⟩
    rw [mulVecLin_apply, sigmaUnitary_mulVec, Sum.elim_comp_inl]
    exact hl
  · intro hx
    refine ⟨Sum.elim (sign k • (x ∘ Sum.inr)) 0, ?_, ?_⟩
    · exact (mem_lagF _).2 (Sum.elim_comp_inr _ _)
    · rw [mulVecLin_apply, sigmaUnitary_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, smul_smul,
        QuadraticQuotient.sign_mul_sign, one_smul, ← hx, Sum.elim_comp_inl_inr]

theorem isLagClass_lagG : IsLagClass k (lagG d ι) (0 : OddLGroup W k) := by
  have h := (isLagClass_lagF (d := d) (k := k) (ι := ι)).map (sigmaUnitary d k ι)
  rwa [map_sigma_lagF, unitaryClass_sigma, add_zero] at h

def lagSum (L : Submodule (LaurentCoeff d) (ι ⊕ ι → LaurentCoeff d))
    (M : Submodule (LaurentCoeff d) (κ ⊕ κ → LaurentCoeff d)) :
    Submodule (LaurentCoeff d) ((ι ⊕ κ) ⊕ (ι ⊕ κ) → LaurentCoeff d) :=
  L.comap (LinearMap.funLeft _ _ (leftPlane ι κ)) ⊓
    M.comap (LinearMap.funLeft _ _ (rightPlane ι κ))

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem mem_lagSum {L : Submodule Λ (ι ⊕ ι → Λ)} {M : Submodule Λ (κ ⊕ κ → Λ)}
    {x : (ι ⊕ κ) ⊕ (ι ⊕ κ) → Λ} :
    x ∈ lagSum L M ↔ x ∘ leftPlane ι κ ∈ L ∧ x ∘ rightPlane ι κ ∈ M := Iff.rfl

theorem IsLagClass.sum {L : Submodule Λ (ι ⊕ ι → Λ)} {M : Submodule Λ (κ ⊕ κ → Λ)}
    {θ φ : OddLGroup W k} (h : IsLagClass k L θ) (h' : IsLagClass k M φ) :
    IsLagClass k (lagSum L M) (θ + φ) := by
  obtain ⟨U, hU, rfl⟩ := h
  obtain ⟨V, hV, rfl⟩ := h'
  refine ⟨planeSum U V, fun x => ?_, (unitaryClass_planeSum U V).symm⟩
  have key (y : ι ⊕ κ → Λ) : (planeSum U V).1.val *ᵥ Sum.elim y 0 =
      sumVec (U.1.val *ᵥ Sum.elim (y ∘ Sum.inl) 0) (V.1.val *ᵥ Sum.elim (y ∘ Sum.inr) 0) := by
    rw [planeSum_mulVec]
    have h₁ : Sum.elim y (0 : ι ⊕ κ → Λ) ∘ leftPlane ι κ = Sum.elim (y ∘ Sum.inl) 0 := by
      funext i
      rcases i with i | i <;> rfl
    have h₂ : Sum.elim y (0 : ι ⊕ κ → Λ) ∘ rightPlane ι κ = Sum.elim (y ∘ Sum.inr) 0 := by
      funext i
      rcases i with i | i <;> rfl
    rw [h₁, h₂]
  rw [mem_lagSum, hU, hV]
  constructor
  · rintro ⟨⟨a, ha⟩, b, hb⟩
    refine ⟨Sum.elim a b, ?_⟩
    rw [key, Sum.elim_comp_inl, Sum.elim_comp_inr, ← ha, ← hb, sumVec_eta]
  · rintro ⟨y, rfl⟩
    rw [key, sumVec_left, sumVec_right]
    exact ⟨⟨_, rfl⟩, _, rfl⟩

def lagReindex (f : ι ≃ κ) (L : Submodule (LaurentCoeff d) (ι ⊕ ι → LaurentCoeff d)) :
    Submodule (LaurentCoeff d) (κ ⊕ κ → LaurentCoeff d) :=
  L.comap (LinearMap.funLeft _ _ (f.sumCongr f))

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem mem_lagReindex {f : ι ≃ κ} {L : Submodule Λ (ι ⊕ ι → Λ)} {x : κ ⊕ κ → Λ} :
    x ∈ lagReindex f L ↔ x ∘ f.sumCongr f ∈ L := Iff.rfl

theorem IsLagClass.reindex {L : Submodule Λ (ι ⊕ ι → Λ)} {θ : OddLGroup W k}
    (h : IsLagClass k L θ) (f : ι ≃ κ) : IsLagClass k (lagReindex f L) θ := by
  obtain ⟨U, hU, rfl⟩ := h
  refine ⟨reindexUnitary f U, fun x => ?_, (unitaryClass_reindex f U).symm⟩
  have key (y : κ → Λ) : (reindexUnitary f U).1.val *ᵥ Sum.elim y 0 =
      (U.1.val *ᵥ Sum.elim (y ∘ f) 0) ∘ (f.sumCongr f).symm := by
    rw [reindexUnitary_mulVec]
    have h₁ : Sum.elim y (0 : κ → Λ) ∘ f.sumCongr f = Sum.elim (y ∘ f) 0 := by
      funext i
      rcases i with i | i <;> rfl
    rw [h₁]
  have cancel (v : ι ⊕ ι → Λ) : (v ∘ (f.sumCongr f).symm) ∘ f.sumCongr f = v := by
    rw [Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id]
  rw [mem_lagReindex, hU]
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨y ∘ f.symm, (f.sumCongr f).surjective.injective_comp_right ?_⟩
    change x ∘ f.sumCongr f =
      ((reindexUnitary f U).1.val *ᵥ Sum.elim (y ∘ f.symm) 0) ∘ f.sumCongr f
    rw [hy, key, cancel, Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id]
  · rintro ⟨y, rfl⟩
    exact ⟨y ∘ f, by rw [key, cancel]⟩

def IsStableClass (k : ℕ) (L : Submodule (LaurentCoeff d) (ι ⊕ ι → LaurentCoeff d))
    (θ : OddLGroup (1 : FreeAbelian d →* ℤˣ) k) : Prop :=
  ∃ s : ℕ, IsLagClass k (lagSum L (lagG d (Fin s))) θ

theorem IsLagClass.isStableClass {L : Submodule Λ (ι ⊕ ι → Λ)} {θ : OddLGroup W k}
    (h : IsLagClass k L θ) : IsStableClass k L θ := by
  refine ⟨0, ?_⟩
  have h' := h.sum (isLagClass_lagG (d := d) (k := k) (ι := Fin 0))
  rwa [add_zero] at h'

theorem IsStableClass.stabilize {L : Submodule Λ (ι ⊕ ι → Λ)} {θ : OddLGroup W k} {s : ℕ}
    (h : IsLagClass k (lagSum L (lagG d (Fin s))) θ) (t : ℕ) :
    IsLagClass k (lagSum L (lagG d (Fin (s + t)))) θ := by
  have h' := (h.sum (isLagClass_lagG (d := d) (k := k) (ι := Fin t))).reindex
    ((Equiv.sumAssoc ι (Fin s) (Fin t)).trans ((Equiv.refl ι).sumCongr finSumFinEquiv))
  rw [add_zero] at h'
  set f : (ι ⊕ Fin s) ⊕ Fin t ≃ ι ⊕ Fin (s + t) :=
    (Equiv.sumAssoc ι (Fin s) (Fin t)).trans ((Equiv.refl ι).sumCongr finSumFinEquiv) with hf
  have e : lagReindex f (lagSum (lagSum L (lagG d (Fin s))) (lagG d (Fin t))) =
      lagSum L (lagG d (Fin (s + t))) := by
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
  rwa [e] at h'

theorem IsStableClass.unique {L : Submodule Λ (ι ⊕ ι → Λ)} {θ θ' : OddLGroup W k}
    (h : IsStableClass k L θ) (h' : IsStableClass k L θ') : θ = θ' := by
  obtain ⟨s, hs⟩ := h
  obtain ⟨t, ht⟩ := h'
  have h₁ := IsStableClass.stabilize hs t
  have h₂ := IsStableClass.stabilize ht s
  rw [add_comm t s] at h₂
  exact h₁.unique h₂

theorem IsStableClass.reindex {L : Submodule Λ (ι ⊕ ι → Λ)} {θ : OddLGroup W k}
    (h : IsStableClass k L θ) (f : ι ≃ κ) : IsStableClass k (lagReindex f L) θ := by
  obtain ⟨s, hs⟩ := h
  refine ⟨s, ?_⟩
  have h' := hs.reindex (f.sumCongr (Equiv.refl (Fin s)))
  have e : lagReindex (f.sumCongr (Equiv.refl (Fin s))) (lagSum L (lagG d (Fin s))) =
      lagSum (lagReindex f L) (lagG d (Fin s)) := by
    ext x
    have h₁ : (x ∘ (f.sumCongr (Equiv.refl (Fin s))).sumCongr
        (f.sumCongr (Equiv.refl (Fin s)))) ∘ leftPlane ι (Fin s) =
        (x ∘ leftPlane κ (Fin s)) ∘ f.sumCongr f := by
      funext i
      rcases i with i | i <;> rfl
    have h₂ : (x ∘ (f.sumCongr (Equiv.refl (Fin s))).sumCongr
        (f.sumCongr (Equiv.refl (Fin s)))) ∘ rightPlane ι (Fin s) = x ∘ rightPlane κ (Fin s) := by
      funext i
      rcases i with i | i <;> rfl
    rw [mem_lagReindex, mem_lagSum, mem_lagSum, mem_lagReindex, h₁, h₂]
  rwa [e] at h'

theorem IsStableClass.sum {L : Submodule Λ (ι ⊕ ι → Λ)} {M : Submodule Λ (κ ⊕ κ → Λ)}
    {θ φ : OddLGroup W k} (h : IsStableClass k L θ) (h' : IsStableClass k M φ) :
    IsStableClass k (lagSum L M) (θ + φ) := by
  obtain ⟨s, hs⟩ := h
  obtain ⟨t, ht⟩ := h'
  refine ⟨s + t, ?_⟩
  set f : (ι ⊕ Fin s) ⊕ (κ ⊕ Fin t) ≃ (ι ⊕ κ) ⊕ Fin (s + t) :=
    (Equiv.sumSumSumComm ι (Fin s) κ (Fin t)).trans
      ((Equiv.refl (ι ⊕ κ)).sumCongr finSumFinEquiv) with hf
  have h'' := (hs.sum ht).reindex f
  have e : lagReindex f (lagSum (lagSum L (lagG d (Fin s))) (lagSum M (lagG d (Fin t)))) =
      lagSum (lagSum L M) (lagG d (Fin (s + t))) := by
    ext x
    have h₁ : ((x ∘ f.sumCongr f) ∘ leftPlane (ι ⊕ Fin s) (κ ⊕ Fin t)) ∘ leftPlane ι (Fin s) =
        (x ∘ leftPlane (ι ⊕ κ) (Fin (s + t))) ∘ leftPlane ι κ := by
      funext i
      rcases i with i | i <;> rfl
    have h₂ : ((x ∘ f.sumCongr f) ∘ rightPlane (ι ⊕ Fin s) (κ ⊕ Fin t)) ∘ leftPlane κ (Fin t) =
        (x ∘ leftPlane (ι ⊕ κ) (Fin (s + t))) ∘ rightPlane ι κ := by
      funext i
      rcases i with i | i <;> rfl
    have h₃ : (((x ∘ f.sumCongr f) ∘ leftPlane (ι ⊕ Fin s) (κ ⊕ Fin t)) ∘
        rightPlane ι (Fin s)) ∘ Sum.inl =
        fun i => (x ∘ rightPlane (ι ⊕ κ) (Fin (s + t))) (Sum.inl (Fin.castAdd t i)) := rfl
    have h₄ : (((x ∘ f.sumCongr f) ∘ rightPlane (ι ⊕ Fin s) (κ ⊕ Fin t)) ∘
        rightPlane κ (Fin t)) ∘ Sum.inl =
        fun i => (x ∘ rightPlane (ι ⊕ κ) (Fin (s + t))) (Sum.inl (Fin.natAdd s i)) := rfl
    simp only [mem_lagReindex, mem_lagSum, mem_lagG]
    rw [h₁, h₂, h₃, h₄]
    constructor
    · rintro ⟨⟨h5, h6⟩, h7, h8⟩
      refine ⟨⟨h5, h7⟩, funext fun i => ?_⟩
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · exact congrFun h6 j
      · exact congrFun h8 j
    · rintro ⟨⟨h5, h7⟩, h6⟩
      exact ⟨⟨h5, funext fun i => congrFun h6 _⟩, h7, funext fun i => congrFun h6 _⟩
  rwa [e] at h''

theorem IsStableClass.map {L : Submodule Λ (ι ⊕ ι → Λ)} {θ : OddLGroup W k}
    (h : IsStableClass k L θ) (g : PlaneUnitary d k ι) :
    IsStableClass k (L.map (mulVecLin g.1.val)) (unitaryClass g + θ) := by
  obtain ⟨s, hs⟩ := h
  refine ⟨s, ?_⟩
  have h' := hs.map (planeSum g (1 : PlaneUnitary d k (Fin s)))
  rw [unitaryClass_planeSum_one] at h'
  have h1 : ((1 : PlaneUnitary d k (Fin s)).1.val) = 1 := rfl
  have e : (lagSum L (lagG d (Fin s))).map (mulVecLin (planeSum g 1).1.val) =
      lagSum (L.map (mulVecLin g.1.val)) (lagG d (Fin s)) := by
    ext x
    rw [mem_lagSum]
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [mulVecLin_apply, planeSum_mulVec, sumVec_left, sumVec_right, h1, one_mulVec]
      exact ⟨⟨_, hy.1, rfl⟩, hy.2⟩
    · rintro ⟨⟨l, hl, hx⟩, hr⟩
      refine ⟨sumVec l (x ∘ rightPlane ι (Fin s)), ?_, ?_⟩
      · rw [SetLike.mem_coe, mem_lagSum, sumVec_left, sumVec_right]
        exact ⟨hl, hr⟩
      · rw [mulVecLin_apply, planeSum_mulVec, sumVec_left, sumVec_right, h1, one_mulVec]
        rw [mulVecLin_apply] at hx
        rw [hx, sumVec_eta]
  rwa [e] at h'

end Novikov.WallSurgery.Tori.EvenResidue
