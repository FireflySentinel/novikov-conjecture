module

public import Novikov.WallSurgery.Tori.Laurent.LagrangianExists

@[expose] public section

noncomputable section

namespace Novikov.WallSurgery.Tori.EvenResidue

open _root_.Novikov.Wall
open Novikov.WallSurgery.Odd (planes)
open Matrix
open scoped Matrix

variable {d k : ℕ} {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']

local notation "Λ" => LaurentCoeff d

local notation "W" => (1 : FreeAbelian d →* ℤˣ)

omit [DecidableEq ι] in
theorem dot_conjTranspose_mulVec {α : Type} [Fintype α] (M : Matrix ι α Λ) (u : α → Λ)
    (h : ι → Λ) : star u ⬝ᵥ (Mᴴ *ᵥ h) = star (M *ᵥ u) ⬝ᵥ h := by
  rw [star_mulVec, dotProduct_mulVec]

omit [DecidableEq ι] in
theorem eq_of_dot_eq {u v : ι → Λ} (h : ∀ c : ι → Λ, star c ⬝ᵥ u = star c ⬝ᵥ v) : u = v := by
  refine sub_eq_zero.1 (dotProduct_eq_zero _ fun w => ?_)
  rw [dotProduct_comm, ← star_star w, dotProduct_sub, h, sub_self]

def splitLag (L : Submodule (LaurentCoeff d) (ι ⊕ ι → LaurentCoeff d))
    (I : Matrix ι' ι (LaurentCoeff d)) (R : Matrix ι ι' (LaurentCoeff d))
    (p : Matrix ι' ι' (LaurentCoeff d)) :
    Submodule (LaurentCoeff d) (ι' ⊕ ι' → LaurentCoeff d) :=
  (L.prod (⊤ : Submodule (LaurentCoeff d)
      ((ι' → LaurentCoeff d) × (ι' → LaurentCoeff d)))).map
    ((LinearMap.pi fun i => Sum.elim
      (fun j => LinearMap.proj j ∘ₗ
        (mulVecLin I ∘ₗ LinearMap.funLeft _ _ Sum.inl ∘ₗ LinearMap.fst _ _ _ +
          mulVecLin p ∘ₗ LinearMap.fst _ _ _ ∘ₗ LinearMap.snd _ _ _))
      (fun j => LinearMap.proj j ∘ₗ
        (mulVecLin Rᴴ ∘ₗ LinearMap.funLeft _ _ Sum.inr ∘ₗ LinearMap.fst _ _ _ +
          mulVecLin (1 - I * R - p)ᴴ ∘ₗ LinearMap.snd _ _ _ ∘ₗ LinearMap.snd _ _ _)) i))

omit [DecidableEq ι] in
theorem mem_splitLag {L : Submodule Λ (ι ⊕ ι → Λ)} {I : Matrix ι' ι Λ} {R : Matrix ι ι' Λ}
    {p : Matrix ι' ι' Λ} {v : ι' ⊕ ι' → Λ} :
    v ∈ splitLag L I R p ↔ ∃ x ∈ L, ∃ b g : ι' → Λ,
      v = Sum.elim (I *ᵥ (x ∘ Sum.inl) + p *ᵥ b)
        (Rᴴ *ᵥ (x ∘ Sum.inr) + (1 - I * R - p)ᴴ *ᵥ g) := by
  have key (x : ι ⊕ ι → Λ) (b g : ι' → Λ) :
      (LinearMap.pi fun i => Sum.elim
      (fun j => LinearMap.proj j ∘ₗ
        (mulVecLin I ∘ₗ LinearMap.funLeft Λ Λ Sum.inl ∘ₗ LinearMap.fst _ _ _ +
          mulVecLin p ∘ₗ LinearMap.fst Λ (ι' → Λ) (ι' → Λ) ∘ₗ LinearMap.snd _ _ _))
      (fun j => LinearMap.proj j ∘ₗ
        (mulVecLin Rᴴ ∘ₗ LinearMap.funLeft Λ Λ Sum.inr ∘ₗ LinearMap.fst _ _ _ +
          mulVecLin (1 - I * R - p)ᴴ ∘ₗ LinearMap.snd Λ (ι' → Λ) (ι' → Λ) ∘ₗ
            LinearMap.snd _ _ _)) i) (x, b, g) =
      Sum.elim (I *ᵥ (x ∘ Sum.inl) + p *ᵥ b)
        (Rᴴ *ᵥ (x ∘ Sum.inr) + (1 - I * R - p)ᴴ *ᵥ g) := by
    funext i
    rcases i with i | i <;> rfl
  constructor
  · rintro ⟨⟨x, b, g⟩, ⟨hx, -⟩, rfl⟩
    exact ⟨x, hx, b, g, key x b g⟩
  · rintro ⟨x, hx, b, g, rfl⟩
    exact ⟨(x, b, g), ⟨hx, trivial⟩, key x b g⟩

structure SplitData (I : Matrix ι' ι (LaurentCoeff d)) (R : Matrix ι ι' (LaurentCoeff d))
    (p : Matrix ι' ι' (LaurentCoeff d)) : Prop where
  retract : R * I = 1
  idem : p * p = p
  left : R * p = 0
  right : p * I = 0

variable {I : Matrix ι' ι (LaurentCoeff d)} {R : Matrix ι ι' (LaurentCoeff d)}
  {p : Matrix ι' ι' (LaurentCoeff d)}

theorem SplitData.facts (h : SplitData I R p) :
    R * (1 - I * R - p) = 0 ∧ p * (1 - I * R - p) = 0 ∧ (1 - I * R - p) * I = 0 ∧
      (1 - I * R - p) * p = 0 ∧ (1 - I * R - p) * (1 - I * R - p) = 1 - I * R - p := by
  have h1 : R * (1 - I * R - p) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, h.retract,
      Matrix.one_mul, h.left, sub_self, sub_zero]
  have h2 : p * (1 - I * R - p) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, h.right,
      Matrix.zero_mul, h.idem, sub_zero, sub_self]
  have h3 : (1 - I * R - p) * I = 0 := by
    rw [Matrix.sub_mul, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, h.retract,
      Matrix.mul_one, h.right, sub_self, sub_zero]
  have h4 : (1 - I * R - p) * p = 0 := by
    rw [Matrix.sub_mul, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, h.left,
      Matrix.mul_zero, h.idem, sub_zero, sub_self]
  refine ⟨h1, h2, h3, h4, ?_⟩
  conv_lhs => arg 1; rw [sub_sub]
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.add_mul, Matrix.mul_assoc, h1, h2, Matrix.mul_zero,
    add_zero, sub_zero]

theorem IsIsotropic.split {L : Submodule Λ (ι ⊕ ι → Λ)} (hL : IsIsotropic k L)
    (h : SplitData I R p) : IsIsotropic k (splitLag L I R p) := by
  obtain ⟨-, -, hqI, hqp, -⟩ := h.facts
  have key (x x' : ι ⊕ ι → Λ) (b b' g' : ι' → Λ) :
      star (I *ᵥ (x ∘ Sum.inl) + p *ᵥ b) ⬝ᵥ
          (Rᴴ *ᵥ (x' ∘ Sum.inr) + (1 - I * R - p)ᴴ *ᵥ g') =
        star (x ∘ Sum.inl) ⬝ᵥ (x' ∘ Sum.inr) := by
    have e₁ : R *ᵥ (I *ᵥ (x ∘ Sum.inl) + p *ᵥ b) = x ∘ Sum.inl := by
      rw [mulVec_add, mulVec_mulVec, mulVec_mulVec, h.retract, h.left, one_mulVec, zero_mulVec,
        add_zero]
    have e₂ : (1 - I * R - p) *ᵥ (I *ᵥ (x ∘ Sum.inl) + p *ᵥ b) = 0 := by
      rw [mulVec_add, mulVec_mulVec, mulVec_mulVec, hqI, hqp, zero_mulVec, zero_mulVec,
        add_zero]
    rw [dotProduct_add, dot_conjTranspose_mulVec, dot_conjTranspose_mulVec, e₁, e₂, star_zero,
      zero_dotProduct, add_zero]
  refine ⟨fun u hu v hv => ?_, fun u hu => ?_⟩
  · obtain ⟨x, hx, b, g, rfl⟩ := mem_splitLag.1 hu
    obtain ⟨x', hx', b', g', rfl⟩ := mem_splitLag.1 hv
    have h₀ := hL.pairing x hx x' hx'
    rw [planes_pairing] at h₀ ⊢
    simp only [Sum.elim_comp_inl, Sum.elim_comp_inr]
    have e : star (Rᴴ *ᵥ (x ∘ Sum.inr) + (1 - I * R - p)ᴴ *ᵥ g) ⬝ᵥ
        (I *ᵥ (x' ∘ Sum.inl) + p *ᵥ b') = star (x ∘ Sum.inr) ⬝ᵥ (x' ∘ Sum.inl) := by
      rw [star_dotProduct, key x' x b' b g, ← star_dotProduct]
    rw [key x x' b b' g', e]
    exact h₀
  · obtain ⟨x, hx, b, g, rfl⟩ := mem_splitLag.1 hu
    have h₀ := hL.selfInt x hx
    rw [planes_selfInt] at h₀ ⊢
    simp only [Sum.elim_comp_inl, Sum.elim_comp_inr]
    rw [key x x b b g]
    exact h₀

theorem exists_free_idem {α : Type} [Fintype α] [DecidableEq α] (q : Matrix α α Λ)
    (hq : q * q = q) : ∃ s t : ℕ,
      Nonempty ((LinearMap.range (mulVecLin q) × (Fin s → Λ)) ≃ₗ[Λ] (Fin t → Λ)) := by
  set V := LinearMap.range (mulVecLin q) with hV
  let π : (α → Λ) →ₗ[Λ] V := (mulVecLin q).rangeRestrict
  have hs : π ∘ₗ V.subtype = LinearMap.id := by
    refine LinearMap.ext fun v => Subtype.ext ?_
    obtain ⟨u, hu⟩ := v.2
    change q *ᵥ v.1 = v.1
    rw [← hu, mulVecLin_apply, mulVec_mulVec, hq]
  have : Module.Projective Λ V := Module.Projective.of_split V.subtype π hs
  have : Module.Finite Λ V :=
    Module.Finite.of_surjective π (mulVecLin q).surjective_rangeRestrict
  have : Module.IsStablyFree Λ V := stablyFreeProjectives_coeff d V
  obtain ⟨G, _, _, _, _, _⟩ := Module.IsStablyFree.exist_free_prod Λ V
  have : Module.Finite Λ (V × G) := inferInstance
  exact ⟨_, _, ⟨((LinearEquiv.refl Λ V).prodCongr
    (Module.finBasis Λ G).equivFun.symm).trans (Module.finBasis Λ (V × G)).equivFun⟩⟩

theorem IsStableClass.split {L : Submodule Λ (ι ⊕ ι → Λ)} {θ : OddLGroup W k}
    (hθ : IsStableClass k L θ) (h : SplitData I R p) :
    IsStableClass k (splitLag L I R p) θ := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h.facts
  set q := 1 - I * R - p with hq
  obtain ⟨s, a, ⟨α⟩⟩ := exists_free_idem p h.idem
  obtain ⟨t, b, ⟨β⟩⟩ := exists_free_idem q h5
  set V := LinearMap.range (mulVecLin p) with hV
  set Wq := LinearMap.range (mulVecLin q) with hWq
  let πp : (ι' → Λ) →ₗ[Λ] V := (mulVecLin p).rangeRestrict
  let πq : (ι' → Λ) →ₗ[Λ] Wq := (mulVecLin q).rangeRestrict
  have pV (v : V) : p *ᵥ v.1 = v.1 := by
    obtain ⟨u, hu⟩ := v.2
    rw [← hu, mulVecLin_apply, mulVec_mulVec, h.idem]
  have qW (w : Wq) : q *ᵥ w.1 = w.1 := by
    obtain ⟨u, hu⟩ := w.2
    rw [← hu, mulVecLin_apply, mulVec_mulVec, h5]
  have RV (v : V) : R *ᵥ v.1 = 0 := by rw [← pV v, mulVec_mulVec, h.left, zero_mulVec]
  have RW (w : Wq) : R *ᵥ w.1 = 0 := by rw [← qW w, mulVec_mulVec, h1, zero_mulVec]
  have pW (w : Wq) : p *ᵥ w.1 = 0 := by rw [← qW w, mulVec_mulVec, h2, zero_mulVec]
  have qV (v : V) : q *ᵥ v.1 = 0 := by rw [← pV v, mulVec_mulVec, h4, zero_mulVec]
  have pI (c : ι → Λ) : p *ᵥ (I *ᵥ c) = 0 := by rw [mulVec_mulVec, h.right, zero_mulVec]
  have qI (c : ι → Λ) : q *ᵥ (I *ᵥ c) = 0 := by rw [mulVec_mulVec, h3, zero_mulVec]
  have RI (c : ι → Λ) : R *ᵥ (I *ᵥ c) = c := by rw [mulVec_mulVec, h.retract, one_mulVec]
  have πpV (v : V) : πp v.1 = v := Subtype.ext (pV v)
  have πqW (w : Wq) : πq w.1 = w := Subtype.ext (qW w)
  have dec (x : ι' → Λ) : I *ᵥ (R *ᵥ x) + p *ᵥ x + q *ᵥ x = x := by
    rw [mulVec_mulVec, ← add_mulVec, ← add_mulVec, hq]
    have e : I * R + p + (1 - I * R - p) = 1 := by abel
    rw [e, one_mulVec]
  let s₁ := LinearEquiv.sumArrowLequivProdArrow (ι' ⊕ Fin s) (Fin t) Λ Λ
  let s₂ := LinearEquiv.sumArrowLequivProdArrow ι' (Fin s) Λ Λ
  let u₁ := LinearEquiv.sumArrowLequivProdArrow (ι ⊕ Fin a) (Fin b) Λ Λ
  let u₂ := LinearEquiv.sumArrowLequivProdArrow ι (Fin a) Λ Λ
  let x₀ : ((ι' ⊕ Fin s) ⊕ Fin t → Λ) →ₗ[Λ] (ι' → Λ) :=
    LinearMap.funLeft Λ Λ (Sum.inl ∘ Sum.inl)
  let y₀ : ((ι' ⊕ Fin s) ⊕ Fin t → Λ) →ₗ[Λ] (Fin s → Λ) :=
    LinearMap.funLeft Λ Λ (Sum.inl ∘ Sum.inr)
  let z₀ : ((ι' ⊕ Fin s) ⊕ Fin t → Λ) →ₗ[Λ] (Fin t → Λ) := LinearMap.funLeft Λ Λ Sum.inr
  let c₀ : ((ι ⊕ Fin a) ⊕ Fin b → Λ) →ₗ[Λ] (ι → Λ) := LinearMap.funLeft Λ Λ (Sum.inl ∘ Sum.inl)
  let A₀ : ((ι ⊕ Fin a) ⊕ Fin b → Λ) →ₗ[Λ] (Fin a → Λ) :=
    LinearMap.funLeft Λ Λ (Sum.inl ∘ Sum.inr)
  let B₀ : ((ι ⊕ Fin a) ⊕ Fin b → Λ) →ₗ[Λ] (Fin b → Λ) := LinearMap.funLeft Λ Λ Sum.inr
  let f : ((ι' ⊕ Fin s) ⊕ Fin t → Λ) →ₗ[Λ] ((ι ⊕ Fin a) ⊕ Fin b → Λ) :=
    u₁.symm.toLinearMap ∘ₗ LinearMap.prod
      (u₂.symm.toLinearMap ∘ₗ LinearMap.prod (mulVecLin R ∘ₗ x₀)
        (α.toLinearMap ∘ₗ LinearMap.prod (πp ∘ₗ x₀) y₀))
      (β.toLinearMap ∘ₗ LinearMap.prod (πq ∘ₗ x₀) z₀)
  let αi : (Fin a → Λ) →ₗ[Λ] V × (Fin s → Λ) := α.symm.toLinearMap
  let βi : (Fin b → Λ) →ₗ[Λ] Wq × (Fin t → Λ) := β.symm.toLinearMap
  let g : ((ι ⊕ Fin a) ⊕ Fin b → Λ) →ₗ[Λ] ((ι' ⊕ Fin s) ⊕ Fin t → Λ) :=
    s₁.symm.toLinearMap ∘ₗ LinearMap.prod
      (s₂.symm.toLinearMap ∘ₗ LinearMap.prod
        (mulVecLin I ∘ₗ c₀ + V.subtype ∘ₗ LinearMap.fst _ _ _ ∘ₗ αi ∘ₗ A₀ +
          Wq.subtype ∘ₗ LinearMap.fst _ _ _ ∘ₗ βi ∘ₗ B₀)
        (LinearMap.snd _ _ _ ∘ₗ αi ∘ₗ A₀))
      (LinearMap.snd _ _ _ ∘ₗ βi ∘ₗ B₀)
  have fx (z) : c₀ (f z) = R *ᵥ x₀ z := rfl
  have fA (z) : A₀ (f z) = α (πp (x₀ z), y₀ z) := rfl
  have fB (z) : B₀ (f z) = β (πq (x₀ z), z₀ z) := rfl
  have gx (u) : x₀ (g u) = I *ᵥ c₀ u + (αi (A₀ u)).1.1 + (βi (B₀ u)).1.1 := rfl
  have gy (u) : y₀ (g u) = (αi (A₀ u)).2 := rfl
  have gz (u) : z₀ (g u) = (βi (B₀ u)).2 := rfl
  have extT (z z' : (ι' ⊕ Fin s) ⊕ Fin t → Λ) (e1 : x₀ z = x₀ z') (e2 : y₀ z = y₀ z')
      (e3 : z₀ z = z₀ z') : z = z' := by
    funext i
    rcases i with (i | i) | i
    · exact congrFun e1 i
    · exact congrFun e2 i
    · exact congrFun e3 i
  have extU (u u' : (ι ⊕ Fin a) ⊕ Fin b → Λ) (e1 : c₀ u = c₀ u') (e2 : A₀ u = A₀ u')
      (e3 : B₀ u = B₀ u') : u = u' := by
    funext i
    rcases i with (i | i) | i
    · exact congrFun e1 i
    · exact congrFun e2 i
    · exact congrFun e3 i
  have fg (u) : f (g u) = u := by
    have h₁ : R *ᵥ x₀ (g u) = c₀ u := by
      rw [gx, mulVec_add, mulVec_add, RI, RV, RW, add_zero, add_zero]
    have h₂ : πp (x₀ (g u)) = (αi (A₀ u)).1 := by
      refine Subtype.ext ?_
      change p *ᵥ x₀ (g u) = _
      rw [gx, mulVec_add, mulVec_add, pI, pV, pW, zero_add, add_zero]
    have h₃ : πq (x₀ (g u)) = (βi (B₀ u)).1 := by
      refine Subtype.ext ?_
      change q *ᵥ x₀ (g u) = _
      rw [gx, mulVec_add, mulVec_add, qI, qV, qW, zero_add, zero_add]
    refine extU _ _ (by rw [fx, h₁]) ?_ ?_
    · rw [fA, h₂, gy]
      exact α.apply_symm_apply _
    · rw [fB, h₃, gz]
      exact β.apply_symm_apply _
  have gf (z) : g (f z) = z := by
    have h₂ : αi (A₀ (f z)) = (πp (x₀ z), y₀ z) := α.symm_apply_apply _
    have h₃ : βi (B₀ (f z)) = (πq (x₀ z), z₀ z) := β.symm_apply_apply _
    refine extT _ _ ?_ (by rw [gy, h₂]) (by rw [gz, h₃])
    rw [gx, fx, h₂, h₃]
    exact dec _
  set M := LinearMap.toMatrix' f with hM
  set N := LinearMap.toMatrix' g with hN
  have Mf (z) : M *ᵥ z = f z := by rw [hM, LinearMap.toMatrix'_mulVec]
  have Ng (u) : N *ᵥ u = g u := by rw [hN, LinearMap.toMatrix'_mulVec]
  have MN : M * N = 1 := matrix_eq_of_mulVec fun u => by
    rw [← mulVec_mulVec, Ng, Mf, fg, one_mulVec]
  have NM : N * M = 1 := matrix_eq_of_mulVec fun z => by
    rw [← mulVec_mulVec, Mf, Ng, gf, one_mulVec]
  refine IsStableClass.of_lagSum_lagF_lagG (a := s) (b := t) ?_
  have h' := (hθ.lagSum_lagF_lagG a b).hyp N M NM MN
  have dual (u : (ι ⊕ Fin a) ⊕ Fin b → Λ) (w : (ι' ⊕ Fin s) ⊕ Fin t → Λ) :
      star u ⬝ᵥ (Nᴴ *ᵥ w) = star (x₀ (g u)) ⬝ᵥ x₀ w + star (y₀ (g u)) ⬝ᵥ y₀ w +
        star (z₀ (g u)) ⬝ᵥ z₀ w := by
    rw [dot_conjTranspose_mulVec, Ng]
    change ∑ i, star (g u i) * w i = _
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    rfl
  have dualU (u v : (ι ⊕ Fin a) ⊕ Fin b → Λ) :
      star u ⬝ᵥ v = star (c₀ u) ⬝ᵥ c₀ v + star (A₀ u) ⬝ᵥ A₀ v + star (B₀ u) ⬝ᵥ B₀ v := by
    change ∑ i, star (u i) * v i = _
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    rfl
  have image : (lagSum (lagSum L (lagF d (Fin a))) (lagG d (Fin b))).map (hypLin N M) =
      lagSum (lagSum (splitLag L I R p) (lagF d (Fin s))) (lagG d (Fin t)) := by
    have back : hypLin M N ∘ₗ hypLin N M = LinearMap.id := by
      refine LinearMap.ext fun z => ?_
      change hypLin M N (hypLin N M z) = z
      rw [hypLin_apply, hypLin_apply, Sum.elim_comp_inl, Sum.elim_comp_inr, mulVec_mulVec,
        mulVec_mulVec, MN, ← conjTranspose_mul, MN, conjTranspose_one, one_mulVec, one_mulVec,
        Sum.elim_comp_inl_inr]
    have forth : hypLin N M ∘ₗ hypLin M N = LinearMap.id := by
      refine LinearMap.ext fun z => ?_
      change hypLin N M (hypLin M N z) = z
      rw [hypLin_apply, hypLin_apply, Sum.elim_comp_inl, Sum.elim_comp_inr, mulVec_mulVec,
        mulVec_mulVec, NM, ← conjTranspose_mul, NM, conjTranspose_one, one_mulVec, one_mulVec,
        Sum.elim_comp_inl_inr]
    have into (v) (hv : v ∈ lagSum (lagSum (splitLag L I R p) (lagF d (Fin s))) (lagG d (Fin t))) :
        hypLin M N v ∈ lagSum (lagSum L (lagF d (Fin a))) (lagG d (Fin b)) := by
      obtain ⟨⟨hsp, hF⟩, hG⟩ := hv
      obtain ⟨x, hx, bb, gg, hxv⟩ := mem_splitLag.1 hsp
      set v1 := v ∘ Sum.inl with hv1
      set v2 := v ∘ Sum.inr with hv2
      have e₁ : x₀ v1 = I *ᵥ (x ∘ Sum.inl) + p *ᵥ bb := by
        funext i
        exact congrFun hxv (Sum.inl i)
      have e₂ : x₀ v2 = Rᴴ *ᵥ (x ∘ Sum.inr) + qᴴ *ᵥ gg := by
        funext i
        exact congrFun hxv (Sum.inr i)
      have e₃ : y₀ v2 = 0 := by
        funext i
        exact congrFun ((mem_lagF _).1 hF) i
      have e₄ : z₀ v1 = 0 := by
        funext i
        exact congrFun ((mem_lagG _).1 hG) i
      have first : M *ᵥ v1 = f v1 := Mf v1
      have c₁ : c₀ (f v1) = x ∘ Sum.inl := by
        rw [fx, e₁, mulVec_add, RI, mulVec_mulVec, h.left, zero_mulVec, add_zero]
      have B₁ : B₀ (f v1) = 0 := by
        have hq0 : πq (x₀ v1) = 0 := by
          refine Subtype.ext ?_
          change q *ᵥ x₀ v1 = 0
          rw [e₁, mulVec_add, qI, mulVec_mulVec, h4, zero_mulVec, add_zero]
        rw [fB, hq0, e₄]
        exact map_zero β
      have dualEq (u) : star u ⬝ᵥ (Nᴴ *ᵥ v2) = star (c₀ u) ⬝ᵥ (x ∘ Sum.inr) +
          star ((βi (B₀ u)).1.1) ⬝ᵥ (qᴴ *ᵥ gg) + star ((βi (B₀ u)).2) ⬝ᵥ z₀ v2 := by
        rw [dual, e₃, dotProduct_zero, add_zero, gx, gz, e₂]
        congr 1
        rw [dotProduct_add, dot_conjTranspose_mulVec, dot_conjTranspose_mulVec, mulVec_add,
          mulVec_add, mulVec_add, mulVec_add, RI, RV, RW, qI, qV, qW, add_zero, add_zero,
          zero_add, zero_add, dot_conjTranspose_mulVec, qW]
      have c₂ : c₀ (Nᴴ *ᵥ v2) = x ∘ Sum.inr := by
        refine eq_of_dot_eq fun c => ?_
        let u : (ι ⊕ Fin a) ⊕ Fin b → Λ := Sum.elim (Sum.elim c 0) 0
        have u₁ : c₀ u = c := rfl
        have u₂ : A₀ u = 0 := rfl
        have u₃ : B₀ u = 0 := rfl
        have h₁ := dualEq u
        rw [dualU, u₁, u₂, u₃] at h₁
        simp only [star_zero, zero_dotProduct, add_zero, map_zero, Prod.fst_zero, Prod.snd_zero,
          ZeroMemClass.coe_zero] at h₁
        exact h₁
      have A₂ : A₀ (Nᴴ *ᵥ v2) = 0 := by
        refine eq_of_dot_eq fun c => ?_
        let u : (ι ⊕ Fin a) ⊕ Fin b → Λ := Sum.elim (Sum.elim 0 c) 0
        have u₁ : c₀ u = 0 := rfl
        have u₂ : A₀ u = c := rfl
        have u₃ : B₀ u = 0 := rfl
        have h₁ := dualEq u
        rw [dualU, u₁, u₂, u₃] at h₁
        simp only [star_zero, zero_dotProduct, add_zero, zero_add, map_zero, Prod.fst_zero,
          Prod.snd_zero, ZeroMemClass.coe_zero] at h₁
        rw [dotProduct_zero]
        exact h₁
      rw [hypLin_apply, ← hv1, ← hv2, first]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · change (Sum.elim (f v1) (Nᴴ *ᵥ v2) ∘ leftPlane (ι ⊕ Fin a) (Fin b)) ∘
          leftPlane ι (Fin a) ∈ L
        have e : (Sum.elim (f v1) (Nᴴ *ᵥ v2) ∘ leftPlane (ι ⊕ Fin a) (Fin b)) ∘
            leftPlane ι (Fin a) = Sum.elim (c₀ (f v1)) (c₀ (Nᴴ *ᵥ v2)) := by
          funext i
          rcases i with i | i <;> rfl
        rw [e, c₁, c₂, Sum.elim_comp_inl_inr]
        exact hx
      · exact (mem_lagF _).2 A₂
      · exact (mem_lagG _).2 B₁
    have fro (w) (hw : w ∈ lagSum (lagSum L (lagF d (Fin a))) (lagG d (Fin b))) :
        hypLin N M w ∈ lagSum (lagSum (splitLag L I R p) (lagF d (Fin s))) (lagG d (Fin t)) := by
      obtain ⟨⟨hxL, hF⟩, hG⟩ := hw
      set w1 := w ∘ Sum.inl with hw1
      set w2 := w ∘ Sum.inr with hw2
      set x : ι ⊕ ι → Λ := Sum.elim (c₀ w1) (c₀ w2) with hx
      have xL : x ∈ L := by
        have e : (w ∘ leftPlane (ι ⊕ Fin a) (Fin b)) ∘ leftPlane ι (Fin a) = x := by
          funext i
          rcases i with i | i <;> rfl
        change (w ∘ leftPlane (ι ⊕ Fin a) (Fin b)) ∘ leftPlane ι (Fin a) ∈ L at hxL
        rw [e] at hxL
        exact hxL
      have e₃ : A₀ w2 = 0 := by
        funext i
        exact congrFun ((mem_lagF _).1 hF) i
      have e₄ : B₀ w1 = 0 := by
        funext i
        exact congrFun ((mem_lagG _).1 hG) i
      have first : N *ᵥ w1 = g w1 := Ng w1
      have zβ : βi (0 : Fin b → Λ) = 0 := map_zero βi
      have g₁ : x₀ (g w1) = I *ᵥ c₀ w1 + p *ᵥ (αi (A₀ w1)).1.1 := by
        rw [gx, e₄, zβ, pV]
        exact add_zero _
      have g₃ : z₀ (g w1) = 0 := by
        rw [gz, e₄, zβ]
        rfl
      set D := B₀ w2 with hD
      let Bq : (ι' → Λ) →ₗ[Λ] (Fin b → Λ) :=
        β.toLinearMap ∘ₗ LinearMap.prod πq 0
      let Bz : (Fin t → Λ) →ₗ[Λ] (Fin b → Λ) := β.toLinearMap ∘ₗ LinearMap.prod 0 LinearMap.id
      set gg := (LinearMap.toMatrix' Bq)ᴴ *ᵥ D with hgg
      set w0 := (LinearMap.toMatrix' Bz)ᴴ *ᵥ D with hw0
      set v2 : (ι' ⊕ Fin s) ⊕ Fin t → Λ :=
        Sum.elim (Sum.elim (Rᴴ *ᵥ c₀ w2 + qᴴ *ᵥ gg) 0) w0 with hv2
      have dual2 : Nᴴ *ᵥ (M ᴴ *ᵥ w2) = w2 := by
        rw [mulVec_mulVec, ← conjTranspose_mul, MN, conjTranspose_one, one_mulVec]
      have Nv2 : Nᴴ *ᵥ v2 = w2 := by
        refine eq_of_dot_eq fun u => ?_
        have v2x : x₀ v2 = Rᴴ *ᵥ c₀ w2 + qᴴ *ᵥ gg := rfl
        have v2y : y₀ v2 = 0 := rfl
        have v2z : z₀ v2 = w0 := rfl
        rw [dual, v2x, v2y, v2z, dotProduct_zero, add_zero, gx, gz, dualU, e₃, dotProduct_zero,
          add_zero]
        set vA := (αi (A₀ u)).1
        set wB := (βi (B₀ u)).1
        set zB := (βi (B₀ u)).2
        have k₁ : star (I *ᵥ c₀ u + vA.1 + wB.1) ⬝ᵥ (Rᴴ *ᵥ c₀ w2 + qᴴ *ᵥ gg) =
            star (c₀ u) ⬝ᵥ c₀ w2 + star wB.1 ⬝ᵥ gg := by
          rw [dotProduct_add, dot_conjTranspose_mulVec, dot_conjTranspose_mulVec, mulVec_add,
            mulVec_add, mulVec_add, mulVec_add, RI, RV, RW, qI, qV, qW, add_zero, add_zero,
            zero_add, zero_add]
        have k₂ : star wB.1 ⬝ᵥ gg = star (Bq wB.1) ⬝ᵥ D := by
          rw [hgg, dot_conjTranspose_mulVec, LinearMap.toMatrix'_mulVec]
        have k₃ : star zB ⬝ᵥ w0 = star (Bz zB) ⬝ᵥ D := by
          rw [hw0, dot_conjTranspose_mulVec, LinearMap.toMatrix'_mulVec]
        have k₄ : Bq wB.1 + Bz zB = B₀ u := by
          have e₁ : Bq wB.1 = β (wB, 0) := by
            change β (πq wB.1, 0) = _
            rw [πqW]
          have e₂ : Bz zB = β (0, zB) := rfl
          rw [e₁, e₂, ← map_add, Prod.mk_add_mk, add_zero, zero_add]
          exact β.apply_symm_apply _
        rw [k₁, k₂, k₃, add_assoc, ← add_dotProduct, ← star_add, k₄]
      rw [hypLin_apply, ← hw1, ← hw2, first]
      have dualv : (M)ᴴ *ᵥ w2 = v2 := by
        have h₁ := congrArg (fun z => Mᴴ *ᵥ z) Nv2
        simp only [mulVec_mulVec, ← conjTranspose_mul, NM, conjTranspose_one, one_mulVec] at h₁
        exact h₁.symm
      rw [dualv]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · change (Sum.elim (g w1) v2 ∘ leftPlane (ι' ⊕ Fin s) (Fin t)) ∘ leftPlane ι' (Fin s) ∈
          splitLag L I R p
        have e : (Sum.elim (g w1) v2 ∘ leftPlane (ι' ⊕ Fin s) (Fin t)) ∘ leftPlane ι' (Fin s) =
            Sum.elim (x₀ (g w1)) (x₀ v2) := by
          funext i
          rcases i with i | i <;> rfl
        rw [e]
        refine mem_splitLag.2 ⟨x, xL, (αi (A₀ w1)).1.1, gg, ?_⟩
        rw [hx, Sum.elim_comp_inl, Sum.elim_comp_inr, g₁]
        rfl
      · exact (mem_lagF _).2 rfl
      · exact (mem_lagG _).2 g₃
    ext v
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact fro w hw
    · intro hv
      exact ⟨hypLin M N v, into v hv, LinearMap.congr_fun forth v⟩
  rwa [image] at h'

end Novikov.WallSurgery.Tori.EvenResidue
