module

public import Novikov.WallSurgery.LGroup.Even
public import Novikov.WallSurgery.LGroup.Stable

@[expose] public section

noncomputable section

namespace Novikov.Wall

open Matrix
open scoped Matrix

variable {π : Type*} [Group π] {w : π →* ℤˣ} {k : ℕ}

local notation "Λ" => OrientedGroupRing w

section Commute

variable {ι κ μ R : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype μ]
  [DecidableEq μ] [Ring R]

theorem extendMatrix_sub_one_of_left (f : ι ↪ κ) (A : Matrix ι ι R) {i : κ}
    (hi : i ∉ Set.range f) (j : κ) : (extendMatrix f A - 1) i j = 0 := by
  rw [Matrix.sub_apply, extendMatrix_apply_left f A hi, sub_self]

theorem extendMatrix_sub_one_of_right (f : ι ↪ κ) (A : Matrix ι ι R) (i : κ) {j : κ}
    (hj : j ∉ Set.range f) : (extendMatrix f A - 1) i j = 0 := by
  rw [Matrix.sub_apply, extendMatrix_apply_right f A i hj, sub_self]

theorem extendMatrix_sub_one_mul (f : ι ↪ κ) (g : μ ↪ κ)
    (h : Disjoint (Set.range f) (Set.range g)) (C : Matrix ι ι R) (D : Matrix μ μ R) :
    (extendMatrix f C - 1) * (extendMatrix g D - 1) = 0 := by
  refine Matrix.ext fun i j => Finset.sum_eq_zero fun x _ => ?_
  change (extendMatrix f C - 1) i x * (extendMatrix g D - 1) x j = 0
  by_cases hx : x ∈ Set.range f
  · rw [extendMatrix_sub_one_of_left g D (Set.disjoint_left.1 h hx), mul_zero]
  · rw [extendMatrix_sub_one_of_right f C i hx, zero_mul]

theorem extendGL_commute (f : ι ↪ κ) (g : μ ↪ κ) (h : Disjoint (Set.range f) (Set.range g))
    (A : GL ι R) (B : GL μ R) : Commute (extendGL f A) (extendGL g B) := by
  refine Units.ext ?_
  change extendMatrix f A.val * extendMatrix g B.val = extendMatrix g B.val * extendMatrix f A.val
  have h1 := extendMatrix_sub_one_mul f g h A.val B.val
  have h2 := extendMatrix_sub_one_mul g f h.symm B.val A.val
  set X := extendMatrix f A.val
  set Y := extendMatrix g B.val
  have e1 : X * Y = (X - 1) * (Y - 1) + X + Y - 1 := by noncomm_ring
  have e2 : Y * X = (Y - 1) * (X - 1) + X + Y - 1 := by noncomm_ring
  rw [e1, e2, h1, h2]

end Commute

section Planes

variable {r s t : ℕ}

def embSU (w : π →* ℤˣ) (k : ℕ) {s t : ℕ} (f : Fin s ↪ Fin t) : SU w k s →* SU w k t :=
  ((extendGL (f.sumMap f)).comp (SU w k s).subtype).codRestrict (SU w k t) fun U => by
    refine ⟨HermitianForm.extendGL_mem_unitaryGroup (φ := fromBlocks 0 1 0 0) _ ?_ ?_ ?_ U.2.1,
      extendGL_mem_simpleGL _ U.2.2⟩
    · refine Matrix.ext fun a b => ?_
      rcases a with a | a <;> rcases b with b | b <;> simp [one_apply, f.injective.eq_iff]
    · rintro a (j | j) hj <;> rcases a with a | a <;>
        simp only [Function.Embedding.coe_sumMap, Sum.map_inl, Sum.map_inr, fromBlocks_apply₁₁,
          fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.zero_apply]
      exact one_apply_ne fun e => hj ⟨Sum.inr a, congrArg Sum.inr e⟩
    · rintro a (j | j) hj <;> rcases a with a | a <;>
        simp only [Function.Embedding.coe_sumMap, Sum.map_inl, Sum.map_inr, fromBlocks_apply₁₁,
          fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.zero_apply]
      exact one_apply_ne fun e => hj ⟨Sum.inl a, congrArg Sum.inl e.symm⟩

theorem embSU_trans (f : Fin r ↪ Fin s) (g : Fin s ↪ Fin t) (U : SU w k r) :
    embSU w k g (embSU w k f U) = embSU w k (f.trans g) U := by
  refine Subtype.ext (Units.ext ?_)
  change extendMatrix (g.sumMap g) (extendMatrix (f.sumMap f) U.1.val) =
    extendMatrix ((f.trans g).sumMap (f.trans g)) U.1.val
  rw [extendMatrix_trans]
  congr 2
  ext (a | a) <;> rfl

theorem embSU_commute (f : Fin r ↪ Fin t) (g : Fin s ↪ Fin t)
    (h : Disjoint (Set.range f) (Set.range g)) (U : SU w k r) (V : SU w k s) :
    Commute (embSU w k f U) (embSU w k g V) := by
  refine Subtype.ext (extendGL_commute _ _ ?_ _ _)
  refine Set.disjoint_left.2 ?_
  rintro x ⟨a | a, rfl⟩ ⟨b | b, hb⟩
  · exact Set.disjoint_left.1 h ⟨a, rfl⟩ ⟨b, Sum.inl_injective hb⟩
  · exact Sum.inr_ne_inl hb
  · exact Sum.inl_ne_inr hb
  · exact Set.disjoint_left.1 h ⟨a, rfl⟩ ⟨b, Sum.inr_injective hb⟩

theorem mem_unitaryGroup_iff_comp {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : HermitianForm w k ι) (U : GL ι Λ) :
    U ∈ a.unitaryGroup ↔ a.comp (U : Matrix ι ι Λ) = a := by
  constructor
  · intro h
    exact HermitianForm.ext' h.1 h.2
  · intro h
    exact ⟨fun x y => congrArg (fun b : HermitianForm w k ι => b.pairing x y) h,
      fun x => congrArg (fun b : HermitianForm w k ι => b.selfInt x) h⟩

def hyperbolicSU {C : GL (Fin r) Λ} (hC : C ∈ simpleGL (Fin r)) : SU w k r :=
  ⟨hyperbolicGL C, (mem_unitaryGroup_iff_comp _ _).2
    (HermitianForm.hyperbolic_comp_hyperbolicGL C), hyperbolicGL_mem_simpleGL hC⟩

theorem hyperbolicSU_mem_TU {C : GL (Fin r) Λ} (hC : C ∈ simpleGL (Fin r)) :
    hyperbolicSU (k := k) hC ∈ TU w k r := by
  have h : blockMatrix (hyperbolicSU (k := k) hC).1 = fromBlocks C.val 0 0
      (((star C)⁻¹ : GL (Fin r) Λ) : Matrix (Fin r) (Fin r) Λ) := val_blockGL _ _
  refine ⟨?_, C, hC, ?_⟩
  · rw [h, toBlocks_fromBlocks₂₁]
  · rw [h, toBlocks_fromBlocks₁₁]

def permSU (w : π →* ℤˣ) (k : ℕ) (σ : Equiv.Perm (Fin t)) : SU w k t :=
  hyperbolicSU (permGL_mem_simpleGL (w := w) σ)

theorem permSU_mem_TU (σ : Equiv.Perm (Fin t)) : permSU w k σ ∈ TU w k t :=
  hyperbolicSU_mem_TU _

theorem val_permSU (σ : Equiv.Perm (Fin t)) :
    (permSU w k σ).1.val = fromBlocks (Equiv.Perm.permMatrix Λ σ) 0 0
      (Equiv.Perm.permMatrix Λ σ) := by
  have h : (star (permGL σ : GL (Fin t) Λ))⁻¹ = permGL σ := by
    refine inv_eq_of_mul_eq_one_left (Units.ext ?_)
    change Equiv.Perm.permMatrix Λ σ * (Equiv.Perm.permMatrix Λ σ)ᴴ = 1
    rw [conjTranspose_permMatrix, ← permMatrix_mul, inv_mul_cancel, permMatrix_one]
  change (blockGL (permGL σ) (star (permGL σ : GL (Fin t) Λ))⁻¹).val = _
  rw [h, val_blockGL]
  rfl

theorem permSU_conj (σ : Equiv.Perm (Fin t)) (f : Fin s ↪ Fin t) (U : SU w k s) :
    permSU w k σ * embSU w k (f.trans σ.toEmbedding) U = embSU w k f U * permSU w k σ := by
  refine Subtype.ext (Units.ext ?_)
  change (permSU w k σ).1.val * extendMatrix ((f.trans σ.toEmbedding).sumMap
      (f.trans σ.toEmbedding)) U.1.val =
    extendMatrix (f.sumMap f) U.1.val * (permSU w k σ).1.val
  set τ : Equiv.Perm (Fin t ⊕ Fin t) := σ.sumCongr σ
  have hP : (permSU w k σ).1.val = Equiv.Perm.permMatrix Λ τ := by
    rw [val_permSU]
    refine Matrix.ext fun i j => ?_
    rcases i with i | i <;> rcases j with j | j <;>
      simp [τ, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply]
  have hE : (f.trans σ.toEmbedding).sumMap (f.trans σ.toEmbedding) =
      (f.sumMap f).trans τ.toEmbedding := by
    ext (a | a) <;> rfl
  rw [hP, hE, ← extendMatrix_trans]
  set X := extendMatrix (f.sumMap f) U.1.val
  have h : extendMatrix τ.toEmbedding X = X.submatrix τ.symm τ.symm :=
    val_reindexGL (w := w) τ (extendGL (f.sumMap f) U.1)
  rw [h, Equiv.Perm.permMatrix, PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv,
    submatrix_submatrix, Equiv.symm_comp_self]
  rfl

end Planes

namespace StableSU

variable {r s t : ℕ}

theorem of_suInclusion (h : r ≤ s) (U : SU w k r) : of w k s (suInclusion w k h U) = of w k r U :=
  (DirectLimit.eq_of_le (f := fun _ _ h => suInclusion w k h)
    (⟨r, U⟩ : Σ r, SU w k r) s h).symm

theorem of_embSU_castLE (h : r ≤ s) (U : SU w k r) :
    of w k s (embSU w k (Fin.castLEEmb h) U) = of w k r U :=
  of_suInclusion h U

theorem exists_of (x : StableSU w k) : ∃ r, ∃ U : SU w k r, x = of w k r U := by
  induction x using DirectLimit.induction with
  | ih r U => exact ⟨r, U, rfl⟩

theorem exists_of₂ (x y : StableSU w k) :
    ∃ r, ∃ U V : SU w k r, x = of w k r U ∧ y = of w k r V := by
  obtain ⟨r, U, rfl⟩ := exists_of x
  obtain ⟨s, V, rfl⟩ := exists_of y
  exact ⟨max r s, suInclusion w k (le_max_left r s) U, suInclusion w k (le_max_right r s) V,
    (of_suInclusion _ _).symm, (of_suInclusion _ _).symm⟩

theorem of_TU_mem_RU {U : SU w k r} (hU : U ∈ TU w k r) : of w k r U ∈ RU w k :=
  Subgroup.subset_closure (Or.inl (Set.mem_iUnion.2 ⟨r, U, hU, rfl⟩))

theorem of_sigma_mem_RU : of w k 1 (sigma w k) ∈ RU w k :=
  Subgroup.subset_closure (Or.inr rfl)

theorem of_perm_mem_RU (σ : Equiv.Perm (Fin t)) : of w k t (permSU w k σ) ∈ RU w k :=
  of_TU_mem_RU (permSU_mem_TU σ)

theorem of_embSU_mem_RU_iff (f g : Fin s ↪ Fin t) (U : SU w k s) :
    of w k t (embSU w k f U) ∈ RU w k ↔ of w k t (embSU w k g U) ∈ RU w k := by
  have key : ∀ f g : Fin s ↪ Fin t, ∃ σ : Equiv.Perm (Fin t), f.trans σ.toEmbedding = g := by
    intro f g
    obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair f g f.injective g.injective
    exact ⟨σ, Function.Embedding.ext hσ⟩
  obtain ⟨σ, hσ⟩ := key f g
  have h := congrArg (of w k t) (permSU_conj σ f U)
  rw [hσ, map_mul, map_mul] at h
  have hP := of_perm_mem_RU (w := w) (k := k) σ
  have h1 := (RU w k).mul_mem_cancel_left (y := of w k t (embSU w k g U)) hP
  have h2 := (RU w k).mul_mem_cancel_right (y := of w k t (embSU w k f U)) hP
  rw [← h2, ← h, h1]

theorem of_embSU_mem_RU_iff_of (f : Fin s ↪ Fin t) (U : SU w k s) :
    of w k t (embSU w k f U) ∈ RU w k ↔ of w k s U ∈ RU w k := by
  have h : s ≤ t := by simpa using Fintype.card_le_of_embedding f
  rw [of_embSU_mem_RU_iff f (Fin.castLEEmb h), of_embSU_castLE]

end StableSU

section Sigma

variable {r : ℕ}

theorem sigmaSU_zero : sigmaSU w k 0 = 1 :=
  Subtype.ext (Units.ext (Matrix.ext fun i => by rcases i with i | i <;> exact i.elim0))

theorem extendMatrix_eq_of {ι κ R : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] [Ring R] (f : ι ↪ κ) (A : Matrix ι ι R) (B : Matrix κ κ R)
    (h : B.submatrix f f = A) (hl : ∀ i ∉ Set.range f, ∀ j, B i j = (1 : Matrix κ κ R) i j)
    (hr : ∀ i, ∀ j ∉ Set.range f, B i j = (1 : Matrix κ κ R) i j) : extendMatrix f A = B := by
  refine Matrix.ext fun i j => ?_
  by_cases hi : i ∈ Set.range f
  swap
  · rw [extendMatrix_apply_left f A hi, hl i hi]
  by_cases hj : j ∈ Set.range f
  swap
  · rw [extendMatrix_apply_right f A i hj, hr i j hj]
  obtain ⟨a, rfl⟩ := hi
  obtain ⟨b, rfl⟩ := hj
  rw [extendMatrix_apply, ← h, submatrix_apply]

end Sigma

section Sum

variable {r s : ℕ}

def leftPlanes (r s : ℕ) : Fin r ↪ Fin (r + s) := Fin.castAddEmb s

def rightPlanes (r s : ℕ) : Fin s ↪ Fin (r + s) := Fin.natAddEmb r

theorem disjoint_leftPlanes_rightPlanes (r s : ℕ) :
    Disjoint (Set.range (leftPlanes r s)) (Set.range (rightPlanes r s)) := by
  refine Set.disjoint_left.2 ?_
  rintro x ⟨a, rfl⟩ ⟨b, hb⟩
  have := congrArg Fin.val hb
  simp [leftPlanes, rightPlanes] at this
  omega

def sumSU (U : SU w k r) (V : SU w k s) : SU w k (r + s) :=
  embSU w k (leftPlanes r s) U * embSU w k (rightPlanes r s) V

def sumIndex (r s : ℕ) :
    (Fin r ⊕ Fin s) ⊕ (Fin r ⊕ Fin s) ≃ Fin (r + s) ⊕ Fin (r + s) :=
  finSumFinEquiv.sumCongr finSumFinEquiv

def blockSum {R : Type*} [Ring R] (U : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) R)
    (V : Matrix (Fin s ⊕ Fin s) (Fin s ⊕ Fin s) R) :
    Matrix ((Fin r ⊕ Fin s) ⊕ (Fin r ⊕ Fin s)) ((Fin r ⊕ Fin s) ⊕ (Fin r ⊕ Fin s)) R :=
  fromBlocks (fromBlocks U.toBlocks₁₁ 0 0 V.toBlocks₁₁) (fromBlocks U.toBlocks₁₂ 0 0 V.toBlocks₁₂)
    (fromBlocks U.toBlocks₂₁ 0 0 V.toBlocks₂₁) (fromBlocks U.toBlocks₂₂ 0 0 V.toBlocks₂₂)

theorem val_sumSU (U : SU w k r) (V : SU w k s) :
    (sumSU U V).1.val.submatrix (sumIndex r s) (sumIndex r s) = blockSum U.1.val V.1.val := by
  set f := leftPlanes r s
  set g := rightPlanes r s
  have left : (extendMatrix (f.sumMap f) U.1.val).submatrix (sumIndex r s) (sumIndex r s) =
      blockSum (s := s) U.1.val 1 := by
    have h : extendMatrix (f.sumMap f) U.1.val =
        (blockSum (s := s) U.1.val 1).submatrix (sumIndex r s).symm (sumIndex r s).symm := by
      refine extendMatrix_eq_of _ _ _ (Matrix.ext fun a b => ?_) (fun i hi j => ?_)
        fun i j hj => ?_
      · have h (c : Fin r ⊕ Fin r) : (sumIndex r s).symm (f.sumMap f c) =
            Sum.map Sum.inl Sum.inl c := by
          rw [Equiv.symm_apply_eq]
          rcases c with c | c <;> rfl
        rw [submatrix_apply, submatrix_apply, h, h]
        rcases a with a | a <;> rcases b with b | b <;> rfl
      · obtain ⟨i, rfl⟩ := (sumIndex r s).surjective i
        obtain ⟨j, rfl⟩ := (sumIndex r s).surjective j
        rw [submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
          show (1 : Matrix (Fin (r + s) ⊕ Fin (r + s)) _ (OrientedGroupRing w))
            (sumIndex r s i) (sumIndex r s j) =
              (1 : Matrix _ _ (OrientedGroupRing w)) i j from by
            simp only [one_apply, (sumIndex r s).injective.eq_iff]]
        rcases i with (i | i) | (i | i)
        · exact absurd ⟨Sum.inl i, rfl⟩ hi
        swap
        · exact absurd ⟨Sum.inr i, rfl⟩ hi
        all_goals
          rcases j with (j | j) | (j | j) <;> simp [blockSum, one_apply, toBlocks₁₁, toBlocks₁₂,
            toBlocks₂₁, toBlocks₂₂]
      · obtain ⟨i, rfl⟩ := (sumIndex r s).surjective i
        obtain ⟨j, rfl⟩ := (sumIndex r s).surjective j
        rw [submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
          show (1 : Matrix (Fin (r + s) ⊕ Fin (r + s)) _ (OrientedGroupRing w))
            (sumIndex r s i) (sumIndex r s j) =
              (1 : Matrix _ _ (OrientedGroupRing w)) i j from by
            simp only [one_apply, (sumIndex r s).injective.eq_iff]]
        rcases j with (j | j) | (j | j)
        · exact absurd ⟨Sum.inl j, rfl⟩ hj
        swap
        · exact absurd ⟨Sum.inr j, rfl⟩ hj
        all_goals
          rcases i with (i | i) | (i | i) <;> simp [blockSum, one_apply, toBlocks₁₁, toBlocks₁₂,
            toBlocks₂₁, toBlocks₂₂]
    rw [h, submatrix_submatrix, Equiv.symm_comp_self, submatrix_id_id]
  have right : (extendMatrix (g.sumMap g) V.1.val).submatrix (sumIndex r s) (sumIndex r s) =
      blockSum (r := r) 1 V.1.val := by
    have h : extendMatrix (g.sumMap g) V.1.val =
        (blockSum (r := r) 1 V.1.val).submatrix (sumIndex r s).symm (sumIndex r s).symm := by
      refine extendMatrix_eq_of _ _ _ (Matrix.ext fun a b => ?_) (fun i hi j => ?_)
        fun i j hj => ?_
      · have h (c : Fin s ⊕ Fin s) : (sumIndex r s).symm (g.sumMap g c) =
            Sum.map Sum.inr Sum.inr c := by
          rw [Equiv.symm_apply_eq]
          rcases c with c | c <;> rfl
        rw [submatrix_apply, submatrix_apply, h, h]
        rcases a with a | a <;> rcases b with b | b <;> rfl
      · obtain ⟨i, rfl⟩ := (sumIndex r s).surjective i
        obtain ⟨j, rfl⟩ := (sumIndex r s).surjective j
        rw [submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
          show (1 : Matrix (Fin (r + s) ⊕ Fin (r + s)) _ (OrientedGroupRing w))
            (sumIndex r s i) (sumIndex r s j) =
              (1 : Matrix _ _ (OrientedGroupRing w)) i j from by
            simp only [one_apply, (sumIndex r s).injective.eq_iff]]
        rcases i with (i | i) | (i | i)
        swap
        · exact absurd ⟨Sum.inl i, rfl⟩ hi
        rotate_right
        · exact absurd ⟨Sum.inr i, rfl⟩ hi
        all_goals
          rcases j with (j | j) | (j | j) <;> simp [blockSum, one_apply, toBlocks₁₁, toBlocks₁₂,
            toBlocks₂₁, toBlocks₂₂]
      · obtain ⟨i, rfl⟩ := (sumIndex r s).surjective i
        obtain ⟨j, rfl⟩ := (sumIndex r s).surjective j
        rw [submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
          show (1 : Matrix (Fin (r + s) ⊕ Fin (r + s)) _ (OrientedGroupRing w))
            (sumIndex r s i) (sumIndex r s j) =
              (1 : Matrix _ _ (OrientedGroupRing w)) i j from by
            simp only [one_apply, (sumIndex r s).injective.eq_iff]]
        rcases j with (j | j) | (j | j)
        swap
        · exact absurd ⟨Sum.inl j, rfl⟩ hj
        rotate_right
        · exact absurd ⟨Sum.inr j, rfl⟩ hj
        all_goals
          rcases i with (i | i) | (i | i) <;> simp [blockSum, one_apply, toBlocks₁₁, toBlocks₁₂,
            toBlocks₂₁, toBlocks₂₂]
    rw [h, submatrix_submatrix, Equiv.symm_comp_self, submatrix_id_id]
  change (extendMatrix (f.sumMap f) U.1.val * extendMatrix (g.sumMap g) V.1.val).submatrix
    (sumIndex r s) (sumIndex r s) = _
  rw [← submatrix_mul_equiv (e₂ := sumIndex r s), left, right]
  have one_blocks (n : ℕ) :
      (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (OrientedGroupRing w)).toBlocks₁₁ = 1 ∧
      (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (OrientedGroupRing w)).toBlocks₁₂ = 0 ∧
      (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (OrientedGroupRing w)).toBlocks₂₁ = 0 ∧
      (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (OrientedGroupRing w)).toBlocks₂₂ = 1 := by
    rw [← fromBlocks_one]
    exact ⟨toBlocks_fromBlocks₁₁ .., toBlocks_fromBlocks₁₂ .., toBlocks_fromBlocks₂₁ ..,
      toBlocks_fromBlocks₂₂ ..⟩
  simp only [blockSum, (one_blocks r).1, (one_blocks r).2.1, (one_blocks r).2.2.1,
    (one_blocks r).2.2.2, (one_blocks s).1, (one_blocks s).2.1, (one_blocks s).2.2.1,
    (one_blocks s).2.2.2, fromBlocks_multiply]
  simp [fromBlocks_add]

end Sum

theorem of_sigmaSU_mem_RU (r : ℕ) : StableSU.of w k r (sigmaSU w k r) ∈ RU w k := by
  induction r with
  | zero => rw [sigmaSU_zero, map_one]; exact one_mem _
  | succ r ih =>
    have h : sigmaSU w k (r + 1) = sumSU (sigmaSU w k r) (sigmaSU w k 1) := by
      refine Subtype.ext (Units.ext ?_)
      have h := val_sumSU (sigmaSU w k r) (sigmaSU w k 1)
      have h' : (sigmaSU w k (r + 1)).1.val.submatrix (sumIndex r 1) (sumIndex r 1) =
          blockSum (sigmaSU w k r).1.val (sigmaSU w k 1).1.val := by
        have e (n : ℕ) : (sigmaSU w k n).1.val = fromBlocks 0 1 (sign k • 1) 0 := rfl
        have one_sum : (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (OrientedGroupRing w)).submatrix
            (finSumFinEquiv : Fin r ⊕ Fin 1 ≃ Fin (r + 1)) finSumFinEquiv =
              fromBlocks 1 0 0 1 := by
          rw [submatrix_one_equiv, fromBlocks_one]
        rw [e, e, e, blockSum]
        simp only [toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁,
          toBlocks_fromBlocks₂₂, sumIndex]
        have key (M N P Q : Matrix (Fin (r + 1)) (Fin (r + 1)) (OrientedGroupRing w)) :
            (fromBlocks M N P Q).submatrix (finSumFinEquiv.sumCongr finSumFinEquiv)
              (finSumFinEquiv.sumCongr finSumFinEquiv :
                (Fin r ⊕ Fin 1) ⊕ (Fin r ⊕ Fin 1) → Fin (r + 1) ⊕ Fin (r + 1)) =
              fromBlocks (M.submatrix finSumFinEquiv finSumFinEquiv)
                (N.submatrix finSumFinEquiv finSumFinEquiv)
                (P.submatrix finSumFinEquiv finSumFinEquiv)
                (Q.submatrix finSumFinEquiv finSumFinEquiv) := by
          refine Matrix.ext fun a b => ?_
          rcases a with a | a <;> rcases b with b | b <;> rfl
        rw [key, submatrix_smul, Pi.smul_apply, Pi.smul_apply, one_sum, fromBlocks_smul]
        simp only [submatrix_zero, Pi.zero_apply, smul_zero, fromBlocks_zero]
      have := h'.trans h.symm
      exact (Matrix.reindex (sumIndex r 1).symm (sumIndex r 1).symm).injective this
    rw [h, sumSU, map_mul]
    refine mul_mem ?_ ?_
    · rw [leftPlanes]
      exact (StableSU.of_embSU_mem_RU_iff_of _ _).2 ih
    · exact (StableSU.of_embSU_mem_RU_iff_of _ _).2 StableSU.of_sigma_mem_RU

end Novikov.Wall
