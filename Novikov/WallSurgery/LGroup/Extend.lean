module

public import Novikov.WallSurgery.LGroup.Basic
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.Logic.Equiv.Set

@[expose] public section

noncomputable section

namespace Novikov.Wall

open Matrix MonoidAlgebra MulOpposite
open scoped Matrix

variable {π : Type*} [Group π] {w : π →* ℤˣ}

local notation "Λ" => OrientedGroupRing w

section Extend

variable {ι κ μ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype μ] [DecidableEq μ] {R : Type*} [Ring R]

open Classical in
def extendEquiv (f : ι ↪ κ) : ι ⊕ ↥(Set.range f)ᶜ ≃ κ :=
  ((Equiv.ofInjective f f.injective).sumCongr (Equiv.refl _)).trans (Equiv.Set.sumCompl _)

open Classical in
def extendMatrix (f : ι ↪ κ) : Matrix ι ι R →* Matrix κ κ R where
  toFun A := Matrix.reindex (extendEquiv f) (extendEquiv f) (fromBlocks A 0 0 1)
  map_one' := by rw [fromBlocks_one, reindex_apply, submatrix_one_equiv]
  map_mul' A B := by
    simp [reindex_apply, submatrix_mul_equiv, fromBlocks_multiply]

def extendGL (f : ι ↪ κ) : GL ι R →* GL κ R := Units.map (extendMatrix f)

omit [DecidableEq ι] [Fintype κ] in
theorem extendEquiv_inl (f : ι ↪ κ) (a : ι) : extendEquiv f (Sum.inl a) = f a := rfl

omit [DecidableEq ι] [Fintype κ] in
theorem extendEquiv_inr (f : ι ↪ κ) (a : ↥(Set.range f)ᶜ) : extendEquiv f (Sum.inr a) = a.1 := rfl

theorem extendMatrix_apply (f : ι ↪ κ) (A : Matrix ι ι R) (a b : ι) :
    extendMatrix f A (f a) (f b) = A a b := by
  change fromBlocks A 0 0 1 ((extendEquiv f).symm (f a)) ((extendEquiv f).symm (f b)) = _
  rw [← extendEquiv_inl f a, ← extendEquiv_inl f b, Equiv.symm_apply_apply,
    Equiv.symm_apply_apply, fromBlocks_apply₁₁]

theorem extendMatrix_apply_left (f : ι ↪ κ) (A : Matrix ι ι R) {i : κ} (hi : i ∉ Set.range f)
    (j : κ) : extendMatrix f A i j = (1 : Matrix κ κ R) i j := by
  obtain ⟨b, rfl⟩ := (extendEquiv f).surjective j
  change fromBlocks A 0 0 1 ((extendEquiv f).symm i) ((extendEquiv f).symm (extendEquiv f b)) = _
  have h : (extendEquiv f).symm i = Sum.inr ⟨i, hi⟩ := (extendEquiv f).symm_apply_eq.2 rfl
  rw [h, Equiv.symm_apply_apply]
  rcases b with b | b
  · rw [fromBlocks_apply₂₁, Matrix.zero_apply, extendEquiv_inl, one_apply_ne]
    exact fun h => hi ⟨b, h.symm⟩
  · rw [fromBlocks_apply₂₂, extendEquiv_inr]
    simp only [one_apply, Subtype.ext_iff]

theorem extendMatrix_apply_right (f : ι ↪ κ) (A : Matrix ι ι R) (i : κ) {j : κ}
    (hj : j ∉ Set.range f) : extendMatrix f A i j = (1 : Matrix κ κ R) i j := by
  obtain ⟨a, rfl⟩ := (extendEquiv f).surjective i
  change fromBlocks A 0 0 1 ((extendEquiv f).symm (extendEquiv f a)) ((extendEquiv f).symm j) = _
  have h : (extendEquiv f).symm j = Sum.inr ⟨j, hj⟩ := (extendEquiv f).symm_apply_eq.2 rfl
  rw [h, Equiv.symm_apply_apply]
  rcases a with a | a
  · rw [fromBlocks_apply₁₂, Matrix.zero_apply, extendEquiv_inl, one_apply_ne]
    exact fun h => hj ⟨a, h⟩
  · rw [fromBlocks_apply₂₂, extendEquiv_inr]
    simp only [one_apply, Subtype.ext_iff]

theorem extendMatrix_refl (A : Matrix ι ι R) :
    extendMatrix (Function.Embedding.refl ι) A = A :=
  Matrix.ext fun a b => extendMatrix_apply (Function.Embedding.refl ι) A a b

theorem extendMatrix_trans (f : ι ↪ κ) (g : κ ↪ μ) (A : Matrix ι ι R) :
    extendMatrix g (extendMatrix f A) = extendMatrix (f.trans g) A := by
  refine Matrix.ext fun i j => ?_
  by_cases hi : i ∈ Set.range (f.trans g)
  swap
  · rw [extendMatrix_apply_left (f.trans g) A hi]
    by_cases hg : i ∈ Set.range g
    swap
    · rw [extendMatrix_apply_left g _ hg]
    obtain ⟨a, rfl⟩ := hg
    have ha : a ∉ Set.range f := fun ⟨c, hc⟩ => hi ⟨c, congrArg g hc⟩
    by_cases hj : j ∈ Set.range g
    swap
    · rw [extendMatrix_apply_right g _ _ hj]
    obtain ⟨b, rfl⟩ := hj
    rw [extendMatrix_apply, extendMatrix_apply_left f A ha]
    simp [one_apply, g.injective.eq_iff]
  by_cases hj : j ∈ Set.range (f.trans g)
  swap
  · rw [extendMatrix_apply_right (f.trans g) A _ hj]
    by_cases hg : j ∈ Set.range g
    swap
    · rw [extendMatrix_apply_right g _ _ hg]
    obtain ⟨b, rfl⟩ := hg
    have hb : b ∉ Set.range f := fun ⟨c, hc⟩ => hj ⟨c, congrArg g hc⟩
    by_cases hi' : i ∈ Set.range g
    swap
    · rw [extendMatrix_apply_left g _ hi']
    obtain ⟨a, rfl⟩ := hi'
    rw [extendMatrix_apply, extendMatrix_apply_right f A _ hb]
    simp [one_apply, g.injective.eq_iff]
  obtain ⟨a, rfl⟩ := hi
  obtain ⟨b, rfl⟩ := hj
  rw [extendMatrix_apply (f.trans g)]
  change extendMatrix g (extendMatrix f A) (g (f a)) (g (f b)) = _
  rw [extendMatrix_apply, extendMatrix_apply]

end Extend

section SimpleExtend

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem mk_reindex {p q : ℕ} (e : Fin p ≃ Fin q) (B : GL (Fin p) (MonoidAlgebra ℤ π)) :
    WhiteheadGroup.mk
        (Units.map (reindexRingEquiv (MonoidAlgebra ℤ π) e).toMulEquiv.toMonoidHom B) =
      WhiteheadGroup.mk B := by
  obtain rfl : p = q := by simpa using Fintype.card_congr e
  have hP : Equiv.Perm.permMatrix (MonoidAlgebra ℤ π) e *
      Equiv.Perm.permMatrix (MonoidAlgebra ℤ π) e.symm = 1 := by
    rw [← Matrix.permMatrix_mul]
    have : e.symm * e = 1 := Equiv.ext fun x => e.symm_apply_apply x
    rw [this, Matrix.permMatrix_one]
  have hQ : Equiv.Perm.permMatrix (MonoidAlgebra ℤ π) e.symm *
      Equiv.Perm.permMatrix (MonoidAlgebra ℤ π) e = 1 := by
    rw [← Matrix.permMatrix_mul]
    have : e * e.symm = 1 := Equiv.ext fun x => e.apply_symm_apply x
    rw [this, Matrix.permMatrix_one]
  let P : GL (Fin p) (MonoidAlgebra ℤ π) :=
    ⟨Equiv.Perm.permMatrix _ e.symm, Equiv.Perm.permMatrix _ e, hQ, hP⟩
  have h : Units.map (reindexRingEquiv (MonoidAlgebra ℤ π) e).toMulEquiv.toMonoidHom B =
      P * B * P⁻¹ := by
    refine Units.ext ?_
    change B.val.submatrix e.symm e.symm =
      Equiv.Perm.permMatrix _ e.symm * B.val * Equiv.Perm.permMatrix _ e
    rw [Equiv.Perm.permMatrix, Equiv.Perm.permMatrix, PEquiv.toMatrix_toPEquiv_mul,
      PEquiv.mul_toMatrix_toPEquiv, submatrix_submatrix]
    rfl
  rw [h, WhiteheadGroup.mk_mul_comm, inv_mul_cancel_left]

theorem whiteheadClass_eq {n : ℕ} (e : ι ≃ Fin n) (A : GL ι Λ) :
    whiteheadClass ι A = .ofAdd (WhiteheadGroup.mk (Units.map
      ((reindexRingEquiv (MonoidAlgebra ℤ π) e).toMulEquiv.toMonoidHom.comp
        (OrientedGroupRing.toGroupRing (w := w)).mapMatrix.toMulEquiv.toMonoidHom) A)) := by
  refine congrArg Multiplicative.ofAdd ?_
  rw [← mk_reindex ((Fintype.equivFin ι).symm.trans e)]
  refine congrArg _ (Units.ext (Matrix.ext fun a b => ?_))
  change OrientedGroupRing.toGroupRing (A.val
    ((Fintype.equivFin ι).symm (Fintype.equivFin ι (e.symm a)))
    ((Fintype.equivFin ι).symm (Fintype.equivFin ι (e.symm b)))) = _
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  rfl

theorem whiteheadClass_extendGL (f : ι ↪ κ) (A : GL ι Λ) :
    whiteheadClass κ (extendGL f A) = whiteheadClass ι A := by
  classical
  set m := Fintype.card ι
  set n := Fintype.card ↥(Set.range f)ᶜ
  let e : κ ≃ Fin (m + n) :=
    (extendEquiv f).symm.trans <|
      ((Fintype.equivFin ι).sumCongr (Fintype.equivFin _)).trans finSumFinEquiv
  rw [whiteheadClass_eq e]
  refine congrArg Multiplicative.ofAdd ?_
  have h : Units.map
      ((reindexRingEquiv (MonoidAlgebra ℤ π) e).toMulEquiv.toMonoidHom.comp
        (OrientedGroupRing.toGroupRing (w := w)).mapMatrix.toMulEquiv.toMonoidHom)
        (extendGL f A) = glBlock m n (groupRingGL ι A, 1) := by
    refine Units.ext (Matrix.ext fun a b => ?_)
    obtain ⟨a, rfl⟩ := finSumFinEquiv.surjective a
    obtain ⟨b, rfl⟩ := finSumFinEquiv.surjective b
    have he (x : Fin m ⊕ Fin n) : e.symm (finSumFinEquiv x) =
        extendEquiv f (Sum.map (Fintype.equivFin ι).symm (Fintype.equivFin _).symm x) := by
      simp [e, Equiv.sumCongr_apply]
    change OrientedGroupRing.toGroupRing (extendMatrix f A.val (e.symm (finSumFinEquiv a))
      (e.symm (finSumFinEquiv b))) = _
    change _ = fromBlocks (groupRingGL ι A).val 0 0 1
      (finSumFinEquiv.symm (finSumFinEquiv a)) (finSumFinEquiv.symm (finSumFinEquiv b))
    rw [he, he, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    change OrientedGroupRing.toGroupRing (fromBlocks A.val 0 0 1
      ((extendEquiv f).symm (extendEquiv f _)) ((extendEquiv f).symm (extendEquiv f _))) = _
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    rcases a with a | a <;> rcases b with b | b <;>
      simp only [Sum.map_inl, Sum.map_inr, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
        fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.zero_apply, map_zero]
    · rfl
    · simp only [one_apply, (Fintype.equivFin ↥(Set.range f)ᶜ).symm.injective.eq_iff]
      split <;> simp
  rw [h, glBlock_one_right, WhiteheadGroup.mk_glTo]

theorem extendGL_mem_simpleGL (f : ι ↪ κ) {A : GL ι Λ} (hA : A ∈ simpleGL ι) :
    extendGL f A ∈ simpleGL κ := by
  rw [simpleGL, MonoidHom.mem_ker, whiteheadClass_extendGL]
  exact hA

end SimpleExtend

end Novikov.Wall
