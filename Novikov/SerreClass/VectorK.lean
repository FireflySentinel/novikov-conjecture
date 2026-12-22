module

public import Mathlib

@[expose] public section

noncomputable section

open Matrix Set Function
open scoped ComplexOrder Matrix.Norms.L2Operator

namespace Novikov.Serre.VectorK

variable {X : Type} [TopologicalSpace X]

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

structure Bundle (X : Type) [TopologicalSpace X] where
  n : ℕ
  proj : C(X, Mat n)
  idem : ∀ x, proj x * proj x = proj x
  herm : ∀ x, (proj x)ᴴ = proj x

def Equivalent (p q : Bundle X) : Prop :=
  ∃ v : C(X, Matrix (Fin q.n) (Fin p.n) ℂ),
    ∀ x, (v x)ᴴ * v x = p.proj x ∧ v x * (v x)ᴴ = q.proj x

theorem isometry_mul_proj {m n : Type*} [Fintype m] [Fintype n] {v : Matrix m n ℂ}
    {p : Matrix n n ℂ}
    (h : vᴴ * v = p) (hp : p * p = p) (hh : pᴴ = p) : v * p = v := by
  have z : (v * p - v)ᴴ * (v * p - v) = 0 := by
    have e : ∀ A : Matrix n n ℂ, vᴴ * (v * A) = p * A := fun A => by
      rw [← Matrix.mul_assoc,h]
    rw [conjTranspose_sub,conjTranspose_mul,hh]
    simp only [Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_assoc,e,h,hp,sub_self]
  exact sub_eq_zero.mp (conjTranspose_mul_self_eq_zero.mp z)

theorem Equivalent.refl (p : Bundle X) : Equivalent p p :=
  ⟨p.proj,fun x => by rw [p.herm,p.idem]; exact ⟨rfl,rfl⟩⟩

theorem Equivalent.symm {p q : Bundle X} (h : Equivalent p q) : Equivalent q p := by
  obtain ⟨v,hv⟩ := h
  refine ⟨⟨fun x => (v x)ᴴ,v.continuous.matrix_conjTranspose⟩,fun x => ?_⟩
  change ((v x)ᴴ)ᴴ * (v x)ᴴ = q.proj x ∧ (v x)ᴴ * ((v x)ᴴ)ᴴ = p.proj x
  rw [conjTranspose_conjTranspose]
  exact ⟨(hv x).2,(hv x).1⟩

theorem Equivalent.trans {p q r : Bundle X} (h : Equivalent p q) (h' : Equivalent q r) :
    Equivalent p r := by
  obtain ⟨v,hv⟩ := h
  obtain ⟨w,hw⟩ := h'
  refine ⟨⟨fun x => w x * v x,w.continuous.matrix_mul v.continuous⟩,fun x => ?_⟩
  change (w x * v x)ᴴ * (w x * v x) = p.proj x ∧ (w x * v x) * (w x * v x)ᴴ = r.proj x
  have a : w x * q.proj x = w x := isometry_mul_proj (hw x).1 (q.idem x) (q.herm x)
  have b : (v x)ᴴ * q.proj x = (v x)ᴴ :=
    isometry_mul_proj (by rw [conjTranspose_conjTranspose]; exact (hv x).2) (q.idem x) (q.herm x)
  have c : v x * p.proj x = v x := isometry_mul_proj (hv x).1 (p.idem x) (p.herm x)
  have d : (w x)ᴴ * r.proj x = (w x)ᴴ :=
    isometry_mul_proj (by rw [conjTranspose_conjTranspose]; exact (hw x).2) (r.idem x) (r.herm x)
  constructor
  · rw [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (w x)ᴴ,(hw x).1,← Matrix.mul_assoc,
      b]
    exact (hv x).1
  · rw [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (v x),(hv x).2,← Matrix.mul_assoc,a]
    exact (hw x).2

instance bundleSetoid (X : Type) [TopologicalSpace X] : Setoid (Bundle X) :=
  ⟨Equivalent,⟨Equivalent.refl,Equivalent.symm,Equivalent.trans⟩⟩

def blockMat {a b c d : ℕ} (A : Matrix (Fin a) (Fin b) ℂ) (B : Matrix (Fin c) (Fin d) ℂ) :
    Matrix (Fin (a+c)) (Fin (b+d)) ℂ :=
  reindex finSumFinEquiv finSumFinEquiv (fromBlocks A 0 0 B)

theorem blockMat_mul {a b c d e f : ℕ} (A : Matrix (Fin a) (Fin b) ℂ)
    (B : Matrix (Fin c) (Fin d) ℂ) (C : Matrix (Fin b) (Fin e) ℂ) (D : Matrix (Fin d) (Fin f) ℂ) :
    blockMat A B * blockMat C D = blockMat (A * C) (B * D) := by
  unfold blockMat
  simp only [reindex_apply]
  rw [submatrix_mul_equiv,fromBlocks_multiply]
  simp

theorem blockMat_conjTranspose {a b c d : ℕ} (A : Matrix (Fin a) (Fin b) ℂ)
    (B : Matrix (Fin c) (Fin d) ℂ) : (blockMat A B)ᴴ = blockMat Aᴴ Bᴴ := by
  unfold blockMat
  rw [conjTranspose_reindex,fromBlocks_conjTranspose]
  simp

theorem continuous_blockMat {a b c d : ℕ} (A : C(X, Matrix (Fin a) (Fin b) ℂ))
    (B : C(X, Matrix (Fin c) (Fin d) ℂ)) : Continuous fun x => blockMat (A x) (B x) := by
  exact Continuous.matrix_submatrix (Continuous.matrix_fromBlocks A.continuous
    (continuous_const : Continuous fun _ : X => (0 : Matrix (Fin a) (Fin d) ℂ))
    (continuous_const : Continuous fun _ : X => (0 : Matrix (Fin c) (Fin b) ℂ)) B.continuous) _ _

def Bundle.add (p q : Bundle X) : Bundle X where
  n := p.n + q.n
  proj := ⟨fun x => blockMat (p.proj x) (q.proj x),continuous_blockMat _ _⟩
  idem x := by
    change blockMat (p.proj x) (q.proj x) * blockMat (p.proj x) (q.proj x) = _
    rw [blockMat_mul,p.idem,q.idem]
    rfl
  herm x := by
    change (blockMat (p.proj x) (q.proj x))ᴴ = _
    rw [blockMat_conjTranspose,p.herm,q.herm]
    rfl

def Bundle.zero (X : Type) [TopologicalSpace X] : Bundle X where
  n := 0
  proj := 0
  idem _ := by simp
  herm _ := by simp

theorem Equivalent.add {p p' q q' : Bundle X} (h : Equivalent p p') (h' : Equivalent q q') :
    Equivalent (p.add q) (p'.add q') := by
  obtain ⟨v,hv⟩ := h
  obtain ⟨w,hw⟩ := h'
  refine ⟨⟨fun x => blockMat (v x) (w x),continuous_blockMat _ _⟩,fun x => ?_⟩
  change (blockMat (v x) (w x))ᴴ * blockMat (v x) (w x) = blockMat (p.proj x) (q.proj x) ∧
    blockMat (v x) (w x) * (blockMat (v x) (w x))ᴴ = blockMat (p'.proj x) (q'.proj x)
  rw [blockMat_conjTranspose,blockMat_mul,blockMat_mul,(hv x).1,(hv x).2,(hw x).1,(hw x).2]
  exact ⟨rfl,rfl⟩

theorem equivalent_of_reindex {p q : Bundle X} (e : Fin p.n ≃ Fin q.n)
    (h : ∀ x, q.proj x = reindex e e (p.proj x)) : Equivalent p q := by
  refine ⟨⟨fun x => (p.proj x).submatrix e.symm id,p.proj.continuous.matrix_submatrix _ _⟩,
    fun x => ?_⟩
  change ((p.proj x).submatrix e.symm id)ᴴ * (p.proj x).submatrix e.symm id = p.proj x ∧
    (p.proj x).submatrix e.symm id * ((p.proj x).submatrix e.symm id)ᴴ = q.proj x
  rw [conjTranspose_submatrix,p.herm,submatrix_mul_equiv,p.idem]
  refine ⟨rfl,?_⟩
  rw [h x,reindex_apply,← submatrix_mul _ _ _ _ _ Function.bijective_id,p.idem]

theorem equivalent_add_comm (p q : Bundle X) : Equivalent (p.add q) (q.add p) := by
  refine equivalent_of_reindex
    ((finSumFinEquiv.symm.trans (Equiv.sumComm _ _)).trans finSumFinEquiv) fun x => ?_
  change blockMat (q.proj x) (p.proj x) = reindex _ _ (blockMat (p.proj x) (q.proj x))
  ext i j
  obtain ⟨i,rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨j,rfl⟩ := finSumFinEquiv.surjective j
  cases i <;> cases j <;> simp [blockMat,Bundle.add,-finSumFinEquiv_apply_left,
    -finSumFinEquiv_apply_right]

theorem equivalent_add_assoc (p q r : Bundle X) :
    Equivalent ((p.add q).add r) (p.add (q.add r)) := by
  refine equivalent_of_reindex (finCongr (Nat.add_assoc _ _ _)) fun x => ?_
  change blockMat (p.proj x) (blockMat (q.proj x) (r.proj x)) =
    reindex (finCongr (Nat.add_assoc p.n q.n r.n)) (finCongr (Nat.add_assoc p.n q.n r.n))
      (blockMat (blockMat (p.proj x) (q.proj x)) (r.proj x))
  have key : ∀ i : Fin (p.n+q.n+r.n),
      finSumFinEquiv.symm (finCongr (Nat.add_assoc p.n q.n r.n) i) =
        match finSumFinEquiv.symm i with
        | .inl j => match finSumFinEquiv.symm j with
          | .inl a => .inl a
          | .inr b => .inr (finSumFinEquiv (.inl b))
        | .inr c => .inr (finSumFinEquiv (.inr c)) := by
    intro i
    rw [Equiv.symm_apply_eq]
    obtain ⟨s,rfl⟩ := finSumFinEquiv.surjective i
    cases s with
    | inl j =>
      obtain ⟨t,rfl⟩ := finSumFinEquiv.surjective j
      cases t <;> simp [Fin.ext_iff]
    | inr c => simp [Fin.ext_iff,Nat.add_assoc]
  ext i j
  obtain ⟨i,rfl⟩ := (finCongr (Nat.add_assoc p.n q.n r.n)).surjective i
  obtain ⟨j,rfl⟩ := (finCongr (Nat.add_assoc p.n q.n r.n)).surjective j
  simp only [reindex_apply,submatrix_apply,Equiv.symm_apply_apply,blockMat]
  rw [key i,key j]
  obtain ⟨s,rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨t,rfl⟩ := finSumFinEquiv.surjective j
  simp only [Equiv.symm_apply_apply]
  rcases s with s | s <;> rcases t with t | t
  · obtain ⟨s,rfl⟩ := finSumFinEquiv.surjective s
    obtain ⟨t,rfl⟩ := finSumFinEquiv.surjective t
    simp only [Equiv.symm_apply_apply]
    rcases s with s | s <;> rcases t with t | t <;> simp [-finSumFinEquiv_apply_left,
      -finSumFinEquiv_apply_right]
  · obtain ⟨s,rfl⟩ := finSumFinEquiv.surjective s
    simp only [Equiv.symm_apply_apply]
    rcases s with s | s <;> simp [-finSumFinEquiv_apply_left,-finSumFinEquiv_apply_right]
  · obtain ⟨t,rfl⟩ := finSumFinEquiv.surjective t
    simp only [Equiv.symm_apply_apply]
    rcases t with t | t <;> simp [-finSumFinEquiv_apply_left,-finSumFinEquiv_apply_right]
  · simp [-finSumFinEquiv_apply_left,-finSumFinEquiv_apply_right]

theorem equivalent_zero_add (p : Bundle X) : Equivalent ((Bundle.zero X).add p) p := by
  refine equivalent_of_reindex (finCongr (Nat.zero_add _)) fun x => ?_
  change p.proj x = reindex (finCongr (Nat.zero_add p.n)) (finCongr (Nat.zero_add p.n))
    (blockMat (0 : Matrix (Fin 0) (Fin 0) ℂ) (p.proj x))
  ext i j
  have key : ∀ i : Fin p.n, finSumFinEquiv.symm ((finCongr (Nat.zero_add p.n)).symm i) =
      (Sum.inr i : Fin 0 ⊕ Fin p.n) := by
    intro i
    rw [Equiv.symm_apply_eq]
    simp
  simp only [reindex_apply,submatrix_apply,blockMat]
  rw [key i,key j]
  rfl

abbrev Classes (X : Type) [TopologicalSpace X] := Quotient (bundleSetoid X)

instance : Add (Classes X) :=
  ⟨Quotient.map₂ Bundle.add fun _ _ h _ _ h' => Equivalent.add h h'⟩

instance : Zero (Classes X) := ⟨Quotient.mk _ (Bundle.zero X)⟩

instance : AddCommMonoid (Classes X) where
  add_assoc a b c := by
    induction a, b, c using Quotient.inductionOn₃ with
    | h p q r => exact Quotient.sound (equivalent_add_assoc p q r)
  zero_add a := by
    induction a using Quotient.inductionOn with
    | h p => exact Quotient.sound (equivalent_zero_add p)
  add_zero a := by
    induction a using Quotient.inductionOn with
    | h p => exact Quotient.sound ((equivalent_add_comm p _).trans (equivalent_zero_add p))
  add_comm a b := by
    induction a, b using Quotient.inductionOn₂ with
    | h p q => exact Quotient.sound (equivalent_add_comm p q)
  nsmul := nsmulRec

abbrev K (X : Type) [TopologicalSpace X] := Algebra.GrothendieckAddGroup (Classes X)

def cls (p : Bundle X) : K X := Algebra.GrothendieckAddGroup.of (Quotient.mk _ p)

end Novikov.Serre.VectorK
