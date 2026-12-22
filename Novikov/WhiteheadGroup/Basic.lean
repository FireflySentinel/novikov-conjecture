module

public import Mathlib.Algebra.Group.Pi.Units
public import Mathlib.Algebra.Group.Prod
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Reindex

@[expose] public section

noncomputable section

namespace Novikov

open Matrix

variable {R : Type*} [Semiring R]

def glBlock (m n : ℕ) : GL (Fin m) R × GL (Fin n) R →* GL (Fin (m + n)) R :=
  (Units.map
    ((reindexRingEquiv R finSumFinEquiv).toMulEquiv.toMonoidHom.comp
      ({ toFun := fun p => fromBlocks p.1 0 0 p.2
         map_one' := fromBlocks_one
         map_mul' := fun p q => by simp [fromBlocks_multiply] } :
        Matrix (Fin m) (Fin m) R × Matrix (Fin n) (Fin n) R →*
          Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) R))).comp
    MulEquiv.prodUnits.symm.toMonoidHom

theorem val_glBlock {m n : ℕ} (A : GL (Fin m) R) (B : GL (Fin n) R) :
    (glBlock m n (A, B)).val =
      reindex finSumFinEquiv finSumFinEquiv (fromBlocks A.val 0 0 B.val) :=
  rfl

def glMap {S : Type*} [Semiring S] (f : R →+* S) (n : ℕ) : GL (Fin n) R →* GL (Fin n) S :=
  Units.map f.mapMatrix.toMonoidHom

theorem glMap_glBlock {S : Type*} [Semiring S] (f : R →+* S) {m n : ℕ} (A : GL (Fin m) R)
    (B : GL (Fin n) R) :
    glMap f (m + n) (glBlock m n (A, B)) = glBlock m n (glMap f m A, glMap f n B) := by
  refine Units.ext (Matrix.ext fun i j => ?_)
  obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
  change f ((glBlock m n (A, B)).val (finSumFinEquiv i) (finSumFinEquiv j)) = _
  rw [val_glBlock, val_glBlock, reindex_apply, reindex_apply, submatrix_apply, submatrix_apply,
    Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  rcases i with i | i <;> rcases j with j | j
  · rfl
  · exact map_zero f
  · exact map_zero f
  · rfl

def glSucc (n : ℕ) : GL (Fin n) R →* GL (Fin (n + 1)) R :=
  (glBlock n 1).comp (MonoidHom.inl _ _)

def glTo {m n : ℕ} (h : m ≤ n) : GL (Fin m) R →* GL (Fin n) R :=
  Nat.leRec (motive := fun n _ => GL (Fin m) R →* GL (Fin n) R) (MonoidHom.id _)
    (fun k _ f => (glSucc k).comp f) h

theorem glTo_self {m : ℕ} (h : m ≤ m) (A : GL (Fin m) R) : glTo h A = A :=
  DFunLike.congr_fun (Nat.leRec_self (motive := fun n _ => GL (Fin m) R →* GL (Fin n) R)
    (MonoidHom.id _) (fun k _ f => (glSucc k).comp f)) A

theorem glTo_succ {m n : ℕ} (h : m ≤ n) (h' : m ≤ n + 1) (A : GL (Fin m) R) :
    glTo h' A = glSucc n (glTo h A) :=
  DFunLike.congr_fun (Nat.leRec_succ (motive := fun n _ => GL (Fin m) R →* GL (Fin n) R)
    (MonoidHom.id _) (fun k _ f => (glSucc k).comp f) h (h2 := h')) A

theorem glTo_trans {l m n : ℕ} (h : l ≤ m) (h' : m ≤ n) (A : GL (Fin l) R) :
    glTo (h.trans h') A = glTo h' (glTo h A) := by
  induction n, h' using Nat.le_induction with
  | base => rw [glTo_self]
  | succ n h' ih => rw [glTo_succ (h.trans h'), glTo_succ h', ih]

theorem glBlock_one_right (m k : ℕ) (A : GL (Fin m) R) :
    glBlock m k (A, 1) = glTo (Nat.le_add_right m k) A := by
  induction k with
  | zero =>
    refine Units.ext (Matrix.ext fun a b => ?_)
    rw [glTo_self]
    have h (x : Fin (m + 0)) : finSumFinEquiv.symm x = (Sum.inl x : Fin m ⊕ Fin 0) := by
      rw [Equiv.symm_apply_eq]
      rfl
    change fromBlocks A.val 0 0 (1 : Matrix (Fin 0) (Fin 0) R)
      (finSumFinEquiv.symm a) (finSumFinEquiv.symm b) = A.val a b
    rw [h, h]
    rfl
  | succ k ih =>
    rw [glTo_succ (Nat.le_add_right m k), ← ih]
    refine Units.ext (Matrix.ext fun a b => ?_)
    change Fin (m + k + 1) at a b
    change _ = fromBlocks (glBlock m k (A, 1)).val 0 0 (1 : Matrix (Fin 1) (Fin 1) R)
      (finSumFinEquiv.symm a) (finSumFinEquiv.symm b)
    have hlast : Fin.last (m + k) = Fin.natAdd m (Fin.last k) := Fin.ext (by simp)
    have hcast (x : Fin m ⊕ Fin k) :
        (finSumFinEquiv (m := m) (n := k + 1)).symm (finSumFinEquiv x).castSucc =
          Sum.map id Fin.castSucc x := by
      rw [Equiv.symm_apply_eq]
      cases x <;> rfl
    have hinner (x : Fin m ⊕ Fin k) :
        (finSumFinEquiv (m := m + k) (n := 1)).symm (finSumFinEquiv x).castSucc =
          Sum.inl (finSumFinEquiv x) := by
      rw [Equiv.symm_apply_eq]
      rfl
    have houter : (finSumFinEquiv (m := m + k) (n := 1)).symm (Fin.last (m + k)) =
        Sum.inr (0 : Fin 1) := by
      rw [Equiv.symm_apply_eq]
      exact Fin.ext (by simp)
    have hend : (finSumFinEquiv (m := m) (n := k + 1)).symm (Fin.last (m + k)) =
        Sum.inr (Fin.last k) := by
      rw [Equiv.symm_apply_eq, hlast]
      rfl
    obtain ⟨x, rfl⟩ | rfl :
        (∃ x : Fin m ⊕ Fin k, (finSumFinEquiv x).castSucc = a) ∨ a = Fin.last (m + k) := by
      induction a using Fin.lastCases with
      | last => exact Or.inr rfl
      | cast a => exact Or.inl ⟨finSumFinEquiv.symm a, by simp⟩
    all_goals
      obtain ⟨y, rfl⟩ | rfl :
          (∃ y : Fin m ⊕ Fin k, (finSumFinEquiv y).castSucc = b) ∨ b = Fin.last (m + k) := by
        induction b using Fin.lastCases with
        | last => exact Or.inr rfl
        | cast b => exact Or.inl ⟨finSumFinEquiv.symm b, by simp⟩
    all_goals
      change fromBlocks A.val 0 0 (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) R)
        (finSumFinEquiv.symm _) (finSumFinEquiv.symm _) = _
    · rw [hinner, hinner, hcast, hcast]
      change _ = (glBlock m k (A, 1)).val (finSumFinEquiv x) (finSumFinEquiv y)
      rw [val_glBlock, reindex_apply, submatrix_apply, Equiv.symm_apply_apply,
        Equiv.symm_apply_apply]
      rcases x with x | x <;> rcases y with y | y <;> simp [one_apply]
    · rw [hinner, houter, hcast, hend]
      rcases x with x | x <;> simp [(Fin.castSucc_lt_last _).ne]
    · rw [houter, hinner, hend, hcast]
      rcases y with y | y <;> simp [(Fin.castSucc_lt_last _).ne']
    · rw [houter, hend]
      simp

section

variable {R : Type*} [Ring R]

def glTransvection {n : ℕ} {i j : Fin n} (h : i ≠ j) : Multiplicative R →* GL (Fin n) R :=
  MonoidHom.toHomUnits
    { toFun := fun c => 1 + single i j c.toAdd
      map_one' := by simp
      map_mul' := fun c d => by
        simp [Matrix.add_mul, Matrix.mul_add, h.symm, add_assoc, single_add] }

def glDiagonal {n : ℕ} (i : Fin n) : Rˣ →* GL (Fin n) R :=
  (Units.map (diagonalRingHom (Fin n) R).toMonoidHom).comp
    ((MulEquiv.piUnits (M := fun _ : Fin n => R)).symm.toMonoidHom.comp
      (MonoidHom.mulSingle (fun _ : Fin n => Rˣ) i))

theorem val_glTransvection {n : ℕ} {i j : Fin n} (h : i ≠ j) (c : Multiplicative R) :
    (glTransvection h c).val = 1 + single i j c.toAdd :=
  rfl

theorem val_glDiagonal {n : ℕ} (i : Fin n) (u : Rˣ) :
    (glDiagonal i u).val = diagonal (fun a => ((Pi.mulSingle i u : Fin n → Rˣ) a : R)) :=
  rfl

def glUpper (m n : ℕ) : Multiplicative (Matrix (Fin m) (Fin n) R) →* GL (Fin (m + n)) R :=
  MonoidHom.toHomUnits
    { toFun := fun X => reindexRingEquiv R finSumFinEquiv (fromBlocks 1 X.toAdd 0 1)
      map_one' := by simp
      map_mul' := fun X Y => by
        rw [← map_mul, fromBlocks_multiply]
        simp [add_comm] }

def glLower (m n : ℕ) : Multiplicative (Matrix (Fin n) (Fin m) R) →* GL (Fin (m + n)) R :=
  MonoidHom.toHomUnits
    { toFun := fun X => reindexRingEquiv R finSumFinEquiv (fromBlocks 1 0 X.toAdd 1)
      map_one' := by simp
      map_mul' := fun X Y => by
        rw [← map_mul, fromBlocks_multiply]
        simp }

def glSwap (n : ℕ) : GL (Fin (n + n)) R :=
  glUpper n n (.ofAdd (-1)) * glLower n n (.ofAdd 1) * glUpper n n (.ofAdd (-1))

theorem val_glSwap (n : ℕ) :
    (glSwap n : GL (Fin (n + n)) R).val =
      reindexRingEquiv R finSumFinEquiv (fromBlocks 0 (-1) 1 0) := by
  change reindexRingEquiv R finSumFinEquiv (fromBlocks 1 (-1) 0 1) *
    reindexRingEquiv R finSumFinEquiv (fromBlocks 1 0 1 1) *
    reindexRingEquiv R finSumFinEquiv (fromBlocks 1 (-1) 0 1) = _
  rw [← map_mul, ← map_mul, fromBlocks_multiply, fromBlocks_multiply]
  simp

theorem glSwap_mul_glBlock {n : ℕ} (A : GL (Fin n) R) :
    glSwap n * glBlock n n (A, 1) = glBlock n n (1, A) * glSwap n := by
  refine Units.ext ?_
  rw [Units.val_mul, Units.val_mul, val_glSwap]
  change reindexRingEquiv R finSumFinEquiv (fromBlocks 0 (-1) 1 0) *
      reindexRingEquiv R finSumFinEquiv (fromBlocks A.val 0 0 1) =
    reindexRingEquiv R finSumFinEquiv (fromBlocks 1 0 0 A.val) *
      reindexRingEquiv R finSumFinEquiv (fromBlocks 0 (-1) 1 0)
  rw [← map_mul, ← map_mul, fromBlocks_multiply, fromBlocks_multiply]
  simp

theorem glBlock_inv_eq {n : ℕ} (A : GL (Fin n) R) :
    glBlock n n (A, A⁻¹) =
      glUpper n n (.ofAdd A.val) * glLower n n (.ofAdd (-(A⁻¹).val)) *
        glUpper n n (.ofAdd A.val) * glSwap n := by
  refine Units.ext ?_
  simp only [Units.val_mul]
  rw [val_glSwap]
  change reindexRingEquiv R finSumFinEquiv (fromBlocks A.val 0 0 (A⁻¹).val) =
    reindexRingEquiv R finSumFinEquiv (fromBlocks 1 A.val 0 1) *
      reindexRingEquiv R finSumFinEquiv (fromBlocks 1 0 (-(A⁻¹).val) 1) *
      reindexRingEquiv R finSumFinEquiv (fromBlocks 1 A.val 0 1) *
      reindexRingEquiv R finSumFinEquiv (fromBlocks 0 (-1) 1 0)
  rw [← map_mul, ← map_mul, ← map_mul, fromBlocks_multiply, fromBlocks_multiply,
    fromBlocks_multiply]
  simp

end

variable (π : Type*) [Group π]

abbrev WhiteheadMatrix := Σ n : ℕ, GL (Fin n) (MonoidAlgebra ℤ π)

def whiteheadOperations (n : ℕ) : Set (GL (Fin n) (MonoidAlgebra ℤ π)) :=
  {E | (∃ (i : Fin n) (ε : ℤˣ) (γ : π),
      E.val = diagonal (Function.update 1 i (MonoidAlgebra.single γ (ε : ℤ)))) ∨
    ∃ i j : Fin n, i ≠ j ∧ E.val = 1 + single i j 1}

inductive WhiteheadStep : WhiteheadMatrix π → WhiteheadMatrix π → Prop
  | operation {n : ℕ} (E A : GL (Fin n) (MonoidAlgebra ℤ π)) (hE : E ∈ whiteheadOperations π n) :
      WhiteheadStep ⟨n, A⟩ ⟨n, E * A⟩
  | stabilize {n : ℕ} (A : GL (Fin n) (MonoidAlgebra ℤ π)) :
      WhiteheadStep ⟨n, A⟩ ⟨n + 1, glSucc n A⟩

def WhiteheadGroup := Quot (WhiteheadStep π)

def whiteheadElementary (n : ℕ) : Subgroup (GL (Fin n) (MonoidAlgebra ℤ π)) :=
  Subgroup.closure (whiteheadOperations π n)

namespace WhiteheadGroup

variable {π}

def mk {n : ℕ} (A : GL (Fin n) (MonoidAlgebra ℤ π)) : WhiteheadGroup π :=
  Quot.mk _ ⟨n, A⟩

theorem mk_elementary_mul {n : ℕ} {E : GL (Fin n) (MonoidAlgebra ℤ π)}
    (hE : E ∈ whiteheadElementary π n) (A : GL (Fin n) (MonoidAlgebra ℤ π)) :
    mk (E * A) = mk A := by
  induction hE using Subgroup.closure_induction generalizing A with
  | mem E hE => exact (Quot.sound (WhiteheadStep.operation E A hE)).symm
  | one => rw [one_mul]
  | mul E F _ _ hE hF => rw [mul_assoc, hE, hF]
  | inv E _ hE => rw [← hE (E⁻¹ * A), mul_inv_cancel_left]

theorem mk_glSucc {n : ℕ} (A : GL (Fin n) (MonoidAlgebra ℤ π)) : mk (glSucc n A) = mk A :=
  (Quot.sound (WhiteheadStep.stabilize A)).symm

theorem mk_glTo {m n : ℕ} (h : m ≤ n) (A : GL (Fin m) (MonoidAlgebra ℤ π)) :
    mk (glTo h A) = mk A := by
  induction n, h using Nat.le_induction with
  | base => rw [glTo_self]
  | succ n h ih =>
    rw [glTo_succ h, mk_glSucc, ih]

theorem glSucc_mem {n : ℕ} {E : GL (Fin n) (MonoidAlgebra ℤ π)}
    (hE : E ∈ whiteheadElementary π n) : glSucc n E ∈ whiteheadElementary π (n + 1) := by
  suffices whiteheadElementary π n ≤ (whiteheadElementary π (n + 1)).comap (glSucc n) from this hE
  refine (Subgroup.closure_le _).2 fun E hE => Subgroup.subset_closure ?_
  have entry (a b : Fin n ⊕ Fin 1) :
      (glSucc n E).val (finSumFinEquiv a) (finSumFinEquiv b) =
        fromBlocks E.val 0 0 1 a b := by
    change fromBlocks E.val 0 0 1 (finSumFinEquiv.symm _) (finSumFinEquiv.symm _) = _
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  have left (x : Fin n) : finSumFinEquiv (Sum.inl x : Fin n ⊕ Fin 1) = x.castSucc := rfl
  have right (x : Fin 1) : finSumFinEquiv (Sum.inr x : Fin n ⊕ Fin 1) = Fin.last n :=
    Fin.ext (by simp)
  have ne (x : Fin n) : x.castSucc ≠ Fin.last n := (Fin.castSucc_lt_last x).ne
  rcases hE with ⟨i, ε, γ, hE⟩ | ⟨i, j, hij, hE⟩
  · refine Or.inl ⟨i.castSucc, ε, γ, Matrix.ext fun a b => ?_⟩
    obtain ⟨a, rfl⟩ := finSumFinEquiv.surjective a
    obtain ⟨b, rfl⟩ := finSumFinEquiv.surjective b
    rw [entry, hE]
    rcases a with a | a <;> rcases b with b | b <;>
      simp only [left, right, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
        fromBlocks_apply₂₂, Matrix.zero_apply]
    · simp [diagonal_apply, Function.update_apply]
    · rw [diagonal_apply_ne _ (ne a)]
    · rw [diagonal_apply_ne _ (ne b).symm]
    · rw [Subsingleton.elim a b, one_apply_eq, diagonal_apply_eq,
        Function.update_of_ne (ne i).symm, Pi.one_apply]
  · refine Or.inr ⟨i.castSucc, j.castSucc, by simpa using hij, Matrix.ext fun a b => ?_⟩
    obtain ⟨a, rfl⟩ := finSumFinEquiv.surjective a
    obtain ⟨b, rfl⟩ := finSumFinEquiv.surjective b
    rw [entry, hE]
    rcases a with a | a <;> rcases b with b | b <;>
      simp only [left, right, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
        fromBlocks_apply₂₂, Matrix.zero_apply]
    · simp [one_apply, single_apply]
    · simp [one_apply, ne]
    · simp [one_apply, (ne _).symm, ne]
    · rw [Subsingleton.elim a b]
      simp [ne]

theorem glTo_mem {m n : ℕ} (h : m ≤ n) {E : GL (Fin m) (MonoidAlgebra ℤ π)}
    (hE : E ∈ whiteheadElementary π m) : glTo h E ∈ whiteheadElementary π n := by
  induction n, h using Nat.le_induction with
  | base => rwa [glTo_self]
  | succ n h ih =>
    rw [glTo_succ h]
    exact glSucc_mem ih

theorem glTransvection_mem {n : ℕ} {i j : Fin n} (h : i ≠ j) (c : MonoidAlgebra ℤ π) :
    glTransvection (R := MonoidAlgebra ℤ π) h (.ofAdd c) ∈ whiteheadElementary π n := by
  induction c using MonoidAlgebra.induction_linear with
  | zero =>
    rw [ofAdd_zero, map_one]
    exact one_mem _
  | add c d hc hd =>
    rw [ofAdd_add, map_mul]
    exact mul_mem hc hd
  | single γ k =>
    have hone : glTransvection (R := MonoidAlgebra ℤ π) h (.ofAdd (1 : MonoidAlgebra ℤ π)) ∈ whiteheadElementary π n :=
      Subgroup.subset_closure (Or.inr ⟨i, j, h, rfl⟩)
    set u := Units.map (MonoidAlgebra.of ℤ π) (toUnits γ) with hu
    have hD : glDiagonal (R := MonoidAlgebra ℤ π) i u ∈ whiteheadElementary π n := by
      refine Subgroup.subset_closure (Or.inl ⟨i, 1, γ, ?_⟩)
      rw [val_glDiagonal (R := MonoidAlgebra ℤ π)]
      refine congrArg diagonal (funext fun a => ?_)
      rcases eq_or_ne a i with rfl | ha
      · simp [hu, MonoidAlgebra.of_apply]
      · simp [ha]
    have hconj : glDiagonal (R := MonoidAlgebra ℤ π) i u * glTransvection (R := MonoidAlgebra ℤ π) h (.ofAdd 1) * (glDiagonal (R := MonoidAlgebra ℤ π) i u)⁻¹ =
        glTransvection (R := MonoidAlgebra ℤ π) h (.ofAdd (MonoidAlgebra.single γ 1)) := by
      rw [mul_inv_eq_iff_eq_mul]
      refine Units.ext (Matrix.ext fun a b => ?_)
      rw [Units.val_mul, Units.val_mul, val_glDiagonal (R := MonoidAlgebra ℤ π), val_glTransvection (R := MonoidAlgebra ℤ π), val_glTransvection (R := MonoidAlgebra ℤ π),
        toAdd_ofAdd, toAdd_ofAdd, diagonal_mul, mul_diagonal]
      have hi : (u : MonoidAlgebra ℤ π) = MonoidAlgebra.single γ 1 := by
        simp [hu, MonoidAlgebra.of_apply]
      simp only [Matrix.add_apply, one_apply, single_apply]
      by_cases ha : i = a
      · subst ha
        by_cases hb : j = b
        · subst hb
          simp [h, h.symm, hi]
        · by_cases hab : i = b
          · subst hab
            simp [hb, hi]
          · simp [hb, hab]
      · by_cases hab : a = b
        · subst hab
          simp [ha, Ne.symm ha]
        · simp [ha, hab]
    have hmem : glTransvection (R := MonoidAlgebra ℤ π) h (.ofAdd (MonoidAlgebra.single γ 1)) ∈
        whiteheadElementary π n :=
      hconj ▸ mul_mem (mul_mem hD hone) (inv_mem hD)
    have hk : MonoidAlgebra.single γ k = k • MonoidAlgebra.single γ (1 : ℤ) := by simp
    rw [hk, ofAdd_zsmul, map_zpow]
    exact zpow_mem hmem k

theorem glUpper_mem {m n : ℕ} (X : Matrix (Fin m) (Fin n) (MonoidAlgebra ℤ π)) :
    glUpper (R := MonoidAlgebra ℤ π) m n (.ofAdd X) ∈ whiteheadElementary π (m + n) := by
  induction X using Matrix.induction_on' with
  | h_zero =>
    rw [ofAdd_zero, map_one]
    exact one_mem _
  | h_add X Y hX hY =>
    rw [ofAdd_add, map_mul]
    exact mul_mem hX hY
  | h_std_basis i j c =>
    have h : Fin.castAdd n i ≠ Fin.natAdd m j := by
      intro h
      have := congrArg finSumFinEquiv.symm h
      simp at this
    have : glUpper (R := MonoidAlgebra ℤ π) m n (.ofAdd (single i j c)) = glTransvection (R := MonoidAlgebra ℤ π) h (.ofAdd c) := by
      refine Units.ext (Matrix.ext fun a b => ?_)
      obtain ⟨a, rfl⟩ := finSumFinEquiv.surjective a
      obtain ⟨b, rfl⟩ := finSumFinEquiv.surjective b
      change fromBlocks 1 (single i j c) 0 1 (finSumFinEquiv.symm _) (finSumFinEquiv.symm _) =
        (1 + single (finSumFinEquiv (Sum.inl i)) (finSumFinEquiv (Sum.inr j)) c :
          Matrix (Fin (m + n)) (Fin (m + n)) (MonoidAlgebra ℤ π))
          (finSumFinEquiv a) (finSumFinEquiv b)
      simp only [Equiv.symm_apply_apply, Matrix.add_apply, one_apply, single_apply,
        finSumFinEquiv.injective.eq_iff]
      rcases a with a | a <;> rcases b with b | b <;> simp [one_apply, single_apply]
    exact this ▸ glTransvection_mem h c

theorem glLower_mem {m n : ℕ} (X : Matrix (Fin n) (Fin m) (MonoidAlgebra ℤ π)) :
    glLower (R := MonoidAlgebra ℤ π) m n (.ofAdd X) ∈ whiteheadElementary π (m + n) := by
  induction X using Matrix.induction_on' with
  | h_zero =>
    rw [ofAdd_zero, map_one]
    exact one_mem _
  | h_add X Y hX hY =>
    rw [ofAdd_add, map_mul]
    exact mul_mem hX hY
  | h_std_basis i j c =>
    have h : Fin.natAdd m i ≠ Fin.castAdd n j := by
      intro h
      have := congrArg finSumFinEquiv.symm h
      simp at this
    have : glLower (R := MonoidAlgebra ℤ π) m n (.ofAdd (single i j c)) = glTransvection (R := MonoidAlgebra ℤ π) h (.ofAdd c) := by
      refine Units.ext (Matrix.ext fun a b => ?_)
      obtain ⟨a, rfl⟩ := finSumFinEquiv.surjective a
      obtain ⟨b, rfl⟩ := finSumFinEquiv.surjective b
      change fromBlocks 1 0 (single i j c) 1 (finSumFinEquiv.symm _) (finSumFinEquiv.symm _) =
        (1 + single (finSumFinEquiv (Sum.inr i)) (finSumFinEquiv (Sum.inl j)) c :
          Matrix (Fin (m + n)) (Fin (m + n)) (MonoidAlgebra ℤ π))
          (finSumFinEquiv a) (finSumFinEquiv b)
      simp only [Equiv.symm_apply_apply, Matrix.add_apply, one_apply, single_apply,
        finSumFinEquiv.injective.eq_iff]
      rcases a with a | a <;> rcases b with b | b <;> simp [one_apply, single_apply]
    exact this ▸ glTransvection_mem h c

theorem glSwap_mem (n : ℕ) : glSwap (R := MonoidAlgebra ℤ π) n ∈ whiteheadElementary π (n + n) :=
  mul_mem (mul_mem (glUpper_mem _) (glLower_mem _)) (glUpper_mem _)

theorem glBlock_inv_mem {n : ℕ} (A : GL (Fin n) (MonoidAlgebra ℤ π)) :
    glBlock n n (A, A⁻¹) ∈ whiteheadElementary π (n + n) := by
  rw [glBlock_inv_eq (R := MonoidAlgebra ℤ π)]
  exact mul_mem (mul_mem (mul_mem (glUpper_mem _) (glLower_mem _)) (glUpper_mem _))
    (glSwap_mem n)

theorem mk_mul_elementary {n : ℕ} (A : GL (Fin n) (MonoidAlgebra ℤ π))
    {E : GL (Fin n) (MonoidAlgebra ℤ π)} (hE : E ∈ whiteheadElementary π n) :
    mk (A * E) = mk A := by
  have hE' : glBlock n n (E, 1) ∈ whiteheadElementary π (n + n) := by
    rw [glBlock_one_right]
    exact glTo_mem _ hE
  have h : glBlock n n (A * E * A⁻¹, 1) ∈ whiteheadElementary π (n + n) := by
    have : glBlock n n (A * E * A⁻¹, 1) =
        glBlock n n (A, A⁻¹) * glBlock n n (E, 1) * (glBlock n n (A, A⁻¹))⁻¹ := by
      rw [← map_inv, ← map_mul, ← map_mul]
      simp
    rw [this]
    exact mul_mem (mul_mem (glBlock_inv_mem A) hE') (inv_mem (glBlock_inv_mem A))
  rw [glBlock_one_right] at h
  calc mk (A * E) = mk (glTo (Nat.le_add_right n n) (A * E * A⁻¹ * A)) := by
        rw [mk_glTo, inv_mul_cancel_right]
    _ = mk A := by rw [map_mul, mk_elementary_mul h, mk_glTo]

theorem mk_mul_comm {n : ℕ} (A B : GL (Fin n) (MonoidAlgebra ℤ π)) :
    mk (A * B) = mk (B * A) := by
  have key (X : GL (Fin n) (MonoidAlgebra ℤ π)) : mk (glBlock n n (X, 1)) = mk X := by
    rw [glBlock_one_right, mk_glTo]
  have swap (X : GL (Fin n) (MonoidAlgebra ℤ π)) : mk (glBlock n n (1, X)) = mk X := by
    have h : glBlock n n (1, X) = glSwap (R := MonoidAlgebra ℤ π) n * glBlock n n (X, 1) * (glSwap (R := MonoidAlgebra ℤ π) n)⁻¹ := by
      rw [glSwap_mul_glBlock (R := MonoidAlgebra ℤ π), mul_inv_cancel_right]
    rw [h, mk_mul_elementary _ (inv_mem (glSwap_mem n)), mk_elementary_mul (glSwap_mem n), key]
  have left : glBlock n n (A, B) = glBlock n n (A, A⁻¹) * glBlock n n (1, A * B) := by
    rw [← map_mul]
    simp
  have right : glBlock n n (A, B) = glBlock n n (B⁻¹, B) * glBlock n n (B * A, 1) := by
    rw [← map_mul]
    simp
  have hB : glBlock n n (B⁻¹, B) ∈ whiteheadElementary π (n + n) := by
    simpa using glBlock_inv_mem B⁻¹
  have h := congrArg mk left
  rw [mk_elementary_mul (glBlock_inv_mem A), swap] at h
  rw [← h, right, mk_elementary_mul hB, key]

def addMatrix (a b : WhiteheadMatrix π) : WhiteheadGroup π :=
  mk (glTo (Nat.le_add_right a.1 b.1) a.2 * glTo (Nat.le_add_left b.1 a.1) b.2)

theorem addMatrix_eq (a b : WhiteheadMatrix π) {n : ℕ} (ha : a.1 ≤ n) (hb : b.1 ≤ n) :
    addMatrix a b = mk (glTo ha a.2 * glTo hb b.2) := by
  have raise {k l : ℕ} (h : k ≤ l) (hak : a.1 ≤ k) (hbk : b.1 ≤ k) :
      mk (glTo (hak.trans h) a.2 * glTo (hbk.trans h) b.2) =
        mk (glTo hak a.2 * glTo hbk b.2) := by
    rw [glTo_trans hak h, glTo_trans hbk h, ← map_mul, mk_glTo]
  exact (raise (Nat.le_max_left (a.1 + b.1) n) (Nat.le_add_right _ _) (Nat.le_add_left _ _)).symm.trans
    (raise (Nat.le_max_right (a.1 + b.1) n) ha hb)

theorem addMatrix_comm (a b : WhiteheadMatrix π) : addMatrix a b = addMatrix b a := by
  rw [addMatrix_eq b a (Nat.le_add_left b.1 a.1) (Nat.le_add_right a.1 b.1)]
  exact mk_mul_comm _ _

theorem addMatrix_step {a a' : WhiteheadMatrix π} (h : WhiteheadStep π a a')
    (b : WhiteheadMatrix π) : addMatrix a b = addMatrix a' b := by
  cases h with
  | @operation n E A hE =>
    rw [addMatrix_eq ⟨n, A⟩ b (Nat.le_add_right _ _) (Nat.le_add_left _ _),
      addMatrix_eq ⟨n, E * A⟩ b (Nat.le_add_right _ _) (Nat.le_add_left _ _)]
    rw [map_mul, mul_assoc]
    exact (mk_elementary_mul (glTo_mem _ (Subgroup.subset_closure hE)) _).symm
  | @stabilize n A =>
    have hn : n + 1 ≤ n + 1 + b.1 := Nat.le_add_right _ _
    have hb : b.1 ≤ n + 1 + b.1 := Nat.le_add_left _ _
    rw [addMatrix_eq ⟨n, A⟩ b ((Nat.le_succ n).trans hn) hb,
      addMatrix_eq ⟨n + 1, glSucc n A⟩ b hn hb, glTo_trans (Nat.le_succ n) hn,
      glTo_succ le_rfl, glTo_self]

instance : Zero (WhiteheadGroup π) := ⟨mk (1 : GL (Fin 0) (MonoidAlgebra ℤ π))⟩

instance : Add (WhiteheadGroup π) :=
  ⟨Quot.lift₂ addMatrix
    (fun a b b' h => by
      rw [addMatrix_comm a b, addMatrix_comm a b']
      exact addMatrix_step h a)
    fun _ _ b h => addMatrix_step h b⟩

instance : Neg (WhiteheadGroup π) :=
  ⟨Quot.lift (fun a => mk a.2⁻¹) fun a a' h => by
    cases h with
    | operation E A hE =>
      change mk A⁻¹ = mk (E * A)⁻¹
      rw [_root_.mul_inv_rev, mk_mul_elementary _ (inv_mem (Subgroup.subset_closure hE))]
    | stabilize A =>
      change mk A⁻¹ = mk (glSucc _ A)⁻¹
      rw [← map_inv, mk_glSucc]⟩

theorem neg_mk {n : ℕ} (A : GL (Fin n) (MonoidAlgebra ℤ π)) : -mk A = mk A⁻¹ :=
  rfl

theorem mk_add_mk {n : ℕ} (A B : GL (Fin n) (MonoidAlgebra ℤ π)) :
    mk A + mk B = mk (A * B) :=
  (addMatrix_eq ⟨n, A⟩ ⟨n, B⟩ le_rfl le_rfl).trans (by rw [glTo_self, glTo_self])

theorem mk_one (n : ℕ) : mk (1 : GL (Fin n) (MonoidAlgebra ℤ π)) = 0 := by
  rw [← map_one (glTo (Nat.zero_le n)), mk_glTo]
  rfl

theorem exists_mk (a : WhiteheadGroup π) :
    ∃ (n : ℕ) (A : GL (Fin n) (MonoidAlgebra ℤ π)), mk A = a := by
  obtain ⟨⟨n, A⟩, rfl⟩ := Quot.exists_rep a
  exact ⟨n, A, rfl⟩

theorem exists_mk_le (a : WhiteheadGroup π) :
    ∃ n, ∀ m, n ≤ m → ∃ A : GL (Fin m) (MonoidAlgebra ℤ π), mk A = a := by
  obtain ⟨n, A, rfl⟩ := exists_mk a
  exact ⟨n, fun m h => ⟨glTo h A, mk_glTo h A⟩⟩

instance : AddCommGroup (WhiteheadGroup π) where
  add_assoc a b c := by
    obtain ⟨k, ha⟩ := exists_mk_le a
    obtain ⟨l, hb⟩ := exists_mk_le b
    obtain ⟨m, hc⟩ := exists_mk_le c
    obtain ⟨A, rfl⟩ := ha (k + l + m) (by omega)
    obtain ⟨B, rfl⟩ := hb (k + l + m) (by omega)
    obtain ⟨C, rfl⟩ := hc (k + l + m) (by omega)
    rw [mk_add_mk, mk_add_mk, mk_add_mk, mk_add_mk, mul_assoc]
  zero_add a := by
    obtain ⟨n, A, rfl⟩ := exists_mk a
    rw [← mk_one n, mk_add_mk, one_mul]
  add_zero a := by
    obtain ⟨n, A, rfl⟩ := exists_mk a
    rw [← mk_one n, mk_add_mk, mul_one]
  neg_add_cancel a := by
    obtain ⟨n, A, rfl⟩ := exists_mk a
    rw [neg_mk, mk_add_mk, inv_mul_cancel, mk_one]
  add_comm a b := by
    obtain ⟨⟨m, A⟩, rfl⟩ := Quot.exists_rep a
    obtain ⟨⟨n, B⟩, rfl⟩ := Quot.exists_rep b
    exact addMatrix_comm _ _
  nsmul := nsmulRec
  zsmul := zsmulRec

variable {π' π'' : Type*} [Group π'] [Group π'']

def map (φ : π →* π') : WhiteheadGroup π →+ WhiteheadGroup π' where
  toFun := Quot.lift
    (fun x => mk (glMap (MonoidAlgebra.mapDomainRingHom ℤ φ) x.1 x.2)) fun x y h => by
      cases h with
      | @operation n E A hE =>
        change mk (glMap (MonoidAlgebra.mapDomainRingHom ℤ φ) n A) =
          mk (glMap (MonoidAlgebra.mapDomainRingHom ℤ φ) n (E * A))
        rw [map_mul]
        refine (mk_elementary_mul (Subgroup.subset_closure ?_) _).symm
        rcases hE with ⟨i, ε, γ, hE⟩ | ⟨i, j, hij, hE⟩
        · refine Or.inl ⟨i, ε, φ γ, Matrix.ext fun a b => ?_⟩
          change MonoidAlgebra.mapDomainRingHom ℤ φ (E.val a b) = _
          rw [hE, diagonal_apply, diagonal_apply]
          split_ifs with hab
          · rw [Function.update_apply, Function.update_apply]
            split_ifs
            · change MonoidAlgebra.mapDomain φ (MonoidAlgebra.single γ (ε : ℤ)) = _
              rw [MonoidAlgebra.mapDomain_single]
            · exact map_one _
          · exact map_zero _
        · refine Or.inr ⟨i, j, hij, Matrix.ext fun a b => ?_⟩
          change MonoidAlgebra.mapDomainRingHom ℤ φ (E.val a b) = _
          rw [hE, Matrix.add_apply, Matrix.add_apply, map_add, one_apply, one_apply,
            single_apply, single_apply]
          split_ifs <;> simp
      | @stabilize n A =>
        change mk (glMap (MonoidAlgebra.mapDomainRingHom ℤ φ) n A) =
          mk (glMap (MonoidAlgebra.mapDomainRingHom ℤ φ) (n + 1) (glBlock n 1 (A, 1)))
        rw [glMap_glBlock, map_one]
        exact (mk_glSucc _).symm
  map_zero' := by
    change mk (glMap (MonoidAlgebra.mapDomainRingHom ℤ φ) 0 1) = 0
    rw [map_one, mk_one]
  map_add' a b := by
    obtain ⟨k, ha⟩ := exists_mk_le a
    obtain ⟨l, hb⟩ := exists_mk_le b
    obtain ⟨A, rfl⟩ := ha (k + l) (Nat.le_add_right _ _)
    obtain ⟨B, rfl⟩ := hb (k + l) (Nat.le_add_left _ _)
    rw [mk_add_mk]
    change mk (glMap (MonoidAlgebra.mapDomainRingHom ℤ φ) _ (A * B)) =
      mk (glMap (MonoidAlgebra.mapDomainRingHom ℤ φ) _ A) +
        mk (glMap (MonoidAlgebra.mapDomainRingHom ℤ φ) _ B)
    rw [map_mul, mk_add_mk]

theorem map_mk (φ : π →* π') {n : ℕ} (A : GL (Fin n) (MonoidAlgebra ℤ π)) :
    map φ (mk A) = mk (glMap (MonoidAlgebra.mapDomainRingHom ℤ φ) n A) :=
  rfl

theorem map_id (x : WhiteheadGroup π) : map (MonoidHom.id π) x = x := by
  obtain ⟨n, A, rfl⟩ := exists_mk x
  rw [map_mk]
  refine congrArg mk (Units.ext (Matrix.ext fun i j => ?_))
  exact RingHom.congr_fun MonoidAlgebra.mapDomainRingHom_id (A.val i j)

theorem map_map (ψ : π' →* π'') (φ : π →* π') (x : WhiteheadGroup π) :
    map ψ (map φ x) = map (ψ.comp φ) x := by
  obtain ⟨n, A, rfl⟩ := exists_mk x
  rw [map_mk, map_mk, map_mk]
  refine congrArg mk (Units.ext (Matrix.ext fun i j => ?_))
  exact (RingHom.congr_fun (MonoidAlgebra.mapDomainRingHom_comp (R := ℤ) ψ φ) (A.val i j)).symm

end WhiteheadGroup

end Novikov
