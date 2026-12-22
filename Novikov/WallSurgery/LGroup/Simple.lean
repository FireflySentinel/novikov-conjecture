module

public import Novikov.WallSurgery.LGroup.Extend

@[expose] public section

noncomputable section

namespace Novikov.Wall

open Matrix MonoidAlgebra
open scoped Matrix

variable {π : Type*} [Group π] {w : π →* ℤˣ}
  {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

local notation "Λ" => OrientedGroupRing w

def toGroupRingGL {n : ℕ} (e : ι ≃ Fin n) : GL ι Λ →* GL (Fin n) (MonoidAlgebra ℤ π) :=
  Units.map ((reindexRingEquiv (MonoidAlgebra ℤ π) e).toMulEquiv.toMonoidHom.comp
    (OrientedGroupRing.toGroupRing (w := w)).mapMatrix.toMulEquiv.toMonoidHom)

theorem toGroupRingGL_apply {n : ℕ} (e : ι ≃ Fin n) (A : GL ι Λ) (a b : ι) :
    (toGroupRingGL e A).val (e a) (e b) = OrientedGroupRing.toGroupRing (A.val a b) := by
  change OrientedGroupRing.toGroupRing (A.val (e.symm (e a)) (e.symm (e b))) = _
  rw [e.symm_apply_apply, e.symm_apply_apply]

theorem mem_simpleGL_iff_mk {n : ℕ} (e : ι ≃ Fin n) (A : GL ι Λ) :
    A ∈ simpleGL ι ↔ WhiteheadGroup.mk (toGroupRingGL e A) = 0 := by
  rw [simpleGL, MonoidHom.mem_ker, whiteheadClass_eq e]
  exact Iff.rfl

theorem mem_simpleGL_of_elementary {n : ℕ} (e : ι ≃ Fin n) {A : GL ι Λ}
    (h : toGroupRingGL e A ∈ whiteheadElementary π n) : A ∈ simpleGL ι := by
  rw [mem_simpleGL_iff_mk e, ← mul_one (toGroupRingGL e A), WhiteheadGroup.mk_elementary_mul h,
    WhiteheadGroup.mk_one]

def reindexGL (e : ι ≃ κ) : GL ι Λ →* GL κ Λ := extendGL e.toEmbedding

theorem val_reindexGL (e : ι ≃ κ) (A : GL ι Λ) :
    (reindexGL e A).val = A.val.submatrix e.symm e.symm := by
  refine Matrix.ext fun a b => ?_
  obtain ⟨a, rfl⟩ := e.surjective a
  obtain ⟨b, rfl⟩ := e.surjective b
  rw [submatrix_apply, e.symm_apply_apply, e.symm_apply_apply]
  exact extendMatrix_apply e.toEmbedding A.val a b

theorem reindexGL_mem_simpleGL (e : ι ≃ κ) {A : GL ι Λ} (hA : A ∈ simpleGL ι) :
    reindexGL e A ∈ simpleGL κ :=
  extendGL_mem_simpleGL _ hA

theorem reindexGL_mulVec (e : ι ≃ κ) (A : GL ι Λ) (x : ι → Λ) :
    (reindexGL e A).val *ᵥ (x ∘ e.symm) = (A.val *ᵥ x) ∘ e.symm := by
  rw [val_reindexGL, submatrix_mulVec_equiv, Equiv.symm_symm, Function.comp_assoc,
    Equiv.symm_comp_self, Function.comp_id]

def blockGL (A : GL ι Λ) (B : GL κ Λ) : GL (ι ⊕ κ) Λ :=
  extendGL ⟨Sum.inl, Sum.inl_injective⟩ A * extendGL ⟨Sum.inr, Sum.inr_injective⟩ B

theorem val_extendGL_inl (A : GL ι Λ) :
    (extendGL (⟨Sum.inl, Sum.inl_injective⟩ : ι ↪ ι ⊕ κ) A).val = fromBlocks A.val 0 0 1 := by
  set f : ι ↪ ι ⊕ κ := ⟨Sum.inl, Sum.inl_injective⟩
  have out (b : κ) : (Sum.inr b : ι ⊕ κ) ∉ Set.range f := fun ⟨_, h⟩ => Sum.inl_ne_inr h
  refine Matrix.ext fun i j => ?_
  rcases i with a | a <;> rcases j with b | b
  · exact extendMatrix_apply f A.val a b
  · exact (extendMatrix_apply_right f A.val (Sum.inl a) (out b)).trans
      (one_apply_ne Sum.inl_ne_inr)
  · exact (extendMatrix_apply_left f A.val (out a) (Sum.inl b)).trans
      (one_apply_ne Sum.inr_ne_inl)
  · refine (extendMatrix_apply_left f A.val (out a) (Sum.inr b)).trans ?_
    simp [one_apply]

theorem val_extendGL_inr (B : GL κ Λ) :
    (extendGL (⟨Sum.inr, Sum.inr_injective⟩ : κ ↪ ι ⊕ κ) B).val = fromBlocks 1 0 0 B.val := by
  set f : κ ↪ ι ⊕ κ := ⟨Sum.inr, Sum.inr_injective⟩
  have out (b : ι) : (Sum.inl b : ι ⊕ κ) ∉ Set.range f := fun ⟨_, h⟩ => Sum.inr_ne_inl h
  refine Matrix.ext fun i j => ?_
  rcases i with a | a <;> rcases j with b | b
  · refine (extendMatrix_apply_left f B.val (out a) (Sum.inl b)).trans ?_
    simp [one_apply]
  · exact (extendMatrix_apply_left f B.val (out a) (Sum.inr b)).trans
      (one_apply_ne Sum.inl_ne_inr)
  · exact (extendMatrix_apply_right f B.val (Sum.inr a) (out b)).trans
      (one_apply_ne Sum.inr_ne_inl)
  · exact extendMatrix_apply f B.val a b

theorem val_blockGL (A : GL ι Λ) (B : GL κ Λ) :
    (blockGL A B).val = fromBlocks A.val 0 0 B.val := by
  rw [blockGL, Units.val_mul, val_extendGL_inl, val_extendGL_inr, fromBlocks_multiply]
  simp

theorem blockGL_mem_simpleGL {A : GL ι Λ} {B : GL κ Λ} (hA : A ∈ simpleGL ι)
    (hB : B ∈ simpleGL κ) : blockGL A B ∈ simpleGL (ι ⊕ κ) :=
  mul_mem (extendGL_mem_simpleGL _ hA) (extendGL_mem_simpleGL _ hB)

theorem blockGL_mulVec (A : GL ι Λ) (B : GL κ Λ) (x : ι ⊕ κ → Λ) :
    (blockGL A B).val *ᵥ x = Sum.elim (A.val *ᵥ (x ∘ Sum.inl)) (B.val *ᵥ (x ∘ Sum.inr)) := by
  rw [val_blockGL, fromBlocks_mulVec, zero_mulVec, zero_mulVec, add_zero, zero_add]

def upperGL (X : Matrix ι κ Λ) : GL (ι ⊕ κ) Λ where
  val := fromBlocks 1 X 0 1
  inv := fromBlocks 1 (-X) 0 1
  val_inv := by simp [fromBlocks_multiply, fromBlocks_one]
  inv_val := by simp [fromBlocks_multiply, fromBlocks_one]

def lowerGL (X : Matrix κ ι Λ) : GL (ι ⊕ κ) Λ where
  val := fromBlocks 1 0 X 1
  inv := fromBlocks 1 0 (-X) 1
  val_inv := by simp [fromBlocks_multiply, fromBlocks_one]
  inv_val := by simp [fromBlocks_multiply, fromBlocks_one]

def sumFinEquiv (ι κ : Type*) [Fintype ι] [Fintype κ] :
    ι ⊕ κ ≃ Fin (Fintype.card ι + Fintype.card κ) :=
  ((Fintype.equivFin ι).sumCongr (Fintype.equivFin κ)).trans finSumFinEquiv

theorem upperGL_mem_simpleGL (X : Matrix ι κ Λ) : upperGL X ∈ simpleGL (ι ⊕ κ) := by
  refine mem_simpleGL_of_elementary (sumFinEquiv ι κ) ?_
  have h : toGroupRingGL (sumFinEquiv ι κ) (upperGL X) =
      glUpper _ _ (.ofAdd (Matrix.of fun a b => OrientedGroupRing.toGroupRing
        (X ((Fintype.equivFin ι).symm a) ((Fintype.equivFin κ).symm b)))) := by
    refine Units.ext (Matrix.ext fun a b => ?_)
    obtain ⟨a, rfl⟩ := (sumFinEquiv ι κ).surjective a
    obtain ⟨b, rfl⟩ := (sumFinEquiv ι κ).surjective b
    rw [toGroupRingGL_apply]
    change _ = fromBlocks 1 _ 0 1 (finSumFinEquiv.symm (sumFinEquiv ι κ a))
      (finSumFinEquiv.symm (sumFinEquiv ι κ b))
    have key (c : ι ⊕ κ) : finSumFinEquiv.symm (sumFinEquiv ι κ c) =
        Sum.map (Fintype.equivFin ι) (Fintype.equivFin κ) c := by
      rw [Equiv.symm_apply_eq]
      rfl
    rw [key, key]
    rcases a with a | a <;> rcases b with b | b <;>
      simp [upperGL, one_apply, apply_ite OrientedGroupRing.toGroupRing]
  rw [h]
  exact WhiteheadGroup.glUpper_mem _

theorem lowerGL_mem_simpleGL (X : Matrix κ ι Λ) : lowerGL X ∈ simpleGL (ι ⊕ κ) := by
  refine mem_simpleGL_of_elementary (sumFinEquiv ι κ) ?_
  have h : toGroupRingGL (sumFinEquiv ι κ) (lowerGL X) =
      glLower _ _ (.ofAdd (Matrix.of fun a b => OrientedGroupRing.toGroupRing
        (X ((Fintype.equivFin κ).symm a) ((Fintype.equivFin ι).symm b)))) := by
    refine Units.ext (Matrix.ext fun a b => ?_)
    obtain ⟨a, rfl⟩ := (sumFinEquiv ι κ).surjective a
    obtain ⟨b, rfl⟩ := (sumFinEquiv ι κ).surjective b
    rw [toGroupRingGL_apply]
    change _ = fromBlocks 1 0 _ 1 (finSumFinEquiv.symm (sumFinEquiv ι κ a))
      (finSumFinEquiv.symm (sumFinEquiv ι κ b))
    have key (c : ι ⊕ κ) : finSumFinEquiv.symm (sumFinEquiv ι κ c) =
        Sum.map (Fintype.equivFin ι) (Fintype.equivFin κ) c := by
      rw [Equiv.symm_apply_eq]
      rfl
    rw [key, key]
    rcases a with a | a <;> rcases b with b | b <;>
      simp [lowerGL, one_apply, apply_ite OrientedGroupRing.toGroupRing]
  rw [h]
  exact WhiteheadGroup.glLower_mem _

def starGroupRingGL (w : π →* ℤˣ) {n : ℕ} (A : GL (Fin n) (MonoidAlgebra ℤ π)) :
    GL (Fin n) (MonoidAlgebra ℤ π) :=
  Units.map (OrientedGroupRing.toGroupRing (w := w)).mapMatrix.toMulEquiv.toMonoidHom
    (star (Units.map
      (OrientedGroupRing.toGroupRing (w := w)).symm.mapMatrix.toMulEquiv.toMonoidHom A))

theorem val_starGroupRingGL (w : π →* ℤˣ) {n : ℕ} (A : GL (Fin n) (MonoidAlgebra ℤ π))
    (a b : Fin n) : (starGroupRingGL w A).val a b = (OrientedGroupRing.bar w (A.val b a)).unop :=
  rfl

theorem starGroupRingGL_mul (w : π →* ℤˣ) {n : ℕ} (A B : GL (Fin n) (MonoidAlgebra ℤ π)) :
    starGroupRingGL w (A * B) = starGroupRingGL w B * starGroupRingGL w A := by
  simp only [starGroupRingGL, map_mul, star_mul]

theorem starGroupRingGL_one (w : π →* ℤˣ) (n : ℕ) :
    starGroupRingGL w (1 : GL (Fin n) (MonoidAlgebra ℤ π)) = 1 := by
  simp only [starGroupRingGL, map_one, star_one]

theorem starGroupRingGL_inv (w : π →* ℤˣ) {n : ℕ} (A : GL (Fin n) (MonoidAlgebra ℤ π)) :
    starGroupRingGL w A⁻¹ = (starGroupRingGL w A)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← starGroupRingGL_mul, mul_inv_cancel, starGroupRingGL_one]

theorem starGroupRingGL_glSucc (w : π →* ℤˣ) {n : ℕ} (A : GL (Fin n) (MonoidAlgebra ℤ π)) :
    starGroupRingGL w (glSucc n A) = glSucc n (starGroupRingGL w A) := by
  have zero : (OrientedGroupRing.bar w (0 : MonoidAlgebra ℤ π)).unop = 0 := by
    rw [map_zero, MulOpposite.unop_zero]
  have one (i j : Fin 1) :
      (OrientedGroupRing.bar w ((1 : Matrix (Fin 1) (Fin 1) (MonoidAlgebra ℤ π)) i j)).unop =
        (1 : Matrix (Fin 1) (Fin 1) (MonoidAlgebra ℤ π)) j i := by
    rw [Subsingleton.elim i j, one_apply_eq, map_one, MulOpposite.unop_one]
  refine Units.ext (Matrix.ext fun a b => ?_)
  rw [val_starGroupRingGL]
  change (OrientedGroupRing.bar w (fromBlocks A.val 0 0 1 (finSumFinEquiv.symm b)
      (finSumFinEquiv.symm a))).unop =
    fromBlocks (starGroupRingGL w A).val 0 0 1 (finSumFinEquiv.symm a) (finSumFinEquiv.symm b)
  rcases finSumFinEquiv.symm a with a | a <;> rcases finSumFinEquiv.symm b with b | b <;>
    simp only [fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
      Matrix.zero_apply, zero]
  · rfl
  · exact one b a

theorem starGroupRingGL_mem_whiteheadElementary (w : π →* ℤˣ) {n : ℕ}
    {E : GL (Fin n) (MonoidAlgebra ℤ π)} (hE : E ∈ whiteheadElementary π n) :
    starGroupRingGL w E ∈ whiteheadElementary π n := by
  refine Subgroup.closure_induction (k := whiteheadOperations π n)
    (p := fun F _ => starGroupRingGL w F ∈ whiteheadElementary π n) ?_ ?_ ?_ ?_ hE
  · intro F hF
    refine Subgroup.subset_closure ?_
    rcases hF with ⟨i, ε, γ, hF⟩ | ⟨i, j, hij, hF⟩
    · refine Or.inl ⟨i, w γ * ε, γ⁻¹, Matrix.ext fun a b => ?_⟩
      rw [val_starGroupRingGL, hF]
      rcases eq_or_ne a b with rfl | hab
      · rw [diagonal_apply_eq, diagonal_apply_eq]
        rcases eq_or_ne a i with rfl | ha
        · rw [Function.update_self, Function.update_self, OrientedGroupRing.bar_single,
            MulOpposite.unop_op, Units.val_mul]
        · rw [Function.update_of_ne ha, Function.update_of_ne ha, Pi.one_apply, map_one,
            MulOpposite.unop_one]
      · rw [diagonal_apply_ne _ hab, diagonal_apply_ne _ hab.symm, map_zero,
          MulOpposite.unop_zero]
    · refine Or.inr ⟨j, i, hij.symm, Matrix.ext fun a b => ?_⟩
      rw [val_starGroupRingGL, hF, Matrix.add_apply, Matrix.add_apply, map_add,
        MulOpposite.unop_add]
      congr 1
      · rcases eq_or_ne a b with rfl | hab
        · rw [one_apply_eq, map_one, MulOpposite.unop_one]
        · rw [one_apply_ne hab, one_apply_ne hab.symm, map_zero, MulOpposite.unop_zero]
      · simp only [single_apply]
        by_cases h : i = b ∧ j = a
        · rw [ite_eq_left h, ite_eq_left (And.intro h.2 h.1), map_one, MulOpposite.unop_one]
        · rw [ite_eq_right h, ite_eq_right (fun h' => h ⟨h'.2, h'.1⟩), map_zero,
            MulOpposite.unop_zero]
  · rw [starGroupRingGL_one]
    exact one_mem _
  · intro F G _ _ hF hG
    rw [starGroupRingGL_mul]
    exact mul_mem hG hF
  · intro F _ hF
    rw [starGroupRingGL_inv]
    exact inv_mem hF

theorem mk_starGroupRingGL_eq_zero (w : π →* ℤˣ) {n : ℕ} {A : GL (Fin n) (MonoidAlgebra ℤ π)}
    (hA : WhiteheadGroup.mk A = 0) : WhiteheadGroup.mk (starGroupRingGL w A) = 0 := by
  let φ : WhiteheadGroup π → WhiteheadGroup π :=
    Quot.lift (fun a => WhiteheadGroup.mk (starGroupRingGL w a.2)) fun a b h => by
      cases h with
      | operation E B hE =>
        change WhiteheadGroup.mk (starGroupRingGL w B) =
          WhiteheadGroup.mk (starGroupRingGL w (E * B))
        rw [starGroupRingGL_mul]
        exact (WhiteheadGroup.mk_mul_elementary _
          (starGroupRingGL_mem_whiteheadElementary w (Subgroup.subset_closure hE))).symm
      | stabilize B =>
        change WhiteheadGroup.mk (starGroupRingGL w B) =
          WhiteheadGroup.mk (starGroupRingGL w (glSucc _ B))
        rw [starGroupRingGL_glSucc, WhiteheadGroup.mk_glSucc]
  have h0 : φ 0 = 0 := by
    change WhiteheadGroup.mk (starGroupRingGL w (1 : GL (Fin 0) (MonoidAlgebra ℤ π))) = 0
    rw [starGroupRingGL_one]
    exact WhiteheadGroup.mk_one 0
  exact (congrArg φ hA).trans h0

theorem star_mem_simpleGL {A : GL ι Λ} (hA : A ∈ simpleGL ι) : star A ∈ simpleGL ι := by
  set e := Fintype.equivFin ι
  rw [mem_simpleGL_iff_mk e] at hA ⊢
  have h : toGroupRingGL e (star A) = starGroupRingGL w (toGroupRingGL e A) := Units.ext rfl
  rw [h]
  exact mk_starGroupRingGL_eq_zero w hA

def diagonalSignGL (d : ι → ℤˣ) : GL ι Λ where
  val := diagonal fun i => ((d i : ℤ) : Λ)
  inv := diagonal fun i => ((d i : ℤ) : Λ)
  val_inv := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    refine congrArg diagonal (funext fun i => ?_)
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
  inv_val := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    refine congrArg diagonal (funext fun i => ?_)
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]

theorem diagonalSignGL_mul (d d' : ι → ℤˣ) :
    (diagonalSignGL (d * d') : GL ι Λ) = diagonalSignGL d * diagonalSignGL d' := by
  refine Units.ext ?_
  change diagonal _ = diagonal _ * diagonal _
  rw [diagonal_mul_diagonal]
  refine congrArg diagonal (funext fun i => ?_)
  rw [Pi.mul_apply, Units.val_mul, Int.cast_mul]

theorem diagonalSignGL_mem_simpleGL (d : ι → ℤˣ) :
    (diagonalSignGL d : GL ι Λ) ∈ simpleGL ι := by
  have single (i : ι) (δ : ℤˣ) :
      (diagonalSignGL (Pi.mulSingle i δ) : GL ι Λ) ∈ simpleGL ι := by
    set e := Fintype.equivFin ι
    refine mem_simpleGL_of_elementary e (Subgroup.subset_closure (Or.inl ⟨e i, δ, 1, ?_⟩))
    refine Matrix.ext fun a b => ?_
    obtain ⟨a, rfl⟩ := e.surjective a
    obtain ⟨b, rfl⟩ := e.surjective b
    rw [toGroupRingGL_apply]
    change OrientedGroupRing.toGroupRing (diagonal _ a b) = _
    rcases eq_or_ne a b with rfl | hab
    · rw [diagonal_apply_eq, diagonal_apply_eq, map_intCast]
      by_cases ha : a = i
      · rw [ha, Pi.mulSingle_eq_same, Function.update_self]
        simp [MonoidAlgebra.intCast_def]
      · rw [Pi.mulSingle_eq_of_ne ha, Function.update_of_ne (e.injective.ne ha), Units.val_one,
          Int.cast_one, Pi.one_apply]
    · rw [diagonal_apply_ne _ hab, diagonal_apply_ne _ (e.injective.ne hab), map_zero]
  have h := Finset.univ_prod_mulSingle d
  rw [← h]
  refine Finset.prod_induction _ (fun d => (diagonalSignGL d : GL ι Λ) ∈ simpleGL ι)
    (fun d d' hd hd' => ?_) ?_ fun i _ => single i (d i)
  · rw [diagonalSignGL_mul]
    exact mul_mem hd hd'
  · have : (diagonalSignGL (1 : ι → ℤˣ) : GL ι Λ) = 1 := by
      refine Units.ext ?_
      change diagonal _ = 1
      simp
    rw [this]
    exact one_mem _

def permGL (σ : Equiv.Perm ι) : GL ι Λ where
  val := Equiv.Perm.permMatrix Λ σ
  inv := Equiv.Perm.permMatrix Λ σ⁻¹
  val_inv := by rw [← permMatrix_mul, inv_mul_cancel, permMatrix_one]
  inv_val := by rw [← permMatrix_mul, mul_inv_cancel, permMatrix_one]

theorem permGL_mul (σ τ : Equiv.Perm ι) :
    (permGL (σ * τ) : GL ι Λ) = permGL τ * permGL σ :=
  Units.ext (permMatrix_mul σ τ)

theorem permGL_mem_simpleGL (σ : Equiv.Perm ι) : (permGL σ : GL ι Λ) ∈ simpleGL ι := by
  induction σ using Equiv.Perm.swap_induction_on with
  | one =>
    have : (permGL (1 : Equiv.Perm ι) : GL ι Λ) = 1 := Units.ext permMatrix_one
    rw [this]
    exact one_mem _
  | swap_mul σ a b hab ih =>
    rw [permGL_mul]
    refine mul_mem ih ?_
    set e := Fintype.equivFin ι
    have hab' : e a ≠ e b := e.injective.ne hab
    have hsign : (diagonalSignGL (w := w) (Pi.mulSingle a (-1))) *
        permGL (w := w) (Equiv.swap a b) ∈ simpleGL ι := by
      refine mem_simpleGL_of_elementary e ?_
      have h : toGroupRingGL e (diagonalSignGL (w := w) (Pi.mulSingle a (-1)) *
          permGL (w := w) (Equiv.swap a b)) =
          glTransvection (R := MonoidAlgebra ℤ π) hab' (.ofAdd (-1)) *
            glTransvection (R := MonoidAlgebra ℤ π) hab'.symm (.ofAdd 1) *
              glTransvection (R := MonoidAlgebra ℤ π) hab' (.ofAdd (-1)) := by
        refine Units.ext (Matrix.ext fun i j => ?_)
        obtain ⟨i, rfl⟩ := e.surjective i
        obtain ⟨j, rfl⟩ := e.surjective j
        rw [toGroupRingGL_apply]
        change OrientedGroupRing.toGroupRing
            ((diagonal _ * Equiv.Perm.permMatrix Λ (Equiv.swap a b) : Matrix ι ι Λ) i j) =
          (((1 + Matrix.single (e a) (e b) (-1)) * (1 + Matrix.single (e b) (e a) 1) *
            (1 + Matrix.single (e a) (e b) (-1)) :
              Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) (MonoidAlgebra ℤ π)))
            (e i) (e j)
        have entry : (((1 + Matrix.single (e a) (e b) (-1)) * (1 + Matrix.single (e b) (e a) 1) *
            (1 + Matrix.single (e a) (e b) (-1)) :
              Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) (MonoidAlgebra ℤ π))) =
            1 - Matrix.single (e a) (e a) 1 - Matrix.single (e b) (e b) 1 -
              Matrix.single (e a) (e b) 1 + Matrix.single (e b) (e a) 1 := by
          have hn : Matrix.single (e a) (e b) (-1 : MonoidAlgebra ℤ π) =
              -Matrix.single (e a) (e b) 1 := by
            ext p q
            simp [single_apply, neg_ite]
          rw [hn]
          simp only [mul_add, add_mul, mul_neg, neg_mul, mul_one, one_mul,
            single_mul_single_same, single_mul_single_of_ne _ _ _ _ hab'.symm, neg_zero,
            add_zero]
          abel
        rw [entry, diagonal_mul, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply]
        simp only [Matrix.add_apply, Matrix.sub_apply, one_apply, single_apply,
          e.injective.eq_iff, Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq,
          map_mul, map_intCast, apply_ite OrientedGroupRing.toGroupRing, map_one, map_zero,
          Pi.mulSingle_apply]
        by_cases hia : i = a
        · subst hia
          rw [Equiv.swap_apply_left]
          by_cases hja : j = i
          · subst hja
            simp [hab.symm]
          · by_cases hjb : j = b
            · subst hjb
              simp [hab, hab.symm]
            · simp [hab.symm, Ne.symm hja, Ne.symm hjb]
        by_cases hib : i = b
        · subst hib
          rw [Equiv.swap_apply_right]
          by_cases hja : j = a
          · subst hja
            simp [hab, hab.symm]
          · by_cases hjb : j = i
            · subst hjb
              simp [hab, hab.symm]
            · simp [hab, hab.symm, Ne.symm hja, Ne.symm hjb]
        rw [Equiv.swap_apply_of_ne_of_ne hia hib]
        simp [hia, Ne.symm hia, Ne.symm hib]
      rw [h]
      exact mul_mem (mul_mem (WhiteheadGroup.glTransvection_mem _ _)
        (WhiteheadGroup.glTransvection_mem _ _)) (WhiteheadGroup.glTransvection_mem _ _)
    exact (mul_mem_cancel_left (diagonalSignGL_mem_simpleGL _)).1 hsign

end Novikov.Wall
