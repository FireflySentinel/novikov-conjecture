module

public import Novikov.WhiteheadGroup.Basic
public import Mathlib.Algebra.Module.Projective
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
public import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
public import Mathlib.LinearAlgebra.Matrix.Basis
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.RingTheory.Finiteness.Cardinality
public import Mathlib.RingTheory.Finiteness.Prod

@[expose] public section

noncomputable section

namespace Novikov

open Matrix Module

def shear {R M N : Type*} [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (h : N →ₗ[R] M) : (M × N) ≃ₗ[R] (M × N) :=
  LinearEquiv.ofLinearMap
    ((LinearMap.fst R M N + h ∘ₗ LinearMap.snd R M N).prod (LinearMap.snd R M N))
    ((LinearMap.fst R M N - h ∘ₗ LinearMap.snd R M N).prod (LinearMap.snd R M N))
    (by refine LinearMap.ext fun x => ?_; simp)
    (by refine LinearMap.ext fun x => ?_; simp)

@[simp]
theorem shear_apply {R M N : Type*} [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup N]
    [Module R N] (h : N →ₗ[R] M) (x : M × N) : shear h x = (x.1 + h x.2, x.2) :=
  rfl

namespace WhiteheadGroup

universe u

variable {π : Type u} [CommGroup π]

section Free

variable {F F' : Type u} [AddCommGroup F] [Module (MonoidAlgebra ℤ π) F] [AddCommGroup F'] [Module (MonoidAlgebra ℤ π) F']

def matrixUnit {n : ℕ} (b : Basis (Fin n) (MonoidAlgebra ℤ π) F) : (F ≃ₗ[MonoidAlgebra ℤ π] F) →* GL (Fin n) (MonoidAlgebra ℤ π) :=
  (Units.mapEquiv (LinearMap.toMatrixAlgEquiv b).toMulEquiv).toMonoidHom.comp
    (LinearMap.GeneralLinearGroup.generalLinearEquiv (MonoidAlgebra ℤ π) F).symm.toMonoidHom

theorem val_matrixUnit {n : ℕ} (b : Basis (Fin n) (MonoidAlgebra ℤ π) F) (e : F ≃ₗ[MonoidAlgebra ℤ π] F) :
    (matrixUnit b e).val = LinearMap.toMatrix b b e.toLinearMap :=
  rfl

theorem mk_matrixUnit_eq {n : ℕ} (b b' : Basis (Fin n) (MonoidAlgebra ℤ π) F) (e : F ≃ₗ[MonoidAlgebra ℤ π] F) :
    mk (matrixUnit b e) = mk (matrixUnit b' e) := by
  let P : GL (Fin n) (MonoidAlgebra ℤ π) :=
    ⟨b.toMatrix b', b'.toMatrix b, b.toMatrix_mul_toMatrix_flip b',
      b'.toMatrix_mul_toMatrix_flip b⟩
  have h : matrixUnit b e = P * (matrixUnit b' e * P⁻¹) := by
    refine Units.ext ?_
    rw [Units.val_mul, Units.val_mul, val_matrixUnit, val_matrixUnit, ← Matrix.mul_assoc]
    exact (basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix
      (b := b) (b' := b') (c := b) (c' := b') e.toLinearMap).symm
  rw [h, mk_mul_comm, inv_mul_cancel_right]

variable [Module.Finite (MonoidAlgebra ℤ π) F] [Module.Free (MonoidAlgebra ℤ π) F] [Module.Finite (MonoidAlgebra ℤ π) F'] [Module.Free (MonoidAlgebra ℤ π) F']

def freeClass (e : F ≃ₗ[MonoidAlgebra ℤ π] F) : WhiteheadGroup π :=
  mk (matrixUnit (finBasis (MonoidAlgebra ℤ π) F) e)

theorem freeClass_eq {n : ℕ} (b : Basis (Fin n) (MonoidAlgebra ℤ π) F) (e : F ≃ₗ[MonoidAlgebra ℤ π] F) :
    freeClass e = mk (matrixUnit b e) := by
  have h : finrank (MonoidAlgebra ℤ π) F = n := by rw [finrank_eq_card_basis b, Fintype.card_fin]
  subst h
  exact mk_matrixUnit_eq _ _ _

theorem freeClass_mul (e f : F ≃ₗ[MonoidAlgebra ℤ π] F) : freeClass (e * f) = freeClass e + freeClass f := by
  rw [freeClass, freeClass, freeClass, map_mul, mk_add_mk]

theorem freeClass_one : freeClass (1 : F ≃ₗ[MonoidAlgebra ℤ π] F) = 0 := by
  rw [freeClass, map_one, mk_one]

theorem freeClass_conj (φ : F ≃ₗ[MonoidAlgebra ℤ π] F') (e : F ≃ₗ[MonoidAlgebra ℤ π] F) (e' : F' ≃ₗ[MonoidAlgebra ℤ π] F')
    (h : ∀ x, e' (φ x) = φ (e x)) : freeClass e' = freeClass e := by
  rw [freeClass_eq ((finBasis (MonoidAlgebra ℤ π) F).map φ), freeClass]
  refine congrArg mk (Units.ext (Matrix.ext fun i j => ?_))
  rw [val_matrixUnit, val_matrixUnit, LinearMap.toMatrix_apply, LinearMap.toMatrix_apply,
    Basis.map_apply, LinearEquiv.coe_coe, h, Basis.map_repr, LinearEquiv.trans_apply,
    φ.symm_apply_apply]
  rfl

theorem freeClass_prod_one (e : F ≃ₗ[MonoidAlgebra ℤ π] F) :
    freeClass (e.prodCongr (LinearEquiv.refl (MonoidAlgebra ℤ π) F')) = freeClass e := by
  let b := finBasis (MonoidAlgebra ℤ π) F
  let b' := finBasis (MonoidAlgebra ℤ π) F'
  rw [freeClass_eq ((b.prod b').reindex finSumFinEquiv), freeClass_eq b,
    ← mk_glTo (Nat.le_add_right _ (finrank (MonoidAlgebra ℤ π) F')) (matrixUnit b e),
    ← glBlock_one_right]
  refine congrArg mk (Units.ext (Matrix.ext fun i j => ?_))
  obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
  rw [val_matrixUnit, val_glBlock, reindex_apply, submatrix_apply, Equiv.symm_apply_apply,
    Equiv.symm_apply_apply, LinearMap.toMatrix_apply, Basis.reindex_apply,
    Basis.repr_reindex_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  rcases i with i | i <;> rcases j with j | j <;>
    simp [val_matrixUnit, LinearMap.toMatrix_apply, one_apply, Finsupp.single_apply, eq_comm, b]

theorem freeClass_prod (e : F ≃ₗ[MonoidAlgebra ℤ π] F) (f : F' ≃ₗ[MonoidAlgebra ℤ π] F') :
    freeClass (e.prodCongr f) = freeClass e + freeClass f := by
  have h : e.prodCongr f = e.prodCongr (LinearEquiv.refl (MonoidAlgebra ℤ π) F') *
      (LinearEquiv.refl (MonoidAlgebra ℤ π) F).prodCongr f :=
    LinearEquiv.ext fun x => rfl
  rw [h, freeClass_mul, freeClass_prod_one]
  refine congrArg _ ?_
  rw [← freeClass_prod_one (F' := F) f]
  exact freeClass_conj (LinearEquiv.prodComm (MonoidAlgebra ℤ π) F' F) _ _ fun x => rfl

theorem freeClass_shear (h : F' →ₗ[MonoidAlgebra ℤ π] F) : freeClass (shear h) = 0 := by
  let b := finBasis (MonoidAlgebra ℤ π) F
  let b' := finBasis (MonoidAlgebra ℤ π) F'
  have : matrixUnit ((b.prod b').reindex finSumFinEquiv) (shear h) =
      glUpper (R := MonoidAlgebra ℤ π) _ _ (.ofAdd (LinearMap.toMatrix b' b h)) := by
    refine Units.ext (Matrix.ext fun i j => ?_)
    obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
    obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
    change _ = fromBlocks 1 (LinearMap.toMatrix b' b h) 0 1 (finSumFinEquiv.symm _)
      (finSumFinEquiv.symm _)
    rw [val_matrixUnit, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
      LinearMap.toMatrix_apply, Basis.reindex_apply, Basis.repr_reindex_apply,
      Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    rcases i with i | i <;> rcases j with j | j <;>
      simp [LinearMap.toMatrix_apply, one_apply, Finsupp.single_apply, eq_comm]
  rw [freeClass_eq ((b.prod b').reindex finSumFinEquiv), this,
    ← mul_one (glUpper (R := MonoidAlgebra ℤ π) _ _ _), mk_elementary_mul (glUpper_mem _), mk_one]

theorem freeClass_toLin {n : ℕ} (A : GL (Fin n) (MonoidAlgebra ℤ π)) (e : (Fin n → MonoidAlgebra ℤ π) ≃ₗ[MonoidAlgebra ℤ π] (Fin n → MonoidAlgebra ℤ π))
    (h : ∀ x, e x = A.val *ᵥ x) : freeClass e = mk A := by
  rw [freeClass_eq (Pi.basisFun (MonoidAlgebra ℤ π) (Fin n))]
  refine congrArg mk (Units.ext ?_)
  have : e.toLinearMap = Matrix.toLin' A.val := LinearMap.ext h
  rw [val_matrixUnit, this, LinearMap.toMatrix_eq_toMatrix', LinearMap.toMatrix'_toLin']

end Free

section Projective

variable (P : Type u) [AddCommGroup P] [Module (MonoidAlgebra ℤ π) P] [Module.Finite (MonoidAlgebra ℤ π) P] [Module.Projective (MonoidAlgebra ℤ π) P]

theorem exists_complement : ∃ (Q : Type u) (_ : AddCommGroup Q) (_ : Module (MonoidAlgebra ℤ π) Q),
    Module.Finite (MonoidAlgebra ℤ π) Q ∧ Module.Finite (MonoidAlgebra ℤ π) (P × Q) ∧ Module.Free (MonoidAlgebra ℤ π) (P × Q) := by
  obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' (MonoidAlgebra ℤ π) P
  obtain ⟨s, hs⟩ := Module.projective_lifting_property f LinearMap.id hf
  have hfs (p : P) : f (s p) = p := LinearMap.congr_fun hs p
  let r : (Fin n → MonoidAlgebra ℤ π) →ₗ[MonoidAlgebra ℤ π] LinearMap.ker f :=
    (LinearMap.id - s ∘ₗ f).codRestrict _ fun x => by simp [hfs]
  have hr : Function.Surjective r := fun q => ⟨q.1, Subtype.ext <| by
    change q.1 - s (f q.1) = q.1
    rw [LinearMap.mem_ker.1 q.2, map_zero, sub_zero]⟩
  let φ : (Fin n → MonoidAlgebra ℤ π) ≃ₗ[MonoidAlgebra ℤ π] P × LinearMap.ker f :=
    LinearEquiv.ofLinearMap (f.prod r) (s.coprod (LinearMap.ker f).subtype)
      (by
        refine LinearMap.ext fun x => Prod.ext ?_ (Subtype.ext ?_)
        · simp [hfs, LinearMap.mem_ker.1 x.2.2]
        · change s x.1 + x.2.1 - s (f (s x.1 + x.2.1)) = x.2.1
          rw [map_add, hfs, LinearMap.mem_ker.1 x.2.2, add_zero, add_sub_cancel_left])
      (by
        refine LinearMap.ext fun x => ?_
        change s (f x) + (x - s (f x)) = x
        abel)
  exact ⟨LinearMap.ker f, inferInstance, inferInstance, Module.Finite.of_surjective r hr,
    Module.Finite.equiv φ, Module.Free.of_equiv φ⟩

def Complement : Type u := (exists_complement (π := π) P).choose

instance : AddCommGroup (Complement (π := π) P) := (exists_complement P).choose_spec.choose

instance : Module (MonoidAlgebra ℤ π) (Complement (π := π) P) :=
  (exists_complement P).choose_spec.choose_spec.choose

instance : Module.Finite (MonoidAlgebra ℤ π) (Complement (π := π) P) :=
  (exists_complement P).choose_spec.choose_spec.choose_spec.1

instance : Module.Finite (MonoidAlgebra ℤ π) (P × Complement (π := π) P) :=
  (exists_complement P).choose_spec.choose_spec.choose_spec.2.1

instance : Module.Free (MonoidAlgebra ℤ π) (P × Complement (π := π) P) :=
  (exists_complement P).choose_spec.choose_spec.choose_spec.2.2

variable {P}

def projClass (e : P ≃ₗ[MonoidAlgebra ℤ π] P) : WhiteheadGroup π :=
  freeClass (e.prodCongr (LinearEquiv.refl (MonoidAlgebra ℤ π) (Complement (π := π) P)))

theorem projClass_eq (Q : Type u) [AddCommGroup Q] [Module (MonoidAlgebra ℤ π) Q] [Module.Finite (MonoidAlgebra ℤ π) (P × Q)]
    [Module.Free (MonoidAlgebra ℤ π) (P × Q)] (e : P ≃ₗ[MonoidAlgebra ℤ π] P) :
    projClass e = freeClass (e.prodCongr (LinearEquiv.refl (MonoidAlgebra ℤ π) Q)) := by
  rw [projClass, ← freeClass_prod_one (F' := P × Q),
    ← freeClass_prod_one (F' := P × Complement (π := π) P) (e.prodCongr (LinearEquiv.refl (MonoidAlgebra ℤ π) Q))]
  let σ : ((P × Complement (π := π) P) × (P × Q)) ≃ₗ[MonoidAlgebra ℤ π]
      ((P × Q) × (P × Complement (π := π) P)) :=
    { toFun := fun x => ((x.1.1, x.2.2), (x.2.1, x.1.2))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun x => ((x.1.1, x.2.2), (x.2.1, x.1.2))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact (freeClass_conj σ _ _ fun x => rfl).symm

theorem projClass_mul (e f : P ≃ₗ[MonoidAlgebra ℤ π] P) : projClass (e * f) = projClass e + projClass f := by
  rw [projClass, projClass, projClass, ← freeClass_mul]
  exact congrArg _ (LinearEquiv.ext fun x => rfl)

theorem projClass_one : projClass (1 : P ≃ₗ[MonoidAlgebra ℤ π] P) = 0 := by
  rw [projClass, ← freeClass_one (π := π) (F := P × Complement (π := π) P)]
  exact congrArg _ (LinearEquiv.ext fun x => rfl)

theorem projClass_subsingleton [Subsingleton P] (e : P ≃ₗ[MonoidAlgebra ℤ π] P) : projClass e = 0 := by
  rw [show e = 1 from LinearEquiv.ext fun x => Subsingleton.elim _ _, projClass_one]

theorem projClass_free [Module.Free (MonoidAlgebra ℤ π) P] (e : P ≃ₗ[MonoidAlgebra ℤ π] P) : projClass e = freeClass e := by
  rw [projClass_eq PUnit.{u + 1} e, freeClass_prod_one]

variable {P' : Type u} [AddCommGroup P'] [Module (MonoidAlgebra ℤ π) P'] [Module.Finite (MonoidAlgebra ℤ π) P']
  [Module.Projective (MonoidAlgebra ℤ π) P']

theorem projClass_conj (φ : P ≃ₗ[MonoidAlgebra ℤ π] P') (e : P ≃ₗ[MonoidAlgebra ℤ π] P) (e' : P' ≃ₗ[MonoidAlgebra ℤ π] P')
    (h : ∀ x, e' (φ x) = φ (e x)) : projClass e' = projClass e := by
  let ψ := φ.prodCongr (LinearEquiv.refl (MonoidAlgebra ℤ π) (Complement (π := π) P))
  have : Module.Finite (MonoidAlgebra ℤ π) (P' × Complement (π := π) P) := Module.Finite.equiv ψ
  have : Module.Free (MonoidAlgebra ℤ π) (P' × Complement (π := π) P) := Module.Free.of_equiv ψ
  rw [projClass_eq (Complement (π := π) P) e', projClass]
  exact freeClass_conj ψ _ _ fun x => Prod.ext (h x.1) rfl

theorem projClass_prod (e : P ≃ₗ[MonoidAlgebra ℤ π] P) (e' : P' ≃ₗ[MonoidAlgebra ℤ π] P') :
    projClass (e.prodCongr e') = projClass e + projClass e' := by
  let σ := LinearEquiv.prodProdProdComm (MonoidAlgebra ℤ π) P (Complement (π := π) P) P' (Complement (π := π) P')
  have : Module.Finite (MonoidAlgebra ℤ π) ((P × P') × (Complement (π := π) P × Complement (π := π) P')) :=
    Module.Finite.equiv σ
  have : Module.Free (MonoidAlgebra ℤ π) ((P × P') × (Complement (π := π) P × Complement (π := π) P')) :=
    Module.Free.of_equiv σ
  rw [projClass_eq (Complement (π := π) P × Complement (π := π) P') (e.prodCongr e'), projClass,
    projClass, ← freeClass_prod]
  exact freeClass_conj σ _ _ fun x => rfl

theorem projClass_shear (h : P' →ₗ[MonoidAlgebra ℤ π] P) : projClass (shear h) = 0 := by
  let σ := LinearEquiv.prodProdProdComm (MonoidAlgebra ℤ π) P (Complement (π := π) P) P' (Complement (π := π) P')
  have : Module.Finite (MonoidAlgebra ℤ π) ((P × P') × (Complement (π := π) P × Complement (π := π) P')) :=
    Module.Finite.equiv σ
  have : Module.Free (MonoidAlgebra ℤ π) ((P × P') × (Complement (π := π) P × Complement (π := π) P')) :=
    Module.Free.of_equiv σ
  rw [projClass_eq (Complement (π := π) P × Complement (π := π) P') (shear h),
    ← freeClass_shear (π := π) (F := P × Complement (π := π) P)
      (F' := P' × Complement (π := π) P')
      (LinearMap.inl (MonoidAlgebra ℤ π) P _ ∘ₗ h ∘ₗ LinearMap.fst (MonoidAlgebra ℤ π) P' _)]
  refine freeClass_conj σ _ _ fun x => ?_
  exact Prod.ext (Prod.ext rfl rfl) (Prod.ext (add_zero _).symm rfl)

theorem projClass_exact {P'' : Type u} [AddCommGroup P''] [Module (MonoidAlgebra ℤ π) P''] [Module.Finite (MonoidAlgebra ℤ π) P'']
    [Module.Projective (MonoidAlgebra ℤ π) P''] (i : P' →ₗ[MonoidAlgebra ℤ π] P) (j : P →ₗ[MonoidAlgebra ℤ π] P'') (hi : Function.Injective i)
    (hj : Function.Surjective j) (hij : Function.Exact i j) (e' : P' ≃ₗ[MonoidAlgebra ℤ π] P')
    (e : P ≃ₗ[MonoidAlgebra ℤ π] P) (e'' : P'' ≃ₗ[MonoidAlgebra ℤ π] P'') (hi' : ∀ x, e (i x) = i (e' x))
    (hj' : ∀ x, j (e x) = e'' (j x)) : projClass e = projClass e' + projClass e'' := by
  obtain ⟨s, hs⟩ := Module.projective_lifting_property j LinearMap.id hj
  have hjs (y : P'') : j (s y) = y := LinearMap.congr_fun hs y
  have hji (x : P') : j (i x) = 0 := hij.apply_apply_eq_zero x
  have hbij : Function.Bijective (i.coprod s) := by
    constructor
    · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      rintro ⟨x, y⟩ h
      change i x + s y = 0 at h
      have hy : y = 0 := by simpa [hji, hjs] using congrArg j h
      subst hy
      rw [map_zero, add_zero] at h
      rw [hi (h.trans (map_zero i).symm)]
      rfl
    · intro p
      obtain ⟨x, hx⟩ := (hij (p - s (j p))).1 (by rw [map_sub, hjs, sub_self])
      exact ⟨(x, j p), by
        change i x + s (j p) = p
        rw [hx, sub_add_cancel]⟩
  let φ := LinearEquiv.ofBijective (i.coprod s) hbij
  have hk : ∀ y, ∃ x, i x = e (s y) - s (e'' y) := fun y =>
    (hij _).1 (by rw [map_sub, hj', hjs, hjs, sub_self])
  let k : P'' →ₗ[MonoidAlgebra ℤ π] P' :=
    ((LinearEquiv.ofInjective i hi).symm.toLinearMap) ∘ₗ
      (e.toLinearMap ∘ₗ s - s ∘ₗ e''.toLinearMap).codRestrict (LinearMap.range i) fun y => hk y
  have hik (y : P'') : i (k y) = e (s y) - s (e'' y) :=
    congrArg Subtype.val ((LinearEquiv.ofInjective i hi).apply_symm_apply _)
  have h : projClass e = projClass (shear (k ∘ₗ e''.symm.toLinearMap) * e'.prodCongr e'') := by
    refine projClass_conj φ _ _ fun x => ?_
    change e (i x.1 + s x.2) = i (e' x.1 + k (e''.symm (e'' x.2))) + s (e'' x.2)
    rw [e''.symm_apply_apply, map_add, map_add, hi', hik]
    abel
  rw [h, projClass_mul, projClass_shear, zero_add, projClass_prod]

end Projective

end WhiteheadGroup

end Novikov
