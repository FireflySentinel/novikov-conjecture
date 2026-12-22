module

public import Novikov.TopologicalBordism.TautologicalOrientation
public import Novikov.Microbundle.ComparisonOrthogonal
public import Novikov.SmoothPontryagin

@[expose] public section

noncomputable section

open CategoryTheory Opposite Set Topology Matrix Function
open Novikov.StableSmoothing Novikov.PontryaginDef
open scoped Simplicial

namespace Novikov

theorem germDegree_reflectionEquiv (d : ℕ) : germDegree (reflectionEquiv d) = -1 := by
  have h : IsPunctureGerm (reflectionEquiv d) :=
    (IsEmbeddingGerm.of_injective (reflectionEquiv d).continuous (reflectionEquiv d).injective
      (map_zero _)).isPunctureGerm
  exact (germDegree_eq_localDegree ⟨reflectionEquiv d, (reflectionEquiv d).continuous⟩
    (mapsTo_punctured (reflectionEquiv d)) (.of_forall fun _ => rfl) h).trans
      (localDegree_reflectionEquiv d)

theorem det_eq_one_of_germDegree_mulVec {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ}
    (hM : Mᵀ * M = 1) (h : germDegree (fun v : Fin k → ℝ => M *ᵥ v) = 1) : M.det = 1 := by
  cases k with
  | zero => exact det_fin_zero
  | succ d =>
    have hsq : M.det * M.det = 1 := by
      have h := congrArg det hM
      rwa [det_mul, det_transpose, det_one] at h
    rcases mul_self_eq_one_iff.mp hsq with h1 | h1
    · exact h1
    let R : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
      LinearMap.toMatrix' ((reflectionEquiv d).toLinearEquiv :
        (Fin (d + 1) → ℝ) →ₗ[ℝ] (Fin (d + 1) → ℝ))
    have hR (v : Fin (d + 1) → ℝ) : R *ᵥ v = reflectionEquiv d v :=
      LinearMap.toMatrix'_mulVec _ v
    have hRd : R.det = -1 := by
      rw [LinearMap.det_toMatrix']
      exact det_reflectionEquiv d
    have hRo : Rᵀ * R = 1 := by
      refine Matrix.ext_iff_mulVec.mpr fun v => ?_
      refine funext fun i => ?_
      have e := dotProduct_reflectionEquiv d v (Pi.single i 1)
      rw [← hR, ← hR, dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, dotProduct_single_one,
        dotProduct_single_one] at e
      rw [one_mulVec]
      exact e
    have hMR : M * R ∈ specialOrthogonalGroup (Fin (d + 1)) ℝ := by
      refine mem_specialOrthogonalGroup_iff.mpr ⟨(mem_orthogonalGroup_iff' _ ℝ).mpr ?_, ?_⟩
      · change (M * R)ᵀ * (M * R) = 1
        rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Mᵀ, hM, Matrix.one_mul, hRo]
      · rw [det_mul, h1, hRd, neg_mul_neg, one_mul]
    have h2 := germDegree_specialOrthogonal _ hMR
    have gM : IsEmbeddingGerm (fun v : Fin (d + 1) → ℝ => M *ᵥ v) := by
      refine IsEmbeddingGerm.of_injective (Continuous.matrix_mulVec continuous_const continuous_id)
        (fun a b e => ?_) (mulVec_zero _)
      have e' := congrArg (fun u => Mᵀ *ᵥ u) e
      change Mᵀ *ᵥ (M *ᵥ a) = Mᵀ *ᵥ (M *ᵥ b) at e'
      rwa [mulVec_mulVec, mulVec_mulVec, hM, one_mulVec, one_mulVec] at e'
    have gR : IsEmbeddingGerm (reflectionEquiv d) :=
      .of_injective (reflectionEquiv d).continuous (reflectionEquiv d).injective (map_zero _)
    have h3 := gM.degree_comp gR
    have e1 : (fun v : Fin (d + 1) → ℝ => M *ᵥ v) ∘ reflectionEquiv d =
        fun v => (M * R) *ᵥ v := by
      funext v
      change M *ᵥ reflectionEquiv d v = (M * R) *ᵥ v
      rw [← mulVec_mulVec, hR]
    rw [e1, h2, h, germDegree_reflectionEquiv, one_mul] at h3
    exact absurd h3 (by decide)

def specialToOrientedValue {d : ℕ} {X : Type} [TopologicalSpace X] (g : C(X, specialMatrices d)) :
    OrthogonalFiberHomeomorphism X d :=
  OrthogonalFiberHomeomorphism.fromMatrixFamily
    ⟨fun x => (g x).val, continuous_subtype_val.comp g.continuous⟩

theorem specialToOrientedValue_mem {d : ℕ} {X : Type} [TopologicalSpace X]
    (g : C(X, specialMatrices d)) :
    (specialToOrientedValue g).1 ∈ orientationPreservingGroup X d := fun x =>
  preservesLocalOrientation_of_germDegree _ _
    (germDegree_specialOrthogonal _ (specialMatrices_mem_special (g x)))

def specialToOriented (d : ℕ) :
    singularTopologicalMonoid (specialMatrices d) ⟶
      orientedOrthogonalGroup d ⋙ forget₂ GrpCat MonCat where
  app n := MonCat.ofHom
    { toFun := fun g => ⟨specialToOrientedValue (X := SimplexWeight n.unop) g,
        specialToOrientedValue_mem _⟩
      map_one' := Subtype.ext
        (map_one (OrthogonalFiberHomeomorphism.matrixFamilyMulEquiv
          (X := SimplexWeight n.unop) (d := d)).symm)
      map_mul' := fun a b => Subtype.ext
        (map_mul (OrthogonalFiberHomeomorphism.matrixFamilyMulEquiv
          (X := SimplexWeight n.unop) (d := d)).symm
          ⟨fun x => (a x).val, continuous_subtype_val.comp a.continuous⟩
          ⟨fun x => (b x).val, continuous_subtype_val.comp b.continuous⟩) }
  naturality _ _ _ := rfl

theorem det_matrixFamily_of_oriented {d : ℕ} {X : Type} [TopologicalSpace X]
    (e : OrthogonalFiberHomeomorphism X d) (he : e.1 ∈ orientationPreservingGroup X d) (x : X) :
    ((OrthogonalFiberHomeomorphism.matrixFamily e x).val).det = 1 := by
  let M := OrthogonalFiberHomeomorphism.matrixFamily e x
  have hv (v : Fin d → ℝ) : fiberAt e.1 x v = M.val *ᵥ v := by
    have h := OrthogonalFiberHomeomorphism.fromMatrixFamily_matrixFamily e
    exact (congrArg (fun a : OrthogonalFiberHomeomorphism X d => fiberAt a.1 x v) h).symm
  refine det_eq_one_of_germDegree_mulVec
    ((mem_orthogonalGroup_iff' (Fin d) ℝ).mp M.property) ?_
  rw [← show (fiberAt e.1 x : (Fin d → ℝ) → (Fin d → ℝ)) = fun v => M.val *ᵥ v from funext hv]
  exact germDegree_of_preservesLocalOrientation _ _ (he x)

def orientedToSpecial (d : ℕ) :
    orientedOrthogonalGroup d ⋙ forget₂ GrpCat MonCat ⟶
      singularTopologicalMonoid (specialMatrices d) where
  app n := MonCat.ofHom
    { toFun := fun e => (⟨fun x => ⟨OrthogonalFiberHomeomorphism.matrixFamily e.1 x,
          (mem_specialMatrices _).mpr (det_matrixFamily_of_oriented e.1 e.2 x)⟩,
          (OrthogonalFiberHomeomorphism.matrixFamily e.1).continuous.subtype_mk _⟩ :
            C(SimplexWeight n.unop, specialMatrices d))
      map_one' := ContinuousMap.ext fun x => Subtype.ext (congrArg (fun a => a x)
        (map_one (OrthogonalFiberHomeomorphism.matrixFamilyMulEquiv
          (X := SimplexWeight n.unop) (d := d))))
      map_mul' := fun a b => ContinuousMap.ext fun x => Subtype.ext (congrArg (fun a => a x)
        (map_mul (OrthogonalFiberHomeomorphism.matrixFamilyMulEquiv
          (X := SimplexWeight n.unop) (d := d)) a.1 b.1)) }
  naturality _ _ _ := rfl

theorem orientedToSpecial_specialToOriented (d : ℕ) :
    orientedToSpecial d ≫ specialToOriented d = 𝟙 _ := by
  apply NatTrans.ext
  funext n
  refine MonCat.hom_ext (MonoidHom.ext fun e => Subtype.ext ?_)
  exact OrthogonalFiberHomeomorphism.fromMatrixFamily_matrixFamily e.1

def specialOrientedClassifying (d : ℕ) :
    monoidClassifying (specialMatrices d) ⟶ orientedOrthogonalBundleClassifyingSimplicialSet d :=
  simplicialMonoidClassifyingSpace_map (specialToOriented d)

theorem surjective_specialOrientedClassifying (d n : ℕ) :
    Surjective (freeHomologyMap (specialOrientedClassifying d) n) := by
  intro y
  let s : orientedOrthogonalBundleClassifyingSimplicialSet d ⟶
      monoidClassifying (specialMatrices d) :=
    simplicialMonoidClassifyingSpace_map (orientedToSpecial d)
  have h : s ≫ specialOrientedClassifying d = 𝟙 _ := by
    unfold s specialOrientedClassifying
    rw [← simplicialMonoidClassifyingSpace_map_comp, orientedToSpecial_specialToOriented]
    exact simplicialMonoidClassifyingSpace_map_identity _
  refine ⟨freeHomologyMap s n y, ?_⟩
  rw [← freeHomologyMap_comp_apply, h, freeHomologyMap_id_apply]

end Novikov
