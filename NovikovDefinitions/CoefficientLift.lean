module

public import NovikovDefinitions.CutAlgebra
public import Mathlib

@[expose] public section

noncomputable section

open scoped ENNReal NNReal Matrix.Norms.Operator

namespace Bost.CrossedProduct

section CoefficientMap

variable {𝕜 G A B : Type*} [NormedField 𝕜] [Group G]
    [NonUnitalNormedRing A] [NonUnitalNormedRing B] [NormedSpace 𝕜 A] [NormedSpace 𝕜 B]
    {α : IsometricAction 𝕜 G A} {β : IsometricAction 𝕜 G B}
    (f : A →ₙₐ[𝕜] B) (hf : ∀ a, ‖f a‖ ≤ ‖a‖)

def coefficientLinearMap : CrossedProduct α →ₗ[𝕜] CrossedProduct β where
  toFun a := mk (fun g => f (a g)) (by
    have h := (lp.memℓp (E := fun _ : G => A) a).summable
      (by norm_num : 0 < (1 : ℝ≥0∞).toReal)
    simp only [ENNReal.toReal_one, Real.rpow_one] at h
    exact h.of_nonneg_of_le (fun _ => norm_nonneg _) (fun g => hf (a g)))
  map_add' a b := by
    apply lp.ext
    funext g
    change f (a g + b g) = f (a g) + f (b g)
    exact map_add f _ _
  map_smul' c a := by
    apply lp.ext
    funext g
    change f (c • a g) = c • f (a g)
    exact map_smul f _ _

variable [CompleteSpace A] [CompleteSpace B]
    (he : ∀ g a, f (α g a) = β g (f a))

def mapCoefficients : CrossedProduct α →ₙₐ[𝕜] CrossedProduct β where
  toFun := coefficientLinearMap f hf
  map_zero' := map_zero (coefficientLinearMap f hf)
  map_add' := map_add (coefficientLinearMap f hf)
  map_smul' := map_smul (coefficientLinearMap f hf)
  map_mul' a b := by
    apply lp.ext
    funext g
    change f (∑' k, a k * α k (b (k⁻¹ * g))) =
      ∑' k, f (a k) * β k (f (b (k⁻¹ * g)))
    have hcont : Continuous f :=
      (LinearMap.mkContinuous
        ({ toFun := f, map_add' := map_add f, map_smul' := map_smul f } : A →ₗ[𝕜] B)
        1 (fun a => by simpa using hf a)).continuous
    have hs : Summable fun k => a k * α k (b (k⁻¹ * g)) := by
      have h := (lp.memℓp (convolutionTerms a b g)).summable
        (by norm_num : 0 < (1 : ℝ≥0∞).toReal)
      simp only [ENNReal.toReal_one, Real.rpow_one] at h
      exact h.of_norm
    rw [hs.map_tsum f hcont]
    simp only [map_mul, he]

end CoefficientMap

instance matrixOperatorCompleteSpace {A : Type*} [NormedRing A] [CompleteSpace A]
    {ι : Type*} [Fintype ι] [DecidableEq ι] :
    @CompleteSpace (Matrix ι ι A) (@PseudoMetricSpace.toUniformSpace _
      (@SeminormedRing.toPseudoMetricSpace _ (@NormedRing.toSeminormedRing _
        Matrix.linftyOpNormedRing))) :=
  inferInstanceAs (@CompleteSpace (Matrix ι ι A) (Matrix.instUniformSpace ι ι A))

section Matrix

variable {𝕜 G A : Type*} [NormedField 𝕜] [Group G]
    [NormedRing A] [NormedAlgebra 𝕜 A] [CompleteSpace A]
    {ι : Type} [Fintype ι] [DecidableEq ι] (α : IsometricAction 𝕜 G A)

def matrixAction (ι : Type) [Fintype ι] [DecidableEq ι] : IsometricAction 𝕜 G (Matrix ι ι A) where
  toMonoidHom := {
    toFun g := (α g).mapMatrix
    map_one' := RingEquiv.ext fun a => Matrix.ext fun i j => by
      change α.toMonoidHom 1 (a i j) = _
      rw [map_one]
      rfl
    map_mul' g h := RingEquiv.ext fun a => Matrix.ext fun i j => by
      change α.toMonoidHom (g * h) (a i j) = _
      rw [map_mul]
      rfl }
  norm_toMonoidHom g a := by
    rw [Matrix.linfty_opNorm_def, Matrix.linfty_opNorm_def]
    congr 1
    apply congrArg (Finset.univ.sup)
    funext i
    apply Finset.sum_congr rfl
    intro j _
    exact Subtype.ext (α.norm_toMonoidHom g (a i j))
  smul_toMonoidHom g c a := Matrix.ext fun i j => α.smul_toMonoidHom g c (a i j)

def matrixEntryLinear (i j : ι) : Matrix ι ι A →L[𝕜] A :=
  LinearMap.mkContinuous {
    toFun a := a i j
    map_add' _ _ := rfl
    map_smul' _ _ := rfl } 1 (fun a => by
      change ‖a i j‖ ≤ 1 * ‖a‖
      rw [one_mul]
      have hrow : ∑ j, ‖a i j‖₊ ≤ ‖a‖₊ := by
        rw [Matrix.linfty_opNNNorm_def]
        exact Finset.le_sup (f := fun i => ∑ j, ‖a i j‖₊) (Finset.mem_univ i)
      have hrow' : ∑ j, ‖a i j‖ ≤ ‖a‖ := by
        simpa only [NNReal.coe_sum, coe_nnnorm] using NNReal.coe_le_coe.2 hrow
      exact (Finset.single_le_sum (f := fun j => ‖a i j‖) (fun _ _ => norm_nonneg _)
        (Finset.mem_univ j)).trans hrow')

def matrixEntries (a : CrossedProduct (matrixAction α ι)) : Matrix ι ι (CrossedProduct α) :=
  fun i j => CrossedProduct.mk (fun g => a g i j) (by
    have h := (lp.memℓp (E := fun _ : G => Matrix ι ι A) a).summable
      (by norm_num : 0 < (1 : ℝ≥0∞).toReal)
    simp only [ENNReal.toReal_one, Real.rpow_one] at h
    refine h.of_nonneg_of_le (fun _ => norm_nonneg _) (fun g => ?_)
    have hrow : ∑ j, ‖a g i j‖₊ ≤ ‖a g‖₊ := by
      rw [Matrix.linfty_opNNNorm_def]
      exact Finset.le_sup (f := fun i => ∑ j, ‖a g i j‖₊) (Finset.mem_univ i)
    have hrow' : ∑ j, ‖a g i j‖ ≤ ‖a g‖ := by
      simpa only [NNReal.coe_sum, coe_nnnorm] using NNReal.coe_le_coe.2 hrow
    exact (Finset.single_le_sum (f := fun j => ‖a g i j‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_univ j)).trans hrow')

def matrixCoefficients (a : Matrix ι ι (CrossedProduct α)) : CrossedProduct (matrixAction α ι) :=
  CrossedProduct.mk (fun g i j => a i j g) (by
    have h : Summable fun g => ∑ i, ∑ j, ‖a i j g‖ :=
      summable_sum fun i _ => summable_sum fun j _ => by
        have h := (lp.memℓp (E := fun _ : G => A) (a i j)).summable
          (by norm_num : 0 < (1 : ℝ≥0∞).toReal)
        simp only [ENNReal.toReal_one, Real.rpow_one] at h
        exact h
    refine h.of_nonneg_of_le (fun _ => norm_nonneg _) fun g => ?_
    let M : Matrix ι ι A := fun i j => a i j g
    change ‖M‖ ≤ ∑ i, ∑ j, ‖M i j‖
    rw [Matrix.linfty_opNorm_def]
    have hle : (Finset.univ : Finset ι).sup (fun i => ∑ j, ‖M i j‖₊) ≤ ∑ i, ∑ j, ‖M i j‖₊ :=
      Finset.sup_le fun i _ => Finset.single_le_sum
        (f := fun i => ∑ j, ‖M i j‖₊) (fun _ _ => by positivity) (Finset.mem_univ i)
    simpa only [NNReal.coe_sum, coe_nnnorm] using NNReal.coe_le_coe.2 hle)

def matrixCrossedRingEquiv : CrossedProduct (matrixAction α ι) ≃+* Matrix ι ι (CrossedProduct α) where
  toFun := matrixEntries α
  invFun := matrixCoefficients α
  left_inv _ := lp.ext (funext fun _ => Matrix.ext fun _ _ => rfl)
  right_inv _ := Matrix.ext fun _ _ => lp.ext (funext fun _ => rfl)
  map_add' _ _ := Matrix.ext fun _ _ => lp.ext (funext fun _ => rfl)
  map_mul' a b := by
    apply Matrix.ext
    intro i j
    apply lp.ext
    funext k
    have hs : Summable fun g => a g * matrixAction α ι g (b (g⁻¹ * k)) := by
      have h := (lp.memℓp (convolutionTerms a b k)).summable
        (by norm_num : 0 < (1 : ℝ≥0∞).toReal)
      simp only [ENNReal.toReal_one, Real.rpow_one] at h
      exact h.of_norm
    have he := hs.map_tsum (matrixEntryLinear (𝕜 := 𝕜) (A := A) i j)
      (matrixEntryLinear (𝕜 := 𝕜) (A := A) i j).continuous
    change (∑' g, a g * matrixAction α ι g (b (g⁻¹ * k))) i j =
      ∑' g, (a g * matrixAction α ι g (b (g⁻¹ * k))) i j at he
    have hsum := map_sum (eval (α := α) k) (fun v => matrixEntries α a i v * matrixEntries α b v j) Finset.univ
    change (∑ v, matrixEntries α a i v * matrixEntries α b v j) k =
      ∑ v, (matrixEntries α a i v * matrixEntries α b v j) k at hsum
    change (∑' g, a g * matrixAction α ι g (b (g⁻¹ * k))) i j =
      (∑ v, matrixEntries α a i v * matrixEntries α b v j) k
    rw [hsum]
    refine he.trans ?_
    simp only [Matrix.mul_apply]
    change (∑' g, ∑ v, a g i v * α g (b (g⁻¹ * k) v j)) =
      ∑ v, ∑' g, a g i v * α g (b (g⁻¹ * k) v j)
    apply Summable.tsum_finsetSum
    intro v _
    have h := (lp.memℓp (convolutionTerms (matrixEntries α a i v) (matrixEntries α b v j) k)).summable
      (by norm_num : 0 < (1 : ℝ≥0∞).toReal)
    simp only [ENNReal.toReal_one, Real.rpow_one] at h
    exact h.of_norm

def matrixCrossedProductEquiv : CrossedProduct (matrixAction α ι) ≃ₐ[𝕜] Matrix ι ι (CrossedProduct α) where
  __ := matrixCrossedRingEquiv α
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    change c • (matrixCrossedRingEquiv α) 1 = c • 1
    rw [map_one]

end Matrix

end Bost.CrossedProduct

namespace Bost.Analytic

open WithLp

section Unitization

variable (𝕜 : Type*) [NormedField 𝕜] {I : Type*} [NonUnitalNormedRing I] [NormedSpace 𝕜 I]
    [IsScalarTower 𝕜 I I] [SMulCommClass 𝕜 I I]

abbrev BanachUnitization (I : Type*) [NonUnitalNormedRing I] [NormedSpace 𝕜 I] :=
  WithLp 1 (Unitization 𝕜 I)

def includeIdeal : I →ₙₐ[𝕜] BanachUnitization 𝕜 I :=
  (unitizationAlgEquiv 𝕜).symm.toAlgHom.toNonUnitalAlgHom.comp
    (Unitization.inrNonUnitalAlgHom 𝕜 I)

def unitizationEquiv (f : I ≃+* I) (hf : ∀ (r : 𝕜) (a : I), f (r • a) = r • f a) :
    BanachUnitization 𝕜 I ≃+* BanachUnitization 𝕜 I where
  toFun a := toLp 1 ⟨(ofLp a).fst, f (ofLp a).snd⟩
  invFun a := toLp 1 ⟨(ofLp a).fst, f.symm (ofLp a).snd⟩
  left_inv a := by
    apply ofLp_injective 1
    apply Unitization.ext
    · rfl
    · exact f.symm_apply_apply _
  right_inv a := by
    apply ofLp_injective 1
    apply Unitization.ext
    · rfl
    · exact f.apply_symm_apply _
  map_add' a b := by
    apply ofLp_injective 1
    apply Unitization.ext
    · rfl
    · exact map_add f _ _
  map_mul' a b := by
    apply ofLp_injective 1
    apply Unitization.ext
    · rfl
    · change f (((ofLp a) * (ofLp b)).snd) =
        ((⟨(ofLp a).fst, f (ofLp a).snd⟩ : Unitization 𝕜 I) *
          ⟨(ofLp b).fst, f (ofLp b).snd⟩).snd
      simp only [Unitization.snd_mul, map_add, map_mul, hf]

end Unitization

variable {𝕜 G A : Type*} [NormedField 𝕜] [Group G] [NonUnitalNormedRing A]
    [NormedSpace 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]
    (α : IsometricAction 𝕜 G A)

def unitizationAction : IsometricAction 𝕜 G (BanachUnitization 𝕜 A) where
  toMonoidHom :=
    { toFun := fun g => unitizationEquiv 𝕜 (α g) (α.smul_toMonoidHom g)
      map_one' := by
        apply RingEquiv.ext
        intro a
        apply ofLp_injective 1
        exact Unitization.ext rfl (by
          change α.toMonoidHom 1 (ofLp a).snd = _
          rw [map_one]
          rfl)
      map_mul' g h := by
        apply RingEquiv.ext
        intro a
        apply ofLp_injective 1
        exact Unitization.ext rfl (by
          change α.toMonoidHom (g * h) (ofLp a).snd = _
          rw [map_mul]
          rfl) }
  norm_toMonoidHom g a := by
    change ‖unitizationEquiv 𝕜 (α g) (α.smul_toMonoidHom g) a‖ = ‖a‖
    rw [unitization_norm_def, unitization_norm_def]
    change ‖(ofLp a).fst‖ + ‖α g (ofLp a).snd‖ = _
    rw [α.norm_toMonoidHom]
  smul_toMonoidHom g r a := by
    apply ofLp_injective 1
    exact Unitization.ext rfl (by
      change α g (r • (ofLp a).snd) = r • α g (ofLp a).snd
      exact α.smul_toMonoidHom _ _ _)

variable [CompleteSpace 𝕜] [CompleteSpace A]

def includeCrossedIdeal : CrossedProduct α →ₙₐ[𝕜] CrossedProduct (unitizationAction α) :=
  CrossedProduct.mapCoefficients (includeIdeal 𝕜) (fun a => by
    change ‖toLp 1 (Unitization.inr a : Unitization 𝕜 A)‖ ≤ ‖a‖
    exact (unitization_norm_inr a).le)
    (fun _ _ => rfl)

def crossedUnitizationLift : BanachUnitization 𝕜 (CrossedProduct α) →ₐ[𝕜]
    CrossedProduct (unitizationAction α) :=
  (Unitization.lift (includeCrossedIdeal α)).comp (unitizationAlgEquiv 𝕜).toAlgHom

end Bost.Analytic

namespace Novikov.Cut

open Bost Bost.Analytic Bost.CrossedProduct WithLp

variable {G A : Type*} [Group G] [NonUnitalCStarAlgebra A]

abbrev wordAction (α : IsometricAction ℂ G A) (d : Type) [Fintype d] [DecidableEq d] :=
  matrixAction (unitizationAction α) d

def coefficientLift (α : IsometricAction ℂ G A) (d : Type) [Fintype d] [DecidableEq d] :
    Matrix d d (CutAlgebra α) →ₐ[ℂ] CrossedProduct (wordAction α d) :=
  (matrixCrossedProductEquiv (ι := d) (unitizationAction α)).symm.toAlgHom.comp
    (crossedUnitizationLift α).mapMatrix

end Novikov.Cut
