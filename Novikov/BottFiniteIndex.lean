module

public import Novikov.BottLaurentNaturality
public import Novikov.BottReduction

@[expose] public section

noncomputable section

open scoped Classical Matrix Matrix.Norms.Operator unitInterval TensorProduct
open Set Matrix Bost

namespace Novikov.BottIndex

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [NormedAlgebra ℝ A] [CompleteSpace A]
    [StarRing A] [StarModule ℂ A] [StarModule ℝ A] [ContinuousStar A]

omit [StarModule ℝ A] in
theorem exists_indexAdmissible {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (J : A) (u : X → Laurent A) (hu : Continuous u)
    (hL : ∀ z,sharpLaurent J (u z)*u z=1)
    (hR : ∀ z,u z*sharpLaurent J (u z)=1) :
    ∃ R₀ : ℕ, ∀ R ≥ R₀, ∀ m ≥ 4*R, ∀ z,
      4*‖compressedColumn m (Ell1.trunc (radiusFinset R) (u z)) (Ell1.trunc (radiusFinset R) (sharpLaurent J (u z)))-
      compressedColumn m (Ell1.trunc (radiusFinset R) (u z)) (Ell1.trunc (radiusFinset R) (sharpLaurent J (u z)))*
      compressedColumn m (Ell1.trunc (radiusFinset R) (u z)) (Ell1.trunc (radiusFinset R) (sharpLaurent J (u z)))‖<1 := by
  let v := fun z : X => sharpLaurent J (u z)
  have hv : Continuous v := (continuous_sharpLaurent J).comp hu
  obtain ⟨Nu,hNu⟩ := (isCompact_range hu).isBounded.exists_norm_le
  obtain ⟨Nv,hNv⟩ := (isCompact_range hv).isBounded.exists_norm_le
  let M := max (max 1 ‖(1:A)‖) (max Nu Nv)
  have hM : 0 ≤ M := zero_le_one.trans ((le_max_left _ _).trans (le_max_left _ _))
  have hOne : ‖(1:A)‖ ≤ M := (le_max_right _ _).trans (le_max_left _ _)
  have huM (z) : ‖u z‖ ≤ M := (hNu _ ⟨z,rfl⟩).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hvM (z) : ‖v z‖ ≤ M := (hNv _ ⟨z,rfl⟩).trans ((le_max_right _ _).trans (le_max_right _ _))
  let η := 1/(8*(M+1)*(indexErrorConstant M+1))
  have hF : 0 ≤ indexErrorConstant M := by unfold indexErrorConstant; positivity
  have hη : 0 < η := by positivity
  obtain ⟨r,htruncu⟩ := exists_radius_trunc_uniform hu hη
  obtain ⟨s,htruncv⟩ := exists_radius_trunc_uniform hv hη
  refine ⟨max r s,?_⟩
  intro R hR₀ m hm
  have hrR : r≤R := (le_max_left _ _).trans hR₀
  have hsR : s≤R := (le_max_right _ _).trans hR₀
  let a := fun z => Ell1.trunc (radiusFinset R) (u z)
  let b := fun z => Ell1.trunc (radiusFinset R) (v z)
  have haM (z) : ‖a z‖ ≤ M := (Ell1.norm_trunc_le _ _).trans (huM z)
  have hbM (z) : ‖b z‖ ≤ M := (Ell1.norm_trunc_le _ _).trans (hvM z)
  have haη (z) : ‖a z-u z‖ ≤ η := by
    rw [norm_sub_rev]
    exact (htruncu R hrR z).le
  have hbη (z) : ‖b z-v z‖ ≤ η := by
    rw [norm_sub_rev]
    exact (htruncv R hsR z).le
  let ε := 2*M*η
  have hε : 0 ≤ ε := by positivity
  have hsmall : 4*(ε*indexErrorConstant M)^2<1 := by
    have hF' : 0 ≤ ε*indexErrorConstant M := by positivity
    have hle : ε*indexErrorConstant M ≤ 1/4 := by
      dsimp [ε,η]
      have hd : 0 < 8*(M+1)*(indexErrorConstant M+1) := by positivity
      field_simp [hd.ne']
      nlinarith [mul_nonneg hM hF]
    nlinarith [mul_nonneg hF' hF']
  have hab (z) : ‖a z*b z-1‖ ≤ ε := by
    rw [← hR z,show a z*b z-u z*v z=(a z-u z)*b z+u z*(b z-v z) by noncomm_ring]
    calc
      _ ≤ ‖(a z-u z)*b z‖+‖u z*(b z-v z)‖ := norm_add_le _ _
      _ ≤ ‖a z-u z‖*‖b z‖+‖u z‖*‖b z-v z‖ := by gcongr <;> exact norm_mul_le _ _
      _ ≤ η*M+M*η := add_le_add
        (mul_le_mul (haη z) (hbM z) (norm_nonneg _) hη.le)
        (mul_le_mul (huM z) (hbη z) (norm_nonneg _) hM)
      _ = ε := by unfold ε; ring
  have hba (z) : ‖b z*a z-1‖ ≤ ε := by
    rw [← hL z,show b z*a z-v z*u z=(b z-v z)*a z+v z*(a z-u z) by noncomm_ring]
    calc
      _ ≤ ‖(b z-v z)*a z‖+‖v z*(a z-u z)‖ := norm_add_le _ _
      _ ≤ ‖b z-v z‖*‖a z‖+‖v z‖*‖a z-u z‖ := by gcongr <;> exact norm_mul_le _ _
      _ ≤ η*M+M*η := add_le_add
        (mul_le_mul (hbη z) (haM z) (norm_nonneg _) hη.le)
        (mul_le_mul (hvM z) (haη z) (norm_nonneg _) hM)
      _ = ε := by unfold ε; ring
  intro z
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (compressedColumn_defect hm (radius_trunc R (u z)) (radius_trunc R (v z)) hM hOne hε
       (haM z) (hbM z) (hab z) (hba z)) (by norm_num)) hsmall


def indexAdmissible (m : ℕ) (J : A) (a : Laurent A) : Prop :=
  4*‖compressedColumn m a (sharpLaurent J a)-compressedColumn m a (sharpLaurent J a)*
      compressedColumn m a (sharpLaurent J a)‖<1

omit [StarModule ℝ A] in
theorem indexAdmissible_trunc {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (J : A) (u : X → Laurent A) (hu : Continuous u)
    (hL : ∀ z,sharpLaurent J (u z)*u z=1) (hR : ∀ z,u z*sharpLaurent J (u z)=1) :
    ∃ R₀ : ℕ, ∀ R ≥ R₀, ∀ m ≥ 4*R, ∀ z, indexAdmissible m J (Ell1.trunc (radiusFinset R) (u z)) := by
  obtain ⟨R₀,h⟩ := exists_indexAdmissible J u hu hL hR
  refine ⟨R₀,fun R hR m hm z => ?_⟩
  unfold indexAdmissible
  rw [← trunc_sharpLaurent]
  exact h R hR m hm z

omit [NormedAlgebra ℝ A] [StarModule ℝ A] in
theorem coeff_sharp_pair (J : A) (_hJ : star J=J) (hJJ : J*J=1) (a : Laurent A) (k : ℤ) :
    star (coeff a (-k))*J=J*coeff (sharpLaurent J a) k := by
  rw [sharpLaurent_coeff]
  calc
    _ = (J*J)*star (coeff a (-k))*J := by rw [hJJ,one_mul]
    _ = _ := by noncomm_ring

def finiteIndexForm (m : ℕ) (J : A) (hJ : star J=J) (hJJ : J*J=1)
    (a : Laurent A) (ha : indexAdmissible m J a) : HermitianFormData (Matrix (Fin m) (Fin m) A) (Fin 3) :=
  HermitianFormData.projectionForm (correctedColumn m a (sharpLaurent J a))
    (Cut.signedPairing (diag m J)) (idemFix_mul_self ha)
    (Cut.signedPairing_star _ (diag_star m J hJ)) (Cut.signedPairing_sq _ (diag_sq m J hJJ))
    (correctedColumn_orthogonal m a (sharpLaurent J a) J hJ
      (coeff_sharp_pair J hJ hJJ a) (fun k => by
        simpa only [sharpLaurent_involution J hJ hJJ] using coeff_sharp_pair J hJ hJJ (sharpLaurent J a) k))

def finiteIndexClass (m : ℕ) (J : A) (hJ : star J=J) (hJJ : J*J=1)
    (a : Laurent A) (ha : indexAdmissible m J a) : Witt A :=
  Witt.flatten A (Fin m) (Witt.ofData (finiteIndexForm m J hJ hJJ a ha)-Witt.ofData (endpointReference m J hJ hJJ))

theorem finiteIndexClass_constant {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    (m : ℕ) (J : A) (hJ : star J=J) (hJJ : J*J=1) (a : X → Laurent A) (ha : Continuous a)
    (hdef : ∀ x, indexAdmissible m J (a x)) (x y : X) :
    finiteIndexClass m J hJ hJJ (a x) (hdef x)=finiteIndexClass m J hJ hJJ (a y) (hdef y) := by
  let P z := correctedColumn m (a z) (sharpLaurent J (a z))
  have hP : Continuous P := continuous_idemFix_comp
    (continuous_compressedColumn ha ((continuous_sharpLaurent J).comp ha) m) hdef
  let hCS : ContinuousStar (Matrix (Fin m) (Fin m) A) := ⟨continuous_id.matrix_conjTranspose⟩
  have hclass := @projectionForm_class_constant (Matrix (Fin m) (Fin m) A)
    inferInstance inferInstance inferInstance inferInstance inferInstance hCS
    (Fin 3) inferInstance inferInstance X inferInstance inferInstance P hP
    (Cut.signedPairing (diag m J)) (fun z => idemFix_mul_self (hdef z))
    (Cut.signedPairing_star _ (diag_star m J hJ)) (Cut.signedPairing_sq _ (diag_sq m J hJJ))
    (fun z => correctedColumn_orthogonal m (a z) (sharpLaurent J (a z)) J hJ
      (coeff_sharp_pair J hJ hJJ (a z)) (fun k => by
        simpa only [sharpLaurent_involution J hJ hJJ] using coeff_sharp_pair J hJ hJJ (sharpLaurent J (a z)) k)) x y
  unfold finiteIndexClass
  rw [show Witt.ofData (finiteIndexForm m J hJ hJJ (a x) (hdef x))=
    Witt.ofData (finiteIndexForm m J hJ hJJ (a y) (hdef y)) from hclass]

theorem finiteIndexClass_one (m : ℕ) (J : A) (hJ : star J=J) (hJJ : J*J=1)
    (ha : indexAdmissible m J 1) : finiteIndexClass m J hJ hJJ 1 ha=0 := by
  have he : finiteIndexForm m J hJ hJJ 1 ha=endpointReference m J hJ hJJ := by
    apply HermitianFormData.ext'
    · change correctedColumn m 1 (sharpLaurent J 1)=_
      rw [sharpLaurent_one J hJJ,correctedColumn_one m J hJ hJJ]
    · change Cut.signedPairing (diag m J)*correctedColumn m 1 (sharpLaurent J 1)=_
      rw [sharpLaurent_one J hJJ,correctedColumn_one m J hJ hJJ]
      rfl
    · change correctedColumn m 1 (sharpLaurent J 1)*Cut.signedPairing (diag m J)=_
      rw [sharpLaurent_one J hJJ,correctedColumn_one m J hJ hJJ]
      rfl
  rw [finiteIndexClass,he,sub_self,map_zero]

theorem finiteIndexClass_negMonomial {m : ℕ} (hm : 0 < m) (p J : A) (hp : p*p=p)
    (hJ : star J=J) (hJJ : J*J=1) (hpJ : star p*J=J*p)
    (ha : indexAdmissible m J (monomial p (-1))) :
    finiteIndexClass m J hJ hJJ (monomial p (-1)) ha=Witt.ofData (oneDimForm p J hp hJ hJJ hpJ) := by
  have he : finiteIndexForm m J hJ hJJ (monomial p (-1)) ha=endpointNegative m p J hp hJ hJJ hpJ := by
    apply HermitianFormData.ext'
    · change correctedColumn m (monomial p (-1)) (sharpLaurent J (monomial p (-1)))=_
      rw [sharpLaurent_monomial J p hJ hJJ hpJ,neg_neg,correctedColumn_monomial_neg hm p J hp hJ hJJ hpJ]
    · change Cut.signedPairing (diag m J)*correctedColumn m (monomial p (-1)) (sharpLaurent J (monomial p (-1)))=_
      rw [sharpLaurent_monomial J p hJ hJJ hpJ,neg_neg,correctedColumn_monomial_neg hm p J hp hJ hJJ hpJ]
      rfl
    · change correctedColumn m (monomial p (-1)) (sharpLaurent J (monomial p (-1)))*Cut.signedPairing (diag m J)=_
      rw [sharpLaurent_monomial J p hJ hJJ hpJ,neg_neg,correctedColumn_monomial_neg hm p J hp hJ hJJ hpJ]
      rfl
  rw [finiteIndexClass,he,endpointNegative_class,endpointPart_corner m ⟨0,hm⟩ rfl]
  rw [← AddMonoidHom.comp_apply,Witt.flatten_comp_corner,AddMonoidHom.id_apply]

end Novikov.BottIndex
