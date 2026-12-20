module

public import Novikov.BottLaurent
public import Novikov.BottRelativeApprox

@[expose] public section

noncomputable section

open scoped Classical Matrix Matrix.Norms.Operator unitInterval
open Set Matrix Bost

namespace Novikov.BottIndex

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [NormedAlgebra ℝ A] [CompleteSpace A]
    [StarRing A] [StarModule ℂ A] [StarModule ℝ A] [ContinuousStar A]

theorem exists_finiteIndex_eq_of_unitaryLaurent_path (J : A) (hJ : star J=J) (hJJ : J*J=1)
    (u : I → Laurent A) (hu : Continuous u)
    (hL : ∀ z,sharpLaurent J (u z)*u z=1)
    (hR : ∀ z,u z*sharpLaurent J (u z)=1)
    (a₀ a₁ : Laurent A) (r₀ : ℕ) (hr₀ : radius a₀ r₀) (hr₁ : radius a₁ r₀)
    (h₀ : u 0=a₀) (h₁ : u 1=a₁) :
    ∃ m : ℕ, 0 < m ∧ ∃ F₀ F₁ : HermitianFormData (Matrix (Fin m) (Fin m) A) (Fin 3),
      F₀.projection=correctedColumn m a₀ (sharpLaurent J a₀) ∧
      F₁.projection=correctedColumn m a₁ (sharpLaurent J a₁) ∧
      F₀.gram=Cut.signedPairing (diag m J)*correctedColumn m a₀ (sharpLaurent J a₀) ∧
      F₁.gram=Cut.signedPairing (diag m J)*correctedColumn m a₁ (sharpLaurent J a₁) ∧
      F₀.inverse=correctedColumn m a₀ (sharpLaurent J a₀)*Cut.signedPairing (diag m J) ∧
      F₁.inverse=correctedColumn m a₁ (sharpLaurent J a₁)*Cut.signedPairing (diag m J) ∧
      Witt.ofData F₀=Witt.ofData F₁ := by
  let v := fun z : I => sharpLaurent J (u z)
  have hv : Continuous v := (continuous_sharpLaurent J).comp hu
  obtain ⟨Nu,hNu⟩ := (isCompact_range hu).isBounded.exists_norm_le
  obtain ⟨Nv,hNv⟩ := (isCompact_range hv).isBounded.exists_norm_le
  let M := max (max 1 ‖(1:A)‖) (max Nu Nv)
  have hM : 0 ≤ M := zero_le_one.trans ((le_max_left _ _).trans (le_max_left _ _))
  have hM₁ : 1 ≤ M := (le_max_left _ _).trans (le_max_left _ _)
  have hOne : ‖(1:A)‖ ≤ M := (le_max_right _ _).trans (le_max_left _ _)
  have huM (z) : ‖u z‖ ≤ M := (hNu _ ⟨z,rfl⟩).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hvM (z) : ‖v z‖ ≤ M := (hNv _ ⟨z,rfl⟩).trans ((le_max_right _ _).trans (le_max_right _ _))
  let η := 1/(8*(M+1)*(indexErrorConstant M+1))
  have hF : 0 ≤ indexErrorConstant M := by unfold indexErrorConstant; positivity
  have hη : 0 < η := by positivity
  obtain ⟨r,htruncu⟩ := exists_radius_trunc_uniform hu hη
  obtain ⟨s,htruncv⟩ := exists_radius_trunc_uniform hv hη
  let R := max r₀ (max r s)
  let a := fun z => Ell1.trunc (radiusFinset R) (u z)
  let b := fun z => Ell1.trunc (radiusFinset R) (v z)
  have ha : Continuous a := (Ell1.continuous_trunc _).comp hu
  have hb : Continuous b := (Ell1.continuous_trunc _).comp hv
  have haM (z) : ‖a z‖ ≤ M := (Ell1.norm_trunc_le _ _).trans (huM z)
  have hbM (z) : ‖b z‖ ≤ M := (Ell1.norm_trunc_le _ _).trans (hvM z)
  have haη (z) : ‖a z-u z‖ ≤ η := by
    rw [norm_sub_rev]
    exact (htruncu R ((le_max_left _ _).trans (le_max_right _ _)) z).le
  have hbη (z) : ‖b z-v z‖ ≤ η := by
    rw [norm_sub_rev]
    exact (htruncv R ((le_max_right _ _).trans (le_max_right _ _)) z).le
  have ha₀ : a 0=a₀ := by
    dsimp [a]
    rw [h₀,trunc_eq_of_radius (radius_mono_approx hr₀ (le_max_left _ _))]
  have hv₀ : v 0=sharpLaurent J a₀ := by dsimp [v]; rw [h₀]
  have hb₀ : b 0=sharpLaurent J a₀ := by
    dsimp [b]
    rw [hv₀,trunc_eq_of_radius (radius_mono_approx (radius_sharpLaurent J hr₀) (le_max_left _ _))]
  have ha₁ : a 1=a₁ := by
    dsimp [a]
    rw [h₁,trunc_eq_of_radius (radius_mono_approx hr₁ (le_max_left _ _))]
  have hv₁ : v 1=sharpLaurent J a₁ := by dsimp [v]; rw [h₁]
  have hb₁ : b 1=sharpLaurent J a₁ := by
    dsimp [b]
    rw [hv₁,trunc_eq_of_radius (radius_mono_approx (radius_sharpLaurent J hr₁) (le_max_left _ _))]
  have hAdj₀ (z) : b z=sharpLaurent J (a z) := trunc_sharpLaurent J R (u z)
  have hAdj (z : I) (k : ℤ) : star (coeff (a z) (-k))*J=J*coeff (b z) k := by
    rw [hAdj₀,sharpLaurent_coeff]
    calc
      _ = (J*J)*star (coeff (a z) (-k))*J := by rw [hJJ,one_mul]
      _ = _ := by noncomm_ring
  have hAdj' (z : I) (k : ℤ) : star (coeff (b z) (-k))*J=J*coeff (a z) k := by
    have h := hAdj z (-k)
    rw [neg_neg] at h
    rw [show coeff (b z) (-k)=J*star (coeff (a z) k)*J by rw [hAdj₀,sharpLaurent_coeff,neg_neg],
      star_mul,star_mul,star_star,hJ]
    calc
      _ = J*coeff (a z) k*(J*J) := by noncomm_ring
      _ = _ := by rw [hJJ,mul_one]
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
  let m := 4*R+1
  have hm : 4*R ≤ m := by dsimp [m]; omega
  let F (z : I) := HermitianFormData.projectionForm (correctedColumn m (a z) (b z))
    (Cut.signedPairing (diag m J))
    (correctedColumn_idem hm (radius_trunc R (u z)) (radius_trunc R (v z)) hM hOne hε
      (haM z) (hbM z) (hab z) (hba z) hsmall)
    (Cut.signedPairing_star _ (diag_star m J hJ)) (Cut.signedPairing_sq _ (diag_sq m J hJJ))
    (correctedColumn_orthogonal m (a z) (b z) J hJ (hAdj z) (hAdj' z))
  have heq : Witt.ofData (F 0)=Witt.ofData (F 1) :=
    correctedColumn_class_constant a b ha hb hm (fun z => radius_trunc R (u z))
      (fun z => radius_trunc R (v z)) hM hOne hε haM hbM hab hba hsmall J hJ hJJ hAdj hAdj' 0 1
  have hF₀ : (F 0).projection=correctedColumn m a₀ (sharpLaurent J a₀) := by
    change correctedColumn m (a 0) (b 0)=_
    rw [ha₀,hb₀]
  have hF₁ : (F 1).projection=correctedColumn m a₁ (sharpLaurent J a₁) := by
    change correctedColumn m (a 1) (b 1)=_
    rw [ha₁,hb₁]
  refine ⟨m,by dsimp [m]; omega,F 0,F 1,hF₀,hF₁,?_,?_,?_,?_,heq⟩
  · change Cut.signedPairing (diag m J)*(F 0).projection=_
    rw [hF₀]
  · change Cut.signedPairing (diag m J)*(F 1).projection=_
    rw [hF₁]
  · change (F 0).projection*Cut.signedPairing (diag m J)=_
    rw [hF₀]
  · change (F 1).projection*Cut.signedPairing (diag m J)=_
    rw [hF₁]

theorem exists_truncatedIndex_eq_of_unitaryLaurent_path (J : A) (hJ : star J=J) (hJJ : J*J=1)
    (u : I → Laurent A) (hu : Continuous u)
    (hL : ∀ z,sharpLaurent J (u z)*u z=1)
    (hR : ∀ z,u z*sharpLaurent J (u z)=1)
    (r₀ : ℕ) :
    ∃ R m : ℕ, r₀ ≤ R ∧ 4*R ≤ m ∧ 0 < m ∧ ∃ F₀ F₁ : HermitianFormData (Matrix (Fin m) (Fin m) A) (Fin 3),
      F₀.projection=correctedColumn m (Ell1.trunc (radiusFinset R) (u 0)) (Ell1.trunc (radiusFinset R) (sharpLaurent J (u 0))) ∧
      F₁.projection=correctedColumn m (Ell1.trunc (radiusFinset R) (u 1)) (Ell1.trunc (radiusFinset R) (sharpLaurent J (u 1))) ∧
      F₀.gram=Cut.signedPairing (diag m J)*correctedColumn m (Ell1.trunc (radiusFinset R) (u 0)) (Ell1.trunc (radiusFinset R) (sharpLaurent J (u 0))) ∧
      F₁.gram=Cut.signedPairing (diag m J)*correctedColumn m (Ell1.trunc (radiusFinset R) (u 1)) (Ell1.trunc (radiusFinset R) (sharpLaurent J (u 1))) ∧
      F₀.inverse=correctedColumn m (Ell1.trunc (radiusFinset R) (u 0)) (Ell1.trunc (radiusFinset R) (sharpLaurent J (u 0)))*Cut.signedPairing (diag m J) ∧
      F₁.inverse=correctedColumn m (Ell1.trunc (radiusFinset R) (u 1)) (Ell1.trunc (radiusFinset R) (sharpLaurent J (u 1)))*Cut.signedPairing (diag m J) ∧
      Witt.ofData F₀=Witt.ofData F₁ := by
  let v := fun z : I => sharpLaurent J (u z)
  have hv : Continuous v := (continuous_sharpLaurent J).comp hu
  obtain ⟨Nu,hNu⟩ := (isCompact_range hu).isBounded.exists_norm_le
  obtain ⟨Nv,hNv⟩ := (isCompact_range hv).isBounded.exists_norm_le
  let M := max (max 1 ‖(1:A)‖) (max Nu Nv)
  have hM : 0 ≤ M := zero_le_one.trans ((le_max_left _ _).trans (le_max_left _ _))
  have hM₁ : 1 ≤ M := (le_max_left _ _).trans (le_max_left _ _)
  have hOne : ‖(1:A)‖ ≤ M := (le_max_right _ _).trans (le_max_left _ _)
  have huM (z) : ‖u z‖ ≤ M := (hNu _ ⟨z,rfl⟩).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hvM (z) : ‖v z‖ ≤ M := (hNv _ ⟨z,rfl⟩).trans ((le_max_right _ _).trans (le_max_right _ _))
  let η := 1/(8*(M+1)*(indexErrorConstant M+1))
  have hF : 0 ≤ indexErrorConstant M := by unfold indexErrorConstant; positivity
  have hη : 0 < η := by positivity
  obtain ⟨r,htruncu⟩ := exists_radius_trunc_uniform hu hη
  obtain ⟨s,htruncv⟩ := exists_radius_trunc_uniform hv hη
  let R := max r₀ (max r s)
  let a := fun z => Ell1.trunc (radiusFinset R) (u z)
  let b := fun z => Ell1.trunc (radiusFinset R) (v z)
  have ha : Continuous a := (Ell1.continuous_trunc _).comp hu
  have hb : Continuous b := (Ell1.continuous_trunc _).comp hv
  have haM (z) : ‖a z‖ ≤ M := (Ell1.norm_trunc_le _ _).trans (huM z)
  have hbM (z) : ‖b z‖ ≤ M := (Ell1.norm_trunc_le _ _).trans (hvM z)
  have haη (z) : ‖a z-u z‖ ≤ η := by
    rw [norm_sub_rev]
    exact (htruncu R ((le_max_left _ _).trans (le_max_right _ _)) z).le
  have hbη (z) : ‖b z-v z‖ ≤ η := by
    rw [norm_sub_rev]
    exact (htruncv R ((le_max_right _ _).trans (le_max_right _ _)) z).le
  have hAdj₀ (z) : b z=sharpLaurent J (a z) := trunc_sharpLaurent J R (u z)
  have hAdj (z : I) (k : ℤ) : star (coeff (a z) (-k))*J=J*coeff (b z) k := by
    rw [hAdj₀,sharpLaurent_coeff]
    calc
      _ = (J*J)*star (coeff (a z) (-k))*J := by rw [hJJ,one_mul]
      _ = _ := by noncomm_ring
  have hAdj' (z : I) (k : ℤ) : star (coeff (b z) (-k))*J=J*coeff (a z) k := by
    have h := hAdj z (-k)
    rw [neg_neg] at h
    rw [show coeff (b z) (-k)=J*star (coeff (a z) k)*J by rw [hAdj₀,sharpLaurent_coeff,neg_neg],
      star_mul,star_mul,star_star,hJ]
    calc
      _ = J*coeff (a z) k*(J*J) := by noncomm_ring
      _ = _ := by rw [hJJ,mul_one]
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
  let m := 4*R+1
  have hm : 4*R ≤ m := by dsimp [m]; omega
  let F (z : I) := HermitianFormData.projectionForm (correctedColumn m (a z) (b z))
    (Cut.signedPairing (diag m J))
    (correctedColumn_idem hm (radius_trunc R (u z)) (radius_trunc R (v z)) hM hOne hε
      (haM z) (hbM z) (hab z) (hba z) hsmall)
    (Cut.signedPairing_star _ (diag_star m J hJ)) (Cut.signedPairing_sq _ (diag_sq m J hJJ))
    (correctedColumn_orthogonal m (a z) (b z) J hJ (hAdj z) (hAdj' z))
  have heq : Witt.ofData (F 0)=Witt.ofData (F 1) :=
    correctedColumn_class_constant a b ha hb hm (fun z => radius_trunc R (u z))
      (fun z => radius_trunc R (v z)) hM hOne hε haM hbM hab hba hsmall J hJ hJJ hAdj hAdj' 0 1
  exact ⟨R,m,le_max_left _ _,hm,by dsimp [m]; omega,F 0,F 1,rfl,rfl,rfl,rfl,rfl,rfl,heq⟩

end Novikov.BottIndex
