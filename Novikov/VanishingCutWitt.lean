module

public import Novikov.VanishingCutForm
public import Novikov.VanishingProjectionScalar
public import Novikov.BottIterationNaturality

@[expose] public section

noncomputable section

open Bost WithLp Matrix
open scoped Classical Matrix TensorProduct Pointwise

namespace Novikov.Cut

variable {G A ι : Type*} [Group G] [Fintype ι] [DecidableEq ι]
  [NonUnitalCStarAlgebra A]
  {α : IsometricAction ℂ G A} [α.PreservesStar]
  {m : ℕ} {z : ι→EFin G} {J : Matrix ι ι (CutAlgebra α)}

abbrev cutScalarCoefficient := sectionScalarCoefficient α

abbrev cutScalarCoefficientMap : C(Fin m→Sphere,CutAlgebra α) →⋆ₙ+* C(Fin m→Sphere,CutAlgebra α) :=
  sectionScalarCoefficientMap α

theorem continuous_cutScalarCoefficient : Continuous (cutScalarCoefficient (α := α)) :=
  continuous_sectionScalarCoefficient α

omit [Fintype ι] [DecidableEq ι] in
theorem indexCopies_nonempty [Nonempty ι] : ∀ n : ℕ, Nonempty (IndexCopies ι n)
  | 0 => inferInstanceAs (Nonempty ι)
  | n+1 => ⟨(0,Classical.choice (indexCopies_nonempty n))⟩

set_option backward.isDefEq.respectTransparency false in
theorem cutClass_eq_scalar_of_vanishing (a : CutProjectionData α ι m z J) (hJ : Isolated z Set.univ J)
    (hJstar : Jᴴ=J) (hJJ : J*J=1)
    (h : Subsingleton (ReducedRationalWitt (matchingSectionIdeal α
      (cutLabels (fun i : IndexCopies ι m => z (original m i))) (cutZeroSet m)))) :
    (1 : ℚ) ⊗ₜ[ℤ] Witt.ofData a.form =
      (1 : ℚ) ⊗ₜ[ℤ] Witt.ofData (a.form.map cutScalarCoefficientMap) := by
  rcases isEmpty_or_nonempty ι with hι|hι
  · let : IsEmpty ι := hι
    let : IsEmpty (IndexCopies ι m) := ⟨fun i => isEmptyElim (original m i)⟩
    have ha : a.form=HermitianFormData.zeroForm (R := C(Fin m→Sphere,CutAlgebra α)) (IndexCopies ι m) := by
      apply HermitianFormData.ext' <;> ext i j <;> exact isEmptyElim i
    have hb : a.form.map cutScalarCoefficientMap=HermitianFormData.zeroForm (R := C(Fin m→Sphere,CutAlgebra α)) (IndexCopies ι m) := by
      apply HermitianFormData.ext' <;> ext i j <;> exact isEmptyElim i
    rw [hb,ha]
  · let : Nonempty ι := hι
    let : Nonempty (IndexCopies ι m) := indexCopies_nonempty m
    have he := matchingProjectionClass_eq_scalar_of_vanishing α
      (cutLabels (fun i : IndexCopies ι m => z (original m i))) (cutZeroSet m)
      a.form.projection a.pairing (cutProjectionSection_mem a) (cutPairingSection_mem a hJ)
      a.form.projection_sq (cutPairing_star a hJstar) (cutPairing_sq a hJJ) a.orthogonal h
    have ha : a.form=HermitianFormData.projectionForm a.form.projection a.pairing
        a.form.projection_sq (cutPairing_star a hJstar) (cutPairing_sq a hJJ) a.orthogonal :=
      LTheory.data_eq_of_proj_gram rfl a.idem_form
    simpa only [← ha] using he

theorem cutClass_beta_scalar_of_vanishing (a : CutProjectionData α ι m z J) (hJ : Isolated z Set.univ J)
    (hJstar : Jᴴ=J) (hJJ : J*J=1) {δ : ℝ} (hδ : 0<δ) (b : Witt (CutAlgebra α))
    (hclass : (1 : ℚ) ⊗ₜ[ℤ] fullyReduced m (Witt.ofData a.form) =
      (1 : ℚ) ⊗ₜ[ℤ] betaIteration hδ m b)
    (h : Subsingleton (ReducedRationalWitt (matchingSectionIdeal α
      (cutLabels (fun i : IndexCopies ι m => z (original m i))) (cutZeroSet m)))) :
    (1 : ℚ) ⊗ₜ[ℤ] betaIteration hδ m
      (b-Witt.map (NonUnitalStarRingHom.ofClass (cutScalarCoefficient (α := α))) b)=0 := by
  let f : RationalWitt C(Fin m→Sphere,CutAlgebra α) →ₗ[ℤ] RationalWitt C(Fin m→Sphere,CutAlgebra α) :=
    TensorProduct.map (LinearMap.id : ℚ →ₗ[ℤ] ℚ) (fullyReduced m).toIntLinearMap
  have he := congrArg f (cutClass_eq_scalar_of_vanishing a hJ hJstar hJJ h)
  change (1 : ℚ) ⊗ₜ[ℤ] fullyReduced m (Witt.ofData a.form) =
    (1 : ℚ) ⊗ₜ[ℤ] fullyReduced m (Witt.ofData (a.form.map cutScalarCoefficientMap)) at he
  rw [← Witt.map_ofData] at he
  let g := NonUnitalStarRingHom.ofClass (cutScalarCoefficient (α := α))
  let hg : Continuous g := continuous_cutScalarCoefficient
  change (1 : ℚ) ⊗ₜ[ℤ] fullyReduced m (Witt.ofData a.form) =
    (1 : ℚ) ⊗ₜ[ℤ] fullyReduced m (Witt.map
      (BottPeriodicity.functionStarMap (Sigma m) g hg) (Witt.ofData a.form)) at he
  have hn := congrArg (RationalWitt.map (BottPeriodicity.functionStarMap (Fin m→Sphere) g hg)) hclass
  simp only [RationalWitt.map_tmul] at hn
  rw [betaIteration_natural m g hg (fun c x => map_smul (cutScalarCoefficient (α := α)) c x) hδ] at hn
  rw [← fullyReduced_natural m g hg (Witt.ofData a.form),hclass,hn] at he
  change (1 : ℚ) ⊗ₜ[ℤ] betaIteration hδ m (b-Witt.map g b)=0
  rw [map_sub,TensorProduct.tmul_sub,he,sub_self]

end Novikov.Cut
