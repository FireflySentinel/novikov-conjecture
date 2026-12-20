module

public import Novikov.MetabolicIntersection
public import Novikov.ScalarProjectiveLCoefficients
public import Novikov.ReducedProjectiveLPeriodicity
public import Mathlib.LinearAlgebra.TensorProduct.RightExactness

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits Matrix LinearMap
open scoped Classical Matrix TensorProduct nonZeroDivisors

namespace Novikov

section RationalWittGroup

variable {ι : Type} [Fintype ι]

theorem rationalForm_halfIsotropic_zero [DecidableEq ι] (a : HermitianFormData ℚ ι) (ha : a.projection = 1)
    (h : HasHalfRankIsotropicSubspace a) : Witt.ofData a = 0 := by
  obtain ⟨L,hL,hiso⟩ := h
  let B := Matrix.toBilin' a.gram
  have hi : a.inverse * a.gram = 1 := a.inverse_gram.trans ha
  have hj : a.gram * a.inverse = 1 := by simpa [ha] using a.gram_inverse
  have hd : a.gram.det ≠ 0 := by
    have hd' : a.gram.det * a.inverse.det = 1 := by rw [←Matrix.det_mul,hj,Matrix.det_one]
    exact fun e => by rw [e,zero_mul] at hd'; exact zero_ne_one hd'
  have hB : B.Nondegenerate := LinearMap.BilinForm.nondegenerate_toBilin'_of_det_ne_zero' a.gram hd
  have hS : B.IsSymm := Matrix.isSymm_toBilin'_iff_isSymm.mpr (by
    change a.gramᵀ = a.gram
    rw [←conjTranspose_eq_transpose_of_trivial]
    exact a.gram_selfAdjoint)
  have hLL : L ≤ B.orthogonal L := by
    intro y hy
    apply LinearMap.BilinForm.mem_orthogonal_iff.mpr
    intro x hx
    change Matrix.toBilin' a.gram x y=0
    rw [Matrix.toBilin'_apply']
    exact hiso x hx y hy
  have hO : B.orthogonal L=L := by
    symm
    apply Submodule.eq_of_le_of_finrank_le hLL
    rw [LinearMap.BilinForm.finrank_orthogonal hB,Module.finrank_fintype_fun_eq_card]
    omega
  let b := hermitianDataOfBilinForm B (Pi.basisFun ℚ ι) hB hS
  have hbb := hermitianDataOfBilinForm_metabolic B (Pi.basisFun ℚ ι) hB hS L hO
  have hb : b.gram=a.gram := by
    change LinearMap.BilinForm.toMatrix (Pi.basisFun ℚ ι) (Matrix.toBilin' a.gram)=a.gram
    rw [←Matrix.toBilin_basisFun,LinearMap.BilinForm.toMatrix_toBilin]
  have hbi : a.gram*b.inverse=1 := by
    rw [←hb]
    exact b.gram_inverse.trans (by change (1 : Matrix ι ι ℚ)ᴴ=1; simp)
  have hEq : a=b := by
    apply HermitianFormData.ext' ha hb.symm
    calc
      a.inverse = a.inverse*(a.gram*b.inverse) := by rw [hbi,mul_one]
      _ = b.inverse := by rw [←Matrix.mul_assoc,hi,one_mul]
  rw [hEq]
  exact hbb

theorem rationalForm_negative_class (a : HermitianFormData ℚ ι) : Witt.ofData a.negative = - Witt.ofData a := by
  obtain ⟨n,b,hb,⟨f⟩⟩ := form_isometry_free_range a
  let g : a.negative.Isometry b.negative :=
    { forward := f.forward
      backward := f.backward
      forward_corner := f.forward_corner
      backward_corner := f.backward_corner
      backward_forward := f.backward_forward
      forward_backward := f.forward_backward
      preserves_gram := by
        change f.forwardᴴ * (-b.gram) * f.forward = -a.gram
        rw [Matrix.mul_neg,Matrix.neg_mul,f.preserves_gram] }
  rw [Witt.ofData_isometry _ _ g,Witt.ofData_isometry _ _ f]
  have hb' : (b.orthogonalSum b.negative).projection = 1 := by
    simp [HermitianFormData.orthogonalSum,HermitianFormData.negative,hb,fromBlocks_one]
  let u : (Fin n → ℚ) →ₗ[ℚ] ((Fin n ⊕ Fin n) → ℚ) :=
    { toFun := fun v => Sum.elim v v
      map_add' := by intro x y; ext i; cases i <;> rfl
      map_smul' := by intro r x; ext i; cases i <;> rfl }
  have hu : Function.Injective u := by
    intro x y h
    funext i
    exact congrFun h (Sum.inl i)
  have hW : 2 * Module.finrank ℚ (LinearMap.range u) = Fintype.card (Fin n ⊕ Fin n) := by
    rw [←(LinearEquiv.ofInjective u hu).finrank_eq,Module.finrank_fintype_fun_eq_card,Fintype.card_sum]
    omega
  have hiso : HasHalfRankIsotropicSubspace (b.orthogonalSum b.negative) := by
    refine ⟨LinearMap.range u,hW,?_⟩
    intro x hx y hy
    obtain ⟨x',rfl⟩ := hx
    obtain ⟨y',rfl⟩ := hy
    change u x' ⬝ᵥ (fromBlocks b.gram 0 0 (-b.gram)) *ᵥ u y' = 0
    simp [dotProduct,Matrix.fromBlocks_mulVec,u,Fintype.sum_sum_type,Matrix.neg_mulVec]
  have hzero := rationalForm_halfIsotropic_zero (b.orthogonalSum b.negative) hb' hiso
  rw [Witt.ofData_sum] at hzero
  exact eq_neg_iff_add_eq_zero.mpr ((add_comm _ _).trans hzero)

theorem rationalWitt_exists_form (x : Witt ℚ) : ∃ a : HermitianForm ℚ, Witt.of a = x := by
  obtain ⟨z,rfl⟩ := QuotientAddGroup.mk'_surjective (HermitianForm.relations ℚ) x
  let q := QuotientAddGroup.mk' (HermitianForm.relations ℚ)
  change ∃ a : HermitianForm ℚ, Witt.of a = q z
  induction z using FreeAbelianGroup.induction_on with
  | zero => exact ⟨(HermitianFormData.zeroForm (R := ℚ) (Fin 0)).toFin, by rw [map_zero]; exact Witt.ofData_zeroForm⟩
  | of a => exact ⟨a,rfl⟩
  | neg a ha =>
    obtain ⟨b,hb⟩ := ha
    refine ⟨b.data.negative.toFin,?_⟩
    change Witt.ofData b.data.negative = q (-FreeAbelianGroup.of a)
    rw [rationalForm_negative_class,Witt.ofData_fin,hb,map_neg]
  | add x y hx hy =>
    obtain ⟨a,ha⟩ := hx
    obtain ⟨b,hb⟩ := hy
    refine ⟨(a.data.orthogonalSum b.data).toFin,?_⟩
    change Witt.ofData (a.data.orthogonalSum b.data) = q (x+y)
    rw [Witt.ofData_sum,Witt.ofData_fin,Witt.ofData_fin,ha,hb,map_add]

theorem rationalForm_four_torsion (a : HermitianFormData ℚ ι)
    (h : complexWittSignature (Witt.map rationalComplexStarHom (Witt.ofData a)) = 0) :
    4 • Witt.ofData a = 0 := by
  obtain ⟨n,b,hb,⟨f⟩⟩ := form_isometry_free_range a
  rw [Witt.ofData_isometry _ _ f] at h ⊢
  have hs : complexFormSignature (b.map rationalComplexStarHom) = 0 := by
    rw [←complexWittSignature_ofData,←Witt.map_ofData]
    exact h
  have hL := rationalFourCopies_halfIsotropic b hb hs
  have hz := rationalForm_halfIsotropic_zero _ (indexedForm_projection_one (fun _ : Fin 4 => hb)) hL
  exact (fourCopies_class b).symm.trans hz

theorem rationalWitt_four_torsion (x : Witt ℚ) (h : complexWittSignature (Witt.map rationalComplexStarHom x) = 0) :
    4 • x = 0 := by
  obtain ⟨a,ha⟩ := rationalWitt_exists_form x
  rw [←ha,←Witt.ofData_fin] at h ⊢
  exact rationalForm_four_torsion a.data h

theorem rationalWittRational_to_complex_injective :
    Function.Injective (RationalWitt.map rationalComplexStarHom) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  let f : Witt ℚ →ₗ[ℤ] RationalWitt ℚ := TensorProduct.mk ℤ ℚ (Witt ℚ) 1
  let : IsLocalizedModule ℤ⁰ f := IsLocalization.tensorProduct_isLocalizedModule ℤ⁰ ℚ
  obtain ⟨⟨y,m⟩,h⟩ := IsLocalizedModule.surj (S := ℤ⁰) (f := f) x
  have h' : m.val • x = (1 : ℚ) ⊗ₜ[ℤ] y := h
  have hm : (m.val : ℚ) ≠ 0 := by exact_mod_cast (mem_nonZeroDivisors_iff_ne_zero.mp m.2)
  have hy : (1 : ℚ) ⊗ₜ[ℤ] Witt.map rationalComplexStarHom y = 0 := by
    rw [←RationalWitt.map_tmul,←h',map_smul,hx,smul_zero]
  have hz := congrArg rationalComplexWittEquivRat hy
  have hsig : complexWittSignature (Witt.map rationalComplexStarHom y) = 0 := by
    change (complexWittSignature (Witt.map rationalComplexStarHom y) : ℤ) • (1 : ℚ) = 0 at hz
    rw [←Int.cast_smul_eq_zsmul ℚ,smul_eq_mul,mul_one] at hz
    exact_mod_cast hz
  have ht : (4 : ℤ) • y = 0 := rationalWitt_four_torsion y hsig
  have hty : (4 : ℤ) • ((1 : ℚ) ⊗ₜ[ℤ] y) = 0 := by
    rw [←TensorProduct.tmul_smul,ht,TensorProduct.tmul_zero]
  have hy0 : (1 : ℚ) ⊗ₜ[ℤ] y = 0 := by
    rw [←Int.cast_smul_eq_zsmul ℚ] at hty
    exact (smul_eq_zero.mp hty).resolve_left (by norm_num)
  have hx0 : m.val • x = 0 := h'.trans hy0
  rw [←Int.cast_smul_eq_zsmul ℚ] at hx0
  exact (smul_eq_zero.mp hx0).resolve_left hm

theorem rationalWittRational_to_complex_surjective :
    Function.Surjective (RationalWitt.map rationalComplexStarHom) := by
  intro x
  obtain ⟨y,hy⟩ := integralRationalWitt_to_complex_surjective x
  refine ⟨RationalWitt.map integralRationalStarHom y,?_⟩
  rw [←LinearMap.comp_apply,←RationalWitt.map_comp]
  exact hy

end RationalWittGroup

open AdditiveAdjoint

local instance rationalMatrixLinear : CategoryTheory.Linear ℚ (Mat_ (SingleObj ℚ)) where
  homModule X Y := inferInstanceAs (Module ℚ (∀ _ : X.ι, ∀ _ : Y.ι, ℚ))
  smul_comp X Y Z c f g := by
    let a : X.ι → Y.ι → ℚ := f
    let b : Y.ι → Z.ι → ℚ := g
    apply Mat_.hom_ext
    intro i j
    change (∑ k : Y.ι, b k j*(c • a i k))=c • ∑ k : Y.ι, b k j*a i k
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl (fun k _=>mul_smul_comm c (b k j) (a i k))
  comp_smul X Y Z f c g := by
    let a : X.ι → Y.ι → ℚ := f
    let b : Y.ι → Z.ι → ℚ := g
    apply Mat_.hom_ext
    intro i j
    change (∑ k : Y.ι, (c • b k j)*a i k)=c • ∑ k : Y.ι, b k j*a i k
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl (fun k _=>smul_mul_assoc c (b k j) (a i k))

theorem rationalMatrixUniqueHalf : ProjectiveHomUniqueHalf (C:=Mat_ (SingleObj ℚ)) := by
  intro P Q
  constructor
  · intro f g he
    have hh : f.f+f.f=g.f+g.f := congrArg Karoubi.Hom.f he
    have h (a : P.X ⟶ Q.X) : (1/2:ℚ) • (a+a)=a := by rw [←two_smul ℚ,smul_smul]; norm_num
    apply Karoubi.hom_ext
    exact (h f.f).symm.trans ((congrArg (fun a=> (1/2:ℚ) • a) hh).trans (h g.f))
  · intro f
    let h : P.X ⟶ Q.X := (1/2:ℚ) • f.f
    have hh : P.p ≫ h ≫ Q.p=h := by
      change P.p ≫ ((1/2:ℚ) • f.f) ≫ Q.p=(1/2:ℚ) • f.f
      rw [CategoryTheory.Linear.smul_comp,CategoryTheory.Linear.comp_smul,f.comm]
    refine ⟨⟨h,hh⟩,?_⟩
    apply Karoubi.hom_ext
    change (1/2:ℚ) • f.f+(1/2:ℚ) • f.f=f.f
    rw [←add_smul]
    norm_num

theorem rationalWittToSymmetricL_surjective : Function.Surjective (wittToSymmetricL (R := ℚ)) := by
  let d := (singleObjAdjointData ℚ).matrixAdjointData
  let H := rationalMatrixUniqueHalf
  apply wittToSymmetricL_surjective_of_generators
  intro p
  let r := d.strictifyPoincareComplex H p
  obtain ⟨q,hq,hrq⟩ := d.projectiveSurgery_nonpositive r
    (d.strictifyPoincareComplex_transpose H p) (d.strictifyPoincareComplex_higher H p)
  obtain ⟨x,hx⟩ := wittToSymmetricL_represents_nonpositive q hq
  exact ⟨x,hx.trans ((d.strictifyPoincareComplex_class H p).trans hrq).symm⟩

theorem rationalRationalWittToSymmetricL_surjective :
    Function.Surjective (rationalWittToSymmetricL ℚ) := by
  exact TensorProduct.map_surjective (g := LinearMap.id (R:=ℤ) (M:=ℚ))
    (fun z => ⟨z,rfl⟩) rationalWittToSymmetricL_surjective

theorem scalarRationalComplexification_star (a : ℚ) :
    Rat.castHom ℂ (star a) = star (Rat.castHom ℂ a) := by simp

def rationalScalarComplexificationL (n : ℤ) :
    rationalProjectiveRingL ℚ n →ₗ[ℤ] rationalProjectiveRingL ℂ n :=
  rationalProjectiveRingLMap (Rat.castHom ℂ) scalarRationalComplexification_star n

theorem rationalScalarComplexificationL_zero_injective :
    Function.Injective (rationalScalarComplexificationL 0) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨y,rfl⟩ := rationalRationalWittToSymmetricL_surjective x
  have h := DFunLike.congr_fun (rationalWittToSymmetricL_natural (Rat.castHom ℂ) scalarRationalComplexification_star) y
  change rationalScalarComplexificationL 0 (rationalWittToSymmetricL ℚ y) =
    rationalWittSymmetricLEquiv ℂ (RationalWitt.map rationalComplexStarHom y) at h
  rw [hx] at h
  have hzero : RationalWitt.map rationalComplexStarHom y = 0 := (rationalWittSymmetricLEquiv ℂ).injective
    (h.symm.trans (map_zero _).symm)
  have hy : y=0 := rationalWittRational_to_complex_injective (hzero.trans (map_zero _).symm)
  rw [hy,map_zero]

theorem rationalScalarComplexificationL_four_injective (n : ℤ) :
    Function.Injective (rationalScalarComplexificationL n) ↔
      Function.Injective (rationalScalarComplexificationL (n+4)) := by
  let a := rationalRingLPeriodicity ℚ n
  let b := rationalRingLPeriodicity ℂ n
  have h (x : rationalProjectiveRingL ℚ n) :
      rationalScalarComplexificationL (n+4) (a x)= b (rationalScalarComplexificationL n x) :=
    DFunLike.congr_fun (rationalRingLPeriodicity_natural (Rat.castHom ℂ) scalarRationalComplexification_star n) x
  constructor
  · intro hf x y hxy
    obtain ⟨x',rfl⟩ := a.surjective x
    obtain ⟨y',rfl⟩ := a.surjective y
    rw [h,h] at hxy
    exact congrArg a (hf (b.injective hxy))
  · intro hf x y hxy
    apply a.injective
    apply hf
    rw [h,h,hxy]

theorem rationalScalarComplexificationL_divisible_four_injective (k : ℤ) :
    Function.Injective (rationalScalarComplexificationL (4*k)) := by
  induction k using Int.induction_on with
  | zero => simpa using rationalScalarComplexificationL_zero_injective
  | succ n ih =>
    rw [show 4*((n:ℤ)+1)=4*n+4 by ring]
    exact (rationalScalarComplexificationL_four_injective _).mp ih
  | pred n ih =>
    have e : 4*(-(n:ℤ)-1)+4=4*(-(n:ℤ)) := by ring
    apply (rationalScalarComplexificationL_four_injective _).mpr
    rwa [e]

theorem rationalScalarComplexificationL_zero_surjective :
    Function.Surjective (rationalScalarComplexificationL 0) := by
  intro x
  let y := (rationalWittSymmetricLEquiv ℂ).symm x
  obtain ⟨z,hz⟩ := rationalWittRational_to_complex_surjective y
  refine ⟨rationalWittToSymmetricL ℚ z,?_⟩
  have h := DFunLike.congr_fun (rationalWittToSymmetricL_natural (Rat.castHom ℂ) scalarRationalComplexification_star) z
  change rationalScalarComplexificationL 0 (rationalWittToSymmetricL ℚ z) =
    rationalWittSymmetricLEquiv ℂ (RationalWitt.map rationalComplexStarHom z) at h
  rw [h,hz]
  exact (rationalWittSymmetricLEquiv ℂ).apply_symm_apply x

theorem rationalScalarComplexificationL_four_surjective (n : ℤ) :
    Function.Surjective (rationalScalarComplexificationL n) ↔
      Function.Surjective (rationalScalarComplexificationL (n+4)) := by
  let a := rationalRingLPeriodicity ℚ n
  let b := rationalRingLPeriodicity ℂ n
  have h (x : rationalProjectiveRingL ℚ n) :
      rationalScalarComplexificationL (n+4) (a x)= b (rationalScalarComplexificationL n x) :=
    DFunLike.congr_fun (rationalRingLPeriodicity_natural (Rat.castHom ℂ) scalarRationalComplexification_star n) x
  constructor
  · intro hf x
    obtain ⟨x',rfl⟩ := b.surjective x
    obtain ⟨y,hy⟩ := hf x'
    exact ⟨a y,(h y).trans (congrArg b hy)⟩
  · intro hf x
    obtain ⟨y',hy'⟩ := hf (b x)
    obtain ⟨y,rfl⟩ := a.surjective y'
    exact ⟨y,b.injective ((h y).symm.trans hy')⟩

theorem rationalScalarComplexificationL_divisible_four_surjective (k : ℤ) :
    Function.Surjective (rationalScalarComplexificationL (4*k)) := by
  induction k using Int.induction_on with
  | zero => simpa using rationalScalarComplexificationL_zero_surjective
  | succ n ih =>
    rw [show 4*((n:ℤ)+1)=4*n+4 by ring]
    exact (rationalScalarComplexificationL_four_surjective _).mp ih
  | pred n ih =>
    have e : 4*(-(n:ℤ)-1)+4=4*(-(n:ℤ)) := by ring
    apply (rationalScalarComplexificationL_four_surjective _).mpr
    rwa [e]

def rationalScalarProjectiveLFourEquiv (k : ℤ) :
    rationalProjectiveRingL ℚ (4*k) ≃ₗ[ℤ] ℚ :=
  (LinearEquiv.ofBijective (rationalScalarComplexificationL (4*k))
    ⟨rationalScalarComplexificationL_divisible_four_injective k,
      rationalScalarComplexificationL_divisible_four_surjective k⟩).trans
    ((linearPeriodicityTransport (rationalProjectiveRingL ℂ) (show 4*k=2*(2*k) by ring)).trans
      (rationalScalarProjectiveLEvenEquiv (2*k)))

end Novikov
