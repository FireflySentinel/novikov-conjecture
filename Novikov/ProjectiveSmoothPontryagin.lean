module

public import Novikov.GaussMapClasses
public import Novikov.ComplexProjectivePontryagin
public import Novikov.LinearClassifying

@[expose] public section

noncomputable section

namespace Novikov

open CategoryTheory Opposite Matrix Set HomologicalComplex PontryaginDef
open scoped Simplicial Manifold ContDiff ComplexConjugate Topology

attribute [local instance] ClosedOrientedManifold.charts

namespace ProjectiveFrame

theorem projector_mul {q d : ℕ} {F : Matrix (Fin q) (Fin d) ℝ} {T : Matrix (Fin d) (Fin d) ℝ}
    (hT : T.det ≠ 0) :
    (F * T) * leftInverse (F * T) = F * leftInverse F := by
  have hT' : IsUnit T.det := isUnit_iff_ne_zero.mpr hT
  have hTt : IsUnit T.transpose.det := by rwa [det_transpose]
  have e : (F * T).transpose * (F * T) = T.transpose * (F.transpose * F) * T := by
    rw [transpose_mul]
    simp only [Matrix.mul_assoc]
  have h : leftInverse (F * T) = T⁻¹ * leftInverse F := by
    rw [leftInverse,leftInverse,e,Matrix.mul_inv_rev,Matrix.mul_inv_rev,transpose_mul]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (T.transpose)⁻¹ T.transpose,nonsing_inv_mul _ hTt,Matrix.one_mul]
  rw [h,Matrix.mul_assoc,← Matrix.mul_assoc T,mul_nonsing_inv _ hT',Matrix.one_mul]

theorem det_ne_zero_of_injective {d : ℕ} (T : Matrix (Fin d) (Fin d) ℝ)
    (h : ∀ v, T *ᵥ v = 0 → v = 0) : T.det ≠ 0 := by
  intro h0
  obtain ⟨v,hv,hv0⟩ := exists_mulVec_eq_zero_iff.mpr h0
  exact hv (h v hv0)

def realify (m : ℕ) : (Fin m → ℂ) ≃ₗ[ℝ] Fiber (2*m) :=
  { (complexTorusRealHomeomorph m).toEquiv with
    map_add' := fun v w => by
      funext k
      change complexTorusRealCoordinates (v+w) k =
        complexTorusRealCoordinates v k + complexTorusRealCoordinates w k
      simp only [complexTorusRealCoordinates,Pi.add_apply,Complex.add_re,Complex.add_im]
      split_ifs <;> rfl
    map_smul' := fun a v => by
      funext k
      change complexTorusRealCoordinates (a • v) k = a * complexTorusRealCoordinates v k
      simp only [complexTorusRealCoordinates,Pi.smul_apply,Complex.real_smul,Complex.mul_re,
        Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,add_zero]
      split_ifs <;> rfl }

theorem realify_apply (m : ℕ) (v : Fin m → ℂ) : realify m v = complexTorusRealHomeomorph m v :=
  rfl

theorem realify_symm_apply (m : ℕ) (v : Fiber (2*m)) :
    (realify m).symm v = (complexTorusRealHomeomorph m).symm v :=
  rfl

variable {n : ℕ}

abbrev Ambient (n : ℕ) := Matrix (Fin (n+1)) (Fin (n+1)) ℂ

abbrev ambientDim (n : ℕ) : ℕ := Module.finrank ℝ (Ambient n)

def ambient (n : ℕ) : Ambient n ≃ₗ[ℝ] (Fin (ambientDim n) → ℝ) :=
  (Module.finBasis ℝ (Ambient n)).equivFun

def normSum (u : Fin (n+1) → ℂ) : ℝ := ∑ k, Complex.normSq (u k)

theorem normSum_dotProduct (u : Fin (n+1) → ℂ) : star u ⬝ᵥ u = (normSum u : ℂ) := by
  rw [normSum,Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun k _ => (Complex.normSq_eq_conj_mul_self).symm

theorem normSum_pos {u : Fin (n+1) → ℂ} {j : Fin (n+1)} (h : u j ≠ 0) : 0 < normSum u :=
  Finset.sum_pos' (fun _ _ => Complex.normSq_nonneg _)
    ⟨j,Finset.mem_univ _,Complex.normSq_pos.mpr h⟩

def lineMap (u : Fin (n+1) → ℂ) : Fiber (2*(n+1)) →ₗ[ℝ] Ambient n where
  toFun v := (Real.sqrt (normSum u))⁻¹ • vecMulVec ((realify (n+1)).symm v) (star u)
  map_add' v w := by rw [map_add,add_vecMulVec,smul_add]
  map_smul' a v := by
    rw [map_smul,smul_vecMulVec,smul_comm]
    rfl

def lineMatrix (u : Fin (n+1) → ℂ) : Matrix (Fin (ambientDim n)) (Fin (2*(n+1))) ℝ :=
  LinearMap.toMatrix' ((ambient n).toLinearMap ∘ₗ lineMap u)

theorem lineMatrix_mulVec (u : Fin (n+1) → ℂ) (v : Fiber (2*(n+1))) :
    lineMatrix u *ᵥ v = ambient n (lineMap u v) := by
  rw [lineMatrix,LinearMap.toMatrix'_mulVec]
  rfl

theorem lineMatrix_independent {u : Fin (n+1) → ℂ} {j : Fin (n+1)} (h : u j ≠ 0) :
    ((lineMatrix u).transpose * lineMatrix u).det ≠ 0 := by
  refine det_gram_ne_zero _ (fun v hv => ?_)
  rw [lineMatrix_mulVec] at hv
  have h1 : lineMap u v = 0 := (ambient n).map_eq_zero_iff.mp hv
  have hs : (Real.sqrt (normSum u))⁻¹ ≠ 0 :=
    inv_ne_zero (Real.sqrt_pos.mpr (normSum_pos h)).ne'
  have h2 := (smul_eq_zero.mp h1).resolve_left hs
  have h3 : (realify (n+1)).symm v = 0 := by
    funext k
    have h4 := congrFun (congrFun h2 k) j
    exact (mul_eq_zero.mp h4).resolve_right (star_ne_zero.mpr h)
  exact (realify (n+1)).symm.map_eq_zero_iff.mp h3

def horizontal (u du : Fin (n+1) → ℂ) (a : ℂ) : Fin (n+1) → ℂ :=
  du + (a - (star u ⬝ᵥ du) / (normSum u : ℂ)) • u

theorem horizontal_rescale {u du : Fin (n+1) → ℂ} {μ : ℂ} (hμ : μ ≠ 0) (hu : normSum u ≠ 0)
    (β a : ℂ) : horizontal (μ • u) (μ • du + β • u) a = μ • horizontal u du a := by
  have hN : normSum (μ • u) = Complex.normSq μ * normSum u := by
    simp only [normSum,Pi.smul_apply,smul_eq_mul,Complex.normSq_mul,Finset.mul_sum]
  have hc : (star (μ • u) ⬝ᵥ (μ • du + β • u)) / (normSum (μ • u) : ℂ) =
      (star u ⬝ᵥ du) / (normSum u : ℂ) + β / μ := by
    rw [star_smul,smul_dotProduct,dotProduct_add,dotProduct_smul,dotProduct_smul,
      normSum_dotProduct,hN,Complex.ofReal_mul,Complex.normSq_eq_conj_mul_self]
    have h1 : (normSum u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu
    have h2 : conj μ ≠ 0 := (map_ne_zero _).mpr hμ
    simp only [smul_eq_mul]
    change conj μ * (μ * (star u ⬝ᵥ du) + β * (normSum u : ℂ)) / _ = _
    field_simp
  funext k
  simp only [horizontal,hc,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  field_simp
  ring

def tangentValue (u du : Fin (n+1) → ℂ) (a : ℂ) : Ambient n :=
  (normSum u : ℂ)⁻¹ • vecMulVec (horizontal u du a) (star u)

theorem tangentValue_rescale {u du : Fin (n+1) → ℂ} {μ : ℂ} (hμ : μ ≠ 0) (hu : normSum u ≠ 0)
    (β a : ℂ) : tangentValue (μ • u) (μ • du + β • u) a = tangentValue u du a := by
  have hN : normSum (μ • u) = Complex.normSq μ * normSum u := by
    simp only [normSum,Pi.smul_apply,smul_eq_mul,Complex.normSq_mul,Finset.mul_sum]
  rw [tangentValue,tangentValue,horizontal_rescale hμ hu,hN,star_smul,smul_vecMulVec,
    vecMulVec_smul,smul_smul,smul_smul]
  congr 1
  rw [Complex.ofReal_mul,Complex.normSq_eq_conj_mul_self]
  have h1 : (normSum u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu
  have h2 : conj μ ≠ 0 := (map_ne_zero _).mpr hμ
  rw [show star μ = conj μ from rfl]
  field_simp

def chartVelocity (j : Fin (n+1)) (v : Fiber (2*(n+1))) : Fin (n+1) → ℂ :=
  Fin.insertNth (α := fun _ => ℂ) j 0 ((realify n).symm fun k : Fin (2*n) => v (Fin.castAdd 2 k))

def extraScalar (v : Fiber (2*(n+1))) : ℂ :=
  ⟨v (Fin.natAdd (2*n) (0 : Fin 2)),v (Fin.natAdd (2*n) (1 : Fin 2))⟩

theorem chartVelocity_add (j : Fin (n+1)) (v w : Fiber (2*(n+1))) :
    chartVelocity j (v+w) = chartVelocity j v + chartVelocity j w := by
  have h : (fun k : Fin (2*n) => (v+w) (Fin.castAdd 2 k)) =
      (fun k : Fin (2*n) => v (Fin.castAdd 2 k)) + fun k : Fin (2*n) => w (Fin.castAdd 2 k) := rfl
  rw [chartVelocity,chartVelocity,chartVelocity,h,map_add]
  funext i
  refine Fin.succAboveCases j ?_ (fun k => ?_) i
  · simp only [Pi.add_apply,Fin.insertNth_apply_same,add_zero]
  · simp only [Pi.add_apply,Fin.insertNth_apply_succAbove]

theorem chartVelocity_smul (j : Fin (n+1)) (a : ℝ) (v : Fiber (2*(n+1))) :
    chartVelocity j (a • v) = a • chartVelocity j v := by
  have h : (fun k : Fin (2*n) => (a • v) (Fin.castAdd 2 k)) =
      a • fun k : Fin (2*n) => v (Fin.castAdd 2 k) := rfl
  rw [chartVelocity,chartVelocity,h,map_smul]
  funext i
  refine Fin.succAboveCases j ?_ (fun k => ?_) i
  · simp only [Pi.smul_apply,Fin.insertNth_apply_same,smul_zero]
  · simp only [Pi.smul_apply,Fin.insertNth_apply_succAbove]

def tangentLift (j : Fin (n+1)) (u : Fin (n+1) → ℂ) :
    Fiber (2*(n+1)) →ₗ[ℝ] Fiber (2*(n+1)) where
  toFun v := realify (n+1)
    ((Real.sqrt (normSum u))⁻¹ • horizontal u (chartVelocity j v) (extraScalar v))
  map_add' v w := by
    rw [← map_add,← smul_add]
    congr 2
    have ha : extraScalar (v+w) = extraScalar v + extraScalar w := rfl
    rw [horizontal,horizontal,horizontal,chartVelocity_add,ha,dotProduct_add]
    funext i
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  map_smul' a v := by
    rw [RingHom.id_apply,← map_smul,smul_comm a]
    congr 2
    have ha : extraScalar (a • v) = a • extraScalar v := by
      apply Complex.ext
      · change a * _ = (a • extraScalar v).re
        rw [Complex.smul_re,smul_eq_mul]
        rfl
      · change a * _ = (a • extraScalar v).im
        rw [Complex.smul_im,smul_eq_mul]
        rfl
    rw [horizontal,horizontal,chartVelocity_smul,ha,dotProduct_smul]
    funext i
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Complex.real_smul]
    ring

def tangentMatrix (j : Fin (n+1)) (u : Fin (n+1) → ℂ) :
    Matrix (Fin (2*(n+1))) (Fin (2*(n+1))) ℝ :=
  LinearMap.toMatrix' (tangentLift j u)

theorem tangentMatrix_mulVec (j : Fin (n+1)) (u : Fin (n+1) → ℂ) (v : Fiber (2*(n+1))) :
    tangentMatrix j u *ᵥ v = tangentLift j u v := by
  rw [tangentMatrix,LinearMap.toMatrix'_mulVec]

theorem tangentMatrix_det {j : Fin (n+1)} {u : Fin (n+1) → ℂ} (h : u j = 1) :
    (tangentMatrix j u).det ≠ 0 := by
  refine det_ne_zero_of_injective _ (fun v hv => ?_)
  rw [tangentMatrix_mulVec] at hv
  have hN : 0 < normSum u := normSum_pos (j := j) (by rw [h]; exact one_ne_zero)
  have h1 : horizontal u (chartVelocity j v) (extraScalar v) = 0 :=
    (smul_eq_zero.mp ((realify (n+1)).map_eq_zero_iff.mp hv)).resolve_left
      (inv_ne_zero (Real.sqrt_pos.mpr hN).ne')
  have h2 := congrFun h1 j
  have h3 : chartVelocity j v j = 0 := Fin.insertNth_apply_same _ _ _
  rw [horizontal,Pi.add_apply,Pi.smul_apply,h3,h,zero_add,smul_eq_mul,mul_one,Pi.zero_apply] at h2
  rw [horizontal,h2,zero_smul,add_zero] at h1
  have h4 : (realify n).symm (fun k : Fin (2*n) => v (Fin.castAdd 2 k)) = 0 := by
    funext k
    have h5 := congrFun h1 (j.succAbove k)
    rwa [chartVelocity,Fin.insertNth_apply_succAbove] at h5
  have h6 := (realify n).symm.map_eq_zero_iff.mp h4
  have h7 : extraScalar v = 0 := by
    rwa [h1,dotProduct_zero,zero_div,sub_zero] at h2
  funext k
  refine Fin.addCases (m := 2*n) (n := 2) (motive := fun k => v k = 0) (fun k => ?_) (fun k => ?_) k
  · exact congrFun h6 k
  · fin_cases k
    · exact congrArg Complex.re h7
    · exact congrArg Complex.im h7

def frameMatrix (j : Fin (n+1)) (u : Fin (n+1) → ℂ) :
    Matrix (Fin (ambientDim n)) (Fin (2*(n+1))) ℝ :=
  lineMatrix u * tangentMatrix j u

theorem frameMatrix_mulVec {j : Fin (n+1)} {u : Fin (n+1) → ℂ} (h : u j = 1)
    (v : Fiber (2*(n+1))) : frameMatrix j u *ᵥ v =
      ambient n (tangentValue u (chartVelocity j v) (extraScalar v)) := by
  have hN : 0 < normSum u := normSum_pos (j := j) (by rw [h]; exact one_ne_zero)
  rw [frameMatrix,← mulVec_mulVec,tangentMatrix_mulVec,lineMatrix_mulVec]
  congr 1
  change (Real.sqrt (normSum u))⁻¹ • vecMulVec ((realify (n+1)).symm (realify (n+1) _)) (star u) = _
  rw [(realify (n+1)).symm_apply_apply,tangentValue,smul_vecMulVec,smul_smul]
  have e : (Real.sqrt (normSum u))⁻¹ * (Real.sqrt (normSum u))⁻¹ = (normSum u)⁻¹ := by
    rw [← mul_inv,Real.mul_self_sqrt hN.le]
  rw [e,← Complex.ofReal_inv,Complex.coe_smul]

theorem frameMatrix_projector {j : Fin (n+1)} {u : Fin (n+1) → ℂ} (h : u j = 1) :
    frameMatrix j u * leftInverse (frameMatrix j u) = lineMatrix u * leftInverse (lineMatrix u) :=
  projector_mul (tangentMatrix_det h)

theorem frameMatrix_independent {j : Fin (n+1)} {u : Fin (n+1) → ℂ} (h : u j = 1) :
    ((frameMatrix j u).transpose * frameMatrix j u).det ≠ 0 := by
  refine det_gram_ne_zero _ (fun v hv => ?_)
  rw [frameMatrix,← mulVec_mulVec] at hv
  have h1 : tangentMatrix j u *ᵥ v = 0 := by
    have hG := lineMatrix_independent (u := u) (j := j) (by rw [h]; exact one_ne_zero)
    have h2 := congrArg (fun w => leftInverse (lineMatrix u) *ᵥ w) hv
    simpa only [mulVec_mulVec,leftInverse_mul hG,one_mulVec,mulVec_zero,← Matrix.mul_assoc,
      Matrix.one_mul] using h2
  by_contra h3
  exact tangentMatrix_det h (exists_mulVec_eq_zero_iff.mp ⟨v,h3,h1⟩)

theorem continuous_normSum {Z : Type*} [TopologicalSpace Z] {u : Z → Fin (n+1) → ℂ}
    (hu : Continuous u) : Continuous fun z => normSum (u z) :=
  continuous_finsetSum _ fun k _ => Complex.continuous_normSq.comp ((continuous_apply k).comp hu)

theorem continuous_vecMulVec_star {Z : Type*} [TopologicalSpace Z] {a b : Z → Fin (n+1) → ℂ}
    (ha : Continuous a) (hb : Continuous b) :
    Continuous fun z => vecMulVec (a z) (star (b z)) :=
  continuous_pi fun i => continuous_pi fun k =>
    ((continuous_apply i).comp ha).mul (continuous_star.comp ((continuous_apply k).comp hb))

theorem continuous_lineMatrix {Z : Type*} [TopologicalSpace Z] {u : Z → Fin (n+1) → ℂ}
    (hu : Continuous u) (hs : ∀ z, Real.sqrt (normSum (u z)) ≠ 0) :
    Continuous fun z => lineMatrix (u z) := by
  refine continuous_pi fun a => continuous_pi fun k => ?_
  have e : (fun z => lineMatrix (u z) a k) = fun z => ambient n
      (lineMap (u z) (Pi.single k 1)) a := by
    funext z
    rw [← lineMatrix_mulVec,mulVec_single_one]
    rfl
  rw [e]
  have hA : Continuous (ambient n) := (ambient n).toLinearMap.continuous_of_finiteDimensional
  refine (continuous_apply a).comp (hA.comp ?_)
  exact (((continuous_normSum hu).sqrt).inv₀ hs).smul (continuous_vecMulVec_star continuous_const hu)

theorem continuous_tangentMatrix {Z : Type*} [TopologicalSpace Z] (j : Fin (n+1))
    {u : Z → Fin (n+1) → ℂ} (hu : Continuous u) (hN : ∀ z, normSum (u z) ≠ 0)
    (hs : ∀ z, Real.sqrt (normSum (u z)) ≠ 0) : Continuous fun z => tangentMatrix j (u z) := by
  refine continuous_pi fun a => continuous_pi fun k => ?_
  have e : (fun z => tangentMatrix j (u z) a k) = fun z => tangentLift j (u z) (Pi.single k 1) a := by
    funext z
    rw [← tangentMatrix_mulVec,mulVec_single_one]
    rfl
  rw [e]
  have hR : Continuous (realify (n+1)) :=
    (realify (n+1)).toLinearMap.continuous_of_finiteDimensional
  refine (continuous_apply a).comp (hR.comp ?_)
  refine (((continuous_normSum hu).sqrt).inv₀ hs).smul ?_
  have hc : Continuous fun z => extraScalar (Pi.single k 1) -
      (star (u z) ⬝ᵥ chartVelocity j (Pi.single k 1)) / (normSum (u z) : ℂ) :=
    continuous_const.sub (((continuous_star.comp hu).dotProduct continuous_const).div
      (Complex.continuous_ofReal.comp (continuous_normSum hu))
      fun z => Complex.ofReal_ne_zero.mpr (hN z))
  exact continuous_const.add (hc.smul hu)

def chartRaw {m : SimplexCategory} (p : (complexProjectiveCircleAtlas (n+1)).ChartSimplex m)
    (i : Fin (m.len+1)) : C(SimplexWeight m, Fin (n+1) → ℂ) where
  toFun x := complexProjectiveAffineRawVector (p.charts i)
    (complexProjectiveAffineCoordinates (p.charts i) ⟨p.baseMap x,p.image_mem i x⟩)
  continuous_toFun := by
    have h : Continuous fun x => complexProjectiveAffineCoordinates (p.charts i)
        ⟨p.baseMap x,p.image_mem i x⟩ :=
      (complexProjectiveAffineCoordinates_continuous (p.charts i)).comp
        (p.baseMap.continuous.subtype_mk _)
    exact Continuous.finInsertNth (p.charts i) continuous_const h

theorem chartRaw_self {m : SimplexCategory} (p : (complexProjectiveCircleAtlas (n+1)).ChartSimplex m)
    (i : Fin (m.len+1)) (x : SimplexWeight m) : chartRaw p i x (p.charts i) = 1 :=
  complexProjectiveAffineRawVector_same _ _

theorem chartRaw_normSum {m : SimplexCategory}
    (p : (complexProjectiveCircleAtlas (n+1)).ChartSimplex m) (i : Fin (m.len+1))
    (x : SimplexWeight m) : 0 < normSum (chartRaw p i x) :=
  normSum_pos (j := p.charts i) (by rw [chartRaw_self]; exact one_ne_zero)

theorem chartRaw_lift {m : SimplexCategory} (p : (complexProjectiveCircleAtlas (n+1)).ChartSimplex m)
    (i : Fin (m.len+1)) (x : SimplexWeight m) :
    chartRaw p i x = (Real.sqrt (normSum (chartRaw p i x)) : ℂ) •
      (complexProjectiveChartLift (p.charts i) ⟨p.baseMap x,p.image_mem i x⟩).val := by
  let j := p.charts i
  let P : complexProjectiveChartDomain (n+1) j := ⟨p.baseMap x,p.image_mem i x⟩
  let v := complexProjectiveChartLift j P
  have hv : complexProjectiveProjection (n+1) v = P.val := complexProjectiveChartLift_section j P
  have hj : v.val j = (Real.sqrt (P.val.val j j).re : ℂ) := complexProjectiveChartLift_coordinate j P
  have hpos : 0 < Real.sqrt (P.val.val j j).re := Real.sqrt_pos.mpr P.property
  have hj0 : v.val j ≠ 0 := by
    rw [hj]
    exact Complex.ofReal_ne_zero.mpr hpos.ne'
  have hr : chartRaw p i x = (v.val j)⁻¹ • v.val := by
    funext k
    change complexProjectiveAffineRawVector j (complexProjectiveAffineCoordinates j P) k = _
    rw [Pi.smul_apply,smul_eq_mul]
    refine Fin.succAboveCases j ?_ (fun l => ?_) k
    · rw [complexProjectiveAffineRawVector_same,inv_mul_cancel₀ hj0]
    · rw [complexProjectiveAffineRawVector_other,
        complexProjectiveAffineCoordinates_eq j P v hv l,div_eq_inv_mul]
  have hn : normSum (chartRaw p i x) = ((Real.sqrt (P.val.val j j).re)⁻¹)^2 := by
    rw [hr,normSum]
    simp only [Pi.smul_apply,smul_eq_mul,Complex.normSq_mul,← Finset.mul_sum]
    have h1 : ∑ k, Complex.normSq (v.val k) = 1 := by
      have h := unitComplexVector_dotProduct v
      have h2 : (∑ k, (Complex.normSq (v.val k) : ℂ)) = 1 := by
        rw [← h]
        exact Finset.sum_congr rfl fun k _ => by
          rw [Complex.normSq_eq_conj_mul_self,mul_comm]
      exact_mod_cast h2
    rw [h1,mul_one,map_inv₀,hj,Complex.normSq_ofReal,pow_two,mul_inv]
  rw [hn,Real.sqrt_sq (inv_nonneg.mpr hpos.le),hr,hj,Complex.ofReal_inv]

theorem lineMap_eq {m : SimplexCategory} (p : (complexProjectiveCircleAtlas (n+1)).ChartSimplex m)
    (i : Fin (m.len+1)) (x : SimplexWeight m) (v : Fiber (2*(n+1))) :
    lineMap (chartRaw p i x) v = vecMulVec ((realify (n+1)).symm v)
      (star (complexProjectiveChartLift (p.charts i) ⟨p.baseMap x,p.image_mem i x⟩).val) := by
  change (Real.sqrt (normSum (chartRaw p i x)))⁻¹ • vecMulVec _ (star (chartRaw p i x)) = _
  have hs : Real.sqrt (normSum (chartRaw p i x)) ≠ 0 :=
    (Real.sqrt_pos.mpr (chartRaw_normSum p i x)).ne'
  conv_lhs =>
    arg 2
    arg 2
    rw [chartRaw_lift p i x]
  rw [star_smul,vecMulVec_smul,← Complex.coe_smul,smul_smul]
  have e : (((Real.sqrt (normSum (chartRaw p i x)))⁻¹ : ℝ) : ℂ) *
      star (Real.sqrt (normSum (chartRaw p i x)) : ℂ) = 1 := by
    rw [show star (Real.sqrt (normSum (chartRaw p i x)) : ℂ) =
      (Real.sqrt (normSum (chartRaw p i x)) : ℂ) from Complex.conj_ofReal _,Complex.ofReal_inv,
      inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hs)]
  rw [e,one_smul]

def transitionAngle {m : SimplexCategory} (p : (complexProjectiveCircleAtlas (n+1)).ChartSimplex m)
    (i j : Fin (m.len+1)) (x : SimplexWeight m) : Circle :=
  complexProjectiveTransitionCircle (p.charts i) (p.charts j)
    ⟨p.baseMap x,p.image_mem i x,p.image_mem j x⟩

theorem lineMap_transition {m : SimplexCategory}
    (p : (complexProjectiveCircleAtlas (n+1)).ChartSimplex m) (i j : Fin (m.len+1))
    (x : SimplexWeight m) (v : Fiber (2*(n+1))) :
    lineMap (chartRaw p i x) v = lineMap (chartRaw p j x)
      (realify (n+1) ((transitionAngle p i j x : ℂ) • (realify (n+1)).symm v)) := by
  rw [lineMap_eq,lineMap_eq,(realify (n+1)).symm_apply_apply]
  have h := complexProjectiveTransitionCircle_section (p.charts i) (p.charts j)
    ⟨p.baseMap x,p.image_mem i x,p.image_mem j x⟩
  have h' : (complexProjectiveChartLift (p.charts j) ⟨p.baseMap x,p.image_mem j x⟩).val =
      (transitionAngle p i j x : ℂ) •
        (complexProjectiveChartLift (p.charts i) ⟨p.baseMap x,p.image_mem i x⟩).val :=
    (congrArg Subtype.val h).symm
  rw [h',star_smul,smul_vecMulVec,vecMulVec_smul,smul_smul]
  have e : (transitionAngle p i j x : ℂ) * star (transitionAngle p i j x : ℂ) = 1 := by
    change _ * conj _ = 1
    rw [Complex.mul_conj,Circle.normSq_coe,Complex.ofReal_one]
  rw [e,one_smul]

theorem lineMatrix_span {m : SimplexCategory}
    (p : (complexProjectiveCircleAtlas (n+1)).ChartSimplex m) (i j : Fin (m.len+1))
    (x : SimplexWeight m) :
    lineMatrix (chartRaw p i x) * leftInverse (lineMatrix (chartRaw p i x)) =
      lineMatrix (chartRaw p j x) * leftInverse (lineMatrix (chartRaw p j x)) := by
  have hu : ∀ k, chartRaw p k x (p.charts k) ≠ 0 := fun k => by
    rw [chartRaw_self]
    exact one_ne_zero
  let R : Fiber (2*(n+1)) →ₗ[ℝ] Fiber (2*(n+1)) :=
    { toFun := fun v => realify (n+1) ((transitionAngle p i j x : ℂ) • (realify (n+1)).symm v)
      map_add' := fun v w => by rw [map_add,smul_add,map_add]
      map_smul' := fun a v => by
        change realify (n+1) ((transitionAngle p i j x : ℂ) • (realify (n+1)).symm (a • v)) =
          a • realify (n+1) ((transitionAngle p i j x : ℂ) • (realify (n+1)).symm v)
        rw [(realify (n+1)).symm.map_smul a v,smul_comm (transitionAngle p i j x : ℂ) a]
        exact (realify (n+1)).map_smul a _ }
  have e : lineMatrix (chartRaw p i x) =
      lineMatrix (chartRaw p j x) * LinearMap.toMatrix' R := by
    refine ext_of_mulVec_single fun a => ?_
    rw [← mulVec_mulVec,LinearMap.toMatrix'_mulVec,lineMatrix_mulVec,lineMatrix_mulVec,
      lineMap_transition p i j]
    rfl
  have hR : (LinearMap.toMatrix' R).det ≠ 0 := by
    refine det_ne_zero_of_injective _ (fun v hv => ?_)
    rw [LinearMap.toMatrix'_mulVec] at hv
    have h1 := (realify (n+1)).map_eq_zero_iff.mp hv
    exact (realify (n+1)).symm.map_eq_zero_iff.mp
      ((smul_eq_zero.mp h1).resolve_left (Circle.coe_ne_zero _))
  rw [e]
  exact projector_mul hR

def lineFrames {m : SimplexCategory} (p : (complexProjectiveCircleAtlas (n+1)).ChartSimplex m) :
    FrameSimplex (ambientDim n) (2*(n+1)) m where
  frame i := ⟨fun x => lineMatrix (chartRaw p i x),
    continuous_lineMatrix (chartRaw p i).continuous
      fun x => (Real.sqrt_pos.mpr (chartRaw_normSum p i x)).ne'⟩
  independent i x := lineMatrix_independent (j := p.charts i) (by
    rw [chartRaw_self]
    exact one_ne_zero)
  spans i j x := lineMatrix_span p i j x

def tangentFramesOfChart {m : SimplexCategory}
    (p : (complexProjectiveCircleAtlas (n+1)).ChartSimplex m) :
    FrameSimplex (ambientDim n) (2*(n+1)) m where
  frame i := ⟨fun x => frameMatrix (p.charts i) (chartRaw p i x),
    (continuous_lineMatrix (chartRaw p i).continuous
      fun x => (Real.sqrt_pos.mpr (chartRaw_normSum p i x)).ne').matrix_mul
    (continuous_tangentMatrix (p.charts i) (chartRaw p i).continuous
      (fun x => (chartRaw_normSum p i x).ne')
      fun x => (Real.sqrt_pos.mpr (chartRaw_normSum p i x)).ne')⟩
  independent i x := frameMatrix_independent (chartRaw_self p i x)
  spans i j x := (frameMatrix_projector (chartRaw_self p i x)).trans
    ((lineMatrix_span p i j x).trans (frameMatrix_projector (chartRaw_self p j x)).symm)

def lineNerveMap (n : ℕ) : (complexProjectiveCircleAtlas (n+1)).chartNerve ⟶
    frameNerve (ambientDim n) (2*(n+1)) where
  app _ := TypeCat.ofHom lineFrames
  naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun _ =>
    FrameSimplex.extensionality rfl

def tangentNerveMap (n : ℕ) : (complexProjectiveCircleAtlas (n+1)).chartNerve ⟶
    frameNerve (ambientDim n) (2*(n+1)) where
  app _ := TypeCat.ofHom tangentFramesOfChart
  naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun _ =>
    FrameSimplex.extensionality rfl

theorem lineFrames_rotation {m : SimplexCategory}
    (p : (complexProjectiveCircleAtlas (n+1)).ChartSimplex m) (i j : Fin (m.len+1))
    (x : SimplexWeight m) (v : Fiber (2*(n+1))) :
    (lineFrames p).cocycle i j x *ᵥ v =
      realify (n+1) ((transitionAngle p i j x : ℂ) • (realify (n+1)).symm v) := by
  have h : lineMatrix (chartRaw p i x) *ᵥ v = lineMatrix (chartRaw p j x) *ᵥ
      realify (n+1) ((transitionAngle p i j x : ℂ) • (realify (n+1)).symm v) := by
    rw [lineMatrix_mulVec,lineMatrix_mulVec,lineMap_transition p i j]
  change (leftInverse (lineMatrix (chartRaw p j x)) * lineMatrix (chartRaw p i x)) *ᵥ v = _
  rw [← mulVec_mulVec,h,mulVec_mulVec,leftInverse_mul, one_mulVec]
  exact (lineFrames p).independent j x

theorem lineFrames_isTorusRotation {m : SimplexCategory}
    (p : (complexProjectiveCircleAtlas (n+1)).ChartSimplex m) :
    IsLinearTorusRotation (TorusBarSimplex.ofAdditive
      ((circleTorusDiagonal (n+1)).app (op m)
        ((complexProjectiveCircleAtlas (n+1)).chartNerve_classify.app (op m) p)))
      (lineFrames p).cocycle := by
  intro i j x v
  rw [lineFrames_rotation]
  have h := ContinuousMap.congr_fun (p.transitionFamily_trans 0 i j) x
  have e : (TorusBarSimplex.ofAdditive ((circleTorusDiagonal (n+1)).app (op m)
        ((complexProjectiveCircleAtlas (n+1)).chartNerve_classify.app (op m) p))).vertices j x -
      (TorusBarSimplex.ofAdditive ((circleTorusDiagonal (n+1)).app (op m)
        ((complexProjectiveCircleAtlas (n+1)).chartNerve_classify.app (op m) p))).vertices i x =
      fun _ => realCircleHomeomorph.symm (transitionAngle p i j x) := by
    funext k
    change p.transitionFamily 0 j x - p.transitionFamily 0 i x = p.transitionFamily i j x
    rw [h,ContinuousMap.add_apply]
    exact add_sub_cancel_right _ _
  rw [e]
  refine (complexTorusRealHomeomorph_smul (transitionAngle p i j x)
    ((realify (n+1)).symm v)).trans ?_
  rw [← realify_apply,(realify (n+1)).apply_symm_apply]

def transitionChart (i j : Fin (n+1)) (w : Fiber (2*n)) : Fiber (2*n) :=
  complexProjectiveRealChart n j ((complexProjectiveRealChart n i).symm w)

def rawLinear (i : Fin (n+1)) : (Fin n → ℂ) →L[ℂ] (Fin (n+1) → ℂ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z => Fin.insertNth (α := fun _ => ℂ) i 0 z
      map_add' := fun z w => by
        funext a
        refine Fin.succAboveCases i ?_ (fun k => ?_) a
        · simp only [Pi.add_apply,Fin.insertNth_apply_same,add_zero]
        · simp only [Pi.add_apply,Fin.insertNth_apply_succAbove]
      map_smul' := fun c z => by
        funext a
        refine Fin.succAboveCases i ?_ (fun k => ?_) a
        · simp only [RingHom.id_apply,Pi.smul_apply,Fin.insertNth_apply_same,smul_zero]
        · simp only [RingHom.id_apply,Pi.smul_apply,Fin.insertNth_apply_succAbove] }

theorem rawLinear_apply (i : Fin (n+1)) (z : Fin n → ℂ) :
    rawLinear i z = Fin.insertNth (α := fun _ => ℂ) i 0 z :=
  rfl

theorem raw_eq_add (i : Fin (n+1)) (z : Fin n → ℂ) :
    complexProjectiveAffineRawVector i z = complexProjectiveAffineRawVector i 0 + rawLinear i z := by
  funext a
  refine Fin.succAboveCases i ?_ (fun k => ?_) a
  · rw [Pi.add_apply,rawLinear_apply,complexProjectiveAffineRawVector_same,
      complexProjectiveAffineRawVector_same,Fin.insertNth_apply_same,add_zero]
  · rw [Pi.add_apply,rawLinear_apply,complexProjectiveAffineRawVector_other,
      complexProjectiveAffineRawVector_other,Fin.insertNth_apply_succAbove,Pi.zero_apply,zero_add]

theorem hasFDerivAt_raw (i : Fin (n+1)) (z : Fin n → ℂ) :
    HasFDerivAt (complexProjectiveAffineRawVector i) (rawLinear i) z := by
  have e : complexProjectiveAffineRawVector i =
      fun z => complexProjectiveAffineRawVector i 0 + rawLinear i z := funext (raw_eq_add i)
  rw [e]
  exact (rawLinear i).hasFDerivAt.const_add _

theorem openChart_apply (j : Fin (n+1)) (p : ComplexProjectiveSpace (n+1))
    (hp : p ∈ complexProjectiveChartDomain (n+1) j) :
    complexProjectiveOpenChart j p = complexProjectiveAffineCoordinates j ⟨p,hp⟩ := by
  let U : TopologicalSpace.Opens (ComplexProjectiveSpace (n+1)) :=
    ⟨complexProjectiveChartDomain (n+1) j,complexProjectiveChartDomain_open (n+1) j⟩
  have h := (U.openPartialHomeomorphSubtypeCoe ⟨complexProjectiveAffineInverse j 0⟩).left_inv
    (x := ⟨p,hp⟩) (Set.mem_univ _)
  exact congrArg (complexProjectiveAffineCoordinates j) h

theorem openChart_symm_apply (j : Fin (n+1)) (z : Fin n → ℂ) :
    (complexProjectiveOpenChart j).symm z = (complexProjectiveAffineInverse j z).val :=
  rfl

theorem affineInverse_mem (i j : Fin (n+1)) (z : Fin n → ℂ)
    (h : complexProjectiveAffineRawVector i z j ≠ 0) :
    (complexProjectiveAffineInverse i z).val ∈ complexProjectiveChartDomain (n+1) j := by
  change 0<(complexLineProjectionMatrix (complexProjectiveAffineUnitVector i z) j j).re
  rw [complexLineProjectionMatrix_diag,Complex.ofReal_re,Complex.normSq_pos]
  change complexProjectiveAffineRawVector i z j/(complexProjectiveAffineRadius z:ℂ)≠0
  exact div_ne_zero h (Complex.ofReal_ne_zero.mpr (complexProjectiveAffineRadius_pos z).ne')

theorem transitionChart_eq (i j : Fin (n+1)) (w : Fiber (2*n))
    (h : complexProjectiveAffineRawVector i ((realify n).symm w) j ≠ 0) :
    transitionChart i j w = realify n (fun k =>
      ((complexProjectiveAffineRawVector i ((realify n).symm w) j)⁻¹ •
        complexProjectiveAffineRawVector i ((realify n).symm w)) (j.succAbove k)) := by
  let z := (realify n).symm w
  have hm := affineInverse_mem i j z h
  change realify n (complexProjectiveOpenChart j (complexProjectiveAffineInverse i z).val) = _
  rw [openChart_apply j _ hm]
  congr 1
  funext k
  rw [complexProjectiveAffineCoordinates_eq j _ (complexProjectiveAffineUnitVector i z) rfl k]
  change (complexProjectiveAffineRawVector i z (j.succAbove k)/(complexProjectiveAffineRadius z:ℂ))/
    (complexProjectiveAffineRawVector i z j/(complexProjectiveAffineRadius z:ℂ)) = _
  rw [div_div_div_cancel_right₀ (Complex.ofReal_ne_zero.mpr (complexProjectiveAffineRadius_pos z).ne'),
    Pi.smul_apply,smul_eq_mul,div_eq_inv_mul]

def transitionDerivative (i j : Fin (n+1)) (z u : Fin n → ℂ) : Fin (n+1) → ℂ :=
  (complexProjectiveAffineRawVector i z j)⁻¹ • rawLinear i u +
    (-(complexProjectiveAffineRawVector i z j ^ 2)⁻¹ * rawLinear i u j) •
      complexProjectiveAffineRawVector i z

theorem fderiv_transitionChart (i j : Fin (n+1)) (z : Fin n → ℂ)
    (h : complexProjectiveAffineRawVector i z j ≠ 0) (v : Fiber (2*n)) :
    fderiv ℝ (transitionChart i j) (realify n z) v =
      realify n (fun k => transitionDerivative i j z ((realify n).symm v) (j.succAbove k)) := by
  have ha : HasFDerivAt (fun z => complexProjectiveAffineRawVector i z j)
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (n+1) => ℂ) j).comp (rawLinear i)) z :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (n+1) => ℂ) j).hasFDerivAt.comp z
      (hasFDerivAt_raw i z)
  have hinv := (hasDerivAt_inv h).comp_hasFDerivAt z ha
  have hh := (hinv.smul (hasFDerivAt_raw i z)).restrictScalars ℝ
  let R : (Fin n → ℂ) →L[ℝ] Fiber (2*n) := (realify n).toLinearMap.toContinuousLinearMap
  let S : Fiber (2*n) →L[ℝ] (Fin n → ℂ) := (realify n).symm.toLinearMap.toContinuousLinearMap
  let P : (Fin (n+1) → ℂ) →L[ℝ] (Fin n → ℂ) :=
    ContinuousLinearMap.pi fun k => ContinuousLinearMap.proj (j.succAbove k)
  have hz : S (realify n z) = z := (realify n).symm_apply_apply z
  rw [← hz] at hh
  have hc := (R.comp P).hasFDerivAt.comp (realify n z) (hh.comp (realify n z) S.hasFDerivAt)
  have hraw : Continuous (complexProjectiveAffineRawVector i) :=
    continuous_iff_continuousAt.mpr fun y => (hasFDerivAt_raw i y).continuousAt
  have hopen : IsOpen ((fun w => complexProjectiveAffineRawVector i (S w) j) ⁻¹' {0}ᶜ) :=
    isOpen_compl_singleton.preimage ((continuous_apply j).comp (hraw.comp S.continuous))
  have he : transitionChart i j =ᶠ[𝓝 (realify n z)] fun w => (R.comp P)
      ((complexProjectiveAffineRawVector i (S w) j)⁻¹ • complexProjectiveAffineRawVector i (S w)) := by
    refine Filter.eventuallyEq_of_mem (hopen.mem_nhds (by
      change complexProjectiveAffineRawVector i (S (realify n z)) j ≠ 0
      rw [hz]
      exact h)) (fun w hw => ?_)
    exact transitionChart_eq i j w hw
  rw [(hc.congr_of_eventuallyEq he).fderiv]
  change realify n (fun k => _) = realify n (fun k => _)
  congr 1
  funext k
  simp only [hz]
  change ((complexProjectiveAffineRawVector i z j)⁻¹ • rawLinear i (S v) +
    ((-(complexProjectiveAffineRawVector i z j ^ 2)⁻¹) • (rawLinear i (S v) j)) •
      complexProjectiveAffineRawVector i z) (j.succAbove k) = _
  rw [transitionDerivative,smul_eq_mul]
  rfl

theorem transitionDerivative_apply (i j : Fin (n+1)) (z u : Fin n → ℂ)
    (h : complexProjectiveAffineRawVector i z j ≠ 0) : transitionDerivative i j z u j = 0 := by
  rw [transitionDerivative,Pi.add_apply,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul]
  field_simp
  ring

theorem tangentFrames_cocycle {m : SimplexCategory}
    (p : (complexProjectiveCircleAtlas (n+1)).ChartSimplex m) (a b : Fin (m.len+1))
    (x : SimplexWeight m) (v : Fiber (2*(n+1))) :
    (tangentFramesOfChart p).cocycle a b x *ᵥ v =
      Fin.append (m := 2*n) (n := 2)
        (fderiv ℝ (transitionChart (p.charts a) (p.charts b))
          (complexProjectiveRealChart n (p.charts a) (p.baseMap x))
          (fun k => v (Fin.castAdd 2 k)))
        (fun k => v (Fin.natAdd (2*n) k)) := by
  let I := p.charts a
  let J := p.charts b
  let z := complexProjectiveAffineCoordinates I ⟨p.baseMap x,p.image_mem a x⟩
  have hinv : (complexProjectiveAffineInverse I z).val = p.baseMap x :=
    congrArg Subtype.val (complexProjectiveAffineInverse_coordinates I ⟨p.baseMap x,p.image_mem a x⟩)
  have hy : complexProjectiveRealChart n I (p.baseMap x) = realify n z := by
    change realify n (complexProjectiveOpenChart I (p.baseMap x)) = _
    rw [openChart_apply I _ (p.image_mem a x)]
  have hraw : chartRaw p a x = complexProjectiveAffineRawVector I z := rfl
  have hJ : complexProjectiveAffineRawVector I z J ≠ 0 := by
    intro h0
    have hm : (complexProjectiveAffineInverse I z).val ∈ complexProjectiveChartDomain (n+1) J := by
      rw [hinv]
      exact p.image_mem b x
    have hm' : 0<(complexLineProjectionMatrix (complexProjectiveAffineUnitVector I z) J J).re := hm
    rw [complexLineProjectionMatrix_diag,Complex.ofReal_re,Complex.normSq_pos] at hm'
    apply hm'
    change complexProjectiveAffineRawVector I z J/(complexProjectiveAffineRadius z:ℂ) = 0
    rw [h0,zero_div]
  let u := (realify n).symm fun k => v (Fin.castAdd 2 k)
  let D := transitionDerivative I J z u
  have hnext : chartRaw p b x = (complexProjectiveAffineRawVector I z J)⁻¹ •
      complexProjectiveAffineRawVector I z := by
    have hc : complexProjectiveAffineCoordinates J ⟨p.baseMap x,p.image_mem b x⟩ = fun k =>
        ((complexProjectiveAffineRawVector I z J)⁻¹ • complexProjectiveAffineRawVector I z)
          (J.succAbove k) := by
      funext k
      rw [complexProjectiveAffineCoordinates_eq J ⟨p.baseMap x,p.image_mem b x⟩
        (complexProjectiveAffineUnitVector I z) hinv k]
      change (complexProjectiveAffineRawVector I z (J.succAbove k)/(complexProjectiveAffineRadius z:ℂ))/
        (complexProjectiveAffineRawVector I z J/(complexProjectiveAffineRadius z:ℂ)) = _
      rw [div_div_div_cancel_right₀ (Complex.ofReal_ne_zero.mpr (complexProjectiveAffineRadius_pos z).ne'),
        Pi.smul_apply,smul_eq_mul,div_eq_inv_mul]
    change complexProjectiveAffineRawVector J
      (complexProjectiveAffineCoordinates J ⟨p.baseMap x,p.image_mem b x⟩) = _
    rw [hc]
    funext l
    refine Fin.succAboveCases J ?_ (fun k => ?_) l
    · rw [complexProjectiveAffineRawVector_same,Pi.smul_apply,smul_eq_mul,inv_mul_cancel₀ hJ]
    · rw [complexProjectiveAffineRawVector_other]
  let w := fderiv ℝ (transitionChart I J) (complexProjectiveRealChart n I (p.baseMap x))
    (fun k => v (Fin.castAdd 2 k))
  let v' : Fiber (2*(n+1)) := Fin.append (m := 2*n) (n := 2) w (fun k => v (Fin.natAdd (2*n) k))
  have hw : w = realify n (fun k => D (J.succAbove k)) := by
    change fderiv ℝ (transitionChart I J) (complexProjectiveRealChart n I (p.baseMap x)) _ = _
    rw [hy,fderiv_transitionChart I J z hJ]
  have he : extraScalar v' = extraScalar v := by
    apply Complex.ext
    · exact Fin.append_right (m := 2*n) (n := 2) w (fun k => v (Fin.natAdd (2*n) k)) 0
    · exact Fin.append_right (m := 2*n) (n := 2) w (fun k => v (Fin.natAdd (2*n) k)) 1
  have hv' : chartVelocity J v' = D := by
    have h1 : (fun k : Fin (2*n) => v' (Fin.castAdd 2 k)) = w := by
      funext k
      exact Fin.append_left (m := 2*n) (n := 2) w _ k
    rw [chartVelocity,h1,hw,(realify n).symm_apply_apply]
    funext l
    refine Fin.succAboveCases J ?_ (fun k => ?_) l
    · rw [Fin.insertNth_apply_same]
      exact (transitionDerivative_apply I J z u hJ).symm
    · rw [Fin.insertNth_apply_succAbove]
  have hvel : chartVelocity I v = rawLinear I u := rfl
  have hframe : frameMatrix I (chartRaw p a x) *ᵥ v = frameMatrix J (chartRaw p b x) *ᵥ v' := by
    rw [frameMatrix_mulVec (chartRaw_self p a x),frameMatrix_mulVec (chartRaw_self p b x),he,hv',
      hvel,hraw,hnext]
    have hN : normSum (complexProjectiveAffineRawVector I z) ≠ 0 :=
      (normSum_pos (j := I) (by rw [complexProjectiveAffineRawVector_same]; exact one_ne_zero)).ne'
    exact congrArg (ambient n) (tangentValue_rescale (inv_ne_zero hJ) hN _ _).symm
  change (leftInverse (frameMatrix J (chartRaw p b x)) * frameMatrix I (chartRaw p a x)) *ᵥ v = v'
  rw [← mulVec_mulVec,hframe,mulVec_mulVec,leftInverse_mul,one_mulVec]
  exact frameMatrix_independent (chartRaw_self p b x)

theorem append_two (d : ℕ) (x : Fin d → ℝ) (y : Fin 2 → ℝ) :
    Fin.append x y = Fin.snoc (α := fun _ => ℝ) (Fin.snoc (α := fun _ => ℝ) x (y 0)) (y 1) := by
  funext k
  refine Fin.lastCases (n := d+1) ?_ (fun k => ?_) k
  · rw [Fin.snoc_last]
    exact Fin.append_right x y 1
  · rw [Fin.snoc_castSucc]
    refine Fin.lastCases (n := d) ?_ (fun k => ?_) k
    · rw [Fin.snoc_last]
      exact Fin.append_right x y 0
    · rw [Fin.snoc_castSucc]
      exact Fin.append_left x y k

theorem cochain_stabilize {d q : ℕ} {c : LinearStableCochain q} (hc : IsLinearStableCocycle c)
    {g : LinearBarSimplex d ⦋q⦌} (hg : IsLinearBarSimplex g) {K : LinearBarSimplex (d+2) ⦋q⦌}
    (hK : IsLinearBarSimplex K)
    (h : ∀ i j x (v : Fiber (d+2)), K i j x *ᵥ v =
      Fin.append (m := d) (n := 2) (g i j x *ᵥ fun k => v (Fin.castAdd 2 k))
        fun k => v (Fin.natAdd d k)) :
    c d g = c (d+2) K := by
  let H : LinearBarSimplex (d+1) ⦋q⦌ := fun i j =>
    ⟨fun x => (K i j x).submatrix Fin.castSucc Fin.castSucc,
      (K i j).continuous.matrix_submatrix _ _⟩
  have hsub (i j : Fin (⦋q⦌.len+1)) (x : Weight ⦋q⦌) (u : Fiber (d+1)) (a : Fin (d+1)) :
      (H i j x *ᵥ u) a = (K i j x *ᵥ Fin.snoc (α := fun _ => ℝ) u 0) a.castSucc := by
    change ∑ b, K i j x a.castSucc b.castSucc * u b =
      ∑ b, K i j x a.castSucc b * Fin.snoc (α := fun _ => ℝ) u 0 b
    rw [Fin.sum_univ_castSucc (n := d+1)]
    simp only [Fin.snoc_castSucc,Fin.snoc_last,mul_zero,add_zero]
  have hK0 (i j : Fin (⦋q⦌.len+1)) (x : Weight ⦋q⦌) (u : Fiber (d+1)) :
      K i j x *ᵥ Fin.snoc (α := fun _ => ℝ) u 0 = Fin.snoc (α := fun _ => ℝ)
        (Fin.snoc (α := fun _ => ℝ) (g i j x *ᵥ Fin.init (α := fun _ => ℝ) u) (u (Fin.last d))) 0 := by
    rw [h,append_two]
    have h1 : (fun k : Fin d => Fin.snoc (α := fun _ => ℝ) u 0 (Fin.castAdd 2 k)) =
        Fin.init (α := fun _ => ℝ) u := by
      funext k
      exact Fin.snoc_castSucc (α := fun _ : Fin (d+2) => ℝ) 0 u k.castSucc
    have h2 : Fin.snoc (α := fun _ => ℝ) u 0 (Fin.natAdd d (0 : Fin 2)) = u (Fin.last d) :=
      Fin.snoc_castSucc (α := fun _ : Fin (d+2) => ℝ) 0 u (Fin.last d)
    have h3 : Fin.snoc (α := fun _ => ℝ) u 0 (Fin.natAdd d (1 : Fin 2)) = 0 :=
      Fin.snoc_last (α := fun _ : Fin (d+2) => ℝ) 0 u
    rw [h1,h2,h3]
  have hH (i j : Fin (⦋q⦌.len+1)) (x : Weight ⦋q⦌) (u : Fiber (d+1)) :
      H i j x *ᵥ u = Fin.snoc (α := fun _ => ℝ) (g i j x *ᵥ Fin.init (α := fun _ => ℝ) u)
        (u (Fin.last d)) := by
    funext a
    rw [hsub,hK0,Fin.snoc_castSucc]
  have hHlin : IsLinearBarSimplex H := by
    refine ⟨fun i x => ?_,fun i j l x => ?_⟩
    · change (K i i x).submatrix Fin.castSucc Fin.castSucc = 1
      rw [hK.1,Matrix.submatrix_one _ (Fin.castSucc_injective _)]
    · refine ext_of_mulVec_single fun b => ?_
      rw [← mulVec_mulVec]
      funext a
      rw [hsub,hsub,hK.2 i j l x,← mulVec_mulVec]
      congr 2
      rw [hK0,hH]
  refine (hc.1 d g H hg hHlin hH).trans (hc.1 (d+1) H K hHlin hK fun i j x v => ?_)
  change K i j x *ᵥ v = Fin.snoc (α := fun _ => ℝ) (H i j x *ᵥ Fin.init (α := fun _ => ℝ) v)
    (v (Fin.last (d+1)))
  rw [h,hH,append_two]
  rfl

end ProjectiveFrame

local instance (n : ℕ) : MetricSpace (ComplexProjectiveSpace (n+1)) := complexProjectiveMetric (n+1)

open ProjectiveFrame in
theorem projectiveSmoothPullback {n q : ℕ} (C : (complexProjectiveCircleAtlas (n+1)).MetricCover)
    (M : ClosedOrientedManifold.{0} (2*n)) (f : M.space ≃ₜ ComplexProjectiveSpace (n+1))
    (hf : ∀ j, IsSmoothChart M (f.transOpenPartialHomeomorph (complexProjectiveRealChart n j)))
    (c : LinearStableCochain (q+1)) (hc : IsLinearStableCocycle c)
    (κ : simplicialFreeCohomology (additiveBarSimplicialSet RealCircle) (q+1))
    (τ : simplicialCochains (torusClassifyingSimplicialSet (n+1)) (q+1))
    (hτ : simplicialCoboundary τ = 0) (N : ℕ)
    (hκ : simplicialClassPullback (circleTorusDiagonal (n+1)) (q+1)
      (simplicialFreeCohomologyClass τ) = N • κ)
    (hn : ∃ correction : TorusBarSimplex (n+1) ⦋q⦌ → ℚ,
      ∀ (p : (torusClassifyingSimplicialSet (n+1)) _⦋q+1⦌) (g : LinearBarSimplex (2*(n+1)) ⦋q+1⦌),
        IsLinearBarSimplex g → IsLinearTorusRotation (TorusBarSimplex.ofAdditive p) g →
          c (2*(n+1)) g - τ p = ∑ l : Fin (q+2), (-1 : ℚ)^l.val *
            correction ((TorusBarSimplex.ofAdditive p).restrict (SimplexCategory.δ l))) :
    IsSmoothTangentPullback M q c (N • rationalCohomologyMap
      (TopCat.ofHom ⟨f,f.continuous⟩) (q+1)
      ((C.homologyIso (q+1)).toLinearEquiv.symm.dualMap
        (simplicialClassPullback C.classifying (q+1) κ))) := by
  let g : M.space ⟶ TopCat.of (ComplexProjectiveSpace (n+1)) := TopCat.ofHom ⟨f,f.continuous⟩
  let P := (C.homologyIso (q+1)).toLinearEquiv.symm.dualMap
    (simplicialClassPullback C.classifying (q+1) κ)
  change IsSmoothTangentPullback M q c (N • rationalCohomologyMap g (q+1) P)
  obtain ⟨b,hb⟩ := rationalCohomologyClass_surjective M.space (q+1)
    (N • rationalCohomologyMap g (q+1) P)
  let D := projectiveTransferredTangentChartCover C M f
  refine ⟨b,hb,D,fun x => hf (C.chart (f x)),?_⟩
  let j : (D.small : SSet.{0}) ⟶ C.small := projectiveTransferredSmallMap C M f
  let s := j ≫ C.chartSection
  let F := s ≫ tangentNerveMap n
  let G := s ≫ lineNerveMap n
  have hFG : SSet.Homotopy F G := frameHomotopy F G fun m z a a' x =>
    (frameMatrix_projector (chartRaw_self (s.app m z) a x)).trans
      (lineMatrix_span (s.app m z) a a' x)
  let θ : simplicialCochains (frameNerve (ambientDim n) (2*(n+1))) (q+1) := frameCochain c
  have hθ : simplicialCoboundary θ = 0 := frameCochain_closed hc
  let h := s ≫ (complexProjectiveCircleAtlas (n+1)).chartNerve_classify ≫ circleTorusDiagonal (n+1)
  obtain ⟨correction,hcorrection⟩ := hn
  let corr' : simplicialCochains (D.small : SSet.{0}) q := fun y =>
    correction (TorusBarSimplex.ofAdditive (h.app _ y))
  have hG : simplicialFreeCohomologyClass (cochainPullback G θ) =
      simplicialFreeCohomologyClass (cochainPullback h τ) := by
    refine simplicialClass_eq_of_sub_coboundary corr' (funext fun y => ?_)
    have e := hcorrection (h.app _ y) (lineFrames (s.app _ y)).cocycle
      (lineFrames (s.app _ y)).isLinearBarSimplex_cocycle (lineFrames_isTorusRotation (s.app _ y))
    refine e.trans (Finset.sum_congr rfl fun l _ => ?_)
    congr 1
    have hnat := ConcreteCategory.congr_hom (h.naturality (SimplexCategory.δ (n := q) l).op) y
    change correction _ = correction (TorusBarSimplex.ofAdditive (h.app _ ((D.small : SSet.{0}).δ l y)))
    congr 1
    refine Eq.trans ?_ (congrArg TorusBarSimplex.ofAdditive hnat.symm)
    rfl
  have hm : HomologicalComplex.homologyMap (freeSimplicialComplexMap j) (q+1) ≫
      (C.homologyIso (q+1)).hom =
        (D.homologyIso (q+1)).hom ≫ ModuleCat.ofHom (rationalHomologyMap g (q+1)) := by
    let : MetricSpace M.space := projectiveTransferredMetric M f
    exact smallSingularSubcomplexHomologyIso_map g D.U (fun x => Metric.ball x C.radius)
      D.open_U D.covers (fun _ => Metric.isOpen_ball)
      (fun x _ => Set.mem_iUnion.mpr ⟨x,Metric.mem_ball_self C.radius_pos⟩)
      (fun x => ⟨f x,projectiveTransferred_ball_map C M f x⟩) (q+1)
  have h1 : (D.homologyIso (q+1)).toLinearEquiv.dualMap (N • rationalCohomologyMap g (q+1) P) =
      simplicialClassPullback F (q+1) (simplicialFreeCohomologyClass θ) := by
    have e2 : h = (j ≫ C.classifying) ≫ circleTorusDiagonal (n+1) := rfl
    have e3 : simplicialClassPullback F (q+1) (simplicialFreeCohomologyClass θ) =
        N • simplicialClassPullback (j ≫ C.classifying) (q+1) κ := by
      have e1 : simplicialClassPullback F (q+1) (simplicialFreeCohomologyClass θ) =
          simplicialClassPullback G (q+1) (simplicialFreeCohomologyClass θ) := by
        apply LinearMap.ext
        intro z
        rw [simplicialClassPullback_apply_homology,simplicialClassPullback_apply_homology,
          freeSimplicialHomologyMap_homotopy hFG]
      rw [e1,simplicialClassPullback_classes G _ hθ,hG,
        ← simplicialClassPullback_classes h _ hτ,e2,← simplicialClassPullback_comp,hκ]
      apply LinearMap.ext
      intro z
      rw [simplicialClassPullback_apply_homology,LinearMap.smul_apply,LinearMap.smul_apply,
        simplicialClassPullback_apply_homology]
    rw [e3,← simplicialClassPullback_comp]
    apply LinearMap.ext
    intro z
    have hz : (C.homologyIso (q+1)).inv (rationalHomologyMap g (q+1)
        ((D.homologyIso (q+1)).hom z)) =
          HomologicalComplex.homologyMap (freeSimplicialComplexMap j) (q+1) z := by
      have e := ConcreteCategory.congr_hom hm z
      refine (congrArg (C.homologyIso (q+1)).inv e.symm).trans ?_
      exact ConcreteCategory.congr_hom (C.homologyIso (q+1)).hom_inv_id _
    rw [LinearMap.smul_apply,simplicialClassPullback_apply_homology j]
    change N • simplicialClassPullback C.classifying (q+1) κ
      ((C.homologyIso (q+1)).inv (rationalHomologyMap g (q+1)
        ((D.homologyIso (q+1)).hom z))) = _
    rw [hz]
  have h2 : simplicialFreeCohomologyClass (cochainPullback D.small.ι
      (simplicialCochainValues (TopCat.toSSet.obj M.space) (q+1) b.1)) =
      simplicialFreeCohomologyClass (cochainPullback F θ) := by
    rw [D.cocycleClass_pullback,hb,h1]
    exact simplicialClassPullback_classes F _ hθ
  obtain ⟨corr,hcorr⟩ := exists_coboundary_of_equal_simplicialClass _ _
    (cochainPullback_cocycle D.small.ι _ (rationalCocycle_values_closed M.space (q+1) b))
    (cochainPullback_cocycle F _ hθ) h2
  refine ⟨corr,fun y g' hg' htan => ?_⟩
  have e : c (2*n) g' = θ (F.app _ y) := by
    let p := s.app _ y
    refine cochain_stabilize hc hg' (tangentFramesOfChart p).isLinearBarSimplex_cocycle
      (fun a a' x v => ?_)
    refine (tangentFrames_cocycle p a a' x v).trans ?_
    congr 1
    have ht := htan a a' x (fun k => v (Fin.castAdd 2 k))
    refine Eq.trans ?_ ht.symm
    have hfun : (fun w => (D.chartSimplex y).charts a' (((D.chartSimplex y).charts a).symm w)) =
        transitionChart (p.charts a) (p.charts a') := by
      funext w
      change complexProjectiveRealChart n (p.charts a')
        (f (f.symm ((complexProjectiveRealChart n (p.charts a)).symm w))) = _
      rw [f.apply_symm_apply]
      rfl
    rw [hfun]
    rfl
  have h3 := congrFun hcorr y
  change simplicialCochainValues (TopCat.toSSet.obj M.space) (q+1) b.1 y.val - θ (F.app _ y) =
    _ at h3
  rw [← e] at h3
  exact h3

open ProjectiveFrame in
theorem projectiveSmoothPontryagin {n : ℕ} (C : (complexProjectiveCircleAtlas (n+1)).MetricCover)
    (M : ClosedOrientedManifold.{0} (2*n)) (f : M.space ≃ₜ ComplexProjectiveSpace (n+1))
    (hf : ∀ j, IsSmoothChart M (f.transOpenPartialHomeomorph (complexProjectiveRealChart n j)))
    (i : ℕ) :
    IsSmoothRationalPontryagin M i ((Nat.choose (n+1) (i+1)) • rationalCohomologyMap
      (TopCat.ofHom ⟨f,f.continuous⟩) (4*(i+1)) (projectiveSquaredChernPower C (i+1))) := by
  obtain ⟨c,hc,hn⟩ := exists_linearNormalizedPontryagin i
  refine ⟨c,hc,hn,?_⟩
  obtain ⟨correction,hcorrection⟩ := hn (n+1)
  exact projectiveSmoothPullback (q := 4*i+3) C M f hf c hc
    (circleSquaredChernPower (i+1)) (torusElementaryPontryaginCochain (n+1) (i+1))
    (torusElementaryPontryaginCochain_closed (n+1) (i+1)) _
    (circleTorusDiagonal_pontryagin (n+1) (i+1))
    ⟨correction,fun p g hg hr => hcorrection (TorusBarSimplex.ofAdditive p) g hg hr⟩

end Novikov
