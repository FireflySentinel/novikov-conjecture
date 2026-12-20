module

public import Novikov.ComplexProjectiveLine
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section

noncomputable section

open scoped Classical ComplexConjugate

namespace Novikov

def projectiveVectorNormSq {n : ℕ} (v : Fin n → ℂ) : ℝ := ∑ i, Complex.normSq (v i)

lemma projectiveVectorNormSq_pos {n : ℕ} (v : Fin n → ℂ) (hv : v ≠ 0) : 0 < projectiveVectorNormSq v := by
  obtain ⟨i,hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra! h
    exact hv (funext h)
  exact (Complex.normSq_pos.mpr hi).trans_le
    (Finset.single_le_sum (fun j _ => Complex.normSq_nonneg (v j)) (Finset.mem_univ i))

def projectiveNormalizeVector {n : ℕ} (v : Fin n → ℂ) (hv : v ≠ 0) : UnitComplexVector n :=
  ⟨fun i => v i / (Real.sqrt (projectiveVectorNormSq v) : ℂ), by
    simp_rw [Complex.normSq_div,div_eq_mul_inv,←Finset.sum_mul,Complex.normSq_ofReal]
    change projectiveVectorNormSq v * (Real.sqrt (projectiveVectorNormSq v) * Real.sqrt (projectiveVectorNormSq v))⁻¹ = 1
    rw [Real.mul_self_sqrt (projectiveVectorNormSq_pos v hv).le,mul_inv_cancel₀ (projectiveVectorNormSq_pos v hv).ne']⟩

lemma projectiveNormalizeVector_unit {n : ℕ} (v : UnitComplexVector n) (hv : v.val ≠ 0) :
    projectiveNormalizeVector v.val hv = v := by
  apply Subtype.ext
  funext i
  change v.val i / (Real.sqrt (projectiveVectorNormSq v.val) : ℂ) = v.val i
  have h : projectiveVectorNormSq v.val = 1 := v.property
  simp [h]

def NonzeroProjectiveVector (n : ℕ) := {v : Fin n → ℂ // v ≠ 0}

def projectiveRawPoint {n : ℕ} (v : Fin n → ℂ) (hv : v ≠ 0) : ComplexProjectiveSpace n :=
  complexProjectiveProjection n (projectiveNormalizeVector v hv)

lemma projectiveRawPoint_congr {n : ℕ} {v w : Fin n → ℂ} (h : v = w) (hv : v ≠ 0) (hw : w ≠ 0) :
    projectiveRawPoint v hv = projectiveRawPoint w hw := by
  cases h
  rfl

lemma projectiveRawPoint_unit {n : ℕ} (v : UnitComplexVector n) (hv : v.val ≠ 0) :
    projectiveRawPoint v.val hv = complexProjectiveProjection n v := by
  unfold projectiveRawPoint
  rw [projectiveNormalizeVector_unit]

lemma projectiveRawPoint_smul {n : ℕ} (v : Fin n → ℂ) (hv : v ≠ 0) (c : ℂ) (hc : c ≠ 0) :
    projectiveRawPoint (c • v) (smul_ne_zero hc hv) = projectiveRawPoint v hv := by
  let a := Real.sqrt (projectiveVectorNormSq v)
  let b := Real.sqrt (projectiveVectorNormSq (c • v))
  have ha : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (projectiveVectorNormSq_pos v hv)).ne'
  have hb : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (Real.sqrt_pos.mpr (projectiveVectorNormSq_pos (c • v) (smul_ne_zero hc hv))).ne'
  obtain ⟨z,hz⟩ := unitComplexVector_scalar_phase
    (projectiveNormalizeVector v hv) (projectiveNormalizeVector (c • v) (smul_ne_zero hc hv))
    (c * (a : ℂ) / (b : ℂ)) (by
      intro i
      change c*v i / (b : ℂ) = (c * (a : ℂ) / (b : ℂ)) * (v i / (a : ℂ))
      field_simp [ha,hb])
  unfold projectiveRawPoint
  rw [←hz,complexProjectiveProjection_phase]

lemma unitComplexVector_val_ne_zero {n : ℕ} (v : UnitComplexVector n) : v.val ≠ 0 := by
  obtain ⟨i,hi⟩ := unitComplexVector_nonzero v
  exact fun h => hi (congrFun h i)

lemma projectiveLinearEquiv_ne_zero {n : ℕ} (A : (Fin n→ℂ) ≃ₗ[ℂ] (Fin n→ℂ))
    {v : Fin n→ℂ} (hv : v ≠ 0) : A v ≠ 0 :=
  fun h => hv (A.injective (h.trans (map_zero A).symm))

def projectiveLinearPoint {n : ℕ} (A : (Fin n→ℂ) ≃ₗ[ℂ] (Fin n→ℂ)) (p : ComplexProjectiveSpace n) :
    ComplexProjectiveSpace n :=
  let v := (complexProjectiveProjection_surjective n p).choose
  projectiveRawPoint (A v.val) (projectiveLinearEquiv_ne_zero A (unitComplexVector_val_ne_zero v))

lemma projectiveLinearPoint_projection {n : ℕ} (A : (Fin n→ℂ) ≃ₗ[ℂ] (Fin n→ℂ)) (v : UnitComplexVector n) :
    projectiveLinearPoint A (complexProjectiveProjection n v) =
      projectiveRawPoint (A v.val) (projectiveLinearEquiv_ne_zero A (unitComplexVector_val_ne_zero v)) := by
  let w := (complexProjectiveProjection_surjective n (complexProjectiveProjection n v)).choose
  have hw : complexProjectiveProjection n w = complexProjectiveProjection n v :=
    (complexProjectiveProjection_surjective n (complexProjectiveProjection n v)).choose_spec
  obtain ⟨z,hz,_⟩ := (complexProjectiveProjection_fibers v w).mp hw.symm
  have he : w.val = (z:ℂ) • v.val := (congrArg Subtype.val hz).symm
  change projectiveRawPoint (A w.val) _ = _
  have hA : A w.val = (z : ℂ) • A v.val := by rw [he,map_smul]
  exact (projectiveRawPoint_congr hA _ (smul_ne_zero z.coe_ne_zero
    (projectiveLinearEquiv_ne_zero A (unitComplexVector_val_ne_zero v)))).trans
    (projectiveRawPoint_smul (A v.val) (projectiveLinearEquiv_ne_zero A (unitComplexVector_val_ne_zero v))
      (z : ℂ) z.coe_ne_zero)

lemma projectiveLinearPoint_raw {n : ℕ} (A : (Fin n→ℂ) ≃ₗ[ℂ] (Fin n→ℂ)) (v : Fin n→ℂ) (hv : v ≠ 0) :
    projectiveLinearPoint A (projectiveRawPoint v hv) = projectiveRawPoint (A v) (projectiveLinearEquiv_ne_zero A hv) := by
  unfold projectiveRawPoint
  rw [projectiveLinearPoint_projection]
  change projectiveRawPoint (A (fun i => v i / (Real.sqrt (projectiveVectorNormSq v) : ℂ))) _ =
    projectiveRawPoint (A v) _
  have hc : (Real.sqrt (projectiveVectorNormSq v) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (projectiveVectorNormSq_pos v hv)).ne'
  have h : (fun i => v i / (Real.sqrt (projectiveVectorNormSq v) : ℂ)) =
      (Real.sqrt (projectiveVectorNormSq v) : ℂ)⁻¹ • v := by
    funext i
    change _ = (_:ℂ) * _
    rw [div_eq_mul_inv,mul_comm]
  have hA : A (fun i => v i / (Real.sqrt (projectiveVectorNormSq v) : ℂ)) =
      (Real.sqrt (projectiveVectorNormSq v) : ℂ)⁻¹ • A v := by rw [h,map_smul]
  exact (projectiveRawPoint_congr hA _ (smul_ne_zero (inv_ne_zero hc) (projectiveLinearEquiv_ne_zero A hv))).trans
    (projectiveRawPoint_smul (A v) (projectiveLinearEquiv_ne_zero A hv) _ (inv_ne_zero hc))

lemma projectiveLinearPoint_continuous {n : ℕ} (A : (Fin n→ℂ) ≃ₗ[ℂ] (Fin n→ℂ)) :
    Continuous (projectiveLinearPoint A) := by
  have hq := (complexProjectiveProjection_continuous n).isClosedMap.isQuotientMap
    (complexProjectiveProjection_continuous n) (complexProjectiveProjection_surjective n)
  rw [hq.continuous_iff]
  have he : projectiveLinearPoint A ∘ complexProjectiveProjection n =
      fun v : UnitComplexVector n => projectiveRawPoint (A v.val) (projectiveLinearEquiv_ne_zero A (unitComplexVector_val_ne_zero v)) := by
    funext v
    exact projectiveLinearPoint_projection A v
  rw [he]
  unfold projectiveRawPoint
  apply (complexProjectiveProjection_continuous n).comp
  unfold projectiveNormalizeVector
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  have hA : Continuous (fun v : UnitComplexVector n => A v.val) :=
    A.toLinearMap.continuous_of_finiteDimensional.comp continuous_subtype_val
  have hd : Continuous (fun v : UnitComplexVector n => (Real.sqrt (projectiveVectorNormSq (A v.val)) : ℂ)) :=
    Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp
      (continuous_finsetSum _ fun j _ => Complex.continuous_normSq.comp ((continuous_apply j).comp hA)))
  exact ((continuous_apply i).comp hA).div hd (fun v =>
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (projectiveVectorNormSq_pos (A v.val)
      (projectiveLinearEquiv_ne_zero A (unitComplexVector_val_ne_zero v)))).ne')

def projectiveLinearHomeomorph {n : ℕ} (A : (Fin n→ℂ) ≃ₗ[ℂ] (Fin n→ℂ)) :
    ComplexProjectiveSpace n ≃ₜ ComplexProjectiveSpace n where
  toFun := projectiveLinearPoint A
  invFun := projectiveLinearPoint A.symm
  left_inv := by
    intro p
    obtain ⟨v,rfl⟩ := complexProjectiveProjection_surjective n p
    rw [projectiveLinearPoint_projection,projectiveLinearPoint_raw]
    exact (projectiveRawPoint_congr (A.symm_apply_apply v.val) _ (unitComplexVector_val_ne_zero v)).trans
      (projectiveRawPoint_unit v _)
  right_inv := by
    intro p
    obtain ⟨v,rfl⟩ := complexProjectiveProjection_surjective n p
    rw [projectiveLinearPoint_projection,projectiveLinearPoint_raw]
    exact (projectiveRawPoint_congr (A.apply_symm_apply v.val) _ (unitComplexVector_val_ne_zero v)).trans
      (projectiveRawPoint_unit v _)
  continuous_toFun := projectiveLinearPoint_continuous A
  continuous_invFun := projectiveLinearPoint_continuous A.symm

def projectiveCoordinateShear {n : ℕ} (j : Fin n) (u : Fin n→ℂ) (hu : u j = 0) :
    (Fin n→ℂ) ≃ₗ[ℂ] (Fin n→ℂ) where
  toFun v := v - v j • u
  invFun v := v + v j • u
  left_inv v := by
    funext i
    change v i - v j * u i + (v j - v j * u j) * u i = v i
    rw [hu,mul_zero,sub_zero]
    ring
  right_inv v := by
    funext i
    change v i + v j * u i - (v j + v j * u j) * u i = v i
    rw [hu,mul_zero,add_zero]
    ring
  map_add' v w := by
    funext i
    change (v i + w i) - (v j + w j)*u i = (v i-v j*u i)+(w i-w j*u i)
    ring
  map_smul' a v := by
    funext i
    change a*v i - (a*v j)*u i = a*(v i-v j*u i)
    ring

def projectiveCoordinateSwap {n : ℕ} (j k : Fin n) : (Fin n→ℂ) ≃ₗ[ℂ] (Fin n→ℂ) where
  toFun v := v ∘ Equiv.swap j k
  invFun v := v ∘ Equiv.swap j k
  left_inv v := by funext i; simp
  right_inv v := by funext i; simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma projectiveLinearHomeomorph_transitive_to_coordinate {n : ℕ} (p : ComplexProjectiveSpace n) (k : Fin n) :
    ∃ e : ComplexProjectiveSpace n ≃ₜ ComplexProjectiveSpace n,
      e p = projectiveRawPoint (Pi.single k (1:ℂ)) (by simp) := by
  obtain ⟨v,rfl⟩ := complexProjectiveProjection_surjective n p
  obtain ⟨j,hj⟩ := unitComplexVector_nonzero v
  let u : Fin n→ℂ := fun i => if i=j then 0 else v.val i / v.val j
  have hu : u j=0 := by simp [u]
  let A := (projectiveCoordinateShear j u hu).trans (projectiveCoordinateSwap j k)
  have hshear : projectiveCoordinateShear j u hu v.val = Pi.single j (v.val j) := by
    funext i
    by_cases hi : i=j
    · subst i
      simp [projectiveCoordinateShear,hu]
    · change v.val i - v.val j * u i = _
      rw [show u i = v.val i / v.val j by simp [u,hi]]
      rw [←mul_div_assoc,mul_div_cancel_left₀ _ hj,sub_self,Pi.single_eq_of_ne hi]
  have hA : A v.val = v.val j • Pi.single k (1:ℂ) := by
    change projectiveCoordinateSwap j k (projectiveCoordinateShear j u hu v.val) = _
    rw [hshear]
    funext i
    by_cases hi : i=k
    · subst i
      simp [projectiveCoordinateSwap]
    · have h' : Equiv.swap j k i ≠ j := by
        intro h
        have := congrArg (Equiv.swap j k) h
        exact hi (by simpa using this)
      change Pi.single (M:=fun _ : Fin n => ℂ) j (v.val j) (Equiv.swap j k i) =
        v.val j * Pi.single (M:=fun _ : Fin n => ℂ) k 1 i
      rw [Pi.single_eq_of_ne h',Pi.single_eq_of_ne hi,mul_zero]
  refine ⟨projectiveLinearHomeomorph A,?_⟩
  change projectiveLinearPoint A (complexProjectiveProjection n v) = _
  rw [projectiveLinearPoint_projection]
  have hk : Pi.single (M:=fun _ : Fin n => ℂ) k 1 ≠ 0 := by
    intro he
    have h := congrFun he k
    simp at h
  exact (projectiveRawPoint_congr hA _ (smul_ne_zero hj hk)).trans
    (projectiveRawPoint_smul _ hk (v.val j) hj)

end Novikov
