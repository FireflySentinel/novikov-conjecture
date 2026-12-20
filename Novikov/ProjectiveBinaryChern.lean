module

public import Novikov.ComplexProjectiveBinaryProduct
public import Novikov.ComplexProjectiveHyperplaneChern
public import Novikov.SingularCrossProductAlgebra

@[expose] public section

noncomputable section

open CategoryTheory
open scoped Polynomial BigOperators Classical TensorProduct

namespace Novikov

def binaryConstantUnitVector : UnitComplexVector 2 := complexProjectiveAffineUnitVector 0 0

theorem binaryLinearFactor_constant : binaryLinearFactor binaryConstantUnitVector=1 := by
  have h₀ : complexProjectiveAffineRawVector (0 : Fin 2) 0 0=1 := complexProjectiveAffineRawVector_same 0 0
  have h₁ : complexProjectiveAffineRawVector (0 : Fin 2) 0 1=0 := complexProjectiveAffineRawVector_other 0 0 0
  change Polynomial.C (complexProjectiveAffineRawVector (0 : Fin 2) 0 0 /
    (complexProjectiveAffineRadius (0 : Fin 1 → ℂ) : ℂ)) +
      Polynomial.C (complexProjectiveAffineRawVector (0 : Fin 2) 0 1 /
        (complexProjectiveAffineRadius (0 : Fin 1 → ℂ) : ℂ)) * Polynomial.X = 1
  rw [h₀,h₁]
  simp [complexProjectiveAffineRadius]

def binaryConstantPoint : ComplexProjectiveSpace 2 := complexProjectiveProjection 2 binaryConstantUnitVector

def projectiveBinaryAxis {n : ℕ} (i : Fin n) :
    TopCat.of (ComplexProjectiveSpace 2) ⟶ TopCat.of (Fin n → ComplexProjectiveSpace 2) :=
  TopCat.ofHom ⟨fun p j => if j=i then p else binaryConstantPoint,by
    apply continuous_pi
    intro j
    split_ifs
    · exact continuous_id
    · exact continuous_const⟩

def complexProjectiveFirstLineVector : (n : ℕ) → (v : UnitComplexVector 2) → UnitComplexVector (n+2)
  | 0, v => v
  | n+1, v => complexProjectiveHyperplaneVector (complexProjectiveFirstLineVector n v)

theorem complexProjectiveFirstLineVector_coeff (n : ℕ) (v : UnitComplexVector 2) (i : Fin (n+2)) :
    (complexProjectiveFirstLineVector n v).val i=(binaryLinearFactor v).coeff i.val := by
  induction n with
  | zero =>
    fin_cases i <;> simp [complexProjectiveFirstLineVector,binaryLinearFactor]
  | succ n ih =>
    refine Fin.lastCases ?_ (fun j => ?_) i
    · change Fin.snoc (α:=fun _ => ℂ) (complexProjectiveFirstLineVector n v).val 0 (Fin.last (n+2)) = _
      rw [Fin.snoc_last]
      have hn : 1 < (Fin.last (n+2)).val := by change 1<n+2; omega
      exact (Polynomial.coeff_eq_zero_of_natDegree_lt ((binaryLinearFactor_degree v).trans_lt hn)).symm
    · change Fin.snoc (α:=fun _ => ℂ) (complexProjectiveFirstLineVector n v).val 0 j.castSucc = _
      rw [Fin.snoc_castSucc]
      exact ih j

def complexProjectiveFirstLineInclusion :
    (n : ℕ) → TopCat.of (ComplexProjectiveSpace 2) ⟶ TopCat.of (ComplexProjectiveSpace (n+2))
  | 0 => 𝟙 _
  | n+1 => complexProjectiveFirstLineInclusion n ≫ complexProjectiveHyperplaneMap (n+2)

theorem complexProjectiveFirstLineInclusion_projection (n : ℕ) (v : UnitComplexVector 2) :
    complexProjectiveFirstLineInclusion n (complexProjectiveProjection 2 v) =
      complexProjectiveProjection (n+2) (complexProjectiveFirstLineVector n v) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change complexProjectiveHyperplaneMap (n+2) (complexProjectiveFirstLineInclusion n (complexProjectiveProjection 2 v)) = _
    rw [ih]
    exact Subtype.ext (complexProjectiveHyperplaneMatrix_projection _)

def projectiveBinaryProductMap (n : ℕ) :
    TopCat.of (Fin n → ComplexProjectiveSpace 2) ⟶ TopCat.of (ComplexProjectiveSpace (n+1)) :=
  TopCat.ofHom ⟨projectiveBinaryProduct n,projectiveBinaryProduct_continuous n⟩

theorem projectiveBinaryProduct_axis (n : ℕ) (i : Fin (n+1)) :
    projectiveBinaryAxis i ≫ projectiveBinaryProductMap (n+1) = complexProjectiveFirstLineInclusion n := by
  apply ConcreteCategory.hom_ext
  intro p
  obtain ⟨v,rfl⟩ := complexProjectiveProjection_surjective 2 p
  let w := fun j : Fin (n+1) => if j=i then v else binaryConstantUnitVector
  have hw : projectiveBinaryAxis i (complexProjectiveProjection 2 v)=projectiveFactorProjections (n+1) w := by
    funext j
    change (if j=i then complexProjectiveProjection 2 v else binaryConstantPoint)=complexProjectiveProjection 2 (w j)
    by_cases h : j=i <;> simp [w,h,binaryConstantPoint]
  change projectiveBinaryProduct (n+1) (projectiveBinaryAxis i (complexProjectiveProjection 2 v)) = _
  rw [hw,projectiveBinaryProduct_projection,complexProjectiveFirstLineInclusion_projection]
  have hp : binaryProductPolynomial w=binaryLinearFactor v := by
    unfold binaryProductPolynomial
    rw [Finset.prod_eq_single i]
    · simp [w]
    · intro j _ hj
      simp [w,hj,binaryLinearFactor_constant]
    · simp
  have hvec : binaryProductCoefficients w=(complexProjectiveFirstLineVector n v).val := by
    funext j
    change (binaryProductPolynomial w).coeff j.val=(complexProjectiveFirstLineVector n v).val j
    rw [hp,complexProjectiveFirstLineVector_coeff]
  exact (projectiveRawPoint_congr hvec _ (unitComplexVector_val_ne_zero _)).trans
    (projectiveRawPoint_unit _ _)

def projectiveFactorSplit (n : ℕ) :
    (Fin (n+1) → ComplexProjectiveSpace 2) ≃ₜ (ComplexProjectiveSpace 2 × (Fin n → ComplexProjectiveSpace 2)) where
  toFun p := (p 0,Fin.tail p)
  invFun p := Fin.cons (α:=fun _ : Fin (n+1) => ComplexProjectiveSpace 2) p.1 p.2
  left_inv p := Fin.cons_self_tail p
  right_inv p := by
    let x := Fin.cons (α:=fun _ : Fin (n+1) => ComplexProjectiveSpace 2) p.1 p.2
    change (x 0,Fin.tail x)=p
    apply Prod.ext
    · change x 0=p.1
      exact Fin.cons_zero (α:=fun _ : Fin (n+1) => ComplexProjectiveSpace 2) p.1 p.2
    · exact Fin.tail_cons (α:=fun _ : Fin (n+1) => ComplexProjectiveSpace 2) p.1 p.2
  continuous_toFun := (continuous_apply 0).prodMk (continuous_pi fun j => continuous_apply j.succ)
  continuous_invFun := by
    apply continuous_pi
    intro j
    refine Fin.cases ?_ (fun i => ?_) j
    · simpa only [Fin.cons_zero] using (continuous_fst : Continuous (Prod.fst : (ComplexProjectiveSpace 2 × (Fin n → ComplexProjectiveSpace 2)) → _))
    · simpa only [Fin.cons_succ] using! (continuous_apply i).comp
        (continuous_snd : Continuous (Prod.snd : (ComplexProjectiveSpace 2 × (Fin n → ComplexProjectiveSpace 2)) → _))

def singularProductFiniteKunneth (X Y : TopCat.{0}) (q : ℕ) :
    rationalHomology (topologicalProduct X Y) q ≃ₗ[ℚ]
      (∀ i : Fin (q+1), rationalHomology X i.val ⊗[ℚ] rationalHomology Y (q-i.val)) :=
  (singularKunnethEquiv X Y q).trans
    (gradedBidegreeFiniteEquiv (fun i j => rationalHomology X i ⊗[ℚ] rationalHomology Y j) q)

theorem singularProductHomology_finrank (X Y : TopCat.{0}) (q : ℕ)
    [∀ d, FiniteDimensional ℚ (rationalHomology X d)] [∀ d, FiniteDimensional ℚ (rationalHomology Y d)] :
    Module.finrank ℚ (rationalHomology (topologicalProduct X Y) q) =
      ∑ i : Fin (q+1), Module.finrank ℚ (rationalHomology X i.val)*Module.finrank ℚ (rationalHomology Y (q-i.val)) := by
  rw [(singularProductFiniteKunneth X Y q).finrank_eq,Module.finrank_pi_fintype]
  exact Finset.sum_congr rfl (fun _ _ => Module.finrank_tensorProduct)

theorem complexProjectiveLineHomology_finite (q : ℕ) : FiniteDimensional ℚ (rationalHomology (complexProjectiveTop 1) q) := by
  by_cases h₀ : q=0
  · subst q
    exact (complexProjectiveHomologyZeroEquiv 1).symm.finiteDimensional
  by_cases h₂ : q=2
  · subst q
    exact (complexProjectiveHomologyEvenEquiv 1 1 (by omega)).symm.finiteDimensional
  let : Subsingleton (rationalHomology (complexProjectiveTop 1) q) := ModuleCat.isZero_iff_subsingleton.mp
    (complexProjectiveHomologyOffDegree 1 q (by omega))
  infer_instance

def projectiveFactorHomologyZeroEquiv (n : ℕ) :
    rationalHomology (TopCat.of (Fin n → ComplexProjectiveSpace 2)) 0 ≃ₗ[ℚ] ℚ := by
  letI : PathConnectedSpace (ComplexProjectiveSpace 2) := complexProjectiveSpace_pathConnected 1
  exact (asIso ((TopCat.toSSet.obj (TopCat.of (Fin n → ComplexProjectiveSpace 2))).homology₀ε rationalCoefficient)).toLinearEquiv.trans ULift.moduleEquiv

theorem projectiveFactorEmpty_homology_zero (q : ℕ) :
    Subsingleton (rationalHomology (TopCat.of (Fin 0 → ComplexProjectiveSpace 2)) (q+1)) := by
  let : PathConnectedSpace (ComplexProjectiveSpace 2) := complexProjectiveSpace_pathConnected 1
  let : Subsingleton (Fin 0 → ComplexProjectiveSpace 2) := ⟨fun a b => funext fun i => Fin.elim0 i⟩
  let : ContractibleSpace (Fin 0 → ComplexProjectiveSpace 2) := inferInstance
  exact ModuleCat.isZero_iff_subsingleton.mp (contractibleHomologySuccIsZero _ q)

def projectiveFactorSplitHomology (n q : ℕ) :
    rationalHomology (TopCat.of (Fin (n+1) → ComplexProjectiveSpace 2)) q ≃ₗ[ℚ]
      rationalHomology (topologicalProduct (complexProjectiveTop 1) (TopCat.of (Fin n → ComplexProjectiveSpace 2))) q :=
  rationalHomologyEquivOfHomotopy (projectiveFactorSplit n).toHomotopyEquiv q

theorem projectiveFactorHomology_finite (n q : ℕ) :
    FiniteDimensional ℚ (rationalHomology (TopCat.of (Fin n → ComplexProjectiveSpace 2)) q) := by
  induction n generalizing q with
  | zero =>
    cases q with
    | zero => exact (projectiveFactorHomologyZeroEquiv 0).symm.finiteDimensional
    | succ q =>
      let := projectiveFactorEmpty_homology_zero q
      infer_instance
  | succ n ih =>
    let : ∀ d, FiniteDimensional ℚ (rationalHomology (complexProjectiveTop 1) d) := complexProjectiveLineHomology_finite
    let : ∀ d, FiniteDimensional ℚ (rationalHomology (TopCat.of (Fin n → ComplexProjectiveSpace 2)) d) := ih
    let e := projectiveFactorSplitHomology n q
    exact (e.trans (singularProductFiniteKunneth (complexProjectiveTop 1) (TopCat.of (Fin n → ComplexProjectiveSpace 2)) q)).symm.finiteDimensional

theorem complexProjectiveLineHomologyOne_finrank : Module.finrank ℚ (rationalHomology (complexProjectiveTop 1) 1)=0 := by
  let : Subsingleton (rationalHomology (complexProjectiveTop 1) 1) := ModuleCat.isZero_iff_subsingleton.mp
    (complexProjectiveHomologyOffDegree 1 1 (by decide))
  exact Module.finrank_zero_of_subsingleton

theorem projectiveFactorHomologyOne_finrank (n : ℕ) :
    Module.finrank ℚ (rationalHomology (TopCat.of (Fin n → ComplexProjectiveSpace 2)) 1)=0 := by
  induction n with
  | zero =>
    let := projectiveFactorEmpty_homology_zero 0
    exact Module.finrank_zero_of_subsingleton
  | succ n ih =>
    let : ∀ d, FiniteDimensional ℚ (rationalHomology (complexProjectiveTop 1) d) := complexProjectiveLineHomology_finite
    let : ∀ d, FiniteDimensional ℚ (rationalHomology (TopCat.of (Fin n → ComplexProjectiveSpace 2)) d) := projectiveFactorHomology_finite n
    let e := projectiveFactorSplitHomology n 1
    rw [e.finrank_eq,singularProductHomology_finrank]
    simp [Fin.sum_univ_two,complexProjectiveLineHomologyOne_finrank,ih]

theorem projectiveFactorHomologyTwo_finrank (n : ℕ) :
    Module.finrank ℚ (rationalHomology (TopCat.of (Fin n → ComplexProjectiveSpace 2)) 2)=n := by
  induction n with
  | zero =>
    let := projectiveFactorEmpty_homology_zero 1
    exact Module.finrank_zero_of_subsingleton
  | succ n ih =>
    let : ∀ d, FiniteDimensional ℚ (rationalHomology (complexProjectiveTop 1) d) := complexProjectiveLineHomology_finite
    let : ∀ d, FiniteDimensional ℚ (rationalHomology (TopCat.of (Fin n → ComplexProjectiveSpace 2)) d) := projectiveFactorHomology_finite n
    let e := projectiveFactorSplitHomology n 2
    have h₀ := (complexProjectiveHomologyZeroEquiv 1).finrank_eq.trans (Module.finrank_self ℚ)
    have h₂ := (complexProjectiveHomologyEvenEquiv 1 1 (by decide)).finrank_eq.trans (Module.finrank_self ℚ)
    have hP := (projectiveFactorHomologyZeroEquiv n).finrank_eq.trans (Module.finrank_self ℚ)
    rw [e.finrank_eq,singularProductHomology_finrank]
    simp [Fin.sum_univ_three,h₀,h₂,hP,complexProjectiveLineHomologyOne_finrank,ih]

theorem rationalPullback_comp {X Y Z : TopCat.{0}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (d : ℕ) (a : rationalCohomology Z d) :
    rationalCohomologyMap f d (rationalCohomologyMap g d a)=rationalCohomologyMap (f≫g) d a := by
  apply LinearMap.ext
  intro z
  simp only [rationalCohomologyMap_apply,rationalHomologyMap_comp,LinearMap.comp_apply]

private theorem rationalPullback_id (X : TopCat.{0}) (d : ℕ) (a : rationalCohomology X d) :
    rationalCohomologyMap (𝟙 X) d a=a := by
  apply LinearMap.ext
  intro z
  exact congrArg a (LinearMap.congr_fun (rationalHomologyMap_id X d) z)

theorem rationalPullback_constant {X Y : TopCat.{0}} (y : Y) (d : ℕ) :
    rationalCohomologyMap (TopCat.ofHom (ContinuousMap.const X y)) (d+1)=0 := by
  let O : TopCat.{0} := TopCat.of PUnit
  let f : X ⟶ O := TopCat.ofHom (ContinuousMap.const X PUnit.unit)
  let g : O ⟶ Y := TopCat.ofHom (ContinuousMap.const PUnit y)
  let : Subsingleton (rationalHomology O (d+1)) := ModuleCat.isZero_iff_subsingleton.mp
    (contractibleHomologySuccIsZero O d)
  apply LinearMap.ext
  intro a
  apply LinearMap.ext
  intro z
  change a (rationalHomologyMap (f≫g) (d+1) z)=0
  rw [rationalHomologyMap_comp,LinearMap.comp_apply,
    show rationalHomologyMap f (d+1) z=0 from Subsingleton.elim _ _,map_zero,map_zero]

def projectiveFactorEvaluation {n : ℕ} (i : Fin n) :
    TopCat.of (Fin n → ComplexProjectiveSpace 2) ⟶ TopCat.of (ComplexProjectiveSpace 2) :=
  TopCat.ofHom ⟨fun x => x i,continuous_apply i⟩

theorem projectiveBinaryAxis_evaluation_eq {n : ℕ} (i : Fin n) :
    projectiveBinaryAxis i ≫ projectiveFactorEvaluation i=𝟙 _ := by
  apply ConcreteCategory.hom_ext
  intro x
  change (if i=i then x else binaryConstantPoint)=x
  rw [ite_eq_left rfl]

theorem projectiveBinaryAxis_evaluation_ne {n : ℕ} {i j : Fin n} (h : j≠i) :
    projectiveBinaryAxis i ≫ projectiveFactorEvaluation j =
      TopCat.ofHom (ContinuousMap.const (ComplexProjectiveSpace 2) binaryConstantPoint) := by
  apply ConcreteCategory.hom_ext
  intro x
  change (if j=i then x else binaryConstantPoint)=binaryConstantPoint
  rw [ite_eq_right h]

def projectiveBinaryAxisRestriction (n : ℕ) :
    rationalCohomology (TopCat.of (Fin n → ComplexProjectiveSpace 2)) 2 →ₗ[ℚ]
      (Fin n → rationalCohomology (complexProjectiveTop 1) 2) :=
  LinearMap.pi (fun i => rationalCohomologyMap (projectiveBinaryAxis i) 2)

theorem projectiveBinaryAxisRestriction_injective (n : ℕ) :
    Function.Injective (projectiveBinaryAxisRestriction n) := by
  let : FiniteDimensional ℚ (rationalHomology (TopCat.of (Fin n → ComplexProjectiveSpace 2)) 2) :=
    projectiveFactorHomology_finite n 2
  let : FiniteDimensional ℚ (rationalHomology (complexProjectiveTop 1) 2) := complexProjectiveLineHomology_finite 2
  have hline : Module.finrank ℚ (rationalCohomology (complexProjectiveTop 1) 2)=1 := by
    change Module.finrank ℚ (Module.Dual ℚ (rationalHomology (complexProjectiveTop 1) 2))=1
    rw [Subspace.dual_finrank_eq,(complexProjectiveHomologyEvenEquiv 1 1 (by decide)).finrank_eq,Module.finrank_self]
  have hdim : Module.finrank ℚ (rationalCohomology (TopCat.of (Fin n → ComplexProjectiveSpace 2)) 2)=
      Module.finrank ℚ (Fin n → rationalCohomology (complexProjectiveTop 1) 2) := by
    change Module.finrank ℚ (Module.Dual ℚ (rationalHomology (TopCat.of (Fin n → ComplexProjectiveSpace 2)) 2)) = _
    rw [Subspace.dual_finrank_eq,projectiveFactorHomologyTwo_finrank,Module.finrank_pi_fintype]
    simp [hline]
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mpr
  intro a
  refine ⟨∑ i, rationalCohomologyMap (projectiveFactorEvaluation i) 2 (a i),?_⟩
  funext j
  change rationalCohomologyMap (projectiveBinaryAxis j) 2 (∑ i, rationalCohomologyMap (projectiveFactorEvaluation i) 2 (a i))=a j
  rw [map_sum,Finset.sum_eq_single j]
  · rw [rationalPullback_comp,projectiveBinaryAxis_evaluation_eq,rationalPullback_id]
  · intro i _ hi
    rw [rationalPullback_comp,projectiveBinaryAxis_evaluation_ne hi,rationalPullback_constant
      (X:=TopCat.of (ComplexProjectiveSpace 2)) (Y:=TopCat.of (ComplexProjectiveSpace 2)) binaryConstantPoint 1,LinearMap.zero_apply]
  · simp

theorem complexProjectiveFirstLineInclusion_firstChern (n : ℕ) :
    rationalCohomologyMap (complexProjectiveFirstLineInclusion n) 2 (complexProjectiveChernSize (n+2)) =
      complexProjectiveChernSize 2 := by
  induction n with
  | zero => exact rationalPullback_id _ _ _
  | succ n ih =>
    change rationalCohomologyMap (complexProjectiveFirstLineInclusion n≫complexProjectiveHyperplaneMap (n+2)) 2
      (complexProjectiveChernSize ((n+2)+1)) = _
    rw [←rationalPullback_comp,complexProjectiveHyperplane_firstChern,ih]

theorem projectiveBinaryProduct_firstChern (n : ℕ) :
    rationalCohomologyMap (projectiveBinaryProductMap (n+1)) 2 (complexProjectiveChernSize (n+2)) =
      ∑ i : Fin (n+1), rationalCohomologyMap (projectiveFactorEvaluation i) 2 (complexProjectiveChernSize 2) := by
  apply projectiveBinaryAxisRestriction_injective (n+1)
  funext j
  change rationalCohomologyMap (projectiveBinaryAxis j) 2
    (rationalCohomologyMap (projectiveBinaryProductMap (n+1)) 2 (complexProjectiveChernSize (n+2))) =
      rationalCohomologyMap (projectiveBinaryAxis j) 2
        (∑ i : Fin (n+1), rationalCohomologyMap (projectiveFactorEvaluation i) 2 (complexProjectiveChernSize 2))
  rw [rationalPullback_comp,projectiveBinaryProduct_axis,complexProjectiveFirstLineInclusion_firstChern,
    map_sum,Finset.sum_eq_single j]
  · rw [rationalPullback_comp,projectiveBinaryAxis_evaluation_eq,rationalPullback_id]
  · intro i _ hi
    rw [rationalPullback_comp,projectiveBinaryAxis_evaluation_ne hi,rationalPullback_constant
      (X:=TopCat.of (ComplexProjectiveSpace 2)) (Y:=TopCat.of (ComplexProjectiveSpace 2)) binaryConstantPoint 1,LinearMap.zero_apply]
  · simp

end Novikov
