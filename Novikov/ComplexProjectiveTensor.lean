module

public import Novikov.ComplexProjectiveChern
public import Novikov.CircleAtlasProduct
public import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public section

noncomputable section

namespace Novikov

open Set CategoryTheory
open scoped ComplexConjugate Matrix

def unitComplexVectorTensor {m n : ℕ} (v : UnitComplexVector m) (w : UnitComplexVector n) : UnitComplexVector (m*n) :=
  ⟨fun i => v.val (finProdFinEquiv.symm i).1 * w.val (finProdFinEquiv.symm i).2,by
    simp only [Complex.normSq_mul]
    have he : (∑ i : Fin (m*n), Complex.normSq (v.val (finProdFinEquiv.symm i).1) *
          Complex.normSq (w.val (finProdFinEquiv.symm i).2)) =
        ∑ i : Fin m × Fin n, Complex.normSq (v.val i.1) * Complex.normSq (w.val i.2) :=
      Fintype.sum_equiv finProdFinEquiv.symm _ _ (fun _ => rfl)
    rw [he,Fintype.sum_prod_type]
    simp only [←Finset.mul_sum,w.property,mul_one,v.property]⟩

lemma unitComplexVectorTensor_apply {m n : ℕ} (v : UnitComplexVector m) (w : UnitComplexVector n) (i : Fin m) (j : Fin n) :
    (unitComplexVectorTensor v w).val (finProdFinEquiv (i,j)) = v.val i*w.val j := by
  change v.val (finProdFinEquiv.symm (finProdFinEquiv (i,j))).1 *
    w.val (finProdFinEquiv.symm (finProdFinEquiv (i,j))).2 = _
  rw [Equiv.symm_apply_apply]

lemma unitComplexVectorTensor_phase {m n : ℕ} (v : UnitComplexVector m) (w : UnitComplexVector n) (z t : Circle) :
    unitComplexVectorTensor (unitComplexVectorPhase z v) (unitComplexVectorPhase t w) =
      unitComplexVectorPhase (z*t) (unitComplexVectorTensor v w) := by
  apply Subtype.ext
  funext i
  change ((z:ℂ)*v.val (finProdFinEquiv.symm i).1) * ((t:ℂ)*w.val (finProdFinEquiv.symm i).2) =
    ((z:ℂ)*(t:ℂ))*(v.val (finProdFinEquiv.symm i).1*w.val (finProdFinEquiv.symm i).2)
  ring

def complexProjectiveTensorMatrix {m n : ℕ} (P : Matrix (Fin m) (Fin m) ℂ) (Q : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin (m*n)) (Fin (m*n)) ℂ :=
  fun i j => P (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm j).1 * Q (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm j).2

lemma complexProjectiveTensorMatrix_apply {m n : ℕ} (P : Matrix (Fin m) (Fin m) ℂ) (Q : Matrix (Fin n) (Fin n) ℂ)
    (i i' : Fin m) (j j' : Fin n) :
    complexProjectiveTensorMatrix P Q (finProdFinEquiv (i,j)) (finProdFinEquiv (i',j')) = P i i' * Q j j' := by
  simp [complexProjectiveTensorMatrix]

lemma complexProjectiveTensorMatrix_projection {m n : ℕ} (v : UnitComplexVector m) (w : UnitComplexVector n) :
    complexProjectiveTensorMatrix (complexLineProjectionMatrix v) (complexLineProjectionMatrix w) =
      complexLineProjectionMatrix (unitComplexVectorTensor v w) := by
  ext i j
  change (v.val (finProdFinEquiv.symm i).1 * conj (v.val (finProdFinEquiv.symm j).1)) *
      (w.val (finProdFinEquiv.symm i).2 * conj (w.val (finProdFinEquiv.symm j).2)) =
      (v.val (finProdFinEquiv.symm i).1 * w.val (finProdFinEquiv.symm i).2) *
        conj (v.val (finProdFinEquiv.symm j).1 * w.val (finProdFinEquiv.symm j).2)
  rw [map_mul]
  ring

def complexProjectiveTensor {m n : ℕ} (p : ComplexProjectiveSpace m) (q : ComplexProjectiveSpace n) :
    ComplexProjectiveSpace (m*n) :=
  ⟨complexProjectiveTensorMatrix p.val q.val,by
    obtain ⟨v,hv⟩ := p.property
    obtain ⟨w,hw⟩ := q.property
    rw [←hv,←hw,complexProjectiveTensorMatrix_projection]
    exact Set.mem_range_self (unitComplexVectorTensor v w)⟩

lemma complexProjectiveTensor_projection {m n : ℕ} (v : UnitComplexVector m) (w : UnitComplexVector n) :
    complexProjectiveTensor (complexProjectiveProjection m v) (complexProjectiveProjection n w) =
      complexProjectiveProjection (m*n) (unitComplexVectorTensor v w) :=
  Subtype.ext (complexProjectiveTensorMatrix_projection v w)

theorem complexProjectiveTensor_continuous (m n : ℕ) :
    Continuous (fun p : ComplexProjectiveSpace m × ComplexProjectiveSpace n => complexProjectiveTensor p.1 p.2) := by
  apply Continuous.subtype_mk
  apply continuous_matrix
  intro i j
  change Continuous (fun p : ComplexProjectiveSpace m × ComplexProjectiveSpace n =>
    p.1.val (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm j).1 *
      p.2.val (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm j).2)
  have hP : Continuous (fun p : ComplexProjectiveSpace m =>
      p.val (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm j).1) :=
    (continuous_apply _).comp ((continuous_apply _).comp continuous_subtype_val)
  have hQ : Continuous (fun q : ComplexProjectiveSpace n =>
      q.val (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm j).2) :=
    (continuous_apply _).comp ((continuous_apply _).comp continuous_subtype_val)
  exact (hP.comp continuous_fst).mul (hQ.comp continuous_snd)

lemma complexProjective_diag_real {n : ℕ} (p : ComplexProjectiveSpace n) (i : Fin n) : p.val i i=((p.val i i).re:ℂ) := by
  obtain ⟨v,hv⟩ := p.property
  rw [←hv,complexLineProjectionMatrix_diag,Complex.ofReal_re]

lemma complexProjectiveTensor_diag {m n : ℕ} (p : ComplexProjectiveSpace m) (q : ComplexProjectiveSpace n) (i : Fin m) (j : Fin n) :
    ((complexProjectiveTensor p q).val (finProdFinEquiv (i,j)) (finProdFinEquiv (i,j))).re =
      (p.val i i).re * (q.val j j).re := by
  change (complexProjectiveTensorMatrix p.val q.val (finProdFinEquiv (i,j)) (finProdFinEquiv (i,j))).re = _
  rw [complexProjectiveTensorMatrix_apply,complexProjective_diag_real p i,complexProjective_diag_real q j,←Complex.ofReal_mul,Complex.ofReal_re]
  simp

lemma complexProjectiveTensor_chart {m n : ℕ} (i : Fin m) (j : Fin n)
    (p : complexProjectiveChartDomain m i) (q : complexProjectiveChartDomain n j) :
    complexProjectiveTensor p.val q.val ∈ complexProjectiveChartDomain (m*n) (finProdFinEquiv (i,j)) := by
  change 0 < ((complexProjectiveTensor p.val q.val).val (finProdFinEquiv (i,j)) (finProdFinEquiv (i,j))).re
  rw [complexProjectiveTensor_diag]
  exact mul_pos p.property q.property

lemma complexProjectiveTensor_chartLift {m n : ℕ} (i : Fin m) (j : Fin n)
    (p : complexProjectiveChartDomain m i) (q : complexProjectiveChartDomain n j) :
    complexProjectiveChartLift (finProdFinEquiv (i,j)) ⟨complexProjectiveTensor p.val q.val,complexProjectiveTensor_chart i j p q⟩ =
      unitComplexVectorTensor (complexProjectiveChartLift i p) (complexProjectiveChartLift j q) := by
  apply Subtype.ext
  funext k
  obtain ⟨⟨a,b⟩,rfl⟩ := finProdFinEquiv.surjective k
  rw [unitComplexVectorTensor_apply]
  change (complexProjectiveTensorMatrix p.val.val q.val.val (finProdFinEquiv (a,b)) (finProdFinEquiv (i,j))) /
      (Real.sqrt (((complexProjectiveTensor p.val q.val).val (finProdFinEquiv (i,j)) (finProdFinEquiv (i,j))).re):ℂ) =
    (p.val.val a i/(Real.sqrt (p.val.val i i).re:ℂ))*(q.val.val b j/(Real.sqrt (q.val.val j j).re:ℂ))
  rw [complexProjectiveTensorMatrix_apply,complexProjectiveTensor_diag,Real.sqrt_mul p.property.le,Complex.ofReal_mul]
  exact (div_mul_div_comm _ _ _ _).symm

theorem complexProjectiveTensor_transition {m n : ℕ} (i i' : Fin m) (j j' : Fin n)
    (p : ↥(complexProjectiveChartDomain m i ∩ complexProjectiveChartDomain m i'))
    (q : ↥(complexProjectiveChartDomain n j ∩ complexProjectiveChartDomain n j')) :
    complexProjectiveTransitionCircle (finProdFinEquiv (i,j)) (finProdFinEquiv (i',j'))
      ⟨complexProjectiveTensor p.val q.val,complexProjectiveTensor_chart i j ⟨p.val,p.property.1⟩ ⟨q.val,q.property.1⟩,
        complexProjectiveTensor_chart i' j' ⟨p.val,p.property.2⟩ ⟨q.val,q.property.2⟩⟩ =
      complexProjectiveTransitionCircle i i' p * complexProjectiveTransitionCircle j j' q := by
  let x := complexProjectiveTensor p.val q.val
  let v := complexProjectiveChartLift (finProdFinEquiv (i,j))
    ⟨x,complexProjectiveTensor_chart i j ⟨p.val,p.property.1⟩ ⟨q.val,q.property.1⟩⟩
  let w := complexProjectiveChartLift (finProdFinEquiv (i',j'))
    ⟨x,complexProjectiveTensor_chart i' j' ⟨p.val,p.property.2⟩ ⟨q.val,q.property.2⟩⟩
  have h : complexProjectiveProjection (m*n) v = complexProjectiveProjection (m*n) w := by
    unfold v w
    rw [complexProjectiveChartLift_section,complexProjectiveChartLift_section]
  have hu := (complexProjectiveProjection_fibers v w).mp h
  apply hu.unique
  · exact complexProjectiveTransitionCircle_section _ _ _
  · have hv : v=unitComplexVectorTensor
        (complexProjectiveChartLift i ⟨p.val,p.property.1⟩)
        (complexProjectiveChartLift j ⟨q.val,q.property.1⟩) :=
      complexProjectiveTensor_chartLift i j ⟨p.val,p.property.1⟩ ⟨q.val,q.property.1⟩
    have hw : w=unitComplexVectorTensor
        (complexProjectiveChartLift i' ⟨p.val,p.property.2⟩)
        (complexProjectiveChartLift j' ⟨q.val,q.property.2⟩) :=
      complexProjectiveTensor_chartLift i' j' ⟨p.val,p.property.2⟩ ⟨q.val,q.property.2⟩
    change unitComplexVectorPhase (complexProjectiveTransitionCircle i i' p *
      complexProjectiveTransitionCircle j j' q) v=w
    rw [hv,hw,←unitComplexVectorTensor_phase,
      complexProjectiveTransitionCircle_section i i' p,complexProjectiveTransitionCircle_section j j' q]

def complexProjectiveTensorMap (m n : ℕ) :
    TopCat.of (ComplexProjectiveSpace m × ComplexProjectiveSpace n) ⟶ TopCat.of (ComplexProjectiveSpace (m*n)) :=
  TopCat.ofHom ⟨fun p => complexProjectiveTensor p.1 p.2,complexProjectiveTensor_continuous m n⟩

theorem complexProjectiveTensor_atlasMap (m n : ℕ) (i : Fin m × Fin n) (p : ComplexProjectiveSpace m × ComplexProjectiveSpace n)
    (hp : p∈((complexProjectiveCircleAtlas m).product (complexProjectiveCircleAtlas n)).base i) :
    complexProjectiveTensorMap m n p ∈ (complexProjectiveCircleAtlas (m*n)).base (finProdFinEquiv i) :=
  complexProjectiveTensor_chart i.1 i.2 ⟨p.1,hp.1⟩ ⟨p.2,hp.2⟩

theorem complexProjectiveTensor_atlasTransition (m n : ℕ) (i j : Fin m × Fin n)
    (p : ComplexProjectiveSpace m × ComplexProjectiveSpace n)
    (hi : p∈((complexProjectiveCircleAtlas m).product (complexProjectiveCircleAtlas n)).base i)
    (hj : p∈((complexProjectiveCircleAtlas m).product (complexProjectiveCircleAtlas n)).base j) :
    (complexProjectiveCircleAtlas (m*n)).transition (finProdFinEquiv i) (finProdFinEquiv j)
      ⟨complexProjectiveTensorMap m n p,complexProjectiveTensor_atlasMap m n i p hi,complexProjectiveTensor_atlasMap m n j p hj⟩ =
      ((complexProjectiveCircleAtlas m).product (complexProjectiveCircleAtlas n)).transition i j ⟨p,hi,hj⟩ := by
  apply realCircleHomeomorph.injective
  change realCircleHomeomorph (realCircleHomeomorph.symm (complexProjectiveTransitionCircle (finProdFinEquiv i) (finProdFinEquiv j) _)) =
    realCircleHomeomorph (realCircleHomeomorph.symm (complexProjectiveTransitionCircle i.1 j.1 ⟨p.1,hi.1,hj.1⟩) +
      realCircleHomeomorph.symm (complexProjectiveTransitionCircle i.2 j.2 ⟨p.2,hi.2,hj.2⟩))
  rw [realCircleHomeomorph_add,realCircleHomeomorph.apply_symm_apply,realCircleHomeomorph.apply_symm_apply,realCircleHomeomorph.apply_symm_apply]
  exact complexProjectiveTensor_transition i.1 j.1 i.2 j.2 ⟨p.1,hi.1,hj.1⟩ ⟨p.2,hi.2,hj.2⟩

def complexProjectiveChernSize (n : ℕ) : rationalCohomology (TopCat.of (ComplexProjectiveSpace n)) 2 := by
  letI : MetricSpace (ComplexProjectiveSpace n) := complexProjectiveMetric n
  exact (complexProjectiveCircleAtlas n).metricCover.firstChern

def complexProjectiveChernCover (n : ℕ) : (complexProjectiveCircleAtlas n).OpenCover (ComplexProjectiveSpace n) := by
  letI : MetricSpace (ComplexProjectiveSpace n) := complexProjectiveMetric n
  exact (complexProjectiveCircleAtlas n).metricCover.toOpenCover

theorem complexProjectiveChernSize_cover (n : ℕ) : complexProjectiveChernSize n = (complexProjectiveChernCover n).firstChern := rfl

theorem complexProjectiveChernSize_dimension (n : ℕ) : complexProjectiveChernSize (n+1) = complexProjectiveFirstChernClass n := rfl

theorem complexProjectiveTensor_firstChern (m n : ℕ) :
    rationalCohomologyMap (complexProjectiveTensorMap m n) 2 (complexProjectiveChernSize (m*n)) =
      rationalCohomologyMap (TopCat.ofHom ContinuousMap.fst : TopCat.of (ComplexProjectiveSpace m × ComplexProjectiveSpace n) ⟶ TopCat.of (ComplexProjectiveSpace m))
        2 (complexProjectiveChernSize m) +
      rationalCohomologyMap (TopCat.ofHom ContinuousMap.snd : TopCat.of (ComplexProjectiveSpace m × ComplexProjectiveSpace n) ⟶ TopCat.of (ComplexProjectiveSpace n))
        2 (complexProjectiveChernSize n) := by
  let A := (complexProjectiveCircleAtlas m).product (complexProjectiveCircleAtlas n)
  let B := complexProjectiveCircleAtlas (m*n)
  let f := complexProjectiveTensorMap m n
  let F := CircleAtlas.chartNerveMap A B f finProdFinEquiv (complexProjectiveTensor_atlasMap m n)
  let C := complexProjectiveChernCover m
  let D := complexProjectiveChernCover n
  rw [complexProjectiveChernSize_cover,complexProjectiveChernSize_cover,complexProjectiveChernSize_cover]
  rw [CircleAtlas.OpenCover.firstChern_natural (C.product D) (complexProjectiveChernCover (m*n)) f F
    (CircleAtlas.chartNerveMap_forget _ _ _ _ _)
    (CircleAtlas.chartNerveMap_classify _ _ _ _ _ (complexProjectiveTensor_atlasTransition m n))]
  exact CircleAtlas.OpenCover.firstChern_product C D

end Novikov
