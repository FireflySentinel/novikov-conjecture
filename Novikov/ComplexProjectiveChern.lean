module

public import Novikov.CircleAtlas
public import Novikov.ComplexProjectiveHomology

@[expose] public section

noncomputable section

namespace Novikov

open Set CategoryTheory

def complexProjectiveTransitionCircle {n : ℕ} (i j : Fin n) :
    C(↥(complexProjectiveChartDomain n i∩complexProjectiveChartDomain n j),Circle) :=
  ⟨fun p => complexProjectiveLocalPhase i ⟨complexProjectiveChartLift j ⟨p.val,p.property.2⟩,by
      change complexProjectiveProjection n (complexProjectiveChartLift j ⟨p.val,p.property.2⟩)∈complexProjectiveChartDomain n i
      rw [complexProjectiveChartLift_section]
      exact p.property.1⟩,
    (complexProjectiveLocalPhase_continuous i).comp
      (((complexProjectiveChartLift_continuous j).comp (continuous_subtype_val.subtype_mk
        (fun p : ↥(complexProjectiveChartDomain n i∩complexProjectiveChartDomain n j) => p.property.2))).subtype_mk _)⟩

theorem complexProjectiveTransitionCircle_section {n : ℕ} (i j : Fin n)
    (p : ↥(complexProjectiveChartDomain n i∩complexProjectiveChartDomain n j)) :
    unitComplexVectorPhase (complexProjectiveTransitionCircle i j p) (complexProjectiveChartLift i ⟨p.val,p.property.1⟩)=
      complexProjectiveChartLift j ⟨p.val,p.property.2⟩ := by
  let v : ComplexProjectiveLocalTotal n i := ⟨complexProjectiveChartLift j ⟨p.val,p.property.2⟩,by
    change complexProjectiveProjection n (complexProjectiveChartLift j ⟨p.val,p.property.2⟩)∈complexProjectiveChartDomain n i
    rw [complexProjectiveChartLift_section]
    exact p.property.1⟩
  have h : complexProjectiveLocalBase i v=⟨p.val,p.property.1⟩ := Subtype.ext (complexProjectiveChartLift_section j _)
  have he := complexProjectiveLocal_restore i v
  rw [h] at he
  exact he

theorem complexProjectiveTransitionCircle_self {n : ℕ} (i : Fin n) (p : complexProjectiveChartDomain n i) :
    complexProjectiveTransitionCircle i i ⟨p.val,p.property,p.property⟩=1 := by
  have h := (complexProjectiveProjection_fibers (complexProjectiveChartLift i p) (complexProjectiveChartLift i p)).mp rfl
  exact h.unique (complexProjectiveTransitionCircle_section i i ⟨p.val,p.property,p.property⟩) (unitComplexVectorPhase_one _)

theorem complexProjectiveTransitionCircle_trans {n : ℕ} (i j k : Fin n) (p : ComplexProjectiveSpace n)
    (hi : p∈complexProjectiveChartDomain n i) (hj : p∈complexProjectiveChartDomain n j) (hk : p∈complexProjectiveChartDomain n k) :
    complexProjectiveTransitionCircle i k ⟨p,hi,hk⟩=
      complexProjectiveTransitionCircle j k ⟨p,hj,hk⟩*complexProjectiveTransitionCircle i j ⟨p,hi,hj⟩ := by
  have h : complexProjectiveProjection n (complexProjectiveChartLift i ⟨p,hi⟩)=complexProjectiveProjection n (complexProjectiveChartLift k ⟨p,hk⟩) := by
    rw [complexProjectiveChartLift_section,complexProjectiveChartLift_section]
  have hu := (complexProjectiveProjection_fibers _ _).mp h
  apply hu.unique (complexProjectiveTransitionCircle_section i k ⟨p,hi,hk⟩)
  rw [unitComplexVectorPhase_mul,complexProjectiveTransitionCircle_section i j ⟨p,hi,hj⟩]
  exact complexProjectiveTransitionCircle_section j k ⟨p,hj,hk⟩

theorem realCircleHomeomorph_add (a b : RealCircle) : realCircleHomeomorph (a+b)=realCircleHomeomorph a*realCircleHomeomorph b := by
  simp only [realCircleHomeomorph,AddCircle.homeomorphCircle_apply,AddCircle.toCircle_add]

theorem realCircleHomeomorph_zero : realCircleHomeomorph 0=1 := by
  simp only [realCircleHomeomorph,AddCircle.homeomorphCircle_apply,AddCircle.toCircle_zero]

def complexProjectiveCircleAtlas (n : ℕ) : CircleAtlas (ComplexProjectiveSpace n) (Fin n) where
  base := complexProjectiveChartDomain n
  open_base := complexProjectiveChartDomain_open n
  cover p _ := Set.mem_iUnion.mpr (complexProjectiveChartDomain_cover n p)
  transition i j := (⟨realCircleHomeomorph.symm,realCircleHomeomorph.symm.continuous⟩:C(Circle,RealCircle)).comp
    (complexProjectiveTransitionCircle i j)
  transition_self i p := by
    apply realCircleHomeomorph.injective
    change realCircleHomeomorph (realCircleHomeomorph.symm (complexProjectiveTransitionCircle i i ⟨p.val,p.property,p.property⟩))=realCircleHomeomorph 0
    rw [realCircleHomeomorph.apply_symm_apply,complexProjectiveTransitionCircle_self i p,realCircleHomeomorph_zero]
  transition_trans i j k p hi hj hk := by
    apply realCircleHomeomorph.injective
    change realCircleHomeomorph (realCircleHomeomorph.symm (complexProjectiveTransitionCircle i k ⟨p,hi,hk⟩))=
      realCircleHomeomorph (realCircleHomeomorph.symm (complexProjectiveTransitionCircle j k ⟨p,hj,hk⟩)+
        realCircleHomeomorph.symm (complexProjectiveTransitionCircle i j ⟨p,hi,hj⟩))
    rw [realCircleHomeomorph_add,realCircleHomeomorph.apply_symm_apply,
      realCircleHomeomorph.apply_symm_apply,realCircleHomeomorph.apply_symm_apply]
    exact complexProjectiveTransitionCircle_trans i j k p hi hj hk

abbrev complexProjectiveMetric (n : ℕ) : MetricSpace (ComplexProjectiveSpace n) := by
  let e : ComplexProjectiveSpace n→(Fin n→Fin n→ℂ) := fun p => p.val
  have h : Topology.IsEmbedding e := Topology.IsEmbedding.subtypeVal
  exact h.comapMetricSpace e

def complexProjectiveFirstChernClass (n : ℕ) : rationalCohomology (complexProjectiveTop n) 2 := by
  letI : MetricSpace (ComplexProjectiveSpace (n+1)) := complexProjectiveMetric (n+1)
  let A := complexProjectiveCircleAtlas (n+1)
  exact A.metricCover.firstChern

end Novikov
