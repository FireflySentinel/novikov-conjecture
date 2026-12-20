module

public import Novikov.ComplexProjectiveChern
public import Novikov.CircleAtlasEvaluation

@[expose] public section

noncomputable section

namespace Novikov

open Set CategoryTheory CategoryTheory.Limits Opposite Convexity HomologicalComplex
open scoped Simplicial ComplexConjugate

theorem complexProjectiveTwo_diagonal_sum (p : ComplexProjectiveSpace 2) :
    (p.val 0 0).re+(p.val 1 1).re=1 := by
  obtain ⟨v,hv⟩ := p.property
  rw [←hv,complexLineProjectionMatrix_diag,complexLineProjectionMatrix_diag,Complex.ofReal_re,Complex.ofReal_re]
  simpa [Fin.sum_univ_two] using v.property

def projectiveLineCoverSets (i : Fin 3) : Set (ComplexProjectiveSpace 2) :=
  if i=0 then complexProjectiveChartDomain 2 0∩complexProjectiveChartDomain 2 1
  else if i=1 then {p | (1/2:ℝ)<(p.val 0 0).re}
  else {p | (p.val 0 0).re<(1/2:ℝ)}

theorem projectiveLineCoverSets_open (i : Fin 3) : IsOpen (projectiveLineCoverSets i) := by
  have h : Continuous (fun p : ComplexProjectiveSpace 2 => (p.val 0 0).re) :=
    Complex.continuous_re.comp ((continuous_apply 0).comp ((continuous_apply 0).comp continuous_subtype_val))
  fin_cases i
  · exact (complexProjectiveChartDomain_open 2 0).inter (complexProjectiveChartDomain_open 2 1)
  · exact isOpen_lt continuous_const h
  · exact isOpen_lt h continuous_const

theorem projectiveLineCoverSets_cover : (Set.univ : Set (ComplexProjectiveSpace 2))⊆⋃ i,projectiveLineCoverSets i := by
  intro p _
  apply Set.mem_iUnion.mpr
  by_cases hi : (1/2:ℝ)<(p.val 0 0).re
  · exact ⟨1,hi⟩
  by_cases hj : (p.val 0 0).re<(1/2:ℝ)
  · exact ⟨2,hj⟩
  have he := complexProjectiveTwo_diagonal_sum p
  exact ⟨0,⟨by change 0<(p.val 0 0).re; linarith,by change 0<(p.val 1 1).re; linarith⟩⟩

def projectiveLineCover : (complexProjectiveCircleAtlas 2).OpenCover (Fin 3) where
  sets := projectiveLineCoverSets
  open_sets := projectiveLineCoverSets_open
  cover := projectiveLineCoverSets_cover
  chart p := if (1/2:ℝ)≤(p.val 0 0).re then 0 else 1
  chart_mem i p hp q hq := by
    fin_cases i
    · change q∈complexProjectiveChartDomain 2 (if (1/2:ℝ)≤(p.val 0 0).re then 0 else 1)
      have he : q∈complexProjectiveChartDomain 2 0∩complexProjectiveChartDomain 2 1 := hq
      split_ifs
      · exact he.1
      · exact he.2
    · have hp' : (1/2:ℝ)<(p.val 0 0).re := hp
      have hq' : (1/2:ℝ)<(q.val 0 0).re := hq
      change q∈complexProjectiveChartDomain 2 (if (1/2:ℝ)≤(p.val 0 0).re then 0 else 1)
      rw [ite_eq_left hp'.le]
      change 0<(q.val 0 0).re
      linarith
    · have hp' : (p.val 0 0).re<(1/2:ℝ) := hp
      have hq' : (q.val 0 0).re<(1/2:ℝ) := hq
      change q∈complexProjectiveChartDomain 2 (if (1/2:ℝ)≤(p.val 0 0).re then 0 else 1)
      rw [ite_eq_right (not_le.mpr hp')]
      change 0<(q.val 1 1).re
      linarith [complexProjectiveTwo_diagonal_sum q]

theorem projectiveLineCover_firstChern : projectiveLineCover.firstChern=complexProjectiveFirstChernClass 1 := by
  let : MetricSpace (ComplexProjectiveSpace 2) := complexProjectiveMetric 2
  let C := (complexProjectiveCircleAtlas 2).metricCover
  change projectiveLineCover.firstChern=C.firstChern
  rw [C.firstChern_toOpenCover]
  exact projectiveLineCover.firstChern_independent C.toOpenCover

def projectiveEquatorPoint (z : Circle) : ComplexProjectiveSpace 2 :=
  (complexProjectiveAffineInverse (0:Fin 2) (fun _ : Fin 1 => (z:ℂ))).val

theorem projectiveEquatorPoint_continuous : Continuous projectiveEquatorPoint :=
  continuous_subtype_val.comp ((complexProjectiveAffineInverse_continuous (0:Fin 2)).comp
    (continuous_pi fun _ => continuous_subtype_val))

theorem projectiveEquatorPoint_diag0 (z : Circle) : ((projectiveEquatorPoint z).val 0 0).re=1/2 := by
  rw [show ((projectiveEquatorPoint z).val 0 0).re=1/(1+∑ i : Fin 1,Complex.normSq (z:ℂ)) from complexProjectiveAffineInverse_diagonal _ _]
  norm_num [Fin.sum_univ_one]

theorem projectiveEquatorPoint_diag1 (z : Circle) : ((projectiveEquatorPoint z).val 1 1).re=1/2 := by
  linarith [complexProjectiveTwo_diagonal_sum (projectiveEquatorPoint z),projectiveEquatorPoint_diag0 z]

theorem projectiveEquatorPoint_mem (z : Circle) (i : Fin 2) : projectiveEquatorPoint z∈complexProjectiveChartDomain 2 i := by
  fin_cases i
  · change 0<((projectiveEquatorPoint z).val 0 0).re
    rw [projectiveEquatorPoint_diag0]; norm_num
  · change 0<((projectiveEquatorPoint z).val 1 1).re
    rw [projectiveEquatorPoint_diag1]; norm_num

theorem projectiveEquatorPoint_diag_real (z : Circle) (i : Fin 2) : (projectiveEquatorPoint z).val i i=(((projectiveEquatorPoint z).val i i).re:ℂ) := by
  obtain ⟨v,hv⟩ := (projectiveEquatorPoint z).property
  rw [←hv,complexLineProjectionMatrix_diag,Complex.ofReal_re]

theorem projectiveEquatorPoint_offdiag (z : Circle) :
    (projectiveEquatorPoint z).val 1 0=(z:ℂ)*(projectiveEquatorPoint z).val 0 0 := by
  let v := complexProjectiveAffineUnitVector (0:Fin 2) (fun _ : Fin 1 => (z:ℂ))
  have h₀ : v.val 0=1/(complexProjectiveAffineRadius (fun _ : Fin 1 => (z:ℂ)):ℂ) := by
    change complexProjectiveAffineRawVector (0:Fin 2) (fun _ : Fin 1 => (z:ℂ)) 0/_=_
    rw [complexProjectiveAffineRawVector_same]
  have h₁ : v.val 1=(z:ℂ)/(complexProjectiveAffineRadius (fun _ : Fin 1 => (z:ℂ)):ℂ) := by
    change complexProjectiveAffineRawVector (0:Fin 2) (fun _ : Fin 1 => (z:ℂ)) ((0:Fin 2).succAbove (0:Fin 1))/_=_
    rw [complexProjectiveAffineRawVector_other]
  change v.val 1*conj (v.val 0)=(z:ℂ)*(v.val 0*conj (v.val 0))
  rw [h₀,h₁]
  ring

theorem projectiveEquatorTransition (z : Circle) :
    complexProjectiveTransitionCircle 0 1 ⟨projectiveEquatorPoint z,projectiveEquatorPoint_mem z 0,projectiveEquatorPoint_mem z 1⟩=z⁻¹ := by
  let p := projectiveEquatorPoint z
  let g := complexProjectiveTransitionCircle 0 1 ⟨p,projectiveEquatorPoint_mem z 0,projectiveEquatorPoint_mem z 1⟩
  have h := complexProjectiveTransitionCircle_section 0 1 ⟨p,projectiveEquatorPoint_mem z 0,projectiveEquatorPoint_mem z 1⟩
  have hcoord := congrArg (fun v : UnitComplexVector 2 => v.val 1) h
  change (g:ℂ)*(complexProjectiveChartLift 0 ⟨p,projectiveEquatorPoint_mem z 0⟩).val 1=
    (complexProjectiveChartLift 1 ⟨p,projectiveEquatorPoint_mem z 1⟩).val 1 at hcoord
  have h₁ : (complexProjectiveChartLift 1 ⟨p,projectiveEquatorPoint_mem z 1⟩).val 1=(Real.sqrt (1/2):ℂ) := by
    rw [complexProjectiveChartLift_coordinate,projectiveEquatorPoint_diag1]
  have h₀ : (complexProjectiveChartLift 0 ⟨p,projectiveEquatorPoint_mem z 0⟩).val 1=(z:ℂ)*(Real.sqrt (1/2):ℂ) := by
    change p.val 1 0/(Real.sqrt (p.val 0 0).re:ℂ)=_
    rw [projectiveEquatorPoint_offdiag,projectiveEquatorPoint_diag_real z 0,projectiveEquatorPoint_diag0]
    rw [mul_div_assoc,←Complex.ofReal_div]
    have he : (1/2:ℝ)/Real.sqrt (1/2)=Real.sqrt (1/2) :=
      (div_eq_iff (Real.sqrt_pos.mpr (by norm_num)).ne').mpr (Real.mul_self_sqrt (by norm_num)).symm
    rw [Complex.ofReal_re,he]
  rw [h₀,h₁] at hcoord
  apply Circle.ext
  rw [←mul_assoc] at hcoord
  have he : (g:ℂ)*(z:ℂ)=1 := mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr
    (Real.sqrt_pos.mpr (show 0<(1/2:ℝ) by norm_num)).ne') (hcoord.trans (one_mul _).symm)
  change (g:ℂ)=((z⁻¹:Circle):ℂ)
  rw [Circle.coe_inv,←one_div]
  exact (eq_div_iff z.coe_ne_zero).mpr he

def projectiveEquatorCirclePath : C(SimplexWeight ⦋1⦌,Circle) :=
  ⟨fun x => realCircleHomeomorph (-(realCircleQuotient (windingRealPath x))),
    realCircleHomeomorph.continuous.comp (realCircleQuotient.continuous.comp windingRealPath.continuous).neg⟩

def projectiveEquatorBasePath : C(SimplexWeight ⦋1⦌,ComplexProjectiveSpace 2) :=
  (⟨projectiveEquatorPoint,projectiveEquatorPoint_continuous⟩ : C(Circle,ComplexProjectiveSpace 2)).comp projectiveEquatorCirclePath

theorem projectiveEquatorCirclePath_endpoint (i : Fin 2) : projectiveEquatorCirclePath (StdSimplex.single i)=1 := by
  change realCircleHomeomorph (-(realCircleQuotient (windingRealPath (StdSimplex.single i))))=1
  fin_cases i
  · have h : windingRealPath (StdSimplex.single (0:Fin 2))=0 := by simpa using windingRealPath_single (0:Fin 2)
    change realCircleHomeomorph (-(realCircleQuotient (windingRealPath (StdSimplex.single (0:Fin 2)))))=1
    rw [h,show realCircleQuotient 0=0 from AddCircle.coe_zero 1,neg_zero,realCircleHomeomorph_zero]
  · have h : windingRealPath (StdSimplex.single (1:Fin 2))=1 := by simpa using windingRealPath_single (1:Fin 2)
    change realCircleHomeomorph (-(realCircleQuotient (windingRealPath (StdSimplex.single (1:Fin 2)))))=1
    rw [h,show realCircleQuotient 1=0 from AddCircle.coe_period 1,neg_zero,realCircleHomeomorph_zero]

theorem projectiveEquatorBasePath_endpoint : projectiveEquatorBasePath (StdSimplex.single (0:Fin 2))=
    projectiveEquatorBasePath (StdSimplex.single (1:Fin 2)) := by
  change projectiveEquatorPoint (projectiveEquatorCirclePath (StdSimplex.single 0))=
    projectiveEquatorPoint (projectiveEquatorCirclePath (StdSimplex.single 1))
  rw [projectiveEquatorCirclePath_endpoint,projectiveEquatorCirclePath_endpoint]

theorem projectiveEquatorBasePath_mem (i : Fin 2) (x : SimplexWeight ⦋1⦌) :
    projectiveEquatorBasePath x∈complexProjectiveChartDomain 2 i := projectiveEquatorPoint_mem _ i

theorem realCircleHomeomorph_neg_inv (a : RealCircle) : (realCircleHomeomorph (-a))⁻¹=realCircleHomeomorph a := by
  have he := realCircleHomeomorph_add a (-a)
  rw [add_neg_cancel,realCircleHomeomorph_zero] at he
  calc
    _=(realCircleHomeomorph a*realCircleHomeomorph (-a))*(realCircleHomeomorph (-a))⁻¹ := by rw [←he,one_mul]
    _=_ := mul_inv_cancel_right _ _

theorem projectiveEquatorAtlasTransition (x : SimplexWeight ⦋1⦌) :
    (complexProjectiveCircleAtlas 2).transition 0 1 ⟨projectiveEquatorBasePath x,projectiveEquatorBasePath_mem 0 x,projectiveEquatorBasePath_mem 1 x⟩=
      realCircleQuotient (windingRealPath x) := by
  apply realCircleHomeomorph.injective
  change realCircleHomeomorph (realCircleHomeomorph.symm (complexProjectiveTransitionCircle 0 1
    ⟨projectiveEquatorPoint (projectiveEquatorCirclePath x),projectiveEquatorPoint_mem _ _,projectiveEquatorPoint_mem _ _⟩))=_
  rw [realCircleHomeomorph.apply_symm_apply,projectiveEquatorTransition]
  exact realCircleHomeomorph_neg_inv _

def projectiveEquatorLabeled {m : SimplexCategory} (f : m ⟶ ⦋1⦌) (labels : Fin (m.len+1)→Fin 2) :
    ↥(projectiveLineCover.decorated.obj (op m)) :=
  ⟨⟨projectiveEquatorBasePath.comp (simplexWeightsMap f),labels,fun i x => projectiveEquatorBasePath_mem (labels i) (simplexWeightsMap f x)⟩,by
    refine ⟨0,?_⟩
    change Set.range ((TopCat.of (ComplexProjectiveSpace 2)).toSSetObjEquiv (op m)
      (((TopCat.of (ComplexProjectiveSpace 2)).toSSetObjEquiv (op m)).symm (projectiveEquatorBasePath.comp (simplexWeightsMap f))))⊆projectiveLineCover.sets 0
    rw [Equiv.apply_symm_apply]
    rintro x ⟨y,rfl⟩
    exact ⟨projectiveEquatorBasePath_mem 0 (simplexWeightsMap f y),projectiveEquatorBasePath_mem 1 (simplexWeightsMap f y)⟩⟩

abbrev projectiveDecoratedSimplicialSet : SSet.{0} := projectiveLineCover.decorated

theorem projectiveEquatorLabeled_restrict {m n : SimplexCategory} (f : m⟶n) (g : n⟶⦋1⦌)
    (labels : Fin (n.len+1)→Fin 2) : projectiveDecoratedSimplicialSet.map f.op (projectiveEquatorLabeled g labels)=
      projectiveEquatorLabeled (f≫g) (labels ∘ f) := by
  apply Subtype.ext
  apply CircleAtlas.ChartSimplex.extensionality
  · change (projectiveEquatorBasePath.comp (simplexWeightsMap g)).comp (simplexWeightsMap f)=
      projectiveEquatorBasePath.comp (simplexWeightsMap (f≫g))
    rw [ContinuousMap.comp_assoc,simplexWeightsMap_comp]
  · rfl

def projectivePrismTriangleP : projectiveDecoratedSimplicialSet _⦋2⦌ :=
  projectiveEquatorLabeled (SimplexCategory.σ 0) (fun i => if i=0 then 0 else 1)

def projectivePrismTriangleQ : projectiveDecoratedSimplicialSet _⦋2⦌ :=
  projectiveEquatorLabeled (SimplexCategory.σ 1) (fun i => if i=2 then 1 else 0)

def projectiveEquatorEdge (i : Fin 2) : projectiveDecoratedSimplicialSet _⦋1⦌ :=
  projectiveEquatorLabeled (𝟙 ⦋1⦌) (fun _ => i)

def projectivePrismMixedEdge : projectiveDecoratedSimplicialSet _⦋1⦌ := projectiveEquatorLabeled (𝟙 ⦋1⦌) id

def projectivePrismEndpointEdge (i : Fin 2) : projectiveDecoratedSimplicialSet _⦋1⦌ :=
  projectiveEquatorLabeled (SimplexCategory.const ⦋1⦌ ⦋1⦌ i) id

theorem projectivePrismEndpointEdge_equal : projectivePrismEndpointEdge 0=projectivePrismEndpointEdge 1 := by
  apply Subtype.ext
  apply CircleAtlas.ChartSimplex.extensionality
  · apply ContinuousMap.ext
    intro x
    change projectiveEquatorBasePath (StdSimplex.map (fun _ : Fin 2 => (0:Fin 2)) x)=
      projectiveEquatorBasePath (StdSimplex.map (fun _ : Fin 2 => (1:Fin 2)) x)
    rw [StdSimplex.map_const,StdSimplex.map_const]
    exact projectiveEquatorBasePath_endpoint
  · rfl

theorem projectivePrismTriangleP_faces : ∀ i : Fin 3, projectiveDecoratedSimplicialSet.δ i projectivePrismTriangleP=
    if i=0 then projectiveEquatorEdge 1 else if i=1 then projectivePrismMixedEdge else projectivePrismEndpointEdge 0 := by
  intro i
  change projectiveDecoratedSimplicialSet.map (SimplexCategory.δ i).op (projectiveEquatorLabeled (SimplexCategory.σ 0) (fun i => if i=0 then 0 else 1))=_
  rw [projectiveEquatorLabeled_restrict]
  fin_cases i
  · change projectiveEquatorLabeled (SimplexCategory.δ 0≫SimplexCategory.σ 0) _=projectiveEquatorEdge 1
    have h : SimplexCategory.δ (0:Fin 3)≫SimplexCategory.σ (0:Fin 2)=𝟙 ⦋1⦌ := SimplexCategory.δ_comp_σ_self (i:=0)
    rw [h]
    unfold projectiveEquatorEdge
    congr 1
  · change projectiveEquatorLabeled (SimplexCategory.δ 1≫SimplexCategory.σ 0) _=projectivePrismMixedEdge
    have h : SimplexCategory.δ (1:Fin 3)≫SimplexCategory.σ (0:Fin 2)=𝟙 ⦋1⦌ := SimplexCategory.δ_comp_σ_succ (i:=0)
    rw [h]
    unfold projectivePrismMixedEdge
    congr 1
    funext i
    fin_cases i <;> rfl
  · change projectiveEquatorLabeled (SimplexCategory.δ 2≫SimplexCategory.σ 0) _=projectivePrismEndpointEdge 0
    have h : SimplexCategory.δ (2:Fin 3)≫SimplexCategory.σ (0:Fin 2)=SimplexCategory.const ⦋1⦌ ⦋1⦌ 0 := by ext i; fin_cases i <;> rfl
    rw [h]
    unfold projectivePrismEndpointEdge
    congr 1
    funext i
    fin_cases i <;> rfl

theorem projectivePrismTriangleQ_faces : ∀ i : Fin 3, projectiveDecoratedSimplicialSet.δ i projectivePrismTriangleQ=
    if i=0 then projectivePrismEndpointEdge 1 else if i=1 then projectivePrismMixedEdge else projectiveEquatorEdge 0 := by
  intro i
  change projectiveDecoratedSimplicialSet.map (SimplexCategory.δ i).op (projectiveEquatorLabeled (SimplexCategory.σ 1) (fun i => if i=2 then 1 else 0))=_
  rw [projectiveEquatorLabeled_restrict]
  fin_cases i
  · change projectiveEquatorLabeled (SimplexCategory.δ 0≫SimplexCategory.σ 1) _=projectivePrismEndpointEdge 1
    have h : SimplexCategory.δ (0:Fin 3)≫SimplexCategory.σ (1:Fin 2)=SimplexCategory.const ⦋1⦌ ⦋1⦌ 1 := by ext i; fin_cases i <;> rfl
    rw [h]
    unfold projectivePrismEndpointEdge
    congr 1
    funext i
    fin_cases i <;> rfl
  · change projectiveEquatorLabeled (SimplexCategory.δ 1≫SimplexCategory.σ 1) _=projectivePrismMixedEdge
    have h : SimplexCategory.δ (1:Fin 3)≫SimplexCategory.σ (1:Fin 2)=𝟙 ⦋1⦌ := SimplexCategory.δ_comp_σ_self (i:=1)
    rw [h]
    unfold projectivePrismMixedEdge
    congr 1
    funext i
    fin_cases i <;> rfl
  · change projectiveEquatorLabeled (SimplexCategory.δ 2≫SimplexCategory.σ 1) _=projectiveEquatorEdge 0
    have h : SimplexCategory.δ (2:Fin 3)≫SimplexCategory.σ (1:Fin 2)=𝟙 ⦋1⦌ := SimplexCategory.δ_comp_σ_succ (i:=1)
    rw [h]
    unfold projectiveEquatorEdge
    congr 1
    funext i
    fin_cases i <;> rfl

theorem projectivePrismTriangleP_classify : projectiveLineCover.decoratedClassify.app _ projectivePrismTriangleP=realBarTriangleP.circleQuotient := by
  change (projectivePrismTriangleP.val.classify)=realBarTriangleP.circleQuotient
  apply AdditiveBarSimplex.extensionality
  funext i
  fin_cases i
  · exact (projectivePrismTriangleP.val.classify.zero_vertex).trans (realBarTriangleP.circleQuotient.zero_vertex).symm
  · apply ContinuousMap.ext
    intro x
    exact projectiveEquatorAtlasTransition (simplexWeightsMap (SimplexCategory.σ 0) x)
  · apply ContinuousMap.ext
    intro x
    exact projectiveEquatorAtlasTransition (simplexWeightsMap (SimplexCategory.σ 0) x)

theorem projectivePrismTriangleQ_classify : projectiveLineCover.decoratedClassify.app _ projectivePrismTriangleQ=realBarTriangleQ.circleQuotient := by
  change (projectivePrismTriangleQ.val.classify)=realBarTriangleQ.circleQuotient
  apply AdditiveBarSimplex.extensionality
  funext i
  fin_cases i
  · exact (projectivePrismTriangleQ.val.classify.zero_vertex).trans (realBarTriangleQ.circleQuotient.zero_vertex).symm
  · apply ContinuousMap.ext
    intro x
    exact (complexProjectiveCircleAtlas 2).transition_self 0 ⟨projectiveEquatorBasePath (simplexWeightsMap (SimplexCategory.σ 1) x),projectiveEquatorBasePath_mem 0 _⟩
  · apply ContinuousMap.ext
    intro x
    exact projectiveEquatorAtlasTransition (simplexWeightsMap (SimplexCategory.σ 1) x)

def projectiveChartSmallCover (i : Fin 2) (j : Fin 3) : Set (complexProjectiveChartDomain 2 i) :=
  Subtype.val ⁻¹' projectiveLineCover.sets j

theorem projectiveChartSmallCover_open (i : Fin 2) (j : Fin 3) : IsOpen (projectiveChartSmallCover i j) :=
  (projectiveLineCover.open_sets j).preimage continuous_subtype_val

theorem projectiveChartSmallCover_cover (i : Fin 2) : (Set.univ : Set (complexProjectiveChartDomain 2 i))⊆⋃ j,projectiveChartSmallCover i j := by
  intro p _
  obtain ⟨j,hj⟩ := Set.mem_iUnion.mp (projectiveLineCover.cover (Set.mem_univ p.val))
  exact Set.mem_iUnion.mpr ⟨j,hj⟩

def projectiveChartSmall (i : Fin 2) : (TopCat.toSSet.obj (TopCat.of (complexProjectiveChartDomain 2 i))).Subcomplex :=
  smallSingularSubcomplex _ (projectiveChartSmallCover i)

def projectiveEquatorChartPath (i : Fin 2) : C(SimplexWeight ⦋1⦌,complexProjectiveChartDomain 2 i) :=
  ⟨fun x => ⟨projectiveEquatorBasePath x,projectiveEquatorBasePath_mem i x⟩,projectiveEquatorBasePath.continuous.subtype_mk _⟩

def projectiveEquatorChartEdge (i : Fin 2) : (projectiveChartSmall i : SSet.{0}) _⦋1⦌ :=
  ⟨((TopCat.of (complexProjectiveChartDomain 2 i)).toSSetObjEquiv (op ⦋1⦌)).symm (projectiveEquatorChartPath i),by
    refine ⟨0,?_⟩
    rw [Equiv.apply_symm_apply]
    rintro p ⟨x,rfl⟩
    exact ⟨projectiveEquatorBasePath_mem 0 x,projectiveEquatorBasePath_mem 1 x⟩⟩

theorem projectiveEquatorChartEdge_faces (i : Fin 2) : (projectiveChartSmall i : SSet.{0}).δ 0 (projectiveEquatorChartEdge i)=
    (projectiveChartSmall i : SSet.{0}).δ 1 (projectiveEquatorChartEdge i) := by
  apply Subtype.ext
  apply ((TopCat.of (complexProjectiveChartDomain 2 i)).toSSetObjEquiv (op ⦋0⦌)).injective
  apply ContinuousMap.ext
  intro x
  have h (j : Fin 2) := TopCat.toSSetObjEquiv_naturality_apply (X:=TopCat.of (complexProjectiveChartDomain 2 i))
    (SimplexCategory.δ j) (projectiveEquatorChartEdge i).val x
  change (TopCat.of (complexProjectiveChartDomain 2 i)).toSSetObjEquiv (op ⦋0⦌)
    ((TopCat.toSSet.obj (TopCat.of (complexProjectiveChartDomain 2 i))).map (SimplexCategory.δ (0:Fin 2)).op (projectiveEquatorChartEdge i).val) x =
    (TopCat.of (complexProjectiveChartDomain 2 i)).toSSetObjEquiv (op ⦋0⦌)
    ((TopCat.toSSet.obj (TopCat.of (complexProjectiveChartDomain 2 i))).map (SimplexCategory.δ (1:Fin 2)).op (projectiveEquatorChartEdge i).val) x
  rw [h 0,h 1]
  have he : (TopCat.of (complexProjectiveChartDomain 2 i)).toSSetObjEquiv (op ⦋1⦌) (projectiveEquatorChartEdge i).val=
      projectiveEquatorChartPath i := Equiv.apply_symm_apply _ _
  rw [he]
  have h₀ : (SimplexCategory.δ (0:Fin 2) : Fin 1 → Fin 2)=fun _ => 1 := by funext j; fin_cases j; rfl
  have h₁ : (SimplexCategory.δ (1:Fin 2) : Fin 1 → Fin 2)=fun _ => 0 := by funext j; fin_cases j; rfl
  rw [h₀,h₁,StdSimplex.map_const,StdSimplex.map_const]
  exact Subtype.ext projectiveEquatorBasePath_endpoint.symm

def projectiveChartDecorate (i : Fin 2) : (projectiveChartSmall i : SSet.{0})⟶projectiveDecoratedSimplicialSet where
  app n := TypeCat.ofHom fun s => ⟨⟨(⟨Subtype.val,continuous_subtype_val⟩ : C(complexProjectiveChartDomain 2 i,ComplexProjectiveSpace 2)).comp
    ((TopCat.of (complexProjectiveChartDomain 2 i)).toSSetObjEquiv n s.val),fun _ => i,fun _ x =>
      ((TopCat.of (complexProjectiveChartDomain 2 i)).toSSetObjEquiv n s.val x).property⟩,by
    obtain ⟨j,hj⟩ := s.property
    refine ⟨j,?_⟩
    change Set.range ((TopCat.of (ComplexProjectiveSpace 2)).toSSetObjEquiv n
      (((TopCat.of (ComplexProjectiveSpace 2)).toSSetObjEquiv n).symm
        ((⟨Subtype.val,continuous_subtype_val⟩ : C(complexProjectiveChartDomain 2 i,ComplexProjectiveSpace 2)).comp
          ((TopCat.of (complexProjectiveChartDomain 2 i)).toSSetObjEquiv n s.val))))⊆projectiveLineCover.sets j
    rw [Equiv.apply_symm_apply]
    rintro p ⟨x,rfl⟩
    exact hj (Set.mem_range_self x)⟩
  naturality n m f := by
    apply ConcreteCategory.hom_ext
    intro s
    apply Subtype.ext
    apply CircleAtlas.ChartSimplex.extensionality
    · apply ContinuousMap.ext
      intro x
      exact congrArg Subtype.val (TopCat.toSSetObjEquiv_naturality_apply f.unop s.val x)
    · rfl

theorem projectiveChartDecorate_edge (i : Fin 2) : (projectiveChartDecorate i).app _ (projectiveEquatorChartEdge i)=projectiveEquatorEdge i := by
  apply Subtype.ext
  apply CircleAtlas.ChartSimplex.extensionality
  · apply ContinuousMap.ext
    intro x
    change (((TopCat.of (complexProjectiveChartDomain 2 i)).toSSetObjEquiv (op ⦋1⦌)
      (projectiveEquatorChartEdge i).val) x).val=projectiveEquatorBasePath (simplexWeightsMap (𝟙 ⦋1⦌) x)
    rw [show (TopCat.of (complexProjectiveChartDomain 2 i)).toSSetObjEquiv (op ⦋1⦌) (projectiveEquatorChartEdge i).val=projectiveEquatorChartPath i from Equiv.apply_symm_apply _ _,simplexWeightsMap_id]
    rfl
  · rfl

def firstChernZeroBarSimplex : AdditiveBarSimplex RealCircle ⦋2⦌ where
  vertices _ := 0
  zero_vertex := rfl

theorem projectiveChartDecorate_classify (i : Fin 2) (s : (projectiveChartSmall i : SSet.{0}) _⦋2⦌) :
    projectiveLineCover.decoratedClassify.app _ ((projectiveChartDecorate i).app _ s)=firstChernZeroBarSimplex := by
  apply AdditiveBarSimplex.extensionality
  funext j
  apply ContinuousMap.ext
  intro x
  exact (complexProjectiveCircleAtlas 2).transition_self i ⟨((TopCat.of (complexProjectiveChartDomain 2 i)).toSSetObjEquiv (op ⦋2⦌) s.val x).val,
    ((TopCat.of (complexProjectiveChartDomain 2 i)).toSSetObjEquiv (op ⦋2⦌) s.val x).property⟩

theorem freeSimplicialEval_constant_boundary (S : SSet.{0}) (z : freeSimplicialChain S 2) :
    simplicialFreeEval (fun _ : S _⦋1⦌ => (1:ℚ)) (freeSimplicialBoundary S 1 z)=simplicialFreeEval (fun _ : S _⦋2⦌ => (1:ℚ)) z := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [map_add,ha,hb]
  | single x r =>
    rw [freeSimplicialBoundary_single,map_sum]
    simp [Fin.sum_univ_three]

theorem simpFreeEval_constant (S : SSet.{0}) (n : ℕ) (r : ℚ) (z : freeSimplicialChain S n) :
    simplicialFreeEval (fun _ : S _⦋n⦌ => r) z=r*simplicialFreeEval (fun _ : S _⦋n⦌ => (1:ℚ)) z := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [map_add,ha,hb,mul_add]
  | single x s => simp [simplicialFreeEval_single,mul_comm]

end Novikov
