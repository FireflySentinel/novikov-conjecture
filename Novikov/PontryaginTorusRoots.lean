module

public import NovikovDefinitions.TopologicalHirzebruchClass
public import Novikov.SimplicialEvenPullback

@[expose] public section

noncomputable section

open CategoryTheory Opposite
open scoped Simplicial

namespace Novikov.PontryaginDef

def TorusBarSimplex.toAdditive {r : ℕ} {n : SimplexCategory} (p : TorusBarSimplex r n) :
    AdditiveBarSimplex (Fin r→RealCircle) n := ⟨p.vertices,p.zero_vertex⟩

def TorusBarSimplex.ofAdditive {r : ℕ} {n : SimplexCategory} (p : AdditiveBarSimplex (Fin r→RealCircle) n) :
    TorusBarSimplex r n := ⟨p.vertices,p.zero_vertex⟩

theorem TorusBarSimplex.toAdditive_ofAdditive {r : ℕ} {n : SimplexCategory}
    (p : AdditiveBarSimplex (Fin r→RealCircle) n) : (TorusBarSimplex.ofAdditive p).toAdditive=p := by
  cases p
  rfl

private theorem circleRealLift_spec {n : SimplexCategory} (f : C(Weight n,CircleAdd)) (x : Weight n) :
    (circleRealLift f x : CircleAdd)=f x := by
  classical
  unfold circleRealLift
  by_cases hf : f=0
  · subst f
    simp only [ite_true,ContinuousMap.zero_apply,AddCircle.coe_zero]
  · rw [ite_eq_right hf]
    exact (circleLiftData f).property x

private theorem circleRealLift_zero (n : SimplexCategory) :
    circleRealLift (0 : C(Weight n,CircleAdd))=0 := by
  classical
  simp only [circleRealLift,ite_true]

private def normalizedBarLift {n : SimplexCategory} (p : AdditiveBarSimplex CircleAdd n) :
    AdditiveBarSimplex ℝ n where
  vertices j := circleRealLift (p.vertices j)
  zero_vertex := by rw [p.zero_vertex,circleRealLift_zero]

private theorem normalizedBarLift_quotient {n : SimplexCategory} (p : AdditiveBarSimplex CircleAdd n) :
    (normalizedBarLift p).circleQuotient=p := by
  apply AdditiveBarSimplex.extensionality
  funext j
  apply ContinuousMap.ext
  intro x
  exact circleRealLift_spec (p.vertices j) x

private def normalizedBarEdgeValue (p : (additiveBarSimplicialSet CircleAdd) _⦋1⦌) : ℝ :=
  realBarEdgeValue (normalizedBarLift p)

private theorem normalizedBarFaceDifference_integer (p : (additiveBarSimplicialSet CircleAdd) _⦋2⦌)
    (j : Fin 3) :
    ∃ a : ℤ, realBarEdgeValue ((additiveBarSimplicialSet ℝ).δ j (normalizedBarLift p))-
      normalizedBarEdgeValue ((additiveBarSimplicialSet CircleAdd).δ j p)=a := by
  apply realBarEdgeValue_difference
  let a : AdditiveBarSimplex CircleAdd ⦋2⦌ := p
  let f : ⦋1⦌ ⟶ ⦋2⦌ := SimplexCategory.δ j
  exact (AdditiveBarSimplex.circleQuotient_restrict f (normalizedBarLift a)).trans
    ((congrArg (AdditiveBarSimplex.restrict f) (normalizedBarLift_quotient a)).trans
      (normalizedBarLift_quotient (a.restrict f)).symm)

private def normalizedFirstChern : simplicialCochains (additiveBarSimplicialSet CircleAdd) 2 :=
  fun p => ∑ j : Fin 3,(-1:ℚ)^j.val * (Int.floor
    (realBarEdgeValue ((additiveBarSimplicialSet ℝ).δ j (normalizedBarLift p))-
      normalizedBarEdgeValue ((additiveBarSimplicialSet CircleAdd).δ j p)):ℚ)

private theorem normalizedFirstChern_real (p : (additiveBarSimplicialSet CircleAdd) _⦋2⦌) :
    (normalizedFirstChern p:ℝ)=simplicialRealCoboundary realBarEdgeValue (normalizedBarLift p)-
      simplicialRealCoboundary normalizedBarEdgeValue p := by
  unfold normalizedFirstChern simplicialRealCoboundary
  push_cast
  rw [←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  obtain ⟨a,ha⟩ := normalizedBarFaceDifference_integer p j
  rw [ha,Int.floor_intCast]
  rw [←mul_sub,ha]

private def edgeLiftCorrection (p : (additiveBarSimplicialSet CircleAdd) _⦋1⦌) : ℤ :=
  (realBarEdgeValue_difference (AdditiveBarSimplex.circleLift p) (normalizedBarLift p)
    ((AdditiveBarSimplex.circleQuotient_circleLift p).trans (normalizedBarLift_quotient p).symm)).choose

private theorem edgeLiftCorrection_spec (p : (additiveBarSimplicialSet CircleAdd) _⦋1⦌) :
    (edgeLiftCorrection p:ℝ)=circleBarEdgeChoice p-normalizedBarEdgeValue p :=
  (realBarEdgeValue_difference (AdditiveBarSimplex.circleLift p) (normalizedBarLift p)
    ((AdditiveBarSimplex.circleQuotient_circleLift p).trans (normalizedBarLift_quotient p).symm)).choose_spec.symm

private theorem normalizedFirstChern_difference :
    normalizedFirstChern-firstChernCochain=simplicialCoboundary
      (fun p : (additiveBarSimplicialSet CircleAdd) _⦋1⦌ => (edgeLiftCorrection p:ℚ)) := by
  funext p
  apply Rat.cast_injective (α:=ℝ)
  change (((normalizedFirstChern p-firstChernCochain p):ℚ):ℝ)=_
  rw [Rat.cast_sub,normalizedFirstChern_real,firstChernCochain_anyLift p _ (normalizedBarLift_quotient p)]
  unfold simplicialCoboundary simplicialRealCoboundary
  push_cast
  simp_rw [edgeLiftCorrection_spec,mul_sub]
  rw [Finset.sum_sub_distrib]
  ring

private theorem firstChernRoot_representative {r : ℕ} (i : Fin r) (p : TorusBarSimplex r ⦋2⦌) :
    firstChernRoot i p=normalizedFirstChern ((torusBarProjection r i).app _ p.toAdditive) :=
  rfl

theorem firstChernRoot_difference (r : ℕ) (i : Fin r) :
    ∃ correction : simplicialCochains (torusClassifyingSimplicialSet r) 1,
      (fun p : (torusClassifyingSimplicialSet r) _⦋2⦌ =>
        firstChernRoot i (TorusBarSimplex.ofAdditive p))-torusChernRootCochain r i=
      simplicialCoboundary correction := by
  let f := torusBarProjection r i
  let a : simplicialCochains (additiveBarSimplicialSet CircleAdd) 1 := fun p => (edgeLiftCorrection p:ℚ)
  refine ⟨cochainPullback f a,?_⟩
  funext p
  let t : AdditiveBarSimplex (Fin r→RealCircle) ⦋2⦌ := p
  calc
    _ = normalizedFirstChern (f.app _ p)-firstChernCochain (f.app _ p) := by
      change firstChernRoot i (TorusBarSimplex.ofAdditive t)-firstChernCochain (f.app _ p)=_
      exact congrArg (fun z => z-firstChernCochain (f.app _ p))
        ((firstChernRoot_representative i (TorusBarSimplex.ofAdditive t)).trans
          (congrArg (fun v : AdditiveBarSimplex (Fin r→RealCircle) ⦋2⦌ => normalizedFirstChern (f.app _ v))
            (TorusBarSimplex.toAdditive_ofAdditive t)))
    _ = simplicialCoboundary a (f.app _ p) := congrFun normalizedFirstChern_difference (f.app _ p)
    _ = _ := (congrFun (simplicialCochainPullback_coboundary f a) p).symm

theorem firstChernRoot_cocycle (r : ℕ) (i : Fin r) :
    simplicialCoboundary (fun p : (torusClassifyingSimplicialSet r) _⦋2⦌ =>
      firstChernRoot i (TorusBarSimplex.ofAdditive p))=0 := by
  obtain ⟨a,ha⟩ := firstChernRoot_difference r i
  have h := sub_eq_iff_eq_add.mp ha
  rw [h]
  funext p
  change _=(0:ℚ)
  have hsq : simplicialCoboundary (simplicialCoboundary a) p=0 := by
    let z : freeSimplicialChain (torusClassifyingSimplicialSet r) 3 := Finsupp.single p 1
    have hz := simplicialFreeEval_single (simplicialCoboundary (simplicialCoboundary a)) p 1
    simp only [one_mul] at hz
    rw [←hz]
    change simplicialFreeEval (simplicialCoboundary (simplicialCoboundary a)) z=0
    rw [simplicialFreeEval_coboundary,simplicialFreeEval_coboundary,freeSimplicialBoundary_sq_zero,map_zero]
  have hc := congrFun (torusChernRootCochain_cocycle r i) p
  unfold simplicialCoboundary at ⊢
  simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib]
  change simplicialCoboundary (simplicialCoboundary a) p+
    simplicialCoboundary (torusChernRootCochain r i) p=0
  change simplicialCoboundary (torusChernRootCochain r i) p=0 at hc
  rw [hsq,hc,add_zero]


end Novikov.PontryaginDef
