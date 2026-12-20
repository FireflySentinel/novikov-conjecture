module

public import Novikov.ComplexProjectiveRealStabilization
public import Novikov.PontryaginTorusCohomology
public import Novikov.PontryaginTangentComparison
public import Novikov.CircleChernPowers
public import Novikov.HirzebruchSpecialization

@[expose] public section

noncomputable section

open CategoryTheory Opposite Filter Set Convexity
open scoped Simplicial Matrix BigOperators DirectSum

namespace Novikov

open PontryaginDef

def complexProjectiveRealChart (n : ℕ) (i : Fin (n+1)) :
    OpenPartialHomeomorph (ComplexProjectiveSpace (n+1)) (Fiber (2*n)) :=
  (complexProjectiveOpenChart i).transHomeomorph (complexTorusRealHomeomorph n)

theorem complexProjectiveRealChart_source (n : ℕ) (i : Fin (n+1)) :
    (complexProjectiveRealChart n i).source=complexProjectiveChartDomain (n+1) i :=
  complexProjectiveOpenChart_source i

theorem complexProjectiveRealChart_target (n : ℕ) (i : Fin (n+1)) :
    (complexProjectiveRealChart n i).target=Set.univ := by
  let U : TopologicalSpace.Opens (ComplexProjectiveSpace (n+1)) :=
    ⟨complexProjectiveChartDomain (n+1) i,complexProjectiveChartDomain_open (n+1) i⟩
  let h := U.openPartialHomeomorphSubtypeCoe ⟨complexProjectiveAffineInverse i 0⟩
  change (complexTorusRealHomeomorph n).symm ⁻¹' (complexProjectiveAffineChart i).symm ⁻¹' h.source = _
  rw [show h.source=Set.univ from U.openPartialHomeomorphSubtypeCoe_source _, preimage_univ,preimage_univ]

def projectiveRealEulerCoordinates (n : ℕ) (i : Fin (n+1)) :
    OpenPartialHomeomorph (projectiveEulerBundle (n+1))
      (ComplexProjectiveSpace (n+1) × Fiber (2*(n+1))) :=
  (projectiveEulerChartCoordinates i (complexProjectiveAffineInverse i 0)).transHomeomorph
    ((Homeomorph.refl _).prodCongr (complexTorusRealHomeomorph (n+1)))

theorem projectiveRealEulerCoordinates_source (n : ℕ) (i : Fin (n+1)) :
    (projectiveRealEulerCoordinates n i).source=projectiveEulerChartSet i :=
  projectiveEulerChartCoordinates_source i (complexProjectiveAffineInverse i 0)

theorem projectiveRealEulerCoordinates_apply (n : ℕ) (i : Fin (n+1))
    (x : projectiveEulerBundle (n+1)) (h : x∈projectiveEulerChartSet i) :
    projectiveRealEulerCoordinates n i x =
      (x.val.1,complexTorusRealHomeomorph (n+1)
        (projectiveEulerFiberCoordinates x.val.1 (complexProjectiveChartLift i ⟨x.val.1,h⟩)
          (complexProjectiveChartLift_section i _) ⟨x.val.2,x.property⟩)) := by
  let e := projectiveEulerChartCoordinates i (complexProjectiveAffineInverse i 0)
  change ((e x).1,complexTorusRealHomeomorph (n+1) (e x).2)=_
  rw [show e x = _ from projectiveEulerChartCoordinates_apply i _ x h]

def projectiveRealEulerTrivialization (n : ℕ) (i : Fin (n+1)) :
    (projectiveRealEulerMicrobundle n).Trivialization where
  base := complexProjectiveChartDomain (n+1) i
  open_base := complexProjectiveChartDomain_open (n+1) i
  coordinates := projectiveRealEulerCoordinates n i
  target_eq := by
    let e := projectiveEulerChartCoordinates i (complexProjectiveAffineInverse i 0)
    let h := (Homeomorph.refl (ComplexProjectiveSpace (n+1))).prodCongr
      (complexTorusRealHomeomorph (n+1))
    change h.symm ⁻¹' e.target = _
    exact (congrArg (fun s => h.symm ⁻¹' s) (projectiveEulerChartCoordinates_target i _)).trans rfl
  projection_eq x hx := by
    have h : x∈projectiveEulerChartSet i := (projectiveRealEulerCoordinates_source n i) ▸ hx
    exact congrArg Prod.fst (projectiveRealEulerCoordinates_apply n i x h)
  section_mem x hx := by
    rw [projectiveRealEulerCoordinates_source]
    exact hx
  section_eq x hx := by
    change projectiveRealEulerCoordinates n i (projectiveEulerZero x)=(x,0)
    rw [projectiveRealEulerCoordinates_apply n i _ (show projectiveEulerZero x∈projectiveEulerChartSet i from hx)]
    apply Prod.ext
    · rfl
    · change complexTorusRealHomeomorph (n+1) ((0 : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) *ᵥ _) = 0
      rw [Matrix.zero_mulVec,complexTorusRealHomeomorph_zero]

theorem projectiveRealEulerTrivialization_transition (n : ℕ) (i j : Fin (n+1))
    (x : ComplexProjectiveSpace (n+1)) (hi : x∈complexProjectiveChartDomain (n+1) i)
    (hj : x∈complexProjectiveChartDomain (n+1) j) (v : Fiber (2*(n+1))) :
    (((projectiveRealEulerTrivialization n i).transition (projectiveRealEulerTrivialization n j)) (x,v)).2 =
      torusRotation (fun _ => realCircleHomeomorph.symm (complexProjectiveTransitionCircle i j ⟨x,hi,hj⟩)) v := by
  let s := projectiveRealEulerTrivialization n i
  let t := projectiveRealEulerTrivialization n j
  have hp : (x,v)∈s.coordinates.target := by
    rw [s.target_eq]
    exact ⟨hi,mem_univ _⟩
  let B := s.coordinates.symm (x,v)
  have hB : B∈s.coordinates.source := s.coordinates.map_target hp
  have he : s.coordinates B=(x,v) := s.coordinates.right_inv hp
  have hb : B.val.1=x := (s.projection_eq B hB).symm.trans (congrArg Prod.fst he)
  have hBi : B∈projectiveEulerChartSet i := (projectiveRealEulerCoordinates_source n i) ▸ hB
  have hBj : B∈projectiveEulerChartSet j := by
    change B.val.1∈complexProjectiveChartDomain (n+1) j
    rw [hb]
    exact hj
  let w := projectiveEulerFiberCoordinates B.val.1 (complexProjectiveChartLift i ⟨B.val.1,hBi⟩)
    (complexProjectiveChartLift_section i _) ⟨B.val.2,B.property⟩
  have hv : complexTorusRealHomeomorph (n+1) w=v :=
    congrArg Prod.snd ((projectiveRealEulerCoordinates_apply n i B hBi).symm.trans he)
  have hz : complexProjectiveTransitionCircle i j ⟨B.val.1,hBi,hBj⟩=
      complexProjectiveTransitionCircle i j ⟨x,hi,hj⟩ :=
    congrArg (complexProjectiveTransitionCircle i j) (Subtype.ext hb)
  have htransition := projectiveEulerFiberCoordinates_transition i j
    ⟨B.val.1,hBi,hBj⟩ ⟨B.val.2,B.property⟩
  change (projectiveRealEulerCoordinates n j B).2 = _
  rw [projectiveRealEulerCoordinates_apply n j B hBj,htransition,hz,
    complexTorusRealHomeomorph_smul]
  let a : Fin (n+1) → CircleAdd := fun _ => realCircleHomeomorph.symm (complexProjectiveTransitionCircle i j ⟨x,hi,hj⟩)
  change torusRotation a (complexTorusRealHomeomorph (n+1) w)=torusRotation a v
  exact congrArg (torusRotation a) hv

def circleTorusDiagonal (r : ℕ) : additiveBarSimplicialSet RealCircle ⟶ torusClassifyingSimplicialSet r :=
  additiveBarMap (show RealCircle →+ (Fin r → RealCircle) from
    ⟨⟨fun t _ => t, rfl⟩, fun _ _ => rfl⟩) (continuous_pi fun _ => continuous_id)

theorem circleTorusDiagonal_projection (r : ℕ) (i : Fin r) :
    circleTorusDiagonal r ≫ torusBarProjection r i=𝟙 _ := by
  apply NatTrans.ext
  funext m
  apply ConcreteCategory.hom_ext
  intro p
  apply AdditiveBarSimplex.extensionality
  rfl

theorem circleTorusDiagonal_firstChern (r : ℕ) (i : Fin r) :
    simplicialClassPullback (circleTorusDiagonal r) 2
      (simplicialFreeCohomologyClass (torusChernRootCochain r i)) =
        simplicialFreeCohomologyClass firstChernCochain := by
  rw [simplicialClassPullback_classes _ _ (torusChernRootCochain_cocycle r i)]
  congr 1

def circleSquaredChernPower (k : ℕ) : simplicialFreeCohomology circleBarSet (4*k) :=
  match k with
  | 0 => simplicialClassUnit _
  | k+1 => simplicialClassCupAt (show 4+4*k=4*(k+1) from by omega)
      (simplicialClassCupAt rfl (simplicialFreeCohomologyClass firstChernCochain)
        (simplicialFreeCohomologyClass firstChernCochain)) (circleSquaredChernPower k)

private theorem simplicialClassCupAt_cast {S : SSet.{0}} {p q r p' q' r' : ℕ}
    (h : p+q=r) (h' : p'+q'=r') (hp : p=p') (hq : q=q') (hr : r=r')
    (a : simplicialFreeCohomology S p) (b : simplicialFreeCohomology S q) :
    hr ▸ simplicialClassCupAt h a b = simplicialClassCupAt h' (hp ▸ a) (hq ▸ b) := by
  subst p'
  subst q'
  subst r'
  rfl

abbrev simplicialClassTransport {S : SSet.{0}} {p q : ℕ} (h : p=q)
    (a : simplicialFreeCohomology S p) : simplicialFreeCohomology S q := h ▸ a

theorem circleSquaredChernPower_ring (k : ℕ) :
    DirectSum.of (simplicialEvenCohomology circleBarSet) (2*k)
      (simplicialClassTransport (show 4*k=2*(2*k) from by omega) (circleSquaredChernPower k)) = circleChernRingClass^(2*k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    let a := simplicialFreeCohomologyClass firstChernCochain
    let b : simplicialEvenCohomology circleBarSet (2*k) :=
      simplicialClassTransport (show 4*k=2*(2*k) from by omega) (circleSquaredChernPower k)
    let c := simplicialClassCupAt (S:=circleBarSet) (rfl : 2+2=4) a a
    have hm : DirectSum.of (simplicialEvenCohomology circleBarSet) 2 c=circleChernRingClass^2 := by
      rw [pow_two]
      exact (DirectSum.of_mul_of (A:=simplicialEvenCohomology circleBarSet) (i:=1) (j:=1) a a).symm
    have hgrade : 2+2*k=2*(k+1) := by omega
    have hcast := simplicialClassCupAt_cast (S:=circleBarSet) (show 4+4*k=4*(k+1) from by omega)
      (show 4+2*(2*k)=2*(2*(k+1)) from by omega) rfl (show 4*k=2*(2*k) from by omega)
      (show 4*(k+1)=2*(2*(k+1)) from by omega) c (circleSquaredChernPower k)
    change DirectSum.of (simplicialEvenCohomology circleBarSet) (2*(k+1))
      (simplicialClassTransport (show 4*(k+1)=2*(2*(k+1)) from by omega)
        (simplicialClassCupAt (show 4+4*k=4*(k+1) from by omega) c (circleSquaredChernPower k))) = _
    calc
      _ = DirectSum.of (simplicialEvenCohomology circleBarSet) (2*(k+1))
          (simplicialClassCupAt (show 4+2*(2*k)=2*(2*(k+1)) from by omega) c b) :=
        congrArg (DirectSum.of (simplicialEvenCohomology circleBarSet) (2*(k+1))) hcast
      _ = DirectSum.of (simplicialEvenCohomology circleBarSet) 2 c * DirectSum.of _ (2*k) b := by
        rw [DirectSum.of_mul_of]
        exact DirectSum.of_eq_of_gradedMonoid_eq (simplicialEvenCupAt_grade hgrade c b).symm
      _ = _ := by rw [hm,show DirectSum.of _ (2*k) b=circleChernRingClass^(2*k) from ih,←pow_add,hgrade]

theorem circleTorusDiagonal_rootProduct {r : ℕ} (l : List (Fin r)) :
    simplicialClassPullback (circleTorusDiagonal r) (4*l.length) (torusSquaredChernRootProduct l) =
      circleSquaredChernPower l.length := by
  induction l with
  | nil => exact simplicialClassPullback_unit _
  | cons i l ih =>
    simp only [torusSquaredChernRootProduct,List.length_cons,circleSquaredChernPower,
      simplicialClassPullback_cup,circleTorusDiagonal_firstChern,ih]

private def circleTorusDiagonal_rootCochainProduct {r k : ℕ}
    (l : List (Fin r)) (h : l.length=k) : simplicialCochains circleBarSet (4*k) :=
  cochainPullback (S:=circleBarSet) (T:=torusClassifyingSimplicialSet r) (k:=4*k)
    (circleTorusDiagonal r) ((congrArg (4*·) h) ▸ torusPontryaginRootProductCochain l)

private theorem circleTorusDiagonal_rootCochainProduct_cast {r k : ℕ} (l : List (Fin r)) (h : l.length=k) :
    simplicialFreeCohomologyClass (S:=circleBarSet) (p:=4*k)
      (circleTorusDiagonal_rootCochainProduct (r:=r) (k:=k) l h) = circleSquaredChernPower k := by
  subst k
  have he := simplicialClassPullback_classes (circleTorusDiagonal r) (torusPontryaginRootProductCochain l)
    (torusPontryaginRootProductCochain_closed l)
  exact he.symm.trans ((congrArg (simplicialClassPullback (circleTorusDiagonal r) (4*l.length))
    (torusPontryaginRootProductCochain_ring l)).trans (circleTorusDiagonal_rootProduct l))

private def circleTorusDiagonal_pontryaginTerm {r k : ℕ}
    (s : (Finset.univ : Finset (Fin r)).powersetCard k) : simplicialCochains circleBarSet (4*k) :=
  circleTorusDiagonal_rootCochainProduct (r:=r) (k:=k)
    s.val.sort (torusPontryaginSubset_length (r:=r) (k:=k) s)

private theorem circleTorusDiagonal_pontryaginCochain_eq (r k : ℕ) :
    cochainPullback (circleTorusDiagonal r) (torusElementaryPontryaginCochain r k) =
      ∑ s : (Finset.univ : Finset (Fin r)).powersetCard k, circleTorusDiagonal_pontryaginTerm (r:=r) (k:=k) s := by
  rw [torusElementaryPontryaginCochain_sum]
  funext p
  simp only [circleTorusDiagonal_pontryaginTerm,circleTorusDiagonal_rootCochainProduct,
    cochainPullback,Finset.sum_apply]

private theorem simplicialClass_sum_constant {S : SSet.{0}} {q : ℕ} {ι : Type}
    (s : Finset ι) (c : ι → simplicialCochains S q) (v : simplicialFreeCohomology S q)
    (h : ∀ i ∈ s, simplicialFreeCohomologyClass (c i)=v) :
    simplicialFreeCohomologyClass (∑ i ∈ s, c i)=s.card • v := by
  rw [simplicialClass_sum_cochain]
  calc
    _ = ∑ _ ∈ s, v := Finset.sum_congr rfl h
    _ = _ := Finset.sum_const _

private theorem circleTorusDiagonal_rootSum_class {r k : ℕ} {ι : Type}
    (s : Finset ι) (l : ι → List (Fin r)) (h : ∀ i, (l i).length=k) :
    simplicialFreeCohomologyClass (S:=circleBarSet) (p:=4*k)
      (∑ i ∈ s, circleTorusDiagonal_rootCochainProduct (r:=r) (k:=k) (l i) (h i)) =
      s.card • circleSquaredChernPower k :=
  simplicialClass_sum_constant (S:=circleBarSet) (q:=4*k) s
    (fun i => circleTorusDiagonal_rootCochainProduct (r:=r) (k:=k) (l i) (h i))
    (circleSquaredChernPower k)
    (fun i _ => circleTorusDiagonal_rootCochainProduct_cast (r:=r) (k:=k) (l i) (h i))

theorem circleTorusDiagonal_pontryagin (r k : ℕ) :
    simplicialClassPullback (circleTorusDiagonal r) (4*k)
      (simplicialFreeCohomologyClass (torusElementaryPontryaginCochain r k)) =
        (Nat.choose r k) • circleSquaredChernPower k := by
  rw [simplicialClassPullback_classes _ _ (torusElementaryPontryaginCochain_closed r k),
    circleTorusDiagonal_pontryaginCochain_eq]
  let I := ((Finset.univ : Finset (Fin r)).powersetCard k : Type)
  let l (s : I) : List (Fin r) := s.val.sort
  let hlen (s : I) : (l s).length=k := torusPontryaginSubset_length (r:=r) (k:=k) s
  have h := circleTorusDiagonal_rootSum_class (r:=r) (k:=k) (Finset.univ : Finset I) l hlen
  change simplicialFreeCohomologyClass (S:=circleBarSet) (p:=4*k)
    (∑ s : I, circleTorusDiagonal_rootCochainProduct (r:=r) (k:=k) (l s) (hlen s))=_
  have hc : Fintype.card I=Nat.choose r k := by
    change Fintype.card (↑((Finset.univ : Finset (Fin r)).powersetCard k))=Nat.choose r k
    rw [Fintype.card_coe,Finset.card_powersetCard,Finset.card_univ,Fintype.card_fin]
  rw [←hc]
  exact h

def projectiveCircleEulerNerve (n : ℕ) :
    (complexProjectiveCircleAtlas (n+1)).chartNerve ⟶ microbundleChartNerve (projectiveRealEulerMicrobundle n) where
  app _ := TypeCat.ofHom fun p =>
    ⟨p.baseMap,fun i => projectiveRealEulerTrivialization n (p.charts i),by
      intro i x
      change p.baseMap x∈complexProjectiveChartDomain (n+1) (p.charts i)
      exact p.image_mem i x⟩
  naturality _ _ _ := rfl

theorem projectiveCircleEulerNerve_forget (n : ℕ) :
    projectiveCircleEulerNerve n ≫ microbundleChartNerve_forget (projectiveRealEulerMicrobundle n) =
      (complexProjectiveCircleAtlas (n+1)).chartNerve_forget := rfl

theorem projectiveCircleEulerNerve_classifying (n : ℕ) (m : SimplexCategory)
    (p : (complexProjectiveCircleAtlas (n+1)).ChartSimplex m) :
    ((microbundleChartNerve_classifying (projectiveRealEulerMicrobundle n)).app (op m)
      ((projectiveCircleEulerNerve n).app (op m) p)).down =
      (torusGermClassifying (n+1)).app (op m) ((circleTorusDiagonal (n+1)).app (op m) p.classify) := by
  let q := TorusBarSimplex.ofAdditive ((circleTorusDiagonal (n+1)).app (op m) p.classify)
  let b : MicrobundleChartSimplex (projectiveRealEulerMicrobundle n) m := (projectiveCircleEulerNerve n).app (op m) p
  change b.germArrows = (torusGermClassifying (n+1)).app (op m) q.toAdditive
  rw [← TorusBarSimplex.rotationGerms_arrows]
  refine ComposableArrows.ext (F:=b.germArrows) (G:=q.rotationGerms.arrows) (fun _ => rfl) ?_
  intro l hl
  change l<m.len at hl
  let i : Fin (m.len+1) := ⟨l,by omega⟩
  let j : Fin (m.len+1) := ⟨l+1,by omega⟩
  let f : i ⟶ j := homOfLE (Fin.mk_le_mk.mpr (Nat.le_succ l))
  simp only [eqToHom_refl,Category.id_comp,Category.comp_id]
  change b.germArrows.map f=q.rotationGerms.arrows.map f
  rw [GermBarSimplex.arrows_map (TorusBarSimplex.rotationGerms_valid q)]
  rw [TorusBarSimplex.rotationGerms_germ]
  change (b.charts i).transitionGerm (b.charts j) b.baseMap (fun z => ⟨b.image_mem i z,b.image_mem j z⟩)=_
  apply (FiberGerm.mk_eq_iff _ _).mpr
  apply Eventually.of_forall
  intro z
  change (z.1,(((projectiveRealEulerTrivialization n (p.charts i)).transition
    (projectiveRealEulerTrivialization n (p.charts j))) (p.baseMap z.1,z.2)).2) =
      (torusFiberHomeomorphism (q.vertices j-q.vertices i)).val (z.1,z.2)
  rw [torusFiberHomeomorphism_apply,projectiveRealEulerTrivialization_transition n _ _ _
    (p.image_mem i z.1) (p.image_mem j z.1)]
  apply congrArg (fun t => (z.1,torusRotation t z.2))
  funext a
  have h := ContinuousMap.congr_fun (p.transitionFamily_trans 0 i j) z.1
  change p.transitionFamily i j z.1 = p.transitionFamily 0 j z.1-p.transitionFamily 0 i z.1
  exact (eq_sub_iff_add_eq).mpr h.symm

section MetricCover

local instance (n : ℕ) : MetricSpace (ComplexProjectiveSpace (n+1)) := complexProjectiveMetric (n+1)

variable {n : ℕ} (C : (complexProjectiveCircleAtlas (n+1)).MetricCover)

def projectiveEulerMetricCover : MicrobundleMetricCover (projectiveRealEulerMicrobundle n) where
  radius := C.radius
  radius_pos := C.radius_pos
  chart x := projectiveRealEulerTrivialization n (C.chart x)
  ball_mem x := by
    change Metric.ball x (3*C.radius) ⊆ complexProjectiveChartDomain (n+1) (C.chart x)
    exact C.ball_mem x

def projectiveTangentMetricCover : MicrobundleMetricCover (projectiveRealTangentMicrobundle n) where
  radius := C.radius
  radius_pos := C.radius_pos
  chart x := diagonalTangentTrivialization (projectiveRealTangentMicrobundle n) (fun _ => rfl) (fun _ => rfl)
    (complexProjectiveRealChart n (C.chart x)) (complexProjectiveRealChart_target n (C.chart x))
  ball_mem x := by
    change Metric.ball x (3*C.radius) ⊆ (complexProjectiveRealChart n (C.chart x)).source
    rw [complexProjectiveRealChart_source]
    exact C.ball_mem x

theorem projectiveEulerMetricCover_classifying :
    (projectiveEulerMetricCover C).stableClassifying (projectiveRealEulerMicrobundle n) ≫
      simplicialUnliftZero stableGermClassifyingSimplicialSet =
        C.classifying ≫ circleTorusDiagonal (n+1) ≫ torusStableGermClassifying (n+1) := by
  apply NatTrans.ext
  funext m
  apply ConcreteCategory.hom_ext
  intro s
  let p := C.chartSimplex s
  let F := germClassifying_toStable (2*(n+1))
  change F.app m (((microbundleChartNerve_classifying (projectiveRealEulerMicrobundle n)).app m
    ((projectiveCircleEulerNerve n).app m p)).down) =
      F.app m ((torusGermClassifying (n+1)).app m ((circleTorusDiagonal (n+1)).app m p.classify))
  exact congrArg (fun a : ExistingBarSimplex (2*(n+1)) m.unop => F.app m a)
    (projectiveCircleEulerNerve_classifying n m.unop p)

private theorem pullback_comp {S T U : SSet.{0}} (f : S ⟶ T) (g : T ⟶ U)
    (q : ℕ) (x : simplicialFreeCohomology U q) :
    simplicialClassPullback (f ≫ g) q x = simplicialClassPullback f q (simplicialClassPullback g q x) := by
  let c := simplicialCohomologyRepresentative x
  have hc := simplicialCohomologyRepresentative_cocycle x
  rw [←simplicialFreeCohomologyClass_representative x,
    simplicialClassPullback_classes _ _ hc,simplicialClassPullback_classes _ _ hc,
    simplicialClassPullback_classes _ _ (cochainPullback_cocycle g c hc)]
  rfl

private theorem pullback_nsmul {S T : SSet.{0}} (f : S ⟶ T) (q a : ℕ)
    (x : simplicialFreeCohomology T q) :
    simplicialClassPullback f q (a • x)=a • simplicialClassPullback f q x := by
  induction a with
  | zero => simp [simplicialClassPullback_zero]
  | succ a ih => rw [succ_nsmul,succ_nsmul,simplicialClassPullback_add,ih]

theorem projectiveEulerMetricCover_pontryagin (i : ℕ) (c : StableCochain (4*(i+1)))
    (hc : IsStableCocycle c) (hn : NormalizedPontryagin i c) :
    simplicialClassPullback ((projectiveEulerMetricCover C).stableClassifying (projectiveRealEulerMicrobundle n) ≫
      simplicialUnliftZero stableGermClassifyingSimplicialSet) (4*(i+1))
        (simplicialFreeCohomologyClass (stableCochainDesc c hc)) =
      (Nat.choose (n+1) (i+1)) • simplicialClassPullback C.classifying (4*(i+1))
        (circleSquaredChernPower (i+1)) := by
  rw [projectiveEulerMetricCover_classifying C]
  change simplicialClassPullback (C.classifying ≫ circleTorusDiagonal (n+1) ≫ torusStableGermClassifying (n+1))
    (4*(i+1)) (simplicialFreeCohomologyClass (stableCochainDesc c hc)) = _
  rw [pullback_comp,pullback_comp,
    normalizedPontryagin_restrict i (n+1) c hc hn]
  change simplicialClassPullback C.classifying _ (simplicialClassPullback (circleTorusDiagonal (n+1)) _
    (simplicialFreeCohomologyClass (torusElementaryPontryaginCochain (n+1) (i+1)))) = _
  rw [circleTorusDiagonal_pontryagin,pullback_nsmul]

theorem projectiveTangentMetricCover_pullback_eq (q : ℕ)
    (x : simplicialFreeCohomology stableGermClassifyingSimplicialSet q) :
    simplicialClassPullback ((projectiveTangentMetricCover C).stableClassifying (projectiveRealTangentMicrobundle n) ≫
      simplicialUnliftZero stableGermClassifyingSimplicialSet) q x =
    simplicialClassPullback ((projectiveEulerMetricCover C).stableClassifying (projectiveRealEulerMicrobundle n) ≫
      simplicialUnliftZero stableGermClassifyingSimplicialSet) q x := by
  let U := simplicialUnliftZero stableGermClassifyingSimplicialSet
  let D := projectiveTangentMetricCover C
  let E := projectiveEulerMetricCover C
  let d := D.stableClassifying (projectiveRealTangentMicrobundle n)
  let e := E.stableClassifying (projectiveRealEulerMicrobundle n)
  apply LinearMap.ext
  intro z
  let z₀ : (freeSimplicialComplex (C.small : SSet.{0})).homology q := z
  have h := congrArg (fun g : rationalHomology (TopCat.of (ComplexProjectiveSpace (n+1))) q →ₗ[ℚ]
    (freeSimplicialComplex (SSet.uliftFunctor.{0,0}.obj stableGermClassifyingSimplicialSet)).homology q =>
      g ((C.homologyIso q).hom z₀)) (projectiveRealEuler_stableSimplicialClassifyingHomology n E D q)
  let H := C.homologyIso q
  have hz : H.inv (H.hom z₀)=z₀ := ConcreteCategory.congr_hom H.hom_inv_id z₀
  change (HomologicalComplex.homologyMap (freeSimplicialComplexMap e) q) (H.inv (H.hom z₀)) =
    (HomologicalComplex.homologyMap (freeSimplicialComplexMap d) q) (H.inv (H.hom z₀)) at h
  rw [hz] at h
  have hm {S : SSet.{0}} (f : S ⟶ SSet.uliftFunctor.{0,0}.obj stableGermClassifyingSimplicialSet)
      (v : (freeSimplicialComplex S).homology q) :
      simplicialClassPullback (f≫U) q x v=
        x (HomologicalComplex.homologyMap (freeSimplicialComplexMap U) q
          (HomologicalComplex.homologyMap (freeSimplicialComplexMap f) q v)) := by
    rw [simplicialClassPullback_apply_homology,freeSimplicialComplexMap_comp_exact,HomologicalComplex.homologyMap_comp]
    rfl
  exact (hm d z₀).trans ((congrArg (fun w => x (HomologicalComplex.homologyMap (freeSimplicialComplexMap U) q w))
    h.symm).trans (hm e z₀).symm)

theorem projectiveTangentMetricCover_pontryagin (i : ℕ) (c : StableCochain (4*(i+1)))
    (hc : IsStableCocycle c) (hn : NormalizedPontryagin i c) :
    simplicialClassPullback ((projectiveTangentMetricCover C).stableClassifying (projectiveRealTangentMicrobundle n) ≫
      simplicialUnliftZero stableGermClassifyingSimplicialSet) (4*(i+1))
        (simplicialFreeCohomologyClass (stableCochainDesc c hc)) =
      (Nat.choose (n+1) (i+1)) • simplicialClassPullback C.classifying (4*(i+1))
        (circleSquaredChernPower (i+1)) :=
  (projectiveTangentMetricCover_pullback_eq C _ _).trans (projectiveEulerMetricCover_pontryagin C i c hc hn)

def projectiveSquaredChernPower (k : ℕ) :
    rationalCohomology (TopCat.of (ComplexProjectiveSpace (n+1))) (4*k) :=
  (C.homologyIso (4*k)).toLinearEquiv.symm.dualMap
    (simplicialClassPullback C.classifying (4*k) (circleSquaredChernPower k))

theorem projectiveMetricCover_firstChern_free :
    (C.homologyIso 2).toLinearEquiv.dualMap C.firstChern =
      simplicialClassPullback C.classifying 2 (simplicialFreeCohomologyClass firstChernCochain) := by
  apply LinearMap.ext
  intro z
  let H := C.homologyIso 2
  let e := HomologicalComplex.homologyMap (freeSimplicialComplexMap C.classifying) 2
  let t := HomologicalComplex.homologyMap (simpChainFreeComplexIso circleBarSet).inv 2
  change firstChernSimplicialClass (t (e (H.inv (H.hom z)))) = _
  have hz : H.inv (H.hom z)=z := ConcreteCategory.congr_hom H.hom_inv_id z
  rw [hz,simplicialClassPullback_apply_homology]
  change firstChernSimplicialClass (t (e z)) = simplicialFreeCohomologyClass firstChernCochain (e z)
  obtain ⟨w,hw⟩ := chainClass_surjective (freeSimplicialComplex circleBarSet) 2 (e z)
  rw [←hw,firstChernSimplicialClass_eval_free,simplicialFreeCohomologyClass_eval _ firstChernCochain_cocycle]

private theorem projectiveMetricCover_even_restrict (k : ℕ)
    (a : rationalCohomology (TopCat.of (ComplexProjectiveSpace (n+1))) (2*k)) :
    simplicialEvenPullback C.small.ι (rationalEvenClass _ k a) =
      DirectSum.of (simplicialEvenCohomology (C.small : SSet.{0})) k ((C.homologyIso (2*k)).toLinearEquiv.dualMap a) := by
  unfold rationalEvenClass
  rw [simplicialEvenPullback_of]
  congr 1
  apply LinearMap.ext
  intro z
  rw [simplicialClassPullback_apply_homology]
  rfl

private theorem projectiveMetricCover_free_cast {p q : ℕ} (h : p=q) (a : simplicialFreeCohomology circleBarSet p) :
    (C.homologyIso q).toLinearEquiv.dualMap (h ▸ (C.homologyIso p).toLinearEquiv.symm.dualMap
      (simplicialClassPullback C.classifying p a)) = simplicialClassPullback C.classifying q (h ▸ a) := by
  subst q
  apply LinearMap.ext
  intro z
  let e := (C.homologyIso p).toLinearEquiv
  change simplicialClassPullback C.classifying p a (e.symm (e z)) = simplicialClassPullback C.classifying p a z
  rw [LinearEquiv.symm_apply_apply]

theorem projectiveSquaredChernPower_eq (k : ℕ) :
    (show 4*k=2*(2*k) from by omega) ▸ projectiveSquaredChernPower C k =
      rationalEvenPower (TopCat.of (ComplexProjectiveSpace (n+1))) C.firstChern (2*k) := by
  apply (C.homologyIso (2*(2*k))).toLinearEquiv.dualMap.injective
  apply DirectSum.of_injective (β:=simplicialEvenCohomology (C.small : SSet.{0})) (2*k)
  unfold projectiveSquaredChernPower
  rw [projectiveMetricCover_free_cast]
  have hfirst : simplicialEvenPullback C.classifying circleChernRingClass =
      simplicialEvenPullback C.small.ι (rationalEvenClass _ 1 C.firstChern) := by
    rw [projectiveMetricCover_even_restrict,projectiveMetricCover_firstChern_free,circleChernRingClass,
      simplicialEvenPullback_of]
  calc
    _ = simplicialEvenPullback C.classifying (circleChernRingClass^(2*k)) :=
      (simplicialEvenPullback_of C.classifying (2*k) (simplicialClassTransport
        (show 4*k=2*(2*k) from by omega) (circleSquaredChernPower k))).symm.trans
        (congrArg (simplicialEvenPullback C.classifying) (circleSquaredChernPower_ring k))
    _ = simplicialEvenPullback C.small.ι ((rationalEvenClass _ 1 C.firstChern)^(2*k)) := by
      rw [map_pow,map_pow,hfirst]
    _ = _ := by rw [←rationalEvenClass_power,projectiveMetricCover_even_restrict]

theorem projectiveSquaredChernPower_standard (k : ℕ) :
    projectiveSquaredChernPower C k = rationalChernSquarePower _ C.firstChern k := by
  let h : 4*k=2*(2*k) := by omega
  change projectiveSquaredChernPower C k = h.symm ▸ rationalEvenPower _ C.firstChern (2*k)
  rw [←projectiveSquaredChernPower_eq C k]
  exact (transport_symm_cancel h.symm (projectiveSquaredChernPower C k)).symm

section Transport

variable (M : ClosedOrientedManifold.{0} (2*n)) (f : M.space ≃ₜ ComplexProjectiveSpace (n+1))

abbrev projectiveTransferredMetric : MetricSpace M.space := f.isEmbedding.comapMetricSpace f

def projectiveTransferredChart (x : M.space) : OpenPartialHomeomorph M.space (Fiber (2*n)) :=
  f.transOpenPartialHomeomorph (complexProjectiveRealChart n (C.chart (f x)))

theorem projectiveTransferredChart_ball (x : M.space) :
    letI : MetricSpace M.space := projectiveTransferredMetric M f
    Metric.ball x (3*C.radius) ⊆ (projectiveTransferredChart C M f x).source := by
  let : MetricSpace M.space := projectiveTransferredMetric M f
  intro y hy
  change f y∈(complexProjectiveRealChart n (C.chart (f x))).source
  rw [complexProjectiveRealChart_source]
  exact C.ball_mem (f x) (show f y∈Metric.ball (f x) (3*C.radius) from hy)

def projectiveTransferredTangentChartCover : TangentChartCover M :=
  fullTangentChartCover M (projectiveTransferredMetric M f) rfl (projectiveTransferredChart C M f) C.radius C.radius_pos
    (projectiveTransferredChart_ball C M f)

private def projectiveTransferredTangentMetricCover :
    letI : MetricSpace M.space := projectiveTransferredMetric M f
    MicrobundleMetricCover M.topologicalTangentMicrobundle :=
  fullTangentMicrobundleCover M (projectiveTransferredMetric M f) rfl (projectiveTransferredChart C M f) C.radius C.radius_pos
    (projectiveTransferredChart_ball C M f) (fun x => complexProjectiveRealChart_target n (C.chart (f x)))

theorem projectiveTransferred_ball_map (x : M.space) :
    letI : MetricSpace M.space := projectiveTransferredMetric M f
    (f : M.space → ComplexProjectiveSpace (n+1)) '' Metric.ball x C.radius ⊆ Metric.ball (f x) C.radius := by
  let : MetricSpace M.space := projectiveTransferredMetric M f
  rintro _ ⟨y,hy,rfl⟩
  exact hy

def projectiveTransferredSmallMap : ((projectiveTransferredTangentChartCover C M f).small : SSet.{0}) ⟶ C.small := by
  letI : MetricSpace M.space := projectiveTransferredMetric M f
  exact smallSingularSubcomplex_map (TopCat.ofHom ⟨f,f.continuous⟩) _ _
    (fun x => ⟨f x,projectiveTransferred_ball_map C M f x⟩)

theorem projectiveTransferredTangentChartCover_classifying :
    (projectiveTransferredTangentChartCover C M f).stableClassifying =
    projectiveTransferredSmallMap C M f ≫
      (projectiveTangentMetricCover C).stableClassifying (projectiveRealTangentMicrobundle n) ≫
        simplicialUnliftZero stableGermClassifyingSimplicialSet := by
  let : MetricSpace M.space := projectiveTransferredMetric M f
  let h := projectiveRealTangentMicrobundle_isomorphism n M f
  let D := projectiveTangentMetricCover C
  let E := projectiveTransferredTangentMetricCover C M f
  let j := projectiveTransferredSmallMap C M f
  let p := microbundleChartNerve_pullback h
  have hs : E.chartSection M.topologicalTangentMicrobundle =
      j ≫ D.chartSection (projectiveRealTangentMicrobundle n) ≫ p := by
    apply NatTrans.ext
    funext m
    apply ConcreteCategory.hom_ext
    intro s
    let a := E.chartSimplex M.topologicalTangentMicrobundle s
    let b := D.chartSimplex (projectiveRealTangentMicrobundle n) (j.app m s)
    change a = b.pullback h
    apply MicrobundleChartSimplex.extensionality
    · apply ContinuousMap.ext
      intro z
      change a.baseMap z = f.symm (f (a.baseMap z))
      exact (f.symm_apply_apply _).symm
    · funext i
      let t := complexProjectiveRealChart n (C.chart (f (a.baseMap (StdSimplex.single i))))
      exact (diagonalTangentTrivialization_pullback (projectiveRealTangentMicrobundle n) M.topologicalTangentMicrobundle
        (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) f t
        (complexProjectiveRealChart_target n _)).symm
  rw [show (projectiveTransferredTangentChartCover C M f).stableClassifying =
    E.stableClassifying M.topologicalTangentMicrobundle ≫ simplicialUnliftZero stableGermClassifyingSimplicialSet from
      fullTangentChartCover_classifying M (projectiveTransferredMetric M f) rfl _ _ _ _ _]
  unfold MicrobundleMetricCover.stableClassifying MicrobundleMetricCover.classifying
  rw [hs]
  let t : (C.small : SSet.{0}) ⟶ microbundleChartNerve (projectiveRealTangentMicrobundle n) :=
    D.chartSection (projectiveRealTangentMicrobundle n)
  let s := SSet.uliftFunctor.{0,0}.map (germClassifying_toStable (2*n))
  let U := simplicialUnliftZero stableGermClassifyingSimplicialSet
  let F := microbundleChartNerve_classifying M.topologicalTangentMicrobundle
  let G := microbundleChartNerve_classifying (projectiveRealTangentMicrobundle n)
  change (((j≫t≫p)≫F)≫s)≫U = j≫(((t≫G)≫s)≫U)
  have hp : p≫F=G := microbundleChartNerve_pullback_classifying h
  simp only [Category.assoc,reassoc_of% hp]

theorem projectiveTransferredPontryagin (i : ℕ) (c : StableCochain (4*(i+1)))
    (hc : IsStableCocycle c) (hn : NormalizedPontryagin i c) :
    IsRationalPontryagin M i ((Nat.choose (n+1) (i+1)) • rationalCohomologyMap
      (TopCat.ofHom ⟨f,f.continuous⟩) (4*(i+1)) (projectiveSquaredChernPower C (i+1))) := by
  let : MetricSpace M.space := projectiveTransferredMetric M f
  let k := 4*(i+1)
  let D := projectiveTransferredTangentChartCover C M f
  let j := projectiveTransferredSmallMap C M f
  let a := simplicialFreeCohomologyClass (stableCochainDesc c hc)
  let g : M.space ⟶ TopCat.of (ComplexProjectiveSpace (n+1)) := TopCat.ofHom ⟨f,f.continuous⟩
  let P := projectiveSquaredChernPower C (i+1)
  refine ⟨c,hc,hn,(tangentPullback_iff (q:=4*(i+1)-1) hc _).mpr ⟨D,?_⟩⟩
  have ha : simplicialClassPullback D.stableClassifying k a =
      (Nat.choose (n+1) (i+1)) • simplicialClassPullback j k
        (simplicialClassPullback C.classifying k (circleSquaredChernPower (i+1))) := by
    unfold D
    rw [projectiveTransferredTangentChartCover_classifying]
    let F : (C.small : SSet.{0}) ⟶ stableGermClassifyingSimplicialSet :=
      (projectiveTangentMetricCover C).stableClassifying (projectiveRealTangentMicrobundle n) ≫
        simplicialUnliftZero stableGermClassifyingSimplicialSet
    change simplicialClassPullback (j≫F) (4*(i+1)) a = _
    let b := simplicialClassPullback C.classifying (4*(i+1)) (circleSquaredChernPower (i+1))
    have hp : simplicialClassPullback F (4*(i+1)) a=(Nat.choose (n+1) (i+1)) • b :=
      projectiveTangentMetricCover_pontryagin C i c hc hn
    exact (pullback_comp j F (4*(i+1)) a).trans ((congrArg (simplicialClassPullback j (4*(i+1))) hp).trans
      (pullback_nsmul j (4*(i+1)) (Nat.choose (n+1) (i+1)) b))
  have hm : HomologicalComplex.homologyMap (freeSimplicialComplexMap j) k ≫ (C.homologyIso k).hom =
      (D.homologyIso k).hom ≫ ModuleCat.ofHom (rationalHomologyMap g k) := by
    exact smallSingularSubcomplexHomologyIso_map g D.U (fun x => Metric.ball x C.radius)
      D.open_U D.covers (fun _ => Metric.isOpen_ball)
      (fun x _ => Set.mem_iUnion.mpr ⟨x,Metric.mem_ball_self C.radius_pos⟩)
      (fun x => ⟨f x,projectiveTransferred_ball_map C M f x⟩) k
  apply LinearMap.ext
  intro w
  obtain ⟨z,rfl⟩ := (D.homologyIso k).toLinearEquiv.surjective w
  have hz := ConcreteCategory.congr_hom hm z
  change (C.homologyIso k).hom (HomologicalComplex.homologyMap (freeSimplicialComplexMap j) k z) =
    rationalHomologyMap g k ((D.homologyIso k).hom z) at hz
  change (Nat.choose (n+1) (i+1)) • P (rationalHomologyMap g k ((D.homologyIso k).hom z)) =
    simplicialClassPullback D.stableClassifying k a ((D.homologyIso k).inv ((D.homologyIso k).hom z))
  have he : (D.homologyIso k).inv ((D.homologyIso k).hom z)=z :=
    ConcreteCategory.congr_hom (D.homologyIso k).hom_inv_id z
  rw [he,ha,←hz]
  change (Nat.choose (n+1) (i+1)) • simplicialClassPullback C.classifying k (circleSquaredChernPower (i+1))
      ((C.homologyIso k).inv ((C.homologyIso k).hom
        (HomologicalComplex.homologyMap (freeSimplicialComplexMap j) k z))) = _
  rw [show ∀ u, (C.homologyIso k).inv ((C.homologyIso k).hom u)=u from
    fun u => ConcreteCategory.congr_hom (C.homologyIso k).hom_inv_id u]
  exact congrArg (fun v : ℚ => (Nat.choose (n+1) (i+1)) • v)
    (simplicialClassPullback_apply_homology j k _ z).symm

end Transport

theorem projectiveTransferredHirzebruchClass (k : ℕ)
    (C : (complexProjectiveCircleAtlas (2*k+1)).MetricCover)
    (M : ClosedOrientedManifold.{0} (2*(2*k))) (f : M.space ≃ₜ ComplexProjectiveSpace (2*k+1))
    (h : ∀ j : Fin k, ∃ c : StableCochain (4*(j.val+1)), IsStableCocycle c ∧ NormalizedPontryagin j.val c) :
    IsHirzebruchLClass M k (rationalChernSquarePower M.space
      (rationalCohomologyMap (TopCat.ofHom ⟨f,f.continuous⟩) 2 C.firstChern) k) := by
  let g : M.space ⟶ TopCat.of (ComplexProjectiveSpace (2*k+1)) := TopCat.ofHom ⟨f,f.continuous⟩
  let x := rationalCohomologyMap g 2 C.firstChern
  refine ⟨fun i => (Nat.choose (2*k+1) (i.val+1) : ℚ) • rationalChernSquarePower M.space x (i.val+1),?_,
    (hirzebruchClass_projective_specialization M.space x k).symm⟩
  intro j
  obtain ⟨c,hc,hn⟩ := h j
  have hj := projectiveTransferredPontryagin C M f j.val c hc hn
  rw [projectiveSquaredChernPower_standard,rationalChernSquarePower_pullback] at hj
  simpa only [Nat.cast_smul_eq_nsmul] using hj

end MetricCover

end Novikov
