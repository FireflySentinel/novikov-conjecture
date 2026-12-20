module

public import Novikov.SimplicialEvenPullback

@[expose] public section

noncomputable section

namespace Novikov

open CategoryTheory Opposite HomologicalComplex
open scoped Simplicial DirectSum

abbrev circleBarSet := additiveBarSimplicialSet RealCircle

def circleChernPowerCochain (n : ℕ) : simplicialCochains circleBarSet (2*n) :=
  match n with
  | 0 => simplicialUnitCochain circleBarSet
  | .succ n => simplicialCupAt (show 2*n+2=2*(n+1) from by omega) (circleChernPowerCochain n) firstChernCochain

theorem circleChernPowerCochain_closed (n : ℕ) : simplicialCoboundary (circleChernPowerCochain n)=0 := by
  induction n with
  | zero => exact simplicialUnitCochain_closed circleBarSet
  | succ n ih =>
    exact simplicialCupAt_cocycle _ _ _ ih firstChernCochain_cocycle

theorem circleChernPowerCochain_one : circleChernPowerCochain 1=firstChernCochain :=
  simplicialCupAt_unit_left firstChernCochain

def circleChernRingClass : simplicialEvenCohomologyRing circleBarSet :=
  DirectSum.of _ 1 (simplicialFreeCohomologyClass firstChernCochain)

theorem circleChernRingClass_pow (n : ℕ) : circleChernRingClass^n=
    DirectSum.of (simplicialEvenCohomology circleBarSet) n (simplicialFreeCohomologyClass (circleChernPowerCochain n)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ,ih]
    unfold circleChernRingClass
    rw [DirectSum.of_mul_of]
    change DirectSum.of (simplicialEvenCohomology circleBarSet) (n+1)
      (simplicialClassCupAt (show 2*n+2=2*(n+1) from by omega)
        (simplicialFreeCohomologyClass (circleChernPowerCochain n)) (simplicialFreeCohomologyClass firstChernCochain))=_
    rw [simplicialClassCupAt_classes _ _ _ (circleChernPowerCochain_closed n) firstChernCochain_cocycle]
    rfl

def circleBarAddMap : simplicialProduct circleBarSet circleBarSet ⟶ circleBarSet where
  app _ := TypeCat.ofHom fun p => AdditiveBarSimplex.add p.1 p.2
  naturality _ _ f := by
    apply ConcreteCategory.hom_ext
    intro p
    exact (AdditiveBarSimplex.restrict_add f.unop p.1 p.2).symm

abbrev circleBarFst := simplicialProductFst circleBarSet circleBarSet

abbrev circleBarSnd := simplicialProductSnd circleBarSet circleBarSet

theorem circleChernRingClass_add :
    simplicialEvenPullback circleBarAddMap circleChernRingClass=
      simplicialEvenPullback circleBarFst circleChernRingClass+simplicialEvenPullback circleBarSnd circleChernRingClass := by
  unfold circleChernRingClass
  rw [simplicialEvenPullback_of,simplicialEvenPullback_of,simplicialEvenPullback_of,
    simplicialClassPullback_classes _ _ firstChernCochain_cocycle,simplicialClassPullback_classes _ _ firstChernCochain_cocycle,
    simplicialClassPullback_classes _ _ firstChernCochain_cocycle,←map_add,←simplicialClass_add]
  congr 1
  let c : simplicialCochains (simplicialProduct circleBarSet circleBarSet) 1 := fun p => circleBarEdgeChoice_addCorrection p.1 p.2
  apply simplicialClass_eq_of_sub_coboundary c
  funext p
  change firstChernCochain (AdditiveBarSimplex.add p.1 p.2)-(firstChernCochain p.1+firstChernCochain p.2)=_
  rw [sub_add_eq_sub_sub]
  exact firstChernCochain_add p.1 p.2

variable {S T : SSet.{0}}

def simplicialCrossAt {p q r : ℕ} (h : p+q=r) (a : simplicialCochains S p) (b : simplicialCochains T q) :
    simplicialCochains (simplicialProduct S T) r :=
  simplicialCupAt h (cochainPullback (simplicialProductFst S T) a) (cochainPullback (simplicialProductSnd S T) b)

theorem simplicialCrossAt_eq {p q : ℕ} (a : simplicialCochains S p) (b : simplicialCochains T q) :
    simplicialCrossAt rfl a b=simplicialCrossCochain a b := rfl

theorem simplicialCrossAt_closed {p q r : ℕ} (h : p+q=r) (a : simplicialCochains S p) (b : simplicialCochains T q)
    (ha : simplicialCoboundary a=0) (hb : simplicialCoboundary b=0) :
    simplicialCoboundary (simplicialCrossAt h a b)=0 := by
  unfold simplicialCrossAt
  exact simplicialCupAt_cocycle _ _ _ (cochainPullback_cocycle _ _ ha) (cochainPullback_cocycle _ _ hb)

theorem simplicialCrossAt_eval_pure {p q r : ℕ} (h : p+q=r) (a : simplicialCochains S p) (b : simplicialCochains T q)
    (ha : simplicialCoboundary a=0) (hb : simplicialCoboundary b=0) (x : simplicialCycles S p) (y : simplicialCycles T q) :
    simplicialFreeCohomologyClass (simplicialCrossAt h a b) (simplicialPureCrossClass r p q h x y)=
      simplicialFreeEval a x.val*simplicialFreeEval b y.val := by
  subst r
  rw [simplicialCrossAt_eq,simplicialFreeCohomologyClass_cross_eval a b ha hb x y,
    simplicialFreeCohomologyClass_eval _ ha,simplicialFreeCohomologyClass_eval _ hb]

theorem simplicialCrossAt_eval_off {p q i j r : ℕ} (h : p+q=r) (h' : i+j=r) (hi : i≠p) (a : simplicialCochains S p) (b : simplicialCochains T q)
    (ha : simplicialCoboundary a=0) (hb : simplicialCoboundary b=0) (x : simplicialCycles S i) (y : simplicialCycles T j) :
    simplicialFreeCohomologyClass (simplicialCrossAt h a b) (simplicialPureCrossClass r i j h' x y)=0 := by
  subst r
  rw [simplicialCrossAt_eq]
  exact simplicialFreeCohomologyClass_cross_eval_off h' hi a b ha hb x y

theorem circleChernRingClass_cross (i j k : ℕ) (h : i+j=k) :
    (simplicialEvenPullback circleBarFst circleChernRingClass)^i*(simplicialEvenPullback circleBarSnd circleChernRingClass)^j=
      DirectSum.of (simplicialEvenCohomology (simplicialProduct circleBarSet circleBarSet)) k
        (simplicialFreeCohomologyClass (simplicialCrossAt (show 2*i+2*j=2*k from by omega)
          (circleChernPowerCochain i) (circleChernPowerCochain j))) := by
  subst k
  rw [←map_pow,←map_pow,circleChernRingClass_pow,circleChernRingClass_pow,simplicialEvenPullback_of,simplicialEvenPullback_of,
    simplicialClassPullback_classes _ _ (circleChernPowerCochain_closed i),simplicialClassPullback_classes _ _ (circleChernPowerCochain_closed j),
    DirectSum.of_mul_of]
  change DirectSum.of (simplicialEvenCohomology (simplicialProduct circleBarSet circleBarSet)) (i+j)
    (simplicialClassCupAt _ (simplicialFreeCohomologyClass (cochainPullback circleBarFst (circleChernPowerCochain i)))
      (simplicialFreeCohomologyClass (cochainPullback circleBarSnd (circleChernPowerCochain j))))=_
  rw [simplicialClassCupAt_classes _ _ _ (cochainPullback_cocycle _ _ (circleChernPowerCochain_closed i))
    (cochainPullback_cocycle _ _ (circleChernPowerCochain_closed j))]
  rfl

def circleCrossPowerClass (n : ℕ) (x : simplicialCycles circleBarSet (2*n)) :
    (freeSimplicialComplex (simplicialProduct circleBarSet circleBarSet)).homology (2*(n+1)) :=
  simplicialPureCrossClass (2*(n+1)) 2 (2*n) (by omega) ⟨circleFirstChernCycle,circleFirstChernCycle_closed⟩ x

theorem circleCrossPower_eval_one (n : ℕ) (x : simplicialCycles circleBarSet (2*n)) :
    simplicialEvenEval _ (n+1) (circleCrossPowerClass n x)
      ((simplicialEvenPullback circleBarFst circleChernRingClass)^1*
        (simplicialEvenPullback circleBarSnd circleChernRingClass)^n)=
      simplicialFreeEval (circleChernPowerCochain n) x.val := by
  rw [circleChernRingClass_cross 1 n (n+1) (by omega),simplicialEvenEval_of,circleChernPowerCochain_one]
  unfold circleCrossPowerClass
  rw [simplicialCrossAt_eval_pure _ _ _ firstChernCochain_cocycle (circleChernPowerCochain_closed n)]
  change simplicialFreeEval firstChernCochain circleFirstChernCycle*simplicialFreeEval (circleChernPowerCochain n) x.val=_
  rw [circleFirstChernCycle_eval,one_mul]

theorem circleCrossPower_eval_off (n i j : ℕ) (h : i+j=n+1) (hi : i≠1) (x : simplicialCycles circleBarSet (2*n)) :
    simplicialEvenEval _ (n+1) (circleCrossPowerClass n x)
      ((simplicialEvenPullback circleBarFst circleChernRingClass)^i*
        (simplicialEvenPullback circleBarSnd circleChernRingClass)^j)=0 := by
  rw [circleChernRingClass_cross i j (n+1) h,simplicialEvenEval_of]
  unfold circleCrossPowerClass
  exact simplicialCrossAt_eval_off _ _ (by omega:2≠2*i) _ _ (circleChernPowerCochain_closed i) (circleChernPowerCochain_closed j) _ _

theorem circleCrossPower_eval_sum (n : ℕ) (x : simplicialCycles circleBarSet (2*n)) :
    simplicialEvenEval _ (n+1) (circleCrossPowerClass n x) (simplicialEvenPullback circleBarAddMap (circleChernRingClass^(n+1)))=
      (n+1:ℕ)*simplicialFreeEval (circleChernPowerCochain n) x.val := by
  let f := simplicialEvenEval _ (n+1) (circleCrossPowerClass n x)
  let a := simplicialEvenPullback circleBarFst circleChernRingClass
  let b := simplicialEvenPullback circleBarSnd circleChernRingClass
  rw [map_pow,circleChernRingClass_add]
  change f ((a+b)^(n+1))=_
  rw [add_pow,map_sum,Finset.sum_eq_single 1]
  · have h : n+1-1=n := by omega
    rw [h,Nat.choose_one_right,←nsmul_eq_mul',map_nsmul]
    change (n+1) • f (a^1*b^n)=_
    rw [show f (a^1*b^n)=_ from circleCrossPower_eval_one n x,nsmul_eq_mul]
  · intro i hi hne
    rw [←nsmul_eq_mul',map_nsmul]
    have h : i+(n+1-i)=n+1 := by have := Finset.mem_range.mp hi; omega
    have hzero : f (a^i*b^(n+1-i))=0 := circleCrossPower_eval_off n i _ h hne x
    rw [hzero,smul_zero]
  · intro hi
    exact (hi (Finset.mem_range.mpr (by omega))).elim

theorem circleChernPower_detected (n : ℕ) : ∃ x : simplicialCycles circleBarSet (2*n),
    simplicialFreeEval (circleChernPowerCochain n) x.val=(n.factorial:ℚ) := by
  induction n with
  | zero =>
    let p : circleBarSet _⦋0⦌ := ⟨fun _ => 0,rfl⟩
    refine ⟨⟨Finsupp.single p 1,?_⟩,?_⟩
    · change (freeSimplicialComplex circleBarSet).d 0 0 _=0
      rw [(freeSimplicialComplex circleBarSet).shape _ _ (by simp)]
      rfl
    · rw [simplicialFreeEval_single,one_mul]
      rfl
  | succ n ih =>
    obtain ⟨x,hx⟩ := ih
    let w : simplicialCycles (simplicialProduct circleBarSet circleBarSet) (2*(n+1)) :=
      simplicialCrossCycle circleBarSet circleBarSet (2*(n+1))
        ⟨tensorTotalInsert circleBarSet circleBarSet 2 (2*n) (2*(n+1)) (by omega)
          (tensorPureChain circleBarSet circleBarSet 2 (2*n) circleFirstChernCycle x.val),
          tensorPureCycle_closed _ _ circleFirstChernCycle_closed x.property _ (by omega)⟩
    let z : freeSimplicialChain (simplicialProduct circleBarSet circleBarSet) (2*(n+1)) := w.val
    let y : simplicialCycles circleBarSet (2*(n+1)) :=
      ⟨freeSimplicialMap circleBarAddMap (2*(n+1)) z,freeSimplicialMap_closed _ _ _ w.property⟩
    refine ⟨y,?_⟩
    have he := circleCrossPower_eval_sum n x
    rw [circleChernRingClass_pow,simplicialEvenPullback_of,simplicialClassPullback_classes _ _ (circleChernPowerCochain_closed (n+1)),
      simplicialEvenEval_of] at he
    change simplicialFreeCohomologyClass (cochainPullback circleBarAddMap (circleChernPowerCochain (n+1))) (chainClass _ _ w)=_ at he
    rw [simplicialFreeCohomologyClass_eval _ (cochainPullback_cocycle _ _ (circleChernPowerCochain_closed (n+1)))] at he
    change simplicialFreeEval (cochainPullback circleBarAddMap (circleChernPowerCochain (n+1))) z=_ at he
    have hp : simplicialFreeEval (circleChernPowerCochain (n+1)) y.val=
      simplicialFreeEval (cochainPullback circleBarAddMap (circleChernPowerCochain (n+1))) z :=
      simplicialFreeEval_pullback circleBarAddMap _ _ z
    calc
      _ = _ := hp.trans he
      _ = _ := by rw [hx,Nat.factorial_succ,Nat.cast_mul]

theorem circleChernPowerClass_ne_zero (n : ℕ) : simplicialFreeCohomologyClass (circleChernPowerCochain n)≠0 := by
  obtain ⟨z,hz⟩ := circleChernPower_detected n
  intro he
  have h := simplicialFreeCohomologyClass_eval (circleChernPowerCochain n) (circleChernPowerCochain_closed n) z
  rw [he,LinearMap.zero_apply,hz] at h
  exact (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)) h.symm

theorem circleChernRingClass_pow_ne_zero (n : ℕ) : circleChernRingClass^n≠0 := by
  intro h
  rw [circleChernRingClass_pow] at h
  have he := congrArg (fun x : simplicialEvenCohomologyRing circleBarSet => x n) h
  rw [DirectSum.of_eq_same] at he
  exact circleChernPowerClass_ne_zero n he

end Novikov
