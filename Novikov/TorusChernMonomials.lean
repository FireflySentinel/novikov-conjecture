module

public import Novikov.CircleChernPowers

@[expose] public section

noncomputable section

namespace Novikov

open CategoryTheory Opposite HomologicalComplex
open scoped Simplicial

def torusRootPowerCochain (n : ℕ) (i : Fin n) (k : ℕ) : simplicialCochains (torusClassifyingSimplicialSet n) (2*k) :=
  cochainPullback (torusBarProjection n i) (circleChernPowerCochain k)

theorem torusRootPowerCochain_closed (n : ℕ) (i : Fin n) (k : ℕ) : simplicialCoboundary (torusRootPowerCochain n i k)=0 :=
  cochainPullback_cocycle _ _ (circleChernPowerCochain_closed k)

def torusMonomialCochain (n : ℕ) : (d : ℕ)→(e : Fin n→ℕ)→(∑ i,e i)=d→simplicialCochains (torusClassifyingSimplicialSet n) (2*d) :=
  match n with
  | 0 => fun d e h => (show 0=2*d from by simp at h; omega) ▸ simplicialUnitCochain (torusClassifyingSimplicialSet 0)
  | .succ n => fun d e h =>
    simplicialCupAt (show 2*(e 0)+2*(∑ i : Fin n,e i.succ)=2*d from by rw [←h,Fin.sum_univ_succ]; omega)
      (torusRootPowerCochain (n+1) 0 (e 0))
      (cochainPullback (torusReindex (Fin.succ : Fin n→Fin (n+1)))
        (torusMonomialCochain n (∑ i : Fin n,e i.succ) (fun i => e i.succ) rfl))

theorem torusMonomialCochain_succ (n d : ℕ) (e : Fin (n+1)→ℕ) (h : (∑ i,e i)=d) :
    torusMonomialCochain (n+1) d e h=
      simplicialCupAt (show 2*(e 0)+2*(∑ i : Fin n,e i.succ)=2*d from by rw [←h,Fin.sum_univ_succ]; omega)
        (torusRootPowerCochain (n+1) 0 (e 0))
        (cochainPullback (torusReindex (Fin.succ : Fin n→Fin (n+1)))
          (torusMonomialCochain n (∑ i : Fin n,e i.succ) (fun i => e i.succ) rfl)) := rfl

theorem torusMonomialCochain_closed (n d : ℕ) (e : Fin n→ℕ) (h : (∑ i,e i)=d) :
    simplicialCoboundary (torusMonomialCochain n d e h)=0 := by
  induction n generalizing d with
  | zero =>
    have hd : d=0 := by simpa using h.symm
    subst d
    exact simplicialUnitCochain_closed _
  | succ n ih =>
    rw [torusMonomialCochain_succ]
    exact simplicialCupAt_cocycle _ _ _ (torusRootPowerCochain_closed _ _ _)
      (cochainPullback_cocycle _ _ (ih _ _ rfl))

theorem cochainPullback_comp {S T U : SSet.{0}} (f : S⟶T) (g : T⟶U) {n : ℕ} (a : simplicialCochains U n) :
    cochainPullback f (cochainPullback g a)=cochainPullback (f≫g) a := rfl

theorem torusMonomialCochain_cons (n d : ℕ) (e : Fin (n+1)→ℕ) (h : (∑ i,e i)=d) :
    cochainPullback (torusConsMap n) (torusMonomialCochain (n+1) d e h)=
      simplicialCrossAt (show 2*(e 0)+2*(∑ i : Fin n,e i.succ)=2*d from by rw [←h,Fin.sum_univ_succ]; omega)
        (circleChernPowerCochain (e 0)) (torusMonomialCochain n (∑ i : Fin n,e i.succ) (fun i => e i.succ) rfl) := by
  rw [torusMonomialCochain_succ,cochainPullback_cupAt]
  unfold torusRootPowerCochain simplicialCrossAt
  rw [cochainPullback_comp,cochainPullback_comp,torusConsMap_head,torusConsMap_tail]

theorem circleChernPowerCochain_cast {a b : ℕ} (h : a=b) :
    (show simplicialCochains circleBarSet (2*b) from (congrArg (2*·) h) ▸ circleChernPowerCochain a)=circleChernPowerCochain b := by
  subst b
  rfl

theorem torusMonomialCochain_cast (n : ℕ) {d d' : ℕ} (e : Fin n→ℕ) (h : (∑ i,e i)=d) (h' : (∑ i,e i)=d') (hd : d=d') :
    (show simplicialCochains (torusClassifyingSimplicialSet n) (2*d') from (congrArg (2*·) hd) ▸ torusMonomialCochain n d e h)=
      torusMonomialCochain n d' e h' := by
  cases hd
  rfl

theorem simplicialCrossAt_eval_match {S T : SSet.{0}} {p q i j r : ℕ} (h : p+q=r) (h' : i+j=r)
    (hp : p=i) (hq : q=j) (a : simplicialCochains S p) (b : simplicialCochains T q)
    (ha : simplicialCoboundary a=0) (hb : simplicialCoboundary b=0) (x : simplicialCycles S i) (y : simplicialCycles T j) :
    simplicialFreeCohomologyClass (simplicialCrossAt h a b) (simplicialPureCrossClass r i j h' x y)=
      simplicialFreeEval (show simplicialCochains S i from hp ▸ a) x.val*
        simplicialFreeEval (show simplicialCochains T j from hq ▸ b) y.val := by
  subst i j
  exact simplicialCrossAt_eval_pure h a b ha hb x y

theorem simplicialClass_pullback_eval_cycle {S T : SSet.{0}} (f : S⟶T) {n : ℕ} (a : simplicialCochains T n)
    (ha : simplicialCoboundary a=0) (x : simplicialCycles S n) :
    simplicialFreeCohomologyClass a (chainClass (freeSimplicialComplex T) n
      ⟨freeSimplicialMap f n x.val,freeSimplicialMap_closed f n _ x.property⟩)=
      simplicialFreeCohomologyClass (cochainPullback f a) (chainClass (freeSimplicialComplex S) n x) := by
  rw [simplicialFreeCohomologyClass_eval _ ha,simplicialFreeCohomologyClass_eval _ (cochainPullback_cocycle f a ha)]
  exact simplicialFreeEval_pullback f n a x.val

theorem torusMonomialCochain_detected (n d : ℕ) (e : Fin n→ℕ) (h : (∑ i,e i)=d) :
    ∃ z : simplicialCycles (torusClassifyingSimplicialSet n) (2*d),
      ∀ f : Fin n→ℕ, ∀ hf : (∑ i,f i)=d,
        simplicialFreeCohomologyClass (torusMonomialCochain n d f hf) (chainClass (freeSimplicialComplex (torusClassifyingSimplicialSet n)) (2*d) z)=
          if f=e then (∏ i,(e i).factorial : ℚ) else 0 := by
  classical
  induction n generalizing d with
  | zero =>
    have hd : d=0 := by simpa using h.symm
    cases hd
    let p : (torusClassifyingSimplicialSet 0) _⦋0⦌ := ⟨fun _ => 0,rfl⟩
    let z : simplicialCycles (torusClassifyingSimplicialSet 0) 0 := ⟨Finsupp.single p 1,by
      change (freeSimplicialComplex (torusClassifyingSimplicialSet 0)).d 0 0 _=0
      rw [(freeSimplicialComplex (torusClassifyingSimplicialSet 0)).shape _ _ (by simp)]
      rfl⟩
    refine ⟨z,?_⟩
    intro f hf
    have he : f=e := funext fun i => Fin.elim0 i
    rw [ite_eq_left he,simplicialFreeCohomologyClass_eval _ (torusMonomialCochain_closed 0 0 f hf)]
    change simplicialFreeEval (simplicialUnitCochain (torusClassifyingSimplicialSet 0)) (Finsupp.single p 1)=_
    rw [simplicialFreeEval_single,one_mul]
    simp [simplicialUnitCochain]
  | succ n ih =>
    let etail : Fin n→ℕ := fun i => e i.succ
    let D := ∑ i,etail i
    have hsplit : e 0+D=d := by
      rw [←h,Fin.sum_univ_succ]
    obtain ⟨x,hx⟩ := circleChernPower_detected (e 0)
    obtain ⟨y,hy⟩ := ih D etail rfl
    let w : simplicialCycles (simplicialProduct circleBarSet (torusClassifyingSimplicialSet n)) (2*d) :=
      simplicialCrossCycle circleBarSet (torusClassifyingSimplicialSet n) (2*d)
        ⟨tensorTotalInsert circleBarSet (torusClassifyingSimplicialSet n) (2*(e 0)) (2*D) (2*d) (by omega)
          (tensorPureChain circleBarSet (torusClassifyingSimplicialSet n) (2*(e 0)) (2*D) x.val y.val),
          tensorPureCycle_closed _ _ x.property y.property _ (by omega)⟩
    let z : simplicialCycles (torusClassifyingSimplicialSet (n+1)) (2*d) :=
      ⟨freeSimplicialMap (torusConsMap n) (2*d) w.val,freeSimplicialMap_closed _ _ _ w.property⟩
    refine ⟨z,?_⟩
    intro f hf
    have heq := simplicialClass_pullback_eval_cycle (torusConsMap n) (torusMonomialCochain (n+1) d f hf)
      (torusMonomialCochain_closed _ _ _ _) w
    change simplicialFreeCohomologyClass (torusMonomialCochain (n+1) d f hf) (chainClass _ _ z)=_ at heq
    rw [heq,torusMonomialCochain_cons]
    let ftail : Fin n→ℕ := fun i => f i.succ
    let F := ∑ i,ftail i
    have hfsplit : f 0+F=d := by
      rw [←hf,Fin.sum_univ_succ]
    change simplicialFreeCohomologyClass (simplicialCrossAt (show 2*(f 0)+2*F=2*d from by omega)
      (circleChernPowerCochain (f 0)) (torusMonomialCochain n F ftail rfl))
      (simplicialPureCrossClass (2*d) (2*(e 0)) (2*D) (by omega) x y)=_
    by_cases h0 : f 0=e 0
    · have hD : F=D := by omega
      have hmatch := simplicialCrossAt_eval_match (show 2*(f 0)+2*F=2*d from by omega)
        (show 2*(e 0)+2*D=2*d from by omega) (congrArg (2*·) h0) (congrArg (2*·) hD)
        (circleChernPowerCochain (f 0)) (torusMonomialCochain n F ftail rfl)
        (circleChernPowerCochain_closed _) (torusMonomialCochain_closed _ _ _ _) x y
      rw [circleChernPowerCochain_cast h0,torusMonomialCochain_cast n ftail rfl (show (∑ i,ftail i)=D from hD) hD] at hmatch
      rw [hmatch,hx,←simplicialFreeCohomologyClass_eval _ (torusMonomialCochain_closed n D ftail hD),hy ftail hD]
      have hequiv : ftail=etail ↔ f=e := by
        constructor
        · intro ht
          funext i
          exact Fin.cases h0 (fun j => congrFun ht j) i
        · intro ht
          exact congrArg (fun g : Fin (n+1)→ℕ => fun j : Fin n => g j.succ) ht
      by_cases ht : f=e
      · rw [ite_eq_left ht,ite_eq_left (hequiv.mpr ht),Fin.prod_univ_succ]
      · rw [ite_eq_right ht,ite_eq_right (fun h => ht (hequiv.mp h)),mul_zero]
    · have hne : f≠e := fun h => h0 (congrFun h 0)
      rw [ite_eq_right hne]
      exact simplicialCrossAt_eval_off _ _ (by omega:2*(e 0)≠2*(f 0)) _ _
        (circleChernPowerCochain_closed _) (torusMonomialCochain_closed _ _ _ _) x y

def torusMonomialIndex (n d : ℕ) := {e : Fin n→ℕ // (∑ i,e i)=d}

def torusMonomialClass (n d : ℕ) (e : torusMonomialIndex n d) :
    simplicialFreeCohomology (torusClassifyingSimplicialSet n) (2*d) :=
  simplicialFreeCohomologyClass (torusMonomialCochain n d e.val e.property)

theorem torusMonomialClass_linearIndependent (n d : ℕ) : LinearIndependent ℚ (torusMonomialClass n d) := by
  classical
  apply linearIndependent_iff'.mpr
  intro s g hs e he
  obtain ⟨z,hz⟩ := torusMonomialCochain_detected n d e.val e.property
  have h := congrArg (fun f : simplicialFreeCohomology (torusClassifyingSimplicialSet n) (2*d) =>
    f (chainClass (freeSimplicialComplex (torusClassifyingSimplicialSet n)) (2*d) z)) hs
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.zero_apply,smul_eq_mul] at h
  have hv (f : torusMonomialIndex n d) :
      torusMonomialClass n d f (chainClass _ _ z)=if f=e then (∏ i,(e.val i).factorial : ℚ) else 0 := by
    unfold torusMonomialClass
    rw [hz f.val f.property]
    by_cases hf : f=e
    · rw [hf]
      simp
    · rw [ite_eq_right hf,ite_eq_right (fun h => hf (Subtype.ext h))]
  simp_rw [hv] at h
  rw [Finset.sum_eq_single e] at h
  · rw [ite_eq_left rfl] at h
    exact (mul_eq_zero.mp h).resolve_right (Finset.prod_ne_zero_iff.mpr fun i _ => Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  · intro f _ hf
    rw [ite_eq_right hf,mul_zero]
  · exact fun hn => (hn he).elim

end Novikov
