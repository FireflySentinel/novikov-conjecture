module

public import Novikov.ProjectivePontryaginNumbers
public import Novikov.ProjectiveProductPontryagin
public import Novikov.SmoothPontryagin

@[expose] public section

noncomputable section

open CategoryTheory Finset HomologicalComplex
open scoped DirectSum BigOperators Classical

namespace Novikov

theorem projectiveProductDegree_eq_sum (l : List ℕ) :
    projectiveProductDegree l = ∑ j : Fin l.length, (l.get j+1) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change (a+1)+projectiveProductDegree l = ∑ j : Fin (l.length+1), ((a :: l).get j+1)
    rw [Fin.sum_univ_succ,ih]
    rfl

theorem projectiveProduct_roots (l : List ℕ) :
    ∀ d : Fin l.length → ℕ,
      ∃ α : rationalCohomology (projectiveProductManifold l).space (2*(2*∑ j, d j)),
        rationalEvenClass (projectiveProductManifold l).space (2*∑ j, d j) α =
            ∏ j, rationalEvenClass _ 1 (projectiveRootClass l j) ^ (2*d j) ∧
          ∀ h : 4*projectiveProductDegree l = 2*(2*∑ j, d j),
            α (h ▸ (projectiveProductManifold l).rationalFundamentalClass) =
              if ∀ j, d j = l.get j+1 then 1 else 0 := by
  induction l with
  | nil =>
    intro d
    refine ⟨rationalCohomologyUnit _,?_,fun h => ?_⟩
    · exact (rationalEvenClass_one _).trans
        (prod_eq_one fun j _ => absurd j.isLt (Nat.not_lt_zero _)).symm
    · exact projectivePointData.pairing.trans
        (ite_eq_left (fun j : Fin [].length => absurd j.isLt (Nat.not_lt_zero _))).symm
  | cons a l ih =>
    let M := (positivelyOrientedComplexProjective a).space
    let N := (projectiveProductManifold l).space
    let K := complexProjectiveTop (2*(a+1))
    let f : M ⟶ K := TopCat.ofHom (positivelyOrientedComplexProjectiveHomeomorph a : ContinuousMap M K)
    let c : rationalCohomology M 2 := rationalCohomologyMap f 2 (complexProjectiveFirstChernClass (2*(a+1)))
    let x := projectiveRootClass l
    let y : Fin (a :: l).length → rationalCohomology (topologicalProduct M N) 2 :=
      projectiveRootClass (a :: l)
    intro d
    obtain ⟨α,hα,hp⟩ := ih (fun j => d j.succ)
    let m := ∑ j : Fin l.length, d j.succ
    let β := rationalEvenPower M c (2*d (0 : Fin (l.length+1)))
    have hn : 2*(2*d (0 : Fin (l.length+1)))+2*(2*m) = 2*(2*∑ j : Fin (a :: l).length, d j) := by
      have h : ∑ j : Fin (a :: l).length, d j = d (0 : Fin (l.length+1))+m := Fin.sum_univ_succ (n := l.length) d
      omega
    refine ⟨rationalCrossProductAt M N _ _ _ hn β α,?_,fun h => ?_⟩
    · change rationalEvenClass (topologicalProduct M N) (2*∑ j : Fin (l.length+1), d j) _ =
        ∏ j : Fin (l.length+1), rationalEvenClass _ 1 (y j) ^ (2*d j)
      rw [Fin.prod_univ_succ]
      have hβ : rationalCohomologyMap (topologicalProductFst M N) (2*(2*d (0 : Fin (l.length+1)))) β =
          rationalEvenPower (topologicalProduct M N) (y (0 : Fin (l.length+1)))
            (2*d (0 : Fin (l.length+1))) := rationalEvenPower_pullback _ _ _
      have h1 : rationalEvenClass (topologicalProduct M N) (2*d (0 : Fin (l.length+1)))
          (rationalCohomologyMap (topologicalProductFst M N) _ β) =
            rationalEvenClass _ 1 (y (0 : Fin (l.length+1))) ^ (2*d (0 : Fin (l.length+1))) := by
        rw [hβ,rationalEvenClass_power]
      have h2 : rationalEvenClass (topologicalProduct M N) (2*m)
          (rationalCohomologyMap (topologicalProductSnd M N) _ α) =
            ∏ j : Fin l.length, rationalEvenClass _ 1 (y j.succ) ^ (2*d j.succ) := by
        have h := (rationalEvenClass_map (topologicalProductSnd M N) (2*m) α).trans
          (congrArg (simplicialEvenPullback (TopCat.toSSet.map (topologicalProductSnd M N))) hα)
        rw [h,map_prod]
        refine prod_congr rfl fun j _ => ?_
        rw [map_pow,← rationalEvenClass_map (topologicalProductSnd M N) 1 (x j)]
        rfl
      rw [← h1,← h2,← evenClass_of (topologicalProduct M N) rfl,← evenClass_of (topologicalProduct M N) rfl,
        ← evenClass_of (topologicalProduct M N) rfl]
      exact evenClass_cup _ _ (even_two_mul _) (even_two_mul _) _ _
    · have hF := projectiveProductManifold_cons_fundamentalClass a l
      have hsum : ∑ j : Fin (a :: l).length, d j = d (0 : Fin (l.length+1))+m :=
        Fin.sum_univ_succ (n := l.length) d
      have hdeg : projectiveProductDegree (a :: l) = (a+1)+projectiveProductDegree l := rfl
      have hcross : (h ▸ (projectiveProductManifold (a :: l)).rationalFundamentalClass :
          rationalHomology (topologicalProduct M N) (2*(2*∑ j : Fin (a :: l).length, d j))) =
          rationalHomologyCrossProductAt M N (4*(a+1)) (4*projectiveProductDegree l) _ (by omega)
            (positivelyOrientedComplexProjective a).rationalFundamentalClass
            (projectiveProductManifold l).rationalFundamentalClass := by
        have key : ∀ (q : ℕ) (e : 4*projectiveProductDegree (a :: l) = q)
            (e' : 4*(a+1)+4*projectiveProductDegree l = q),
            (e ▸ (projectiveProductManifold (a :: l)).rationalFundamentalClass :
              rationalHomology (topologicalProduct M N) q) =
            rationalHomologyCrossProductAt M N (4*(a+1)) (4*projectiveProductDegree l) q e'
              (positivelyOrientedComplexProjective a).rationalFundamentalClass
              (projectiveProductManifold l).rationalFundamentalClass := by
          intro q e e'
          subst e
          exact hF
        exact key _ h (by omega)
      change rationalCrossProductAt M N _ _ _ hn β α
        (h ▸ (projectiveProductManifold (a :: l)).rationalFundamentalClass) = _
      refine (congrArg (fun t => rationalCrossProductAt M N _ _ _ hn β α t) hcross).trans ?_
      by_cases h0 : d (0 : Fin (l.length+1)) = a+1
      · have e1 : 4*(a+1) = 2*(2*d (0 : Fin (l.length+1))) := by omega
        have hm : m = projectiveProductDegree l := by omega
        have e2 : 4*projectiveProductDegree l = 2*(2*m) := by omega
        have key : ∀ (p q : ℕ) (e1 : 4*(a+1) = p) (e2 : 4*projectiveProductDegree l = q)
            (e : p+q = 2*(2*∑ j : Fin (a :: l).length, d j))
            (e' : 4*(a+1)+4*projectiveProductDegree l = 2*(2*∑ j : Fin (a :: l).length, d j))
            (β : rationalCohomology M p) (α : rationalCohomology N q),
            rationalCrossProductAt M N p q _ e β α
              (rationalHomologyCrossProductAt M N (4*(a+1)) (4*projectiveProductDegree l) _ e'
                (positivelyOrientedComplexProjective a).rationalFundamentalClass
                (projectiveProductManifold l).rationalFundamentalClass) =
            β (e1 ▸ (positivelyOrientedComplexProjective a).rationalFundamentalClass) *
              α (e2 ▸ (projectiveProductManifold l).rationalFundamentalClass) := by
          intro p q e1 e2 e e' β α
          subst e1 e2
          exact rationalCrossProduct_pairingAt M N _ _ _ _ β α _ _
        rw [key _ _ e1 e2 hn (by omega)]
        have hβ : β (e1 ▸ (positivelyOrientedComplexProjective a).rationalFundamentalClass) = 1 := by
          have key : ∀ (k : ℕ) (hk : k = a+1) (e : 4*(a+1) = 2*(2*k)),
              rationalEvenPower M c (2*k)
                (e ▸ (positivelyOrientedComplexProjective a).rationalFundamentalClass) = 1 := by
            intro k hk e
            subst hk
            have h1 : rationalEvenPower K (complexProjectiveFirstChernClass (2*(a+1))) (2*(a+1))
                (rationalHomologyMap f (2*(2*(a+1)))
                  (e ▸ (positivelyOrientedComplexProjective a).rationalFundamentalClass)) = 1 :=
              positivelyOrientedComplexProjective_topChern_eq_one a
            rw [← LinearMap.dualMap_apply] at h1
            change rationalCohomologyMap f (2*(2*(a+1)))
              (rationalEvenPower K (complexProjectiveFirstChernClass (2*(a+1))) (2*(a+1))) _ = 1 at h1
            rw [rationalEvenPower_pullback] at h1
            exact h1
          exact key _ h0 e1
        rw [hβ,one_mul,hp e2]
        refine if_congr ?_ rfl rfl
        constructor
        · intro h j
          exact Fin.cases (motive := fun j : Fin (l.length+1) => d j = (a :: l).get j+1) h0 h j
        · intro h j
          exact h j.succ
      · have key := rationalCrossProduct_pairingAt_off M N _ _ (4*(a+1)) (4*projectiveProductDegree l) _ hn
          (show 4*(a+1)+4*projectiveProductDegree l = 2*(2*∑ j : Fin (a :: l).length, d j) by omega)
          (by omega) β α (positivelyOrientedComplexProjective a).rationalFundamentalClass
          (projectiveProductManifold l).rationalFundamentalClass
        rw [key]
        exact (ite_eq_right fun h => h0 (h (0 : Fin (l.length+1)))).symm

namespace PontryaginNumbers

variable {i : ℕ}

def partitionList (I : Nat.Partition i) : List ℕ := I.parts.toList.map (· - 1)

theorem evenEvaluation_rationalEvenClass_of {X : TopCat.{0}} {k m n : ℕ} (hk : k = m)
    (z : rationalHomology X n) (h : n = 2*m) (h' : n = 2*k) (α : rationalCohomology X (2*k)) :
    evenEvaluation X m (h ▸ z) (rationalEvenClass X k α) = α (h' ▸ z) := by
  subst hk
  subst h
  exact evenEvaluation_rationalEvenClass _ _ _ _

theorem exists_of_productRoots {D n : ℕ} (hD : D = n) (N : ClosedOrientedManifold.{0} (4*D))
    (l : List ℕ) (hN : PontryaginDef.IsSmoothAtlas N) (hs : ordinarySignature N=1)
    (x : Fin l.length → rationalCohomology N.space 2)
    (hx : ∀ d : Fin l.length → ℕ,
      ∃ α : rationalCohomology N.space (2*(2*∑ j, d j)),
        rationalEvenClass N.space (2*∑ j, d j) α = ∏ j, rationalEvenClass _ 1 (x j) ^ (2*d j) ∧
          ∀ h : 4*D = 2*(2*∑ j, d j),
            α (h ▸ N.rationalFundamentalClass) = if ∀ j, d j = l.get j+1 then 1 else 0)
    (hq : ∀ k, ∃ p : rationalCohomology N.space (4*(k+1)),
      PontryaginDef.IsSmoothRationalPontryagin N k p ∧ evenClass _ p =
        (∏ j : Fin l.length, (1+Polynomial.C (evenClass _ (x j)^2)*Polynomial.X)^(2*(l.get j+1)+1)).coeff
          (k+1)) :
    ∃ N : ClosedOrientedManifold.{0} (4*n), PontryaginDef.IsSmoothAtlas N ∧
      ∃ x : Fin l.length → rationalCohomology N.space 2,
        (∀ d : Fin l.length → ℕ, ∑ j, d j = n → ∀ h : 4*n = 2*(2*n),
          evenEvaluation N.space (2*n) (h ▸ N.rationalFundamentalClass)
            (∏ j, evenClass N.space (x j) ^ (2 * d j)) = if ∀ j, d j = l.get j+1 then 1 else 0) ∧
        (∀ k, ∃ p : rationalCohomology N.space (4*(k+1)),
          PontryaginDef.IsSmoothRationalPontryagin N k p ∧ evenClass _ p =
            (∏ j : Fin l.length, (1+Polynomial.C (evenClass _ (x j)^2)*Polynomial.X)^(2*(l.get j+1)+1)).coeff
              (k+1)) ∧ ordinarySignature N=1 := by
  subst hD
  refine ⟨N,hN,x,fun d hd h => ?_,hq,hs⟩
  obtain ⟨α,hα,hp⟩ := hx d
  have hc : ∏ j, evenClass N.space (x j) ^ (2 * d j) = rationalEvenClass N.space (2*∑ j, d j) α := by
    rw [hα]
    exact prod_congr rfl fun j _ => congrArg (· ^ (2 * d j)) (evenClass_of N.space (n := 1) rfl (x j))
  rw [hc,evenEvaluation_rationalEvenClass_of (congrArg (2*·) hd) N.rationalFundamentalClass h
    (by omega) α,hp (by omega)]

theorem exists_projectiveManifold (I : Nat.Partition i) :
    ∃ N : ClosedOrientedManifold.{0} (4*i), PontryaginDef.IsSmoothAtlas N ∧
      ∃ x : I.parts → rationalCohomology N.space 2,
        (∀ d : I.parts → ℕ, ∑ j, d j = i →
          evenEvaluation N.space (2*i) ((show 4*i = 2*(2*i) by omega) ▸ N.rationalFundamentalClass)
            (∏ j, evenClass N.space (x j) ^ (2 * d j)) = if ∀ j, d j = (j : ℕ) then 1 else 0) ∧
        (∀ k, ∃ p : rationalCohomology N.space (4*(k+1)),
          PontryaginDef.IsSmoothRationalPontryagin N k p ∧ evenClass _ p =
            MvPolynomial.aeval (fun j => evenClass _ (x j) ^ 2) (projectiveClass I (k+1))) ∧
        ordinarySignature N=1 := by
  let l := partitionList I
  have hlen : I.parts.toList.length = l.length := (List.length_map _).symm
  have hI : (I.parts.toList : Multiset ℕ) = I.parts := Multiset.coe_toList _
  have e₀ : ∃ e : I.parts ≃ Fin l.length, ∀ j : I.parts, l.get (e j)+1 = (j : ℕ) := by
    have key : ∀ (s : Multiset ℕ) (t : List ℕ), (t : Multiset ℕ) = s → (∀ k ∈ t, 0 < k) →
        ∃ e : s ≃ Fin (t.map (· - 1)).length, ∀ j : s, (t.map (· - 1)).get (e j)+1 = (j : ℕ) := by
      intro s t ht hpos
      subst ht
      have hm : (univ.val.map fun j : (t : Multiset ℕ) => (j : ℕ)) = univ.val.map t.get := by
        rw [Multiset.map_univ_coe,Fin.univ_val_map,List.ofFn_get]
      have hc : ∀ c : ℕ, Fintype.card {j : (t : Multiset ℕ) // (j : ℕ) = c} =
          Fintype.card {k : Fin t.length // t.get k = c} := by
        intro c
        have h := congrArg (Multiset.count c) hm
        rw [Multiset.count_map,Multiset.count_map] at h
        rw [Fintype.card_subtype,Fintype.card_subtype]
        simpa only [eq_comm,Finset.card_def,Finset.filter_val] using h
      let e := Equiv.ofFiberEquiv (f := fun j : (t : Multiset ℕ) => (j : ℕ)) (g := t.get)
        fun c => Fintype.equivOfCardEq (hc c)
      refine ⟨e.trans (finCongr (List.length_map _).symm),fun j => ?_⟩
      have h : t.get (e j) = (j : ℕ) := Equiv.ofFiberEquiv_map _ j
      have hj : 0 < t.get (e j) := hpos _ (List.get_mem _ _)
      simp only [List.get_eq_getElem,Equiv.trans_apply,finCongr_apply,Fin.val_cast,List.getElem_map] at h hj ⊢
      omega
    exact key I.parts I.parts.toList hI fun k hk => I.parts_pos (Multiset.mem_toList.mp hk)
  obtain ⟨e,he⟩ := e₀
  have hdeg : projectiveProductDegree l = i := by
    rw [projectiveProductDegree_eq_sum,← Equiv.sum_comp e]
    simp only [he]
    exact sum_parts I
  obtain ⟨N,hN,x,hx,hq,hs⟩ := exists_of_productRoots hdeg (projectiveProductManifold l) l
    (projectiveProductManifold_smooth l) (ordinarySignature_projectiveProductManifold l) (projectiveRootClass l) (projectiveProduct_roots l)
    (projectiveProductManifold_pontryagin l)
  refine ⟨N,hN,fun j => x (e j),fun d hd => ?_,fun k => ?_,hs⟩
  swap
  · obtain ⟨p,hp,hc⟩ := hq k
    refine ⟨p,hp,hc.trans ?_⟩
    unfold projectiveClass totalClass
    change _ = (MvPolynomial.aeval (R := ℕ) fun j : I.parts => evenClass _ (x (e j)) ^ 2).toRingHom _
    rw [← Polynomial.coeff_map,Polynomial.map_prod,← Equiv.prod_comp e]
    refine congrArg (fun P => Polynomial.coeff P (k+1)) (prod_congr rfl fun j _ => ?_)
    rw [Polynomial.map_pow,Polynomial.map_add,Polynomial.map_one,Polynomial.map_mul,
      Polynomial.map_C,Polynomial.map_X,he j]
    simp only [AlgHom.toRingHom_eq_coe,RingHom.coe_coe,MvPolynomial.aeval_X]
  have h := hx (fun k => d (e.symm k)) ((Equiv.sum_comp e.symm d).trans hd) (by omega)
  have hprod : ∏ j, evenClass N.space (x (e j)) ^ (2 * d j) =
      ∏ k, evenClass N.space (x k) ^ (2 * d (e.symm k)) := by
    rw [← Equiv.prod_comp e (fun k => evenClass N.space (x k) ^ (2 * d (e.symm k)))]
    exact prod_congr rfl fun j _ => by rw [e.symm_apply_apply]
  rw [hprod,h]
  refine if_congr ?_ rfl rfl
  constructor
  · intro hk j
    have := hk (e j)
    rw [e.symm_apply_apply,he] at this
    exact this
  · intro hj k
    have := hj (e.symm k)
    rw [this,← he,e.apply_symm_apply]

end PontryaginNumbers

theorem exists_projectiveDetectingManifolds (i : ℕ) :
    ∃ N : Nat.Partition i → ClosedOrientedManifold.{0} (4*i),
      (∀ I, PontryaginDef.IsSmoothAtlas (N I)) ∧
      (∀ (P : MvPolynomial (Fin i) ℚ) (hP : P.IsWeightedHomogeneous (fun j : Fin i => j.val+1) i),
        (∀ I, ∀ p : ∀ j : Fin i, rationalCohomology (N I).space (4*(j.val+1)),
          (∀ j : Fin i, PontryaginDef.IsSmoothRationalPontryagin (N I) j.val (p j)) →
          characteristicClassOfPolynomial (N I).space i i P hP p
            (N I).rationalFundamentalClass = 0) → P = 0) ∧
      (∀ I, ∀ L : rationalCohomology (N I).space (4*i),
        PontryaginDef.IsSmoothHirzebruchLClass (N I) i L → L (N I).rationalFundamentalClass = 1) ∧
      ∀ I, ordinarySignature (N I)=1 := by
  choose N hN x hx hq hs using fun I : Nat.Partition i => PontryaginNumbers.exists_projectiveManifold I
  choose p hp hc using hq
  have key (I : Nat.Partition i) (P : MvPolynomial (Fin i) ℚ)
      (hP : P.IsWeightedHomogeneous (fun j : Fin i => j.val+1) i)
      (p' : ∀ j : Fin i, rationalCohomology (N I).space (4*(j.val+1)))
      (hp' : ∀ j : Fin i, PontryaginDef.IsSmoothRationalPontryagin (N I) j.val (p' j)) :
      characteristicClassOfPolynomial (N I).space i i P hP p' (N I).rationalFundamentalClass =
        MvPolynomial.lcoeff ℚ (PontryaginNumbers.rootMonomial I) (MvPolynomial.aeval
          (fun k : Fin i => PontryaginNumbers.rationalProjectiveClass I (k.val+1)) P) := by
    have e : p' = fun j : Fin i => p I j.val := funext fun j =>
      (PontryaginDef.isSmoothRationalPontryagin_existsUnique (N I) (hN I) j.val).unique
        (hp' j) (hp I j.val)
    subst e
    exact PontryaginNumbers.characteristicClass_projectiveNumbers I (N I).space
      (N I).rationalFundamentalClass (x I) _ (fun k => hc I k.val) (hx I) P hP
  refine ⟨N,hN,fun P hP h => ?_,fun I L hL => ?_,hs⟩
  · exact PontryaginNumbers.eq_zero_of_projectiveNumbers P hP fun I =>
      (key I P hP _ fun j => hp I j.val).symm.trans (h I _ fun j => hp I j.val)
  · obtain ⟨p',hp',rfl⟩ := hL
    exact (key I _ _ p' hp').trans (PontryaginNumbers.coeff_hirzebruchL_projective I)

end Novikov
