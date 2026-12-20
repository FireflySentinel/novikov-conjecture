module

public import Novikov.PontryaginNumberMatrix
public import Novikov.HirzebruchRiccati
public import Novikov.HirzebruchLPolynomial
public import Novikov.RationalEvenPower
public import Novikov.SimplicialEvenPullback
public import Mathlib.Algebra.MvPolynomial.Funext

@[expose] public section

noncomputable section

open CategoryTheory Finset
open scoped DirectSum BigOperators Classical

namespace Novikov

section EvenRing

variable (X : TopCat.{0})

def evenClass {d : ℕ} (a : rationalCohomology X d) :
    simplicialEvenCohomologyRing (TopCat.toSSet.obj X) :=
  if h : d = 2*(d/2) then rationalEvenClass X (d/2) (h ▸ a) else 0

theorem evenClass_of {d n : ℕ} (h : d = 2*n) (a : rationalCohomology X d) :
    evenClass X a = rationalEvenClass X n (h ▸ a) := by
  subst h
  have key : ∀ m (h' : 2*n = 2*m), rationalEvenClass X m (h' ▸ a) = rationalEvenClass X n a := by
    intro m h'
    have e : n = m := by omega
    subst e
    rfl
  have h' : 2*n = 2*(2*n/2) := by omega
  unfold evenClass
  rw [dite_eq_left h']
  exact key _ h'

theorem evenClass_cast {d e : ℕ} (h : d = e) (a : rationalCohomology X d) :
    evenClass X (h ▸ a) = evenClass X a := by
  subst h
  rfl

theorem evenClass_unit : evenClass X (rationalCohomologyUnit X) = 1 :=
  (evenClass_of X (n := 0) rfl (rationalCohomologyUnit X)).trans (rationalEvenClass_one X)

theorem evenClass_cup {p q r : ℕ} (h : p+q = r) (hp : Even p) (hq : Even q)
    (a : rationalCohomology X p) (b : rationalCohomology X q) :
    evenClass X (rationalCupProduct X p q r h a b) = evenClass X a * evenClass X b := by
  obtain ⟨m,hm⟩ := hp
  obtain ⟨n,hn⟩ := hq
  have hm' : p = 2*m := by omega
  have hn' : q = 2*n := by omega
  subst hm' hn'
  have hr : r = 2*(m+n) := by omega
  subst hr
  rw [evenClass_of X (n := m) rfl a,evenClass_of X (n := n) rfl b,evenClass_of X (n := m+n) rfl]
  exact rationalEvenClass_mul X m n a b

theorem evenClass_power {d : ℕ} (hd : Even d) (a : rationalCohomology X d) (k : ℕ) :
    evenClass X (rationalCohomologyPower X d a k) = evenClass X a ^ k := by
  induction k with
  | zero =>
    rw [pow_zero]
    change evenClass X ((Nat.zero_mul d).symm ▸ rationalCohomologyUnit X) = 1
    rw [evenClass_cast,evenClass_unit]
  | succ k ih =>
    change evenClass X (rationalCupProduct X (k*d) d ((k+1)*d) _
      (rationalCohomologyPower X d a k) a) = _
    exact (evenClass_cup X _ (hd.mul_left k) hd _ _).trans (by rw [ih,pow_succ])

theorem even_characteristicMonomialDegree {n : ℕ} (d : Fin n →₀ ℕ) (l : List (Fin n)) :
    Even (characteristicMonomialDegree d l) := by
  induction l with
  | nil => exact ⟨0,rfl⟩
  | cons k l ih =>
    change Even (d k * (4*(k.val+1)) + characteristicMonomialDegree d l)
    exact Even.add (Even.mul_left ⟨2*(k.val+1),by ring⟩ _) ih

theorem evenClass_characteristicCupMonomial {n : ℕ}
    (p : ∀ k : Fin n, rationalCohomology X (4*(k.val+1))) (d : Fin n →₀ ℕ) (l : List (Fin n)) :
    evenClass X (characteristicCupMonomial X p d l) = (l.map fun k => evenClass X (p k) ^ d k).prod := by
  induction l with
  | nil => exact evenClass_unit X
  | cons k l ih =>
    have h4 : Even (4*(k.val+1)) := ⟨2*(k.val+1),by ring⟩
    change evenClass X (rationalCupProduct X (d k*(4*(k.val+1))) (characteristicMonomialDegree d l)
      (characteristicMonomialDegree d (k::l)) rfl
      (rationalCohomologyPower X _ (p k) (d k)) (characteristicCupMonomial X p d l)) = _
    exact (evenClass_cup X _ (h4.mul_left _) (even_characteristicMonomialDegree d l) _ _).trans
      (by rw [evenClass_power X h4,ih,List.map_cons,List.prod_cons])

def evenEvaluation (n : ℕ) (z : rationalHomology X (2*n)) :
    simplicialEvenCohomologyRing (TopCat.toSSet.obj X) →+ ℚ :=
  simplicialEvenEval (TopCat.toSSet.obj X) n ((freeSingularHomologyIso X (2*n)).toLinearEquiv.symm z)

theorem evenEvaluation_rationalEvenClass (n : ℕ) (z : rationalHomology X (2*n))
    (a : rationalCohomology X (2*n)) : evenEvaluation X n z (rationalEvenClass X n a) = a z := by
  have h : (rationalEvenClass X n a) n = (freeSingularHomologyIso X (2*n)).toLinearEquiv.dualMap a :=
    DirectSum.of_eq_same n _
  change (rationalEvenClass X n a) n ((freeSingularHomologyIso X (2*n)).toLinearEquiv.symm z) = a z
  rw [h,LinearEquiv.dualMap_apply,LinearEquiv.apply_symm_apply]

theorem apply_eq_evenEvaluation {d n : ℕ} (h : d = 2*n) (a : rationalCohomology X d)
    (z : rationalHomology X d) : a z = evenEvaluation X n (h ▸ z) (evenClass X a) := by
  subst h
  rw [evenClass_of X (n := n) rfl]
  exact (evenEvaluation_rationalEvenClass X n z a).symm

theorem characteristicClassOfPolynomial_eval (i : ℕ) (P : MvPolynomial (Fin i) ℚ)
    (hP : P.IsWeightedHomogeneous (fun k : Fin i => k.val+1) i)
    (p : ∀ k : Fin i, rationalCohomology X (4*(k.val+1))) (z : rationalHomology X (4*i)) :
    characteristicClassOfPolynomial X i i P hP p z =
      ∑ d ∈ P.support, P.coeff d *
        evenEvaluation X (2*i) ((show 4*i = 2*(2*i) by omega) ▸ z) (∏ k, evenClass X (p k) ^ d k) := by
  rw [← Finset.sum_attach P.support]
  unfold characteristicClassOfPolynomial
  rw [LinearMap.sum_apply,Finset.univ_eq_attach]
  refine Finset.sum_congr rfl (fun d _ => ?_)
  rw [LinearMap.smul_apply,smul_eq_mul]
  refine congrArg _ ?_
  rw [apply_eq_evenEvaluation X (n := 2*i) (show 4*i = 2*(2*i) by omega),evenClass_cast,
    evenClass_characteristicCupMonomial,Fin.prod_univ_def]

end EvenRing

namespace PontryaginNumbers

variable {i : ℕ}

def totalClass (I : Nat.Partition i) : Polynomial (MvPolynomial I.parts ℕ) :=
  ∏ j : I.parts, (1 + Polynomial.C (MvPolynomial.X j) * Polynomial.X)^(2*(j : ℕ)+1)

def projectiveClass (I : Nat.Partition i) (k : ℕ) : MvPolynomial I.parts ℕ := (totalClass I).coeff k

def rationalProjectiveClass (I : Nat.Partition i) (k : ℕ) : MvPolynomial I.parts ℚ :=
  MvPolynomial.map (Nat.castRingHom ℚ) (projectiveClass I k)

def rootMonomial (I : Nat.Partition i) : I.parts →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun j => (j : ℕ)

theorem sum_parts (I : Nat.Partition i) : ∑ j : I.parts, (j : ℕ) = i := by
  rw [Finset.sum_eq_multiset_sum,Multiset.map_univ_coe,I.parts_sum]

theorem rationalProjectiveClass_eq_coeff (I : Nat.Partition i) (k : ℕ) :
    rationalProjectiveClass I k =
      (∏ j : I.parts, (1 + Polynomial.C (MvPolynomial.X j) * Polynomial.X)^(2*(j : ℕ)+1) :
        Polynomial (MvPolynomial I.parts ℚ)).coeff k := by
  unfold rationalProjectiveClass projectiveClass totalClass
  rw [← Polynomial.coeff_map,Polynomial.map_prod]
  simp only [Polynomial.map_pow,Polynomial.map_add,Polynomial.map_one,Polynomial.map_mul,
    Polynomial.map_C,Polynomial.map_X,MvPolynomial.map_X]

theorem rationalProjectiveClass_zero (I : Nat.Partition i) : rationalProjectiveClass I 0 = 1 := by
  rw [rationalProjectiveClass_eq_coeff,Polynomial.coeff_zero_eq_eval_zero,Polynomial.eval_prod]
  exact Finset.prod_eq_one fun j _ => by simp

theorem inverseClass_relation {A : Type*} [CommRing A] [Algebra ℚ A] (q : ℕ → A) (hq : q 0 = 1)
    (k : ℕ) : ∑ a ∈ antidiagonal (k+1), inverseClass q a.1 * q a.2 = 0 := by
  rw [← Finset.Nat.sum_antidiagonal_swap]
  simp only [Prod.fst_swap,Prod.snd_swap]
  rw [Nat.sum_antidiagonal_eq_sum_range_succ_mk,sum_range_succ']
  simp only [Nat.sub_zero,Nat.succ_sub_succ_eq_sub,hq,mul_one]
  have h : inverseClass q (k+1) = -∑ m ∈ range (k+1), q (m+1) * inverseClass q (k-m) := by
    rw [inverseClass,Fin.sum_univ_eq_sum_range fun m => q (m+1) * inverseClass q (k-m)]
  rw [h,add_neg_eq_zero]
  exact sum_congr rfl fun m _ => mul_comm _ _

theorem prod_inverseClass_mem_monomialSpan {A : Type*} [CommRing A] [Algebra ℚ A] (q : ℕ → A)
    (s : Multiset ℕ) : (s.map (inverseClass q)).prod ∈ monomialSpan q s.sum := by
  induction s using Multiset.induction_on with
  | empty =>
    rw [Multiset.map_zero,Multiset.prod_zero,Multiset.sum_zero]
    exact one_mem_monomialSpan q
  | cons a s ih =>
    rw [Multiset.map_cons,Multiset.prod_cons,Multiset.sum_cons]
    exact mul_mem_monomialSpan q (inverseClass_mem_monomialSpan q a) ih

theorem det_tangentNumber_ne_zero :
    (Matrix.of fun K I : Nat.Partition i => MvPolynomial.lcoeff ℚ (rootMonomial I)
      ((K.parts.map (rationalProjectiveClass I)).prod)).det ≠ 0 := by
  have hr : (Matrix.of fun K I : Nat.Partition i => MvPolynomial.lcoeff ℚ (rootMonomial I)
      ((K.parts.map (inverseClass (rationalProjectiveClass I))).prod)).det ≠ 0 := by
    refine det_pontryaginNumber_ne_zero (A := fun I => MvPolynomial I.parts ℚ)
      (fun I j => MvPolynomial.X j) (fun I => MvPolynomial.lcoeff ℚ (rootMonomial I)) ?_
      (fun I => inverseClass (rationalProjectiveClass I)) (fun I => by rw [inverseClass]) ?_
    · intro I d _
      have e : ∏ j, (MvPolynomial.X j : MvPolynomial I.parts ℚ)^d j =
          MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm d) 1 := by
        rw [MvPolynomial.monomial_eq,MvPolynomial.C_1,one_mul,
          Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
        rfl
      rw [e,MvPolynomial.lcoeff_apply,MvPolynomial.coeff_monomial]
      refine if_congr ?_ rfl rfl
      unfold rootMonomial
      rw [Finsupp.equivFunOnFinite.symm.injective.eq_iff,funext_iff]
    · intro I k
      simp only [← rationalProjectiveClass_eq_coeff]
      exact inverseClass_relation _ (rationalProjectiveClass_zero I) k
  let V : ℕ → MvPolynomial ℕ ℚ := fun m => if m = 0 then 1 else MvPolynomial.X m
  have hD : ∀ K : Nat.Partition i, ∃ c : Nat.Partition i → ℚ, ∀ I : Nat.Partition i,
      (K.parts.map (inverseClass (rationalProjectiveClass I))).prod =
        ∑ J, c J • (J.parts.map (rationalProjectiveClass I)).prod := by
    intro K
    have h := prod_inverseClass_mem_monomialSpan V K.parts
    rw [K.parts_sum,monomialSpan,Submodule.mem_span_range_iff_exists_fun] at h
    obtain ⟨c,hc⟩ := h
    refine ⟨c,fun I => ?_⟩
    have hV : (fun m => MvPolynomial.aeval (rationalProjectiveClass I) (V m)) =
        rationalProjectiveClass I := by
      funext m
      by_cases hm : m = 0
      · simp only [V,hm,ite_true,map_one,rationalProjectiveClass_zero]
      · simp only [V,hm,ite_false,MvPolynomial.aeval_X]
    have h := congrArg (MvPolynomial.aeval (rationalProjectiveClass I)) hc
    rw [map_sum,map_multiset_prod,Multiset.map_map] at h
    have hl : K.parts.map (inverseClass (rationalProjectiveClass I)) =
        K.parts.map (MvPolynomial.aeval (rationalProjectiveClass I) ∘ inverseClass V) := by
      refine Multiset.map_congr rfl fun k _ => ?_
      rw [Function.comp_apply,map_inverseClass,hV]
    rw [hl,← h]
    refine sum_congr rfl fun J _ => ?_
    rw [map_smul,map_multiset_prod,Multiset.map_map]
    exact congrArg (fun t => c J • t) (congrArg Multiset.prod (Multiset.map_congr rfl fun k _ =>
      congrFun hV k))
  choose D hD using hD
  intro h0
  have hM : (Matrix.of fun K I : Nat.Partition i => MvPolynomial.lcoeff ℚ (rootMonomial I)
      ((K.parts.map (inverseClass (rationalProjectiveClass I))).prod)) =
      Matrix.of D * Matrix.of fun K I : Nat.Partition i => MvPolynomial.lcoeff ℚ (rootMonomial I)
        ((K.parts.map (rationalProjectiveClass I)).prod) := by
    ext K I
    rw [Matrix.mul_apply,Matrix.of_apply,hD K I,map_sum]
    exact sum_congr rfl fun J _ => by rw [map_smul,smul_eq_mul,Matrix.of_apply,Matrix.of_apply]
  exact hr (by rw [hM,Matrix.det_mul,h0,mul_zero])

def monomialParts (d : Fin i →₀ ℕ) : Multiset ℕ :=
  ∑ k : Fin i, Multiset.replicate (d k) (k.val+1)

theorem count_monomialParts (d : Fin i →₀ ℕ) (k : Fin i) :
    (monomialParts d).count (k.val+1) = d k := by
  unfold monomialParts
  rw [Multiset.count_sum',sum_eq_single k]
  · rw [Multiset.count_replicate_self]
  · intro l _ hl
    rw [Multiset.count_replicate,ite_eq_right]
    exact fun h => hl (Fin.ext (by omega))
  · exact fun h => absurd (mem_univ _) h

theorem prod_map_monomialParts {M : Type*} [CommMonoid M] (f : ℕ → M) (d : Fin i →₀ ℕ) :
    ((monomialParts d).map f).prod = ∏ k : Fin i, f (k.val+1) ^ d k := by
  have h := map_sum (Multiset.mapAddMonoidHom f) (fun k : Fin i => Multiset.replicate (d k) (k.val+1)) univ
  change (monomialParts d).map f = ∑ k : Fin i, (Multiset.replicate (d k) (k.val+1)).map f at h
  rw [h,Multiset.prod_sum]
  exact prod_congr rfl fun k _ => by rw [Multiset.map_replicate,Multiset.prod_replicate]

theorem sum_monomialParts (d : Fin i →₀ ℕ) :
    (monomialParts d).sum = Finsupp.weight (fun k : Fin i => k.val+1) d := by
  unfold monomialParts
  rw [Finsupp.weight_eq_sum,Multiset.sum_sum]
  exact sum_congr rfl fun k _ => by rw [Multiset.sum_replicate]

theorem eq_zero_of_projectiveNumbers (P : MvPolynomial (Fin i) ℚ)
    (hP : P.IsWeightedHomogeneous (fun k : Fin i => k.val+1) i)
    (h : ∀ I : Nat.Partition i, MvPolynomial.lcoeff ℚ (rootMonomial I)
      (MvPolynomial.aeval (fun k : Fin i => rationalProjectiveClass I (k.val+1)) P) = 0) : P = 0 := by
  have hs : ∀ d ∈ P.support, (monomialParts d).sum = i := fun d hd =>
    (sum_monomialParts d).trans (hP (MvPolynomial.mem_support_iff.mp hd))
  have hpos : ∀ (d : Fin i →₀ ℕ) (m : ℕ), m ∈ monomialParts d → 0 < m := by
    intro d m hm
    obtain ⟨k,_,hk⟩ := Multiset.mem_sum.mp hm
    rw [Multiset.eq_of_mem_replicate hk]
    exact Nat.succ_pos _
  let c : Nat.Partition i → ℚ := fun K => ∑ d ∈ P.support with monomialParts d = K.parts, P.coeff d
  let M : Matrix (Nat.Partition i) (Nat.Partition i) ℚ := Matrix.of fun K I =>
    MvPolynomial.lcoeff ℚ (rootMonomial I) ((K.parts.map (rationalProjectiveClass I)).prod)
  have hc : Matrix.vecMul c M = 0 := by
    funext I
    have e : MvPolynomial.aeval (fun k : Fin i => rationalProjectiveClass I (k.val+1)) P =
        ∑ d ∈ P.support, MvPolynomial.C (P.coeff d) *
          ((monomialParts d).map (rationalProjectiveClass I)).prod := by
      conv_lhs => rw [P.as_sum]
      rw [map_sum]
      refine sum_congr rfl fun d _ => ?_
      rw [MvPolynomial.aeval_monomial,Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
        prod_map_monomialParts]
      rfl
    have h0 := h I
    rw [e,map_sum] at h0
    change ∑ K, c K * M K I = 0
    rw [← h0]
    have hK : ∀ K : Nat.Partition i, c K * M K I = ∑ d ∈ P.support with monomialParts d = K.parts,
        MvPolynomial.lcoeff ℚ (rootMonomial I) (MvPolynomial.C (P.coeff d) *
          ((monomialParts d).map (rationalProjectiveClass I)).prod) := by
      intro K
      rw [sum_mul]
      refine sum_congr rfl fun d hd => ?_
      rw [MvPolynomial.lcoeff_apply,MvPolynomial.coeff_C_mul,(mem_filter.mp hd).2]
      rfl
    simp only [hK,sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun d hd => ?_
    let K : Nat.Partition i := ⟨monomialParts d,fun hm => hpos d _ hm,hs d hd⟩
    rw [sum_eq_single K]
    · exact ite_eq_left rfl
    · intro L _ hL
      exact ite_eq_right fun e => hL (Nat.Partition.ext e.symm)
    · exact fun h => absurd (mem_univ _) h
  have hc0 : c = 0 := by
    by_contra hne
    exact det_tangentNumber_ne_zero (Matrix.exists_vecMul_eq_zero_iff.mp ⟨c,hne,hc⟩)
  by_contra hP0
  obtain ⟨d,hd⟩ := MvPolynomial.ne_zero_iff.mp hP0
  have hd' := MvPolynomial.mem_support_iff.mpr hd
  let K : Nat.Partition i := ⟨monomialParts d,fun hm => hpos d _ hm,hs d hd'⟩
  have h1 : c K = P.coeff d := by
    refine sum_eq_single_of_mem d (mem_filter.mpr ⟨hd',rfl⟩) fun e he hne => ?_
    refine absurd (Finsupp.ext fun k => ?_) hne
    rw [← count_monomialParts e k,← count_monomialParts d k,(mem_filter.mp he).2]
  exact hd (h1.symm.trans (congrFun hc0 K))

theorem rename_castLE_hirzebruchLPolynomial {n k : ℕ} (h : k ≤ n) :
    MvPolynomial.rename (Fin.castLE h) (hirzebruchLPolynomial k k) = hirzebruchLPolynomial n k := by
  refine MvPolynomial.funext fun f => ?_
  rw [MvPolynomial.eval_rename]
  have key : ∀ (n : ℕ) (h : k ≤ n) (f : Fin n → ℚ),
      MvPolynomial.aeval (f ∘ Fin.castLE h) (hirzebruchLPolynomial k k) =
        MvPolynomial.aeval f (hirzebruchLPolynomial n k) := by
    intro n h
    induction n, h using Nat.le_induction with
    | base => exact fun f => rfl
    | succ n hn ih =>
      intro f
      rw [hirzebruchLPolynomial_eval_dropLast n k hn f]
      exact ih (fun j => f j.castSucc)
  exact key n h f

theorem coeff_hirzebruchL_projective (I : Nat.Partition i) :
    MvPolynomial.lcoeff ℚ (rootMonomial I)
      (MvPolynomial.aeval (fun k : Fin i => rationalProjectiveClass I (k.val+1))
        (hirzebruchLPolynomial i i)) = 1 := by
  let N := Fintype.card (Root I)
  have hN : i ≤ N := by
    calc i = ∑ j : I.parts, (j : ℕ) := (sum_parts I).symm
      _ ≤ ∑ j : I.parts, (2*(j : ℕ)+1) := sum_le_sum fun j _ => by omega
      _ = N := by
        change _ = Fintype.card (Σ j : I.parts, Fin (2*(j : ℕ)+1))
        rw [Fintype.card_sigma]
        simp only [Fintype.card_fin]
  let e : Root I ≃ Fin N := Fintype.equivFin _
  let z : Fin N → MvPolynomial I.parts ℚ := fun m => MvPolynomial.X (e.symm m).1
  have hq : ∀ k, rationalProjectiveClass I k = MvPolynomial.aeval z (MvPolynomial.esymm (Fin N) ℚ k) := by
    intro k
    rw [← MvPolynomial.rename_esymm (Root I) ℚ k e,MvPolynomial.aeval_rename]
    have hz : z ∘ e = fun r : Root I => (MvPolynomial.X r.1 : MvPolynomial I.parts ℚ) := by
      funext r
      simp only [z,Function.comp_apply,e.symm_apply_apply]
    rw [hz,← coeff_prod_one_add,Fintype.prod_sigma,rationalProjectiveClass_eq_coeff]
    simp only [prod_const,card_univ,Fintype.card_fin]
  have h1 : MvPolynomial.aeval (fun k : Fin i => rationalProjectiveClass I (k.val+1))
      (hirzebruchLPolynomial i i) =
        MvPolynomial.aeval z (hirzebruchRootPolynomial (Fin N) i) := by
    rw [← hirzebruchLPolynomial_esymm N i,← rename_castLE_hirzebruchLPolynomial hN,
      MvPolynomial.aeval_rename,MvPolynomial.comp_aeval_apply]
    have e1 : (fun k : Fin i => rationalProjectiveClass I (k.val+1)) =
        fun k : Fin i => MvPolynomial.aeval z
          (((fun m : Fin N => MvPolynomial.esymm (Fin N) ℚ (m.val+1)) ∘ Fin.castLE hN) k) := by
      funext k
      exact hq _
    rw [e1]
  have h2 : MvPolynomial.aeval z (hirzebruchRootPolynomial (Fin N) i) =
      PowerSeries.coeff i (∏ j : I.parts, PowerSeries.rescale (MvPolynomial.X j : MvPolynomial I.parts ℚ)
        (PowerSeries.map MvPolynomial.C (hirzebruchQSeries^(2*(j : ℕ)+1)))) := by
    let f : MvPolynomial (Fin N) ℚ →ₐ[ℚ] MvPolynomial I.parts ℚ := MvPolynomial.aeval z
    change f.toRingHom (PowerSeries.coeff i (hirzebruchRootSeries (Fin N))) = _
    rw [← PowerSeries.coeff_map]
    refine congrArg _ ?_
    unfold hirzebruchRootSeries
    rw [map_prod]
    have hf : ∀ m : Fin N, PowerSeries.map f.toRingHom (hirzebruchRootFactor m) =
        PowerSeries.rescale (MvPolynomial.X (e.symm m).1 : MvPolynomial I.parts ℚ)
          (PowerSeries.map MvPolynomial.C hirzebruchQSeries) := by
      intro m
      ext1 n
      rw [PowerSeries.coeff_map,PowerSeries.coeff_rescale,PowerSeries.coeff_map,
        hirzebruchRootFactor,PowerSeries.coeff_mk,map_mul,map_pow,mul_comm]
      change f (MvPolynomial.X m)^n * f (MvPolynomial.C _) = _
      simp only [f,z,MvPolynomial.aeval_X,MvPolynomial.aeval_C,MvPolynomial.algebraMap_eq]
    rw [prod_congr rfl fun m _ => hf m,Equiv.prod_comp e.symm
      (fun r : Root I => PowerSeries.rescale (MvPolynomial.X r.1 : MvPolynomial I.parts ℚ)
        (PowerSeries.map MvPolynomial.C hirzebruchQSeries)),Fintype.prod_sigma]
    refine prod_congr rfl fun j _ => ?_
    change ∏ _ : Fin (2*(j : ℕ)+1), PowerSeries.rescale (MvPolynomial.X j : MvPolynomial I.parts ℚ)
      (PowerSeries.map MvPolynomial.C hirzebruchQSeries) = _
    rw [prod_const,card_univ,Fintype.card_fin,map_pow,map_pow]
  rw [h1,h2,PowerSeries.coeff_prod,map_sum]
  have hterm : ∀ l : I.parts →₀ ℕ,
      ∏ j : I.parts, PowerSeries.coeff (l j) (PowerSeries.rescale
        (MvPolynomial.X j : MvPolynomial I.parts ℚ)
        (PowerSeries.map MvPolynomial.C (hirzebruchQSeries^(2*(j : ℕ)+1)))) =
      MvPolynomial.monomial l
        (∏ j : I.parts, PowerSeries.coeff (l j) (hirzebruchQSeries^(2*(j : ℕ)+1))) := by
    intro l
    simp only [PowerSeries.coeff_rescale,PowerSeries.coeff_map]
    rw [prod_mul_distrib,← map_prod,mul_comm,MvPolynomial.monomial_eq,
      Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp only [hterm,MvPolynomial.lcoeff_apply]
  rw [sum_eq_single (rootMonomial I)]
  · rw [MvPolynomial.coeff_monomial,ite_eq_left rfl]
    exact prod_eq_one fun j _ => hirzebruchQSeries_projective_coefficient (j : ℕ)
  · intro l _ hl
    rw [MvPolynomial.coeff_monomial,ite_eq_right hl]
  · intro hn
    refine absurd (mem_finsuppAntidiag.mpr ⟨?_,subset_univ _⟩) hn
    exact sum_parts I

theorem isHomogeneous_projectiveClass (I : Nat.Partition i) (k : ℕ) :
    (projectiveClass I k).IsHomogeneous k := by
  let S : Submonoid (Polynomial (MvPolynomial I.parts ℕ)) :=
    { carrier := {f | ∀ n, (f.coeff n).IsHomogeneous n}
      one_mem' := by
        intro n
        rw [Polynomial.coeff_one]
        split_ifs with h
        · subst h
          exact MvPolynomial.isHomogeneous_one _ _
        · exact MvPolynomial.isHomogeneous_zero _ _ _
      mul_mem' := by
        intro f g hf hg n
        rw [Polynomial.coeff_mul]
        refine MvPolynomial.IsHomogeneous.sum _ _ _ fun a ha => ?_
        have h := (hf a.1).mul (hg a.2)
        rwa [mem_antidiagonal.mp ha] at h }
  have h : totalClass I ∈ S := by
    refine Submonoid.prod_mem S fun j _ => Submonoid.pow_mem S ?_ _
    intro n
    rw [Polynomial.coeff_add,Polynomial.coeff_one,Polynomial.coeff_C_mul,Polynomial.coeff_X]
    rcases n with _ | _ | n
    · simpa using MvPolynomial.isHomogeneous_one I.parts ℕ
    · simpa using MvPolynomial.isHomogeneous_X ℕ j
    · simpa using MvPolynomial.isHomogeneous_zero I.parts ℕ (n+1+1)
  exact h k

theorem characteristicClass_projectiveNumbers (I : Nat.Partition i) (Y : TopCat.{0})
    (z : rationalHomology Y (4*i)) (x : I.parts → rationalCohomology Y 2)
    (p : ∀ k : Fin i, rationalCohomology Y (4*(k.val+1)))
    (hp : ∀ k : Fin i, evenClass Y (p k) =
      MvPolynomial.aeval (fun j => evenClass Y (x j) ^ 2) (projectiveClass I (k.val+1)))
    (hz : ∀ d : I.parts → ℕ, ∑ j, d j = i →
      evenEvaluation Y (2*i) ((show 4*i = 2*(2*i) by omega) ▸ z)
        (∏ j, evenClass Y (x j) ^ (2 * d j)) = if ∀ j, d j = (j : ℕ) then 1 else 0)
    (P : MvPolynomial (Fin i) ℚ) (hP : P.IsWeightedHomogeneous (fun k : Fin i => k.val+1) i) :
    characteristicClassOfPolynomial Y i i P hP p z =
      MvPolynomial.lcoeff ℚ (rootMonomial I)
        (MvPolynomial.aeval (fun k : Fin i => rationalProjectiveClass I (k.val+1)) P) := by
  let ev := evenEvaluation Y (2*i) ((show 4*i = 2*(2*i) by omega) ▸ z)
  let θ := MvPolynomial.aeval (R := ℕ) (fun j : I.parts => evenClass Y (x j) ^ 2)
  have key : ∀ F : MvPolynomial I.parts ℕ, F.IsHomogeneous i →
      ev (θ F) = (F.coeff (rootMonomial I) : ℚ) := by
    intro F hF
    have hm : ∀ m ∈ F.support, ev (θ (MvPolynomial.monomial m (F.coeff m))) =
        if m = rootMonomial I then (F.coeff m : ℚ) else 0 := by
      intro m hm
      have hd : ∑ j, m j = i := by
        have h := hF (MvPolynomial.mem_support_iff.mp hm)
        rw [Finsupp.weight_eq_sum] at h
        simpa using h
      have e : θ (MvPolynomial.monomial m (F.coeff m)) =
          F.coeff m • ∏ j, evenClass Y (x j) ^ (2 * m j) := by
        simp only [θ,MvPolynomial.aeval_monomial,eq_natCast,nsmul_eq_mul]
        rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
        exact congrArg _ (prod_congr rfl fun j _ => (pow_mul _ _ _).symm)
      have h := hz m hd
      change ev (∏ j, evenClass Y (x j) ^ (2 * m j)) = _ at h
      rw [e,map_nsmul,h,nsmul_eq_mul,mul_ite,mul_one,mul_zero]
      refine if_congr ?_ rfl rfl
      unfold rootMonomial
      rw [← Finsupp.equivFunOnFinite.apply_eq_iff_eq,Equiv.apply_symm_apply,funext_iff]
      rfl
    conv_lhs => rw [F.as_sum]
    rw [map_sum,map_sum,sum_congr rfl hm,sum_ite_eq']
    split_ifs with h
    · rfl
    · rw [MvPolynomial.notMem_support_iff.mp h,Nat.cast_zero]
  let F : (Fin i →₀ ℕ) → MvPolynomial I.parts ℕ := fun d => ∏ k : Fin i, projectiveClass I (k.val+1) ^ d k
  have hF : ∀ d ∈ P.support, (F d).IsHomogeneous i := by
    intro d hd
    have h := MvPolynomial.IsHomogeneous.prod univ (fun k : Fin i => projectiveClass I (k.val+1) ^ d k)
      (fun k => (k.val+1) * d k) fun k _ => (isHomogeneous_projectiveClass I (k.val+1)).pow (d k)
    have e : ∑ k : Fin i, (k.val+1) * d k = i := by
      have hw := hP (MvPolynomial.mem_support_iff.mp hd)
      rw [Finsupp.weight_eq_sum] at hw
      exact (sum_congr rfl fun k _ => (by rw [smul_eq_mul,mul_comm] :
        (k.val+1) * d k = d k • (k.val+1))).trans hw
    rwa [e] at h
  have hR : MvPolynomial.aeval (fun k : Fin i => rationalProjectiveClass I (k.val+1)) P =
      ∑ d ∈ P.support, MvPolynomial.C (P.coeff d) * MvPolynomial.map (Nat.castRingHom ℚ) (F d) := by
    conv_lhs => rw [P.as_sum]
    rw [map_sum]
    refine sum_congr rfl fun d _ => ?_
    rw [MvPolynomial.aeval_monomial,Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    simp only [F,map_prod,map_pow]
    rfl
  rw [characteristicClassOfPolynomial_eval,hR,map_sum]
  refine sum_congr rfl fun d hd => ?_
  rw [MvPolynomial.lcoeff_apply,MvPolynomial.coeff_C_mul,MvPolynomial.coeff_map]
  refine congrArg _ ?_
  have e : ∏ k, evenClass Y (p k) ^ d k = θ (F d) := by
    simp only [F,map_prod,map_pow]
    exact prod_congr rfl fun k _ => congrArg (· ^ d k) (hp k)
  rw [e]
  exact key (F d) (hF d hd)

end PontryaginNumbers

end Novikov
