module

public import Novikov.GaussMapClasses
public import Novikov.SerreClass.Element.Twist
public import Novikov.SerreClass.KSphere
public import Novikov.SerreClass.Projection.Statements
public import Novikov.SerreClass.GrassmannPontryagin
public import Novikov.ProjectiveBinaryChern
public import Novikov.ComplexProjectiveIntegralChern

@[expose] public section

noncomputable section

open Set Function CategoryTheory Matrix Topology Novikov.PontryaginDef Novikov.Cut
open scoped Topology Kronecker ComplexConjugate

namespace Novikov.Serre

open VectorK

local notation "CP" => ComplexProjectiveSpace 2

instance : ConnectedSpace (ComplexProjectiveSpace 2) :=
  have := complexProjectiveSpace_pathConnected 1
  inferInstance

theorem bundle_ext {X : Type} [TopologicalSpace X] (p q : Bundle X) (h : p.n = q.n)
    (e : HEq p.proj q.proj) : p = q := by
  obtain ⟨n,P,a,b⟩ := p
  obtain ⟨m,Q,c,d⟩ := q
  subst h
  cases e
  rfl

abbrev coBundle {X : Type} [TopologicalSpace X] (p : Bundle X) : Bundle X where
  n := p.n
  proj := ⟨fun x => 1 - p.proj x,continuous_const.sub p.proj.continuous⟩
  idem x := IsIdempotentElem.one_sub (p.idem x)
  herm x := by
    change (1 - p.proj x)ᴴ = 1 - p.proj x
    rw [conjTranspose_sub,conjTranspose_one,p.herm]

theorem kron_orthogonal {a b : ℕ} (P : Matrix (Fin a) (Fin a) ℂ)
    (C G : Matrix (Fin b) (Fin b) ℂ) (h : P * P = P) :
    reindex finProdFinEquiv finProdFinEquiv (P ⊗ₖ C) *
      reindex finProdFinEquiv finProdFinEquiv ((1-P) ⊗ₖ G) = 0 := by
  rw [reindex_apply,reindex_apply,submatrix_mul_equiv,← mul_kronecker_mul,Matrix.mul_sub,
    Matrix.mul_one,h,sub_self,zero_kronecker]
  rfl

theorem kron_split {a b : ℕ} (P : Matrix (Fin a) (Fin a) ℂ) (C : Matrix (Fin b) (Fin b) ℂ) :
    reindex finProdFinEquiv finProdFinEquiv (P ⊗ₖ C) +
      reindex finProdFinEquiv finProdFinEquiv ((1-P) ⊗ₖ C) =
    reindex finProdFinEquiv finProdFinEquiv ((1 : Matrix (Fin a) (Fin a) ℂ) ⊗ₖ C) := by
  refine Matrix.ext fun i j => ?_
  simp only [reindex_apply,submatrix_apply,Matrix.add_apply,kroneckerMap_apply,Matrix.sub_apply]
  ring

theorem kron_column {a b : ℕ} (G : Matrix (Fin b) (Fin b) ℂ) (gi : G * G = G) (gh : Gᴴ = G)
    (w : Matrix (Fin a) (Fin 1) ℂ) (ww : wᴴ * w = 1) :
    (w ⊗ₖ G)ᴴ * (w ⊗ₖ G) =
        G.submatrix (Equiv.uniqueProd (Fin b) (Fin 1)) (Equiv.uniqueProd (Fin b) (Fin 1)) ∧
      (w ⊗ₖ G) * (w ⊗ₖ G)ᴴ = (w * wᴴ) ⊗ₖ G := by
  constructor
  · rw [conjTranspose_kronecker,← mul_kronecker_mul,ww,gh,gi]
    refine Matrix.ext fun i j => ?_
    obtain ⟨i1,i2⟩ := i
    obtain ⟨j1,j2⟩ := j
    obtain rfl : i1 = 0 := Subsingleton.elim _ _
    obtain rfl : j1 = 0 := Subsingleton.elim _ _
    change 1 * G i2 j2 = G i2 j2
    rw [one_mul]
  · rw [conjTranspose_kronecker,← mul_kronecker_mul,gh,gi]

theorem sum_pow_of_sq_zero {R : Type*} [CommSemiring R] (h u : R) (z : h * h = 0) (k : ℕ) :
    (h+u)^(k+1) = u^(k+1) + (k+1 : ℕ) * (h * u^k) := by
  induction k with
  | zero =>
    rw [zero_add,pow_one,pow_one,pow_zero,mul_one,Nat.cast_one,one_mul,add_comm]
  | succ k ih =>
    have z' : h * (h * u^k) = 0 := by rw [← mul_assoc,z,zero_mul]
    rw [pow_succ,ih]
    have e : (u^(k+1) + ((k+1 : ℕ) : R) * (h * u^k)) * (h+u) =
        u^(k+1+1) + ((k+1+1 : ℕ) : R) * (h * u^(k+1)) + ((k+1 : ℕ) : R) * (h * (h * u^k)) := by
      push_cast
      ring
    rw [e,z',mul_zero,add_zero]

theorem sum_pow_card {R ι : Type*} [CommSemiring R] [DecidableEq ι] (x : ι → R)
    (z : ∀ i, x i * x i = 0) (s : Finset ι) :
    (∑ i ∈ s, x i)^s.card = (s.card.factorial : ℕ) * ∏ i ∈ s, x i ∧
      (∑ i ∈ s, x i)^(s.card+1) = 0 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    obtain ⟨one,two⟩ := ih
    rw [Finset.sum_insert ha,Finset.card_insert_of_notMem ha,Finset.prod_insert ha]
    constructor
    · rw [sum_pow_of_sq_zero _ _ (z a),two,zero_add,one,Nat.factorial_succ]
      push_cast
      ring
    · rw [sum_pow_of_sq_zero _ _ (z a),pow_succ _ (s.card+1),two,zero_mul,zero_add,mul_zero,
        mul_zero]

theorem power_sum_of_ring_products {R : Type*} [CommRing R] (A B : List R)
    (e : (A.map fun a => (1 : PowerSeries R) + PowerSeries.C a * PowerSeries.X).prod =
      (B.map fun a => (1 : PowerSeries R) + PowerSeries.C a * PowerSeries.X).prod) (k : ℕ) :
    (A.map fun a => a^(k+1)).sum = (B.map fun a => a^(k+1)).sum := by
  set g : R → PowerSeries R := fun a => PowerSeries.mk fun m => (-a)^m with hg
  have inverse : ∀ a : R, (1 + PowerSeries.C a * PowerSeries.X) * g a = 1 := by
    intro a
    refine PowerSeries.ext fun m => ?_
    rw [add_mul,one_mul,mul_assoc,map_add,PowerSeries.coeff_C_mul,PowerSeries.coeff_one]
    cases m with
    | zero =>
      rw [PowerSeries.coeff_zero_X_mul,mul_zero,add_zero,ite_eq_left rfl,hg,PowerSeries.coeff_mk,
        pow_zero]
    | succ m =>
      rw [PowerSeries.coeff_succ_X_mul,ite_eq_right (by omega),hg,PowerSeries.coeff_mk,
        PowerSeries.coeff_mk,pow_succ]
      ring
  set d : Derivation R (PowerSeries R) (PowerSeries R) := PowerSeries.derivative with hd
  have derivative : ∀ l : List R,
      d ((l.map fun a => 1 + PowerSeries.C a * PowerSeries.X).prod) =
        (l.map fun a => 1 + PowerSeries.C a * PowerSeries.X).prod *
          (l.map fun a => PowerSeries.C a * g a).sum := by
    intro l
    induction l with
    | nil => simp [hd]
    | cons a l ih =>
      rw [List.map_cons,List.map_cons,List.prod_cons,List.sum_cons,Derivation.leibniz,ih]
      have da : d (1 + PowerSeries.C a * PowerSeries.X) = PowerSeries.C a := by
        rw [map_add,Derivation.map_one_eq_zero,zero_add,Derivation.leibniz,hd,
          PowerSeries.derivative_C,PowerSeries.derivative_X,smul_zero,add_zero,smul_eq_mul,
          mul_one]
      rw [da,smul_eq_mul,smul_eq_mul]
      set P := (l.map fun a => 1 + PowerSeries.C a * PowerSeries.X).prod
      set S := (l.map fun a => PowerSeries.C a * g a).sum
      linear_combination (-(P * PowerSeries.C a)) * inverse a
  have unit : IsUnit (B.map fun a => (1 : PowerSeries R) + PowerSeries.C a * PowerSeries.X).prod := by
    refine IsUnit.of_mul_eq_one (B.map g).prod ?_
    rw [← List.prod_map_mul]
    refine List.prod_eq_one fun x hx => ?_
    obtain ⟨a,-,rfl⟩ := List.mem_map.mp hx
    exact inverse a
  have sums : (A.map fun a => PowerSeries.C a * g a).sum =
      (B.map fun a => PowerSeries.C a * g a).sum := by
    have h := derivative A
    rw [e,derivative B] at h
    exact (unit.mul_left_cancel h).symm
  have coeff : ∀ l : List R, PowerSeries.coeff k (l.map fun a => PowerSeries.C a * g a).sum =
      (-1)^k * (l.map fun a => a^(k+1)).sum := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,map_add,ih,mul_add,
        PowerSeries.coeff_C_mul,hg,PowerSeries.coeff_mk,neg_pow,pow_succ']
      ring
  have h := congrArg (PowerSeries.coeff k) sums
  rw [coeff,coeff] at h
  exact (isUnit_neg_one.pow k).mul_left_cancel h

theorem power_sum_of_products {R : Type*} [CommSemiring R] (negative : ∀ a : R, ∃ b, b + a = 0)
    (A B : List R)
    (e : (A.map fun a => (1 : PowerSeries R) + PowerSeries.C a * PowerSeries.X).prod =
      (B.map fun a => (1 : PowerSeries R) + PowerSeries.C a * PowerSeries.X).prod) (k : ℕ) :
    (A.map fun a => a^(k+1)).sum = (B.map fun a => a^(k+1)).sum := by
  let : Neg R := ⟨fun a => (negative a).choose⟩
  let : CommRing R :=
    { (inferInstance : CommSemiring R) with
      neg := Neg.neg
      neg_add_cancel := fun a => (negative a).choose_spec
      zsmul := zsmulRec }
  exact power_sum_of_ring_products A B e k

def spherePoint : ComplexProjectiveSpace 2 :=
  complexProjectiveProjection 2 ⟨![0,1],by simp [Fin.sum_univ_two]⟩

def sphereChart (z : ℝ × ℝ) : ComplexProjectiveSpace 2 :=
  (complexProjectiveAffineInverse (0 : Fin 2) fun _ : Fin 1 => (z.1 : ℂ) + z.2 * Complex.I).val

theorem isEmbedding_sphereChart : IsEmbedding sphereChart := by
  let e : ℝ × ℝ ≃ₜ (Fin 1 → ℂ) :=
    Complex.equivRealProdCLM.toHomeomorph.symm.trans (Homeomorph.funUnique (Fin 1) ℂ).symm
  have eq : sphereChart = Subtype.val ∘ (complexProjectiveAffineChart (0 : Fin 2)).symm ∘ e := by
    funext z
    change _ = (complexProjectiveAffineInverse (0 : Fin 2) (e z)).val
    unfold sphereChart
    refine congrArg (fun w => (complexProjectiveAffineInverse (0 : Fin 2) w).val)
      (funext fun _ => ?_)
    exact Complex.ext (by simp [e]) (by simp [e])
  rw [eq]
  exact IsEmbedding.subtypeVal.comp
    ((complexProjectiveAffineChart (0 : Fin 2)).symm.isEmbedding.comp e.isEmbedding)

theorem range_sphereChart : range sphereChart = {spherePoint}ᶜ := by
  have zero : (spherePoint.val 0 0).re = 0 := by
    change (complexLineProjectionMatrix _ 0 0).re = 0
    simp [complexLineProjectionMatrix]
  have domain : ∀ p : ComplexProjectiveSpace 2,
      p ∈ complexProjectiveChartDomain 2 0 ↔ p ≠ spherePoint := by
    intro p
    constructor
    · intro hp h
      have pos : 0 < (p.val 0 0).re := hp
      rw [h,zero] at pos
      exact lt_irrefl _ pos
    · intro hp
      obtain ⟨v,hv⟩ := complexProjectiveProjection_surjective 2 p
      by_contra c
      have v0 : v.1 0 = 0 := by
        by_contra n
        refine c ?_
        change 0 < (p.val 0 0).re
        rw [← hv]
        change 0 < (complexLineProjectionMatrix v 0 0).re
        rw [complexLineProjectionMatrix_diag,Complex.ofReal_re,Complex.normSq_pos]
        exact n
      have v1 : Complex.normSq (v.1 1) = 1 := by
        have h := v.2
        rw [Fin.sum_univ_two,v0,map_zero,zero_add] at h
        exact h
      refine hp ?_
      rw [← hv]
      refine Subtype.ext (Matrix.ext fun i j => ?_)
      change v.1 i * conj (v.1 j) = (![0,1] : Fin 2 → ℂ) i * conj ((![0,1] : Fin 2 → ℂ) j)
      have one : v.1 1 * conj (v.1 1) = 1 := by
        rw [Complex.mul_conj,v1,Complex.ofReal_one]
      fin_cases i <;> fin_cases j <;> simp [v0,one]
  refine Set.ext fun p => ?_
  rw [mem_compl_iff,mem_singleton_iff,← ne_eq,← domain]
  constructor
  · rintro ⟨z,rfl⟩
    exact (complexProjectiveAffineInverse (0 : Fin 2) _).property
  · intro hp
    set w := complexProjectiveAffineChart (0 : Fin 2) ⟨p,hp⟩ with hw
    refine ⟨((w 0).re,(w 0).im),?_⟩
    have e : (fun _ : Fin 1 => ((w 0).re : ℂ) + (w 0).im * Complex.I) = w := by
      funext i
      obtain rfl : i = 0 := Subsingleton.elim _ _
      exact Complex.re_add_im _
    unfold sphereChart
    change (complexProjectiveAffineInverse (0 : Fin 2)
      (fun _ : Fin 1 => ((w 0).re : ℂ) + (w 0).im * Complex.I)).val = p
    rw [e]
    exact congrArg Subtype.val ((complexProjectiveAffineChart (0 : Fin 2)).symm_apply_apply ⟨p,hp⟩)

def projectiveSphere : Novikov.Cut.Sphere ≃ₜ ComplexProjectiveSpace 2 :=
  OnePoint.equivOfIsEmbeddingOfRangeEq spherePoint sphereChart isEmbedding_sphereChart
    range_sphereChart

def factorClass (n : ℕ) (i : Fin n) : Even' (Fin n → CP) :=
  simplicialEvenPullback (TopCat.toSSet.map (TopCat.ofHom
      (⟨fun x => x i,continuous_apply i⟩ : C(Fin n → CP, CP))))
    (evenClass (TopCat.of CP) (complexProjectiveFirstChernClass 1))

def lineClass {X : Type} [TopologicalSpace X] (L : LineData X) : Even' X :=
  evenClass (TopCat.of X) L.c1

theorem lineClass_pull {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (L : LineData X)
    (f : C(Y,X)) :
    lineClass (L.pull f) =
      simplicialEvenPullback (TopCat.toSSet.map (TopCat.ofHom f)) (lineClass L) := by
  unfold lineClass
  rw [LineData.c1_pull]
  exact evenClass_map (TopCat.ofHom f) L.c1

theorem lineClass_tensor {X : Type} [TopologicalSpace X] (L M : LineData X) :
    lineClass (L.tensor M) = lineClass L + lineClass M := by
  unfold lineClass
  rw [LineData.c1_tensor,evenClass_of (TopCat.of X) (n := 1) rfl,
    evenClass_of (TopCat.of X) (n := 1) rfl,evenClass_of (TopCat.of X) (n := 1) rfl]
  exact rationalEvenClass_add _ _ _ _

theorem factorClass_sq (n : ℕ) (i : Fin n) : factorClass n i * factorClass n i = 0 := by
  unfold factorClass
  have sq : rationalCupProduct (TopCat.of CP) 2 2 4 rfl (complexProjectiveFirstChernClass 1)
      (complexProjectiveFirstChernClass 1) = 0 := complexProjectiveLineChern_sq_zero
  rw [← map_mul,← evenClass_cup (TopCat.of CP) (show 2+2 = 4 from rfl) even_two even_two,sq]
  have z : evenClass (TopCat.of CP)
      (0 : rationalCohomology (TopCat.of CP) 4) = 0 := by
    rw [evenClass_of (TopCat.of CP) (n := 2) rfl]
    unfold rationalEvenClass
    rw [map_zero,map_zero]
  rw [z,map_zero]

theorem factorClass_product_ne_zero (n : ℕ) (hn : 0 < n) :
    (n.factorial : Even' (Fin n → CP)) * ∏ i, factorClass n i ≠ 0 := by
  obtain ⟨m,rfl⟩ : ∃ m, n = m+1 := ⟨n-1,by omega⟩
  have total := (sum_pow_card (factorClass (m+1)) (factorClass_sq (m+1)) Finset.univ).1
  rw [Finset.card_univ,Fintype.card_fin] at total
  rw [← total]
  intro zero
  obtain ⟨a,ha⟩ : ∃ a, complexProjectiveFirstChernClass 1 a ≠ 0 := by
    by_contra c
    push Not at c
    exact projectiveLineFirstChern_ne_zero (LinearMap.ext c)
  have sum : rationalEvenClass (TopCat.of (Fin (m+1) → CP)) 1 (projectiveFactorChernSum (m+1)) =
      ∑ i, factorClass (m+1) i := by
    have add : ∀ (s : Finset (Fin (m+1)))
        (g : Fin (m+1) → rationalCohomology (TopCat.of (Fin (m+1) → CP)) (2*1)),
        rationalEvenClass (TopCat.of (Fin (m+1) → CP)) 1 (∑ i ∈ s, g i) =
          ∑ i ∈ s, rationalEvenClass (TopCat.of (Fin (m+1) → CP)) 1 (g i) := by
      intro s g
      induction s using Finset.induction_on with
      | empty =>
        rw [Finset.sum_empty,Finset.sum_empty]
        unfold rationalEvenClass
        rw [map_zero,map_zero]
      | insert b s hb ih => rw [Finset.sum_insert hb,Finset.sum_insert hb,rationalEvenClass_add,ih]
    unfold projectiveFactorChernSum
    refine (add _ _).trans (Finset.sum_congr rfl fun i _ => ?_)
    unfold factorClass
    rw [evenClass_of (TopCat.of CP) (n := 1) rfl]
    exact rationalEvenClass_map _ 1 _
  have power : rationalEvenPower (TopCat.of (Fin (m+1) → CP)) (projectiveFactorChernSum (m+1))
      (m+1) = 0 := by
    refine rationalEvenClass_injective _ (m+1) ?_
    rw [rationalEvenClass_power,sum,zero]
    unfold rationalEvenClass
    rw [map_zero,map_zero]
  have value := projectiveFactorChern_top_eval a m
  rw [power,LinearMap.zero_apply] at value
  exact mul_ne_zero (Nat.cast_ne_zero.mpr (m+1).factorial_ne_zero) (pow_ne_zero _ ha) value.symm

def pointTail (n : ℕ) : C(Fin (n+1) → CP, Fin n → CP) :=
  ⟨fun x i => x i.succ,continuous_pi fun i => continuous_apply i.succ⟩

theorem factorClass_succ (n : ℕ) (i : Fin n) :
    factorClass (n+1) i.succ =
      simplicialEvenPullback (TopCat.toSSet.map (TopCat.ofHom (pointTail n))) (factorClass n i) := by
  unfold factorClass
  rw [← evenClass_map,← evenClass_map,← evenClass_map,← cohomologyMap_comp]
  rfl

def HasBottData (n : ℕ) : Prop :=
  ∃ (q : C(Fin n → CP, S (2*n))) (b : Bundle (S (2*n))) (E F : List (LineData (Fin n → CP))),
    pull q (cls b) + (F.map fun L => cls L.bundle).sum =
        (E.map fun L => cls L.bundle).sum + pull q (cls (b.pull (base (2*n)))) ∧
      ∀ k, (E.map fun L => lineClass L^k).sum =
        (F.map fun L => lineClass L^k).sum +
          if k = n then (n.factorial : Even' (Fin n → CP)) * ∏ i, factorClass n i else 0

theorem hasBottData_zero : HasBottData 0 := by
  have : Finite (S (2*0)) := by
    change Finite (OnePoint (Fin 0 → ℝ))
    infer_instance
  have : DiscreteTopology (S (2*0)) := Finite.instDiscreteTopology
  set p : S (2*0) := ((fun _ => 0 : Fin (2*0) → ℝ) : S (2*0)) with hp
  classical
  let f : S (2*0) → Matrix (Fin 1) (Fin 1) ℂ := fun s => if s = OnePoint.infty then 0 else 1
  let b : Bundle (S (2*0)) :=
    { n := 1
      proj := ⟨f,continuous_of_discreteTopology⟩
      idem := fun s => by
        change f s * f s = f s
        unfold f
        split_ifs <;> simp
      herm := fun s => by
        change (f s)ᴴ = f s
        unfold f
        split_ifs <;> simp }
  refine ⟨ContinuousMap.const _ p,b,[LineData.trivial _],[],?_,fun k => ?_⟩
  · have one : (b.pull (ContinuousMap.const (Fin 0 → CP) p)) =
        (LineData.trivial (Fin 0 → CP)).bundle := by
      have e : f p = 1 := ite_eq_right (OnePoint.coe_ne_infty _)
      exact bundle_ext _ _ rfl (heq_of_eq (ContinuousMap.ext fun _ => e))
    have zero : cls ((b.pull (base (2*0))).pull (ContinuousMap.const (Fin 0 → CP) p)) = 0 := by
      refine cls_zero_proj _ fun _ => ?_
      change f OnePoint.infty = 0
      exact ite_eq_left rfl
    rw [pull_cls,pull_cls,one,zero]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
  · have z : lineClass (LineData.trivial (Fin 0 → CP)) = 0 := by
      unfold lineClass
      rw [LineData.c1_trivial,evenClass_of _ (n := 1) rfl]
      unfold rationalEvenClass
      rw [map_zero,map_zero]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,z,add_zero,zero_add]
    cases k with
    | zero => rw [pow_zero,ite_eq_left rfl,Nat.factorial_zero,Nat.cast_one,one_mul,
        Finset.univ_eq_empty,Finset.prod_empty]
    | succ k => rw [zero_pow (by omega),ite_eq_right (by omega)]

theorem hasBottData_succ (n : ℕ) (h : HasBottData n) : HasBottData (n+1) := by
  obtain ⟨q,b,E,F,identity,powers⟩ := h
  set H : Bundle Novikov.Cut.Sphere := LineData.tautological.bundle.pull
    ⟨projectiveSphere,projectiveSphere.continuous⟩ with hH
  set A : Bundle (Novikov.Cut.Sphere × S (2*n)) := H.pull ⟨Prod.fst,continuous_fst⟩ with hA
  set C : Bundle (Novikov.Cut.Sphere × S (2*n)) := b.pull ⟨Prod.snd,continuous_snd⟩ with hC
  set E0 : Bundle (Novikov.Cut.Sphere × S (2*n)) :=
    b.pull (ContinuousMap.const (Novikov.Cut.Sphere × S (2*n)) OnePoint.infty) with hE0
  set A0 : Bundle (Novikov.Cut.Sphere × S (2*n)) :=
    H.pull (ContinuousMap.const (Novikov.Cut.Sphere × S (2*n)) OnePoint.infty) with hA0
  have z : ∀ (P : Bundle (Novikov.Cut.Sphere × S (2*n))) x,
      (kron P C).proj x * ((kron (coBundle P) E0).proj x).submatrix
        (finCongr (show (kron P C).n = (kron (coBundle P) E0).n from rfl))
        (finCongr (show (kron P C).n = (kron (coBundle P) E0).n from rfl)) = 0 :=
    fun P x => kron_orthogonal _ _ _ (P.idem x)
  set Q : Bundle (Novikov.Cut.Sphere × S (2*n)) :=
    orthSum (kron A C) (kron (coBundle A) E0) rfl (z A) with hQ
  set R : Bundle (Novikov.Cut.Sphere × S (2*n)) :=
    orthSum (kron A0 C) (kron (coBundle A0) E0) rfl (z A0) with hR
  set M := Q.n with hM
  have wedge : ∀ s t, s = OnePoint.infty ∨ t = OnePoint.infty →
      (show Matrix (Fin M) (Fin M) ℂ from Q.proj (s,t)) =
        (show Matrix (Fin M) (Fin M) ℂ from R.proj (s,t)) := by
    rintro s t (rfl | rfl)
    · rfl
    · have total : ∀ (P : Matrix (Fin H.n) (Fin H.n) ℂ),
          reindex finProdFinEquiv finProdFinEquiv
              (P ⊗ₖ (show Matrix (Fin b.n) (Fin b.n) ℂ from b.proj OnePoint.infty)) +
            reindex finProdFinEquiv finProdFinEquiv
              ((1 - P) ⊗ₖ (show Matrix (Fin b.n) (Fin b.n) ℂ from b.proj OnePoint.infty)) =
          reindex finProdFinEquiv finProdFinEquiv
            ((1 : Matrix (Fin H.n) (Fin H.n) ℂ) ⊗ₖ
              (show Matrix (Fin b.n) (Fin b.n) ℂ from b.proj OnePoint.infty)) :=
        fun P => kron_split P _
      exact (total (H.proj s)).trans (total (H.proj OnePoint.infty)).symm
  let U : C(Novikov.Cut.Sphere × S (2*n), Matrix (Fin (M+M)) (Fin (M+M)) ℂ) :=
    ⟨fun x => reindex finSumFinEquiv finSumFinEquiv
      (fromBlocks (show Matrix (Fin M) (Fin M) ℂ from R.proj x)
        (1 - (show Matrix (Fin M) (Fin M) ℂ from R.proj x))
        (1 - (show Matrix (Fin M) (Fin M) ℂ from R.proj x))
        (show Matrix (Fin M) (Fin M) ℂ from R.proj x)),
      Continuous.matrix_reindex (A := fun x => fromBlocks
          (show Matrix (Fin M) (Fin M) ℂ from R.proj x)
          (1 - (show Matrix (Fin M) (Fin M) ℂ from R.proj x))
          (1 - (show Matrix (Fin M) (Fin M) ℂ from R.proj x))
          (show Matrix (Fin M) (Fin M) ℂ from R.proj x))
        (Continuous.matrix_fromBlocks R.proj.continuous (continuous_const.sub R.proj.continuous)
          (continuous_const.sub R.proj.continuous) R.proj.continuous) _ _⟩
  have cn : (coBundle R).n = M := rfl
  set D : Bundle (Novikov.Cut.Sphere × S (2*n)) := Q.add (coBundle R) with hD
  have Dn : D.n = M+M := rfl
  have Uh : ∀ x, (U x)ᴴ = U x := by
    intro x
    change (reindex finSumFinEquiv finSumFinEquiv _)ᴴ = reindex finSumFinEquiv finSumFinEquiv _
    rw [conjTranspose_reindex,fromBlocks_conjTranspose,conjTranspose_sub,conjTranspose_one,
      show (show Matrix (Fin M) (Fin M) ℂ from R.proj x)ᴴ =
        (show Matrix (Fin M) (Fin M) ℂ from R.proj x) from R.herm x]
  have Uu : ∀ x, U x * U x = 1 := by
    intro x
    set r : Matrix (Fin M) (Fin M) ℂ := R.proj x with hr
    have rr : r * r = r := R.idem x
    have a : r * r + (1-r) * (1-r) = 1 := by
      rw [Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,Matrix.one_mul,Matrix.mul_one,
        Matrix.one_mul,rr]
      abel
    have c : r * (1-r) + (1-r) * r = 0 := by
      rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,Matrix.one_mul,rr,sub_self,add_zero]
    have c' : (1-r) * r + r * (1-r) = 0 := by rw [add_comm,c]
    have a' : (1-r) * (1-r) + r * r = 1 := by rw [add_comm,a]
    change reindex finSumFinEquiv finSumFinEquiv (fromBlocks r (1-r) (1-r) r) *
      reindex finSumFinEquiv finSumFinEquiv (fromBlocks r (1-r) (1-r) r) = 1
    rw [reindex_apply,submatrix_mul_equiv,fromBlocks_multiply,a,c,c',a',fromBlocks_one,
      submatrix_one_equiv]
  set P : C(Novikov.Cut.Sphere × S (2*n), Matrix (Fin (M+M)) (Fin (M+M)) ℂ) :=
    ⟨fun x => U x * (show Matrix (Fin (M+M)) (Fin (M+M)) ℂ from D.proj x) * U x,
      (U.continuous.matrix_mul D.proj.continuous).matrix_mul U.continuous⟩ with hP
  have Pi : ∀ x, P x * P x = P x := by
    intro x
    set d : Matrix (Fin (M+M)) (Fin (M+M)) ℂ := D.proj x with hd
    have dd : d * d = d := D.idem x
    change (U x * d * U x) * (U x * d * U x) = U x * d * U x
    rw [show (U x * d * U x) * (U x * d * U x) = U x * d * (U x * U x) * d * U x by
      simp only [Matrix.mul_assoc],Uu,Matrix.mul_one,Matrix.mul_assoc (U x) d d,dd]
  have Ph : ∀ x, (P x)ᴴ = P x := by
    intro x
    set d : Matrix (Fin (M+M)) (Fin (M+M)) ℂ := D.proj x with hd
    have dh : dᴴ = d := D.herm x
    change (U x * d * U x)ᴴ = U x * d * U x
    rw [conjTranspose_mul,conjTranspose_mul,Uh,dh,Matrix.mul_assoc]
  set corner : Matrix (Fin (M+M)) (Fin (M+M)) ℂ :=
    reindex finSumFinEquiv finSumFinEquiv (fromBlocks 1 0 0 0) with hcorner
  have constant : ∀ s t, s = OnePoint.infty ∨ t = OnePoint.infty → P (s,t) = corner := by
    intro s t w
    set r : Matrix (Fin M) (Fin M) ℂ := R.proj (s,t) with hr
    have rr : r * r = r := R.idem (s,t)
    have rc : (1-r) * (1-r) = 1-r := by
      rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,rr,sub_self,sub_zero]
    have a : r * (1-r) = 0 := by rw [Matrix.mul_sub,Matrix.mul_one,rr,sub_self]
    have a' : (1-r) * r = 0 := by rw [Matrix.sub_mul,Matrix.one_mul,rr,sub_self]
    have qr : (show Matrix (Fin M) (Fin M) ℂ from Q.proj (s,t)) = r := wedge s t w
    have Dv : (show Matrix (Fin (M+M)) (Fin (M+M)) ℂ from D.proj (s,t)) =
        reindex finSumFinEquiv finSumFinEquiv (fromBlocks r 0 0 (1-r)) := by
      change blockMat (show Matrix (Fin M) (Fin M) ℂ from Q.proj (s,t)) (1-r) = _
      rw [qr]
      rfl
    change reindex finSumFinEquiv finSumFinEquiv (fromBlocks r (1-r) (1-r) r) *
      (show Matrix (Fin (M+M)) (Fin (M+M)) ℂ from D.proj (s,t)) *
        reindex finSumFinEquiv finSumFinEquiv (fromBlocks r (1-r) (1-r) r) = corner
    rw [Dv,hcorner,reindex_apply,reindex_apply,reindex_apply,submatrix_mul_equiv,
      submatrix_mul_equiv,fromBlocks_multiply,fromBlocks_multiply]
    simp only [Matrix.mul_zero,add_zero,zero_add,rr,rc,a,a',Matrix.zero_mul]
    have s1 : r + (1-r) = 1 := add_sub_cancel _ _
    rw [s1]
  have collapse := collapse_smash (2*n)
  obtain ⟨g,hg⟩ := collapse.descend P fun a c w => by
    rw [constant a c w,constant _ _ (Or.inl rfl)]
  have onto : Surjective (smash (2*n)) := collapse.quotient.surjective
  set b' : Bundle (S (2*n+2)) :=
    { n := M+M
      proj := g
      idem := fun y => by
        obtain ⟨x,rfl⟩ := onto y
        rw [hg]
        exact Pi x
      herm := fun y => by
        obtain ⟨x,rfl⟩ := onto y
        rw [hg]
        exact Ph x } with hb'
  set m : C(Fin (n+1) → CP, Novikov.Cut.Sphere × S (2*n)) :=
    ⟨fun x => (projectiveSphere.symm (x 0),q (pointTail n x)),
      (projectiveSphere.symm.continuous.comp (continuous_apply 0)).prodMk
        (q.continuous.comp (pointTail n).continuous)⟩ with hm
  set q' : C(Fin (n+1) → CP, S (2*n+2)) := (smash (2*n)).comp m with hq'
  set line : LineData (Fin (n+1) → CP) :=
    LineData.tautological.pull ⟨fun x => x 0,continuous_apply 0⟩ with hline
  set E' := (E.map fun L => line.tensor (L.pull (pointTail n))) ++
    (F.map fun L => L.pull (pointTail n)) with hE'
  set F' := (F.map fun L => line.tensor (L.pull (pointTail n))) ++
    (E.map fun L => L.pull (pointTail n)) with hF'
  refine ⟨q',b',E',F',?_,fun k => ?_⟩
  · set B : Bundle (Fin (n+1) → CP) := C.pull m with hB
    set e : Bundle (Fin (n+1) → CP) := E0.pull m with he
    set h0 : Bundle (Fin (n+1) → CP) := A.pull m with hh0
    set hi : Bundle (Fin (n+1) → CP) := A0.pull m with hhi
    have h0line : h0 = line.bundle := by
      have p : ∀ x, h0.proj x = line.bundle.proj x := fun x => by
        change (projectiveSphere (projectiveSphere.symm (x 0))).1 = (x 0).1
        rw [projectiveSphere.apply_symm_apply]
      exact bundle_ext _ _ rfl (heq_of_eq (ContinuousMap.ext p))
    have qsum : cls (Q.pull m) = cls (kron h0 B) + cls (kron (coBundle h0) e) := by
      have eq : Q.pull m = orthSum (kron h0 B) (kron (coBundle h0) e) rfl
          (fun x => z A (m x)) := bundle_ext _ _ rfl (heq_of_eq (ContinuousMap.ext fun _ => rfl))
      rw [eq]
      exact cls_orthSum _ _ _ _
    have rsum : cls (R.pull m) = cls (kron hi B) + cls (kron (coBundle hi) e) := by
      have eq : R.pull m = orthSum (kron hi B) (kron (coBundle hi) e) rfl
          (fun x => z A0 (m x)) := bundle_ext _ _ rfl (heq_of_eq (ContinuousMap.ext fun _ => rfl))
      rw [eq]
      exact cls_orthSum _ _ _ _
    have whole : ∀ p : Bundle (Fin (n+1) → CP),
        cls (kron p e) + cls (kron (coBundle p) e) = cls (kron (constantBundle _ p.n) e) := by
      intro p
      have zz : ∀ x, (kron p e).proj x *
          ((kron (coBundle p) e).proj x).submatrix
            (finCongr (show (kron p e).n = (kron (coBundle p) e).n from rfl))
            (finCongr (show (kron p e).n = (kron (coBundle p) e).n from rfl)) = 0 :=
        fun x => kron_orthogonal _ _ _ (p.idem x)
      rw [← cls_orthSum (kron p e) (kron (coBundle p) e) rfl zz]
      refine cls_eq_of_equivalent (equivalent_of_reindex (finCongr rfl) fun x => ?_)
      exact (kron_split (p.proj x) (e.proj x)).symm
    set w : Matrix (Fin 2) (Fin 1) ℂ := replicateCol (Fin 1) ![0,1] with hw
    have hiv : ∀ x, hi.proj x = (w * wᴴ : Matrix (Fin 2) (Fin 2) ℂ) := by
      intro x
      change (projectiveSphere OnePoint.infty).1 = _
      change spherePoint.1 = _
      refine Matrix.ext fun i j => ?_
      rw [mul_apply,Fin.sum_univ_one]
      rfl
    have ww : wᴴ * w = 1 := by
      refine Matrix.ext fun i j => ?_
      obtain rfl : i = 0 := Subsingleton.elim _ _
      obtain rfl : j = 0 := Subsingleton.elim _ _
      rw [mul_apply,Fin.sum_univ_two]
      simp [hw]
    have rankOne : ∀ G : Bundle (Fin (n+1) → CP), cls (kron hi G) = cls G := by
      intro G
      refine (cls_eq_of_equivalent ?_).symm
      let σ : Fin 1 × Fin G.n ≃ Fin G.n := Equiv.uniqueProd (Fin G.n) (Fin 1)
      refine equivalent_of_isometry (p := G) (q := kron hi G) σ finProdFinEquiv
        (fun x => w ⊗ₖ G.proj x) (continuous_matrix fun a c => by
          exact continuous_const.mul (G.proj.continuous.matrix_elem a.2 c.2))
        (fun x => (kron_column _ (G.idem x) (G.herm x) w ww).1) fun x => ?_
      refine (kron_column _ (G.idem x) (G.herm x) w ww).2.trans ?_
      rw [← hiv x]
      change _ = (reindex finProdFinEquiv finProdFinEquiv (hi.proj x ⊗ₖ G.proj x)).submatrix
        finProdFinEquiv finProdFinEquiv
      rw [reindex_apply,submatrix_submatrix,finProdFinEquiv.symm_comp_self,submatrix_id_id]
      rfl
    have pulled : pull q' (cls b') = cls (Q.pull m) + cls ((coBundle R).pull m) := by
      have eq : cls (b'.pull q') = cls ((Q.pull m).add ((coBundle R).pull m)) := by
        refine (cls_eq_of_equivalent ?_).symm
        refine equivalent_of_isometry (p := (Q.pull m).add ((coBundle R).pull m))
          (q := b'.pull q') (Equiv.refl (Fin (M+M))) (Equiv.refl (Fin (M+M)))
          (fun x => U (m x) * (show Matrix (Fin (M+M)) (Fin (M+M)) ℂ from D.proj (m x)))
          ((U.continuous.comp m.continuous).matrix_mul (D.proj.continuous.comp m.continuous))
          (fun x => ?_) fun x => ?_
        · set d : Matrix (Fin (M+M)) (Fin (M+M)) ℂ := D.proj (m x) with hd
          have dd : d * d = d := D.idem (m x)
          have dh : dᴴ = d := D.herm (m x)
          change (U (m x) * d)ᴴ * (U (m x) * d) = d
          rw [conjTranspose_mul,Uh,dh,Matrix.mul_assoc,← Matrix.mul_assoc (U (m x)),Uu,
            Matrix.one_mul,dd]
        · set d : Matrix (Fin (M+M)) (Fin (M+M)) ℂ := D.proj (m x) with hd
          have dd : d * d = d := D.idem (m x)
          have dh : dᴴ = d := D.herm (m x)
          have value : (b'.pull q').proj x = P (m x) := hg (m x)
          change (U (m x) * d) * (U (m x) * d)ᴴ = (b'.pull q').proj x
          rw [value,conjTranspose_mul,Uh,dh]
          change _ = U (m x) * d * U (m x)
          rw [Matrix.mul_assoc,← Matrix.mul_assoc d,dd,← Matrix.mul_assoc]
      rw [pull_cls,eq,cls_add]
    have baseValue : pull q' (cls (b'.pull (base (2*n+2)))) =
        cls (R.pull m) + cls ((coBundle R).pull m) := by
      rw [pull_cls]
      have eq : cls ((b'.pull (base (2*n+2))).pull q') =
          cls ((R.pull m).add ((coBundle R).pull m)) := by
        refine (cls_eq_of_equivalent ?_).symm
        have value : ∀ x, ((b'.pull (base (2*n+2))).pull q').proj x = corner := by
          intro x
          change g OnePoint.infty = corner
          have at0 : smash (2*n) (OnePoint.infty,OnePoint.infty) = OnePoint.infty :=
            smash_left _ _
          rw [← at0,hg]
          exact constant _ _ (Or.inl rfl)
        set V : C(Novikov.Cut.Sphere × S (2*n), Matrix (Fin (M+M)) (Fin (M+M)) ℂ) :=
          ⟨fun x => U x * reindex finSumFinEquiv finSumFinEquiv
            (fromBlocks (show Matrix (Fin M) (Fin M) ℂ from R.proj x) 0 0
              (1 - (show Matrix (Fin M) (Fin M) ℂ from R.proj x))),
            U.continuous.matrix_mul (Continuous.matrix_reindex (A := fun x => fromBlocks
              (show Matrix (Fin M) (Fin M) ℂ from R.proj x) 0 0
              (1 - (show Matrix (Fin M) (Fin M) ℂ from R.proj x)))
              (Continuous.matrix_fromBlocks R.proj.continuous continuous_const continuous_const
                (continuous_const.sub R.proj.continuous)) _ _)⟩ with hV
        refine equivalent_of_isometry (p := (R.pull m).add ((coBundle R).pull m))
          (q := (b'.pull (base (2*n+2))).pull q') (Equiv.refl (Fin (M+M)))
          (Equiv.refl (Fin (M+M))) (fun x => V (m x)) (V.continuous.comp m.continuous)
          (fun x => ?_) fun x => ?_
        all_goals
          set r : Matrix (Fin M) (Fin M) ℂ := R.proj (m x) with hr
          have rr : r * r = r := R.idem (m x)
          have rh : rᴴ = r := R.herm (m x)
          have rc : (1-r) * (1-r) = 1-r := by
            rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,rr,sub_self,sub_zero]
          have a : r * (1-r) = 0 := by rw [Matrix.mul_sub,Matrix.mul_one,rr,sub_self]
          have a' : (1-r) * r = 0 := by rw [Matrix.sub_mul,Matrix.one_mul,rr,sub_self]
          set d : Matrix (Fin (M+M)) (Fin (M+M)) ℂ :=
            reindex finSumFinEquiv finSumFinEquiv (fromBlocks r 0 0 (1-r)) with hd
          have dd : d * d = d := by
            rw [hd,reindex_apply,submatrix_mul_equiv,fromBlocks_multiply]
            simp only [Matrix.mul_zero,Matrix.zero_mul,add_zero,zero_add,rr,rc]
          have dh : dᴴ = d := by
            rw [hd,conjTranspose_reindex,fromBlocks_conjTranspose,conjTranspose_sub,
              conjTranspose_one,rh,conjTranspose_zero]
        · change (U (m x) * d)ᴴ * (U (m x) * d) = d
          rw [conjTranspose_mul,Uh,dh,Matrix.mul_assoc,← Matrix.mul_assoc (U (m x)),Uu,
            Matrix.one_mul,dd]
        · change (U (m x) * d) * (U (m x) * d)ᴴ = ((b'.pull (base (2*n+2))).pull q').proj x
          rw [value,conjTranspose_mul,Uh,dh]
          have key : U (m x) * d * U (m x) = corner := by
            change reindex finSumFinEquiv finSumFinEquiv (fromBlocks r (1-r) (1-r) r) * d *
              reindex finSumFinEquiv finSumFinEquiv (fromBlocks r (1-r) (1-r) r) = corner
            rw [hd,hcorner,reindex_apply,reindex_apply,reindex_apply,submatrix_mul_equiv,
              submatrix_mul_equiv,fromBlocks_multiply,fromBlocks_multiply]
            simp only [Matrix.mul_zero,add_zero,zero_add,rr,rc,a,a',Matrix.zero_mul]
            have s1 : r + (1-r) = 1 := add_sub_cancel _ _
            rw [s1]
          rw [← key,Matrix.mul_assoc,← Matrix.mul_assoc d,dd,← Matrix.mul_assoc]
      rw [eq,cls_add]
    have tail := congrArg (pull (pointTail n)) identity
    rw [map_add,map_add] at tail
    have lists : ∀ l : List (LineData (Fin n → CP)),
        pull (pointTail n) ((l.map fun L => cls L.bundle).sum) =
          (l.map fun L => cls (L.pull (pointTail n)).bundle).sum := by
      intro l
      rw [map_list_sum,List.map_map]
      refine congrArg List.sum (List.map_congr_left fun L _ => ?_)
      change pull (pointTail n) (cls L.bundle) = _
      rw [pull_cls]
      rfl
    have first : pull (pointTail n) (pull q (cls b)) = cls B := by
      rw [pull_cls,pull_cls]
      rfl
    have second : pull (pointTail n) (pull q (cls (b.pull (base (2*n))))) = cls e := by
      rw [pull_cls,pull_cls]
      rfl
    rw [first,second,lists,lists] at tail
    have twisted : ∀ l : List (LineData (Fin n → CP)),
        twist h0 ((l.map fun L => cls (L.pull (pointTail n)).bundle).sum) =
          (l.map fun L => cls (line.tensor (L.pull (pointTail n))).bundle).sum := by
      intro l
      rw [map_list_sum,List.map_map]
      refine congrArg List.sum (List.map_congr_left fun L _ => ?_)
      change twist h0 (cls (L.pull (pointTail n)).bundle) = _
      rw [twist_cls,lineTensor_bundle,h0line]
    have tw := congrArg (twist h0) tail
    rw [map_add,map_add,twist_cls,twist_cls,twisted,twisted] at tw
    have total : cls (kron h0 e) + cls (kron (coBundle h0) e) =
        cls e + cls (kron (coBundle hi) e) := by
      rw [whole h0,← rankOne e,whole hi]
      rfl
    have sumE : (E'.map fun L => cls L.bundle).sum =
        (E.map fun L => cls (line.tensor (L.pull (pointTail n))).bundle).sum +
          (F.map fun L => cls (L.pull (pointTail n)).bundle).sum := by
      rw [hE',List.map_append,List.sum_append,List.map_map,List.map_map]
      rfl
    have sumF : (F'.map fun L => cls L.bundle).sum =
        (F.map fun L => cls (line.tensor (L.pull (pointTail n))).bundle).sum +
          (E.map fun L => cls (L.pull (pointTail n)).bundle).sum := by
      rw [hF',List.map_append,List.sum_append,List.map_map,List.map_map]
      rfl
    change pull q' (cls b') + (F'.map fun L => cls L.bundle).sum =
      (E'.map fun L => cls L.bundle).sum + pull q' (cls (b'.pull (base (2*n+2))))
    rw [pulled,baseValue,qsum,rsum,rankOne,sumE,sumF]
    rw [eq_sub_of_add_eq tail,eq_sub_of_add_eq tw,eq_sub_of_add_eq' total.symm]
    rw [eq_sub_of_add_eq tail] at *
    abel
  · have h1 : lineClass line = factorClass (n+1) 0 := by
      rw [hline,lineClass_pull]
      unfold lineClass factorClass
      rw [LineData.c1_tautological]
    have zz : lineClass line * lineClass line = 0 := by rw [h1,factorClass_sq]
    set t := simplicialEvenPullback (TopCat.toSSet.map (TopCat.ofHom (pointTail n))) with ht
    have pulls : ∀ (l : List (LineData (Fin n → CP))) (k : ℕ),
        (l.map fun L => lineClass (L.pull (pointTail n))^k).sum =
          t ((l.map fun L => lineClass L^k).sum) := by
      intro l k
      rw [map_list_sum,List.map_map]
      refine congrArg List.sum (List.map_congr_left fun L _ => ?_)
      change _ = t (lineClass L^k)
      rw [lineClass_pull,map_pow]
    have tensors : ∀ (l : List (LineData (Fin n → CP))) (k : ℕ),
        (l.map fun L => lineClass (line.tensor (L.pull (pointTail n)))^(k+1)).sum =
          t ((l.map fun L => lineClass L^(k+1)).sum) +
            (k+1 : ℕ) * (lineClass line * t ((l.map fun L => lineClass L^k).sum)) := by
      intro l k
      induction l with
      | nil => simp
      | cons L l ih =>
        rw [List.map_cons,List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,List.sum_cons,
          ih,lineClass_tensor,sum_pow_of_sq_zero _ _ zz,lineClass_pull,map_add,map_add,map_pow,
          map_pow]
        ring
    have split : ∀ (l l' : List (LineData (Fin n → CP))) (k : ℕ),
        (((l.map fun L => line.tensor (L.pull (pointTail n))) ++
          (l'.map fun L => L.pull (pointTail n))).map fun L => lineClass L^k).sum =
        (l.map fun L => lineClass (line.tensor (L.pull (pointTail n)))^k).sum +
          (l'.map fun L => lineClass (L.pull (pointTail n))^k).sum := by
      intro l l' k
      rw [List.map_append,List.sum_append,List.map_map,List.map_map]
      rfl
    rw [hE',hF',split,split]
    cases k with
    | zero =>
      rw [ite_eq_right (by omega),add_zero]
      simp only [pow_zero]
      exact add_comm _ _
    | succ k =>
      rw [tensors,tensors,pulls,pulls,powers k,powers (k+1)]
      have prod : ∏ i, factorClass (n+1) i = lineClass line * t (∏ i, factorClass n i) := by
        rw [Fin.prod_univ_succ,h1,map_prod]
        exact congrArg _ (Finset.prod_congr rfl fun i _ => factorClass_succ n i)
      have last : (k+1 : ℕ) * (lineClass line * t (if k = n then
            (n.factorial : Even' (Fin n → CP)) * ∏ i, factorClass n i else 0)) =
          if k+1 = n+1 then ((n+1).factorial : Even' (Fin (n+1) → CP)) *
            ∏ i, factorClass (n+1) i else 0 := by
        by_cases c : k = n
        · subst c
          rw [ite_eq_left rfl,ite_eq_left rfl,map_mul,map_natCast,prod,Nat.factorial_succ]
          push_cast
          ring
        · rw [ite_eq_right c,ite_eq_right (by omega),map_zero,mul_zero,mul_zero]
      rw [map_add t ((F.map fun L => lineClass L^k).sum),mul_add,mul_add,last]
      ring

theorem hasBottData (n : ℕ) : HasBottData n := by
  induction n with
  | zero => exact hasBottData_zero
  | succ n ih => exact hasBottData_succ n ih

instance connectedSpace_onePointFin (k : ℕ) [NeZero k] : ConnectedSpace (S k) := by
  have : Nonempty (Fin k) := ⟨0⟩
  have : NoncompactSpace (Fin k → ℝ) := NormedSpace.noncompactSpace ℝ _
  change ConnectedSpace (OnePoint (Fin k → ℝ))
  infer_instance

theorem exists_bundle_pontryagin_ne_zero (n m : ℕ) [NeZero (2*n)] (hm : 0 < m) (hn : n = 2*m) :
    ∃ b : Bundle (S (2*n)), ∀ (c : ∀ j : ℕ, LinearStableCochain (4*(j+1)))
      (_ : ∀ j, IsLinearStableCocycle (c j))
      (_ : ∀ j, LinearNormalizedPontryagin j (c j)) (j : ℕ), j+1 = m →
        PowerSeries.coeff (j+1) (bundleClass c (X := S (2*n)) b) ≠ 0 := by
  obtain ⟨q,b,E,F,identity,powers⟩ := hasBottData n
  refine ⟨b,fun c hc hcn j hj zero => ?_⟩
  have one : bundleClass c b = 1 := by
    refine PowerSeries.ext fun a => ?_
    rw [PowerSeries.coeff_one]
    cases a with
    | zero =>
      obtain ⟨r,hr⟩ := exists_columns_connected b
      have : Nonempty (S (2*n)) := ⟨OnePoint.infty⟩
      rw [bundleClass_eq c b hr (Nat.add_le_add hr.le hr.le),coeff_total_zero,ite_eq_left rfl]
    | succ a =>
      rw [ite_eq_right (by omega)]
      by_cases e : a = j
      · subst e
        exact zero
      obtain ⟨r,hr⟩ := exists_columns_connected b
      have : Nonempty (S (2*n)) := ⟨OnePoint.infty⟩
      rw [bundleClass_eq c b hr (Nat.add_le_add hr.le hr.le),coeff_total_succ]
      have vanish : Subsingleton (rationalHomology (TopCat.of (S (2*n))) (4*(a+1))) :=
        subsingleton_rationalHomology_sphere_of_ne (2*n) (4*(a+1)) (by omega) (by omega)
          (by omega)
      have z : planeClass c (Nat.add_le_add hr.le hr.le) (bundlePlane b hr) a = 0 :=
        LinearMap.ext fun w => by
          rw [Subsingleton.elim w 0,map_zero,LinearMap.zero_apply]
      rw [z,evenClass_of _ (n := 2*(a+1)) (by omega)]
      have t : ∀ (d : ℕ) (e : 4*(a+1) = d),
          (e ▸ (0 : rationalCohomology (TopCat.of (S (2*n))) (4*(a+1)))) =
            (0 : rationalCohomology (TopCat.of (S (2*n))) d) := by
        rintro d rfl
        rfl
      rw [t]
      unfold rationalEvenClass
      rw [map_zero,map_zero]
  have extend : ∀ (p p' : Bundle (Fin n → CP)), cls p = cls p' →
      bundleClass c p = bundleClass c p' := by
    intro p p' e
    obtain ⟨r,hr⟩ := exists_trivial_of_cls_eq e
    have t : bundleClass c (trivialBundle (Fin n → CP) r) = 1 :=
      bundleClass_const c _ (1 : Matrix (Fin r) (Fin r) ℂ) fun _ => rfl
    have h := bundleClass_equivalent c hc hcn hr
    rwa [bundleClass_add c hc hcn,bundleClass_add c hc hcn,t,mul_one,mul_one] at h
  have nil : cls (constantBundle (Fin n → CP) 0) = 0 :=
    cls_zero_proj _ fun _ => Matrix.ext fun i => i.elim0
  let lsum : List (LineData (Fin n → CP)) → Bundle (Fin n → CP) :=
    fun l => l.foldr (fun L acc => L.bundle.add acc) (constantBundle _ 0)
  have lcls : ∀ l, cls (lsum l) = (l.map fun L => cls L.bundle).sum := by
    intro l
    induction l with
    | nil => exact nil
    | cons L l ih =>
      change cls (L.bundle.add (lsum l)) = _
      rw [cls_add,ih,List.map_cons,List.sum_cons]
  have lclass : ∀ l, bundleClass c (lsum l) = (l.map fun L => bundleClass c L.bundle).prod := by
    intro l
    induction l with
    | nil =>
      exact bundleClass_const c _ (1 : Matrix (Fin 0) (Fin 0) ℂ) fun _ => rfl
    | cons L l ih =>
      change bundleClass c (L.bundle.add (lsum l)) = _
      rw [bundleClass_add c hc hcn,ih,List.map_cons,List.prod_cons]
  have equation : cls ((b.pull q).add (lsum F)) =
      cls ((lsum E).add ((b.pull (base (2*n))).pull q)) := by
    rw [cls_add,cls_add,lcls,lcls,← pull_cls,← pull_cls]
    exact identity
  have classes := extend _ _ equation
  have trivialb : bundleClass c ((b.pull (base (2*n))).pull q) = 1 :=
    bundleClass_const c _ (b.proj OnePoint.infty) fun _ => rfl
  have pulled : bundleClass c (b.pull q) = 1 := by
    rw [bundleClass_pull,one,map_one]
  rw [bundleClass_add c hc hcn,bundleClass_add c hc hcn,pulled,trivialb,one_mul,mul_one,lclass,
    lclass] at classes
  set A : LineData (Fin n → CP) → PowerSeries (Even' (Fin n → CP)) :=
    fun L => 1 + PowerSeries.C (lineClass L^2) * PowerSeries.X with hA
  have inv : ∀ l : List (LineData (Fin n → CP)),
      (l.map fun L => bundleClass c L.bundle).prod * (l.map A).prod = 1 := by
    intro l
    rw [← List.prod_map_mul]
    refine List.prod_eq_one fun x hx => ?_
    obtain ⟨L,-,rfl⟩ := List.mem_map.mp hx
    exact bundleClass_line c hc hcn L
  have products : (E.map A).prod = (F.map A).prod := by
    calc (E.map A).prod = ((F.map fun L => bundleClass c L.bundle).prod * (F.map A).prod) *
          (E.map A).prod := by rw [inv,one_mul]
      _ = ((E.map fun L => bundleClass c L.bundle).prod * (E.map A).prod) * (F.map A).prod := by
        rw [classes,mul_assoc,mul_assoc,mul_comm (F.map A).prod]
      _ = (F.map A).prod := by rw [inv,one_mul]
  have negative : ∀ a : Even' (Fin n → CP), ∃ b, b + a = 0 := fun a =>
    ⟨-a,neg_add_cancel a⟩
  have sums := power_sum_of_products negative (E.map fun L => lineClass L^2)
    (F.map fun L => lineClass L^2)
    (by
      rw [List.map_map,List.map_map]
      exact products) j
  rw [List.map_map,List.map_map] at sums
  have sq : ∀ l : List (LineData (Fin n → CP)),
      (l.map ((fun a => a^(j+1)) ∘ fun L => lineClass L^2)).sum =
        (l.map fun L => lineClass L^n).sum := by
    intro l
    refine congrArg List.sum (List.map_congr_left fun L _ => ?_)
    change (lineClass L^2)^(j+1) = lineClass L^n
    rw [← pow_mul]
    congr 1
    omega
  rw [sq,sq,powers n,ite_eq_left rfl] at sums
  exact factorClass_product_ne_zero n (by omega) (add_left_cancel (sums.trans (add_zero _).symm))

theorem exists_grassmann_sphere_pontryagin_ne_zero {k d m : ℕ} (hm : 0 < m) (hk : 4*m+1 < k)
    (hd : 4*m+1 < d) :
    ∃ g : C(OnePoint (Fin (4*m) → ℝ), OrientedPlane (k+d) k),
      ∀ j : ℕ, 4*(j+1) = 4*m → ∀ c : LinearStableCochain (4*(j+1)),
        IsLinearStableCocycle c → LinearNormalizedPontryagin j c →
          rationalCohomologyMap (TopCat.ofHom g) (4*(j+1))
            (planeTangentClass (q := k+d) (k := k) (d := d) rfl c) ≠ 0 := by
  have : NeZero (2*(2*m)) := ⟨by omega⟩
  obtain ⟨b,hb⟩ := exists_bundle_pontryagin_ne_zero (2*m) m hm rfl
  have dim : 2*(2*m) = 4*m := by omega
  have main : ∀ N : ℕ, N = 2*(2*m) → ∃ g : C(S N, OrientedPlane (k+d) k),
      ∀ j : ℕ, j+1 = m → ∀ c : LinearStableCochain (4*(j+1)),
        IsLinearStableCocycle c → LinearNormalizedPontryagin j c →
          rationalCohomologyMap (TopCat.ofHom g) (4*(j+1))
            (planeTangentClass (q := k+d) (k := k) (d := d) rfl c) ≠ 0 := by
    rintro N rfl
    obtain ⟨g,a1,a2,hg⟩ := exists_plane_of_real_bundle (k := k) (d := d) (n := 2*(2*m))
      (by omega) (by omega) (by omega) (realBundle b) (realBundle_real b)
    refine ⟨g,fun j hj c hc hcn zero => ?_⟩
    classical
    let fam : ∀ i : ℕ, LinearStableCochain (4*(i+1)) := fun i =>
      if h : j = i then h ▸ c else (exists_linearNormalizedPontryagin i).choose
    have famc : ∀ i, IsLinearStableCocycle (fam i) := by
      intro i
      by_cases h : j = i
      · subst h
        simpa [fam] using hc
      · simpa [fam,h] using (exists_linearNormalizedPontryagin i).choose_spec.1
    have famn : ∀ i, LinearNormalizedPontryagin i (fam i) := by
      intro i
      by_cases h : j = i
      · subst h
        simpa [fam] using hcn
      · simpa [fam,h] using (exists_linearNormalizedPontryagin i).choose_spec.2
    have famj : fam j = c := by simp [fam]
    have : Nonempty (S (2*(2*m))) := ⟨OnePoint.infty⟩
    have kk : k ≤ k+d := by omega
    have gcolumns : Columns (planeBundle g) k := by
      intro x
      obtain ⟨A,hA⟩ := Quotient.mk_surjective (g x)
      have h : (A.1.map Complex.ofRealHom)ᴴ = (A.1ᵀ).map Complex.ofRealHom := by
        refine Matrix.ext fun i l => ?_
        exact Complex.conj_ofReal _
      have first : (A.1.map Complex.ofRealHom)ᴴ * A.1.map Complex.ofRealHom = 1 := by
        rw [h,← Matrix.map_mul,A.2,Matrix.map_one _ (map_zero _) (map_one _)]
      have second : A.1.map Complex.ofRealHom * (A.1.map Complex.ofRealHom)ᴴ =
          (A.1 * A.1ᵀ).map Complex.ofRealHom := by
        rw [h,← Matrix.map_mul]
      have value : (A.1 * A.1ᵀ).map Complex.ofRealHom =
          (1 - complementMatrix (g x)).map Complex.ofRealHom := by
        rw [← hA]
        change _ = (1 - (1 - A.1 * A.1ᵀ)).map Complex.ofRealHom
        rw [sub_sub_cancel]
      exact ⟨A.1.map Complex.ofRealHom,first,second.trans value⟩
    have sum : k+k ≤ (k+d)+(k+d) := by omega
    have double : bundleClass fam (planeBundle g) = total fam kk g * total fam kk g := by
      rw [bundleClass_eq fam (planeBundle g) gcolumns sum,← total_planeSum fam famc famn kk kk sum]
      refine total_projector fam rfl sum sum _ _ fun x => ?_
      obtain ⟨A,hA⟩ := Quotient.mk_surjective (g x)
      have op : ∀ {M r : ℕ} (P : OrientedPlane M r),
          complementMatrix P = 1 - planeOperator true P := by
        intro M r P
        obtain ⟨B,rfl⟩ := Quotient.mk_surjective P
        rw [planeOperator_true]
        rfl
      rw [op,op]
      refine congrArg (1 - ·) ?_
      refine (operator_bundlePlane (planeBundle g) gcolumns x).trans ?_
      change _ = planeOperator true (planeSum (k+d) k (k+d) k (g x,g x))
      have p : (planeBundle g).proj x = (A.1 * A.1ᵀ).map Complex.ofRealHom := by
        change (1 - complementMatrix (g x)).map Complex.ofRealHom = _
        rw [← hA]
        change (1 - (1 - A.1 * A.1ᵀ)).map Complex.ofRealHom = _
        rw [sub_sub_cancel]
      change realFrame ((planeBundle g).proj x) = _
      rw [p,← hA]
      change _ = planeOperator true (Quotient.mk _ (frameSum A A))
      rw [planeOperator_true]
      change _ = realBlock A.1 A.1 * (realBlock A.1 A.1)ᵀ
      rw [realBlock_transpose,realBlock_mul]
      unfold realFrame realBlock
      exact congrArg _ (realify_ofReal _)
    have conjugate : bundleClass fam b.conj = bundleClass fam b := by
      obtain ⟨r,hr⟩ := exists_columns_connected b
      have hr' : Columns b.conj r := by
        intro x
        obtain ⟨B,u,v⟩ := hr x
        have h : (B.map (starRingEnd ℂ))ᴴ = (Bᴴ).map (starRingEnd ℂ) := by
          refine Matrix.ext fun i l => ?_
          rfl
        have first : (B.map (starRingEnd ℂ))ᴴ * B.map (starRingEnd ℂ) = 1 := by
          rw [h,← Matrix.map_mul,u,Matrix.map_one _ (map_zero _) (map_one _)]
        have second : B.map (starRingEnd ℂ) * (B.map (starRingEnd ℂ))ᴴ =
            (b.proj x).map (starRingEnd ℂ) := by
          rw [h,← Matrix.map_mul,v]
        exact ⟨B.map (starRingEnd ℂ),first,second⟩
      have l : r+r ≤ b.n+b.n := Nat.add_le_add hr.le hr.le
      have l' : r+r ≤ b.conj.n+b.conj.n := l
      rw [bundleClass_eq fam b hr l,bundleClass_eq fam b.conj hr' l']
      set D : Matrix (Fin (b.n+b.n)) (Fin (b.n+b.n)) ℝ :=
        reindex finSumFinEquiv finSumFinEquiv (fromBlocks 1 0 0 (-1)) with hD
      have DD : D * D = 1 := by
        rw [hD,reindex_apply,submatrix_mul_equiv,fromBlocks_multiply]
        simp only [Matrix.mul_zero,Matrix.zero_mul,add_zero,zero_add,Matrix.one_mul,neg_mul_neg,
          fromBlocks_one,submatrix_one_equiv]
      have Dt : Dᵀ = D := by
        rw [hD,transpose_reindex,fromBlocks_transpose,transpose_one,transpose_neg,transpose_one,
          transpose_zero]
      have key : ∀ x, realFrame (b.conj.proj x) = D * realFrame (b.proj x) * D := by
        intro x
        unfold realFrame
        change reindex finSumFinEquiv finSumFinEquiv
            (realify ((b.proj x).map (starRingEnd ℂ))) = _
        rw [hD,reindex_apply,reindex_apply,reindex_apply,submatrix_mul_equiv,
          submatrix_mul_equiv]
        refine congrArg (fun M => submatrix M _ _) ?_
        have re : ((b.proj x).map (starRingEnd ℂ)).map Complex.re = (b.proj x).map Complex.re :=
          Matrix.ext fun i l => Complex.conj_re _
        have im : ((b.proj x).map (starRingEnd ℂ)).map Complex.im = -(b.proj x).map Complex.im :=
          Matrix.ext fun i l => Complex.conj_im _
        unfold realify
        rw [re,im,fromBlocks_multiply,fromBlocks_multiply]
        congr 1 <;> simp
      refine (total_isometry fam famc famn l l' (bundlePlane b hr) (bundlePlane b.conj hr')
        ⟨fun x => D * planeOperator true (bundlePlane b hr x),
          continuous_const.matrix_mul ((continuous_planeOperator true).comp
            (bundlePlane b hr).continuous)⟩ (fun x => ?_) fun x => ?_).symm
      · change (D * planeOperator true (bundlePlane b hr x))ᵀ *
          (D * planeOperator true (bundlePlane b hr x)) = _
        rw [transpose_mul,Dt,planeOperator_transpose,Matrix.mul_assoc,← Matrix.mul_assoc D,DD,
          Matrix.one_mul,planeOperator_idem]
      · change (D * planeOperator true (bundlePlane b hr x)) *
          (D * planeOperator true (bundlePlane b hr x))ᵀ = _
        rw [transpose_mul,Dt,planeOperator_transpose,Matrix.mul_assoc,
          ← Matrix.mul_assoc (planeOperator true (bundlePlane b hr x)),planeOperator_idem,
          ← Matrix.mul_assoc,operator_bundlePlane]
        exact ((operator_bundlePlane b.conj hr' x).trans (key x)).symm
    have same : bundleClass fam (planeBundle g) = bundleClass fam b * bundleClass fam b := by
      have triv : ∀ r, bundleClass fam (trivialBundle (S (2*(2*m))) r) = 1 := fun r =>
        bundleClass_const fam _ (1 : Matrix (Fin r) (Fin r) ℂ) fun _ => rfl
      have split : cls ((planeBundle g).add (trivialBundle _ a1)) =
          cls ((realBundle b).add (trivialBundle _ a2)) := by
        rw [cls_add,cls_add]
        exact hg
      obtain ⟨r,hr⟩ := exists_trivial_of_cls_eq split
      have h := bundleClass_equivalent fam famc famn hr
      simp only [bundleClass_add fam famc famn,triv,mul_one] at h
      rw [h,← bundleClass_equivalent fam famc famn (equivalent_realBundle b),
        bundleClass_add fam famc famn,conjugate]
    have squares := double.symm.trans same
    have low : ∀ (P : PowerSeries (Even' (S (2*(2*m))))),
        (∀ a, 0 < a → a ≠ j+1 → PowerSeries.coeff a P = 0) → PowerSeries.coeff 0 P = 1 →
          PowerSeries.coeff (j+1) (P * P) =
            PowerSeries.coeff (j+1) P + PowerSeries.coeff (j+1) P := by
      intro P v one
      rw [PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
        Finset.sum_range_succ,Finset.sum_range_succ',Finset.sum_eq_zero,zero_add,Nat.sub_zero,
        Nat.sub_self,one,one_mul,mul_one]
      intro a ha
      have lt := Finset.mem_range.mp ha
      rw [v (a+1) (by omega) (by omega),zero_mul]
    have vanishing : ∀ {q r : ℕ} (l : r ≤ q) (f : C(S (2*(2*m)), OrientedPlane q r)) (a : ℕ),
        0 < a → a ≠ j+1 → PowerSeries.coeff a (total fam l f) = 0 := by
      intro q r l f a a0 aj
      obtain ⟨a,rfl⟩ : ∃ t, a = t+1 := ⟨a-1,by omega⟩
      rw [coeff_total_succ]
      have vanish : Subsingleton (rationalHomology (TopCat.of (S (2*(2*m)))) (4*(a+1))) :=
        subsingleton_rationalHomology_sphere_of_ne (2*(2*m)) (4*(a+1)) (by omega) (by omega)
          (by omega)
      have z : planeClass fam l f a = 0 := LinearMap.ext fun w => by
        rw [Subsingleton.elim w 0,map_zero,LinearMap.zero_apply]
      rw [z,evenClass_of _ (n := 2*(a+1)) (by omega)]
      have t : ∀ (d : ℕ) (e : 4*(a+1) = d),
          (e ▸ (0 : rationalCohomology (TopCat.of (S (2*(2*m)))) (4*(a+1)))) =
            (0 : rationalCohomology (TopCat.of (S (2*(2*m)))) d) := by
        rintro d rfl
        rfl
      rw [t]
      unfold rationalEvenClass
      rw [map_zero,map_zero]
    obtain ⟨r,hr⟩ := exists_columns_connected b
    have l : r+r ≤ b.n+b.n := Nat.add_le_add hr.le hr.le
    have eb := bundleClass_eq fam b hr l
    rw [eb] at squares
    have coeff := congrArg (PowerSeries.coeff (j+1)) squares
    rw [low _ (vanishing kk g) (coeff_total_zero fam _ _),
      low _ (vanishing l (bundlePlane b hr)) (coeff_total_zero fam _ _)] at coeff
    have gz : PowerSeries.coeff (j+1) (total fam kk g) = 0 := by
      rw [coeff_total_succ]
      have e : planeClass fam kk g j =
          rationalCohomologyMap (TopCat.ofHom g) (4*(j+1))
            (planeTangentClass (q := k+d) (k := k) (d := d) rfl c) := by
        rw [← planeTangentClass_eq_planeClass fam (show k+d = k+d from rfl),famj]
      rw [e,zero,evenClass_of _ (n := 2*(j+1)) (by omega)]
      have t : ∀ (s : ℕ) (e : 4*(j+1) = s),
          (e ▸ (0 : rationalCohomology (TopCat.of (S (2*(2*m)))) (4*(j+1)))) =
            (0 : rationalCohomology (TopCat.of (S (2*(2*m)))) s) := by
        rintro s rfl
        rfl
      rw [t]
      unfold rationalEvenClass
      rw [map_zero,map_zero]
    have nz := hb fam famc famn j hj
    rw [eb] at nz
    rw [gz,add_zero] at coeff
    apply nz
    set y := PowerSeries.coeff (j+1) (total fam l (bundlePlane b hr)) with hy
    have two : (2 : ℚ) • y = 0 := by
      rw [two_smul]
      exact coeff.symm
    exact (smul_eq_zero.mp two).resolve_left two_ne_zero
  obtain ⟨g,hg⟩ := main (4*m) dim.symm
  exact ⟨g,fun j hj c hc hcn => hg j (by omega) c hc hcn⟩

end Novikov.Serre
