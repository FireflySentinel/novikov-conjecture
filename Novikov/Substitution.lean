module

public import Novikov.IntegratedWords
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.Algebra.MonoidAlgebra.Module
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

@[expose] public section

noncomputable section

namespace Novikov.IntegratedWords

open Novikov.Formal Novikov.Formal.Ser Novikov.PathCalculus
open PowerSeries
open scoped BigOperators MonoidAlgebra

abbrev OperatorAlgebra := FreeAlgebra ℝ OperatorLetter

def operatorWordOf (w : OperatorWord) : OperatorAlgebra := (w.map (FreeAlgebra.ι ℝ)).prod

def subGen (l : Letter) : OperatorAlgebra :=
  ((localChoices l).map fun q => q.1 • FreeAlgebra.ι ℝ q.2).sum

def substitutionHom : Word →ₐ[ℝ] OperatorAlgebra := FreeAlgebra.lift ℝ subGen

def substituteEval (u : List Letter) : OperatorAlgebra := ((substitute u).map fun q => q.1 • operatorWordOf q.2).sum

theorem operatorWordOf_cons (q : OperatorLetter) (w : OperatorWord) : operatorWordOf (q::w) = FreeAlgebra.ι ℝ q * operatorWordOf w := rfl

theorem operatorWordOf_append (w v : OperatorWord) : operatorWordOf (w++v) = operatorWordOf w*operatorWordOf v := by simp [operatorWordOf]

theorem substituteEval_row (q : ℝ × OperatorLetter) (u : List Letter) :
    (((substitute u).map fun r => (q.1*r.1,q.2::r.2)).map fun s => s.1 • operatorWordOf s.2).sum =
      (q.1 • FreeAlgebra.ι ℝ q.2)*substituteEval u := by
  unfold substituteEval
  generalize substitute u = L
  induction L with
  | nil => simp
  | cons a L ih => simp only [List.map_cons,List.sum_cons,operatorWordOf_cons,mul_add,smul_mul_smul_comm,ih]

theorem substituteEval_cons (l : Letter) (u : List Letter) : substituteEval (l::u) = subGen l * substituteEval u := by
  unfold substituteEval subGen
  rw [substitute]
  have h (L : List (ℝ × OperatorLetter)) :
      ((L.flatMap fun q => (substitute u).map fun r => (q.1*r.1,q.2::r.2)).map fun q => q.1 • operatorWordOf q.2).sum =
        (L.map fun q => q.1 • FreeAlgebra.ι ℝ q.2).sum * substituteEval u := by
    induction L with
    | nil => simp
    | cons q L ih =>
      rw [List.flatMap_cons,List.map_append,List.sum_append,substituteEval_row q,ih,List.map_cons,List.sum_cons,add_mul]
  simpa only [substituteEval] using h (localChoices l)

theorem substituteEval_wordOf (u : List Letter) : substituteEval u = substitutionHom ((u.map Word.gen).prod) := by
  induction u with
  | nil => simp [substituteEval,substitute,operatorWordOf,substitutionHom]
  | cons l u ih => rw [substituteEval_cons,ih]; simp [substitutionHom,List.map_cons,List.prod_cons,Word.gen]

theorem substituteEval_freeWord (u : FreeMonoid Letter) : substituteEval u.toList = substitutionHom (wordOf u) := substituteEval_wordOf u.toList

def coeffEval {m : ℕ} (s : List (IntegratedWord m)) (u : Times m) : OperatorAlgebra :=
  (s.map fun q => q.multiplier u • operatorWordOf q.word).sum

theorem coeffEval_append {m : ℕ} (s t : List (IntegratedWord m)) (u : Times m) : coeffEval (s++t) u = coeffEval s u+coeffEval t u := by simp [coeffEval]

theorem coeffEval_substituteWord (a : Ser) (m : ℕ) (v : FreeMonoid Letter) (hv : len v=m) (u : Times m) :
    coeffEval ((substitute v.toList).attach.map (substituteWord a m v hv)) u =
      cutoff (totalTime u) • ((layer a m v) • substituteEval v.toList) := by
  simp only [coeffEval,List.map_map,Function.comp_def,substituteWord,cutMultiplier,substituteEval]
  rw [List.attach_map_val (f := fun q : ℝ × OperatorWord => ((layer a m v)*q.1*cutoff (totalTime u)) • operatorWordOf q.2)]
  simp only [List.smul_sum,List.map_map,Function.comp_def]
  apply congrArg List.sum
  apply List.map_congr_left
  intro q hq
  simp only [smul_smul]
  congr 1; ring

theorem wordOf_layer_sum (a : Ser) (n : ℕ) : ∑ v ∈ (layer a n).support, layer a n v • wordOf v = coeff n a := by
  apply (FreeAlgebra.equivMonoidAlgebraFreeMonoid (R:=ℝ) (X:=Letter)).injective
  simp only [map_sum,map_smul,equiv_wordOf]
  apply MonoidAlgebra.coeff_injective
  simp only [MonoidAlgebra.coeff_sum,MonoidAlgebra.coeff_smul,MonoidAlgebra.coeff_single,Finsupp.smul_single,smul_eq_mul,mul_one]
  exact Finsupp.sum_single _

theorem coeffEval_Achi (a : Ser) (ha : SeriesBound a 2) (m : ℕ) (u : Times m) :
    coeffEval (Achi a ha m) u = cutoff (totalTime u) • substitutionHom (coeff m a) := by
  classical
  unfold Achi
  let L := (layer a m).support.toList.attach
  have h (S : List {v // v ∈ (layer a m).support.toList}) :
    coeffEval (S.flatMap fun v => (substitute v.1.toList).attach.map (substituteWord a m v.1 ((ha m).2 v.1 (Finset.mem_toList.mp v.2)).1)) u =
      cutoff (totalTime u) • (S.map fun v => layer a m v.1 • substitutionHom (wordOf v.1)).sum := by
    induction S with
    | nil => simp [coeffEval]
    | cons v S ih =>
      rw [List.flatMap_cons,coeffEval_append,coeffEval_substituteWord,substituteEval_freeWord,ih,List.map_cons,List.sum_cons,smul_add]
  rw [h L]
  congr 1
  dsimp only [L]
  rw [List.attach_map_val (f := fun v : FreeMonoid Letter => layer a m v • substitutionHom (wordOf v))]
  rw [← List.sum_toFinset _ (Finset.nodup_toList _),Finset.toList_toFinset]
  simp only [← map_smul,← map_sum,wordOf_layer_sum]


theorem coeffEval_concat_row {m n : ℕ} (x : IntegratedWord m) (Y : List (IntegratedWord n)) (u : Times (m+n)) :
    coeffEval (Y.map fun y => concatWord x y) u =
      (x.multiplier (frontTimes u) • operatorWordOf x.word) * coeffEval Y (backTimes u) := by
  induction Y with
  | nil => simp [coeffEval]
  | cons y Y ih =>
    simp only [List.map_cons,coeffEval,List.sum_cons] at *
    rw [ih]
    simp [concatWord,operatorWordOf_append,mul_add,smul_smul,mul_comm]

theorem coeffEval_concat_list {m n : ℕ} (X : List (IntegratedWord m)) (Y : List (IntegratedWord n)) (u : Times (m+n)) :
    coeffEval (X.flatMap fun x => Y.map fun y => concatWord x y) u =
      coeffEval X (frontTimes u) * coeffEval Y (backTimes u) := by
  induction X with
  | nil => simp [coeffEval]
  | cons x X ih =>
    rw [List.flatMap_cons,coeffEval_append,coeffEval_concat_row,ih]
    simp [coeffEval,add_mul]

theorem coeffEval_error_row {m n : ℕ} (x : IntegratedWord m) (Y : List (IntegratedWord n)) (u : Times (m+n)) :
    coeffEval (Y.map fun y => productErrorWord x y) u =
      productRemainder (totalTime (frontTimes u)) (totalTime (backTimes u)) •
        ((x.multiplier 0 • operatorWordOf x.word) * coeffEval Y 0) := by
  induction Y with
  | nil => simp [coeffEval]
  | cons y Y ih =>
    simp only [coeffEval,List.map_cons,List.sum_cons] at *
    rw [ih]
    simp only [productErrorWord,operatorWordOf_append,mul_add,smul_add,smul_mul_smul_comm,smul_smul]
    congr 1; congr 1; ring

theorem coeffEval_error_list {m n : ℕ} (X : List (IntegratedWord m)) (Y : List (IntegratedWord n)) (u : Times (m+n)) :
    coeffEval (X.flatMap fun x => Y.map fun y => productErrorWord x y) u =
      productRemainder (totalTime (frontTimes u)) (totalTime (backTimes u)) •
        (coeffEval X 0 * coeffEval Y 0) := by
  induction X with
  | nil => simp [coeffEval]
  | cons x X ih =>
    rw [List.flatMap_cons,coeffEval_append,coeffEval_error_row,ih]
    simp [coeffEval,add_mul,smul_add]

theorem coeffEval_Achi_zero (a : Ser) (ha : SeriesBound a 2) (m : ℕ) :
    coeffEval (Achi a ha m) 0 = substitutionHom (coeff m a) := by
  rw [coeffEval_Achi,show totalTime (0:Times m) = 0 by simp [totalTime],cutoff_one (by norm_num : (0:ℝ) ≤ 6),one_smul]

theorem coeffEval_Achi_pair (a b : Ser) (ha : SeriesBound a 2) (hb : SeriesBound b 2)
    (m n l : ℕ) (he : m+n=l) (u : Times l) :
    coeffEval ((Achi a ha m).flatMap fun x => (Achi b hb n).map fun y => (concatWord x y).cast he) u -
      coeffEval ((Achi a ha m).flatMap fun x => (Achi b hb n).map fun y => (productErrorWord x y).cast he) u =
      cutoff (totalTime u) • substitutionHom (coeff m a*coeff n b) := by
  subst l
  change coeffEval ((Achi a ha m).flatMap fun x => (Achi b hb n).map fun y => concatWord x y) u -
    coeffEval ((Achi a ha m).flatMap fun x => (Achi b hb n).map fun y => productErrorWord x y) u = _
  rw [coeffEval_concat_list,coeffEval_error_list,coeffEval_Achi,coeffEval_Achi,coeffEval_Achi_zero,coeffEval_Achi_zero,map_mul,smul_mul_smul_comm,← sub_smul]
  congr 1
  unfold productRemainder
  rw [sub_sub_cancel,totalTime_concat]

theorem coeffEval_Achi_product (a b : Ser) (ha : SeriesBound a 2) (hb : SeriesBound b 2) (hab : SeriesBound (a*b) 2)
    (m : ℕ) (u : Times m) : coeffEval (mulRaw (Achi a ha) (Achi b hb) m) u -
      coeffEval (productErrors (Achi a ha) (Achi b hb) m) u = coeffEval (Achi (a*b) hab m) u := by
  classical
  unfold mulRaw productErrors
  let L := (Finset.HasAntidiagonal.antidiagonal m).toList.attach
  have h (S : List {p // p ∈ (Finset.HasAntidiagonal.antidiagonal m).toList}) :
      coeffEval (S.flatMap fun p => (Achi a ha p.1.1).flatMap fun x => (Achi b hb p.1.2).map fun y =>
        (concatWord x y).cast (Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_toList.mp p.2))) u -
      coeffEval (S.flatMap fun p => (Achi a ha p.1.1).flatMap fun x => (Achi b hb p.1.2).map fun y =>
        (productErrorWord x y).cast (Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_toList.mp p.2))) u =
      cutoff (totalTime u) • (S.map fun p => substitutionHom (coeff p.1.1 a * coeff p.1.2 b)).sum := by
    induction S with
    | nil => simp [coeffEval]
    | cons p S ih =>
      rw [List.flatMap_cons,List.flatMap_cons,coeffEval_append,coeffEval_append,List.map_cons,List.sum_cons,smul_add]
      have hp := coeffEval_Achi_pair a b ha hb p.1.1 p.1.2 m (Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_toList.mp p.2)) u
      rw [← hp,← ih]; abel
  rw [h L,coeffEval_Achi]
  congr 1
  dsimp only [L]
  rw [List.attach_map_val (f := fun p : ℕ × ℕ => substitutionHom (coeff p.1 a * coeff p.2 b)),
    ← List.sum_toFinset _ (Finset.nodup_toList _),Finset.toList_toFinset,coeff_mul,map_sum]

theorem coeffEval_square_formal (m : ℕ) (u : Times m) :
    coeffEval (Achi oo bound_const_oo m) u + coeffEval (ADW.1 m) u + coeffEval (AW_mulW.1 m) u = 0 := by
  unfold ADW AW_mulW admissibleAchi
  simp only [coeffEval_Achi,← smul_add,← map_add,correction_identities.1, map_zero,smul_zero]

theorem coeffEval_contraction_formal (m : ℕ) (u : Times m) :
    coeffEval (ADk.1 m) u + coeffEval (AW_mulk.1 m) u + coeffEval (Ak_mulW.1 m) u =
      coeffEval (Achi 1 (SeriesBound_weaken bound_const_one (by decide)) m) u := by
  unfold ADk AW_mulk Ak_mulW admissibleAchi
  simp only [coeffEval_Achi,← smul_add,← map_add,correction_identities.2]


theorem coeffEval_split {m : ℕ} (s : List (IntegratedWord m)) (u : Times m) :
    coeffEval s u = coeffEval (s.map fun q => splitWord q .x) u + coeffEval (s.map fun q => splitWord q .y) u := by
  induction s with
  | nil => simp [coeffEval]
  | cons q s ih =>
    simp only [List.map_cons,coeffEval,List.sum_cons] at *
    rw [ih]
    have h : q.multiplier u • operatorWordOf q.word =
        (splitWord q .x).multiplier u • operatorWordOf q.word + (splitWord q .y).multiplier u • operatorWordOf q.word := by rw [← add_smul,← splitWord_sum]
    rw [h]
    unfold splitWord
    abel



namespace OperatorDerivation

abbrev opGen (k : OperatorKind) (s : Side) : OperatorAlgebra := FreeAlgebra.ι ℝ (⟨k,s⟩:OperatorLetter)

def opParityGen (q : OperatorLetter) : OperatorAlgebra := match q.kind with
  | .H | .L | .D => -FreeAlgebra.ι ℝ q
  | _ => FreeAlgebra.ι ℝ q

def opParity : OperatorAlgebra →ₐ[ℝ] OperatorAlgebra := FreeAlgebra.lift ℝ opParityGen

theorem opParity_gen (k : OperatorKind) (s : Side) : opParity (opGen k s) = opParityGen ⟨k,s⟩ := by simp [opParity,opGen]

def twistGen (v : OperatorLetter→OperatorAlgebra) (q : OperatorLetter) : Matrix (Fin 2) (Fin 2) OperatorAlgebra :=
  !![opParity (FreeAlgebra.ι ℝ q), v q; 0, FreeAlgebra.ι ℝ q]

def twist (v : OperatorLetter→OperatorAlgebra) : OperatorAlgebra →ₐ[ℝ] Matrix (Fin 2) (Fin 2) OperatorAlgebra := FreeAlgebra.lift ℝ (twistGen v)

theorem twist_entries (v : OperatorLetter→OperatorAlgebra) (a : OperatorAlgebra) :
    twist v a 0 0 = opParity a ∧ twist v a 1 0 = 0 ∧ twist v a 1 1 = a := by
  induction a using FreeAlgebra.induction with
  | grade0 r => rw [AlgHom.commutes,AlgHom.commutes]; simp [Matrix.algebraMap_matrix_apply]
  | grade1 q => simp [twist,twistGen]
  | mul a b ha hb =>
    simp only [map_mul,Matrix.mul_apply,Fin.sum_univ_two]
    rw [ha.1,ha.2.1,ha.2.2,hb.1,hb.2.1,hb.2.2]
    simp
  | add a b ha hb =>
    simp only [map_add,Matrix.add_apply]
    rw [ha.1,ha.2.1,ha.2.2,hb.1,hb.2.1,hb.2.2]
    simp

def opDer (v : OperatorLetter→OperatorAlgebra) : OperatorAlgebra →ₗ[ℝ] OperatorAlgebra where
  toFun a := twist v a 0 1
  map_add' a b := by simp
  map_smul' r a := by simp

theorem opDer_mul (v : OperatorLetter→OperatorAlgebra) (a b : OperatorAlgebra) :
    opDer v (a*b) = opDer v a*b + opParity a*opDer v b := by
  change twist v (a*b) 0 1 = twist v a 0 1*b + opParity a*twist v b 0 1
  rw [map_mul,Matrix.mul_apply,Fin.sum_univ_two,(twist_entries v a).1,(twist_entries v b).2.2]
  abel

theorem opDer_gen (v : OperatorLetter→OperatorAlgebra) (q : OperatorLetter) : opDer v (FreeAlgebra.ι ℝ q) = v q := by
  change twist v (FreeAlgebra.ι ℝ q) 0 1 = v q
  simp [twist,twistGen]

theorem opDer_one (v : OperatorLetter→OperatorAlgebra) : opDer v 1 = 0 := by
  have h := opDer_mul v 1 1
  simp at h
  exact h

theorem opDer_scalar (v : OperatorLetter→OperatorAlgebra) (r : ℝ) : opDer v (algebraMap ℝ OperatorAlgebra r) = 0 := by
  rw [Algebra.algebraMap_eq_smul_one,map_smul,opDer_one,smul_zero]

def oTotal : OperatorAlgebra := opGen .O .x + opGen .O .y

def d0Gen (q : OperatorLetter) : OperatorAlgebra := match q.kind with
  | .H => opGen .Y q.side
  | .Y => oTotal*opGen .H q.side - opGen .H q.side*oTotal
  | _ => 0

def d1Gen (q : OperatorLetter) : OperatorAlgebra := match q.kind with
  | .H => -1
  | _ => 0

abbrev d0 := opDer d0Gen
abbrev d1 := opDer d1Gen

theorem subGen_h : subGen .h = (1/2:ℝ) • (opGen .H .x+opGen .H .y) := by simp [subGen,localChoices,opGen,smul_add]
theorem subGen_y : subGen .y = (1/2:ℝ) • (opGen .Y .x+opGen .Y .y) := by simp [subGen,localChoices,opGen,smul_add]
theorem subGen_o : subGen .o = oTotal := by simp [subGen,localChoices,oTotal,opGen]

theorem subst_gen (l : Letter) : substitutionHom (Word.gen l) = subGen l := by simp [substitutionHom,Word.gen]

theorem parity_subst (a : Word) : opParity (substitutionHom a) = substitutionHom (Word.par a) := by
  induction a using FreeAlgebra.induction with
  | grade0 r => simp
  | grade1 l =>
    change opParity (substitutionHom (Word.gen l)) = substitutionHom (Word.par (Word.gen l))
    cases l <;> simp [subst_gen,Word.par_gen_h,Word.par_gen_y,Word.par_gen_o,subGen_h,subGen_y,subGen_o,oTotal,
      opParity_gen,opParityGen,smul_neg,opGen,add_comm]
  | mul a b ha hb => simp [map_mul,ha,hb]
  | add a b ha hb => simp [map_add,ha,hb]

theorem d0_subst (a : Word) : d0 (substitutionHom a) = substitutionHom (Word.d₀ a) := by
  induction a using FreeAlgebra.induction with
  | grade0 r => simp [opDer_scalar,Word.der_scalar]
  | grade1 l =>
    change d0 (substitutionHom (Word.gen l)) = substitutionHom (Word.d₀ (Word.gen l))
    cases l
    · rw [subst_gen,Word.d₀_h,subst_gen,subGen_h,subGen_y,map_smul,map_add]
      unfold opGen
      rw [opDer_gen,opDer_gen]
      rfl
    · rw [subst_gen,Word.d₀_y,map_sub,map_mul,map_mul,subst_gen,subst_gen,subGen_y,subGen_o,subGen_h,map_smul,map_add]
      unfold opGen
      rw [opDer_gen,opDer_gen]
      simp only [d0Gen,smul_sub,smul_add,mul_smul_comm,smul_mul_assoc,mul_add,add_mul]
      abel
    · rw [subst_gen,Word.d₀_o,map_zero,subGen_o,oTotal,map_add]
      unfold opGen; rw [opDer_gen,opDer_gen]; simp [d0Gen]
  | mul a b ha hb => rw [map_mul,opDer_mul,ha,hb,parity_subst,Word.d₀_mul,map_add,map_mul,map_mul]
  | add a b ha hb => simp [map_add,ha,hb]

theorem d1_subst (a : Word) : d1 (substitutionHom a) = substitutionHom (Word.d₁ a) := by
  induction a using FreeAlgebra.induction with
  | grade0 r => simp [opDer_scalar,Word.der_scalar]
  | grade1 l =>
    change d1 (substitutionHom (Word.gen l)) = substitutionHom (Word.d₁ (Word.gen l))
    cases l
    · rw [subst_gen,Word.d₁_h,map_neg,map_one,subGen_h,map_smul,map_add]
      unfold opGen; rw [opDer_gen,opDer_gen]; simp only [d1Gen]; module
    · rw [subst_gen,Word.d₁_y,map_zero,subGen_y,map_smul,map_add]
      unfold opGen; rw [opDer_gen,opDer_gen]; simp [d1Gen]
    · rw [subst_gen,Word.d₁_o,map_zero,subGen_o,oTotal,map_add]
      unfold opGen; rw [opDer_gen,opDer_gen]; simp [d1Gen]
  | mul a b ha hb => rw [map_mul,opDer_mul,ha,hb,parity_subst,Word.d₁_mul,map_add,map_mul,map_mul]
  | add a b ha hb => simp [map_add,ha,hb]

theorem derivation_coeff_subst (a : Ser) (m : ℕ) : substitutionHom (coeff m (D a)) =
    d0 (substitutionHom (coeff m a)) + d1 (substitutionHom (coeff (m+1) a)) := by
  rw [coeff_D,map_add,d0_subst,d1_subst]

end OperatorDerivation


namespace OperatorAdjoint

open OperatorDerivation

def sideSwap : OperatorAlgebra →ₐ[ℝ] OperatorAlgebra := FreeAlgebra.lift ℝ (fun q => FreeAlgebra.ι ℝ (adjointLetter q))

def adjoint (a : OperatorAlgebra) : OperatorAlgebra := sideSwap (star a)

theorem sideSwap_gen (q : OperatorLetter) : sideSwap (FreeAlgebra.ι ℝ q) = FreeAlgebra.ι ℝ (adjointLetter q) := by simp [sideSwap]

theorem adjoint_add (a b : OperatorAlgebra) : adjoint (a+b) = adjoint a + adjoint b := by simp [adjoint,star_add]

theorem adjoint_mul (a b : OperatorAlgebra) : adjoint (a*b) = adjoint b * adjoint a := by simp [adjoint,star_mul]

theorem adjoint_smul (c : ℝ) (a : OperatorAlgebra) : adjoint (c • a) = c • adjoint a := by
  unfold adjoint
  simp only [Algebra.smul_def,star_mul,FreeAlgebra.star_algebraMap,map_mul,AlgHom.commutes]
  exact (Algebra.commutes c _).symm

theorem adjoint_wordOf (w : OperatorWord) : adjoint (operatorWordOf w) = operatorWordOf (adjointWord w) := by
  induction w with
  | nil => simp [adjoint,operatorWordOf,adjointWord]
  | cons q w ih =>
    rw [operatorWordOf_cons,adjoint_mul,ih]
    have he : adjointWord (q::w) = adjointWord w ++ [adjointLetter q] := by simp [adjointWord]
    rw [he,operatorWordOf_append]
    simp [adjoint,sideSwap_gen,operatorWordOf]

theorem adjoint_subGen (l : Letter) : adjoint (subGen l) = subGen l := by
  cases l
  · rw [subGen_h,adjoint_smul,adjoint_add]; simp [adjoint,opGen,sideSwap_gen,adjointLetter,Side.other,add_comm]
  · rw [subGen_y,adjoint_smul,adjoint_add]; simp [adjoint,opGen,sideSwap_gen,adjointLetter,Side.other,add_comm]
  · rw [subGen_o,oTotal,adjoint_add]; simp [adjoint,opGen,sideSwap_gen,adjointLetter,Side.other,add_comm]

theorem adjoint_subst (a : Word) : adjoint (substitutionHom a) = substitutionHom (star a) := by
  induction a using FreeAlgebra.induction with
  | grade0 r => simp [adjoint]
  | grade1 l => change adjoint (substitutionHom (Word.gen l)) = substitutionHom (star (Word.gen l)); rw [subst_gen,adjoint_subGen]; simp [Word.gen,substitutionHom]
  | mul a b ha hb => simp [map_mul,star_mul,adjoint_mul,ha,hb]
  | add a b ha hb => simp [map_add,star_add,adjoint_add,ha,hb]

theorem coeffEval_star {m : ℕ} (s : List (IntegratedWord m)) (u : Times m) :
    coeffEval (s.map starWord) u = adjoint (coeffEval s (reverseTimes u)) := by
  induction s with
  | nil => simp [coeffEval,adjoint]
  | cons q s ih =>
    simp only [List.map_cons,coeffEval,List.sum_cons,adjoint_add] at *
    rw [ih,adjoint_smul,adjoint_wordOf]
    rfl

theorem coeffEval_Achi_sa (a : Ser) (ha : SeriesBound a 2) (hs : sa a) (m : ℕ) (u : Times m) :
    coeffEval (starRaw (Achi a ha) m) u = coeffEval (Achi a ha m) u := by
  unfold starRaw
  rw [coeffEval_star,coeffEval_Achi,adjoint_smul,adjoint_subst, totalTime_reverse,coeffEval_Achi]
  congr 1
  exact congrArg substitutionHom (by simpa only [coeff_rev] using congrArg (coeff m) (show rev a = a from hs))

end OperatorAdjoint

def operatorSign (q : OperatorLetter) : ℝ := match q.kind with
  | .H | .L | .D => -1
  | _ => 1

def operatorWordSign (w : OperatorWord) : ℝ := (w.map operatorSign).prod

def parityRaw (a : RawSeries) : RawSeries := fun m => (a m).map fun q => {q with multiplier := fun u => operatorWordSign q.word*q.multiplier u}

theorem operatorWordSign_bound (w : OperatorWord) : |operatorWordSign w| = 1 := by
  induction w with
  | nil => simp [operatorWordSign]
  | cons q w ih =>
    have h : |operatorSign q|=1 := by rcases q with ⟨k,s⟩; cases k <;> simp [operatorSign]
    simp [operatorWordSign,abs_mul,h] at *
    exact ih

theorem operatorParity_wordOf (w : OperatorWord) : OperatorDerivation.opParity (operatorWordOf w) = operatorWordSign w • operatorWordOf w := by
  induction w with
  | nil => simp [operatorWordOf,operatorWordSign]
  | cons q w ih =>
    rw [operatorWordOf_cons,map_mul,ih]
    have h : OperatorDerivation.opParity (FreeAlgebra.ι ℝ q) = operatorSign q • FreeAlgebra.ι ℝ q := by
      rcases q with ⟨k,s⟩; cases k <;> simp [OperatorDerivation.opParity,OperatorDerivation.opParityGen,operatorSign]
    rw [h,smul_mul_smul_comm]
    rfl

theorem coeffEval_parity {m : ℕ} (s : List (IntegratedWord m)) (u : Times m) :
    coeffEval (s.map fun q => {q with multiplier := fun u => operatorWordSign q.word*q.multiplier u}) u =
      OperatorDerivation.opParity (coeffEval s u) := by
  induction s with
  | nil => simp [coeffEval]
  | cons q s ih =>
    simp only [List.map_cons,coeffEval,List.sum_cons,map_add] at *
    rw [ih,map_smul,operatorParity_wordOf,smul_smul,mul_comm (q.multiplier u)]

theorem coeffEval_Achi_odd (a : Ser) (ha : SeriesBound a 2) (ho : odd a) (m : ℕ) (u : Times m) :
    coeffEval (parityRaw (Achi a ha) m) u = -coeffEval (Achi a ha m) u := by
  unfold parityRaw
  rw [coeffEval_parity,coeffEval_Achi,map_smul,OperatorDerivation.parity_subst,← coeff_E,ho,map_neg,map_neg,smul_neg]

section Evaluation

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

def operatorFunctional (F : OperatorWord → E) : OperatorAlgebra →ₗ[ℝ] E :=
  (Finsupp.linearCombination ℝ (F ∘ FreeMonoid.toList)).comp
    ((MonoidAlgebra.coeffLinearEquiv ℝ).toLinearMap.comp FreeAlgebra.equivMonoidAlgebraFreeMonoid.toLinearMap)

theorem equiv_operatorWordOf (w : OperatorWord) : FreeAlgebra.equivMonoidAlgebraFreeMonoid (operatorWordOf w) =
    MonoidAlgebra.single (FreeMonoid.ofList w) (1:ℝ) := by
  induction w with
  | nil => simp [operatorWordOf]; rfl
  | cons q w ih =>
    rw [operatorWordOf_cons,map_mul,ih]
    simp [FreeAlgebra.equivMonoidAlgebraFreeMonoid,MonoidAlgebra.single_mul_single]

theorem operatorFunctional_word (F : OperatorWord → E) (w : OperatorWord) :
    operatorFunctional F (operatorWordOf w) = F w := by
  simp [operatorFunctional,equiv_operatorWordOf,MonoidAlgebra.coeff_single,Finsupp.linearCombination_single]

theorem coeffEval_functional {m : ℕ} (s : List (IntegratedWord m)) (u : Times m) (F : OperatorWord → E) :
    operatorFunctional F (coeffEval s u) = (s.map fun q => q.multiplier u • F q.word).sum := by
  induction s with
  | nil => simp [coeffEval]
  | cons q s ih =>
    simp only [coeffEval,List.map_cons,List.sum_cons,map_add,map_smul,operatorFunctional_word] at *
    rw [ih]

end Evaluation

section IntegratedEvaluation

open MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

def evalLayer {m : ℕ} (s : List (IntegratedWord m)) (F : Times m → OperatorWord → E) : E :=
  (s.map fun q => ∫ u in orthant m, q.multiplier u • F u q.word).sum

omit [CompleteSpace E] in
theorem evalLayer_integrable {m : ℕ} (s : List (IntegratedWord m)) (F : Times m → OperatorWord → E)
    (hF : ∀ q ∈ s, IntegrableOn (fun u => q.multiplier u • F u q.word) (orthant m)) :
    IntegrableOn (fun u => (s.map fun q => q.multiplier u • F u q.word).sum) (orthant m) := by
  induction s with
  | nil => simp [IntegrableOn]
  | cons q s ih =>
    simp only [List.map_cons,List.sum_cons]
    exact (hF q (List.mem_cons_self ..)).add (ih (fun p hp => hF p (List.mem_cons_of_mem _ hp)))

omit [CompleteSpace E] in
theorem evalLayer_integral {m : ℕ} (s : List (IntegratedWord m)) (F : Times m → OperatorWord → E)
    (hF : ∀ q ∈ s, IntegrableOn (fun u => q.multiplier u • F u q.word) (orthant m)) :
    evalLayer s F = ∫ u in orthant m, operatorFunctional (F u) (coeffEval s u) := by
  simp_rw [evalLayer,coeffEval_functional]
  induction s with
  | nil => simp
  | cons q s ih =>
    have hq := hF q (List.mem_cons_self ..)
    have hs := evalLayer_integrable s F (fun p hp => hF p (List.mem_cons_of_mem _ hp))
    simp only [List.map_cons,List.sum_cons]
    rw [integral_add hq hs,ih (fun p hp => hF p (List.mem_cons_of_mem _ hp))]

omit [CompleteSpace E] in
theorem evalLayer_coeff_sub_eq {m : ℕ} (a b c : List (IntegratedWord m)) (F : Times m → OperatorWord → E)
    (h : ∀ u ∈ orthant m, coeffEval a u - coeffEval b u = coeffEval c u)
    (ha : ∀ q ∈ a, IntegrableOn (fun u => q.multiplier u • F u q.word) (orthant m))
    (hb : ∀ q ∈ b, IntegrableOn (fun u => q.multiplier u • F u q.word) (orthant m))
    (hc : ∀ q ∈ c, IntegrableOn (fun u => q.multiplier u • F u q.word) (orthant m)) :
    evalLayer a F - evalLayer b F = evalLayer c F := by
  rw [evalLayer_integral a F ha,evalLayer_integral b F hb,evalLayer_integral c F hc]
  have hi (s : List (IntegratedWord m)) (hs : ∀ q ∈ s, IntegrableOn (fun u => q.multiplier u • F u q.word) (orthant m)) :
      IntegrableOn (fun u => operatorFunctional (F u) (coeffEval s u)) (orthant m) := by
    simp_rw [coeffEval_functional]
    induction s with
    | nil => simp [IntegrableOn]
    | cons q s ih =>
      simp only [List.map_cons,List.sum_cons]
      exact (hs q (List.mem_cons_self ..)).add (ih (fun p hp => hs p (List.mem_cons_of_mem _ hp)))
  rw [← integral_sub (hi a ha) (hi b hb)]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (show MeasurableSet (orthant m) from by
    unfold orthant; have he : {u : Times m | ∀ i, 0 ≤ u i} = ⋂ i : Fin m, {u | 0 ≤ u i} := by ext u; simp
    rw [he]; exact MeasurableSet.iInter fun i => measurableSet_le measurable_const (measurable_pi_apply i))] with u hu
  rw [← map_sub,h u hu]

def evalAllLayers (s : RawSeries) (F : (m : ℕ) → Times m → OperatorWord → E) : E := ∑' m, evalLayer (s m) (F m)

omit [CompleteSpace E] in
theorem evalAllLayers_coeff_sub_eq (a b c : RawSeries) (F : (m : ℕ) → Times m → OperatorWord → E)
    (h : ∀ m u, u ∈ orthant m → coeffEval (a m) u - coeffEval (b m) u = coeffEval (c m) u)
    (ha : ∀ m q, q ∈ a m → IntegrableOn (fun u => q.multiplier u • F m u q.word) (orthant m))
    (hb : ∀ m q, q ∈ b m → IntegrableOn (fun u => q.multiplier u • F m u q.word) (orthant m))
    (hc : ∀ m q, q ∈ c m → IntegrableOn (fun u => q.multiplier u • F m u q.word) (orthant m))
    (hsA : Summable fun m => evalLayer (a m) (F m)) (hsB : Summable fun m => evalLayer (b m) (F m)) :
    evalAllLayers a F - evalAllLayers b F = evalAllLayers c F := by
  unfold evalAllLayers
  rw [← Summable.tsum_sub hsA hsB]
  congr 1; funext m
  exact evalLayer_coeff_sub_eq _ _ _ _ (h m) (ha m) (hb m) (hc m)


omit [CompleteSpace E] in
theorem evalAllLayers_coeff_eq (a b : RawSeries) (F : (m : ℕ) → Times m → OperatorWord → E)
    (h : ∀ m u, u ∈ orthant m → coeffEval (a m) u = coeffEval (b m) u)
    (ha : ∀ m q, q ∈ a m → IntegrableOn (fun u => q.multiplier u • F m u q.word) (orthant m))
    (hb : ∀ m q, q ∈ b m → IntegrableOn (fun u => q.multiplier u • F m u q.word) (orthant m)) : evalAllLayers a F = evalAllLayers b F := by
  unfold evalAllLayers
  congr 1; funext m
  rw [evalLayer_integral _ _ (ha m),evalLayer_integral _ _ (hb m)]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (show MeasurableSet (orthant m) from by
    unfold orthant; have he : {u : Times m | ∀ i, 0 ≤ u i} = ⋂ i : Fin m, {u | 0 ≤ u i} := by ext u; simp
    rw [he]; exact MeasurableSet.iInter fun i => measurableSet_le measurable_const (measurable_pi_apply i))] with u hu
  rw [h m u hu]

end IntegratedEvaluation

end Novikov.IntegratedWords
