module

public import Novikov.Transport
public import Novikov.PathSyntaxSides
public import Novikov.PathTraceFactorBounds
public import Novikov.PathDerivativeProductBound
public import Novikov.Curvature.KernelCoefficient
public import Novikov.Curvature.BetaBound
public import Novikov.Curvature.ScoreBetaEstimate
public import Novikov.Curvature.ConnectionContinuity
public import Novikov.WeightedBetaAux

@[expose] public section

open MeasureTheory Set Filter Finset Novikov.PathCalculus
open scoped BigOperators NNReal Topology ContDiff

namespace Novikov

noncomputable section

namespace PathCalculus

variable {G : Type*}

def SingleLetter.timeException : SingleLetter G → ℕ
  | .interval .K _ | .interval .L _ => 1
  | _ => 0

def timeExceptions (l : List (SingleLetter G)) : ℕ := (l.map SingleLetter.timeException).sum

theorem degreeChange_eq_weight (l : List (SingleLetter G)) :
    degreeChange l=(traceFactorWeight l:ℤ)-(intervalNumber l:ℤ)+timeExceptions l := by
  induction l with
  | nil => simp [degreeChange,traceFactorWeight,intervalNumber,timeExceptions]
  | cons a l ih =>
    cases a with
    | translate g => simpa [degreeChange,traceFactorWeight,timeExceptions,intervalNumber,SingleLetter.factorDegree,
        SingleLetter.degreeChange,SingleLetter.timeException] using ih
    | curvature =>
      simp [degreeChange,traceFactorWeight,timeExceptions,intervalNumber,SingleLetter.factorDegree,
        SingleLetter.degreeChange,SingleLetter.timeException] at *
      omega
    | interval k u =>
      cases k <;>
        simp [degreeChange,traceFactorWeight,timeExceptions,intervalNumber,SingleLetter.factorDegree,
          SingleLetter.degreeChange,SingleLetter.timeException] at * <;> omega

theorem timeExceptions_le_intervals (l : List (SingleLetter G)) : timeExceptions l ≤ intervalNumber l := by
  induction l with
  | nil => simp [timeExceptions,intervalNumber]
  | cons a l ih =>
    cases a with
    | translate g | curvature => simpa [timeExceptions,intervalNumber,SingleLetter.timeException] using ih
    | interval k u => cases k <;> simp [timeExceptions,intervalNumber,SingleLetter.timeException] at * <;> omega

variable [Group G]

theorem SmoothedWord.rowCoefficient_degreecount (w : SmoothedWord G) (C : ChartConnection G)
    (i : RowIndex G) (J : w.Monomial) (hw : w.valid) (h : w.rowCoefficient C i J ≠ 0) :
    traceFactorWeight w.letters+w.outer+J.card+timeExceptions w.letters =
      intervalNumber w.letters+i.monomial.card := by
  have he := w.rowCoefficient_degree C i J hw h
  rw [degreeChange_eq_weight] at he
  omega

open IntegratedWords ScalarStep

theorem kernelSides_degreecount {m c : ℕ} (q : IntegratedWord m) (u : Times m) (g : Fin (m+1) → G)
    (hu : u ∈ orthant m) (ht : ∀ s,2 ≤ IntegratedWords.sideTime q s u) (hsyntax : SyntaxBound c q.word)
    (C : ChartConnection G) (i₁ i₂ : RowIndex G)
    (J₁ : (kernelSide q u g hu ht .x).Monomial) (J₂ : (kernelSide q u g hu ht .y).Monomial)
    (h₁ : (kernelSide q u g hu ht .x).valid) (h₂ : (kernelSide q u g hu ht .y).valid)
    (hn₁ : (kernelSide q u g hu ht .x).rowCoefficient C i₁ J₁ ≠ 0)
    (hn₂ : (kernelSide q u g hu ht .y).rowCoefficient C i₂ J₂ ≠ 0) :
    let w₁ := kernelSide q u g hu ht .x
    let w₂ := kernelSide q u g hu ht .y
    let k := traceFactorWeight w₁.letters+w₁.outer+traceFactorWeight w₂.letters+w₂.outer
    let mKL := timeExceptions w₁.letters+timeExceptions w₂.letters
    k ≤ m+c ∧ k + J₁.card + J₂.card + mKL = m + i₁.monomial.card + i₂.monomial.card := by
  dsimp only
  have he₁ := (kernelSide q u g hu ht .x).rowCoefficient_degreecount C i₁ J₁ h₁ hn₁
  have he₂ := (kernelSide q u g hu ht .y).rowCoefficient_degreecount C i₂ J₂ h₂ hn₂
  have hs := expandedWord_syntax q u g hsyntax
  dsimp only at hs
  change intervalNumber (kernelSide q u g hu ht .x).letters+intervalNumber (kernelSide q u g hu ht .y).letters=m ∧ traceFactorWeight (kernelSide q u g hu ht .x).letters+traceFactorWeight (kernelSide q u g hu ht .y).letters+
      (kernelSide q u g hu ht .x).outer+(kernelSide q u g hu ht .y).outer ≤ m+c ∧ _ at hs
  omega


omit [Group G] in
theorem timeExceptions_reverse (l : List (SingleLetter G)) : timeExceptions l.reverse=timeExceptions l := by simp [timeExceptions,List.map_reverse]

theorem side_timeExceptions (w : List (ExpandedOperator G)) :
    timeExceptions (letters (program .x w))+timeExceptions (letters (program .y w))+
      outer (program .x w)+outer (program .y w)=timedExceptions (w.filterMap ExpandedOperator.timed) := by
  simp only [program,ite_true,show Side.y ≠ Side.x by decide,ite_false,List.map_reverse,letters_reverse,
    outer_reverse,timeExceptions_reverse]
  induction w with
  | nil => rfl
  | cons a w ih =>
    cases a with
    | translation g => simpa [ExpandedOperator.stepFor,ExpandedOperator.timed,List.filterMap_cons,letters,outer,timeExceptions,SingleLetter.timeException] using ih
    | letter a =>
      cases a with
      | interval k t u => cases k <;> cases t <;> simp [ExpandedOperator.stepFor,TimedOperator.onSide,TimedOperator.side,TimedOperator.odd,
          ExpandedOperator.timed,letters,outer,timeExceptions,SingleLetter.timeException,timedExceptions,Atom.kind,OperatorKind.exceptional] at * <;> omega
      | differential t | curvature t => cases t <;> simp [ExpandedOperator.stepFor,TimedOperator.onSide,TimedOperator.side,TimedOperator.odd,
          ExpandedOperator.timed,letters,outer,timeExceptions,SingleLetter.timeException,timedExceptions,Atom.kind,OperatorKind.exceptional] at * <;> omega

theorem kernelSides_timeExceptions_le {m c : ℕ} (q : IntegratedWord m) (u : Times m) (g : Fin (m+1) → G)
    (hu : u ∈ orthant m) (ht : ∀ s,2 ≤ IntegratedWords.sideTime q s u) (hsyntax : SyntaxBound c q.word) :
    timeExceptions (kernelSide q u g hu ht .x).letters+timeExceptions (kernelSide q u g hu ht .y).letters ≤ c := by
  have he := side_timeExceptions (expandWord (timeAssignment q.word u) g)
  rw [expandWord_timed,timeAssignment,timedExceptions_timeAssignmentAux] at he
  change timeExceptions (kernelSide q u g hu ht .x).letters+timeExceptions (kernelSide q u g hu ht .y).letters+
    (kernelSide q u g hu ht .x).outer+(kernelSide q u g hu ht .y).outer=wordExceptions q.word at he
  have hh := hsyntax.1
  omega

omit [Group G] in
theorem degreecount_weight_cancel {k m mKL I₁ I₂ J₁ J₂ : ℕ} (hm : mKL ≤ m)
    (h : k+J₁+J₂+mKL=m+I₁+I₂) (W : ℝ) (hW : 0<W) :
    W^k*W^(J₁+J₂)/W^(I₁+I₂)=W^(m-mKL) := by
  apply (div_eq_iff (pow_ne_zero _ hW.ne')).mpr
  rw [←pow_add,←pow_add]
  congr 1
  omega

end PathCalculus


open Gr

theorem curvature_scale_le {ζ n ε C : ℝ} (hn : 0<n) (hζ : 0 ≤ ζ) (hC : 0 ≤ C*ε)
    (h : C*ε ≤ ζ) (k : ℕ) :
    (C*ε*n^(3/4:ℝ)*(k:ℝ)^(1/4:ℝ))^k ≤ coefficientPower ζ n k := by
  have hkn : 0 ≤ (k:ℝ)/n := by positivity
  have he : n^(3/4:ℝ)*(k:ℝ)^(1/4:ℝ)=n*((k:ℝ)/n)^(1/4:ℝ) := by
    rw [Real.div_rpow (by positivity : 0 ≤ (k:ℝ)) hn.le]
    have hd : n^(1/4:ℝ) ≠ 0 := (Real.rpow_pos_of_pos hn _).ne'
    have hpow : n^(3/4:ℝ)*n^(1/4:ℝ)=n := by rw [←Real.rpow_add hn]; norm_num
    field_simp
    calc _ = (n^(3/4:ℝ)*n^(1/4:ℝ))*(k:ℝ)^(1/4:ℝ) := by ring
      _ = _ := by rw [hpow]; ring
  rw [mul_assoc (C*ε),he]
  have hbase : C*ε*(n*((k:ℝ)/n)^(1/4:ℝ)) ≤ ζ*n*(1+(k:ℝ)/n)^(1/4:ℝ) := by
    rw [←mul_assoc]
    exact mul_le_mul (mul_le_mul_of_nonneg_right h hn.le)
      (Real.rpow_le_rpow hkn (by linarith) (by norm_num)) (by positivity) (by positivity)
  refine (pow_le_pow_left₀ (by positivity) hbase k).trans_eq ?_
  unfold coefficientPower
  rw [mul_pow]
  congr 1
  rw [←Real.rpow_natCast,←Real.rpow_mul (by positivity)]
  congr 1
  ring

theorem abs_oneForm_list_le (l : List ((ℤ → ℝ)×ℝ)) (I : Finset ℤ) (hI : I.card=l.length)
    (h : ∀ a ∈ l,0 ≤ a.2 ∧ ∑ i ∈ I,(a.1 i)^2 ≤ a.2^2) :
    |(l.map fun a=>Gr.oneForm a.1).prod I| ≤ (l.map Prod.snd).prod := by
  rw [←List.ofFn_getElem_eq_map l (fun a=>Gr.oneForm a.1),←List.ofFn_getElem_eq_map l Prod.snd,List.prod_ofFn]
  exact abs_prod_oneForm_le (fun a=>l[a.val].1) I hI (fun a=>l[a.val].2)
    (fun a=>(h _ (List.getElem_mem _)).1) (fun a=>(h _ (List.getElem_mem _)).2)

theorem coordinateOneForm_square_le (I : Finset ℤ) (j : ℤ) :
    ∑ i ∈ I,(if i=j then (1:ℝ) else 0)^2 ≤ 1 := by
  simp only [ite_pow,one_pow,zero_pow (by decide : (2:ℕ) ≠ 0)]
  rw [Finset.sum_ite_eq']
  split_ifs <;> norm_num

theorem abs_coordinate_oneForm_prod (I : Finset ℤ) {d : ℕ}
    (t : Fin d → ℤ) (β : Fin d → ℤ → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hI : I.card=2*d) (hβ : ∀ a i,i ∈ I → |β a i| ≤ B) :
    |(List.ofFn fun a=>Gr.dv (A:=ℝ) (t a)*Gr.oneForm (β a)).prod I| ≤ (B*Real.sqrt (2*d:ℝ))^d := by
  let l : List ((ℤ → ℝ)×ℝ) := (List.ofFn fun a : Fin d=>
    [((fun i=>if i=t a then 1 else 0),1),(β a,B*Real.sqrt (2*d:ℝ))]).flatten
  have hl : l.length=2*d := by
    unfold l
    rw [List.length_flatten,List.map_ofFn,List.sum_ofFn]
    simp [Nat.mul_comm]
  have hrow : ∀ a ∈ l,0 ≤ a.2 ∧ ∑ i ∈ I,(a.1 i)^2 ≤ a.2^2 := by
    intro a ha
    obtain ⟨w,hw,ha⟩ := List.mem_flatten.mp ha
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hw
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl
    · exact ⟨by norm_num,by simpa using coordinateOneForm_square_le I (t j)⟩
    · refine ⟨by positivity,?_⟩
      calc _ ≤ ∑ i ∈ I,B^2 := Finset.sum_le_sum fun i hi=>by rw [←sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hβ j i hi) _
        _ = _ := by rw [Finset.sum_const,hI,nsmul_eq_mul,mul_pow,Real.sq_sqrt (by positivity)]; push_cast; ring
  have h := abs_oneForm_list_le l I (hI.trans hl.symm) hrow
  have hf : ∀ j,Gr.oneForm (fun i=>if i=t j then (1:ℝ) else 0)=Gr.dv (A:=ℝ) (t j) := by
    intro j
    ext J
    by_cases hj : J.card=1
    · obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp hj
      simp [Gr.dv_apply]
    · rw [Gr.oneForm_of_card_ne _ hj]
      simp [Gr.dv_apply,show J ≠ {t j} from fun e=>hj (by simp [e])]
  unfold l at h
  simp only [List.map_flatten,List.prod_flatten,List.map_ofFn,Function.comp_def,List.map_cons,List.map_nil,List.prod_cons,
    List.prod_nil,mul_one,one_mul,hf,List.prod_ofFn,Finset.prod_const,Finset.card_univ,Fintype.card_fin] at h
  simpa only [List.prod_ofFn] using h

theorem pow_div_sqrt_le_exp (d : ℕ) (A : ℝ) (hA : 0 ≤ A) :
    (A/Real.sqrt d)^d ≤ Real.exp (A^2/2) := by
  by_cases hd : d=0
  · simp [hd,Real.one_le_exp_iff.mpr (by positivity : 0 ≤ A^2/2)]
  have hd' : 0<(d:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hd
  have hs : 0<Real.sqrt d := Real.sqrt_pos_of_pos hd'
  have hsq : (A/Real.sqrt d)^2=A^2/d := by rw [div_pow,Real.sq_sqrt hd'.le]
  have hx : A^2/d ≤ Real.exp (A^2/d-1) := by linarith [Real.add_one_le_exp (A^2/d-1)]
  have h := Real.rpow_le_rpow (by positivity : 0 ≤ A^2/d) hx (by positivity : 0 ≤ (d:ℝ)/2)
  have hpow : ((A/Real.sqrt d)^2)^((d:ℝ)/2)=(A/Real.sqrt d)^d := by
    rw [←Real.rpow_natCast (A/Real.sqrt d) 2,←Real.rpow_mul (by positivity)]
    norm_num
    rw [show (2:ℝ)*(d/2)=d by ring,Real.rpow_natCast]
  rw [←Real.exp_mul] at h
  rw [←hpow,hsq]
  refine h.trans (Real.exp_le_exp.mpr ?_)
  have he : (A^2/d-1)*((d:ℝ)/2)=A^2/2-d/2 := by field_simp
  rw [he]
  linarith


theorem timedBeta_scale {ζ n B : ℝ} (_hζ : 0 ≤ ζ) (hn : 0<n) (hB : 0 ≤ B)
    (hsmall : B ≤ ζ^2*n*Real.sqrt n) (d : ℕ) :
    (B*Real.sqrt (2*d:ℝ))^d ≤ coefficientPower ζ n (2*d) := by
  have hs : Real.sqrt n*Real.sqrt (2*d:ℝ) ≤ n*Real.sqrt (1+(2*d:ℝ)/n) := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow,mul_pow,Real.sq_sqrt hn.le,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
    field_simp
    nlinarith [sq_nonneg n]
  have he : B*Real.sqrt (2*d:ℝ) ≤ (ζ*n)^2*Real.sqrt (1+(2*d:ℝ)/n) := by
    calc _ ≤ ζ^2*n*Real.sqrt n*Real.sqrt (2*d:ℝ) := mul_le_mul_of_nonneg_right hsmall (Real.sqrt_nonneg _)
      _ = ζ^2*n*(Real.sqrt n*Real.sqrt (2*d:ℝ)) := by ring
      _ ≤ ζ^2*n*(n*Real.sqrt (1+(2*d:ℝ)/n)) := mul_le_mul_of_nonneg_left hs (by positivity)
      _ = _ := by ring
  refine (pow_le_pow_left₀ (by positivity) he d).trans_eq ?_
  unfold coefficientPower
  rw [mul_pow,pow_mul,Real.sqrt_eq_rpow,←Real.rpow_mul_natCast (by positivity)]
  congr 1
  push_cast
  congr 1
  ring

theorem integratedBeta_scale {ζ n B T : ℝ} (hζ : 0<ζ) (hn : 0<n) (hB : 0 ≤ B) (hT : 0 ≤ T)
    (d : ℕ) : (B*T/Real.sqrt d)^d ≤ Real.exp ((B*T/(ζ*n))^2/2)*coefficientPower ζ n d := by
  let A := B*T/(ζ*n)
  have hA : 0 ≤ A := by unfold A; positivity
  have he : B*T/Real.sqrt d=(ζ*n)*(A/Real.sqrt d) := by
    unfold A
    rw [←mul_div_assoc,show ζ*n*(B*T/(ζ*n))=B*T by field_simp]
  rw [he,mul_pow]
  have hb := pow_div_sqrt_le_exp d A hA
  have hc : (ζ*n)^d ≤ coefficientPower ζ n d := by
    unfold coefficientPower
    apply le_mul_of_one_le_right (by positivity)
    exact Real.one_le_rpow (by linarith [div_nonneg (Nat.cast_nonneg d) hn.le]) (by positivity)
  calc _ ≤ (ζ*n)^d*Real.exp (A^2/2) := mul_le_mul_of_nonneg_left hb (by positivity)
    _ ≤ coefficientPower ζ n d*Real.exp (A^2/2) := mul_le_mul_of_nonneg_right hc (Real.exp_nonneg _)
    _ = _ := by unfold A; ring


variable {G : Type*} [Group G] [DecidableEq G] [PseudoMetricSpace G]

def CurvatureParameters.absoluteOmega (p : CurvatureParameters G) {d : ℕ} (b : Fin (d+1) → G)
    (v : Fin d → ℝ) (τ : Set.Icc (0:ℝ) 1) (s : ℝ) : Gr ℝ :=
  Gr.d ((p.connection τ).form d b) (fun i=>cutCoordinates v i-s)

def CurvatureParameters.absoluteBeta (p : CurvatureParameters G) {d : ℕ} (b : Fin (d+1) → G)
    (v : Fin d → ℝ) (τ : Set.Icc (0:ℝ) 1) (s : ℝ) (i : ℤ) : ℝ :=
  -(Gr.interior (chartAxes d) (p.absoluteOmega b v τ s)) {i}

def CurvatureParameters.absoluteIntegratedBeta (p : CurvatureParameters G) {d : ℕ}
    (b : Fin (d+1) → G) (v : Fin d → ℝ) (τ : Set.Icc (0:ℝ) 1) (a c : ℝ) : Gr ℝ :=
  Gr.oneForm fun i=>∫ s in a..c,p.absoluteBeta b v τ s i

theorem CurvatureParameters.absoluteOmega_degree (p : CurvatureParameters G) {d : ℕ}
    (b : Fin (d+1) → G) (v : Fin d → ℝ) (τ : Set.Icc (0:ℝ) 1) (s : ℝ) :
    Novikov.FormDegree (p.absoluteOmega b v τ s) 2 := by
  intro I hI
  have h := PathCalculus.FormDegree.d (fun w=>PathCalculus.FormDegree.oneForm ((p.connection τ).coeff d b w))
    (fun i=>cutCoordinates v i-s)
  apply h I
  exact_mod_cast hI

theorem formDegree_dv (t : ℤ) : Novikov.FormDegree (Gr.dv (A:=ℝ) t) 1 := by
  intro I hI
  simp [Gr.dv_apply,show I ≠ {t} from fun e=>hI (by simp [e])]

theorem weightedCoefficient_absolute (p : CurvatureParameters G) {d a b c : ℕ}
    (labels : Fin (d+1) → G) (v : Fin d → ℝ) (τ : Set.Icc (0:ℝ) 1)
    (sΩ : Fin a → ℝ) (sβ : Fin b → ℝ) (tβ : Fin b → ℤ) (l r : Fin c → ℝ)
    (hl : ∀ j,l j ≤ r j) (Tstar : ℝ) (hT : 0 ≤ Tstar) (htime : ∑ j,(r j-l j) ≤ Tstar)
    (I : Finset ℤ) (hI : I.card=2*a+2*b+c) (ell : ℤ → ℝ) (hell : ∀ i ∈ I,1 ≤ ell i)
    (ζ B : ℝ) (hζ : 0<ζ) (hB : 0 ≤ B) (hsmall : B ≤ ζ^2*p.n*Real.sqrt p.n)
    (hΩ : ∀ J⊆I, J.card=2*a → |(List.ofFn fun j=>p.absoluteOmega labels v τ (sΩ j)).prod J| ≤ coefficientPower ζ p.n J.card*∏ i ∈ J,ell i)
    (hβ : ∀ i ∈ I,∀ s,|p.absoluteBeta labels v τ s i| ≤ B) :
    |((List.ofFn fun j=>p.absoluteOmega labels v τ (sΩ j)).prod*
      (List.ofFn fun j=>Gr.dv (A:=ℝ) (tβ j)*Gr.oneForm (p.absoluteBeta labels v τ (sβ j))).prod*
      (List.ofFn fun j=>p.absoluteIntegratedBeta labels v τ (l j) (r j)).prod : Gr ℝ) I| ≤ (4:ℝ)^I.card*Real.exp ((B*Tstar/(ζ*p.n))^2/2)*coefficientPower ζ p.n I.card*∏ i ∈ I,ell i := by
  have hn := p.n_pos
  let F := (List.ofFn fun j=>p.absoluteOmega labels v τ (sΩ j)).prod
  let T := (List.ofFn fun j=>Gr.dv (A:=ℝ) (tβ j)*Gr.oneForm (p.absoluteBeta labels v τ (sβ j))).prod
  let U := (List.ofFn fun j=>p.absoluteIntegratedBeta labels v τ (l j) (r j)).prod
  have hFdegree : Novikov.FormDegree F (2*a) := by
    unfold F
    simpa only [List.length_ofFn] using formDegree_product (List.ofFn fun j=>p.absoluteOmega labels v τ (sΩ j)) 2
      (fun x hx=>by obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hx; exact p.absoluteOmega_degree labels v τ (sΩ j))
  have hTdegree : Novikov.FormDegree T (2*b) := by
    unfold T
    simpa only [List.length_ofFn] using formDegree_product (List.ofFn fun j=>Gr.dv (A:=ℝ) (tβ j)*Gr.oneForm (p.absoluteBeta labels v τ (sβ j))) 2
      (fun x hx=>by obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hx; exact formDegree_mul (formDegree_dv _) (formDegree_oneForm _))
  have hUdegree : Novikov.FormDegree U c := by
    unfold U
    simpa only [List.length_ofFn,one_mul] using formDegree_product (List.ofFn fun j=>p.absoluteIntegratedBeta labels v τ (l j) (r j)) 1
      (fun x hx=>by obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hx; exact formDegree_oneForm _)
  have hF (J : Finset ℤ) (hJ : J⊆I) (hcard : J.card=2*a) :
    |F J| ≤ coefficientPower ζ p.n (2*a)*∏ i ∈ J,ell i := by simpa only [hcard] using hΩ J hJ hcard
  have hT' (J : Finset ℤ) (hJ : J⊆I) (hcard : J.card=2*b) :
    |T J| ≤ coefficientPower ζ p.n (2*b)*∏ i ∈ J,ell i := by
    have h := abs_coordinate_oneForm_prod J tβ (fun j=>p.absoluteBeta labels v τ (sβ j)) B hB hcard
      (fun j i hi=>hβ i (hJ hi) (sβ j))
    exact h.trans ((timedBeta_scale hζ.le p.n_pos hB hsmall b).trans
      (le_mul_of_one_le_right (by unfold coefficientPower; positivity) (Finset.one_le_prod₀ fun i hi=>hell i (hJ hi))))
  have hU (J : Finset ℤ) (hJ : J⊆I) (hcard : J.card=c) :
    |U J| ≤ Real.exp ((B*Tstar/(ζ*p.n))^2/2)*coefficientPower ζ p.n c*∏ i ∈ J,ell i := by
    have h : |U J| ≤ (B*Tstar/Real.sqrt c)^c := by
      by_cases hc : c=0
      · have he : J=∅ := Finset.card_eq_zero.mp (hcard.trans hc)
        simp [U,he,hc,Gr.one_apply]
      · exact integratedBetaExterior (Nat.pos_of_ne_zero hc) J hcard
          (fun j i=>∫ s in l j..r j,p.absoluteBeta labels v τ s i) (fun j=>r j-l j)
          (fun j=>sub_nonneg.mpr (hl j)) B Tstar hB htime
          (fun j i hi=>betaIntegratedBound _ B (hβ i (hJ hi)) _ _ (hl j))
    exact h.trans ((integratedBeta_scale hζ p.n_pos hB hT c).trans (le_mul_of_one_le_right
      (by unfold coefficientPower; positivity) (Finset.one_le_prod₀ fun i hi=>hell i (hJ hi))))
  exact threeForm_coefficient_bound F T U _ _ _ hFdegree hTdegree hUdegree I hI ell
    (fun i hi=>(hell i hi).trans' zero_le_one) ζ p.n _ hζ.le p.n_pos (Real.exp_nonneg _) hF hT' hU


theorem timedBeta_eventually_small (C ζ : ℝ) (hζ : 0<ζ) :
    ∀ᶠ n : ℕ in atTop, C*(n:ℝ)^(9/8:ℝ) ≤ ζ^2*n*Real.sqrt n := by
  have hh := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<3/8)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hh.eventually_ge_atTop (C/ζ^2),eventually_ge_atTop 1] with n hn hpos
  have hn' : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hC : C ≤ ζ^2*(n:ℝ)^(3/8:ℝ) := by
    have h := (div_le_iff₀ (sq_pos_of_pos hζ)).mp hn
    simpa only [Function.comp_apply,mul_comm] using h
  calc _ ≤ (ζ^2*(n:ℝ)^(3/8:ℝ))*(n:ℝ)^(9/8:ℝ) := mul_le_mul_of_nonneg_right hC (by positivity)
    _ = ζ^2*(n:ℝ)^(3/2:ℝ) := by rw [mul_assoc,←Real.rpow_add hn']; norm_num
    _ = _ := by
      have he : (n:ℝ)*n^(1/2:ℝ)=n^(3/2:ℝ) := by
        calc _ = (n:ℝ)^(1:ℝ)*(n:ℝ)^(1/2:ℝ) := by rw [Real.rpow_one]
          _ = _ := by rw [←Real.rpow_add hn']; norm_num
      rw [Real.sqrt_eq_rpow,mul_assoc,he]

theorem integratedBetaExponent_eq (C T ζ n : ℝ) (hζ : 0<ζ) (hn : 0<n) :
    ((C*n^(9/8:ℝ)*T/(ζ*n))^2/2)=((C*T/ζ)^2/2)*n^(1/4:ℝ) := by
  have he : n^(9/8:ℝ)=n*n^(1/8:ℝ) := by
    symm
    calc _ = n^(1:ℝ)*n^(1/8:ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [←Real.rpow_add hn]; norm_num
  rw [he,show C*(n*n^(1/8:ℝ))*T/(ζ*n)=(C*T/ζ)*n^(1/8:ℝ) by field_simp]
  rw [mul_pow,←Real.rpow_mul_natCast hn.le]
  norm_num
  ring

theorem scoreConnection_weightedCoefficient_absolute_limit {H A : Type*} [Group H] [Fintype A]
    [DecidableEq H] [MeasurableSpace H] [MeasurableSingletonClass H]
    (P : Group.Generators H A) (cG : ℝ)
    (hrow : ∀ r : ℝ,1 ≤ r → ∀ (S : Finset H) (j : S),letI := P.normedGroup;
      ∑ i : S,scoreKernel r i j ≤ Real.exp (cG*r))
    (η : ℝ) (hη0 : 0<η) (hη1 : η ≤ 1/1000) (ζ : ℝ) (hζ : 0<ζ) (Tstar : ℝ) (hT : 0 ≤ Tstar) :
    ∀ᶠ L : ℕ in atTop, ∃ D : ℝ,0 ≤ D ∧ ∀ᶠ n : ℕ in atTop,
      ∃ hL : (1:ℝ) ≤ L,∃ hn : (0:ℝ)<n,∃ J : ℕ,∃ hJ : dyadicRadius L n J ≤ 1/32,
      0<J ∧ (1/64:ℝ)<dyadicRadius L n J ∧ 1/32<dyadicRadius L n (J+1) ∧ letI := P.normedGroup
      let p := CurvatureParameters.ofScore P cG L n hL hn η hη0 hη1 J hJ
      ∀ {d a b c : ℕ} (labels : Fin (d+1) → H) (v : Fin d → ℝ), Monotone v → ∀ (τ : Set.Icc (0:ℝ) 1) (sΩ : Fin a → ℝ) (sβ : Fin b → ℝ) (tβ : Fin b → ℤ)
      (l r : Fin c → ℝ), (∀ j,l j ≤ r j) → (∑ j,(r j-l j) ≤ Tstar) → ∀ (I : Finset ℤ) (idx : ℤ → Fin d), (∀ i ∈ I,((idx i).val:ℤ)=i) → I.card=2*a+2*b+c → |((List.ofFn fun j=>p.absoluteOmega labels v τ (sΩ j)).prod*
        (List.ofFn fun j=>Gr.dv (A:=ℝ) (tβ j)*Gr.oneForm (p.absoluteBeta labels v τ (sβ j))).prod*
        (List.ofFn fun j=>p.absoluteIntegratedBeta labels v τ (l j) (r j)).prod : Gr ℝ) I| ≤ (4:ℝ)^I.card*Real.exp (D*(n:ℝ)^(1/4:ℝ))*coefficientPower ζ n I.card*
          ∏ i ∈ I,(1+dist (labels (idx i).castSucc) (labels (idx i).succ)) := by
  obtain ⟨Cext,hCext,hExt⟩ := scoreConnection_curvatureExteriorLimit_fixed P cG hrow
  let ε := ζ/(Cext+1)
  have hε : 0<ε := by unfold ε; positivity
  have hext : Cext*ε ≤ ζ := by unfold ε; rw [←mul_div_assoc,div_le_iff₀ (by positivity)]; nlinarith
  filter_upwards [hExt η hη0 hη1 ε hε,eventually_ge_atTop 1] with L hL hL1
  have hL' : (1:ℝ) ≤ L := by exact_mod_cast hL1
  obtain ⟨Cβ,hCβ,hBeta⟩ := scoreConnection_curvatureBetaBound_fixed P cG L hL' η hη0 hη1
    (hrow _ (by nlinarith))
  let D := (Cβ*Tstar/ζ)^2/2
  refine ⟨D,by unfold D; positivity,?_⟩
  filter_upwards [hL,timedBeta_eventually_small Cβ ζ hζ,eventually_ge_atTop (64*L)] with n hn hsmall hn64
  obtain ⟨hL'',hn',J,hJ,hJ0,hCurv⟩ := hn
  have hJpos : 0<J := by
    by_contra! h
    have hz : J=0 := by omega
    have hstart : dyadicRadius L n 0 ≤ 1/64 := by
      unfold dyadicRadius
      norm_num
      rw [div_le_iff₀ hn']
      have := (show 64*(L:ℝ) ≤ n by exact_mod_cast hn64)
      linarith
    rw [hz] at hJ0
    linarith
  have hJmax : 1/32<dyadicRadius L n (J+1) := by rw [dyadicRadius_succ]; linarith
  refine ⟨hL'',hn',J,hJ,hJpos,hJ0,hJmax,?_⟩
  let := P.normedGroup
  let p := CurvatureParameters.ofScore P cG L n hL'' hn' η hη0 hη1 J hJ
  dsimp only
  intro d a b c labels v hv τ sΩ sβ tβ l r hl htime I idx hidx hI
  let ell := fun i=>1+dist (labels (idx i).castSucc) (labels (idx i).succ)
  let B := Cβ*(n:ℝ)^(9/8:ℝ)
  have hB : 0 ≤ B := by unfold B; positivity
  have hβ' (i : ℤ) (hi : i ∈ I) (s : ℝ) : |p.absoluteBeta labels v τ s i| ≤ B := by
    have h := (hBeta n hn' J hJ hJ0.le labels v hv τ (idx i)).1 s
    rw [hidx i hi] at h
    exact h
  have hΩ' (K : Finset ℤ) (hK : K⊆I) (hc : K.card=2*a) :
    |(List.ofFn fun j=>p.absoluteOmega labels v τ (sΩ j)).prod K| ≤ coefficientPower ζ n K.card*∏ i ∈ K,ell i := by
    have h := hCurv labels v hv τ idx K hc (fun i hi=>hidx i (hK hi)) sΩ
    exact h.trans (mul_le_mul_of_nonneg_right (curvature_scale_le hn' hζ.le (by positivity) hext _) (Finset.prod_nonneg fun i _=>by positivity))
  have h := weightedCoefficient_absolute p labels v τ sΩ sβ tβ l r hl Tstar hT htime I hI ell
    (fun i _=>by unfold ell; linarith [dist_nonneg (x:=labels (idx i).castSucc) (y:=labels (idx i).succ)]) ζ B hζ hB hsmall hΩ' hβ'
  unfold B at h
  dsimp only [p,CurvatureParameters.ofScore] at h
  rw [integratedBetaExponent_eq Cβ Tstar ζ n hζ hn'] at h
  exact h


namespace CurvatureParameters

omit [Group G] in
theorem coeff_snoc_far (p : CurvatureParameters G) {d : ℕ} (b : Fin (d+1) → G)
    (g : G) (w : ℤ → ℝ) (τ : ℝ) (ha : -(1/8:ℝ)<w d) :
    p.coeff τ (d+1) (Fin.snoc b g) w=p.coeff τ d b w := by
  funext i
  have he : (fun k : Fin (d+1)=>w (k.val:ℤ))=Fin.snoc (α:=fun _=>ℝ) (fun k : Fin d=>w (k.val:ℤ)) (w d) := by
    funext k
    refine Fin.lastCases ?_ (fun j=>?_) k <;> simp
  by_cases hi : 0 ≤ i ∧ i<(d:ℤ)
  · let j : Fin d := ⟨i.toNat,by omega⟩
    have hj : (j.val:ℤ)=i := by dsimp [j]; omega
    rw [←hj]
    change p.coeff τ (d+1) (Fin.snoc b g) w (j.castSucc.val:ℤ)=p.coeff τ d b w (j.val:ℤ)
    rw [p.coeff_axis (Fin.snoc b g) τ w j.castSucc,p.coeff_axis b τ w j,he]
    exact p.theta_snoc_far b _ g _ τ ha.le j
  · by_cases hj : i=d
    · subst i
      rw [show (d:ℤ)=((Fin.last d).val:ℤ) from rfl,p.coeff_axis,he,p.theta_snoc_far_last b _ g _ τ ha]
      unfold coeff
      rw [dite_eq_right (by simp)]
    · unfold coeff
      rw [dite_eq_right (show ¬(0 ≤ i ∧ i<((d+1:ℕ):ℤ)) by omega),dite_eq_right hi]

theorem form_snoc_far (p : CurvatureParameters G) {d : ℕ} (b : Fin (d+1) → G)
    (g : G) (w : ℤ → ℝ) (τ : Set.Icc (0:ℝ) 1) (ha : -(1/8:ℝ)<w d) :
    (p.connection τ).form (d+1) (Fin.snoc b g) w=(p.connection τ).form d b w :=
  congrArg Gr.oneForm (p.coeff_snoc_far b g w τ ha)

theorem curvature_snoc_far (p : CurvatureParameters G) {d : ℕ} (b : Fin (d+1) → G)
    (g : G) (w : ℤ → ℝ) (τ : Set.Icc (0:ℝ) 1) (ha : -(1/8:ℝ)<w d) :
    Gr.d ((p.connection τ).form (d+1) (Fin.snoc b g)) w=Gr.d ((p.connection τ).form d b) w := by
  ext I
  simp only [Gr.d_apply]
  refine Finset.sum_congr rfl fun j _=>?_
  unfold Gr.pd
  have he : (fun q=> (p.connection τ).form (d+1) (Fin.snoc b g) (Function.update w j q) (I.erase j))=ᶠ[𝓝 (w j)]
      fun q=>(p.connection τ).form d b (Function.update w j q) (I.erase j) := by
    by_cases hj : j=d
    · subst j
      filter_upwards [Ioi_mem_nhds ha] with q hq
      have hq' : -(1/8:ℝ)<Function.update w (d:ℤ) q (d:ℤ) := by rw [Function.update_self]; exact hq
      rw [p.form_snoc_far b g _ τ hq']
    · exact Eventually.of_forall fun q=>congrArg (fun f : Gr ℝ=>f (I.erase j))
        (p.form_snoc_far b g _ τ (by rwa [Function.update_of_ne (Ne.symm hj)]))
  rw [he.deriv_eq]

theorem absoluteOmega_snoc_future (p : CurvatureParameters G) {d : ℕ} (b : Fin (d+1) → G)
    (v : Fin d → ℝ) (g : G) (a s : ℝ) (τ : Set.Icc (0:ℝ) 1) (ha : s ≤ a) :
    p.absoluteOmega (Fin.snoc b g) (Fin.snoc v a) τ s=p.absoluteOmega b v τ s := by
  unfold absoluteOmega
  let w := fun i=>cutCoordinates (Fin.snoc v a) i-s
  have hw : -(1/8:ℝ)<w d := by
    have h := cutCoordinates_axis (Fin.snoc v a) (Fin.last d)
    simp only [Fin.val_last,Fin.snoc_last] at h
    unfold w
    rw [h]
    linarith
  rw [p.curvature_snoc_far b g w τ hw]
  apply chartFiniteDependence_d (p.connection_finiteDependence τ)
  intro i hi
  have hi' := Finset.mem_Ico.mp hi
  let j : Fin d := ⟨i.toNat,by omega⟩
  have hj : (j.val:ℤ)=i := by dsimp [j]; omega
  rw [←hj]
  unfold w
  rw [show (j.val:ℤ)=(j.castSucc.val:ℤ) from rfl,cutCoordinates_axis,Fin.snoc_castSucc,show (j.castSucc.val:ℤ)=(j.val:ℤ) from rfl,cutCoordinates_axis]

theorem absoluteBeta_snoc_future (p : CurvatureParameters G) {d : ℕ} (b : Fin (d+1) → G)
    (v : Fin d → ℝ) (g : G) (a s : ℝ) (τ : Set.Icc (0:ℝ) 1) (ha : s ≤ a) (i : ℤ) :
    p.absoluteBeta (Fin.snoc b g) (Fin.snoc v a) τ s i=p.absoluteBeta b v τ s i := by
  unfold absoluteBeta
  have haxes : chartAxes (d+1)=insert (d:ℤ) (chartAxes d) := by ext i; simp [chartAxes]
  rw [p.absoluteOmega_snoc_future b v g a s τ ha,haxes]
  have hnot : (d:ℤ)∉chartAxes d := by simp [chartAxes]
  have hf : supportedOn (chartAxes d) (p.absoluteOmega b v τ s) :=
    fun I hI=>chartFiniteAxes_d (p.connection_finiteAxes τ) (p.connection_finiteDependence τ) _ _ _ I hI
  rw [Gr.interior_apply,Finset.sum_insert hnot,supportedOn_ins_outside hf hnot,zero_add,←Gr.interior_apply]

theorem absoluteOmega_translate (p : CurvatureParameters G)
    (hdist : ∀ g x y : G,dist (g*x) (g*y)=dist x y) {d : ℕ} (b : Fin (d+1) → G)
    (v : Fin d → ℝ) (g : G) (τ : Set.Icc (0:ℝ) 1) (s : ℝ) :
    p.absoluteOmega (fun i=>g*b i) v τ s=p.absoluteOmega b v τ s := by
  have he : (p.connection τ).form d (fun i=>g*b i)=(p.connection τ).form d b := by
    funext w
    unfold ChartConnection.form
    apply congrArg Gr.oneForm
    funext i
    change p.coeff τ d (fun k=>g*b k) w i=p.coeff τ d b w i
    unfold coeff
    split_ifs with hi
    · unfold theta
      exact chartGlobalThetaCoefficient_relabel b _ p.r p.L p.n p.ρ p.CG p.ηstar p.J p.r_pos p.eta_pos p.lambda_pos p.balls 0 τ _ (Equiv.mulLeft g) (hdist g)
    · rfl
  unfold absoluteOmega
  rw [he]

theorem absoluteBeta_translate (p : CurvatureParameters G)
    (hdist : ∀ g x y : G,dist (g*x) (g*y)=dist x y) {d : ℕ} (b : Fin (d+1) → G)
    (v : Fin d → ℝ) (g : G) (τ : Set.Icc (0:ℝ) 1) (s : ℝ) (i : ℤ) :
    p.absoluteBeta (fun i=>g*b i) v τ s i=p.absoluteBeta b v τ s i := by
  unfold absoluteBeta
  rw [p.absoluteOmega_translate hdist b v g τ s]

end CurvatureParameters


namespace PathCalculus

omit [DecidableEq G] [PseudoMetricSpace G] in
theorem TraceChart.terminalTrace_count (p : TraceChart G) (letters : List (SingleLetter G)) :
    (terminalTrace p letters).n=p.n+intervalNumber letters := by
  induction letters generalizing p with
  | nil => rfl
  | cons a l ih =>
    change (terminalTrace (p.next a) l).n=_
    rw [ih]
    cases a <;> simp [TraceChart.next,intervalNumber,Nat.add_assoc,Nat.add_comm]

def PrefixFactor.futureOrigin (C : ChartConnection G) (n m : ℕ) (q : TraceChart G) (a : PrefixFactor) : Prop :=
    a.motions ≤ m ∧ ∃ labels : Fin (n+a.motions+1) → G,
      (a.degree=2 ∧ SignedForm a.coefficient (Gr.d (C.form (n+a.motions) labels)) ∧ ∃ suffix : List (SingleLetter G),terminalTrace ⟨n+a.motions,labels⟩ suffix=q) ∨
      (a.motions < m ∧ ∃ k : IntervalKind,
        a.degree=(SingleLetter.interval k 0 : SingleLetter G).factorDegree ∧ SignedForm a.coefficient ((weightedBody (chartAxes (n+a.motions)) (n+a.motions:ℕ)
          (C.coeff (n+a.motions+1) (Fin.snoc labels 1)) k).coefficient) ∧ ∃ suffix : List (SingleLetter G),terminalTrace ⟨n+a.motions+1,Fin.snoc labels 1⟩ suffix=q)

omit [DecidableEq G] [PseudoMetricSpace G] in
theorem tracePrefixFactors_futureOrigin (C : ChartConnection G) (n r : ℕ)
    (p : TraceChart G) (l : List (SingleLetter G)) (hp : p.n=n+r) :
    ∀ a ∈ prefixFactors r (deferredGradedBodies (compileTraceGraded C p l)),
      a.futureOrigin C n (r+intervalNumber l) (terminalTrace p l) := by
  induction l generalizing r p with
  | nil => simp [compileTraceGraded,deferredGradedBodies,prefixFactors]
  | cons b l ih =>
    rcases p with ⟨d,labels⟩
    change d=n+r at hp
    subst d
    cases b with
    | translate g => exact ih r ⟨n+r,fun i=>g⁻¹*labels i⟩ rfl
    | curvature =>
      intro x hx
      let body := WordBody.multiplication (Gr.d (C.form (n+r) labels))
      let l' := compileTraceGraded C ⟨n+r,labels⟩ l
      change x ∈ (⟨2,r,(body.flipList (wordExtractions (l'.map Prod.snd))).coefficient⟩ : PrefixFactor)::
        prefixFactors (r+(body.flipList (wordExtractions (l'.map Prod.snd))).motionCount) (deferredGradedBodies l') at hx
      rcases List.mem_cons.mp hx with rfl|hx
      · refine ⟨by simp [intervalNumber],labels,Or.inl ⟨rfl,?_,l,rfl⟩⟩
        exact body.flipList_signed _ 2 (fun v=>PathCalculus.FormDegree.d (fun w=>PathCalculus.FormDegree.oneForm _) v)
      · rw [WordBody.flipList_motionCount] at hx
        exact ih r ⟨n+r,labels⟩ rfl x hx
    | interval k u =>
      intro x hx
      let body := weightedBody (chartAxes (n+r)) (n+r:ℕ) (C.coeff (n+r+1) (Fin.snoc labels 1)) k
      let l' := compileTraceGraded C ⟨n+r+1,Fin.snoc labels 1⟩ l
      change x ∈ (⟨(SingleLetter.interval k u : SingleLetter G).factorDegree,r,(body.flipList (wordExtractions (l'.map Prod.snd))).coefficient⟩ : PrefixFactor)::
        prefixFactors (r+(body.flipList (wordExtractions (l'.map Prod.snd))).motionCount) (deferredGradedBodies l') at hx
      rcases List.mem_cons.mp hx with rfl|hx
      · refine ⟨by simp [intervalNumber],labels,Or.inr ⟨by simp [intervalNumber],k,?_,?_,l,rfl⟩⟩
        · cases k <;> rfl
        · have h := (weightedBody_degree (G:=G) (chartAxes (n+r)) (n+r:ℕ) (C.coeff (n+r+1) (Fin.snoc labels 1)) k u).2
          exact body.flipList_signed _ _ h
      · rw [WordBody.flipList_motionCount] at hx
        have h := ih (r+1) ⟨n+r+1,Fin.snoc labels 1⟩ (by rfl) x (by exact hx)
        simpa [intervalNumber,terminalTrace,TraceChart.next,add_assoc,add_comm,add_left_comm] using h

omit [DecidableEq G] [PseudoMetricSpace G] in
theorem gradedFactor_futureOrigin (C : ChartConnection G) (p : TraceChart G) (l : List (SingleLetter G))
    (x : ℕ×LocalForm) (hx : x ∈ traceGradedFactors C p l) :
    ∃ a : PrefixFactor,a.futureOrigin C p.n (intervalNumber l) (terminalTrace p l) ∧ x=a.pullback p.n := by
  rw [←traceGradedFactors_prefix] at hx
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
  exact ⟨a,by simpa using tracePrefixFactors_futureOrigin C p.n 0 p l (by simp) a ha,rfl⟩

end PathCalculus

namespace CurvatureParameters

theorem absoluteForms_terminal (p : CurvatureParameters G)
    (hdist : ∀ g x y : G,dist (g*x) (g*y)=dist x y) (q : TraceChart G) (l : List (SingleLetter G))
    (w : ℤ → ℝ) (τ : Set.Icc (0:ℝ) 1) (s : ℝ)
    (hfuture : ∀ i : ℤ,(q.n:ℤ) ≤ i → i<((terminalTrace q l).n:ℤ) → s ≤ w i) :
    p.absoluteOmega (terminalTrace q l).labels (fun i=>w i.val) τ s=
      p.absoluteOmega q.labels (fun i=>w i.val) τ s ∧ (∀ i,p.absoluteBeta (terminalTrace q l).labels (fun k=>w k.val) τ s i=
      p.absoluteBeta q.labels (fun k=>w k.val) τ s i) := by
  induction l generalizing q with
  | nil => exact ⟨rfl,fun _=>rfl⟩
  | cons a l ih =>
    have hle : q.n ≤ (q.next a).n := by cases a <;> simp [TraceChart.next]
    have hh : ∀ i : ℤ,((q.next a).n:ℤ) ≤ i → i<((terminalTrace (q.next a) l).n:ℤ) → s ≤ w i :=
      fun i hi hj=>hfuture i ((by exact_mod_cast hle : (q.n:ℤ) ≤ (q.next a).n).trans hi) hj
    obtain ⟨hΩ,hβ⟩ := ih (q.next a) hh
    have H : p.absoluteOmega (q.next a).labels (fun i=>w i.val) τ s=p.absoluteOmega q.labels (fun i=>w i.val) τ s ∧ ∀ i,p.absoluteBeta (q.next a).labels (fun k=>w k.val) τ s i=p.absoluteBeta q.labels (fun k=>w k.val) τ s i := by
      cases a with
      | curvature => exact ⟨rfl,fun _=>rfl⟩
      | translate g => exact ⟨p.absoluteOmega_translate hdist q.labels _ g⁻¹ τ s,fun i=>p.absoluteBeta_translate hdist q.labels _ g⁻¹ τ s i⟩
      | interval k u =>
        have hlt : (q.n:ℤ)<((terminalTrace q (.interval k u::l)).n:ℤ) := by
          rw [TraceChart.terminalTrace_count]
          simp [intervalNumber]
        have ht : s ≤ w q.n := hfuture q.n le_rfl hlt
        have he : (fun i : Fin (q.n+1)=>w (i.val:ℤ))=Fin.snoc (α:=fun _=>ℝ) (fun i : Fin q.n=>w i.val) (w q.n) := by
          funext i
          refine Fin.lastCases ?_ (fun j=>?_) i <;> simp
        change p.absoluteOmega (Fin.snoc q.labels 1) (fun i : Fin (q.n+1)=>w i.val) τ s=_ ∧ ∀ i,p.absoluteBeta (Fin.snoc q.labels 1) (fun k : Fin (q.n+1)=>w k.val) τ s i=_
        simp only [he]
        exact ⟨p.absoluteOmega_snoc_future q.labels _ 1 _ s τ ht, fun i=>p.absoluteBeta_snoc_future q.labels _ 1 _ s τ ht i⟩
    exact ⟨hΩ.trans H.1,fun i=>(hβ i).trans (H.2 i)⟩

end CurvatureParameters


namespace PathCalculus

def absoluteInsertReidx (n : ℤ) : Gr.Reidx where
  toFun i := if i<n then i else i+1
  mono i j hij := by dsimp only; split_ifs <;> omega
  fib j := if j=n then ∅ else if j<n then {j} else {j-1}
  mem_fib i j := by split_ifs <;> simp_all <;> omega

theorem absoluteInsertReidx_injective (n : ℤ) : Function.Injective (absoluteInsertReidx n) := by
  intro i j h
  change (if i<n then i else i+1)=(if j<n then j else j+1) at h
  split_ifs at h <;> omega

theorem push_absoluteInsert_image (n : ℤ) (f : Gr ℝ) (I : Finset ℤ) :
    Gr.push (absoluteInsertReidx n) f (I.image (absoluteInsertReidx n))=f I := by
  rw [Gr.push_apply,Finset.sum_eq_single I]
  · intro J hJ hne
    exfalso
    exact hne (Finset.image_injective (absoluteInsertReidx_injective n) (Gr.Reidx.mem_lifts.mp hJ).2)
  · intro hI
    exact False.elim (hI (Gr.Reidx.mem_lifts.mpr ⟨(Finset.card_image_of_injective _ (absoluteInsertReidx_injective n)).symm,rfl⟩))

theorem omitAxisHom_dv (n i : ℤ) : omitAxisHom n (Gr.dv i)=if i=n then 0 else Gr.dv i := by
  ext I
  change Gr.omitAxis n (Gr.dv i) I=_
  by_cases hi : i=n
  · subst i
    by_cases h : n ∈ I
    · simp [Gr.omitAxis_apply,h]
    · simp [Gr.omitAxis_apply,h,Gr.dv_apply,show I ≠ {n} from fun e=>h (by simp [e])]
  · by_cases h : n ∈ I
    · simp [Gr.omitAxis_apply,h,hi,Gr.dv_apply,show I ≠ {i} from fun e=>hi (show n=i from by simpa [e] using h).symm]
    · simp [Gr.omitAxis_apply,h,hi]

theorem push_absoluteHorizontalHom (n : ℤ) (S : Finset ℤ) (f : Gr ℝ) (hf : supportedOn S f) :
    Gr.push (absoluteInsertReidx n) (absoluteHorizontalHom n f)=Gr.omitAxis n f := by
  apply ringHom_ext_supported S ((Gr.push (absoluteInsertReidx n)).comp (absoluteHorizontalHom n)) (omitAxisHom n) _ _ f hf
  · intro a
    rw [RingHom.comp_apply,absoluteHorizontalHom_scalar,Gr.push_scalar]
    ext I
    change Gr.scalar a I=Gr.omitAxis n (Gr.scalar a) I
    by_cases h : n ∈ I
    · simp [Gr.omitAxis_apply,h,Gr.scalar_apply,show I ≠ ∅ from Finset.ne_empty_of_mem h]
    · simp [Gr.omitAxis_apply,h]
  · intro i hi
    rw [RingHom.comp_apply,absoluteHorizontalHom_dv,omitAxisHom_dv]
    by_cases h : i<n
    · rw [ite_eq_left h,ite_eq_right (by omega),Gr.push_dv]
      exact congrArg (Gr.dv (A:=ℝ)) (ite_eq_left h)
    · rw [ite_eq_right h]
      by_cases h' : i=n
      · rw [ite_eq_left h',ite_eq_left h',map_zero]
      · rw [ite_eq_right h',ite_eq_right h',Gr.push_dv]
        apply congrArg (Gr.dv (A:=ℝ))
        change (if i-1<n then i-1 else i-1+1)=i
        rw [ite_eq_right (by omega)]
        omega

theorem push_absoluteMotionHom (n r : ℕ) (hr : 0<r) (f : Gr ℝ) (hf : supportedOn (chartAxes (n+r)) f) :
    Gr.push (absoluteInsertReidx n) (absoluteMotionHom n r f)=
      Gr.omitAxis n f+Gr.dv (((n+r:ℕ):ℤ)) *Gr.omitAxis n (-Gr.interior (chartAxes (n+r)) f) := by
  rw [absoluteMotionHom_eq_closed n r hr f hf]
  change Gr.push (absoluteInsertReidx n) (absoluteHorizontalHom n f+
    Gr.dv (((n+r:ℕ):ℤ)-1)*absoluteHorizontalHom n (-Gr.interior (chartAxes (n+r)) f))=_
  rw [map_add,map_mul,Gr.push_dv,push_absoluteHorizontalHom _ _ _ hf,
    push_absoluteHorizontalHom _ _ _ (supportedOn.neg (supportedOn_interior hf _))]
  have he : absoluteInsertReidx n (((n+r:ℕ):ℤ)-1)=((n+r:ℕ):ℤ) := by
    change (if ((n+r:ℕ):ℤ)-1<n then ((n+r:ℕ):ℤ)-1 else ((n+r:ℕ):ℤ)-1+1)=((n+r:ℕ):ℤ)
    rw [ite_eq_right (by omega)]
    omega
  rw [he]

theorem push_absoluteMotionHom_zero (n : ℕ) (f : Gr ℝ) (hf : supportedOn (chartAxes n) f) :
    Gr.push (absoluteInsertReidx n) (absoluteMotionHom n 0 f)=f := by
  rw [absoluteMotionHom_zero]
  apply ringHom_ext_supported (chartAxes n) (Gr.push (absoluteInsertReidx n)) (RingHom.id _) _ _ f hf
  · simp
  · intro i hi
    rw [Gr.push_dv]
    change Gr.dv (absoluteInsertReidx n i)=Gr.dv i
    apply congrArg (Gr.dv (A:=ℝ))
    exact ite_eq_left (Finset.mem_Ico.mp hi).2

def physicalCuts (n : ℕ) (w : ℤ → ℝ) (i : ℤ) : ℝ :=
  if i<n then w i else if i=n then 0 else w (i-1)

def prefixTime (n r : ℕ) (w : ℤ → ℝ) : ℝ := if r=0 then 0 else w (((n+r:ℕ):ℤ)-1)

theorem prefixAbsoluteCuts_physical (n r m : ℕ) (hr : r ≤ m) (w : ℤ → ℝ) (i : ℤ)
    (hi : i ∈ chartAxes (n+r)) :
    concatMotionCuts n r (shearCoordinates (inverseShears (cumulativeShears n m)) w) i=
      physicalCuts n w i-prefixTime n r w := by
  rw [prefixAbsoluteCuts_agree n r m hr w i hi]
  by_cases h : r=0
  · subst r
    simp only [Nat.add_zero] at hi
    simp [concatMotionCuts,inverseShears,cumulativeShears,shearCoordinates,physicalCuts,prefixTime,(Finset.mem_Ico.mp hi).2]
  · rw [absoluteMotionCuts_formula n r w i (Nat.pos_of_ne_zero h) hi]
    simp [physicalCuts,prefixTime,h]

def absoluteTimeChronological (n m : ℕ) (w : ℤ → ℝ) : Prop :=
  (∀ i : ℤ, (n:ℤ) ≤ i → i < ((n+m:ℕ):ℤ) → 0 ≤ w i) ∧
  (∀ i j : ℤ, (n:ℤ) ≤ i → i ≤ j → j < ((n+m:ℕ):ℤ) → w i ≤ w j)

theorem prefixTime_future (n r m : ℕ) (_hr : r ≤ m) (w : ℤ → ℝ) (hw : absoluteTimeChronological n m w)
    (i : ℤ) (hi : ((n+r:ℕ):ℤ) ≤ i) (hj : i<((n+m:ℕ):ℤ)) :
    prefixTime n r w ≤ physicalCuts n w i := by
  unfold prefixTime physicalCuts
  rw [ite_eq_right (show ¬i<(n:ℤ) by omega)]
  by_cases h : r=0
  · rw [ite_eq_left h]
    split_ifs with h'
    · rfl
    · exact hw.1 _ (by omega) (by omega)
  · rw [ite_eq_right h,ite_eq_right (show i ≠ (n:ℤ) by omega)]
    exact hw.2 _ _ (by omega) (by omega) (by omega)

end PathCalculus


namespace CurvatureParameters

theorem absoluteBeta_form (p : CurvatureParameters G) {d : ℕ} (labels : Fin (d+1) → G) (v : Fin d → ℝ)
    (τ : Set.Icc (0:ℝ) 1) (s : ℝ) :
    -Gr.interior (chartAxes d) (p.absoluteOmega labels v τ s)=Gr.oneForm (p.absoluteBeta labels v τ s) := by
  have hΩ : PathCalculus.FormDegree 2 (p.absoluteOmega labels v τ s) := fun I hI=>p.absoluteOmega_degree labels v τ s I (by exact_mod_cast hI)
  have hβ : PathCalculus.FormDegree 1 (-Gr.interior (chartAxes d) (p.absoluteOmega labels v τ s)) := by
    simpa using (hΩ.interior (chartAxes d)).neg
  exact PathCalculus.FormDegree.oneForm_repr hβ

def prefixCurvatureForm (p : CurvatureParameters G) (q : TraceChart G) (n r : ℕ) (w : ℤ → ℝ)
    (τ : Set.Icc (0:ℝ) 1) : Gr ℝ :=
  Gr.omitAxis n (p.absoluteOmega q.labels (fun i=>physicalCuts n w i.val) τ (prefixTime n r w))+
    if r=0 then 0 else Gr.dv ((n+r:ℕ):ℤ)*Gr.omitAxis n
      (Gr.oneForm (p.absoluteBeta q.labels (fun i=>physicalCuts n w i.val) τ (prefixTime n r w)))

theorem prefixCurvatureForm_eq (p : CurvatureParameters G)
    (hdist : ∀ g x y : G,dist (g*x) (g*y)=dist x y)
    (n r m : ℕ) (hr : r ≤ m) (labels : Fin (n+r+1) → G) (suffix : List (SingleLetter G))
    (hq : (terminalTrace ⟨n+r,labels⟩ suffix).n=n+m) (w : ℤ → ℝ)
    (hw : absoluteTimeChronological n m w) (τ : Set.Icc (0:ℝ) 1) :
    Gr.push (absoluteInsertReidx n) (absoluteTimeForm n m (concatMotionPullback n r
      (Gr.d ((p.connection τ).form (n+r) labels))) w)=
        p.prefixCurvatureForm (terminalTrace ⟨n+r,labels⟩ suffix) n r w τ := by
  let f := Gr.d ((p.connection τ).form (n+r) labels)
  let v : Fin (n+r) → ℝ := fun i=>physicalCuts n w i.val
  let s := prefixTime n r w
  let z := concatMotionCuts n r (shearCoordinates (inverseShears (cumulativeShears n m)) w)
  have hf (x : ℤ → ℝ) : supportedOn (chartAxes (n+r)) (f x) :=
    fun I hI=>chartFiniteAxes_d (p.connection_finiteAxes τ) (p.connection_finiteDependence τ) _ _ _ I hI
  rw [absoluteTimeForm_prefix n r m hr f hf]
  have he : f z=p.absoluteOmega labels v τ s := by
    unfold f absoluteOmega
    apply chartFiniteDependence_d (p.connection_finiteDependence τ)
    intro i hi
    have hi' := Finset.mem_Ico.mp hi
    let j : Fin (n+r) := ⟨i.toNat,by omega⟩
    have hj : (j.val:ℤ)=i := by dsimp [j]; omega
    rw [←hj,cutCoordinates_axis]
    exact prefixAbsoluteCuts_physical n r m hr w _ (by simpa [hj] using hi)
  change Gr.push (absoluteInsertReidx n) (absoluteMotionHom n r (f z))=_
  have hf' : supportedOn (chartAxes (n+r)) (p.absoluteOmega labels v τ s) := he ▸ hf z
  rw [he]
  obtain ⟨hΩ,hβ⟩ := p.absoluteForms_terminal hdist ⟨n+r,labels⟩ suffix (physicalCuts n w) τ s (by
    intro i hi hj
    rw [hq] at hj
    exact prefixTime_future n r m hr w hw i hi hj)
  change p.absoluteOmega (terminalTrace ⟨n+r,labels⟩ suffix).labels (fun i=>physicalCuts n w i.val) τ s=p.absoluteOmega labels v τ s at hΩ
  change ∀ i,p.absoluteBeta (terminalTrace ⟨n+r,labels⟩ suffix).labels (fun i=>physicalCuts n w i.val) τ s i=p.absoluteBeta labels v τ s i at hβ
  unfold prefixCurvatureForm
  by_cases h : r=0
  · subst r
    rw [push_absoluteMotionHom_zero n _ hf']
    rw [show prefixTime n 0 w=s from rfl,hΩ,ite_eq_left rfl]
    simpa only [add_zero] using (supportedOn_omitAxis_outside hf' (by simp [chartAxes])).symm
  · rw [push_absoluteMotionHom n r (Nat.pos_of_ne_zero h) _ hf',p.absoluteBeta_form labels v τ s,ite_eq_right h]
    rw [show prefixTime n r w=s from rfl,hΩ]
    rw [show p.absoluteBeta (terminalTrace ⟨n+r,labels⟩ suffix).labels (fun j=>physicalCuts n w j.val) τ s=
      p.absoluteBeta labels v τ s from funext hβ]

end CurvatureParameters


namespace PathCalculus

theorem physicalCuts_at_prefixTime (n r : ℕ) (w : ℤ → ℝ) :
    physicalCuts n w (n+r:ℕ)=prefixTime n r w := by
  unfold physicalCuts prefixTime
  by_cases h : r=0
  · subst r; simp
  · rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right h]

theorem prefixTime_succ (n r : ℕ) (w : ℤ → ℝ) : prefixTime n (r+1) w=w (n+r:ℕ) := by
  unfold prefixTime
  rw [ite_eq_right (by omega)]
  congr 1
  omega

theorem prefixTime_step_le (n r m : ℕ) (hr : r < m) (w : ℤ → ℝ) (hw : absoluteTimeChronological n m w) :
    prefixTime n r w ≤ prefixTime n (r+1) w := by
  rw [prefixTime_succ]
  unfold prefixTime
  by_cases h : r=0
  · rw [ite_eq_left h]
    exact hw.1 _ (by omega) (by omega)
  · rw [ite_eq_right h]
    exact hw.2 _ _ (by omega) (by omega) (by omega)

theorem prefixAbsoluteCuts_interval_duration (n r m : ℕ) (hr : r < m) (w : ℤ → ℝ) :
    concatMotionCuts n r (shearCoordinates (inverseShears (cumulativeShears n m)) w) (n+r:ℕ)=
      prefixTime n (r+1) w-prefixTime n r w := by
  rw [prefixAbsoluteCuts_next n r m hr w,prefixTime_succ]
  rfl

theorem moveCuts_prefix_physical (n r m : ℕ) (hr : r < m) (w : ℤ → ℝ) (t : ℝ)
    (i : ℤ) (hi : i ∈ chartAxes (n+r+1)) :
    moveCuts (chartAxes (n+r)) (n+r:ℕ)
      (Function.update (concatMotionCuts n r (shearCoordinates (inverseShears (cumulativeShears n m)) w)) (n+r:ℕ) t) i=
        physicalCuts n w i-(prefixTime n r w+t) := by
  by_cases h : i=(n+r:ℕ)
  · subst i
    rw [moveCuts,ite_eq_left rfl,Function.update_self,physicalCuts_at_prefixTime]
    ring
  · have hmem : i ∈ chartAxes (n+r) := by
      have hh := Finset.mem_Ico.mp hi
      exact Finset.mem_Ico.mpr ⟨hh.1,by omega⟩
    rw [moveCuts,ite_eq_right h,ite_eq_left hmem,Function.update_of_ne h,Function.update_self,
      prefixAbsoluteCuts_physical n r m hr.le w i hmem]
    ring


theorem push_absoluteMotionHom_horizontal_beta (n r : ℕ) (f : Gr ℝ)
    (hf : supportedOn (chartAxes (n+r+1)) f) (hz : Gr.interior (chartAxes (n+r+1)) f=0) :
    Gr.push (absoluteInsertReidx n) (absoluteMotionHom n r (Gr.omitAxis (n+r:ℕ) f))=Gr.omitAxis n f := by
  let j : ℤ := (n+r:ℕ)
  have hj : j∉chartAxes (n+r) := by simp [j,chartAxes]
  have hf' : supportedOn (chartAxes (n+r)) (Gr.omitAxis j f) := by
    intro I hi
    rw [Gr.omitAxis_apply]
    by_cases hI : j ∈ I
    · simp [hI]
    · rw [ite_eq_right hI]
      refine hf I fun hS=>hi (fun i him=>?_)
      have hh := Finset.mem_Ico.mp (hS him)
      exact Finset.mem_Ico.mpr ⟨hh.1,by
        have hne : i ≠ j := fun e=>hI (e ▸ him)
        dsimp [j] at hne
        omega⟩
  by_cases h : r=0
  · subst r
    exact push_absoluteMotionHom_zero n _ hf'
  · rw [push_absoluteMotionHom n r (Nat.pos_of_ne_zero h) _ hf']
    have haxes : chartAxes (n+r+1)=insert j (chartAxes (n+r)) := by ext i; simp [chartAxes,j]; omega
    rw [haxes,Gr.interior_apply,Finset.sum_insert hj,←Gr.interior_apply] at hz
    have he : -Gr.interior (chartAxes (n+r)) (Gr.omitAxis j f)=Gr.ins j f := by
      rw [←Gr.omitAxis_interior_comm _ hj]
      change -omitAxisHom j (Gr.interior (chartAxes (n+r)) f)=_
      rw [←map_neg]
      have hsum : -Gr.interior (chartAxes (n+r)) f=Gr.ins j f := by exact (eq_neg_of_add_eq_zero_left hz).symm
      rw [hsum]
      exact Gr.omitAxis_ins j f
    change Gr.omitAxis n (Gr.omitAxis j f)+Gr.dv j*Gr.omitAxis n (-Gr.interior (chartAxes (n+r)) (Gr.omitAxis j f))=_
    rw [he]
    have hdv : Gr.omitAxis n (Gr.dv j : Gr ℝ)=Gr.dv j := by
      change omitAxisHom n (Gr.dv j)=_
      rw [omitAxisHom_dv,ite_eq_right (by dsimp [j]; omega)]
    calc _ = Gr.omitAxis n (Gr.omitAxis j f)+Gr.omitAxis n (Gr.dv j*Gr.ins j f) := by rw [Gr.omitAxis_mul,hdv]
      _ = _ := by
        change omitAxisHom n (Gr.omitAxis j f)+omitAxisHom n (Gr.dv j*Gr.ins j f)=omitAxisHom n f
        rw [←map_add,Gr.dv_mul_ins]
        congr 1
        abel

end PathCalculus


namespace CurvatureParameters

theorem prefixCurvatureIntegral_eq (p : CurvatureParameters G)
    (hdist : ∀ g x y : G,dist (g*x) (g*y)=dist x y) (n r m : ℕ) (hr : r < m)
    (labels : Fin (n+r+1) → G) (suffix : List (SingleLetter G))
    (hq : (terminalTrace ⟨n+r+1,Fin.snoc labels 1⟩ suffix).n=n+m)
    (w : ℤ → ℝ) (hw : absoluteTimeChronological n m w) (τ : Set.Icc (0:ℝ) 1) :
    let z := concatMotionCuts n r (shearCoordinates (inverseShears (cumulativeShears n m)) w)
    let q := terminalTrace ⟨n+r+1,Fin.snoc labels 1⟩ suffix
    curvatureIntegral (n+r:ℕ) (pulledConnectionCoeff (chartAxes (n+r)) (n+r:ℕ)
      ((p.connection τ).coeff (n+r+1) (Fin.snoc labels 1))) z=
      Gr.omitAxis (n+r:ℕ) (p.absoluteIntegratedBeta q.labels (fun i=>physicalCuts n w i.val) τ
        (prefixTime n r w) (prefixTime n (r+1) w)) := by
  intro z q
  let j : ℤ := (n+r:ℕ)
  let S := chartAxes (n+r)
  let labels' := Fin.snoc (α:=fun _=>G) labels 1
  let Ω := Gr.d ((p.connection τ).form (n+r+1) labels')
  let v' : Fin (n+r+1) → ℝ := fun i=>physicalCuts n w i.val
  let a := prefixTime n r w
  let b := prefixTime n (r+1) w
  have hab : a ≤ b := prefixTime_step_le n r m hr w hw
  have hu : z j=b-a := prefixAbsoluteCuts_interval_duration n r m hr w
  have haxes : insert j S=chartAxes (n+r+1) := by ext i; simp [j,S,chartAxes]; omega
  rw [curvatureIntegral_motionVertical S j _ ((p.connection τ).smooth (n+r+1) labels')]
  ext I
  change (∫ t in (0:ℝ)..z j,motionVertical S j Ω (Function.update z j t) I)=
    Gr.omitAxis j (p.absoluteIntegratedBeta q.labels (fun i=>physicalCuts n w i.val) τ a b) I
  unfold motionVertical horizontal
  rw [haxes]
  by_cases hI : j ∈ I
  · simp [Gr.omitAxis_apply,hI]
  · simp only [Gr.omitAxis_apply,ite_eq_right hI]
    have hpoint (t : ℝ) (ht : t ∈ uIcc (0:ℝ) (z j)) :
        -Gr.interior (chartAxes (n+r+1)) (Ω (moveCuts S j (Function.update z j t)))=
          Gr.oneForm (p.absoluteBeta q.labels (fun k=>physicalCuts n w k.val) τ (a+t)) := by
      have hΩ : Ω (moveCuts S j (Function.update z j t))=p.absoluteOmega labels' v' τ (a+t) := by
        unfold Ω absoluteOmega
        apply chartFiniteDependence_d (p.connection_finiteDependence τ)
        intro i hi
        let k : Fin (n+r+1) := ⟨i.toNat,by have := Finset.mem_Ico.mp hi; omega⟩
        have hk : (k.val:ℤ)=i := by have := Finset.mem_Ico.mp hi; dsimp [k]; omega
        rw [←hk,cutCoordinates_axis]
        exact moveCuts_prefix_physical n r m hr w t (k.val:ℤ) (by simpa [hk] using hi)
      rw [hΩ,p.absoluteBeta_form labels' v' τ (a+t)]
      rw [hu,uIcc_of_le (sub_nonneg.mpr hab)] at ht
      have hfuture (i : ℤ) (hi : ((n+r+1:ℕ):ℤ) ≤ i) (hj : i<(q.n:ℤ)) : a+t ≤ physicalCuts n w i := by
        have hb : b ≤ physicalCuts n w i := prefixTime_future n (r+1) m (by omega) w hw i hi (by simpa [q,hq] using hj)
        linarith [ht.2]
      obtain ⟨_,he⟩ := p.absoluteForms_terminal hdist ⟨n+r+1,labels'⟩ suffix (physicalCuts n w) τ (a+t) hfuture
      exact congrArg Gr.oneForm (funext he).symm
    have hInt : (∫ t in (0:ℝ)..z j,(-Gr.interior (chartAxes (n+r+1)) (Ω (moveCuts S j (Function.update z j t)))) I)=
      ∫ t in (0:ℝ)..z j,Gr.oneForm (p.absoluteBeta q.labels (fun k=>physicalCuts n w k.val) τ (a+t)) I := by
      apply intervalIntegral.integral_congr
      intro t ht
      exact congrArg (fun f : Gr ℝ=>f I) (hpoint t ht)
    rw [hInt,hu]
    unfold absoluteIntegratedBeta
    by_cases hcard : I.card=1
    · obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp hcard
      simp only [Gr.oneForm_singleton]
      have hshift := intervalIntegral.integral_comp_add_left
        (f:=fun s=>p.absoluteBeta q.labels (fun k=>physicalCuts n w k.val) τ s i) (a:=0) (b:=b-a) a
      simpa only [add_zero,zero_add,sub_add_cancel,add_sub_cancel] using hshift
    · simp [Gr.oneForm_of_card_ne _ hcard]


theorem absoluteIntegratedBeta_terminal (p : CurvatureParameters G)
    (hdist : ∀ g x y : G,dist (g*x) (g*y)=dist x y) (q : TraceChart G) (l : List (SingleLetter G))
    (w : ℤ → ℝ) (τ : Set.Icc (0:ℝ) 1) (a b : ℝ) (hab : a ≤ b)
    (hfuture : ∀ i : ℤ,(q.n:ℤ) ≤ i → i<((terminalTrace q l).n:ℤ) → b ≤ w i) :
    p.absoluteIntegratedBeta (terminalTrace q l).labels (fun i=>w i.val) τ a b=
      p.absoluteIntegratedBeta q.labels (fun i=>w i.val) τ a b := by
  unfold absoluteIntegratedBeta
  apply congrArg Gr.oneForm
  funext i
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le hab] at hs
  exact (p.absoluteForms_terminal hdist q l w τ s (fun j hj hk=>hs.2.trans (hfuture j hj hk))).2 i

theorem prefixCurvatureIntegral_lift (p : CurvatureParameters G)
    (hdist : ∀ g x y : G,dist (g*x) (g*y)=dist x y) (n r m : ℕ) (hr : r < m)
    (labels : Fin (n+r+1) → G) (suffix : List (SingleLetter G))
    (hq : (terminalTrace ⟨n+r+1,Fin.snoc labels 1⟩ suffix).n=n+m)
    (w : ℤ → ℝ) (hw : absoluteTimeChronological n m w) (τ : Set.Icc (0:ℝ) 1) :
    let z := concatMotionCuts n r (shearCoordinates (inverseShears (cumulativeShears n m)) w)
    let q := terminalTrace ⟨n+r+1,Fin.snoc labels 1⟩ suffix
    Gr.push (absoluteInsertReidx n) (absoluteMotionHom n r (curvatureIntegral (n+r:ℕ)
      (pulledConnectionCoeff (chartAxes (n+r)) (n+r:ℕ) ((p.connection τ).coeff (n+r+1) (Fin.snoc labels 1))) z))=
      Gr.omitAxis n (p.absoluteIntegratedBeta q.labels (fun i=>physicalCuts n w i.val) τ
        (prefixTime n r w) (prefixTime n (r+1) w)) := by
  intro z q
  rw [p.prefixCurvatureIntegral_eq hdist n r m hr labels suffix hq w hw τ]
  let a := prefixTime n r w
  let b := prefixTime n (r+1) w
  let f := p.absoluteIntegratedBeta q.labels (fun i=>physicalCuts n w i.val) τ a b
  have he : f=p.absoluteIntegratedBeta (Fin.snoc labels 1) (fun i=>physicalCuts n w i.val) τ a b :=
    p.absoluteIntegratedBeta_terminal hdist ⟨n+r+1,Fin.snoc labels 1⟩ suffix (physicalCuts n w) τ a b
      (prefixTime_step_le n r m hr w hw) (by intro i hi hj; rw [hq] at hj; exact prefixTime_future n (r+1) m (by omega) w hw i hi hj)
  have hf : supportedOn (chartAxes (n+r+1)) f := by
    rw [he]
    exact p.absoluteIntegratedBeta_support_raw _ _ _ _ _
  have hz : Gr.interior (chartAxes (n+r+1)) f=0 := by
    rw [he]
    exact p.absoluteIntegratedBeta_contraction_zero_raw _ _ _ _ _
  exact push_absoluteMotionHom_horizontal_beta n r f hf hz


theorem motionRate_terminal (p : CurvatureParameters G)
    (hdist : ∀ g x y : G,dist (g*x) (g*y)=dist x y) (q : TraceChart G) (l : List (SingleLetter G))
    (w : ℤ → ℝ) (τ s : ℝ) (hfuture : ∀ i : ℤ,(q.n:ℤ) ≤ i → i<((terminalTrace q l).n:ℤ) → s ≤ w i) :
    p.motionRate (terminalTrace q l).labels (fun i=>w i.val-s) τ=
      p.motionRate q.labels (fun i=>w i.val-s) τ := by
  induction l generalizing q with
  | nil => rfl
  | cons a l ih =>
    have hle : q.n ≤ (q.next a).n := by cases a <;> simp [TraceChart.next]
    have hh : ∀ i : ℤ,((q.next a).n:ℤ) ≤ i → i<((terminalTrace (q.next a) l).n:ℤ) → s ≤ w i :=
      fun i hi hj=>hfuture i ((by exact_mod_cast hle : (q.n:ℤ) ≤ (q.next a).n).trans hi) hj
    change p.motionRate (terminalTrace (q.next a) l).labels (fun i=>w i.val-s) τ=_
    rw [ih (q.next a) hh]
    cases a with
    | curvature => rfl
    | translate g => exact p.motionRate_translate hdist q.labels _ g⁻¹ τ
    | interval k u =>
      have hlt : (q.n:ℤ)<((terminalTrace q (.interval k u::l)).n:ℤ) := by rw [TraceChart.terminalTrace_count]; simp [intervalNumber]
      have ht : s ≤ w q.n := hfuture q.n le_rfl hlt
      have he : (fun i : Fin (q.n+1)=>w (i.val:ℤ)-s)=Fin.snoc (α:=fun _=>ℝ) (fun i : Fin q.n=>w i.val-s) (w q.n-s) := by
        funext i
        refine Fin.lastCases ?_ (fun j=>?_) i <;> simp
      change p.motionRate (Fin.snoc q.labels 1) (fun i : Fin (q.n+1)=>w i.val-s) τ=_
      rw [he,p.motionRate_snoc_future _ _ _ _ _ (sub_nonneg.mpr ht)]

def prefixWeight (p : CurvatureParameters G) (q : TraceChart G) (n r : ℕ) (w : ℤ → ℝ) (τ : ℝ) : ℝ :=
  Real.exp (∫ s in prefixTime n r w..prefixTime n (r+1) w,
    p.motionRate q.labels (fun i=>physicalCuts n w i.val-s) τ)

theorem prefixWeight_eq (p : CurvatureParameters G) (hdist : ∀ g x y : G,dist (g*x) (g*y)=dist x y)
    (n r m : ℕ) (hr : r < m) (labels : Fin (n+r+1) → G) (suffix : List (SingleLetter G))
    (hq : (terminalTrace ⟨n+r+1,Fin.snoc labels 1⟩ suffix).n=n+m)
    (w : ℤ → ℝ) (hw : absoluteTimeChronological n m w) (τ : Set.Icc (0:ℝ) 1) :
    let z := concatMotionCuts n r (shearCoordinates (inverseShears (cumulativeShears n m)) w)
    transportWeight (n+r:ℕ) (pulledConnectionCoeff (chartAxes (n+r)) (n+r:ℕ)
      ((p.connection τ).coeff (n+r+1) (Fin.snoc labels 1))) z=
      p.prefixWeight (terminalTrace ⟨n+r+1,Fin.snoc labels 1⟩ suffix) n r w τ := by
  intro z
  let j : ℤ := (n+r:ℕ)
  let S := chartAxes (n+r)
  let labels' := Fin.snoc (α:=fun _=>G) labels 1
  let q := terminalTrace ⟨n+r+1,labels'⟩ suffix
  let a := prefixTime n r w
  let b := prefixTime n (r+1) w
  have hab : a ≤ b := prefixTime_step_le n r m hr w hw
  have hu : z j=b-a := prefixAbsoluteCuts_interval_duration n r m hr w
  have haxes : insert j S=chartAxes (n+r+1) := by ext i; simp [j,S,chartAxes]; omega
  unfold prefixWeight transportWeight logarithmicTransport timeIntegral
  apply congrArg Real.exp
  change (∫ t in (0:ℝ)..z j,pulledConnectionCoeff S j (p.coeff τ (n+r+1) labels') (Function.update z j t) j)=_
  have hinter : ∀ t ∈ uIcc (0:ℝ) (z j),
      pulledConnectionCoeff S j (p.coeff τ (n+r+1) labels') (Function.update z j t) j=
        p.motionRate q.labels (fun i=>physicalCuts n w i.val-(a+t)) τ := by
    intro t ht
    unfold pulledConnectionCoeff
    rw [ite_eq_left rfl,haxes,axes_range,Finset.sum_image (fun i _ k _ h=>Fin.ext (by exact_mod_cast h))]
    simp_rw [p.coeff_axis]
    have he : (fun k : Fin (n+r+1)=>moveCuts S j (Function.update z j t) (k.val:ℤ))=
      fun k=>physicalCuts n w k.val-(a+t) := by
      funext k
      exact moveCuts_prefix_physical n r m hr w t _ (Finset.mem_Ico.mpr ⟨by omega,by omega⟩)
    rw [he]
    rw [hu,uIcc_of_le (sub_nonneg.mpr hab)] at ht
    have hfuture (i : ℤ) (hi : ((n+r+1:ℕ):ℤ) ≤ i) (hj : i<(q.n:ℤ)) : a+t ≤ physicalCuts n w i := by
      have hb : b ≤ physicalCuts n w i := prefixTime_future n (r+1) m (by omega) w hw i hi (by simpa [q,labels',hq] using hj)
      linarith [ht.2]
    exact (p.motionRate_terminal hdist ⟨n+r+1,labels'⟩ suffix (physicalCuts n w) τ (a+t) hfuture).symm
  rw [intervalIntegral.integral_congr hinter,hu]
  have hshift := intervalIntegral.integral_comp_add_left
    (f:=fun s=>p.motionRate q.labels (fun i=>physicalCuts n w i.val-s) τ) (a:=0) (b:=b-a) a
  simpa only [add_zero,zero_add,add_sub_cancel,sub_add_cancel] using hshift


def prefixIntegratedForm (p : CurvatureParameters G) (q : TraceChart G) (n r : ℕ) (w : ℤ → ℝ)
    (τ : Set.Icc (0:ℝ) 1) : Gr ℝ :=
    Gr.omitAxis n (p.absoluteIntegratedBeta q.labels (fun i=>physicalCuts n w i.val) τ
      (prefixTime n r w) (prefixTime n (r+1) w))

theorem prefixWeightedBody_eq (p : CurvatureParameters G)
    (hdist : ∀ g x y : G,dist (g*x) (g*y)=dist x y) (n r m : ℕ) (hr : r < m)
    (labels : Fin (n+r+1) → G) (suffix : List (SingleLetter G))
    (hq : (terminalTrace ⟨n+r+1,Fin.snoc labels 1⟩ suffix).n=n+m)
    (w : ℤ → ℝ) (hw : absoluteTimeChronological n m w) (τ : Set.Icc (0:ℝ) 1) (k : IntervalKind) :
    let q := terminalTrace ⟨n+r+1,Fin.snoc labels 1⟩ suffix
    Gr.push (absoluteInsertReidx n) (absoluteTimeForm n m (concatMotionPullback n r
      ((weightedBody (chartAxes (n+r)) (n+r:ℕ) ((p.connection τ).coeff (n+r+1) (Fin.snoc labels 1)) k).coefficient)) w)=
      Gr.scalar (p.prefixWeight q n r w τ)*
        (if (SingleLetter.interval k 0 : SingleLetter G).factorDegree=0 then 1 else p.prefixIntegratedForm q n r w τ) := by
  intro q
  let j : ℤ := (n+r:ℕ)
  let S := chartAxes (n+r)
  let c := (p.connection τ).coeff (n+r+1) (Fin.snoc labels 1)
  let f := (weightedBody S j c k).coefficient
  let z := concatMotionCuts n r (shearCoordinates (inverseShears (cumulativeShears n m)) w)
  have haxes : insert j S=chartAxes (n+r+1) := by ext i; simp [j,S,chartAxes]; omega
  have hc (i : ℤ) : DependsOnAxes (insert j S) (fun v=>c v i) := by
    rw [haxes]
    intro v v' he
    have H := p.connection_finiteDependence τ (n+r+1) (Fin.snoc labels 1) v v' he
    simpa [c,ChartConnection.form] using congrArg (fun f : Gr ℝ=>f {i}) H
  have hz (v : ℤ → ℝ) (i : ℤ) (hi : i∉insert j S) : c v i=0 := by
    rw [haxes] at hi
    have H := p.connection_finiteAxes τ (n+r+1) (Fin.snoc labels 1) v {i} (by simpa using hi)
    simpa [c,ChartConnection.form] using H
  have hf : ∀ v,supportedOn S (f v) := fun v=>weightedBody_supported S j c hc hz k v
  rw [absoluteTimeForm_prefix n r m hr.le f hf]
  change Gr.push (absoluteInsertReidx n) (absoluteMotionHom n r (f z))=_
  have hρ := p.prefixWeight_eq hdist n r m hr labels suffix hq w hw τ
  have hY := p.prefixCurvatureIntegral_lift hdist n r m hr labels suffix hq w hw τ
  have hcomm : Commute (Gr.scalar (p.prefixWeight q n r w τ)) (p.prefixIntegratedForm q n r w τ) :=
    Gr.scalar_commute (fun x=>Commute.all _ _) _
  cases k with
  | H | K =>
    change Gr.push (absoluteInsertReidx n) (absoluteMotionHom n r (Gr.scalar (transportWeight j (pulledConnectionCoeff S j c) z)))=_
    rw [absoluteMotionHom_scalar,Gr.push_scalar,hρ]
    simp [SingleLetter.factorDegree,q]
  | Y | L =>
    change Gr.push (absoluteInsertReidx n) (absoluteMotionHom n r (curvatureIntegral j (pulledConnectionCoeff S j c) z*Gr.scalar (transportWeight j (pulledConnectionCoeff S j c) z)))=_
    rw [map_mul,map_mul,hY,absoluteMotionHom_scalar,Gr.push_scalar,hρ]
    simp only [SingleLetter.factorDegree,one_ne_zero,ite_false]
    exact hcomm.eq.symm


def normalizedPrefix (p : CurvatureParameters G) (q : TraceChart G) (n : ℕ) (w : ℤ → ℝ)
    (τ : Set.Icc (0:ℝ) 1) (a : PrefixFactor) : Gr ℝ :=
  if a.degree=2 then p.prefixCurvatureForm q n a.motions w τ else
    if a.degree=1 then p.prefixIntegratedForm q n a.motions w τ else 1

def prefixScalar (p : CurvatureParameters G) (q : TraceChart G) (n : ℕ) (w : ℤ → ℝ)
    (τ : ℝ) (a : PrefixFactor) : ℝ :=
  if a.degree=2 then 1 else p.prefixWeight q n a.motions w τ

theorem signed_absolute_lift {f g : LocalForm} (hs : SignedForm f g) (n r m : ℕ) (w : ℤ → ℝ) :
    let x := Gr.push (absoluteInsertReidx n) (absoluteTimeForm n m (concatMotionPullback n r f) w)
    let y := Gr.push (absoluteInsertReidx n) (absoluteTimeForm n m (concatMotionPullback n r g) w)
    x=y ∨ x=-y := by
  rcases hs with rfl|rfl
  · exact Or.inl rfl
  · right
    rw [absoluteTimeForm,shearSequence_eval,absoluteTimeForm,shearSequence_eval]
    change Gr.push (absoluteInsertReidx n) (shearSequenceHom _ (concatMotionForms n r (-g _)))=
      -Gr.push (absoluteInsertReidx n) (shearSequenceHom _ (concatMotionForms n r (g _)))
    rw [map_neg,map_neg,map_neg]

theorem prefixFactor_normalized_eq (p : CurvatureParameters G)
    (hdist : ∀ g x y : G,dist (g*x) (g*y)=dist x y) (n m : ℕ) (q : TraceChart G)
    (hq : q.n=n+m) (a : PrefixFactor) (w : ℤ → ℝ) (hw : absoluteTimeChronological n m w)
    (τ : Set.Icc (0:ℝ) 1) (ha : a.futureOrigin (p.connection τ) n m q) :
    let x := Gr.push (absoluteInsertReidx n) (absoluteTimeForm n m (a.pullback n).2 w)
    let y := Gr.scalar (p.prefixScalar q n w τ a)*p.normalizedPrefix q n w τ a
    x=y ∨ x=-y := by
  intro x y
  obtain ⟨hr,labels,hcase⟩ := ha
  let r := a.motions
  rcases hcase with ⟨hd,hs,suffix,hq'⟩|⟨hr',k,hd,hs,suffix,hq'⟩
  · have he := signed_absolute_lift hs n r m w
    have hf := p.prefixCurvatureForm_eq hdist n r m hr labels suffix (congrArg TraceChart.n hq' |>.trans hq) w hw τ
    change x=_ ∨ x=-_ at he
    rw [hf,hq'] at he
    unfold y prefixScalar normalizedPrefix
    rw [ite_eq_left hd,ite_eq_left hd,←Gr.one_eq_scalar,one_mul]
    exact he
  · have he := signed_absolute_lift hs n r m w
    have hf := p.prefixWeightedBody_eq hdist n r m hr' labels suffix ((congrArg TraceChart.n hq').trans hq) w hw τ k
    change x=_ ∨ x=-_ at he
    rw [hf,hq'] at he
    unfold y prefixScalar normalizedPrefix
    cases k <;> simp [hd,SingleLetter.factorDegree] at *
    all_goals exact he

theorem signed_absolute_lift_fixed {f g : LocalForm} (hs : SignedForm f g) (n r m : ℕ) :
    let X := fun w=>Gr.push (absoluteInsertReidx n) (absoluteTimeForm n m (concatMotionPullback n r f) w)
    let Y := fun w=>Gr.push (absoluteInsertReidx n) (absoluteTimeForm n m (concatMotionPullback n r g) w)
    (∀ w,X w=Y w) ∨ (∀ w,X w=-Y w) := by
  intro X Y
  rcases hs with rfl|rfl
  · exact Or.inl fun _=>rfl
  · right
    intro w
    unfold X Y
    rw [absoluteTimeForm,shearSequence_eval,absoluteTimeForm,shearSequence_eval]
    change Gr.push (absoluteInsertReidx n) (shearSequenceHom _ (concatMotionForms n r (-g _)))=
      -Gr.push (absoluteInsertReidx n) (shearSequenceHom _ (concatMotionForms n r (g _)))
    rw [map_neg,map_neg,map_neg]

theorem prefixFactor_normalized_fixedSign (p : CurvatureParameters G)
    (hdist : ∀ g x y : G,dist (g*x) (g*y)=dist x y) (n m : ℕ) (q : TraceChart G)
    (hq : q.n=n+m) (a : PrefixFactor)
    (τ : Set.Icc (0:ℝ) 1) (ha : a.futureOrigin (p.connection τ) n m q) :
    let X := fun w=>Gr.push (absoluteInsertReidx n) (absoluteTimeForm n m (a.pullback n).2 w)
    let Y := fun w=>Gr.scalar (p.prefixScalar q n w τ a)*p.normalizedPrefix q n w τ a
    (∀ w, absoluteTimeChronological n m w → X w=Y w) ∨
    (∀ w, absoluteTimeChronological n m w → X w=-Y w) := by
  intro X Y
  obtain ⟨hr,labels,hcase⟩ := ha
  let r := a.motions
  rcases hcase with ⟨hd,hs,suffix,hq'⟩|⟨hr',k,hd,hs,suffix,hq'⟩
  · have hf (w : ℤ→ℝ) (hw : absoluteTimeChronological n m w) :=
      p.prefixCurvatureForm_eq hdist n r m hr labels suffix (congrArg TraceChart.n hq' |>.trans hq) w hw τ
    have hg (w : ℤ→ℝ) : p.prefixCurvatureForm q n r w τ=Y w := by
      unfold Y prefixScalar normalizedPrefix
      rw [ite_eq_left hd,ite_eq_left hd,←Gr.one_eq_scalar,one_mul]
    rcases signed_absolute_lift_fixed hs n r m with h|h
    · left
      intro w hw
      have he := h w
      change X w=_ at he
      dsimp only at he
      rw [he,hf w hw,hq',hg]
    · right
      intro w hw
      have he := h w
      change X w=-_ at he
      dsimp only at he
      rw [he,hf w hw,hq',hg]
  · have hf (w : ℤ→ℝ) (hw : absoluteTimeChronological n m w) :=
      p.prefixWeightedBody_eq hdist n r m hr' labels suffix ((congrArg TraceChart.n hq').trans hq) w hw τ k
    rcases signed_absolute_lift_fixed hs n r m with h|h
    · left
      intro w hw
      have he := h w
      change X w=_ at he
      dsimp only at he
      rw [hf w hw,hq'] at he
      unfold Y prefixScalar normalizedPrefix
      cases k <;> simp [hd,SingleLetter.factorDegree] at *
      all_goals exact he
    · right
      intro w hw
      have he := h w
      change X w=-_ at he
      dsimp only at he
      rw [hf w hw,hq'] at he
      unfold Y prefixScalar normalizedPrefix
      cases k <;> simp [hd,SingleLetter.factorDegree] at *
      all_goals exact he


end CurvatureParameters


namespace PathCalculus

omit [DecidableEq G] [PseudoMetricSpace G] [Group G] in
def prefixPositions (r : ℕ) : List (SingleLetter G) → List (ℕ×ℕ)
  | [] => []
  | .translate _::l => prefixPositions r l
  | .curvature::l => (r,2)::prefixPositions r l
  | .interval k u::l => (r,(SingleLetter.interval k u : SingleLetter G).factorDegree)::prefixPositions (r+1) l

omit [DecidableEq G] [PseudoMetricSpace G] in
theorem prefixFactors_positions (C : ChartConnection G) (n r : ℕ) (p : TraceChart G)
    (l : List (SingleLetter G)) (hp : p.n=n+r) :
    (prefixFactors r (deferredGradedBodies (compileTraceGraded C p l))).map (fun a=>(a.motions,a.degree))=prefixPositions r l := by
  induction l generalizing p r with
  | nil => rfl
  | cons a l ih =>
    rcases p with ⟨d,labels⟩
    change d=n+r at hp
    subst d
    cases a with
    | translate g => exact ih r ⟨n+r,fun i=>g⁻¹*labels i⟩ rfl
    | curvature =>
      let body := WordBody.multiplication (Gr.d (C.form (n+r) labels))
      let l' := compileTraceGraded C ⟨n+r,labels⟩ l
      change (r,2) :: (prefixFactors (r+(body.flipList (wordExtractions (l'.map Prod.snd))).motionCount)
        (deferredGradedBodies l')).map (fun a=>(a.motions,a.degree))=(r,2)::prefixPositions r l
      rw [WordBody.flipList_motionCount]
      exact congrArg (List.cons (r,2)) (ih r ⟨n+r,labels⟩ rfl)
    | interval k u =>
      let body := weightedBody (chartAxes (n+r)) (n+r:ℕ) (C.coeff (n+r+1) (Fin.snoc labels 1)) k
      let l' := compileTraceGraded C ⟨n+r+1,Fin.snoc labels 1⟩ l
      change (r,(SingleLetter.interval k u : SingleLetter G).factorDegree) ::
        (prefixFactors (r+(body.flipList (wordExtractions (l'.map Prod.snd))).motionCount)
          (deferredGradedBodies l')).map (fun a=>(a.motions,a.degree))=
          (r,(SingleLetter.interval k u : SingleLetter G).factorDegree)::prefixPositions (r+1) l
      rw [WordBody.flipList_motionCount]
      exact congrArg (List.cons (r,(SingleLetter.interval k u : SingleLetter G).factorDegree))
        (ih (r+1) ⟨n+r+1,Fin.snoc labels 1⟩ rfl)

omit [DecidableEq G] [PseudoMetricSpace G] [Group G] in
theorem prefixPositions_interval_positions (r : ℕ) (l : List (SingleLetter G)) :
    ((prefixPositions r l).filter (fun a=>!(decide (a.2=2)))).map Prod.fst=List.range' r (intervalNumber l) := by
  induction l generalizing r with
  | nil => simp [prefixPositions,intervalNumber]
  | cons a l ih =>
    cases a with
    | translate g => exact ih r
    | curvature => simpa [prefixPositions,intervalNumber] using ih r
    | interval k u => cases k <;> simp [prefixPositions,intervalNumber,SingleLetter.factorDegree,List.range'_succ,ih]

omit [DecidableEq G] [PseudoMetricSpace G] [Group G] in
theorem prefixPositions_degree (r : ℕ) (l : List (SingleLetter G)) :
    ((prefixPositions r l).map Prod.snd).sum=traceFactorWeight l := by
  induction l generalizing r with
  | nil => rfl
  | cons a l ih => cases a <;> simp [prefixPositions,traceFactorWeight,SingleLetter.factorDegree,ih]

omit [DecidableEq G] [PseudoMetricSpace G] [Group G] in
theorem prefixPositions_range (r : ℕ) (l : List (SingleLetter G)) (a : ℕ×ℕ)
    (ha : a ∈ prefixPositions r l) : r ≤ a.1 ∧ a.1 ≤ r+intervalNumber l ∧ a.2 ≤ 2 ∧ (a.2 ≠ 2 → a.1<r+intervalNumber l) := by
  induction l generalizing r with
  | nil => simp [prefixPositions] at ha
  | cons b l ih =>
    cases b with
    | translate g => exact ih r ha
    | curvature =>
      simp only [prefixPositions,List.mem_cons] at ha
      rcases ha with rfl|ha
      · simp [intervalNumber]
      · exact ih r ha
    | interval k u =>
      simp only [prefixPositions,List.mem_cons] at ha
      rcases ha with rfl|ha
      · cases k <;> simp [intervalNumber,SingleLetter.factorDegree]
      · have h:=ih (r+1) ha
        simp [intervalNumber]
        omega

end PathCalculus


theorem listProd_signed {α : Type*} (l : List α) (f g : α → Gr ℝ)
    (h : ∀ a ∈ l,f a=g a ∨ f a=-g a) :
    (l.map f).prod=(l.map g).prod ∨ (l.map f).prod=-(l.map g).prod := by
  induction l with
  | nil => exact Or.inl rfl
  | cons a l ih =>
    have ha := h a (by simp)
    have hl := ih (fun b hb=>h b (by simp [hb]))
    simp only [List.map_cons,List.prod_cons]
    rcases ha with ha|ha <;> rcases hl with hl|hl <;> rw [ha,hl] <;> simp

theorem listProd_scalar_mul {α : Type*} (l : List α) (weight : α → ℝ) (f : α → Gr ℝ) :
    (l.map fun a=>Gr.scalar (weight a)*f a).prod=Gr.scalar ((l.map weight).prod)*(l.map f).prod := by
  induction l with
  | nil => simp [←Gr.one_eq_scalar]
  | cons a l ih =>
    simp only [List.map_cons,List.prod_cons,ih]
    have hc : f a*Gr.scalar ((l.map weight).prod)=Gr.scalar ((l.map weight).prod)*f a :=
      (Gr.scalar_commute (fun x=>Commute.all _ _) _).eq.symm
    calc _ = Gr.scalar (weight a)*(f a*Gr.scalar ((l.map weight).prod))*(l.map f).prod := by simp only [mul_assoc]
      _ = _ := by
        rw [hc,←mul_assoc,←mul_assoc]
        rw [show Gr.scalar (weight a)*Gr.scalar ((l.map weight).prod)=Gr.scalar (weight a*(l.map weight).prod) from (map_mul (Gr.scalarHom (A:=ℝ)) _ _).symm]

namespace CurvatureParameters

def normalizedPosition (p : CurvatureParameters G) (q : TraceChart G) (n : ℕ) (w : ℤ → ℝ)
    (τ : Set.Icc (0:ℝ) 1) (a : ℕ×ℕ) : Gr ℝ :=
  if a.2=2 then p.prefixCurvatureForm q n a.1 w τ else
    if a.2=1 then p.prefixIntegratedForm q n a.1 w τ else 1

def scalarPosition (p : CurvatureParameters G) (q : TraceChart G) (n : ℕ) (w : ℤ → ℝ) (τ : ℝ)
    (a : ℕ×ℕ) : ℝ := if a.2=2 then 1 else p.prefixWeight q n a.1 w τ

omit [Group G] in
theorem scalarPositions_product (p : CurvatureParameters G) (q : TraceChart G) (n r : ℕ)
    (w : ℤ → ℝ) (τ : ℝ) (l : List (SingleLetter G)) :
    ((prefixPositions r l).map (p.scalarPosition q n w τ)).prod=
      ((List.range' r (intervalNumber l)).map fun j=>p.prefixWeight q n j w τ).prod := by
  induction l generalizing r with
  | nil => rfl
  | cons a l ih =>
    cases a with
    | translate g => exact ih r
    | curvature => simpa [prefixPositions,intervalNumber,scalarPosition] using ih r
    | interval k u => cases k <;> simp [prefixPositions,intervalNumber,scalarPosition,SingleLetter.factorDegree,List.range'_succ,ih]

theorem absoluteTrace_normalized (p : CurvatureParameters G)
    (hdist : ∀ g x y : G,dist (g*x) (g*y)=dist x y) (τ : Set.Icc (0:ℝ) 1)
    (q : TraceChart G) (l : List (SingleLetter G)) (w : ℤ → ℝ)
    (hw : absoluteChronological q.n (intervalNumber l) w) (I : Finset ℤ) :
    let m := intervalNumber l
    let n := q.n
    let Q := terminalTrace q l
    |absoluteTimeForm n m (bodyFactors (deferredBodies (compileTrace (p.connection τ) q l))).prod w I|=
      (((List.range m).map fun r=>p.prefixWeight Q n r w τ).prod)*
      |((prefixPositions 0 l).map (p.normalizedPosition Q n w τ)).prod (I.image (absoluteInsertReidx n))| := by
  intro m n Q
  let L := prefixFactors 0 (deferredGradedBodies (compileTraceGraded (p.connection τ) q l))
  let X (a : PrefixFactor) := Gr.push (absoluteInsertReidx n) (absoluteTimeForm n m (a.pullback n).2 w)
  let Y (a : PrefixFactor) := Gr.scalar (p.prefixScalar Q n w τ a)*p.normalizedPrefix Q n w τ a
  have hq : Q.n=n+m := q.terminalTrace_count l
  have hpos : L.map (fun a=>(a.motions,a.degree))=prefixPositions 0 l :=
    prefixFactors_positions (p.connection τ) n 0 q l (by simp [n])
  have h (a : PrefixFactor) (ha : a ∈ L) : X a=Y a ∨ X a=-Y a :=
    p.prefixFactor_normalized_eq hdist n m Q hq a w hw.2.2 τ
      (by simpa [L,n,m,Q] using tracePrefixFactors_futureOrigin (p.connection τ) n 0 q l (by simp [n]) a ha)
  have hs := listProd_signed L X Y h
  have hTrace : Gr.push (absoluteInsertReidx n) (absoluteTimeForm n m
      (bodyFactors (deferredBodies (compileTrace (p.connection τ) q l))).prod w)=(L.map X).prod := by
    rw [←traceGradedFactors_forms (p.connection τ) q l,←traceGradedFactors_prefix]
    rw [absoluteTimeForm_listProd,map_list_prod]
    simp only [List.map_map,Function.comp_def,X,L,n]
  let Z := ((L.map fun a=>p.prefixScalar Q n w τ a).prod)
  let F := (L.map (p.normalizedPrefix Q n w τ)).prod
  have hY : (L.map Y).prod=Gr.scalar Z*F := listProd_scalar_mul L _ _
  have hZ : Z=((List.range m).map fun r=>p.prefixWeight Q n r w τ).prod := by
    unfold Z
    have he : L.map (p.prefixScalar Q n w τ)=((L.map fun a=>(a.motions,a.degree)).map (p.scalarPosition Q n w τ)) := by rw [List.map_map]; rfl
    rw [he,hpos,scalarPositions_product]
    simp [m,List.range_eq_range']
  have hF : F=((prefixPositions 0 l).map (p.normalizedPosition Q n w τ)).prod := by
    unfold F
    rw [←hpos,List.map_map]
    rfl
  have hZpos : 0 ≤ Z := by unfold Z; exact List.prod_nonneg fun x hx=>by obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx; unfold prefixScalar prefixWeight; split_ifs <;> positivity
  have he : |(L.map X).prod (I.image (absoluteInsertReidx n))|=Z*|F (I.image (absoluteInsertReidx n))| := by
    rcases hs with hh|hh <;> rw [hh,hY] <;> simp [Gr.scalar_mul_apply,abs_mul,abs_of_nonneg hZpos]
  rw [←push_absoluteInsert_image n _ I,hTrace,he,hZ,hF]

end CurvatureParameters


namespace PathCalculus

theorem physicalCuts_mono (n m : ℕ) (w : ℤ → ℝ) (hw : absoluteChronological n m w) :
    Monotone (fun i : Fin (n+m+1) => physicalCuts n w i.val) := by
  intro i j hij
  unfold physicalCuts
  dsimp only
  by_cases hi : (i.val:ℤ) < (n:ℤ)
  · rw [ite_eq_left hi]
    by_cases hj : (j.val:ℤ) < (n:ℤ)
    · rw [ite_eq_left hj]
      exact hw.1 _ _ (by omega) (by exact_mod_cast hij) hj
    · rw [ite_eq_right hj]
      by_cases he : (j.val:ℤ)=(n:ℤ)
      · rw [ite_eq_left he]
        exact hw.2.1 _ (by omega) hi
      · rw [ite_eq_right he]
        exact (hw.2.1 _ (by omega) hi).trans (hw.2.2.1 _ (by omega) (by omega))
  · rw [ite_eq_right hi,ite_eq_right (show ¬(j.val:ℤ) < (n:ℤ) by omega)]
    by_cases h0 : (i.val:ℤ)=(n:ℤ)
    · rw [ite_eq_left h0]
      by_cases h1 : (j.val:ℤ)=(n:ℤ)
      · simp [h1]
      · rw [ite_eq_right h1]
        exact hw.2.2.1 _ (by omega) (by omega)
    · rw [ite_eq_right h0,ite_eq_right (show (j.val:ℤ) ≠ (n:ℤ) by omega)]
      exact hw.2.2.2 _ _ (by omega) (by omega) (by omega)

theorem prefixTime_mono (n m : ℕ) (w : ℤ → ℝ) (hw : absoluteChronological n m w)
    (r s : ℕ) (hrs : r ≤ s) (hs : s ≤ m) : prefixTime n r w ≤ prefixTime n s w := by
  rw [←physicalCuts_at_prefixTime,←physicalCuts_at_prefixTime]
  exact physicalCuts_mono n m w hw (a := ⟨n+r,by omega⟩) (b := ⟨n+s,by omega⟩) (by simp; omega)

omit [Group G] [DecidableEq G] [PseudoMetricSpace G] in
theorem prefixPositions_length (r : ℕ) (l : List (SingleLetter G)) : (prefixPositions r l).length ≤ l.length := by
  induction l generalizing r with
  | nil => simp [prefixPositions]
  | cons a l ih =>
    cases a with
    | translate g => simpa [prefixPositions] using (ih r).trans (Nat.le_succ _)
    | curvature => simpa [prefixPositions] using Nat.succ_le_succ (ih r)
    | interval k u => simpa [prefixPositions] using Nat.succ_le_succ (ih (r+1))

omit [Group G] [DecidableEq G] [PseudoMetricSpace G] in
theorem prefixPositions_integratedTime (n m r : ℕ) (w : ℤ → ℝ) (hw : absoluteChronological n m w)
    (l : List (SingleLetter G)) (hr : r+intervalNumber l ≤ m) :
    (((prefixPositions r l).filter (fun a=>a.2=1)).map
      (fun a=>prefixTime n (a.1+1) w-prefixTime n a.1 w)).sum ≤
      prefixTime n (r+intervalNumber l) w-prefixTime n r w := by
  induction l generalizing r with
  | nil => simp [prefixPositions,intervalNumber]
  | cons a l ih =>
    cases a with
    | translate g => exact ih r hr
    | curvature => simpa [prefixPositions,intervalNumber] using ih r hr
    | interval k u =>
      have hr' : r+1+intervalNumber l ≤ m := by simp only [intervalNumber] at hr; omega
      have h := ih (r+1) hr'
      have hstep := prefixTime_step_le n r m (by omega) w hw.2.2
      rw [show r+1+intervalNumber l=r+intervalNumber l+1 by omega] at h
      cases k <;> simp [prefixPositions,intervalNumber,SingleLetter.factorDegree,←Nat.add_assoc] <;> linarith

theorem absoluteInsert_distinct (n i : ℤ) : absoluteInsertReidx n i ≠ n := by
  unfold absoluteInsertReidx
  dsimp
  split_ifs <;> omega

theorem absoluteInsert_chartAxes (n m : ℕ) (I : Finset ℤ) (hI : I⊆chartAxes (n+m)) :
    I.image (absoluteInsertReidx n) ⊆ chartAxes (n+m+1) := by
  intro i hi
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
  have hj' := Finset.mem_Ico.mp (hI hj)
  apply Finset.mem_Ico.mpr
  unfold absoluteInsertReidx
  dsimp
  split_ifs <;> omega

end PathCalculus

namespace CurvatureParameters

omit [Group G] in
theorem prefixWeights_product (p : CurvatureParameters G) (q : TraceChart G) (n r k : ℕ)
    (w : ℤ → ℝ) (τ : Set.Icc (0:ℝ) 1) :
    ((List.range' r k).map fun j=>p.prefixWeight q n j w τ).prod =
      Real.exp (∫ s in prefixTime n r w..prefixTime n (r+k) w,
        p.motionRate q.labels (fun i=>physicalCuts n w i.val-s) τ) := by
  let f := fun s=>p.motionRate q.labels (fun i=>physicalCuts n w i.val-s) τ
  have hf : Continuous f := (p.motionRate_continuous q.labels _ (abs_le.mpr ⟨by linarith [τ.property.1],τ.property.2⟩)).comp
    (continuous_pi fun _=>continuous_const.sub continuous_id)
  induction k generalizing r with
  | zero => simp
  | succ k ih =>
    rw [List.range'_succ,List.map_cons,List.prod_cons,ih,prefixWeight,←Real.exp_add]
    rw [intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)]
    rw [show r+1+k=r+(k+1) by omega]

end CurvatureParameters


structure CoefficientTerm where
  omega : List ℕ
  timed : List ℕ
  integrated : List ℕ

def coefficientTerms : List (ℕ×ℕ) → List CoefficientTerm
  | [] => [⟨[],[],[]⟩]
  | (r,d)::l =>
      if d=2 then (coefficientTerms l).map (fun a=>{a with omega:=r::a.omega}) ++
        (if r=0 then [] else (coefficientTerms l).map (fun a=>{a with timed:=r::a.timed}))
      else if d=1 then (coefficientTerms l).map (fun a=>{a with integrated:=r::a.integrated})
      else coefficientTerms l

def CoefficientTerm.form (a : CoefficientTerm) (Ω B U : ℕ → Gr ℝ) : Gr ℝ :=
    (a.omega.map Ω).prod*(a.timed.map B).prod*(a.integrated.map U).prod

def coefficientPositionForm (Ω B U : ℕ → Gr ℝ) (a : ℕ×ℕ) : Gr ℝ :=
  if a.2=2 then Ω a.1+(if a.1=0 then 0 else B a.1)
  else if a.2=1 then U a.1 else 1

theorem even_degree_commute (f : Gr ℝ) (hf : Novikov.FormDegree f 2) (g : Gr ℝ) : Commute f g := by
  apply Gr.even_commute (Gr.Central.of_comm _)
  ext I
  rw [Gr.bar_apply]
  by_cases h : I.card=2
  · simp [h]
  · simp [hf I h]

theorem even_list_prod_commute (l : List ℕ) (f : ℕ → Gr ℝ)
    (hf : ∀ r,Novikov.FormDegree (f r) 2) (g : Gr ℝ) : Commute (l.map f).prod g := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simpa only [List.map_cons,List.prod_cons] using (even_degree_commute _ (hf a) g).mul_left ih

theorem CoefficientTerm.form_prepend_omega (a : CoefficientTerm) (Ω B U : ℕ → Gr ℝ) (r : ℕ) :
    ({a with omega:=r::a.omega} : CoefficientTerm).form Ω B U=Ω r*a.form Ω B U := by
  simp [form,mul_assoc]

theorem CoefficientTerm.form_prepend_timed (a : CoefficientTerm) (Ω B U : ℕ → Gr ℝ)
    (hΩ : ∀ r,Novikov.FormDegree (Ω r) 2) (r : ℕ) :
    ({a with timed:=r::a.timed} : CoefficientTerm).form Ω B U=B r*a.form Ω B U := by
  simp only [form,List.map_cons,List.prod_cons]
  rw [←mul_assoc _ (B r),(even_list_prod_commute a.omega Ω hΩ (B r)).eq]
  simp [mul_assoc]

theorem CoefficientTerm.form_prepend_integrated (a : CoefficientTerm) (Ω B U : ℕ → Gr ℝ)
    (hΩ : ∀ r,Novikov.FormDegree (Ω r) 2) (hB : ∀ r,Novikov.FormDegree (B r) 2) (r : ℕ) :
    ({a with integrated:=r::a.integrated} : CoefficientTerm).form Ω B U=U r*a.form Ω B U := by
  simp only [form,List.map_cons,List.prod_cons]
  rw [←mul_assoc _ (U r),((even_list_prod_commute a.omega Ω hΩ (U r)).mul_left
    (even_list_prod_commute a.timed B hB (U r))).eq]
  simp [mul_assoc]

theorem listSum_left_mul {α : Type*} (l : List α) (f : α → Gr ℝ) (g : Gr ℝ) :
    (l.map fun a=>g*f a).sum=g*(l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih,mul_add]

theorem coefficientTerms_expansion (l : List (ℕ×ℕ)) (Ω B U : ℕ → Gr ℝ)
    (hΩ : ∀ r,Novikov.FormDegree (Ω r) 2) (hB : ∀ r,Novikov.FormDegree (B r) 2) :
    (l.map (coefficientPositionForm Ω B U)).prod=((coefficientTerms l).map (fun a=>a.form Ω B U)).sum := by
  induction l with
  | nil => simp [coefficientTerms,CoefficientTerm.form]
  | cons a l ih =>
    rcases a with ⟨r,d⟩
    by_cases hd : d=2
    · by_cases hr : r=0
      · simp [coefficientTerms,coefficientPositionForm,hd,hr,ih,List.map_map,Function.comp_def,
          CoefficientTerm.form_prepend_omega,listSum_left_mul]
      · simp [coefficientTerms,coefficientPositionForm,hd,hr,ih,List.map_map,Function.comp_def,
          CoefficientTerm.form_prepend_omega,CoefficientTerm.form_prepend_timed,hΩ,listSum_left_mul,add_mul]
    · by_cases h1 : d=1
      · simp [coefficientTerms,coefficientPositionForm,h1,ih,List.map_map,Function.comp_def,
          CoefficientTerm.form_prepend_integrated,hΩ,hB,listSum_left_mul]
      · simp [coefficientTerms,coefficientPositionForm,hd,h1,ih]

theorem coefficientTerms_length (l : List (ℕ×ℕ)) : (coefficientTerms l).length ≤ 2^l.length := by
  induction l with
  | nil => simp [coefficientTerms]
  | cons a l ih =>
    rcases a with ⟨r,d⟩
    simp only [coefficientTerms,List.length_cons,pow_succ]
    split_ifs <;> (try simp only [List.length_map,List.length_append,List.length_nil]) <;> omega


theorem coefficientTerms_mixed_degree (l : List (ℕ×ℕ)) (h : ∀ a∈l,a.2≤2)
    (a : CoefficientTerm) (ha : a∈coefficientTerms l) :
    2*a.omega.length+2*a.timed.length+a.integrated.length=(l.map Prod.snd).sum := by
  induction l generalizing a with
  | nil => simp [coefficientTerms] at ha; subst a; rfl
  | cons b l ih =>
    rcases b with ⟨r,d⟩
    have hd := h (r,d) (by simp)
    have hl : ∀ b∈l,b.2≤2 := fun b hb=>h _ (by simp [hb])
    simp only [List.map_cons,List.sum_cons]
    by_cases h2 : d=2
    · simp only [coefficientTerms,h2,ite_true,List.mem_append] at ha
      rcases ha with ha|ha
      · obtain ⟨a',ha',rfl⟩ := List.mem_map.mp ha
        have := ih hl a' ha'
        simp only [List.length_cons]
        omega
      · split_ifs at ha
        · simp at ha
        · obtain ⟨a',ha',rfl⟩ := List.mem_map.mp ha
          have := ih hl a' ha'
          simp only [List.length_cons]
          omega
    · by_cases h1 : d=1
      · simp only [coefficientTerms,h1,ite_true] at ha
        obtain ⟨a',ha',rfl⟩ := List.mem_map.mp ha
        have := ih hl a' ha'
        simp only [List.length_cons]
        omega
      · simp only [coefficientTerms,h2,h1,ite_false] at ha
        have := ih hl a ha
        omega

theorem coefficientTerms_integrated (l : List (ℕ×ℕ)) (a : CoefficientTerm) (ha : a∈coefficientTerms l) :
    a.integrated=(l.filter (fun b=>b.2=1)).map Prod.fst := by
  induction l generalizing a with
  | nil => simp [coefficientTerms] at ha; subst a; rfl
  | cons b l ih =>
    rcases b with ⟨r,d⟩
    by_cases h2 : d=2
    · simp only [coefficientTerms,h2,ite_true,List.mem_append] at ha
      rcases ha with ha|ha
      · obtain ⟨a',ha',rfl⟩ := List.mem_map.mp ha
        simpa [h2] using ih a' ha'
      · split_ifs at ha
        · simp at ha
        · obtain ⟨a',ha',rfl⟩ := List.mem_map.mp ha
          simpa [h2] using ih a' ha'
    · by_cases h1 : d=1
      · simp only [coefficientTerms,h1,ite_true] at ha
        obtain ⟨a',ha',rfl⟩ := List.mem_map.mp ha
        simp [h1,ih a' ha']
      · simp only [coefficientTerms,h2,h1,ite_false] at ha
        simpa [h1] using ih a ha


namespace CurvatureParameters

def extendedOmega (p : CurvatureParameters G) (q : TraceChart G) (n m : ℕ) (w : ℤ → ℝ)
    (τ : Set.Icc (0:ℝ) 1) (r : ℕ) : Gr ℝ :=
  p.absoluteOmega (Fin.snoc q.labels (q.labels (Fin.last q.n)))
    (Fin.snoc (fun i=>physicalCuts n w i.val) (prefixTime n m w)) τ (prefixTime n r w)

def extendedTimedBeta (p : CurvatureParameters G) (q : TraceChart G) (n m : ℕ) (w : ℤ → ℝ)
    (τ : Set.Icc (0:ℝ) 1) (r : ℕ) : Gr ℝ :=
  Gr.dv ((n+r:ℕ):ℤ)*Gr.oneForm (p.absoluteBeta (Fin.snoc q.labels (q.labels (Fin.last q.n)))
    (Fin.snoc (fun i=>physicalCuts n w i.val) (prefixTime n m w)) τ (prefixTime n r w))

def extendedIntegratedBeta (p : CurvatureParameters G) (q : TraceChart G) (n m : ℕ) (w : ℤ → ℝ)
    (τ : Set.Icc (0:ℝ) 1) (r : ℕ) : Gr ℝ :=
  p.absoluteIntegratedBeta (Fin.snoc q.labels (q.labels (Fin.last q.n)))
    (Fin.snoc (fun i=>physicalCuts n w i.val) (prefixTime n m w)) τ
    (prefixTime n r w) (prefixTime n (r+1) w)

theorem extendedIntegratedBeta_eq (p : CurvatureParameters G) (q : TraceChart G) (n m r : ℕ)
    (w : ℤ → ℝ) (hw : absoluteChronological n m w) (τ : Set.Icc (0:ℝ) 1) (hr : r < m) :
    p.extendedIntegratedBeta q n m w τ r=
      p.absoluteIntegratedBeta q.labels (fun i=>physicalCuts n w i.val) τ
        (prefixTime n r w) (prefixTime n (r+1) w) := by
  unfold extendedIntegratedBeta absoluteIntegratedBeta
  congr 1
  funext i
  refine intervalIntegral.integral_congr fun s hs=>p.absoluteBeta_snoc_future _ _ _ _ _ _ ?_ i
  rw [Set.uIcc_of_le (prefixTime_step_le n r m hr w hw.2.2)] at hs
  exact hs.2.trans (prefixTime_mono n m w hw (r+1) m (by omega) le_rfl)

theorem normalizedPosition_extended (p : CurvatureParameters G) (q : TraceChart G)
    (n m : ℕ) (w : ℤ → ℝ) (hw : absoluteChronological n m w) (τ : Set.Icc (0:ℝ) 1)
    (a : ℕ×ℕ) (ha : a.1 ≤ m) (ha' : a.2=1 → a.1 < m) :
    p.normalizedPosition q n w τ a=omitAxisHom n (coefficientPositionForm
      (p.extendedOmega q n m w τ) (p.extendedTimedBeta q n m w τ) (p.extendedIntegratedBeta q n m w τ) a) := by
  have htime := prefixTime_mono n m w hw _ _ ha le_rfl
  unfold normalizedPosition coefficientPositionForm
  by_cases h2 : a.2=2
  · rw [ite_eq_left h2,ite_eq_left h2]
    unfold prefixCurvatureForm extendedOmega
    rw [map_add,p.absoluteOmega_snoc_future _ _ _ _ _ _ htime]
    change Gr.omitAxis n _ + _ = Gr.omitAxis n _ + _
    congr 1
    by_cases hr : a.1=0
    · simp [hr]
    · rw [ite_eq_right hr,ite_eq_right hr,extendedTimedBeta,map_mul,omitAxisHom_dv,ite_eq_right (show ((n+a.1:ℕ):ℤ) ≠ n by omega)]
      congr 3
      funext i
      exact (p.absoluteBeta_snoc_future _ _ _ _ _ _ htime i).symm
  · rw [ite_eq_right h2,ite_eq_right h2]
    by_cases h1 : a.2=1
    · rw [ite_eq_left h1,ite_eq_left h1]
      unfold prefixIntegratedForm
      rw [p.extendedIntegratedBeta_eq q n m a.1 w hw τ (ha' h1)]
      rfl
    · simp [h1]

theorem normalizedPosition_extended_sublist_product (p : CurvatureParameters G) (q : TraceChart G)
    (n : ℕ) (w : ℤ → ℝ) (l : List (SingleLetter G)) (hw : absoluteChronological n (intervalNumber l) w)
    (τ : Set.Icc (0:ℝ) 1) (I : Finset ℤ) (L : List (ℕ×ℕ)) (hL : L.Sublist (prefixPositions 0 l)) :
    let m := intervalNumber l
    let Ω := p.extendedOmega q n m w τ
    let B := p.extendedTimedBeta q n m w τ
    let U := p.extendedIntegratedBeta q n m w τ
    (L.map (p.normalizedPosition q n w τ)).prod (I.image (absoluteInsertReidx n))=
      (L.map (coefficientPositionForm Ω B U)).prod (I.image (absoluteInsertReidx n)) := by
  intro m Ω B U
  have he : L.map (p.normalizedPosition q n w τ)=
      (L.map (coefficientPositionForm Ω B U)).map (omitAxisHom n) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro a ha
    have h := prefixPositions_range 0 l a (hL.subset ha)
    exact p.normalizedPosition_extended q n m w hw τ a (by simpa [m] using h.2.1)
      (fun h1=>by simpa [m] using h.2.2.2 (by omega))
  rw [he,←map_list_prod]
  change Gr.omitAxis n _ _=_
  rw [Gr.omitAxis_apply,ite_eq_right]
  intro hi
  obtain ⟨i,_,he⟩ := Finset.mem_image.mp hi
  exact absoluteInsert_distinct n i he

theorem normalizedPosition_extended_product (p : CurvatureParameters G) (q : TraceChart G)
    (n : ℕ) (w : ℤ → ℝ) (l : List (SingleLetter G)) (hw : absoluteChronological n (intervalNumber l) w)
    (τ : Set.Icc (0:ℝ) 1) (I : Finset ℤ) :
    let m := intervalNumber l
    let Ω := p.extendedOmega q n m w τ
    let B := p.extendedTimedBeta q n m w τ
    let U := p.extendedIntegratedBeta q n m w τ
    ((prefixPositions 0 l).map (p.normalizedPosition q n w τ)).prod (I.image (absoluteInsertReidx n))=
      ((prefixPositions 0 l).map (coefficientPositionForm Ω B U)).prod (I.image (absoluteInsertReidx n)) := by
  exact p.normalizedPosition_extended_sublist_product q n w l hw τ I _ (List.Sublist.refl _)


omit [Group G] [DecidableEq G] [PseudoMetricSpace G] in
theorem extendedCuts_mono (q : TraceChart G) (n m : ℕ) (w : ℤ → ℝ) (hq : q.n=n+m)
    (hw : absoluteChronological n m w) :
    Monotone (Fin.snoc (fun i : Fin q.n=>physicalCuts n w i.val) (prefixTime n m w)) := by
  rcases q with ⟨d,labels⟩
  change d=n+m at hq
  subst d
  convert physicalCuts_mono n m w hw using 1
  funext i
  refine Fin.lastCases ?_ (fun j=>?_) i
  · simpa using (physicalCuts_at_prefixTime n m w).symm
  · simp

end CurvatureParameters


theorem abs_listSum_apply {α : Type*} (l : List α) (f : α → Gr ℝ) (I : Finset ℤ)
    (C : ℝ) (_hC : 0 ≤ C) (h : ∀ a∈l,|f a I| ≤ C) : |(l.map f).sum I| ≤ l.length*C := by
  induction l with
  | nil => simp
  | cons a l ih =>
      simp only [List.map_cons,List.sum_cons,Gr.add_apply,List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
      calc _ ≤ |f a I|+|(l.map f).sum I| := abs_add_le _ _
        _ ≤ C+(l.length:ℝ)*C := add_le_add (h a (by simp)) (ih fun a ha=>h a (by simp [ha]))
        _ = _ := add_comm _ _

namespace PathCalculus

def extendedIndex (q : TraceChart G) (i : ℤ) : Fin (q.n+1) :=
  ⟨i.toNat % (q.n+1),Nat.mod_lt _ (Nat.succ_pos _)⟩

omit [Group G] [DecidableEq G] [PseudoMetricSpace G] in
theorem extendedIndex_val (q : TraceChart G) (i : ℤ) (hi : i ∈ chartAxes (q.n+1)) :
    ((extendedIndex q i).val:ℤ)=i := by
  have h := Finset.mem_Ico.mp hi
  change ((i.toNat % (q.n+1):ℕ):ℤ)=i
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

def extendedJump (q : TraceChart G) (i : ℤ) : ℝ :=
  let labels : Fin (q.n+1+1) → G := Fin.snoc q.labels (q.labels (Fin.last q.n))
  1+dist (labels (extendedIndex q i).castSucc) (labels (extendedIndex q i).succ)

omit [Group G] [DecidableEq G] in
theorem extendedJump_nonneg (q : TraceChart G) (i : ℤ) : 0 ≤ extendedJump q i := by
  unfold extendedJump
  positivity

end PathCalculus

theorem sublist_sum_map_le {α : Type*} {L M : List α} (h : L.Sublist M)
    (f : α → ℝ) (hf : ∀ a∈M,0 ≤ f a) : (L.map f).sum ≤ (M.map f).sum := by
  induction h with
  | slnil => simp
  | cons a h ih =>
    simp only [List.map_cons,List.sum_cons]
    have h0 := hf a (by simp)
    have hh := ih (fun b hb=>hf b (by simp [hb]))
    linarith
  | cons_cons a h ih =>
    simp only [List.map_cons,List.sum_cons]
    exact add_le_add le_rfl (ih (fun b hb=>hf b (by simp [hb])))

omit [Group G] [DecidableEq G] [PseudoMetricSpace G] in
theorem prefixPositions_sublist_integratedTime (n m : ℕ) (w : ℤ → ℝ) (hw : absoluteChronological n m w)
    (l : List (SingleLetter G)) (hm : intervalNumber l=m)
    (M : List (ℕ×ℕ)) (hM : M.Sublist (prefixPositions 0 l)) :
    ((M.filter (fun a=>a.2=1)).map (fun a=>prefixTime n (a.1+1) w-prefixTime n a.1 w)).sum ≤
      prefixTime n m w := by
  have hf := hM.filter (fun a=>a.2=1)
  have h := sublist_sum_map_le hf (fun a=>prefixTime n (a.1+1) w-prefixTime n a.1 w) (by
    intro a ha
    have h := List.mem_filter.mp ha
    have hd : a.2=1 := of_decide_eq_true h.2
    have hr := (prefixPositions_range 0 l a h.1).2.2.2 (by omega)
    apply sub_nonneg.mpr
    exact prefixTime_step_le n a.1 m (by simpa [hm] using hr) w hw.2.2)
  exact h.trans (by simpa [hm,prefixTime] using prefixPositions_integratedTime n m 0 w hw l (by simp [hm]))

theorem scoreConnection_normalizedSublist_limit {H A : Type*} [Group H] [Fintype A]
    [DecidableEq H] [MeasurableSpace H] [MeasurableSingletonClass H]
    (P : Group.Generators H A) (cG : ℝ)
    (hrow : ∀ r : ℝ,1 ≤ r → ∀ (S : Finset H) (j : S),letI := P.normedGroup;
      ∑ i : S,scoreKernel r i j ≤ Real.exp (cG*r))
    (η : ℝ) (hη0 : 0<η) (hη1 : η ≤ 1/1000) (ζ : ℝ) (hζ : 0<ζ) (Tstar : ℝ) (hT : 0 ≤ Tstar) :
    ∀ᶠ L : ℕ in atTop, ∃ D : ℝ,0 ≤ D ∧ ∀ᶠ n : ℕ in atTop,
      ∃ hL : (1:ℝ) ≤ L,∃ hn : (0:ℝ)<n,∃ J : ℕ,∃ hJ : dyadicRadius L n J ≤ 1/32,
      0<J ∧ (1/64:ℝ)<dyadicRadius L n J ∧ 1/32<dyadicRadius L n (J+1) ∧ letI := P.normedGroup
      let p := CurvatureParameters.ofScore P cG L n hL hn η hη0 hη1 J hJ
      ∀ (q : TraceChart H) (l : List (SingleLetter H)) (w : ℤ → ℝ),
      let m := intervalNumber l
      let Q := terminalTrace q l
      absoluteChronological q.n m w → prefixTime q.n m w ≤ Tstar →
      ∀ (τ : Set.Icc (0:ℝ) 1) (I : Finset ℤ), I⊆chartAxes (q.n+m) →
      ∀ (M : List (ℕ×ℕ)), M.Sublist (prefixPositions 0 l) → I.card=(M.map Prod.snd).sum →
      |(M.map (p.normalizedPosition Q q.n w τ)).prod (I.image (absoluteInsertReidx q.n))| ≤
      ((2:ℝ)^l.length*(4:ℝ)^I.card*Real.exp (D*(n:ℝ)^(1/4:ℝ))*coefficientPower ζ n I.card*
        ∏ i ∈ I.image (absoluteInsertReidx q.n), extendedJump Q i) := by
  filter_upwards [scoreConnection_weightedCoefficient_absolute_limit P cG hrow η hη0 hη1 ζ hζ Tstar hT] with L hL
  obtain ⟨D,hD,hL⟩ := hL
  refine ⟨D,hD,?_⟩
  filter_upwards [hL] with n hn
  obtain ⟨hL',hn',J,hJ,hJpos,hJlo,hJhi,hSharp⟩ := hn
  refine ⟨hL',hn',J,hJ,hJpos,hJlo,hJhi,?_⟩
  let := P.normedGroup
  let p := CurvatureParameters.ofScore P cG L n hL' hn' η hη0 hη1 J hJ
  dsimp only
  intro q l w hw htime τ I hI M hM hcard
  let m := intervalNumber l
  let Q := terminalTrace q l
  let K := I.image (absoluteInsertReidx q.n)
  let Ω := p.extendedOmega Q q.n m w τ
  let B := p.extendedTimedBeta Q q.n m w τ
  let U := p.extendedIntegratedBeta Q q.n m w τ
  let C := (4:ℝ)^I.card*Real.exp (D*(n:ℝ)^(1/4:ℝ))*coefficientPower ζ n I.card*
        ∏ i ∈ K,extendedJump Q i
  have hC : 0 ≤ C := by
    unfold C coefficientPower
    exact mul_nonneg (by positivity) (Finset.prod_nonneg fun i _=>extendedJump_nonneg Q i)
  have hQ : Q.n=q.n+m := q.terminalTrace_count l
  have hK : K⊆chartAxes (Q.n+1) := by rw [hQ]; exact absoluteInsert_chartAxes _ _ I hI
  have hKcard : K.card=I.card := Finset.card_image_of_injective _ (absoluteInsertReidx_injective _)
  have hΩ (r : ℕ) : Novikov.FormDegree (Ω r) 2 := p.absoluteOmega_degree _ _ _ _
  have hB (r : ℕ) : Novikov.FormDegree (B r) 2 := formDegree_mul (formDegree_dv _) (formDegree_oneForm _)
  have hTerm (a : CoefficientTerm) (ha : a∈coefficientTerms M) : |a.form Ω B U K| ≤ C := by
    let s := fun r=>prefixTime q.n r w
    let x := fun r=>prefixTime q.n (r+1) w
    have hDeg := coefficientTerms_mixed_degree M
      (fun a ha=>(prefixPositions_range 0 l a (hM.subset ha)).2.2.1) a ha
    rw [←hcard,←hKcard] at hDeg
    have hInt := coefficientTerms_integrated M a ha
    have hBounds (j : Fin a.integrated.length) : s a.integrated[j.val] ≤ x a.integrated[j.val] := by
      let r := a.integrated[j.val]
      have hj : r∈a.integrated := List.getElem_mem _
      rw [hInt] at hj
      obtain ⟨b,hb,hbe⟩ := List.mem_map.mp hj
      have hb' := List.mem_filter.mp hb
      have hRange := prefixPositions_range 0 l b (hM.subset hb'.1)
      have h1 : b.2=1 := of_decide_eq_true hb'.2
      change s r ≤ x r
      rw [←hbe]
      exact prefixTime_step_le q.n b.1 m (by have := hRange.2.2.2 (by omega); simpa [m] using this) w hw.2.2
    have hSum : ∑ j : Fin a.integrated.length,(x a.integrated[j.val]-s a.integrated[j.val]) ≤ Tstar := by
      rw [←List.sum_ofFn,show (List.ofFn fun j : Fin a.integrated.length=>x a.integrated[j.val]-s a.integrated[j.val])=
        a.integrated.map (fun r=>x r-s r) from List.ofFn_getElem_eq_map a.integrated (fun r=>x r-s r),hInt,List.map_map]
      have h := prefixPositions_sublist_integratedTime q.n m w hw l rfl M hM
      simpa [s,x,Function.comp_def] using h.trans htime
    have hh := hSharp (Fin.snoc Q.labels (Q.labels (Fin.last Q.n)))
      (Fin.snoc (fun i=>physicalCuts q.n w i.val) (prefixTime q.n m w))
      (CurvatureParameters.extendedCuts_mono Q q.n m w hQ hw) τ
      (fun j=>s a.omega[j.val]) (fun j=>s a.timed[j.val]) (fun j=>((q.n+a.timed[j.val]:ℕ):ℤ))
      (fun j=>s a.integrated[j.val]) (fun j=>x a.integrated[j.val]) hBounds hSum K
      (extendedIndex Q) (fun i hi=>extendedIndex_val Q i (hK hi)) hDeg.symm
    change |((List.ofFn fun j : Fin a.omega.length=>Ω a.omega[j.val]).prod*
      (List.ofFn fun j : Fin a.timed.length=>B a.timed[j.val]).prod*
      (List.ofFn fun j : Fin a.integrated.length=>U a.integrated[j.val]).prod : Gr ℝ) K| ≤
      (4:ℝ)^K.card*Real.exp (D*(n:ℝ)^(1/4:ℝ))*coefficientPower ζ n K.card*∏ i ∈ K,extendedJump Q i at hh
    rw [List.ofFn_getElem_eq_map,List.ofFn_getElem_eq_map,List.ofFn_getElem_eq_map,hKcard] at hh
    exact hh
  have hb := abs_listSum_apply (coefficientTerms M) (fun a=>a.form Ω B U) K C hC hTerm
  have hlen : ((coefficientTerms M).length:ℝ) ≤ (2:ℝ)^l.length := by
    exact_mod_cast (coefficientTerms_length M).trans
      (Nat.pow_le_pow_right (by norm_num) (hM.length_le.trans (prefixPositions_length 0 l)))
  have hFinal := hb.trans (mul_le_mul_of_nonneg_right hlen hC)
  rw [p.normalizedPosition_extended_sublist_product Q q.n w l hw τ I M hM,coefficientTerms_expansion _ Ω B U hΩ hB]
  simpa only [C,mul_assoc] using hFinal

theorem scoreConnection_normalizedCoefficient_limit {H A : Type*} [Group H] [Fintype A]
    [DecidableEq H] [MeasurableSpace H] [MeasurableSingletonClass H]
    (P : Group.Generators H A) (cG : ℝ)
    (hrow : ∀ r : ℝ,1 ≤ r → ∀ (S : Finset H) (j : S),letI := P.normedGroup;
      ∑ i : S,scoreKernel r i j ≤ Real.exp (cG*r))
    (η : ℝ) (hη0 : 0<η) (hη1 : η ≤ 1/1000) (ζ : ℝ) (hζ : 0<ζ) (Tstar : ℝ) (hT : 0 ≤ Tstar) :
    ∀ᶠ L : ℕ in atTop, ∃ D : ℝ,0 ≤ D ∧ ∀ᶠ n : ℕ in atTop,
      ∃ hL : (1:ℝ) ≤ L,∃ hn : (0:ℝ)<n,∃ J : ℕ,∃ hJ : dyadicRadius L n J ≤ 1/32,
      0<J ∧ (1/64:ℝ)<dyadicRadius L n J ∧ 1/32<dyadicRadius L n (J+1) ∧ letI := P.normedGroup
      let p := CurvatureParameters.ofScore P cG L n hL hn η hη0 hη1 J hJ
      ∀ (q : TraceChart H) (l : List (SingleLetter H)) (w : ℤ → ℝ),
      let m := intervalNumber l
      let Q := terminalTrace q l
      absoluteChronological q.n m w → prefixTime q.n m w ≤ Tstar →
      ∀ (τ : Set.Icc (0:ℝ) 1) (I : Finset ℤ), I⊆chartAxes (q.n+m) →
      |absoluteTimeForm q.n m (bodyFactors (deferredBodies (compileTrace (p.connection τ) q l))).prod w I| ≤
      Real.exp (∫ s in 0..prefixTime q.n m w,p.motionRate Q.labels (fun i=>physicalCuts q.n w i.val-s) τ) *
      ((2:ℝ)^l.length*(4:ℝ)^I.card*Real.exp (D*(n:ℝ)^(1/4:ℝ))*coefficientPower ζ n I.card*
        ∏ i ∈ I.image (absoluteInsertReidx q.n), extendedJump Q i) := by
  filter_upwards [scoreConnection_normalizedSublist_limit P cG hrow η hη0 hη1 ζ hζ Tstar hT] with L hL
  obtain ⟨D,hD,hL⟩ := hL
  refine ⟨D,hD,?_⟩
  filter_upwards [hL] with n hn
  obtain ⟨hL',hn',J,hJ,hJpos,hJlo,hJhi,hSub⟩ := hn
  refine ⟨hL',hn',J,hJ,hJpos,hJlo,hJhi,?_⟩
  let := P.normedGroup
  let p := CurvatureParameters.ofScore P cG L n hL' hn' η hη0 hη1 J hJ
  dsimp only
  intro q l w hw htime τ I hI
  let m := intervalNumber l
  let Q := terminalTrace q l
  by_cases hcard : I.card=traceFactorWeight l
  · have h := hSub q l w hw htime τ I hI (prefixPositions 0 l) (List.Sublist.refl _)
      (by rw [prefixPositions_degree]; exact hcard)
    rw [p.absoluteTrace_normalized (fun g x y=>dist_mul_left g x y) τ q l w hw I]
    rw [show ((List.range (intervalNumber l)).map fun r=>p.prefixWeight (terminalTrace q l) q.n r w τ).prod=
      Real.exp (∫ s in 0..prefixTime q.n m w,p.motionRate Q.labels (fun i=>physicalCuts q.n w i.val-s) τ) by
      rw [List.range_eq_range',p.prefixWeights_product]; simp [m,Q,prefixTime]]
    exact mul_le_mul_of_nonneg_left h (Real.exp_nonneg _)
  · rw [traceGradedFactors_absolute_degree (p.connection τ) q l w I (by exact_mod_cast hcard),abs_zero]
    unfold coefficientPower
    exact mul_nonneg (Real.exp_nonneg _) (mul_nonneg (by positivity) (Finset.prod_nonneg fun i _=>extendedJump_nonneg _ i))


theorem homogeneous_bar (f : Gr ℝ) (k : ℕ) (hf : Novikov.FormDegree f k) :
    Gr.bar f = (-1 : ℤ)^k • f := by
  ext I
  rw [Gr.bar_apply,Gr.smul_apply]
  by_cases h : I.card=k
  · rw [h]
  · simp [hf I h]

theorem homogeneous_mul_signed {f g : Gr ℝ} {k l : ℕ}
    (hf : Novikov.FormDegree f k) (hg : Novikov.FormDegree g l) :
    f*g=g*f ∨ f*g=-(g*f) := by
  by_cases hk : Even k
  · left
    exact (Gr.even_commute (Gr.Central.of_comm _) (by rw [homogeneous_bar _ _ hf,hk.neg_one_pow,one_smul]) g).eq
  · have hk' := Nat.not_even_iff_odd.mp hk
    have he := Gr.odd_mul (Gr.Central.of_comm f) (by rw [homogeneous_bar _ _ hf,hk'.neg_one_pow,neg_smul,one_smul]) g
    rw [homogeneous_bar _ _ hg] at he
    rcases Nat.even_or_odd l with hl|hl
    · left
      simpa [hl.neg_one_pow] using he
    · right
      simpa [hl.neg_one_pow] using he

theorem homogeneous_list_signed {α : Type*} (L : List α) (f : α → Gr ℝ) (k : α → ℕ)
    (hf : ∀ a∈L,Novikov.FormDegree (f a) (k a)) :
    Novikov.FormDegree (L.map f).prod (L.map k).sum := by
  induction L with
  | nil => exact formDegree_one
  | cons a L ih =>
    simpa only [List.map_cons,List.prod_cons,List.sum_cons] using
      formDegree_mul (hf a (by simp)) (ih fun a ha=>hf a (by simp [ha]))

theorem homogeneous_partition_signed {α : Type*} (L : List α) (f : α → Gr ℝ) (k : α → ℕ)
    (b : α → Bool) (hf : ∀ a∈L,Novikov.FormDegree (f a) (k a)) :
    (L.map f).prod=((L.filter b).map f).prod*((L.filter fun a=>!(b a)).map f).prod ∨
    (L.map f).prod=-(((L.filter b).map f).prod*((L.filter fun a=>!(b a)).map f).prod) := by
  induction L with
  | nil => simp
  | cons a L ih =>
    have ha := hf a (by simp)
    have hL : ∀ a∈L,Novikov.FormDegree (f a) (k a) := fun a ha=>hf a (by simp [ha])
    have hsign := ih hL
    let X := ((L.filter b).map f).prod
    let Y := ((L.filter fun a=>!(b a)).map f).prod
    by_cases hb : b a=true
    · simp only [List.map_cons,List.prod_cons,List.filter_cons,hb,ite_true,Bool.not_true,ite_false,Bool.false_eq_true]
      change f a*(L.map f).prod=(f a*X)*Y ∨ f a*(L.map f).prod=-((f a*X)*Y)
      rcases hsign with h|h
      · left; rw [h]; simp [mul_assoc,X,Y]
      · right; rw [h]; simp [mul_assoc,X,Y]
    · have hb' : b a=false := Bool.eq_false_of_not_eq_true hb
      simp only [List.map_cons,List.prod_cons,List.filter_cons,hb',ite_eq_left,Bool.not_false,Bool.false_eq_true]
      change f a*(L.map f).prod=X*(f a*Y) ∨ f a*(L.map f).prod=-(X*(f a*Y))
      have hX := homogeneous_list_signed (L.filter b) f k (fun a ha=>hL a (List.mem_filter.mp ha).1)
      have hswap := homogeneous_mul_signed ha hX
      rcases hsign with h|h <;> rcases hswap with hs|hs <;> rw [h,show ((L.filter b).map f).prod=X from rfl,show ((L.filter fun a=>!(b a)).map f).prod=Y from rfl]
      · left; rw [←mul_assoc,hs,mul_assoc]
      · right; rw [←mul_assoc,hs,neg_mul,mul_assoc]
      · right; rw [mul_neg,←mul_assoc,hs,mul_assoc]
      · left; rw [mul_neg,←mul_assoc,hs,neg_mul,neg_neg,mul_assoc]


namespace CurvatureParameters

omit [Group G] in
theorem prefixScalar_pos (p : CurvatureParameters G) (Q : TraceChart G) (n : ℕ)
    (w : ℤ → ℝ) (τ : ℝ) (a : PrefixFactor) : 0 < p.prefixScalar Q n w τ a := by
  unfold prefixScalar prefixWeight
  split_ifs <;> positivity

theorem absolutePrefixSublist_normalized (p : CurvatureParameters G)
    (hdist : ∀ g x y : G,dist (g*x) (g*y)=dist x y) (τ : Set.Icc (0:ℝ) 1)
    (q : TraceChart G) (l : List (SingleLetter G)) (w : ℤ → ℝ)
    (hw : absoluteChronological q.n (intervalNumber l) w)
    (M : List PrefixFactor)
    (hM : M.Sublist (prefixFactors 0 (deferredGradedBodies (compileTraceGraded (p.connection τ) q l))))
    (I : Finset ℤ) :
    let m := intervalNumber l
    let n := q.n
    let Q := terminalTrace q l
    let R := M.map (fun a=>(a.motions,a.degree))
    |(M.map (fun a=>absoluteTimeForm n m (a.pullback n).2 w)).prod I|=
      (M.map (p.prefixScalar Q n w τ)).prod*
        |(R.map (p.normalizedPosition Q n w τ)).prod (I.image (absoluteInsertReidx n))| := by
  intro m n Q R
  let X (a : PrefixFactor) := Gr.push (absoluteInsertReidx n) (absoluteTimeForm n m (a.pullback n).2 w)
  let Y (a : PrefixFactor) := Gr.scalar (p.prefixScalar Q n w τ a)*p.normalizedPrefix Q n w τ a
  have hq : Q.n=n+m := q.terminalTrace_count l
  have h (a : PrefixFactor) (ha : a∈M) : X a=Y a ∨ X a=-Y a :=
    p.prefixFactor_normalized_eq hdist n m Q hq a w hw.2.2 τ
      (by simpa [n,m,Q] using tracePrefixFactors_futureOrigin (p.connection τ) n 0 q l (by simp [n]) a (hM.subset ha))
  have hs := listProd_signed M X Y h
  let Z := (M.map (p.prefixScalar Q n w τ)).prod
  let F := (M.map (p.normalizedPrefix Q n w τ)).prod
  have hY : (M.map Y).prod=Gr.scalar Z*F := listProd_scalar_mul M _ _
  have hF : F=(R.map (p.normalizedPosition Q n w τ)).prod := by
    unfold F R
    rw [List.map_map]
    rfl
  have hZpos : 0 ≤ Z := by
    unfold Z
    exact List.prod_nonneg fun x hx=>by
      obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
      exact (p.prefixScalar_pos Q n w τ a).le
  have he : |(M.map X).prod (I.image (absoluteInsertReidx n))|=Z*|F (I.image (absoluteInsertReidx n))| := by
    rcases hs with hh|hh <;> rw [hh,hY] <;> simp [Gr.scalar_mul_apply,abs_mul,abs_of_nonneg hZpos]
  rw [←push_absoluteInsert_image n _ I,map_list_prod,List.map_map]
  change |(M.map X).prod _| = _
  rw [he,hF]

omit [DecidableEq G] [PseudoMetricSpace G] in
theorem prefixSublist_positions (C : ChartConnection G) (q : TraceChart G) (l : List (SingleLetter G))
    (M : List PrefixFactor) (hM : M.Sublist (prefixFactors 0 (deferredGradedBodies (compileTraceGraded C q l)))) :
    (M.map (fun a=>(a.motions,a.degree))).Sublist (prefixPositions 0 l) := by
  have h := hM.map (fun a=>(a.motions,a.degree))
  rw [prefixFactors_positions C q.n 0 q l (by simp)] at h
  exact h

end CurvatureParameters


theorem degreeSum_le_two_mul_length {α : Type*} (L : List α) (k : α → ℕ)
    (hk : ∀ a∈L,k a ≤ 2) : (L.map k).sum ≤ 2*L.length := by
  induction L with
  | nil => simp
  | cons a L ih =>
    have ha := hk a (by simp)
    have hl := ih (fun a ha=>hk a (by simp [ha]))
    simp only [List.map_cons,List.sum_cons,List.length_cons]
    omega

theorem smallHomogeneousProduct_bound {α : Type*} (L : List α) (f : α → Gr ℝ) (k : α → ℕ)
    (hk : ∀ a∈L,k a ≤ 2) (hf : ∀ a∈L,Novikov.FormDegree (f a) (k a))
    (M : ℝ) (hM : 1 ≤ M) (h : ∀ a∈L,∀ I,|f a I| ≤ M) (I : Finset ℤ) :
    |(L.map f).prod I| ≤ (2:ℝ)^(2*L.length*L.length)*M^L.length := by
  induction L generalizing I with
  | nil => simp [Gr.one_apply]; split_ifs <;> norm_num
  | cons a L ih =>
    have hk' : ∀ a∈L,k a ≤ 2 := fun a ha=>hk a (by simp [ha])
    have hf' : ∀ a∈L,Novikov.FormDegree (f a) (k a) := fun a ha=>hf a (by simp [ha])
    have h' : ∀ a∈L,∀ I,|f a I| ≤ M := fun a ha=>h a (by simp [ha])
    have hg := homogeneous_list_signed L f k hf'
    have ha := hf a (by simp)
    have hd := degreeSum_le_two_mul_length L k hk'
    have ha' := hk a (by simp)
    let B := (2:ℝ)^(2*L.length*L.length)*M^L.length
    simp only [List.map_cons,List.prod_cons,List.length_cons]
    by_cases hI : I.card=k a+(L.map k).sum
    · have hh := homogeneousMul_coeff_bound (f a) (L.map f).prod _ _ ha hg I (fun _=>1)
        (fun _ _=>zero_le_one) (show 0≤M by linarith) (show 0≤B by unfold B; positivity)
        (fun J _ _=>by simpa using h a (by simp) J)
        (fun J _ _=>by simpa [B] using ih hk' hf' h' J)
      simp only [Finset.prod_const_one,mul_one] at hh
      refine hh.trans ?_
      unfold B
      rw [show (2:ℝ)^I.card*M*((2:ℝ)^(2*L.length*L.length)*M^L.length)=
        (2:ℝ)^(I.card+2*L.length*L.length)*M^(L.length+1) by rw [pow_add,pow_succ]; ring]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2)
      nlinarith
    · rw [formDegree_mul ha hg I hI,abs_zero]
      positivity

theorem coefficientPower_mono (ζ n : ℝ) (hn : 0<n) (hζn : 1≤ζ*n) :
    Monotone (coefficientPower ζ n) := by
  intro a b hab
  unfold coefficientPower
  have ha : (a:ℝ)≤b := by exact_mod_cast hab
  have hbase : 1+(a:ℝ)/n ≤ 1+(b:ℝ)/n := by gcongr
  have hpos : 1≤1+(a:ℝ)/n := le_add_of_nonneg_right (by positivity)
  have hpos' : 1≤1+(b:ℝ)/n := le_add_of_nonneg_right (by positivity)
  apply mul_le_mul (pow_le_pow_right₀ hζn hab) _ (by positivity) (by positivity)
  exact (Real.rpow_le_rpow (by linarith) hbase (by positivity)).trans
    (Real.rpow_le_rpow_of_exponent_le hpos' (by linarith))


namespace PathCalculus

def PrefixFactor.absoluteLocal (n m : ℕ) (a : PrefixFactor) : LocalForm :=
  absoluteTimeForm n m (a.pullback n).2

omit [DecidableEq G] [PseudoMetricSpace G] in
theorem PrefixFactor.absoluteLocal_grade (C : ChartConnection G) (q : TraceChart G)
    (l : List (SingleLetter G)) (a : PrefixFactor)
    (ha : a∈prefixFactors 0 (deferredGradedBodies (compileTraceGraded C q l))) :
    a.degree≤2 ∧ ∀ w, Novikov.FormDegree (a.absoluteLocal q.n (intervalNumber l) w) a.degree := by
  have h : a.pullback q.n ∈ traceGradedFactors C q l := by
    rw [←traceGradedFactors_prefix]
    exact List.mem_map.mpr ⟨a,ha,rfl⟩
  have h' := traceGradedFactors_degrees C q l (a.pullback q.n) h
  refine ⟨h'.1,?_⟩
  intro w I hI
  exact absoluteTimeForm_degree q.n (intervalNumber l) h'.2 w I (by exact_mod_cast hI)

theorem alignPrefixDerivatives (n m : ℕ) (L : List PrefixFactor) (R : List DerivativeFactor)
    (h : R.map Prod.snd = L.map (PrefixFactor.absoluteLocal n m)) :
    ∃ T : List (List ℤ×PrefixFactor), T.map Prod.snd=L ∧
      T.map (fun a=>(a.1,a.2.absoluteLocal n m))=R := by
  induction L generalizing R with
  | nil =>
    have : R=[] := List.map_eq_nil_iff.mp h
    subst R
    exact ⟨[],rfl,rfl⟩
  | cons a L ih =>
    cases R with
    | nil => simp at h
    | cons b R =>
      simp only [List.map_cons,List.cons.injEq] at h
      obtain ⟨T,hT,hT'⟩ := ih R h.2
      exact ⟨(b.1,a)::T,by simp [hT],by simp [hT',←h.1]⟩

theorem tagOrders_nonempty_count (T : List (List ℤ×PrefixFactor)) :
    (T.filter fun a=>!a.1.isEmpty).length ≤ (T.map fun a=>a.1.length).sum := by
  induction T with
  | nil => simp
  | cons a T ih =>
    rcases a with ⟨r,a⟩
    cases r <;> simp at * <;> omega

end PathCalculus


namespace CurvatureParameters

def normalizedTag (p : CurvatureParameters G) (Q : TraceChart G) (n m : ℕ) (w : ℤ → ℝ)
    (τ : Set.Icc (0:ℝ) 1) (a : List ℤ×PrefixFactor) : Gr ℝ :=
  (p.prefixScalar Q n w τ a.2)⁻¹ • localDerivs a.1 (a.2.absoluteLocal n m) w

omit [Group G] in
theorem prefixTag_product (p : CurvatureParameters G) (Q : TraceChart G) (n m : ℕ) (w : ℤ → ℝ)
    (τ : Set.Icc (0:ℝ) 1) (T : List (List ℤ×PrefixFactor)) (I : Finset ℤ) :
    |(T.map (fun a=>localDerivs a.1 (a.2.absoluteLocal n m) w)).prod I|=
      (T.map (fun a=>p.prefixScalar Q n w τ a.2)).prod*|(T.map (p.normalizedTag Q n m w τ)).prod I| := by
  have he : T.map (fun a=>localDerivs a.1 (a.2.absoluteLocal n m) w)=
      T.map (fun a=>Gr.scalar (p.prefixScalar Q n w τ a.2)*p.normalizedTag Q n m w τ a) := by
    apply List.map_congr_left
    intro a ha
    ext J
    rw [Gr.scalar_mul_apply,normalizedTag,Gr.smul_apply,smul_eq_mul,←mul_assoc,
      mul_inv_cancel₀ (p.prefixScalar_pos Q n w τ a.2).ne',one_mul]
  have hpos : 0 ≤ (T.map (fun a=>p.prefixScalar Q n w τ a.2)).prod :=
    List.prod_nonneg fun x hx=>by obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx; exact (p.prefixScalar_pos Q n w τ a.2).le
  rw [he,listProd_scalar_mul,Gr.scalar_mul_apply,abs_mul,abs_of_nonneg hpos]

theorem emptyTag_product (p : CurvatureParameters G)
    (hdist : ∀ g x y : G,dist (g*x) (g*y)=dist x y) (q : TraceChart G) (l : List (SingleLetter G))
    (w : ℤ → ℝ) (hw : absoluteChronological q.n (intervalNumber l) w) (τ : Set.Icc (0:ℝ) 1)
    (T : List (List ℤ×PrefixFactor))
    (hT : (T.map Prod.snd).Sublist (prefixFactors 0
      (deferredGradedBodies (compileTraceGraded (p.connection τ) q l))))
    (hempty : ∀ a∈T,a.1=[]) (I : Finset ℤ) :
    let Q := terminalTrace q l
    let m := intervalNumber l
    let M := (T.map Prod.snd).map (fun a=>(a.motions,a.degree))
    |(T.map (p.normalizedTag Q q.n m w τ)).prod I|=
      |(M.map (p.normalizedPosition Q q.n w τ)).prod (I.image (absoluteInsertReidx q.n))| := by
  intro Q m M
  have h := p.prefixTag_product Q q.n m w τ T I
  have hraw := p.absolutePrefixSublist_normalized hdist τ q l w hw (T.map Prod.snd) hT I
  dsimp only at hraw
  have he : T.map (fun a=>localDerivs a.1 (a.2.absoluteLocal q.n m) w)=
      (T.map Prod.snd).map (fun a=>absoluteTimeForm q.n m (a.pullback q.n).2 w) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro a ha
    rw [hempty a ha]
    rfl
  rw [he] at h
  rw [hraw,List.map_map] at h
  have hZ : 0 < (T.map (fun a=>p.prefixScalar Q q.n w τ a.2)).prod :=
    List.prod_pos fun x hx=>by obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx; exact p.prefixScalar_pos Q q.n w τ a.2
  exact (mul_left_cancel₀ hZ.ne' h).symm

omit [Group G] [DecidableEq G] in
theorem extendedJump_one_le (Q : TraceChart G) (i : ℤ) : 1 ≤ extendedJump Q i := by
  unfold extendedJump
  exact le_add_of_nonneg_right dist_nonneg

theorem normalizedTag_sharp_product (p : CurvatureParameters G)
    (hdist : ∀ g x y : G,dist (g*x) (g*y)=dist x y) (q : TraceChart G) (l : List (SingleLetter G))
    (w : ℤ → ℝ) (hw : absoluteChronological q.n (intervalNumber l) w) (τ : Set.Icc (0:ℝ) 1)
    (T : List (List ℤ×PrefixFactor))
    (hT : (T.map Prod.snd).Sublist (prefixFactors 0 (deferredGradedBodies (compileTraceGraded (p.connection τ) q l))))
    (s : ℕ) (hs : (T.map fun a=>a.1.length).sum  ≤  s)
    (ζ E B : ℝ) (hζ : 1 ≤ ζ*p.n) (hB : 1 ≤ B)
    (hjet : ∀ a∈T, a.1≠[] → ∀ I, |p.normalizedTag (terminalTrace q l) q.n (intervalNumber l) w τ a I|  ≤  B)
    (hsharp : ∀ (I : Finset ℤ),I⊆chartAxes (q.n+intervalNumber l) →
      ∀ (M : List (ℕ×ℕ)),M.Sublist (prefixPositions 0 l) → I.card=(M.map Prod.snd).sum →
      |(M.map (p.normalizedPosition (terminalTrace q l) q.n w τ)).prod (I.image (absoluteInsertReidx q.n))|  ≤ 
        (2:ℝ)^l.length*(4:ℝ)^I.card*Real.exp E*coefficientPower ζ p.n I.card*
          ∏ i ∈ I.image (absoluteInsertReidx q.n),extendedJump (terminalTrace q l) i)
    (I : Finset ℤ) (hI : I⊆chartAxes (q.n+intervalNumber l)) :
    |(T.map (p.normalizedTag (terminalTrace q l) q.n (intervalNumber l) w τ)).prod I|  ≤ 
      ((2:ℝ)^l.length*(8:ℝ)^I.card*Real.exp E*coefficientPower ζ p.n I.card*
        ∏ i ∈ I.image (absoluteInsertReidx q.n),extendedJump (terminalTrace q l) i)*
          ((2:ℝ)^(2*s*s)*B^s) := by
  let Q := terminalTrace q l
  let m := intervalNumber l
  let f := p.normalizedTag Q q.n m w τ
  let k := fun a : List ℤ×PrefixFactor=>a.2.degree
  let U := T.filter (fun a=>a.1.isEmpty)
  let V := T.filter (fun a=>!a.1.isEmpty)
  let ell := fun i=>extendedJump Q (absoluteInsertReidx q.n i)
  let A := (2:ℝ)^l.length*(4:ℝ)^I.card*Real.exp E*coefficientPower ζ p.n I.card
  let C := (2:ℝ)^(2*s*s)*B^s
  have hζpos : 0 ≤ ζ*p.n := zero_le_one.trans hζ
  have hnpos := p.n_pos
  have hA : 0 ≤ A := by unfold A coefficientPower; positivity
  have hC : 0  ≤  C := by unfold C; positivity
  have hdegree (a : List ℤ×PrefixFactor) (ha : a∈T) : k a ≤ 2 ∧ Novikov.FormDegree (f a) (k a) := by
    have h := a.2.absoluteLocal_grade (p.connection τ) q l (hT.subset (List.mem_map.mpr ⟨a,ha,rfl⟩))
    refine ⟨h.1,?_⟩
    intro J hJ
    have hh : ∀ w,PathCalculus.FormDegree a.2.degree (a.2.absoluteLocal q.n m w) :=
      fun w J hJ=>h.2 w J (by exact_mod_cast hJ)
    unfold f normalizedTag
    rw [Gr.smul_apply,PathCalculus.localDerivs_degree hh a.1 w J (by exact_mod_cast hJ),smul_zero]
  have hUf := homogeneous_list_signed U f k (fun a ha=>(hdegree a (List.mem_filter.mp ha).1).2)
  have hVf := homogeneous_list_signed V f k (fun a ha=>(hdegree a (List.mem_filter.mp ha).1).2)
  have hsigned := homogeneous_partition_signed T f k (fun a=>a.1.isEmpty) (fun a ha=>(hdegree a ha).2)
  have habs : |(T.map f).prod I|=|((U.map f).prod*(V.map f).prod) I| := by
    rcases hsigned with h|h
    · rw [h]
    · rw [h,Gr.neg_apply,abs_neg]
  have hUsub : (U.map Prod.snd).Sublist (prefixFactors 0 (deferredGradedBodies (compileTraceGraded (p.connection τ) q l))) :=
    ((List.filter_sublist : U.Sublist T).map Prod.snd).trans hT
  have hM := prefixSublist_positions (p.connection τ) q l (U.map Prod.snd) hUsub
  have hU (J : Finset ℤ) (hJ : J⊆I) (hcard : J.card=(U.map k).sum) :
      |(U.map f).prod J|  ≤  A*∏ i ∈ J,ell i := by
    rw [p.emptyTag_product hdist q l w hw τ U hUsub
      (fun a ha=>List.isEmpty_iff.mp (List.mem_filter.mp ha).2) J]
    have hcard' : J.card=(((U.map Prod.snd).map (fun a=>(a.motions,a.degree))).map Prod.snd).sum := by
      simpa [k,List.map_map,Function.comp_def] using hcard
    have h := hsharp J (hJ.trans hI) _ hM hcard'
    rw [Finset.prod_image (fun _ _ _ _ he=>absoluteInsertReidx_injective _ he)] at h
    refine h.trans (mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun i _=>(extendedJump_one_le Q _).trans' zero_le_one))
    unfold A
    gcongr
    · unfold coefficientPower; positivity
    · norm_num
    · exact coefficientPower_mono ζ p.n p.n_pos hζ (Finset.card_le_card hJ)
  have hVcount : V.length ≤ s := (tagOrders_nonempty_count T).trans hs
  have hV (J : Finset ℤ) (_hJ : J⊆I) (_hcard : J.card=(V.map k).sum) :
      |(V.map f).prod J|  ≤  C*∏ i ∈ J,ell i := by
    have h := smallHomogeneousProduct_bound V f k (fun a ha=>(hdegree a (List.mem_filter.mp ha).1).1)
      (fun a ha=>(hdegree a (List.mem_filter.mp ha).1).2) B hB
      (fun a ha J=>hjet a (List.mem_filter.mp ha).1
        (by intro he; have hh := (List.mem_filter.mp ha).2; simp [he] at hh) J) J
    refine h.trans ((show (2:ℝ)^(2*V.length*V.length)*B^V.length ≤ C by
      unfold C; gcongr; norm_num).trans (le_mul_of_one_le_right hC (Finset.one_le_prod₀ fun i _=>extendedJump_one_le Q _)))
  rw [habs]
  have hh := homogeneousMul_coeff_bound (U.map f).prod (V.map f).prod _ _ hUf hVf I ell
    (fun i _=>(extendedJump_one_le Q _).trans' zero_le_one) hA hC hU hV
  rw [←Finset.prod_image (fun _ _ _ _ he=>absoluteInsertReidx_injective _ he)] at hh
  refine hh.trans_eq ?_
  unfold A C
  rw [show (8:ℝ)^I.card=2^I.card*4^I.card by rw [←mul_pow]; norm_num]
  ring


end CurvatureParameters


namespace PathCalculus

theorem differentiateTags_axes (i : ℤ) (L T : List DerivativeFactor)
    (hT : T∈differentiateTags i L) (P : ℤ→Prop) (hi : P i)
    (hL : ∀ a∈L,∀ j∈a.1,P j) : ∀ a∈T,∀ j∈a.1,P j := by
  induction L generalizing T with
  | nil => simp [differentiateTags] at hT
  | cons a L ih =>
    simp only [differentiateTags,List.mem_cons,List.mem_map] at hT
    rcases hT with rfl|⟨R,hR,rfl⟩
    · intro b hb j hj
      rcases List.mem_cons.mp hb with rfl|hb
      · rcases List.mem_cons.mp hj with rfl|hj
        · exact hi
        · exact hL a (by simp) j hj
      · exact hL b (by simp [hb]) j hj
    · intro b hb j hj
      rcases List.mem_cons.mp hb with rfl|hb
      · exact hL b (by simp) j hj
      · exact ih R hR (fun a ha=>hL a (by simp [ha])) b hb j hj

theorem derivativeTags_axes (r : List ℤ) (L : List LocalForm) (T : List DerivativeFactor)
    (hT : T∈derivativeTags r L) : ∀ a∈T,∀ j∈a.1,j∈r := by
  induction r generalizing T with
  | nil =>
    simp only [derivativeTags,List.mem_singleton] at hT
    subst T
    intro a ha
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp ha
    simp
  | cons i r ih =>
    obtain ⟨Q,hQ,hT'⟩ := List.mem_flatMap.mp hT
    exact differentiateTags_axes i Q T hT' (fun j=>j∈i::r) (by simp)
      (fun a ha j hj=>by simp [ih Q hQ a ha j hj])

end PathCalculus


namespace CurvatureParameters

theorem traceSharp_derivative_bound (p : CurvatureParameters G)
    (hdist : ∀ g x y : G,dist (g*x) (g*y)=dist x y) (R : RegularPathConnection G)
    (hR : R.connection=p.connection) (q : TraceChart G) (l : List (SingleLetter G))
    (w : ℤ → ℝ) (hw : absoluteChronological q.n (intervalNumber l) w) (τ : Set.Icc (0:ℝ) 1)
    (r : List ℤ)
    (ζ E B : ℝ) (hζ : 1 ≤ ζ*p.n) (hB : 1 ≤ B)
    (hjet : ∀ a∈prefixFactors 0 (deferredGradedBodies (compileTraceGraded (p.connection τ) q l)),
      ∀ u : List ℤ, u≠[] → u.length ≤ r.length → (∀ i∈u,i∈r) →
      ∀ I,|p.normalizedTag (terminalTrace q l) q.n (intervalNumber l) w τ (u,a) I| ≤ B)
    (hsharp : ∀ (I : Finset ℤ),I⊆chartAxes (q.n+intervalNumber l) →
      ∀ (M : List (ℕ×ℕ)),M.Sublist (prefixPositions 0 l) → I.card=(M.map Prod.snd).sum →
      |(M.map (p.normalizedPosition (terminalTrace q l) q.n w τ)).prod (I.image (absoluteInsertReidx q.n))|  ≤ 
        (2:ℝ)^l.length*(4:ℝ)^I.card*Real.exp E*coefficientPower ζ p.n I.card*
          ∏ i ∈ I.image (absoluteInsertReidx q.n),extendedJump (terminalTrace q l) i)
    (I : Finset ℤ) (hI : I⊆chartAxes (q.n+intervalNumber l)) :
    let Q := terminalTrace q l
    let m := intervalNumber l
    |localDerivs r (absoluteTimeForm q.n m (bodyFactors (deferredBodies (compileTrace (p.connection τ) q l))).prod) w I|  ≤ 
      Real.exp (∫ s in 0..prefixTime q.n m w,p.motionRate Q.labels (fun i=>physicalCuts q.n w i.val-s) τ) *
      ((2:ℝ)^l.length*(8:ℝ)^I.card*Real.exp E*coefficientPower ζ p.n I.card*
        ∏ i ∈ I.image (absoluteInsertReidx q.n),extendedJump Q i)*
          ((2:ℝ)^(2*r.length*r.length)*B^r.length*(l.length:ℝ)^r.length) := by
  intro Q m
  let L := prefixFactors 0 (deferredGradedBodies (compileTraceGraded (p.connection τ) q l))
  let fs := L.map (PrefixFactor.absoluteLocal q.n m)
  let Z := Real.exp (∫ s in 0..prefixTime q.n m w,p.motionRate Q.labels (fun i=>physicalCuts q.n w i.val-s) τ)
  let A := (2:ℝ)^l.length*(8:ℝ)^I.card*Real.exp E*coefficientPower ζ p.n I.card*
        ∏ i ∈ I.image (absoluteInsertReidx q.n),extendedJump Q i
  let C := (2:ℝ)^(2*r.length*r.length)*B^r.length
  have hZ : 0  ≤  Z := Real.exp_nonneg _
  have hζpos : 0 ≤ ζ*p.n := zero_le_one.trans hζ
  have hnpos := p.n_pos
  have hA : 0  ≤  A := by unfold A coefficientPower; exact mul_nonneg (by positivity) (Finset.prod_nonneg fun i _=>extendedJump_nonneg Q i)
  have hC : 0  ≤  C := by unfold C; positivity
  have hLforms : L.map (PrefixFactor.pullback q.n)=traceGradedFactors (p.connection τ) q l :=
    traceGradedFactors_prefix _ _ _
  have he : fs.prod=absoluteTimeForm q.n m (bodyFactors (deferredBodies (compileTrace (p.connection τ) q l))).prod := by
    funext v
    rw [←traceGradedFactors_forms (p.connection τ) q l,absoluteTimeForm_listProd,←hLforms,localProduct_eval]
    simp [fs,PrefixFactor.absoluteLocal,List.map_map,Function.comp_def]
  have hsmooth : ∀ f∈fs,Gr.GCD ∞ f := by
    intro f hf
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hf
    apply regular_prefixFactor_absolute_smooth R τ q.n m a
    rw [hR]
    simpa [m] using tracePrefixFactors_origin (p.connection τ) q.n 0 q l (by simp) a ha
  rw [←he,localDerivs_product r fs hsmooth,←derivativeTags_evaluate r fs]
  simp only [List.map_map,Function.comp_def]
  have hTag (U : List DerivativeFactor) (hU : U∈derivativeTags r fs) :
      |(U.map DerivativeFactor.evaluate).prod w I|  ≤  Z*A*C := by
    obtain ⟨T,hT,hT'⟩ := alignPrefixDerivatives q.n m L U (derivativeTags_originals r fs U hU)
    have hOrders : (T.map fun a=>a.1.length).sum=r.length := by
      have h := derivativeTags_totalOrders r fs U hU
      rw [←hT'] at h
      simpa [totalDerivativeOrders,List.map_map,Function.comp_def] using h
    have hTagjet (a : List ℤ×PrefixFactor) (ha : a∈T) (hne : a.1≠[]) (J : Finset ℤ) :
        |p.normalizedTag Q q.n m w τ a J|  ≤  B := by
      have ha' : (a.1,a.2.absoluteLocal q.n m)∈U := by rw [←hT']; exact List.mem_map.mpr ⟨a,ha,rfl⟩
      exact hjet a.2 (by change a.2∈L; rw [←hT]; exact List.mem_map.mpr ⟨a,ha,rfl⟩) a.1 hne
        (derivativeTags_order_le r fs U hU _ ha') (fun i hi=>derivativeTags_axes r fs U hU _ ha' i hi) J
    have h := p.normalizedTag_sharp_product hdist q l w hw τ T (by rw [hT])
      r.length hOrders.le ζ E B hζ hB hTagjet hsharp I hI
    have hraw : (U.map DerivativeFactor.evaluate).prod w I=
        (T.map fun a=>localDerivs a.1 (a.2.absoluteLocal q.n m) w).prod I := by
      rw [localProduct_eval,←hT',List.map_map,List.map_map]
      rfl
    rw [hraw,p.prefixTag_product Q q.n m w τ]
    have hweight : (T.map fun a=>p.prefixScalar Q q.n w τ a.2).prod=Z := by
      rw [show (T.map fun a=>p.prefixScalar Q q.n w τ a.2)=
        (T.map Prod.snd).map (p.prefixScalar Q q.n w τ) by rw [List.map_map]; rfl,hT]
      have hh : L.map (p.prefixScalar Q q.n w τ)=
          (L.map fun a=>(a.motions,a.degree)).map (p.scalarPosition Q q.n w τ) := by rw [List.map_map]; rfl
      rw [hh]
      unfold L
      rw [prefixFactors_positions (p.connection τ) q.n 0 q l (by simp),p.scalarPositions_product,p.prefixWeights_product]
      simp [m,Z,prefixTime]
    rw [hweight,mul_assoc]
    exact mul_le_mul_of_nonneg_left h hZ
  have bound := listFormSum_bound (derivativeTags r fs) (fun U=>(U.map DerivativeFactor.evaluate).prod) w I (Z*A*C) hTag
  have hcount : (derivativeTags r fs).length=fs.length^r.length := by
    simpa [iteratedFactorDerivatives_count] using congrArg List.length (derivativeTags_evaluate r fs)
  have hlen : fs.length ≤ l.length := by
    have h := congrArg List.length hLforms
    simpa [fs] using h.trans_le (traceGradedFactors_length_le _ _ _)
  refine bound.trans ?_
  rw [hcount,Nat.cast_pow]
  have hlen' : (fs.length:ℝ)^r.length  ≤  (l.length:ℝ)^r.length := by gcongr
  calc _  ≤  (l.length:ℝ)^r.length*(Z*A*C) := mul_le_mul_of_nonneg_right hlen' (by positivity)
    _ = _ := by unfold Z A C; ring

end CurvatureParameters


namespace PathCalculus

open IntegratedWords ScalarStep

omit [DecidableEq G] [PseudoMetricSpace G] in
theorem kernelSide_length_bound {m c : ℕ} (q : IntegratedWord m) (u : Times m) (g : Fin (m+1)→G)
    (hu : u∈orthant m) (ht : ∀ s,2 ≤ IntegratedWords.sideTime q s u) (hsyntax : SyntaxBound c q.word)
    (s : Side) : (kernelSide q u g hu ht s).letters.length ≤ 3*m+c+1 := by
  have h := program_letters_length (expandWord (timeAssignment q.word u) g) s
  rw [expandedWord_length] at h
  have hl := syntaxBound_length hsyntax
  rw [q.length_eq] at hl
  exact h.trans (by omega)

omit [DecidableEq G] [PseudoMetricSpace G] in
theorem kernelSides_exponential_bound {m c k : ℕ} (q : IntegratedWord m) (u : Times m) (g : Fin (m+1)→G)
    (hu : u∈orthant m) (ht : ∀ s,2 ≤ IntegratedWords.sideTime q s u) (hsyntax : SyntaxBound c q.word)
    (hk : k ≤ m+c) :
    (2:ℝ)^((kernelSide q u g hu ht .x).letters.length+(kernelSide q u g hu ht .y).letters.length)*
      (8:ℝ)^k ≤ ((2:ℝ)^(9+5*c))^(m+1) := by
  have hx := kernelSide_length_bound q u g hu ht hsyntax .x
  have hy := kernelSide_length_bound q u g hu ht hsyntax .y
  rw [show (8:ℝ)=2^3 by norm_num,←pow_mul,←pow_add,←pow_mul]
  exact pow_le_pow_right₀ (by norm_num) (by nlinarith)

end PathCalculus


theorem twoCoefficient_sharp_bound (a b ρ₁ ρ₂ ζ n E₁ E₂ U₁ U₂ : ℝ)
    (hρ₁ : 0 ≤ ρ₁) (hρ₂ : 0 ≤ ρ₂) (hζ : 0 ≤ ζ) (hn : 0<n)
    (hU₁ : 0 ≤ U₁) (hU₂ : 0 ≤ U₂) (k₁ k₂ m₁ m₂ : ℕ)
    (ha : |a| ≤ ρ₁*((2:ℝ)^m₁*(8:ℝ)^k₁*Real.exp E₁*coefficientPower ζ n k₁*U₁))
    (hb : |b| ≤ ρ₂*((2:ℝ)^m₂*(8:ℝ)^k₂*Real.exp E₂*coefficientPower ζ n k₂*U₂)) :
    |a*b| ≤ (ρ₁*ρ₂)*((2:ℝ)^(m₁+m₂)*(8:ℝ)^(k₁+k₂)*Real.exp (E₁+E₂)*
      coefficientPower ζ n (k₁+k₂)*(U₁*U₂)) := by
  rw [abs_mul]
  refine (mul_le_mul ha hb (abs_nonneg _) (by unfold coefficientPower; positivity)).trans ?_
  rw [pow_add,pow_add,Real.exp_add]
  calc
    _ = ((ρ₁*ρ₂)*(2:ℝ)^m₁*2^m₂*8^k₁*8^k₂*Real.exp E₁*Real.exp E₂*(U₁*U₂))*
      (coefficientPower ζ n k₁*coefficientPower ζ n k₂) := by ring
    _ ≤ ((ρ₁*ρ₂)*(2:ℝ)^m₁*2^m₂*8^k₁*8^k₂*Real.exp E₁*Real.exp E₂*(U₁*U₂))*
      coefficientPower ζ n (k₁+k₂) := mul_le_mul_of_nonneg_left (coefficientPower_mul ζ n hζ hn _ _) (by positivity)
    _ = _ := by ring

end
end Novikov
