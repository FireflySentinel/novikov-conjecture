module

public import Novikov.PathJetScalarWord
public import Novikov.PathNormalEvaluationBound

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open Gr JetScalarStep IntegratedWords MeasureTheory Set Function
open scoped NNReal BigOperators

variable {G : Type*} [Group G]

def jetFixedMajorant (s n m k l : ℕ) (C D : ℝ) : ℝ :=
  (2:ℝ)^(s+n+2*m)*(1+(l:ℝ))^s*(1+((n+m:ℕ):ℝ))^(4*s+1)*D^(l+k)*(1+(k:ℝ))^((3/4:ℝ)*k)*C^(n+m+1)

def jetMajorantBase (c : ℕ) (C D : ℝ) : ℝ :=
  ((2:ℝ)^(2*c)*(c+5:ℝ)^(2*c))*(4*C^2*D^(9+3*c)*(1+(c:ℝ))^(c+1))

theorem jetPair_majorant_arithmetic (nx ny mx my kx ky lx ly c m : ℕ) (C D : ℝ)
    (hC : 1 ≤ C) (hD : 1 ≤ D) (hm : mx+my=m) (hk : kx+ky ≤ m+c)
    (hlx : lx ≤ 3*m+c+1) (hly : ly ≤ 3*m+c+1) :
    jetFixedMajorant c nx mx kx lx C D * jetFixedMajorant c ny my ky ly C D ≤ 
      fixedCoefficientMajorant (jetMajorantBase c C D) (nx+ny) (11*c+2) m := by
  let d := nx+ny
  let N : ℝ := 1+(d:ℝ)+m
  let L := 4*C^2*D^(9+3*c)*(1+(c:ℝ))^(c+1)
  let E := (2:ℝ)^(2*c)*(c+5:ℝ)^(2*c)
  let X := (2:ℝ)^(nx+2*mx)*D^(lx+kx)*(1+(kx:ℝ))^((3/4:ℝ)*kx)*(1+(nx:ℝ)+mx)*C^(nx+mx+1)
  let Y := (2:ℝ)^(ny+2*my)*D^(ly+ky)*(1+(ky:ℝ))^((3/4:ℝ)*ky)*(1+(ny:ℝ)+my)*C^(ny+my+1)
  let Px := (2:ℝ)^c*(1+(lx:ℝ))^c*(1+((nx+mx:ℕ):ℝ))^(4*c)
  let Py := (2:ℝ)^c*(1+(ly:ℝ))^c*(1+((ny+my:ℕ):ℝ))^(4*c)
  have hpair : X*Y ≤ fixedCoefficientMajorant L d (c+2) m := pair_fixed_majorant_arithmetic _ _ _ _ _ _ _ _ _ _ _ _ hC hD hm hk hlx hly
  have hN : 1 ≤ N := by unfold N; linarith [Nat.cast_nonneg (α:=ℝ) d,Nat.cast_nonneg (α:=ℝ) m]
  have hEx : 1+(lx:ℝ) ≤ (c+5:ℝ)*N := by
    have h : (lx:ℝ) ≤ 3*(m:ℝ)+c+1 := by exact_mod_cast hlx
    unfold N; nlinarith
  have hEy : 1+(ly:ℝ) ≤ (c+5:ℝ)*N := by
    have h : (ly:ℝ) ≤ 3*(m:ℝ)+c+1 := by exact_mod_cast hly
    unfold N; nlinarith
  have hNx : 1+((nx+mx:ℕ):ℝ) ≤ N := by unfold N d; exact_mod_cast show 1+(nx+mx) ≤ 1+(nx+ny)+m by omega
  have hNy : 1+((ny+my:ℕ):ℝ) ≤ N := by unfold N d; exact_mod_cast show 1+(ny+my) ≤ 1+(nx+ny)+m by omega
  have hP : Px*Py ≤ E*N^(10*c) := by
    calc
      _ ≤ ((2:ℝ)^c*((c+5:ℝ)*N)^c*N^(4*c))*((2:ℝ)^c*((c+5:ℝ)*N)^c*N^(4*c)) := by unfold Px Py; gcongr
      _ = _ := by unfold E; rw [mul_pow,show 2*c=c+c by omega,show 10*c=c+4*c+c+4*c by omega]; simp only [pow_add]; ring
  have hE : 1 ≤ E := by
    unfold E
    have h₁ : 1 ≤ (2:ℝ)^(2*c) := one_le_pow₀ (by norm_num)
    have h₂ : 1 ≤ (c+5:ℝ)^(2*c) := one_le_pow₀ (by linarith [Nat.cast_nonneg (α:=ℝ) c])
    nlinarith
  calc
    _ = (Px*Py)*(X*Y) := by unfold jetFixedMajorant Px Py X Y; rw [pow_add,pow_add,pow_add (1+((nx+mx:ℕ):ℝ)) (4*c) 1,pow_add (1+((ny+my:ℕ):ℝ)) (4*c) 1]; push_cast; ring
    _ ≤ (E*N^(10*c))*fixedCoefficientMajorant L d (c+2) m := mul_le_mul hP hpair (by positivity) (by positivity)
    _ ≤ E^(d+m+1)*N^(10*c)*fixedCoefficientMajorant L d (c+2) m := by
      have he : E ≤ E^(d+m+1) := (pow_one E).symm.le.trans (pow_le_pow_right₀ hE (by omega))
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he (by positivity)) (by unfold fixedCoefficientMajorant L; positivity)
    _ = _ := by
      change E^(d+m+1)*N^(10*c)*(L^(d+m+1)*N^(c+2)*(1+(m:ℝ))^((3/4:ℝ)*m))=(E*L)^(d+m+1)*N^(11*c+2)*(1+(m:ℝ))^((3/4:ℝ)*m)
      rw [mul_pow E L,show 11*c+2=10*c+(c+2) by omega,pow_add N (10*c) (c+2)]
      ring

end Novikov.PathCalculus

namespace Novikov.PathCalculus

open JetScalarStep IntegratedWords
open scoped NNReal

variable {G : Type*} [Group G]

def expandedAction (C : ChartConnection G) (a : ExpandedOperator G) : PairAction G :=
    pairAction (smoothFirst C a) (smoothSecond C a)

theorem expandedAction_translation (C : ChartConnection G) (g : G) :
    expandedAction C (.translation g)=translationAction g := rfl

theorem expandedAction_word (C : ChartConnection G) (w : List (ExpandedOperator G)) :
    (w.map (expandedAction C)).prod=pairAction (smoothFirstWord C w) (smoothSecondWord C w) := by
  induction w with
  | nil => exact pairAction_one.symm
  | cons a w ih => simp [expandedAction,List.map_cons,List.prod_cons,ih,pairAction_mul,smoothFirstWord,smoothSecondWord]

def labelAtoms (w : OperatorWord) (b : ℕ) : AtomWord :=
    (timeAssignmentAux (fun i=>(i:ℝ≥0)) w b).map (fun a=>⟨a,0⟩)

def extendNatural {A : Type*} (u : ℕ→A) (x : ℝ≥0) : A := u ⌊(x:ℝ)⌋₊

@[simp] theorem extendNatural_natCast {A : Type*} (u : ℕ→A) (n : ℕ) : extendNatural u (n:ℝ≥0)=u n := by
  simp [extendNatural]

theorem labelAtoms_intervals (w : OperatorWord) (b : ℕ) :
    atomIntervals (labelAtoms w b)=wordIntervals w := by
  simpa [atomIntervals,labelAtoms,timedCount,Function.comp_def] using timedCount_timeAssignmentAux (fun i=>(i:ℝ≥0)) w b

theorem labelAtoms_weight (w : OperatorWord) (b : ℕ) :
    atomWeight (labelAtoms w b)=wordWeight w := by
  simpa [atomWeight,labelAtoms,timedWeight,Function.comp_def] using timedWeight_timeAssignmentAux (fun i=>(i:ℝ≥0)) w b

theorem labelAtoms_budget (w : OperatorWord) (b : ℕ) :
    atomBudget (labelAtoms w b) ≤ wordExceptions w := by
  induction w generalizing b with
  | nil => exact le_rfl
  | cons a w ih =>
    rcases a with ⟨k,s⟩
    have h0 := ih b
    have h1 := ih (b+1)
    cases k <;> cases s <;> simp [labelAtoms,timeAssignmentAux,atomBudget,Atom.rank,Atom.dCount,wordExceptions,OperatorKind.exceptional] at h0 h1 ⊢ <;> omega

theorem labelAtoms_dCount (w : OperatorWord) (b : ℕ) :
    dCount (labelAtoms w b)=atomBudget (labelAtoms w b) := by
  simp [labelAtoms,dCount,atomBudget,List.map_map,Function.comp_def]

theorem labelAtoms_length (w : OperatorWord) (b : ℕ) : (labelAtoms w b).length=w.length := by
  induction w generalizing b with
  | nil => rfl
  | cons a w ih =>
    rcases a with ⟨k,s⟩
    cases k <;> simp [labelAtoms,timeAssignmentAux] <;> simpa [labelAtoms] using ih _

theorem labelAtoms_action (C : ChartConnection G) (u : ℕ→ℝ≥0) (g : ℕ→G) (w : OperatorWord) (b : ℕ) :
    evaluateWord (jetAction C (extendNatural u) (extendNatural (fun i=>g (i+1)))) (labelAtoms w b)=
      ((expandWordAux g (timeAssignmentAux u w b) (b+1)).map (expandedAction C)).prod := by
  induction w generalizing b with
  | nil => rfl
  | cons a w ih =>
    rcases a with ⟨k,s⟩
    cases k <;> cases s <;>
      simp [labelAtoms,timeAssignmentAux,evaluateWord,expandWordAux,jetAction,baseJetAction,atomEnd,Atom.odd,
        TimedOperator.side,TimedOperator.odd,expandedAction,translationAction,smoothFirst,smoothSecond,
        smoothJet_zero,mul_assoc] at ih ⊢ <;> rw [← ih] <;> rfl

end Novikov.PathCalculus

namespace Novikov.PathCalculus

open JetScalarStep IntegratedWords
open scoped NNReal

variable {G : Type*} [Group G]

def pairActionProbe (x y : ChartTestValue G) (g : G) : PairAction G →+ ℝ where
  toFun A := (translationAction g*A) (simplePairKernel ⟨x.form.charts,x.form.smooth⟩ (smoothProbe y)) (smoothProbe x) ⟨y.form.charts,y.form.smooth⟩
  map_zero' := by simp
  map_add' A B := by rw [mul_add]; rfl

theorem pairActionProbe_pair (x y : ChartTestValue G) (g : G) (a b : ChartEnd G) :
    pairActionProbe x y g (pairAction a b) =
      smoothProbe x (smoothTranslation g (a ⟨x.form.charts,x.form.smooth⟩)) *
      smoothProbe y (b (smoothTranslation g⁻¹ ⟨y.form.charts,y.form.smooth⟩)) := by
  simp [pairActionProbe,translationAction]

theorem pairActionProbe_evaluateWords (x y : ChartTestValue G) (g : G) (C : ChartConnection G)
    (u : ℕ→ℝ≥0) (g' : ℕ→G) (w : OperatorWord) :
    pairActionProbe x y g (evaluateWord (jetAction C (extendNatural u) (extendNatural (fun i=>g' (i+1)))) (labelAtoms w 0)) =
      x.evaluate (evaluateFirst C (.translation g :: expandWordAux g' (timeAssignmentAux u w 0) 1) x.form.charts)*
      y.evaluate (evaluateSecond C (.translation g :: expandWordAux g' (timeAssignmentAux u w 0) 1) y.form.charts) := by
  rw [labelAtoms_action,expandedAction_word,pairActionProbe_pair]
  let f : SmoothChart G := ⟨x.form.charts,x.form.smooth⟩
  let z : SmoothChart G := ⟨y.form.charts,y.form.smooth⟩
  let W := ExpandedOperator.translation g :: expandWordAux g' (timeAssignmentAux u w 0) 1
  exact congrArg₂ (·*·) (congrArg x.evaluate (smoothFirstWord_eval C W f)) (congrArg y.evaluate (smoothSecondWord_eval C W z))

theorem pairActionProbe_integrated (C : ChartConnection G) (m : ℕ) (q : IntegratedWord m) (u : Times m)
    (g : Fin (m+1)→G) (x y : ChartTestValue G) :
    evaluatedScalar C q u g x y =
      let U := fun i : ℕ=> if h : i < m then Real.toNNReal (u ⟨i,h⟩) else 0
      let G' := fun i : ℕ=>if h : i < m + 1 then g ⟨i,h⟩ else 1
      pairActionProbe x y (g 0) (evaluateWord (jetAction C (extendNatural U) (extendNatural (fun i=>G' (i+1)))) (labelAtoms q.word 0)) := by
  let U := fun i : ℕ=> if h : i < m then Real.toNNReal (u ⟨i,h⟩) else 0
  let G' := fun i : ℕ=>if h : i < m + 1 then g ⟨i,h⟩ else 1
  exact (pairActionProbe_evaluateWords x y (g 0) C U G' q.word).symm

def fullJetProgram (s : Side) (time : ℝ≥0→ℝ≥0) (tr : ℝ≥0→G) (g : G) (w : AtomWord) : List (JetScalarStep G) :=
  if s=.x then .single (.translate g,0)::jetProgram .x time tr w
  else jetProgram .y time tr w++[.single (.translate g⁻¹,0)]

theorem fullJetProgram_ordered (s : Side) (time : ℝ≥0→ℝ≥0) (tr : ℝ≥0→G) (g : G) (w : AtomWord) (hw : IsNormal w) :
    Ordered (fullJetProgram s time tr g w) := by
  cases s with
  | x =>
    change Ordered (.single (.translate g,0)::jetProgram .x time tr w)
    exact List.pairwise_cons.mpr ⟨fun a ha=>False.elim,jetProgram_ordered .x time tr w hw⟩
  | y =>
    change Ordered (jetProgram .y time tr w++[.single (.translate g⁻¹,0)])
    apply List.pairwise_append.mpr
    refine ⟨jetProgram_ordered .y time tr w hw,by simp,?_⟩
    intro a ha b hb hm
    rcases List.mem_singleton.mp hb with rfl
    simp

theorem pairActionProbe_word_normal_program (C : ChartConnection G) (time : ℝ≥0→ℝ≥0) (tr : ℝ≥0→G) (g : G)
    (w : AtomWord) (x y : ChartTestValue G) :
    pairActionProbe x y g (evaluateWord (jetAction C time tr) w) =
      smoothProbe x (run C (fullJetProgram .x time tr g w) ⟨x.form.charts,x.form.smooth⟩) *
      smoothProbe y (run C (fullJetProgram .y time tr g w) ⟨y.form.charts,y.form.smooth⟩) := by
  rw [jetAction_word_program,pairActionProbe_pair]
  simp [fullJetProgram,JetScalarStep.run_append,run,acts]

end Novikov.PathCalculus

namespace Novikov.PathCalculus

open Gr JetScalarStep Function
open scoped NNReal

variable {G : Type*} [Group G]

theorem scalarRun_jet_normal_abs (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1)
    (l : List (JetScalarStep G)) (hl : Ordered l) (x : ChartTestValue G) :
    |smoothProbe x (run (R.connection τ) l ⟨x.form.charts,x.form.smooth⟩)| =
      |((R.connection τ).D^[outer l] (applySingleJetWord (R.connection τ) (letters l) x.form.charts)) x.n x.labels (cutCoordinates x.v) x.monomial| := by
  let C := R.connection τ
  let f : SmoothChart G := ⟨x.form.charts,x.form.smooth⟩
  change |smoothProbe x (run C l f)|=_
  rw [JetScalarStep.normalize (R.isInvariant τ) l hl]
  have he : (((differential C)^[outer l] (runSingle C (letters l) f) : SmoothChart G) : ChartFamily G) =
      C.D^[outer l] (applySingleJetWord C (letters l) f) := by
    rw [differential_iterate_val,runSingle_eq]
  cases phase l <;> cases parity l <;> simp [JetScalarStep.flip,gradeIf,smoothProbe,ChartTestValue.evaluate]
  all_goals first
    | rw [he]
    | change |Gr.bar ((((differential C)^[outer l] (runSingle C (letters l) f) : SmoothChart G) : ChartFamily G) x.n x.labels (cutCoordinates x.v)) x.monomial| = _
      rw [he,Gr.bar_apply,abs_zsmul,abs_pow,abs_neg,abs_one,one_pow,one_smul]

theorem fullJetProgram_stats (s : Side) (time : ℝ≥0→ℝ≥0) (tr : ℝ≥0→G) (g : G) (w : AtomWord) :
    let l := fullJetProgram s time tr g w
    let j := jetProgram s time tr w
    intervalNumber (jetUnderlying l)=intervalNumber (jetUnderlying j) ∧
    traceFactorWeight (jetUnderlying l)=traceFactorWeight (jetUnderlying j) ∧
    outer l=outer j ∧ jetBudget l=jetBudget j ∧
    elapsed (jetUnderlying l)=elapsed (jetUnderlying j) ∧
    (jetUnderlying l).length=(jetUnderlying j).length+1 := by
  cases s <;> simp [fullJetProgram,jetUnderlying,jetBudget,letters,outer,JetScalarStep.letters_append,JetScalarStep.outer_append,
    intervalNumber_append,intervalNumber,traceFactorWeight,SingleLetter.factorDegree,
    elapsed,SingleLetter.duration,Nat.add_comm]

end Novikov.PathCalculus

namespace Novikov.PathCalculus

open Gr JetScalarStep Function
open scoped NNReal

variable {G : Type*} [Group G]

theorem regular_jet_normalPair_bound (R : RegularPathConnection G) (x y : ChartTestValue G) (T : ℝ) (hT : 0 ≤ T) (c : ℕ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ τ (time : ℝ≥0→ℝ≥0) (tr : ℝ≥0→G) (g : G) (w : AtomWord) (m : ℕ),
      IsNormal w → atomBudget w ≤ c → atomIntervals w=m → atomWeight w ≤ m + c → w.length ≤ 2*m+c →
      (∀ s,atomActualTime s time w ≤ T) →
      |pairActionProbe x y g (evaluateWord (jetAction (R.connection τ) time tr) w)| ≤ 
        fixedCoefficientMajorant L (x.n+y.n) (11*c+2) m := by
  obtain ⟨Cx,Dx,hCx,hDx,hx⟩ := regular_singleJetWord_D_bound R x.form T hT c
  obtain ⟨Cy,Dy,hCy,hDy,hy⟩ := regular_singleJetWord_D_bound R y.form T hT c
  let C := max Cx Cy
  let D := max Dx Dy
  have hC : 1 ≤ C := hCx.trans (le_max_left _ _)
  have hD : 1 ≤ D := hDx.trans (le_max_left _ _)
  refine ⟨jetMajorantBase c C D,by unfold jetMajorantBase; positivity,?_⟩
  intro τ time tr g w m hw hb hm hk hl ht
  let l := fullJetProgram .x time tr g w
  let r := fullJetProgram .y time tr g w
  let lx := jetUnderlying l
  let ly := jetUnderlying r
  have hL := fullJetProgram_stats .x time tr g w
  have hR := fullJetProgram_stats .y time tr g w
  have hB := jetProgram_pairBudget time tr w
  have hW := jetProgram_pairWeight time tr w
  have hI := jetProgram_pairIntervals time tr w
  rw [← hL.2.2.2.1,← hR.2.2.2.1] at hB
  rw [← hL.2.1,← hR.2.1,← hL.2.2.1,← hR.2.2.1] at hW
  rw [← hL.1,← hR.1] at hI
  have htx : elapsed lx ≤ T := hL.2.2.2.2.1.trans_le ((jetProgram_time .x time tr w).trans_le (ht .x))
  have hty : elapsed ly ≤ T := hR.2.2.2.2.1.trans_le ((jetProgram_time .y time tr w).trans_le (ht .y))
  have hbx : jetBudget l ≤ c := by change jetBudget l+jetBudget r ≤ _ at hB; omega
  have hby : jetBudget r ≤ c := by change jetBudget l+jetBudget r ≤ _ at hB; omega
  have hlenx : lx.length ≤ 3*m+c+1 := by
    have hh := jetProgram_length .x time tr w
    have hh' := hL.2.2.2.2.2
    change lx.length=(jetUnderlying (jetProgram .x time tr w)).length+1 at hh'
    omega
  have hleny : ly.length ≤ 3*m+c+1 := by
    have hh := jetProgram_length .y time tr w
    have hh' := hR.2.2.2.2.2
    change ly.length=(jetUnderlying (jetProgram .y time tr w)).length+1 at hh'
    omega
  have hmx : intervalNumber lx + intervalNumber ly=m := hI.trans hm
  have hkx : traceFactorWeight lx+traceFactorWeight ly ≤ m+c := by
    change traceFactorWeight lx+traceFactorWeight ly+outer l+outer r=atomWeight w at hW
    omega
  rw [pairActionProbe_word_normal_program,abs_mul,
    scalarRun_jet_normal_abs R τ _ (fullJetProgram_ordered .x time tr g w hw),
    scalarRun_jet_normal_abs R τ _ (fullJetProgram_ordered .y time tr g w hw)]
  have hfX := FiniteChartFamily.singleJetWord R τ (letters l) x.form.charts ⟨x.form.finiteAxes,x.form.finiteDependence⟩
  have hfY := FiniteChartFamily.singleJetWord R τ (letters r) y.form.charts ⟨y.form.finiteAxes,y.form.finiteDependence⟩
  by_cases hIx : x.monomial⊆chartAxes x.n
  swap
  · have hz := (hfX.differential_iterate R τ _ (outer l)).1 x.n x.labels (cutCoordinates x.v) x.monomial hIx
    change |((R.connection τ).D^[outer l] (applySingleJetWord (R.connection τ) (letters l) x.form.charts)) x.n x.labels (cutCoordinates x.v) x.monomial| * _ ≤ _
    rw [hz,abs_zero,zero_mul]; unfold fixedCoefficientMajorant jetMajorantBase; positivity
  by_cases hIy : y.monomial⊆chartAxes y.n
  swap
  · have hz := (hfY.differential_iterate R τ _ (outer r)).1 y.n y.labels (cutCoordinates y.v) y.monomial hIy
    change _ * |((R.connection τ).D^[outer r] (applySingleJetWord (R.connection τ) (letters r) y.form.charts)) y.n y.labels (cutCoordinates y.v) y.monomial| ≤ _
    rw [hz,abs_zero,mul_zero]; unfold fixedCoefficientMajorant jetMajorantBase; positivity
  have hx' := hx τ ⟨x.n,x.labels⟩ (letters l) htx x.v x.valid x.monomial hIx (outer l) hbx
  have hy' := hy τ ⟨y.n,y.labels⟩ (letters r) hty y.v y.valid y.monomial hIy (outer r) hby
  let X := jetFixedMajorant c x.n (intervalNumber lx) (traceFactorWeight lx) lx.length C D
  let Y := jetFixedMajorant c y.n (intervalNumber ly) (traceFactorWeight ly) ly.length C D
  have hX : jetFixedMajorant c x.n (intervalNumber lx) (traceFactorWeight lx) lx.length Cx Dx ≤ X := by
    unfold X jetFixedMajorant; gcongr <;> exact le_max_left _ _
  have hY : jetFixedMajorant c y.n (intervalNumber ly) (traceFactorWeight ly) ly.length Cy Dy ≤ Y := by
    unfold Y jetFixedMajorant; gcongr <;> exact le_max_right _ _
  have hX' : _ ≤ X := (show _ ≤ jetFixedMajorant c x.n (intervalNumber lx) (traceFactorWeight lx) lx.length Cx Dx by simpa [jetFixedMajorant,lx,jetUnderlying] using hx').trans hX
  have hY' : _ ≤ Y := (show _ ≤ jetFixedMajorant c y.n (intervalNumber ly) (traceFactorWeight ly) ly.length Cy Dy by simpa [jetFixedMajorant,ly,jetUnderlying] using hy').trans hY
  exact (mul_le_mul hX' hY' (abs_nonneg _) (by unfold X jetFixedMajorant; positivity)).trans
    (jetPair_majorant_arithmetic _ _ _ _ _ _ _ _ c m C D hC hD hmx hkx hlenx hleny)

end Novikov.PathCalculus

namespace Novikov.PathCalculus

open IntegratedWords
open scoped NNReal BigOperators

variable {G : Type*} [Group G]

theorem labelAtoms_time (s : Side) (u : ℕ→ℝ≥0) (w : OperatorWord) (b : ℕ) :
    atomActualTime s (extendNatural u) (labelAtoms w b)=(wordTime (timeAssignmentAux u w b) s:ℝ) := by
  induction w generalizing b with
  | nil => rfl
  | cons a w ih =>
    rcases a with ⟨k,t⟩
    cases k <;> cases s <;> cases t <;> simp [labelAtoms,timeAssignmentAux,atomActualTime,atomVariables,Atom.variable,
      List.filterMap_cons,wordTime,TimedOperator.time] at ih ⊢ <;> rw [← ih]

theorem labelAtoms_time_bound (m : ℕ) (q : IntegratedWord m) (u : Times m) (T : ℝ)
    (hu : u∈timeSimplex m T) (s : Side) :
    atomActualTime s (extendNatural (fun i=>if h:i < m then Real.toNNReal (u ⟨i,h⟩) else 0)) (labelAtoms q.word 0) ≤ T := by
  rw [labelAtoms_time,← timeAssignment,wordTime_sideTime q u hu.1 s]
  apply le_trans _ hu.2
  unfold IntegratedWords.sideTime totalTime
  apply Finset.sum_le_sum
  intro i hi
  split_ifs <;> first | exact le_rfl | exact hu.1 i

theorem normalExpansion_action_bound (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1)
    (time : ℝ≥0→ℝ≥0) (tr : ℝ≥0→G) (g : G) (x y : ChartTestValue G)
    (w : AtomWord) (M : ℝ) (hM : 0 ≤ M)
    (hbound : ∀ v : AtomWord, IsNormal v → PreservesBounds w v →
      |pairActionProbe x y g (evaluateWord (jetAction (R.connection τ) time tr) v)| ≤ M) :
    |pairActionProbe x y g (evaluateWord (jetAction (R.connection τ) time tr) w)| ≤ 
      ((1+3*w.length^2:ℕ):ℝ)^(dCount w+1)*M := by
  let A := jetAction (R.connection τ) time tr
  let P := pairActionProbe x y g
  obtain ⟨l,hl,hn⟩ := quantitative_signed_normal_form_for A (fun a b h=>jetAction_reduction R τ time tr a b h) w
  have hsum : |P (evaluateTerms A l)| ≤ (l.length:ℝ)*M := by
    have hb (t : List (ℤ×AtomWord)) (ht : ∀ r∈t,IsNormal r.2 ∧ PreservesBounds w r.2 ∧ UnitSign r.1) :
        |P (evaluateTerms A t)| ≤ (t.length:ℝ)*M := by
      induction t with
      | nil => simp [evaluateTerms]
      | cons a t ih =>
        have ha := ht a (by simp)
        have hs : |a.1|=1 := by rcases ha.2.2 with h|h <;> simp [h]
        change |P (a.1 • evaluateWord A a.2+evaluateTerms A t)| ≤ _
        rw [map_add,map_zsmul]
        calc
          _ ≤ |a.1 • P (evaluateWord A a.2)|+|P (evaluateTerms A t)| := abs_add_le _ _
          _ ≤ M+(t.length:ℝ)*M := by
            rw [abs_zsmul,hs,one_smul]
            exact add_le_add (hbound a.2 ha.1 ha.2.1) (ih (fun r hr=>ht r (by simp [hr])))
          _ = _ := by simp [Nat.cast_succ,add_mul]; ring
    exact hb l hl.2
  rw [← hl.1]
  have hn' : (l.length:ℝ) ≤ ((1+3*w.length^2:ℕ):ℝ)^(dCount w+1) := by exact_mod_cast hn
  exact hsum.trans (mul_le_mul_of_nonneg_right hn' hM)

end Novikov.PathCalculus

namespace Novikov.PathCalculus

open IntegratedWords MeasureTheory
open scoped NNReal BigOperators

variable {G : Type*} [Group G]

theorem regular_general_fixedCoefficient_bound (R : RegularPathConnection G) (x y : ChartTestValue G)
    (T : ℝ) (hT : 0 ≤ T) (c : ℕ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ τ m (q : IntegratedWord m), SyntaxBound c q.word →
      ∀ u∈timeSimplex m T, ∀ g : Fin (m+1)→G,
      |evaluatedScalar (R.connection τ) q u g x y| ≤ fixedCoefficientMajorant L (x.n+y.n) (13*c+4) m := by
  obtain ⟨L,hL,h⟩ := regular_jet_normalPair_bound R x y T hT c
  let E : ℝ := (1+3*(c+2:ℝ)^2)^(c+1)
  have hE : 1 ≤ E := by unfold E; exact one_le_pow₀ (by nlinarith [sq_nonneg (c+2:ℝ)])
  refine ⟨E*L,by positivity,?_⟩
  intro τ m q hq u hu g
  let U := fun i : ℕ=>if h : i < m then Real.toNNReal (u ⟨i,h⟩) else 0
  let G' := fun i : ℕ=>if h : i < m+1 then g ⟨i,h⟩ else 1
  let time := extendNatural U
  let tr := extendNatural (fun i=>G' (i+1))
  let w := labelAtoms q.word 0
  have hb : atomBudget w ≤ c := (labelAtoms_budget q.word 0).trans hq.1
  have hm : atomIntervals w=m := (labelAtoms_intervals q.word 0).trans q.length_eq
  have hk0 := hq.2
  rw [q.length_eq] at hk0
  have hk : atomWeight w ≤ m+c := by rw [show atomWeight w=wordWeight q.word from labelAtoms_weight _ _]; exact hk0
  have hl : w.length ≤ 2*m+c := by
    have hh := wordLength_le q.word
    rw [q.length_eq] at hh
    have hh' := labelAtoms_length q.word 0
    change w.length=q.word.length at hh'
    omega
  have hd : dCount w ≤ c := by rw [show dCount w=atomBudget w from labelAtoms_dCount _ _]; exact hb
  have ht (s : Side) : atomActualTime s time w ≤ T := labelAtoms_time_bound m q u T hu s
  let N : ℝ := 1+(x.n+y.n:ℕ)+m
  have hN : 1 ≤ N := by unfold N; linarith [Nat.cast_nonneg (α:=ℝ) (x.n+y.n),Nat.cast_nonneg (α:=ℝ) m]
  let M := fixedCoefficientMajorant L (x.n+y.n) (11*c+2) m
  have hM : 0 ≤ M := by unfold M fixedCoefficientMajorant; positivity
  rw [pairActionProbe_integrated]
  change |pairActionProbe x y (g 0) (evaluateWord (jetAction (R.connection τ) time tr) w)| ≤ _
  have hB := normalExpansion_action_bound R τ time tr (g 0) x y w M hM (fun v hv hs=>
    h τ time tr (g 0) v m hv (hs.2.2.2.2.1.trans hb) (hs.2.1.trans hm) (hs.2.2.2.1.trans hk) (hs.2.2.2.2.2.1.trans hl)
      (fun s=>by unfold atomActualTime; rw [hs.2.2.2.2.2.2]; exact ht s))
  have hlen : (w.length:ℝ) ≤ (c+2:ℝ)*N := by
    have hh : (w.length:ℝ) ≤ 2*(m:ℝ)+c := by exact_mod_cast hl
    unfold N; nlinarith [Nat.cast_nonneg (α:=ℝ) (x.n+y.n),Nat.cast_nonneg (α:=ℝ) m,Nat.cast_nonneg (α:=ℝ) c]
  have hpoly : ((1+3*w.length^2:ℕ):ℝ)^(dCount w+1) ≤ E*N^(2*(c+1)) := by
    push_cast
    have he : 1+3*(w.length:ℝ)^2 ≤ (1+3*(c+2:ℝ)^2)*N^2 := by
      nlinarith [pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ w.length) hlen 2,sq_nonneg N]
    calc
      _ ≤ ((1+3*(c+2:ℝ)^2)*N^2)^(dCount w+1) := pow_le_pow_left₀ (by positivity) he _
      _ ≤ ((1+3*(c+2:ℝ)^2)*N^2)^(c+1) := pow_le_pow_right₀ (by nlinarith [(one_le_pow₀ hN : 1≤N^2),sq_nonneg (c+2:ℝ)]) (by omega)
      _ = _ := by unfold E; rw [mul_pow,pow_mul]
  calc
    _ ≤ ((1+3*w.length^2:ℕ):ℝ)^(dCount w+1)*M := hB
    _ ≤ E*N^(2*(c+1))*M := mul_le_mul_of_nonneg_right hpoly hM
    _ ≤ E^(x.n+y.n+m+1)*N^(2*(c+1))*M := by
      have hh : E ≤ E^(x.n+y.n+m+1) := (pow_one E).symm.le.trans (pow_le_pow_right₀ hE (by omega))
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh (by positivity)) hM
    _ = _ := by
      change E^(x.n+y.n+m+1)*N^(2*(c+1))*(L^(x.n+y.n+m+1)*N^(11*c+2)*(1+(m:ℝ))^((3/4:ℝ)*m)) =
        (E*L)^(x.n+y.n+m+1)*N^(13*c+4)*(1+(m:ℝ))^((3/4:ℝ)*m)
      rw [mul_pow,show 13*c+4=2*(c+1)+(11*c+2) by omega,pow_add N (2*(c+1)) (11*c+2)]
      ring

end Novikov.PathCalculus

namespace Novikov.PathCalculus

open Gr IntegratedWords MeasureTheory Set Function
open scoped NNReal BigOperators

variable {G : Type*} [Group G]

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

local instance instRealAlgebraPathGeneral : NormedAlgebra ℝ A := NormedAlgebra.restrictScalars ℝ ℂ A

theorem regular_general_series_absoluteSummable (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1)
    (α : Bost.IsometricAction ℂ G A) (p : Bost.CrossedProduct α) (x y : ChartTestValue G) (h : G)
    (s : AdmissibleSeries) :
    Summable (fun m=>((s.1 m).map fun q=>‖evaluateIntegratedWord (R.connection τ) α p q x y h‖).sum) := by
  obtain ⟨T₀,c,K,hT₀,hK,hcount,hword⟩ := s.2
  apply evaluateSeries_summable_of_supported_coefficient_bound
  intro T hT
  obtain ⟨L,hL,hb⟩ := regular_general_fixedCoefficient_bound R x y T hT c
  exact ⟨L,hL,13*c+4,fun m q hq u hu g=>hb τ m q (hword m q hq).1 u hu g⟩

theorem regular_general_series_integrable (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1)
    (α : Bost.IsometricAction ℂ G A) (p : Bost.CrossedProduct α) (x y : ChartTestValue G) (h : G)
    (s : AdmissibleSeries) :
    SeriesIntegrable (R.connection τ) α p x y h s.1 := by
  obtain ⟨T,c,K,hT,hK,hcount,hword⟩ := s.2
  obtain ⟨L,hL,hb⟩ := regular_general_fixedCoefficient_bound R x y T hT c
  intro m q hq
  simp_rw [wordKernel_eq (R.connection τ) α p x y h m q]
  obtain ⟨hsyntax,hcont,hsupp,_⟩ := hword m q hq
  exact evaluateIntegratedWord_integrable (R.connection τ) α p q x y h T _
    (fixedCoefficientMajorant_nonneg _ hL _ _ _) (fun u hu g=>hb τ m q hsyntax u hu g) hcont.continuousOn hsupp

theorem regular_general_series_summable (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1)
    (α : Bost.IsometricAction ℂ G A) (p : Bost.CrossedProduct α) (x y : ChartTestValue G) (h : G)
    (s : AdmissibleSeries) :
    SeriesSummable (R.connection τ) α p x y h s.1 := by
  have hs := regular_general_series_absoluteSummable R τ α p x y h s
  apply Summable.of_norm
  apply Summable.of_nonneg_of_le (fun _=>norm_nonneg _) _ hs
  intro m
  have hh (l : List (IntegratedWord m)) : ‖(l.map fun q=>evaluateIntegratedWord (R.connection τ) α p q x y h).sum‖≤
      (l.map fun q=>‖evaluateIntegratedWord (R.connection τ) α p q x y h‖).sum := by
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons,List.sum_cons]
      exact (norm_add_le _ _).trans (add_le_add_right ih _)
  exact hh (s.1 m)

end Novikov.PathCalculus
