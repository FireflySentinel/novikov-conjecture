module

public import Novikov.PathGeneralConvergence
public import Novikov.PathDerivativeProbes

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open Gr JetScalarStep IntegratedWords
open scoped NNReal ContDiff

variable {G : Type*} [Group G]

def pairDerivativeProbe (x y : ChartTestValue G) (qx qy : List ℤ) (g : G) : PairAction G →+ ℝ where
  toFun A := (translationAction g*A)
    (simplePairKernel ⟨x.form.charts,x.form.smooth⟩ (smoothDerivativeProbe y qy))
    (smoothDerivativeProbe x qx) ⟨y.form.charts,y.form.smooth⟩
  map_zero' := by simp
  map_add' A B := by rw [mul_add]; rfl

theorem pairDerivativeProbe_pair (x y : ChartTestValue G) (qx qy : List ℤ) (g : G) (a b : ChartEnd G) :
    pairDerivativeProbe x y qx qy g (pairAction a b) =
      smoothDerivativeProbe x qx (smoothTranslation g (a ⟨x.form.charts,x.form.smooth⟩)) *
      smoothDerivativeProbe y qy (b (smoothTranslation g⁻¹ ⟨y.form.charts,y.form.smooth⟩)) := by
  simp [pairDerivativeProbe,translationAction]

theorem pairDerivativeProbe_normal_program (C : ChartConnection G) (time : ℝ≥0→ℝ≥0) (tr : ℝ≥0→G) (g : G)
    (w : AtomWord) (x y : ChartTestValue G) (qx qy : List ℤ) :
    pairDerivativeProbe x y qx qy g (evaluateWord (jetAction C time tr) w) =
      smoothDerivativeProbe x qx (run C (fullJetProgram .x time tr g w) ⟨x.form.charts,x.form.smooth⟩) *
      smoothDerivativeProbe y qy (run C (fullJetProgram .y time tr g w) ⟨y.form.charts,y.form.smooth⟩) := by
  rw [jetAction_word_program,pairDerivativeProbe_pair]
  simp [fullJetProgram,JetScalarStep.run_append,run,acts]

def evaluatedDerivativeScalar {m : ℕ} (C : ChartConnection G) (q : IntegratedWord m) (u : Times m)
    (g : Fin (m+1)→G) (x y : ChartTestValue G) (qx qy : List ℤ) : ℝ :=
  let W := expandWord (timeAssignment q.word u) g
  localDerivs qx ((evaluateFirst C W x.form.charts) x.n x.labels) (cutCoordinates x.v) x.monomial *
    localDerivs qy ((evaluateSecond C W y.form.charts) y.n y.labels) (cutCoordinates y.v) y.monomial

theorem pairDerivativeProbe_integrated {m : ℕ} (C : ChartConnection G) (q : IntegratedWord m) (u : Times m)
    (g : Fin (m+1)→G) (x y : ChartTestValue G) (qx qy : List ℤ) :
    evaluatedDerivativeScalar C q u g x y qx qy =
      let U := fun i : ℕ=> if h : i < m then Real.toNNReal (u ⟨i,h⟩) else 0
      let G' := fun i : ℕ=>if h : i < m+1 then g ⟨i,h⟩ else 1
      pairDerivativeProbe x y qx qy (g 0)
        (evaluateWord (jetAction C (extendNatural U) (extendNatural (fun i=>G' (i+1)))) (labelAtoms q.word 0)) := by
  let U := fun i : ℕ=> if h : i < m then Real.toNNReal (u ⟨i,h⟩) else 0
  let G' := fun i : ℕ=>if h : i < m+1 then g ⟨i,h⟩ else 1
  let W := ExpandedOperator.translation (g 0) :: expandWordAux G' (timeAssignmentAux U q.word 0) 1
  symm
  change pairDerivativeProbe x y qx qy (g 0)
    (evaluateWord (jetAction C (extendNatural U) (extendNatural (fun i=>G' (i+1)))) (labelAtoms q.word 0)) = _
  rw [labelAtoms_action C U G',expandedAction_word,pairDerivativeProbe_pair]
  change smoothDerivativeProbe x qx (smoothFirstWord C W ⟨x.form.charts,x.form.smooth⟩) *
    smoothDerivativeProbe y qy (smoothSecondWord C W ⟨y.form.charts,y.form.smooth⟩) = _
  change localDerivs qx ((smoothFirstWord C W ⟨x.form.charts,x.form.smooth⟩).val x.n x.labels) (cutCoordinates x.v) x.monomial *
    localDerivs qy ((smoothSecondWord C W ⟨y.form.charts,y.form.smooth⟩).val y.n y.labels) (cutCoordinates y.v) y.monomial = _
  rw [smoothFirstWord_eval,smoothSecondWord_eval]
  rfl

end Novikov.PathCalculus


namespace Novikov.PathCalculus

open Gr JetScalarStep IntegratedWords
open scoped NNReal ContDiff

variable {G : Type*} [Group G]

theorem regular_jet_normalDerivativePair_uniform (R : RegularPathConnection G) (f₁ f₂ : TestForm G)
    (T : ℝ) (hT : 0 ≤ T) (c : ℕ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (x y : ChartTestValue G) (qx qy : List ℤ),
      x.form=f₁ → y.form=f₂ →
      (∀ i∈qx,i∈chartAxes x.n) → (∀ i∈qy,i∈chartAxes y.n) → ∀ τ (time : ℝ≥0→ℝ≥0) (tr : ℝ≥0→G) (g : G) (w : AtomWord) (m : ℕ),
      IsNormal w → atomBudget w+qx.length+qy.length ≤ c → atomIntervals w=m → atomWeight w ≤ m + c → w.length ≤ 2*m+c →
      (∀ s,atomActualTime s time w ≤ T) →
      |pairDerivativeProbe x y qx qy g (evaluateWord (jetAction (R.connection τ) time tr) w)| ≤ 
        fixedCoefficientMajorant L (x.n+y.n) (11*c+2) m := by
  obtain ⟨Cx,Dx,hCx,hDx,hx⟩ := regular_singleJetWord_D_mixed_bound R f₁ T hT c
  obtain ⟨Cy,Dy,hCy,hDy,hy⟩ := regular_singleJetWord_D_mixed_bound R f₂ T hT c
  let C := max Cx Cy
  let D := max Dx Dy
  have hC : 1 ≤ C := hCx.trans (le_max_left _ _)
  have hD : 1 ≤ D := hDx.trans (le_max_left _ _)
  refine ⟨jetMajorantBase c C D,by unfold jetMajorantBase; positivity,?_⟩
  intro x y qx qy he₁ he₂ hxq hyq τ time tr g w m hw hb hm hk hl ht
  rw [← he₁] at hx
  rw [← he₂] at hy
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
  have hbx : jetBudget l + qx.length ≤ c := by change jetBudget l+jetBudget r ≤ _ at hB; omega
  have hby : jetBudget r + qy.length ≤ c := by change jetBudget l+jetBudget r ≤ _ at hB; omega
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
  rw [pairDerivativeProbe_normal_program,abs_mul,
    scalarRun_jet_normal_derivative_abs R τ _ (fullJetProgram_ordered .x time tr g w hw) x qx,
    scalarRun_jet_normal_derivative_abs R τ _ (fullJetProgram_ordered .y time tr g w hw) y qy]
  have hfX := FiniteChartFamily.singleJetWord R τ (letters l) x.form.charts ⟨x.form.finiteAxes,x.form.finiteDependence⟩
  have hfY := FiniteChartFamily.singleJetWord R τ (letters r) y.form.charts ⟨y.form.finiteAxes,y.form.finiteDependence⟩
  by_cases hIx : x.monomial⊆chartAxes x.n
  swap
  · have hz := localDerivs_finiteAxes (hfX.differential_iterate R τ _ (outer l)).1 x.n x.labels qx (cutCoordinates x.v) x.monomial hIx
    change |localDerivs qx (((R.connection τ).D^[outer l] (applySingleJetWord (R.connection τ) (letters l) x.form.charts)) x.n x.labels) (cutCoordinates x.v) x.monomial| * _ ≤ _
    rw [hz,abs_zero,zero_mul]; unfold fixedCoefficientMajorant jetMajorantBase; positivity
  by_cases hIy : y.monomial⊆chartAxes y.n
  swap
  · have hz := localDerivs_finiteAxes (hfY.differential_iterate R τ _ (outer r)).1 y.n y.labels qy (cutCoordinates y.v) y.monomial hIy
    change _ * |localDerivs qy (((R.connection τ).D^[outer r] (applySingleJetWord (R.connection τ) (letters r) y.form.charts)) y.n y.labels) (cutCoordinates y.v) y.monomial| ≤ _
    rw [hz,abs_zero,mul_zero]; unfold fixedCoefficientMajorant jetMajorantBase; positivity
  have hx' := hx τ ⟨x.n,x.labels⟩ (letters l) htx x.v x.valid x.monomial hIx (outer l) qx hbx hxq
  have hy' := hy τ ⟨y.n,y.labels⟩ (letters r) hty y.v y.valid y.monomial hIy (outer r) qy hby hyq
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


theorem regular_jet_normalDerivativePair_bound (R : RegularPathConnection G) (x y : ChartTestValue G) (qx qy : List ℤ)
    (hxq : ∀ i∈qx,i∈chartAxes x.n) (hyq : ∀ i∈qy,i∈chartAxes y.n) (T : ℝ) (hT : 0 ≤ T) (c : ℕ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ τ (time : ℝ≥0→ℝ≥0) (tr : ℝ≥0→G) (g : G) (w : AtomWord) (m : ℕ),
      IsNormal w → atomBudget w+qx.length+qy.length ≤ c → atomIntervals w=m → atomWeight w ≤ m + c → w.length ≤ 2*m+c →
      (∀ s,atomActualTime s time w ≤ T) →
      |pairDerivativeProbe x y qx qy g (evaluateWord (jetAction (R.connection τ) time tr) w)| ≤ 
        fixedCoefficientMajorant L (x.n+y.n) (11*c+2) m := by
  obtain ⟨L,hL,h⟩ := regular_jet_normalDerivativePair_uniform R x.form y.form T hT c
  exact ⟨L,hL,h x y qx qy rfl rfl hxq hyq⟩

theorem normalExpansion_probe_bound (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1)
    (time : ℝ≥0→ℝ≥0) (tr : ℝ≥0→G) (P : PairAction G →+ ℝ)
    (w : AtomWord) (M : ℝ) (hM : 0 ≤ M)
    (hbound : ∀ v : AtomWord, IsNormal v → PreservesBounds w v →
      |P (evaluateWord (jetAction (R.connection τ) time tr) v)| ≤ M) :
    |P (evaluateWord (jetAction (R.connection τ) time tr) w)| ≤ 
      ((1+3*w.length^2:ℕ):ℝ)^(dCount w+1)*M := by
  let A := jetAction (R.connection τ) time tr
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

open Gr JetScalarStep IntegratedWords
open scoped NNReal ContDiff

variable {G : Type*} [Group G]

theorem regular_general_fixedDerivative_uniform (R : RegularPathConnection G) (f₁ f₂ : TestForm G)
    (T : ℝ) (hT : 0 ≤ T) (b j : ℕ) :
    let c := b+j
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (x y : ChartTestValue G) (qx qy : List ℤ),
      x.form=f₁ → y.form=f₂ → qx.length+qy.length≤j →
      (∀ i∈qx,i∈chartAxes x.n) → (∀ i∈qy,i∈chartAxes y.n) → ∀ τ m (q : IntegratedWord m), SyntaxBound b q.word →
      ∀ u∈timeSimplex m T, ∀ g : Fin (m+1)→G,
      |evaluatedDerivativeScalar (R.connection τ) q u g x y qx qy| ≤ fixedCoefficientMajorant L (x.n+y.n) (13*c+4) m := by
  dsimp only
  let c := b+j
  obtain ⟨L,hL,h⟩ := regular_jet_normalDerivativePair_uniform R f₁ f₂ T hT c
  let E : ℝ := (1+3*(c+2:ℝ)^2)^(c+1)
  have hE : 1 ≤ E := by unfold E; exact one_le_pow₀ (by nlinarith [sq_nonneg (c+2:ℝ)])
  refine ⟨E*L,by positivity,?_⟩
  intro x y qx qy he₁ he₂ hj hxq hyq τ m q hq u hu g
  let U := fun i : ℕ=>if h : i < m then Real.toNNReal (u ⟨i,h⟩) else 0
  let G' := fun i : ℕ=>if h : i < m+1 then g ⟨i,h⟩ else 1
  let time := extendNatural U
  let tr := extendNatural (fun i=>G' (i+1))
  let w := labelAtoms q.word 0
  have hb : atomBudget w ≤ b := (labelAtoms_budget q.word 0).trans hq.1
  have hm : atomIntervals w=m := (labelAtoms_intervals q.word 0).trans q.length_eq
  have hk0 := hq.2
  rw [q.length_eq] at hk0
  have hk : atomWeight w ≤ m+c := by rw [show atomWeight w=wordWeight q.word from labelAtoms_weight _ _]; exact hk0.trans (by unfold c; omega)
  have hl : w.length ≤ 2*m+c := by
    have hh := wordLength_le q.word
    rw [q.length_eq] at hh
    have hh' := labelAtoms_length q.word 0
    change w.length=q.word.length at hh'
    unfold c
    omega
  have hd : dCount w ≤ c := by rw [show dCount w=atomBudget w from labelAtoms_dCount _ _]; exact hb.trans (by unfold c; omega)
  have ht (s : Side) : atomActualTime s time w ≤ T := labelAtoms_time_bound m q u T hu s
  let N : ℝ := 1+(x.n+y.n:ℕ)+m
  have hN : 1 ≤ N := by unfold N; linarith [Nat.cast_nonneg (α:=ℝ) (x.n+y.n),Nat.cast_nonneg (α:=ℝ) m]
  let M := fixedCoefficientMajorant L (x.n+y.n) (11*c+2) m
  have hM : 0 ≤ M := by unfold M fixedCoefficientMajorant; positivity
  rw [pairDerivativeProbe_integrated]
  change |pairDerivativeProbe x y qx qy (g 0) (evaluateWord (jetAction (R.connection τ) time tr) w)| ≤ _
  have hB := normalExpansion_probe_bound R τ time tr (pairDerivativeProbe x y qx qy (g 0)) w M hM (fun v hv hs=>
    h x y qx qy he₁ he₂ hxq hyq τ time tr (g 0) v m hv (by have := hs.2.2.2.2.1.trans hb; unfold c; omega) (hs.2.1.trans hm) (hs.2.2.2.1.trans hk) (hs.2.2.2.2.2.1.trans hl)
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


theorem regular_general_fixedDerivative_bound (R : RegularPathConnection G) (x y : ChartTestValue G)
    (qx qy : List ℤ) (hxq : ∀ i∈qx,i∈chartAxes x.n) (hyq : ∀ i∈qy,i∈chartAxes y.n)
    (T : ℝ) (hT : 0 ≤ T) (b : ℕ) :
    let c := b+qx.length+qy.length
    ∃ L : ℝ, 0 ≤ L ∧ ∀ τ m (q : IntegratedWord m), SyntaxBound b q.word →
      ∀ u∈timeSimplex m T, ∀ g : Fin (m+1)→G,
      |evaluatedDerivativeScalar (R.connection τ) q u g x y qx qy| ≤ fixedCoefficientMajorant L (x.n+y.n) (13*c+4) m := by
  obtain ⟨L,hL,h⟩ := regular_general_fixedDerivative_uniform R x.form y.form T hT b (qx.length+qy.length)
  refine ⟨L,hL,?_⟩
  simpa only [Nat.add_assoc] using h x y qx qy rfl rfl le_rfl hxq hyq

end Novikov.PathCalculus

namespace Novikov.PathCalculus

open Gr JetScalarStep IntegratedWords MeasureTheory Set
open scoped NNReal ContDiff BigOperators

variable {G A : Type*} [Group G] [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

def evaluateDerivativeTerm {m : ℕ} (C : ChartConnection G) (α : Bost.IsometricAction ℂ G A)
    (p : Bost.CrossedProduct α) (q : IntegratedWord m) (u : Times m) (g : Fin (m+1)→G)
    (x y : ChartTestValue G) (qx qy : List ℤ) (h : G) : A :=
  ((evaluatedDerivativeScalar C q u g x y qx qy:ℝ):ℂ) • coefficientAt α p (List.ofFn g) h

def evaluateIntegratedDerivative {m : ℕ} (C : ChartConnection G) (α : Bost.IsometricAction ℂ G A)
    (p : Bost.CrossedProduct α) (q : IntegratedWord m) (x y : ChartTestValue G) (qx qy : List ℤ) (h : G) : A :=
  ∫ u in orthant m, ((q.multiplier u:ℝ):ℂ) •
    ∑' g : Fin (m+1)→G, evaluateDerivativeTerm C α p q u g x y qx qy h

theorem evaluateDerivativeTerm_summable {m : ℕ} (C : ChartConnection G) (α : Bost.IsometricAction ℂ G A)
    (p : Bost.CrossedProduct α) (q : IntegratedWord m) (x y : ChartTestValue G) (qx qy : List ℤ) (h : G)
    (u : Times m) (B : ℝ) (hb : ∀ g, |evaluatedDerivativeScalar C q u g x y qx qy| ≤ B) :
    Summable (fun g=>‖evaluateDerivativeTerm C α p q u g x y qx qy h‖) ∧
      (∑' g,‖evaluateDerivativeTerm C α p q u g x y qx qy h‖)≤B*‖p‖^(m+1) := by
  obtain ⟨hs,ht⟩ := summable_tuple_prod (fun g => ‖p g‖) p.summable_norm (fun g => norm_nonneg _) (m+1)
  have hle (g : Fin (m+1)→G) : ‖evaluateDerivativeTerm C α p q u g x y qx qy h‖ ≤ B*∏ i,‖p (g i)‖ := by
    simp only [evaluateDerivativeTerm,norm_smul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul (hb g) (coefficientAt_bound α p g h) (norm_nonneg _)
      ((abs_nonneg _).trans (hb g))
  have hm := hs.mul_left B
  have hs' := Summable.of_nonneg_of_le (fun g => norm_nonneg _) hle hm
  exact ⟨hs', (hs'.tsum_le_tsum hle hm).trans_eq (by rw [tsum_mul_left,ht,Bost.CrossedProduct.norm_eq_tsum])⟩

theorem evaluateIntegratedDerivative_norm_le {m : ℕ} (C : ChartConnection G) (α : Bost.IsometricAction ℂ G A)
    (p : Bost.CrossedProduct α) (q : IntegratedWord m) (x y : ChartTestValue G) (qx qy : List ℤ) (h : G)
    (T B K : ℝ) (hT : 0≤T) (hK : 0≤K)
    (hsupp : ∀ u ∈ orthant m, T < totalTime u → q.multiplier u = 0)
    (hmult : ∀ u ∈ orthant m, |q.multiplier u| ≤ K)
    (hb : ∀ u ∈ timeSimplex m T, ∀ g, |evaluatedDerivativeScalar C q u g x y qx qy| ≤ B) :
    ‖evaluateIntegratedDerivative C α p q x y qx qy h‖ ≤ K*B*‖p‖^(m+1)*T^m/m.factorial := by
  let f := fun u : Times m => ((q.multiplier u:ℝ):ℂ) •
    ∑' g : Fin (m+1)→G,evaluateDerivativeTerm C α p q u g x y qx qy h
  have he : evaluateIntegratedDerivative C α p q x y qx qy h = ∫ u in timeSimplex m T, f u := by
    unfold evaluateIntegratedDerivative
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (orthant_measurable _) inter_subset_left
    intro u hu
    rw [hsupp u hu.1 (lt_of_not_ge (fun ht=>hu.2 ⟨hu.1,ht⟩)),Complex.ofReal_zero,zero_smul]
  rw [he]
  let μ := (volume : Measure (Times m)).restrict (timeSimplex m T)
  let : IsFiniteMeasure μ := ⟨by simpa [μ,Measure.restrict_apply_univ] using
    (lt_top_iff_ne_top.mpr (timeSimplex_measure_ne_top m T))⟩
  have hbound : ∀ᵐ u ∂μ, ‖f u‖≤K*B*‖p‖^(m+1) := by
    filter_upwards [ae_restrict_mem (measurableSet_timeSimplex m T)] with u hu
    obtain ⟨hs,hg⟩ := evaluateDerivativeTerm_summable C α p q x y qx qy h u B (hb u hu)
    unfold f
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,mul_assoc]
    exact mul_le_mul (hmult u hu.1) ((norm_tsum_le_tsum_norm hs).trans hg) (norm_nonneg _) hK
  calc
    _ ≤ (K*B*‖p‖^(m+1))*μ.real univ := norm_integral_le_of_norm_le_const hbound
    _ = _ := by simp [μ,Measure.real,timeSimplex_volume m T hT,mul_div_assoc]

end Novikov.PathCalculus


namespace Novikov.PathCalculus

open Gr IntegratedWords MeasureTheory Set
open scoped NNReal ContDiff BigOperators

variable {G A : Type*} [Group G] [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

theorem integratedDerivative_summable_of_supported_coefficient_bound
    (C : ChartConnection G) (α : Bost.IsometricAction ℂ G A) (p : Bost.CrossedProduct α)
    (s : AdmissibleSeries) (x y : ChartTestValue G) (qx qy : List ℤ) (h : G)
    (hb : ∀ T, 0≤T → ∃ L : ℝ, 0≤L ∧ ∃ c : ℕ, ∀ m q, q∈s.1 m → ∀ u∈timeSimplex m T, ∀ g,
      |evaluatedDerivativeScalar C q u g x y qx qy| ≤ fixedCoefficientMajorant L (x.n+y.n) c m) :
    Summable (fun m => ((s.1 m).map fun q => ‖evaluateIntegratedDerivative C α p q x y qx qy h‖).sum) := by
  obtain ⟨T,e,K,hT,hK,hcount,hword⟩ := s.2
  obtain ⟨L,hL,c,hb⟩ := hb T hT
  have hK0 : 0≤K 0 := hK 0
  let d := x.n+y.n
  let R := max 1 L * max 1 (K 0) ^ 2 * max 1 ‖p‖
  have hR : 0≤R := by unfold R; positivity
  have hmaj : Summable (fun m : ℕ => fixedCoefficientMajorant R d c m * T^m / m.factorial) :=
    summable_fixedn_majorant R T hR hT d c
  refine Summable.of_nonneg_of_le (fun m => List.sum_nonneg fun x hx => by obtain ⟨q,_,rfl⟩ := List.mem_map.mp hx; positivity) (fun m => ?_) hmaj
  have hsingle (q : IntegratedWord m) (hq : q ∈ s.1 m) : ‖evaluateIntegratedDerivative C α p q x y qx qy h‖ ≤
      (K 0)^(m+1) * fixedCoefficientMajorant L d c m * ‖p‖^(m+1) * T^m / m.factorial := by
    obtain ⟨_,_,hsupp,hmult⟩ := hword m q hq
    exact evaluateIntegratedDerivative_norm_le C α p q x y qx qy h T _ _ hT
      (pow_nonneg (hK 0) _) hsupp (fun u hu => by simpa [coordDerivs] using hmult [] u hu) (fun u hu => hb m q hq u hu)
  have hsum (l : List (IntegratedWord m)) (hl : ∀ q ∈ l, q ∈ s.1 m) :
      (l.map fun q => ‖evaluateIntegratedDerivative C α p q x y qx qy h‖).sum ≤
      (l.length:ℝ) * ((K 0)^(m+1) * fixedCoefficientMajorant L d c m * ‖p‖^(m+1) * T^m / m.factorial) := by
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
      rw [add_comm (l.length:ℝ) 1,add_mul,one_mul]
      exact add_le_add (hsingle a (hl a (by simp))) (ih fun q hq => hl q (by simp [hq]))
  calc
    _ ≤ ((s.1 m).length:ℝ) * ((K 0)^(m+1) * fixedCoefficientMajorant L d c m * ‖p‖^(m+1) * T^m / m.factorial)  := hsum _ (fun q hq => hq)
    _ ≤ (K 0)^(m+1) * ((K 0)^(m+1) * fixedCoefficientMajorant L d c m * ‖p‖^(m+1) * T^m / m.factorial) := by
      exact mul_le_mul_of_nonneg_right (hcount m 0) (by have := fixedCoefficientMajorant_nonneg L hL d c m; positivity)
    _ ≤ fixedCoefficientMajorant R d c m * T^m / m.factorial := by
      have hh (b : ℝ) (hb : 0≤b) : b^(m+1) ≤ (max 1 b)^(d+m+1) :=
        (pow_le_pow_left₀ hb (le_max_right _ _) _).trans (pow_le_pow_right₀ (le_max_left _ _) (by omega))
      have hL' : L^(d+m+1) ≤ (max 1 L)^(d+m+1) := pow_le_pow_left₀ hL (le_max_right _ _) _
      have hK' := hh (K 0) (hK 0)
      have hp' := hh ‖p‖ (norm_nonneg p)
      unfold fixedCoefficientMajorant R
      rw [mul_pow,mul_pow,← pow_mul]
      calc
        _ ≤ (max 1 (K 0))^(d+m+1) * ((max 1 (K 0))^(d+m+1) *
            ((max 1 L)^(d+m+1)* (1+(d:ℝ)+m)^c * (1+(m:ℝ))^((3/4:ℝ)*m)) *
            (max 1 ‖p‖)^(d+m+1) * T^m / m.factorial) := by
          gcongr
        _ = _ := by rw [mul_comm 2 (d+m+1),pow_mul,pow_two]; ring


theorem regular_general_derivativeSeries_absoluteSummable (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1)
    (α : Bost.IsometricAction ℂ G A) (p : Bost.CrossedProduct α) (x y : ChartTestValue G)
    (qx qy : List ℤ) (hxq : ∀ i∈qx,i∈chartAxes x.n) (hyq : ∀ i∈qy,i∈chartAxes y.n)
    (h : G) (s : AdmissibleSeries) :
    Summable (fun m=>((s.1 m).map fun q=>‖evaluateIntegratedDerivative (R.connection τ) α p q x y qx qy h‖).sum) := by
  obtain ⟨T₀,c,K,hT₀,hK,hcount,hword⟩ := s.2
  apply integratedDerivative_summable_of_supported_coefficient_bound
  intro T hT
  obtain ⟨L,hL,hb⟩ := regular_general_fixedDerivative_bound R x y qx qy hxq hyq T hT c
  exact ⟨L,hL,13*(c+qx.length+qy.length)+4,fun m q hq u hu g=>hb τ m q (hword m q hq).1 u hu g⟩

end Novikov.PathCalculus

namespace Novikov.PathCalculus

open Gr IntegratedWords MeasureTheory Set
open scoped NNReal ContDiff BigOperators

variable {G A : Type*} [Group G] [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

theorem JointCD.coordinateDerivs {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : X→(ℤ→ℝ)→ℝ} (hf : JointCD f) (l : List ℤ) :
    JointCD (fun u=>formCoordinateDerivs l (f u)) := by
  induction l with
  | nil => exact hf
  | cons i l ih => exact ih.pd i

theorem evaluatedDerivativeScalar_continuousOn {m : ℕ} (C : ChartConnection G) (q : IntegratedWord m)
    (g : Fin (m+1)→G) (x y : ChartTestValue G) (qx qy : List ℤ) :
    ContinuousOn (fun u=>evaluatedDerivativeScalar C q u g x y qx qy) (orthant m) := by
  let W := expandedParamWord q.word g
  have hx := evaluateParamFirst_smooth C W (expandedParamWord_smooth q.word g) (JointChartSmooth.fixed x.form.smooth)
  have hy := evaluateParamSecond_smooth C W (expandedParamWord_smooth q.word g) (JointChartSmooth.fixed y.form.smooth)
  have hx' := ((hx x.n x.labels x.monomial).coordinateDerivs qx).parameter (cutCoordinates x.v)
  have hy' := ((hy y.n y.labels y.monomial).coordinateDerivs qy).parameter (cutCoordinates y.v)
  apply (hx'.continuous.mul hy'.continuous).continuousOn.congr
  intro u hu
  have hw := expandedParamWord_nonneg q.word g u hu
  change evaluatedDerivativeScalar C q u g x y qx qy =
    formCoordinateDerivs qx (fun v=>evaluateParamFirst C W u x.form.charts x.n x.labels v x.monomial) (cutCoordinates x.v) *
    formCoordinateDerivs qy (fun v=>evaluateParamSecond C W u y.form.charts y.n y.labels v y.monomial) (cutCoordinates y.v)
  rw [evaluateParamFirst_eq C W u hw,evaluateParamSecond_eq C W u hw,expandedParamWord_specialize]
  simp only [evaluatedDerivativeScalar,localDerivs_coeff]

theorem evaluateDerivativeGroup_continuousOn {m : ℕ} (C : ChartConnection G) (α : Bost.IsometricAction ℂ G A)
    (p : Bost.CrossedProduct α) (q : IntegratedWord m) (x y : ChartTestValue G) (qx qy : List ℤ) (h : G)
    (T B : ℝ) (hb : ∀ u ∈ timeSimplex m T, ∀ g, |evaluatedDerivativeScalar C q u g x y qx qy| ≤ B) :
    ContinuousOn (fun u=>∑' g : Fin (m+1)→G,evaluateDerivativeTerm C α p q u g x y qx qy h) (timeSimplex m T) := by
  apply continuousOn_tsum (u:=fun g : Fin (m+1)→G=>B*∏ i,‖p (g i)‖)
  · intro g
    exact ((Complex.continuous_ofReal.comp_continuousOn
      (evaluatedDerivativeScalar_continuousOn C q g x y qx qy)).smul continuousOn_const).mono inter_subset_left
  · exact (summable_tuple_prod (fun g=>‖p g‖) p.summable_norm (fun _=>norm_nonneg _) (m+1)).1.mul_left B
  · intro g u hu
    simp only [evaluateDerivativeTerm,norm_smul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul (hb u hu g) (coefficientAt_bound α p g h) (norm_nonneg _) ((abs_nonneg _).trans (hb u hu g))

theorem evaluateIntegratedDerivative_integrable {m : ℕ} (C : ChartConnection G) (α : Bost.IsometricAction ℂ G A)
    (p : Bost.CrossedProduct α) (q : IntegratedWord m) (x y : ChartTestValue G) (qx qy : List ℤ) (h : G)
    (T B : ℝ) (hb : ∀ u ∈ timeSimplex m T, ∀ g, |evaluatedDerivativeScalar C q u g x y qx qy| ≤ B)
    (hcont : ContinuousOn q.multiplier (orthant m))
    (hsupp : ∀ u ∈ orthant m, T < totalTime u → q.multiplier u=0) :
    IntegrableOn (fun u=>((q.multiplier u:ℝ):ℂ) •
      ∑' g : Fin (m+1)→G,evaluateDerivativeTerm C α p q u g x y qx qy h) (orthant m) := by
  let f := fun u : Times m=>((q.multiplier u:ℝ):ℂ) •
    ∑' g : Fin (m+1)→G,evaluateDerivativeTerm C α p q u g x y qx qy h
  have hc : ContinuousOn f (timeSimplex m T) :=
    (Complex.continuous_ofReal.comp_continuousOn (hcont.mono inter_subset_left)).smul
      (evaluateDerivativeGroup_continuousOn C α p q x y qx qy h T B hb)
  have hi : IntegrableOn f (timeSimplex m T) := hc.integrableOn_compact (timeSimplex_isCompact m T)
  have hI := hi.integrable_indicator (measurableSet_timeSimplex m T)
  apply IntegrableOn.congr_fun hI.integrableOn _ (orthant_measurable m)
  intro u hu
  by_cases ht : totalTime u≤T
  · exact indicator_of_mem (show u∈timeSimplex m T from ⟨hu,ht⟩) f
  · rw [indicator_of_notMem (show u∉timeSimplex m T from fun h=>ht h.2)]
    simp [hsupp u hu (lt_of_not_ge ht)]

end Novikov.PathCalculus
