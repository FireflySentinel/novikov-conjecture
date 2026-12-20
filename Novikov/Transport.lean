module

public import NovikovDefinitions.Transport

public import Novikov.TransportProduct
public import Novikov.Increments

@[expose] public section

open MeasureTheory Set Filter Finset Novikov.PathCalculus
open scoped BigOperators NNReal

namespace Novikov

noncomputable section

variable {G : Type*} [Group G]

namespace PathCalculus





theorem transportInitialCoordinate_snoc (l : List (SingleLetter G)) (a : SingleLetter G) :
    transportInitialCoordinate (l++[a])=(a.coordinateFactor)⁻¹*transportInitialCoordinate l := by
  simp [transportInitialCoordinate,List.prod_append,mul_inv_rev]

omit [Group G] in
theorem Chart.cutIndex_snoc_future {d : ℕ} (v : Fin d→ℝ) (a t : ℝ) (h : t<a) :
    Chart.cutIndex (Fin.snoc v a) t=(Chart.cutIndex v t).castSucc := by
  apply Fin.ext
  change (Finset.univ.filter fun i=>Fin.snoc (α:=fun _=>ℝ) v a i≤t).card=
    (Finset.univ.filter fun i=>v i≤t).card
  rw [Chart.card_filter_snoc,ite_eq_right (not_le.mpr h),add_zero]

theorem FullChart.terminal_initial_value (c : FullChart G) (l : List (SingleLetter G)) (t : UnitTime) :
    (c.terminal l).2.labels (Chart.cutIndex (fun i=>(c.terminal l).2.cuts i+elapsed l) t)=
      (c.2.path.translate (transportInitialCoordinate l)).value t := by
  induction l using List.reverseRecOn with
  | nil => simp [FullChart.terminal,elapsed,transportInitialCoordinate,Path.translate]; rfl
  | append_singleton l a ih =>
    rw [FullChart.terminal_append,elapsed_append_singleton,transportInitialCoordinate_snoc]
    let c₀ := c.terminal l
    let T := elapsed l
    change (c₀.next a).2.labels (Chart.cutIndex (fun i=>(c₀.next a).2.cuts i+(T+a.duration)) t)=
      (c.2.path.translate (a.coordinateFactor⁻¹*transportInitialCoordinate l)).value t
    cases a with
    | curvature => simpa [FullChart.next,SingleLetter.duration,SingleLetter.coordinateFactor] using ih
    | translate g =>
      simp only [FullChart.next,Chart.translate,SingleLetter.duration,add_zero,SingleLetter.coordinateFactor,Path.translate]
      rw [show c₀.2.labels (Chart.cutIndex (fun i=>c₀.2.cuts i+T) t)=_ from ih,mul_assoc]
      rfl
    | interval k u =>
      have he : (fun i : Fin (c₀.1+1)=>(c₀.2.append 1 u).cuts i+(T+(u:ℝ)))=
        Fin.snoc (α:=fun _=>ℝ) (fun i=>c₀.2.cuts i+T) T := by
        funext i
        refine Fin.lastCases ?_ (fun j=>?_) i <;> simp [Chart.append]
      have ht : (t:ℝ)<T := t.property.2.trans_le (elapsed_nonnegative l)
      change (Fin.snoc (α:=fun _=>G) c₀.2.labels 1) (Chart.cutIndex (fun i=>(c₀.2.append 1 u).cuts i+(T+(u:ℝ))) t)=_
      rw [he,Chart.cutIndex_snoc_future _ _ _ ht,Fin.snoc_castSucc]
      simpa [SingleLetter.coordinateFactor] using ih


open ScalarStep IntegratedWords

theorem step_coordinate (s : Side) (w : List (ExpandedOperator G)) :
    ((letters (w.map (ExpandedOperator.stepFor s))).map SingleLetter.coordinateFactor).prod=
      ((w.filterMap ExpandedOperator.increment).map fun g=>if s=.x then g else g⁻¹).prod := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [List.map_cons,List.filterMap_cons]
    cases a with
    | translation g =>
      cases s <;> simp [ExpandedOperator.stepFor,letters,SingleLetter.coordinateFactor,ExpandedOperator.increment,ih]
    | letter a =>
      cases a with
      | interval k t u =>
        cases s <;> cases t <;> cases k <;>
          simp [ExpandedOperator.stepFor,ExpandedOperator.increment,TimedOperator.onSide,
            TimedOperator.side,TimedOperator.odd,letters,SingleLetter.coordinateFactor,ih]
      | differential t | curvature t =>
        cases s <;> cases t <;>
          simp [ExpandedOperator.stepFor,ExpandedOperator.increment,TimedOperator.onSide,
            TimedOperator.side,TimedOperator.odd,letters,SingleLetter.coordinateFactor,ih]

theorem program_initialCoordinate (s : Side) (w : List (ExpandedOperator G)) :
    transportInitialCoordinate (letters (program s w))=
      if s=.x then (w.filterMap ExpandedOperator.increment).prod⁻¹ else (w.filterMap ExpandedOperator.increment).prod := by
  unfold transportInitialCoordinate program
  rw [step_coordinate]
  cases s with
  | x => simp
  | y =>
    simp only [show Side.y≠Side.x by decide,ite_false,List.filterMap_reverse,List.map_reverse]
    rw [←List.prod_inv_reverse,inv_inv]

theorem expandedSide_initialCoordinate {m : ℕ} (q : IntegratedWord m) (u : Times m)
    (g : Fin (m+1)→G) (s : Side) :
    transportInitialCoordinate (letters (expandedSide q u g s))=
      if s=.x then (List.ofFn g).prod⁻¹ else (List.ofFn g).prod := by
  rw [expandedSide,program_initialCoordinate,expandWord_increments _ _ (timedCount_timeAssignment q u)]

end PathCalculus

variable [PseudoMetricSpace G]

omit [Group G] in
theorem scorePathTotalJump_eq_sum (x : G) (l : List (ℝ×G)) :
    scorePathTotalJump x l=((scorePathJumps x l).map Prod.snd).sum := by
  unfold scorePathTotalJump
  rw [←List.ofFn_getElem_eq_map,List.sum_ofFn]
  rfl

omit [Group G] in
theorem scorePathTotalJump_cons (x g : G) (a : ℝ) (l : List (ℝ×G)) :
    scorePathTotalJump x ((a,g)::l)=dist x g+scorePathTotalJump g l := by
  simp [scorePathTotalJump_eq_sum,scorePathJumps]

omit [Group G] in
theorem scoreChartCuts_totalJump {d : ℕ} (b : Fin (d+1)→G) (v : Fin d→ℝ) :
    scorePathTotalJump (b 0) (scoreChartCuts b v)=∑ i : Fin d,dist (b i.castSucc) (b i.succ) := by
  induction d with
  | zero => simp [scoreChartCuts,scorePathTotalJump_eq_sum,scorePathJumps]
  | succ d ih =>
    unfold scoreChartCuts
    rw [List.ofFn_succ,scorePathTotalJump_cons,Fin.sum_univ_succ]
    congr 1
    let b' : Fin (d+1)→G := fun i=>b i.succ
    let v' : Fin d→ℝ := fun i=>v i.succ
    have h := ih b' v'
    change scorePathTotalJump (b' 0) (scoreChartCuts b' v')=_ at h
    rw [←Finset.sum_congr rfl (fun i _=>show dist (b' i.castSucc) (b' i.succ)=dist (b i.succ.castSucc) (b i.succ.succ) by rfl)] at h
    exact h

theorem scoreChartCuts_jump_le_variation {d : ℕ} (b : Fin (d+1)→G) (v : Fin d→ℝ) :
    scorePathTotalJump (b 0) (scoreChartCuts b v)≤labelsVariation dist b := by
  rw [scoreChartCuts_totalJump,labelsVariation]
  exact le_add_of_nonneg_right dist_nonneg


theorem scorePosition_transport_constants_pos {Tstar : ℝ} (hT : 0≤Tstar) :
    0<scorePositionRadius/5 ∧ 0<scoreTransportConstant scorePositionRoot Tstar := by
  refine ⟨by linarith [scorePositionRadius_pos],?_⟩
  unfold scoreTransportConstant
  exact one_div_pos.mpr (by positivity)

theorem prop_transport_fullChart_jump {H A : Type*} [Group H] [DecidableEq H] [Fintype A]
    (P : Group.Generators H A) (cG L n : ℝ) (hL : 1≤L) (hn : 0<n)
    (η : ℝ) (hη0 : 0<η) (hη1 : η≤1/1000) (J : ℕ) (hJ : 0<J)
    (hJmin : dyadicRadius L n J≤1/32) (hJmax : 1/32<dyadicRadius L n (J+1))
    (c : FullChart H) (l : List (SingleLetter H)) (τ : Set.Icc (0:ℝ) 1) (Tstar Vstar : ℝ)
    (hT : 2≤elapsed l) (hTT : elapsed l≤Tstar) :
    letI := P.normedGroup
    let p := CurvatureParameters.ofScore P cG L n hL hn η hη0 hη1 J hJmin
    let field := scorePositionField P L n hL hn J hJ hJmin hJmax
    let x := c.2.path.translate (transportInitialCoordinate l)
    let x' := (c.terminal l).2.path
    scorePathTotalJump ((c.terminal l).2.labels 0)
      (scoreChartCuts (c.terminal l).2.labels (c.terminal l).2.cuts)≤Vstar →
    Real.log (c.transportProduct (p.connection τ) l)≤(τ:ℝ)*(20*Tstar*η*n+2*Vstar/L-
      (scorePositionRadius/5)*n*(if min (field.q x) (field.q x')≤72/100 then 1 else 0)-
      scoreTransportConstant scorePositionRoot Tstar*n^(9/8:ℝ)*dist (field.π x') (field.π x)^2) := by
  let := P.normedGroup
  intro p field x x' hV
  let T := elapsed l
  let cf := c.terminal l
  let b := cf.2.labels
  let v := fun i=>cf.2.cuts i+T
  have hv : Monotone v := fun i j h=>by
    simpa only [v,add_comm T] using add_le_add_right (cf.2.ordered h) T
  have hv' : Monotone (fun i=>v i-T) := fun i j h=>sub_le_sub_right (hv h) T
  have he0 (t : UnitTime) : x.value t=b (Chart.cutIndex v t) := (c.terminal_initial_value l t).symm
  have heT (t : UnitTime) : x'.value t=b (Chart.cutIndex (fun i=>v i-T) t) := by
    have h : (fun i=>v i-T)=cf.2.cuts := by funext i; simp [v]
    rw [h]
    rfl
  have hd (g a b : H) : dist (g*a) (g*b)=dist a b := dist_mul_left _ _ _
  have hV' : scorePathTotalJump (b 0) (scoreChartCuts b v)≤Vstar := by
    rw [scoreChartCuts_totalJump] at hV ⊢
    exact hV
  have h0 : 0≤T := by change 0≤elapsed l; linarith
  have hLpos : 0<L := by linarith
  have hq0 : field.q x=scorePositionQ b v L n J :=
    scorePositionPathQ_agree x b v hv he0 hLpos hn J hJmin
  have hqT : field.q x'=scorePositionQ b (fun i=>v i-T) L n J :=
    scorePositionPathQ_agree x' b _ hv' heT hLpos hn J hJmin
  have hp0 : field.π x=scorePositionLp (scoreChartPositionVector b v L n J p.balls) :=
    congrArg scorePositionLp (scorePositionPathVector_agree x b v hv he0 hLpos hn J hJmin p.balls)
  have hpT : field.π x'=scorePositionLp (scoreChartPositionVector b (fun i=>v i-T) L n J p.balls) :=
    congrArg scorePositionLp (scorePositionPathVector_agree x' b _ hv' heT hLpos hn J hJmin p.balls)
  rw [p.transportProduct_eq_exp hd τ c l,Real.log_exp,hq0,hqT,hp0,hpT]
  change (∫ s in (0:ℝ)..T,p.motionRate b (fun i=>v i-s) τ)≤_
  rw [intervalIntegral.integral_of_le h0,←integral_Icc_eq_integral_Ioc]
  have he (s : ℝ) : p.motionRate b (fun i=>v i-s) τ=
    -(∑ i,chartGlobalThetaCoefficient b v p.r p.L p.n p.ρ p.CG p.ηstar p.J p.r_pos p.eta_pos p.lambda_pos p.balls s τ i) := by
    unfold CurvatureParameters.motionRate
    simp_rw [p.theta_shift]
  simp_rw [he]
  have hb := chartGlobalTheta_transport_bound b v hv hL hn (scoreCG_ge_four cG) hη0 hη1 J hJ hJmin hJmax
    hT hTT τ.property.1 τ.property.2 hV' p.eta_pos p.lambda_pos p.balls
  dsimp only [p,CurvatureParameters.ofScore,T]
  simpa only [sub_zero] using hb


theorem prop_transport_fullChart {H A : Type*} [Group H] [DecidableEq H] [Fintype A]
    (P : Group.Generators H A) (cG L n : ℝ) (hL : 1≤L) (hn : 0<n)
    (η : ℝ) (hη0 : 0<η) (hη1 : η≤1/1000) (J : ℕ) (hJ : 0<J)
    (hJmin : dyadicRadius L n J≤1/32) (hJmax : 1/32<dyadicRadius L n (J+1))
    (c : FullChart H) (l : List (SingleLetter H)) (τ : Set.Icc (0:ℝ) 1) (Tstar Vstar : ℝ)
    (hT : 2≤elapsed l) (hTT : elapsed l≤Tstar) :
    letI := P.normedGroup
    let p := CurvatureParameters.ofScore P cG L n hL hn η hη0 hη1 J hJmin
    let field := scorePositionField P L n hL hn J hJ hJmin hJmax
    let x := c.2.path.translate (transportInitialCoordinate l)
    let x' := (c.terminal l).2.path
    labelsVariation dist c.2.labels+(l.map SingleLetter.cost).sum≤Vstar →
    Real.log (c.transportProduct (p.connection τ) l)≤(τ:ℝ)*(20*Tstar*η*n+2*Vstar/L-
      (scorePositionRadius/5)*n*(if min (field.q x) (field.q x')≤72/100 then 1 else 0)-
      scoreTransportConstant scorePositionRoot Tstar*n^(9/8:ℝ)*dist (field.π x') (field.π x)^2) := by
  let := P.normedGroup
  intro p field x x' hV
  apply prop_transport_fullChart_jump P cG L n hL hn η hη0 hη1 J hJ hJmin hJmax c l τ Tstar Vstar hT hTT
  exact (scoreChartCuts_jump_le_variation _ _).trans ((c.variation_terminal l).trans hV)


open IntegratedWords

theorem prop_transport_kernelSide {H A : Type*} [Group H] [DecidableEq H] [Fintype A]
    (P : Group.Generators H A) (cG L n : ℝ) (hL : 1≤L) (hn : 0<n)
    (η : ℝ) (hη0 : 0<η) (hη1 : η≤1/1000) (J : ℕ) (hJ : 0<J)
    (hJmin : dyadicRadius L n J≤1/32) (hJmax : 1/32<dyadicRadius L n (J+1))
    {m : ℕ} (q : IntegratedWord m) (u : Times m) (g : Fin (m+1)→H)
    (hu : u∈orthant m) (ht : ∀ s,2≤IntegratedWords.sideTime q s u) (s : Side)
    (i : RowIndex H) (τ : Set.Icc (0:ℝ) 1) (Tstar Vstar : ℝ)
    (hTT : IntegratedWords.sideTime q s u≤Tstar) :
    letI := P.normedGroup
    let p := CurvatureParameters.ofScore P cG L n hL hn η hη0 hη1 J hJmin
    let field := scorePositionField P L n hL hn J hJ hJmin hJmax
    let w := kernelSide q u g hu ht s
    let x := i.path.translate (if s=.x then (List.ofFn g).prod⁻¹ else (List.ofFn g).prod)
    pathVariation dist i.path+(∑ j,‖g j‖)≤Vstar →
    Real.log (i.full.transportProduct (p.connection τ) w.letters)≤(τ:ℝ)*(20*Tstar*η*n+2*Vstar/L-
      (scorePositionRadius/5)*n*(if min (field.q x) (field.q w.path)≤72/100 then 1 else 0)-
      scoreTransportConstant scorePositionRoot Tstar*n^(9/8:ℝ)*dist (field.π w.path) (field.π x)^2) := by
  let := P.normedGroup
  intro p field w x hV
  let l := ScalarStep.letters (expandedSide q u g s)
  have hℓ : elapsed l=IntegratedWords.sideTime q s u := elapsed_expand q u hu g s
  have hV' : labelsVariation dist i.full.2.labels+(l.map SingleLetter.cost).sum≤Vstar := by
    rw [show (l.map SingleLetter.cost).sum=∑ j,‖g j‖ from expandedSide_cost q u g s]
    change labelsVariation dist i.1.2.1.val+(∑ j,‖g j‖)≤Vstar
    rw [←pathVariation_rowIndex dist i]
    exact hV
  have hb := prop_transport_fullChart P cG L n hL hn η hη0 hη1 J hJ hJmin hJmax
    i.full l τ Tstar Vstar (hℓ.symm ▸ ht s) (hℓ.symm ▸ hTT) hV'
  have hterm : (i.full.terminal l).2.path=w.path := w.terminal_eq i
  rw [expandedSide_initialCoordinate q u g s] at hb
  rw [hterm] at hb
  exact hb

end
end Novikov
