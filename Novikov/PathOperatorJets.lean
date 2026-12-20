module

public import Novikov.PathAugmentedDerivativeBound

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open Gr Function
open scoped NNReal ContDiff BigOperators

def timeJets (j : ℤ) (r : ℕ) (f : LocalForm) : LocalForm := (Gr.gpd j)^[r] f

theorem timeJets_succ (j : ℤ) (r : ℕ) (f : LocalForm) : timeJets j (r+1) f=Gr.gpd j (timeJets j r f) := iterate_succ_apply' _ _ _

theorem timeJets_smooth (j : ℤ) (r : ℕ) (f : LocalForm) (hf : Gr.GCD ∞ f) : Gr.GCD ∞ (timeJets j r f) := by
  induction r with
  | zero => exact hf
  | succ r ih => rw [timeJets_succ]; exact gcd_gpd _ ih

theorem timeJets_add (j : ℤ) (r : ℕ) (f g : LocalForm) (hf : Gr.GCD ∞ f) (hg : Gr.GCD ∞ g) :
    timeJets j r (f+g)=timeJets j r f+timeJets j r g := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [timeJets_succ,ih,timeJets_succ,timeJets_succ]
    funext v
    exact gpd_add j ((timeJets_smooth j r f hf).of_le (by simp)) ((timeJets_smooth j r g hg).of_le (by simp)) v

theorem timeJets_sub (j : ℤ) (r : ℕ) (f g : LocalForm) (hf : Gr.GCD ∞ f) (hg : Gr.GCD ∞ g) :
    timeJets j r (f-g)=timeJets j r f-timeJets j r g := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [timeJets_succ,ih,timeJets_succ,timeJets_succ]
    funext v
    exact gpd_sub j ((timeJets_smooth j r f hf).of_le (by simp)) ((timeJets_smooth j r g hg).of_le (by simp)) v

theorem timeJets_neg (j : ℤ) (r : ℕ) (f : LocalForm) : timeJets j r (-f)= -timeJets j r f := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [timeJets_succ,ih,timeJets_succ]
    funext v; exact gpd_neg _ _ _

theorem timeJets_horizontal (j : ℤ) (r : ℕ) (f : LocalForm) :
    timeJets j r (horizontal j f)=horizontal j (timeJets j r f) := by
  induction r with
  | zero => rfl
  | succ r ih => rw [timeJets_succ,ih,timeJets_succ]; funext v; exact gpd_horizontal _ _ _ _

theorem timeJets_gpd (j : ℤ) (r : ℕ) (f : LocalForm) : timeJets j r (Gr.gpd j f)=timeJets j (r+1) f := by
  exact (iterate_succ_apply _ _ _).symm

theorem timeJets_horizontalCovariant (j : ℤ) (r : ℕ) (a f : LocalForm) (ha : Gr.GCD ∞ a) (hf : Gr.GCD ∞ f)
    (hzero : ∀ v,Gr.gpd j a v=0) :
    timeJets j r (horizontalCovariant j a f)=horizontalCovariant j a (timeJets j r f) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [timeJets_succ,ih,timeJets_succ]
    funext v
    exact gpd_horizontalCovariant j (ha.of_le (by simp)) ((timeJets_smooth j r f hf).of_le (by simp)) v (hzero v)

theorem timeJets_left_mul (j : ℤ) (r : ℕ) (a f : LocalForm) (ha : Gr.GCD ∞ a) (hf : Gr.GCD ∞ f)
    (hzero : ∀ v,Gr.gpd j a v=0) : timeJets j r (a*f)=a*timeJets j r f := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [timeJets_succ,ih,timeJets_succ]
    funext v
    change Gr.gpd j (fun w=>a w * timeJets j r f w) v = _
    rw [Gr.gpd_mul (ha.of_le (by simp)) ((timeJets_smooth j r f hf).of_le (by simp)),hzero,zero_mul,zero_add]
    rfl

variable {G : Type*} [Group G]

def ChartConnection.localInterval (C : ChartConnection G) (k : IntervalKind) (n : ℕ) (labels : Fin (n+1)→G) (f : ChartFamily G) : LocalForm :=
  let c := C.coeff (n+1) (Fin.snoc labels 1)
  let h := f (n+1) (Fin.snoc labels 1)
  match k with
  | .H => weightedH (chartAxes n) n c h
  | .Y => weightedY (chartAxes n) n c h
  | .K => weightedK (chartAxes n) n c h
  | .L => weightedL (chartAxes n) n c h

def ChartConnection.intervalJet (C : ChartConnection G) (k : IntervalKind) (u : ℝ≥0) (r : ℕ) (f : ChartFamily G) : ChartFamily G :=
  fun n labels => evalAtTime n u (timeJets n r (C.localInterval k n labels f))

theorem ChartConnection.intervalJet_zero (C : ChartConnection G) (k : IntervalKind) (u : ℝ≥0) (f : ChartFamily G) :
    C.intervalJet k u 0 f=applyTimed C (.interval k .x u) f := by cases k <;> rfl

theorem ChartConnection.localInterval_smooth (C : ChartConnection G) (k : IntervalKind) (n : ℕ) (labels : Fin (n+1)→G)
    (f : ChartFamily G) (hf : chartSmooth f) : Gr.GCD ∞ (C.localInterval k n labels f) := by
  let c := C.coeff (n+1) (Fin.snoc labels 1)
  have hc := C.smooth (n+1) (Fin.snoc labels 1)
  have hb := weightedPullback_smooth (chartAxes n) (n:ℤ) c hc (hf (n+1) (Fin.snoc labels 1))
  have hy := curvatureIntegral_smooth (n:ℤ) (pulledConnectionCoeff (chartAxes n) n c) (pulledConnectionCoeff_smooth (chartAxes n) n c hc)
  cases k
  · exact gcd_ins _ hb
  · exact (hy.mul (gcd_ins _ hb)).neg
  · exact gcd_horizontal _ hb
  · exact hy.mul (gcd_horizontal _ hb)

theorem ChartConnection.intervalJet_smooth (C : ChartConnection G) (k : IntervalKind) (u : ℝ≥0) (r : ℕ)
    (f : ChartFamily G) (hf : chartSmooth f) : chartSmooth (C.intervalJet k u r f) := by
  intro n labels
  exact evalAtTime_smooth (timeJets_smooth _ _ _ (C.localInterval_smooth k n labels f hf)) _ _

theorem ChartConnection.localInterval_horizontal (C : ChartConnection G) (k : IntervalKind) (n : ℕ) (labels : Fin (n+1)→G)
    (f : ChartFamily G) : horizontal (n:ℤ) (C.localInterval k n labels f)=C.localInterval k n labels f := by
  cases k
  · funext v; exact horizontal_vertical _ _ _
  · exact C.Y_horizontal n labels _
  · funext v; exact horizontal_horizontal _ _ _
  · exact C.L_horizontal n labels _

def ChartConnection.localInitial (C : ChartConnection G) (n : ℕ) (labels : Fin (n+1)→G) : LocalForm :=
  initialConnection n (pulledConnectionCoeff (chartAxes n) n (C.coeff (n+1) (Fin.snoc labels 1)))

theorem ChartConnection.localInitial_smooth (C : ChartConnection G) (n : ℕ) (labels : Fin (n+1)→G) : Gr.GCD ∞ (C.localInitial n labels) :=
  initialConnection_smooth _ _ (pulledConnectionCoeff_smooth _ _ _ (C.smooth _ _))

theorem ChartConnection.localInitial_time (C : ChartConnection G) (n : ℕ) (labels : Fin (n+1)→G) (v : ℤ→ℝ) :
    Gr.gpd (n:ℤ) (C.localInitial n labels) v=0 := initialConnection_time _ _ _

theorem ChartConnection.localInitial_curvature_time (C : ChartConnection G) (n : ℕ) (labels : Fin (n+1)→G) (v : ℤ→ℝ) :
    Gr.gpd (n:ℤ) (horizontalD (n:ℤ) (C.localInitial n labels)) v=0 := by
  rw [gpd_horizontalD _ ((C.localInitial_smooth n labels).of_le (by simp))]
  have he : Gr.gpd (n:ℤ) (C.localInitial n labels)=0 := funext (C.localInitial_time n labels)
  rw [he]
  ext I
  simp [horizontalD,horizontal,Gr.omitAxis_apply,Gr.d_apply,Gr.pd_const]

theorem ChartConnection.jet_D_eval (C : ChartConnection G) (k : IntervalKind) (u : ℝ≥0) (r n : ℕ)
    (labels : Fin (n+1)→G) (f : ChartFamily G) (hf : chartSmooth f) (v : ℤ→ℝ) :
    C.D (C.intervalJet k u r f) n labels v =
      evalAtTime n u (timeJets n r (horizontalCovariant n (C.localInitial n labels) (C.localInterval k n labels f))) v := by
  have hh : horizontal (n:ℤ) (timeJets n r (C.localInterval k n labels f))=timeJets n r (C.localInterval k n labels f) := by
    rw [← timeJets_horizontal,C.localInterval_horizontal]
  unfold ChartConnection.D intervalJet
  rw [C.covariant_evalAtTime n labels u _ hh]
  change _=evalAtTime n u (timeJets n r (horizontalCovariant n (C.localInitial n labels) (C.localInterval k n labels f))) v
  rw [timeJets_horizontalCovariant _ _ _ _ (C.localInitial_smooth n labels) (C.localInterval_smooth k n labels f hf) (C.localInitial_time n labels)]
  rfl

theorem ChartConnection.jet_O_eval (C : ChartConnection G) (k : IntervalKind) (u : ℝ≥0) (r n : ℕ)
    (labels : Fin (n+1)→G) (f : ChartFamily G) (hf : chartSmooth f) (v : ℤ→ℝ) :
    C.O (C.intervalJet k u r f) n labels v =
      evalAtTime n u (timeJets n r ((horizontalD n (C.localInitial n labels))*(C.localInterval k n labels f))) v := by
  unfold ChartConnection.O intervalJet
  rw [← C.curvature_evalAtTime n labels u v]
  have hΩ : Gr.GCD ∞ (horizontalD (n:ℤ) (C.localInitial n labels)) := gcd_horizontal _ ((C.localInitial_smooth n labels).d (by simp))
  rw [timeJets_left_mul _ _ _ _ hΩ (C.localInterval_smooth k n labels f hf) (C.localInitial_curvature_time n labels)]
  rfl

theorem ChartConnection.D_jet_smooth (C : ChartConnection G) (f : ChartFamily G) (hf : chartSmooth f) : chartSmooth (C.D f) :=
  fun n labels=>covariant_smooth (Gr.GCD.oneForm (C.smooth n labels)) (hf n labels)

theorem ChartConnection.O_jet_smooth (C : ChartConnection G) (f : ChartFamily G) (hf : chartSmooth f) : chartSmooth (C.O f) :=
  fun n labels=>((Gr.GCD.oneForm (C.smooth n labels)).d (by simp)).mul (hf n labels)

theorem ChartConnection.DK_jet_commutator (C : ChartConnection G) (u : ℝ≥0) (r : ℕ) (f : ChartFamily G) (hf : chartSmooth f) :
    C.D (C.intervalJet .K u r f)-C.intervalJet .K u r (C.D f)= -C.intervalJet .L u r f := by
  funext n labels v
  let j : ℤ := n
  let K := C.localInterval .K n labels f
  let KD := C.localInterval .K n labels (C.D f)
  let L := C.localInterval .L n labels f
  let b := C.localInitial n labels
  have he : horizontalCovariant j b K-KD= -L := by
    funext w
    exact weighted_K_commutator (chartAxes n) j _ (C.smooth _ _) _ (hf _ _) w
  have h := congrArg (fun g : LocalForm=>evalAtTime j u (timeJets j r g) v) he
  rw [timeJets_sub j r _ _
    (horizontalCovariant_smooth j (C.localInitial_smooth n labels) (C.localInterval_smooth .K n labels f hf))
    (C.localInterval_smooth .K n labels (C.D f) (C.D_jet_smooth f hf)),timeJets_neg] at h
  change C.D (C.intervalJet .K u r f) n labels v - C.intervalJet .K u r (C.D f) n labels v = -C.intervalJet .L u r f n labels v
  rw [C.jet_D_eval .K u r n labels f hf v]
  exact h

theorem ChartConnection.DH_jet_commutator (C : ChartConnection G) (u : ℝ≥0) (r : ℕ) (f : ChartFamily G) (hf : chartSmooth f) :
    C.D (C.intervalJet .H u r f)+C.intervalJet .H u r (C.D f)=C.intervalJet .K u (r+1) f+C.intervalJet .Y u r f := by
  funext n labels v
  let j : ℤ := n
  let H := C.localInterval .H n labels f
  let HD := C.localInterval .H n labels (C.D f)
  let K := C.localInterval .K n labels f
  let Y := C.localInterval .Y n labels f
  let b := C.localInitial n labels
  have he : horizontalCovariant j b H+HD=Gr.gpd j K+Y := by
    funext w
    exact weighted_H_commutator (chartAxes n) j _ (C.smooth _ _) _ (hf _ _) w
  have h := congrArg (fun g : LocalForm=>evalAtTime j u (timeJets j r g) v) he
  rw [timeJets_add j r _ _
    (horizontalCovariant_smooth j (C.localInitial_smooth n labels) (C.localInterval_smooth .H n labels f hf))
    (C.localInterval_smooth .H n labels (C.D f) (C.D_jet_smooth f hf)),
    timeJets_add j r _ _ (gcd_gpd j (C.localInterval_smooth .K n labels f hf)) (C.localInterval_smooth .Y n labels f hf),timeJets_gpd] at h
  change C.D (C.intervalJet .H u r f) n labels v + C.intervalJet .H u r (C.D f) n labels v = C.intervalJet .K u (r+1) f n labels v+C.intervalJet .Y u r f n labels v
  rw [C.jet_D_eval .H u r n labels f hf v]
  exact h

theorem ChartConnection.DL_jet_commutator (C : ChartConnection G) (u : ℝ≥0) (r : ℕ) (f : ChartFamily G) (hf : chartSmooth f) :
    C.D (C.intervalJet .L u r f)+C.intervalJet .L u r (C.D f)= -(C.O (C.intervalJet .K u r f)-C.intervalJet .K u r (C.O f)) := by
  funext n labels v
  let j : ℤ := n
  let L := C.localInterval .L n labels f
  let LD := C.localInterval .L n labels (C.D f)
  let K := C.localInterval .K n labels f
  let KO := C.localInterval .K n labels (C.O f)
  let b := C.localInitial n labels
  have he : horizontalCovariant j b L+LD= -(horizontalD j b*K-KO) := by
    funext w
    exact weighted_L_commutator (chartAxes n) j _ (C.smooth _ _) _ (hf _ _) w
  have h := congrArg (fun g : LocalForm=>evalAtTime j u (timeJets j r g) v) he
  have hΩ : Gr.GCD ∞ (horizontalD j b) := gcd_horizontal _ ((C.localInitial_smooth n labels).d (by simp))
  have hK : Gr.GCD ∞ (horizontalD j b * K) := hΩ.mul (C.localInterval_smooth .K n labels f hf)
  rw [timeJets_add j r _ _
    (horizontalCovariant_smooth j (C.localInitial_smooth n labels) (C.localInterval_smooth .L n labels f hf))
    (C.localInterval_smooth .L n labels (C.D f) (C.D_jet_smooth f hf)),timeJets_neg,
    timeJets_sub j r _ _ hK
      (C.localInterval_smooth .K n labels (C.O f) (C.O_jet_smooth f hf))] at h
  change C.D (C.intervalJet .L u r f) n labels v + C.intervalJet .L u r (C.D f) n labels v = -(C.O (C.intervalJet .K u r f) n labels v - C.intervalJet .K u r (C.O f) n labels v)
  rw [C.jet_D_eval .L u r n labels f hf v,C.jet_O_eval .K u r n labels f hf v]
  exact h

theorem ChartConnection.DY_jet_commutator (C : ChartConnection G) (u : ℝ≥0) (r : ℕ) (f : ChartFamily G) (hf : chartSmooth f) :
    C.D (C.intervalJet .Y u r f)-C.intervalJet .Y u r (C.D f)=C.O (C.intervalJet .H u r f)-C.intervalJet .H u r (C.O f)+C.intervalJet .L u (r+1) f := by
  funext n labels v
  let j : ℤ := n
  let Y := C.localInterval .Y n labels f
  let YD := C.localInterval .Y n labels (C.D f)
  let H := C.localInterval .H n labels f
  let HO := C.localInterval .H n labels (C.O f)
  let L := C.localInterval .L n labels f
  let b := C.localInitial n labels
  have he : horizontalCovariant j b Y-YD=horizontalD j b*H-HO+Gr.gpd j L := by
    funext w
    exact weighted_Y_commutator (chartAxes n) j _ (C.smooth _ _) _ (hf _ _) w
  have h := congrArg (fun g : LocalForm=>evalAtTime j u (timeJets j r g) v) he
  have hΩ : Gr.GCD ∞ (horizontalD j b) := gcd_horizontal _ ((C.localInitial_smooth n labels).d (by simp))
  have hH : Gr.GCD ∞ (horizontalD j b * H) := hΩ.mul (C.localInterval_smooth .H n labels f hf)
  have hHO := C.localInterval_smooth .H n labels (C.O f) (C.O_jet_smooth f hf)
  have hsub : Gr.GCD ∞ (horizontalD j b * H-HO) := hH.sub hHO
  rw [timeJets_sub j r _ _
    (horizontalCovariant_smooth j (C.localInitial_smooth n labels) (C.localInterval_smooth .Y n labels f hf))
    (C.localInterval_smooth .Y n labels (C.D f) (C.D_jet_smooth f hf)),
    timeJets_add j r _ _ hsub (gcd_gpd j (C.localInterval_smooth .L n labels f hf)),timeJets_sub j r _ _ hH hHO,timeJets_gpd] at h
  change C.D (C.intervalJet .Y u r f) n labels v - C.intervalJet .Y u r (C.D f) n labels v = C.O (C.intervalJet .H u r f) n labels v - C.intervalJet .H u r (C.O f) n labels v + C.intervalJet .L u (r+1) f n labels v
  rw [C.jet_D_eval .Y u r n labels f hf v,C.jet_O_eval .H u r n labels f hf v]
  exact h


theorem ChartConnection.localInterval_add (C : ChartConnection G) (k : IntervalKind) (n : ℕ) (labels : Fin (n+1)→G) (f g : ChartFamily G) :
    C.localInterval k n labels (f+g)=C.localInterval k n labels f+C.localInterval k n labels g := by
  funext v
  cases k
  · simp [ChartConnection.localInterval,weightedH,vertical,Pi.add_apply,weightedPullback_add]
  · simp [ChartConnection.localInterval,weightedY,weightedH,vertical,Pi.add_apply,weightedPullback_add,mul_add]
    abel
  · simp [ChartConnection.localInterval,weightedK,horizontal,Pi.add_apply,weightedPullback_add,omitAxis_add]
  · simp [ChartConnection.localInterval,weightedL,weightedK,horizontal,Pi.add_apply,weightedPullback_add,omitAxis_add,mul_add]

theorem ChartConnection.intervalJet_add (C : ChartConnection G) (k : IntervalKind) (u : ℝ≥0) (r : ℕ)
    (f g : ChartFamily G) (hf : chartSmooth f) (hg : chartSmooth g) :
    C.intervalJet k u r (f+g)=C.intervalJet k u r f+C.intervalJet k u r g := by
  funext n labels v
  simp only [ChartConnection.intervalJet,C.localInterval_add]
  rw [timeJets_add _ _ _ _ (C.localInterval_smooth k n labels f hf) (C.localInterval_smooth k n labels g hg)]
  rfl

theorem timeJets_bar (j : ℤ) (r : ℕ) (f : LocalForm) (hf : Gr.GCD ∞ f) :
    timeJets j r (fun v=>Gr.bar (f v))=fun v=>Gr.bar (timeJets j r f v) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [timeJets_succ,ih,timeJets_succ]
    funext v
    ext I
    simp only [Gr.gpd_apply,Gr.bar_apply]
    exact Gr.pd_zsmul _ ((timeJets_smooth j r f hf I).of_le (by simp)) _ _

theorem ChartConnection.localInterval_bar (C : ChartConnection G) (k : IntervalKind) (n : ℕ) (labels : Fin (n+1)→G) (f : ChartFamily G) :
    (fun v=>Gr.bar (C.localInterval k n labels f v)) =
      if k = .H ∨ k = .L then -C.localInterval k n labels (parityOperator f) else C.localInterval k n labels (parityOperator f) := by
  funext v
  cases k <;> simp [ChartConnection.localInterval,weightedK_bar,weightedH_bar,weightedY_bar,weightedL_bar] <;> rfl

theorem ChartConnection.intervalJet_bar (C : ChartConnection G) (k : IntervalKind) (u : ℝ≥0) (r : ℕ) (f : ChartFamily G) (hf : chartSmooth f) :
    parityOperator (C.intervalJet k u r f) =
      if k = .H ∨ k = .L then -C.intervalJet k u r (parityOperator f) else C.intervalJet k u r (parityOperator f) := by
  funext n labels v
  have h := timeJets_bar n r (C.localInterval k n labels f) (C.localInterval_smooth k n labels f hf)
  rw [C.localInterval_bar] at h
  by_cases hk : k = .H ∨ k = .L
  · rw [ite_eq_left hk] at h ⊢
    rw [timeJets_neg] at h
    exact (congrFun h (Function.update v (n:ℤ) (u:ℝ))).symm
  · rw [ite_eq_right hk] at h ⊢
    exact (congrFun h (Function.update v (n:ℤ) (u:ℝ))).symm

end Novikov.PathCalculus
