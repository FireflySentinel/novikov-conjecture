module

public import Novikov.BumpWedge

@[expose] public section

noncomputable section

namespace Novikov.Sampling

open Set MeasureTheory
open Novikov.PathCalculus
open scoped ContDiff

theorem coordinateDerivs_smooth (f : (ℤ → ℝ) → ℝ) (hf : Gr.CD ∞ f) (l : List ℤ) :
    Gr.CD ∞ (formCoordinateDerivs l f) := by
  induction l with
  | nil => exact hf
  | cons i l ih => exact ih.pd (by simp) _

def derivSplit : List ℤ → List (List ℤ × List ℤ)
  | [] => [([],[])]
  | i::l => (derivSplit l).map (fun p => (i::p.1,p.2)) ++
      (derivSplit l).map (fun p => (p.1,i::p.2))

theorem derivSplit_length (l : List ℤ) : (derivSplit l).length = 2^l.length := by
  induction l with
  | nil => rfl
  | cons i l ih => simp [derivSplit,ih,pow_succ]; omega

theorem derivSplit_bounds (l : List ℤ) (p : List ℤ × List ℤ) (hp : p ∈ derivSplit l) :
    p.1.length ≤ l.length ∧ p.2.length ≤ l.length := by
  induction l generalizing p with
  | nil => simp [derivSplit] at hp; subst p; simp
  | cons i l ih =>
      simp only [derivSplit,List.mem_append,List.mem_map] at hp
      rcases hp with ⟨q,hq,rfl⟩ | ⟨q,hq,rfl⟩
      · have h := ih q hq
        simp; omega
      · have h := ih q hq
        simp; omega

theorem CD_list_sum {ι : Type*} (l : List ι) (f : ι → (ℤ → ℝ) → ℝ)
    (hf : ∀ i, Gr.CD ∞ (f i)) : Gr.CD ∞ (fun v => (l.map (fun i => f i v)).sum) := by
  induction l with
  | nil => exact Gr.CD.const _
  | cons i l ih =>
    exact (hf i).add ih

theorem pd_list_sum {ι : Type*} (l : List ι) (f : ι → (ℤ → ℝ) → ℝ)
    (hf : ∀ i, Gr.CD ∞ (f i)) (j : ℤ) (v : ℤ → ℝ) :
    Gr.pd j (fun v => (l.map (fun i => f i v)).sum) v =
      (l.map (fun i => Gr.pd j (f i) v)).sum := by
  induction l with
  | nil => exact Gr.pd_const _ _ _
  | cons i l ih =>
    simp only [List.map_cons,List.sum_cons]
    rw [Gr.pd_add ((hf i).of_le (by simp)) ((CD_list_sum l f hf).of_le (by simp)),ih]

theorem formCoordinateDerivs_mul (f g : (ℤ → ℝ) → ℝ) (hf : Gr.CD ∞ f) (hg : Gr.CD ∞ g)
    (l : List ℤ) :
    formCoordinateDerivs l (fun v => f v*g v) = fun v =>
      ((derivSplit l).map (fun p =>
        formCoordinateDerivs p.1 f v * formCoordinateDerivs p.2 g v)).sum := by
  induction l with
  | nil => simp [formCoordinateDerivs,derivSplit]
  | cons i l ih =>
      simp only [formCoordinateDerivs,ih]
      let F (p : List ℤ × List ℤ) (v : ℤ → ℝ) :=
        formCoordinateDerivs p.1 f v * formCoordinateDerivs p.2 g v
      have hF (p : List ℤ × List ℤ) : Gr.CD ∞ (F p) :=
        (coordinateDerivs_smooth f hf p.1).mul (coordinateDerivs_smooth g hg p.2)
      funext v
      change Gr.pd i (fun v => ((derivSplit l).map (fun p => F p v)).sum) v = _
      rw [pd_list_sum _ F hF]
      have hpd (p : List ℤ × List ℤ) : Gr.pd i (F p) v = F (i::p.1,p.2) v + F (p.1,i::p.2) v :=
        Gr.pd_mul ((coordinateDerivs_smooth f hf p.1).of_le (by simp))
          ((coordinateDerivs_smooth g hg p.2).of_le (by simp)) i v
      simp_rw [hpd]
      simp only [derivSplit,List.map_append,List.map_map,List.sum_append]
      induction derivSplit l with
      | nil => simp
      | cons p l ih =>
          simp only [List.map_cons,List.sum_cons] at *
          rw [ih]
          unfold F
          simp only [Function.comp_apply]
          ring

variable {G : Type*} [Group G]

def bumpMultiplyFamily (g : G) (ab : RationalTestInterval) (F : ChartFamily G) : ChartFamily G :=
  fun n labels v => Gr.scalar (bumpChart labels g ab v) * F n labels v

theorem evaluateDifferentialForm_scalar_mul {n k : ℕ} (c : ℝ) (f : Gr ℝ)
    (vectors : Fin k → (Fin n → ℝ)) :
    evaluateDifferentialForm (Gr.scalar c*f) vectors =
      c * evaluateDifferentialForm f vectors := by
  classical
  unfold evaluateDifferentialForm
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro I _
  by_cases h : I.card=k
  · simp [h,Gr.scalar_mul_apply,mul_assoc]
  · simp [h]

omit [Group G] in
theorem bumpMultiply_compatible (g : G) (ab : RationalTestInterval) (F : ChartFamily G)
    (s t : ℝ) (hs : s ≤ ab.val.1) (ht : (ab.val.2:ℝ) ≤ t)
    (hF : chartCompatibleOn s t F) :
    chartCompatibleOn s t (bumpMultiplyFamily g ab F) := by
  intro r p q U hU hv he z hz k vectors
  have h := hF r p q U hU hv he z hz k vectors
  unfold ChartPlot.pullbackValue bumpMultiplyFamily
  rw [evaluateDifferentialForm_scalar_mul,evaluateDifferentialForm_scalar_mul]
  change _ * p.pullbackValue F z vectors = _ * q.pullbackValue F z vectors
  rw [h]
  congr 1
  have h1 := bumpChart_eq_pathTest (cutsToChart p.labels (p.cutMap z) (hv z hz).1) g ab
  have h2 := bumpChart_eq_pathTest (cutsToChart q.labels (q.cutMap z) (hv z hz).2) g ab
  change bumpChart p.labels g ab (cutCoordinates (p.cutMap z)) =
    pathTest (p.valueAt z (hv z hz).1) g ab at h1
  change bumpChart q.labels g ab (cutCoordinates (q.cutMap z)) =
    pathTest (q.valueAt z (hv z hz).2) g ab at h2
  rw [h1,h2]
  exact pathTest_eq_of_eq_on_support _ _ _ _ fun x hx hy =>
    he z hz (hv z hz).1 (hv z hz).2 x (hs.trans hx.le) (hy.trans_le ht)

omit [Group G] in
theorem chartCompatibleOn_mono {F : ChartFamily G} {s t s' t' : ℝ}
    (h : chartCompatibleOn s t F) (hs : s' ≤ s) (ht : t ≤ t') :
    chartCompatibleOn s' t' F := by
  intro r p q U hU hv he z hz k vectors
  exact h r p q U hU hv (fun w hw hp hq x hx hy => he w hw hp hq x (hs.trans hx) (hy.trans_le ht)) z hz k vectors

theorem bumpMultiply_zeroFace (g : G) (ab : RationalTestInterval) (F : ChartFamily G)
    (hF : ChartConnection.ZeroFaceCompatible F) :
    ChartConnection.ZeroFaceCompatible (bumpMultiplyFamily g ab F) := by
  intro n labels
  funext v
  have h1 := congrFun (scalarBumpFamily_zeroFace g ab n labels) v
  have h2 := congrFun (hF n labels) v
  change Gr.omitAxis (n:ℤ)
    (Gr.scalar (bumpChart (Fin.snoc labels 1) g ab (Function.update v (n:ℤ) 0)) *
      F (n+1) (Fin.snoc labels 1) (Function.update v (n:ℤ) 0)) =
      Gr.scalar (bumpChart labels g ab v) * F n labels v
  rw [Gr.omitAxis_mul]
  exact congrArg₂ (· * ·) h1 h2

theorem bumpMultiply_bound (g : G) (ab : RationalTestInterval) (F : TestForm G) :
    chartCoefficientBound (bumpMultiplyFamily g ab F.charts) := by
  classical
  intro j
  choose C hC hCb using (fun r => bumpChart_coordinateBound g ab r)
  choose D hD hDb using F.coordinateBound
  let M := 1 + ∑ r ∈ Finset.range (j+1), C r
  let N := 1 + ∑ r ∈ Finset.range (j+1), D r
  have hM : 1≤M := by
    have hh := Finset.sum_nonneg (fun r (_ : r ∈ Finset.range (j+1)) => hC r)
    unfold M; linarith
  have hN : 1≤N := by
    have hh := Finset.sum_nonneg (fun r (_ : r ∈ Finset.range (j+1)) => hD r)
    unfold N; linarith
  have hCM (r : ℕ) (hr : r≤j) : C r≤M := by
    have hh := Finset.single_le_sum (fun r _ => hC r) (Finset.mem_range.mpr (by omega : r<j+1))
    unfold M; linarith
  have hDN (r : ℕ) (hr : r≤j) : D r≤N := by
    have hh := Finset.single_le_sum (fun r _ => hD r) (Finset.mem_range.mpr (by omega : r<j+1))
    unfold N; linarith
  refine ⟨2^j*M*N,by positivity,?_⟩
  intro n labels v hv I l hl
  have he : (fun v => bumpMultiplyFamily g ab F.charts n labels v I) =
      fun v => bumpChart labels g ab v * F.charts n labels v I := by
    funext v
    exact Gr.scalar_mul_apply _ _ _
  rw [he,formCoordinateDerivs_mul _ _ (bumpChart_smooth _ _ _) (F.smooth _ _ _) l]
  have hproduct (p : List ℤ × List ℤ) (hp : p ∈ derivSplit l) :
      |formCoordinateDerivs p.1 (bumpChart labels g ab) (cutCoordinates v) *
        formCoordinateDerivs p.2 (fun w => F.charts n labels w I) (cutCoordinates v)| ≤ (M*N)^(n+1) := by
    have hb := derivSplit_bounds l p hp
    rw [abs_mul,mul_pow]
    apply mul_le_mul
    · exact (hCb p.1.length n labels v hv _ rfl).trans
        (pow_le_pow_left₀ (hC _) (hCM _ (hb.1.trans_eq hl)) _)
    · exact (hDb p.2.length n labels v hv I _ rfl).trans
        (pow_le_pow_left₀ (hD _) (hDN _ (hb.2.trans_eq hl)) _)
    · exact abs_nonneg _
    · positivity
  let a (p : List ℤ × List ℤ) : ℝ :=
    formCoordinateDerivs p.1 (bumpChart labels g ab) (cutCoordinates v) *
      formCoordinateDerivs p.2 (fun w => F.charts n labels w I) (cutCoordinates v)
  have hsum (L : List (List ℤ × List ℤ))
      (hb : ∀ p ∈ L, |a p| ≤ (M*N)^(n+1)) :
      |(L.map a).sum| ≤ L.length * (M*N)^(n+1) := by
    induction L with
    | nil => simp
    | cons p L ih =>
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
      have hh := hb p List.mem_cons_self
      have hrest := ih (fun q hq => hb q (List.mem_cons_of_mem _ hq))
      exact (abs_add_le _ _).trans (by linarith)
  change |((derivSplit l).map a).sum| ≤ _
  refine (hsum (derivSplit l) hproduct).trans ?_
  rw [derivSplit_length,hl,Nat.cast_pow,Nat.cast_ofNat]
  calc
    _ ≤ ((2:ℝ)^j)^(n+1)*(M*N)^(n+1) :=
      mul_le_mul_of_nonneg_right (le_self_pow₀ (one_le_pow₀ (by norm_num : (1:ℝ)≤2)) (Nat.succ_ne_zero _)) (by positivity)
    _ = _ := by rw [← mul_pow,← mul_assoc]

def bumpMultiplyTest (g : G) (ab : RationalTestInterval) (F : TestForm G) : TestForm G where
  charts := bumpMultiplyFamily g ab F.charts
  smooth := fun n labels => (Gr.GCD.scalar (bumpChart_smooth labels g ab)).mul (F.smooth n labels)
  finiteAxes := by
    intro n labels v I hi
    simp [bumpMultiplyFamily,Gr.scalar_mul_apply,F.finiteAxes n labels v I hi]
  finiteDependence := by
    intro n labels v w h
    have hc (i : Fin n) : v (i.val:ℤ)=w (i.val:ℤ) :=
      h _ (by rw [chartAxes,Finset.mem_Ico]; omega)
    simp [bumpMultiplyFamily,bumpChart,hc,F.finiteDependence n labels v w h]
  degree := by
    obtain ⟨d,hd⟩ := F.degree
    exact ⟨d,fun n labels w I hI => by simp [bumpMultiplyFamily,Gr.scalar_mul_apply,hd n labels w I hI]⟩
  compatible := bumpMultiply_compatible g ab F.charts (-1) 0
    (by exact_mod_cast ab.property.1.le) (by exact_mod_cast ab.property.2.2.le) F.compatible
  leftLocal := by
    obtain ⟨ε,hε,hε₁,hF⟩ := F.leftLocal
    have ha : (-1:ℝ) < ab.val.1 := by exact_mod_cast ab.property.1
    let δ := min ε (((ab.val.1:ℝ)+1)/2)
    have hδ : δ ≤ ε := min_le_left _ _
    refine ⟨δ,lt_min hε (by linarith),hδ.trans_lt hε₁,
      bumpMultiply_compatible g ab F.charts _ _ (by have hh := min_le_right ε (((ab.val.1:ℝ)+1)/2); linarith)
        (by exact_mod_cast ab.property.2.2.le) (chartCompatibleOn_mono hF (by linarith) le_rfl)⟩
  coordinateBound := bumpMultiply_bound g ab F

theorem bumpMultiplyTest_eval (g : G) (ab : RationalTestInterval) (F : TestForm G) (i : RowIndex G) :
    i.eval (bumpMultiplyTest g ab F).charts = pathTest i.path g ab * i.eval F.charts := by
  unfold RowIndex.eval bumpMultiplyTest bumpMultiplyFamily
  rw [Gr.scalar_mul_apply,bumpChart_eq_pathTest i.chart]
  rfl

end Novikov.Sampling
