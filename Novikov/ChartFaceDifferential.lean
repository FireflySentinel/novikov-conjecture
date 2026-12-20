module

public import Novikov.PathFiniteChartOperators

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open Gr Function
open scoped ContDiff Topology

theorem ambient_d_eq {n : ℕ} (f g : LocalForm) (h : ∀ v∈ambientRegularRegion n,f v=g v)
    (v : ℤ→ℝ) (hv : v∈ambientRegularRegion n) : Gr.d f v=Gr.d g v := by
  ext I
  simp only [Gr.d_apply]
  apply Finset.sum_congr rfl
  intro i hi
  congr 1
  unfold Gr.pd
  have he : (fun t=>f (update v i t) (I.erase i)) =ᶠ[𝓝 (v i)] (fun t=>g (update v i t) (I.erase i)) := by
    filter_upwards [ambientRegularRegion_update_eventually hv i] with t ht
    exact congrArg (fun F : Gr ℝ=>F (I.erase i)) (h _ ht)
  exact he.deriv_eq

variable {G : Type*} [Group G]

omit [Group G] in
theorem FaceCompatible.duplicate_ambient (f : ChartFamily G) (hd : chartFiniteDependence f)
    (h : FaceCompatible f) {n : ℕ} (j : Fin n) (labels : Fin (n+1)→G) (g : G)
    (v : ℤ→ℝ) (hv : v∈ambientRegularRegion n) :
    Gr.pull (duplicateReidx j) (f (n+1) (duplicateLabels j labels g)) v=f n labels v := by
  let w : Fin n→ℝ := fun i=>v i.val
  have hs : f (n+1) (duplicateLabels j labels g) (v ∘ duplicateReidx j) =
      f (n+1) (duplicateLabels j labels g) (cutCoordinates (duplicateCuts j w)) := by
    apply hd
    intro i hi
    have h' : 0 ≤ i ∧ i.toNat < n+1 := by have hp := Finset.mem_Ico.mp hi; omega
    simp only [cutCoordinates,dite_eq_left h',duplicateCuts,Function.comp_apply,w]
    rw [duplicateIndex_reidx j,Int.toNat_of_nonneg h'.1]
  have ht : f n labels (cutCoordinates w)=f n labels v := by
    apply hd
    intro i hi
    have h' : 0 ≤ i ∧ i.toNat < n := by have hp := Finset.mem_Ico.mp hi; omega
    simp only [cutCoordinates,dite_eq_left h',w,Int.toNat_of_nonneg h'.1]
  rw [Gr.pull,hs,← ht]
  exact h n (.duplicate j) labels g w ⟨hv.1.monotone,fun i=>(hv.2 i).le⟩

end Novikov.PathCalculus

namespace Novikov.PathCalculus

open Gr Function

theorem d_horizontal_evalAtTime (j : ℤ) (u : ℝ) (f : LocalForm) :
    Gr.d (horizontal j (evalAtTime j u f))=horizontal j (evalAtTime j u (Gr.d f)) := by
  funext v
  ext I
  simp only [Gr.d_apply,horizontal,evalAtTime,Gr.omitAxis_apply]
  by_cases hI : j∈I
  · rw [ite_eq_left hI]
    apply Finset.sum_eq_zero
    intro i hi
    by_cases hij : i=j
    · subst i
      have he : j∉I.erase j := Finset.notMem_erase _ _
      simp only [he,ite_false,Gr.pd]
      rw [show (fun t : ℝ => f (update (update v j t) j u) (I.erase j))=fun _=>f (update v j u) (I.erase j) from by funext t; rw [update_idem],deriv_const,smul_zero]
    · have hj : j∈I.erase i := Finset.mem_erase.mpr ⟨Ne.symm hij,hI⟩
      simp [hj,Gr.pd_const]
  · rw [ite_eq_right hI]
    apply Finset.sum_congr rfl
    intro i hi
    have hj : j∉I.erase i := fun h=>hI (Finset.mem_of_mem_erase h)
    simp only [hj,ite_false]
    unfold Gr.pd
    have hn : i≠j := fun h=>hI (h ▸ hi)
    rw [update_of_ne hn]
    have he : (fun t : ℝ=>f (update (update v i t) j u) (I.erase i))=fun t=>f (update (update v j u) i t) (I.erase i) := by
      funext t; rw [update_comm hn]
    exact congrArg (fun H=>(-1:ℤ)^(I.filter (· < i)).card • deriv H (v i)) he

end Novikov.PathCalculus

namespace Novikov.PathCalculus

open Gr Function
variable {G : Type*} [Group G]

omit [Group G] in
theorem FaceCompatible.terminal_ambient (f : ChartFamily G) (hf : chartFiniteAxes f) (hd : chartFiniteDependence f)
    (h : FaceCompatible f) (n : ℕ) (labels : Fin (n+1)→G) (g : G)
    (v : ℤ→ℝ) (hv : v∈ambientRegularRegion n) :
    horizontal n (evalAtTime n 0 (f (n+1) (Fin.snoc labels g))) v=f n labels v := by
  let w : Fin n→ℝ := fun i=>v i.val
  have ht : f n labels (cutCoordinates w)=f n labels v := by
    apply hd
    intro i hi
    have h' : 0 ≤ i ∧ i.toNat < n := by have hp := Finset.mem_Ico.mp hi; omega
    simp only [cutCoordinates,dite_eq_left h',w,Int.toNat_of_nonneg h'.1]
  have hs : f (n+1) (Fin.snoc labels g) (update v n 0)=
      f (n+1) (Fin.snoc labels g) (cutCoordinates (Fin.snoc w 0)) := by
    apply hd
    rw [cutCoordinates_snoc_zero]
    intro i hi
    by_cases he : i=(n:ℤ)
    · subst i; simp
    · have h' : 0 ≤ i ∧ i.toNat < n := by have hh := Finset.mem_Ico.mp hi; omega
      rw [update_of_ne he,update_of_ne he]
      simp [cutCoordinates,h',w,Int.toNat_of_nonneg h'.1]
  change Gr.omitAxis (n:ℤ) (f (n+1) (Fin.snoc labels g) (update v n 0))=_
  rw [hs,← ht]
  have he := h n .terminal labels g w ⟨hv.1.monotone,fun i=>(hv.2 i).le⟩
  change absoluteHorizontalHom n _ = _ at he
  rw [absoluteHorizontal_omit_supported n _ (hf _ _ _)] at he
  exact he

end Novikov.PathCalculus

namespace Novikov.PathCalculus

open Gr Function
open scoped ContDiff

variable {G : Type*} [Group G]

omit [Group G] in
theorem FaceCompatible.exteriorDerivative {f : ChartFamily G} (h : FaceCompatible f)
    (hs : chartSmooth f) (hf : chartFiniteAxes f) (hd : chartFiniteDependence f) :
    FaceCompatible (fun n labels=>Gr.d (f n labels)) := by
  intro n s labels g v hv
  cases s with
  | duplicate j =>
    let F := f (n+1) (duplicateLabels j labels g)
    let H := f n labels
    have he : Gr.pull (duplicateReidx j) (Gr.d F) (cutCoordinates v)=Gr.d H (cutCoordinates v) := by
      ext I
      have hsF : Gr.GCD ∞ (Gr.pull (duplicateReidx j) (Gr.d F)) := ((hs (n+1) (duplicateLabels j labels g)).d (by simp)).pull _
      have hsH : Gr.GCD ∞ (Gr.d H) := (hs n labels).d (by simp)
      apply ambientRegularRegion_closed_eq _ _ (hsF I) (hsH I) _ v hv
      intro w hw
      have hh := ambient_d_eq (Gr.pull (duplicateReidx j) F) H (h.duplicate_ambient f hd j labels g) w hw
      rw [Gr.d_pull ((hs _ _).of_le (by simp))] at hh
      exact congrArg (fun q : Gr ℝ=>q I) hh
    have hc : Gr.d F (cutCoordinates v ∘ duplicateReidx j)=
        Gr.d F (cutCoordinates (duplicateCuts j v)) := by
      apply chartFiniteDependence_d hd
      intro i hi
      have hi' : 0 ≤ i ∧ i.toNat < n+1 := by have hp := Finset.mem_Ico.mp hi; omega
      simp only [Function.comp_apply,cutCoordinates,dite_eq_left hi',duplicateCuts]
      have hh := duplicateIndex_reidx j ⟨i.toNat,hi'.2⟩
      rw [Int.toNat_of_nonneg hi'.1] at hh
      rw [← hh]
      have hj : 0 ≤ ((duplicateIndex j ⟨i.toNat,hi'.2⟩).val:ℤ) ∧
          (((duplicateIndex j ⟨i.toNat,hi'.2⟩).val:ℤ).toNat < n) := by simp
      simp [hj,Int.toNat_natCast]
    rw [Gr.pull,hc] at he
    exact he
  | terminal =>
    let F := f (n+1) (Fin.snoc labels g)
    let H := f n labels
    have hh : Gr.d (horizontal n (evalAtTime n 0 F)) (cutCoordinates v)=Gr.d H (cutCoordinates v) := by
      ext I
      have hsF : Gr.GCD ∞ (Gr.d (horizontal n (evalAtTime n 0 F))) := (gcd_horizontal _ (evalAtTime_smooth (hs (n+1) (Fin.snoc labels g)) _ _)).d (by simp)
      have hsH : Gr.GCD ∞ (Gr.d H) := (hs n labels).d (by simp)
      apply ambientRegularRegion_closed_eq _ _ (hsF I) (hsH I) _ v hv
      intro w hw
      exact congrArg (fun q : Gr ℝ=>q I) (ambient_d_eq _ _ (h.terminal_ambient f hf hd n labels g) w hw)
    rw [d_horizontal_evalAtTime] at hh
    change Gr.omitAxis n (Gr.d F (update (cutCoordinates v) n 0))=_ at hh
    change absoluteHorizontalHom n (Gr.d F (cutCoordinates (Fin.snoc v 0)))=_
    rw [absoluteHorizontal_omit_supported n _ (chartFiniteAxes_d hf hd _ _ _),cutCoordinates_snoc_zero]
    exact hh

theorem FaceCompatible.D (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1)
    {f : ChartFamily G} (h : FaceCompatible f) (hs : chartSmooth f) (hf : chartFiniteAxes f) (hd : chartFiniteDependence f) :
    FaceCompatible ((R.connection τ).D f) := by
  intro n s labels g v hv
  simp only [ChartConnection.D,covariant,map_add,map_mul]
  rw [h.exteriorDerivative hs hf hd n s labels g v hv,R.faceCompatible_form τ n s labels g v hv,h n s labels g v hv]

end Novikov.PathCalculus

namespace Novikov.PathCalculus

open Gr Function
open scoped ContDiff NNReal

variable {G : Type*} [Group G]

omit [Group G] in
theorem ValidChartEqual.ambient {f g : ChartFamily G} (h : ValidChartEqual f g)
    (hf : chartFiniteDependence f) (hg : chartFiniteDependence g) (n : ℕ) (labels : Fin (n+1)→G)
    (v : ℤ→ℝ) (hv : v∈ambientRegularRegion n) :
    f n labels v=g n labels v := by
  let w : Fin n→ℝ := fun i=>v i.val
  have hc : ∀ i∈chartAxes n,cutCoordinates w i=v i := by
    intro i hi
    have h' : 0 ≤ i ∧ i.toNat < n := by have hp := Finset.mem_Ico.mp hi; omega
    simp only [cutCoordinates,dite_eq_left h',w,Int.toNat_of_nonneg h'.1]
  rw [← hf n labels (cutCoordinates w) v hc,← hg n labels (cutCoordinates w) v hc]
  exact h n labels w ⟨hv.1.monotone,fun i=>(hv.2 i).le⟩

theorem ValidChartEqual.D (C : ChartConnection G) {f g : ChartFamily G} (h : ValidChartEqual f g)
    (hf : chartFiniteDependence f) (hg : chartFiniteDependence g) (hsf : chartSmooth f) (hsg : chartSmooth g) :
    ValidChartEqual (C.D f) (C.D g) := by
  intro n labels v hv
  have he : Gr.d (f n labels) (cutCoordinates v)=Gr.d (g n labels) (cutCoordinates v) := by
    ext I
    apply ambientRegularRegion_closed_eq _ _ (((hsf n labels).d (by simp)) I) (((hsg n labels).d (by simp)) I) _ v hv
    intro w hw
    exact congrArg (fun q : Gr ℝ=>q I) (ambient_d_eq _ _ (h.ambient hf hg n labels) w hw)
  unfold ChartConnection.D covariant
  rw [he,h n labels v hv]

theorem FiniteChartFamily.timed (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1) {f : ChartFamily G}
    (hf : FiniteChartFamily f) (a : TimedOperator) : FiniteChartFamily (applyTimed (R.connection τ) a f) := by
  cases a with
  | differential s => exact hf.differential R τ _
  | curvature s => exact hf.curvature R τ _
  | interval k s u =>
    have H := hf.interval R τ f k u
    cases k <;> exact H

theorem FiniteChartFamily.first (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1) {f : ChartFamily G}
    (hf : FiniteChartFamily f) (a : ExpandedOperator G) : FiniteChartFamily (applyFirst (R.connection τ) a f) := by
  cases a with
  | translation g => exact hf.translation _ g
  | letter a => simp only [Novikov.PathCalculus.applyFirst]; split_ifs
                · exact hf.timed R τ a
                · exact hf.parity _
                · exact hf

theorem FiniteChartFamily.second (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1) {f : ChartFamily G}
    (hf : FiniteChartFamily f) (a : ExpandedOperator G) : FiniteChartFamily (applySecond (R.connection τ) a f) := by
  cases a with
  | translation g => exact hf.translation _ g⁻¹
  | letter a => simp only [Novikov.PathCalculus.applySecond]; split_ifs
                · exact hf.timed R τ a
                · exact hf

end Novikov.PathCalculus

namespace Novikov.PathCalculus

open Gr Function
open scoped NNReal ContDiff

variable {G : Type*} [Group G]

def FaceGood (f : ChartFamily G) : Prop := chartSmooth f ∧ FiniteChartFamily f ∧ FaceCompatible f

theorem TestForm.faceGood (f : TestForm G) : FaceGood f.charts :=
  ⟨f.smooth,⟨f.finiteAxes,f.finiteDependence⟩,f.faceCompatible⟩

theorem FaceGood.first (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1) {f : ChartFamily G}
    (h : FaceGood f) (a : ExpandedOperator G) : FaceGood (applyFirst (R.connection τ) a f) := by
  have hs := (smoothFirst (R.connection τ) a ⟨f,h.1⟩).property
  rw [smoothFirst_apply] at hs
  refine ⟨hs,h.2.1.first R τ a,?_⟩
  by_cases ha : a.noDifferential
  · exact (faceCompatible_applyFirst R τ h.2.2 (ValidAxisSupport.of_finiteAxes h.2.1.1) a ha).1
  · cases a with
    | translation g => exact False.elim (ha trivial)
    | letter a =>
      cases a with
      | curvature s => exact False.elim (ha trivial)
      | interval k s u => exact False.elim (ha trivial)
      | differential s =>
        cases s
        · exact h.2.2.D R τ h.1 h.2.1.1 h.2.1.2
        · exact h.2.2.parity

theorem FaceGood.second (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1) {f : ChartFamily G}
    (h : FaceGood f) (a : ExpandedOperator G) : FaceGood (applySecond (R.connection τ) a f) := by
  have hs := (smoothSecond (R.connection τ) a ⟨f,h.1⟩).property
  rw [smoothSecond_apply] at hs
  refine ⟨hs,h.2.1.second R τ a,?_⟩
  by_cases ha : a.noDifferential
  · exact (faceCompatible_applySecond R τ h.2.2 (ValidAxisSupport.of_finiteAxes h.2.1.1) a ha).1
  · cases a with
    | translation g => exact False.elim (ha trivial)
    | letter a =>
      cases a with
      | curvature s => exact False.elim (ha trivial)
      | interval k s u => exact False.elim (ha trivial)
      | differential s =>
        cases s
        · exact h.2.2
        · exact h.2.2.D R τ h.1 h.2.1.1 h.2.1.2

theorem FaceGood.firstWord (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1)
    {f : ChartFamily G} (h : FaceGood f) (w : List (ExpandedOperator G)) : FaceGood (evaluateFirst (R.connection τ) w f) := by
  induction w with
  | nil => exact h
  | cons a w ih => exact ih.first R τ a

theorem FaceGood.secondWord (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1)
    {f : ChartFamily G} (h : FaceGood f) (w : List (ExpandedOperator G)) : FaceGood (evaluateSecond (R.connection τ) w f) := by
  induction w generalizing f with
  | nil => exact h
  | cons a w ih => exact ih (h.second R τ a)

end Novikov.PathCalculus

namespace Novikov.PathCalculus

open Gr Function
open scoped NNReal ContDiff

variable {G : Type*} [Group G]

theorem ValidChartEqual.first_all (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1)
    {f g : ChartFamily G} (h : ValidChartEqual f g) (hf : FaceGood f) (hg : FaceGood g) (a : ExpandedOperator G) :
    ValidChartEqual (Novikov.PathCalculus.applyFirst (R.connection τ) a f) (Novikov.PathCalculus.applyFirst (R.connection τ) a g) := by
  by_cases ha : a.noDifferential
  · exact h.applyFirst (R.connection τ) a ha
  · cases a with
    | translation g => exact False.elim (ha trivial)
    | letter a =>
      cases a with
      | curvature s => exact False.elim (ha trivial)
      | interval k s u => exact False.elim (ha trivial)
      | differential s =>
        cases s
        · exact h.D (R.connection τ) hf.2.1.2 hg.2.1.2 hf.1 hg.1
        · exact h.parity

theorem ValidChartEqual.second_all (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1)
    {f g : ChartFamily G} (h : ValidChartEqual f g) (hf : FaceGood f) (hg : FaceGood g) (a : ExpandedOperator G) :
    ValidChartEqual (Novikov.PathCalculus.applySecond (R.connection τ) a f) (Novikov.PathCalculus.applySecond (R.connection τ) a g) := by
  by_cases ha : a.noDifferential
  · exact h.applySecond (R.connection τ) a ha
  · cases a with
    | translation g => exact False.elim (ha trivial)
    | letter a =>
      cases a with
      | curvature s => exact False.elim (ha trivial)
      | interval k s u => exact False.elim (ha trivial)
      | differential s =>
        cases s
        · exact h
        · exact h.D (R.connection τ) hf.2.1.2 hg.2.1.2 hf.1 hg.1

theorem ValidChartEqual.firstWord_all (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1)
    {f g : ChartFamily G} (h : ValidChartEqual f g) (hf : FaceGood f) (hg : FaceGood g)
    (w : List (ExpandedOperator G)) :
    ValidChartEqual (evaluateFirst (R.connection τ) w f) (evaluateFirst (R.connection τ) w g) := by
  induction w with
  | nil => exact h
  | cons a w ih => exact ValidChartEqual.first_all R τ ih (hf.firstWord R τ w) (hg.firstWord R τ w) a

theorem ValidChartEqual.secondWord_all (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1)
    {f g : ChartFamily G} (h : ValidChartEqual f g) (hf : FaceGood f) (hg : FaceGood g)
    (w : List (ExpandedOperator G)) :
    ValidChartEqual (evaluateSecond (R.connection τ) w f) (evaluateSecond (R.connection τ) w g) := by
  induction w generalizing f g with
  | nil => exact h
  | cons a w ih => exact ih (ValidChartEqual.second_all R τ h hf hg a) (hf.second R τ a) (hg.second R τ a)

end Novikov.PathCalculus

namespace Novikov.PathCalculus

open Gr
open scoped NNReal

variable {G : Type*} [Group G]

theorem actual_contextK_zero_all (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1) (s : Side)
    (p q : List (ExpandedOperator G))
    (x y : ChartTestValue G) :
    smoothContextPairValue (R.connection τ) p q [.interval .K s 0] x y ⟨x.form.charts,x.form.smooth⟩ ⟨y.form.charts,y.form.smooth⟩ =
      smoothContextPairValue (R.connection τ) p q [] x y ⟨x.form.charts,x.form.smooth⟩ ⟨y.form.charts,y.form.smooth⟩ := by
  let C := R.connection τ
  have h₁ := (x.form.faceGood).firstWord R τ q
  have h₂ := (y.form.faceGood).secondWord R τ p
  have hKx : FaceGood (C.K 0 (evaluateFirst C q x.form.charts)) := h₁.first R τ (.letter (.interval .K .x 0))
  have hKy : FaceGood (C.K 0 (evaluateSecond C p y.form.charts)) := h₂.first R τ (.letter (.interval .K .x 0))
  have hx := (K_zero_valid C h₁.2.2 (ValidAxisSupport.of_finiteAxes h₁.2.1.1)).firstWord_all R τ hKx h₁ p
  have hy := (K_zero_valid C h₂.2.2 (ValidAxisSupport.of_finiteAxes h₂.2.1.1)).secondWord_all R τ hKy h₂ q
  unfold smoothContextPairValue
  simp only [List.map_cons,List.map_nil,List.append_nil,evaluateFirst_append,evaluateSecond_append]
  cases s
  · have he : x.evaluate (evaluateFirst C p (C.K 0 (evaluateFirst C q x.form.charts))) =
        x.evaluate (evaluateFirst C p (evaluateFirst C q x.form.charts)) :=
      congrArg (fun F : Gr ℝ => F x.monomial) (hx x.n x.labels x.v x.valid)
    simpa [C,evaluateFirst,evaluateSecond,applyFirst,applySecond,applyTimed,TimedOperator.side,TimedOperator.odd] using
      congrArg (fun a : ℝ => a * y.evaluate (evaluateSecond C q (evaluateSecond C p y.form.charts))) he
  · have he : y.evaluate (evaluateSecond C q (C.K 0 (evaluateSecond C p y.form.charts))) =
        y.evaluate (evaluateSecond C q (evaluateSecond C p y.form.charts)) :=
      congrArg (fun F : Gr ℝ => F y.monomial) (hy y.n y.labels y.v y.valid)
    simpa [C,evaluateFirst,evaluateSecond,applyFirst,applySecond,applyTimed,TimedOperator.side,TimedOperator.odd] using
      congrArg (fun b : ℝ => x.evaluate (evaluateFirst C p (evaluateFirst C q x.form.charts)) * b) he

end Novikov.PathCalculus
