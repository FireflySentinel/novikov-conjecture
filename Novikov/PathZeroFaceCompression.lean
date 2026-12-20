module

public import Novikov.ChartWordFaces
public import Novikov.PathCompression
public import Novikov.WordExpansion

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open scoped NNReal

variable {G A : Type*} [Group G] [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

theorem expandedPairValue_K_zero (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1) (s : Side)
    (l r : List (ExpandedOperator G)) (hl : ∀ a∈l, a.noDifferential) (hr : ∀ a∈r, a.noDifferential)
    (x y : ChartTestValue G) :
    expandedPairValue (R.connection τ) (l++[.letter (.interval .K s 0)]++r) x y ⟨x.form.charts,x.form.smooth⟩ ⟨y.form.charts,y.form.smooth⟩ =
      expandedPairValue (R.connection τ) (l++r) x y ⟨x.form.charts,x.form.smooth⟩ ⟨y.form.charts,y.form.smooth⟩ := by
  simpa [smoothContextPairValue,expandedPairValue] using actual_contextK_zero R τ s l r hl hr x y

omit [CompleteSpace A] in
theorem evaluateExpandedCoefficient_K_zero (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1) (s : Side)
    (α : Bost.IsometricAction ℂ G A) (p : Bost.CrossedProduct α)
    (l r : List (ExpandedOperator G)) (hl : ∀ a∈l, a.noDifferential) (hr : ∀ a∈r, a.noDifferential)
    (g : List G) (x y : ChartTestValue G) (h : G) :
    evaluateExpandedCoefficient (R.connection τ) α p (l++[.letter (.interval .K s 0)]++r) g x y h =
      evaluateExpandedCoefficient (R.connection τ) α p (l++r) g x y h := by
  change ((expandedPairValue (R.connection τ) (l++[.letter (.interval .K s 0)]++r) x y
    ⟨x.form.charts,x.form.smooth⟩ ⟨y.form.charts,y.form.smooth⟩ : ℝ) : ℂ) • coefficientAt α p g h =
    ((expandedPairValue (R.connection τ) (l++r) x y ⟨x.form.charts,x.form.smooth⟩ ⟨y.form.charts,y.form.smooth⟩ : ℝ) : ℂ) • coefficientAt α p g h
  rw [expandedPairValue_K_zero R τ s l r hl hr x y]

omit [CompleteSpace A] in
theorem evaluateExpandedCoefficient_L_zero (C : ChartConnection G) (s : Side)
    (α : Bost.IsometricAction ℂ G A) (p : Bost.CrossedProduct α)
    (l r : List (ExpandedOperator G)) (g : List G) (x y : ChartTestValue G) (h : G) :
    evaluateExpandedCoefficient C α p (l++[.letter (.interval .L s 0)]++r) g x y h = 0 := by
  change ((smoothContextPairValue C l r [.interval .L s 0] x y
    ⟨x.form.charts,x.form.smooth⟩ ⟨y.form.charts,y.form.smooth⟩ : ℝ) : ℂ) • coefficientAt α p g h = _
  rw [actual_contextL_zero C l r s x y,Complex.ofReal_zero,zero_smul]

theorem evaluateExpandedCoefficient_K_zero_compress (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1) (s : Side)
    (α : Bost.IsometricAction ℂ G A) (p : Bost.CrossedProduct α) (hp : p*p=p)
    (l r : List (ExpandedOperator G)) (hl : ∀ a∈l, a.noDifferential) (hr : ∀ a∈r, a.noDifferential)
    (L T : List G) (k h : G) (x y : ChartTestValue G) :
    Summable (fun a : G => evaluateExpandedCoefficient (R.connection τ) α p
        (l++[.translation a,.letter (.interval .K s 0),.translation (a⁻¹*k)]++r)
        (L++[a,a⁻¹*k]++T) x y h) ∧
      (∑' a : G, evaluateExpandedCoefficient (R.connection τ) α p
        (l++[.translation a,.letter (.interval .K s 0),.translation (a⁻¹*k)]++r)
        (L++[a,a⁻¹*k]++T) x y h) =
      evaluateExpandedCoefficient (R.connection τ) α p (l++[.translation k]++r) (L++[k]++T) x y h := by
  have he (a : G) : evaluateExpandedCoefficient (R.connection τ) α p
      (l++[.translation a,.letter (.interval .K s 0),.translation (a⁻¹*k)]++r) (L++[a,a⁻¹*k]++T) x y h =
      evaluateExpandedCoefficient (R.connection τ) α p (l++[.translation a,.translation (a⁻¹*k)]++r)
      (L++[a,a⁻¹*k]++T) x y h := by
    have ht := evaluateExpandedCoefficient_K_zero R τ s α p (l++[.translation a]) (.translation (a⁻¹*k)::r)
      (by intro b hb; rcases List.mem_append.mp hb with hb|hb; exact hl b hb; simp at hb; subst b; trivial)
      (by intro b hb; rcases List.mem_cons.mp hb with rfl|hb; trivial; exact hr b hb)
      (L++[a,a⁻¹*k]++T) x y h
    simpa [List.append_assoc] using ht
  simp_rw [he]
  exact evaluateExpandedCoefficient_compress _ α p hp l r L T k h x y

def multiplyPairEquiv (G : Type*) [Group G] : G×G ≃ G×G where
  toFun z := (z.1*z.2,z.1)
  invFun z := (z.2,z.2⁻¹*z.1)
  left_inv z := by rcases z with ⟨a,b⟩; simp
  right_inv z := by rcases z with ⟨a,b⟩; simp

theorem evaluateExpandedCoefficient_K_zero_pair_sum (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1) (s : Side)
    (α : Bost.IsometricAction ℂ G A) (p : Bost.CrossedProduct α) (hp : p*p=p)
    (l r : List (ExpandedOperator G)) (hl : ∀ a∈l, a.noDifferential) (hr : ∀ a∈r, a.noDifferential)
    (L T : List G) (h : G) (x y : ChartTestValue G)
    (hs : Summable (fun ab : G×G => ‖evaluateExpandedCoefficient (R.connection τ) α p
      (l++[.translation ab.1,.letter (.interval .K s 0),.translation ab.2]++r)
      (L++[ab.1,ab.2]++T) x y h‖)) :
    (∑' ab : G×G, evaluateExpandedCoefficient (R.connection τ) α p
      (l++[.translation ab.1,.letter (.interval .K s 0),.translation ab.2]++r)
      (L++[ab.1,ab.2]++T) x y h) =
      ∑' k : G, evaluateExpandedCoefficient (R.connection τ) α p
        (l++[.translation k]++r) (L++[k]++T) x y h := by
  let e := (multiplyPairEquiv G).symm
  let F := fun ab : G×G => evaluateExpandedCoefficient (R.connection τ) α p
      (l++[.translation ab.1,.letter (.interval .K s 0),.translation ab.2]++r)
      (L++[ab.1,ab.2]++T) x y h
  change (∑' ab : G×G, F ab) = _
  have hfs : Summable F := hs.of_norm
  have hfe : Summable (fun ab : G×G => F (e ab)) := e.summable_iff.mpr hfs
  rw [← e.tsum_eq F,hfe.tsum_prod]
  apply tsum_congr
  intro k
  exact (evaluateExpandedCoefficient_K_zero_compress R τ s α p hp l r hl hr L T k h x y).2

def curvatureWord (w : List Side) : List (ExpandedOperator G) :=
  w.map (fun s => .letter (.curvature s))

theorem actual_translationCurvatureWord (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1) (a : G)
    (l r : List (ExpandedOperator G)) (w : List Side) (x y : ChartTestValue G) (f g : SmoothChart G) :
    expandedPairValue (R.connection τ) (l++[.translation a]++curvatureWord w++r) x y f g =
      expandedPairValue (R.connection τ) (l++curvatureWord w++[.translation a]++r) x y f g := by
  induction w generalizing l with
  | nil => simp [curvatureWord]
  | cons s w ih =>
    have he := actual_translationCurvature R τ s l (curvatureWord w++r) a x y f g
    have hrest := ih (l++[.letter (.curvature s)])
    simp only [curvatureWord,List.map_cons,List.append_assoc,List.cons_append,List.nil_append] at he hrest ⊢
    exact he.trans hrest

omit [CompleteSpace A] in
theorem evaluateExpandedCoefficient_moveCurvatureWord (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1)
    (α : Bost.IsometricAction ℂ G A) (p : Bost.CrossedProduct α) (a : G)
    (l r : List (ExpandedOperator G)) (w : List Side) (g : List G) (x y : ChartTestValue G) (h : G) :
    evaluateExpandedCoefficient (R.connection τ) α p (l++[.translation a]++curvatureWord w++r) g x y h =
      evaluateExpandedCoefficient (R.connection τ) α p (l++curvatureWord w++[.translation a]++r) g x y h := by
  change ((expandedPairValue (R.connection τ) (l++[.translation a]++curvatureWord w++r) x y
    ⟨x.form.charts,x.form.smooth⟩ ⟨y.form.charts,y.form.smooth⟩ : ℝ) : ℂ) • coefficientAt α p g h =
    ((expandedPairValue (R.connection τ) (l++curvatureWord w++[.translation a]++r) x y
    ⟨x.form.charts,x.form.smooth⟩ ⟨y.form.charts,y.form.smooth⟩ : ℝ) : ℂ) • coefficientAt α p g h
  rw [actual_translationCurvatureWord R τ a l r w x y]

omit [Group G] in
theorem curvatureWord_noDifferential (w : List Side) : ∀ a∈curvatureWord (G:=G) w, a.noDifferential := by
  intro a ha
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp ha
  trivial

theorem evaluateExpandedCoefficient_K_zero_compress_curvatureWord
    (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1) (s : Side)
    (α : Bost.IsometricAction ℂ G A) (p : Bost.CrossedProduct α) (hp : p*p=p)
    (l r : List (ExpandedOperator G)) (hl : ∀ a∈l, a.noDifferential) (hr : ∀ a∈r, a.noDifferential)
    (w : List Side) (L T : List G) (k h : G) (x y : ChartTestValue G) :
    Summable (fun a : G => evaluateExpandedCoefficient (R.connection τ) α p
        (l++[.translation a]++curvatureWord w++[.letter (.interval .K s 0),.translation (a⁻¹*k)]++r)
        (L++[a,a⁻¹*k]++T) x y h) ∧
      (∑' a : G, evaluateExpandedCoefficient (R.connection τ) α p
        (l++[.translation a]++curvatureWord w++[.letter (.interval .K s 0),.translation (a⁻¹*k)]++r)
        (L++[a,a⁻¹*k]++T) x y h) =
      evaluateExpandedCoefficient (R.connection τ) α p (l++curvatureWord w++[.translation k]++r) (L++[k]++T) x y h := by
  have he (a : G) : evaluateExpandedCoefficient (R.connection τ) α p
      (l++[.translation a]++curvatureWord w++[.letter (.interval .K s 0),.translation (a⁻¹*k)]++r)
      (L++[a,a⁻¹*k]++T) x y h =
      evaluateExpandedCoefficient (R.connection τ) α p
      (l++curvatureWord w++[.translation a,.letter (.interval .K s 0),.translation (a⁻¹*k)]++r)
      (L++[a,a⁻¹*k]++T) x y h := by
    have hh := evaluateExpandedCoefficient_moveCurvatureWord R τ α p a l
      ([.letter (.interval .K s 0),.translation (a⁻¹*k)]++r) w (L++[a,a⁻¹*k]++T) x y h
    simp only [List.append_assoc,List.cons_append,List.nil_append] at hh ⊢
    exact hh
  simp_rw [he]
  exact evaluateExpandedCoefficient_K_zero_compress R τ s α p hp (l++curvatureWord w) r
    (by intro a ha; rcases List.mem_append.mp ha with ha|ha; exact hl a ha; exact curvatureWord_noDifferential w a ha)
    hr L T k h x y

end Novikov.PathCalculus
