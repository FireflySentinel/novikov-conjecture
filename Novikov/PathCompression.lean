module

public import Novikov.PathWordEvaluation

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

variable {G A : Type*} [Group G] [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

omit [CompleteSpace A] in
theorem foldCoefficient_shift (α : Bost.IsometricAction ℂ G A) (p : Bost.CrossedProduct α)
    (l : List G) (b b' : G) (a a' : A) :
    l.foldl (fun (b,a) g => (b*g,a*α b (p g))) (b*b',a*α b a') =
      let c := l.foldl (fun (b,a) g => (b*g,a*α b (p g))) (b',a')
      (b*c.1,a*α b c.2) := by
  induction l generalizing b' a' with
  | nil => rfl
  | cons g l ih =>
    simp only [List.foldl_cons]
    rw [mul_assoc b b' g,α.mul_apply]
    rw [show a * α b a' * α b (α b' (p g)) = a * α b (a' * α b' (p g)) by rw [map_mul,mul_assoc]]
    exact ih _ _

omit [CompleteSpace A] in
theorem groupCoefficient_append (α : Bost.IsometricAction ℂ G A) (p : Bost.CrossedProduct α) (l r : List G) :
    groupCoefficient α p (l++r) =
      ((groupCoefficient α p l).1 * (groupCoefficient α p r).1,
        (groupCoefficient α p l).2 * α (groupCoefficient α p l).1 (groupCoefficient α p r).2) := by
  unfold groupCoefficient
  rw [List.foldl_append]
  let c := l.foldl (fun (b,a) g => (b*g,a*α b (p g))) (1,1)
  simpa [c] using foldCoefficient_shift α p r c.1 1 c.2 1

omit [CompleteSpace A] in
theorem groupCoefficient_single (α : Bost.IsometricAction ℂ G A) (p : Bost.CrossedProduct α) (g : G) :
    groupCoefficient α p [g] = (g,p g) := by simp [groupCoefficient]

omit [CompleteSpace A] in
theorem groupCoefficient_pair (α : Bost.IsometricAction ℂ G A) (p : Bost.CrossedProduct α) (g h : G) :
    groupCoefficient α p [g,h] = (g*h,p g*α g (p h)) := by simp [groupCoefficient]

theorem coefficientAt_compress (α : Bost.IsometricAction ℂ G A) (p : Bost.CrossedProduct α) (hp : p*p=p)
    (l r : List G) (k h : G) :
    Summable (fun a : G => coefficientAt α p (l++[a,a⁻¹*k]++r) h) ∧
      (∑' a : G, coefficientAt α p (l++[a,a⁻¹*k]++r) h) = coefficientAt α p (l++[k]++r) h := by
  classical
  unfold coefficientAt
  simp only [groupCoefficient_append,groupCoefficient_pair,groupCoefficient_single]
  simp only [mul_inv_cancel_left]
  by_cases he : (groupCoefficient α p l).1 * k * (groupCoefficient α p r).1 = h
  · simp only [he,ite_true]
    have hconv := Bost.CrossedProduct.summable_mul_conv p p k
    have hact : Summable (fun a : G => α (groupCoefficient α p l).1 (p a*α a (p (a⁻¹*k)))) :=
      hconv.map (α (groupCoefficient α p l).1) (α.continuous _)
    have hl : Summable (fun a : G => (groupCoefficient α p l).2 * α (groupCoefficient α p l).1 (p a*α a (p (a⁻¹*k)))) :=
      hact.mul_left _
    refine ⟨hl.mul_right _,?_⟩
    rw [hl.tsum_mul_right,hact.tsum_mul_left]
    have ha : α (groupCoefficient α p l).1 (∑' a : G, p a*α a (p (a⁻¹*k))) =
        ∑' a : G, α (groupCoefficient α p l).1 (p a*α a (p (a⁻¹*k))) :=
      hconv.map_tsum (α _) (α.continuous _)
    rw [← ha,← Bost.CrossedProduct.mul_apply,hp]
  · simp [he]


theorem evaluateFirst_compressTranslation (C : ChartConnection G) (l r : List (ExpandedOperator G)) (a b : G)
    (f : ChartFamily G) :
    evaluateFirst C (l++[.translation a,.translation b]++r) f =
      evaluateFirst C (l++[.translation (a*b)]++r) f := by
  simp [evaluateFirst,applyFirst]

theorem evaluateSecond_compressTranslation (C : ChartConnection G) (l r : List (ExpandedOperator G)) (a b : G)
    (f : ChartFamily G) :
    evaluateSecond C (l++[.translation a,.translation b]++r) f =
      evaluateSecond C (l++[.translation (a*b)]++r) f := by
  simp [evaluateSecond,applySecond]

def evaluateExpandedCoefficient (C : ChartConnection G) (α : Bost.IsometricAction ℂ G A) (p : Bost.CrossedProduct α)
    (w : List (ExpandedOperator G)) (g : List G) (x y : ChartTestValue G) (h : G) : A :=
  let s := x.evaluate (evaluateFirst C w x.form.charts)*y.evaluate (evaluateSecond C w y.form.charts)
  (s : ℂ) • coefficientAt α p g h

theorem evaluateExpandedCoefficient_compress (C : ChartConnection G) (α : Bost.IsometricAction ℂ G A) (p : Bost.CrossedProduct α)
    (hp : p*p=p) (l r : List (ExpandedOperator G)) (L R : List G) (k h : G) (x y : ChartTestValue G) :
    Summable (fun a : G => evaluateExpandedCoefficient C α p (l++[.translation a,.translation (a⁻¹*k)]++r)
      (L++[a,a⁻¹*k]++R) x y h) ∧
    (∑' a : G, evaluateExpandedCoefficient C α p (l++[.translation a,.translation (a⁻¹*k)]++r)
      (L++[a,a⁻¹*k]++R) x y h) =
      evaluateExpandedCoefficient C α p (l++[.translation k]++r) (L++[k]++R) x y h := by
  unfold evaluateExpandedCoefficient
  simp only [evaluateFirst_compressTranslation,evaluateSecond_compressTranslation,mul_inv_cancel_left]
  obtain ⟨hs,he⟩ := coefficientAt_compress α p hp L R k h
  refine ⟨hs.const_smul _,?_⟩
  rw [hs.tsum_const_smul,he]

end Novikov.PathCalculus
