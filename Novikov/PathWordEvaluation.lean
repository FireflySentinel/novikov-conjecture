module

public import NovikovDefinitions.WordEvaluation

public import Novikov.PathTests
public import Novikov.IntegratedWords
public import Novikov.CrossedProduct.Basic

@[expose] public section

noncomputable section

open scoped NNReal ContDiff

namespace Novikov.PathCalculus

open MeasureTheory

variable {G : Type*} [Group G]

@[simp] theorem translationOperator_one (f : ChartFamily G) : translationOperator 1 f = f := by
  funext n labels; simp [translationOperator]

@[simp] theorem translationOperator_mul (g h : G) (f : ChartFamily G) :
    translationOperator g (translationOperator h f) = translationOperator (g*h) f := by
  funext n labels; simp [translationOperator, mul_assoc]

omit [Group G] in
theorem parityOperator_def : parityOperator (G:=G) =
    fun f n labels v => Gr.bar (f n labels v) := rfl

omit [Group G] in
@[simp] theorem parityOperator_square (f : ChartFamily G) : parityOperator (parityOperator f) = f := by
  funext n labels v
  exact Gr.bar_bar _

@[simp] theorem evaluateFirst_append (C : ChartConnection G) (w z : List (ExpandedOperator G)) (f : ChartFamily G) :
    evaluateFirst C (w++z) f = evaluateFirst C w (evaluateFirst C z f) := by simp [evaluateFirst]

@[simp] theorem evaluateSecond_append (C : ChartConnection G) (w z : List (ExpandedOperator G)) (f : ChartFamily G) :
    evaluateSecond C (w++z) f = evaluateSecond C z (evaluateSecond C w f) := by simp [evaluateSecond]

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

end Novikov.PathCalculus

namespace Novikov.PathCalculus

open scoped BigOperators

variable {G : Type*} [Group G] {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

omit [CompleteSpace A] in
private theorem foldl_coefficient_bound (α : Bost.IsometricAction ℂ G A) (p : Bost.CrossedProduct α)
    (l : List G) (b : G) (a : A) :
    ‖(l.foldl (fun (b,a) g => (b*g, a * α b (p g))) (b,a)).2‖ ≤ ‖a‖ * (l.map fun g => ‖p g‖).prod := by
  induction l generalizing b a with
  | nil => simp
  | cons g l ih =>
    simp only [List.foldl_cons, List.map_cons, List.prod_cons]
    calc
      _ ≤ ‖a * α b (p g)‖ * (l.map fun g => ‖p g‖).prod := ih _ _
      _ ≤ (‖a‖ * ‖p g‖) * (l.map fun g => ‖p g‖).prod := by
        apply mul_le_mul_of_nonneg_right
        · simpa only [Bost.IsometricAction.norm_apply] using norm_mul_le a (α b (p g))
        · exact List.prod_nonneg (fun x hx => by obtain ⟨y,_,rfl⟩ := List.mem_map.mp hx; exact norm_nonneg _)
      _ = _ := by ring

omit [CompleteSpace A] in
theorem groupCoefficient_bound {m : ℕ} (α : Bost.IsometricAction ℂ G A) (p : Bost.CrossedProduct α)
    (g : Fin (m+1) → G) : ‖(groupCoefficient α p (List.ofFn g)).2‖ ≤ ∏ i, ‖p (g i)‖ := by
  unfold groupCoefficient
  rw [List.ofFn_succ]
  simp only [List.foldl_cons, one_mul, Bost.IsometricAction.one_apply]
  have h := foldl_coefficient_bound α p (List.ofFn (fun i : Fin m => g i.succ)) (g 0) (p (g 0))
  simpa [List.map_ofFn, Function.comp_def, List.prod_ofFn, Fin.prod_univ_succ] using h

omit [CompleteSpace A] in
theorem coefficientAt_bound {m : ℕ} (α : Bost.IsometricAction ℂ G A) (p : Bost.CrossedProduct α)
    (g : Fin (m+1) → G) (h : G) : ‖coefficientAt α p (List.ofFn g) h‖ ≤ ∏ i, ‖p (g i)‖ := by
  unfold coefficientAt
  split_ifs
  · exact groupCoefficient_bound α p g
  · simpa using Finset.prod_nonneg fun i _ => norm_nonneg (p (g i))

theorem summable_tuple_prod {G : Type*} (f : G → ℝ) (hf : Summable f) (hf' : 0 ≤ f) (n : ℕ) :
    Summable (fun g : Fin n → G => ∏ i, f (g i)) ∧
    (∑' g : Fin n → G, ∏ i, f (g i)) = (∑' g, f g) ^ n := by
  classical
  induction n with
  | zero =>
    constructor
    · exact Summable.of_finite
    · simp
  | succ n ih =>
    let e : G × (Fin n → G) ≃ (Fin (n+1) → G) := Fin.consEquiv (fun _ => G)
    have hs := hf.mul_of_nonneg ih.1 hf' (fun z => Finset.prod_nonneg fun i _ => hf' (z i))
    have he (q : G × (Fin n → G)) : (∏ i, f (e q i)) = f q.1 * ∏ i, f (q.2 i) := by
      simp [e, Fin.consEquiv, Fin.prod_univ_succ]
    have hs' : Summable (fun g : Fin (n+1) → G => ∏ i, f (g i)) := by
      apply e.summable_iff.mp
      exact hs.congr (fun q => (he q).symm)
    refine ⟨hs', ?_⟩
    rw [← e.tsum_eq]
    simp_rw [he]
    rw [← hf.tsum_mul_tsum ih.1 hs, ih.2, pow_succ']

omit [CompleteSpace A] in
theorem coefficient_moment {m : ℕ} (α : Bost.IsometricAction ℂ G A) (p : Bost.CrossedProduct α)
    (κ : ℝ) (len : G → ℝ) (hM : Summable fun g => Real.exp (κ * len g) * ‖p g‖) :
    Summable (fun g : Fin (m+1) → G => Real.exp (κ * ∑ i, len (g i)) * ‖(groupCoefficient α p (List.ofFn g)).2‖) ∧
    (∑' g : Fin (m+1) → G, Real.exp (κ * ∑ i, len (g i)) * ‖(groupCoefficient α p (List.ofFn g)).2‖) ≤
      (∑' g, Real.exp (κ * len g) * ‖p g‖) ^ (m+1) := by
  let f := fun g : G => Real.exp (κ * len g) * ‖p g‖
  have hf : 0 ≤ f := fun g => by positivity
  obtain ⟨hs,ht⟩ := summable_tuple_prod f hM hf (m+1)
  have hle (g : Fin (m+1) → G) : Real.exp (κ * ∑ i, len (g i)) * ‖(groupCoefficient α p (List.ofFn g)).2‖ ≤ ∏ i, f (g i) := by
    calc
      _ ≤ Real.exp (κ * ∑ i, len (g i)) * ∏ i, ‖p (g i)‖ := by gcongr; exact groupCoefficient_bound α p g
      _ = ∏ i, f (g i) := by
        simp only [f, Finset.prod_mul_distrib, ← Real.exp_sum, Finset.mul_sum]
  have hsum := Summable.of_nonneg_of_le (fun g => by positivity) hle hs
  exact ⟨hsum, (hsum.tsum_le_tsum hle hs).trans_eq ht⟩

end Novikov.PathCalculus
