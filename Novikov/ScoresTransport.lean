module

public import NovikovDefinitions.Transport

public import NovikovDefinitions.Curvature
public import Novikov.Curvature.FinalCutoff

@[expose] public section

open scoped BigOperators Matrix ContDiff
open Matrix Finset

namespace Novikov

noncomputable section

theorem scoreKernel_nonneg {G : Type*} [PseudoMetricSpace G] (r : ℝ) (x y : G) :
    0 ≤ scoreKernel r x y := by
  unfold scoreKernel
  positivity

theorem scoreKernel_le_one {G : Type*} [PseudoMetricSpace G] (r : ℝ) (x y : G) :
    scoreKernel r x y ≤ 1 := min_le_left _ _

theorem scoreKernel_symm {G : Type*} [PseudoMetricSpace G] (r : ℝ) (x y : G) :
    scoreKernel r x y = scoreKernel r y x := by
  unfold scoreKernel
  rw [dist_comm]

theorem one_sub_scoreKernel_le {G : Type*} [PseudoMetricSpace G] {r : ℝ}
    (hr : 0 < r) (x y : G) : 1 - scoreKernel r x y ≤ dist x y / r := by
  have h : 0 ≤ dist x y / r := div_nonneg dist_nonneg hr.le
  unfold scoreKernel
  have h₁ : 1 - dist x y / r ≤ (1 : ℝ) := by linarith
  have h₂ : 1 - dist x y / r ≤ max 0 (2 - dist x y / r) := by
    exact (by linarith : 1 - dist x y / r ≤ 2 - dist x y / r).trans (le_max_right _ _)
  linarith [le_min h₁ h₂]

theorem scoreKernel_eq_zero {G : Type*} [PseudoMetricSpace G] {r : ℝ}
    (hr : 0 < r) {x y : G} (h : 2*r ≤ dist x y) : scoreKernel r x y = 0 := by
  have h' : 2 ≤ dist x y / r := (le_div_iff₀ hr).2 h
  unfold scoreKernel
  rw [max_eq_left (by linarith), min_eq_right (by norm_num : (0:ℝ) ≤ 1)]

theorem scoreFOdd_monotone {f : ℝ → ℝ} (hf : Monotone f) :
    Monotone (scoreFOdd f) := by
  intro a b h
  unfold scoreFOdd
  exact sub_le_sub (hf h) (hf (neg_le_neg h))

variable {ι : Type*} [Fintype ι]

def scoreEnergy (M : Matrix ι ι ℝ) (μ : ι → ℝ) : ℝ :=
  μ ⬝ᵥ (M *ᵥ μ)

structure ScoreSolution (M : Matrix ι ι ℝ) (f : ℝ → ℝ) (μ : ι → ℝ) where
  y : ι → ℝ
  v : ι → ℝ
  eqY : ∀ i, y i = f ((M *ᵥ v) i)
  eqV : ∀ i, v i = scoreFOdd f ((M *ᵥ (μ-y)) i)

theorem monotone_product_nonneg {f : ℝ → ℝ} (hf : Monotone f) (a b : ℝ) :
    0 ≤ (f a-f b)*(a-b) := by
  rcases le_total a b with h|h
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hf h)) (sub_nonpos.mpr h)
  · exact mul_nonneg (sub_nonneg.mpr (hf h)) (sub_nonneg.mpr h)

theorem scoreSolution_unique {M : Matrix ι ι ℝ} (hM : M.IsSymm)
    {f : ℝ → ℝ} (hf : Monotone f) {μ : ι → ℝ} (a b : ScoreSolution M f μ) :
    a = b := by
  classical
  let y := a.y - b.y
  let v := a.v - b.v
  let z := M *ᵥ v
  let w := M *ᵥ (-(y))
  have hz (i : ι) : z i = (M *ᵥ a.v) i - (M *ᵥ b.v) i := by
    simp [z,v,mulVec_sub]
  have hw (i : ι) : w i = (M *ᵥ (μ-a.y)) i - (M *ᵥ (μ-b.y)) i := by
    simp [w,y,mulVec_sub,mulVec_neg]
  have h1 (i : ι) : 0 ≤ y i * z i := by
    rw [hz]
    change 0 ≤ (a.y i - b.y i) * _
    rw [a.eqY,b.eqY]
    exact monotone_product_nonneg hf _ _
  have h2 (i : ι) : 0 ≤ v i * w i := by
    rw [hw]
    change 0 ≤ (a.v i - b.v i) * _
    rw [a.eqV,b.eqV]
    exact monotone_product_nonneg (scoreFOdd_monotone hf) _ _
  have hsum : (∑ i,y i*z i) + ∑ i,v i*w i = 0 := by
    change (y ⬝ᵥ (M *ᵥ v)) + (v ⬝ᵥ (M *ᵥ (-y))) = 0
    rw [mulVec_neg, dotProduct_neg, (hM.dotProduct_mulVec_comm (x := y) (y := v))]
    ring
  have hy (i : ι) : y i*z i = 0 := by
    have hn : 0 ≤ ∑ j,v j*w j := sum_nonneg fun j _ => h2 j
    have hm := single_le_sum (f := fun j => y j*z j) (fun j _ => h1 j) (mem_univ i)
    linarith [h1 i]
  have hv (i : ι) : v i*w i = 0 := by
    have hn : 0 ≤ ∑ j,y j*z j := sum_nonneg fun j _ => h1 j
    have hm := single_le_sum (f := fun j => v j*w j) (fun j _ => h2 j) (mem_univ i)
    linarith [h2 i]
  have hey : a.y = b.y := by
    funext i
    rcases mul_eq_zero.mp (hy i) with h|h
    · exact sub_eq_zero.mp h
    · have h' : (M *ᵥ a.v) i = (M *ᵥ b.v) i := sub_eq_zero.mp ((hz i).symm.trans h)
      rw [a.eqY,b.eqY,h']
  have hev : a.v = b.v := by
    funext i
    rw [a.eqV,b.eqV,hey]
  cases a
  cases b
  congr

theorem scoreSolution_balance {M : Matrix ι ι ℝ} (hM : M.IsSymm)
    {f : ℝ → ℝ} {μ : ι → ℝ} (a : ScoreSolution M f μ) :
    (a.y ⬝ᵥ (M *ᵥ a.v)) + (a.v ⬝ᵥ (M *ᵥ (μ-a.y))) =
      μ ⬝ᵥ (M *ᵥ a.v) := by
  rw [mulVec_sub, dotProduct_sub, (hM.dotProduct_mulVec_comm (x := a.v) (y := μ)),
    (hM.dotProduct_mulVec_comm (x := a.v) (y := a.y))]
  ring

theorem scoreFunction_nonneg (η lam t : ℝ) : 0 ≤ scoreFunction η lam t := by
  exact mul_nonneg (Real.smoothTransition.nonneg _) (Real.exp_nonneg _)

theorem scoreFunction_zero {η lam t : ℝ} (hη : 0 < η) (ht : t ≤ η/2) :
    scoreFunction η lam t = 0 := by
  unfold scoreFunction scoreF scoreCutoff
  have h : 4*(t/η)-2 ≤ 0 := by
    have hh : t/η ≤ 1/2 := (div_le_iff₀ hη).2 (by linarith)
    linarith
  rw [Real.smoothTransition.zero_of_nonpos h, zero_mul]

theorem scoreFunction_exp {η lam t : ℝ} (hη : 0 < η) (ht : 3*η/4 ≤ t) :
    scoreFunction η lam t = Real.exp (lam*(t-η)) := by
  unfold scoreFunction scoreF scoreCutoff
  have h : 1 ≤ 4*(t/η)-2 := by
    have hh : 3/4 ≤ t/η := (le_div_iff₀ hη).2 (by linarith)
    linarith
  rw [Real.smoothTransition.one_of_one_le h, one_mul]

theorem scoreFunction_monotone {η lam : ℝ} (hη : 0 < η) (hlam : 0 ≤ lam) :
    Monotone (scoreFunction η lam) := by
  intro a b h
  unfold scoreFunction scoreF scoreCutoff
  apply mul_le_mul
  · apply Real.smoothTransition.monotone
    linarith [div_le_div_of_nonneg_right h hη.le]
  · exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub_right h _) hlam)
  · exact Real.exp_nonneg _
  · exact Real.smoothTransition.nonneg _

theorem scoreFunction_smooth (η lam : ℝ) : ContDiff ℝ ∞ (scoreFunction η lam) := by
  unfold scoreFunction scoreF scoreCutoff
  exact (Real.smoothTransition.contDiff.comp (by fun_prop)).mul (Real.contDiff_exp.comp (by fun_prop))

theorem scoreFOdd_abs {η lam : ℝ} (hη : 0 < η) (t : ℝ) :
    |scoreFOdd (scoreFunction η lam) t| = scoreFunction η lam |t| := by
  rcases le_total 0 t with ht|ht
  · rw [abs_of_nonneg ht, scoreFOdd, scoreFunction_zero hη (by linarith : -t ≤ η/2),
      sub_zero, abs_of_nonneg (scoreFunction_nonneg _ _ _)]
  · rw [abs_of_nonpos ht, scoreFOdd, scoreFunction_zero hη (by linarith : t ≤ η/2),
      zero_sub, abs_neg, abs_of_nonneg (scoreFunction_nonneg _ _ _)]

theorem scoreFunction_threshold_product {η lam t : ℝ} (hη : 0 < η) :
    (η/2)*scoreFunction η lam t ≤ scoreFunction η lam t * t := by
  by_cases h : t ≤ η/2
  · simp [scoreFunction_zero hη h]
  · nlinarith [mul_nonneg (scoreFunction_nonneg η lam t) (sub_nonneg.mpr (le_of_not_ge h))]

theorem scoreFOdd_threshold_product {η lam t : ℝ} (hη : 0 < η) :
    (η/2)*|scoreFOdd (scoreFunction η lam) t| ≤ scoreFOdd (scoreFunction η lam) t * t := by
  rw [scoreFOdd_abs hη]
  rcases le_total 0 t with ht|ht
  · have h := scoreFunction_threshold_product (lam := lam) (t := t) hη
    simpa [abs_of_nonneg ht, scoreFOdd, scoreFunction_zero hη (by linarith : -t ≤ η/2)] using h
  · have h := scoreFunction_threshold_product (lam := lam) (t := -t) hη
    rw [abs_of_nonpos ht, scoreFOdd, scoreFunction_zero hη (by linarith : t ≤ η/2), zero_sub]
    nlinarith

theorem scoreSolution_mass_score {M : Matrix ι ι ℝ} (hM : M.IsSymm)
    {η lam : ℝ} (hη : 0 < η) (hlam : 4 ≤ lam * η)
    {μ : ι → ℝ} (hμ : ∀ i, 0 ≤ μ i) (hmass : ∑ i, μ i = 1)
    (a : ScoreSolution M (scoreFunction η lam) μ) :
    scoreMass a.y + scoreMass a.v ≤ 4 ∧
    ∀ i, |(M *ᵥ (a.y-μ)) i| ≤ 2*η := by
  classical
  have hl : 0 < lam := by
    by_contra! h
    nlinarith [mul_nonpos_of_nonpos_of_nonneg h hη.le]
  let m := scoreMass a.y + scoreMass a.v
  let z := M *ᵥ a.v
  let w := M *ᵥ (μ-a.y)
  have hy (i : ι) : 0 ≤ a.y i := by rw [a.eqY]; exact scoreFunction_nonneg _ _ _
  have hm0 : 0 ≤ m := add_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (sum_nonneg fun _ _ => abs_nonneg _)
  have lower : η/2 * m ≤ (a.y ⬝ᵥ z) + a.v ⬝ᵥ w := by
    unfold m scoreMass dotProduct
    rw [mul_add, mul_sum, mul_sum]
    apply add_le_add
    · apply sum_le_sum
      intro i _
      rw [abs_of_nonneg (hy i),a.eqY]
      exact scoreFunction_threshold_product hη
    · apply sum_le_sum
      intro i _
      rw [a.eqV]
      exact scoreFOdd_threshold_product hη
  have hbalance : (a.y ⬝ᵥ z) + a.v ⬝ᵥ w = μ ⬝ᵥ z :=
    scoreSolution_balance hM a
  have center (i : ι) : z i ≤ η + (max 1 m - 1)/lam := by
    have hm : 0 ≤ (max 1 m - 1)/lam :=
      div_nonneg (sub_nonneg.mpr (le_max_left _ _)) hl.le
    by_cases hzi : z i ≤ η
    · linarith
    have hyi : a.y i ≤ m := by
      have hab := single_le_sum (f := fun j => |a.y j|) (fun j _ => abs_nonneg _) (mem_univ i)
      have hv0 : 0 ≤ scoreMass a.v := sum_nonneg (fun _ _ => abs_nonneg _)
      rw [abs_of_nonneg (hy i)] at hab
      exact hab.trans (le_add_of_nonneg_right hv0)
    have hex : Real.exp (lam*(z i-η)) = a.y i := by
      rw [a.eqY]
      exact (scoreFunction_exp hη (by linarith)).symm
    have hlin := Real.add_one_le_exp (lam*(z i-η))
    rw [hex] at hlin
    have hh : lam*(z i-η) ≤ max 1 m - 1 := by
      linarith [hyi.trans (le_max_right 1 m)]
    have := (le_div_iff₀ hl).2 (by simpa [mul_comm] using hh)
    linarith
  have upper : μ ⬝ᵥ z ≤ η+(max 1 m-1)/lam := by
    unfold dotProduct
    calc
      _ ≤ ∑ i, μ i*(η+(max 1 m-1)/lam) :=
        sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (center i) (hμ i)
      _ = _ := by rw [← sum_mul,hmass,one_mul]
  have hm4 : m ≤ 4 := by
    by_contra! hh
    have hlow := (lower.trans_eq hbalance).trans upper
    rw [max_eq_right (by linarith : 1 ≤ m)] at hlow
    have h := (le_div_iff₀ hl).1
      (show η/2*m-η ≤ (m-1)/lam by linarith)
    have hprod : 0 ≤ (m-4)*(lam*η-4) := mul_nonneg (by linarith) (by linarith)
    nlinarith
  refine ⟨hm4,fun i => ?_⟩
  have hn : |a.v i| ≤ m := by
    have hab := single_le_sum (f := fun j => |a.v j|) (fun j _ => abs_nonneg _) (mem_univ i)
    have hy0 : 0 ≤ scoreMass a.y := sum_nonneg (fun _ _ => abs_nonneg _)
    exact hab.trans (le_add_of_nonneg_left hy0)
  have hvi : |a.v i| ≤ 4 := hn.trans hm4
  have h : |w i| ≤ 2*η := by
    by_contra! hh
    rw [a.eqV, scoreFOdd_abs hη, scoreFunction_exp hη (by linarith : 3*η/4 ≤ |w i|)] at hvi
    have hp : 0 < lam*(|w i|-2*η) := mul_pos hl (by linarith)
    linarith [Real.add_one_le_exp (lam*(|w i|-η))]
  have he : M *ᵥ (a.y-μ) = -(w) := by simp [w,mulVec_sub]
  rwa [he, Pi.neg_apply, abs_neg]

abbrev ScorePair (ι : Type*) := (ι → ℝ) × (ι → ℝ)

def scoreResidual (M : Matrix ι ι ℝ) (f g : ℝ → ℝ) (μ : ι → ℝ)
    (a : ScorePair ι) : ScorePair ι :=
  (fun i => a.1 i - f ((M *ᵥ a.2) i),
    fun i => a.2 i - g ((M *ᵥ (μ-a.1)) i))

theorem scoreResidual_smooth (M : Matrix ι ι ℝ) {f g : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (μ : ι → ℝ) :
    ContDiff ℝ ∞ (scoreResidual M f g μ) := by
  unfold scoreResidual Matrix.mulVec dotProduct
  fun_prop

theorem scoreResidual_linear_kernel {M : Matrix ι ι ℝ} (hM : M.IsSymm)
    {D E : ι → ℝ} (hD : ∀ i, 0 ≤ D i) (hE : ∀ i, 0 ≤ E i)
    (a : ScorePair ι)
    (h1 : ∀ i, a.1 i = D i * (M *ᵥ a.2) i)
    (h2 : ∀ i, a.2 i = -(E i * (M *ᵥ a.1) i)) :
    a = 0 := by
  classical
  let x := M *ᵥ a.2
  let y := M *ᵥ a.1
  have hsum : (∑ i,D i * (x i)^2) + ∑ i,E i * (y i)^2 = 0 := by
    have hleft : ∑ i,D i*(x i)^2 = a.1 ⬝ᵥ x := by
      unfold dotProduct
      apply sum_congr rfl
      intro i _
      rw [h1]
      change D i * (x i)^2 = (D i*x i)*x i
      ring
    have hright : ∑ i,E i*(y i)^2 = -(a.2 ⬝ᵥ y) := by
      unfold dotProduct
      rw [← sum_neg_distrib]
      apply sum_congr rfl
      intro i _
      rw [h2]
      change E i*(y i)^2 = -(-(E i*y i)*y i)
      ring
    rw [hleft,hright]
    change (a.1 ⬝ᵥ M *ᵥ a.2) + -(a.2 ⬝ᵥ M *ᵥ a.1) = 0
    rw [hM.dotProduct_mulVec_comm (x := a.1) (y := a.2)]
    ring
  have hn1 (i : ι) : 0 ≤ D i * x i ^ 2 := mul_nonneg (hD i) (sq_nonneg _)
  have hn2 (i : ι) : 0 ≤ E i * y i ^ 2 := mul_nonneg (hE i) (sq_nonneg _)
  have hz1 (i : ι) : D i * x i ^ 2 = 0 := by
    have hh := single_le_sum (f := fun j => D j*x j^2) (fun j _=> hn1 j) (mem_univ i)
    have hh2 : 0 ≤ ∑ j,E j*y j^2 := sum_nonneg fun j _=> hn2 j
    linarith [hn1 i]
  have hz2 (i : ι) : E i * y i ^ 2 = 0 := by
    have hh := single_le_sum (f := fun j => E j*y j^2) (fun j _=> hn2 j) (mem_univ i)
    have hh2 : 0 ≤ ∑ j,D j*x j^2 := sum_nonneg fun j _=> hn1 j
    linarith [hn2 i]
  ext i
  · change a.1 i = 0
    rw [h1]
    change D i*x i = 0
    rcases mul_eq_zero.mp (hz1 i) with h|h
    · simp [h]
    · have h' : x i = 0 := by nlinarith
      simp [h']
  · change a.2 i = 0
    rw [h2]
    change -(E i*y i) = 0
    rcases mul_eq_zero.mp (hz2 i) with h|h
    · simp [h]
    · have h' : y i = 0 := by nlinarith
      simp [h']

theorem scoreResidual_deriv_injective {M : Matrix ι ι ℝ} (hM : M.IsSymm)
    {f g : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hmf : Monotone f) (hmg : Monotone g) (μ : ι → ℝ) (a : ScorePair ι) :
    Function.Injective (fderiv ℝ (scoreResidual M f g μ) a) := by
  classical
  let R := scoreResidual M f g μ
  let D := fderiv ℝ R a
  have hs := scoreResidual_smooth M hf hg μ
  have hd : HasFDerivAt R D a := (hs.differentiable (by simp) a).hasFDerivAt
  apply (LinearMap.ker_eq_bot.mp ?_ : Function.Injective D.toLinearMap)
  rw [LinearMap.ker_eq_bot']
  intro b hb
  have hline : HasDerivAt (fun t : ℝ => a+t • b) b 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const b).const_add a
  have hdline : HasDerivAt (fun t : ℝ => R (a + t • b)) (0 : ScorePair ι) 0 := by
    have hh := hd.comp_hasDerivAt_of_eq (0:ℝ) hline (by simp)
    change D b = 0 at hb
    rw [hb] at hh
    exact hh
  have d1 (i : ι) : HasDerivAt (fun t : ℝ => (R (a+t • b)).1 i) 0 0 := by
    exact hasDerivAt_pi.mp hdline.fst i
  have d2 (i : ι) : HasDerivAt (fun t : ℝ => (R (a+t • b)).2 i) 0 0 := by
    exact hasDerivAt_pi.mp hdline.snd i
  have la (c d : ℝ) : HasDerivAt (fun t : ℝ => c+t*d) d 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).mul_const d).const_add c
  have eq1 (i : ι) : b.1 i = deriv f ((M *ᵥ a.2) i) * (M *ᵥ b.2) i := by
    have hf' : HasDerivAt f (deriv f ((M *ᵥ a.2) i)) ((M *ᵥ a.2) i) :=
      (hf.differentiable (by simp) _).hasDerivAt
    have hcomp := hf'.comp_of_eq (0:ℝ) (la ((M *ᵥ a.2) i) ((M *ᵥ b.2) i)) (by simp)
    have hfinal := (la (a.1 i) (b.1 i)).sub hcomp
    have hsame :
        (fun t : ℝ => (R (a+t • b)).1 i) =
        (fun t : ℝ => a.1 i+t*b.1 i-f ((M *ᵥ a.2) i+t*(M *ᵥ b.2) i)) := by
      funext t
      simp [R,scoreResidual,mulVec_add,mulVec_smul,smul_eq_mul]
    have d := d1 i
    rw [hsame] at d
    have hh := d.unique hfinal
    linarith
  have eq2 (i : ι) : b.2 i = -(deriv g ((M *ᵥ (μ-a.1)) i) * (M *ᵥ b.1) i) := by
    have hg' : HasDerivAt g (deriv g ((M *ᵥ (μ-a.1)) i)) ((M *ᵥ (μ-a.1)) i) :=
      (hg.differentiable (by simp) _).hasDerivAt
    have hcomp := hg'.comp_of_eq (0:ℝ) (la ((M *ᵥ (μ-a.1)) i) (-((M *ᵥ b.1) i))) (by simp)
    have hfinal := (la (a.2 i) (b.2 i)).sub hcomp
    have hsame :
        (fun t : ℝ => (R (a+t • b)).2 i) =
        (fun t : ℝ => a.2 i+t*b.2 i-g ((M *ᵥ (μ-a.1)) i+t*(-((M *ᵥ b.1) i)))) := by
      funext t
      simp [R,scoreResidual,mulVec_add,mulVec_sub,mulVec_smul,smul_eq_mul]
      have harg : (M *ᵥ μ) i-((M *ᵥ a.1) i+t*(M *ᵥ b.1) i)=
          (M *ᵥ μ) i-(M *ᵥ a.1) i-t*(M *ᵥ b.1) i := by ring
      rw [harg,sub_eq_add_neg]
    have d := d2 i
    rw [hsame] at d
    have hh := d.unique hfinal
    linarith
  exact scoreResidual_linear_kernel hM (fun _ => hmf.deriv_nonneg)
    (fun _ => hmg.deriv_nonneg) b eq1 eq2

theorem matrix_score_upper {M : Matrix ι ι ℝ}
    (hM₀ : ∀ i j, 0 ≤ M i j) (hM₁ : ∀ i j, M i j ≤ 1) {x : ι → ℝ}
    {B : ℝ} (hB : 0 ≤ B) (hx : ∀ j, x j ≤ B) (i : ι) :
    (M *ᵥ x) i ≤ (Fintype.card ι : ℝ) * B := by
  unfold Matrix.mulVec dotProduct
  calc
    _ ≤ ∑ j, B := sum_le_sum fun j _ =>
      (mul_le_mul_of_nonneg_left (hx j) (hM₀ i j)).trans
        (by simpa using mul_le_mul_of_nonneg_right (hM₁ i j) hB)
    _ = _ := by simp [nsmul_eq_mul]

theorem matrix_score_lower {M : Matrix ι ι ℝ}
    (hM₀ : ∀ i j, 0 ≤ M i j) (hM₁ : ∀ i j, M i j ≤ 1) {x : ι → ℝ}
    {B : ℝ} (hB : 0 ≤ B) (hx : ∀ j, -B ≤ x j) (i : ι) :
    -(Fintype.card ι : ℝ) * B ≤ (M *ᵥ x) i := by
  have h := matrix_score_upper hM₀ hM₁ (x := -x) hB (by intro j; simp; linarith [hx j]) i
  rw [mulVec_neg, Pi.neg_apply] at h
  linarith

theorem scoreResidual_bounded_preimage {M : Matrix ι ι ℝ}
    (hM₀ : ∀ i j, 0 ≤ M i j) (hM₁ : ∀ i j, M i j ≤ 1)
    {f g : ℝ → ℝ} (hf₀ : ∀ t, 0 ≤ f t) (hf : Monotone f) (hg : Monotone g)
    (μ : ι → ℝ) {R : ℝ} (hR : 0 ≤ R) :
    ∃ C : ℝ, ∀ a : ScorePair ι, ‖scoreResidual M f g μ a‖ ≤ R → ‖a‖ ≤ C := by
  let N : ℝ := Fintype.card ι
  let B := R+|g (N*(‖μ‖+R))|
  let A := R+f (N*B)
  let H := R+|g (-(N*(‖μ‖+A)))|
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hA : 0 ≤ A := by dsimp [A]; exact add_nonneg hR (hf₀ _)
  have hH : 0 ≤ H := by dsimp [H]; positivity
  refine ⟨max A (max B H), fun a ha => ?_⟩
  have hm (i : ι) : |μ i| ≤ ‖μ‖ := norm_le_pi_norm μ i
  have e₁ (i : ι) : |a.1 i-f ((M *ᵥ a.2) i)| ≤ R := by
    exact (norm_le_pi_norm (scoreResidual M f g μ a).1 i).trans ((norm_fst_le _).trans ha)
  have e₂ (i : ι) : |a.2 i-g ((M *ᵥ (μ-a.1)) i)| ≤ R := by
    exact (norm_le_pi_norm (scoreResidual M f g μ a).2 i).trans ((norm_snd_le _).trans ha)
  have yl (i : ι) : -R ≤ a.1 i := by
    linarith [(abs_le.mp (e₁ i)).1,hf₀ ((M *ᵥ a.2) i)]
  have wu (i : ι) : (M *ᵥ (μ-a.1)) i ≤ N*(‖μ‖+R) := by
    apply matrix_score_upper hM₀ hM₁ (by positivity)
    intro j
    change μ j-a.1 j ≤ _
    linarith [(abs_le.mp (hm j)).2,yl j]
  have vu (i : ι) : a.2 i ≤ B := by
    dsimp [B]
    linarith [(abs_le.mp (e₂ i)).2,hg (wu i), le_abs_self (g (N*(‖μ‖+R)))]
  have yu (i : ι) : a.1 i ≤ A := by
    have hu : (M *ᵥ a.2) i ≤ N*B := matrix_score_upper hM₀ hM₁ hB vu i
    dsimp [A]
    linarith [(abs_le.mp (e₁ i)).2,hf hu]
  have wl (i : ι) : -(N*(‖μ‖+A)) ≤ (M *ᵥ (μ-a.1)) i := by
    have hh := matrix_score_lower hM₀ hM₁ (x:= μ-a.1) (B:= ‖μ‖+A) (by positivity)
      (by intro j; change -(‖μ‖+A) ≤ μ j-a.1 j; linarith [(abs_le.mp (hm j)).1,yu j]) i
    simpa [N,neg_mul] using hh
  have vl (i : ι) : -H ≤ a.2 i := by
    dsimp [H]
    linarith [(abs_le.mp (e₂ i)).1,hg (wl i), neg_abs_le (g (-(N*(‖μ‖+A))))]
  have hAy (i : ι) : |a.1 i| ≤ A := by
    apply abs_le.mpr
    exact ⟨by dsimp [A]; linarith [yl i,hf₀ (N*B)],yu i⟩
  have hBv (i : ι) : |a.2 i| ≤ max B H := abs_le.mpr
    ⟨by linarith [vl i,le_max_right B H],(vu i).trans (le_max_left _ _)⟩
  apply norm_prod_le_iff.mpr
  exact ⟨((pi_norm_le_iff_of_nonneg hA).mpr hAy).trans (le_max_left _ _),
    ((pi_norm_le_iff_of_nonneg (hB.trans (le_max_left _ _))).mpr hBv).trans (le_max_right _ _)⟩

theorem scoreResidual_surjective {M : Matrix ι ι ℝ} (hM : M.IsSymm)
    (hM₀ : ∀ i j, 0 ≤ M i j) (hM₁ : ∀ i j, M i j ≤ 1)
    {f g : ℝ → ℝ} (hf₀ : ∀ t, 0 ≤ f t) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hmf : Monotone f) (hmg : Monotone g) (μ : ι → ℝ) :
    Function.Surjective (scoreResidual M f g μ) := by
  classical
  let R := scoreResidual M f g μ
  have hs : ContDiff ℝ ∞ R := scoreResidual_smooth M hf hg μ
  have hproper : IsProperMap R := by
    apply isProperMap_iff_isCompact_preimage.mpr
    refine ⟨hs.continuous,fun K hK => ?_⟩
    obtain ⟨B,hB,hKB⟩ := hK.isBounded.exists_pos_norm_le
    obtain ⟨C,hC⟩ := scoreResidual_bounded_preimage hM₀ hM₁ hf₀ hmf hmg μ hB.le
    exact Metric.isCompact_iff_isClosed_bounded.mpr
      ⟨hK.isClosed.preimage hs.continuous,isBounded_iff_forall_norm_le.mpr
        ⟨C,fun a ha => hC a (hKB (R a) ha)⟩⟩
  have hopen : IsOpenMap R := by
    apply isOpenMap_iff_nhds_le.mpr
    intro a
    let D := fderiv ℝ R a
    have hinj : Function.Injective D := scoreResidual_deriv_injective hM hf hg hmf hmg μ a
    let e := (LinearEquiv.ofInjectiveEndo D.toLinearMap hinj).toContinuousLinearEquiv
    have he : (e : ScorePair ι →L[ℝ] ScorePair ι) = D := by
      ext b i <;> rfl
    have hder : HasStrictFDerivAt R (e : ScorePair ι →L[ℝ] ScorePair ι) a := by
      rw [he]
      exact hs.contDiffAt.hasStrictFDerivAt (by simp)
    exact hder.map_nhds_eq_of_equiv.ge
  have hclosed : IsClosed (Set.range R) := by
    simpa using hproper.isClosedMap Set.univ isClosed_univ
  have hOpen : IsOpen (Set.range R) := by
    simpa using hopen Set.univ isOpen_univ
  exact Set.range_eq_univ.mp (IsClopen.eq_univ ⟨hclosed,hOpen⟩ ⟨R 0,⟨0,rfl⟩⟩)

theorem scoreSolution_exists {M : Matrix ι ι ℝ} (hM : M.IsSymm)
    (hM₀ : ∀ i j, 0 ≤ M i j) (hM₁ : ∀ i j, M i j ≤ 1)
    {η lam : ℝ} (hη : 0 < η) (hlam : 0 ≤ lam)
    (μ : ι → ℝ) : Nonempty (ScoreSolution M (scoreFunction η lam) μ) := by
  let f := scoreFunction η lam
  let g := scoreFOdd f
  have hf : ContDiff ℝ ∞ f := scoreFunction_smooth _ _
  have hg : ContDiff ℝ ∞ g := hf.sub (hf.comp (by fun_prop))
  have hm : Monotone f := scoreFunction_monotone hη hlam
  obtain ⟨a,ha⟩ := scoreResidual_surjective hM hM₀ hM₁
    (scoreFunction_nonneg η lam) hf hg hm (scoreFOdd_monotone hm) μ 0
  refine ⟨⟨a.1,a.2,fun i => ?_,fun i => ?_⟩⟩
  · have hh := congrArg (fun p : ScorePair ι => p.1 i) ha
    exact sub_eq_zero.mp hh
  · have hh := congrArg (fun p : ScorePair ι => p.2 i) ha
    exact sub_eq_zero.mp hh

def scoreSolutionMap {M : Matrix ι ι ℝ} (hM : M.IsSymm)
    (hM₀ : ∀ i j, 0 ≤ M i j) (hM₁ : ∀ i j, M i j ≤ 1)
    {η lam : ℝ} (hη : 0 < η) (hlam : 0 ≤ lam) (μ : ι → ℝ) :
    ScoreSolution M (scoreFunction η lam) μ :=
  Classical.choice (scoreSolution_exists hM hM₀ hM₁ hη hlam μ)

def scoreMap {M : Matrix ι ι ℝ} (hM : M.IsSymm)
    (hM₀ : ∀ i j, 0 ≤ M i j) (hM₁ : ∀ i j, M i j ≤ 1)
    {η lam : ℝ} (hη : 0 < η) (hlam : 0 ≤ lam) (μ : ι → ℝ) : ι → ℝ :=
  (scoreSolutionMap hM hM₀ hM₁ hη hlam μ).y

def scoreAugmented (M : Matrix ι ι ℝ) (f g : ℝ → ℝ)
    (p : (ι → ℝ) × ScorePair ι) : (ι → ℝ) × ScorePair ι :=
  (p.1,scoreResidual M f g p.1 p.2)

theorem scoreAugmented_smooth (M : Matrix ι ι ℝ) {f g : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (scoreAugmented M f g) := by
  unfold scoreAugmented scoreResidual Matrix.mulVec dotProduct
  fun_prop

theorem scoreAugmented_deriv_injective {M : Matrix ι ι ℝ} (hM : M.IsSymm)
    {f g : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hmf : Monotone f) (hmg : Monotone g) (a : (ι → ℝ) × ScorePair ι) :
    Function.Injective (fderiv ℝ (scoreAugmented M f g) a) := by
  let R := scoreAugmented M f g
  let D := fderiv ℝ R a
  have hs := scoreAugmented_smooth M hf hg
  have hd : HasFDerivAt R D a := (hs.differentiable (by simp) a).hasFDerivAt
  apply (LinearMap.ker_eq_bot.mp ?_ : Function.Injective D.toLinearMap)
  rw [LinearMap.ker_eq_bot']
  intro b hb
  change D b = 0 at hb
  have hline : HasDerivAt (fun t : ℝ => a+t • b) b 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const b).const_add a
  have hdline : HasDerivAt (fun t : ℝ => R (a + t • b)) 0 0 := by
    have hh := hd.comp_hasDerivAt_of_eq (0:ℝ) hline (by simp)
    rw [hb] at hh
    exact hh
  have h1 : b.1 = 0 := by
    have hh := hdline.fst
    change HasDerivAt (fun t : ℝ => a.1+t • b.1) 0 0 at hh
    exact (hh.unique hline.fst).symm
  have h2 : b.2 = 0 := by
    let r := scoreResidual M f g a.1
    have hR := scoreResidual_smooth M hf hg a.1
    have hder : HasFDerivAt r (fderiv ℝ r a.2) a.2 :=
      (hR.differentiable (by simp) a.2).hasFDerivAt
    have hl : HasDerivAt (fun t : ℝ => a.2+t • b.2) b.2 0 := hline.snd
    have hcomp := hder.comp_hasDerivAt_of_eq (0:ℝ) hl (by simp)
    have hh := hdline.snd
    have hh' : HasDerivAt (fun t : ℝ => r (a.2+t • b.2)) 0 0 := by
      have heq : (fun t : ℝ => (R (a+t • b)).2) = (fun t : ℝ => r (a.2+t • b.2)) := by
        funext t
        simp [R,r,scoreAugmented,h1]
      rw [heq] at hh
      exact hh
    have hzero : fderiv ℝ r a.2 b.2 = 0 := (hh'.unique hcomp).symm
    exact scoreResidual_deriv_injective hM hf hg hmf hmg a.1 a.2 (hzero.trans (map_zero _).symm)
  exact Prod.ext h1 h2

theorem scoreSolutionMap_smooth {M : Matrix ι ι ℝ} (hM : M.IsSymm)
    (hM₀ : ∀ i j, 0 ≤ M i j) (hM₁ : ∀ i j, M i j ≤ 1)
    {η lam : ℝ} (hη : 0 < η) (hlam : 0 ≤ lam) :
    ContDiff ℝ ∞ (fun μ : ι → ℝ =>
      let a := scoreSolutionMap hM hM₀ hM₁ hη hlam μ
      (a.y,a.v)) := by
  let f := scoreFunction η lam
  let g := scoreFOdd f
  let A := scoreAugmented M f g
  let B := fun μ : ι → ℝ =>
    let a := scoreSolutionMap hM hM₀ hM₁ hη hlam μ
    (μ,(a.y,a.v))
  have hf : ContDiff ℝ ∞ f := scoreFunction_smooth _ _
  have hg : ContDiff ℝ ∞ g := hf.sub (hf.comp (by fun_prop))
  have hm : Monotone f := scoreFunction_monotone hη hlam
  have hmg := scoreFOdd_monotone hm
  have hs := scoreAugmented_smooth M hf hg
  have hzero (μ : ι → ℝ) : A (B μ) = (μ,0) := by
    ext i
    · rfl
    · simp [A,B,scoreAugmented,scoreResidual,ScoreSolution.eqY,f]
    · simp [A,B,scoreAugmented,scoreResidual,ScoreSolution.eqV,g,f]
  have huni (μ : ι → ℝ) (p : (ι → ℝ) × ScorePair ι) (hp : A p = (μ,0)) :
      p = B μ := by
    have hμ : p.1 = μ := congrArg Prod.fst hp
    let q : ScoreSolution M f μ :=
      ⟨p.2.1,p.2.2,
        fun i => sub_eq_zero.mp (congrArg (fun a : (ι → ℝ) × ScorePair ι => a.2.1 i) hp),
        fun i => by
          have hp' := sub_eq_zero.mp (congrArg (fun a : (ι → ℝ) × ScorePair ι => a.2.2 i) hp)
          change p.2.2 i = g ((M *ᵥ (μ-p.2.1)) i)
          change p.2.2 i = g ((M *ᵥ (p.1-p.2.1)) i) at hp'
          rwa [hμ] at hp'⟩
    have hEq := scoreSolution_unique hM hm q (scoreSolutionMap hM hM₀ hM₁ hη hlam μ)
    apply Prod.ext hμ
    exact Prod.ext (congrArg ScoreSolution.y hEq) (congrArg ScoreSolution.v hEq)
  have hB : ContDiff ℝ ∞ B := by
    rw [contDiff_iff_contDiffAt]
    intro μ
    let a := B μ
    let D := fderiv ℝ A a
    have hInj : Function.Injective D :=
      scoreAugmented_deriv_injective hM hf hg hm hmg a
    let e := (LinearEquiv.ofInjectiveEndo D.toLinearMap hInj).toContinuousLinearEquiv
    have he : (e : ((ι → ℝ) × ScorePair ι) →L[ℝ] ((ι → ℝ) × ScorePair ι)) = D := by
      ext b i <;> rfl
    have hder : HasFDerivAt A (e : _ →L[ℝ] _) a := by
      rw [he]
      exact (hs.differentiable (by simp) a).hasFDerivAt
    have hS : ContDiffAt ℝ ∞ A a := hs.contDiffAt
    let inv := hS.localInverse hder (by simp)
    have hinv : ContDiffAt ℝ ∞ inv (μ,0) := by
      have h := hS.to_localInverse hder (by simp)
      rwa [hzero μ] at h
    have hre : ∀ᶠ p in nhds (μ,0), A (inv p) = p := by
      have hh := (hS.hasStrictFDerivAt' hder (by simp)).eventually_right_inverse
      rwa [hzero μ] at hh
    have hv : ContDiffAt ℝ ∞ (fun t : ι → ℝ => (t,(0 : ScorePair ι))) μ := by fun_prop
    have hcv : ContDiffAt ℝ ∞ (fun t : ι → ℝ => inv (t,0)) μ := hinv.comp μ hv
    apply hcv.congr_of_eventuallyEq
    have hevent := (hv.continuousAt.tendsto.eventually hre)
    filter_upwards [hevent] with t ht
    exact (huni t (inv (t,0)) ht).symm
  change ContDiff ℝ ∞ (fun μ => (B μ).2)
  exact hB.snd

theorem scoreMap_smooth {M : Matrix ι ι ℝ} (hM : M.IsSymm)
    (hM₀ : ∀ i j, 0 ≤ M i j) (hM₁ : ∀ i j, M i j ≤ 1)
    {η lam : ℝ} (hη : 0 < η) (hlam : 0 ≤ lam) :
    ContDiff ℝ ∞ (scoreMap hM hM₀ hM₁ hη hlam) :=
  (scoreSolutionMap_smooth hM hM₀ hM₁ hη hlam).fst

theorem scoreWeightedSquare_nonneg {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (x : ι → ℝ) :
    0 ≤ scoreWeightedSquare w x := sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (hw i)

theorem scoreWeightedSquare_eq {w x z : ι → ℝ} (h : ∀ i, x i = w i*z i) :
    scoreWeightedSquare w x = x ⬝ᵥ z := by
  unfold scoreWeightedSquare dotProduct
  apply sum_congr rfl
  intro i _
  by_cases hi : w i = 0
  · simp [h i,hi]
  · rw [h i]
    field_simp

theorem scoreMass_sq_le {w x : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hx : ∀ i, w i = 0 → x i = 0) :
    (scoreMass x)^2 ≤ (∑ i,w i)*scoreWeightedSquare w x := by
  apply sum_sq_le_sum_mul_sum_of_sq_le_mul univ
    (fun i _ => hw i) (fun i _ => div_nonneg (sq_nonneg _) (hw i))
  intro i _
  by_cases h : w i = 0
  · simp [h,hx i h]
  · rw [sq_abs]
    rw [mul_div_cancel₀ _ h]

theorem abs_dotProduct_le_mass_mul_norm (x z : ι → ℝ) :
    |x ⬝ᵥ z| ≤ scoreMass x * ‖z‖ := by
  unfold dotProduct scoreMass
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [sum_mul]
  apply sum_le_sum
  intro i _
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (norm_le_pi_norm z i) (abs_nonneg _)

theorem scoreLinearized_energy {M : Matrix ι ι ℝ} (hM : M.IsSymm)
    {D E a b h : ι → ℝ} (_hD : ∀ i, 0 ≤ D i) (_hE : ∀ i, 0 ≤ E i)
    (ha : ∀ i, a i = D i*(M *ᵥ b) i)
    (hb : ∀ i, b i = E i*(M *ᵥ (h-a)) i) :
    scoreWeightedSquare D a + scoreWeightedSquare E b = b ⬝ᵥ (M *ᵥ h) := by
  rw [scoreWeightedSquare_eq ha,scoreWeightedSquare_eq hb,mulVec_sub,dotProduct_sub,
    hM.dotProduct_mulVec_comm (x:=a) (y:=b)]
  ring

theorem scoreLinearized_bound {M : Matrix ι ι ℝ} (hM : M.IsSymm)
    {D E a b h : ι → ℝ} (hD : ∀ i, 0 ≤ D i) (hE : ∀ i, 0 ≤ E i)
    (ha : ∀ i, a i = D i*(M *ᵥ b) i)
    (hb : ∀ i, b i = E i*(M *ᵥ (h-a)) i) :
    scoreWeightedSquare D a ≤ (∑ i,E i) * ‖M *ᵥ h‖^2 := by
  let U := scoreWeightedSquare D a
  let V := scoreWeightedSquare E b
  let S := ∑ i,E i
  let N := ‖M *ᵥ h‖
  let m := scoreMass b
  have hU : 0 ≤ U := scoreWeightedSquare_nonneg hD a
  have hV : 0 ≤ V := scoreWeightedSquare_nonneg hE b
  have hS : 0 ≤ S := sum_nonneg fun i _ => hE i
  have hm : 0 ≤ m := sum_nonneg fun i _ => abs_nonneg _
  have hN : 0 ≤ N := norm_nonneg _
  have hbal : U+V = b ⬝ᵥ (M *ᵥ h) := scoreLinearized_energy hM hD hE ha hb
  have hVbound : U+V ≤ m*N := hbal.le.trans ((le_abs_self _).trans (abs_dotProduct_le_mass_mul_norm _ _))
  have hC : m^2 ≤ S*V := scoreMass_sq_le hE fun i hi => by simp [hb i,hi]
  have hmBound : m ≤ S*N := by
    by_cases h : m = 0
    · rw [h]
      exact mul_nonneg hS hN
    · have h' : 0 < m := lt_of_le_of_ne hm (Ne.symm h)
      apply (le_of_mul_le_mul_left ?_ h')
      calc
        m*m = m^2 := by ring
        _ ≤ S*V := hC
        _ ≤ S*(m*N) := mul_le_mul_of_nonneg_left (by linarith) hS
        _ = m*(S*N) := by ring
  calc
    _ ≤ m*N := by change U ≤ _; linarith
    _ ≤ S*N*N := mul_le_mul_of_nonneg_right hmBound hN
    _ = _ := by unfold S N; ring

theorem scoreLinearized_weighted_bound {M : Matrix ι ι ℝ} (hM : M.IsSymm)
    {D E a b h : ι → ℝ} (hD : ∀ i, 0 ≤ D i) (hE : ∀ i, 0 ≤ E i)
    (ha : ∀ i, a i = D i*(M *ᵥ b) i)
    (hb : ∀ i, b i = E i*(M *ᵥ (h-a)) i)
    {lam C : ℝ} (hl : 0 < lam) (hC : 0 ≤ C)
    (htrace : ∑ i,E i ≤ C*lam) :
    Real.sqrt (scoreWeightedSquare (fun i => D i/lam) a) ≤
      Real.sqrt C * lam * ‖M *ᵥ h‖ := by
  have hbnd := scoreLinearized_bound hM hD hE ha hb
  have heq : scoreWeightedSquare (fun i => D i/lam) a =
      lam * scoreWeightedSquare D a := by
    unfold scoreWeightedSquare
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    by_cases hi : D i = 0
    · simp [hi]
    · field_simp
  rw [heq]
  apply (Real.sqrt_le_left (by positivity)).mpr
  calc
    lam * scoreWeightedSquare D a ≤ lam*((∑ i,E i)*‖M *ᵥ h‖^2) :=
      mul_le_mul_of_nonneg_left hbnd hl.le
    _ ≤ lam*(C*lam*‖M *ᵥ h‖^2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right htrace (sq_nonneg _)) hl.le
    _ = (Real.sqrt C * lam * ‖M *ᵥ h‖)^2 := by
      rw [mul_pow,mul_pow,Real.sq_sqrt hC]
      ring

theorem scoreQuadratic_approximation {M : Matrix ι ι ℝ} (hM : M.IsSymm)
    {η : ℝ} (_hη : 0 ≤ η) {y y' μ μ' : ι → ℝ}
    (hm : scoreMass y ≤ 4) (hm' : scoreMass μ' ≤ 1)
    (hy : ‖M *ᵥ (y-μ)‖ ≤ 2*η) (hy' : ‖M *ᵥ (y'-μ')‖ ≤ 2*η) :
    |(y ⬝ᵥ (M *ᵥ y')) - μ ⬝ᵥ (M *ᵥ μ')| ≤ 10*η := by
  have heq : (y ⬝ᵥ (M *ᵥ y')) - μ ⬝ᵥ (M *ᵥ μ') =
      y ⬝ᵥ (M *ᵥ (y'-μ')) + μ' ⬝ᵥ (M *ᵥ (y-μ)) := by
    rw [mulVec_sub,mulVec_sub,dotProduct_sub,dotProduct_sub,
      hM.dotProduct_mulVec_comm (x:=μ') (y:=y),hM.dotProduct_mulVec_comm (x:=μ') (y:=μ)]
    ring
  rw [heq]
  have h1 := abs_dotProduct_le_mass_mul_norm y (M *ᵥ (y'-μ'))
  have h2 := abs_dotProduct_le_mass_mul_norm μ' (M *ᵥ (y-μ))
  have hh1 : scoreMass y * ‖M *ᵥ (y'-μ')‖ ≤ 4*(2*η) :=
    mul_le_mul hm hy' (norm_nonneg _) (by norm_num)
  have hh2 : scoreMass μ' * ‖M *ᵥ (y-μ)‖ ≤ 1*(2*η) :=
    mul_le_mul hm' hy (norm_nonneg _) (by norm_num)
  linarith [(abs_add_le _ _ : |y ⬝ᵥ M *ᵥ (y'-μ') + μ' ⬝ᵥ M *ᵥ (y-μ)| ≤ _),h1,h2,hh1,hh2]

def scorePairMap {M : Matrix ι ι ℝ} (hM : M.IsSymm)
    (hM₀ : ∀ i j, 0 ≤ M i j) (hM₁ : ∀ i j, M i j ≤ 1)
    {η lam : ℝ} (hη : 0 < η) (hlam : 0 ≤ lam) (μ : ι → ℝ) : ScorePair ι :=
  let a := scoreSolutionMap hM hM₀ hM₁ hη hlam μ
  (a.y,a.v)

theorem scorePairMap_linearized {M : Matrix ι ι ℝ} (hM : M.IsSymm)
    (hM₀ : ∀ i j, 0 ≤ M i j) (hM₁ : ∀ i j, M i j ≤ 1)
    {η lam : ℝ} (hη : 0 < η) (hlam : 0 ≤ lam) (μ h : ι → ℝ) :
    let a := scorePairMap hM hM₀ hM₁ hη hlam μ
    let u := fderiv ℝ (scorePairMap hM hM₀ hM₁ hη hlam) μ h
    (∀ i, u.1 i = deriv (scoreFunction η lam) ((M *ᵥ a.2) i) * (M *ᵥ u.2) i) ∧
    (∀ i, u.2 i = deriv (scoreFOdd (scoreFunction η lam)) ((M *ᵥ (μ-a.1)) i) *
      (M *ᵥ (h-u.1)) i) := by
  classical
  let S := scorePairMap hM hM₀ hM₁ hη hlam
  let f := scoreFunction η lam
  let g := scoreFOdd f
  let a := S μ
  let u := fderiv ℝ S μ h
  change (∀ i, u.1 i = deriv f ((M *ᵥ a.2) i) * (M *ᵥ u.2) i) ∧
    (∀ i, u.2 i = deriv g ((M *ᵥ (μ-a.1)) i) * (M *ᵥ (h-u.1)) i)
  have hs : ContDiff ℝ ∞ S := scoreSolutionMap_smooth hM hM₀ hM₁ hη hlam
  have hd : HasFDerivAt S (fderiv ℝ S μ) μ := (hs.differentiable (by simp) μ).hasFDerivAt
  have hl : HasDerivAt (fun t : ℝ => μ+t • h) h 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const h).const_add μ
  have hsu : HasDerivAt (fun t : ℝ => S (μ+t • h)) u 0 :=
    hd.comp_hasDerivAt_of_eq (0:ℝ) hl (by simp)
  let A := M.mulVecLin.toContinuousLinearMap
  have hA : HasDerivAt (fun t : ℝ => A (S (μ+t • h)).2) (A u.2) 0 :=
    A.hasFDerivAt.comp_hasDerivAt (0:ℝ) hsu.snd
  have hB : HasDerivAt (fun t : ℝ => A ((μ+t • h)-(S (μ+t • h)).1)) (A (h-u.1)) 0 :=
    A.hasFDerivAt.comp_hasDerivAt (0:ℝ) (hl.sub hsu.fst)
  have hf : ContDiff ℝ ∞ f := scoreFunction_smooth _ _
  have hg : ContDiff ℝ ∞ g := hf.sub (hf.comp (by fun_prop))
  constructor
  · intro i
    have hh : HasDerivAt (fun t : ℝ => (S (μ+t • h)).1 i) (u.1 i) 0 :=
      hasDerivAt_pi.mp hsu.fst i
    have hfa : HasDerivAt f (deriv f ((M *ᵥ a.2) i)) ((M *ᵥ a.2) i) :=
      (hf.differentiable (by simp) _).hasDerivAt
    have hc := hfa.comp_of_eq (0:ℝ) (hasDerivAt_pi.mp hA i) (by simp [A,a])
    have heq : (fun t : ℝ => (S (μ+t • h)).1 i) =
        (fun t : ℝ => f (A (S (μ+t • h)).2 i)) := by
      funext t
      exact (scoreSolutionMap hM hM₀ hM₁ hη hlam (μ+t • h)).eqY i
    rw [heq] at hh
    exact hh.unique hc
  · intro i
    have hh : HasDerivAt (fun t : ℝ => (S (μ+t • h)).2 i) (u.2 i) 0 :=
      hasDerivAt_pi.mp hsu.snd i
    have hga : HasDerivAt g (deriv g ((M *ᵥ (μ-a.1)) i)) ((M *ᵥ (μ-a.1)) i) :=
      (hg.differentiable (by simp) _).hasDerivAt
    have hc := hga.comp_of_eq (0:ℝ) (hasDerivAt_pi.mp hB i) (by simp [A,a])
    have heq : (fun t : ℝ => (S (μ+t • h)).2 i) =
        (fun t : ℝ => g (A ((μ+t • h)-(S (μ+t • h)).1) i)) := by
      funext t
      exact (scoreSolutionMap hM hM₀ hM₁ hη hlam (μ+t • h)).eqV i
    rw [heq] at hh
    exact hh.unique hc

theorem scoreCutoff_smooth : ContDiff ℝ ∞ scoreCutoff :=
  Real.smoothTransition.contDiff.comp (by fun_prop)

theorem scoreCutoff_deriv_zero {t : ℝ} (ht : t < 1/2 ∨ 3/4 < t) :
    deriv scoreCutoff t = 0 := by
  rcases ht with ht|ht
  · have he : scoreCutoff =ᶠ[nhds t] (fun _ => (0:ℝ)) := by
      filter_upwards [gt_mem_nhds ht] with x hx
      exact Real.smoothTransition.zero_of_nonpos (by linarith : 4*x-2 ≤ 0)
    rw [he.deriv_eq,deriv_const]
  · have he : scoreCutoff =ᶠ[nhds t] (fun _ => (1:ℝ)) := by
      filter_upwards [lt_mem_nhds ht] with x hx
      exact Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 4*x-2)
    rw [he.deriv_eq,deriv_const]

theorem scoreCutoff_deriv_bounded : ∃ K : ℝ, 0 ≤ K ∧ ∀ t, deriv scoreCutoff t ≤ K := by
  have hcd : Continuous (deriv scoreCutoff) :=
    scoreCutoff_smooth.continuous_deriv (by simp)
  have hh := (isCompact_Icc : IsCompact (Set.Icc (1/2:ℝ) (3/4))).image hcd
  obtain ⟨K,hK,hbound⟩ := hh.isBounded.exists_pos_norm_le
  refine ⟨K,hK.le,fun t => ?_⟩
  by_cases ht : t ∈ Set.Icc (1/2:ℝ) (3/4)
  · exact (le_abs_self _).trans (hbound _ ⟨t,ht,rfl⟩)
  · have h : t < 1/2 ∨ 3/4 < t := by
      change ¬ (1/2 ≤ t ∧ t ≤ 3/4) at ht
      by_cases hh : 1/2 ≤ t
      · exact Or.inr (lt_of_not_ge (fun hk => ht ⟨hh,hk⟩))
      · exact Or.inl (lt_of_not_ge hh)
    rw [scoreCutoff_deriv_zero h]
    exact hK.le

theorem scoreFunction_deriv {η lam t : ℝ} :
    deriv (scoreFunction η lam) t =
      deriv scoreCutoff (t/η)/η * Real.exp (lam*(t-η)) + lam*scoreFunction η lam t := by
  have hχ : HasDerivAt scoreCutoff (deriv scoreCutoff (t/η)) (t/η) :=
    (scoreCutoff_smooth.differentiable (by simp) _).hasDerivAt
  have hd := hχ.comp t ((hasDerivAt_id' t).div_const η)
  have hex : HasDerivAt (fun x : ℝ => Real.exp (lam*(x-η)))
      (Real.exp (lam*(t-η))*lam) t := by
    simpa [Function.comp_def] using (Real.hasDerivAt_exp (lam*(t-η))).comp t
      (((hasDerivAt_id' t).sub_const η).const_mul lam)
  have hprod := hd.mul hex
  change HasDerivAt (scoreFunction η lam) _ t at hprod
  rw [hprod.deriv]
  unfold scoreFunction scoreF
  simp
  ring

theorem scoreFOdd_deriv {η lam t : ℝ} :
    deriv (scoreFOdd (scoreFunction η lam)) t =
      deriv (scoreFunction η lam) t + deriv (scoreFunction η lam) (-t) := by
  let f := scoreFunction η lam
  have hf := (scoreFunction_smooth η lam).differentiable (by simp)
  have h1 : HasDerivAt f (deriv f t) t := (hf t).hasDerivAt
  have h2 : HasDerivAt f (deriv f (-t)) (-t) := (hf (-t)).hasDerivAt
  have h := h1.sub (h2.comp t (hasDerivAt_id' t).neg)
  change HasDerivAt (scoreFOdd f) _ t at h
  rw [h.deriv]
  ring

theorem scoreFunction_deriv_bound {η lam K : ℝ} (hη : 0 < η) (hl : 0 ≤ lam)
    (hK : 0 ≤ K) (hKbound : ∀ x, deriv scoreCutoff x ≤ K) (t : ℝ) :
    deriv (scoreFunction η lam) t ≤ lam*scoreFunction η lam t +
      (2*K/η^2)* |t| *Real.exp (-(lam*η/4)) := by
  rw [scoreFunction_deriv]
  have hcoeff : 0 ≤ 2*K/η^2 := by positivity
  by_cases ht : t/η ∈ Set.Icc (1/2:ℝ) (3/4)
  · have ht₁ : η/2 ≤ t := by
      linarith [(le_div_iff₀ hη).mp ht.1]
    have ht₂ : t ≤ 3*η/4 := by
      linarith [(div_le_iff₀ hη).mp ht.2]
    have hscale : deriv scoreCutoff (t/η)/η ≤ (2*K/η^2)*|t| := by
      have h1 := div_le_div_of_nonneg_right (hKbound (t/η)) hη.le
      have h2 : K/η ≤ (2*K/η^2)*|t| := by
        rw [abs_of_nonneg (by linarith : 0 ≤ t)]
        field_simp
        nlinarith [mul_nonneg hK (sub_nonneg.mpr ht₁)]
      exact h1.trans h2
    have hexp : Real.exp (lam*(t-η)) ≤ Real.exp (-(lam*η/4)) := by
      apply Real.exp_le_exp.mpr
      nlinarith [mul_nonneg hl (sub_nonneg.mpr ht₂)]
    have hh := mul_le_mul hscale hexp (Real.exp_nonneg _) (mul_nonneg hcoeff (abs_nonneg _))
    linarith
  · have hh : t/η < 1/2 ∨ 3/4 < t/η := by
      change ¬ (1/2 ≤ t/η ∧ t/η ≤ 3/4) at ht
      by_cases hh : 1/2 ≤ t/η
      · exact Or.inr (lt_of_not_ge (fun hk => ht ⟨hh,hk⟩))
      · exact Or.inl (lt_of_not_ge hh)
    rw [scoreCutoff_deriv_zero hh]
    simp only [zero_div,zero_mul,zero_add]
    exact le_add_of_nonneg_right (by positivity)

theorem scoreFOdd_mass {η lam : ℝ} (hη : 0 < η) (t : ℝ) :
    scoreFunction η lam t + scoreFunction η lam (-t) =
      |scoreFOdd (scoreFunction η lam) t| := by
  rcases le_total 0 t with ht|ht
  · rw [scoreFOdd,scoreFunction_zero hη (by linarith : -t ≤ η/2)]
    simp [abs_of_nonneg (scoreFunction_nonneg η lam t)]
  · rw [scoreFOdd,scoreFunction_zero hη (by linarith : t ≤ η/2)]
    simp [abs_of_nonneg (scoreFunction_nonneg η lam (-t))]

theorem matrix_score_mass {M : Matrix ι ι ℝ} (hM₀ : ∀ i j, 0 ≤ M i j)
    {B : ℝ} (hb : ∀ j, ∑ i, M i j ≤ B) (x : ι → ℝ) :
    scoreMass (M *ᵥ x) ≤ B*scoreMass x := by
  unfold scoreMass Matrix.mulVec dotProduct
  calc
    _ ≤ ∑ i, ∑ j, M i j * |x j| := by
      apply sum_le_sum
      intro i _
      refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
      simp_rw [abs_mul,abs_of_nonneg (hM₀ i _)]
    _ = ∑ j,(∑ i,M i j)*|x j| := by
      rw [sum_comm]
      simp_rw [sum_mul]
    _ ≤ _ := by
      rw [mul_sum]
      exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hb j) (abs_nonneg _)

theorem score_trace_bound {M : Matrix ι ι ℝ} (hM : M.IsSymm) (hM₀ : ∀ i j, 0 ≤ M i j)
    {B K η lam : ℝ} (hB : 0 ≤ B) (hrow : ∀ j, ∑ i,M i j ≤ B)
    (hK : 0 ≤ K) (hKbound : ∀ t, deriv scoreCutoff t ≤ K)
    (hη : 0 < η) (hl : 4 ≤ lam*η)
    {μ : ι → ℝ} (hμ : ∀ i, 0 ≤ μ i) (hmass : ∑ i,μ i = 1)
    (a : ScoreSolution M (scoreFunction η lam) μ) :
    (∑ i,deriv (scoreFunction η lam) ((M *ᵥ a.v) i)) +
      ∑ i,deriv (scoreFOdd (scoreFunction η lam)) ((M *ᵥ (μ-a.y)) i) ≤
        4*lam + (20*K*B/η^2)*Real.exp (-(lam*η/4)) := by
  have hlam : 0 ≤ lam := by
    by_contra! hh
    nlinarith [mul_nonpos_of_nonpos_of_nonneg hh.le hη.le]
  let z := M *ᵥ a.v
  let w := M *ᵥ (μ-a.y)
  let c := (2*K/η^2)*Real.exp (-(lam*η/4))
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hm := (scoreSolution_mass_score hM hη hl hμ hmass a).1
  have hmuMass : scoreMass μ = 1 := by
    unfold scoreMass
    simp_rw [abs_of_nonneg (hμ _)]
    exact hmass
  have hyMass : scoreMass a.y = ∑ i,a.y i := by
    unfold scoreMass
    apply sum_congr rfl
    intro i _
    rw [abs_of_nonneg]
    rw [a.eqY]
    exact scoreFunction_nonneg _ _ _
  have hz := matrix_score_mass hM₀ hrow a.v
  have hw := matrix_score_mass hM₀ hrow (μ-a.y)
  have hsub : scoreMass (μ-a.y) ≤ scoreMass μ+scoreMass a.y := by
    unfold scoreMass
    rw [← sum_add_distrib]
    exact sum_le_sum fun i _ => abs_sub _ _
  have hs : scoreMass z+2*scoreMass w ≤ 10*B := by
    have hv : 0 ≤ scoreMass a.v := sum_nonneg fun _ _ => abs_nonneg _
    have hh : scoreMass a.v+2*(1+scoreMass a.y) ≤ 10 := by linarith
    have hhw : scoreMass w ≤ B*(1+scoreMass a.y) := by
      have := hw.trans (mul_le_mul_of_nonneg_left hsub hB)
      rwa [hmuMass] at this
    have hz' : scoreMass z ≤ B*scoreMass a.v := hz
    nlinarith [mul_le_mul_of_nonneg_left hh hB]
  have h₁ : (∑ i,deriv (scoreFunction η lam) (z i)) ≤
      lam*scoreMass a.y+c*scoreMass z := by
    rw [hyMass]
    unfold scoreMass
    rw [mul_sum,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro i _
    have hh := scoreFunction_deriv_bound hη hlam hK hKbound (z i)
    rw [a.eqY]
    dsimp [c,z] at *
    linarith
  have h₂ : (∑ i,deriv (scoreFOdd (scoreFunction η lam)) (w i)) ≤
      lam*scoreMass a.v+2*c*scoreMass w := by
    unfold scoreMass
    rw [mul_sum,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro i _
    rw [scoreFOdd_deriv,a.eqV,← scoreFOdd_mass hη]
    have hh := scoreFunction_deriv_bound hη hlam hK hKbound (w i)
    have hh' := scoreFunction_deriv_bound hη hlam hK hKbound (-w i)
    rw [abs_neg] at hh'
    dsimp [c,w] at *
    linarith
  change (∑ i,deriv (scoreFunction η lam) (z i)) +
    ∑ i,deriv (scoreFOdd (scoreFunction η lam)) (w i) ≤ _
  have hfinal := mul_le_mul_of_nonneg_left hs hc
  have hh := mul_le_mul_of_nonneg_left hm hlam
  have hh' : c*(10*B) = (20*K*B/η^2)*Real.exp (-(lam*η/4)) := by
    dsimp [c]
    ring
  rw [hh'] at hfinal
  nlinarith

theorem scoreCG_ge_four (c : ℝ) : 4≤ scoreCG c := by
  unfold scoreCG
  linarith [le_max_left 0 c,(Classical.choose_spec scoreCutoff_deriv_bounded).1]

theorem scoreLambda_trace_fixed {c : ℝ} :
    ∀ (ι : Type*) [Fintype ι] {r η : ℝ}, 1 ≤ r → 0 < η → η ≤ 1/1000 →
      ∀ {M : Matrix ι ι ℝ}, M.IsSymm → (∀ i j,0 ≤ M i j) →
      (∀ j, ∑ i,M i j ≤ Real.exp (c*r)) →
      ∀ {μ : ι → ℝ}, (∀ i,0 ≤ μ i) → (∑ i,μ i = 1) →
      ∀ a : ScoreSolution M (scoreFunction η (scoreLambda (scoreCG c) r η)) μ,
      4 ≤ scoreLambda (scoreCG c) r η*η ∧
      (∑ i,deriv (scoreFunction η (scoreLambda (scoreCG c) r η)) ((M *ᵥ a.v) i)) +
        ∑ i,deriv (scoreFOdd (scoreFunction η (scoreLambda (scoreCG c) r η))) ((M *ᵥ (μ-a.y)) i)
          ≤ 5*scoreLambda (scoreCG c) r η := by
  let K := Classical.choose scoreCutoff_deriv_bounded
  have hK : 0≤K := (Classical.choose_spec scoreCutoff_deriv_bounded).1
  have hKb : ∀ t,deriv scoreCutoff t≤K := (Classical.choose_spec scoreCutoff_deriv_bounded).2
  let A := max 0 c + 2 + 20*K + 1
  let CG := 4*A
  have hA : 1 ≤ A := by dsimp [A]; linarith [le_max_left 0 c]
  intro ι _ r η hr hη hηmax M hM hM₀ hrow μ hμ hm a
  let lam := scoreLambda CG r η
  let l := Real.log (1/η)
  have hη1 : η ≤ 1 := by linarith
  have hl : 0 ≤ l := Real.log_nonneg ((le_div_iff₀ hη).2 (by linarith))
  have heq : lam*η = CG*(r+l) := by
    unfold lam scoreLambda l
    field_simp
  have h4 : 4 ≤ lam*η := by
    rw [heq]
    dsimp [CG]
    nlinarith [mul_nonneg (sub_nonneg.mpr hA) (by linarith : 0 ≤ r+l)]
  have hlarge : c*r + 2*l + 20*K+1 ≤ lam*η/4 := by
    rw [heq]
    change c*r + 2*l + 20*K+1 ≤ 4*A*(r+l)/4
    dsimp [A]
    have hmax := le_max_right 0 c
    have hp := mul_nonneg (sub_nonneg.mpr hmax) (by linarith : 0 ≤ r)
    have hq := mul_nonneg (le_max_left 0 c) (by linarith : 0 ≤ l)
    have ht := mul_nonneg hK (by linarith : 0 ≤ r+l-1)
    nlinarith
  have hle1 : 20*K/η^2*Real.exp (c*r)*Real.exp (-(lam*η/4)) ≤ 1 := by
    have he : Real.exp (-(lam*η/4)) ≤ Real.exp (-(c*r+2*l+20*K+1)) :=
      Real.exp_le_exp.mpr (by linarith)
    have hcoeff : 0 ≤ 20*K/η^2*Real.exp (c*r) := by positivity
    apply (mul_le_mul_of_nonneg_left he hcoeff).trans
    have he2 : Real.exp (c*r) * Real.exp (-(c*r+2*l+20*K+1)) =
      Real.exp (-(2*l))*Real.exp (-(20*K+1)) := by
      rw [← Real.exp_add,← Real.exp_add]
      congr 1
      ring
    have he3 : Real.exp (-(2*l)) = η^2 := by
      rw [Real.exp_neg,show 2*l = l+l by ring,Real.exp_add]
      have hh : Real.exp l = 1/η := Real.exp_log (by positivity)
      rw [hh]
      field_simp
    rw [mul_assoc,he2,he3]
    have hηne : η ≠ 0 := hη.ne'
    have hcancel : 20*K/η^2*(η^2*Real.exp (-(20*K+1))) =
      20*K*Real.exp (-(20*K+1)) := by field_simp
    rw [hcancel,Real.exp_neg,← div_eq_mul_inv]
    exact (div_le_one (Real.exp_pos _)).2 (by linarith [Real.add_one_le_exp (20*K+1)])
  have hLam : 1 ≤ lam := by
    have hpos : 0 < lam := by
      by_contra! hh
      nlinarith [mul_nonpos_of_nonpos_of_nonneg hh hη.le]
    nlinarith [mul_nonneg hpos.le (sub_nonneg.mpr hη1)]
  have ht := score_trace_bound hM hM₀ (Real.exp_nonneg _) hrow hK hKb hη h4 hμ hm a
  refine ⟨h4,ht.trans ?_⟩
  have hsame : 20*K*Real.exp (c*r)/η^2*Real.exp (-(lam*η/4)) =
      20*K/η^2*Real.exp (c*r)*Real.exp (-(lam*η/4)) := by ring
  rw [hsame]
  change 4*lam+20*K/η^2*Real.exp (c*r)*Real.exp (-(lam*η/4))≤5*lam
  linarith

theorem scoreLambda_trace_uniform_large {c : ℝ} :
    ∃ CG : ℝ, 4 ≤ CG ∧ ∀ (ι : Type*) [Fintype ι] {r η : ℝ}, 1 ≤ r → 0 < η → η ≤ 1/1000 →
      ∀ {M : Matrix ι ι ℝ}, M.IsSymm → (∀ i j,0 ≤ M i j) →
      (∀ j, ∑ i,M i j ≤ Real.exp (c*r)) →
      ∀ {μ : ι → ℝ}, (∀ i,0 ≤ μ i) → (∑ i,μ i = 1) →
      ∀ a : ScoreSolution M (scoreFunction η (scoreLambda CG r η)) μ,
      4 ≤ scoreLambda CG r η*η ∧
      (∑ i,deriv (scoreFunction η (scoreLambda CG r η)) ((M *ᵥ a.v) i)) +
        ∑ i,deriv (scoreFOdd (scoreFunction η (scoreLambda CG r η))) ((M *ᵥ (μ-a.y)) i)
          ≤ 5*scoreLambda CG r η := by
  exact ⟨scoreCG c,scoreCG_ge_four c,scoreLambda_trace_fixed (c:=c)⟩

theorem scoreLambda_trace_uniform {c : ℝ} :
    ∃ CG : ℝ, 0 < CG ∧ ∀ (ι : Type*) [Fintype ι] {r η : ℝ}, 1 ≤ r → 0 < η → η ≤ 1/1000 →
      ∀ {M : Matrix ι ι ℝ}, M.IsSymm → (∀ i j,0 ≤ M i j) →
      (∀ j, ∑ i,M i j ≤ Real.exp (c*r)) →
      ∀ {μ : ι → ℝ}, (∀ i,0 ≤ μ i) → (∑ i,μ i = 1) →
      ∀ a : ScoreSolution M (scoreFunction η (scoreLambda CG r η)) μ,
      4 ≤ scoreLambda CG r η*η ∧
      (∑ i,deriv (scoreFunction η (scoreLambda CG r η)) ((M *ᵥ a.v) i)) +
        ∑ i,deriv (scoreFOdd (scoreFunction η (scoreLambda CG r η))) ((M *ᵥ (μ-a.y)) i)
          ≤ 5*scoreLambda CG r η := by
  obtain ⟨CG,hCG,h⟩ := scoreLambda_trace_uniform_large (c:=c)
  exact ⟨CG,by linarith,h⟩

theorem scoreLambda_trace {c : ℝ} :
    ∃ CG : ℝ, 0 < CG ∧ ∀ {r η : ℝ}, 1 ≤ r → 0 < η → η ≤ 1/1000 →
      ∀ {M : Matrix ι ι ℝ}, M.IsSymm → (∀ i j,0 ≤ M i j) →
      (∀ j, ∑ i,M i j ≤ Real.exp (c*r)) →
      ∀ {μ : ι → ℝ}, (∀ i,0 ≤ μ i) → (∑ i,μ i = 1) →
      ∀ a : ScoreSolution M (scoreFunction η (scoreLambda CG r η)) μ,
      4 ≤ scoreLambda CG r η*η ∧
      (∑ i,deriv (scoreFunction η (scoreLambda CG r η)) ((M *ᵥ a.v) i)) +
        ∑ i,deriv (scoreFOdd (scoreFunction η (scoreLambda CG r η))) ((M *ᵥ (μ-a.y)) i)
          ≤ 5*scoreLambda CG r η := by
  obtain ⟨CG,hCG,h⟩ := scoreLambda_trace_uniform (c:=c)
  exact ⟨CG,hCG,h ι⟩


theorem scoreKernel_pos_dist {G : Type*} [PseudoMetricSpace G] {r : ℝ}
    (hr : 0 < r) {x y : G} (h : 0 < scoreKernel r x y) :
    dist x y < 2*r := by
  by_contra! hh
  rw [scoreKernel_eq_zero hr hh] at h
  exact (lt_irrefl 0 h)

theorem scoreSolution_support_signed {G : Type*} [Fintype G] [PseudoMetricSpace G]
    {r η lam : ℝ} (hr : 0 < r) (hη : 0 < η) {μ : G → ℝ}
    (a : ScoreSolution (Matrix.of (scoreKernel r)) (scoreFunction η lam) μ)
    (i : G) (hi : a.y i ≠ 0) :
    ∃ k, μ k ≠ 0 ∧ dist i k < 4*r := by
  classical
  let M : Matrix G G ℝ := Matrix.of (scoreKernel r)
  have hM (x y : G) : 0 ≤ M x y := scoreKernel_nonneg r x y
  have hy (j : G) : 0 ≤ a.y j := by rw [a.eqY]; exact scoreFunction_nonneg _ _ _
  have hz : 0 < (M *ᵥ a.v) i := by
    by_contra! hh
    apply hi
    rw [a.eqY]
    exact scoreFunction_zero hη (by linarith)
  have hpair : ∃ j, 0 < M i j*a.v j := by
    by_contra! hh
    have hs : (M *ᵥ a.v) i ≤ 0 := sum_nonpos fun j _ => hh j
    linarith
  obtain ⟨j,hj⟩ := hpair
  have hv : 0 < a.v j := by
    by_contra! hh
    linarith [mul_nonpos_of_nonneg_of_nonpos (hM i j) hh]
  have hMij : 0 < M i j := by
    by_contra! hh
    linarith [mul_nonpos_of_nonpos_of_nonneg hh hv.le]
  have hw : 0 < (M *ᵥ (μ-a.y)) j := by
    by_contra! hh
    have hzero := scoreFunction_zero (lam:=lam) hη (by linarith : (M *ᵥ (μ-a.y)) j ≤ η/2)
    rw [a.eqV,scoreFOdd,hzero] at hv
    linarith [scoreFunction_nonneg η lam (-((M *ᵥ (μ-a.y)) j))]
  have hm : 0 < (M *ᵥ μ) j := by
    have hmy : 0 ≤ (M *ᵥ a.y) j := sum_nonneg fun k _ => mul_nonneg (hM j k) (hy k)
    rw [mulVec_sub,Pi.sub_apply] at hw
    linarith
  have hpair2 : ∃ k, 0 < M j k*μ k := by
    by_contra! hh
    have hs : (M *ᵥ μ) j ≤ 0 := sum_nonpos fun k _ => hh k
    linarith
  obtain ⟨k,hk⟩ := hpair2
  have hμk : μ k ≠ 0 := by intro h; simp [h] at hk
  have hMjk : 0 < M j k := by
    by_contra! hh
    have hz : M j k = 0 := le_antisymm hh (hM j k)
    rw [hz,zero_mul] at hk
    exact (lt_irrefl 0) hk
  refine ⟨k,hμk,?_⟩
  have hdij := scoreKernel_pos_dist hr hMij
  have hdjk := scoreKernel_pos_dist hr hMjk
  linarith [dist_triangle i j k]

theorem scoreSolution_support {G : Type*} [Fintype G] [PseudoMetricSpace G]
    {r η lam : ℝ} (hr : 0 < r) (hη : 0 < η) {μ : G → ℝ}
    (_hμ : ∀ i, 0 ≤ μ i)
    (a : ScoreSolution (Matrix.of (scoreKernel r)) (scoreFunction η lam) μ)
    (i : G) (hi : a.y i ≠ 0) :
    ∃ k, μ k ≠ 0 ∧ dist i k < 4*r :=
  scoreSolution_support_signed hr hη a i hi


theorem scoreSolution_relabel {M : Matrix ι ι ℝ} (hM : M.IsSymm)
    {f : ℝ → ℝ} (hf : Monotone f) {μ : ι → ℝ} (e : Equiv.Perm ι)
    (he : ∀ i j, M (e i) (e j) = M i j) (a : ScoreSolution M f μ)
    (b : ScoreSolution M f (fun i => μ (e i))) :
    b.y = fun i => a.y (e i) := by
  classical
  have hmul (x : ι → ℝ) (i : ι) :
      (M *ᵥ (fun j => x (e j))) i = (M *ᵥ x) (e i) := by
    unfold mulVec dotProduct
    calc
      _ = ∑ j,M (e i) (e j)*x (e j) := by simp_rw [he]
      _ = _ := Equiv.sum_comp e (fun j => M (e i) j*x j)
  let b' : ScoreSolution M f (fun i => μ (e i)) :=
    ⟨(fun i=>a.y (e i)),(fun i=>a.v (e i)),
      fun i => by rw [hmul]; exact a.eqY (e i),
      fun i => by
        change a.v (e i) = scoreFOdd f ((M *ᵥ (fun j=> (μ-a.y) (e j))) i)
        rw [hmul]
        exact a.eqV (e i)⟩
  exact congrArg ScoreSolution.y (scoreSolution_unique hM hf b b')

open MeasureTheory Filter

def timeScoreAverage (P : Measure ℝ) (y : ℝ → ι → ℝ) : ι → ℝ :=
  fun i => ∫ t,y t i ∂P

def scoreTransportConditional (P : Measure ℝ) (M : Matrix ι ι ℝ)
    (y : ℝ → ι → ℝ) : ℝ :=
  ∫ u, (∫ v, (y u-y v) ⬝ᵥ (M *ᵥ y u) ∂P) ∂P

theorem scoreIntegral_dotProduct_left (P : Measure ℝ)
    (y : ℝ → ι → ℝ) (z : ι → ℝ) (hy : ∀ i, Integrable (fun t => y t i) P) :
    ∫ t,y t ⬝ᵥ z ∂P = timeScoreAverage P y ⬝ᵥ z := by
  unfold dotProduct timeScoreAverage
  rw [integral_finsetSum]
  · exact sum_congr rfl fun i _ => integral_mul_const _ _
  · exact fun i _ => (hy i).mul_const _

omit [Fintype ι] in
theorem scoreContinuous_integrable (P : Measure ℝ) [IsProbabilityMeasure P]
    (y : ℝ → ι → ℝ) (hy : Continuous y) {B : ℝ}
    (hB : ∀ t i, |y t i| ≤ B) (i : ι) :
    Integrable (fun t => y t i) P := by
  apply (integrable_const B).mono'
    ((continuous_apply i).comp hy).aestronglyMeasurable
  exact Eventually.of_forall fun t => hB t i

theorem scoreEnergy_integrable (P : Measure ℝ) [IsProbabilityMeasure P]
    (M : Matrix ι ι ℝ) (y : ℝ → ι → ℝ) (hy : Continuous y)
    {B : ℝ} (_hB : 0 ≤ B) (hby : ∀ t i, |y t i| ≤ B) :
    Integrable (fun t => scoreEnergy M (y t)) P := by
  change Integrable (fun t => ∑ i,y t i * ∑ j,M i j*y t j) P
  simp_rw [mul_sum]
  apply integrable_finsetSum
  intro i _
  apply integrable_finsetSum
  intro j _
  have hi := scoreContinuous_integrable P y hy hby i
  have hj := scoreContinuous_integrable P y hy hby j
  have hprod : Integrable (fun t => y t i*y t j) P :=
    hi.mul_bdd ((continuous_apply j).comp hy).aestronglyMeasurable
      (Eventually.of_forall fun t => hby t j)
  convert hprod.const_mul (M i j) using 1
  ext t
  ring

theorem scoreTransportConditional_eq (P : Measure ℝ) [IsProbabilityMeasure P]
    {M : Matrix ι ι ℝ} (hM : M.IsSymm) (y : ℝ → ι → ℝ)
    (hy : ∀ i,Integrable (fun t => y t i) P)
    (henergy : Integrable (fun t => scoreEnergy M (y t)) P) :
    scoreTransportConditional P M y =
      (∫ u,scoreEnergy M (y u) ∂P) - scoreEnergy M (timeScoreAverage P y) := by
  unfold scoreTransportConditional
  have hinner (u : ℝ) : (∫ v,(y u-y v) ⬝ᵥ (M *ᵥ y u) ∂P) =
      scoreEnergy M (y u) - timeScoreAverage P y ⬝ᵥ (M *ᵥ y u) := by
    simp_rw [sub_dotProduct]
    rw [integral_sub (integrable_const _) ?_,scoreIntegral_dotProduct_left P y _ hy]
    · simp [scoreEnergy]
    · unfold dotProduct
      exact integrable_finsetSum _ (fun i _ => (hy i).mul_const _)
  simp_rw [hinner]
  have hsymm (u : ℝ) : timeScoreAverage P y ⬝ᵥ (M *ᵥ y u) =
      y u ⬝ᵥ (M *ᵥ timeScoreAverage P y) := hM.dotProduct_mulVec_comm
  simp_rw [hsymm]
  rw [integral_sub henergy ?_,scoreIntegral_dotProduct_left P y _ hy]
  · rfl
  · unfold dotProduct
    exact integrable_finsetSum _ (fun i _ => (hy i).mul_const _)

theorem scoreTransportConditional_variance (P : Measure ℝ) [IsProbabilityMeasure P]
    [DecidableEq ι] (y : ℝ → ι → ℝ)
    (hy : ∀ i,Integrable (fun t => y t i) P)
    (hsq : ∀ i,Integrable (fun t => (y t i)^2) P) :
    scoreTransportConditional P (1 : Matrix ι ι ℝ) y =
      ∑ i,∫ t,(y t i-timeScoreAverage P y i)^2 ∂P := by
  have henergy : Integrable (fun t => scoreEnergy (1 : Matrix ι ι ℝ) (y t)) P := by
    simp only [scoreEnergy,one_mulVec,dotProduct,← pow_two]
    exact integrable_finsetSum _ fun i _ => hsq i
  rw [scoreTransportConditional_eq P (isSymm_one) y hy henergy]
  simp only [scoreEnergy,one_mulVec,dotProduct,← pow_two]
  rw [integral_finsetSum _ (fun i _ => hsq i),← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rw [show (fun t => (y t i-timeScoreAverage P y i)^2) =
    (fun t => (y t i)^2 - 2*timeScoreAverage P y i*y t i + (timeScoreAverage P y i)^2) by
      funext t; ring]
  have hsub : Integrable (fun t => (y t i)^2 - 2*timeScoreAverage P y i*y t i) P :=
    (hsq i).sub ((hy i).const_mul _)
  rw [integral_add hsub (integrable_const ((timeScoreAverage P y i)^2)),
    integral_sub (hsq i) ((hy i).const_mul (2*timeScoreAverage P y i)),integral_const_mul]
  simp [timeScoreAverage]
  ring

theorem scoreTransportConditional_approximation (P : Measure ℝ) [IsProbabilityMeasure P]
    {M : Matrix ι ι ℝ} (hM : M.IsSymm) (y μ : ℝ → ι → ℝ)
    (hy : Continuous y) (hμ : Continuous μ)
    {η : ℝ} (hη : 0 ≤ η)
    (hm : ∀ t, scoreMass (y t) ≤ 4) (hprob : ∀ t i, 0 ≤ μ t i)
    (hprobmass : ∀ t, ∑ i,μ t i = 1)
    (herr : ∀ t, ‖M *ᵥ (y t-μ t)‖ ≤ 2*η) :
    scoreTransportConditional P M y ≥
      (∫ u,scoreEnergy M (μ u) ∂P)-scoreEnergy M (timeScoreAverage P μ)-20*η := by
  classical
  have hym (t i) : |y t i| ≤ 4 := (single_le_sum (f:=fun j => |y t j|)
    (fun j _ => abs_nonneg _) (mem_univ i)).trans (hm t)
  have hμm (t : ℝ) : scoreMass (μ t) = 1 := by
    unfold scoreMass
    simp_rw [abs_of_nonneg (hprob t _)]
    exact hprobmass t
  have hμb (t i) : |μ t i| ≤ 1 := by
    have hh := single_le_sum (f:=fun j => |μ t j|) (fun j _ => abs_nonneg _) (mem_univ i)
    exact hh.trans (hμm t).le
  have hyi := scoreContinuous_integrable P y hy hym
  have hμi := scoreContinuous_integrable P μ hμ hμb
  have hyE := scoreEnergy_integrable P M y hy (by norm_num) hym
  have hμE := scoreEnergy_integrable P M μ hμ (by norm_num) hμb
  have point (u v : ℝ) :
      |(y u ⬝ᵥ (M *ᵥ y v)) - μ u ⬝ᵥ (M *ᵥ μ v)| ≤ 10*η :=
    scoreQuadratic_approximation hM hη (hm u) (hμm v).le (herr u) (herr v)
  have hinner (u : ℝ) : |(∫ v, (y v ⬝ᵥ (M *ᵥ y u)) ∂P) -
      ∫ v, (μ v ⬝ᵥ (M *ᵥ μ u)) ∂P| ≤ 10*η := by
    rw [← integral_sub]
    · refine abs_integral_le_integral_abs.trans ?_
      simpa using (integral_mono_of_nonneg (μ := P) (Eventually.of_forall fun _ => abs_nonneg _)
        (integrable_const (10*η)) (Eventually.of_forall fun v => point v u))
    · unfold dotProduct
      exact integrable_finsetSum _ fun i _ => (hyi i).mul_const _
    · unfold dotProduct
      exact integrable_finsetSum _ fun i _ => (hμi i).mul_const _
  have hi (u : ℝ) : |(timeScoreAverage P y ⬝ᵥ (M *ᵥ y u)) -
      (timeScoreAverage P μ ⬝ᵥ (M *ᵥ μ u))| ≤ 10*η := by
    simpa only [scoreIntegral_dotProduct_left P y _ hyi,scoreIntegral_dotProduct_left P μ _ hμi] using hinner u
  have hi' (u : ℝ) : |(y u ⬝ᵥ (M *ᵥ timeScoreAverage P y)) -
      (μ u ⬝ᵥ (M *ᵥ timeScoreAverage P μ))| ≤ 10*η := by
    rw [hM.dotProduct_mulVec_comm (x:=y u),hM.dotProduct_mulVec_comm (x:=μ u)]
    exact hi u
  have hmeans : |scoreEnergy M (timeScoreAverage P y) -
      scoreEnergy M (timeScoreAverage P μ)| ≤ 10*η := by
    unfold scoreEnergy
    rw [← scoreIntegral_dotProduct_left P y _ hyi,← scoreIntegral_dotProduct_left P μ _ hμi,
      ← integral_sub]
    · refine abs_integral_le_integral_abs.trans ?_
      simpa using (integral_mono_of_nonneg (μ := P) (Eventually.of_forall fun _ => abs_nonneg _)
        (integrable_const (10*η)) (Eventually.of_forall hi'))
    · unfold dotProduct
      exact integrable_finsetSum _ fun i _ => (hyi i).mul_const _
    · unfold dotProduct
      exact integrable_finsetSum _ fun i _ => (hμi i).mul_const _
  have hdiag : |(∫ u,scoreEnergy M (y u) ∂P)-(∫ u,scoreEnergy M (μ u) ∂P)| ≤ 10*η := by
    rw [← integral_sub hyE hμE]
    refine abs_integral_le_integral_abs.trans ?_
    simpa [scoreEnergy] using (integral_mono_of_nonneg (μ := P) (Eventually.of_forall fun _ => abs_nonneg _)
      (integrable_const (10*η)) (Eventually.of_forall fun u => point u u))
  rw [scoreTransportConditional_eq P hM y hyi hyE]
  linarith [(abs_le.mp hmeans).2,(abs_le.mp hdiag).1]

def scoreTimeTranslate (Q : Measure ℝ) (s : ℝ) : Measure ℝ :=
  Q.map (fun t => s+t)

instance scoreTimeTranslate_probability (Q : Measure ℝ) [IsProbabilityMeasure Q] (s : ℝ) :
    IsProbabilityMeasure (scoreTimeTranslate Q s) := by
  unfold scoreTimeTranslate
  infer_instance

def scoreTimeConvolution (P Q : Measure ℝ) : Measure ℝ :=
  (P.prod Q).map (fun t : ℝ × ℝ => t.1+t.2)

instance scoreTimeConvolution_probability (P Q : Measure ℝ) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    IsProbabilityMeasure (scoreTimeConvolution P Q) := by
  unfold scoreTimeConvolution
  infer_instance

def scoreScalarConvolve (Q : Measure ℝ) (f : ℝ → ℝ) (s : ℝ) : ℝ :=
  ∫ t,f (s+t) ∂Q

def scoreVectorConvolve (Q : Measure ℝ) (y : ℝ → ι → ℝ) (s : ℝ) : ι → ℝ :=
  fun i => scoreScalarConvolve Q (fun t => y t i) s

theorem scoreScalarConvolve_eq (Q : Measure ℝ) (f : ℝ → ℝ) (hf : Continuous f) (s : ℝ) :
    scoreScalarConvolve Q f s = ∫ t,f t ∂scoreTimeTranslate Q s := by
  unfold scoreScalarConvolve scoreTimeTranslate
  rw [integral_map (by fun_prop : AEMeasurable (fun t : ℝ => s+t) Q) hf.aestronglyMeasurable]

theorem scoreScalarConvolve_continuous (Q : Measure ℝ) [IsProbabilityMeasure Q]
    (f : ℝ → ℝ) (hf : Continuous f) {B : ℝ} (hb : ∀ t, |f t| ≤ B) :
    Continuous (scoreScalarConvolve Q f) := by
  unfold scoreScalarConvolve
  apply continuous_of_dominated (bound := fun _ => B)
  · intro s
    exact (hf.comp (by fun_prop)).aestronglyMeasurable
  · exact fun s => Eventually.of_forall fun t => hb (s+t)
  · exact integrable_const _
  · exact Eventually.of_forall fun t => hf.comp (by fun_prop)

theorem scoreScalarConvolve_abs_le (Q : Measure ℝ) [IsProbabilityMeasure Q]
    (f : ℝ → ℝ) {B : ℝ} (hb : ∀ t, |f t| ≤ B) (s : ℝ) :
    |scoreScalarConvolve Q f s| ≤ B := by
  unfold scoreScalarConvolve
  refine abs_integral_le_integral_abs.trans ?_
  simpa using integral_mono_of_nonneg (μ:=Q) (Eventually.of_forall fun _ => abs_nonneg _)
    (integrable_const B) (Eventually.of_forall fun t => hb (s+t))

theorem scoreScalarConvolve_integral (P Q : Measure ℝ) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (f : ℝ → ℝ) (hf : Continuous f) {B : ℝ} (hb : ∀ t, |f t| ≤ B) :
    ∫ s,scoreScalarConvolve Q f s ∂P = ∫ t,f t ∂scoreTimeConvolution P Q := by
  unfold scoreScalarConvolve scoreTimeConvolution
  rw [integral_map (by fun_prop : AEMeasurable (fun t : ℝ × ℝ => t.1+t.2) (P.prod Q)) hf.aestronglyMeasurable]
  symm
  apply integral_prod
  exact (integrable_const B).mono' (hf.comp (by fun_prop)).aestronglyMeasurable
    (Eventually.of_forall fun t => hb (t.1+t.2))

omit [Fintype ι] in
theorem scoreVectorConvolve_eq (Q : Measure ℝ) (y : ℝ → ι → ℝ) (hy : Continuous y) (s : ℝ) :
    scoreVectorConvolve Q y s = timeScoreAverage (scoreTimeTranslate Q s) y := by
  funext i
  exact scoreScalarConvolve_eq Q _ ((continuous_apply i).comp hy) s

omit [Fintype ι] in
theorem scoreVectorConvolve_continuous (Q : Measure ℝ) [IsProbabilityMeasure Q]
    (y : ℝ → ι → ℝ) (hy : Continuous y) {B : ℝ} (hby : ∀ t i, |y t i| ≤ B) :
    Continuous (scoreVectorConvolve Q y) := by
  apply continuous_pi
  intro i
  exact scoreScalarConvolve_continuous Q _ ((continuous_apply i).comp hy) (fun t => hby t i)

theorem scoreEnergy_continuous (M : Matrix ι ι ℝ) (y : ℝ → ι → ℝ) (hy : Continuous y) :
    Continuous (fun t => scoreEnergy M (y t)) := by
  change Continuous (fun t => ∑ i,y t i*∑ j,M i j*y t j)
  fun_prop

theorem scoreEnergy_abs_le_card {M : Matrix ι ι ℝ} (hM : ∀ i j, |M i j| ≤ 1)
    (y : ι → ℝ) {B : ℝ} (hB : 0 ≤ B) (hby : ∀ i,|y i| ≤ B) :
    |scoreEnergy M y| ≤ (Fintype.card ι : ℝ)^2*B^2 := by
  classical
  have hnorm (i : ι) : |(M *ᵥ y) i| ≤ (Fintype.card ι : ℝ)*B := by
    unfold mulVec dotProduct
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ j,B := sum_le_sum fun j _ =>
        (by rw [abs_mul]; exact (mul_le_mul (hM i j) (hby j) (abs_nonneg _) zero_le_one).trans_eq (one_mul _))
      _ = _ := by simp [nsmul_eq_mul]
  unfold scoreEnergy dotProduct
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i,B*((Fintype.card ι : ℝ)*B) := sum_le_sum fun i _ =>
      (by rw [abs_mul]; exact mul_le_mul (hby i) (hnorm i) (abs_nonneg _) hB)
    _ = _ := by simp [nsmul_eq_mul]; ring

def scoreTransportScale (P Q : Measure ℝ) (M : Matrix ι ι ℝ) (y : ℝ → ι → ℝ) : ℝ :=
  ∫ s,scoreTransportConditional (scoreTimeTranslate Q s) M y ∂P

theorem scoreTransportScale_lower (P Q : Measure ℝ) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {M : Matrix ι ι ℝ} (hM : M.IsSymm) (hMabs : ∀ i j, |M i j| ≤ 1)
    (y μ : ℝ → ι → ℝ) (hy : Continuous y) (hμ : Continuous μ)
    {η : ℝ} (hη : 0 ≤ η)
    (hm : ∀ t, scoreMass (y t) ≤ 4) (hprob : ∀ t i, 0 ≤ μ t i)
    (hprobmass : ∀ t, ∑ i,μ t i = 1)
    (herr : ∀ t, ‖M *ᵥ (y t-μ t)‖ ≤ 2*η) :
    scoreTransportScale P Q M y ≥
      (∫ u,scoreEnergy M (μ u) ∂scoreTimeConvolution P Q) -
        (∫ s,scoreEnergy M (scoreVectorConvolve Q μ s) ∂P) - 20*η := by
  classical
  have hyb (t i : _) : |y t i| ≤ 4 := (single_le_sum (f:=fun j => |y t j|)
    (fun j _ => abs_nonneg _) (mem_univ i)).trans (hm t)
  have hμb (t i : _) : |μ t i| ≤ 1 := by
    rw [abs_of_nonneg (hprob t i)]
    exact (single_le_sum (f:=μ t) (fun j _ => hprob t j) (mem_univ i)).trans_eq (hprobmass t)
  have hcons (u : ℝ) :
      scoreTransportConditional (scoreTimeTranslate Q u) M y =
        scoreScalarConvolve Q (fun t => scoreEnergy M (y t)) u -
          scoreEnergy M (scoreVectorConvolve Q y u) := by
    rw [scoreTransportConditional_eq (scoreTimeTranslate Q u) hM y
      (scoreContinuous_integrable _ y hy hyb)
      (scoreEnergy_integrable _ M y hy (by norm_num) hyb),
      ← scoreScalarConvolve_eq Q _ (scoreEnergy_continuous M y hy),scoreVectorConvolve_eq Q y hy]
  let f : ℝ → ℝ := fun s => scoreScalarConvolve Q (fun t=>scoreEnergy M (μ t)) s
  let g : ℝ → ℝ := fun s => scoreEnergy M (scoreVectorConvolve Q μ s)
  have hfbd (s : ℝ) : |f s| ≤ (Fintype.card ι : ℝ)^2*1^2 :=
    scoreScalarConvolve_abs_le Q _ (fun t => scoreEnergy_abs_le_card hMabs _ zero_le_one (hμb t)) s
  have hgbd (s : ℝ) : |g s| ≤ (Fintype.card ι : ℝ)^2*1^2 :=
    scoreEnergy_abs_le_card hMabs _ zero_le_one
      (fun i => scoreScalarConvolve_abs_le Q _ (fun t => hμb t i) s)
  have hf : Integrable f P := (integrable_const _).mono'
    (scoreScalarConvolve_continuous Q _ (scoreEnergy_continuous M μ hμ)
      (fun t => scoreEnergy_abs_le_card hMabs _ zero_le_one (hμb t))).aestronglyMeasurable
    (Eventually.of_forall hfbd)
  have hg : Integrable g P := scoreEnergy_integrable P M (scoreVectorConvolve Q μ)
    (scoreVectorConvolve_continuous Q μ hμ hμb) zero_le_one
      (fun s i => scoreScalarConvolve_abs_le Q _ (fun t => hμb t i) s)
  have hcy : Integrable (fun s => scoreTransportConditional (scoreTimeTranslate Q s) M y) P := by
    simp_rw [hcons]
    apply Integrable.sub
    · exact (integrable_const ((Fintype.card ι : ℝ)^2*4^2)).mono'
        (scoreScalarConvolve_continuous Q _ (scoreEnergy_continuous M y hy)
          (fun t => scoreEnergy_abs_le_card hMabs _ (by norm_num) (hyb t))).aestronglyMeasurable
        (Eventually.of_forall fun s => scoreScalarConvolve_abs_le Q _
          (fun t => scoreEnergy_abs_le_card hMabs _ (by norm_num) (hyb t)) s)
    · exact scoreEnergy_integrable P M (scoreVectorConvolve Q y)
        (scoreVectorConvolve_continuous Q y hy hyb) (by norm_num)
          (fun s i => scoreScalarConvolve_abs_le Q _ (fun t => hyb t i) s)
  have hlower (s : ℝ) :
      f s-g s-20*η ≤ scoreTransportConditional (scoreTimeTranslate Q s) M y := by
    dsimp [f,g]
    rw [scoreScalarConvolve_eq Q _ (scoreEnergy_continuous M μ hμ),scoreVectorConvolve_eq Q μ hμ]
    exact scoreTransportConditional_approximation _ hM y μ hy hμ hη hm hprob hprobmass herr
  have hineq := integral_mono ((hf.sub hg).sub (integrable_const (20*η))) hcy hlower
  rw [integral_sub' (hf.sub hg) (integrable_const (20*η)),integral_sub' hf hg] at hineq
  simp only [integral_const,probReal_univ,one_smul] at hineq
  change (∫ s,scoreScalarConvolve Q (fun t=>scoreEnergy M (μ t)) s ∂P) -
    (∫ s,scoreEnergy M (scoreVectorConvolve Q μ s) ∂P)-20*η ≤ scoreTransportScale P Q M y at hineq
  rw [scoreScalarConvolve_integral P Q _ (scoreEnergy_continuous M μ hμ)
    (fun t => scoreEnergy_abs_le_card hMabs _ zero_le_one (hμb t))] at hineq
  exact hineq

theorem scoreEta_sum (J : ℕ) {η : ℝ} (hη : 0 ≤ η) :
    ∑ j ∈ range J, η/((j:ℝ)+2)^2 ≤ η := by
  have hpoint (j : ℕ) : η/((j:ℝ)+2)^2 ≤ η/(j+1)-η/(j+2) := by
    have h1 : 0 < (j:ℝ)+1 := by positivity
    have h2 : 0 < (j:ℝ)+2 := by positivity
    apply (div_le_iff₀ (sq_pos_of_pos h2)).2
    field_simp
    nlinarith
  calc
    _ ≤ ∑ j ∈ range J, (η/(j+1)-η/(j+2)) := sum_le_sum fun j _ => hpoint j
    _ = η - η/((J:ℝ)+1) := by
      induction J with
      | zero => simp
      | succ j ih => rw [sum_range_succ,ih]; push_cast; ring
    _ ≤ η := sub_le_self _ (by positivity)

theorem scoreTransport_telescope (P Q : ℕ → Measure ℝ)
    [∀ j, IsProbabilityMeasure (P j)] [∀ j, IsProbabilityMeasure (Q j)]
    {M : Matrix ι ι ℝ} (hM : M.IsSymm) (hMabs : ∀ i j,|M i j|≤ 1)
    (μ y : ℕ → ℝ → ι → ℝ) (J : ℕ) {η : ℝ} (hη : 0 ≤ η)
    (hP : ∀ j< J, P j = scoreTimeConvolution (P (j+1)) (Q (j+1)))
    (hnext : ∀ j< J, μ (j+1) = scoreVectorConvolve (Q (j+1)) (μ j))
    (hcontμ : ∀ j,Continuous (μ j)) (hconty : ∀ j,Continuous (y j))
    (hm : ∀ j t,scoreMass (y j t) ≤ 4)
    (hprob : ∀ j t i,0 ≤ μ j t i) (hprobmass : ∀ j t,∑ i,μ j t i = 1)
    (herr : ∀ j< J,∀ t,‖M *ᵥ (y j t-μ j t)‖ ≤ 2*(η/((j:ℝ)+2)^2)) :
    ∑ j ∈ range J,scoreTransportScale (P (j+1)) (Q (j+1)) M (y j) ≥
      (∫ t,scoreEnergy M (μ 0 t) ∂P 0) -
        (∫ t,scoreEnergy M (μ J t) ∂P J) - 20*η := by
  let A := fun j => ∫ t,scoreEnergy M (μ j t) ∂P j
  have hpoint (j : ℕ) (hj : j ∈ range J) :
      scoreTransportScale (P (j+1)) (Q (j+1)) M (y j) ≥
        A j-A (j+1)-20*(η/((j:ℝ)+2)^2) := by
    have h := scoreTransportScale_lower (P (j+1)) (Q (j+1)) hM hMabs (y j) (μ j)
      (hconty j) (hcontμ j) (by positivity : 0 ≤ η/((j:ℝ)+2)^2)
      (hm j) (hprob j) (hprobmass j) (herr j (mem_range.mp hj))
    rw [← hP j (mem_range.mp hj),← hnext j (mem_range.mp hj)] at h
    exact h
  have h := sum_le_sum (fun j hj => hpoint j hj)
  rw [sum_sub_distrib,sum_sub_distrib,← mul_sum] at h
  have ht : (∑ j ∈ range J,A j)-(∑ j ∈ range J,A (j+1)) = A 0-A J := by
    rw [← sum_sub_distrib,sum_range_sub']
  rw [ht] at h
  have hsum := scoreEta_sum J hη
  change ∑ j ∈ range J, scoreTransportScale (P (j+1)) (Q (j+1)) M (y j) ≥ A 0-A J-20*η
  linarith

theorem scoreEnergy_probability_bounds {M : Matrix ι ι ℝ} (hM₀ : ∀ i j,0 ≤ M i j)
    (hM₁ : ∀ i j,M i j ≤ 1) {μ : ι → ℝ} (hμ : ∀ i,0 ≤ μ i) (hm : ∑ i,μ i = 1) :
    0 ≤ scoreEnergy M μ ∧ scoreEnergy M μ ≤ 1 ∧
      ∀ q : ℝ, (∀ i, (M *ᵥ μ) i ≤ q) → scoreEnergy M μ ≤ q := by
  have hs (i : ι) : 0 ≤ (M *ᵥ μ) i :=
    sum_nonneg fun j _ => mul_nonneg (hM₀ i j) (hμ j)
  have hscore (i : ι) : (M *ᵥ μ) i ≤ 1 := by
    unfold mulVec dotProduct
    calc
      _ ≤ ∑ j,μ j := sum_le_sum fun j _ => by
        simpa using mul_le_mul_of_nonneg_right (hM₁ i j) (hμ j)
      _ = _ := hm
  have hq (q : ℝ) (hq : ∀ i,(M *ᵥ μ) i ≤ q) : scoreEnergy M μ ≤ q := by
    unfold scoreEnergy dotProduct
    calc
      _ ≤ ∑ i,μ i*q := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hq i) (hμ i)
      _ = q := by rw [← sum_mul,hm,one_mul]
  exact ⟨sum_nonneg fun i _ => mul_nonneg (hμ i) (hs i), hq 1 hscore, hq⟩

theorem scoreEnergy_window_variation {G : Type*} [Fintype G] [PseudoMetricSpace G]
    {r : ℝ} (hr : 0 < r) {μ : G → ℝ}
    (hμ : ∀ i,0 ≤ μ i) (hmass : ∑ i,μ i = 1)
    {V : ℝ} (_hV : 0 ≤ V) (hdiam : ∀ i j,μ i ≠ 0 → μ j ≠ 0 → dist i j ≤ V) :
    1-scoreEnergy (Matrix.of (scoreKernel r)) μ ≤ V/r := by
  have heq : 1-scoreEnergy (Matrix.of (scoreKernel r)) μ =
      ∑ i,∑ j, μ i*μ j*(1-scoreKernel r i j) := by
    have h1 : ∑ i,∑ j, μ i*μ j = 1 := by
      simp_rw [← mul_sum,hmass,mul_one]
      exact hmass
    unfold scoreEnergy dotProduct Matrix.mulVec
    change 1 - ∑ i,μ i*(∑ j,scoreKernel r i j*μ j) = _
    calc
      _ = (∑ i,∑ j,μ i*μ j) - ∑ i,∑ j,μ i*(scoreKernel r i j*μ j) := by
        rw [h1]
        simp_rw [mul_sum]
      _ = _ := by
        rw [← sum_sub_distrib]
        apply sum_congr rfl
        intro i _
        rw [← sum_sub_distrib]
        apply sum_congr rfl
        intro j _
        ring
  rw [heq]
  calc
    _ ≤ ∑ i,∑ j, μ i*μ j*(V/r) := by
      apply sum_le_sum
      intro i _
      apply sum_le_sum
      intro j _
      by_cases hi : μ i=0
      · simp [hi]
      by_cases hj : μ j=0
      · simp [hj]
      exact mul_le_mul_of_nonneg_left
        ((one_sub_scoreKernel_le hr i j).trans (div_le_div_of_nonneg_right (hdiam i j hi hj) hr.le))
        (mul_nonneg (hμ i) (hμ j))
    _ = V/r := by
      simp_rw [mul_assoc,← mul_sum,← sum_mul,hmass,one_mul]

def scoreVariationWindow {κ : Type*} [Fintype κ]
    (cut jump : κ → ℝ) (ρ t : ℝ) : ℝ :=
  ∑ i, if |t-cut i| ≤ ρ then jump i else 0

theorem scoreVariationWindow_nonneg {κ : Type*} [Fintype κ]
    (cut jump : κ → ℝ) (hj : ∀ i,0 ≤ jump i) (ρ t : ℝ) :
    0 ≤ scoreVariationWindow cut jump ρ t :=
  sum_nonneg fun i _ => by split_ifs <;> simp_all

theorem scoreVariationWindow_le_sum {κ : Type*} [Fintype κ]
    (cut jump : κ → ℝ) (hj : ∀ i,0 ≤ jump i) (ρ t : ℝ) :
    scoreVariationWindow cut jump ρ t ≤ ∑ i,jump i :=
  sum_le_sum fun i _ => by split_ifs <;> simp_all

theorem scoreVariationWindow_measurable {κ : Type*} [Fintype κ]
    (cut jump : κ → ℝ) (ρ : ℝ) :
    Measurable (scoreVariationWindow cut jump ρ) := by
  unfold scoreVariationWindow
  apply Finset.measurable_sum
  intro i _
  exact measurable_const.piecewise (measurableSet_le (by fun_prop : Measurable (fun t : ℝ => |t-cut i|)) measurable_const) measurable_const

theorem scoreVariationWindow_integral {κ : Type*} [Fintype κ]
    (cut jump : κ → ℝ) (hj : ∀ i,0 ≤ jump i) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (T a : ℝ) :
    (∫ s in Set.Icc 0 T,scoreVariationWindow cut jump ρ (s+a)) ≤ 2*ρ*∑ i,jump i := by
  unfold scoreVariationWindow
  have hint (i : κ) : Integrable (fun s : ℝ => if |s+a-cut i| ≤ ρ then jump i else 0)
      (volume.restrict (Set.Icc 0 T)) := by
    apply (integrable_const (jump i)).mono'
    · exact (measurable_const.piecewise (measurableSet_le (by fun_prop : Measurable (fun s : ℝ => |s+a-cut i|)) measurable_const)
        measurable_const).aestronglyMeasurable
    · exact Eventually.of_forall fun _ => by split_ifs <;> simp_all [abs_of_nonneg (hj i)]
  rw [integral_finsetSum _ fun i _ => hint i,mul_sum]
  apply sum_le_sum
  intro i _
  have heq : (fun s : ℝ => if |s+a-cut i| ≤ ρ then jump i else 0) =
      (Set.Icc (cut i-a-ρ) (cut i-a+ρ)).indicator (fun _ => jump i) := by
    funext s
    simp only [Set.indicator,Set.mem_Icc]
    have h : |s+a-cut i| ≤ ρ ↔ cut i-a-ρ ≤ s ∧ s ≤ cut i-a+ρ := by
      rw [abs_le]
      constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]
    simp [h]
  rw [heq,integral_indicator_const (jump i) measurableSet_Icc,
    MeasureTheory.measureReal_restrict_apply measurableSet_Icc,smul_eq_mul]
  have hfin : volume (Set.Icc (cut i-a-ρ) (cut i-a+ρ)) ≠ ⊤ := by
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_ne_top
  have hle := measureReal_mono (μ:=volume) (Set.inter_subset_left :
    Set.Icc (cut i-a-ρ) (cut i-a+ρ) ∩ Set.Icc (0:ℝ) T ⊆ _) hfin
  rw [Real.volume_real_Icc_of_le (by linarith : cut i-a-ρ ≤ cut i-a+ρ)] at hle
  exact (mul_le_mul_of_nonneg_right hle (hj i)).trans_eq (by ring)

theorem scoreVariationWindow_averaged {κ : Type*} [Fintype κ]
    (P : Measure ℝ) [IsProbabilityMeasure P] (cut jump : κ → ℝ) (hj : ∀ i,0 ≤ jump i)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (T : ℝ) :
    ∫ s in Set.Icc 0 T,scoreScalarConvolve P (scoreVariationWindow cut jump ρ) s ≤
      2*ρ*∑ i,jump i := by
  let R := volume.restrict (Set.Icc (0:ℝ) T)
  have hint : Integrable (fun p : ℝ × ℝ => scoreVariationWindow cut jump ρ (p.1+p.2))
      (R.prod P) := by
    apply (integrable_const (∑ i,jump i)).mono'
    · exact ((scoreVariationWindow_measurable cut jump ρ).comp (by fun_prop)).aestronglyMeasurable
    · exact Eventually.of_forall fun p => by
        rw [Real.norm_eq_abs,abs_of_nonneg (scoreVariationWindow_nonneg cut jump hj ρ _)]
        exact scoreVariationWindow_le_sum cut jump hj ρ _
  change (∫ s,∫ a,scoreVariationWindow cut jump ρ (s+a) ∂P ∂R) ≤ _
  rw [← integral_prod _ hint,integral_prod_symm _ hint]
  have h := integral_mono (hint.integral_prod_right) (integrable_const (2*ρ*∑ i,jump i))
    (fun a => scoreVariationWindow_integral cut jump hj hρ T a)
  simpa using h

theorem scoreIntegral_cauchy_schwarz (P : Measure ℝ) (f g : ℝ → ℝ)
    (hf : AEStronglyMeasurable f P) (hg : AEStronglyMeasurable g P)
    (hf2 : Integrable (fun t => (f t)^2) P) (hg2 : Integrable (fun t => (g t)^2) P) :
    (∫ t,f t*g t ∂P)^2 ≤ (∫ t,(f t)^2 ∂P)*(∫ t,(g t)^2 ∂P) := by
  have hfL := (memLp_two_iff_integrable_sq hf).2 hf2
  have hgL := (memLp_two_iff_integrable_sq hg).2 hg2
  have hpq : (2:ℝ).HolderConjugate 2 :=
    Real.holderConjugate_iff.mpr ⟨by norm_num,by norm_num⟩
  have h := integral_mul_norm_le_Lp_mul_Lq (μ:=P) hpq
    (by simpa using hfL) (by simpa using hgL)
  have h' : (∫ t,|f t| * |g t| ∂P) ≤
      Real.sqrt (∫ t,(f t)^2 ∂P)*Real.sqrt (∫ t,(g t)^2 ∂P) := by
    simpa only [Real.norm_eq_abs,Real.rpow_two,sq_abs,← Real.sqrt_eq_rpow] using h
  have habs : |∫ t,f t*g t ∂P| ≤
      Real.sqrt (∫ t,(f t)^2 ∂P)*Real.sqrt (∫ t,(g t)^2 ∂P) :=
    (abs_integral_le_integral_abs.trans (by simpa only [abs_mul] using h'))
  have hsq := pow_le_pow_left₀ (abs_nonneg _) habs 2
  rw [sq_abs,mul_pow,Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _),
    Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)] at hsq
  exact hsq

def scoreSquareDensity (ψ : ℝ → ℝ) (s : ℝ) : Measure ℝ :=
  volume.withDensity (fun t => ENNReal.ofReal ((ψ (s-t))^2))

theorem scoreSquareDensity_probability (ψ : ℝ → ℝ) (hs : Continuous ψ)
    (hc : HasCompactSupport ψ) (hm : ∫ t,(ψ t)^2 = 1) (s : ℝ) :
    IsProbabilityMeasure (scoreSquareDensity ψ s) := by
  constructor
  unfold scoreSquareDensity
  have hi : Integrable (fun t => (ψ t)^2) := (hs.pow 2).integrable_of_hasCompactSupport (by simpa [pow_two,Pi.mul_apply] using (hc.mul_right (f' := ψ)))
  have hi' : Integrable (fun t => (ψ (s-t))^2) := (volume.measurePreserving_sub_left s).integrable_comp_of_integrable hi
  rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hi' (Eventually.of_forall fun t => sq_nonneg (ψ (s-t)))]
  have he := (volume.measurePreserving_sub_left s).integral_comp (measurableEmbedding_subLeft s) (fun t => (ψ t)^2)
  change (∫ t,(ψ (s-t))^2) = (∫ t,(ψ t)^2) at he
  rw [he,hm,ENNReal.ofReal_one]

omit [Fintype ι] in
theorem scorePosition_eq_average (ψ : ℝ → ℝ) (hs : Continuous ψ) (y : ℝ → ι → ℝ) (s : ℝ) :
    scorePosition ψ y s = timeScoreAverage (scoreSquareDensity ψ s) y := by
  funext i
  unfold scorePosition timeScoreAverage scoreSquareDensity
  rw [integral_withDensity_eq_integral_toReal_smul
    (by fun_prop : Measurable (fun t : ℝ => ENNReal.ofReal ((ψ (s-t))^2)))]
  · simp_rw [ENNReal.toReal_ofReal (sq_nonneg _),smul_eq_mul]
  · exact Eventually.of_forall fun _ => ENNReal.ofReal_lt_top

omit [Fintype ι] in
theorem scorePosition_hasDerivAt (ψ : ℝ → ℝ) (hs : ContDiff ℝ 1 ψ)
    (hc : HasCompactSupport ψ) (y : ℝ → ι → ℝ) (hy : Continuous y) (s : ℝ) (i : ι) :
    HasDerivAt (fun s => scorePosition ψ y s i)
      (∫ t,2*ψ (s-t)*deriv ψ (s-t)*y t i) s := by
  let φ := fun t => (ψ t)^2
  have hφc : HasCompactSupport φ := by
    rw [show φ = ψ*ψ by funext t; simp [φ,pow_two]]
    exact hc.mul_right
  have hφs : ContDiff ℝ 1 φ := hs.pow 2
  have hyl : LocallyIntegrable (fun t=>y t i) volume :=
    ((continuous_apply i).comp hy).locallyIntegrable
  have hh := hφc.hasDerivAt_convolution_right (ContinuousLinearMap.mul ℝ ℝ) hyl hφs s
  convert hh using 1
  · funext z
    unfold scorePosition
    rw [MeasureTheory.convolution_mul]
    exact integral_congr_ae (Eventually.of_forall fun t => by dsimp [φ]; ring)
  · rw [MeasureTheory.convolution_mul]
    apply integral_congr_ae
    filter_upwards with t
    have hψ : HasDerivAt ψ (deriv ψ (s-t)) (s-t) :=
      (hs.differentiable one_ne_zero (s-t)).hasDerivAt
    have hφ : HasDerivAt φ (2*ψ (s-t)*deriv ψ (s-t)) (s-t) := by
      rw [show φ = (fun x => ψ x * ψ x) by funext x; simp [φ,pow_two],
      show 2*ψ (s-t)*deriv ψ (s-t) = deriv ψ (s-t)*ψ (s-t)+ψ (s-t)*deriv ψ (s-t) by ring]
      exact hψ.fun_mul hψ
    rw [hφ.deriv]
    ring

theorem scoreSquareDensity_integral_deriv_zero (ψ : ℝ → ℝ) (hs : ContDiff ℝ 1 ψ)
    (hc : HasCompactSupport ψ) (hm : ∫ t,(ψ t)^2 = 1) (s : ℝ) :
    ∫ t,2*ψ (s-t)*deriv ψ (s-t) = 0 := by
  let φ := fun t => (ψ t)^2
  have hφc : HasCompactSupport φ := by
    rw [show φ = ψ*ψ by funext t; simp [φ,pow_two]]
    exact hc.mul_right
  have hφs : ContDiff ℝ 1 φ := hs.pow 2
  have hh := hφc.hasDerivAt_convolution_right (ContinuousLinearMap.mul ℝ ℝ)
    (continuous_const.locallyIntegrable : LocallyIntegrable (fun _ : ℝ => (1:ℝ)) volume) hφs s
  have heq : MeasureTheory.convolution (fun _ : ℝ => (1:ℝ)) φ
      (ContinuousLinearMap.mul ℝ ℝ) volume = fun _=> (1:ℝ) := by
    funext z
    rw [MeasureTheory.convolution_mul]
    simp only [one_mul]
    change ∫ t, φ (z-t) = 1
    exact ((volume.measurePreserving_sub_left z).integral_comp (measurableEmbedding_subLeft z) φ).trans hm
  rw [heq] at hh
  have hzero := hh.unique (hasDerivAt_const s (1:ℝ))
  rw [MeasureTheory.convolution_mul] at hzero
  simp only [one_mul] at hzero
  rw [← hzero]
  apply integral_congr_ae
  filter_upwards with t
  have hψ : HasDerivAt ψ (deriv ψ (s-t)) (s-t) :=
    (hs.differentiable one_ne_zero (s-t)).hasDerivAt
  have hφ : HasDerivAt φ (2*ψ (s-t)*deriv ψ (s-t)) (s-t) := by
    rw [show φ = (fun x => ψ x * ψ x) by funext x; simp [φ,pow_two],
      show 2*ψ (s-t)*deriv ψ (s-t) = deriv ψ (s-t)*ψ (s-t)+ψ (s-t)*deriv ψ (s-t) by ring]
    exact hψ.fun_mul hψ
  rw [hφ.deriv]

theorem scorePosition_variance_speed [DecidableEq ι]
    (ψ : ℝ → ℝ) (hs : ContDiff ℝ 1 ψ) (hc : HasCompactSupport ψ)
    (hm : ∫ t,(ψ t)^2 = 1) (y : ℝ → ι → ℝ) (hy : Continuous y)
    {B : ℝ} (_hB : 0 ≤ B) (hby : ∀ t i,|y t i| ≤ B) (s : ℝ) :
    ∑ i,(deriv (fun s => scorePosition ψ y s i) s)^2 ≤
      (4*∫ t,(deriv ψ t)^2) *
        scoreTransportConditional (scoreSquareDensity ψ s) (1 : Matrix ι ι ℝ) y := by
  classical
  have hψcont := hs.continuous
  let P := scoreSquareDensity ψ s
  let : IsProbabilityMeasure P := scoreSquareDensity_probability ψ hs.continuous hc hm s
  let φ := fun t => (ψ t)^2
  let π := scorePosition ψ y s
  have hφc : HasCompactSupport φ := by
    rw [show φ = ψ*ψ by funext t; simp [φ,pow_two]]
    exact hc.mul_right
  have hφs : ContDiff ℝ 1 φ := hs.pow 2
  have hφint : Integrable φ := hφs.continuous.integrable_of_hasCompactSupport hφc
  have hφshift : Integrable (fun t=>φ (s-t)) :=
    (volume.measurePreserving_sub_left s).integrable_comp_of_integrable hφint
  have hdφ : Integrable (deriv φ) :=
    (hφs.continuous_deriv le_rfl).integrable_of_hasCompactSupport hφc.deriv
  have hφd (z : ℝ) : deriv φ z = 2*ψ z*deriv ψ z := by
    have hh := (hs.differentiable one_ne_zero z).hasDerivAt
    have h : HasDerivAt φ (2*ψ z*deriv ψ z) z := by
      rw [show φ = (fun x => ψ x * ψ x) by funext x; simp [φ,pow_two],
        show 2*ψ z*deriv ψ z = deriv ψ z*ψ z+ψ z*deriv ψ z by ring]
      exact hh.fun_mul hh
    exact h.deriv
  have hφdshift : Integrable (fun t=>2*ψ (s-t)*deriv ψ (s-t)) := by
    simp_rw [← hφd]
    exact (volume.measurePreserving_sub_left s).integrable_comp_of_integrable hdφ
  have hψdint : Integrable (fun t=>(deriv ψ t)^2) :=
    ((hs.continuous_deriv le_rfl).pow 2).integrable_of_hasCompactSupport
      (by simpa [pow_two,Pi.mul_apply] using (hc.deriv.mul_right (f' := deriv ψ)))
  have hψdshift : Integrable (fun t=>(deriv ψ (s-t))^2) :=
    (volume.measurePreserving_sub_left s).integrable_comp_of_integrable hψdint
  have hπ : ∀ i,π i = timeScoreAverage P y i := by
    intro i
    exact congrFun (scorePosition_eq_average ψ hs.continuous y s) i
  have hπb (i : ι) : |π i| ≤ B := by
    rw [hπ]
    unfold timeScoreAverage
    exact abs_integral_le_integral_abs.trans (by
      simpa using integral_mono_of_nonneg (μ:=P) (Eventually.of_forall fun _ => abs_nonneg _)
        (integrable_const B) (Eventually.of_forall fun t => hby t i))
  have hyint := scoreContinuous_integrable P y hy hby
  have hysq (i : ι) : Integrable (fun t => (y t i)^2) P := by
    have hmeas : AEStronglyMeasurable (fun t => (y t i)^2) P := by fun_prop
    apply (integrable_const (B^2)).mono' hmeas
    exact Eventually.of_forall fun t => by
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),← sq_abs (y t i)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hby t i) 2
  rw [scoreTransportConditional_variance P y hyint hysq,mul_sum]
  apply sum_le_sum
  intro i _
  have hder := scorePosition_hasDerivAt ψ hs hc y hy s i
  rw [hder.deriv]
  have heq : (∫ t,2*ψ (s-t)*deriv ψ (s-t)*y t i) =
      ∫ t,(2*deriv ψ (s-t))*(ψ (s-t)*(y t i-π i)) := by
    have h1 : Integrable (fun t=>2*ψ (s-t)*deriv ψ (s-t)*y t i) :=
      hφdshift.mul_bdd ((continuous_apply i).comp hy).aestronglyMeasurable
        (Eventually.of_forall fun t => hby t i)
    have h2 := hφdshift.mul_const (π i)
    have hfun : (fun t => (2*deriv ψ (s-t))*(ψ (s-t)*(y t i-π i))) =
      (fun t => 2*ψ (s-t)*deriv ψ (s-t)*y t i - 2*ψ (s-t)*deriv ψ (s-t)*π i) := by
        funext t
        ring
    rw [hfun,integral_sub h1 h2,integral_mul_const,scoreSquareDensity_integral_deriv_zero ψ hs hc hm s]
    ring
  rw [heq]
  let f := fun t : ℝ => 2*deriv ψ (s-t)
  let g := fun t : ℝ => ψ (s-t)*(y t i-π i)
  have hf : Continuous f := (continuous_const.mul ((hs.continuous_deriv le_rfl).comp (by fun_prop)))
  have hg : Continuous g := ((hs.continuous.comp (by fun_prop)).mul
    (((continuous_apply i).comp hy).sub continuous_const))
  have hf2 : Integrable (fun t => (f t)^2) := by
    have h := hψdshift.const_mul 4
    convert h using 1
    funext t
    dsimp [f]
    ring
  have hg2 : Integrable (fun t => (g t)^2) := by
    have h : Integrable (fun t => φ (s-t)*(y t i-π i)^2) :=
      hφshift.mul_bdd ((((continuous_apply i).comp hy).sub continuous_const).pow 2).aestronglyMeasurable
        (Eventually.of_forall fun t => by
          have hab : |y t i-π i| ≤ 2*B := (abs_sub _ _).trans (by linarith [hby t i,hπb i])
          rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),← sq_abs (y t i-π i)]
          exact pow_le_pow_left₀ (abs_nonneg _) hab 2)
    convert h using 1
    funext t
    simp [g,φ,mul_pow]
  have hcs := scoreIntegral_cauchy_schwarz volume f g hf.aestronglyMeasurable hg.aestronglyMeasurable hf2 hg2
  have hfint : (∫ t,(f t)^2) = 4*∫ t,(deriv ψ t)^2 := by
    simp_rw [f,mul_pow]
    norm_num
    rw [integral_const_mul]
    congr 1
    exact (volume.measurePreserving_sub_left s).integral_comp (measurableEmbedding_subLeft s) (fun t=> (deriv ψ t)^2)
  have hgint : (∫ t,(g t)^2) = ∫ t,(y t i-timeScoreAverage P y i)^2 ∂P := by
    change _ = ∫ t,(y t i-timeScoreAverage P y i)^2 ∂scoreSquareDensity ψ s
    unfold scoreSquareDensity
    rw [integral_withDensity_eq_integral_toReal_smul
      (by fun_prop : Measurable (fun t : ℝ => ENNReal.ofReal ((ψ (s-t))^2)))]
    · simp only [g,mul_pow,ENNReal.toReal_ofReal (sq_nonneg _),← hπ,smul_eq_mul]
    · exact Eventually.of_forall fun _=> ENNReal.ofReal_lt_top
  rw [hfint,hgint] at hcs
  exact hcs

omit [Fintype ι] in
theorem scorePosition_deriv_continuous (ψ : ℝ → ℝ) (hs : ContDiff ℝ 1 ψ)
    (hc : HasCompactSupport ψ) (y : ℝ → ι → ℝ) (hy : Continuous y) (i : ι) :
    Continuous (deriv (fun s => scorePosition ψ y s i)) := by
  let φ := fun t => (ψ t)^2
  have hφc : HasCompactSupport φ := by
    rw [show φ = ψ*ψ by funext t; simp [φ,pow_two]]
    exact hc.mul_right
  have hφs : ContDiff ℝ 1 φ := hs.pow 2
  have hyl := ((continuous_apply i).comp hy).locallyIntegrable (μ:=volume)
  have heq : (fun s => scorePosition ψ y s i) =
      MeasureTheory.convolution (fun t=>y t i) φ (ContinuousLinearMap.mul ℝ ℝ) volume := by
    funext s
    rw [MeasureTheory.convolution_mul]
    unfold scorePosition φ
    simp_rw [mul_comm]
  rw [heq]
  have hd : deriv (MeasureTheory.convolution (fun t=>y t i) φ (ContinuousLinearMap.mul ℝ ℝ) volume) =
      MeasureTheory.convolution (fun t=>y t i) (deriv φ) (ContinuousLinearMap.mul ℝ ℝ) volume := by
    funext s
    exact (hφc.hasDerivAt_convolution_right (ContinuousLinearMap.mul ℝ ℝ) hyl hφs s).deriv
  rw [hd]
  exact hφc.deriv.continuous_convolution_right (ContinuousLinearMap.mul ℝ ℝ) hyl
    (hφs.continuous_deriv le_rfl)

omit [Fintype ι] in
theorem scorePosition_continuous (ψ : ℝ → ℝ) (hs : ContDiff ℝ 1 ψ)
    (hc : HasCompactSupport ψ) (y : ℝ → ι → ℝ) (hy : Continuous y) :
    Continuous (scorePosition ψ y) := by
  apply continuous_pi
  intro i
  apply continuous_iff_continuousAt.mpr
  intro s
  exact (scorePosition_hasDerivAt ψ hs hc y hy s i).continuousAt

theorem scoreSquareVariance_continuous [DecidableEq ι]
    (ψ : ℝ → ℝ) (hs : ContDiff ℝ 1 ψ) (hc : HasCompactSupport ψ)
    (hm : ∫ t,(ψ t)^2=1) (y : ℝ → ι → ℝ) (hy : Continuous y)
    {B : ℝ} (hB : 0 ≤ B) (hby : ∀ t i,|y t i|≤ B) :
    Continuous (fun s => scoreTransportConditional (scoreSquareDensity ψ s) (1 : Matrix ι ι ℝ) y) := by
  let φ := fun t => (ψ t)^2
  let E := fun t => scoreEnergy (1 : Matrix ι ι ℝ) (y t)
  have hψ := hs.continuous
  have hφc : HasCompactSupport φ := by
    rw [show φ = ψ*ψ by funext t; simp [φ,pow_two]]
    exact hc.mul_right
  have hE : Continuous E := scoreEnergy_continuous _ y hy
  have heq (s : ℝ) :
      scoreTransportConditional (scoreSquareDensity ψ s) (1 : Matrix ι ι ℝ) y =
        MeasureTheory.convolution E φ (ContinuousLinearMap.mul ℝ ℝ) volume s -
          scoreEnergy (1 : Matrix ι ι ℝ) (scorePosition ψ y s) := by
    let := scoreSquareDensity_probability ψ hψ hc hm s
    rw [scoreTransportConditional_eq _ isSymm_one y
      (scoreContinuous_integrable _ y hy hby)
      (scoreEnergy_integrable _ _ y hy hB hby),← scorePosition_eq_average ψ hψ y]
    rw [MeasureTheory.convolution_mul]
    unfold scoreSquareDensity
    rw [integral_withDensity_eq_integral_toReal_smul
      (by fun_prop : Measurable (fun t : ℝ => ENNReal.ofReal ((ψ (s-t))^2)))]
    · simp_rw [ENNReal.toReal_ofReal (sq_nonneg _),smul_eq_mul,mul_comm]
      rfl
    · exact Eventually.of_forall fun _=> ENNReal.ofReal_lt_top
  simp_rw [heq]
  exact (hφc.continuous_convolution_right (ContinuousLinearMap.mul ℝ ℝ) hE.locallyIntegrable
    (hψ.pow 2)).sub (scoreEnergy_continuous _ _ (scorePosition_continuous ψ hs hc y hy))

theorem scorePosition_integrated_variance [DecidableEq ι]
    (ψ : ℝ → ℝ) (hs : ContDiff ℝ 1 ψ) (hc : HasCompactSupport ψ)
    (hm : ∫ t,(ψ t)^2 = 1) (y : ℝ → ι → ℝ) (hy : Continuous y)
    {B : ℝ} (hB : 0 ≤ B) (hby : ∀ t i,|y t i| ≤ B) {T : ℝ} (hT : 0 ≤ T) :
    (∑ i,(scorePosition ψ y T i-scorePosition ψ y 0 i)^2) ≤
      T*(4*∫ t,(deriv ψ t)^2)*
        ∫ s in Set.Icc 0 T,scoreTransportConditional (scoreSquareDensity ψ s) (1 : Matrix ι ι ℝ) y := by
  let P := volume.restrict (Set.Icc (0:ℝ) T)
  let f := fun i : ι => deriv (fun s => scorePosition ψ y s i)
  have hf (i : ι) : Continuous (f i) := scorePosition_deriv_continuous ψ hs hc y hy i
  have hint (i : ι) : Integrable (fun s => (f i s)^2) P :=
    ((hf i).pow 2).continuousOn.integrableOn_compact isCompact_Icc
  have hFTC (i : ι) : ∫ s,f i s ∂P = scorePosition ψ y T i-scorePosition ψ y 0 i := by
    change ∫ s in Set.Icc (0:ℝ) T,f i s = _
    rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hT]
    exact intervalIntegral.integral_deriv_eq_sub
      (fun s _=> (scorePosition_hasDerivAt ψ hs hc y hy s i).differentiableAt)
      ((hf i).intervalIntegrable _ _)
  have hpoint (i : ι) :
      (scorePosition ψ y T i-scorePosition ψ y 0 i)^2 ≤ T*(∫ s,(f i s)^2 ∂P) := by
    have h := scoreIntegral_cauchy_schwarz P (fun _=>1) (f i)
      aestronglyMeasurable_const (hf i).aestronglyMeasurable
      (integrable_const _) (hint i)
    simp only [one_mul,one_pow,integral_const,smul_eq_mul,mul_one] at h
    rw [hFTC] at h
    have he : P.real Set.univ = T := by
      dsimp [P]
      rw [measureReal_restrict_apply MeasurableSet.univ,Set.univ_inter,Real.volume_real_Icc_of_le hT,sub_zero]
    rw [he] at h
    exact h
  have hsum := sum_le_sum fun i (_ : i ∈ univ) => hpoint i
  rw [← mul_sum,← integral_finsetSum _ (fun i _=>hint i)] at hsum
  have hv := scoreSquareVariance_continuous ψ hs hc hm y hy hB hby
  have hIntVar : Integrable (fun s=>scoreTransportConditional (scoreSquareDensity ψ s)
      (1 : Matrix ι ι ℝ) y) P := hv.continuousOn.integrableOn_compact isCompact_Icc
  have hi := integral_mono (integrable_finsetSum _ fun i _=>hint i)
    (hIntVar.const_mul (4*∫ t,(deriv ψ t)^2))
    (fun s => scorePosition_variance_speed ψ hs hc hm y hy hB hby s)
  rw [integral_const_mul] at hi
  exact hsum.trans ((mul_le_mul_of_nonneg_left hi hT).trans_eq (by ring))

def scoreConcentration (M : Matrix ι ι ℝ) (μ : ι → ℝ) : ℝ := ‖M *ᵥ μ‖

theorem scoreConcentration_energy {M : Matrix ι ι ℝ} (hM₀ : ∀ i j,0 ≤ M i j)
    (hM₁ : ∀ i j,M i j ≤ 1) {μ : ι → ℝ} (hμ : ∀ i,0 ≤ μ i) (hm : ∑ i,μ i = 1) :
    scoreEnergy M μ ≤ scoreConcentration M μ :=
  (scoreEnergy_probability_bounds hM₀ hM₁ hμ hm).2.2 _ fun i =>
    (le_abs_self _).trans (norm_le_pi_norm (M *ᵥ μ) i)

def scoreEndpointLoss (P : Measure ℝ) (M : Matrix ι ι ℝ) (μ : ℝ → ι → ℝ) (s : ℝ) : ℝ :=
  scoreScalarConvolve P (fun t=>1-scoreEnergy M (μ t)) (s-1/2)

theorem scoreEndpointLoss_gain (P : Measure ℝ) [IsProbabilityMeasure P]
    {M : Matrix ι ι ℝ} (hM₀ : ∀ i j,0 ≤ M i j) (hM₁ : ∀ i j,M i j ≤ 1)
    (μ : ℝ → ι → ℝ) (hμ : Continuous μ)
    (hprob : ∀ t i,0 ≤ μ t i) (hm : ∀ t,∑ i,μ t i=1)
    {ρ T δ q₀ : ℝ} (hρ : 0 ≤ ρ) (hT : ρ ≤ T)
    (hP : ∀ᵐ t ∂P, |t|≤ ρ)
    (hq : q₀+3*δ ≤ 4/5)
    (hnear : ∀ a b, |a-b|≤ 2*ρ →
      |scoreConcentration M (μ a)-scoreConcentration M (μ b)|≤ δ) :
    (∫ s in Set.Icc 0 T,scoreEndpointLoss P M μ s) ≥
      (ρ/5) * (if min (scoreConcentration M (μ (-1/2)))
        (scoreConcentration M (μ (T-1/2))) ≤ q₀+2*δ then 1 else 0) := by
  classical
  let f := fun t => 1-scoreEnergy M (μ t)
  let A := scoreEndpointLoss P M μ
  have hf : Continuous f := continuous_const.sub (scoreEnergy_continuous M μ hμ)
  have hf0 (t : ℝ) : 0 ≤ f t := sub_nonneg.mpr (scoreEnergy_probability_bounds hM₀ hM₁ (hprob t) (hm t)).2.1
  have hf1 (t : ℝ) : |f t|≤ 1 := by
    rw [abs_of_nonneg (hf0 t)]
    exact sub_le_self _ (scoreEnergy_probability_bounds hM₀ hM₁ (hprob t) (hm t)).1
  have hA : Continuous A :=
    (scoreScalarConvolve_continuous P f hf hf1).comp (by fun_prop)
  have hA0 (s : ℝ) : 0 ≤ A s := integral_nonneg fun t => hf0 (s-1/2+t)
  have hint : Integrable A (volume.restrict (Set.Icc (0:ℝ) T)) :=
    hA.continuousOn.integrableOn_compact isCompact_Icc
  have hloc (s₀ s : ℝ)
      (hs₀ : scoreConcentration M (μ (s₀-1/2)) ≤ q₀+2*δ)
      (hs : |s-s₀|≤ ρ) : 1/5 ≤ A s := by
    have hb (t : ℝ) (ht : |t|≤ ρ) : 1/5 ≤ f (s-1/2+t) := by
      have hdist : |(s-1/2+t)-(s₀-1/2)| ≤ 2*ρ := by
        rw [show (s-1/2+t)-(s₀-1/2)=s-s₀+t by ring]
        exact (abs_add_le _ _).trans (by linarith)
      have hh := hnear _ _ hdist
      have hE := scoreConcentration_energy hM₀ hM₁ (hprob (s-1/2+t)) (hm (s-1/2+t))
      dsimp [f]
      linarith [(abs_le.mp hh).2]
    have hAE : Integrable (fun t => f (s-1/2+t)) P :=
      (integrable_const 1).mono' (hf.comp (by fun_prop)).aestronglyMeasurable
        (Eventually.of_forall fun t => hf1 (s-1/2+t))
    have hh := integral_mono_ae (integrable_const (1/5:ℝ)) hAE
      (hP.mono fun t ht => hb t ht)
    simpa [A,scoreEndpointLoss,scoreScalarConvolve] using hh
  by_cases hh : min (scoreConcentration M (μ (-1/2))) (scoreConcentration M (μ (T-1/2))) ≤ q₀+2*δ
  · rw [ite_eq_left hh,mul_one]
    rcases min_le_iff.mp hh with hstart|hend
    · have hsmall : ∫ s in Set.Icc (0:ℝ) ρ,A s ≥ ρ/5 := by
        have hsmallI : Integrable A (volume.restrict (Set.Icc (0:ℝ) ρ)) :=
          hA.continuousOn.integrableOn_compact isCompact_Icc
        have hlocal := integral_mono_ae (integrable_const (1/5:ℝ)) hsmallI
          (ae_restrict_mem measurableSet_Icc |>.mono fun s hs =>
            hloc 0 s (by rw [show (0:ℝ)-1/2 = -1/2 by ring]; exact hstart)
              (abs_le.mpr ⟨by linarith [hs.1],by linarith [hs.2]⟩))
        simp only [integral_const,smul_eq_mul,measureReal_restrict_apply MeasurableSet.univ,
          Set.univ_inter,Real.volume_real_Icc_of_le hρ,sub_zero] at hlocal
        linarith
      exact hsmall.trans (integral_mono_measure
        (Measure.restrict_mono (Set.Icc_subset_Icc_right hT) le_rfl)
        (Eventually.of_forall hA0) hint)
    · have hsmall : ∫ s in Set.Icc (T-ρ) T,A s ≥ ρ/5 := by
        have hsmallI : Integrable A (volume.restrict (Set.Icc (T-ρ) T)) :=
          hA.continuousOn.integrableOn_compact isCompact_Icc
        have hlocal := integral_mono_ae (integrable_const (1/5:ℝ)) hsmallI
          (ae_restrict_mem measurableSet_Icc |>.mono fun s hs =>
            hloc T s hend (abs_le.mpr ⟨by linarith [hs.1],by linarith [hs.2]⟩))
        simp only [integral_const,smul_eq_mul,measureReal_restrict_apply MeasurableSet.univ,
          Set.univ_inter,Real.volume_real_Icc_of_le (by linarith : T-ρ≤ T)] at hlocal
        linarith
      exact hsmall.trans (integral_mono_measure
        (Measure.restrict_mono (Set.Icc_subset_Icc_left (by linarith : 0≤ T-ρ)) le_rfl)
        (Eventually.of_forall hA0) hint)
  · rw [ite_eq_right hh,mul_zero]
    exact integral_nonneg hA0

def scorePathValue {G : Type*} (t : ℝ) (x : G) : List (ℝ × G) → G
  | [] => x
  | (c,g)::l => if c ≤ t then scorePathValue t g l else x

def scorePathWindow {G : Type*} [PseudoMetricSpace G] (x : G) (l : List (ℝ × G)) (ρ m : ℝ) : ℝ :=
  ((scorePathJumps x l).map fun p => if |m-p.1|≤ ρ then p.2 else 0).sum

theorem scorePathValue_before {G : Type*} (x : G) (l : List (ℝ × G)) {t : ℝ}
    (h : ∀ p ∈ l,t< p.1) : scorePathValue t x l = x := by
  cases l with
  | nil => rfl
  | cons a l =>
    have hh := h a (List.mem_cons_self)
    exact ite_eq_right (not_le.mpr hh)

theorem scorePathWindow_nonneg {G : Type*} [PseudoMetricSpace G] (x : G) (l : List (ℝ × G)) (ρ m : ℝ) :
    0 ≤ scorePathWindow x l ρ m := by
  induction l generalizing x with
  | nil => simp [scorePathWindow,scorePathJumps]
  | cons a l ih =>
    rcases a with ⟨c,g⟩
    change 0 ≤ (if |m-c|≤ ρ then dist x g else 0)+scorePathWindow g l ρ m
    exact add_nonneg (by split_ifs <;> positivity) (ih g)

theorem scorePath_distance_window {G : Type*} [PseudoMetricSpace G]
    (x : G) (l : List (ℝ × G))
    (hl : l.Pairwise (fun a b => a.1≤ b.1))
    {s t m ρ : ℝ} (hst : s ≤ t) (hs : |s-m|≤ ρ) (ht : |t-m|≤ ρ) :
    dist (scorePathValue s x l) (scorePathValue t x l) ≤ scorePathWindow x l ρ m := by
  induction l generalizing x with
  | nil => simp [scorePathValue,scorePathWindow,scorePathJumps]
  | cons a l ih =>
    rcases a with ⟨c,g⟩
    have hhead := (List.pairwise_cons.mp hl).1
    have htail := (List.pairwise_cons.mp hl).2
    by_cases hcs : c ≤ s
    · have hct : c ≤ t := hcs.trans hst
      simp only [scorePathValue,ite_eq_left hcs,ite_eq_left hct]
      change _ ≤ (if |m-c|≤ ρ then dist x g else 0)+scorePathWindow g l ρ m
      exact (ih g htail).trans (le_add_of_nonneg_left (by split_ifs <;> positivity))
    · by_cases hct : c ≤ t
      · have hsb : scorePathValue s g l = g := scorePathValue_before g l
          (fun p hp => (lt_of_not_ge hcs).trans_le (hhead p hp))
        have hcwin : |m-c|≤ ρ := abs_le.mpr
          ⟨by linarith [(abs_le.mp ht).2], by linarith [(abs_le.mp hs).1,lt_of_not_ge hcs]⟩
        simp only [scorePathValue,ite_eq_right hcs,ite_eq_left hct]
        change dist x (scorePathValue t g l) ≤
          (if |m-c|≤ ρ then dist x g else 0)+scorePathWindow g l ρ m
        rw [ite_eq_left hcwin]
        have hi := ih g htail
        rw [hsb] at hi
        exact (dist_triangle _ g _).trans (by linarith)
      · simp only [scorePathValue,ite_eq_right hcs,ite_eq_right hct,dist_self]
        exact scorePathWindow_nonneg x _ ρ m

theorem scorePath_distance_window_any {G : Type*} [PseudoMetricSpace G]
    (x : G) (l : List (ℝ × G)) (hl : l.Pairwise (fun a b=>a.1≤ b.1))
    {s t m ρ : ℝ} (hs : |s-m|≤ ρ) (ht : |t-m|≤ ρ) :
    dist (scorePathValue s x l) (scorePathValue t x l) ≤ scorePathWindow x l ρ m := by
  rcases le_total s t with h|h
  · exact scorePath_distance_window x l hl h hs ht
  · rw [dist_comm]
    exact scorePath_distance_window x l hl h ht hs

theorem scorePathValue_indicator_measurable {G : Type*} [DecidableEq G]
    (x : G) (l : List (ℝ × G)) (g : G) :
    Measurable (fun t => if scorePathValue t x l = g then (1:ℝ) else 0) := by
  induction l generalizing x with
  | nil =>
    change Measurable (fun _ : ℝ => if x=g then (1:ℝ) else 0)
    exact measurable_const
  | cons a l ih =>
    rcases a with ⟨c,b⟩
    have heq : (fun t => if scorePathValue t x ((c,b)::l) = g then (1:ℝ) else 0) =
        fun t => if c ≤ t then (if scorePathValue t b l=g then (1:ℝ) else 0)
          else if x=g then (1:ℝ) else 0 := by
      funext t
      simp only [scorePathValue]
      split_ifs <;> simp_all
    rw [heq]
    exact (ih b).piecewise (measurableSet_le measurable_const measurable_id) measurable_const

def scorePathProbability {G : Type*} [DecidableEq G] (x : G) (l : List (ℝ × G))
    (P : Measure ℝ) (t : ℝ) (i : G) : ℝ :=
  ∫ a,(if scorePathValue (t+a) x l=i then (1:ℝ) else 0) ∂P

theorem scorePathProbability_nonneg {G : Type*} [DecidableEq G]
    (x : G) (l : List (ℝ × G)) (P : Measure ℝ) (t : ℝ) (i : G) :
    0 ≤ scorePathProbability x l P t i :=
  integral_nonneg fun _=> by split_ifs <;> norm_num

theorem scorePathProbability_mass {G : Type*} [Fintype G] [DecidableEq G]
    (x : G) (l : List (ℝ × G)) (P : Measure ℝ) [IsProbabilityMeasure P] (t : ℝ) :
    ∑ i,scorePathProbability x l P t i = 1 := by
  unfold scorePathProbability
  rw [← integral_finsetSum]
  · simp
  · intro i _
    apply (integrable_const 1).mono'
      ((scorePathValue_indicator_measurable x l i).comp (by fun_prop)).aestronglyMeasurable
    exact Eventually.of_forall fun a=>by
      change ‖(if scorePathValue (t+a) x l=i then (1:ℝ) else 0)‖ ≤ 1
      split_ifs <;> norm_num

theorem scorePathProbability_support {G : Type*} [DecidableEq G]
    (x : G) (l : List (ℝ × G)) (P : Measure ℝ) {ρ : ℝ}
    (hP : ∀ᵐ a ∂P,|a|≤ ρ) (t : ℝ) (i : G)
    (hi : scorePathProbability x l P t i≠0) :
    ∃ a,|a|≤ ρ ∧ scorePathValue (t+a) x l=i := by
  by_contra! hh
  apply hi
  unfold scorePathProbability
  have he : (fun a => if scorePathValue (t+a) x l=i then (1:ℝ) else 0) =ᵐ[P] fun _=>0 := by
    filter_upwards [hP] with a ha
    simp [hh a ha]
  rw [integral_congr_ae he,integral_zero]

theorem scorePathProbability_energy {G : Type*} [Fintype G] [DecidableEq G] [PseudoMetricSpace G]
    (x : G) (l : List (ℝ × G)) (hl : l.Pairwise (fun a b=>a.1≤ b.1))
    (P : Measure ℝ) [IsProbabilityMeasure P] {ρ r : ℝ} (hr : 0< r)
    (hP : ∀ᵐ a ∂P,|a|≤ ρ) (t : ℝ) :
    1-scoreEnergy (Matrix.of (scoreKernel r)) (scorePathProbability x l P t) ≤
      scorePathWindow x l ρ t/r := by
  apply scoreEnergy_window_variation hr
    (scorePathProbability_nonneg x l P t) (scorePathProbability_mass x l P t)
    (scorePathWindow_nonneg x l ρ t)
  intro i j hi hj
  obtain ⟨a,ha,hai⟩ := scorePathProbability_support x l P hP t i hi
  obtain ⟨b,hb,hbj⟩ := scorePathProbability_support x l P hP t j hj
  rw [← hai,← hbj]
  exact scorePath_distance_window_any x l hl
    (by rwa [show t+a-t=a by ring]) (by rwa [show t+b-t=b by ring])

theorem scorePathJumps_nonneg {G : Type*} [PseudoMetricSpace G] (x : G)
    (l : List (ℝ × G)) (p : ℝ × ℝ) (hp : p ∈ scorePathJumps x l) : 0≤ p.2 := by
  induction l generalizing x with
  | nil => simp [scorePathJumps] at hp
  | cons a l ih =>
    rcases a with ⟨c,g⟩
    rcases List.mem_cons.mp hp with he|he
    · rw [he]
      exact dist_nonneg
    · exact ih g he

theorem scorePathWindow_eq {G : Type*} [PseudoMetricSpace G] (x : G) (l : List (ℝ × G)) (ρ m : ℝ) :
    scorePathWindow x l ρ m =
      scoreVariationWindow (fun i : Fin (scorePathJumps x l).length => ((scorePathJumps x l).get i).1)
        (fun i => ((scorePathJumps x l).get i).2) ρ m := by
  unfold scorePathWindow scoreVariationWindow
  rw [← List.ofFn_getElem_eq_map,List.sum_ofFn]
  rfl

theorem scorePathWindow_averaged {G : Type*} [PseudoMetricSpace G] (x : G) (l : List (ℝ × G))
    (P : Measure ℝ) [IsProbabilityMeasure P] {ρ : ℝ} (hρ : 0≤ ρ) (T : ℝ) :
    ∫ s in Set.Icc 0 T,scoreScalarConvolve P (scorePathWindow x l ρ) s ≤
      2*ρ*scorePathTotalJump x l := by
  have he : scorePathWindow x l ρ =
    scoreVariationWindow (fun i : Fin (scorePathJumps x l).length => ((scorePathJumps x l).get i).1)
      (fun i => ((scorePathJumps x l).get i).2) ρ := funext (scorePathWindow_eq x l ρ)
  rw [he]
  exact scoreVariationWindow_averaged P _ _
    (fun i => scorePathJumps_nonneg x l _ (List.get_mem _ _)) hρ T

theorem scorePathProbability_density_eq {G : Type*} [DecidableEq G]
    (x : G) (l : List (ℝ × G)) (ψ : ℝ→ℝ) (hψ : Continuous ψ)
    (t : ℝ) (i : G) :
    scorePathProbability x l (scoreSquareDensity ψ 0) t i =
      ∫ u,(if scorePathValue u x l=i then (1:ℝ) else 0)*(ψ (t-u))^2 := by
  unfold scorePathProbability scoreSquareDensity
  rw [integral_withDensity_eq_integral_toReal_smul
    (by fun_prop : Measurable (fun a : ℝ => ENNReal.ofReal ((ψ (0-a))^2)))]
  · simp only [ENNReal.toReal_ofReal (sq_nonneg _),smul_eq_mul]
    let f := fun u => (if scorePathValue u x l=i then (1:ℝ) else 0)*(ψ (t-u))^2
    have hh := (measurePreserving_add_left volume t).integral_comp (measurableEmbedding_addLeft t) f
    have he : (fun a => (ψ (0-a))^2*(if scorePathValue (t+a) x l=i then (1:ℝ) else 0)) =
      fun a => f (t+a) := by
      funext a
      dsimp [f]
      rw [show t-(t+a)=0-a by ring]
      ring
    rw [he]
    exact hh
  · exact Eventually.of_forall fun _ => ENNReal.ofReal_lt_top

theorem scorePathProbability_density_continuous {G : Type*} [DecidableEq G]
    (x : G) (l : List (ℝ × G)) (ψ : ℝ→ℝ) (hψ : Continuous ψ) (hc : HasCompactSupport ψ) :
    Continuous (scorePathProbability x l (scoreSquareDensity ψ 0)) := by
  apply continuous_pi
  intro i
  let φ := fun t => (ψ t)^2
  have hφc : HasCompactSupport φ := by
    rw [show φ = ψ*ψ by funext t; simp [φ,pow_two]]
    exact hc.mul_right
  let f := fun t => if scorePathValue t x l=i then (1:ℝ) else 0
  have hfl : LocallyIntegrable f volume :=
    (locallyIntegrable_const (1:ℝ)).mono (scorePathValue_indicator_measurable x l i).aestronglyMeasurable
      (Eventually.of_forall fun t => by dsimp [f]; split_ifs <;> norm_num)
  have he : (fun t => scorePathProbability x l (scoreSquareDensity ψ 0) t i) =
      MeasureTheory.convolution f φ (ContinuousLinearMap.mul ℝ ℝ) volume := by
    funext t
    rw [scorePathProbability_density_eq x l ψ hψ,MeasureTheory.convolution_mul]
  rw [he]
  exact hφc.continuous_convolution_right (ContinuousLinearMap.mul ℝ ℝ) hfl (hψ.pow 2)

theorem scoreSquareDensity_support (ψ : ℝ→ℝ) (hψ : Continuous ψ)
    {ρ : ℝ} (h : ∀ t,ρ< |t| → ψ t=0) :
    ∀ᵐ a ∂scoreSquareDensity ψ 0,|a|≤ ρ := by
  unfold scoreSquareDensity
  rw [ae_withDensity_iff (by fun_prop : Measurable (fun a : ℝ => ENNReal.ofReal ((ψ (0-a))^2)))]
  filter_upwards with a ha
  by_contra! hh
  have hzero := h (0-a) (by simp; exact hh)
  simp only [zero_sub] at hzero
  apply ha
  simp [hzero]

theorem scorePathFirstLoss {G : Type*} [Fintype G] [DecidableEq G] [PseudoMetricSpace G]
    (x : G) (l : List (ℝ × G)) (hl : l.Pairwise (fun a b=>a.1≤ b.1))
    (P : Measure ℝ) [IsProbabilityMeasure P] (ψ : ℝ→ℝ)
    (hψ : ContDiff ℝ 1 ψ) (hc : HasCompactSupport ψ) (hm : ∫ t,(ψ t)^2=1)
    {ρ r : ℝ} (hρ : 0≤ ρ) (hr : 0< r) (hψs : ∀ t,ρ< |t|→ψ t=0) (T : ℝ) :
    ∫ s in Set.Icc 0 T,scoreScalarConvolve P
      (fun t=>1-scoreEnergy (Matrix.of (scoreKernel r)) (scorePathProbability x l (scoreSquareDensity ψ 0) t)) s ≤
      2*ρ*scorePathTotalJump x l/r := by
  let Q := scoreSquareDensity ψ 0
  let : IsProbabilityMeasure Q := scoreSquareDensity_probability ψ hψ.continuous hc hm 0
  let μ := scorePathProbability x l Q
  let M : Matrix G G ℝ := Matrix.of (scoreKernel r)
  let f := fun t=>1-scoreEnergy M (μ t)
  let g := scorePathWindow x l ρ
  have hQ : ∀ᵐ a ∂Q,|a|≤ ρ := scoreSquareDensity_support ψ hψ.continuous hψs
  have hμ := scorePathProbability_density_continuous x l ψ hψ.continuous hc
  have hf : Continuous f := continuous_const.sub (scoreEnergy_continuous M μ hμ)
  have hf0 (t : ℝ) : 0≤ f t := sub_nonneg.mpr
    (scoreEnergy_probability_bounds (scoreKernel_nonneg r) (scoreKernel_le_one r)
      (scorePathProbability_nonneg x l Q t) (scorePathProbability_mass x l Q t)).2.1
  have hf1 (t : ℝ) : |f t|≤ 1 := by
    rw [abs_of_nonneg (hf0 t)]
    exact sub_le_self _ (scoreEnergy_probability_bounds (scoreKernel_nonneg r) (scoreKernel_le_one r)
      (scorePathProbability_nonneg x l Q t) (scorePathProbability_mass x l Q t)).1
  have hgwin : ∀ t, f t≤ g t/r := fun t => scorePathProbability_energy x l hl Q hr hQ t
  have hg0 (t : ℝ) : 0≤ g t := scorePathWindow_nonneg x l ρ t
  have hgeq : g = scoreVariationWindow
      (fun i : Fin (scorePathJumps x l).length=>((scorePathJumps x l).get i).1)
      (fun i=>((scorePathJumps x l).get i).2) ρ := funext (scorePathWindow_eq x l ρ)
  have hj (i : Fin (scorePathJumps x l).length) : 0≤ ((scorePathJumps x l).get i).2 :=
      scorePathJumps_nonneg x l _ (List.get_mem _ _)
  have hgb (t : ℝ) : |g t|≤ scorePathTotalJump x l := by
    rw [abs_of_nonneg (hg0 t),hgeq]
    exact scoreVariationWindow_le_sum _ _ hj ρ t
  have hg : Measurable g := by rw [hgeq]; exact scoreVariationWindow_measurable _ _ ρ
  have hinner (s : ℝ) : scoreScalarConvolve P f s ≤ scoreScalarConvolve P g s/r := by
    unfold scoreScalarConvolve
    rw [← integral_div]
    apply integral_mono
    · exact (integrable_const 1).mono' (hf.comp (by fun_prop)).aestronglyMeasurable
        (Eventually.of_forall fun a=>hf1 (s+a))
    · exact ((integrable_const (scorePathTotalJump x l)).mono'
        (hg.comp (by fun_prop)).aestronglyMeasurable (Eventually.of_forall fun a=>hgb (s+a))).div_const r
    · exact fun a=>hgwin (s+a)
  let R := volume.restrict (Set.Icc (0:ℝ) T)
  have hinF : Integrable (scoreScalarConvolve P f) R :=
    (scoreScalarConvolve_continuous P f hf hf1).continuousOn.integrableOn_compact isCompact_Icc
  have hinG : Integrable (scoreScalarConvolve P g) R := by
    have hint : Integrable (fun p : ℝ×ℝ=>g (p.1+p.2)) (R.prod P) :=
      (integrable_const (scorePathTotalJump x l)).mono'
        (hg.comp (by fun_prop)).aestronglyMeasurable (Eventually.of_forall fun p=>hgb (p.1+p.2))
    exact hint.integral_prod_left
  have hh := integral_mono hinF (hinG.div_const r) hinner
  rw [integral_div] at hh
  exact hh.trans (div_le_div_of_nonneg_right (scorePathWindow_averaged x l P hρ T) hr.le)

theorem scoreTimeTranslate_convolution (P Q : Measure ℝ) [IsProbabilityMeasure Q] (s : ℝ) :
    scoreTimeTranslate (scoreTimeConvolution P Q) s =
      scoreTimeConvolution (scoreTimeTranslate P s) Q := by
  unfold scoreTimeTranslate scoreTimeConvolution
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  have he : (P.map (fun t => s+t)).prod Q =
      (P.prod Q).map (Prod.map (fun t=>s+t) id) := by
    have h := Measure.map_prod_map P Q (by fun_prop : Measurable (fun t : ℝ=>s+t)) measurable_id
    simpa only [Measure.map_id] using h
  rw [he,Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext p
  simp [Prod.map]
  ring

theorem scoreSquareDensity_translate (ψ : ℝ→ℝ) (hψ : Continuous ψ) (s : ℝ) :
    scoreTimeTranslate (scoreSquareDensity ψ 0) s = scoreSquareDensity ψ s := by
  unfold scoreTimeTranslate scoreSquareDensity
  ext A hA
  have hshift : Measurable (fun a : ℝ=>s+a) := by fun_prop
  rw [Measure.map_apply hshift hA, withDensity_apply _ (hshift hA), withDensity_apply _ hA,
    ← lintegral_indicator (hshift hA),← lintegral_indicator hA]
  let f : ℝ → ENNReal := A.indicator (fun t=>ENNReal.ofReal ((ψ (s-t))^2))
  have hf : Measurable f := (by fun_prop : Measurable (fun t : ℝ=>ENNReal.ofReal ((ψ (s-t))^2))).indicator hA
  have hh := lintegral_map (μ:=volume) hf hshift
  rw [(measurePreserving_add_left volume s).map_eq] at hh
  change _ = ∫⁻ t,f t
  rw [hh]
  apply lintegral_congr
  intro t
  dsimp [f]
  by_cases h : s+t ∈ A <;> simp [Set.indicator, h,show s-(s+t)=0-t by ring]

def scoreWindowAux (Q : ℕ→Measure ℝ) (J : ℕ) (Pstar : Measure ℝ) : ℕ→Measure ℝ
  | 0 => Pstar
  | k+1 => scoreTimeConvolution (scoreWindowAux Q J Pstar k) (Q (J-k))

def scoreWindows (Q : ℕ→Measure ℝ) (J : ℕ) (Pstar : Measure ℝ) (j : ℕ) : Measure ℝ :=
  scoreWindowAux Q J Pstar (J-j)

theorem scoreWindows_last (Q : ℕ→Measure ℝ) (J : ℕ) (Pstar : Measure ℝ) :
    scoreWindows Q J Pstar J = Pstar := by simp [scoreWindows,scoreWindowAux]

theorem scoreWindows_prev (Q : ℕ→Measure ℝ) (J : ℕ) (Pstar : Measure ℝ) {j : ℕ} (hj : j< J) :
    scoreWindows Q J Pstar j =
      scoreTimeConvolution (scoreWindows Q J Pstar (j+1)) (Q (j+1)) := by
  unfold scoreWindows
  rw [show J-j=J-(j+1)+1 by omega, scoreWindowAux,show J-(J-(j+1))=j+1 by omega]

instance scoreWindowAux_probability (Q : ℕ→Measure ℝ) [∀ j,IsProbabilityMeasure (Q j)]
    (J : ℕ) (Pstar : Measure ℝ) [IsProbabilityMeasure Pstar] (k : ℕ) :
    IsProbabilityMeasure (scoreWindowAux Q J Pstar k) := by
  induction k with
  | zero => exact ‹IsProbabilityMeasure Pstar›
  | succ k ih =>
    let := ih
    change IsProbabilityMeasure (scoreTimeConvolution (scoreWindowAux Q J Pstar k) (Q (J-k)))
    infer_instance

instance scoreWindows_probability (Q : ℕ→Measure ℝ) [∀ j,IsProbabilityMeasure (Q j)]
    (J : ℕ) (Pstar : Measure ℝ) [IsProbabilityMeasure Pstar] (j : ℕ) :
    IsProbabilityMeasure (scoreWindows Q J Pstar j) := by
  unfold scoreWindows
  infer_instance

theorem scoreVectorConvolve_probability (Q : Measure ℝ) [IsProbabilityMeasure Q]
    (μ : ℝ → ι → ℝ) (hμ : Continuous μ) (hprob : ∀ t i,0≤ μ t i)
    (hmass : ∀ t,∑ i,μ t i=1) (s : ℝ) :
    (∀ i,0≤ scoreVectorConvolve Q μ s i) ∧ ∑ i,scoreVectorConvolve Q μ s i=1 := by
  classical
  constructor
  · exact fun i=>integral_nonneg fun t=>hprob (s+t) i
  · unfold scoreVectorConvolve scoreScalarConvolve
    rw [← integral_finsetSum]
    · simp [hmass]
    · intro i _
      apply (integrable_const (1:ℝ)).mono'
        (((continuous_apply i).comp hμ).comp (by fun_prop)).aestronglyMeasurable
      exact Eventually.of_forall fun t=>by
        change |μ (s+t) i|≤ 1
        rw [abs_of_nonneg (hprob _ _)]
        exact (single_le_sum (f:=μ (s+t)) (fun j _=>hprob (s+t) j) (mem_univ i)).trans_eq (hmass _)

def scoreAverages (Q : ℕ→Measure ℝ) (μ₁ : ℝ→ι→ℝ) : ℕ→ℝ→ι→ℝ
  | 0 => μ₁
  | j+1 => scoreVectorConvolve (Q (j+1)) (scoreAverages Q μ₁ j)

theorem scoreAverages_properties (Q : ℕ→Measure ℝ) [∀ j,IsProbabilityMeasure (Q j)]
    (μ₁ : ℝ→ι→ℝ) (hμ : Continuous μ₁) (hprob : ∀ t i,0≤ μ₁ t i)
    (hmass : ∀ t,∑ i,μ₁ t i=1) (j : ℕ) :
    Continuous (scoreAverages Q μ₁ j) ∧
      (∀ t i,0≤ scoreAverages Q μ₁ j t i) ∧ (∀ t,∑ i,scoreAverages Q μ₁ j t i=1) := by
  classical
  induction j with
  | zero => exact ⟨hμ,hprob,hmass⟩
  | succ j ih =>
    obtain ⟨hc,hp,hm⟩ := ih
    have hb (t i : _) : |scoreAverages Q μ₁ j t i|≤ 1 := by
      rw [abs_of_nonneg (hp t i)]
      exact (single_le_sum (f:=scoreAverages Q μ₁ j t) (fun k _=>hp t k) (mem_univ i)).trans_eq (hm t)
    exact ⟨scoreVectorConvolve_continuous _ _ hc hb,
      fun t=> (scoreVectorConvolve_probability _ _ hc hp hm t).1,
      fun t=> (scoreVectorConvolve_probability _ _ hc hp hm t).2⟩

def scoreFinalVector (M : Matrix ι ι ℝ) (fₛ N : ℝ→ℝ) (μ : ℝ→ι→ℝ) (t : ℝ) : ι→ℝ :=
  fun i => fₛ ((M *ᵥ μ t) i)/N (∑ j,fₛ ((M *ᵥ μ t) j))

theorem scoreFinalVector_continuous (M : Matrix ι ι ℝ) (fₛ N : ℝ→ℝ) (μ : ℝ→ι→ℝ)
    (hf : Continuous fₛ) (hN : Continuous N) (hμ : Continuous μ) (hNpos : ∀ t,0< N t) :
    Continuous (scoreFinalVector M fₛ N μ) := by
  unfold scoreFinalVector Matrix.mulVec dotProduct
  apply continuous_pi
  intro i
  apply Continuous.div (by fun_prop) (by fun_prop)
  exact fun t=> (hNpos _).ne'

theorem scoreFinalVector_mass (M : Matrix ι ι ℝ) (fₛ N : ℝ→ℝ) (μ : ℝ→ι→ℝ)
    (hf : ∀ t,0≤ fₛ t) (hNpos : ∀ t,0< N t) (hNm : ∀ t,t≤ N t) (s : ℝ) :
    (∀ i,0≤ scoreFinalVector M fₛ N μ s i) ∧ scoreMass (scoreFinalVector M fₛ N μ s)≤ 1 := by
  have hn (i : ι) : 0≤ scoreFinalVector M fₛ N μ s i :=
    div_nonneg (hf _) (hNpos _).le
  refine ⟨hn,?_⟩
  unfold scoreMass
  simp_rw [abs_of_nonneg (hn _)]
  unfold scoreFinalVector
  rw [← sum_div]
  exact (div_le_one (hNpos _)).mpr (hNm _)

theorem scoreScalarConvolve_translate (P : Measure ℝ) (f : ℝ→ℝ) (hf : Continuous f) (s a : ℝ) :
    scoreScalarConvolve (scoreTimeTranslate P a) f s = scoreScalarConvolve P f (s+a) := by
  unfold scoreScalarConvolve scoreTimeTranslate
  have hmeas : AEStronglyMeasurable (fun t : ℝ=>f (s+t)) (P.map (fun t=>a+t)) := by fun_prop
  rw [integral_map (by fun_prop : AEMeasurable (fun t : ℝ=>a+t) P) hmeas]
  simp_rw [add_assoc]

theorem scoreTransportConditional_moving_eq (Q : Measure ℝ) [IsProbabilityMeasure Q]
    {M : Matrix ι ι ℝ} (hM : M.IsSymm) (y : ℝ→ι→ℝ) (hy : Continuous y)
    {B : ℝ} (hB : 0≤ B) (hb : ∀ t i,|y t i|≤ B) (s : ℝ) :
    scoreTransportConditional (scoreTimeTranslate Q s) M y =
      scoreScalarConvolve Q (fun t=>scoreEnergy M (y t)) s -
        scoreEnergy M (scoreVectorConvolve Q y s) := by
  rw [scoreTransportConditional_eq _ hM y (scoreContinuous_integrable _ y hy hb)
    (scoreEnergy_integrable _ M y hy hB hb), ← scoreScalarConvolve_eq Q _ (scoreEnergy_continuous M y hy),
    scoreVectorConvolve_eq Q y hy]

theorem scoreTransportConditional_moving_continuous (Q : Measure ℝ) [IsProbabilityMeasure Q]
    {M : Matrix ι ι ℝ} (hM : M.IsSymm) (hMabs : ∀ i j,|M i j|≤ 1)
    (y : ℝ→ι→ℝ) (hy : Continuous y) {B : ℝ} (hB : 0≤ B) (hb : ∀ t i,|y t i|≤ B) :
    Continuous (fun s=>scoreTransportConditional (scoreTimeTranslate Q s) M y) := by
  simp_rw [scoreTransportConditional_moving_eq Q hM y hy hB hb]
  exact (scoreScalarConvolve_continuous Q _ (scoreEnergy_continuous M y hy)
    (fun t=>scoreEnergy_abs_le_card hMabs _ hB (hb t))).sub
      (scoreEnergy_continuous M _ (scoreVectorConvolve_continuous Q y hy hb))

theorem scoreTransportConditional_moving_bound (Q : Measure ℝ) [IsProbabilityMeasure Q]
    {M : Matrix ι ι ℝ} (hM : M.IsSymm) (hMabs : ∀ i j,|M i j|≤ 1)
    (y : ℝ→ι→ℝ) (hy : Continuous y) {B : ℝ} (hB : 0≤ B) (hb : ∀ t i,|y t i|≤ B) (s : ℝ) :
    |scoreTransportConditional (scoreTimeTranslate Q s) M y|≤ 2*(Fintype.card ι:ℝ)^2*B^2 := by
  rw [scoreTransportConditional_moving_eq Q hM y hy hB hb]
  have h1 := scoreScalarConvolve_abs_le Q _ (fun t=>scoreEnergy_abs_le_card hMabs _ hB (hb t)) s
  have h2 := scoreEnergy_abs_le_card hMabs (scoreVectorConvolve Q y s) hB
    (fun i=>scoreScalarConvolve_abs_le Q _ (fun t=>hb t i) s)
  exact (abs_sub _ _).trans (by linarith)

theorem scoreTransportScale_moving_continuous (P Q : Measure ℝ) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {M : Matrix ι ι ℝ} (hM : M.IsSymm) (hMabs : ∀ i j,|M i j|≤ 1)
    (y : ℝ→ι→ℝ) (hy : Continuous y) {B : ℝ} (hB : 0≤ B) (hb : ∀ t i,|y t i|≤ B) :
    Continuous (fun s=>scoreTransportScale (scoreTimeTranslate P s) Q M y) := by
  have hcont := scoreTransportConditional_moving_continuous Q hM hMabs y hy hB hb
  have heq (s : ℝ) :
      scoreTransportScale (scoreTimeTranslate P s) Q M y =
        scoreScalarConvolve P (fun t=>scoreTransportConditional (scoreTimeTranslate Q t) M y) s :=
    (scoreScalarConvolve_eq P _ hcont s).symm
  simp_rw [heq]
  exact scoreScalarConvolve_continuous P _ hcont (scoreTransportConditional_moving_bound Q hM hMabs y hy hB hb)

def scoreEarlyVector {M : Matrix ι ι ℝ} (hM : M.IsSymm)
    (hM₀ : ∀ i j,0≤ M i j) (hM₁ : ∀ i j,M i j≤ 1)
    {η : ℝ} (hη : 0<η) (lam : ℕ→ℝ) (hlam : ∀ j,0≤ lam j)
    (μ : ℕ→ℝ→ι→ℝ) (j : ℕ) (t : ℝ) : ι→ℝ :=
  scoreMap hM hM₀ hM₁ (show 0<η/((j:ℝ)+2)^2 by positivity) (hlam j) (μ j t)

theorem scoreEarlyVector_properties {M : Matrix ι ι ℝ} (hM : M.IsSymm)
    (hM₀ : ∀ i j,0≤ M i j) (hM₁ : ∀ i j,M i j≤ 1)
    {η : ℝ} (hη : 0<η) (lam : ℕ→ℝ) (hlam : ∀ j,0≤ lam j)
    (hLam : ∀ j,4≤ lam j*(η/((j:ℝ)+2)^2))
    (μ : ℕ→ℝ→ι→ℝ) (hμ : ∀ j,Continuous (μ j))
    (hprob : ∀ j t i,0≤ μ j t i) (hm : ∀ j t,∑ i,μ j t i=1) (j : ℕ) :
    Continuous (scoreEarlyVector hM hM₀ hM₁ hη lam hlam μ j) ∧
      (∀ t,scoreMass (scoreEarlyVector hM hM₀ hM₁ hη lam hlam μ j t)≤ 4) ∧
      (∀ t,‖M *ᵥ (scoreEarlyVector hM hM₀ hM₁ hη lam hlam μ j t-μ j t)‖≤ 2*(η/((j:ℝ)+2)^2)) := by
  refine ⟨(scoreMap_smooth hM hM₀ hM₁ (by positivity) (hlam j)).continuous.comp (hμ j),?_,?_⟩
  · intro t
    have h := scoreSolution_mass_score hM (by positivity : 0<η/((j:ℝ)+2)^2) (hLam j)
      (hprob j t) (hm j t)
      (scoreSolutionMap hM hM₀ hM₁ (by positivity) (hlam j) (μ j t))
    have hn : 0≤ scoreMass (scoreSolutionMap hM hM₀ hM₁
      (show 0<η/((j:ℝ)+2)^2 by positivity) (hlam j) (μ j t)).v :=
      sum_nonneg fun _ _=>abs_nonneg _
    exact (le_add_of_nonneg_right hn).trans h.1
  · intro t
    have h := scoreSolution_mass_score hM (by positivity : 0<η/((j:ℝ)+2)^2) (hLam j)
      (hprob j t) (hm j t)
      (scoreSolutionMap hM hM₀ hM₁ (by positivity) (hlam j) (μ j t))
    exact (pi_norm_le_iff_of_nonneg (by positivity)).mpr h.2

def scoreEarlyLoss (P Q : ℕ→Measure ℝ) (J : ℕ) (M : Matrix ι ι ℝ)
    (y : ℕ→ℝ→ι→ℝ) (s : ℝ) : ℝ :=
  ∑ j ∈ range J,scoreTransportScale (scoreTimeTranslate (P (j+1)) s) (Q (j+1)) M (y j)

theorem scoreEarlyLoss_integral (P Q : ℕ→Measure ℝ)
    [∀ j,IsProbabilityMeasure (P j)] [∀ j,IsProbabilityMeasure (Q j)]
    {M : Matrix ι ι ℝ} (hM : M.IsSymm) (hMabs : ∀ i j,|M i j|≤ 1)
    (μ y : ℕ→ℝ→ι→ℝ) (J : ℕ) {η T : ℝ} (hη : 0≤ η) (hT : 0≤ T)
    (hP : ∀ j< J,P j=scoreTimeConvolution (P (j+1)) (Q (j+1)))
    (hnext : ∀ j< J, μ (j+1)=scoreVectorConvolve (Q (j+1)) (μ j))
    (hμ : ∀ j,Continuous (μ j)) (hy : ∀ j,Continuous (y j))
    (hm : ∀ j t,scoreMass (y j t)≤ 4)
    (hprob : ∀ j t i,0≤ μ j t i) (hprobmass : ∀ j t,∑ i,μ j t i=1)
    (herr : ∀ j< J,∀ t,‖M *ᵥ (y j t-μ j t)‖≤ 2*(η/((j:ℝ)+2)^2)) :
    (∫ s in Set.Icc 0 T,scoreEarlyLoss P Q J M y s) ≥
      (∫ s in Set.Icc 0 T,scoreScalarConvolve (P J) (fun t=>1-scoreEnergy M (μ J t)) s) -
      (∫ s in Set.Icc 0 T,scoreScalarConvolve (P 0) (fun t=>1-scoreEnergy M (μ 0 t)) s)
      -20*η*T := by
  classical
  let A := fun j s=>scoreScalarConvolve (P j) (fun t=>scoreEnergy M (μ j t)) s
  let D := fun j s=>scoreScalarConvolve (P j) (fun t=>1-scoreEnergy M (μ j t)) s
  let R := volume.restrict (Set.Icc (0:ℝ) T)
  have hμb (j : ℕ) (t : ℝ) (i : ι) : |μ j t i|≤ 1 := by
    rw [abs_of_nonneg (hprob j t i)]
    exact (single_le_sum (f:=μ j t) (fun k _=>hprob j t k) (mem_univ i)).trans_eq (hprobmass j t)
  have hyb (j : ℕ) (t : ℝ) (i : ι) : |y j t i|≤ 4 :=
    (single_le_sum (f:=fun k=>|y j t k|) (fun _ _=>abs_nonneg _) (mem_univ i)).trans (hm j t)
  have hAcont (j : ℕ) : Continuous (A j) := scoreScalarConvolve_continuous (P j) _
    (scoreEnergy_continuous M (μ j) (hμ j))
    (fun t=>scoreEnergy_abs_le_card hMabs _ zero_le_one (hμb j t))
  have hAeq (j : ℕ) (s : ℝ) : D j s=1-A j s := by
    unfold D A scoreScalarConvolve
    rw [integral_sub (integrable_const _) ?_]
    · simp
    · apply (integrable_const ((Fintype.card ι:ℝ)^2*1^2)).mono'
        ((scoreEnergy_continuous M (μ j) (hμ j)).comp (by fun_prop)).aestronglyMeasurable
      exact Eventually.of_forall fun t=>scoreEnergy_abs_le_card hMabs _ zero_le_one (hμb j (s+t))
  have hlower (s : ℝ) : scoreEarlyLoss P Q J M y s≥ D J s-D 0 s-20*η := by
    let P' := fun j=>scoreTimeTranslate (P j) s
    have hP' : ∀ j< J,P' j=scoreTimeConvolution (P' (j+1)) (Q (j+1)) := by
      intro j hj
      unfold P'
      rw [hP j hj,scoreTimeTranslate_convolution]
    have h := scoreTransport_telescope P' Q hM hMabs μ y J hη hP' hnext hμ hy hm hprob hprobmass herr
    have heq (j : ℕ) : (∫ t,scoreEnergy M (μ j t) ∂P' j)=A j s :=
      (scoreScalarConvolve_eq (P j) _ (scoreEnergy_continuous M _ (hμ j)) s).symm
    rw [heq 0,heq J] at h
    rw [hAeq 0,hAeq J]
    change scoreEarlyLoss P Q J M y s ≥ A 0 s-A J s-20*η at h
    linarith
  have hDint (j : ℕ) : Integrable (D j) R := by
    have heq : D j = fun s=>1-A j s := funext (hAeq j)
    rw [heq]
    exact (continuous_const.sub (hAcont j)).continuousOn.integrableOn_compact isCompact_Icc
  have hE : Integrable (scoreEarlyLoss P Q J M y) R := by
    unfold scoreEarlyLoss
    apply integrable_finsetSum
    intro j _
    exact (scoreTransportScale_moving_continuous (P (j+1)) (Q (j+1)) hM hMabs _
      (hy j) (by norm_num) (hyb j)).continuousOn.integrableOn_compact isCompact_Icc
  have hh := integral_mono ((hDint J).sub (hDint 0) |>.sub (integrable_const (20*η))) hE hlower
  rw [integral_sub' ((hDint J).sub (hDint 0)) (integrable_const (20*η)),
    integral_sub' (hDint J) (hDint 0),integral_const] at hh
  have hLen : R.real Set.univ=T := by
    dsimp [R]
    rw [measureReal_restrict_apply MeasurableSet.univ,Set.univ_inter,Real.volume_real_Icc_of_le hT,sub_zero]
  rw [hLen,smul_eq_mul] at hh
  change _ ≥ (∫ s,D J s ∂R)-(∫ s,D 0 s ∂R)-20*η*T
  linarith

def scoreTransportRho [DecidableEq ι] (P Q : ℕ→Measure ℝ) (J : ℕ)
    (M : Matrix ι ι ℝ) (y : ℕ→ℝ→ι→ℝ) (ψstar : ℝ→ℝ) (ystar : ℝ→ι→ℝ)
    (τ n ν T : ℝ) : ℝ :=
  Real.exp (-τ*(n*(∫ s in Set.Icc 0 T,scoreEarlyLoss P Q J M y s) +
    n^(1+ν)*(∫ s in Set.Icc 0 T,scoreTransportConditional (scoreSquareDensity ψstar s)
      (1 : Matrix ι ι ℝ) ystar)))

def scoreDisplacement (ψ : ℝ→ℝ) (y : ℝ→ι→ℝ) (T : ℝ) : ℝ :=
  ∑ i,(scorePosition ψ y T i-scorePosition ψ y 0 i)^2



theorem scoreTransport_bound {G : Type*} [Fintype G] [DecidableEq G] [PseudoMetricSpace G]
    (x : G) (l : List (ℝ × G)) (hl : l.Pairwise (fun a b=>a.1≤ b.1))
    (Q : ℕ→Measure ℝ) [∀ j,IsProbabilityMeasure (Q j)] (J : ℕ)
    (ψ₁ ψstar : ℝ→ℝ) (hψ₁ : ContDiff ℝ 1 ψ₁) (hψstar : ContDiff ℝ 1 ψstar)
    (hc₁ : HasCompactSupport ψ₁) (hcstar : HasCompactSupport ψstar)
    (hm₁ : ∫ t,(ψ₁ t)^2=1) (hmstar : ∫ t,(ψstar t)^2=1)
    {L n η ρstar T Tstar τ ν δ q₀ Vstar : ℝ}
    (hL : 0< L) (hn : 0< n) (hη : 0<η) (hρstar : 0<ρstar) (hρT : ρstar≤ T)
    (hT : 2≤ T) (hTT : T≤ Tstar) (hτ : 0≤ τ)
    (hV : scorePathTotalJump x l≤ Vstar)
    (hψ₁s : ∀ t,L/n< |t|→ψ₁ t=0) (hψstars : ∀ t,ρstar< |t|→ψstar t=0)
    (hq : q₀+3*δ≤ 4/5)
    (fₛ N : ℝ→ℝ) (hf : Continuous fₛ) (hN : Continuous N)
    (hf0 : ∀ t,0≤ fₛ t) (hNpos : ∀ t,0< N t) (hNm : ∀ t,t≤ N t)
    (lam : ℕ→ℝ) (hlam : ∀ j,0≤ lam j) (hLam : ∀ j,4≤ lam j*(η/((j:ℝ)+2)^2))
    (hnear : let M : Matrix G G ℝ := Matrix.of (scoreKernel (L^2))
     let μ := scoreAverages Q (scorePathProbability x l (scoreSquareDensity ψ₁ 0))
     ∀ a b, |a-b|≤ 2*ρstar →
      |scoreConcentration M (μ J a)-scoreConcentration M (μ J b)|≤ δ) :
    let M : Matrix G G ℝ := Matrix.of (scoreKernel (L^2))
    let hM : M.IsSymm := by ext i j; exact scoreKernel_symm (L^2) j i
    let μ := scoreAverages Q (scorePathProbability x l (scoreSquareDensity ψ₁ 0))
    let P := scoreWindows Q J (scoreSquareDensity ψstar 0)
    let y := scoreEarlyVector hM (scoreKernel_nonneg (L^2)) (scoreKernel_le_one (L^2))
      hη lam hlam μ
    let ystar := scoreFinalVector M fₛ N (μ J)
    Real.log (scoreTransportRho P Q J M y ψstar ystar τ n ν T) ≤
      τ*(20*Tstar*η*n + 2*Vstar/L -
        (ρstar/5)*n*(if min (scoreConcentration M (μ J 0)) (scoreConcentration M (μ J T))≤ q₀+2*δ
                    then 1 else 0) -
        scoreTransportConstant ψstar Tstar*n^(1+ν)*scoreDisplacement ψstar ystar T) := by
  classical
  intro M hM μ P y ystar
  let Q₁ := scoreSquareDensity ψ₁ 0
  let Pstar := scoreSquareDensity ψstar 0
  have hM₀ (i j : G) : 0≤ M i j := scoreKernel_nonneg (L^2) i j
  have hM₁ (i j : G) : M i j≤ 1 := scoreKernel_le_one (L^2) i j
  have hMabs (i j : G) : |M i j|≤ 1 := by rw [abs_of_nonneg (hM₀ i j)]; exact hM₁ i j
  let : IsProbabilityMeasure Q₁ := scoreSquareDensity_probability ψ₁ hψ₁.continuous hc₁ hm₁ 0
  let : IsProbabilityMeasure Pstar := scoreSquareDensity_probability ψstar hψstar.continuous hcstar hmstar 0
  let : ∀ j,IsProbabilityMeasure (P j) := fun j=>scoreWindows_probability Q J Pstar j
  have hμprop (j : ℕ) := scoreAverages_properties Q (scorePathProbability x l Q₁)
    (scorePathProbability_density_continuous x l ψ₁ hψ₁.continuous hc₁)
    (scorePathProbability_nonneg x l Q₁) (scorePathProbability_mass x l Q₁) j
  have hyprop (j : ℕ) := scoreEarlyVector_properties hM hM₀ hM₁ hη lam hlam hLam μ
    (fun j=>(hμprop j).1) (fun j=>(hμprop j).2.1) (fun j=>(hμprop j).2.2) j
  have hP (j : ℕ) (hj : j< J) : P j=scoreTimeConvolution (P (j+1)) (Q (j+1)) :=
    scoreWindows_prev Q J Pstar hj
  have hlow := scoreEarlyLoss_integral P Q hM hMabs μ y J hη.le (by linarith : 0≤ T)
    hP (fun _ _=>rfl) (fun j=>(hμprop j).1) (fun j=>(hyprop j).1)
    (fun j=>(hyprop j).2.1) (fun j=>(hμprop j).2.1) (fun j=>(hμprop j).2.2)
    (fun j _=>(hyprop j).2.2)
  have hfirst := scorePathFirstLoss x l hl (P 0) ψ₁ hψ₁ hc₁ hm₁
    (show 0≤ L/n by positivity) (sq_pos_of_pos hL) hψ₁s T
  have hfirst' : (∫ s in Set.Icc 0 T,scoreScalarConvolve (P 0)
      (fun t=>1-scoreEnergy M (μ 0 t)) s)≤ 2*Vstar/(n*L) := by
    apply hfirst.trans
    have hh : 2*(L/n)*scorePathTotalJump x l/L^2=2*scorePathTotalJump x l/(n*L) := by
      field_simp
    rw [hh]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  have hPstarSupp := scoreSquareDensity_support ψstar hψstar.continuous hψstars
  let μshift := fun t=>μ J (t+1/2)
  have hshiftnear (a b : ℝ) (hab : |a-b|≤ 2*ρstar) :
    |scoreConcentration M (μshift a)-scoreConcentration M (μshift b)|≤ δ := by
    apply hnear
    rwa [show a+1/2-(b+1/2)=a-b by ring]
  have hlast := scoreEndpointLoss_gain Pstar hM₀ hM₁ μshift
    ((hμprop J).1.comp (by fun_prop)) (fun t=>(hμprop J).2.1 (t+1/2))
    (fun t=>(hμprop J).2.2 (t+1/2)) hρstar.le hρT hPstarSupp hq hshiftnear
  have heqD : scoreEndpointLoss Pstar M μshift =
      scoreScalarConvolve (P J) (fun t=>1-scoreEnergy M (μ J t)) := by
    funext s
    rw [show P J=Pstar from scoreWindows_last Q J Pstar]
    unfold scoreEndpointLoss scoreScalarConvolve
    apply integral_congr_ae
    filter_upwards with a
    dsimp [μshift]
    rw [show s-1/2+a+1/2=s+a by ring]
  rw [heqD] at hlast
  dsimp [μshift] at hlast
  simp only [show -(1:ℝ)/2+1/2=0 by ring,show T-1/2+1/2=T by ring] at hlast
  let bad : ℝ := if min (scoreConcentration M (μ J 0)) (scoreConcentration M (μ J T))≤ q₀+2*δ then 1 else 0
  have hlow' : (ρstar/5)*bad-2*Vstar/(n*L)-20*η*T ≤
      ∫ s in Set.Icc 0 T,scoreEarlyLoss P Q J M y s := by
    change (ρstar/5)*bad ≤ _ at hlast
    linarith
  have hystar : Continuous ystar := scoreFinalVector_continuous M fₛ N (μ J) hf hN
    (hμprop J).1 hNpos
  have hysb (t : ℝ) (i : G) : |ystar t i|≤ 1 :=
    (single_le_sum (f:=fun j=>|ystar t j|) (fun j _=>abs_nonneg _) (mem_univ i)).trans
      (scoreFinalVector_mass M fₛ N (μ J) hf0 hNpos hNm t).2
  let variance := ∫ s in Set.Icc 0 T,scoreTransportConditional (scoreSquareDensity ψstar s)
    (1 : Matrix G G ℝ) ystar
  let I := 4*∫ t,(deriv ψstar t)^2
  have hI : 0≤ I := by
    dsimp [I]
    exact mul_nonneg (by norm_num) (integral_nonneg fun _=>sq_nonneg _)
  have hvariance : 0≤ variance := by
    apply integral_nonneg
    intro s
    let := scoreSquareDensity_probability ψstar hψstar.continuous hcstar hmstar s
    have hyi := scoreContinuous_integrable (scoreSquareDensity ψstar s) ystar hystar hysb
    have hysq (i : G) : Integrable (fun t=>(ystar t i)^2) (scoreSquareDensity ψstar s) := by
      have hmeas : AEStronglyMeasurable (fun t=>(ystar t i)^2) (scoreSquareDensity ψstar s) := by fun_prop
      apply (integrable_const (1:ℝ)).mono' hmeas
      exact Eventually.of_forall fun t=>by
        rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),← sq_abs (ystar t i)]
        simpa using pow_le_pow_left₀ (abs_nonneg _) (hysb t i) 2
    change 0 ≤ scoreTransportConditional (scoreSquareDensity ψstar s) (1 : Matrix G G ℝ) ystar
    rw [scoreTransportConditional_variance _ ystar hyi hysq]
    exact sum_nonneg fun i _=>integral_nonneg fun _=>sq_nonneg _
  have hd : scoreDisplacement ψstar ystar T ≤ T*I*variance :=
    scorePosition_integrated_variance ψstar hψstar hcstar hmstar ystar hystar zero_le_one hysb (by linarith)
  have hc1 : scoreTransportConstant ψstar Tstar*scoreDisplacement ψstar ystar T ≤ variance := by
    have hp : 0<1+Tstar*I := by have := mul_nonneg (by linarith : 0≤ Tstar) hI; linarith
    have hdd : scoreDisplacement ψstar ystar T ≤ (1+Tstar*I)*variance :=
      hd.trans (mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg (sub_nonneg.mpr hTT) hI]) hvariance)
    change (1/(1+Tstar*I))*scoreDisplacement ψstar ystar T ≤ variance
    rw [one_div,← div_eq_inv_mul]
    exact (div_le_iff₀ hp).mpr (by linarith)
  unfold scoreTransportRho
  rw [Real.log_exp]
  have hnL : 0< n*L := mul_pos hn hL
  have he : n*(2*Vstar/(n*L))=2*Vstar/L := by field_simp
  have hE := mul_le_mul_of_nonneg_left hlow' hn.le
  have hVar := mul_le_mul_of_nonneg_left hc1 (Real.rpow_nonneg hn.le (1+ν))
  have hTη := mul_le_mul_of_nonneg_left hTT (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤ 20) hη.le) hn.le)
  change -τ*(n*(∫ s in Set.Icc 0 T,scoreEarlyLoss P Q J M y s)+n^(1+ν)*variance) ≤
    τ*(20*Tstar*η*n+2*Vstar/L-(ρstar/5)*n*bad-scoreTransportConstant ψstar Tstar*n^(1+ν)*
      scoreDisplacement ψstar ystar T)
  rw [neg_mul,← mul_neg]
  apply mul_le_mul_of_nonneg_left ?_ hτ
  rw [← he]
  nlinarith

theorem scoreSolution_v_positive_support_signed {G : Type*} [Fintype G] [PseudoMetricSpace G]
    {r η lam : ℝ} (hr : 0< r) (hη : 0<η) {μ : G→ℝ}
    (a : ScoreSolution (Matrix.of (scoreKernel r)) (scoreFunction η lam) μ)
    (j : G) (hj : 0< a.v j) :
    ∃ k,μ k≠0 ∧ dist j k<2*r := by
  classical
  let M : Matrix G G ℝ := Matrix.of (scoreKernel r)
  have hy (k : G) : 0≤ a.y k := by rw [a.eqY]; exact scoreFunction_nonneg _ _ _
  have hw : 0<(M *ᵥ (μ-a.y)) j := by
    by_contra! hh
    have hz := scoreFunction_zero (lam:=lam) hη (by linarith : (M *ᵥ (μ-a.y)) j ≤ η/2)
    rw [a.eqV,scoreFOdd,hz] at hj
    linarith [scoreFunction_nonneg η lam (-((M *ᵥ (μ-a.y)) j))]
  have hpos : 0<(M *ᵥ μ) j := by
    have hmy : 0≤ (M *ᵥ a.y) j := sum_nonneg fun k _=>mul_nonneg (scoreKernel_nonneg _ _ _) (hy k)
    rw [mulVec_sub,Pi.sub_apply] at hw
    linarith
  have hb : ∃ k,0< M j k*μ k := by
    by_contra! hh
    exact (not_lt_of_ge (show (M *ᵥ μ) j≤ 0 from sum_nonpos fun k _=>hh k)) hpos
  obtain ⟨k,hk⟩ := hb
  refine ⟨k,by intro h; simp [h] at hk,?_⟩
  apply scoreKernel_pos_dist hr
  by_contra! hh
  change 0 < scoreKernel r j k*μ k at hk
  have hz : scoreKernel r j k=0 := le_antisymm hh (scoreKernel_nonneg _ _ _)
  rw [hz,zero_mul] at hk
  exact (lt_irrefl 0) hk

theorem scoreSolution_v_positive_support {G : Type*} [Fintype G] [PseudoMetricSpace G]
    {r η lam : ℝ} (hr : 0< r) (hη : 0<η) {μ : G→ℝ}
    (_hμ : ∀ i,0≤ μ i)
    (a : ScoreSolution (Matrix.of (scoreKernel r)) (scoreFunction η lam) μ)
    (j : G) (hj : 0< a.v j) :
    ∃ k,μ k≠0 ∧ dist j k<2*r :=
  scoreSolution_v_positive_support_signed hr hη a j hj

theorem scoreFiniteExtend_in {G : Type*} [DecidableEq G] (S : Finset G) (x : S→ℝ) (i : S) :
    scoreFiniteExtend S x i=x i := by simp [scoreFiniteExtend,i.property]

theorem scoreFiniteExtend_out {G : Type*} [DecidableEq G] (S : Finset G) (x : S→ℝ) {i : G}
    (hi : i∉S) : scoreFiniteExtend S x i=0 := by simp [scoreFiniteExtend,hi]

theorem scoreGlobalAction_sum {G : Type*} [DecidableEq G] [PseudoMetricSpace G]
    (r : ℝ) (x : G→₀ℝ) (S : Finset G) (hs : x.support ⊆ S) (i : G) :
    scoreGlobalAction r x i = ∑ j:S,scoreKernel r i j*x j := by
  unfold scoreGlobalAction
  rw [Finsupp.sum_of_support_subset x hs _ (by intro j; simp)]
  exact (Finset.sum_attach S (fun j=>scoreKernel r i j*x j)).symm

theorem scoreGlobalAction_restrict {G : Type*} [DecidableEq G] [PseudoMetricSpace G]
    (r : ℝ) (x : G→₀ℝ) (S : Finset G) (hs : x.support ⊆ S) (i : S) :
    scoreGlobalAction r x i = ((Matrix.of (scoreKernel (G:=S) r)) *ᵥ (fun j:S=>x j)) i := by
  rw [scoreGlobalAction_sum r x S hs]
  rfl

theorem scoreGlobalSolution_exists_signed {G : Type*} [DecidableEq G] [PseudoMetricSpace G]
    {r η lam : ℝ} (hr : 0< r) (hη : 0<η) (hlam : 0≤ lam)
    (μ : G→₀ℝ)
    (hballs : ∀ k : G,(Metric.ball k (6*r)).Finite) :
    Nonempty (ScoreGlobalSolution r (scoreFunction η lam) μ) := by
  classical
  let S := μ.support.biUnion (fun k=>(hballs k).toFinset)
  have Scontains (i k : G) (hk : μ k≠0) (hd : dist i k<6*r) : i∈S := by
    apply Finset.mem_biUnion.mpr
    exact ⟨k,Finsupp.mem_support_iff.mpr hk, (hballs k).mem_toFinset.mpr hd⟩
  have hμS : μ.support ⊆ S := by
    intro i hi
    exact Scontains i i (Finsupp.mem_support_iff.mp hi) (by rw [dist_self]; positivity)
  let M : Matrix S S ℝ := Matrix.of (scoreKernel r)
  have hM : M.IsSymm := by ext i j; exact scoreKernel_symm r j i
  obtain ⟨a⟩ := scoreSolution_exists hM (scoreKernel_nonneg r) (scoreKernel_le_one r) hη hlam
    (fun i : S=>μ i)
  let y := scoreFiniteExtend S a.y
  let v := scoreFiniteExtend S a.v
  have hyS : y.support ⊆ S := Finsupp.support_onFinset_subset
  have hvS : v.support ⊆ S := Finsupp.support_onFinset_subset
  have hy (i : S) : y i=a.y i := scoreFiniteExtend_in S a.y i
  have hv (i : S) : v i=a.v i := scoreFiniteExtend_in S a.v i
  have hySupp (i : G) (hi : y i≠0) : ∃ k,μ k≠0 ∧ dist i k<4*r := by
    have hiS : i∈S := hyS (Finsupp.mem_support_iff.mpr hi)
    have h := scoreSolution_support_signed hr hη a ⟨i,hiS⟩
      (by rw [← hy]; exact hi)
    obtain ⟨k,hk,hd⟩ := h
    exact ⟨k,hk,hd⟩
  have hvSupp (i : G) (hi : 0< v i) : ∃ k,μ k≠0 ∧ dist i k<2*r := by
    have hiS : i∈S := hvS (Finsupp.mem_support_iff.mpr hi.ne')
    obtain ⟨k,hk,hd⟩ := scoreSolution_v_positive_support_signed hr hη a ⟨i,hiS⟩
      (by rw [← hv]; exact hi)
    exact ⟨k,hk,hd⟩
  have hsubS : (μ-y).support ⊆ S := Finsupp.support_sub.trans
    (Finset.union_subset hμS hyS)
  refine ⟨⟨y,v,fun i=>?_,fun i=>?_⟩⟩
  · by_cases hi : i∈S
    · let j : S := ⟨i,hi⟩
      change y j = _
      rw [hy j,scoreGlobalAction_restrict r v S hvS j]
      simp_rw [hv]
      exact a.eqY j
    · rw [scoreFiniteExtend_out S a.y hi]
      symm
      apply scoreFunction_zero hη
      have hnon : scoreGlobalAction r v i≤ 0 := by
        unfold scoreGlobalAction Finsupp.sum
        apply sum_nonpos
        intro j _
        by_cases hj : 0< v j
        · obtain ⟨k,hk,hd⟩ := hvSupp j hj
          have hdist : 2*r≤ dist i j := by
            by_contra! hdij
            exact hi (Scontains i k hk (by linarith [dist_triangle i j k]))
          simp [scoreKernel_eq_zero hr hdist]
        · exact mul_nonpos_of_nonneg_of_nonpos (scoreKernel_nonneg _ _ _) (le_of_not_gt hj)
      linarith
  · by_cases hi : i∈S
    · let j : S := ⟨i,hi⟩
      change v j = _
      rw [hv j,scoreGlobalAction_restrict r (μ-y) S hsubS j]
      simp_rw [Finsupp.sub_apply,hy]
      exact a.eqV j
    · rw [scoreFiniteExtend_out S a.v hi]
      have hz : scoreGlobalAction r (μ-y) i=0 := by
        unfold scoreGlobalAction Finsupp.sum
        apply sum_eq_zero
        intro j hj
        have hj' : μ j-y j≠0 := Finsupp.mem_support_iff.mp hj
        have hdist : 2*r≤ dist i j := by
          by_contra! hdij
          by_cases hmj : μ j=0
          · have hyj : y j≠0 := by intro h; simp [hmj,h] at hj'
            obtain ⟨k,hk,hjk⟩ := hySupp j hyj
            exact hi (Scontains i k hk (by linarith [dist_triangle i j k]))
          · exact hi (Scontains i j hmj (by linarith))
        simp [scoreKernel_eq_zero hr hdist]
      rw [hz,scoreFOdd]
      simp

theorem scoreGlobalSolution_exists {G : Type*} [DecidableEq G] [PseudoMetricSpace G]
    {r η lam : ℝ} (hr : 0< r) (hη : 0<η) (hlam : 0≤ lam)
    (μ : G→₀ℝ) (_hμ : ∀ i,0≤ μ i)
    (hballs : ∀ k : G,(Metric.ball k (6*r)).Finite) :
    Nonempty (ScoreGlobalSolution r (scoreFunction η lam) μ) :=
  scoreGlobalSolution_exists_signed hr hη hlam μ hballs


theorem scoreGlobalMass_eq {G : Type*} [DecidableEq G]
    (x : G→₀ℝ) (S : Finset G) (hS : x.support ⊆ S) :
    scoreGlobalMass x = scoreMass (fun i:S=>x i) := by
  unfold scoreGlobalMass scoreMass
  rw [Finsupp.sum_of_support_subset x hS _ (by intro; simp)]
  exact (Finset.sum_attach _ (fun i=>|x i|)).symm

def scoreGlobalSolution_restrict {G : Type*} [DecidableEq G] [PseudoMetricSpace G]
    {r : ℝ} {f : ℝ→ℝ} {μ : G→₀ℝ}
    (a : ScoreGlobalSolution r f μ) (S : Finset G)
    (hμ : μ.support⊆S) (hy : a.y.support⊆S) (hv : a.v.support⊆S) :
    ScoreSolution (Matrix.of (scoreKernel (G:=S) r)) f (fun i:S=>μ i) where
  y := fun i=>a.y i
  v := fun i=>a.v i
  eqY := fun i=>by
    rw [a.eqY]
    rw [scoreGlobalAction_restrict r a.v S hv i]
  eqV := fun i=>by
    rw [a.eqV]
    have hsub : (μ-a.y).support ⊆ S :=
      Finsupp.support_sub.trans (Finset.union_subset hμ hy)
    rw [scoreGlobalAction_restrict r (μ-a.y) S hsub i]
    rfl

theorem scoreGlobalSolution_unique {G : Type*} [DecidableEq G] [PseudoMetricSpace G]
    {r : ℝ} {f : ℝ→ℝ} (hf : Monotone f) {μ : G→₀ℝ}
    (a b : ScoreGlobalSolution r f μ) : a=b := by
  classical
  let S := μ.support∪a.y.support∪a.v.support∪b.y.support∪b.v.support
  have hμ : μ.support⊆S := by intro i hi; simp [S,hi]
  have hay : a.y.support⊆S := by intro i hi; simp [S,hi]
  have hav : a.v.support⊆S := by intro i hi; simp [S,hi]
  have hby : b.y.support⊆S := by intro i hi; simp [S,hi]
  have hbv : b.v.support⊆S := by intro i hi; simp [S,hi]
  let A := scoreGlobalSolution_restrict a S hμ hay hav
  let B := scoreGlobalSolution_restrict b S hμ hby hbv
  have hM : (Matrix.of (scoreKernel (G:=S) r)).IsSymm := by ext i j; exact scoreKernel_symm r j i
  have hab := scoreSolution_unique hM hf A B
  have hy : a.y=b.y := by
    ext i
    by_cases hi : i∈S
    · exact congrFun (congrArg ScoreSolution.y hab) ⟨i,hi⟩
    · have ha : a.y i=0 := Finsupp.notMem_support_iff.mp (fun h=>hi (hay h))
      have hb : b.y i=0 := Finsupp.notMem_support_iff.mp (fun h=>hi (hby h))
      rw [ha,hb]
  have hv : a.v=b.v := by
    ext i
    by_cases hi : i∈S
    · exact congrFun (congrArg ScoreSolution.v hab) ⟨i,hi⟩
    · have ha : a.v i=0 := Finsupp.notMem_support_iff.mp (fun h=>hi (hav h))
      have hb : b.v i=0 := Finsupp.notMem_support_iff.mp (fun h=>hi (hbv h))
      rw [ha,hb]
  cases a
  cases b
  congr

theorem scoreGlobalSolution_mass_score {G : Type*} [DecidableEq G] [PseudoMetricSpace G]
    {r η lam : ℝ} (hη : 0<η) (hlam : 4≤ lam*η)
    {μ : G→₀ℝ} (hμ : ∀ i,0≤ μ i) (hm : μ.sum (fun _ a=>a)=1)
    (a : ScoreGlobalSolution r (scoreFunction η lam) μ) :
    scoreGlobalMass a.y+scoreGlobalMass a.v≤ 4 ∧
      ∀ i, |scoreGlobalAction r (a.y-μ) i|≤ 2*η := by
  classical
  have hfinite (S : Finset G) (hμS : μ.support⊆S) (hyS : a.y.support⊆S) (hvS : a.v.support⊆S) :
      scoreGlobalMass a.y+scoreGlobalMass a.v≤ 4 ∧
      ∀ i:S, |scoreGlobalAction r (a.y-μ) i|≤ 2*η := by
    let b := scoreGlobalSolution_restrict a S hμS hyS hvS
    have hM : (Matrix.of (scoreKernel (G:=S) r)).IsSymm := by ext i j; exact scoreKernel_symm r j i
    have hmass : ∑ i:S,μ i=1 := by
      rw [Finsupp.sum_of_support_subset μ hμS _ (by intros; rfl)] at hm
      rw [← Finset.sum_attach] at hm
      exact hm
    have hb := scoreSolution_mass_score hM hη hlam (fun i:S=>hμ i) hmass b
    refine ⟨?_,?_⟩
    · rw [scoreGlobalMass_eq a.y S hyS,scoreGlobalMass_eq a.v S hvS]
      exact hb.1
    · intro i
      have hs : (a.y-μ).support ⊆ S := Finsupp.support_sub.trans (Finset.union_subset hyS hμS)
      rw [scoreGlobalAction_restrict r (a.y-μ) S hs i]
      exact hb.2 i
  let S := μ.support∪a.y.support∪a.v.support
  have hμS : μ.support⊆S := by intro i hi; simp [S,hi]
  have hyS : a.y.support⊆S := by intro i hi; simp [S,hi]
  have hvS : a.v.support⊆S := by intro i hi; simp [S,hi]
  refine ⟨(hfinite S hμS hyS hvS).1,fun i=>?_⟩
  let S' := insert i S
  exact (hfinite S' (hμS.trans (Finset.subset_insert _ _))
    (hyS.trans (Finset.subset_insert _ _)) (hvS.trans (Finset.subset_insert _ _))).2
      ⟨i,Finset.mem_insert_self _ _⟩

theorem scoreGlobalSolution_support_signed {G : Type*} [DecidableEq G] [PseudoMetricSpace G]
    {r η lam : ℝ} (hr : 0< r) (hη : 0<η)
    {μ : G→₀ℝ}
    (a : ScoreGlobalSolution r (scoreFunction η lam) μ) (i : G) (hi : a.y i≠0) :
    ∃ k,μ k≠0 ∧ dist i k<4*r := by
  let S := μ.support∪a.y.support∪a.v.support
  have hμS : μ.support⊆S := by intro j hj; simp [S,hj]
  have hyS : a.y.support⊆S := by intro j hj; simp [S,hj]
  have hvS : a.v.support⊆S := by intro j hj; simp [S,hj]
  let b := scoreGlobalSolution_restrict a S hμS hyS hvS
  obtain ⟨k,hk,hd⟩ := scoreSolution_support_signed hr hη b
    ⟨i,hyS (Finsupp.mem_support_iff.mpr hi)⟩ hi
  exact ⟨k,hk,hd⟩

theorem scoreGlobalSolution_support {G : Type*} [DecidableEq G] [PseudoMetricSpace G]
    {r η lam : ℝ} (hr : 0< r) (hη : 0<η)
    {μ : G→₀ℝ} (_hμ : ∀ i,0≤ μ i)
    (a : ScoreGlobalSolution r (scoreFunction η lam) μ) (i : G) (hi : a.y i≠0) :
    ∃ k,μ k≠0 ∧ dist i k<4*r :=
  scoreGlobalSolution_support_signed hr hη a i hi


theorem scoreGlobalAction_relabel {G : Type*} [PseudoMetricSpace G] (r : ℝ)
    (e : Equiv.Perm G) (he : ∀ i j,dist (e i) (e j)=dist i j)
    (x : G→₀ℝ) (i : G) :
    scoreGlobalAction r (x.mapDomain e) (e i)=scoreGlobalAction r x i := by
  unfold scoreGlobalAction
  rw [Finsupp.sum_mapDomain_index (by intro; simp) (by intros; ring)]
  simp_rw [scoreKernel,he]

theorem scoreGlobalSolution_equivariant {G : Type*} [DecidableEq G] [PseudoMetricSpace G]
    {r : ℝ} {f : ℝ→ℝ} (hf : Monotone f) {μ : G→₀ℝ} (e : Equiv.Perm G)
    (he : ∀ i j,dist (e i) (e j)=dist i j)
    (a : ScoreGlobalSolution r f μ) (b : ScoreGlobalSolution r f (μ.mapDomain e)) :
    b.y = a.y.mapDomain e := by
  let b' : ScoreGlobalSolution r f (μ.mapDomain e) := {
    y := a.y.mapDomain e
    v := a.v.mapDomain e
    eqY := by
      intro i
      obtain ⟨j,rfl⟩ := e.surjective i
      rw [Finsupp.mapDomain_apply_of_injective e.injective,scoreGlobalAction_relabel r e he]
      exact a.eqY j
    eqV := by
      intro i
      obtain ⟨j,rfl⟩ := e.surjective i
      rw [Finsupp.mapDomain_apply_of_injective e.injective,← Finsupp.mapDomain_sub,
        scoreGlobalAction_relabel r e he]
      exact a.eqV j }
  exact congrArg ScoreGlobalSolution.y (scoreGlobalSolution_unique hf b b')

theorem scoreScalarConvolve_density_lipschitz (ψ : ℝ→ℝ) (hψ : ContDiff ℝ 1 ψ)
    (hc : HasCompactSupport ψ) (f : ℝ→ℝ) (hf : Continuous f) (hb : ∀ t,|f t|≤ 1)
    (a b : ℝ) :
    |scoreScalarConvolve (scoreSquareDensity ψ 0) f a -
      scoreScalarConvolve (scoreSquareDensity ψ 0) f b|≤ scoreDensityVariation ψ* |a-b| := by
  let y := fun t (_ : Unit)=>f t
  have hy : Continuous y := by fun_prop
  let F := fun s=>scorePosition ψ y s ()
  have he (s : ℝ) : scoreScalarConvolve (scoreSquareDensity ψ 0) f s = F s := by
    unfold F
    rw [scoreScalarConvolve_eq _ f hf,scoreSquareDensity_translate ψ hψ.continuous,
      scorePosition_eq_average ψ hψ.continuous]
    rfl
  simp_rw [he]
  have hder (s : ℝ) := scorePosition_hasDerivAt ψ hψ hc y hy s ()
  have hbnd (s : ℝ) : ‖deriv F s‖≤ scoreDensityVariation ψ := by
    change ‖deriv (fun s=>scorePosition ψ y s ()) s‖≤ _
    rw [(hder s).deriv,Real.norm_eq_abs]
    unfold scoreDensityVariation
    let g := fun t=> |2*ψ t*deriv ψ t|
    have hg : Continuous g := ((hψ.continuous.const_mul 2).mul (hψ.continuous_deriv le_rfl)).abs
    have hgc : HasCompactSupport g := by
      apply HasCompactSupport.comp_left _ abs_zero
      have hh : HasCompactSupport (fun t=>2*ψ t*deriv ψ t) := by
        have heq : (fun t=>2*ψ t*deriv ψ t) = (fun t=>2*ψ t)*deriv ψ := rfl
        rw [heq]
        exact hc.deriv.mul_left
      exact hh
    have hgi : Integrable g := hg.integrable_of_hasCompactSupport hgc
    have hgs : Integrable (fun t=>g (s-t)) :=
      (volume.measurePreserving_sub_left s).integrable_comp_of_integrable hgi
    refine abs_integral_le_integral_abs.trans ?_
    have hle : (∫ t, |2*ψ (s-t)*deriv ψ (s-t)*y t ()|)≤ ∫ t,g (s-t) := by
      apply integral_mono_of_nonneg (Eventually.of_forall fun _=>abs_nonneg _) hgs
      exact Eventually.of_forall fun t=>by
        change |(2*ψ (s-t)*deriv ψ (s-t))*f t|≤ |2*ψ (s-t)*deriv ψ (s-t)|
        rw [abs_mul]
        exact (mul_le_mul_of_nonneg_left (hb t) (abs_nonneg _)).trans_eq (mul_one _)
    exact hle.trans_eq ((volume.measurePreserving_sub_left s).integral_comp (measurableEmbedding_subLeft s) g)
  exact Convex.norm_image_sub_le_of_norm_deriv_le
    (fun s _=> (hder s).differentiableAt) (fun s _=>hbnd s) convex_univ
    (Set.mem_univ b) (Set.mem_univ a)

theorem scoreMatrixAverages_density_lipschitz {M : Matrix ι ι ℝ}
    (hM₀ : ∀ i j,0≤ M i j) (hM₁ : ∀ i j,M i j≤ 1)
    (ψ : ℝ→ℝ) (hψ : ContDiff ℝ 1 ψ) (hc : HasCompactSupport ψ)
    (hmψ : ∫ t,(ψ t)^2=1)
    (μ : ℝ→ι→ℝ) (hμ : Continuous μ) (hprob : ∀ t i,0≤ μ t i)
    (hm : ∀ t,∑ i,μ t i=1) (a b : ℝ) :
    ‖M *ᵥ scoreVectorConvolve (scoreSquareDensity ψ 0) μ a -
      M *ᵥ scoreVectorConvolve (scoreSquareDensity ψ 0) μ b‖ ≤
      scoreDensityVariation ψ * |a-b| := by
  let Q := scoreSquareDensity ψ 0
  let : IsProbabilityMeasure Q := scoreSquareDensity_probability ψ hψ.continuous hc hmψ 0
  have hcont (i : ι) : Continuous (fun t=>(M *ᵥ μ t) i) := by
    change Continuous (fun t=>∑ j,M i j*μ t j)
    fun_prop
  have hμb (t : ℝ) (i : ι) : |μ t i|≤ 1 := by
    rw [abs_of_nonneg (hprob t i)]
    exact (single_le_sum (f:=μ t) (fun j _=>hprob t j) (mem_univ i)).trans_eq (hm t)
  have hfb (t : ℝ) (i : ι) : |(M *ᵥ μ t) i|≤ 1 := by
    rw [abs_of_nonneg (by exact sum_nonneg fun j _=>mul_nonneg (hM₀ i j) (hprob t j))]
    unfold mulVec dotProduct
    calc
      _ ≤ ∑ j,μ t j := sum_le_sum fun j _=>by simpa using mul_le_mul_of_nonneg_right (hM₁ i j) (hprob t j)
      _ = 1 := hm t
  have he (s : ℝ) (i : ι) : (M *ᵥ scoreVectorConvolve Q μ s) i =
      scoreScalarConvolve Q (fun t=>(M *ᵥ μ t) i) s := by
    change (∑ j,M i j*(∫ t,μ (s+t) j ∂Q)) = ∫ t,∑ j,M i j*μ (s+t) j ∂Q
    rw [integral_finsetSum]
    · simp_rw [integral_const_mul]
    · intro j _
      apply Integrable.const_mul
      exact (integrable_const 1).mono'
        (((continuous_apply j).comp hμ).comp (by fun_prop)).aestronglyMeasurable
        (Eventually.of_forall fun t=>hμb (s+t) j)
  have hnon : 0≤ scoreDensityVariation ψ * |a-b| := by
    unfold scoreDensityVariation
    exact mul_nonneg (integral_nonneg fun _=>abs_nonneg _) (abs_nonneg _)
  apply (pi_norm_le_iff_of_nonneg hnon).mpr
  intro i
  rw [Pi.sub_apply,he a i,he b i,Real.norm_eq_abs]
  exact scoreScalarConvolve_density_lipschitz ψ hψ hc _ (hcont i) (fun t=>hfb t i) a b

theorem scoreConcentration_density_lipschitz {M : Matrix ι ι ℝ}
    (hM₀ : ∀ i j,0≤ M i j) (hM₁ : ∀ i j,M i j≤ 1)
    (ψ : ℝ→ℝ) (hψ : ContDiff ℝ 1 ψ) (hc : HasCompactSupport ψ)
    (hmψ : ∫ t,(ψ t)^2=1)
    (μ : ℝ→ι→ℝ) (hμ : Continuous μ) (hprob : ∀ t i,0≤ μ t i)
    (hm : ∀ t,∑ i,μ t i=1) (a b : ℝ) :
    |scoreConcentration M (scoreVectorConvolve (scoreSquareDensity ψ 0) μ a) -
      scoreConcentration M (scoreVectorConvolve (scoreSquareDensity ψ 0) μ b)| ≤
      scoreDensityVariation ψ * |a-b| := by
  unfold scoreConcentration
  exact (abs_norm_sub_norm_le _ _).trans
    (scoreMatrixAverages_density_lipschitz hM₀ hM₁ ψ hψ hc hmψ μ hμ hprob hm a b)

theorem scoreWordBall_mem {G A : Type*} [Group G] [DecidableEq G] [Fintype A]
    (P : Group.Generators G A) (n : ℕ) (g : G) :
    g∈scoreWordBall P n ↔ P.wordLength g≤ n := by
  unfold scoreWordBall
  constructor
  · intro hg
    obtain ⟨k,hk,hg⟩ := mem_biUnion.mp hg
    obtain ⟨f,_,rfl⟩ := mem_image.mp hg
    exact (P.wordLength_le_iff _).mpr ⟨List.ofFn f,by simpa using (mem_range.mp hk),rfl⟩
  · intro hg
    obtain ⟨w,hw,hprod⟩ := (P.wordLength_le_iff _).mp hg
    exact mem_biUnion.mpr ⟨w.length,mem_range.mpr (by omega),mem_image.mpr
      ⟨w.get,mem_univ _,by rw [List.ofFn_get,hprod]⟩⟩

theorem scoreWordBall_card {G A : Type*} [Group G] [DecidableEq G] [Fintype A]
    (P : Group.Generators G A) (n : ℕ) :
    (scoreWordBall P n).card≤ (2*Fintype.card A+2)^(n+1) := by
  classical
  unfold scoreWordBall
  have h := card_biUnion_le (s:=range (n+1))
    (t:=fun k=>(Finset.univ : Finset (Fin k→A×Bool)).image (fun f=>P.wordProd (List.ofFn f)))
  refine h.trans ?_
  calc
    _ ≤ ∑ k ∈ range (n+1),(2*Fintype.card A)^k := by
      apply sum_le_sum
      intro k _
      exact card_image_le.trans_eq (by simp [Nat.mul_comm])
    _ ≤ (2*Fintype.card A+2)^(n+1) := by
      let d := 2*Fintype.card A
      change (∑ k ∈ range (n+1),d^k)≤ (d+2)^(n+1)
      have hgeo (m : ℕ) : ∑ k ∈ range m,d^k≤ (d+2)^m := by
        induction m with
        | zero => simp
        | succ m ih =>
          rw [sum_range_succ,pow_succ]
          have hd : d^m≤ (d+2)^m := Nat.pow_le_pow_left (by omega) _
          have h2 : 2*(d+2)^m ≤ (d+2)^m*(d+2) := by
            rw [mul_comm 2]
            exact Nat.mul_le_mul_left _ (by omega)
          omega
      exact hgeo _

theorem scoreWordMetric_ball_finite {G A : Type*} [Group G] [Fintype A]
    (P : Group.Generators G A) (k : G) (R : ℝ) :
    letI := P.normedGroup
    (Metric.ball k R).Finite := by
  classical
  let := P.normedGroup
  let S := (scoreWordBall P ⌈R⌉₊).image (fun x=>k*x)
  exact S.finite_toSet.subset (by
    intro i hi
    have hdist : (P.wordLength (i⁻¹*k):ℝ)< R := hi
    have he : P.wordLength (k⁻¹*i)=P.wordLength (i⁻¹*k) := by
      rw [← P.wordLength_inv (k⁻¹*i)]
      congr 1
      group
    have hle : P.wordLength (k⁻¹*i)≤ ⌈R⌉₊ := by
      rw [he]
      exact_mod_cast hdist.le.trans (Nat.le_ceil R)
    exact mem_image.mpr ⟨k⁻¹*i,(scoreWordBall_mem P _ _).mpr hle,by group⟩)

theorem scoreScaleSquareRoot_support (ψ : ℝ→ℝ) (hψ : ∀ t,1< |t|→ψ t=0)
    {ρ : ℝ} (hρ : 0<ρ) (t : ℝ) (ht : ρ< |t|) :
    scoreScaleSquareRoot ψ ρ t=0 := by
  unfold scoreScaleSquareRoot
  rw [hψ _ (by rw [abs_div,abs_of_pos hρ]; exact (lt_div_iff₀ hρ).mpr (by simpa using ht)),zero_div]

theorem scoreScaleSquareRoot_compact (ψ : ℝ→ℝ) (hψ : ∀ t,1< |t|→ψ t=0)
    {ρ : ℝ} (hρ : 0<ρ) : HasCompactSupport (scoreScaleSquareRoot ψ ρ) := by
  apply HasCompactSupport.intro' (isCompact_Icc : IsCompact (Set.Icc (-ρ) ρ)) isClosed_Icc
  intro x hx
  apply scoreScaleSquareRoot_support ψ hψ hρ
  by_contra! h
  exact hx (abs_le.mp h)

theorem scoreScaleSquareRoot_smooth (ψ : ℝ→ℝ) (hψ : ContDiff ℝ ∞ ψ) (ρ : ℝ) :
    ContDiff ℝ ∞ (scoreScaleSquareRoot ψ ρ) := by
  unfold scoreScaleSquareRoot
  exact (hψ.comp (by fun_prop)).div_const _

theorem scoreScaleSquareRoot_mass (ψ : ℝ→ℝ) (hψ : ∫ t,(ψ t)^2=1)
    {ρ : ℝ} (hρ : 0<ρ) : ∫ t,(scoreScaleSquareRoot ψ ρ t)^2=1 := by
  unfold scoreScaleSquareRoot
  simp_rw [div_pow,Real.sq_sqrt hρ.le]
  rw [integral_div,Measure.integral_comp_div (fun t=> (ψ t)^2),abs_of_pos hρ,smul_eq_mul,hψ,mul_one]
  exact div_self hρ.ne'

theorem scoreScaleSquareRoot_deriv (ψ : ℝ→ℝ) (hψ : Differentiable ℝ ψ)
    (ρ t : ℝ) :
    deriv (scoreScaleSquareRoot ψ ρ) t= deriv ψ (t/ρ)/(ρ*Real.sqrt ρ) := by
  have h := ((hψ (t/ρ)).hasDerivAt.comp t ((hasDerivAt_id' t).div_const ρ)).div_const (Real.sqrt ρ)
  have he : HasDerivAt (scoreScaleSquareRoot ψ ρ) _ t := h
  rw [he.deriv]
  simp [div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm]

theorem scoreDensityVariation_scale (ψ : ℝ→ℝ) (hψ : ContDiff ℝ 1 ψ)
    {ρ : ℝ} (hρ : 0<ρ) :
    scoreDensityVariation (scoreScaleSquareRoot ψ ρ)=scoreDensityVariation ψ/ρ := by
  unfold scoreDensityVariation
  have hs : 0< Real.sqrt ρ := Real.sqrt_pos.2 hρ
  simp_rw [scoreScaleSquareRoot_deriv ψ (hψ.differentiable one_ne_zero)]
  have he (t : ℝ) : |2*scoreScaleSquareRoot ψ ρ t*(deriv ψ (t/ρ)/(ρ*Real.sqrt ρ))|=
      |2*ψ (t/ρ)*deriv ψ (t/ρ)|/ρ^2 := by
    unfold scoreScaleSquareRoot
    rw [show 2*(ψ (t/ρ)/Real.sqrt ρ)*(deriv ψ (t/ρ)/(ρ*Real.sqrt ρ)) =
      (2*ψ (t/ρ)*deriv ψ (t/ρ))/ρ^2 by
        field_simp
        rw [Real.sq_sqrt hρ.le]
        ring,
      abs_div,abs_of_nonneg (sq_nonneg ρ)]
  simp_rw [he]
  rw [integral_div,Measure.integral_comp_div (fun t=> |2*ψ t*deriv ψ t|),abs_of_pos hρ,smul_eq_mul]
  field_simp

theorem scoreFinalRadius_properties (ψ : ℝ→ℝ) {δ : ℝ} (hδ : 0<δ) :
    0< scoreFinalRadius ψ δ ∧ scoreFinalRadius ψ δ≤ 1/64 ∧
      64*scoreDensityVariation ψ*(2*scoreFinalRadius ψ δ)≤ δ := by
  have hV : 0≤ scoreDensityVariation ψ := integral_nonneg fun _=>abs_nonneg _
  have hpos : 0<128*(1+scoreDensityVariation ψ) := by positivity
  refine ⟨lt_min (by norm_num) (div_pos hδ hpos),min_le_left _ _,?_⟩
  have h := min_le_right (1/64:ℝ) (δ/(128*(1+scoreDensityVariation ψ)))
  have hm := mul_le_mul_of_nonneg_left h (show 0≤ 128*scoreDensityVariation ψ by positivity)
  have hc : 128*scoreDensityVariation ψ*(δ/(128*(1+scoreDensityVariation ψ)))≤ δ := by
    have hden : 0<1+scoreDensityVariation ψ := by positivity
    have h' : scoreDensityVariation ψ*δ/(1+scoreDensityVariation ψ)≤ δ :=
      (div_le_iff₀ hden).mpr (by nlinarith)
    convert h' using 1
    field_simp
  unfold scoreFinalRadius
  nlinarith [hm.trans hc]

theorem scoreMatrix_norm_le_mass {M : Matrix ι ι ℝ} (hM : ∀ i j,|M i j|≤ 1)
    (x : ι→ℝ) : ‖M *ᵥ x‖≤ scoreMass x := by
  apply (pi_norm_le_iff_of_nonneg (sum_nonneg fun _ _=>abs_nonneg _)).mpr
  intro i
  rw [Real.norm_eq_abs]
  unfold mulVec dotProduct
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  exact sum_le_sum fun j _=>by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right (hM i j) (abs_nonneg _)).trans_eq (one_mul _)

theorem scoreMass_add_le (x y : ι→ℝ) : scoreMass (x+y)≤ scoreMass x+scoreMass y := by
  unfold scoreMass
  rw [← sum_add_distrib]
  exact sum_le_sum fun i _=>abs_add_le _ _

theorem scoreLinearized_inhomogeneous_mass_bound {M : Matrix ι ι ℝ}
    (hM : M.IsSymm) (hMabs : ∀ i j,|M i j|≤ 1)
    {D E a b e₁ e₂ : ι→ℝ}
    (hD : ∀ i,0≤ D i) (hE : ∀ i,0≤ E i)
    (ha : ∀ i,a i=D i*(M *ᵥ b) i+e₁ i)
    (hb : ∀ i,b i= -(E i*(M *ᵥ a) i)+e₂ i)
    {K : ℝ} (hK : 0≤ K) (htrace : (∑ i,D i)+(∑ i,E i)≤ K) :
    scoreMass a+scoreMass b≤ (1+2*K)*(scoreMass e₁+scoreMass e₂) := by
  let x := a-e₁
  let y := b-e₂
  let U := scoreWeightedSquare D x
  let V := scoreWeightedSquare E y
  let m := scoreMass x+scoreMass y
  let e := scoreMass e₁+scoreMass e₂
  have hxe (i : ι) : x i=D i*(M *ᵥ b) i := by
    change a i-e₁ i=_
    rw [ha]
    ring
  have hye (i : ι) : y i= E i*(-(M *ᵥ a) i) := by
    change b i-e₂ i=_
    rw [hb]
    ring
  have hnD : 0≤ ∑ i,D i := sum_nonneg fun i _=>hD i
  have hnE : 0≤ ∑ i,E i := sum_nonneg fun i _=>hE i
  have hU : 0≤ U := scoreWeightedSquare_nonneg hD x
  have hV : 0≤ V := scoreWeightedSquare_nonneg hE y
  have hx0 : 0≤ scoreMass x := sum_nonneg fun _ _=>abs_nonneg _
  have hy0 : 0≤ scoreMass y := sum_nonneg fun _ _=>abs_nonneg _
  have he₁ : 0≤ scoreMass e₁ := sum_nonneg fun _ _=>abs_nonneg _
  have he₂ : 0≤ scoreMass e₂ := sum_nonneg fun _ _=>abs_nonneg _
  have hm : 0≤ m := add_nonneg hx0 hy0
  have he : 0≤ e := add_nonneg he₁ he₂
  have hbalance : U+V = x ⬝ᵥ (M *ᵥ e₂)-y ⬝ᵥ (M *ᵥ e₁) := by
    have h1 : U = x ⬝ᵥ (M *ᵥ b) := scoreWeightedSquare_eq hxe
    have h2 : V = y ⬝ᵥ (-(M *ᵥ a)) := scoreWeightedSquare_eq hye
    rw [h1,h2,dotProduct_neg]
    have hb' : b=y+e₂ := by simp [y]
    have ha' : a=x+e₁ := by simp [x]
    rw [hb',ha',mulVec_add,mulVec_add,dotProduct_add,dotProduct_add,
      hM.dotProduct_mulVec_comm (x:=x) (y:=y)]
    ring
  have h1 := (le_abs_self (x ⬝ᵥ (M *ᵥ e₂))).trans (abs_dotProduct_le_mass_mul_norm _ _)
  have h2 := (neg_le_abs (y ⬝ᵥ (M *ᵥ e₁))).trans (abs_dotProduct_le_mass_mul_norm _ _)
  have h1' := mul_le_mul_of_nonneg_left (scoreMatrix_norm_le_mass hMabs e₂) hx0
  have h2' := mul_le_mul_of_nonneg_left (scoreMatrix_norm_le_mass hMabs e₁) hy0
  have hUV : U+V≤ m*e := by
    dsimp [m,e]
    nlinarith [mul_nonneg hx0 he₁,mul_nonneg hy0 he₂]
  have hCx : (scoreMass x)^2≤ (∑ i,D i)*U := scoreMass_sq_le hD fun i hi=>by simp [hxe i,hi]
  have hCy : (scoreMass y)^2≤ (∑ i,E i)*V := scoreMass_sq_le hE fun i hi=>by simp [hye i,hi]
  have hCx' := hCx.trans (mul_le_mul_of_nonneg_right (by linarith : (∑ i,D i)≤ K) hU)
  have hCy' := hCy.trans (mul_le_mul_of_nonneg_right (by linarith : (∑ i,E i)≤ K) hV)
  have hmsq : m^2≤ 2*K*(U+V) := by
    dsimp [m]
    nlinarith [sq_nonneg (scoreMass x-scoreMass y)]
  have hmB : m≤ 2*K*e := by
    by_cases h : m=0
    · rw [h]
      positivity
    have hpos : 0 < m := lt_of_le_of_ne hm (Ne.symm h)
    apply (le_of_mul_le_mul_left ?_ hpos)
    calc
      m*m = m^2 := by ring
      _ ≤ 2*K*(U+V) := hmsq
      _ ≤ 2*K*(m*e) := mul_le_mul_of_nonneg_left hUV (by positivity)
      _ = m*(2*K*e) := by ring
  have ha' : a=x+e₁ := by simp [x]
  have hb' : b=y+e₂ := by simp [y]
  have hma := scoreMass_add_le x e₁
  have hmb := scoreMass_add_le y e₂
  rw [ha',hb']
  dsimp [m,e] at hmB
  nlinarith

def scoreScheduledLambda (CG r η : ℝ) (j : ℕ) : ℝ :=
  scoreLambda CG r (η/((j:ℝ)+2)^2)

theorem scoreScheduledLambda_lower {CG r η : ℝ} (hCG : 4≤ CG) (hr : 1≤ r)
    (hη : 0<η) (hη1 : η≤ 1) (j : ℕ) :
    4≤ scoreScheduledLambda CG r η j*(η/((j:ℝ)+2)^2) := by
  let ε := η/((j:ℝ)+2)^2
  have hε : 0<ε := by dsimp [ε]; positivity
  have hε1 : ε≤ 1 := by
    dsimp [ε]
    apply (div_le_iff₀ (by positivity : 0<((j:ℝ)+2)^2)).mpr
    nlinarith [sq_nonneg (j:ℝ),(Nat.cast_nonneg j : (0:ℝ)≤ j)]
  have hl : 0≤ Real.log (1/ε) :=
    Real.log_nonneg ((le_div_iff₀ hε).mpr (by simpa using hε1))
  change 4≤ scoreLambda CG r ε*ε
  unfold scoreLambda
  rw [div_mul_cancel₀ _ hε.ne']
  nlinarith [mul_nonneg (by linarith : 0≤ CG-4) (by linarith : 0≤ r+Real.log (1/ε)-1)]

theorem scoreScheduledLambda_nonneg {CG r η : ℝ} (hCG : 4≤ CG) (hr : 1≤ r)
    (hη : 0<η) (hη1 : η≤ 1) (j : ℕ) :
    0≤ scoreScheduledLambda CG r η j := by
  have h := scoreScheduledLambda_lower hCG hr hη hη1 j
  by_contra! hh
  nlinarith [mul_nonpos_of_nonpos_of_nonneg hh.le (show 0≤ η/((j:ℝ)+2)^2 by positivity)]

def scoreScaleMeasures (ψ : ℝ→ℝ) (d : ℕ→ℝ) (j : ℕ) : Measure ℝ :=
  scoreSquareDensity (scoreScaleSquareRoot ψ (d j)) 0

theorem scoreScaleMeasures_probability (ψ : ℝ→ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (hs : ∀ t,1< |t|→ψ t=0) (hm : ∫ t,(ψ t)^2=1)
    (d : ℕ→ℝ) (hd : ∀ j,0< d j) (j : ℕ) :
    IsProbabilityMeasure (scoreScaleMeasures ψ d j) :=
  scoreSquareDensity_probability _ (scoreScaleSquareRoot_smooth ψ hψ (d j)).continuous
    (scoreScaleSquareRoot_compact ψ hs (hd j)) (scoreScaleSquareRoot_mass ψ hm (hd j)) 0

theorem scoreTransport_scaled_bound {G : Type*} [Fintype G] [DecidableEq G] [PseudoMetricSpace G]
    (x : G) (l : List (ℝ × G)) (hl : l.Pairwise (fun a b=>a.1≤ b.1))
    (ψ : ℝ→ℝ) (hψ : ContDiff ℝ ∞ ψ) (hψs : ∀ t,1< |t|→ψ t=0) (hmψ : ∫ t,(ψ t)^2=1)
    (d : ℕ→ℝ) (hd : ∀ j,0< d j) (J : ℕ) (hJ : 0< J) (hdJ : 1/64≤ d J)
    {CG L n η T Tstar τ ν δ q₀ Vstar : ℝ}
    (hCG : 4≤ CG) (hL : 1≤ L) (hn : 0< n) (hη : 0<η) (hηmax : η≤ 1/1000)
    (hT : 2≤ T) (hTT : T≤ Tstar) (hτ : 0≤ τ) (hδ : 0<δ)
    (hV : scorePathTotalJump x l≤ Vstar) (hq : q₀+3*δ≤ 4/5)
    (fₛ N : ℝ→ℝ) (hf : Continuous fₛ) (hN : Continuous N)
    (hf0 : ∀ t,0≤ fₛ t) (hNpos : ∀ t,0< N t) (hNm : ∀ t,t≤ N t) :
    let M : Matrix G G ℝ := Matrix.of (scoreKernel (L^2))
    let hM : M.IsSymm := by ext i j; exact scoreKernel_symm (L^2) j i
    let ψ₁ := scoreScaleSquareRoot ψ (L/n)
    let ρstar := scoreFinalRadius ψ δ
    let ψstar := scoreScaleSquareRoot ψ ρstar
    let Q := scoreScaleMeasures ψ d
    let μ := scoreAverages Q (scorePathProbability x l (scoreSquareDensity ψ₁ 0))
    let P := scoreWindows Q J (scoreSquareDensity ψstar 0)
    let lam := scoreScheduledLambda CG (L^2) η
    let hlam := scoreScheduledLambda_nonneg hCG (by nlinarith : 1≤ L^2) hη (by linarith : η≤ 1)
    let y := scoreEarlyVector hM (scoreKernel_nonneg (L^2)) (scoreKernel_le_one (L^2))
      hη lam hlam μ
    let ystar := scoreFinalVector M fₛ N (μ J)
    Real.log (scoreTransportRho P Q J M y ψstar ystar τ n ν T) ≤
      τ*(20*Tstar*η*n + 2*Vstar/L -
        (ρstar/5)*n*(if min (scoreConcentration M (μ J 0)) (scoreConcentration M (μ J T))≤ q₀+2*δ
                    then 1 else 0) -
        scoreTransportConstant ψstar Tstar*n^(1+ν)*scoreDisplacement ψstar ystar T) := by
  intro M hM ψ₁ ρstar ψstar Q μ P lam hlam y ystar
  have hLpos : 0< L := by linarith
  have hρ₁ : 0< L/n := by positivity
  have hρstar := scoreFinalRadius_properties ψ hδ
  have hrpos : 0<ρstar := hρstar.1
  let : ∀ j,IsProbabilityMeasure (Q j) := scoreScaleMeasures_probability ψ hψ hψs hmψ d hd
  have hψ₁ : ContDiff ℝ 1 ψ₁ := (scoreScaleSquareRoot_smooth ψ hψ _).of_le (by simp)
  have hψstar : ContDiff ℝ 1 ψstar := (scoreScaleSquareRoot_smooth ψ hψ _).of_le (by simp)
  have hc₁ : HasCompactSupport ψ₁ := scoreScaleSquareRoot_compact ψ hψs hρ₁
  have hcstar : HasCompactSupport ψstar := scoreScaleSquareRoot_compact ψ hψs hrpos
  have hm₁ : ∫ t,(ψ₁ t)^2=1 := scoreScaleSquareRoot_mass ψ hmψ hρ₁
  have hmstar : ∫ t,(ψstar t)^2=1 := scoreScaleSquareRoot_mass ψ hmψ hrpos
  let : IsProbabilityMeasure (scoreSquareDensity ψ₁ 0) :=
    scoreSquareDensity_probability ψ₁ hψ₁.continuous hc₁ hm₁ 0
  have hμprop (j : ℕ) := scoreAverages_properties Q (scorePathProbability x l (scoreSquareDensity ψ₁ 0))
    (scorePathProbability_density_continuous x l ψ₁ hψ₁.continuous hc₁)
    (scorePathProbability_nonneg x l _) (scorePathProbability_mass x l _) j
  have hnear (a b : ℝ) (hab : |a-b|≤ 2*ρstar) :
      |scoreConcentration M (μ J a)-scoreConcentration M (μ J b)|≤ δ := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hJ.ne'
    let ψlast := scoreScaleSquareRoot ψ (d (j+1))
    have hψlast : ContDiff ℝ 1 ψlast := (scoreScaleSquareRoot_smooth ψ hψ _).of_le (by simp)
    have hblast : HasCompactSupport ψlast := scoreScaleSquareRoot_compact ψ hψs (hd _)
    have hmlast : ∫ t,(ψlast t)^2=1 := scoreScaleSquareRoot_mass ψ hmψ (hd _)
    have h := scoreConcentration_density_lipschitz (scoreKernel_nonneg (L^2)) (scoreKernel_le_one (L^2))
      ψlast hψlast hblast hmlast (μ j) (hμprop j).1 (hμprop j).2.1 (hμprop j).2.2 a b
    change |scoreConcentration M (μ (j+1) a)-scoreConcentration M (μ (j+1) b)|≤
      scoreDensityVariation ψlast* |a-b| at h
    have hV : 0≤ scoreDensityVariation ψ := integral_nonneg fun _=>abs_nonneg _
    have hbound : scoreDensityVariation ψlast≤ 64*scoreDensityVariation ψ := by
      change scoreDensityVariation (scoreScaleSquareRoot ψ (d (j+1)))≤ _
      rw [scoreDensityVariation_scale ψ (hψ.of_le (by simp)) (hd _)]
      apply (div_le_iff₀ (hd (j+1))).mpr
      nlinarith [mul_nonneg hV (sub_nonneg.mpr hdJ)]
    exact h.trans ((mul_le_mul hbound hab (abs_nonneg _) (by positivity)).trans hρstar.2.2)
  exact scoreTransport_bound x l hl Q J ψ₁ ψstar hψ₁ hψstar hc₁ hcstar hm₁ hmstar
    hLpos hn hη hrpos (by linarith [hρstar.2.1]) hT hTT hτ hV
    (scoreScaleSquareRoot_support ψ hψs hρ₁) (scoreScaleSquareRoot_support ψ hψs hrpos)
    hq fₛ N hf hN hf0 hNpos hNm lam hlam
    (scoreScheduledLambda_lower hCG (by nlinarith) hη (by linarith)) hnear

def scoreDyadicScale (L n : ℝ) (j : ℕ) : ℝ := (2:ℝ)^j*L/n

theorem scoreDyadicScale_pos {L n : ℝ} (hL : 1≤ L) (hn : 0< n) (j : ℕ) :
    0< scoreDyadicScale L n j := by
  unfold scoreDyadicScale
  have : 0< L := by linarith
  positivity

theorem scoreDyadicScale_last {L n : ℝ} (J : ℕ)
    (hmax : 1/32< scoreDyadicScale L n (J+1)) :
    1/64≤ scoreDyadicScale L n J := by
  unfold scoreDyadicScale at *
  rw [pow_succ] at hmax
  have he : (2:ℝ)^J*2*L/n=2*((2:ℝ)^J*L/n) := by ring
  rw [he] at hmax
  linarith

theorem scoreTransport_dyadic_bound {G : Type*} [Fintype G] [DecidableEq G] [PseudoMetricSpace G]
    (x : G) (l : List (ℝ × G)) (hl : l.Pairwise (fun a b=>a.1≤ b.1))
    (ψ : ℝ→ℝ) (hψ : ContDiff ℝ ∞ ψ) (hψs : ∀ t,1< |t|→ψ t=0)
    (hmψ : ∫ t,(ψ t)^2=1)
    (J : ℕ) (hJ : 0< J)
    {CG L n η T Tstar τ ν Vstar : ℝ}
    (hCG : 4≤ CG) (hL : 1≤ L) (hn : 0< n) (hη : 0<η) (hηmax : η≤ 1/1000)
    (_hJmin : scoreDyadicScale L n J≤ 1/32) (hJmax : 1/32< scoreDyadicScale L n (J+1))
    (hT : 2≤ T) (hTT : T≤ Tstar) (hτ : 0≤ τ) (hV : scorePathTotalJump x l≤ Vstar) :
    let M : Matrix G G ℝ := Matrix.of (scoreKernel (L^2))
    let hM : M.IsSymm := by ext i j; exact scoreKernel_symm (L^2) j i
    let ψ₁ := scoreScaleSquareRoot ψ (L/n)
    let ρstar := scoreFinalRadius ψ (1/100)
    let ψstar := scoreScaleSquareRoot ψ ρstar
    let Q := scoreScaleMeasures ψ (scoreDyadicScale L n)
    let μ := scoreAverages Q (scorePathProbability x l (scoreSquareDensity ψ₁ 0))
    let P := scoreWindows Q J (scoreSquareDensity ψstar 0)
    let lam := scoreScheduledLambda CG (L^2) η
    let hlam := scoreScheduledLambda_nonneg hCG (by nlinarith : 1≤ L^2) hη (by linarith : η≤ 1)
    let y := scoreEarlyVector hM (scoreKernel_nonneg (L^2)) (scoreKernel_le_one (L^2))
      hη lam hlam μ
    let ystar := scoreFinalVector M finalCutoff finalNormalizer (μ J)
    Real.log (scoreTransportRho P Q J M y ψstar ystar τ n ν T) ≤
      τ*(20*Tstar*η*n+2*Vstar/L-
        (ρstar/5)*n*(if min (scoreConcentration M (μ J 0)) (scoreConcentration M (μ J T))≤ 72/100
          then 1 else 0)-
        scoreTransportConstant ψstar Tstar*n^(1+ν)*scoreDisplacement ψstar ystar T) := by
  have h := scoreTransport_scaled_bound (ν:=ν) x l hl ψ hψ hψs hmψ (scoreDyadicScale L n)
    (scoreDyadicScale_pos hL hn) J hJ (scoreDyadicScale_last J hJmax)
    hCG hL hn hη hηmax hT hTT hτ (show 0<(1/100:ℝ) by norm_num) hV
    (show (70/100:ℝ)+3*(1/100)≤ 4/5 by norm_num)
    finalCutoff finalNormalizer finalCutoff_smooth.continuous finalNormalizer_smooth.continuous
    finalCutoff_nonneg finalNormalizer_pos finalNormalizer_ge
  norm_num at h ⊢
  exact h

theorem scoreWordMetric_row_bound {G A : Type*} [Group G] [Fintype A]
    (P : Group.Generators G A) :
    ∃ c : ℝ, 0< c ∧ ∀ r : ℝ,1≤ r →
      ∀ (S : Finset G) (j : S),
        letI := P.normedGroup
        ∑ i : S, scoreKernel r i j ≤ Real.exp (c*r) := by
  classical
  let := P.normedGroup
  let B : ℕ := 2*Fintype.card A+2
  refine ⟨4*(B:ℝ),by dsimp [B]; positivity,?_⟩
  intro r hr S j
  let C : Finset S := univ.filter fun i=>dist i j<2*r
  let W := scoreWordBall P ⌈2*r⌉₊
  have hC : C.card≤ W.card := by
    apply card_le_card_of_injOn (fun i:S=>(j:G)⁻¹*(i:G))
    · intro i hi
      have hdist : dist i j<2*r := (mem_filter.mp hi).2
      change (P.wordLength ((i:G)⁻¹*(j:G)):ℝ)<2*r at hdist
      have he : P.wordLength ((j:G)⁻¹*(i:G))=P.wordLength ((i:G)⁻¹*(j:G)) := by
        rw [← P.wordLength_inv ((j:G)⁻¹*(i:G))]
        congr 1
        group
      exact (scoreWordBall_mem P _ _).mpr (by rw [he]; exact_mod_cast hdist.le.trans (Nat.le_ceil (2*r)))
    · intro i hi k hk heq
      apply Subtype.ext
      exact mul_left_cancel heq
  have hsum : (∑ i:S,scoreKernel r i j)≤ C.card := by

    have hsubset : C ⊆ univ := subset_univ _
    rw [← sum_subset hsubset (fun i _ hi=>?_) ]
    · calc
        _ ≤ ∑ i ∈ C,(1:ℝ) := sum_le_sum fun _ _=>scoreKernel_le_one _ _ _
        _ = _ := by simp
    · apply scoreKernel_eq_zero (by linarith)
      by_contra! hh
      exact hi (mem_filter.mpr ⟨mem_univ _,hh⟩)
  have hb : (W.card:ℝ)≤ (B:ℝ)^(⌈2*r⌉₊+1) := by exact_mod_cast scoreWordBall_card P _
  have hC' : (C.card:ℝ)≤ W.card := by exact_mod_cast hC
  have hB : 0≤ (B:ℝ) := by positivity
  have hBexp : (B:ℝ)≤ Real.exp B := by linarith [Real.add_one_le_exp (B:ℝ)]
  have hpow : (B:ℝ)^(⌈2*r⌉₊+1)≤ Real.exp ((⌈2*r⌉₊+1:ℕ)*(B:ℝ)) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ hB hBexp _
  have hceil : (⌈2*r⌉₊:ℝ)+1≤ 4*r := by
    linarith [Nat.ceil_lt_add_one (by linarith : 0≤ 2*r)]
  have hpow' : Real.exp ((⌈2*r⌉₊+1:ℕ)*(B:ℝ))≤ Real.exp (4*(B:ℝ)*r) := by
    apply Real.exp_le_exp.mpr
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right hceil hB]
  exact hsum.trans (hC'.trans (hb.trans (hpow.trans hpow')))

theorem scoreGlobalSolution_v_support_signed {G : Type*} [DecidableEq G] [PseudoMetricSpace G]
    {r η lam : ℝ} (hr : 0< r) (hη : 0<η)
    {μ : G→₀ℝ}
    (a : ScoreGlobalSolution r (scoreFunction η lam) μ) (i : G) (hi : a.v i≠0) :
    ∃ k,μ k≠0 ∧ dist i k<6*r := by
  have haction : scoreGlobalAction r (μ-a.y) i≠0 := by
    intro hz
    apply hi
    rw [a.eqV,hz,scoreFOdd,neg_zero,sub_self]
  have hex : ∃ j∈(μ-a.y).support, scoreKernel r i j * (μ-a.y) j≠0 := by
    by_contra! hh
    apply haction
    unfold scoreGlobalAction Finsupp.sum
    exact sum_eq_zero hh
  obtain ⟨j,hj,hjp⟩ := hex
  have hdij : dist i j<2*r := by
    by_contra! hh
    exact hjp (by simp [scoreKernel_eq_zero hr hh])
  by_cases h : μ j=0
  · have hy : a.y j≠0 := by
      intro h'
      apply hjp
      simp [h,h']
    obtain ⟨k,hk,hjk⟩ := scoreGlobalSolution_support_signed hr hη a j hy
    exact ⟨k,hk,by linarith [dist_triangle i j k]⟩
  · exact ⟨j,h,by linarith⟩

theorem scoreGlobalSolution_v_support {G : Type*} [DecidableEq G] [PseudoMetricSpace G]
    {r η lam : ℝ} (hr : 0< r) (hη : 0<η)
    {μ : G→₀ℝ} (_hμ : ∀ i,0≤ μ i)
    (a : ScoreGlobalSolution r (scoreFunction η lam) μ) (i : G) (hi : a.v i≠0) :
    ∃ k,μ k≠0 ∧ dist i k<6*r :=
  scoreGlobalSolution_v_support_signed hr hη a i hi


theorem scoreGlobalMapSigned_eq_choice {G : Type*} [DecidableEq G] [PseudoMetricSpace G]
    {r η lam : ℝ} (hr : 0<r) (hη : 0<η) (hlam : 0≤lam)
    (hballs : ∀ k : G,(Metric.ball k (6*r)).Finite) (μ : G→₀ℝ) :
    scoreGlobalMapSigned hr hη hlam hballs μ =
      (Classical.choice (scoreGlobalSolution_exists_signed hr hη hlam μ hballs)).y := by
  classical
  simp only [scoreGlobalMapSigned,dite_eq_left (scoreGlobalSolution_exists_signed hr hη hlam μ hballs)]

def scoreGlobalMap {G : Type*} [DecidableEq G] [PseudoMetricSpace G]
    {r η lam : ℝ} (hr : 0< r) (hη : 0<η) (hlam : 0≤ lam)
    (hballs : ∀ k : G,(Metric.ball k (6*r)).Finite)
    (μ : G→₀ℝ) (_hμ : ∀ i,0≤ μ i) : G→₀ℝ :=
  scoreGlobalMapSigned hr hη hlam hballs μ

theorem scoreGlobalMap_signed_smooth {G : Type*} [DecidableEq G] [PseudoMetricSpace G]
    {r η lam : ℝ} (hr : 0< r) (hη : 0<η) (hlam : 0≤ lam)
    (hballs : ∀ k : G,(Metric.ball k (6*r)).Finite) (A : Finset G) :
    ∃ S : Finset G, A⊆S ∧ ∃ F : (S→ℝ)→(S→ℝ),ContDiff ℝ ∞ F ∧
      ∀ (μ : G→₀ℝ), μ.support⊆A →
        scoreGlobalMapSigned hr hη hlam hballs μ = scoreFiniteExtend S (F (fun i:S=>μ i)) := by
  classical
  let S := A.biUnion (fun k=>(hballs k).toFinset)
  have hs (i k : G) (hk : k∈A) (hd : dist i k<6*r) : i∈S :=
    Finset.mem_biUnion.mpr ⟨k,hk,(hballs k).mem_toFinset.mpr hd⟩
  have hAS : A⊆S := by intro i hi; exact hs i i hi (by rw [dist_self]; positivity)
  let M : Matrix S S ℝ := Matrix.of (scoreKernel r)
  have hM : M.IsSymm := by ext i j; exact scoreKernel_symm r j i
  let F := scoreMap hM (scoreKernel_nonneg r) (scoreKernel_le_one r) hη hlam
  refine ⟨S,hAS,F,scoreMap_smooth hM (scoreKernel_nonneg r) (scoreKernel_le_one r) hη hlam,?_⟩
  intro μ hA
  let a := Classical.choice (scoreGlobalSolution_exists_signed hr hη hlam μ hballs)
  have hyS : a.y.support⊆S := by
    intro i hi
    obtain ⟨k,hk,hd⟩ := scoreGlobalSolution_support_signed hr hη a i (Finsupp.mem_support_iff.mp hi)
    exact hs i k (hA (Finsupp.mem_support_iff.mpr hk)) (by linarith)
  have hvS : a.v.support⊆S := by
    intro i hi
    obtain ⟨k,hk,hd⟩ := scoreGlobalSolution_v_support_signed hr hη a i (Finsupp.mem_support_iff.mp hi)
    exact hs i k (hA (Finsupp.mem_support_iff.mpr hk)) hd
  let b := scoreGlobalSolution_restrict a S (hA.trans hAS) hyS hvS
  have huniq := scoreSolution_unique hM (scoreFunction_monotone hη hlam) b
    (scoreSolutionMap hM (scoreKernel_nonneg r) (scoreKernel_le_one r) hη hlam (fun i:S=>μ i))
  have he : b.y=F (fun i:S=>μ i) := congrArg ScoreSolution.y huniq
  rw [scoreGlobalMapSigned_eq_choice]
  change a.y=scoreFiniteExtend S (F (fun i:S=>μ i))
  ext i
  by_cases hi : i∈S
  · have h := congrFun he ⟨i,hi⟩
    rw [scoreFiniteExtend_in S _ ⟨i,hi⟩]
    exact h
  · rw [scoreFiniteExtend_out S _ hi]
    exact Finsupp.notMem_support_iff.mp (fun h=>hi (hyS h))

theorem scoreGlobalMap_simplex_smooth {G : Type*} [DecidableEq G] [PseudoMetricSpace G]
    {r η lam : ℝ} (hr : 0< r) (hη : 0<η) (hlam : 0≤ lam)
    (hballs : ∀ k : G,(Metric.ball k (6*r)).Finite) (A : Finset G) :
    ∃ S : Finset G, A⊆S ∧ ∃ F : (S→ℝ)→(S→ℝ),ContDiff ℝ ∞ F ∧
      ∀ (μ : G→₀ℝ) (hμ : ∀ i,0≤ μ i), μ.support⊆A →
        scoreGlobalMap hr hη hlam hballs μ hμ = scoreFiniteExtend S (F (fun i:S=>μ i)) := by
  obtain ⟨S,hS,F,hF,hEq⟩ := scoreGlobalMap_signed_smooth hr hη hlam hballs A
  exact ⟨S,hS,F,hF,fun μ _ hA=>hEq μ hA⟩


def scoreOnePart (n : ℕ) (hn : 0< n) : OrderedFinpartition n where
  length := 1
  partSize := fun _=>n
  partSize_pos := fun _=>hn
  emb := fun _=>id
  emb_strictMono := fun _=>strictMono_id
  parts_strictMono := Subsingleton.strictMono _
  disjoint := by intro i _ j _ h; exact (h (Subsingleton.elim i j)).elim
  cover := fun i=>⟨0,i,rfl⟩

theorem scorePartition_size_sum {n : ℕ} (c : OrderedFinpartition n) :
    ∑ i, c.partSize i=n := by
  simpa [Fintype.card_sigma] using Fintype.card_congr c.equivSigma

theorem scorePartition_size_lt {n : ℕ} (c : OrderedFinpartition n) (h : 1< c.length)
    (i : Fin c.length) : c.partSize i< n := by
  classical
  have hne : ∃ j : Fin c.length,j≠i := by
    by_contra! hh
    have : Subsingleton (Fin c.length) := ⟨fun a b=>(hh a).trans (hh b).symm⟩
    have hcard := Fintype.card_le_one_iff_subsingleton.mpr this
    simp at hcard
    omega
  obtain ⟨j,hj⟩ := hne
  have hsum : c.partSize i+c.partSize j≤ ∑ k,c.partSize k := by
    have h := sum_le_sum_of_subset_of_nonneg (f:=c.partSize) (s:={i,j}) (t:=univ)
      (fun _ _=>mem_univ _) (fun _ _ _=>Nat.zero_le _)
    simpa [Finset.sum_pair hj.symm] using h
  rw [scorePartition_size_sum] at hsum
  linarith [c.partSize_pos j]

theorem scorePartition_eq_onePart {n : ℕ} (hn : 0< n) (c : OrderedFinpartition n)
    (h : c.length=1) : c=scoreOnePart n hn := by
  have hs : ∀ i, c.partSize i=n := by
    intro i
    have hsum := scorePartition_size_sum c
    have : Subsingleton (Fin c.length) := by rw [h]; infer_instance
    rw [sum_eq_single i (fun j _ hj => (hj (Subsingleton.elim j i)).elim) (by simp)] at hsum
    exact hsum
  rcases c with ⟨len,sz,p,em,hm,hm',hd,hc⟩
  change len=1 at h
  subst h
  change ∀ i : Fin 1,sz i=n at hs
  have he : sz=fun _=>n := funext hs
  subst he
  have hs' (i : Fin 1) : em i=id := (hm i).eq_id
  have he' : em=fun _=>id := funext hs'
  subst he'
  rfl

theorem scoreJet_scalar_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ→ℝ) (g : E→ℝ) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (x : E) {n : ℕ} (hn : 1< n) (v : Fin n→E) (hv : ∀ i,‖v i‖≤ 1)
    {A B : ℝ} (hA : 0≤ A) (hB : 1≤ B)
    (houter : ∀ k,2≤ k → k≤ n → ‖iteratedFDeriv ℝ k f (g x)‖≤ A)
    (hinner : ∀ k,0< k → k< n → ‖iteratedFDeriv ℝ k g x‖≤ B) :
    ∃ e : ℝ,
      iteratedFDeriv ℝ n (f∘g) x v=deriv f (g x)*iteratedFDeriv ℝ n g x v+e ∧
      |e|≤ (Fintype.card (OrderedFinpartition n):ℝ)*A*B^n := by
  classical
  let c₀ := scoreOnePart n (by omega)
  let term (c : OrderedFinpartition n) :=
    ((ftaylorSeries ℝ f (g x)).compAlongOrderedFinpartition (ftaylorSeries ℝ g x) c) v
  let e := ∑ c ∈ univ.erase c₀,term c
  refine ⟨e,?_,?_⟩
  · have hcomp := congrArg (fun z : ContinuousMultilinearMap ℝ (fun _ : Fin n=>E) ℝ=>z v)
      (iteratedFDeriv_comp (x:=x) hf.contDiffAt hg.contDiffAt (by simp : (n:WithTop ℕ∞)≤ ∞))
    change iteratedFDeriv ℝ n (f∘g) x v =
      ((ftaylorSeries ℝ f (g x)).taylorComp (ftaylorSeries ℝ g x) n) v at hcomp
    rw [FormalMultilinearSeries.taylorComp,_root_.sum_apply,
      ← sum_erase_add _ _ (mem_univ c₀)] at hcomp
    have hterm : term c₀ = deriv f (g x)*iteratedFDeriv ℝ n g x v := by
      unfold term c₀
      rw [FormalMultilinearSeries.compAlongOrderedFinpartition_apply]
      change iteratedFDeriv ℝ 1 f (g x) (fun _=>iteratedFDeriv ℝ n g x v) = _
      rw [iteratedFDeriv_one_apply,fderiv_eq_smul_deriv]
      simp [smul_eq_mul,mul_comm]
    change _ = e+term c₀ at hcomp
    rw [hterm] at hcomp
    linarith
  · have hterm (c : OrderedFinpartition n) (hc : c∈univ.erase c₀) : |term c|≤ A*B^n := by
      have hl : 1< c.length := by
        by_contra! hh
        have hlen : c.length=1 := by have := c.length_pos (by omega); omega
        exact (ne_of_mem_erase hc) (scorePartition_eq_onePart (by omega) c hlen)
      have hlo (m : Fin c.length) : ‖(ftaylorSeries ℝ g x) (c.partSize m)‖≤ B :=
        hinner _ (c.partSize_pos m) (scorePartition_size_lt c hl m)
      have hmid (m : Fin c.length) : ‖c.applyOrderedFinpartition
          (fun j=>(ftaylorSeries ℝ g x) (c.partSize j)) v m‖≤ B := by
        have hh := c.norm_applyOrderedFinpartition_le (fun j=>(ftaylorSeries ℝ g x) (c.partSize j)) v m
        have hp : (∏ i : Fin (c.partSize m),‖v (c.emb m i)‖)≤ 1 :=
          Finset.prod_le_one₀ (fun _ _=>norm_nonneg _) (fun _ _=>hv _)
        exact hh.trans ((mul_le_mul (hlo m) hp (by positivity) (by linarith)).trans_eq (mul_one _))
      have hh : ‖(ftaylorSeries ℝ f (g x)) c.length‖≤ A := houter _ (by omega) c.length_le
      unfold term
      rw [FormalMultilinearSeries.compAlongOrderedFinpartition_apply,← Real.norm_eq_abs]
      have hnorm := ((ftaylorSeries ℝ f (g x)) c.length).le_opNorm_mul_prod_of_le hmid
      calc
        _ ≤ ‖(ftaylorSeries ℝ f (g x)) c.length‖*B^c.length := by simpa using hnorm
        _ ≤ A*B^n := mul_le_mul hh
          (pow_le_pow_right₀ hB c.length_le) (by positivity) hA
    unfold e
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ c ∈ univ.erase c₀,A*B^n := sum_le_sum hterm
      _ = ((univ.erase c₀).card:ℝ)*(A*B^n) := by simp [nsmul_eq_mul]
      _ ≤ (Fintype.card (OrderedFinpartition n):ℝ)*A*B^n := by
        have hcard : ((univ.erase c₀).card:ℝ)≤ (Fintype.card (OrderedFinpartition n):ℝ) := by exact_mod_cast card_le_univ _
        nlinarith [mul_le_mul_of_nonneg_right hcard (by positivity : 0≤ A*B^n)]

theorem scoreCutoff_iterated_bounded (k : ℕ) : ∃ C : ℝ, 1≤ C ∧ ∀ t,|iteratedDeriv k scoreCutoff t|≤ C := by
  have hc : Continuous (iteratedDeriv k scoreCutoff) :=
    scoreCutoff_smooth.continuous_iteratedDeriv k (by simp)
  have hi := (isCompact_Icc : IsCompact (Set.Icc (1/2:ℝ) (3/4))).image hc
  obtain ⟨K,hK,hb⟩ := hi.isBounded.exists_pos_norm_le
  refine ⟨max 1 K,le_max_left _ _,fun t=>?_⟩
  by_cases ht : t ∈ Set.Icc (1/2:ℝ) (3/4)
  · exact (hb _ ⟨t,ht,rfl⟩).trans (le_max_right _ _)
  · by_cases htl : t<1/2
    · have he : scoreCutoff =ᶠ[nhds t] (fun _=>(0:ℝ)) := by
        filter_upwards [gt_mem_nhds htl] with a ha
        exact Real.smoothTransition.zero_of_nonpos (by linarith)
      rw [he.iteratedDeriv_eq k,iteratedDeriv_fun_const_zero,abs_zero]
      exact (zero_le_one.trans (le_max_left _ _))
    · have htu : 3/4< t := lt_of_not_ge (fun h=>ht ⟨le_of_not_gt htl,h⟩)
      have he : scoreCutoff =ᶠ[nhds t] (fun _=>(1:ℝ)) := by
        filter_upwards [lt_mem_nhds htu] with a ha
        exact Real.smoothTransition.one_of_one_le (by linarith)
      rw [he.iteratedDeriv_eq k,iteratedDeriv_const]
      split_ifs <;> norm_num

def scoreCutoffBound (k : ℕ) : ℝ := Classical.choose (scoreCutoff_iterated_bounded k)

theorem scoreCutoffBound_pos (k : ℕ) : 1≤ scoreCutoffBound k :=
  (Classical.choose_spec (scoreCutoff_iterated_bounded k)).1

theorem scoreCutoffBound_bound (k : ℕ) (t : ℝ) : |iteratedDeriv k scoreCutoff t|≤ scoreCutoffBound k :=
  (Classical.choose_spec (scoreCutoff_iterated_bounded k)).2 t

def scoreJetConstant (k : ℕ) : ℝ :=
  ∑ i ∈ range (k+1), (k.choose i:ℝ)*scoreCutoffBound i*4

theorem scoreJetConstant_nonneg (k : ℕ) : 0≤ scoreJetConstant k :=
  sum_nonneg fun i _=>by have := scoreCutoffBound_pos i; positivity

theorem scoreFunction_exp_bound {η lam t : ℝ} (hη : 0<η) (hlam : 0≤ lam)
    (ht : scoreFunction η lam t≤ 4) :
    Real.exp (lam*(t-η))≤ 4 := by
  by_cases h : t≤ η
  · exact (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hlam (by linarith))).trans (by norm_num)
  · rw [← scoreFunction_exp hη (by linarith)]
    exact ht

theorem scoreFunction_iterated_bound (k : ℕ) {η lam t : ℝ}
    (hη : 0<η) (hlam : 0≤ lam) (ht : scoreFunction η lam t≤ 4) :
    |iteratedDeriv k (scoreFunction η lam) t|≤
      scoreJetConstant k*(lam+1/η+1)^k := by
  let a := fun z=>scoreCutoff (z/η)
  let b := fun z=>Real.exp (lam*(z-η))
  let P := lam+1/η+1
  have hP : 0≤ P := by dsimp [P]; positivity
  have ha : ContDiff ℝ ∞ a := scoreCutoff_smooth.comp (by fun_prop)
  have hb : ContDiff ℝ ∞ b := Real.contDiff_exp.comp (by fun_prop)
  have he : scoreFunction η lam = fun t=>a t * b t := rfl
  have hader (i : ℕ) : iteratedDeriv i a t = (1/η)^i*iteratedDeriv i scoreCutoff (t/η) := by
    unfold a
    have heq : (fun z : ℝ=>scoreCutoff (z/η)) = fun z=>scoreCutoff ((1/η)*z) := by funext z; congr 1; ring
    rw [heq,iteratedDeriv_comp_const_mul (scoreCutoff_smooth.of_le (by simp))]
    change (1/η)^i*iteratedDeriv i scoreCutoff ((1/η)*t) = _
    rw [show (1/η)*t=t/η by ring]
  have hbder (i : ℕ) : iteratedDeriv i b t = lam^i*Real.exp (lam*(t-η)) := by
    unfold b
    have heq : (fun z=>Real.exp (lam*(z-η))) = fun z=>(fun t=>Real.exp (lam*t)) (z+ -η) := by
      funext z
      simp [sub_eq_add_neg]
    rw [heq]
    have hh := congrFun (iteratedDeriv_comp_add_const i (fun z : ℝ=>Real.exp (lam*z)) (-η)) t
    rw [hh,iteratedDeriv_exp_const_mul]
    simp [sub_eq_add_neg]
  rw [he,iteratedDeriv_fun_mul (ha.of_le (by simp : (k:WithTop ℕ∞)≤ ∞)).contDiffAt
    (hb.of_le (by simp : (k:WithTop ℕ∞)≤ ∞)).contDiffAt]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  unfold scoreJetConstant
  rw [sum_mul]
  apply sum_le_sum
  intro i hi
  rw [hader,hbder,abs_mul,abs_mul,abs_mul,abs_mul,abs_of_nonneg (by positivity : 0≤ (k.choose i:ℝ)),
    abs_of_nonneg (by positivity : 0≤ (1/η)^i),abs_of_nonneg (pow_nonneg hlam _),
    abs_of_nonneg (Real.exp_nonneg _)]
  have hc := scoreCutoffBound_bound i (t/η)
  have hcnt := scoreCutoffBound_pos i
  have hExp := scoreFunction_exp_bound hη hlam ht
  have h₁ : (1/η)^i≤ P^i := pow_le_pow_left₀ (by positivity) (by dsimp [P]; linarith) _
  have h₂ : lam^(k-i)≤ P^(k-i) := pow_le_pow_left₀ hlam (by dsimp [P]; linarith [show 0≤ 1/η by positivity]) _
  have hi' : i≤ k := by simpa using (mem_range.mp hi)
  have hp : (1/η)^i*lam^(k-i)≤ P^k := by
    have hh := mul_le_mul h₁ h₂ (pow_nonneg hlam _) (pow_nonneg hP _)
    rwa [← pow_add, show i+(k-i)=k by omega] at hh
  have hterm := mul_le_mul hc hExp (Real.exp_nonneg _) (by linarith : 0≤ scoreCutoffBound i)
  have hh := mul_le_mul hp hterm (mul_nonneg (abs_nonneg _) (Real.exp_nonneg _)) (pow_nonneg hP k)
  nlinarith [mul_le_mul_of_nonneg_left hh (by positivity : 0≤ (k.choose i:ℝ))]

theorem scoreFunction_jet_bound (k : ℕ) {η lam t : ℝ}
    (hη : 0<η) (hlam : 0≤ lam) (ht : scoreFunction η lam t≤ 4) :
    ‖iteratedFDeriv ℝ k (scoreFunction η lam) t‖≤ scoreJetConstant k*(lam+1/η+1)^k := by
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,Real.norm_eq_abs]
  exact scoreFunction_iterated_bound k hη hlam ht

theorem scoreFOdd_jet_bound (k : ℕ) {η lam t : ℝ}
    (hη : 0<η) (hlam : 0≤ lam) (ht : |scoreFOdd (scoreFunction η lam) t|≤ 4) :
    ‖iteratedFDeriv ℝ k (scoreFOdd (scoreFunction η lam)) t‖≤
      2*scoreJetConstant k*(lam+1/η+1)^k := by
  let f := scoreFunction η lam
  have hft : f t≤ 4 := by
    have h := scoreFOdd_mass hη (lam:=lam) t
    change f t+f (-t)=_ at h
    linarith [scoreFunction_nonneg η lam (-t)]
  have hfn : f (-t)≤ 4 := by
    have h := scoreFOdd_mass hη (lam:=lam) t
    change f t+f (-t)=_ at h
    linarith [scoreFunction_nonneg η lam t]
  have hfs : ContDiff ℝ ∞ f := scoreFunction_smooth _ _
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,Real.norm_eq_abs]
  change |iteratedDeriv k (fun z=>f z-f (-z)) t|≤ _
  have hneg : ContDiff ℝ ∞ (fun z:ℝ=>f (-z)) := hfs.comp (by fun_prop)
  rw [iteratedDeriv_fun_sub (hfs.of_le (by simp : (k:WithTop ℕ∞)≤ ∞)).contDiffAt
    (hneg.of_le (by simp : (k:WithTop ℕ∞)≤ ∞)).contDiffAt,iteratedDeriv_comp_neg]
  refine (abs_sub _ _).trans ?_
  rw [smul_eq_mul,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
  linarith [scoreFunction_iterated_bound k hη hlam hft,scoreFunction_iterated_bound k hη hlam hfn]

theorem scoreFunction_deriv_inactive {η lam t : ℝ} (hη : 0<η) (ht : t<η/2) :
    deriv (scoreFunction η lam) t=0 := by
  have he : scoreFunction η lam =ᶠ[nhds t] (fun _=>(0:ℝ)) := by
    filter_upwards [gt_mem_nhds ht] with x hx
    exact scoreFunction_zero hη hx.le
  rw [he.deriv_eq,deriv_const]

theorem scoreFOdd_deriv_inactive {η lam t : ℝ} (hη : 0<η) (ht : |t|<η/2) :
    deriv (scoreFOdd (scoreFunction η lam)) t=0 := by
  rw [scoreFOdd_deriv,scoreFunction_deriv_inactive hη (by linarith [le_abs_self t]),
    scoreFunction_deriv_inactive hη (by linarith [neg_le_abs t]),zero_add]

theorem scoreHigherDeriv_linear_zero {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E→L[ℝ] F) (x : E) {k : ℕ}
    (hk : 1< k) : iteratedFDeriv ℝ k L x=0 := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k≠0)
  ext v
  rw [iteratedFDeriv_succ_apply_right]
  simp only [ContinuousLinearMap.fderiv,iteratedFDeriv_const_of_ne (by omega : n≠0)]
  rfl

theorem scoreHigherDeriv_coord {ι : Type*} [Fintype ι]
    (S : (ι→ℝ)→ScorePair ι) (hs : ContDiff ℝ ∞ S)
    (μ : ι→ℝ) (k : ℕ) (v : Fin k→(ι→ℝ)) (i : ι) :
    iteratedFDeriv ℝ k (fun a=>(S a).1 i) μ v=(iteratedFDeriv ℝ k S μ v).1 i ∧
      iteratedFDeriv ℝ k (fun a=>(S a).2 i) μ v=(iteratedFDeriv ℝ k S μ v).2 i := by
  let P₁ := (ContinuousLinearMap.proj i : (ι→ℝ)→L[ℝ] ℝ).comp
    (ContinuousLinearMap.fst ℝ (ι→ℝ) (ι→ℝ))
  let P₂ := (ContinuousLinearMap.proj i : (ι→ℝ)→L[ℝ] ℝ).comp
    (ContinuousLinearMap.snd ℝ (ι→ℝ) (ι→ℝ))
  constructor
  · change iteratedFDeriv ℝ k (P₁∘S) μ v=_
    rw [P₁.iteratedFDeriv_comp_left (x:=μ) hs.contDiffAt (by simp : (k:WithTop ℕ∞)≤ ∞)]
    rfl
  · change iteratedFDeriv ℝ k (P₂∘S) μ v=_
    rw [P₂.iteratedFDeriv_comp_left (x:=μ) hs.contDiffAt (by simp : (k:WithTop ℕ∞)≤ ∞)]
    rfl

theorem scoreHigherDeriv_matrix_coord {M : Matrix ι ι ℝ}
    (S : (ι→ℝ)→ScorePair ι) (hs : ContDiff ℝ ∞ S)
    (μ : ι→ℝ) {k : ℕ} (hk : 1< k) (v : Fin k→(ι→ℝ)) (i : ι) :
    iteratedFDeriv ℝ k (fun a=>(M *ᵥ (S a).2) i) μ v =
      (M *ᵥ (iteratedFDeriv ℝ k S μ v).2) i ∧
    iteratedFDeriv ℝ k (fun a=>(M *ᵥ (a-(S a).1)) i) μ v =
      -((M *ᵥ (iteratedFDeriv ℝ k S μ v).1) i) := by
  let L := (ContinuousLinearMap.proj i : (ι→ℝ)→L[ℝ] ℝ).comp M.mulVecLin.toContinuousLinearMap
  let P₁ := L.comp (ContinuousLinearMap.fst ℝ (ι→ℝ) (ι→ℝ))
  let P₂ := L.comp (ContinuousLinearMap.snd ℝ (ι→ℝ) (ι→ℝ))
  constructor
  · change iteratedFDeriv ℝ k (P₂∘S) μ v=_
    rw [P₂.iteratedFDeriv_comp_left (x:=μ) hs.contDiffAt (by simp : (k:WithTop ℕ∞)≤ ∞)]
    rfl
  · have heq : (fun a=>(M *ᵥ (a-(S a).1)) i) = fun a=>L a - (P₁∘S) a := by
      funext a
      change (M *ᵥ (a-(S a).1)) i=(M *ᵥ a) i-(M *ᵥ (S a).1) i
      rw [mulVec_sub,Pi.sub_apply]
    rw [heq]
    change iteratedFDeriv ℝ k ((L : (ι→ℝ)→ℝ)-(P₁∘S)) μ v = _
    rw [iteratedFDeriv_sub_apply L.contDiff.contDiffAt
      ((P₁.contDiff.comp hs).of_le (by simp : (k:WithTop ℕ∞)≤ ∞)).contDiffAt,
      scoreHigherDeriv_linear_zero L μ hk]
    rw [P₁.iteratedFDeriv_comp_left (x:=μ) hs.contDiffAt (by simp : (k:WithTop ℕ∞)≤ ∞)]
    simp
    rfl

theorem scorePairMap_higher_step {M : Matrix ι ι ℝ} (hM : M.IsSymm)
    (hM₀ : ∀ i j,0≤ M i j) (hM₁ : ∀ i j,M i j≤ 1)
    {η lam : ℝ} (hη : 0<η) (hlam : 0≤ lam)
    (μ : ι→ℝ) (k : ℕ) (hk : 1< k) (v : Fin k→(ι→ℝ)) (hv : ∀ j,‖v j‖≤ 1)
    {A B : ℝ} (hA : 0≤ A) (hB : 1≤ B)
    (houter : let S := scorePairMap hM hM₀ hM₁ hη hlam
     let z := fun a i=>(M *ᵥ (S a).2) i
     let w := fun a i=>(M *ᵥ (a-(S a).1)) i
     ∀ i m,2≤ m → m≤ k → ‖iteratedFDeriv ℝ m (scoreFunction η lam) (z μ i)‖≤ A ∧
       ‖iteratedFDeriv ℝ m (scoreFOdd (scoreFunction η lam)) (w μ i)‖≤ A)
    (hinner : let S := scorePairMap hM hM₀ hM₁ hη hlam
     ∀ i m,0< m → m< k →
      ‖iteratedFDeriv ℝ m (fun a=>(M *ᵥ (S a).2) i) μ‖≤ B ∧
      ‖iteratedFDeriv ℝ m (fun a=>(M *ᵥ (a-(S a).1)) i) μ‖≤ B) :
    let S := scorePairMap hM hM₀ hM₁ hη hlam
    let u := iteratedFDeriv ℝ k S μ v
    let z := M *ᵥ (S μ).2
    let w := M *ᵥ (μ-(S μ).1)
    let C := (Fintype.card (OrderedFinpartition k):ℝ)*A*B^k
    ∃ e₁ e₂ : ι→ℝ,
      (∀ i,u.1 i=deriv (scoreFunction η lam) (z i)*(M *ᵥ u.2) i+e₁ i) ∧
      (∀ i,u.2 i= -(deriv (scoreFOdd (scoreFunction η lam)) (w i)*(M *ᵥ u.1) i)+e₂ i) ∧
      scoreMass e₁+scoreMass e₂≤ (2*C/η)*(scoreMass z+scoreMass w) := by
  classical
  intro S u z w C
  let f := scoreFunction η lam
  let g := scoreFOdd f
  have hs : ContDiff ℝ ∞ S := scoreSolutionMap_smooth hM hM₀ hM₁ hη hlam
  have hf : ContDiff ℝ ∞ f := scoreFunction_smooth _ _
  have hg : ContDiff ℝ ∞ g := hf.sub (hf.comp (by fun_prop))
  let Z := fun a i=>(M *ᵥ (S a).2) i
  let W := fun a i=>(M *ᵥ (a-(S a).1)) i
  have hZ (i : ι) : ContDiff ℝ ∞ (fun a=>Z a i) := by
    unfold Z mulVec dotProduct
    fun_prop
  have hW (i : ι) : ContDiff ℝ ∞ (fun a=>W a i) := by
    unfold W mulVec dotProduct
    fun_prop
  have hEqY (i : ι) : (fun a=>(S a).1 i)=f∘(fun a=>Z a i) := by
    funext a
    exact (scoreSolutionMap hM hM₀ hM₁ hη hlam a).eqY i
  have hEqV (i : ι) : (fun a=>(S a).2 i)=g∘(fun a=>W a i) := by
    funext a
    exact (scoreSolutionMap hM hM₀ hM₁ hη hlam a).eqV i
  have exY (i : ι) : ∃ e : ℝ,u.1 i=deriv f (z i)*(M *ᵥ u.2) i+e ∧ |e|≤ C := by
    obtain ⟨e,he,hb⟩ := scoreJet_scalar_comp f (fun a=>Z a i) hf (hZ i) μ hk v hv hA hB
      (fun m hm hmk=>(houter i m hm hmk).1) (fun m hm hmk=>(hinner i m hm hmk).1)
    rw [← hEqY i,(scoreHigherDeriv_coord S hs μ k v i).1,
      (scoreHigherDeriv_matrix_coord S hs μ hk v i).1] at he
    exact ⟨e,he,hb⟩
  have exV (i : ι) : ∃ e : ℝ,u.2 i= -(deriv g (w i)*(M *ᵥ u.1) i)+e ∧ |e|≤ C := by
    obtain ⟨e,he,hb⟩ := scoreJet_scalar_comp g (fun a=>W a i) hg (hW i) μ hk v hv hA hB
      (fun m hm hmk=>(houter i m hm hmk).2) (fun m hm hmk=>(hinner i m hm hmk).2)
    rw [← hEqV i,(scoreHigherDeriv_coord S hs μ k v i).2,
      (scoreHigherDeriv_matrix_coord S hs μ hk v i).2] at he
    exact ⟨e,by linarith, hb⟩
  choose e₁ he₁ hb₁ using exY
  choose e₂ he₂ hb₂ using exV
  have hC : 0≤ C := by dsimp [C]; positivity
  have eY (i : ι) (hi : z i<η/2) : e₁ i=0 := by
    have hd : deriv f (z i)=0 := scoreFunction_deriv_inactive hη hi
    have hlocal : (fun a=>(S a).1 i)=ᶠ[nhds μ] (fun _=>0) := by
      have hevt : ∀ᶠ a in nhds μ, Z a i<η/2 :=
        ((hZ i).continuous.continuousAt).tendsto (gt_mem_nhds hi)
      filter_upwards [hevt] with a ha

      rw [show (S a).1 i=f (Z a i) from congrFun (hEqY i) a]
      exact scoreFunction_zero hη ha.le
    have hu : u.1 i=0 := by
      rw [← (scoreHigherDeriv_coord S hs μ k v i).1,
        (hlocal.iteratedFDeriv (𝕜:=ℝ) k).eq_of_nhds,
        iteratedFDeriv_const_of_ne (by omega : k≠0)]
      rfl
    have hh := he₁ i
    rw [hu,hd,zero_mul,zero_add] at hh
    exact hh.symm
  have eV (i : ι) (hi : |w i|<η/2) : e₂ i=0 := by
    have hd : deriv g (w i)=0 := scoreFOdd_deriv_inactive hη hi
    have hlocal : (fun a=>(S a).2 i)=ᶠ[nhds μ] (fun _=>0) := by
      have hevt : ∀ᶠ a in nhds μ, |W a i|<η/2 :=
        ((hW i).continuous.abs.continuousAt).tendsto (gt_mem_nhds hi)
      filter_upwards [hevt] with a ha

      rw [show (S a).2 i=g (W a i) from congrFun (hEqV i) a]
      unfold g f scoreFOdd
      rw [scoreFunction_zero hη (by linarith [le_abs_self (W a i)]),
        scoreFunction_zero hη (by linarith [neg_le_abs (W a i)]),sub_self]
    have hu : u.2 i=0 := by
      rw [← (scoreHigherDeriv_coord S hs μ k v i).2,
        (hlocal.iteratedFDeriv (𝕜:=ℝ) k).eq_of_nhds,
        iteratedFDeriv_const_of_ne (by omega : k≠0)]
      rfl
    have hh := he₂ i
    rw [hu,hd,zero_mul,neg_zero,zero_add] at hh
    exact hh.symm
  refine ⟨e₁,e₂,he₁,he₂,?_⟩
  have h1 (i : ι) : |e₁ i|≤ (2*C/η)* |z i| := by
    by_cases hi : z i<η/2
    · rw [eY i hi,abs_zero]
      positivity
    · have hh : η/2≤ |z i| := (le_of_not_gt hi).trans (le_abs_self _)
      exact (hb₁ i).trans (by field_simp; nlinarith [mul_nonneg hC (sub_nonneg.mpr hh)])
  have h2 (i : ι) : |e₂ i|≤ (2*C/η)* |w i| := by
    by_cases hi : |w i|<η/2
    · rw [eV i hi,abs_zero]
      positivity
    · have hh : η/2≤ |w i| := le_of_not_gt hi
      exact (hb₂ i).trans (by field_simp; nlinarith [mul_nonneg hC (sub_nonneg.mpr hh)])
  unfold scoreMass
  rw [mul_add,mul_sum,mul_sum]
  exact add_le_add (sum_le_sum fun i _=>h1 i) (sum_le_sum fun i _=>h2 i)

theorem scoreJet_unit_opNorm {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ}
    (f : E [×k]→L[ℝ] F) {C : ℝ} (hC : 0≤ C)
    (hb : ∀ v : Fin k→E,(∀ i,‖v i‖≤ 1)→ ‖f v‖≤ C) :
    ‖f‖≤ (2:ℝ)^k*C := by
  apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
  intro v
  apply f.toMultilinearMap.bound_of_shell (ε:=fun _=>1) (c:=fun _=>2)
    (fun _=>by norm_num) (fun _=>by norm_num)
  intro m hlo hhi
  have hh := hb m (fun i=>(hhi i).le)
  have hp : 1≤ (2:ℝ)^k * ∏ i,‖m i‖ := by
    rw [show (2:ℝ)^k = ∏ _ : Fin k,(2:ℝ) by simp,← Finset.prod_mul_distrib]
    apply Finset.one_le_prod₀
    intro i _
    have h := hlo i
    norm_num at h
    linarith
  exact hh.trans (by nlinarith [mul_le_mul_of_nonneg_right hp hC])

theorem scoreMatrix_row_opNorm {M : Matrix ι ι ℝ} {H : ℝ} (hH : 0≤ H)
    (hM : ∀ i j,0≤ M i j) (hrow : ∀ i,∑ j,M i j≤ H) (i : ι) :
    ‖(ContinuousLinearMap.proj i : (ι→ℝ)→L[ℝ] ℝ).comp M.mulVecLin.toContinuousLinearMap‖≤ H := by
  apply ContinuousLinearMap.opNorm_le_bound _ hH
  intro x
  change |(M *ᵥ x) i|≤ H*‖x‖
  unfold mulVec dotProduct
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ j,M i j*‖x‖ := sum_le_sum fun j _=>by
      rw [abs_mul,abs_of_nonneg (hM i j)]
      exact mul_le_mul_of_nonneg_left (norm_le_pi_norm x j) (hM i j)
    _ ≤ _ := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (hrow i) (norm_nonneg _)

theorem scoreHigherDeriv_matrix_coord_norm {M : Matrix ι ι ℝ}
    (S : (ι→ℝ)→ScorePair ι) (hs : ContDiff ℝ ∞ S) {H : ℝ} (hH : 0≤ H)
    (hM : ∀ i j,0≤ M i j) (hrow : ∀ i,∑ j,M i j≤ H)
    (μ : ι→ℝ) {k : ℕ} (hk : 0< k) (i : ι) :
    ‖iteratedFDeriv ℝ k (fun a=>(M *ᵥ (S a).2) i) μ‖≤ H*(1+‖iteratedFDeriv ℝ k S μ‖) ∧
    ‖iteratedFDeriv ℝ k (fun a=>(M *ᵥ (a-(S a).1)) i) μ‖≤ H*(1+‖iteratedFDeriv ℝ k S μ‖) := by
  let L := (ContinuousLinearMap.proj i : (ι→ℝ)→L[ℝ] ℝ).comp M.mulVecLin.toContinuousLinearMap
  let P₁ := L.comp (ContinuousLinearMap.fst ℝ (ι→ℝ) (ι→ℝ))
  let P₂ := L.comp (ContinuousLinearMap.snd ℝ (ι→ℝ) (ι→ℝ))
  have hL : ‖L‖≤ H := scoreMatrix_row_opNorm hH hM hrow i
  have hP₁ : ‖P₁‖≤ H := (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_mul hL (ContinuousLinearMap.norm_fst_le ℝ _ _) (norm_nonneg _) hH).trans_eq (mul_one _))
  have hP₂ : ‖P₂‖≤ H := (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_mul hL (ContinuousLinearMap.norm_snd_le ℝ _ _) (norm_nonneg _) hH).trans_eq (mul_one _))
  have hS₁ := P₁.norm_iteratedFDeriv_comp_left (x:=μ) hs.contDiffAt (by simp : (k:WithTop ℕ∞)≤ ∞)
  have hS₂ := P₂.norm_iteratedFDeriv_comp_left (x:=μ) hs.contDiffAt (by simp : (k:WithTop ℕ∞)≤ ∞)
  have hLin : ‖iteratedFDeriv ℝ k L μ‖≤ H := by
    by_cases hk1 : k=1
    · rw [hk1]
      apply ContinuousMultilinearMap.opNorm_le_bound hH
      intro m
      rw [iteratedFDeriv_one_apply,ContinuousLinearMap.fderiv,Fin.prod_univ_one]
      exact L.le_of_opNorm_le hL _
    · rw [scoreHigherDeriv_linear_zero L μ (by omega),norm_zero]
      exact hH
  constructor
  · change ‖iteratedFDeriv ℝ k (P₂∘S) μ‖≤ _
    exact hS₂.trans ((mul_le_mul_of_nonneg_right hP₂ (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hH))
  · have heq : (fun a=>(M *ᵥ (a-(S a).1)) i) = fun a=>L a-(P₁∘S) a := by
      funext a
      change (M *ᵥ (a-(S a).1)) i=(M *ᵥ a) i-(M *ᵥ (S a).1) i
      rw [mulVec_sub,Pi.sub_apply]
    rw [heq]
    change ‖iteratedFDeriv ℝ k ((L : (ι→ℝ)→ℝ)-(P₁∘S)) μ‖≤ _
    rw [iteratedFDeriv_sub (L.contDiff.of_le le_rfl) ((P₁.contDiff.comp hs).of_le (by simp))]
    refine (norm_sub_le _ _).trans ?_
    nlinarith [hS₁,mul_le_mul_of_nonneg_right hP₁ (norm_nonneg (iteratedFDeriv ℝ k S μ))]

theorem scorePair_norm_le_mass (a : ScorePair ι) : ‖a‖≤ scoreMass a.1+scoreMass a.2 := by
  classical
  have h (x : ι→ℝ) : ‖x‖≤ scoreMass x :=
    (pi_norm_le_iff_of_nonneg (sum_nonneg fun _ _=>abs_nonneg _)).mpr fun i=>
      single_le_sum (f:=fun j=>|x j|) (fun _ _=>abs_nonneg _) (mem_univ i)
  exact norm_prod_le_iff.mpr ⟨(h _).trans (le_add_of_nonneg_right (sum_nonneg fun _ _=>abs_nonneg _)),
    (h _).trans (le_add_of_nonneg_left (sum_nonneg fun _ _=>abs_nonneg _))⟩

def scoreJetOuter (k : ℕ) (X : ℝ) : ℝ := 2*(∑ j ∈ range (k+1),scoreJetConstant j)*X^k

def scoreJetUpper (X : ℝ) : ℕ→ℝ
  | 0 => 4
  | 1 => 4+2*(1+10*X)*5*X^2
  | k+2 => scoreJetUpper X (k+1)+
      (2:ℝ)^(k+2)*(1+10*X)*10*X^2*(Fintype.card (OrderedFinpartition (k+2)):ℝ)*
        scoreJetOuter (k+2) X*(X*(1+scoreJetUpper X (k+1)))^(k+2)

theorem scoreJetUpper_nonneg {X : ℝ} (hX : 0≤ X) (k : ℕ) : 0≤ scoreJetUpper X k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rcases k with _ | _ | k
    · norm_num [scoreJetUpper]
    · unfold scoreJetUpper; positivity
    · rw [scoreJetUpper]
      have hh := ih (k+1) (by omega)
      have ho : 0≤ scoreJetOuter (k+2) X :=
        mul_nonneg (mul_nonneg (by norm_num) (sum_nonneg fun j _=>scoreJetConstant_nonneg j)) (pow_nonneg hX _)
      positivity

theorem scoreJetUpper_monotone {X : ℝ} (hX : 0≤ X) : Monotone (scoreJetUpper X) := by
  apply monotone_nat_of_le_succ
  intro k
  cases k with
  | zero => unfold scoreJetUpper; exact le_add_of_nonneg_right (by positivity)
  | succ k =>
    rw [scoreJetUpper]
    have h := scoreJetUpper_nonneg hX (k+1)
    have ho : 0≤ scoreJetOuter (k+2) X :=
      mul_nonneg (mul_nonneg (by norm_num) (sum_nonneg fun j _=>scoreJetConstant_nonneg j)) (pow_nonneg hX _)
    exact le_add_of_nonneg_right (by positivity)

theorem scorePairMap_first_mass_bound {M : Matrix ι ι ℝ}
    (hM : M.IsSymm) (hM₀ : ∀ i j,0≤ M i j) (hM₁ : ∀ i j,M i j≤ 1)
    {η lam H : ℝ} (hη : 0<η) (hlam : 0≤ lam) (hH : 0≤ H)
    (hrow : ∀ i,∑ j,M i j≤ H) (μ h : ι→ℝ) (hh : ‖h‖≤ 1)
    (htrace : let S := scorePairMap hM hM₀ hM₁ hη hlam
     (∑ i,deriv (scoreFunction η lam) ((M *ᵥ (S μ).2) i)) +
       ∑ i,deriv (scoreFOdd (scoreFunction η lam)) ((M *ᵥ (μ-(S μ).1)) i) ≤ 5*lam) :
    let S := scorePairMap hM hM₀ hM₁ hη hlam
    let u := fderiv ℝ S μ h
    scoreMass u.1+scoreMass u.2≤ (1+10*lam)*(5*lam*H) := by
  intro S u
  let D := fun i=>deriv (scoreFunction η lam) ((M *ᵥ (S μ).2) i)
  let E := fun i=>deriv (scoreFOdd (scoreFunction η lam)) ((M *ᵥ (μ-(S μ).1)) i)
  have hD (i : ι) : 0≤ D i := (scoreFunction_monotone hη hlam).deriv_nonneg
  have hE (i : ι) : 0≤ E i := (scoreFOdd_monotone (scoreFunction_monotone hη hlam)).deriv_nonneg
  have hlin := scorePairMap_linearized hM hM₀ hM₁ hη hlam μ h
  let e₂ := fun i=>E i*(M *ᵥ h) i
  have hb : ∀ i,u.2 i= -(E i*(M *ᵥ u.1) i)+e₂ i := by
    intro i
    have hh := hlin.2 i
    change u.2 i=E i*(M *ᵥ (h-u.1)) i at hh
    rw [mulVec_sub,Pi.sub_apply] at hh
    dsimp [e₂]
    linarith
  have hm := scoreLinearized_inhomogeneous_mass_bound hM
    (fun i j=>by rw [abs_of_nonneg (hM₀ i j)]; exact hM₁ i j) hD hE
    (e₁:=0) (fun i=>by simpa using hlin.1 i) hb (show 0≤ 5*lam by positivity) htrace
  have he₂ : scoreMass e₂≤ 5*lam*H := by
    unfold scoreMass e₂
    calc
      _ ≤ ∑ i,E i*H := by
        apply sum_le_sum
        intro i _
        rw [abs_mul,abs_of_nonneg (hE i)]
        apply mul_le_mul_of_nonneg_left _ (hE i)
        have hL := scoreMatrix_row_opNorm hH hM₀ hrow i
        let L := (ContinuousLinearMap.proj i : (ι→ℝ)→L[ℝ] ℝ).comp M.mulVecLin.toContinuousLinearMap
        exact (L.le_of_opNorm_le hL h).trans (by nlinarith [mul_le_mul_of_nonneg_left hh hH])
      _ = (∑ i,E i)*H := by rw [sum_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (by have hDn : 0≤ ∑ i,D i := sum_nonneg fun i _=>hD i; dsimp [D,E] at *; linarith) hH
  have hzero : scoreMass (0 : ι→ℝ)=0 := by simp [scoreMass]
  rw [hzero,zero_add] at hm
  exact hm.trans (by
    have h := mul_le_mul_of_nonneg_left he₂ (show 0≤ 1+10*lam by positivity)
    convert h using 1; ring)

theorem scorePairMap_all_jet_bounds {M : Matrix ι ι ℝ}
    (hM : M.IsSymm) (hM₀ : ∀ i j,0≤ M i j) (hM₁ : ∀ i j,M i j≤ 1)
    {η lam H : ℝ} (hη : 0<η) (hlam : 0≤ lam) (hl : 4≤ lam*η)
    (hH : 0≤ H) (hrow : ∀ i,∑ j,M i j≤ H)
    (μ : ι→ℝ) (hμ : ∀ i,0≤ μ i) (hm : ∑ i,μ i=1)
    (htrace : let S := scorePairMap hM hM₀ hM₁ hη hlam
      (∑ i,deriv (scoreFunction η lam) ((M *ᵥ (S μ).2) i)) +
        ∑ i,deriv (scoreFOdd (scoreFunction η lam)) ((M *ᵥ (μ-(S μ).1)) i) ≤ 5*lam) :
    ∀ k : ℕ, let S := scorePairMap hM hM₀ hM₁ hη hlam
      let X := 1+H+lam+1/η
      ‖iteratedFDeriv ℝ k S μ‖≤ scoreJetUpper X k ∧
      ∀ v : Fin k→(ι→ℝ), (∀ i,‖v i‖≤ 1) →
        scoreMass (iteratedFDeriv ℝ k S μ v).1+scoreMass (iteratedFDeriv ℝ k S μ v).2≤ scoreJetUpper X k := by
  let S := scorePairMap hM hM₀ hM₁ hη hlam
  let X := 1+H+lam+1/η
  have hX : 1≤ X := by dsimp [X]; linarith [show 0≤ 1/η by positivity]
  have hs : ContDiff ℝ ∞ S := scoreSolutionMap_smooth hM hM₀ hM₁ hη hlam
  have hms := scoreSolution_mass_score hM hη hl hμ hm
    (scoreSolutionMap hM hM₀ hM₁ hη hlam μ)
  have hmass : scoreMass (S μ).1+scoreMass (S μ).2≤ 4 := hms.1
  have hmy : 0≤ scoreMass (S μ).1 := sum_nonneg fun _ _=>abs_nonneg _
  have hmv : 0≤ scoreMass (S μ).2 := sum_nonneg fun _ _=>abs_nonneg _
  have hμmass : scoreMass μ=1 := by unfold scoreMass; simp_rw [abs_of_nonneg (hμ _)]; exact hm
  have hcol (j : ι) : ∑ i,M i j≤ H := by
    calc
      _ = ∑ i,M j i := sum_congr rfl fun i _=>hM.apply j i
      _ ≤ _ := hrow j
  have hz : scoreMass (M *ᵥ (S μ).2)≤ H*scoreMass (S μ).2 := matrix_score_mass hM₀ hcol _
  have hw := matrix_score_mass hM₀ hcol (μ-(S μ).1)
  have hsub : scoreMass (μ-(S μ).1)≤ 1+scoreMass (S μ).1 := by
    rw [← hμmass]
    unfold scoreMass
    rw [← sum_add_distrib]
    exact sum_le_sum fun i _=>abs_sub _ _
  have hzw : scoreMass (M *ᵥ (S μ).2)+scoreMass (M *ᵥ (μ-(S μ).1))≤ 5*H := by
    have h := hw.trans (mul_le_mul_of_nonneg_left hsub hH)
    nlinarith [mul_le_mul_of_nonneg_left hmass hH]
  have hD (i : ι) : 0≤ deriv (scoreFunction η lam) ((M *ᵥ (S μ).2) i) :=
    (scoreFunction_monotone hη hlam).deriv_nonneg
  have hE (i : ι) : 0≤ deriv (scoreFOdd (scoreFunction η lam)) ((M *ᵥ (μ-(S μ).1)) i) :=
    (scoreFOdd_monotone (scoreFunction_monotone hη hlam)).deriv_nonneg
  have hfirst₁ (v : Fin 1→(ι→ℝ)) (hv : ∀ i,‖v i‖≤ 1) :
      scoreMass (iteratedFDeriv ℝ 1 S μ v).1+scoreMass (iteratedFDeriv ℝ 1 S μ v).2≤ (1+10*X)*5*X^2 := by
    rw [iteratedFDeriv_one_apply]
    have h := scorePairMap_first_mass_bound hM hM₀ hM₁ hη hlam hH hrow μ (v 0) (hv 0) htrace
    have hXlam : lam≤ X := by dsimp [X]; linarith [show 0≤ 1/η by positivity]
    have hXH : H≤ X := by dsimp [X]; linarith [show 0≤ 1/η by positivity]
    exact h.trans (by nlinarith [mul_le_mul hXlam hXH hH (by linarith : 0≤ X),
      mul_le_mul_of_nonneg_right hXlam (show 0≤ H by exact hH),
      mul_le_mul_of_nonneg_right hXH (show 0≤ X by linarith)])
  intro k
  change ‖iteratedFDeriv ℝ k S μ‖≤ scoreJetUpper X k ∧ _
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rcases k with _ | _ | k
    · rw [norm_iteratedFDeriv_zero]
      refine ⟨(scorePair_norm_le_mass _).trans hmass,fun v _=>?_⟩
      simpa [iteratedFDeriv_zero_apply,scoreJetUpper] using hmass
    · have hB : 0≤ (1+10*X)*5*X^2 := by positivity
      have hNorm := scoreJet_unit_opNorm (iteratedFDeriv ℝ 1 S μ) hB
        (fun v hv=>(scorePair_norm_le_mass _).trans (hfirst₁ v hv))
      exact ⟨hNorm.trans (by unfold scoreJetUpper; linarith),
        fun v hv=>(hfirst₁ v hv).trans (by unfold scoreJetUpper; nlinarith)⟩
    · let k' := k+2
      let prev := scoreJetUpper X (k+1)
      let A := scoreJetOuter k' X
      let B := X*(1+prev)
      let C := (Fintype.card (OrderedFinpartition k'):ℝ)*A*B^k'
      have hprev : 0≤ prev := scoreJetUpper_nonneg (by linarith) _
      have hA : 0≤ A := mul_nonneg (mul_nonneg (by norm_num) (sum_nonneg fun _ _=>scoreJetConstant_nonneg _)) (by positivity)
      have hB : 1≤ B := by dsimp [B]; nlinarith
      have hstep (v : Fin k'→(ι→ℝ)) (hv : ∀ i,‖v i‖≤ 1) :
          scoreMass (iteratedFDeriv ℝ k' S μ v).1+scoreMass (iteratedFDeriv ℝ k' S μ v).2≤
            (1+10*X)*10*X^2*C := by
        have hbound (m : ℕ) (hm₁ : 0< m) (hm₂ : m< k') :
            ‖iteratedFDeriv ℝ m S μ‖≤ prev :=
          (ih m hm₂).1.trans (scoreJetUpper_monotone (by linarith) (by omega : m≤ k+1))
        have houter (i : ι) (m : ℕ) (hm₁ : 2≤ m) (hm₂ : m≤ k') :
            ‖iteratedFDeriv ℝ m (scoreFunction η lam) ((M *ᵥ (S μ).2) i)‖≤ A ∧
            ‖iteratedFDeriv ℝ m (scoreFOdd (scoreFunction η lam)) ((M *ᵥ (μ-(S μ).1)) i)‖≤ A := by
          have hyim : |(S μ).1 i|≤ scoreMass (S μ).1 :=
            single_le_sum (f:=fun j=>|(S μ).1 j|) (fun _ _=>abs_nonneg _) (mem_univ i)
          have hvim : |(S μ).2 i|≤ scoreMass (S μ).2 :=
            single_le_sum (f:=fun j=>|(S μ).2 j|) (fun _ _=>abs_nonneg _) (mem_univ i)
          have hyi : (S μ).1 i≤ 4 := (le_abs_self _).trans (hyim.trans (by linarith))
          have hvi : |(S μ).2 i|≤ 4 := hvim.trans (by linarith)
          have hfy : scoreFunction η lam ((M *ᵥ (S μ).2) i)≤ 4 :=
            ((scoreSolutionMap hM hM₀ hM₁ hη hlam μ).eqY i).symm.le.trans hyi
          have hfv : |scoreFOdd (scoreFunction η lam) ((M *ᵥ (μ-(S μ).1)) i)|≤ 4 := by
            have hvEq : (S μ).2 i=scoreFOdd (scoreFunction η lam) ((M *ᵥ (μ-(S μ).1)) i) :=
              (scoreSolutionMap hM hM₀ hM₁ hη hlam μ).eqV i
            rw [← hvEq]
            exact hvi
          have h₁ := scoreFunction_jet_bound m hη hlam hfy
          have h₂ := scoreFOdd_jet_bound m hη hlam hfv
          have hconst : scoreJetConstant m≤ ∑ j ∈ range (k'+1),scoreJetConstant j :=
            single_le_sum (f:=scoreJetConstant) (fun _ _=>scoreJetConstant_nonneg _) (mem_range.mpr (Nat.lt_succ_of_le hm₂))
          have hpow : (lam+1/η+1)^m≤ X^k' :=
            (pow_le_pow_left₀ (by positivity) (by dsimp [X]; linarith) _).trans (pow_le_pow_right₀ hX hm₂)
          have hmul := mul_le_mul hconst hpow (by positivity) (sum_nonneg fun _ _=>scoreJetConstant_nonneg _)
          have hpos : 0≤ (∑ j ∈ range (k'+1),scoreJetConstant j)*X^k' :=
            mul_nonneg (sum_nonneg fun _ _=>scoreJetConstant_nonneg _) (by positivity)
          have htwo : 2*(scoreJetConstant m*(lam+1/η+1)^m)≤
              2*((∑ j ∈ range (k'+1),scoreJetConstant j)*X^k') :=
            mul_le_mul_of_nonneg_left hmul (by norm_num)
          exact ⟨h₁.trans (hmul.trans (by dsimp [A,scoreJetOuter]; linarith only [hpos])),
            h₂.trans (by dsimp [A,scoreJetOuter]; linarith only [htwo])⟩
        have hinner (i : ι) (m : ℕ) (hm₁ : 0< m) (hm₂ : m< k') :
            ‖iteratedFDeriv ℝ m (fun a=>(M *ᵥ (S a).2) i) μ‖≤ B ∧
            ‖iteratedFDeriv ℝ m (fun a=>(M *ᵥ (a-(S a).1)) i) μ‖≤ B := by
          have h := scoreHigherDeriv_matrix_coord_norm S hs hH hM₀ hrow μ hm₁ i
          have h' : H*(1+‖iteratedFDeriv ℝ m S μ‖)≤ B := by
            dsimp [B]
            exact mul_le_mul (by dsimp [X]; linarith [show 0≤ 1/η by positivity])
              (by linarith [hbound m hm₁ hm₂]) (by positivity) (by linarith)
          exact ⟨h.1.trans h',h.2.trans h'⟩
        obtain ⟨e₁,e₂,he₁,he₂,he⟩ := scorePairMap_higher_step hM hM₀ hM₁ hη hlam μ k' (by omega)
          v hv hA hB houter hinner
        have hE := scoreLinearized_inhomogeneous_mass_bound hM
          (fun i j=>by rw [abs_of_nonneg (hM₀ i j)]; exact hM₁ i j)
          hD hE he₁ he₂ (show 0≤ 5*lam by positivity) htrace
        have hC : 0≤ C := by dsimp [C]; positivity
        have hXe : 1/η≤ X := by dsimp [X]; linarith
        have hXH : H≤ X := by dsimp [X]; linarith [show 0≤ 1/η by positivity]
        have hxl : lam≤ X := by dsimp [X]; linarith [show 0≤ 1/η by positivity]
        have hEbound : scoreMass e₁+scoreMass e₂≤ 10*X^2*C := by
          have hh := mul_le_mul (show 2*C/η≤ 2*C*X by
            rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left (by simpa [one_div] using hXe) (by positivity))
            (hzw.trans (mul_le_mul_of_nonneg_left hXH (by norm_num : (0:ℝ)≤ 5)))
            (add_nonneg (sum_nonneg fun _ _=>abs_nonneg _) (sum_nonneg fun _ _=>abs_nonneg _) :
              0≤ scoreMass (M *ᵥ (S μ).2)+scoreMass (M *ᵥ (μ-(S μ).1)))
            (by positivity : 0≤ 2*C*X)
          exact he.trans (hh.trans_eq (by ring))
        have hmul := mul_le_mul (show 1+2*(5*lam)≤ 1+10*X by linarith) hEbound
          (add_nonneg (sum_nonneg fun _ _=>abs_nonneg _) (sum_nonneg fun _ _=>abs_nonneg _) :
            0≤ scoreMass e₁+scoreMass e₂) (by positivity)
        exact hE.trans (hmul.trans_eq (by ring))
      have hnB : 0≤ (1+10*X)*10*X^2*C := by dsimp [C]; positivity
      have hnorm := scoreJet_unit_opNorm (iteratedFDeriv ℝ k' S μ) hnB
        (fun v hv=>(scorePair_norm_le_mass _).trans (hstep v hv))
      have hK : (1+10*X)*10*X^2*C≤ (2:ℝ)^k'*((1+10*X)*10*X^2*C) :=
        le_mul_of_one_le_left hnB (one_le_pow₀ (by norm_num))
      have hfinal : (2:ℝ)^k'*((1+10*X)*10*X^2*C)≤ scoreJetUpper X (k+2) := by
        rw [scoreJetUpper]
        calc
          _ ≤ prev + (2:ℝ)^k'*((1+10*X)*10*X^2*C) := le_add_of_nonneg_left hprev
          _ = _ := by dsimp [C,A,B,k',prev]; ring
      exact ⟨hnorm.trans hfinal, fun v hv=>(hstep v hv).trans (hK.trans hfinal)⟩

def scoreJetUpperPolynomial : ℕ→Polynomial ℝ
  | 0 => Polynomial.C 4
  | 1 => Polynomial.C 4 + Polynomial.C 2 * (1+Polynomial.C 10*Polynomial.X)*
      Polynomial.C 5*Polynomial.X^2
  | k+2 => scoreJetUpperPolynomial (k+1) +
      Polynomial.C ((2:ℝ)^(k+2)) * (1+Polynomial.C 10*Polynomial.X) *
      Polynomial.C 10*Polynomial.X^2 *
      Polynomial.C (Fintype.card (OrderedFinpartition (k+2)):ℝ) *
      (Polynomial.C (2*(∑ j ∈ range (k+3),scoreJetConstant j))*Polynomial.X^(k+2)) *
      (Polynomial.X*(1+scoreJetUpperPolynomial (k+1)))^(k+2)

theorem scoreJetUpperPolynomial_eval (X : ℝ) (k : ℕ) :
    (scoreJetUpperPolynomial k).eval X=scoreJetUpper X k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rcases k with _ | _ | k
    · simp [scoreJetUpperPolynomial,scoreJetUpper]
    · simp [scoreJetUpperPolynomial,scoreJetUpper]
    · rw [scoreJetUpperPolynomial,scoreJetUpper]
      simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_one,Polynomial.eval_C,
        Polynomial.eval_X,Polynomial.eval_pow]
      rw [ih (k+1) (by omega)]
      rfl

theorem scoreJetUpper_monotone_arg {X Y : ℝ} (hX : 0≤ X) (hXY : X≤ Y) (k : ℕ) :
    scoreJetUpper X k≤ scoreJetUpper Y k := by
  have hY := hX.trans hXY
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rcases k with _ | _ | k
    · simp [scoreJetUpper]
    · unfold scoreJetUpper
      gcongr
    · rw [scoreJetUpper,scoreJetUpper]
      have hx := scoreJetUpper_nonneg hX (k+1)
      have hy := scoreJetUpper_nonneg hY (k+1)
      have hp := ih (k+1) (by omega)
      have ho : scoreJetOuter (k+2) X≤ scoreJetOuter (k+2) Y := by
        unfold scoreJetOuter
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hX hXY _)
          (mul_nonneg (by norm_num) (sum_nonneg fun _ _=>scoreJetConstant_nonneg _))
      have hox : 0≤ scoreJetOuter (k+2) X :=
        mul_nonneg (mul_nonneg (by norm_num) (sum_nonneg fun _ _=>scoreJetConstant_nonneg _)) (pow_nonneg hX _)
      have hoy : 0≤ scoreJetOuter (k+2) Y := hox.trans ho
      gcongr

theorem scoreLambda_polynomial_bound {r η CG H : ℝ}
    (hr : 0≤ r) (hη : 0<η) (hη1 : η≤ 1) (hCG : 0≤ CG) (hH : 0≤ H) :
    1+H+scoreLambda CG r η+1/η ≤ (2+H+CG*(r+1))*(1/η)^2 := by
  let a := 1/η
  have ha : 1≤ a := (le_div_iff₀ hη).mpr (by simpa using hη1)
  have hl := Real.log_le_sub_one_of_pos (by linarith : 0< a)
  have hlog : Real.log a≤ a := by linarith
  have ha2 : a≤ a^2 := by nlinarith
  have h1 : 1≤ a^2 := ha.trans ha2
  have hLambda : scoreLambda CG r η ≤ CG*(r+1)*a^2 := by
    unfold scoreLambda
    change CG*(r+Real.log a)/η≤ _
    rw [div_eq_mul_inv]
    have hh := mul_le_mul_of_nonneg_left hlog hCG
    have hterm := mul_le_mul_of_nonneg_right (show CG*(r+Real.log a)≤ CG*(r+a) by nlinarith) (by linarith : 0≤ a)
    rw [show η⁻¹=a by simp [a]]
    have hh' := mul_le_mul_of_nonneg_left ha (show 0≤ CG*r*a by positivity)
    nlinarith
  change 1+H+scoreLambda CG r η+a≤ _
  nlinarith [mul_le_mul_of_nonneg_left h1 hH]

theorem scoreUniformPolynomialBounds_fixed {c : ℝ} :
    ∀ (r : ℝ),1≤ r → ∀ k : ℕ,∃ p : Polynomial ℝ,
      ∀ (ι : Type*) [Fintype ι] {η : ℝ} (hη : 0<η) (_hηmax : η≤ 1/1000)
      (M : Matrix ι ι ℝ) (hM : M.IsSymm) (hM₀ : ∀ i j,0≤ M i j) (hM₁ : ∀ i j,M i j≤ 1)
      (_hrow : ∀ j,∑ i,M i j≤ Real.exp (c*r))
      (μ : ι→ℝ) (_hμ : ∀ i,0≤ μ i) (_hm : ∑ i,μ i=1)
      (hlam : 0≤ scoreLambda (scoreCG c) r η),
      let S := scorePairMap hM hM₀ hM₁ hη hlam
      ∀ v : Fin k→(ι→ℝ), (∀ i,‖v i‖≤ 1) →
        scoreMass (iteratedFDeriv ℝ k S μ v).1+scoreMass (iteratedFDeriv ℝ k S μ v).2≤ p.eval (1/η) := by
  let CG := scoreCG c
  have hCG : 0<CG := by dsimp [CG]; linarith [scoreCG_ge_four c]
  intro r hr k
  let H := Real.exp (c*r)
  let D := 2+H+CG*(r+1)
  let p := (scoreJetUpperPolynomial k).comp (Polynomial.C D*Polynomial.X^2)
  refine ⟨p,?_⟩
  intro ι _ η hη hηmax M hM hM₀ hM₁ hrow μ hμ hm hlam S v hv
  let a := scoreSolutionMap hM hM₀ hM₁ hη hlam μ
  have ht := scoreLambda_trace_fixed (c:=c) ι hr hη hηmax hM hM₀ hrow hμ hm a
  have hrow' (i : ι) : ∑ j,M i j≤ H := by
    calc
      _ = ∑ j,M j i := sum_congr rfl fun j _=>hM.apply j i
      _ ≤ _ := hrow i
  have hb := (scorePairMap_all_jet_bounds hM hM₀ hM₁ hη hlam ht.1 (Real.exp_nonneg _) hrow' μ hμ hm ht.2 k).2 v hv
  have hx : 0≤ 1+H+scoreLambda CG r η+1/η := by dsimp [H]; positivity
  have hX := scoreLambda_polynomial_bound (by linarith : 0≤ r) hη
    (by linarith : η≤ 1) hCG.le (Real.exp_nonneg (c*r))
  have hpoly : p.eval (1/η)=scoreJetUpper (D*(1/η)^2) k := by
    unfold p
    simp only [Polynomial.eval_comp,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,Polynomial.eval_pow]
    exact scoreJetUpperPolynomial_eval _ _
  rw [hpoly]
  exact hb.trans (scoreJetUpper_monotone_arg hx hX k)

theorem scoreUniformPolynomialBounds {c : ℝ} :
    ∃ CG : ℝ, 0< CG ∧ ∀ (r : ℝ),1≤ r → ∀ k : ℕ,∃ p : Polynomial ℝ,
      ∀ (ι : Type*) [Fintype ι] {η : ℝ} (hη : 0<η) (_hηmax : η≤ 1/1000)
      (M : Matrix ι ι ℝ) (hM : M.IsSymm) (hM₀ : ∀ i j,0≤ M i j) (hM₁ : ∀ i j,M i j≤ 1)
      (_hrow : ∀ j,∑ i,M i j≤ Real.exp (c*r))
      (μ : ι→ℝ) (_hμ : ∀ i,0≤ μ i) (_hm : ∑ i,μ i=1)
      (hlam : 0≤ scoreLambda CG r η),
      let S := scorePairMap hM hM₀ hM₁ hη hlam
      ∀ v : Fin k→(ι→ℝ), (∀ i,‖v i‖≤ 1) →
        scoreMass (iteratedFDeriv ℝ k S μ v).1+scoreMass (iteratedFDeriv ℝ k S μ v).2≤ p.eval (1/η) := by
  exact ⟨scoreCG c,by linarith [scoreCG_ge_four c],scoreUniformPolynomialBounds_fixed (c:=c)⟩

theorem scorePairMap_weighted {M : Matrix ι ι ℝ} (hM : M.IsSymm)
    (hM₀ : ∀ i j, 0≤ M i j) (hM₁ : ∀ i j, M i j≤1)
    {η lam : ℝ} (hη : 0<η) (hlam : 0<lam) (μ : ι→ℝ)
    (htrace : let S := scorePairMap hM hM₀ hM₁ hη hlam.le
      (∑ i,deriv (scoreFunction η lam) ((M *ᵥ (S μ).2) i)) +
        ∑ i,deriv (scoreFOdd (scoreFunction η lam)) ((M *ᵥ (μ-(S μ).1)) i)≤5*lam) :
    let S := scorePairMap hM hM₀ hM₁ hη hlam.le
    let w := fun i=>deriv (scoreFunction η lam) ((M *ᵥ (S μ).2) i)/lam
    (∀ i,0≤w i) ∧ (∑ i,w i)≤5 ∧
      ∀ h : ι→ℝ, let d := (fderiv ℝ S μ h).1
        (∀ i,w i=0→d i=0) ∧
        Real.sqrt (scoreWeightedSquare w d)≤ Real.sqrt 5*lam*‖M *ᵥ h‖ := by
  let S := scorePairMap hM hM₀ hM₁ hη hlam.le
  let D := fun i=>deriv (scoreFunction η lam) ((M *ᵥ (S μ).2) i)
  let E := fun i=>deriv (scoreFOdd (scoreFunction η lam)) ((M *ᵥ (μ-(S μ).1)) i)
  have hD (i : ι) : 0≤D i := (scoreFunction_monotone hη hlam.le).deriv_nonneg
  have hE (i : ι) : 0≤E i := (scoreFOdd_monotone (scoreFunction_monotone hη hlam.le)).deriv_nonneg
  have ht : (∑ i,D i)+(∑ i,E i)≤5*lam := htrace
  have htD : ∑ i,D i≤5*lam := by linarith [sum_nonneg fun i (hi : i∈univ)=>hE i]
  have htE : ∑ i,E i≤5*lam := by linarith [sum_nonneg fun i (hi : i∈univ)=>hD i]
  refine ⟨fun i=>div_nonneg (hD i) hlam.le,?_,?_⟩
  · change (∑ i,D i/lam)≤5
    rw [← sum_div]
    exact (div_le_iff₀ hlam).mpr htD
  · intro h
    let a := (fderiv ℝ S μ h).1
    let b := (fderiv ℝ S μ h).2
    obtain ⟨ha,hb⟩ := scorePairMap_linearized hM hM₀ hM₁ hη hlam.le μ h
    change (∀ i,D i/lam=0→a i=0) ∧ _
    refine ⟨fun i hi=>?_,scoreLinearized_weighted_bound hM hD hE ha hb hlam (by norm_num) htE⟩
    have hz : D i=0 := (div_eq_zero_iff.mp hi).resolve_right hlam.ne'
    change a i=0
    rw [show a i=D i*(M *ᵥ b) i from ha i,hz,zero_mul]

theorem scoreGlobalMap_restrict_of_contains {G : Type*} [DecidableEq G] [PseudoMetricSpace G]
    {r η lam : ℝ} (hr : 0< r) (hη : 0<η) (hlam : 0≤ lam)
    (hballs : ∀ k : G,(Metric.ball k (6*r)).Finite) (μ : G→₀ℝ)
    (S : Finset G) (hS : ∀ i k, μ k≠0 → dist i k<6*r → i∈S) :
    let M : Matrix S S ℝ := Matrix.of (scoreKernel r)
    let hM : M.IsSymm := by ext i j; exact scoreKernel_symm r j i
    scoreGlobalMapSigned hr hη hlam hballs μ =
      scoreFiniteExtend S (scoreMap hM (scoreKernel_nonneg r) (scoreKernel_le_one r) hη hlam
        (fun i:S=>μ i)) := by
  classical
  let a := Classical.choice (scoreGlobalSolution_exists_signed hr hη hlam μ hballs)
  have hμS : μ.support⊆S := fun i hi=>hS i i (Finsupp.mem_support_iff.mp hi) (by simp; positivity)
  have hyS : a.y.support⊆S := by
    intro i hi
    obtain ⟨k,hk,hd⟩ := scoreGlobalSolution_support_signed hr hη a i (Finsupp.mem_support_iff.mp hi)
    exact hS i k hk (by linarith)
  have hvS : a.v.support⊆S := by
    intro i hi
    obtain ⟨k,hk,hd⟩ := scoreGlobalSolution_v_support_signed hr hη a i (Finsupp.mem_support_iff.mp hi)
    exact hS i k hk hd
  let M : Matrix S S ℝ := Matrix.of (scoreKernel r)
  let hM : M.IsSymm := by ext i j; exact scoreKernel_symm r j i
  let b := scoreGlobalSolution_restrict a S hμS hyS hvS
  let F := scoreMap hM (scoreKernel_nonneg r) (scoreKernel_le_one r) hη hlam
  have he : b.y=F (fun i:S=>μ i) := congrArg ScoreSolution.y
    (scoreSolution_unique hM (scoreFunction_monotone hη hlam) b
      (scoreSolutionMap hM (scoreKernel_nonneg r) (scoreKernel_le_one r) hη hlam (fun i:S=>μ i)))
  rw [scoreGlobalMapSigned_eq_choice]
  change a.y=scoreFiniteExtend S (F (fun i:S=>μ i))
  ext i
  by_cases hi : i∈S
  · rw [scoreFiniteExtend_in S _ ⟨i,hi⟩]
    exact congrFun he ⟨i,hi⟩
  · rw [scoreFiniteExtend_out S _ hi]
    exact Finsupp.notMem_support_iff.mp (fun h=>hi (hyS h))

theorem scoreLambda_positive {CG r η : ℝ} (hCG : 0<CG) (hr : 1≤ r)
    (hη : 0<η) (hη1 : η≤1) : 0< scoreLambda CG r η := by
  have hl : 0≤ Real.log (1/η) := Real.log_nonneg ((le_div_iff₀ hη).mpr (by simpa using hη1))
  unfold scoreLambda
  exact div_pos (mul_pos hCG (by linarith)) hη

theorem scoreGlobalMap_probability {G : Type*} [DecidableEq G] [PseudoMetricSpace G]
    {r η lam : ℝ} (hr : 0< r) (hη : 0<η) (hlam : 0≤ lam) (hl : 4≤lam*η)
    (hballs : ∀ k : G,(Metric.ball k (6*r)).Finite)
    (μ : G→₀ℝ) (hμ : ∀ i,0≤μ i) (hm : μ.sum (fun _ a=>a)=1) :
    let y := scoreGlobalMapSigned hr hη hlam hballs μ
    (∀ i,0≤y i) ∧ scoreGlobalMass y≤4 ∧
    (∀ i,y i≠0→∃ j,μ j≠0∧dist i j<4*r) ∧
    (∀ i,|scoreGlobalAction r (y-μ) i|≤2*η) := by
  dsimp only
  rw [scoreGlobalMapSigned_eq_choice]
  let a := Classical.choice (scoreGlobalSolution_exists_signed hr hη hlam μ hballs)
  obtain ⟨hb,he⟩ := scoreGlobalSolution_mass_score hη hl hμ hm a
  refine ⟨fun i=>?_,?_,fun i hi=>scoreGlobalSolution_support_signed hr hη a i hi,he⟩
  · change 0≤a.y i
    rw [a.eqY]
    exact scoreFunction_nonneg _ _ _
  · have hv : 0≤ scoreGlobalMass a.v := sum_nonneg fun _ _=>abs_nonneg _
    exact (le_add_of_nonneg_right hv).trans hb

theorem scoreGlobalMap_equivariant {G : Type*} [DecidableEq G] [PseudoMetricSpace G]
    {r η lam : ℝ} (hr : 0< r) (hη : 0<η) (hlam : 0≤ lam)
    (hballs : ∀ k : G,(Metric.ball k (6*r)).Finite)
    (μ : G→₀ℝ) (e : Equiv.Perm G) (he : ∀ i j,dist (e i) (e j)=dist i j) :
    scoreGlobalMapSigned hr hη hlam hballs (μ.mapDomain e) =
      (scoreGlobalMapSigned hr hη hlam hballs μ).mapDomain e := by
  rw [scoreGlobalMapSigned_eq_choice,scoreGlobalMapSigned_eq_choice]
  exact scoreGlobalSolution_equivariant (scoreFunction_monotone hη hlam) e he
    (Classical.choice (scoreGlobalSolution_exists_signed hr hη hlam μ hballs))
    (Classical.choice (scoreGlobalSolution_exists_signed hr hη hlam (μ.mapDomain e) hballs))

theorem scoreMap_iterated_eq {M : Matrix ι ι ℝ} (hM : M.IsSymm)
    (hM₀ : ∀ i j,0≤M i j) (hM₁ : ∀ i j,M i j≤1)
    {η lam : ℝ} (hη : 0<η) (hlam : 0≤lam) (μ : ι→ℝ) (k : ℕ) (v : Fin k→ι→ℝ) :
    iteratedFDeriv ℝ k (scoreMap hM hM₀ hM₁ hη hlam) μ v=
      (iteratedFDeriv ℝ k (scorePairMap hM hM₀ hM₁ hη hlam) μ v).1 := by
  let S := scorePairMap hM hM₀ hM₁ hη hlam
  let P := ContinuousLinearMap.fst ℝ (ι→ℝ) (ι→ℝ)
  change iteratedFDeriv ℝ k (P∘S) μ v=_
  have hs : ContDiff ℝ ∞ S := scoreSolutionMap_smooth hM hM₀ hM₁ hη hlam
  rw [P.iteratedFDeriv_comp_left (x:=μ) hs.contDiffAt (by simp : (k:WithTop ℕ∞)≤∞)]
  rfl

theorem scoreMap_fderiv_eq {M : Matrix ι ι ℝ} (hM : M.IsSymm)
    (hM₀ : ∀ i j,0≤M i j) (hM₁ : ∀ i j,M i j≤1)
    {η lam : ℝ} (hη : 0<η) (hlam : 0≤lam) (μ h : ι→ℝ) :
    fderiv ℝ (scoreMap hM hM₀ hM₁ hη hlam) μ h=
      (fderiv ℝ (scorePairMap hM hM₀ hM₁ hη hlam) μ h).1 := by
  have he := scoreMap_iterated_eq hM hM₀ hM₁ hη hlam μ 1 (fun _=>h)
  simpa only [iteratedFDeriv_one_apply] using he

theorem scoreMap_polynomial_bound {M : Matrix ι ι ℝ} (hM : M.IsSymm)
    (hM₀ : ∀ i j,0≤M i j) (hM₁ : ∀ i j,M i j≤1)
    {r η CG H : ℝ} (hr : 1≤r) (hη : 0<η) (hη1 : η≤1) (hCG : 0<CG)
    (hH : 0≤H) (hrow : ∀ j,∑ i,M i j≤H)
    (μ : ι→ℝ) (hμ : ∀ i,0≤μ i) (hm : ∑ i,μ i=1)
    (hl : 4≤ scoreLambda CG r η*η)
    (htrace : let lam := scoreLambda CG r η
      let h := (scoreLambda_positive hCG hr hη hη1).le
      let a := scoreSolutionMap hM hM₀ hM₁ hη h μ
      (∑ i,deriv (scoreFunction η lam) ((M *ᵥ a.v) i)) +
        ∑ i,deriv (scoreFOdd (scoreFunction η lam)) ((M *ᵥ (μ-a.y)) i)≤5*lam)
    (k : ℕ) (v : Fin k→ι→ℝ) (hv : ∀ i,scoreMass (v i)≤1) :
    let hlam := (scoreLambda_positive hCG hr hη hη1).le
    let p := (scoreJetUpperPolynomial k).comp (Polynomial.C (2+H+CG*(r+1))*Polynomial.X^2)
    scoreMass (iteratedFDeriv ℝ k (scoreMap hM hM₀ hM₁ hη hlam) μ v)≤p.eval (1/η) := by
  let lam := scoreLambda CG r η
  let hlam := (scoreLambda_positive hCG hr hη hη1).le
  let X := 1+H+lam+1/η
  let D := 2+H+CG*(r+1)
  let p := (scoreJetUpperPolynomial k).comp (Polynomial.C D*Polynomial.X^2)
  have hrow' (i : ι) : ∑ j,M i j≤ H := by
    calc
      _ = ∑ j,M j i := sum_congr rfl fun j _=>hM.apply j i
      _ ≤ _ := hrow i
  have hvnorm (i : Fin k) : ‖v i‖≤1 := by
    apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ)≤1)).mpr
    intro j
    rw [Real.norm_eq_abs]
    exact (show |v i j|≤ scoreMass (v i) from
      single_le_sum (f:=fun j=>|v i j|) (fun _ _=>abs_nonneg _) (mem_univ j)).trans (hv i)
  have hb := (scorePairMap_all_jet_bounds hM hM₀ hM₁ hη hlam hl hH hrow' μ hμ hm htrace k).2 v hvnorm
  have hx : 0≤X := by dsimp [X]; positivity
  have hX : X≤D*(1/η)^2 := scoreLambda_polynomial_bound (by linarith) hη hη1 hCG.le hH
  have hpoly : p.eval (1/η)=scoreJetUpper (D*(1/η)^2) k := by
    unfold p
    simp only [Polynomial.eval_comp,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,Polynomial.eval_pow]
    exact scoreJetUpperPolynomial_eval _ _
  change scoreMass (iteratedFDeriv ℝ k (scoreMap hM hM₀ hM₁ hη hlam) μ v)≤p.eval (1/η)
  rw [scoreMap_iterated_eq,hpoly]
  apply le_trans _ (hb.trans (scoreJetUpper_monotone_arg hx hX k))
  exact le_add_of_nonneg_right (sum_nonneg fun _ _=>abs_nonneg _)

theorem lem_scores {G A : Type*} [Group G] [Fintype A] [DecidableEq G]
    (P : Group.Generators G A) :
    letI := P.normedGroup
    ∃ (CG : ℝ) (hCG : 4≤CG),
      (∀ (r η : ℝ) (hr : 1≤r) (hη : 0<η) (hηmax : η≤1/1000),
        let hlam := scoreLambda_positive (show 0<CG by linarith) hr hη (by linarith)
        let hr' : 0<r := by linarith
        let hballs := fun k : G=>scoreWordMetric_ball_finite P k (6*r)
        let Y := scoreGlobalMapSigned hr' hη hlam.le hballs
        (∀ (μ : G→₀ℝ), (∀ i,0≤μ i) → μ.sum (fun _ a=>a)=1 →
          (∀ i,0≤Y μ i) ∧ scoreGlobalMass (Y μ)≤4 ∧
          (∀ i,Y μ i≠0→∃ j,μ j≠0∧dist i j<4*r) ∧
          (∀ i,|scoreGlobalAction r (Y μ-μ) i|≤2*η)) ∧
        (∀ (μ : G→₀ℝ) (e : Equiv.Perm G), (∀ i j,dist (e i) (e j)=dist i j) →
          Y (μ.mapDomain e)=(Y μ).mapDomain e)) ∧
      (∀ (r : ℝ) (hr : 1≤r),
      ∃ B : ℕ→Polynomial ℝ, ∀ (S : Finset G) (η : ℝ) (hη : 0<η) (hηmax : η≤1/1000)
        (μ : S→ℝ) (_hμ : ∀ i,0≤μ i) (_hm : ∑ i,μ i=1),
      let M : Matrix S S ℝ := Matrix.of (scoreKernel r)
      let hM : M.IsSymm := by ext i j; exact scoreKernel_symm r j i
      let hlam := scoreLambda_positive (show 0<CG by linarith) hr hη (by linarith)
      let Y := scoreMap hM (scoreKernel_nonneg r) (scoreKernel_le_one r) hη hlam.le
      ContDiff ℝ ∞ Y ∧
      (∃ w : S→ℝ, (∀ i,0≤w i) ∧ (∑ i,w i)≤5 ∧ ∀ h : S→ℝ,
        (∀ i,w i=0→fderiv ℝ Y μ h i=0) ∧
        Real.sqrt (scoreWeightedSquare w (fderiv ℝ Y μ h))≤
          Real.sqrt 5*scoreLambda CG r η*‖M *ᵥ h‖) ∧
      (∀ k : ℕ,∀ v : Fin k→S→ℝ, (∀ i,scoreMass (v i)≤1) →
        scoreMass (iteratedFDeriv ℝ k Y μ v)≤(B k).eval (1/η))) := by
  let := P.normedGroup
  obtain ⟨c,hc,hrow⟩ := scoreWordMetric_row_bound P
  obtain ⟨CG,hCG,htrace⟩ := scoreLambda_trace_uniform_large (c:=c)
  refine ⟨CG,hCG,?_,?_⟩
  · intro r η hr hη hηmax hlam hr' hballs Y
    have hl : 4≤ scoreLambda CG r η*η := by
      unfold scoreLambda
      rw [div_mul_cancel₀ _ hη.ne']
      have hlog : 0≤ Real.log (1/η) := Real.log_nonneg ((le_div_iff₀ hη).mpr (by linarith))
      nlinarith [mul_nonneg (sub_nonneg.mpr hCG) (show 0≤r+Real.log (1/η)-1 by linarith)]
    refine ⟨fun μ hp hm=>scoreGlobalMap_probability hr' hη hlam.le hl hballs μ hp hm,?_⟩
    exact fun μ e he=>scoreGlobalMap_equivariant hr' hη hlam.le hballs μ e he
  · intro r hr
    let H := Real.exp (c*r)
    let B := fun k=>(scoreJetUpperPolynomial k).comp (Polynomial.C (2+H+CG*(r+1))*Polynomial.X^2)
    refine ⟨B,?_⟩
    intro S η hη hηmax μ hμ hm M hM hlam Y
    let a := scoreSolutionMap hM (scoreKernel_nonneg r) (scoreKernel_le_one r) hη hlam.le μ
    have ht := htrace S hr hη hηmax hM (scoreKernel_nonneg r) (hrow r hr S) hμ hm a
    have hw := scorePairMap_weighted hM (scoreKernel_nonneg r) (scoreKernel_le_one r) hη hlam μ ht.2
    let w := fun i=>deriv (scoreFunction η (scoreLambda CG r η)) ((M *ᵥ a.v) i)/scoreLambda CG r η
    refine ⟨scoreMap_smooth hM (scoreKernel_nonneg r) (scoreKernel_le_one r) hη hlam.le,?_,?_⟩
    · refine ⟨w,hw.1,hw.2.1,?_⟩
      intro h
      dsimp only [Y]
      rw [scoreMap_fderiv_eq hM (scoreKernel_nonneg r) (scoreKernel_le_one r) hη hlam.le μ h]
      exact hw.2.2 h
    · intro k v hv
      exact scoreMap_polynomial_bound hM (scoreKernel_nonneg r) (scoreKernel_le_one r) hr hη
        (by linarith : η≤1) (by linarith : 0<CG) (Real.exp_nonneg _) (hrow r hr S) μ hμ hm ht.1 ht.2 k v hv


def scorePathLift {G : Type*} [DecidableEq G] (S : Finset G) :
    (l : List (ℝ×G))→(∀ p∈l,p.2∈S)→List (ℝ×S)
  | [],_ => []
  | a::l,h => (a.1,⟨a.2,h a (List.mem_cons_self ..)⟩)::
      scorePathLift S l (fun p hp=>h p (List.mem_cons_of_mem _ hp))

theorem scorePathLift_map {G : Type*} [DecidableEq G] (S : Finset G)
    (l : List (ℝ×G)) (h : ∀ p∈l,p.2∈S) :
    (scorePathLift S l h).map (fun p=>(p.1,(p.2:G)))=l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [scorePathLift,ih]

theorem scorePathLift_sorted {G : Type*} [DecidableEq G] (S : Finset G)
    (l : List (ℝ×G)) (h : ∀ p∈l,p.2∈S) (hl : l.Pairwise (fun a b=>a.1≤b.1)) :
    (scorePathLift S l h).Pairwise (fun a b=>a.1≤b.1) := by
  rw [←scorePathLift_map S l h] at hl
  simpa only [List.pairwise_map] using hl

theorem scorePathLift_value {G : Type*} [DecidableEq G] (S : Finset G)
    (x : S) (l : List (ℝ×G)) (h : ∀ p∈l,p.2∈S) (t : ℝ) :
    (scorePathValue (G:=S) t x (scorePathLift S l h):G)=scorePathValue t (x:G) l := by
  induction l generalizing x with
  | nil => rfl
  | cons a l ih =>
    rcases a with ⟨c,g⟩
    simp only [scorePathLift,scorePathValue]
    split_ifs
    · exact ih _ _
    · rfl

theorem scorePathLift_jumps {G : Type*} [DecidableEq G] [PseudoMetricSpace G]
    (S : Finset G) (x : S) (l : List (ℝ×G)) (h : ∀ p∈l,p.2∈S) :
    scorePathJumps x (scorePathLift S l h)=scorePathJumps (x:G) l := by
  induction l generalizing x with
  | nil => rfl
  | cons a l ih =>
    rcases a with ⟨c,g⟩
    simp only [scorePathLift,scorePathJumps]
    rw [ih]
    rfl

theorem scorePathLift_totalJump {G : Type*} [DecidableEq G] [PseudoMetricSpace G]
    (S : Finset G) (x : S) (l : List (ℝ×G)) (h : ∀ p∈l,p.2∈S) :
    scorePathTotalJump x (scorePathLift S l h)=scorePathTotalJump (x:G) l := by
  unfold scorePathTotalJump
  rw [scorePathLift_jumps]

theorem scorePathLift_probability {G : Type*} [DecidableEq G]
    (S : Finset G) (x : S) (l : List (ℝ×G)) (h : ∀ p∈l,p.2∈S) (Q : Measure ℝ)
    (t : ℝ) (i : S) :
    scorePathProbability x (scorePathLift S l h) Q t i=scorePathProbability (x:G) l Q t i := by
  unfold scorePathProbability
  congr 1
  funext a
  rw [←scorePathLift_value S x l h (t+a)]
  simp only [Subtype.coe_inj]

def scorePathLabels {G : Type*} [DecidableEq G] (x : G) (l : List (ℝ×G)) : Finset G :=
  insert x (l.map Prod.snd).toFinset

theorem scorePathValue_mem_labels {G : Type*} [DecidableEq G]
    (x : G) (l : List (ℝ×G)) (t : ℝ) :
    scorePathValue t x l∈scorePathLabels x l := by
  induction l generalizing x with
  | nil => simp [scorePathValue,scorePathLabels]
  | cons a l ih =>
    rcases a with ⟨c,g⟩
    simp only [scorePathValue]
    split_ifs
    · have ht := ih g
      simp only [scorePathLabels,List.map_cons,List.toFinset_cons,mem_insert] at ht ⊢
      exact Or.inr ht
    · exact mem_insert_self _ _

theorem scorePathProbability_zero_outside {G : Type*} [DecidableEq G]
    (x : G) (l : List (ℝ×G)) (Q : Measure ℝ) (t : ℝ) (i : G)
    (hi : i∉scorePathLabels x l) :
    scorePathProbability x l Q t i=0 := by
  unfold scorePathProbability
  have he (a : ℝ) : scorePathValue (t+a) x l≠i := by
    intro e
    exact hi (e ▸ scorePathValue_mem_labels x l (t+a))
  simp [he]

theorem scorePathAverages_zero_outside {G : Type*} [DecidableEq G]
    (x : G) (l : List (ℝ×G)) (Q : ℕ→Measure ℝ) (Q₁ : Measure ℝ)
    (j : ℕ) (t : ℝ) (i : G) (hi : i∉scorePathLabels x l) :
    scoreAverages Q (scorePathProbability x l Q₁) j t i=0 := by
  induction j generalizing t with
  | zero => exact scorePathProbability_zero_outside x l Q₁ t i hi
  | succ j ih =>
    simp only [scoreAverages,scoreVectorConvolve,scoreScalarConvolve,ih,integral_zero]

theorem scorePathLift_averages {G : Type*} [DecidableEq G] (S : Finset G)
    (x : S) (l : List (ℝ×G)) (h : ∀ p∈l,p.2∈S)
    (Q : ℕ→Measure ℝ) (Q₁ : Measure ℝ) (j : ℕ) (t : ℝ) (i : S) :
    scoreAverages Q (scorePathProbability x (scorePathLift S l h) Q₁) j t i=
      scoreAverages Q (scorePathProbability (x:G) l Q₁) j t i := by
  induction j generalizing t with
  | zero => exact scorePathLift_probability S x l h Q₁ t i
  | succ j ih => simp only [scoreAverages,scoreVectorConvolve,scoreScalarConvolve,ih]

def scoreGlobalAverages {G : Type*} [DecidableEq G] (x : G) (l : List (ℝ×G))
    (Q : ℕ→Measure ℝ) (Q₁ : Measure ℝ) (j : ℕ) (t : ℝ) : G→₀ℝ :=
  Finsupp.onFinset (scorePathLabels x l) (scoreAverages Q (scorePathProbability x l Q₁) j t)
    (fun i hi=>by by_contra! hn; exact hi (scorePathAverages_zero_outside x l Q Q₁ j t i hn))

theorem scoreGlobalAverages_apply {G : Type*} [DecidableEq G] (x : G) (l : List (ℝ×G))
    (Q : ℕ→Measure ℝ) (Q₁ : Measure ℝ) (j : ℕ) (t : ℝ) (i : G) :
    scoreGlobalAverages x l Q Q₁ j t i=scoreAverages Q (scorePathProbability x l Q₁) j t i := rfl

def scorePathCentres {G : Type*} [DecidableEq G] [PseudoMetricSpace G] (r : ℝ)
    (hballs : ∀ k : G,(Metric.ball k (6*r)).Finite) (x : G) (l : List (ℝ×G)) : Finset G :=
  (scorePathLabels x l).biUnion (fun k=>(hballs k).toFinset)

theorem scorePathCentres_contains {G : Type*} [DecidableEq G] [PseudoMetricSpace G] {r : ℝ}
    (hballs : ∀ k : G,(Metric.ball k (6*r)).Finite) (x : G) (l : List (ℝ×G))
    (i k : G) (hk : k∈scorePathLabels x l) (hd : dist i k<6*r) :
    i∈scorePathCentres r hballs x l :=
  mem_biUnion.mpr ⟨k,hk,(hballs k).mem_toFinset.mpr hd⟩

theorem scorePathCentres_labels {G : Type*} [DecidableEq G] [PseudoMetricSpace G] {r : ℝ}
    (hr : 0<r) (hballs : ∀ k : G,(Metric.ball k (6*r)).Finite) (x : G) (l : List (ℝ×G)) :
    scorePathLabels x l⊆scorePathCentres r hballs x l :=
  fun i hi=>scorePathCentres_contains hballs x l i i hi (by simp; positivity)

theorem scoreGlobalAverages_support {G : Type*} [DecidableEq G] (x : G) (l : List (ℝ×G))
    (Q : ℕ→Measure ℝ) (Q₁ : Measure ℝ) (j : ℕ) (t : ℝ) :
    (scoreGlobalAverages x l Q Q₁ j t).support⊆scorePathLabels x l :=
  Finsupp.support_onFinset_subset

theorem scoreGlobalAction_zero_outside {G : Type*} [DecidableEq G] [PseudoMetricSpace G]
    {r : ℝ} (hr : 0<r) (μ : G→₀ℝ) (C : Finset G)
    (hC : ∀ i k,μ k≠0→dist i k<6*r→i∈C) (i : G) (hi : i∉C) :
    scoreGlobalAction r μ i=0 := by
  unfold scoreGlobalAction Finsupp.sum
  apply sum_eq_zero
  intro k hk
  have hd : 2*r≤dist i k := by
    by_contra! hh
    exact hi (hC i k (Finsupp.mem_support_iff.mp hk) (by linarith))
  simp [scoreKernel_eq_zero hr hd]

def scoreGlobalPairing {G : Type*} (K : G→G→ℝ) (x y : G→₀ℝ) : ℝ :=
  x.sum (fun i a=>a*y.sum (fun j b=>K i j*b))

theorem scoreGlobalPairing_restrict {G : Type*} [DecidableEq G]
    (K : G→G→ℝ) (S : Finset G) (x y : G→₀ℝ) (hx : x.support⊆S) (hy : y.support⊆S) :
    scoreGlobalPairing K x y=(fun i:S=>x i) ⬝ᵥ
      ((Matrix.of fun i j:S=>K i j) *ᵥ (fun i:S=>y i)) := by
  unfold scoreGlobalPairing
  rw [Finsupp.sum_of_support_subset x hx _ (by intro; simp)]
  rw [←Finset.sum_attach]
  unfold dotProduct mulVec
  apply sum_congr rfl
  intro i _
  congr 1
  rw [Finsupp.sum_of_support_subset y hy _ (by intro; simp)]
  exact (Finset.sum_attach S (fun j=>K i j*y j)).symm

def scoreGlobalConditional {G : Type*} (K : G→G→ℝ) (P : Measure ℝ)
    (y : ℝ→G→₀ℝ) : ℝ :=
  ∫ u,(∫ v,scoreGlobalPairing K (y u-y v) (y u) ∂P) ∂P

theorem scoreGlobalConditional_restrict {G : Type*} [DecidableEq G]
    (K : G→G→ℝ) (P : Measure ℝ) (S : Finset G) (y : ℝ→G→₀ℝ)
    (hy : ∀ t,(y t).support⊆S) :
    scoreGlobalConditional K P y=
      scoreTransportConditional P (Matrix.of fun i j:S=>K i j) (fun t i=>y t i) := by
  unfold scoreGlobalConditional scoreTransportConditional
  congr 1
  funext u
  congr 1
  funext v
  exact scoreGlobalPairing_restrict K S (y u-y v) (y u)
    (Finsupp.support_sub.trans (union_subset (hy u) (hy v))) (hy u)

theorem scoreGlobalConcentration_restrict {G : Type*} [DecidableEq G] [PseudoMetricSpace G]
    [Nonempty G] {r : ℝ} (hr : 0<r) (μ : G→₀ℝ) (hμ : ∀ i,0≤μ i)
    (S : Finset G) (hS : ∀ i k,μ k≠0→dist i k<6*r→i∈S) :
    scoreGlobalConcentration r μ=
      scoreConcentration (Matrix.of (scoreKernel (G:=S) r)) (fun i:S=>μ i) := by
  have hμS : μ.support⊆S := fun i hi=>hS i i (Finsupp.mem_support_iff.mp hi) (by simp; positivity)
  let M : Matrix S S ℝ := Matrix.of (scoreKernel r)
  let n := scoreConcentration M (fun i:S=>μ i)
  have hn : 0≤n := norm_nonneg _
  have hnon (i : G) : 0≤ scoreGlobalAction r μ i := by
    unfold scoreGlobalAction Finsupp.sum
    exact sum_nonneg fun j _=>mul_nonneg (scoreKernel_nonneg _ _ _) (hμ j)
  have hup (i : G) : scoreGlobalAction r μ i≤n := by
    by_cases hi : i∈S
    · rw [scoreGlobalAction_restrict r μ S hμS ⟨i,hi⟩]
      exact (le_abs_self _).trans (norm_le_pi_norm (M *ᵥ (fun i:S=>μ i)) ⟨i,hi⟩)
    · rw [scoreGlobalAction_zero_outside hr μ S hS i hi]
      exact hn
  have hbd : BddAbove (Set.range (scoreGlobalAction r μ)) := ⟨n,fun _ ⟨i,hi⟩=>hi ▸ hup i⟩
  have hl (i : G) : scoreGlobalAction r μ i≤ scoreGlobalConcentration r μ :=
    le_csSup hbd ⟨i,rfl⟩
  have hs : 0≤ scoreGlobalConcentration r μ := (hnon (Classical.choice ‹Nonempty G›)).trans (hl _)
  refine le_antisymm ?_ ?_
  · exact csSup_le (Set.range_nonempty _) (fun _ ⟨i,hi⟩=>hi ▸ hup i)
  · change ‖M *ᵥ (fun i:S=>μ i)‖≤_
    apply (pi_norm_le_iff_of_nonneg hs).mpr
    intro i
    rw [Real.norm_eq_abs,←scoreGlobalAction_restrict r μ S hμS i,abs_of_nonneg (hnon i)]
    exact hl i

def scoreGlobalFinalVector {G : Type*} [DecidableEq G] [PseudoMetricSpace G]
    (r : ℝ) (S : Finset G) (μ : G→₀ℝ) : G→₀ℝ :=
  scoreFiniteExtend S (fun i=>finalCutoff (scoreGlobalAction r μ i)/
    finalNormalizer (∑ j:S,finalCutoff (scoreGlobalAction r μ j)))

theorem scoreGlobalFinalVector_restrict {G : Type*} [DecidableEq G] [PseudoMetricSpace G]
    (r : ℝ) (S : Finset G) (μ : ℝ→G→₀ℝ) (hμ : ∀ t,(μ t).support⊆S) (t : ℝ) :
    scoreGlobalFinalVector r S (μ t)=
      scoreFiniteExtend S (scoreFinalVector (Matrix.of (scoreKernel (G:=S) r))
        finalCutoff finalNormalizer (fun t i=>μ t i) t) := by
  unfold scoreGlobalFinalVector scoreFinalVector
  congr 1
  funext i
  simp only [scoreGlobalAction_restrict r _ S (hμ t)]

theorem scoreGlobalFinalVector_outside_cutoff {G : Type*} [DecidableEq G] [PseudoMetricSpace G]
    {r : ℝ} (hr : 0<r) (S : Finset G) (μ : G→₀ℝ)
    (hS : ∀ i k,μ k≠0→dist i k<6*r→i∈S) (i : G) (hi : i∉S) :
    finalCutoff (scoreGlobalAction r μ i)=0 := by
  rw [scoreGlobalAction_zero_outside hr μ S hS i hi]
  exact finalCutoff_zero (by norm_num)

def scoreGlobalDisplacement {G : Type*} [DecidableEq G] (S : Finset G)
    (ψ : ℝ→ℝ) (y : ℝ→G→₀ℝ) (T : ℝ) : ℝ :=
  (scoreGlobalPosition S ψ y T-scoreGlobalPosition S ψ y 0).sum (fun _ a=>a^2)

theorem scoreGlobalDisplacement_restrict {G : Type*} [DecidableEq G] (S : Finset G)
    (ψ : ℝ→ℝ) (y : ℝ→G→₀ℝ) (T : ℝ) :
    scoreGlobalDisplacement S ψ y T=scoreDisplacement ψ (fun t (i:S)=>y t i) T := by
  unfold scoreGlobalDisplacement scoreGlobalPosition
  let a := scoreFiniteExtend S (scorePosition ψ (fun t (i:S)=>y t i) T)
  let b := scoreFiniteExtend S (scorePosition ψ (fun t (i:S)=>y t i) 0)
  have ha : a.support⊆S := Finsupp.support_onFinset_subset
  have hb : b.support⊆S := Finsupp.support_onFinset_subset
  change (a-b).sum (fun _ a=>a^2)=_
  rw [Finsupp.sum_of_support_subset (a-b) (Finsupp.support_sub.trans (union_subset ha hb)) _ (by simp)]
  rw [←Finset.sum_attach]
  unfold scoreDisplacement
  simp only [Finsupp.sub_apply,a,b,scoreFiniteExtend_in]
  rfl

def scoreGlobalEarlyLoss {G : Type*} (P Q : ℕ→Measure ℝ) (J : ℕ)
    (K : G→G→ℝ) (y : ℕ→ℝ→G→₀ℝ) (s : ℝ) : ℝ :=
  ∑ j ∈ range J, ∫ t,scoreGlobalConditional K (scoreTimeTranslate (Q (j+1)) t) (y j) ∂
    scoreTimeTranslate (P (j+1)) s

def scoreGlobalTransportRho {G : Type*} [DecidableEq G] [PseudoMetricSpace G] (P Q : ℕ→Measure ℝ) (J : ℕ)
    (r : ℝ) (y : ℕ→ℝ→G→₀ℝ) (ψstar : ℝ→ℝ) (ystar : ℝ→G→₀ℝ)
    (τ n ν T : ℝ) : ℝ :=
  Real.exp (-τ*(n*(∫ s in Set.Icc 0 T,scoreGlobalEarlyLoss P Q J (scoreKernel r) y s) +
    n^(1+ν)*(∫ s in Set.Icc 0 T,scoreGlobalConditional (fun i j=>if i=j then 1 else 0)
      (scoreSquareDensity ψstar s) ystar)))

theorem scoreGlobalTransportRho_restrict {G : Type*} [DecidableEq G] [PseudoMetricSpace G]
    (S : Finset G) (P Q : ℕ→Measure ℝ) (J : ℕ) (r : ℝ)
    (y : ℕ→ℝ→G→₀ℝ) (ψstar : ℝ→ℝ) (ystar : ℝ→G→₀ℝ)
    (hy : ∀ j t,(y j t).support⊆S) (hstar : ∀ t,(ystar t).support⊆S) (τ n ν T : ℝ) :
    scoreGlobalTransportRho P Q J r y ψstar ystar τ n ν T =
      scoreTransportRho P Q J (Matrix.of (scoreKernel (G:=S) r)) (fun j t i=>y j t i)
        ψstar (fun t i=>ystar t i) τ n ν T := by
  have hearly (s : ℝ) : scoreGlobalEarlyLoss P Q J (scoreKernel r) y s =
      scoreEarlyLoss P Q J (Matrix.of (scoreKernel (G:=S) r)) (fun j t i=>y j t i) s := by
    unfold scoreGlobalEarlyLoss scoreEarlyLoss scoreTransportScale
    apply sum_congr rfl
    intro j _
    congr 1
    funext t
    exact scoreGlobalConditional_restrict (scoreKernel r) (scoreTimeTranslate (Q (j+1)) t) S (y j) (hy j)
  have hK : (Matrix.of fun i j:S=>(if (i:G)=j then (1:ℝ) else 0))=1 := by
    ext i j
    simp [Matrix.one_apply]
  have hfinal (s : ℝ) : scoreGlobalConditional (fun i j=>if i=j then 1 else 0)
      (scoreSquareDensity ψstar s) ystar =
      scoreTransportConditional (scoreSquareDensity ψstar s) (1:Matrix S S ℝ) (fun t i=>ystar t i) := by
    rw [scoreGlobalConditional_restrict _ _ S _ hstar,hK]
  unfold scoreGlobalTransportRho scoreTransportRho
  simp_rw [hearly,hfinal]

def scoreGlobalEarlyVector {G : Type*} [DecidableEq G] [PseudoMetricSpace G]
    {r η : ℝ} (hr : 0<r) (hη : 0<η) (lam : ℕ→ℝ) (hlam : ∀ j,0≤lam j)
    (hballs : ∀ k : G,(Metric.ball k (6*r)).Finite) (μ : ℕ→ℝ→G→₀ℝ)
    (j : ℕ) (t : ℝ) : G→₀ℝ :=
  scoreGlobalMapSigned hr (show 0<η/((j:ℝ)+2)^2 by positivity) (hlam j) hballs (μ j t)

theorem prop_transport {G : Type*} [DecidableEq G] [PseudoMetricSpace G]
    (x : G) (l : List (ℝ×G)) (hl : l.Pairwise (fun a b=>a.1≤b.1))
    (ψ : ℝ→ℝ) (hψ : ContDiff ℝ ∞ ψ) (hψs : ∀ t,1< |t|→ψ t=0)
    (hmψ : ∫ t,(ψ t)^2=1)
    (J : ℕ) (hJ : 0<J) {CG L n η T Tstar τ ν Vstar : ℝ}
    (hCG : 4≤CG) (hL : 1≤L) (hn : 0<n) (hη : 0<η) (hηmax : η≤1/1000)
    (hJmin : scoreDyadicScale L n J≤1/32) (hJmax : 1/32< scoreDyadicScale L n (J+1))
    (hT : 2≤T) (hTT : T≤ Tstar) (hτ : 0≤τ) (hV : scorePathTotalJump x l≤ Vstar)
    (hballs : ∀ k : G,(Metric.ball k (6*L^2)).Finite) :
    let r := L^2
    let hr : 0<r := by dsimp [r]; positivity
    let S := scorePathCentres r hballs x l
    let ψ₁ := scoreScaleSquareRoot ψ (L/n)
    let ρstar := scoreFinalRadius ψ (1/100)
    let ψstar := scoreScaleSquareRoot ψ ρstar
    let Q := scoreScaleMeasures ψ (scoreDyadicScale L n)
    let μ := scoreGlobalAverages x l Q (scoreSquareDensity ψ₁ 0)
    let P := scoreWindows Q J (scoreSquareDensity ψstar 0)
    let lam := scoreScheduledLambda CG r η
    let hlam := scoreScheduledLambda_nonneg hCG (by dsimp[r]; nlinarith : 1≤r) hη (by linarith : η≤1)
    let y := scoreGlobalEarlyVector hr hη lam hlam hballs μ
    let ystar := fun t=>scoreGlobalFinalVector r S (μ J t)
    Real.log (scoreGlobalTransportRho P Q J r y ψstar ystar τ n ν T) ≤
      τ*(20*Tstar*η*n+2*Vstar/L-
        (ρstar/5)*n*(if min (scoreGlobalConcentration r (μ J 0)) (scoreGlobalConcentration r (μ J T))≤72/100
          then 1 else 0)-
        scoreTransportConstant ψstar Tstar*n^(1+ν)*scoreGlobalDisplacement S ψstar ystar T) := by
  classical
  let : Nonempty G := ⟨x⟩
  intro r hr S ψ₁ ρstar ψstar Q μ P lam hlam y ystar
  have hS (j : ℕ) (t : ℝ) (i k : G) (hk : μ j t k≠0) (hd : dist i k<6*r) : i∈S :=
    scorePathCentres_contains hballs x l i k
      (scoreGlobalAverages_support x l Q (scoreSquareDensity ψ₁ 0) j t (Finsupp.mem_support_iff.mpr hk)) hd
  have hμS (j : ℕ) (t : ℝ) : (μ j t).support⊆S :=
    (scoreGlobalAverages_support x l Q (scoreSquareDensity ψ₁ 0) j t).trans
      (scorePathCentres_labels hr hballs x l)
  have hx : x∈S := scorePathCentres_labels hr hballs x l (mem_insert_self _ _)
  have hlS (p : ℝ×G) (hp : p∈l) : p.2∈S :=
    scorePathCentres_labels hr hballs x l
      (mem_insert_of_mem (List.mem_toFinset.mpr (List.mem_map.mpr ⟨p,hp,rfl⟩)))
  let x' : S := ⟨x,hx⟩
  let l' := scorePathLift S l hlS
  let M : Matrix S S ℝ := Matrix.of (scoreKernel r)
  let hM : M.IsSymm := by ext i j; exact scoreKernel_symm r j i
  let μ' := scoreAverages Q (scorePathProbability x' l' (scoreSquareDensity ψ₁ 0))
  let y' := scoreEarlyVector hM (scoreKernel_nonneg r) (scoreKernel_le_one r) hη lam hlam μ'
  let ys' := scoreFinalVector M finalCutoff finalNormalizer (μ' J)
  have hμeq (j : ℕ) (t : ℝ) : (fun i:S=>μ j t i)=μ' j t := by
    funext i
    exact (scorePathLift_averages S x' l hlS Q (scoreSquareDensity ψ₁ 0) j t i).symm
  have hyEq (j : ℕ) (t : ℝ) : y j t=scoreFiniteExtend S (y' j t) := by
    have h := scoreGlobalMap_restrict_of_contains hr (show 0<η/((j:ℝ)+2)^2 by positivity)
      (hlam j) hballs (μ j t) S (hS j t)
    change scoreGlobalMapSigned hr _ (hlam j) hballs (μ j t)=_
    rw [h,hμeq]
    rfl
  have hstarEq (t : ℝ) : ystar t=scoreFiniteExtend S (ys' t) := by
    change scoreGlobalFinalVector r S (μ J t)=_
    rw [scoreGlobalFinalVector_restrict r S (μ J) (hμS J)]
    have he : (fun t (i:S)=>μ J t i)=μ' J := funext (hμeq J)
    rw [he]
  have hys (j : ℕ) (t : ℝ) : (y j t).support⊆S := by rw [hyEq]; exact Finsupp.support_onFinset_subset
  have hstars (t : ℝ) : (ystar t).support⊆S := by rw [hstarEq]; exact Finsupp.support_onFinset_subset
  have hyRestr : (fun j t (i:S)=>y j t i)=y' := by funext j t i; rw [hyEq,scoreFiniteExtend_in]
  have hsRestr : (fun t (i:S)=>ystar t i)=ys' := by funext t i; rw [hstarEq,scoreFiniteExtend_in]
  have hnon (j : ℕ) (t : ℝ) (i : G) : 0≤μ j t i := by
    change 0≤ scoreAverages Q (scorePathProbability x l (scoreSquareDensity ψ₁ 0)) j t i
    induction j generalizing t with
    | zero => exact scorePathProbability_nonneg x l _ t i
    | succ j ih =>
      exact integral_nonneg (fun a=>ih (t+a))
  have hq (t : ℝ) : scoreGlobalConcentration r (μ J t)=scoreConcentration M (μ' J t) := by
    rw [scoreGlobalConcentration_restrict hr (μ J t) (hnon J t) S (hS J t),hμeq]
  rw [scoreGlobalTransportRho_restrict S P Q J r y ψstar ystar hys hstars,hyRestr,hsRestr,
    scoreGlobalDisplacement_restrict S ψstar ystar T,hsRestr,hq,hq]
  have hV' : scorePathTotalJump x' l'≤ Vstar := by rw [scorePathLift_totalJump]; exact hV
  exact scoreTransport_dyadic_bound x' l' (scorePathLift_sorted S l hlS hl)
    ψ hψ hψs hmψ J hJ hCG hL hn hη hηmax hJmin hJmax hT hTT hτ hV'

theorem scoreFinalPosition_good {G : Type*} [Fintype G] [DecidableEq G] [PseudoMetricSpace G]
    {r ρ : ℝ} (hr : 0<r) (μ : ℝ→G→ℝ) (hμ : Continuous μ)
    (hp : ∀ t i,0≤μ t i) (hm : ∀ t,∑ i,μ t i=1)
    (P : Measure ℝ) [IsProbabilityMeasure P] (s : ℝ) (hP : ∀ᵐ t ∂P,|s-t|≤ρ)
    (hnear : ∀ t,|s-t|≤ρ→‖(Matrix.of (scoreKernel r) : Matrix G G ℝ) *ᵥ μ t -
      (Matrix.of (scoreKernel r) : Matrix G G ℝ) *ᵥ μ s‖≤1/100)
    (hq : 70/100< scoreConcentration (Matrix.of (scoreKernel r)) (μ s)) :
    let y := scoreFinalVector (Matrix.of (scoreKernel r)) finalCutoff finalNormalizer μ
    let π := timeScoreAverage P y
    (∀ i,0≤π i) ∧ (∑ i,π i)=1 ∧
    (∀ i,π i≠0→57/100<((Matrix.of (scoreKernel r) : Matrix G G ℝ) *ᵥ μ s) i) ∧
    (∀ i j,π i≠0→π j≠0→dist i j<4*r) := by
  let M : Matrix G G ℝ := Matrix.of (scoreKernel r)
  let y := scoreFinalVector M finalCutoff finalNormalizer μ
  let π := timeScoreAverage P y
  have hnon (t : ℝ) (i : G) : 0≤(M *ᵥ μ t) i :=
    sum_nonneg fun j _=>mul_nonneg (scoreKernel_nonneg _ _ _) (hp t j)
  have hcent : ∃ i,70/100<(M *ᵥ μ s) i := by
    by_contra! h
    apply not_lt_of_ge ?_ hq
    change ‖M *ᵥ μ s‖≤70/100
    apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ)≤70/100)).mpr
    intro i
    rw [Real.norm_eq_abs,abs_of_nonneg (hnon s i)]
    exact h i
  obtain ⟨i₀,hi₀⟩ := hcent
  have hdiff (t : ℝ) (ht : |s-t|≤ρ) (i : G) :
      |(M *ᵥ μ t) i-(M *ᵥ μ s) i|≤1/100 :=
    (norm_le_pi_norm (M *ᵥ μ t-M *ᵥ μ s) i).trans (hnear t ht)
  have hycont : Continuous y := scoreFinalVector_continuous M _ _ μ
    finalCutoff_smooth.continuous finalNormalizer_smooth.continuous hμ finalNormalizer_pos
  have hyu (t : ℝ) := scoreFinalVector_mass M finalCutoff finalNormalizer μ finalCutoff_nonneg
    finalNormalizer_pos finalNormalizer_ge t
  have hyb (t : ℝ) (i : G) : |y t i|≤1 :=
    (show |y t i|≤ scoreMass (y t) from single_le_sum (f:=fun j=>|y t j|)
      (fun _ _=>abs_nonneg _) (mem_univ i)).trans (hyu t).2
  have hyint (i : G) : Integrable (fun t=>y t i) P :=
    (integrable_const 1).mono' ((continuous_apply i).comp hycont).aestronglyMeasurable
      (Eventually.of_forall fun t=>hyb t i)
  have hym (t : ℝ) (ht : |s-t|≤ρ) : ∑ i,y t i=1 := by
    have hd := abs_le.mp (hdiff t ht i₀)
    have hi : 69/100≤(M *ᵥ μ t) i₀ := by linarith
    have hs : 1≤∑ i,finalCutoff ((M *ᵥ μ t) i) := by
      rw [←finalCutoff_one hi]
      exact single_le_sum (f:=fun i=>finalCutoff ((M *ᵥ μ t) i))
        (fun _ _=>finalCutoff_nonneg _) (mem_univ i₀)
    unfold y scoreFinalVector
    rw [←sum_div,finalNormalizer_eq hs,div_self (by linarith : (∑ i,finalCutoff ((M *ᵥ μ t) i))≠0)]
  have hπm : ∑ i,π i=1 := by
    unfold π timeScoreAverage
    rw [←integral_finsetSum]
    · have he : (fun t=>∑ i,y t i)=ᵐ[P]fun _=>1 := by
        filter_upwards [hP] with t ht
        exact hym t ht
      rw [integral_congr_ae he,integral_const]
      simp
    · exact fun i _=>hyint i
  have hπsupp (i : G) (hi : π i≠0) : 57/100<(M *ᵥ μ s) i := by
    by_contra! hs
    apply hi
    unfold π timeScoreAverage
    have he : (fun t=>y t i)=ᵐ[P]fun _=>0 := by
      filter_upwards [hP] with t ht
      have hscore : (M *ᵥ μ t) i≤58/100 := by linarith [(abs_le.mp (hdiff t ht i)).2]
      unfold y scoreFinalVector
      rw [finalCutoff_zero hscore,zero_div]
    rw [integral_congr_ae he,integral_zero]
  refine ⟨fun i=>integral_nonneg (fun t=>(hyu t).1 i),hπm,hπsupp,?_⟩
  intro i j hi hj
  by_contra! hdist
  have hpair (k : G) : M i k+M j k≤1 := by
    have h : 2*r≤dist i k ∨ 2*r≤dist j k := by
      by_contra! h
      linarith [dist_triangle i k j,dist_comm k j,h.1,h.2]
    rcases h with h|h
    · rw [show M i k=0 from scoreKernel_eq_zero hr h,zero_add]
      exact scoreKernel_le_one _ _ _
    · rw [show M j k=0 from scoreKernel_eq_zero hr h,add_zero]
      exact scoreKernel_le_one _ _ _
  have hsum : (M *ᵥ μ s) i+(M *ᵥ μ s) j≤1 := by
    unfold Matrix.mulVec dotProduct
    rw [←sum_add_distrib]
    simp_rw [←add_mul]
    calc
      _ ≤ ∑ k,1*μ s k := sum_le_sum fun k _=>mul_le_mul_of_nonneg_right (hpair k) (hp s k)
      _ = 1 := by simpa using hm s
  linarith [hπsupp i hi,hπsupp j hj]

theorem scoreFinalPosition_dyadic_good {G : Type*} [Fintype G] [DecidableEq G] [PseudoMetricSpace G]
    (x : G) (l : List (ℝ×G)) (ψ : ℝ→ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (hψs : ∀ t,1< |t|→ψ t=0) (hmψ : ∫ t,(ψ t)^2=1)
    {L n : ℝ} (hL : 1≤L) (hn : 0<n) (J : ℕ) (hJ : 0<J)
    (hJmax : 1/32< scoreDyadicScale L n (J+1)) (s : ℝ) :
    let M : Matrix G G ℝ := Matrix.of (scoreKernel (L^2))
    let ψ₁ := scoreScaleSquareRoot ψ (L/n)
    let ρstar := scoreFinalRadius ψ (1/100)
    let ψstar := scoreScaleSquareRoot ψ ρstar
    let Q := scoreScaleMeasures ψ (scoreDyadicScale L n)
    let μ := scoreAverages Q (scorePathProbability x l (scoreSquareDensity ψ₁ 0))
    let y := scoreFinalVector M finalCutoff finalNormalizer (μ J)
    let π := scorePosition ψstar y s
    70/100< scoreConcentration M (μ J s) →
      (∀ i,0≤π i) ∧ (∑ i,π i)=1 ∧
      (∀ i,π i≠0→57/100<(M *ᵥ μ J s) i) ∧
      (∀ i j,π i≠0→π j≠0→dist i j<4*L^2) := by
  intro M ψ₁ ρstar ψstar Q μ y π hq
  have hρ₁ : 0<L/n := by positivity
  have hrpos : 0<ρstar := (scoreFinalRadius_properties ψ (by norm_num : 0<(1/100:ℝ))).1
  let : ∀ j,IsProbabilityMeasure (Q j) :=
    scoreScaleMeasures_probability ψ hψ hψs hmψ (scoreDyadicScale L n) (scoreDyadicScale_pos hL hn)
  have hψ₁ : ContDiff ℝ 1 ψ₁ := (scoreScaleSquareRoot_smooth ψ hψ _).of_le (by simp)
  have hψstar : ContDiff ℝ 1 ψstar := (scoreScaleSquareRoot_smooth ψ hψ _).of_le (by simp)
  have hc₁ : HasCompactSupport ψ₁ := scoreScaleSquareRoot_compact ψ hψs hρ₁
  have hcstar : HasCompactSupport ψstar := scoreScaleSquareRoot_compact ψ hψs hrpos
  have hm₁ : ∫ t,(ψ₁ t)^2=1 := scoreScaleSquareRoot_mass ψ hmψ hρ₁
  have hmstar : ∫ t,(ψstar t)^2=1 := scoreScaleSquareRoot_mass ψ hmψ hrpos
  let : IsProbabilityMeasure (scoreSquareDensity ψ₁ 0) :=
    scoreSquareDensity_probability ψ₁ hψ₁.continuous hc₁ hm₁ 0
  let : IsProbabilityMeasure (scoreSquareDensity ψstar s) :=
    scoreSquareDensity_probability ψstar hψstar.continuous hcstar hmstar s
  have hμprop (j : ℕ) := scoreAverages_properties Q (scorePathProbability x l (scoreSquareDensity ψ₁ 0))
    (scorePathProbability_density_continuous x l ψ₁ hψ₁.continuous hc₁)
    (scorePathProbability_nonneg x l _) (scorePathProbability_mass x l _) j
  have hnear (t : ℝ) (ht : |s-t|≤ρstar) : ‖M *ᵥ μ J t-M *ᵥ μ J s‖≤1/100 := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hJ.ne'
    let d := scoreDyadicScale L n
    let ψlast := scoreScaleSquareRoot ψ (d (j+1))
    have hd := scoreDyadicScale_pos hL hn
    have hψlast : ContDiff ℝ 1 ψlast := (scoreScaleSquareRoot_smooth ψ hψ _).of_le (by simp)
    have hblast : HasCompactSupport ψlast := scoreScaleSquareRoot_compact ψ hψs (hd _)
    have hmlast : ∫ t,(ψlast t)^2=1 := scoreScaleSquareRoot_mass ψ hmψ (hd _)
    have h := scoreMatrixAverages_density_lipschitz (scoreKernel_nonneg (L^2)) (scoreKernel_le_one (L^2))
      ψlast hψlast hblast hmlast (μ j) (hμprop j).1 (hμprop j).2.1 (hμprop j).2.2 t s
    change ‖M *ᵥ μ (j+1) t-M *ᵥ μ (j+1) s‖≤ scoreDensityVariation ψlast* |t-s| at h
    have hV : 0≤ scoreDensityVariation ψ := integral_nonneg fun _=>abs_nonneg _
    have hdJ := scoreDyadicScale_last (j+1) hJmax
    have hbound : scoreDensityVariation ψlast≤64*scoreDensityVariation ψ := by
      change scoreDensityVariation (scoreScaleSquareRoot ψ (d (j+1)))≤_
      rw [scoreDensityVariation_scale ψ (hψ.of_le (by simp)) (hd _)]
      apply (div_le_iff₀ (hd (j+1))).mpr
      change _≤64*scoreDensityVariation ψ*(scoreDyadicScale L n (j+1))
      nlinarith [mul_nonneg hV (sub_nonneg.mpr hdJ)]
    have hab : |t-s|≤2*ρstar := by rw [abs_sub_comm]; linarith
    exact h.trans ((mul_le_mul hbound hab (abs_nonneg _) (by positivity)).trans
      (scoreFinalRadius_properties ψ (by norm_num : 0<(1/100:ℝ))).2.2)
  have hP : ∀ᵐ t ∂scoreSquareDensity ψstar s,|s-t|≤ρstar := by
    have hms : Measurable ψstar := hψstar.continuous.measurable
    unfold scoreSquareDensity
    rw [ae_withDensity_iff (by fun_prop : Measurable (fun t : ℝ=>ENNReal.ofReal ((ψstar (s-t))^2)))]
    filter_upwards with t ht
    by_contra! hh
    exact ht (by simp [show ψstar (s-t)=0 from scoreScaleSquareRoot_support ψ hψs hrpos _ hh])
  have h := scoreFinalPosition_good (show 0<L^2 by positivity) (μ J) (hμprop J).1
    (hμprop J).2.1 (hμprop J).2.2 (scoreSquareDensity ψstar s) s hP hnear hq
  dsimp only [π]
  rw [scorePosition_eq_average ψstar hψstar.continuous]
  exact h

theorem scoreGlobalConcentration_equivariant {G : Type*} [PseudoMetricSpace G] (r : ℝ)
    (μ : G→₀ℝ) (e : Equiv.Perm G) (he : ∀ i j,dist (e i) (e j)=dist i j) :
    scoreGlobalConcentration r (μ.mapDomain e)=scoreGlobalConcentration r μ := by
  unfold scoreGlobalConcentration
  congr 1
  ext z
  constructor
  · rintro ⟨i,hi⟩
    obtain ⟨j,rfl⟩ := e.surjective i
    exact ⟨j,(scoreGlobalAction_relabel r e he μ j).symm.trans hi⟩
  · rintro ⟨i,hi⟩
    exact ⟨e i,(scoreGlobalAction_relabel r e he μ i).trans hi⟩

def scorePathShift {G : Type*} (s : ℝ) (l : List (ℝ×G)) : List (ℝ×G) :=
  l.map fun p=>(p.1-s,p.2)

theorem scorePathShift_value {G : Type*} (x : G) (l : List (ℝ×G)) (s t : ℝ) :
    scorePathValue t x (scorePathShift s l)=scorePathValue (s+t) x l := by
  induction l generalizing x with
  | nil => rfl
  | cons a l ih =>
    rcases a with ⟨c,g⟩
    simp only [scorePathShift,List.map_cons,scorePathValue]
    have he : c-s≤t↔c≤ s+t := by constructor <;> intro h <;> linarith
    by_cases h : c≤ s+t
    · simp only [ite_eq_left h,ite_eq_left (he.mpr h)]
      exact ih g
    · simp only [ite_eq_right h,ite_eq_right (fun hc=>h (he.mp hc))]

theorem scorePathShift_probability {G : Type*} [DecidableEq G] (x : G) (l : List (ℝ×G))
    (Q₁ : Measure ℝ) (s t : ℝ) :
    scorePathProbability x (scorePathShift s l) Q₁ t=scorePathProbability x l Q₁ (s+t) := by
  funext i
  unfold scorePathProbability
  congr 1
  funext a
  rw [scorePathShift_value,add_assoc]

theorem scorePathShift_averages {G : Type*} [DecidableEq G] (x : G) (l : List (ℝ×G))
    (Q : ℕ→Measure ℝ) (Q₁ : Measure ℝ) (j : ℕ) (s t : ℝ) :
    scoreAverages Q (scorePathProbability x (scorePathShift s l) Q₁) j t=
      scoreAverages Q (scorePathProbability x l Q₁) j (s+t) := by
  induction j generalizing t with
  | zero => exact scorePathShift_probability x l Q₁ s t
  | succ j ih =>
    funext i
    simp only [scoreAverages,scoreVectorConvolve,scoreScalarConvolve,ih,add_assoc]

theorem scoreEarlyVector_motion {G : Type*} [Fintype G] [DecidableEq G]
    (x : G) (l : List (ℝ×G)) (Q : ℕ→Measure ℝ) (Q₁ : Measure ℝ)
    {M : Matrix G G ℝ} (hM : M.IsSymm) (hM₀ : ∀ i j,0≤M i j) (hM₁ : ∀ i j,M i j≤1)
    {η : ℝ} (hη : 0<η) (lam : ℕ→ℝ) (hlam : ∀ j,0≤lam j) (j : ℕ) (s t : ℝ) :
    scoreEarlyVector hM hM₀ hM₁ hη lam hlam
      (scoreAverages Q (scorePathProbability x (scorePathShift s l) Q₁)) j t =
    scoreEarlyVector hM hM₀ hM₁ hη lam hlam
      (scoreAverages Q (scorePathProbability x l Q₁)) j (s+t) := by
  unfold scoreEarlyVector
  rw [scorePathShift_averages]

theorem scoreFinalVector_motion {G : Type*} [Fintype G] [DecidableEq G]
    (x : G) (l : List (ℝ×G)) (Q : ℕ→Measure ℝ) (Q₁ : Measure ℝ)
    (M : Matrix G G ℝ) (j : ℕ) (s t : ℝ) :
    scoreFinalVector M finalCutoff finalNormalizer
      (scoreAverages Q (scorePathProbability x (scorePathShift s l) Q₁) j) t =
    scoreFinalVector M finalCutoff finalNormalizer
      (scoreAverages Q (scorePathProbability x l Q₁) j) (s+t) := by
  unfold scoreFinalVector
  rw [scorePathShift_averages]

def scoreThetaMotion (P : Measure ℝ) (M : Matrix ι ι ℝ) (y : ℝ→ι→ℝ) : ℝ :=
  -∫ u,(∫ v,(fun i=>∫ t in v..u,deriv (fun t=>y t i) t) ⬝ᵥ (M *ᵥ y u) ∂P) ∂P

theorem scoreThetaMotion_eq (P : Measure ℝ) (M : Matrix ι ι ℝ) (y : ℝ→ι→ℝ)
    (hy : ContDiff ℝ 1 y) :
    -scoreThetaMotion P M y=scoreTransportConditional P M y := by
  have hFTC (u v : ℝ) (i : ι) :
      (∫ t in v..u,deriv (fun t=>y t i) t)=y u i-y v i := by
    have h : ContDiff ℝ 1 (fun t=>y t i) :=
      contDiff_pi.mp hy i
    exact intervalIntegral.integral_deriv_eq_sub
      (fun t _=>(h.differentiable (by simp)).differentiableAt)
      ((h.continuous_deriv le_rfl).intervalIntegrable _ _)
  unfold scoreThetaMotion scoreTransportConditional
  rw [neg_neg]
  simp_rw [hFTC]
  rfl

theorem scoreWordMetric_diameter_card {G A : Type*} [Group G] [DecidableEq G] [Fintype A]
    (P : Group.Generators G A) (S : Finset G) (R : ℝ) :
    letI := P.normedGroup
    (∀ a∈S,∀ b∈S,dist a b<R) →
      S.card≤(scoreWordBall P ⌈R⌉₊).card := by
  let := P.normedGroup
  intro hd
  by_cases hS : S.Nonempty
  · obtain ⟨a,ha⟩ := hS
    apply card_le_card_of_injOn (fun b=>a⁻¹*b)
    · intro b hb
      have h : (P.wordLength (a⁻¹*b):ℝ)<R := hd a ha b hb
      exact (scoreWordBall_mem P _ _).mpr (by exact_mod_cast h.le.trans (Nat.le_ceil R))
    · exact fun _ _ _ _ h=>mul_left_cancel h
  · rw [not_nonempty_iff_eq_empty.mp hS,card_empty]
    exact Nat.zero_le _

end

end Novikov
