module

public import Novikov.BottIndexApprox
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Topology.PartitionOfUnity
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public section

noncomputable section


open scoped Classical Topology unitInterval
open Filter MeasureTheory Bost

namespace Novikov.BottIndex

abbrev LoopCircle := AddCircle (1 : ℝ)

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

def mode (n : ℤ) (a : A) : C(LoopCircle, A) :=
  ⟨fun t => fourier n t • a, (fourier n).continuous.smul continuous_const⟩

omit [CompleteSpace A] in
theorem mode_apply (n : ℤ) (a : A) (t : LoopCircle) : mode n a t = fourier n t • a := rfl

omit [CompleteSpace A] in
theorem norm_mode_le (n : ℤ) (a : A) : ‖mode n a‖ ≤ ‖a‖ :=
  (ContinuousMap.norm_le _ (norm_nonneg a)).2 fun t => by
    rw [mode_apply, norm_smul, fourier_apply, Circle.norm_coe, one_mul]

omit [CompleteSpace A] in
theorem mode_add (n : ℤ) (a b : A) : mode n (a+b) = mode n a + mode n b := by
  ext t
  simp [mode_apply, smul_add]

omit [CompleteSpace A] in
theorem mode_mul (n m : ℤ) (a b : A) : mode n a * mode m b = mode (n+m) (a*b) := by
  ext t
  simp [mode_apply, smul_smul, mul_comm]

omit [CompleteSpace A] in
theorem mode_smul (n : ℤ) (c : ℂ) (a : A) : mode n (c • a) = c • mode n a := by
  ext t
  simp [mode_apply, smul_smul, mul_comm]

omit [CompleteSpace A] in
theorem mode_zero (n : ℤ) : mode n (0 : A) = 0 := by ext t; simp [mode_apply]

omit [CompleteSpace A] in
theorem mode_one : mode 0 (1 : A) = 1 := by ext t; simp [mode_apply]

omit [CompleteSpace A] in
theorem summable_norm_mode (a : Laurent A) :
    Summable (fun g : Multiplicative ℤ => ‖mode (Multiplicative.toAdd g) (a g)‖) :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun _ => norm_mode_le _ _) a.summable_norm

theorem summable_mode (a : Laurent A) : Summable (fun g : Multiplicative ℤ => mode (Multiplicative.toAdd g) (a g)) :=
  (summable_norm_mode a).of_norm

def evalLaurent (a : Laurent A) : C(LoopCircle, A) := ∑' g : Multiplicative ℤ, mode (Multiplicative.toAdd g) (a g)

theorem evalLaurent_zero : evalLaurent (0 : Laurent A) = 0 := by simp [evalLaurent, mode_zero]

theorem evalLaurent_add (a b : Laurent A) : evalLaurent (a+b) = evalLaurent a + evalLaurent b := by
  simp only [evalLaurent, Ell1.add_apply, mode_add]
  exact (summable_mode a).tsum_add (summable_mode b)

theorem evalLaurent_smul (c : ℂ) (a : Laurent A) : evalLaurent (c • a) = c • evalLaurent a := by
  simp only [evalLaurent, Ell1.smul_apply, mode_smul]
  exact (summable_mode a).tsum_const_smul c

theorem norm_evalLaurent_le (a : Laurent A) : ‖evalLaurent a‖ ≤ ‖a‖ := by
  rw [evalLaurent, Ell1.norm_eq_tsum]
  exact (norm_tsum_le_tsum_norm (summable_norm_mode a)).trans
    ((summable_norm_mode a).tsum_le_tsum (fun _ => norm_mode_le _ _) a.summable_norm)

def evalLaurentL : Laurent A →L[ℂ] C(LoopCircle, A) :=
  ({ toFun := evalLaurent
     map_add' := evalLaurent_add
     map_smul' := evalLaurent_smul } : Laurent A →ₗ[ℂ] C(LoopCircle, A)).mkContinuous 1
    (fun a => by simpa using norm_evalLaurent_le a)

theorem evalLaurentL_apply (a : Laurent A) : evalLaurentL a = evalLaurent a := rfl

theorem continuous_evalLaurent : Continuous (evalLaurent (A := A)) := evalLaurentL.continuous

omit [CompleteSpace A] in
theorem evalLaurent_single (g : Multiplicative ℤ) (a : A) :
    evalLaurent (Ell1.single g a) = mode (Multiplicative.toAdd g) a := by
  rw [evalLaurent, tsum_eq_single g]
  · rw [Ell1.single_apply_self]
  · intro b h
    rw [Ell1.single_apply_of_ne h, mode_zero]

omit [CompleteSpace A] in
theorem evalLaurent_one : evalLaurent (1 : Laurent A) = 1 := by
  have h : (1 : Laurent A) = Ell1.single 1 1 := by ext g; simp [Ell1.one_apply]
  rw [h, evalLaurent_single]
  exact mode_one

theorem evalLaurent_mul (a b : Laurent A) : evalLaurent (a*b) = evalLaurent a * evalLaurent b := by
  have hsingle (g h : Multiplicative ℤ) (u v : A) :
      evalLaurent (Ell1.single g u * Ell1.single h v) =
        evalLaurent (Ell1.single g u) * evalLaurent (Ell1.single h v) := by
    rw [Ell1.single_mul_single, evalLaurent_single, evalLaurent_single, evalLaurent_single, mode_mul]
    rfl
  have hleft (g : Multiplicative ℤ) (u : A) : ∀ b : Laurent A,
      evalLaurent (Ell1.single g u * b) = evalLaurent (Ell1.single g u) * evalLaurent b := by
    intro b
    have hb := b.hasSum_single
    have h₁ := (hb.mul_left (Ell1.single g u)).map (evalLaurentL (A := A)).toLinearMap.toAddMonoidHom
      evalLaurentL.continuous
    have h₂ := (hb.map (evalLaurentL (A := A)).toLinearMap.toAddMonoidHom evalLaurentL.continuous).mul_left
      (evalLaurent (Ell1.single g u))
    refine h₁.unique ?_
    convert h₂ using 1
    · funext h
      exact hsingle g h u (b h)
    · rfl
  have ha := a.hasSum_single
  have h₁ := (ha.mul_right b).map (evalLaurentL (A := A)).toLinearMap.toAddMonoidHom evalLaurentL.continuous
  have h₂ := (ha.map (evalLaurentL (A := A)).toLinearMap.toAddMonoidHom evalLaurentL.continuous).mul_right
    (evalLaurent b)
  refine h₁.unique ?_
  convert h₂ using 1
  · funext g
    exact hleft g (a g) b
  · rfl

theorem integral_fourier_mode (n : ℤ) : ∫ t : LoopCircle, fourier n t ∂AddCircle.haarAddCircle =
    if n = 0 then (1 : ℂ) else 0 := by
  split_ifs with h
  · subst n
    simp []
  · exact integral_eq_zero_of_add_right_eq_neg (μ := AddCircle.haarAddCircle)
      (fourier_add_half_inv_index h zero_lt_one)

theorem coefficient_mode (k n : ℤ) (a : A) :
    fourierCoeff (mode n a) k = if n = k then a else 0 := by
  unfold fourierCoeff
  simp_rw [mode_apply, smul_smul, ← fourier_add]
  rw [integral_smul_const, integral_fourier_mode]
  by_cases h : n = k
  · subst n; simp
  · have hne : -k+n ≠ 0 := by omega
    simp [h, hne]

omit [CompleteSpace A] in
theorem norm_fourierCoeff_le (f : C(LoopCircle, A)) (n : ℤ) :
    ‖fourierCoeff f n‖ ≤ ‖f‖ := by
  unfold fourierCoeff
  refine (norm_integral_le_of_norm_le_const (C := ‖f‖) ?_).trans ?_
  · exact ae_of_all _ fun x => by
      rw [norm_smul, fourier_apply, Circle.norm_coe, one_mul]
      exact ContinuousMap.norm_coe_le_norm _ _
  · simp

def coefficientL (n : ℤ) : C(LoopCircle, A) →L[ℂ] A :=
  ({ toFun f := fourierCoeff f n
     map_add' f g := congrFun (fourierCoeff.add
       (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f))
       (g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g))) n
     map_smul' c f := fourierCoeff.const_smul f c n } : C(LoopCircle, A) →ₗ[ℂ] A).mkContinuous 1
       (fun f => by simpa using norm_fourierCoeff_le f n)

theorem coeff_evalLaurent (a : Laurent A) (n : ℤ) : fourierCoeff (evalLaurent a) n = coeff a n := by
  change coefficientL n (evalLaurent a) = _
  rw [evalLaurent, (coefficientL n).map_tsum (summable_mode a), tsum_eq_single (Multiplicative.ofAdd n)]
  · change fourierCoeff (mode n (a (Multiplicative.ofAdd n))) n = _
    rw [coefficient_mode, ite_eq_left rfl]
    rfl
  · intro g hg
    change fourierCoeff (mode (Multiplicative.toAdd g) (a g)) n = 0
    rw [coefficient_mode]
    have hne : Multiplicative.toAdd g ≠ n := fun h => hg (Multiplicative.toAdd.injective h)
    simp [hne]

theorem evalLaurent_sub (a b : Laurent A) : evalLaurent (a-b) = evalLaurent a - evalLaurent b :=
  map_sub evalLaurentL a b

theorem evalLaurent_pow (a : Laurent A) (n : ℕ) : evalLaurent (a^n) = evalLaurent a^n := by
  induction n with
  | zero => simp [evalLaurent_one]
  | succ n ih => rw [pow_succ, evalLaurent_mul, ih, pow_succ]

theorem evalLaurent_sum {ι : Type*} (s : Finset ι) (f : ι → Laurent A) :
    evalLaurent (∑ i ∈ s, f i) = ∑ i ∈ s, evalLaurent (f i) :=
  map_sum evalLaurentL f s

theorem norm_le_of_radius_eval (a : Laurent A) {r : ℕ} (ha : radius a r) :
    ‖a‖ ≤ (2 * (r : ℝ) + 1) * ‖evalLaurent a‖ := by
  let t := Finset.Icc (-(r : ℤ)) (r : ℤ)
  have h : (∑' k : ℤ, ‖coeff a k‖) = ∑ k ∈ t, ‖coeff a k‖ := tsum_eq_sum (s := t) fun k hk => by
    have hkr : k < -(r : ℤ) ∨ (r : ℤ) < k := by
      rw [Finset.mem_Icc, not_and_or] at hk
      omega
    rw [ha k hkr, norm_zero]
  have hc : (t.card : ℝ) = 2 * (r : ℝ) + 1 := by
    change ((Finset.Icc (-(r : ℤ)) (r : ℤ)).card : ℝ) = _
    rw [Int.card_Icc]
    have he : ((r : ℤ) + 1 - -(r : ℤ)).toNat = 2*r+1 := by omega
    rw [he]
    push_cast
    ring
  calc
    ‖a‖ = ∑' k : ℤ, ‖coeff a k‖ := by
      rw [Ell1.norm_eq_tsum]
      exact ((Equiv.refl ℤ : ℤ ≃ Multiplicative ℤ).tsum_eq (fun g => ‖a g‖)).symm
    _ = ∑ k ∈ t, ‖coeff a k‖ := h
    _ ≤ ∑ _k ∈ t, ‖evalLaurent a‖ := Finset.sum_le_sum fun k _ => by
      rw [← coeff_evalLaurent a k]
      exact norm_fourierCoeff_le _ _
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, hc]

def scalarPolynomial (c : ℤ →₀ ℂ) : C(LoopCircle, ℂ) := c.sum fun k u => u • fourier k

theorem exists_scalarPolynomial (f : C(LoopCircle, ℂ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℤ →₀ ℂ, ‖scalarPolynomial c - f‖ < ε := by
  let S := Submodule.span ℂ (Set.range (@fourier (1 : ℝ)))
  have hd : Dense (S : Set C(LoopCircle, ℂ)) :=
    Submodule.dense_iff_topologicalClosure_eq_top.mpr span_fourier_closure_eq_top
  obtain ⟨g, hg, hgf⟩ := Metric.mem_closure_iff.mp (hd f) ε hε
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hg
  exact ⟨c, by rw [scalarPolynomial, hc, ← dist_eq_norm, dist_comm]; exact hgf⟩

def synthesis (c : ℤ →₀ ℂ) (a : A) : Laurent A :=
  ∑ k ∈ c.support, Ell1.single (Multiplicative.ofAdd k) (c k • a)

theorem continuous_synthesis (c : ℤ →₀ ℂ) : Continuous (synthesis c : A → Laurent A) :=
  continuous_finsetSum _ fun k _ => (Ell1.continuous_single (Multiplicative.ofAdd k)).comp
    (continuous_const.smul continuous_id)

theorem evalLaurent_synthesis_apply (c : ℤ →₀ ℂ) (a : A) (t : LoopCircle) :
    evalLaurent (synthesis c a) t = scalarPolynomial c t • a := by
  rw [synthesis, evalLaurent_sum, scalarPolynomial, Finsupp.sum]
  simp only [ContinuousMap.sum_apply, evalLaurent_single, mode_apply, ContinuousMap.smul_apply,
    Finset.sum_smul, smul_smul]
  apply Finset.sum_congr rfl
  intro k _
  rw [mul_comm]
  rfl

theorem radius_synthesis (c : ℤ →₀ ℂ) (a : A) {r : ℕ}
    (hc : ∀ k ∈ c.support, k.natAbs ≤ r) : radius (synthesis c a) r := by
  intro k hk
  rw [coeff, synthesis, Ell1.coe_sum]
  apply Finset.sum_eq_zero
  intro j hj
  have hkj : k ≠ j := by
    intro e
    subst j
    have h := hc k hj
    omega
  exact Ell1.single_apply_of_ne (fun e => hkj (Multiplicative.ofAdd.injective e)) _

omit [NormedAlgebra ℂ A] in
theorem radius_sum_approx {ι : Type*} (s : Finset ι) {a : ι → Laurent A} {r : ℕ}
    (ha : ∀ j ∈ s, radius (a j) r) : radius (∑ j ∈ s, a j) r := by
  intro k hk
  rw [coeff, Ell1.coe_sum]
  exact Finset.sum_eq_zero fun j hj => ha j hj k hk

section Uniform

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]

open Set

theorem exists_samplingLaurentApprox {f : X → C(LoopCircle,A)} (hf : Continuous f)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (r : ℕ) (F : Finset LoopCircle) (c : ↥F → ℤ →₀ ℂ),
      (∀ x, radius (∑ i : ↥F, synthesis (c i) (f x i.val)) r) ∧
      (∀ x, ‖evalLaurent (∑ i : ↥F, synthesis (c i) (f x i.val)) - f x‖ < ε) := by
  classical
  obtain ⟨M,hM⟩ := (isCompact_range hf).isBounded.exists_norm_le
  let B := max M 0
  have hB : 0 ≤ B := le_max_right _ _
  have hb (x : X) (t : LoopCircle) : ‖f x t‖ ≤ B :=
    (ContinuousMap.norm_coe_le_norm _ _).trans ((hM _ ⟨x,rfl⟩).trans (le_max_left _ _))
  have hEval : Continuous (fun w : LoopCircle × X => f w.2 w.1) :=
    continuous_eval.comp ((hf.comp continuous_snd).prodMk continuous_fst)
  have hU (t : LoopCircle) : ∀ᶠ y in 𝓝 t, ∀ x : X, ‖f x t-f x y‖ < ε/4 := by
    have h : ∀ᶠ y in 𝓝 t, ∀ x ∈ (univ : Set X), ‖f x t-f x y‖ < ε/4 := by
      apply isCompact_univ.eventually_forall_of_forall_eventually
      intro x _
      have hcont : Continuous (fun w : LoopCircle × X => ‖f w.2 t-f w.2 w.1‖) :=
        (((continuous_eval_const t).comp (hf.comp continuous_snd)).sub hEval).norm
      exact hcont.continuousAt.eventually (gt_mem_nhds (by simp; linarith : ‖f x t-f x t‖ < ε/4))
    simpa using h
  have hV (t : LoopCircle) : ∃ U : Set LoopCircle, U ⊆ {y | ∀ x : X, ‖f x t-f x y‖ < ε/4} ∧
      IsOpen U ∧ t ∈ U := mem_nhds_iff.mp (hU t)
  choose U hsub hopen hmem using hV
  have hc : (univ : Set LoopCircle) ⊆ ⋃ t, U t := fun t _ => mem_iUnion.mpr ⟨t,hmem t⟩
  obtain ⟨F,hF⟩ := isCompact_univ.elim_finite_subcover U hopen hc
  let U' (i : ↥F) := U i.val
  have hcover : (univ : Set LoopCircle) ⊆ ⋃ i, U' i := by
    intro t ht
    obtain ⟨x,hx⟩ := mem_iUnion.mp (hF ht)
    obtain ⟨hxF,hxt⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨⟨x,hxF⟩,hxt⟩
  obtain ⟨φ,hφ⟩ := PartitionOfUnity.exists_isSubordinate_of_locallyFinite
    isClosed_univ U' (fun i => hopen _) (locallyFinite_of_finite U') hcover
  let ψ (i : ↥F) : C(LoopCircle,ℂ) := ⟨fun t => (φ i t : ℂ), Complex.continuous_ofReal.comp (φ i).continuous⟩
  let η := ε / (4 * ((F.card : ℝ)+1) * (B+1))
  have hη : 0 < η := by positivity
  choose c hc using fun i : ↥F => exists_scalarPolynomial (ψ i) hη
  let R := (Finset.univ.biUnion fun i : ↥F => (c i).support).sup Int.natAbs
  let q (x : X) := ∑ i : ↥F, synthesis (c i) (f x i.val)
  refine ⟨R,F,c,?_,?_⟩
  · intro x
    apply radius_sum_approx
    intro i _
    apply radius_synthesis
    intro k hk
    apply Finset.le_sup
    exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hk⟩
  · intro x
    have hφsum (t : LoopCircle) : ∑ i : ↥F, φ i t = 1 := by
      simpa only [finsum_eq_sum_of_fintype] using φ.sum_eq_one (mem_univ t)
    have hψsum (t : LoopCircle) : ∑ i : ↥F, ψ i t = 1 := by
      change ∑ i : ↥F, (φ i t : ℂ) = 1
      rw [← Complex.ofReal_sum, hφsum, Complex.ofReal_one]
    have hp (t : LoopCircle) : ‖evalLaurent (q x) t - f x t‖ ≤ ε/2 := by
      have he : evalLaurent (q x) t - f x t =
          (∑ i : ↥F, (scalarPolynomial (c i) t - ψ i t) • f x i.val) +
            ∑ i : ↥F, ψ i t • (f x i.val-f x t) := by
        simp only [q, evalLaurent_sum, ContinuousMap.sum_apply, evalLaurent_synthesis_apply,
          sub_smul, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hψsum, one_smul]
        abel
      have h₁ : ‖∑ i : ↥F, (scalarPolynomial (c i) t-ψ i t) • f x i.val‖ ≤ ε/4 := by
        calc
          _ ≤ ∑ i : ↥F, ‖(scalarPolynomial (c i) t-ψ i t) • f x i.val‖ := norm_sum_le _ _
          _ ≤ ∑ _i : ↥F, η*B := Finset.sum_le_sum fun i _ => by
            rw [norm_smul]
            apply mul_le_mul _ (hb _ _) (norm_nonneg _) hη.le
            exact ((ContinuousMap.norm_coe_le_norm (scalarPolynomial (c i)-ψ i) t).trans_lt (hc i)).le
          _ = (F.card : ℝ) * (η*B) := by simp [nsmul_eq_mul]
          _ ≤ ε/4 := by
            dsimp [η]
            have hden : 0 < 4 * ((F.card : ℝ)+1) * (B+1) := by positivity
            field_simp [hden.ne']
            nlinarith [mul_nonneg hB (Nat.cast_nonneg (α := ℝ) F.card)]
      have h₂ : ‖∑ i : ↥F, ψ i t • (f x i.val-f x t)‖ ≤ ε/4 := by
        calc
          _ ≤ ∑ i : ↥F, ‖ψ i t • (f x i.val-f x t)‖ := norm_sum_le _ _
          _ ≤ ∑ i : ↥F, φ i t * (ε/4) := Finset.sum_le_sum fun i _ => by
            by_cases hz : φ i t = 0
            · simp [ψ,hz]
            · have ht : t ∈ U i.val := hφ i (subset_closure hz)
              rw [norm_smul]
              change ‖(φ i t : ℂ)‖ * _ ≤ _
              rw [Complex.norm_real, Real.norm_of_nonneg (φ.nonneg _ _)]
              exact mul_le_mul_of_nonneg_left ((hsub _ ht x).le) (φ.nonneg _ _)
          _ = ε/4 := by rw [← Finset.sum_mul,hφsum,one_mul]
      rw [he]
      exact (norm_add_le _ _).trans (by linarith)
    exact ((ContinuousMap.norm_le _ (by positivity)).2 hp).trans_lt (by linarith)

theorem exists_uniform_laurentApprox {f : X → C(LoopCircle,A)} (hf : Continuous f)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (r : ℕ) (q : X → Laurent A), Continuous q ∧
      (∀ x, radius (q x) r) ∧ (∀ x, ‖evalLaurent (q x) - f x‖ < ε) ∧
      (∀ x y, f x = f y → q x = q y) := by
  obtain ⟨r,F,c,hr,ha⟩ := exists_samplingLaurentApprox hf hε
  let q (x : X) := ∑ i : ↥F, synthesis (c i) (f x i.val)
  have hq : Continuous q := continuous_finsetSum _ fun i _ => (continuous_synthesis (c i)).comp
    ((continuous_eval_const i.val).comp hf)
  exact ⟨r,q,hq,hr,ha,fun x y h => by simp only [q,h]⟩

theorem evalLaurent_injective : Function.Injective (evalLaurent (A := A)) := by
  intro a b h
  ext g
  change coeff a (Multiplicative.toAdd g) = coeff b (Multiplicative.toAdd g)
  rw [← coeff_evalLaurent, ← coeff_evalLaurent, h]

omit [NormedAlgebra ℂ A] in
theorem radius_add_approx {a b : Laurent A} {r : ℕ} (ha : radius a r) (hb : radius b r) :
    radius (a+b) r := by
  intro k hk
  change coeff a k + coeff b k = 0
  rw [ha k hk, hb k hk, zero_add]

omit [NormedAlgebra ℂ A] in
theorem radius_sub_approx {a b : Laurent A} {r : ℕ} (ha : radius a r) (hb : radius b r) :
    radius (a-b) r := by
  intro k hk
  change coeff a k - coeff b k = 0
  rw [ha k hk, hb k hk, sub_zero]

theorem radius_smul_approx (c : ℂ) {a : Laurent A} {r : ℕ} (ha : radius a r) : radius (c • a) r := by
  intro k hk
  change c • coeff a k = 0
  rw [ha k hk, smul_zero]

omit [NormedAlgebra ℂ A] [CompleteSpace A] in
theorem radius_mono_approx {a : Laurent A} {r s : ℕ} (ha : radius a r) (hrs : r ≤ s) : radius a s :=
  fun k hk => ha k (by omega)

theorem exists_relative_laurentApprox {f : I × X → C(LoopCircle,A)} (hf : Continuous f)
    {a₀ a₁ : X → Laurent A} (ha₀ : Continuous a₀) (ha₁ : Continuous a₁) (r₀ : ℕ)
    (hr₀ : ∀ x, radius (a₀ x) r₀) (hr₁ : ∀ x, radius (a₁ x) r₀)
    (h₀ : ∀ x, f (0,x) = evalLaurent (a₀ x)) (h₁ : ∀ x, f (1,x) = evalLaurent (a₁ x))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (r : ℕ) (q : I × X → Laurent A), Continuous q ∧
      (∀ w, radius (q w) r) ∧ (∀ w, ‖evalLaurent (q w) - f w‖ < ε) ∧
      (∀ x, q (0,x) = a₀ x) ∧ (∀ x, q (1,x) = a₁ x) ∧
      (∀ x y, (∀ s : I, f (s,x) = f (s,y)) → ∀ s : I, q (s,x) = q (s,y)) := by
  obtain ⟨r,p,hp,hr,hc,he⟩ := exists_uniform_laurentApprox hf (by positivity : 0 < ε/4)
  let c (s : I) : ℂ := ((s : ℝ) : ℂ)
  let q (w : I × X) := p w + (1-c w.1) • (a₀ w.2-p (0,w.2)) + c w.1 • (a₁ w.2-p (1,w.2))
  have hcont : Continuous (fun w : I×X => c w.1) :=
    Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)
  have hq : Continuous q := (hp.add ((continuous_const.sub hcont).smul
    ((ha₀.comp continuous_snd).sub (hp.comp (continuous_const.prodMk continuous_snd))))).add
      (hcont.smul ((ha₁.comp continuous_snd).sub (hp.comp (continuous_const.prodMk continuous_snd))))
  let R := max r r₀
  have hpr (w) : radius (p w) R := radius_mono_approx (hr w) (le_max_left _ _)
  have h₀r (x) : radius (a₀ x) R := radius_mono_approx (hr₀ x) (le_max_right _ _)
  have h₁r (x) : radius (a₁ x) R := radius_mono_approx (hr₁ x) (le_max_right _ _)
  refine ⟨R,q,hq,?_,?_,?_,?_,?_⟩
  · intro w
    exact radius_add_approx (radius_add_approx (hpr w)
      (radius_smul_approx _ (radius_sub_approx (h₀r _) (hpr _))))
        (radius_smul_approx _ (radius_sub_approx (h₁r _) (hpr _)))
  · intro w
    have hc₀ : ‖1-c w.1‖ ≤ 1 := by
      change ‖1-((w.1 : ℝ) : ℂ)‖ ≤ 1
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_of_nonneg (sub_nonneg.mpr w.1.property.2)]
      linarith [w.1.property.1]
    have hc₁ : ‖c w.1‖ ≤ 1 := by
      change ‖((w.1 : ℝ) : ℂ)‖ ≤ 1
      rw [Complex.norm_real, Real.norm_of_nonneg w.1.property.1]
      exact w.1.property.2
    have hb₀ : ‖evalLaurent (a₀ w.2-p (0,w.2))‖ ≤ ε/4 := by
      rw [evalLaurent_sub, ← h₀ w.2, ← norm_neg, neg_sub]
      exact (hc (0,w.2)).le
    have hb₁ : ‖evalLaurent (a₁ w.2-p (1,w.2))‖ ≤ ε/4 := by
      rw [evalLaurent_sub, ← h₁ w.2, ← norm_neg, neg_sub]
      exact (hc (1,w.2)).le
    have hdecomp : evalLaurent (q w)-f w = (evalLaurent (p w)-f w) +
        (1-c w.1) • evalLaurent (a₀ w.2-p (0,w.2)) +
          c w.1 • evalLaurent (a₁ w.2-p (1,w.2)) := by
      dsimp only [q]
      rw [evalLaurent_add, evalLaurent_add, evalLaurent_smul, evalLaurent_smul]
      abel
    rw [hdecomp]
    have he₀ : ‖(1-c w.1) • evalLaurent (a₀ w.2-p (0,w.2))‖ ≤ ε/4 := by
      rw [norm_smul]
      exact (mul_le_mul hc₀ hb₀ (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    have he₁ : ‖c w.1 • evalLaurent (a₁ w.2-p (1,w.2))‖ ≤ ε/4 := by
      rw [norm_smul]
      exact (mul_le_mul hc₁ hb₁ (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    have hmid := norm_add_le (evalLaurent (p w)-f w)
      ((1-c w.1) • evalLaurent (a₀ w.2-p (0,w.2)))
    exact (norm_add_le _ _).trans_lt (by linarith [(hc w).le])
  · intro x
    have h : c 0 = 0 := by simp [c]
    dsimp only [q]
    rw [h, sub_zero, one_smul, zero_smul, add_zero]
    abel
  · intro x
    have h : c 1 = 1 := by simp [c]
    dsimp only [q]
    rw [h, sub_self, zero_smul, one_smul, add_zero]
    abel
  · intro x y h s
    have ha₀eq : a₀ x = a₀ y := evalLaurent_injective ((h₀ x).symm.trans ((h 0).trans (h₀ y)))
    have ha₁eq : a₁ x = a₁ y := evalLaurent_injective ((h₁ x).symm.trans ((h 1).trans (h₁ y)))
    simp only [q,ha₀eq,ha₁eq,he (s,x) (s,y) (h s), he (0,x) (0,y) (h 0),he (1,x) (1,y) (h 1)]

end Uniform

section ClosedLoop

variable {V : Type*} [NormedAddCommGroup V]

def intervalExtend (f : C(I,V)) (t : ℝ) : V :=
  if h : t ∈ Set.Icc (0 : ℝ) 1 then f ⟨t,h⟩ else f 0

theorem intervalExtend_apply (f : C(I,V)) (t : I) : intervalExtend f t = f t := by
  simp [intervalExtend, t.property]

def descendLoop (f : C(I,V)) (h : f 0 = f 1) : C(LoopCircle,V) where
  toFun := AddCircle.liftIco (1 : ℝ) 0 (intervalExtend f)
  continuous_toFun := by
    apply AddCircle.liftIco_zero_continuous
    · have h₀ := intervalExtend_apply f (0 : I)
      have h₁ := intervalExtend_apply f (1 : I)
      exact h₀.trans (h.trans h₁.symm)
    · apply continuousOn_iff_continuous_domRestrict.mpr
      convert f.continuous using 1
      ext x
      exact intervalExtend_apply f x

theorem descendLoop_apply (f : C(I,V)) (h : f 0 = f 1) (t : I) :
    descendLoop f h ((t : ℝ) : LoopCircle) = f t := by
  by_cases ht : t = 1
  · subst t
    have hz : ((1 : ℝ) : LoopCircle) = ((0 : ℝ) : LoopCircle) := by
      simp
    change AddCircle.liftIco 1 0 (intervalExtend f) ((1 : ℝ) : LoopCircle) = _
    rw [hz, AddCircle.liftIco_zero_coe_apply (by simp : (0 : ℝ) ∈ Set.Ico 0 1)]
    exact (intervalExtend_apply f (0 : I)).trans h
  · have hlt : (t : ℝ) < 1 := lt_of_le_of_ne t.property.2 (fun e => ht (Subtype.ext e))
    change AddCircle.liftIco 1 0 (intervalExtend f) ((t : ℝ) : LoopCircle) = _
    rw [AddCircle.liftIco_zero_coe_apply ⟨t.property.1,hlt⟩]
    exact intervalExtend_apply f t

theorem loopCircle_surjective : Function.Surjective (fun t : I => ((t : ℝ) : LoopCircle)) := by
  intro x
  have h : x ∈ ((fun t : ℝ => (t : LoopCircle)) '' Set.Icc (0 : ℝ) 1) := by
    rw [show ((fun t : ℝ => (t : LoopCircle)) '' Set.Icc (0 : ℝ) 1) = Set.univ from by
      simpa using AddCircle.coe_image_Icc_eq (1 : ℝ) (0 : ℝ)]
    trivial
  obtain ⟨t,ht,rfl⟩ := h
  exact ⟨⟨t,ht⟩,rfl⟩

theorem norm_descendLoop_sub (f g : C(I,V)) (hf : f 0=f 1) (hg : g 0=g 1) :
    ‖descendLoop f hf - descendLoop g hg‖ ≤ ‖f-g‖ := by
  apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
  intro t
  obtain ⟨s,rfl⟩ := loopCircle_surjective t
  change ‖descendLoop f hf ((s:ℝ):LoopCircle)-descendLoop g hg ((s:ℝ):LoopCircle)‖ ≤ _
  rw [descendLoop_apply,descendLoop_apply]
  exact ContinuousMap.norm_coe_le_norm (f-g) s

def closedLoopDescend : {f : C(I,V) // f 0=f 1} → C(LoopCircle,V) := fun f => descendLoop f.1 f.2

theorem continuous_closedLoopDescend : Continuous (closedLoopDescend (V := V)) := by
  apply (show LipschitzWith 1 (closedLoopDescend (V := V)) from ?_).continuous
  apply LipschitzWith.of_dist_le_mul
  intro f g
  change dist (descendLoop f.1 f.2) (descendLoop g.1 g.2) ≤ 1*dist f.1 g.1
  simpa [dist_eq_norm] using norm_descendLoop_sub f.1 g.1 f.2 g.2

def closedLoopFamily {X : Type*} [TopologicalSpace X] (F : C(X × I,V))
    (h : ∀ x, F (x,0)=F (x,1)) : X → C(LoopCircle,V) :=
  fun x => descendLoop (F.curry x) (h x)

theorem continuous_closedLoopFamily {X : Type*} [TopologicalSpace X] (F : C(X × I,V))
    (h : ∀ x, F (x,0)=F (x,1)) : Continuous (closedLoopFamily F h) :=
  continuous_closedLoopDescend.comp (F.curry.continuous.subtype_mk h)

theorem closedLoopFamily_apply {X : Type*} [TopologicalSpace X] (F : C(X × I,V))
    (h : ∀ x, F (x,0)=F (x,1)) (x : X) (t : I) :
    closedLoopFamily F h x ((t:ℝ):LoopCircle) = F (x,t) :=
  descendLoop_apply _ _ _

end ClosedLoop

theorem evalLaurent_monomial_apply (p : A) (k : ℤ) (t : LoopCircle) :
    evalLaurent (monomial p k) t = 1-p + fourier k t • p := by
  rw [monomial, evalLaurent_add, evalLaurent_single, evalLaurent_single]
  change mode 0 (1-p) t + mode k p t = _
  rw [mode_apply, mode_apply, fourier_zero, one_smul]

theorem evalLaurent_monomial_interval (p : A) (k : ℤ) (t : I) :
    evalLaurent (monomial p k) ((t : ℝ) : LoopCircle) =
      1-p + Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * ((t : ℝ) : ℂ)) • p := by
  rw [evalLaurent_monomial_apply, fourier_coe_apply]
  norm_num

theorem evalLaurent_apply_tsum (a : Laurent A) (t : LoopCircle) :
    evalLaurent a t = ∑' g : Multiplicative ℤ, fourier (Multiplicative.toAdd g) t • a g := by
  change ContinuousMap.evalCLM ℂ t (evalLaurent a) = _
  rw [evalLaurent, (ContinuousMap.evalCLM ℂ t).map_tsum (summable_mode a)]
  rfl

theorem summable_evalLaurent (a : Laurent A) (t : LoopCircle) :
    Summable (fun g : Multiplicative ℤ => fourier (Multiplicative.toAdd g) t • a g) :=
  (summable_mode a).map (ContinuousMap.evalCLM ℂ t) (ContinuousMap.evalCLM ℂ t).continuous

section Radius

variable {A : Type*} [NormedRing A] [CompleteSpace A]

omit [CompleteSpace A] in
private theorem radius_of_le {r s : ℕ} {a : Laurent A} (ha : radius a r) (h : r ≤ s) : radius a s := by
  intro k hk
  apply ha k
  rcases hk with h'|h'
  · left; omega
  · right; omega

theorem radius_zero (r : ℕ) : radius (0 : Laurent A) r := by
  intro k _; rfl

omit [CompleteSpace A] in
theorem radius_one : radius (1 : Laurent A) 0 := by
  intro k hk
  have h : Multiplicative.ofAdd k ≠ 1 := by
    intro e
    have hz : k = 0 := e
    rcases hk with hk|hk <;> omega
  unfold coeff
  rw [Ell1.one_apply,ite_eq_right h]

theorem radius_add {a b : Laurent A} {r s : ℕ} (ha : radius a r) (hb : radius b s) : radius (a+b) (max r s) := by
  intro k hk
  change coeff a k + coeff b k = 0
  rw [(radius_of_le ha (le_max_left _ _)) k hk,(radius_of_le hb (le_max_right _ _)) k hk,add_zero]

theorem radius_neg {a : Laurent A} {r : ℕ} (ha : radius a r) : radius (-a) r := by
  intro k hk
  change -coeff a k=0
  rw [ha k hk,neg_zero]

theorem radius_sub {a b : Laurent A} {r s : ℕ} (ha : radius a r) (hb : radius b s) : radius (a-b) (max r s) := by
  simpa [sub_eq_add_neg] using radius_add ha (radius_neg hb)

omit [CompleteSpace A] in
theorem radius_mul {a b : Laurent A} {r s : ℕ} (ha : radius a r) (hb : radius b s) : radius (a*b) (r+s) := by
  intro k hk
  rw [coeff,Ell1.mul_apply]
  rw [show (0 : A) = ∑' (_ : Multiplicative ℤ), (0 : A) by simp]
  apply tsum_congr
  intro l
  change coeff a (Multiplicative.toAdd l) * coeff b (-Multiplicative.toAdd l+k) = 0
  by_cases hz : coeff a (Multiplicative.toAdd l) = 0
  · rw [hz,zero_mul]
  by_cases hz' : coeff b (-Multiplicative.toAdd l+k) = 0
  · rw [hz',mul_zero]
  have h1 := not_or.mp (fun e => hz (ha _ e))
  have h2 := not_or.mp (fun e => hz' (hb _ e))
  exfalso
  rcases hk with hk|hk <;> omega

theorem radius_pow {a : Laurent A} {r : ℕ} (ha : radius a r) (k : ℕ) : radius (a^k) (r*k) := by
  induction k with
  | zero => simpa using (radius_one (A := A))
  | succ k ih =>
    rw [pow_succ,Nat.mul_succ]
    exact radius_mul ih ha

theorem radius_finset_sum {ι : Type*} (s : Finset ι) (a : ι → Laurent A) (r : ℕ)
    (h : ∀ i ∈ s, radius (a i) r) : radius (∑ i ∈ s, a i) r := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (radius_zero (A := A) r)
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    simpa using radius_add (h i (Finset.mem_insert_self _ _))
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

end Radius


section PowerBound

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

def powerBound (A : Type*) [NormedRing A] (r : ℕ) (δ : ℝ) (k : ℕ) : ℝ :=
  max 1 ‖(1 : Laurent A)‖ * (2 * (r : ℝ) * k + 1) * δ^k

omit [NormedAlgebra ℂ A] [CompleteSpace A] in
theorem powerBound_nonneg (r : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) (k : ℕ) :
    0 ≤ powerBound A r δ k := by
  unfold powerBound
  positivity

omit [NormedAlgebra ℂ A] in
theorem summable_powerBound (r : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) (hδ' : δ < 1) :
    Summable (powerBound A r δ) := by
  have hg := summable_geometric_of_lt_one hδ hδ'
  have hn : Summable (fun k : ℕ => (k : ℝ)*δ^k) := by
    simpa only [pow_one] using (summable_pow_mul_geometric_of_norm_lt_one 1
      (r := δ) (by rwa [Real.norm_of_nonneg hδ]))
  have hs := (hn.mul_left (2*(r : ℝ))).add hg
  refine (hs.mul_left (max 1 ‖(1 : Laurent A)‖)).congr fun k => ?_
  unfold powerBound
  ring

theorem norm_pow_le_powerBound {a : Laurent A} {r : ℕ} {δ : ℝ}
    (hδ : 0 ≤ δ) (hr : radius a r) (h : ‖evalLaurent a‖ ≤ δ) (k : ℕ) :
    ‖a^k‖ ≤ powerBound A r δ k := by
  cases k with
  | zero => simp [powerBound]
  | succ k =>
    have hp : ‖evalLaurent (a^(k+1))‖ ≤ δ^(k+1) := by
      rw [evalLaurent_pow]
      exact (norm_pow_le' _ (Nat.succ_pos _)).trans (pow_le_pow_left₀ (norm_nonneg _) h _)
    have hb := norm_le_of_radius_eval (a^(k+1)) (radius_pow hr (k+1))
    have hm : (1:ℝ) ≤ max 1 ‖(1 : Laurent A)‖ := le_max_left _ _
    have hc : 2 * ((r*(k+1) : ℕ) : ℝ)+1 = 2*(r:ℝ)*((k:ℝ)+1)+1 := by
      push_cast
      ring
    rw [hc] at hb
    have hnonneg : 0 ≤ (2*(r:ℝ)*((k:ℝ)+1)+1)*δ^(k+1) := by positivity
    unfold powerBound
    push_cast
    calc
      _ ≤ (2*(r:ℝ)*((k:ℝ)+1)+1)*δ^(k+1) :=
        hb.trans (mul_le_mul_of_nonneg_left hp (by positivity))
      _ ≤ max 1 ‖(1 : Laurent A)‖ * (2*(r:ℝ)*((k:ℝ)+1)+1)*δ^(k+1) := by
        rw [mul_assoc]
        simpa only [mul_assoc] using (le_mul_of_one_le_left hnonneg hm)


end PowerBound

section AdjointLaurent

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [NormedAlgebra ℝ A]
    [CompleteSpace A] [StarRing A] [StarModule ℂ A] [StarModule ℝ A] [ContinuousStar A]

def sharpCLM (J : A) : A →L[ℝ] A where
  toLinearMap :=
    { toFun := fun x => J*star x*J
      map_add' := by intro x y; simp [star_add,mul_add,add_mul]
      map_smul' := by intro r x; simp [star_smul,star_trivial,mul_smul_comm,smul_mul_assoc] }
  cont := (continuous_const.mul continuous_star).mul continuous_const

omit [NormedAlgebra ℝ A] [CompleteSpace A] [StarModule ℝ A] in
theorem sharpCLM_apply (J x : A) : sharpCLM J x=J*star x*J := rfl

omit [NormedAlgebra ℝ A] [CompleteSpace A] [StarModule ℝ A] in
theorem sharp_bound (J : A) : ∃ C : ℝ, ∀ x, ‖sharpCLM J x‖ ≤ C*‖x‖ :=
  ⟨‖sharpCLM J‖,fun x => (sharpCLM J).le_opNorm x⟩

def invertIndex : Laurent A →+ Laurent A where
  toFun a := Ell1.comap Inv.inv inv_injective a
  map_zero' := by ext g; rfl
  map_add' a b := by ext g; rfl

omit [NormedAlgebra ℂ A] [NormedAlgebra ℝ A] [StarRing A] [StarModule ℂ A] [StarModule ℝ A] [ContinuousStar A] in
theorem continuous_invertIndex : Continuous (invertIndex (A := A)) :=
  AddMonoidHomClass.continuous_of_bound _ 1 (fun a => by
    simpa [invertIndex] using Ell1.norm_comap_le Inv.inv inv_injective a)

def sharpLaurent (J : A) : Laurent A →+ Laurent A :=
  (Ell1.mapAdd _ (sharpCLM J).toLinearMap.toAddMonoidHom (sharp_bound J)).comp invertIndex

omit [NormedAlgebra ℝ A] [StarModule ℝ A] in
theorem continuous_sharpLaurent (J : A) : Continuous (sharpLaurent J) :=
  (Ell1.continuous_mapAdd (sharpCLM J).toLinearMap.toAddMonoidHom (sharp_bound J)).comp continuous_invertIndex

omit [NormedAlgebra ℝ A] [StarModule ℝ A] in
theorem sharpLaurent_apply (J : A) (a : Laurent A) (g : Multiplicative ℤ) :
    sharpLaurent J a g=J*star (a g⁻¹)*J := rfl

omit [NormedAlgebra ℝ A] [StarModule ℝ A] in
theorem sharpLaurent_coeff (J : A) (a : Laurent A) (k : ℤ) :
    coeff (sharpLaurent J a) k=J*star (coeff a (-k))*J := rfl

omit [NormedAlgebra ℝ A] [StarModule ℝ A] in
theorem radius_sharpLaurent (J : A) {a : Laurent A} {r : ℕ} (ha : radius a r) :
    radius (sharpLaurent J a) r := by
  intro k hk
  rw [sharpLaurent_coeff,ha (-k) (by omega),star_zero,mul_zero,zero_mul]

omit [NormedAlgebra ℝ A] [StarModule ℝ A] in
theorem evalLaurent_sharp (J : A) (a : Laurent A) (t : LoopCircle) :
    evalLaurent (sharpLaurent J a) t=J*star (evalLaurent a t)*J := by
  rw [evalLaurent_apply_tsum,evalLaurent_apply_tsum]
  let H := sharpCLM J
  change _=H (∑' g : Multiplicative ℤ, fourier (Multiplicative.toAdd g) t • a g)
  rw [H.map_tsum (summable_evalLaurent a t)]
  calc
    _ = ∑' g : Multiplicative ℤ, (H (fourier (Multiplicative.toAdd g⁻¹) t • a g⁻¹)) := by
      apply tsum_congr
      intro g
      rw [sharpLaurent_apply]
      change _=J*star (fourier (Multiplicative.toAdd g⁻¹) t • a g⁻¹)*J
      rw [star_smul,show Multiplicative.toAdd g⁻¹=-(Multiplicative.toAdd g) from rfl,
        fourier_neg]
      simp []
    _ = _ := (Equiv.inv (Multiplicative ℤ)).tsum_eq (fun g : Multiplicative ℤ => H (fourier (Multiplicative.toAdd g) t • a g))

omit [NormedAlgebra ℝ A] [StarModule ℝ A] in
theorem sharpLaurent_mul (J : A) (hJJ : J*J=1) (a b : Laurent A) :
    sharpLaurent J (a*b)=sharpLaurent J b*sharpLaurent J a := by
  apply evalLaurent_injective
  rw [evalLaurent_mul]
  ext t
  rw [evalLaurent_sharp,evalLaurent_mul,ContinuousMap.mul_apply,ContinuousMap.mul_apply,
    evalLaurent_sharp,evalLaurent_sharp,star_mul]
  calc
    _ = (J*star (evalLaurent b t))*(J*J)*(star (evalLaurent a t)*J) := by rw [hJJ,mul_one]; noncomm_ring
    _ = _ := by noncomm_ring

omit [NormedAlgebra ℝ A] [StarModule ℝ A] in
theorem sharpLaurent_involution (J : A) (hJ : star J=J) (hJJ : J*J=1) (a : Laurent A) :
    sharpLaurent J (sharpLaurent J a)=a := by
  ext g
  simp only [sharpLaurent_apply,star_mul,star_star,hJ,inv_inv]
  calc
    _ = (J*J)*a g*(J*J) := by noncomm_ring
    _ = _ := by rw [hJJ,one_mul,mul_one]

omit [NormedAlgebra ℝ A] [StarModule ℝ A] in
theorem sharpLaurent_one (J : A) (hJJ : J*J=1) :
    sharpLaurent J (1 : Laurent A)=1 := by
  apply evalLaurent_injective
  ext t
  rw [evalLaurent_sharp,evalLaurent_one]
  simp [hJJ]

omit [NormedAlgebra ℝ A] [StarModule ℝ A] in
theorem sharpLaurent_smul (J : A) (c : ℂ) (a : Laurent A) :
    sharpLaurent J (c • a)=star c • sharpLaurent J a := by
  ext g
  simp [sharpLaurent_apply,star_smul]

omit [NormedAlgebra ℝ A] [StarModule ℝ A] in
theorem sharpLaurent_pow (J : A) (hJJ : J*J=1) (a : Laurent A) (n : ℕ) :
    sharpLaurent J (a^n)=(sharpLaurent J a)^n := by
  induction n with
  | zero => simp [sharpLaurent_one J hJJ]
  | succ n ih => rw [pow_succ,sharpLaurent_mul J hJJ,ih,pow_succ']

def quarterDefect (a b : Laurent A) : Laurent A := (1/4:ℂ) • (1-b*a)

omit [NormedAlgebra ℝ A] [StarRing A] [StarModule ℂ A] [StarModule ℝ A] [ContinuousStar A] in
theorem quarterDefect_four (a b : Laurent A) : 4 • quarterDefect a b=1-b*a := by
  rw [quarterDefect,← Nat.cast_smul_eq_nsmul ℂ,smul_smul]
  norm_num

omit [NormedAlgebra ℝ A] [StarRing A] [StarModule ℂ A] [StarModule ℝ A] [ContinuousStar A] in
theorem quarterDefect_bound {r : ℕ} {a b : Laurent A} {δ : ℝ}
    (hδ : 0 ≤ δ)
    (hra : radius a r) (hrb : radius b r) (hd : ‖evalLaurent (1-b*a)‖ ≤ δ)
    (k : ℕ) :
    ‖tc k • quarterDefect a b ^ k‖ ≤ powerBound A (r+r) δ k := by
  have hr : radius (quarterDefect a b) (r+r) := by
    apply radius_smul_approx
    simpa using radius_sub (radius_one (A := A)) (radius_mul hrb hra)
  have hδ' : 0 ≤ δ/4 := by positivity
  have hd' : ‖evalLaurent (quarterDefect a b)‖ ≤ δ/4 := by
    rw [quarterDefect,evalLaurent_smul,norm_smul]
    norm_num
    linarith
  have hpow := norm_pow_le_powerBound hδ' hr hd' k
  calc
    _ ≤ (tc k : ℝ)*‖quarterDefect a b ^ k‖ := norm_nsmul_le
    _ ≤ (4:ℝ)^k * powerBound A (r+r) (δ/4) k := by
      apply mul_le_mul
      · exact_mod_cast tc_le k
      · exact hpow
      · positivity
      · positivity
    _ = _ := by
      unfold powerBound
      rw [div_pow]
      have h4 : (4:ℝ)^k≠0 := by positivity
      field_simp [h4]

omit [NormedAlgebra ℝ A] [StarRing A] [StarModule ℂ A] [StarModule ℝ A] [ContinuousStar A] in
theorem quarterDefect_summable {r : ℕ} {a b : Laurent A} {δ : ℝ}
    (hδ : 0 ≤ δ) (hδ' : δ<1) (hra : radius a r) (hrb : radius b r)
    (hd : ‖evalLaurent (1-b*a)‖ ≤ δ) :
    Summable (fun k : ℕ => ‖tc k • quarterDefect a b ^ k‖) ∧
      Summable (fun k : ℕ => (4 • quarterDefect a b)^k) := by
  have hsum := summable_powerBound (A := A) (r+r) hδ hδ'
  constructor
  · exact hsum.of_nonneg_of_le (fun _ => norm_nonneg _) (quarterDefect_bound hδ hra hrb hd)
  · have hr : radius (1-b*a) (r+r) := by simpa using radius_sub (radius_one (A := A)) (radius_mul hrb hra)
    simp_rw [quarterDefect_four]
    exact (hsum.of_nonneg_of_le (fun _ => norm_nonneg _) (norm_pow_le_powerBound hδ hr hd)).of_norm

def polarFactor (a b : Laurent A) : Laurent A := 1+2 • hT (quarterDefect a b)

omit [NormedAlgebra ℝ A] [StarRing A] [StarModule ℂ A] [StarModule ℝ A] [ContinuousStar A] in
theorem polarFactor_right (a b : Laurent A)
    (hs : Summable (fun k : ℕ => ‖tc k • quarterDefect a b ^ k‖))
    (hg : Summable (fun k : ℕ => (4 • quarterDefect a b)^k)) :
    b*a*polarFactor a b*polarFactor a b=1 := by
  have h := hT_mul_self_of_summable hs hg
  rw [quarterDefect_four] at h
  have h' : b*a*(hT (quarterDefect a b)*hT (quarterDefect a b)+hT (quarterDefect a b))=
      quarterDefect a b := by simpa using h
  unfold polarFactor
  calc
    _ = b*a+4 • (b*a*(hT (quarterDefect a b)*hT (quarterDefect a b)+hT (quarterDefect a b))) := by
      simp only [show (4:ℕ)=2+2 by decide,add_nsmul,two_nsmul]
      noncomm_ring
    _ = 1 := by rw [h',quarterDefect_four]; abel

omit [NormedAlgebra ℝ A] [StarRing A] [StarModule ℂ A] [StarModule ℝ A] [ContinuousStar A] in
theorem polarFactor_commute (a b : Laurent A) : Commute (b*a) (polarFactor a b) := by
  have hc : Commute (b*a) (quarterDefect a b) :=
    ((Commute.one_right _).sub_right (Commute.refl _)).smul_right _
  exact (Commute.one_right _).add_right ((commute_hT hc).smul_right _)

omit [NormedAlgebra ℝ A] [StarRing A] [StarModule ℂ A] [StarModule ℝ A] [ContinuousStar A] in
theorem polarFactor_intertwine (a b : Laurent A)
    (hs : Summable (fun k : ℕ => ‖tc k • quarterDefect a b ^ k‖))
    (hs' : Summable (fun k : ℕ => ‖tc k • quarterDefect b a ^ k‖)) :
    a*polarFactor a b=polarFactor b a*a := by
  have hx : SemiconjBy a (quarterDefect a b) (quarterDefect b a) := by
    dsimp [SemiconjBy,quarterDefect]
    rw [mul_smul_comm,smul_mul_assoc,mul_sub,sub_mul,one_mul,mul_one]
    simp [mul_assoc]
  have hT : SemiconjBy a (hT (quarterDefect a b)) (hT (quarterDefect b a)) :=
    SemiconjBy.tsum_right a hs.of_norm hs'.of_norm (fun n => (hx.pow_right n).smul_right (tc n))
  exact (SemiconjBy.one_right a).add_right (hT.smul_right 2)

omit [NormedAlgebra ℝ A] [StarModule ℝ A] in
theorem polarFactor_sharp (J : A) (hJ : star J=J) (hJJ : J*J=1) (a : Laurent A)
    (hs : Summable (fun k : ℕ => ‖tc k • quarterDefect a (sharpLaurent J a) ^ k‖)) :
    sharpLaurent J (polarFactor a (sharpLaurent J a))=polarFactor a (sharpLaurent J a) := by
  have hy : sharpLaurent J (quarterDefect a (sharpLaurent J a))=quarterDefect a (sharpLaurent J a) := by
    unfold quarterDefect
    rw [sharpLaurent_smul,map_sub,sharpLaurent_one J hJJ,sharpLaurent_mul J hJJ,
      sharpLaurent_involution J hJ hJJ]
    norm_num [Complex.star_def]
  have hh : sharpLaurent J (hT (quarterDefect a (sharpLaurent J a)))=
      hT (quarterDefect a (sharpLaurent J a)) := by
    unfold hT
    rw [hs.of_norm.map_tsum (sharpLaurent J) (continuous_sharpLaurent J)]
    apply tsum_congr
    intro n
    rw [map_nsmul,sharpLaurent_pow J hJJ,hy]
  rw [polarFactor,map_add,map_nsmul,sharpLaurent_one J hJJ,hh]

def polarLaurent (J : A) (a : Laurent A) : Laurent A :=
  a*polarFactor a (sharpLaurent J a)

omit [NormedAlgebra ℝ A] [StarModule ℝ A] in
theorem polarLaurent_unitary (J : A) (hJ : star J=J) (hJJ : J*J=1) (a : Laurent A)
    (hs : Summable (fun k : ℕ => ‖tc k • quarterDefect a (sharpLaurent J a)^k‖))
    (hg : Summable (fun k : ℕ => (4 • quarterDefect a (sharpLaurent J a))^k)) :
    sharpLaurent J (polarLaurent J a)*polarLaurent J a=1 := by
  unfold polarLaurent
  rw [sharpLaurent_mul J hJJ,polarFactor_sharp J hJ hJJ a hs]
  let b := sharpLaurent J a
  let c := polarFactor a b
  change c*b*(a*c)=1
  calc
    _ = c*(b*a)*c := by noncomm_ring
    _ = b*a*c*c := by rw [← (polarFactor_commute a b).eq]
    _ = 1 := polarFactor_right a b hs hg

omit [NormedAlgebra ℝ A] [StarModule ℝ A] in
theorem polarLaurent_unitary' (J : A) (hJ : star J=J) (hJJ : J*J=1) (a : Laurent A)
    (hs : Summable (fun k : ℕ => ‖tc k • quarterDefect a (sharpLaurent J a)^k‖))
    (hs' : Summable (fun k : ℕ => ‖tc k • quarterDefect (sharpLaurent J a) a^k‖))
    (hg' : Summable (fun k : ℕ => (4 • quarterDefect (sharpLaurent J a) a)^k)) :
    polarLaurent J a*sharpLaurent J (polarLaurent J a)=1 := by
  unfold polarLaurent
  rw [sharpLaurent_mul J hJJ,polarFactor_sharp J hJ hJJ a hs]
  let b := sharpLaurent J a
  let c := polarFactor a b
  let c' := polarFactor b a
  have h : a*c=c'*a := polarFactor_intertwine a b hs hs'
  change a*c*(c*b)=1
  calc
    _ = (a*c)*c*b := by noncomm_ring
    _ = (c'*a)*c*b := by rw [h]
    _ = c'*(a*c)*b := by noncomm_ring
    _ = c'*(c'*a)*b := by rw [h]
    _ = c'*c'*(a*b) := by noncomm_ring
    _ = a*b*c'*c' := by
      have hc := (polarFactor_commute b a).eq
      change a*b*c'=c'*(a*b) at hc
      rw [mul_assoc c',← hc,← mul_assoc,← hc]
    _ = 1 := polarFactor_right b a hs' hg'

omit [NormedAlgebra ℝ A] [StarModule ℝ A] in
theorem polarLaurent_of_unitary (J : A) (a : Laurent A) (h : sharpLaurent J a*a=1) :
    polarLaurent J a=a := by simp [polarLaurent,polarFactor,quarterDefect,h,hT_zero]

omit [NormedAlgebra ℝ A] [StarModule ℝ A] in
theorem continuous_polarLaurent {Z : Type*} [TopologicalSpace Z] {a : Z → Laurent A}
    (ha : Continuous a) (J : A) {r : ℕ} (hr : ∀ z, radius (a z) r)
    {δ : ℝ} (hδ : 0 ≤ δ) (hδ' : δ<1)
    (hR : ∀ z, ‖evalLaurent (1-sharpLaurent J (a z)*a z)‖ ≤ δ) :
    Continuous fun z => polarLaurent J (a z) := by
  have hb : Continuous fun z => sharpLaurent J (a z) := (continuous_sharpLaurent J).comp ha
  have hc : Continuous fun z => quarterDefect (a z) (sharpLaurent J (a z)) := by
    change Continuous fun z => (1/4:ℂ) • (1-sharpLaurent J (a z)*a z)
    exact (continuous_const.sub (hb.mul ha)).const_smul (1/4:ℂ)
  have hTcont : Continuous fun z => hT (quarterDefect (a z) (sharpLaurent J (a z))) := by
    unfold hT
    apply continuous_tsum (fun n => (hc.pow n).nsmul (tc n)) (summable_powerBound (A := A) (r+r) hδ hδ')
    intro n z
    exact quarterDefect_bound hδ (hr z) (radius_sharpLaurent J (hr z)) (hR z) n
  unfold polarLaurent polarFactor
  exact ha.mul (continuous_const.add (hTcont.nsmul 2))

def radiusFinset (r : ℕ) : Finset (Multiplicative ℤ) :=
  (Finset.Icc (-(r:ℤ)) r).map (Multiplicative.ofAdd : ℤ ≃ Multiplicative ℤ).toEmbedding

theorem mem_radiusFinset (r : ℕ) (g : Multiplicative ℤ) :
    g ∈ radiusFinset r ↔ -(r:ℤ) ≤ Multiplicative.toAdd g ∧ Multiplicative.toAdd g ≤ r := by
  simp [radiusFinset]

theorem mem_radiusFinset_inv (r : ℕ) (g : Multiplicative ℤ) :
    g⁻¹ ∈ radiusFinset r ↔ g ∈ radiusFinset r := by
  rw [mem_radiusFinset,mem_radiusFinset]
  change -(r:ℤ) ≤ -Multiplicative.toAdd g ∧ -Multiplicative.toAdd g ≤ r ↔ _
  omega

omit [NormedAlgebra ℂ A] [NormedAlgebra ℝ A] [CompleteSpace A] [StarRing A] [StarModule ℂ A] [StarModule ℝ A] [ContinuousStar A] in
theorem radius_trunc (r : ℕ) (a : Laurent A) : radius (Ell1.trunc (radiusFinset r) a) r := by
  intro k hk
  apply Ell1.trunc_apply_of_notMem
  rw [mem_radiusFinset]
  change ¬ (-(r:ℤ) ≤ k ∧ k ≤ r)
  omega

omit [NormedAlgebra ℂ A] [NormedAlgebra ℝ A] [CompleteSpace A] [StarRing A] [StarModule ℂ A] [StarModule ℝ A] [ContinuousStar A] in
theorem trunc_eq_of_radius {r : ℕ} {a : Laurent A} (ha : radius a r) :
    Ell1.trunc (radiusFinset r) a=a := by
  ext g
  by_cases h : g ∈ radiusFinset r
  · exact Ell1.trunc_apply_of_mem h a
  · rw [Ell1.trunc_apply_of_notMem h]
    apply Eq.symm
    change coeff a (Multiplicative.toAdd g)=0
    apply ha
    rw [mem_radiusFinset] at h
    omega

omit [NormedAlgebra ℝ A] [StarModule ℝ A] in
theorem trunc_sharpLaurent (J : A) (r : ℕ) (a : Laurent A) :
    Ell1.trunc (radiusFinset r) (sharpLaurent J a)=sharpLaurent J (Ell1.trunc (radiusFinset r) a) := by
  ext g
  by_cases h : g ∈ radiusFinset r
  · rw [Ell1.trunc_apply_of_mem h,sharpLaurent_apply,sharpLaurent_apply,
      Ell1.trunc_apply_of_mem ((mem_radiusFinset_inv r g).2 h)]
  · rw [Ell1.trunc_apply_of_notMem h,sharpLaurent_apply,
      Ell1.trunc_apply_of_notMem (fun hg => h ((mem_radiusFinset_inv r g).1 hg)),star_zero,mul_zero,zero_mul]

omit [NormedAlgebra ℂ A] [NormedAlgebra ℝ A] [StarRing A] [StarModule ℂ A] [StarModule ℝ A] [ContinuousStar A] in
theorem exists_radius_trunc_uniform {Z : Type*} [TopologicalSpace Z] [CompactSpace Z]
    {a : Z → Laurent A} (ha : Continuous a) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℕ, ∀ R ≥ r, ∀ z, ‖a z-Ell1.trunc (radiusFinset R) (a z)‖ < ε := by
  obtain ⟨K,hK⟩ := Ell1.exists_trunc_uniform_of_continuous ha hε
  let r := K.sup (fun g => (Multiplicative.toAdd g).natAbs)
  refine ⟨r,fun R hR z => hK _ ?_ z⟩
  intro g hg
  have hw : (Multiplicative.toAdd g).natAbs ≤ R :=
    (Finset.le_sup (f := fun g => (Multiplicative.toAdd g).natAbs) hg).trans hR
  rw [mem_radiusFinset]
  omega

omit [NormedAlgebra ℝ A] [StarModule ℝ A] in
theorem sharpLaurent_monomial (J p : A) (_hJ : star J=J) (hJJ : J*J=1)
    (hpJ : star p*J=J*p) (k : ℤ) :
    sharpLaurent J (monomial p k)=monomial p (-k) := by
  have hp : J*star p*J=p := by rw [mul_assoc,hpJ,← mul_assoc,hJJ,one_mul]
  apply evalLaurent_injective
  ext t
  rw [evalLaurent_sharp,evalLaurent_monomial_apply,evalLaurent_monomial_apply]
  rw [star_add,star_sub,star_one,star_smul,mul_add,add_mul,mul_sub,sub_mul,mul_one,hJJ,hp,
    mul_smul_comm,smul_mul_assoc,hp,fourier_neg]
  rfl

omit [NormedAlgebra ℂ A] [NormedAlgebra ℝ A] [StarRing A] [StarModule ℂ A] [StarModule ℝ A] [ContinuousStar A] in
theorem monomial_mul_inverse (p : A) (hp : p*p=p) (k : ℤ) :
    monomial p k*monomial p (-k)=1 := by
  have hq : (1-p)*(1-p)=1-p := by simp [mul_sub,sub_mul,hp]
  have hpq : p*(1-p)=0 := by rw [mul_sub,mul_one,hp,sub_self]
  have hqp : (1-p)*p=0 := by rw [sub_mul,one_mul,hp,sub_self]
  unfold monomial
  rw [add_mul,mul_add,mul_add,Ell1.single_mul_single,Ell1.single_mul_single,Ell1.single_mul_single,
    Ell1.single_mul_single,hq,hpq,hqp,hp]
  simp [← Ell1.single_add,Ell1.one_def]

omit [NormedAlgebra ℂ A] [NormedAlgebra ℝ A] [StarRing A] [StarModule ℂ A] [StarModule ℝ A] [ContinuousStar A] in
theorem radius_monomial_one (p : A) (k : ℤ) (h : k.natAbs ≤ 1) : radius (monomial p k) 1 := by
  intro j hj
  have hj₀ : Multiplicative.ofAdd j ≠ (1 : Multiplicative ℤ) := by
    intro he
    have he : j=0 := he
    omega
  have hjk : Multiplicative.ofAdd j ≠ Multiplicative.ofAdd k := by
    intro he
    have he : j=k := he
    omega
  simp [coeff,monomial,Ell1.single_apply_of_ne hj₀,Ell1.single_apply_of_ne hjk]

theorem witt_null_of_unitaryLaurent_path (J p : A) (hJ : star J=J) (hJJ : J*J=1)
    (hp : p*p=p) (hpJ : star p*J=J*p)
    (u : I → Laurent A) (hu : Continuous u)
    (hL : ∀ z, sharpLaurent J (u z)*u z=1)
    (hR : ∀ z, u z*sharpLaurent J (u z)=1)
    (h₀ : u 0=monomial p 1) (h₁ : u 1=1) :
    Witt.ofData (oneDimForm p J hp hJ hJJ hpJ)=0 := by
  let v := fun z : I => sharpLaurent J (u z)
  have hv : Continuous v := (continuous_sharpLaurent J).comp hu
  obtain ⟨Nu,hNu⟩ := (isCompact_range hu).isBounded.exists_norm_le
  obtain ⟨Nv,hNv⟩ := (isCompact_range hv).isBounded.exists_norm_le
  let M := max (max 1 ‖(1:A)‖) (max Nu Nv)
  have hM : 0 ≤ M := zero_le_one.trans ((le_max_left _ _).trans (le_max_left _ _))
  have hM₁ : 1 ≤ M := (le_max_left _ _).trans (le_max_left _ _)
  have hOne : ‖(1:A)‖ ≤ M := (le_max_right _ _).trans (le_max_left _ _)
  have huM (z) : ‖u z‖ ≤ M := (hNu _ ⟨z,rfl⟩).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hvM (z) : ‖v z‖ ≤ M := (hNv _ ⟨z,rfl⟩).trans ((le_max_right _ _).trans (le_max_right _ _))
  let η := 1/(8*(M+1)*(indexErrorConstant M+1))
  have hF : 0 ≤ indexErrorConstant M := by unfold indexErrorConstant; positivity
  have hη : 0 < η := by positivity
  obtain ⟨r,htruncu⟩ := exists_radius_trunc_uniform hu hη
  obtain ⟨s,htruncv⟩ := exists_radius_trunc_uniform hv hη
  let R := max 1 (max r s)
  let a := fun z => Ell1.trunc (radiusFinset R) (u z)
  let b := fun z => Ell1.trunc (radiusFinset R) (v z)
  have ha : Continuous a := (Ell1.continuous_trunc _).comp hu
  have hb : Continuous b := (Ell1.continuous_trunc _).comp hv
  have haM (z) : ‖a z‖ ≤ M := (Ell1.norm_trunc_le _ _).trans (huM z)
  have hbM (z) : ‖b z‖ ≤ M := (Ell1.norm_trunc_le _ _).trans (hvM z)
  have haη (z) : ‖a z-u z‖ ≤ η := by
    rw [norm_sub_rev]
    exact (htruncu R ((le_max_left _ _).trans (le_max_right _ _)) z).le
  have hbη (z) : ‖b z-v z‖ ≤ η := by
    rw [norm_sub_rev]
    exact (htruncv R ((le_max_right _ _).trans (le_max_right _ _)) z).le
  have ha₀ : a 0=monomial p 1 := by
    dsimp [a]
    rw [h₀,trunc_eq_of_radius (radius_mono_approx (radius_monomial_one p 1 (by norm_num)) (le_max_left _ _))]
  have hv₀ : v 0=monomial p (-1) := by
    dsimp [v]
    rw [h₀,sharpLaurent_monomial J p hJ hJJ hpJ]
  have hb₀ : b 0=monomial p (-1) := by
    dsimp [b]
    rw [hv₀,trunc_eq_of_radius (radius_mono_approx (radius_monomial_one p (-1) (by norm_num)) (le_max_left _ _))]
  have ha₁ : a 1=1 := by
    dsimp [a]
    rw [h₁,trunc_eq_of_radius (radius_mono_approx (radius_one (A := A)) (Nat.zero_le _))]
  have hv₁ : v 1=1 := by dsimp [v]; rw [h₁,sharpLaurent_one J hJJ]
  have hb₁ : b 1=1 := by
    dsimp [b]
    rw [hv₁,trunc_eq_of_radius (radius_mono_approx (radius_one (A := A)) (Nat.zero_le _))]
  have hAdj₀ (z) : b z=sharpLaurent J (a z) := trunc_sharpLaurent J R (u z)
  have hAdj (z : I) (k : ℤ) : star (coeff (a z) (-k))*J=J*coeff (b z) k := by
    rw [hAdj₀,sharpLaurent_coeff]
    calc
      _ = (J*J)*star (coeff (a z) (-k))*J := by rw [hJJ,one_mul]
      _ = _ := by noncomm_ring
  have hAdj' (z : I) (k : ℤ) : star (coeff (b z) (-k))*J=J*coeff (a z) k := by
    have h := hAdj z (-k)
    rw [neg_neg] at h
    rw [show coeff (b z) (-k)=J*star (coeff (a z) k)*J by rw [hAdj₀,sharpLaurent_coeff,neg_neg],
      star_mul,star_mul,star_star,hJ]
    calc
      _ = J*coeff (a z) k*(J*J) := by noncomm_ring
      _ = _ := by rw [hJJ,mul_one]
  let ε := 2*M*η
  have hε : 0 ≤ ε := by positivity
  have hsmall : 4*(ε*indexErrorConstant M)^2<1 := by
    have hF' : 0 ≤ ε*indexErrorConstant M := by positivity
    have hle : ε*indexErrorConstant M ≤ 1/4 := by
      dsimp [ε,η]
      have hd : 0 < 8*(M+1)*(indexErrorConstant M+1) := by positivity
      field_simp [hd.ne']
      nlinarith [mul_nonneg hM hF]
    nlinarith [mul_nonneg hF' hF']
  have hab (z) : ‖a z*b z-1‖ ≤ ε := by
    rw [← hR z,show a z*b z-u z*v z=(a z-u z)*b z+u z*(b z-v z) by noncomm_ring]
    calc
      _ ≤ ‖(a z-u z)*b z‖+‖u z*(b z-v z)‖ := norm_add_le _ _
      _ ≤ ‖a z-u z‖*‖b z‖+‖u z‖*‖b z-v z‖ := by gcongr <;> exact norm_mul_le _ _
      _ ≤ η*M+M*η := add_le_add
        (mul_le_mul (haη z) (hbM z) (norm_nonneg _) hη.le)
        (mul_le_mul (huM z) (hbη z) (norm_nonneg _) hM)
      _ = ε := by unfold ε; ring
  have hba (z) : ‖b z*a z-1‖ ≤ ε := by
    rw [← hL z,show b z*a z-v z*u z=(b z-v z)*a z+v z*(a z-u z) by noncomm_ring]
    calc
      _ ≤ ‖(b z-v z)*a z‖+‖v z*(a z-u z)‖ := norm_add_le _ _
      _ ≤ ‖b z-v z‖*‖a z‖+‖v z‖*‖a z-u z‖ := by gcongr <;> exact norm_mul_le _ _
      _ ≤ η*M+M*η := add_le_add
        (mul_le_mul (hbη z) (haM z) (norm_nonneg _) hη.le)
        (mul_le_mul (hvM z) (haη z) (norm_nonneg _) hM)
      _ = ε := by unfold ε; ring
  exact monomial_witt_null_of_laurent_homotopy (m := 4*R+1) (by omega) a b ha hb
    (by omega) (fun z => radius_trunc R (u z)) (fun z => radius_trunc R (v z))
    hM hOne hε haM hbM hab hba hsmall p J hp hJ hJJ hpJ hAdj hAdj' ha₀ hb₀ ha₁ hb₁

theorem witt_null_of_approximate_unitary_path (J p : A) (hJ : star J=J) (hJJ : J*J=1)
    (hp : p*p=p) (hpJ : star p*J=J*p)
    (q : I → Laurent A) (hq : Continuous q)
    (r : ℕ) (hr : ∀ z, radius (q z) r)
    {δ : ℝ} (hδ : 0 ≤ δ) (hδ' : δ<1)
    (hL : ∀ z, ‖evalLaurent (1-q z*sharpLaurent J (q z))‖ ≤ δ)
    (hR : ∀ z, ‖evalLaurent (1-sharpLaurent J (q z)*q z)‖ ≤ δ)
    (h₀ : q 0=monomial p 1) (h₁ : q 1=1) :
    Witt.ofData (oneDimForm p J hp hJ hJJ hpJ)=0 := by
  let u := fun z => polarLaurent J (q z)
  have hu := continuous_polarLaurent hq J hr hδ hδ' hR
  have huL (z) : sharpLaurent J (u z)*u z=1 := by
    obtain ⟨hs,hg⟩ := quarterDefect_summable hδ hδ' (hr z) (radius_sharpLaurent J (hr z)) (hR z)
    exact polarLaurent_unitary J hJ hJJ (q z) hs hg
  have huR (z) : u z*sharpLaurent J (u z)=1 := by
    obtain ⟨hs,_⟩ := quarterDefect_summable hδ hδ' (hr z) (radius_sharpLaurent J (hr z)) (hR z)
    obtain ⟨hs',hg'⟩ := quarterDefect_summable hδ hδ' (radius_sharpLaurent J (hr z)) (hr z) (hL z)
    exact polarLaurent_unitary' J hJ hJJ (q z) hs hs' hg'
  have hu₀ : u 0=monomial p 1 := by
    dsimp [u]
    rw [h₀,polarLaurent_of_unitary]
    rw [sharpLaurent_monomial J p hJ hJJ hpJ]
    simpa using monomial_mul_inverse p hp (-1)
  have hu₁ : u 1=1 := by
    dsimp [u]
    rw [h₁]
    exact polarLaurent_of_unitary J 1 (by rw [sharpLaurent_one J hJJ,mul_one])
  exact witt_null_of_unitaryLaurent_path J p hJ hJJ hp hpJ u hu huL huR hu₀ hu₁

omit [NormedAlgebra ℝ A] [CompleteSpace A] [StarModule ℝ A] in
theorem sharp_defects_of_close (J x y : A) {N η C : ℝ} (hN : 0 ≤ N)
    (hη : 0 ≤ η) (hη₁ : η ≤ 1) (hC : 0 ≤ C)
    (hsharp : ∀ z, ‖sharpCLM J z‖ ≤ C*‖z‖)
    (hy : ‖y‖ ≤ N) (hxy : ‖x-y‖ ≤ η)
    (hL : sharpCLM J y*y=1) (hR : y*sharpCLM J y=1) :
    ‖1-x*sharpCLM J x‖ ≤ C*(2*N+1)*η ∧
      ‖1-sharpCLM J x*x‖ ≤ C*(2*N+1)*η := by
  let S := sharpCLM J
  have hX : ‖x‖ ≤ N+1 := by
    calc
      ‖x‖ = ‖(x-y)+y‖ := by rw [sub_add_cancel]
      _ ≤ ‖x-y‖+‖y‖ := norm_add_le _ _
      _ ≤ N+1 := by linarith
  have hSY : ‖S y‖ ≤ C*N := (hsharp y).trans (mul_le_mul_of_nonneg_left hy hC)
  have hSXY : ‖S x-S y‖ ≤ C*η := by
    rw [← map_sub]
    exact (hsharp _).trans (mul_le_mul_of_nonneg_left hxy hC)
  constructor
  · rw [← hR]
    change ‖y*S y-x*S x‖ ≤ _
    rw [show y*S y-x*S x=(y-x)*S y+x*(S y-S x) by noncomm_ring]
    calc
      _ ≤ ‖(y-x)*S y‖+‖x*(S y-S x)‖ := norm_add_le _ _
      _ ≤ ‖y-x‖*‖S y‖+‖x‖*‖S y-S x‖ := by gcongr <;> exact norm_mul_le _ _
      _ ≤ η*(C*N)+(N+1)*(C*η) := by
        rw [norm_sub_rev y x,norm_sub_rev (S y) (S x)]
        exact add_le_add (mul_le_mul hxy hSY (norm_nonneg _) hη)
          (mul_le_mul hX hSXY (norm_nonneg _) (by positivity))
      _ = _ := by ring
  · rw [← hL]
    change ‖S y*y-S x*x‖ ≤ _
    rw [show S y*y-S x*x=(S y-S x)*x+S y*(y-x) by noncomm_ring]
    calc
      _ ≤ ‖(S y-S x)*x‖+‖S y*(y-x)‖ := norm_add_le _ _
      _ ≤ ‖S y-S x‖*‖x‖+‖S y‖*‖y-x‖ := by gcongr <;> exact norm_mul_le _ _
      _ ≤ (C*η)*(N+1)+(C*N)*η := by
        rw [norm_sub_rev (S y) (S x),norm_sub_rev y x]
        exact add_le_add (mul_le_mul hSXY hX (norm_nonneg _) (by positivity))
          (mul_le_mul hSY hxy (norm_nonneg _) (by positivity))
      _ = _ := by ring

theorem witt_null_of_continuous_unitary_path (J p : A)
    (hJ : star J=J) (hJJ : J*J=1) (hp : p*p=p) (hpJ : star p*J=J*p)
    (f : I → C(LoopCircle,A)) (hf : Continuous f)
    (hL : ∀ z t, (J*star (f z t)*J)*f z t=1)
    (hR : ∀ z t, f z t*(J*star (f z t)*J)=1)
    (h₀ : f 0=evalLaurent (monomial p 1)) (h₁ : f 1=1) :
    Witt.ofData (oneDimForm p J hp hJ hJJ hpJ)=0 := by
  obtain ⟨N₀,hN₀⟩ := (isCompact_range hf).isBounded.exists_norm_le
  let N := max 0 N₀
  have hN : 0 ≤ N := le_max_left _ _
  have hfN (z : I) : ‖f z‖ ≤ N := (hN₀ _ ⟨z,rfl⟩).trans (le_max_right _ _)
  let C := ‖sharpCLM J‖
  have hC : 0 ≤ C := norm_nonneg _
  let η := 1/(2*(C*(2*N+1)+1))
  have hη : 0 < η := by positivity
  have hη₁ : η ≤ 1 := by
    dsimp [η]
    apply (div_le_iff₀ (by positivity)).2
    nlinarith [mul_nonneg hC hN]
  have hηδ : C*(2*N+1)*η ≤ 1/2 := by
    dsimp [η]
    have hd : 0 < 2*(C*(2*N+1)+1) := by positivity
    field_simp [hd.ne']
    linarith
  let F : I × Unit → C(LoopCircle,A) := f ∘ Prod.fst
  obtain ⟨r,q,hq,hr,ha,hq₀,hq₁,_⟩ := exists_relative_laurentApprox
    (f := F) (hf.comp continuous_fst)
    (a₀ := fun _ => monomial p 1) (a₁ := fun _ => 1)
    continuous_const continuous_const 1
    (fun _ => radius_monomial_one p 1 (by norm_num))
    (fun _ => radius_mono_approx (radius_one (A := A)) (by norm_num))
    (fun _ => h₀) (fun _ => h₁.trans evalLaurent_one.symm) hη
  let a := fun z : I => q (z,())
  have hqa : Continuous a := hq.comp (continuous_id.prodMk continuous_const)
  have hqa₀ : a 0=monomial p 1 := hq₀ ()
  have hqa₁ : a 1=1 := hq₁ ()
  have hdef (z : I) (t : LoopCircle) :
      ‖1-evalLaurent (a z) t*sharpCLM J (evalLaurent (a z) t)‖ ≤ 1/2 ∧
      ‖1-sharpCLM J (evalLaurent (a z) t)*evalLaurent (a z) t‖ ≤ 1/2 := by
    have hx : ‖evalLaurent (a z) t-f z t‖ ≤ η :=
      (ContinuousMap.norm_coe_le_norm (evalLaurent (a z)-f z) t).trans (ha (z,())).le
    have hy : ‖f z t‖ ≤ N := (ContinuousMap.norm_coe_le_norm _ _).trans (hfN z)
    obtain ⟨h₁',h₂'⟩ := sharp_defects_of_close J (evalLaurent (a z) t) (f z t)
      hN hη.le hη₁ hC (fun x => (sharpCLM J).le_opNorm x) hy hx (hL z t) (hR z t)
    exact ⟨h₁'.trans hηδ,h₂'.trans hηδ⟩
  have hL' (z : I) : ‖evalLaurent (1-a z*sharpLaurent J (a z))‖ ≤ 1/2 := by
    apply (ContinuousMap.norm_le _ (by norm_num)).2
    intro t
    rw [evalLaurent_sub,evalLaurent_one,evalLaurent_mul,ContinuousMap.sub_apply,
      ContinuousMap.mul_apply,ContinuousMap.one_apply,evalLaurent_sharp,← sharpCLM_apply]
    exact (hdef z t).1
  have hR' (z : I) : ‖evalLaurent (1-sharpLaurent J (a z)*a z)‖ ≤ 1/2 := by
    apply (ContinuousMap.norm_le _ (by norm_num)).2
    intro t
    rw [evalLaurent_sub,evalLaurent_one,evalLaurent_mul,ContinuousMap.sub_apply,
      ContinuousMap.mul_apply,ContinuousMap.one_apply,evalLaurent_sharp,← sharpCLM_apply]
    exact (hdef z t).2
  exact witt_null_of_approximate_unitary_path J p hJ hJJ hp hpJ a hqa r
    (fun z => hr (z,())) (by norm_num) (by norm_num) hL' hR' hqa₀ hqa₁

end AdjointLaurent

end Novikov.BottIndex
