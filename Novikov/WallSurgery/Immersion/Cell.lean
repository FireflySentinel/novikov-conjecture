module

public import Novikov.WallSurgery.Immersion.Extend

@[expose] public section

noncomputable section

open Set Function Metric Module Topology Novikov.Serre Novikov.WallSurgery.Smale
open scoped ContDiff unitInterval

namespace Novikov.WallSurgery

variable {i n : ℕ}

theorem exists_smooth_vanishing {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (f : C(Disk i, Y)) (hf : ∀ y : Disk i, (y : 𝔼 i) ∈ sphere (0 : 𝔼 i) 1 → f y = 0) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ (η : ℝ) (w : 𝔼 i → Y), 0 < η ∧ η < 1 ∧ ContDiff ℝ ∞ w ∧ (∀ y, 1 - η ≤ ‖y‖ → w y = 0) ∧
      ∀ y : Disk i, ‖w y - f y‖ < ε := by
  have : CompactSpace (Disk i) := isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  have huc : UniformContinuous f := CompactSpace.uniformContinuous_of_continuous f.continuous
  obtain ⟨δ, hδ, hclose⟩ := Metric.uniformContinuous_iff.1 huc (ε / 4) (by linarith)
  set η : ℝ := min (δ / 4) (1 / 4) with hη
  have hη0 : 0 < η := lt_min (by linarith) (by norm_num)
  have hηδ : η ≤ δ / 4 := min_le_left _ _
  have hη4 : η ≤ 1 / 4 := min_le_right _ _
  set r : ℝ := 1 - 2 * η with hr
  have hr0 : 0 < r := by rw [hr]; linarith
  have hr1 : r ≤ 1 := by rw [hr]; linarith
  have hm0 : ∀ y : 𝔼 i, 0 < max r ‖y‖ := fun y => hr0.trans_le (le_max_left _ _)
  have hκm : ∀ y : 𝔼 i, (max r ‖y‖)⁻¹ • y ∈ closedBall (0 : 𝔼 i) 1 := by
    intro y
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg (hm0 y).le,
      inv_mul_le_iff₀ (hm0 y), mul_one]
    exact le_max_right _ _
  set κ : C(𝔼 i, Disk i) := ⟨fun y => ⟨(max r ‖y‖)⁻¹ • y, hκm y⟩, Continuous.subtype_mk
    (((continuous_const.max continuous_norm).inv₀ fun y => (hm0 y).ne').smul continuous_id) _⟩
    with hκ
  have hκS : ∀ y : 𝔼 i, r ≤ ‖y‖ → (κ y : 𝔼 i) ∈ sphere (0 : 𝔼 i) 1 := by
    intro y hy
    change (max r ‖y‖)⁻¹ • y ∈ sphere (0 : 𝔼 i) 1
    rw [max_eq_right hy]
    exact mem_sphere_zero_iff_norm.2
      (norm_smul_inv_norm (𝕜 := ℝ) (norm_pos_iff.1 (hr0.trans_le hy)))
  have hκd : ∀ y : Disk i, dist (κ y) y < δ := by
    intro y
    have hy : ‖(y : 𝔼 i)‖ ≤ 1 := mem_closedBall_zero_iff.1 y.2
    have hmy : max r ‖(y : 𝔼 i)‖ ≤ 1 := max_le hr1 hy
    change dist ((max r ‖(y : 𝔼 i)‖)⁻¹ • (y : 𝔼 i)) (y : 𝔼 i) < δ
    have h2 : (max r ‖(y : 𝔼 i)‖)⁻¹ • (y : 𝔼 i) - y =
        ((max r ‖(y : 𝔼 i)‖)⁻¹ - 1) • (y : 𝔼 i) := by rw [sub_smul, one_smul]
    have h3 : 1 ≤ (max r ‖(y : 𝔼 i)‖)⁻¹ := (one_le_inv₀ (hm0 _)).2 hmy
    have h4 : ((max r ‖(y : 𝔼 i)‖)⁻¹ - 1) * ‖(y : 𝔼 i)‖ ≤ 1 - max r ‖(y : 𝔼 i)‖ := by
      refine (mul_le_mul_of_nonneg_left (le_max_right r _) (sub_nonneg.2 h3)).trans_eq ?_
      rw [sub_mul, inv_mul_cancel₀ (hm0 _).ne', one_mul]
    rw [dist_eq_norm, h2, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 h3)]
    have := le_max_left r ‖(y : 𝔼 i)‖
    linarith
  have hc : Continuous fun y : 𝔼 i => f (κ y) := f.continuous.comp κ.continuous
  obtain ⟨V, hV, hVa, -⟩ := hc.exists_contDiff_approx (⊤ : ℕ∞)
    (continuous_const (y := (ε / 4 : ℝ))) fun _ => by linarith
  set χ : 𝔼 i → ℝ := fun y => 1 - radialStep ((‖y‖ - r) / η) with hχ
  have hχs : ContDiff ℝ ∞ χ := by
    refine contDiff_iff_contDiffAt.2 fun y => ?_
    by_cases hy : ‖y‖ < r
    · refine (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hy] with z hz
      have : radialStep ((‖z‖ - r) / η) = 0 := radialStep_of_le (by
        have : (‖z‖ - r) / η ≤ 0 := div_nonpos_of_nonpos_of_nonneg
          (by linarith [show ‖z‖ < r from hz]) hη0.le
        linarith)
      simp only [hχ, this, sub_zero]
    · have hy0 : y ≠ 0 := by
        rintro rfl
        rw [norm_zero] at hy
        exact hy hr0
      exact contDiffAt_const.sub ((contDiff_radialStep (n := ⊤)).contDiffAt.comp y
        (((contDiffAt_id.norm ℝ hy0).sub contDiffAt_const).div_const η))
  have hχ01 : ∀ y, χ y ∈ Icc (0 : ℝ) 1 := fun y => by
    have := radialStep_mem_Icc ((‖y‖ - r) / η)
    exact ⟨sub_nonneg.2 this.2, sub_le_self _ this.1⟩
  have hχ1 : ∀ y : 𝔼 i, ‖y‖ ≤ r → χ y = 1 := fun y hy => by
    have : radialStep ((‖y‖ - r) / η) = 0 := radialStep_of_le (by
      have : (‖y‖ - r) / η ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hη0.le
      linarith)
    simp only [hχ, this, sub_zero]
  have hχ0 : ∀ y : 𝔼 i, 1 - η ≤ ‖y‖ → χ y = 0 := fun y hy => by
    have : radialStep ((‖y‖ - r) / η) = 1 := radialStep_of_ge (by
      have : 1 ≤ (‖y‖ - r) / η := (one_le_div hη0).2 (by rw [hr]; linarith)
      linarith)
    simp only [hχ, this, sub_self]
  refine ⟨η, fun y => χ y • V y, hη0, lt_of_le_of_lt hη4 (by norm_num), hχs.smul hV,
    fun y hy => by simp only [hχ0 y hy, zero_smul], fun y => ?_⟩
  have h1 : ‖V y - f (κ y)‖ < ε / 4 := by simpa [dist_eq_norm] using hVa y
  have h2 : ‖f (κ y) - f y‖ < ε / 4 := by
    rw [← dist_eq_norm]
    exact hclose (hκd y)
  have h3 : ‖χ y • V y - f (κ y)‖ ≤ ‖V y - f (κ y)‖ := by
    by_cases hy : ‖(y : 𝔼 i)‖ ≤ r
    · rw [hχ1 _ hy, one_smul]
    · have h0 : f (κ y) = 0 := hf _ (hκS _ (le_of_lt (not_le.1 hy)))
      rw [h0, sub_zero, sub_zero, norm_smul, Real.norm_of_nonneg (hχ01 _).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (hχ01 _).2
  have h4 := norm_sub_le_norm_sub_add_norm_sub (χ y • V y) (f (κ y)) (f y)
  linarith

def cellClip (η : ℝ) (y : 𝔼 i) : 𝔼 i :=
  (min 1 (2 * max ‖y‖ (1 - 2 * η) - (1 - 2 * η)) / max ‖y‖ (1 - 2 * η)) • y

theorem continuous_cellClip {η : ℝ} (hη : η < 1 / 2) : Continuous (cellClip (i := i) η) := by
  have h0 : ∀ y : 𝔼 i, max ‖y‖ (1 - 2 * η) ≠ 0 := fun y =>
    (lt_of_lt_of_le (by linarith : (0 : ℝ) < 1 - 2 * η) (le_max_right _ _)).ne'
  have hm : Continuous fun y : 𝔼 i => max ‖y‖ (1 - 2 * η) := continuous_norm.max continuous_const
  exact ((continuous_const.min ((continuous_const.mul hm).sub continuous_const)).div hm h0).smul
    continuous_id

theorem cellClip_of_le {η : ℝ} (hη0 : 0 ≤ η) (hη : η < 1 / 2) {y : 𝔼 i} (hy : ‖y‖ ≤ 1 - 2 * η) :
    cellClip η y = y := by
  have h0 : (1 - 2 * η) ≠ 0 := by
    have : (0 : ℝ) < 1 - 2 * η := by linarith
    exact this.ne'
  have h1 : 2 * (1 - 2 * η) - (1 - 2 * η) = 1 - 2 * η := by ring
  rw [cellClip, max_eq_right hy, h1, min_eq_right (by linarith), div_self h0, one_smul]

theorem norm_cellClip {η : ℝ} (hη : η < 1 / 2) (hη0 : 0 ≤ η) {y : 𝔼 i} (hy : 1 - η ≤ ‖y‖) :
    ‖cellClip η y‖ = 1 := by
  have h0 : (0 : ℝ) < ‖y‖ := lt_of_lt_of_le (by linarith) hy
  have h1 : max ‖y‖ (1 - 2 * η) = ‖y‖ := max_eq_left (by linarith)
  have h2 : min 1 (2 * ‖y‖ - (1 - 2 * η)) = 1 := min_eq_left (by linarith)
  rw [cellClip, h1, h2, one_div, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h0.ne']

theorem cellClip_mem {η : ℝ} (hη : η < 1 / 2) (y : 𝔼 i) :
    ‖cellClip η y‖ ≤ 1 := by
  have ha : (0 : ℝ) < 1 - 2 * η := by linarith
  have hm0 : 0 < max ‖y‖ (1 - 2 * η) := lt_of_lt_of_le ha (le_max_right _ _)
  have h1 : 0 ≤ min 1 (2 * max ‖y‖ (1 - 2 * η) - (1 - 2 * η)) :=
    le_min zero_le_one (by linarith [le_max_right ‖y‖ (1 - 2 * η)])
  rw [cellClip, norm_smul, Real.norm_of_nonneg (div_nonneg h1 hm0.le), div_mul_eq_mul_div,
    div_le_one hm0]
  exact (mul_le_mul (min_le_left _ _) (le_max_left _ _) (norm_nonneg _) zero_le_one).trans_eq
    (one_mul _)

theorem dist_cellClip_le {η : ℝ} (hη0 : 0 ≤ η) (hη : η < 1 / 2) {y : 𝔼 i} (hy : ‖y‖ ≤ 1) :
    dist (cellClip η y) y ≤ 2 * η := by
  rcases le_or_gt ‖y‖ (1 - 2 * η) with h | h
  · rw [cellClip_of_le hη0 hη h, dist_self]
    linarith
  have ha : (0 : ℝ) < 1 - 2 * η := by linarith
  have h0 : (0 : ℝ) < ‖y‖ := ha.trans h
  have h1 : max ‖y‖ (1 - 2 * η) = ‖y‖ := max_eq_left h.le
  set m : ℝ := min 1 (2 * ‖y‖ - (1 - 2 * η)) with hm
  have h2 : ‖y‖ ≤ m := le_min hy (by linarith)
  have h3 : m ≤ 1 := min_le_left _ _
  have h4 : (m / ‖y‖) • y - y = (m / ‖y‖ - 1) • y := by rw [sub_smul, one_smul]
  have h5 : 1 ≤ m / ‖y‖ := (one_le_div h0).2 h2
  rw [cellClip, h1, ← hm, dist_eq_norm, h4, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 h5),
    sub_mul, div_mul_cancel₀ _ h0.ne', one_mul]
  linarith

def cellNormal (i n : ℕ) (hin : i ≤ n) : 𝔼 n →L[ℝ] 𝔼 n :=
  ContinuousLinearMap.id ℝ (𝔼 n) - coordinateInclusion i n ∘L prCoords hin

theorem cellNormal_coordinateInclusion (hin : i ≤ n) (u : 𝔼 i) :
    cellNormal i n hin (coordinateInclusion i n u) = 0 := by
  change coordinateInclusion i n u -
    coordinateInclusion i n (prCoords hin (coordinateInclusion i n u)) = 0
  rw [prCoords_coordinateInclusion, sub_self]

theorem add_cellNormal (hin : i ≤ n) (x : 𝔼 n) :
    coordinateInclusion i n (prCoords hin x) + cellNormal i n hin x = x :=
  add_sub_cancel _ _

theorem norm_cellNormal_le (hin : i ≤ n) (x : 𝔼 n) : ‖cellNormal i n hin x‖ ≤ ‖x‖ := by
  have h : ‖cellNormal i n hin x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_le_sum fun j _ => ?_
    change (x j - (if h : (j : ℕ) < i then x ⟨j, lt_of_lt_of_le h hin⟩ else 0)) ^ 2 ≤ x j ^ 2
    split_ifs with h
    · rw [show (⟨(j : ℕ), lt_of_lt_of_le h hin⟩ : Fin n) = j from rfl, sub_self, zero_pow two_ne_zero]
      exact sq_nonneg _
    · rw [sub_zero]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h

theorem norm_prCoords_le (hin : i ≤ n) (x : 𝔼 n) : ‖prCoords hin x‖ ≤ ‖x‖ := by
  have h : ‖prCoords hin x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    let e : Fin i ↪ Fin n := Fin.castLEEmb hin
    refine le_trans (le_of_eq ?_) (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ (Finset.univ.map e)) fun _ _ _ => sq_nonneg _)
    rw [Finset.sum_map]
    rfl
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h

theorem norm_sq_coordinateInclusion {i n : ℕ} (hin : i ≤ n) (u : 𝔼 i) :
    ‖coordinateInclusion i n u‖ ^ 2 = ‖u‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  let e : Fin i ↪ Fin n := Fin.castLEEmb hin
  have h1 : ∑ j : Fin n, (coordinateInclusion i n u j) ^ 2 =
      ∑ j ∈ Finset.univ.map e, (coordinateInclusion i n u j) ^ 2 := by
    refine (Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_).symm
    have h2 : ¬(j : ℕ) < i := fun h => hj (Finset.mem_map.2 ⟨⟨j, h⟩, Finset.mem_univ _, rfl⟩)
    change (if h : (j : ℕ) < i then u ⟨j, h⟩ else 0) ^ 2 = 0
    rw [dite_eq_right h2, zero_pow two_ne_zero]
  rw [h1, Finset.sum_map]
  refine Finset.sum_congr rfl fun j _ => ?_
  change (if h : (j : ℕ) < i then u ⟨j, h⟩ else 0) ^ 2 = u j ^ 2
  rw [dite_eq_left j.isLt]

def roundCore (i n : ℕ) : Set (𝔼 n) := coordinateInclusion i n '' closedBall 0 1

def roundRim (i n : ℕ) : Set (𝔼 n) := coordinateInclusion i n '' sphere 0 1

structure CellExtension (i n : ℕ) (hin : i ≤ n) (h b : 𝔼 n → 𝔼 n)
    (L : 𝔼 n → 𝔼 n →L[ℝ] 𝔼 n) (A U : Set (𝔼 n)) where
  domain : Set (𝔼 n)
  rimDomain : Set (𝔼 n)
  toFun : 𝔼 n → 𝔼 n
  base : I → 𝔼 n → 𝔼 n
  frame : I → 𝔼 n → 𝔼 n →L[ℝ] 𝔼 n
  isOpen_domain : IsOpen domain
  core_subset : roundCore i n ⊆ domain
  domain_subset : domain ⊆ U
  isOpen_rimDomain : IsOpen rimDomain
  rim_subset : roundRim i n ⊆ rimDomain
  rimDomain_subset : rimDomain ⊆ A ∩ domain
  outer_subset : ∀ x ∈ domain, 1 ≤ ‖prCoords hin x‖ → x ∈ rimDomain
  contDiffOn : ContDiffOn ℝ ∞ toFun domain
  injective_fderiv : ∀ x ∈ domain, Injective (fderiv ℝ toFun x)
  eqOn : EqOn toFun h rimDomain
  continuousOn_base : ContinuousOn (fun w : I × 𝔼 n => base w.1 w.2) (univ ×ˢ domain)
  continuousOn_frame : ContinuousOn (fun w : I × 𝔼 n => frame w.1 w.2) (univ ×ˢ domain)
  injective_frame : ∀ t, ∀ x ∈ domain, Injective (frame t x)
  base_zero : EqOn (base 0) b domain
  base_one : EqOn (base 1) toFun domain
  frame_zero : EqOn (frame 0) L domain
  frame_one : EqOn (frame 1) (fderiv ℝ toFun) domain
  base_rim : ∀ t, EqOn (base t) b rimDomain
  frame_rim : ∀ t, EqOn (frame t) L rimDomain

theorem exists_cellExtension (hi : 1 ≤ i) (hin : i < n) {h b : 𝔼 n → 𝔼 n}
    {L : 𝔼 n → 𝔼 n →L[ℝ] 𝔼 n} {A U : Set (𝔼 n)} (hA : IsOpen A) (hrim : roundRim i n ⊆ A)
    (hU : IsOpen U) (hcore : roundCore i n ⊆ U) (hh : ContDiffOn ℝ ∞ h A)
    (hhi : ∀ x ∈ A, Injective (fderiv ℝ h x)) (hb : ContinuousOn b U) (hL : ContinuousOn L U)
    (hLi : ∀ x ∈ U, Injective (L x)) (hbh : ∀ x ∈ A ∩ U, b x = h x ∧ L x = fderiv ℝ h x) :
    Nonempty (CellExtension i n hin.le h b L A U) := by
  classical
  set ι := coordinateInclusion i n with hι
  set π := prCoords hin.le with hπ
  set N := cellNormal i n hin.le with hN
  have hπι : ∀ u, π (ι u) = u := prCoords_coordinateInclusion hin.le
  have hNι : ∀ u, N (ι u) = 0 := cellNormal_coordinateInclusion hin.le
  have hsplit : ∀ x, ι (π x) + N x = x := add_cellNormal hin.le
  have hcoreU : ∀ y : 𝔼 i, ‖y‖ ≤ 1 → ι y ∈ U := fun y hy =>
    hcore ⟨y, mem_closedBall_zero_iff.2 hy, rfl⟩
  have hrimA : ∀ y : 𝔼 i, ‖y‖ = 1 → ι y ∈ A := fun y hy =>
    hrim ⟨y, mem_sphere_zero_iff_norm.2 hy, rfl⟩
  have hat : ∀ x ∈ A, ContDiffAt ℝ ∞ h x := fun x hx => hh.contDiffAt (hA.mem_nhds hx)
  set Ωi : Set (𝔼 i) := ι ⁻¹' (A ∩ U) with hΩi
  have hΩio : IsOpen Ωi := (hA.inter hU).preimage ι.continuous
  have hSΩi : sphere (0 : 𝔼 i) 1 ⊆ Ωi := fun y hy => by
    have h1 := mem_sphere_zero_iff_norm.1 hy
    exact ⟨hrimA y h1, hcoreU y h1.le⟩
  set F : 𝔼 i → 𝔼 n := fun y => h (ι y) with hF
  have hFs : SmoothFamily (fun _ : Unit => F) Ωi := SmoothFamily.of_contDiffAt fun y hy =>
    (hat _ hy.1).comp y ι.contDiff.contDiffAt
  have hDF : ∀ y ∈ Ωi, ∀ w, fderiv ℝ F y w = fderiv ℝ h (ι y) (ι w) := by
    intro y hy w
    have h1 := fderiv_comp y ((hat _ hy.1).differentiableAt (by simp)) ι.differentiableAt
    change fderiv ℝ (h ∘ ι) y w = _
    rw [h1, ContinuousLinearMap.comp_apply, ι.fderiv]
  have hDhc : ContinuousOn (fderiv ℝ h) A :=
    fun x hx => ((hat x hx).fderiv_right (m := 0) (mod_cast le_top)).continuousAt.continuousWithinAt
  set ψ : C(Sphere i, 𝔼 n →L[ℝ] 𝔼 n) := ⟨fun x => fderiv ℝ h (ι x),
    hDhc.comp_continuous (ι.continuous.comp continuous_subtype_val)
      fun x => (hSΩi x.2).1⟩ with hψ
  have hψi : ∀ x, Injective (ψ x) := fun x => hhi _ (hSΩi x.2).1
  obtain ⟨Y, hY⟩ := exists_germData (fun _ : Unit => F) hSΩi hFs (fun _ => ψ) hin
    (ψ.continuous.comp continuous_snd) (fun _ => hψi) fun _ x w => hDF x (hSΩi x.2) w
  set y₀ := Y () with hy₀
  set Ψ : C(Disk i, 𝔼 n →L[ℝ] 𝔼 n) := ⟨fun y => L (ι y),
    hL.comp_continuous (ι.continuous.comp continuous_subtype_val)
      fun y => hcoreU y (mem_closedBall_zero_iff.1 y.2)⟩ with hΨ
  have hΨi : ∀ y, Injective (Ψ y) := fun y => hLi _ (hcoreU y (mem_closedBall_zero_iff.1 y.2))
  have hy₀ψ : ∀ x, y₀.1.2.1 x = ψ x := (hY ()).2
  obtain ⟨z, hz, Φ, hΦi, hΦ0, hΦ1, hΦS⟩ := exists_transversalDisk_homotopic hi hin le_rfl hin y₀
    Ψ hΨi fun x => by
      rw [hy₀ψ]
      exact (hbh _ (hSΩi x.2)).2
  set hD := z.1.1 with hhD
  set φ : C(Disk i, 𝔼 n →L[ℝ] 𝔼 n) := z.1.2.1 with hφ
  have hφι : ∀ y : Disk i, φ y ∘L ι = hD.deriv y := z.2
  have hzg : ∀ x : Sphere i, hD (sphereToDisk x) = h (ι x) := by
    intro x
    have h1 := congrArg (fun w : TransversalSphere i n n => w.1.1.g x) hz
    change hD (sphereToDisk x) = y₀.1.1.g x at h1
    rw [h1, (hY ()).1]
  have hzψ : ∀ x : Sphere i, φ (sphereToDisk x) = fderiv ℝ h (ι x) := by
    intro x
    have h1 := congrArg (fun w : TransversalSphere i n n => w.1.2.1 x) hz
    change φ (sphereToDisk x) = y₀.1.2.1 x at h1
    rw [h1, hy₀ψ]
    rfl
  obtain ⟨r₀, hr₀0, hr₀1, hr₀⟩ : ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ < 1 / 2 ∧
      ∀ y : 𝔼 i, 1 - r₀ ≤ ‖y‖ → ‖y‖ ≤ 1 + r₀ → y ∈ Ωi := by
    obtain ⟨δ, hδ, hsub⟩ := (isCompact_sphere (0 : 𝔼 i) 1).exists_cthickening_subset_open hΩio hSΩi
    refine ⟨min δ (1 / 4), lt_min hδ (by norm_num),
      (min_le_right _ _).trans_lt (by norm_num), fun y h1 h2 => hsub ?_⟩
    have h3 := min_le_left δ (1 / 4)
    have h4 := min_le_right δ (1 / 4)
    have hy0 : y ≠ 0 := by
      rintro rfl
      rw [norm_zero] at h1
      linarith
    refine mem_cthickening_of_dist_le y (‖y‖⁻¹ • y) δ _
      (mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm (𝕜 := ℝ) hy0)) ?_
    have hn : 0 < ‖y‖ := norm_pos_iff.2 hy0
    have h5 : y - ‖y‖⁻¹ • y = (1 - ‖y‖⁻¹) • y := by rw [sub_smul, one_smul]
    have h6 : ‖y - ‖y‖⁻¹ • y‖ = |‖y‖ - 1| := by
      rw [h5, norm_smul, Real.norm_eq_abs]
      nth_rewrite 2 [← abs_of_pos hn]
      rw [← abs_mul, sub_mul, one_mul, inv_mul_cancel₀ hn.ne']
    rw [dist_eq_norm, h6]
    exact abs_le.2 ⟨by linarith, by linarith⟩
  set β : 𝔼 i → ℝ := fun y => radialStep ((‖y‖ - (1 - r₀)) / (r₀ / 3)) *
    radialStep ((1 + r₀ - ‖y‖) / (r₀ / 3)) with hβ
  have hβ0 : ∀ y : 𝔼 i, ‖y‖ ≤ 1 - r₀ + r₀ / 9 → β y = 0 := fun y hy => by
    have h1 : radialStep ((‖y‖ - (1 - r₀)) / (r₀ / 3)) = 0 := radialStep_of_le (by
      rw [div_le_iff₀ (by positivity)]
      linarith)
    simp only [hβ, h1, zero_mul]
  have hβ0' : ∀ y : 𝔼 i, 1 + r₀ - r₀ / 9 ≤ ‖y‖ → β y = 0 := fun y hy => by
    have h1 : radialStep ((1 + r₀ - ‖y‖) / (r₀ / 3)) = 0 := radialStep_of_le (by
      rw [div_le_iff₀ (by positivity)]
      linarith)
    simp only [hβ, h1, mul_zero]
  have hβ1 : ∀ y : 𝔼 i, ‖y‖ = 1 → β y = 1 := fun y hy => by
    have h1 : radialStep ((‖y‖ - (1 - r₀)) / (r₀ / 3)) = 1 := radialStep_of_ge (by
      rw [le_div_iff₀ (by positivity), hy]
      linarith)
    have h2 : radialStep ((1 + r₀ - ‖y‖) / (r₀ / 3)) = 1 := radialStep_of_ge (by
      rw [le_div_iff₀ (by positivity), hy]
      linarith)
    simp only [hβ, h1, h2, mul_one]
  have hβs : ∀ y : 𝔼 i, y ≠ 0 → ContDiffAt ℝ ∞ β y := fun y hy => by
    have hn : ContDiffAt ℝ ∞ (fun y : 𝔼 i => ‖y‖) y := contDiffAt_id.norm ℝ hy
    exact ((contDiff_radialStep (n := ⊤)).contDiffAt.comp y
      ((hn.sub contDiffAt_const).div_const _)).mul
      ((contDiff_radialStep (n := ⊤)).contDiffAt.comp y
        ((contDiffAt_const.sub hn).div_const _))
  have hβz : ∀ y : 𝔼 i, y ∉ Ωi ∨ y = 0 → β =ᶠ[𝓝 y] 0 := by
    intro y hy
    by_cases h1 : ‖y‖ < 1 - r₀ + r₀ / 9
    · filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds h1] with w hw
      exact hβ0 w (le_of_lt hw)
    have h2 : y ≠ 0 := by
      rintro rfl
      rw [norm_zero] at h1
      exact h1 (by linarith)
    have hy' : y ∉ Ωi := hy.resolve_right h2
    have h3 : 1 + r₀ < ‖y‖ := by
      by_contra h4
      exact hy' (hr₀ y (by linarith [not_lt.1 h1]) (not_lt.1 h4))
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds
      (show 1 + r₀ - r₀ / 9 < ‖y‖ by linarith)] with w hw
    exact hβ0' w (le_of_lt hw)
  set γ : 𝔼 i → 𝔼 n →L[ℝ] 𝔼 n := fun y => β y • (fderiv ℝ h (ι y) ∘L N) with hγ
  have hγs : ContDiff ℝ ∞ γ := by
    refine contDiff_iff_contDiffAt.2 fun y => ?_
    by_cases hy : y ∈ Ωi ∧ y ≠ 0
    · have h1 : ContDiffAt ℝ ∞ (fun y => fderiv ℝ h (ι y)) y :=
        ((hat _ hy.1.1).fderiv_right (m := ∞) (mod_cast le_rfl)).comp y ι.contDiff.contDiffAt
      exact (hβs y hy.2).smul (h1.clm_comp contDiffAt_const)
    · have h1 : y ∉ Ωi ∨ y = 0 := by
        rcases not_and_or.1 hy with h | h
        · exact Or.inl h
        · exact Or.inr (not_not.1 h)
      refine (contDiffAt_const (c := (0 : 𝔼 n →L[ℝ] 𝔼 n))).congr_of_eventuallyEq ?_
      filter_upwards [hβz y h1] with w hw
      ext1 u
      change β w • fderiv ℝ h (ι w) (N u) = 0
      rw [show β w = 0 from hw]
      exact zero_smul ℝ _
  have hγN : ∀ y v, γ y (N v) = γ y v := by
    intro y v
    have h1 : N (N v) = N v := by
      change N v - ι (π (N v)) = N v
      have h2 : π (N v) = 0 := by
        change π (v - ι (π v)) = 0
        rw [map_sub, hπι, sub_self]
      rw [h2, map_zero, sub_zero]
    change β y • fderiv ℝ h (ι y) (N (N v)) = β y • fderiv ℝ h (ι y) (N v)
    rw [h1]
  have : CompactSpace (Disk i) := isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  set v : C(Disk i, 𝔼 n →L[ℝ] 𝔼 n) := ⟨fun y => φ y ∘L N - γ y,
    (φ.continuous.clm_comp continuous_const).sub
      (hγs.continuous.comp continuous_subtype_val)⟩ with hv
  have hvS : ∀ y : Disk i, (y : 𝔼 i) ∈ sphere (0 : 𝔼 i) 1 → v y = 0 := by
    intro y hy
    have h1 := mem_sphere_zero_iff_norm.1 hy
    have h2 : φ y = fderiv ℝ h (ι y) := hzψ ⟨y, hy⟩
    change φ y ∘L N - β y • (fderiv ℝ h (ι y) ∘L N) = 0
    rw [h2, hβ1 _ h1, one_smul, sub_self]
  obtain ⟨ε, hε, hεi⟩ : ∃ ε : ℝ, 0 < ε ∧ ∀ (y : Disk i) (M : 𝔼 n →L[ℝ] 𝔼 n), ‖M‖ < ε →
      Injective ⇑(φ y + M : 𝔼 n →L[ℝ] 𝔼 n) := by
    have h1 : ∀ᶠ M in 𝓝 (0 : 𝔼 n →L[ℝ] 𝔼 n), ∀ y ∈ (univ : Set (Disk i)),
        Injective ⇑(φ y + M : 𝔼 n →L[ℝ] 𝔼 n) := by
      refine isCompact_univ.eventually_forall_of_forall_eventually fun y _ => ?_
      have hc : Continuous fun p : (𝔼 n →L[ℝ] 𝔼 n) × Disk i => φ p.2 + p.1 :=
        (φ.continuous.comp continuous_snd).add continuous_fst
      refine hc.continuousAt.preimage_mem_nhds (ContinuousLinearMap.isOpen_injective.mem_nhds ?_)
      change Injective ⇑(φ y + 0 : 𝔼 n →L[ℝ] 𝔼 n)
      rw [add_zero]
      exact z.1.2.2 y
    obtain ⟨ε, hε, hb'⟩ := Metric.eventually_nhds_iff.1 h1
    exact ⟨ε, hε, fun y M hM => hb' (by rwa [dist_zero_right]) y (mem_univ _)⟩
  obtain ⟨ηw, w, hηw0, hηw1, hws, hwz, hwv⟩ := exists_smooth_vanishing v hvS hε
  set Θ : 𝔼 i → 𝔼 n →L[ℝ] 𝔼 n := fun y => γ y + w y ∘L N with hΘ
  have hΘs : ContDiff ℝ ∞ Θ := hγs.add (hws.clm_comp contDiff_const)
  have hNN : ∀ x, N (N x) = N x := fun x => by
    change N x - ι (π (N x)) = N x
    have h2 : π (N x) = 0 := by
      change π (x - ι (π x)) = 0
      rw [map_sub, hπι, sub_self]
    rw [h2, map_zero, sub_zero]
  have hΘN : ∀ y x, Θ y (N x) = Θ y x := by
    intro y x
    change γ y (N x) + w y (N (N x)) = γ y x + w y (N x)
    rw [hγN, hNN]
  have hΘι : ∀ y u, Θ y (ι u) = 0 := fun y u => by
    rw [← hΘN, hNι, map_zero]
  set G : 𝔼 n → 𝔼 n := fun x => hD.ext (π x) + Θ (π x) x with hG
  have hGs : ContDiff ℝ ∞ G := (hD.contDiff_ext.comp π.contDiff).add
    ((hΘs.comp π.contDiff).clm_apply contDiff_id)
  have hGcore : ∀ y : 𝔼 i, G (ι y) = hD.ext y := fun y => by
    simp only [hG, hπι, hΘι, add_zero]
  set Q : Disk i → 𝔼 n →L[ℝ] 𝔼 n := fun y => hD.deriv y ∘L π + Θ y with hQ
  have hDG : ∀ y : Disk i, fderiv ℝ G (ι y) = Q y := by
    intro y
    have h1 := ((hD.contDiff_ext.differentiable (by simp) (π (ι y))).hasFDerivAt.comp (ι y)
      π.hasFDerivAt)
    have h2 := ((hΘs.differentiable (by simp) (π (ι y))).hasFDerivAt.comp (ι y)
      π.hasFDerivAt).clm_apply (hasFDerivAt_id (ι (y : 𝔼 i)))
    have h3 := h1.add h2
    change fderiv ℝ ((hD.ext ∘ π) + fun x => (Θ ∘ π) x (id x)) (ι y) = _
    rw [h3.fderiv]
    ext1 u
    change fderiv ℝ hD.ext (π (ι y)) (π u) +
      (Θ (π (ι y)) u + fderiv ℝ Θ (π (ι y)) (π u) (ι y)) = hD.deriv y (π u) + Θ y u
    have h4 : fderiv ℝ Θ y (π u) (ι y) = 0 := by
      have h5 : (fun y' => Θ y' (ι y)) = fun _ => 0 := funext fun y' => hΘι y' y
      have h6 := (hΘs.differentiable (by simp) (y : 𝔼 i)).hasFDerivAt.clm_apply
        (hasFDerivAt_const (ι (y : 𝔼 i)) (y : 𝔼 i))
      rw [h5] at h6
      have h7 := DFunLike.congr_fun ((hasFDerivAt_const (0 : 𝔼 n) (y : 𝔼 i)).unique h6) (π u)
      simpa using h7.symm
    rw [hπι, h4, add_zero]
    rfl
  have hQeq : ∀ y : Disk i, Q y = φ y + (w y - v y) ∘L N := by
    intro y
    ext1 u
    have h1 : φ y (ι (π u)) = hD.deriv y (π u) := DFunLike.congr_fun (hφι y) (π u)
    have h2 : φ y u = φ y (ι (π u)) + φ y (N u) := by rw [← map_add, hsplit]
    have h3 : v y (N u) = φ y (N u) - γ y u := by
      change φ y (N (N u)) - γ y (N u) = _
      rw [hNN, hγN]
    change hD.deriv y (π u) + (γ y u + w y (N u)) = φ y u + (w y (N u) - v y (N u))
    rw [h3, h2, h1]
    abel
  have hNn : ‖N‖ ≤ 1 := N.opNorm_le_bound zero_le_one fun x =>
    (norm_cellNormal_le hin.le x).trans_eq (one_mul _).symm
  have hQi : ∀ y, Injective (Q y) := fun y => by
    rw [hQeq]
    refine hεi y _ ?_
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans_lt ?_
    exact (mul_le_of_le_one_right (norm_nonneg _) hNn).trans_lt (hwv y)
  have hQS : ∀ x : Sphere i, Q (sphereToDisk x) = fderiv ℝ h (ι x) := by
    intro x
    have h1 : w x = 0 := hwz _ (by rw [mem_sphere_zero_iff_norm.1 x.2]; linarith)
    have h2 : v (sphereToDisk x) = 0 := hvS _ x.2
    rw [hQeq]
    change φ (sphereToDisk x) + (w x - v (sphereToDisk x)) ∘L N = _
    rw [h1, h2, sub_self, ContinuousLinearMap.zero_comp, add_zero, hzψ]
  have hGS : ∀ x : Sphere i, G (ι x) = h (ι x) ∧ fderiv ℝ G (ι x) = fderiv ℝ h (ι x) := by
    intro x
    refine ⟨?_, (hDG (sphereToDisk x)).trans (hQS x)⟩
    rw [hGcore]
    exact (hD.ext_apply (sphereToDisk x)).trans (hzg x)
  set box : ℝ → Set (𝔼 n) := fun η => {x | |‖π x‖ - 1| ≤ η ∧ ‖N x‖ ≤ η} with hbox
  have hboxK : ∀ (O : Set (𝔼 n)), IsOpen O → roundRim i n ⊆ O →
      ∃ η : ℝ, 0 < η ∧ η < 1 / 4 ∧ box η ⊆ O := by
    intro O hO hKO
    have hK : IsCompact (roundRim i n) := (isCompact_sphere _ _).image ι.continuous
    obtain ⟨δ, hδ, hsub⟩ := hK.exists_cthickening_subset_open hO hKO
    refine ⟨min (δ / 2) (1 / 8), lt_min (by linarith) (by norm_num),
      (min_le_right _ _).trans_lt (by norm_num), fun x hx => hsub ?_⟩
    have h1 := min_le_left (δ / 2) (1 / 8)
    have h2 := min_le_right (δ / 2) (1 / 8)
    have h3 := abs_le.1 hx.1
    have h4 : π x ≠ 0 := by
      intro h
      rw [h, norm_zero] at h3
      linarith [h3.1]
    set u : 𝔼 i := ‖π x‖⁻¹ • π x with hu
    have hu1 : ‖u‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) h4
    refine mem_cthickening_of_dist_le x (ι u) δ _ ⟨u, mem_sphere_zero_iff_norm.2 hu1, rfl⟩ ?_
    have h5 : x - ι u = ι (π x - u) + N x := by
      rw [map_sub]
      conv_lhs => rw [← hsplit x]
      abel
    have h6 : ‖ι (π x - u)‖ = |‖π x‖ - 1| := by
      have hn : 0 < ‖π x‖ := norm_pos_iff.2 h4
      have h7 : π x - u = (‖π x‖ - 1) • u := by
        rw [sub_smul, one_smul, hu, smul_inv_smul₀ hn.ne']
      have h8 : ∀ a : 𝔼 i, ‖ι a‖ = ‖a‖ := by
        intro a
        have h9 := norm_sq_coordinateInclusion hin.le a
        exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h9
      rw [h8, h7, norm_smul, hu1, mul_one, Real.norm_eq_abs]
    rw [dist_eq_norm, h5]
    refine (norm_add_le _ _).trans ?_
    rw [h6]
    linarith [hx.1, hx.2]
  have hboxC : ∀ (O : Set (𝔼 n)), IsOpen O → roundCore i n ⊆ O →
      ∃ η : ℝ, 0 < η ∧ {x : 𝔼 n | ‖π x‖ ≤ 1 + η ∧ ‖N x‖ ≤ η} ⊆ O := by
    intro O hO hKO
    have hK : IsCompact (roundCore i n) := (isCompact_closedBall _ _).image ι.continuous
    obtain ⟨δ, hδ, hsub⟩ := hK.exists_cthickening_subset_open hO hKO
    refine ⟨δ / 2, by linarith, fun x hx => hsub ?_⟩
    set u : 𝔼 i := (max 1 ‖π x‖)⁻¹ • π x with hu
    have hm : 0 < max 1 ‖π x‖ := lt_of_lt_of_le one_pos (le_max_left _ _)
    have hu1 : ‖u‖ ≤ 1 := by
      rw [hu, norm_smul, norm_inv, Real.norm_of_nonneg hm.le, inv_mul_le_iff₀ hm, mul_one]
      exact le_max_right _ _
    refine mem_cthickening_of_dist_le x (ι u) δ _ ⟨u, mem_closedBall_zero_iff.2 hu1, rfl⟩ ?_
    have h5 : x - ι u = ι (π x - u) + N x := by
      rw [map_sub]
      conv_lhs => rw [← hsplit x]
      abel
    have h6 : ‖ι (π x - u)‖ ≤ δ / 2 := by
      have h8 : ∀ a : 𝔼 i, ‖ι a‖ = ‖a‖ := fun a =>
        (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1
          (norm_sq_coordinateInclusion hin.le a)
      rw [h8]
      rcases le_or_gt ‖π x‖ 1 with h | h
      · have h9 : u = π x := by rw [hu, max_eq_left h, inv_one, one_smul]
        rw [h9, sub_self, norm_zero]
        linarith
      have h9 : π x - u = (‖π x‖ - 1) • u := by
        rw [sub_smul, one_smul, hu, max_eq_right h.le,
          smul_inv_smul₀ (lt_trans one_pos h).ne']
      rw [h9, norm_smul, Real.norm_of_nonneg (by linarith)]
      exact (mul_le_of_le_one_right (by linarith) hu1).trans (by linarith [hx.1])
    rw [dist_eq_norm, h5]
    refine (norm_add_le _ _).trans ?_
    linarith [hx.2]
  have hGc : Continuous (fderiv ℝ G) := hGs.continuous_fderiv (by simp)
  set Ω : Set (𝔼 n) := A ∩ fderiv ℝ G ⁻¹' {M | Injective M} with hΩ
  have hΩo : IsOpen Ω := hA.inter (ContinuousLinearMap.isOpen_injective.preimage hGc)
  have hKΩ : roundRim i n ⊆ Ω := by
    rintro _ ⟨u, hu, rfl⟩
    refine ⟨hrim ⟨u, hu, rfl⟩, ?_⟩
    change Injective (fderiv ℝ G (ι u))
    rw [(hGS ⟨u, hu⟩).2]
    exact hhi _ (hrim ⟨u, hu, rfl⟩)
  obtain ⟨η₁, hη₁0, hη₁4, hη₁⟩ := hboxK Ω hΩo hKΩ
  set W₀ : Set (𝔼 n) := {x | 1 - η₁ / 2 < ‖π x‖ ∧ ‖π x‖ < 1 + η₁ / 2 ∧ ‖N x‖ < η₁} ∩ Ω with hW₀
  have hπn : Continuous fun x : 𝔼 n => ‖π x‖ := continuous_norm.comp π.continuous
  have hNc : Continuous fun x : 𝔼 n => ‖N x‖ := continuous_norm.comp N.continuous
  have hW₀o : IsOpen W₀ := ((isOpen_lt continuous_const hπn).inter
    ((isOpen_lt hπn continuous_const).inter (isOpen_lt hNc continuous_const))).inter hΩo
  have hKW₀ : roundRim i n ⊆ W₀ := by
    rintro _ ⟨u, hu, rfl⟩
    have h1 := mem_sphere_zero_iff_norm.1 hu
    refine ⟨?_, hKΩ ⟨u, hu, rfl⟩⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [hπι, h1]
      linarith
    · rw [hπι, h1]
      linarith
    · rw [hNι, norm_zero]
      exact hη₁0
  set χ : 𝔼 i → ℝ := radialCutoff 0 (1 / 2) with hχ
  set ν : 𝔼 n → 𝔼 n := fun x => x - (χ (π x) / ‖π x‖) • ι (π x) with hν
  have hχ0 : ∀ y : 𝔼 i, ‖y‖ ≤ 1 / 6 → χ y = 0 := fun y hy =>
    radialCutoff_eq_zero (by norm_num) (by rw [sub_zero]; linarith)
  have hχ1 : ∀ y : 𝔼 i, 1 / 2 ≤ ‖y‖ → χ y = 1 := fun y hy =>
    radialCutoff_eq_one (by norm_num) (by rwa [sub_zero])
  have hsc : ContDiff ℝ ∞ fun y : 𝔼 i => χ y / ‖y‖ := by
    refine contDiff_iff_contDiffAt.2 fun y => ?_
    by_cases hy : y = 0
    · subst hy
      refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [ball_mem_nhds (0 : 𝔼 i) (show (0 : ℝ) < 1 / 6 by norm_num)] with w hw
      rw [hχ0 w (mem_ball_zero_iff.1 hw).le, zero_div]
    · exact (contDiff_radialCutoff (p := (0 : 𝔼 i)) (by norm_num : (0 : ℝ) < 1 / 2)
        (n := ⊤)).contDiffAt.div (contDiffAt_id.norm ℝ hy) (norm_ne_zero_iff.2 hy)
  have hνs : ContDiff ℝ ∞ ν := contDiff_id.sub
    ((hsc.comp π.contDiff).smul (ι.contDiff.comp π.contDiff))
  have hνn : ∀ x : 𝔼 n, 1 / 2 ≤ ‖π x‖ → x - ν x = ι (‖π x‖⁻¹ • π x) := fun x hx => by
    simp only [hν, sub_sub_cancel, hχ1 _ hx, one_div, map_smul]
  have hνK : ∀ x ∈ roundRim i n, ν x = 0 := by
    rintro _ ⟨u, hu, rfl⟩
    have h1 := mem_sphere_zero_iff_norm.1 hu
    have h2 := hνn (ι u) (by rw [hπι, h1]; norm_num)
    rw [hπι, h1, inv_one, one_smul] at h2
    exact sub_eq_self.1 h2
  have hbig : ∀ x : 𝔼 n, x - ν x ∈ roundRim i n → ‖ν x‖ < 1 / 4 → 3 / 4 ≤ ‖π x‖ ∧ ‖x‖ ≤ 2 := by
    intro x h1 h2
    obtain ⟨u, hu, he⟩ := h1
    have h3 := mem_sphere_zero_iff_norm.1 hu
    have h4 : π x - π (ν x) = u := by rw [← map_sub, ← he, hπι]
    have h5 : ‖π (ν x)‖ < 1 / 4 := (norm_prCoords_le hin.le _).trans_lt h2
    have h6 := norm_sub_norm_le u (π x)
    have h7 : ‖u - π x‖ = ‖π (ν x)‖ := by
      rw [← h4, show π x - π (ν x) - π x = -π (ν x) by abel, norm_neg]
    have h8 : ‖x‖ ≤ ‖x - ν x‖ + ‖ν x‖ := by
      have := norm_add_le (x - ν x) (ν x)
      rwa [sub_add_cancel] at this
    have h9 : ‖x - ν x‖ = 1 := by
      rw [← he, ← h3]
      exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1
        (norm_sq_coordinateInclusion hin.le u)
    exact ⟨by linarith, by linarith⟩
  obtain ⟨Cν, hCν⟩ := (isCompact_closedBall (0 : 𝔼 n) 2).exists_bound_of_continuousOn
    (hνs.continuous_fderiv (by simp)).continuousOn
  have hFfam : ImmersionFamily ⊤ (fun _ : Unit => h) Ω := by
    have h1 : ContDiffOn ℝ ∞ h Ω := hh.mono inter_subset_left
    exact ⟨fun _ => h1, fun _ x hx => hhi x hx.1, h1.continuousOn.comp continuousOn_snd
      fun q hq => hq.2, (hDhc.mono inter_subset_left).comp continuousOn_snd fun q hq => hq.2⟩
  have hGfam : ImmersionFamily ⊤ (fun _ : Unit => G) Ω :=
    ⟨fun _ => hGs.contDiffOn, fun _ x hx => hx.2,
      (hGs.continuous.comp continuous_snd).continuousOn, (hGc.comp continuous_snd).continuousOn⟩
  have heqK : ∀ x ∈ roundRim i n, h x = G x ∧ fderiv ℝ h x = fderiv ℝ G x := by
    rintro _ ⟨u, hu, rfl⟩
    exact ⟨(hGS ⟨u, hu⟩).1.symm, (hGS ⟨u, hu⟩).2.symm⟩
  obtain ⟨H, hH⟩ := exists_pinch hFfam hGfam le_top hΩo hνs (Cν := max Cν 1) (δZ := 1 / 4)
    (lt_max_of_lt_right one_pos) (by norm_num) (Z := roundRim i n) (K := roundRim i n) (W := W₀)
    (U := ∅) ((isCompact_sphere _ _).image ι.continuous) hνK
    (fun x h1 h2 => by
      have h3 := (hbig x h1 h2).1
      filter_upwards [(isOpen_lt continuous_const hπn).mem_nhds
        (show 1 / 2 < ‖π x‖ by linarith)] with w hw
      rw [hνn w (le_of_lt hw)]
      exact ⟨_, mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm (𝕜 := ℝ) (norm_pos_iff.1
        (lt_trans (by norm_num) hw))), rfl⟩)
    (fun x h1 h2 => (hCν x (mem_closedBall_zero_iff.2 (hbig x h1 h2).2)).trans (le_max_left _ _))
    hKΩ hW₀o hKW₀ isOpen_empty (fun _ => eqOn_empty _ _)
    (fun x _ h1 => by
      rw [Set.sdiff_self] at h1
      change x ∈ closure (∅ : Set (𝔼 n)) at h1
      rw [closure_empty] at h1
      exact h1.elim)
    (fun _ x hx => (heqK x hx).1) (fun _ x hx => (heqK x hx).2)
  set Pn : 𝔼 n → 𝔼 n := H 1 () with hPn
  obtain ⟨O, hO, hKO, -, hOΩ, hOh⟩ := hH.near
  obtain ⟨η₂', hη₂'0, -, hη₂'⟩ := hboxK O hO hKO
  set η₂ : ℝ := min η₂' (η₁ / 4) with hη₂
  have hη₂0 : 0 < η₂ := lt_min hη₂'0 (by linarith)
  have hη₂1 : η₂ ≤ η₁ / 4 := min_le_right _ _
  have hbox₂ : box η₂ ⊆ O := fun x hx =>
    hη₂' ⟨hx.1.trans (min_le_left _ _), hx.2.trans (min_le_left _ _)⟩
  set g : 𝔼 n → 𝔼 n := fun x =>
    if ‖π x‖ < 1 - 3 * η₁ / 4 then G x else if ‖π x‖ < 1 then Pn x else h x with hg
  have hPnG : ∀ t : I, ∀ x : 𝔼 n, x ∈ Ω → x ∉ W₀ →
      H t () x = G x ∧ fderiv ℝ (H t ()) x = fderiv ℝ G x := fun t x hx hx' =>
    hH.outside t () x ⟨hx, hx'⟩
  have hmid : ∀ x : 𝔼 n, ‖N x‖ < η₂ → 1 - η₁ ≤ ‖π x‖ → ‖π x‖ ≤ 1 → x ∈ Ω := by
    intro x h1 h2 h3
    refine hη₁ ⟨abs_le.2 ⟨by linarith, by linarith⟩, by linarith⟩
  have hgG : ∀ x : 𝔼 n, ‖N x‖ < η₂ → ‖π x‖ < 1 - η₁ / 2 → g x = G x := by
    intro x h1 h2
    change (if ‖π x‖ < 1 - 3 * η₁ / 4 then G x else if ‖π x‖ < 1 then Pn x else h x) = G x
    split_ifs with h3 h4
    · rfl
    · have h5 := not_lt.1 h3
      exact (hPnG 1 x (hmid x h1 (by linarith) h4.le) fun h => by
        have := h.1.1
        linarith).1
    · exact absurd (show ‖π x‖ < 1 by linarith) h4
  have hgP : ∀ x : 𝔼 n, ‖N x‖ < η₂ → 1 - η₁ < ‖π x‖ → ‖π x‖ < 1 → g x = Pn x := by
    intro x h1 h2 h3
    change (if ‖π x‖ < 1 - 3 * η₁ / 4 then G x else if ‖π x‖ < 1 then Pn x else h x) = Pn x
    split_ifs with h4
    · exact (hPnG 1 x (hmid x h1 h2.le h3.le) fun h => by
        have := h.1.1
        linarith).1.symm
    · rfl
  have hgh : ∀ x : 𝔼 n, ‖N x‖ < η₂ → 1 - η₂ < ‖π x‖ → g x = h x := by
    intro x h1 h2
    change (if ‖π x‖ < 1 - 3 * η₁ / 4 then G x else if ‖π x‖ < 1 then Pn x else h x) = h x
    rw [ite_eq_right (not_lt.2 (by linarith))]
    split_ifs with h3
    · exact hOh () (hbox₂ ⟨abs_le.2 ⟨by linarith, by linarith⟩, h1.le⟩)
    · rfl
  obtain ⟨ηU, hηU0, hηU⟩ := hboxC (U ∩ {x | Injective (fderiv ℝ G x)})
    (hU.inter (ContinuousLinearMap.isOpen_injective.preimage hGc)) (by
      rintro _ ⟨u, hu, rfl⟩
      have h1 := mem_closedBall_zero_iff.1 hu
      refine ⟨hcoreU u h1, ?_⟩
      change Injective (fderiv ℝ G (ι u))
      rw [hDG ⟨u, hu⟩]
      exact hQi _)
  set η₄ : ℝ := min η₂ ηU with hη₄
  have hη₄0 : 0 < η₄ := lt_min hη₂0 hηU0
  have hη₄2 : η₄ ≤ η₂ := min_le_left _ _
  have hη₄U : η₄ ≤ ηU := min_le_right _ _
  set T : ℝ → Set (𝔼 n) := fun η => {x | ‖π x‖ < 1 + η ∧ ‖N x‖ < η} with hT
  have hTo : ∀ η, IsOpen (T η) := fun η =>
    (isOpen_lt hπn continuous_const).inter (isOpen_lt hNc continuous_const)
  have hTU : T η₄ ⊆ U := fun x hx =>
    (hηU ⟨by linarith [hx.1], by linarith [hx.2]⟩).1
  have hrimT : ∀ x ∈ T η₄, 1 - η₄ < ‖π x‖ → x ∈ A := by
    intro x hx h1
    rcases le_or_gt ‖π x‖ 1 with h | h
    · exact (hmid x (hx.2.trans_le hη₄2) (by linarith) h).1
    · exact (hη₁ ⟨abs_le.2 ⟨by linarith, by linarith [hx.1]⟩, by linarith [hx.2]⟩).1
  have hsm : ∀ x ∈ T η₄, ContDiffAt ℝ ∞ g x ∧ Injective (fderiv ℝ g x) := by
    intro x hx
    have hN2 : ∀ᶠ w in 𝓝 x, ‖N w‖ < η₂ :=
      (isOpen_lt hNc continuous_const).mem_nhds (hx.2.trans_le hη₄2)
    rcases lt_or_ge ‖π x‖ (1 - η₁ / 2) with h1 | h1
    · have he : g =ᶠ[𝓝 x] G := by
        filter_upwards [hN2, (isOpen_lt hπn continuous_const).mem_nhds h1] with w hw1 hw2
        exact hgG w hw1 hw2
      refine ⟨hGs.contDiffAt.congr_of_eventuallyEq he, ?_⟩
      rw [he.fderiv_eq]
      exact (hηU ⟨by linarith [hx.1], by linarith [hx.2]⟩).2
    rcases lt_or_ge ‖π x‖ (1 - η₄ / 2) with h2 | h2
    · have h3 : 1 - η₁ < ‖π x‖ := by linarith
      have h4 : ‖π x‖ < 1 := by linarith
      have hxΩ : x ∈ Ω := hmid x (hx.2.trans_le hη₄2) h3.le h4.le
      have he : g =ᶠ[𝓝 x] Pn := by
        filter_upwards [hN2, (isOpen_lt continuous_const hπn).mem_nhds h3,
          (isOpen_lt hπn continuous_const).mem_nhds h4] with w hw1 hw2 hw3
        exact hgP w hw1 hw2 hw3
      refine ⟨((hH.family.contDiffOn (1, ())).contDiffAt (hΩo.mem_nhds hxΩ)).congr_of_eventuallyEq
        he, ?_⟩
      rw [he.fderiv_eq]
      exact hH.family.injective_fderiv (1, ()) x hxΩ
    · have h3 : 1 - η₄ < ‖π x‖ := by linarith
      have hxA : x ∈ A := hrimT x hx h3
      have he : g =ᶠ[𝓝 x] h := by
        filter_upwards [hN2, (isOpen_lt continuous_const hπn).mem_nhds
          (show 1 - η₂ < ‖π x‖ by linarith)] with w hw1 hw2
        exact hgh w hw1 hw2
      refine ⟨(hat x hxA).congr_of_eventuallyEq he, ?_⟩
      rw [he.fderiv_eq]
      exact hhi x hxA
  have hgs : ContDiffOn ℝ ∞ g (T η₄) := fun x hx => (hsm x hx).1.contDiffWithinAt
  have hDgc : ContinuousOn (fderiv ℝ g) (T η₄) :=
    hgs.continuousOn_fderiv_of_isOpen (hTo _) (by exact_mod_cast le_top)
  have hcoreT : ∀ y : 𝔼 i, ‖y‖ ≤ 1 → ι y ∈ T η₄ := fun y hy =>
    ⟨by rw [hπι]; linarith, by rw [hNι, norm_zero]; exact hη₄0⟩
  have hgrim : ∀ x ∈ T η₄, 1 - η₄ < ‖π x‖ → g x = h x ∧ fderiv ℝ g x = fderiv ℝ h x := by
    intro x hx h1
    have he : g =ᶠ[𝓝 x] h := by
      filter_upwards [(isOpen_lt hNc continuous_const).mem_nhds (hx.2.trans_le hη₄2),
        (isOpen_lt continuous_const hπn).mem_nhds (show 1 - η₂ < ‖π x‖ by linarith)]
        with w hw1 hw2
      exact hgh w hw1 hw2
    exact ⟨he.eq_of_nhds, he.fderiv_eq⟩
  have hLg : ∀ x ∈ T η₄, 1 - η₄ < ‖π x‖ → L x = fderiv ℝ g x := fun x hx h1 => by
    rw [(hgrim x hx h1).2]
    exact (hbh x ⟨hrimT x hx h1, hTU hx⟩).2
  have hE : ∀ (c : C(Disk i, 𝔼 n →L[ℝ] 𝔼 n)) (d : C(Disk i, 𝔼 n →L[ℝ] 𝔼 n))
      (M : C(I × Disk i, 𝔼 n →L[ℝ] 𝔼 n)) (h0 : ∀ y, M (0, y) = c y) (h1 : ∀ y, M (1, y) = d y)
      (hi' : ∀ w, Injective (M w))
      (hS : ∀ s (y : Disk i), (y : 𝔼 i) ∈ sphere (0 : 𝔼 i) 1 → M (s, y) = Ψ y)
      (c' d' : ExtendedFrame Ψ), c'.1 = c → d'.1 = d → Joined c' d' := by
    intro c d M h0 h1 hi' hS c' d' hc hd
    have hsl : ∀ s : I, Continuous fun y : Disk i => M (s, y) := fun s =>
      M.continuous.comp (Continuous.prodMk_right s)
    let E : I → ExtendedFrame Ψ := fun s =>
      ⟨⟨fun y => M (s, y), hsl s⟩, fun y => hi' _, fun y hy => hS s y hy⟩
    have hEc : Continuous E := (ContinuousMap.continuous_of_continuous_uncurry
      (fun s => (⟨fun y => M (s, y), hsl s⟩ : C(Disk i, 𝔼 n →L[ℝ] 𝔼 n)))
        M.continuous).subtype_mk _
    refine ⟨⟨⟨E, hEc⟩, Subtype.ext (ContinuousMap.ext fun y => ?_),
      Subtype.ext (ContinuousMap.ext fun y => ?_)⟩⟩
    · change M (0, y) = c'.1 y
      rw [h0, hc]
    · change M (1, y) = d'.1 y
      rw [h1, hd]
  have hΨS : ∀ y : Disk i, (y : 𝔼 i) ∈ sphere (0 : 𝔼 i) 1 → Ψ y = fderiv ℝ h (ι y) := by
    intro y hy
    have h1 := mem_sphere_zero_iff_norm.1 hy
    exact (hbh _ ⟨hrimA _ h1, hcoreU _ h1.le⟩).2
  have hφS : ∀ y : Disk i, (y : 𝔼 i) ∈ sphere (0 : 𝔼 i) 1 → φ y = Ψ y := fun y hy => by
    rw [hΨS y hy]
    exact hzψ ⟨y, hy⟩
  have hQc : Continuous Q := by
    have h1 : Q = fun y : Disk i => fderiv ℝ G (ι y) := funext fun y => (hDG y).symm
    rw [h1]
    exact hGc.comp (ι.continuous.comp continuous_subtype_val)
  set Qm : C(Disk i, 𝔼 n →L[ℝ] 𝔼 n) := ⟨Q, hQc⟩ with hQm
  have hQΨ : ∀ y : Disk i, (y : 𝔼 i) ∈ sphere (0 : 𝔼 i) 1 → Q y = Ψ y := fun y hy => by
    rw [hΨS y hy]
    exact hQS ⟨y, hy⟩
  set R : Disk i → 𝔼 n →L[ℝ] 𝔼 n := fun y => fderiv ℝ g (ι y) with hR
  have hRc : Continuous R := hDgc.comp_continuous (ι.continuous.comp continuous_subtype_val)
    fun y => hcoreT _ (mem_closedBall_zero_iff.1 y.2)
  set Rm : C(Disk i, 𝔼 n →L[ℝ] 𝔼 n) := ⟨R, hRc⟩ with hRm
  have hRΨ : ∀ y : Disk i, (y : 𝔼 i) ∈ sphere (0 : 𝔼 i) 1 → R y = Ψ y := by
    intro y hy
    have h1 := mem_sphere_zero_iff_norm.1 hy
    have h2 := hcoreT y h1.le
    rw [hΨS y hy]
    exact (hgrim _ h2 (by rw [hπι, h1]; linarith)).2
  let e₀ : ExtendedFrame Ψ := ⟨Ψ, hΨi, fun _ _ => rfl⟩
  let e₁ : ExtendedFrame Ψ := ⟨φ, z.1.2.2, hφS⟩
  let e₂ : ExtendedFrame Ψ := ⟨Qm, hQi, hQΨ⟩
  let e₃ : ExtendedFrame Ψ := ⟨Rm, fun y => (hsm _ (hcoreT _
    (mem_closedBall_zero_iff.1 y.2))).2, hRΨ⟩
  have j1 : Joined e₀ e₁ := by
    refine hE Ψ φ (Φ.comp ⟨fun w => (unitInterval.symm w.1, w.2),
      (unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_snd⟩)
      (fun y => ?_) (fun y => ?_) (fun w => hΦi _) (fun s y hy => ?_) e₀ e₁ rfl rfl
    · change Φ (unitInterval.symm 0, y) = Ψ y
      rw [unitInterval.symm_zero, hΦ1]
    · change Φ (unitInterval.symm 1, y) = φ y
      rw [unitInterval.symm_one, hΦ0]
    · change Φ (unitInterval.symm s, y) = Ψ y
      exact (hΦS (unitInterval.symm s) ⟨y, hy⟩).trans
        ((hy₀ψ ⟨y, hy⟩).trans (hΨS y hy).symm)
  have j2 : Joined e₁ e₂ := by
    have hc : Continuous fun q : I × Disk i => φ q.2 + (q.1 : ℝ) • ((w q.2 - v q.2) ∘L N) := by
      refine (φ.continuous.comp continuous_snd).add
        ((continuous_subtype_val.comp continuous_fst).smul ?_)
      exact ((hws.continuous.comp (continuous_subtype_val.comp continuous_snd)).sub
        (v.continuous.comp continuous_snd)).clm_comp continuous_const
    refine hE φ Qm ⟨_, hc⟩ (fun y => ?_) (fun y => ?_) (fun q => ?_) (fun s y hy => ?_)
      e₁ e₂ rfl rfl
    · change φ y + ((0 : I) : ℝ) • ((w y - v y) ∘L N) = φ y
      rw [Set.Icc.coe_zero]
      module
    · change φ y + ((1 : I) : ℝ) • ((w y - v y) ∘L N) = Q y
      rw [Set.Icc.coe_one, one_smul, hQeq]
    · refine hεi q.2 _ ?_
      rw [norm_smul, Real.norm_of_nonneg q.1.2.1]
      refine (mul_le_of_le_one_left (norm_nonneg _) q.1.2.2).trans_lt ?_
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans_lt ?_
      exact (mul_le_of_le_one_right (norm_nonneg _) hNn).trans_lt (hwv q.2)
    · have h1 : w y = 0 := hwz _ (by rw [mem_sphere_zero_iff_norm.1 hy]; linarith)
      change φ y + (s : ℝ) • ((w y - v y) ∘L N) = Ψ y
      rw [h1, hvS y hy, sub_self, ContinuousLinearMap.zero_comp, hφS y hy]
      module
  have j3 : Joined e₂ e₃ := by
    set M : I × Disk i → 𝔼 n →L[ℝ] 𝔼 n := fun w =>
      if ‖(w.2 : 𝔼 i)‖ < 1 - 3 * η₁ / 4 then Q w.2 else fderiv ℝ (H w.1 ()) (ι w.2) with hM
    have hιΩ : ∀ y : Disk i, 1 - η₁ ≤ ‖(y : 𝔼 i)‖ → ι y ∈ Ω := fun y hy =>
      hmid _ (by rw [hNι, norm_zero]; exact hη₂0) (by rwa [hπι])
        (by rw [hπι]; exact mem_closedBall_zero_iff.1 y.2)
    have hMQ : ∀ (s : I) (y : Disk i), ‖(y : 𝔼 i)‖ < 1 - η₁ / 2 → M (s, y) = Q y := by
      intro s y hy
      change (if ‖(y : 𝔼 i)‖ < 1 - 3 * η₁ / 4 then Q y else fderiv ℝ (H s ()) (ι y)) = Q y
      split_ifs with h1
      · rfl
      have h2 := not_lt.1 h1
      rw [(hPnG s _ (hιΩ y (by linarith)) fun h => by
        have := h.1.1
        rw [hπι] at this
        linarith).2, hDG]
    have hMH : ∀ (s : I) (y : Disk i), 1 - η₁ < ‖(y : 𝔼 i)‖ →
        M (s, y) = fderiv ℝ (H s ()) (ι y) := by
      intro s y hy
      change (if ‖(y : 𝔼 i)‖ < 1 - 3 * η₁ / 4 then Q y else fderiv ℝ (H s ()) (ι y)) = _
      split_ifs with h1
      · rw [(hPnG s _ (hιΩ y hy.le) fun h => by
          have := h.1.1
          rw [hπι] at this
          linarith).2, hDG]
      · rfl
    have hyn : Continuous fun w : I × Disk i => ‖(w.2 : 𝔼 i)‖ :=
      continuous_norm.comp (continuous_subtype_val.comp continuous_snd)
    have hMc : Continuous M := by
      refine continuous_iff_continuousAt.2 fun w => ?_
      rcases lt_or_ge ‖(w.2 : 𝔼 i)‖ (1 - η₁ / 2) with h1 | h1
      · refine (hQc.comp continuous_snd).continuousAt.congr ?_
        filter_upwards [(isOpen_lt hyn continuous_const).mem_nhds h1] with q hq
        exact (hMQ q.1 q.2 hq).symm
      · have h2 : 1 - η₁ < ‖(w.2 : 𝔼 i)‖ := by linarith
        have hc : ContinuousOn (fun q : I × Disk i => fderiv ℝ (H q.1 ()) (ι q.2))
            {q | 1 - η₁ < ‖(q.2 : 𝔼 i)‖} :=
          hH.family.continuousOn_fderiv.comp
            (f := fun q : I × Disk i => ((q.1, ()), ι q.2)) (Continuous.continuousOn (by fun_prop))
            fun q hq => ⟨mem_univ _, hιΩ q.2 (le_of_lt hq)⟩
        have ho : IsOpen {q : I × Disk i | 1 - η₁ < ‖(q.2 : 𝔼 i)‖} := isOpen_lt continuous_const hyn
        refine (hc.continuousAt (ho.mem_nhds h2)).congr ?_
        filter_upwards [ho.mem_nhds h2] with q hq
        exact (hMH q.1 q.2 hq).symm
    refine hE Qm Rm ⟨M, hMc⟩ (fun y => ?_) (fun y => ?_) (fun q => ?_) (fun s y hy => ?_)
      e₂ e₃ rfl rfl
    · change M (0, y) = Q y
      by_cases h1 : ‖(y : 𝔼 i)‖ < 1 - η₁ / 2
      · exact hMQ 0 y h1
      rw [hMH 0 y (by linarith [not_lt.1 h1]), hH.zero (), hDG]
    · change M (1, y) = fderiv ℝ g (ι y)
      have hy1 : ‖(y : 𝔼 i)‖ ≤ 1 := mem_closedBall_zero_iff.1 y.2
      have hN0 : ∀ᶠ x in 𝓝 (ι (y : 𝔼 i)), ‖N x‖ < η₂ :=
        (isOpen_lt hNc continuous_const).mem_nhds (by
          change ‖N (ι y)‖ < η₂
          rw [hNι, norm_zero]
          exact hη₂0)
      by_cases h1 : ‖(y : 𝔼 i)‖ < 1 - η₁ / 2
      · rw [hMQ 1 y h1, ← hDG]
        refine (Filter.EventuallyEq.fderiv_eq ?_).symm
        filter_upwards [hN0, (isOpen_lt hπn continuous_const).mem_nhds (show ‖π (ι (y : 𝔼 i))‖ <
          1 - η₁ / 2 by rwa [hπι])] with x h2 h3
        exact hgG x h2 h3
      have h1' := not_lt.1 h1
      rw [hMH 1 y (by linarith)]
      rcases lt_or_ge ‖(y : 𝔼 i)‖ (1 - η₄ / 2) with h2 | h2
      · refine (Filter.EventuallyEq.fderiv_eq ?_).symm
        filter_upwards [hN0, (isOpen_lt continuous_const hπn).mem_nhds (show 1 - η₁ <
          ‖π (ι (y : 𝔼 i))‖ by rw [hπι]; linarith), (isOpen_lt hπn continuous_const).mem_nhds
          (show ‖π (ι (y : 𝔼 i))‖ < 1 by rw [hπι]; linarith)] with x h3 h4 h5
        exact hgP x h3 h4 h5
      · have hyO : ι (y : 𝔼 i) ∈ O := hbox₂ ⟨by
          rw [hπι]
          exact abs_le.2 ⟨by linarith, by linarith⟩, by rw [hNι, norm_zero]; exact hη₂0.le⟩
        have h3 : Pn =ᶠ[𝓝 (ι (y : 𝔼 i))] h :=
          Filter.eventually_of_mem (hO.mem_nhds hyO) (hOh ())
        change fderiv ℝ Pn (ι y) = _
        rw [h3.fderiv_eq, (hgrim _ (hcoreT _ hy1) (by rw [hπι]; linarith)).2]
    · change Injective (M q)
      change Injective ⇑(if ‖(q.2 : 𝔼 i)‖ < 1 - 3 * η₁ / 4 then Q q.2
        else fderiv ℝ (H q.1 ()) (ι q.2))
      split_ifs with h1
      · exact hQi _
      · exact hH.family.injective_fderiv (q.1, ()) _ (hιΩ q.2 (by linarith [not_lt.1 h1]))
    · have h1 := mem_sphere_zero_iff_norm.1 hy
      have hyK : ι (y : 𝔼 i) ∈ roundRim i n := ⟨y, hy, rfl⟩
      change M (s, y) = Ψ y
      rw [hMH s y (by rw [h1]; linarith), hΨS y hy,
        (hH.agree s () (ι y) (hKΩ hyK) (heqK _ hyK).1.symm (heqK _ hyK).2.symm).2,
        ← (heqK _ hyK).2]
  obtain ⟨Γ⟩ := j1.trans (j2.trans j3)
  set η₅ : ℝ := η₄ / 4 with hη₅
  have hη₅0 : 0 < η₅ := by positivity
  have hη₅h : η₅ < 1 / 2 := by
    have : η₄ < 1 := by
      have := hη₄2
      linarith
    rw [hη₅]
    linarith
  set cl : 𝔼 n → Disk i := fun x => ⟨cellClip η₅ (π x),
    mem_closedBall_zero_iff.2 (cellClip_mem hη₅h _)⟩ with hcl
  have hclc : Continuous cl :=
    ((continuous_cellClip hη₅h).comp π.continuous).subtype_mk _
  have hιcl : ∀ x, ι (cl x) ∈ U := fun x => hcoreU _ (mem_closedBall_zero_iff.1 (cl x).2)
  have hLu : ∀ x ∈ U, IsUnit (L x) := fun x hx => ContinuousLinearMap.isUnit_iff_bijective.2
    ⟨hLi x hx, (LinearMap.injective_iff_surjective (f := (L x : 𝔼 n →ₗ[ℝ] 𝔼 n))).1 (hLi x hx)⟩
  set Li : 𝔼 n → 𝔼 n →L[ℝ] 𝔼 n := fun x => Ring.inverse (L (ι (cl x))) with hLid
  have hLic : Continuous Li := by
    refine continuous_iff_continuousAt.2 fun x => ?_
    obtain ⟨u, hu⟩ := hLu _ (hιcl x)
    have h1 := NormedRing.inverse_continuousAt u
    rw [hu] at h1
    have h2 : ContinuousAt (fun x => L (ι (cl x))) x :=
      (hL.comp_continuous (ι.continuous.comp (continuous_subtype_val.comp hclc)) hιcl).continuousAt
    exact h1.comp_of_eq h2 rfl
  have hLinv : ∀ x u, L (ι (cl x)) (Li x u) = u := fun x u =>
    DFunLike.congr_fun (Ring.mul_inverse_cancel _ (hLu _ (hιcl x))) u
  have hLinv' : ∀ x u, Li x (L (ι (cl x)) u) = u := fun x u =>
    DFunLike.congr_fun (Ring.inverse_mul_cancel _ (hLu _ (hιcl x))) u
  set Lt : I → 𝔼 n → 𝔼 n →L[ℝ] 𝔼 n := fun t x => (Γ t).1 (cl x) ∘L Li x ∘L L x with hLt
  have hLt0 : ∀ x, Lt 0 x = L x := by
    intro x
    ext1 u
    change (Γ 0).1 (cl x) (Li x (L x u)) = L x u
    rw [Γ.source]
    exact hLinv x _
  have hLtS : ∀ t x, 1 - η₅ ≤ ‖π x‖ → Lt t x = L x := by
    intro t x hx
    have h1 : (cl x : 𝔼 i) ∈ sphere (0 : 𝔼 i) 1 :=
      mem_sphere_zero_iff_norm.2 (norm_cellClip hη₅h hη₅0.le hx)
    have h2 : (Γ t).1 (cl x) = L (ι (cl x)) := (Γ t).2.2 (cl x) h1
    ext1 u
    change (Γ t).1 (cl x) (Li x (L x u)) = L x u
    rw [h2]
    exact hLinv x _
  set Λ : 𝔼 n → 𝔼 n →L[ℝ] 𝔼 n := Lt 1 with hΛ
  have hΛv : ∀ x, Λ x = fderiv ℝ g (ι (cl x)) ∘L Li x ∘L L x := by
    intro x
    change (Γ 1).1 (cl x) ∘L Li x ∘L L x = _
    rw [Γ.target]
    rfl
  have hLtc : ContinuousOn (fun w : I × 𝔼 n => Lt w.1 w.2) (univ ×ˢ U) := by
    have h1 : Continuous fun w : I × 𝔼 n => (Γ w.1).1 (cl w.2) :=
      (continuous_subtype_val.comp (Γ.continuous.comp continuous_fst)).eval
        (hclc.comp continuous_snd)
    exact h1.continuousOn.clm_comp ((hLic.comp continuous_snd).continuousOn.clm_comp
      (hL.comp continuousOn_snd fun w hw => hw.2))
  have hΛc : ContinuousOn Λ U :=
    hLtc.comp (f := fun x : 𝔼 n => ((1 : I), x)) (by fun_prop) fun x hx => ⟨mem_univ _, hx⟩
  have hΛi : ∀ x ∈ U, Injective (Λ x) := by
    intro x hx a b' hab
    have h1 := (Γ 1).2.1 (cl x) hab
    have h2 := congrArg (L (ι (cl x))) h1
    change L (ι (cl x)) (Li x (L x a)) = L (ι (cl x)) (Li x (L x b')) at h2
    rw [hLinv, hLinv] at h2
    exact hLi x hx h2
  have hδ0 : ∀ y : 𝔼 i, ‖y‖ ≤ 1 → Λ (ι y) = fderiv ℝ g (ι y) := by
    intro y hy
    rcases le_or_gt ‖y‖ (1 - 2 * η₅) with h1 | h1
    · have h2 : (cl (ι y) : 𝔼 i) = y := by
        change cellClip η₅ (π (ι y)) = y
        rw [hπι, cellClip_of_le hη₅0.le hη₅h h1]
      rw [hΛv, h2]
      have h3 : Li (ι y) ∘L L (ι y) = ContinuousLinearMap.id ℝ (𝔼 n) := by
        ext1 u
        change Li (ι y) (L (ι y) u) = u
        have h4 := hLinv' (ι y) u
        rwa [h2] at h4
      rw [h3, ContinuousLinearMap.comp_id]
    · have h2 : 1 - η₄ < ‖π (ι y)‖ := by
        rw [hπι]
        rw [hη₅] at h1
        linarith
      have h3 : 1 - η₄ < ‖π (ι (cl (ι y)))‖ := by
        rw [hπι]
        have h4 := dist_cellClip_le hη₅0.le hη₅h hy
        have h5 := norm_sub_norm_le y (cellClip η₅ y)
        rw [← dist_eq_norm, dist_comm] at h5
        change 1 - η₄ < ‖cellClip η₅ (π (ι y))‖
        rw [hπι]
        rw [hη₅] at h1 h4 h5 ⊢
        linarith
      have h6 := hLg _ (hcoreT _ (mem_closedBall_zero_iff.1 (cl (ι y)).2)) h3
      rw [hΛv, ← h6]
      have h7 : L (ι (cl (ι y))) ∘L Li (ι y) ∘L L (ι y) = L (ι y) := by
        ext1 u
        exact hLinv (ι y) _
      rw [h7]
      exact hLg _ (hcoreT y hy) h2
  have hΛrim : ∀ x ∈ T η₄, 1 - 2 * η₅ < ‖π x‖ → Λ x = fderiv ℝ g x := by
    intro x hx h1
    have h2 : 1 - η₄ < ‖π x‖ := by
      rw [hη₅] at h1
      linarith
    have h3 : 1 - η₄ < ‖π (ι (cl x))‖ := by
      rw [hπι]
      change 1 - η₄ < ‖cellClip η₅ (π x)‖
      rcases le_or_gt (1 - η₅) ‖π x‖ with h4 | h4
      · rw [norm_cellClip hη₅h hη₅0.le h4]
        linarith
      have h5 := dist_cellClip_le hη₅0.le hη₅h (y := π x) (by linarith)
      have h6 := norm_sub_norm_le (π x) (cellClip η₅ (π x))
      rw [← dist_eq_norm, dist_comm] at h6
      rw [hη₅] at h1 h5 h6 ⊢
      linarith
    have h7 := hLg _ (hcoreT _ (mem_closedBall_zero_iff.1 (cl x).2)) h3
    rw [hΛv, ← h7]
    have h8 : L (ι (cl x)) ∘L Li x ∘L L x = L x := by
      ext1 u
      exact hLinv x _
    rw [h8]
    exact hLg x hx h2
  obtain ⟨η₇, hη₇0, hη₇⟩ := hboxC (interior {x | x ∈ T η₄ ∧ x ∈ U ∧ ∀ s : I,
      Injective ⇑((1 - (s : ℝ)) • Λ x + (s : ℝ) • fderiv ℝ g x : 𝔼 n →L[ℝ] 𝔼 n)})
    isOpen_interior (by
      rintro _ ⟨y, hy, rfl⟩
      have hy1 := mem_closedBall_zero_iff.1 hy
      rw [mem_interior_iff_mem_nhds]
      have hyT := hcoreT y hy1
      have hyU := hTU hyT
      have h1 : ∀ᶠ x in 𝓝 (ι y), ∀ s ∈ (univ : Set I),
          Injective ⇑((1 - (s : ℝ)) • Λ x + (s : ℝ) • fderiv ℝ g x : 𝔼 n →L[ℝ] 𝔼 n) := by
        refine isCompact_univ.eventually_forall_of_forall_eventually fun s _ => ?_
        have hc : ContinuousAt (fun q : 𝔼 n × I =>
            ((1 - (q.2 : ℝ)) • Λ q.1 + (q.2 : ℝ) • fderiv ℝ g q.1 : 𝔼 n →L[ℝ] 𝔼 n))
            (ι y, s) := by
          have h2 : ContinuousAt (fun q : 𝔼 n × I => Λ q.1) (ι y, s) :=
            (hΛc.continuousAt (hU.mem_nhds hyU)).comp_of_eq continuous_fst.continuousAt rfl
          have h3 : ContinuousAt (fun q : 𝔼 n × I => fderiv ℝ g q.1) (ι y, s) :=
            (hDgc.continuousAt ((hTo _).mem_nhds hyT)).comp_of_eq continuous_fst.continuousAt rfl
          have h4 : ContinuousAt (fun q : 𝔼 n × I => (q.2 : ℝ)) (ι y, s) :=
            (continuous_subtype_val.comp continuous_snd).continuousAt
          exact ((continuousAt_const.sub h4).smul h2).add (h4.smul h3)
        refine hc.preimage_mem_nhds (ContinuousLinearMap.isOpen_injective.mem_nhds ?_)
        have h5 : ((1 - (s : ℝ)) • Λ (ι y) + (s : ℝ) • fderiv ℝ g (ι y) : 𝔼 n →L[ℝ] 𝔼 n) =
            fderiv ℝ g (ι y) := by
          rw [hδ0 y hy1]
          module
        change Injective ⇑((1 - (s : ℝ)) • Λ (ι y) + (s : ℝ) • fderiv ℝ g (ι y) :
          𝔼 n →L[ℝ] 𝔼 n)
        rw [h5]
        exact (hsm _ hyT).2
      filter_upwards [(hTo _).mem_nhds hyT, hU.mem_nhds hyU, h1] with x h2 h3 h4
      exact ⟨h2, h3, fun s => h4 s (mem_univ _)⟩)
  set η₈ : ℝ := min η₄ η₇ with hη₈
  have hη₈0 : 0 < η₈ := lt_min hη₄0 hη₇0
  have hW4 : T η₈ ⊆ T η₄ := fun x hx =>
    ⟨hx.1.trans_le (add_le_add_right (min_le_left _ _) _), hx.2.trans_le (min_le_left _ _)⟩
  have hW7 : ∀ x ∈ T η₈, ∀ s : I,
      Injective ⇑((1 - (s : ℝ)) • Λ x + (s : ℝ) • fderiv ℝ g x : 𝔼 n →L[ℝ] 𝔼 n) := fun x hx =>
    (interior_subset (hη₇ ⟨le_of_lt (hx.1.trans_le (add_le_add_right (min_le_right _ _) _)),
      le_of_lt (hx.2.trans_le (min_le_right _ _))⟩)).2.2
  set η₉ : ℝ := min η₈ η₅ with hη₉
  have hη₉0 : 0 < η₉ := lt_min hη₈0 hη₅0
  set Bs : Set (𝔼 n) := T η₈ ∩ {x | 1 - η₉ < ‖π x‖} with hBs
  have hBh : ∀ x ∈ Bs, x ∈ A ∧ g x = h x ∧ 1 - η₄ < ‖π x‖ ∧ 1 - η₅ ≤ ‖π x‖ := by
    intro x hx
    have h1 : 1 - η₉ < ‖π x‖ := hx.2
    have h2 : η₉ ≤ η₅ := min_le_right _ _
    have h3 : η₅ ≤ η₄ := by
      rw [hη₅]
      linarith
    have h4 : 1 - η₄ < ‖π x‖ := by linarith
    exact ⟨hrimT x (hW4 hx.1) h4, (hgrim x (hW4 hx.1) h4).1, h4, by linarith⟩
  set base : I → 𝔼 n → 𝔼 n := fun t x => (1 - (t : ℝ)) • b x + (t : ℝ) • g x with hbase
  set frame : I → 𝔼 n → 𝔼 n →L[ℝ] 𝔼 n := fun t x =>
    if (t : ℝ) ≤ 1 / 2 then Lt (projIcc 0 1 zero_le_one (2 * t)) x
    else (1 - (2 * (t : ℝ) - 1)) • Λ x + (2 * (t : ℝ) - 1) • fderiv ℝ g x with hframe
  have hsub : ∀ t : I, ¬(t : ℝ) ≤ 1 / 2 → (2 * (t : ℝ) - 1) ∈ Icc (0 : ℝ) 1 := fun t ht =>
    ⟨by linarith [not_le.1 ht], by linarith [t.2.2]⟩
  have htc : Continuous fun w : I × 𝔼 n => (w.1 : ℝ) := continuous_subtype_val.comp continuous_fst
  have hgc : ContinuousOn (fun w : I × 𝔼 n => g w.2) (univ ×ˢ T η₈) :=
    (hgs.continuousOn.mono hW4).comp continuousOn_snd fun w hw => hw.2
  have hWU : T η₈ ⊆ U := hW4.trans hTU
  have hframec : ContinuousOn (fun w : I × 𝔼 n => frame w.1 w.2) (univ ×ˢ T η₈) := by
    have h1 : ContinuousOn (fun w : I × 𝔼 n => Lt (projIcc 0 1 zero_le_one (2 * (w.1 : ℝ))) w.2)
        (univ ×ˢ T η₈) :=
      hLtc.comp (f := fun w : I × 𝔼 n => (projIcc 0 1 zero_le_one (2 * (w.1 : ℝ)), w.2))
        (Continuous.continuousOn ((continuous_projIcc.comp (continuous_const.mul htc)).prodMk
          continuous_snd)) fun w hw => ⟨mem_univ _, hWU hw.2⟩
    have h2 : ContinuousOn (fun w : I × 𝔼 n => (1 - (2 * (w.1 : ℝ) - 1)) • Λ w.2 +
        (2 * (w.1 : ℝ) - 1) • fderiv ℝ g w.2) (univ ×ˢ T η₈) := by
      have h3 : ContinuousOn (fun w : I × 𝔼 n => Λ w.2) (univ ×ˢ T η₈) :=
        hΛc.comp continuousOn_snd fun w hw => hWU hw.2
      have h4 : ContinuousOn (fun w : I × 𝔼 n => fderiv ℝ g w.2) (univ ×ˢ T η₈) :=
        (hDgc.mono hW4).comp continuousOn_snd fun w hw => hw.2
      have h5 : Continuous fun w : I × 𝔼 n => 2 * (w.1 : ℝ) - 1 :=
        (continuous_const.mul htc).sub continuous_const
      exact ((continuous_const.sub h5).continuousOn.smul h3).add (h5.continuousOn.smul h4)
    refine ContinuousOn.if (fun w hw => ?_) (h1.mono inter_subset_left) (h2.mono inter_subset_left)
    have h3 : (w.1 : ℝ) = 1 / 2 := frontier_le_subset_eq htc continuous_const hw.2
    have h4 : projIcc (0 : ℝ) 1 zero_le_one (2 * (w.1 : ℝ)) = 1 := by
      rw [h3, show (2 : ℝ) * (1 / 2) = 1 by norm_num]
      exact projIcc_right _
    rw [h4, h3, show (2 : ℝ) * (1 / 2) - 1 = 0 by norm_num]
    change Λ w.2 = _
    module
  refine ⟨⟨T η₈, Bs, g, base, frame, hTo _, ?_, hWU, (hTo _).inter (isOpen_lt continuous_const hπn),
    ?_, fun x hx => ⟨(hBh x hx).1, hx.1⟩, fun x hx h1 => ⟨hx, lt_of_lt_of_le
      (show 1 - η₉ < 1 by linarith) h1⟩, hgs.mono hW4, fun x hx => (hsm x (hW4 hx)).2,
    fun x hx => (hBh x hx).2.1, ?_, hframec, fun t x hx => ?_, fun x _ => ?_, fun x _ => ?_,
    fun x _ => ?_, fun x _ => ?_, fun t x hx => ?_, fun t x hx => ?_⟩⟩
  · rintro _ ⟨y, hy, rfl⟩
    have hy1 := mem_closedBall_zero_iff.1 hy
    exact ⟨by rw [hπι]; linarith, by rw [hNι, norm_zero]; exact hη₈0⟩
  · rintro _ ⟨y, hy, rfl⟩
    have hy1 := mem_sphere_zero_iff_norm.1 hy
    refine ⟨⟨by rw [hπι]; linarith, by rw [hNι, norm_zero]; exact hη₈0⟩, ?_⟩
    change 1 - η₉ < ‖π (ι y)‖
    rw [hπι, hy1]
    linarith
  · have h1 : ContinuousOn (fun w : I × 𝔼 n => b w.2) (univ ×ˢ T η₈) :=
      hb.comp continuousOn_snd fun w hw => hWU hw.2
    exact ((continuous_const.sub htc).continuousOn.smul h1).add (htc.continuousOn.smul hgc)
  · by_cases ht : (t : ℝ) ≤ 1 / 2
    · simp only [hframe, ite_eq_left ht]
      intro a b' hab
      have h1 := (Γ (projIcc 0 1 zero_le_one (2 * t))).2.1 (cl x) hab
      have h2 := congrArg (L (ι (cl x))) h1
      change L (ι (cl x)) (Li x (L x a)) = L (ι (cl x)) (Li x (L x b')) at h2
      rw [hLinv, hLinv] at h2
      exact hLi x (hWU hx) h2
    · simp only [hframe, ite_eq_right ht]
      exact hW7 x hx ⟨_, hsub t ht⟩
  · change (1 - ((0 : I) : ℝ)) • b x + ((0 : I) : ℝ) • g x = b x
    rw [Set.Icc.coe_zero, sub_zero, one_smul, zero_smul, add_zero]
  · change (1 - ((1 : I) : ℝ)) • b x + ((1 : I) : ℝ) • g x = g x
    rw [Set.Icc.coe_one, sub_self, zero_smul, one_smul, zero_add]
  · have h1 : ((0 : I) : ℝ) ≤ 1 / 2 := by norm_num
    have h2 : projIcc (0 : ℝ) 1 zero_le_one (2 * ((0 : I) : ℝ)) = 0 := by
      rw [Set.Icc.coe_zero, mul_zero]
      exact projIcc_left _
    simp only [hframe, ite_eq_left h1, h2, hLt0]
  · have h1 : ¬((1 : I) : ℝ) ≤ 1 / 2 := by norm_num
    simp only [hframe, ite_eq_right h1, Set.Icc.coe_one]
    rw [show (2 : ℝ) * 1 - 1 = 1 by norm_num]
    module
  · have h1 := hBh x hx
    change (1 - (t : ℝ)) • b x + (t : ℝ) • g x = b x
    rw [h1.2.1, (hbh x ⟨h1.1, hWU hx.1⟩).1]
    module
  · have h1 := hBh x hx
    by_cases ht : (t : ℝ) ≤ 1 / 2
    · simp only [hframe, ite_eq_left ht]
      exact hLtS _ x h1.2.2.2
    · simp only [hframe, ite_eq_right ht]
      have h2 : Λ x = L x := hLtS 1 x h1.2.2.2
      rw [h2, ← hLg x (hW4 hx.1) h1.2.2.1]
      module

end Novikov.WallSurgery
