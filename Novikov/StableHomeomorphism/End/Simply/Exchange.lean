module

public import Novikov.StableHomeomorphism.End.Cut.Handle
public import Novikov.SmoothCobordism.LevelGroup.Complement
public import Mathlib.Topology.LocalAtTarget

@[expose] public section

noncomputable section

open Set Function Topology Metric
open Novikov.SmoothCobordism Novikov.SmoothCobordism.LevelGroup
open scoped Manifold ContDiff unitInterval

namespace Novikov.EndCollar

universe u

variable {k l : ℕ} {W : Type u} [TopologicalSpace W] {φ : HandleSpace k l → W}

def sheetRadius (t : ℝ) : ℝ := Real.sqrt (handleHeight (1 - t ^ 2))

theorem sheetRadius_pos {t : ℝ} : 0 < sheetRadius t :=
  Real.sqrt_pos.2 (handleHeight_mem (by nlinarith [sq_nonneg t])).1

theorem sheetRadius_le_one {t : ℝ} : sheetRadius t ≤ 1 :=
  Real.sqrt_le_one.2 (handleHeight_mem (by nlinarith [sq_nonneg t])).2

theorem sq_sheetRadius (t : ℝ) : sheetRadius t ^ 2 = handleHeight (1 - t ^ 2) :=
  Real.sq_sqrt (handleHeight_mem (by nlinarith [sq_nonneg t])).1.le

theorem sheetRadius_one : sheetRadius 1 = 1 := by
  rw [sheetRadius]
  norm_num [handleHeight]

theorem continuous_sheetRadius : Continuous sheetRadius :=
  (continuousOn_handleHeight.comp_continuous (continuous_const.sub (continuous_id.pow 2))
    fun t => show 1 - t ^ 2 ≤ 1 by nlinarith [sq_nonneg t]).sqrt

def surgeryMap (p : HandleSpace k l) : HandleSpace k l :=
  (‖p.2‖ • p.1, (sheetRadius ‖p.2‖ * ‖p.2‖⁻¹) • p.2)

def surgeryInv (p : HandleSpace k l) : HandleSpace k l :=
  (‖p.1‖⁻¹ • p.1, (‖p.1‖ * ‖p.2‖⁻¹) • p.2)

def oldSheet (k l : ℕ) : Set (HandleSpace k l) := sphere 0 1 ×ˢ univ

def newSheet (k l : ℕ) : Set (HandleSpace k l) :=
  {p | ‖p.1‖ ≤ 1 ∧ ‖p.2‖ ^ 2 = handleHeight (1 - ‖p.1‖ ^ 2)}

theorem mem_newSheet {p : HandleSpace k l} :
    p ∈ newSheet k l ↔ ‖p.1‖ ≤ 1 ∧ ‖p.2‖ = sheetRadius ‖p.1‖ := by
  refine and_congr_right fun h => ?_
  rw [← sq_sheetRadius, sq_eq_sq₀ (norm_nonneg _) sheetRadius_pos.le]

theorem norm_surgeryMap_fst {p : HandleSpace k l} (hp : ‖p.1‖ = 1) :
    ‖(surgeryMap p).1‖ = ‖p.2‖ := by
  rw [surgeryMap, norm_smul, norm_norm, hp, mul_one]

theorem norm_surgeryMap_snd {p : HandleSpace k l} (hp : p.2 ≠ 0) :
    ‖(surgeryMap p).2‖ = sheetRadius ‖p.2‖ := by
  rw [surgeryMap, norm_smul, norm_mul, norm_inv, norm_norm,
    Real.norm_of_nonneg sheetRadius_pos.le, mul_assoc,
    inv_mul_cancel₀ (norm_ne_zero_iff.2 hp), mul_one]

theorem surgeryMap_mem_newSheet {p : HandleSpace k l} (hp : ‖p.1‖ = 1) (h0 : p.2 ≠ 0)
    (h1 : ‖p.2‖ ≤ 1) : surgeryMap p ∈ newSheet k l := by
  rw [mem_newSheet, norm_surgeryMap_fst hp, norm_surgeryMap_snd h0]
  exact ⟨h1, rfl⟩

theorem surgeryMap_of_norm_eq_one {p : HandleSpace k l} (h : ‖p.2‖ = 1) : surgeryMap p = p := by
  simp [surgeryMap, h, sheetRadius_one]

theorem surgeryInv_of_norm_eq_one {p : HandleSpace k l} (h : ‖p.1‖ = 1) (h' : ‖p.2‖ = 1) :
    surgeryInv p = p := by
  simp [surgeryInv, h, h']

theorem norm_surgeryInv_fst {p : HandleSpace k l} (hp : p.1 ≠ 0) : ‖(surgeryInv p).1‖ = 1 := by
  rw [surgeryInv, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hp)]

theorem norm_surgeryInv_snd {p : HandleSpace k l} (hp : p.2 ≠ 0) : ‖(surgeryInv p).2‖ = ‖p.1‖ := by
  rw [surgeryInv, norm_smul, norm_mul, norm_inv, norm_norm, norm_norm, mul_assoc,
    inv_mul_cancel₀ (norm_ne_zero_iff.2 hp), mul_one]

theorem surgeryInv_surgeryMap {p : HandleSpace k l} (hp : ‖p.1‖ = 1) (h0 : p.2 ≠ 0) :
    surgeryInv (surgeryMap p) = p := by
  have h1 : ‖p.2‖ ≠ 0 := norm_ne_zero_iff.2 h0
  have h2 : sheetRadius ‖p.2‖ ≠ 0 := sheetRadius_pos.ne'
  refine Prod.ext ?_ ?_
  · change ‖(surgeryMap p).1‖⁻¹ • (surgeryMap p).1 = p.1
    rw [norm_surgeryMap_fst hp]
    exact inv_smul_smul₀ h1 _
  · change (‖(surgeryMap p).1‖ * ‖(surgeryMap p).2‖⁻¹) • (surgeryMap p).2 = p.2
    rw [norm_surgeryMap_fst hp, norm_surgeryMap_snd h0, surgeryMap, smul_smul]
    have : ‖p.2‖ * (sheetRadius ‖p.2‖)⁻¹ * (sheetRadius ‖p.2‖ * ‖p.2‖⁻¹) = 1 := by
      field_simp
    rw [this, one_smul]

theorem surgeryMap_surgeryInv {p : HandleSpace k l} (hp : p ∈ newSheet k l) (h0 : p.1 ≠ 0) :
    surgeryMap (surgeryInv p) = p := by
  obtain ⟨-, h2⟩ := mem_newSheet.1 hp
  have h1 : ‖p.1‖ ≠ 0 := norm_ne_zero_iff.2 h0
  have h3 : p.2 ≠ 0 := norm_pos_iff.1 (h2 ▸ sheetRadius_pos)
  have h4 : ‖p.2‖ ≠ 0 := norm_ne_zero_iff.2 h3
  have h5 : ‖(surgeryInv p).2‖ = ‖p.1‖ := norm_surgeryInv_snd h3
  refine Prod.ext ?_ ?_
  · change ‖(surgeryInv p).2‖ • (surgeryInv p).1 = p.1
    rw [h5]
    exact smul_inv_smul₀ h1 _
  · change (sheetRadius ‖(surgeryInv p).2‖ * ‖(surgeryInv p).2‖⁻¹) • (surgeryInv p).2 = p.2
    rw [h5, ← h2, surgeryInv, smul_smul]
    have : ‖p.2‖ * ‖p.1‖⁻¹ * (‖p.1‖ * ‖p.2‖⁻¹) = 1 := by field_simp
    rw [this, one_smul]

theorem continuousOn_surgeryMap : ContinuousOn (surgeryMap (k := k) (l := l)) {p | p.2 ≠ 0} := by
  have h : ContinuousOn (fun p : HandleSpace k l => ‖p.2‖⁻¹) {p | p.2 ≠ 0} :=
    (continuous_snd.norm.continuousOn).inv₀ fun p hp => norm_ne_zero_iff.2 hp
  exact ((continuous_snd.norm.smul continuous_fst).continuousOn).prodMk
    (((continuous_sheetRadius.comp continuous_snd.norm).continuousOn.mul h).smul
      continuous_snd.continuousOn)

theorem continuousOn_surgeryInv :
    ContinuousOn (surgeryInv (k := k) (l := l)) {p | p.1 ≠ 0 ∧ p.2 ≠ 0} := by
  have h1 : ContinuousOn (fun p : HandleSpace k l => ‖p.1‖⁻¹) {p | p.1 ≠ 0 ∧ p.2 ≠ 0} :=
    (continuous_fst.norm.continuousOn).inv₀ fun p hp => norm_ne_zero_iff.2 hp.1
  have h2 : ContinuousOn (fun p : HandleSpace k l => ‖p.2‖⁻¹) {p | p.1 ≠ 0 ∧ p.2 ≠ 0} :=
    (continuous_snd.norm.continuousOn).inv₀ fun p hp => norm_ne_zero_iff.2 hp.2
  exact (h1.smul continuous_fst.continuousOn).prodMk
    ((continuous_fst.norm.continuousOn.mul h2).smul continuous_snd.continuousOn)

structure Exchange (φ : HandleSpace k l → W) (K K' : Set W) : Prop where
  isOpenEmbedding : IsOpenEmbedding φ
  old : φ ⁻¹' K = oldSheet k l
  new : φ ⁻¹' K' = (oldSheet k l \ sphere 0 1 ×ˢ ball 0 1) ∪ newSheet k l
  away : ∀ x ∉ range φ, x ∈ K' ↔ x ∈ K

namespace Exchange

variable {K K' : Set W} (e : Exchange φ K K')

def core (φ : HandleSpace k l → W) : Set W := φ '' (sphere 0 1 ×ˢ {0})

def cocore (φ : HandleSpace k l → W) : Set W := φ '' {p | p.1 = 0 ∧ ‖p.2‖ = sheetRadius 0}

def tube (φ : HandleSpace k l → W) : Set W := φ '' (sphere 0 1 ×ˢ ball 0 1)

include e in
theorem sheet_mem {p : HandleSpace k l} (hp : ‖p.1‖ = 1) : φ p ∈ K := by
  change p ∈ φ ⁻¹' K
  rw [e.old]
  exact ⟨mem_sphere_zero_iff_norm.2 hp, trivial⟩

include e in
theorem newSheet_mem {p : HandleSpace k l} (hp : p ∈ newSheet k l) : φ p ∈ K' := by
  change p ∈ φ ⁻¹' K'
  rw [e.new]
  exact Or.inr hp

include e in
theorem sheet_mem' {p : HandleSpace k l} (hp : ‖p.1‖ = 1) (h : 1 ≤ ‖p.2‖) : φ p ∈ K' := by
  change p ∈ φ ⁻¹' K'
  rw [e.new]
  exact Or.inl ⟨⟨mem_sphere_zero_iff_norm.2 hp, trivial⟩,
    fun h' => (mem_ball_zero_iff.1 h'.2).not_ge h⟩

open Classical in
def forward (φ : HandleSpace k l → W) (x : W) : W :=
  if x ∈ tube φ then φ (surgeryMap (invFun φ x)) else x

open Classical in
def backward (φ : HandleSpace k l → W) (x : W) : W :=
  if x ∈ φ '' (newSheet k l ∩ ball 0 1 ×ˢ univ) then φ (surgeryInv (invFun φ x)) else x

include e in
theorem injective : Injective φ := e.isOpenEmbedding.injective

omit [TopologicalSpace W] in
theorem invFun_apply (hφ : Injective φ) (p : HandleSpace k l) : invFun φ (φ p) = p :=
  leftInverse_invFun hφ p

include e in
theorem forward_apply {p : HandleSpace k l} (hp : ‖p.1‖ = 1) (h : ‖p.2‖ ≤ 1) :
    forward φ (φ p) = φ (surgeryMap p) := by
  classical
  rcases h.lt_or_eq with h | h
  · rw [forward, ite_eq_left (show φ p ∈ tube φ from
      ⟨p, ⟨mem_sphere_zero_iff_norm.2 hp, mem_ball_zero_iff.2 h⟩, rfl⟩), invFun_apply e.injective]
  · rw [forward, ite_eq_right, surgeryMap_of_norm_eq_one h]
    rintro ⟨q, hq, he⟩
    rw [e.injective he] at hq
    exact (mem_ball_zero_iff.1 hq.2).ne h

omit [TopologicalSpace W] in
theorem forward_of_notMem {x : W} (h : x ∉ tube φ) : forward φ x = x := by
  classical
  exact ite_eq_right h

include e in
theorem backward_apply {p : HandleSpace k l} (hp : p ∈ newSheet k l) :
    backward φ (φ p) = φ (surgeryInv p) := by
  classical
  obtain ⟨h1, h2⟩ := mem_newSheet.1 hp
  rcases h1.lt_or_eq with h | h
  · rw [backward, ite_eq_left (show φ p ∈ φ '' (newSheet k l ∩ ball 0 1 ×ˢ univ) from
      ⟨p, ⟨hp, mem_ball_zero_iff.2 h, trivial⟩, rfl⟩), invFun_apply e.injective]
  · rw [backward, ite_eq_right, surgeryInv_of_norm_eq_one h (by rw [h2, h, sheetRadius_one])]
    rintro ⟨q, hq, he⟩
    rw [e.injective he] at hq
    exact (mem_ball_zero_iff.1 hq.2.1).ne h

omit [TopologicalSpace W] in
theorem backward_of_notMem {x : W} (h : x ∉ φ '' (ball 0 1 ×ˢ univ)) : backward φ x = x := by
  classical
  exact ite_eq_right fun ⟨p, hp, he⟩ => h ⟨p, hp.2, he⟩

include e in
theorem mem_old_iff (p : HandleSpace k l) : φ p ∈ K ↔ ‖p.1‖ = 1 := by
  change p ∈ φ ⁻¹' K ↔ _
  rw [e.old, oldSheet, mem_prod, mem_sphere_zero_iff_norm]
  exact and_iff_left trivial

include e in
theorem mem_new_iff (p : HandleSpace k l) :
    φ p ∈ K' ↔ ‖p.1‖ = 1 ∧ 1 ≤ ‖p.2‖ ∨ p ∈ newSheet k l := by
  change p ∈ φ ⁻¹' K' ↔ _
  rw [e.new]
  refine or_congr_left ?_
  simp only [oldSheet, Set.mem_sdiff, mem_prod, mem_sphere_zero_iff_norm, mem_univ, and_true,
    mem_ball_zero_iff, not_and, not_lt]
  exact ⟨fun h => ⟨h.1, h.2 h.1⟩, fun h => ⟨h.1, fun _ => h.2⟩⟩

omit [TopologicalSpace W] in
theorem mem_core_iff (hφ : Injective φ) (p : HandleSpace k l) :
    φ p ∈ core φ ↔ ‖p.1‖ = 1 ∧ p.2 = 0 := by
  rw [core, hφ.mem_set_image, mem_prod, mem_sphere_zero_iff_norm, mem_singleton_iff]

omit [TopologicalSpace W] in
theorem mem_cocore_iff (hφ : Injective φ) (p : HandleSpace k l) :
    φ p ∈ cocore φ ↔ p.1 = 0 ∧ ‖p.2‖ = sheetRadius 0 := by
  rw [cocore, hφ.mem_set_image]
  rfl

omit [TopologicalSpace W] in
theorem mem_tube_iff (hφ : Injective φ) (p : HandleSpace k l) :
    φ p ∈ tube φ ↔ ‖p.1‖ = 1 ∧ ‖p.2‖ < 1 := by
  rw [tube, hφ.mem_set_image, mem_prod, mem_sphere_zero_iff_norm, mem_ball_zero_iff]

omit [TopologicalSpace W] in
theorem core_subset_tube : core φ ⊆ tube φ :=
  image_mono (prod_mono Subset.rfl (singleton_subset_iff.2 (mem_ball_self one_pos)))

include e in
theorem cocore_subset : cocore φ ⊆ K' := by
  rintro _ ⟨p, ⟨h1, h2⟩, rfl⟩
  refine e.newSheet_mem (mem_newSheet.2 ?_)
  rw [h1, norm_zero]
  exact ⟨zero_le_one, h2⟩

include e in
theorem forward_mem {x : W} (hx : x ∈ K) (hc : x ∉ core φ) :
    forward φ x ∈ K' ∧ forward φ x ∉ cocore φ ∧ backward φ (forward φ x) = x := by
  by_cases hr : x ∈ range φ
  swap
  · have ht : x ∉ tube φ := fun h => hr (image_subset_range _ _ h)
    rw [forward_of_notMem ht]
    exact ⟨(e.away x hr).2 hx, fun h => hr (image_subset_range _ _ h),
      backward_of_notMem fun h => hr (image_subset_range _ _ h)⟩
  obtain ⟨p, rfl⟩ := hr
  have h1 : ‖p.1‖ = 1 := (e.mem_old_iff p).1 hx
  have h0 : p.2 ≠ 0 := fun h => hc ((mem_core_iff e.injective p).2 ⟨h1, h⟩)
  rcases le_total ‖p.2‖ 1 with h | h
  · have hn := surgeryMap_mem_newSheet h1 h0 h
    rw [e.forward_apply h1 h]
    refine ⟨e.newSheet_mem hn, fun hco => ?_, ?_⟩
    · have := ((mem_cocore_iff e.injective _).1 hco).1
      refine h0 (norm_eq_zero.1 ?_)
      rw [← norm_surgeryMap_fst h1, this, norm_zero]
    · rw [e.backward_apply hn, surgeryInv_surgeryMap h1 h0]
  · have ht : φ p ∉ tube φ := fun ht => ((mem_tube_iff e.injective p).1 ht).2.not_ge h
    rw [forward_of_notMem ht]
    refine ⟨e.sheet_mem' h1 h, fun hco => ?_, ?_⟩
    · have := ((mem_cocore_iff e.injective _).1 hco).1
      rw [this, norm_zero] at h1
      exact zero_ne_one h1
    · refine backward_of_notMem fun hb => ?_
      rw [e.injective.mem_set_image] at hb
      exact (mem_ball_zero_iff.1 hb.1).ne h1

include e in
theorem backward_mem {x : W} (hx : x ∈ K') (hc : x ∉ cocore φ) :
    backward φ x ∈ K ∧ backward φ x ∉ core φ ∧ forward φ (backward φ x) = x := by
  by_cases hr : x ∈ range φ
  swap
  · have ht : x ∉ tube φ := fun h => hr (image_subset_range _ _ h)
    rw [backward_of_notMem fun h => hr (image_subset_range _ _ h)]
    exact ⟨(e.away x hr).1 hx, fun h => hr (image_subset_range _ _ h), forward_of_notMem ht⟩
  obtain ⟨p, rfl⟩ := hr
  by_cases hn : p ∈ newSheet k l
  · obtain ⟨h1, h2⟩ := mem_newSheet.1 hn
    have h3 : p.2 ≠ 0 := norm_pos_iff.1 (h2 ▸ sheetRadius_pos)
    have h0 : p.1 ≠ 0 := fun h => hc ((mem_cocore_iff e.injective p).2
      ⟨h, by rw [h2, h, norm_zero]⟩)
    have h4 := norm_surgeryInv_fst h0
    have h5 := norm_surgeryInv_snd (p := p) h3
    rw [e.backward_apply hn]
    refine ⟨e.sheet_mem h4, fun h => ?_, ?_⟩
    · have := ((mem_core_iff e.injective _).1 h).2
      rw [this, norm_zero] at h5
      exact h0 (norm_eq_zero.1 h5.symm)
    · rw [e.forward_apply h4 (h5 ▸ h1), surgeryMap_surgeryInv hn h0]
  · obtain ⟨h1, h2⟩ := ((e.mem_new_iff p).1 hx).resolve_right hn
    have hb : φ p ∉ φ '' (newSheet k l ∩ ball 0 1 ×ˢ univ) := by
      rw [e.injective.mem_set_image]
      exact fun h => hn h.1
    have ht : φ p ∉ tube φ := fun ht => ((mem_tube_iff e.injective p).1 ht).2.not_ge h2
    have : backward φ (φ p) = φ p := by
      classical
      exact ite_eq_right hb
    rw [this]
    refine ⟨e.sheet_mem h1, fun h => ?_, forward_of_notMem ht⟩
    exact ht (core_subset_tube h)

include e in
theorem continuousOn_invFun : ContinuousOn (invFun φ) (range φ) := by
  set f := e.isOpenEmbedding.toOpenPartialHomeomorph φ
  have h : range φ = f.target := (e.isOpenEmbedding.toOpenPartialHomeomorph_target φ).symm
  rw [h]
  refine f.continuousOn_symm.congr fun y hy => ?_
  obtain ⟨p, rfl⟩ := h.symm ▸ hy
  rw [invFun_apply e.injective]
  exact (e.isOpenEmbedding.toOpenPartialHomeomorph_left_inv φ).symm

variable [T2Space W]

include e in
theorem continuousOn_forward : ContinuousOn (forward φ) (K \ core φ) := by
  have h1 : ContinuousOn (forward φ) (K \ φ '' (univ ×ˢ ball 0 1)) :=
    continuousOn_id.congr fun x hx => forward_of_notMem fun h =>
      hx.2 (image_mono (prod_mono (subset_univ _) Subset.rfl) h)
  set C := φ '' (sphere (0 : EuclideanSpace ℝ (Fin k)) 1 ×ˢ closedBall 0 1) with hC
  have hCc : IsClosed C :=
    (((isCompact_sphere _ _).prod (isCompact_closedBall _ _)).image
      e.isOpenEmbedding.continuous).isClosed
  have h2 : ContinuousOn (forward φ) (C ∩ (core φ)ᶜ) := by
    have h3 : ContinuousOn (fun x => φ (surgeryMap (invFun φ x))) (C ∩ (core φ)ᶜ) := by
      refine e.isOpenEmbedding.continuous.comp_continuousOn (continuousOn_surgeryMap.comp
        (e.continuousOn_invFun.mono fun x hx => image_subset_range _ _ hx.1) ?_)
      rintro _ ⟨⟨p, ⟨hp, -⟩, rfl⟩, hc⟩
      rw [mem_ofPred_eq, invFun_apply e.injective]
      exact fun h => hc ((mem_core_iff e.injective p).2 ⟨mem_sphere_zero_iff_norm.1 hp, h⟩)
    refine h3.congr ?_
    rintro _ ⟨⟨p, ⟨hp, hp'⟩, rfl⟩, -⟩
    dsimp only
    rw [invFun_apply e.injective,
      e.forward_apply (mem_sphere_zero_iff_norm.1 hp) (mem_closedBall_zero_iff.1 hp')]
  have hcl : IsClosed (φ '' (univ ×ˢ ball 0 1))ᶜ :=
    (e.isOpenEmbedding.isOpenMap _ (isOpen_univ.prod isOpen_ball)).isClosed_compl
  have h4 : ContinuousOn (forward φ)
      ((K \ core φ) ∩ (φ '' (univ ×ˢ ball 0 1))ᶜ ∪ (K \ core φ) ∩ C) := by
    set D : Set W := K \ core φ
    set A : Set W := (φ '' (univ ×ˢ ball 0 1))ᶜ
    have h5 : ContinuousOn (forward φ) (D ∩ A) := h1.mono fun x hx => ⟨hx.1.1, hx.2⟩
    have h6 : ContinuousOn (forward φ) (D ∩ C) := h2.mono fun x hx => ⟨hx.2, hx.1.2⟩
    intro x hx
    have key (S T : Set W) (hT : IsClosed T) (hS : ContinuousOn (forward φ) (D ∩ T))
        (hS' : S = D ∩ T) : ContinuousWithinAt (forward φ) S x := by
      subst hS'
      by_cases hxT : x ∈ D ∩ T
      · exact hS x hxT
      · have hxD : x ∈ D := hx.elim (fun h => h.1) fun h => h.1
        have : x ∉ closure (D ∩ T) := fun h =>
          hxT ⟨hxD, hT.closure_subset (closure_mono inter_subset_right h)⟩
        exact continuousWithinAt_of_notMem_closure this
    exact (key _ A hcl h5 rfl).union (key _ C hCc h6 rfl)
  refine h4.mono fun x hx => ?_
  by_cases h : x ∈ φ '' (univ ×ˢ ball 0 1)
  · obtain ⟨p, ⟨-, hp⟩, rfl⟩ := h
    exact Or.inr ⟨hx, p, ⟨mem_sphere_zero_iff_norm.2 ((e.mem_old_iff p).1 hx.1),
      ball_subset_closedBall hp⟩, rfl⟩
  · exact Or.inl ⟨hx, h⟩

omit [T2Space W] in
include e in
theorem isCompact_newSheet_image : IsCompact (φ '' newSheet k l) := by
  refine IsCompact.image ?_ e.isOpenEmbedding.continuous
  refine ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin k)) 1).prod
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin l)) 1)).of_isClosed_subset ?_ ?_
  · have : newSheet k l = {p : HandleSpace k l | ‖p.1‖ ≤ 1} ∩
        {p | ‖p.2‖ = sheetRadius ‖p.1‖} := by
      ext p
      exact mem_newSheet
    rw [this]
    exact (isClosed_le continuous_fst.norm continuous_const).inter
      (isClosed_eq continuous_snd.norm (continuous_sheetRadius.comp continuous_fst.norm))
  · intro p hp
    obtain ⟨h1, h2⟩ := mem_newSheet.1 hp
    exact ⟨mem_closedBall_zero_iff.2 h1,
      mem_closedBall_zero_iff.2 (h2 ▸ sheetRadius_le_one)⟩

include e in
theorem continuousOn_backward : ContinuousOn (backward φ) (K' \ cocore φ) := by
  set D : Set W := K' \ cocore φ with hD
  set A : Set W := (φ '' (ball 0 1 ×ˢ univ))ᶜ with hA
  set C : Set W := φ '' newSheet k l with hC
  have h5 : ContinuousOn (backward φ) (D ∩ A) :=
    continuousOn_id.congr fun x hx => backward_of_notMem hx.2
  have h6 : ContinuousOn (backward φ) (D ∩ C) := by
    have h3 : ContinuousOn (fun x => φ (surgeryInv (invFun φ x))) (D ∩ C) := by
      refine e.isOpenEmbedding.continuous.comp_continuousOn (continuousOn_surgeryInv.comp
        (e.continuousOn_invFun.mono fun x hx => image_subset_range _ _ hx.2) ?_)
      rintro _ ⟨hx, p, hp, rfl⟩
      rw [mem_ofPred_eq, invFun_apply e.injective]
      obtain ⟨-, h2⟩ := mem_newSheet.1 hp
      exact ⟨fun h => hx.2 ((mem_cocore_iff e.injective p).2 ⟨h, by rw [h2, h, norm_zero]⟩),
        norm_pos_iff.1 (h2 ▸ sheetRadius_pos)⟩
    refine h3.congr ?_
    rintro _ ⟨-, p, hp, rfl⟩
    dsimp only
    rw [invFun_apply e.injective, e.backward_apply hp]
  have hAc : IsClosed A :=
    (e.isOpenEmbedding.isOpenMap _ (isOpen_ball.prod isOpen_univ)).isClosed_compl
  have hCc : IsClosed C := e.isCompact_newSheet_image.isClosed
  have h4 : ContinuousOn (backward φ) (D ∩ A ∪ D ∩ C) := by
    intro x hx
    have hxD : x ∈ D := hx.elim (fun h => h.1) fun h => h.1
    have key (T : Set W) (hT : IsClosed T) (hS : ContinuousOn (backward φ) (D ∩ T)) :
        ContinuousWithinAt (backward φ) (D ∩ T) x := by
      by_cases hxT : x ∈ D ∩ T
      · exact hS x hxT
      · exact continuousWithinAt_of_notMem_closure fun h =>
          hxT ⟨hxD, hT.closure_subset (closure_mono inter_subset_right h)⟩
    exact (key A hAc h5).union (key C hCc h6)
  refine h4.mono fun x hx => ?_
  by_cases h : x ∈ φ '' (ball 0 1 ×ˢ univ)
  · obtain ⟨p, ⟨hp, -⟩, rfl⟩ := h
    rcases (e.mem_new_iff p).1 hx.1 with h | h
    · exact ((mem_ball_zero_iff.1 hp).ne h.1).elim
    · exact Or.inr ⟨hx, p, h, rfl⟩
  · exact Or.inl ⟨hx, h⟩

def coreIn (φ : HandleSpace k l → W) (K : Set W) : Set K := Subtype.val ⁻¹' core φ

def cocoreIn (φ : HandleSpace k l → W) (K' : Set W) : Set K' := Subtype.val ⁻¹' cocore φ

def homeomorph : ((coreIn φ K)ᶜ : Set K) ≃ₜ ((cocoreIn φ K')ᶜ : Set K') where
  toFun x := ⟨⟨forward φ x.1.1, (e.forward_mem x.1.2 x.2).1⟩, (e.forward_mem x.1.2 x.2).2.1⟩
  invFun x := ⟨⟨backward φ x.1.1, (e.backward_mem x.1.2 x.2).1⟩, (e.backward_mem x.1.2 x.2).2.1⟩
  left_inv x := Subtype.ext (Subtype.ext (e.forward_mem x.1.2 x.2).2.2)
  right_inv x := Subtype.ext (Subtype.ext (e.backward_mem x.1.2 x.2).2.2)
  continuous_toFun :=
    ((e.continuousOn_forward.comp_continuous
      (continuous_subtype_val.comp continuous_subtype_val)
      fun x => ⟨x.1.2, x.2⟩).subtype_mk _).subtype_mk _
  continuous_invFun :=
    ((e.continuousOn_backward.comp_continuous
      (continuous_subtype_val.comp continuous_subtype_val)
      fun x => ⟨x.1.2, x.2⟩).subtype_mk _).subtype_mk _

end Exchange

theorem surjective_map_val_compl {X : Type*} [TopologicalSpace X] {S : Set X} (hS : IsClosed S)
    (h : ∀ x ∈ S, IsSliceAt S x) (x : (Sᶜ : Set X)) :
    Surjective (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C((Sᶜ : Set X), X)) x) := by
  intro g
  obtain ⟨p, hp⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath g)
  obtain ⟨r, hr, hrp⟩ := exists_path_disjoint hS h p x.2 x.2
  let r' : Path x x :=
    { toFun := fun t => ⟨r t, hr t⟩
      continuous_toFun := r.continuous.subtype_mk _
      source' := Subtype.ext r.source
      target' := Subtype.ext r.target }
  refine ⟨FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk r'), ?_⟩
  have e : r'.map continuous_subtype_val = r := by
    ext t
    rfl
  change FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (r'.map continuous_subtype_val)) = g
  rw [e, Path.Homotopic.Quotient.eq.2 hrp, hp]
  rfl

theorem pathConnectedSpace_compl {X : Type*} [TopologicalSpace X] [PathConnectedSpace X]
    {S : Set X} (hS : IsClosed S) (h : ∀ x ∈ S, IsSliceAt S x) (hne : (Sᶜ : Set X).Nonempty) :
    PathConnectedSpace (Sᶜ : Set X) := by
  refine ⟨hne.to_subtype, fun x y => ?_⟩
  obtain ⟨r, hr, -⟩ := exists_path_disjoint hS h (PathConnectedSpace.somePath x.1 y.1) x.2 y.2
  exact ⟨⟨⟨fun t => ⟨r t, hr t⟩, r.continuous.subtype_mk _⟩, Subtype.ext r.source,
    Subtype.ext r.target⟩⟩

def sheetChart {n : ℕ} (u : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    EuclideanSpace ℝ (Fin n) → sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 :=
  haveI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  (stereographic' n (-u)).symm

theorem isOpenEmbedding_sheetChart {n : ℕ} (u : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    IsOpenEmbedding (sheetChart u) :=
  haveI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  (stereographic' n (-u)).symm.isOpenEmbedding (stereographic'_target _)

theorem sheetChart_zero {n : ℕ} (u : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    sheetChart u 0 = u := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have h : u ∈ (stereographic' n (-u)).source := by
    rw [stereographic'_source, mem_compl_iff, mem_singleton_iff]
    exact ne_neg_of_mem_unit_sphere ℝ u
  have h0 : stereographic' n (-u) u = 0 := by
    simp only [stereographic', OpenPartialHomeomorph.trans_apply, stereographic_neg_apply,
      Homeomorph.toOpenPartialHomeomorph_apply, LinearIsometryEquiv.coe_toHomeomorph, map_zero]
  change (stereographic' n (-u)).symm 0 = u
  rw [← h0]
  exact (stereographic' n (-u)).left_inv h

namespace Exchange

variable {k l : ℕ} {W : Type u} [TopologicalSpace W] {φ : HandleSpace k l → W}
  {K K' : Set W} (e : Exchange φ K K') [T2Space W]

include e in
theorem isClosed_coreIn : IsClosed (coreIn φ K) :=
  (((isCompact_sphere (0 : EuclideanSpace ℝ (Fin k)) 1).prod isCompact_singleton).image
    e.isOpenEmbedding.continuous).isClosed.preimage continuous_subtype_val

include e in
theorem isClosed_cocoreIn : IsClosed (cocoreIn φ K') := by
  refine (IsCompact.isClosed (IsCompact.image ?_ e.isOpenEmbedding.continuous)).preimage
    continuous_subtype_val
  refine (isCompact_singleton.prod (isCompact_sphere (0 : EuclideanSpace ℝ (Fin l))
    (sheetRadius 0))).of_isClosed_subset ?_ fun p hp =>
      ⟨hp.1, mem_sphere_zero_iff_norm.2 hp.2⟩
  exact (isClosed_eq continuous_fst continuous_const).inter
    (isClosed_eq continuous_snd.norm continuous_const)

omit [T2Space W] in
theorem exists_chart_core {n : ℕ} {φ : HandleSpace (n + 1) l → W} {K K' : Set W}
    (e : Exchange φ K K') (z : K) (hz : z ∈ coreIn φ K) :
    ∃ f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin l) → K, IsOpenEmbedding f ∧
      f ⁻¹' coreIn φ K = {p | p.2 = 0} ∧ f 0 = z := by
  obtain ⟨p, ⟨hp, hp0⟩, hpz⟩ := hz
  set u : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 := ⟨p.1, hp⟩ with hu
  have h1 (v : EuclideanSpace ℝ (Fin n)) : ‖(sheetChart u v : EuclideanSpace ℝ (Fin (n + 1)))‖ = 1 :=
    mem_sphere_zero_iff_norm.1 (sheetChart u v).2
  set f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin l) → K :=
    fun q => ⟨φ ((sheetChart u q.1 : EuclideanSpace ℝ (Fin (n + 1))), q.2), e.sheet_mem (h1 _)⟩
  have hsub : φ ⁻¹' K = sphere 0 1 ×ˢ univ := e.old
  let j : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 × EuclideanSpace ℝ (Fin l) ≃ₜ
      (φ ⁻¹' K) :=
    { toFun := fun q => ⟨((q.1 : EuclideanSpace ℝ (Fin (n + 1))), q.2),
        (e.mem_old_iff _).2 (mem_sphere_zero_iff_norm.1 q.1.2)⟩
      invFun := fun q => (⟨q.1.1, mem_sphere_zero_iff_norm.2 ((e.mem_old_iff _).1 q.2)⟩, q.1.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        exact (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
      continuous_invFun := by
        refine (Continuous.subtype_mk ?_ _).prodMk (continuous_snd.comp continuous_subtype_val)
        exact continuous_fst.comp continuous_subtype_val }
  have hf : IsOpenEmbedding f :=
    (e.isOpenEmbedding.restrictPreimage K).comp
      (j.isOpenEmbedding.comp ((isOpenEmbedding_sheetChart u).prodMap IsOpenEmbedding.id))
  refine ⟨f, hf, ?_, ?_⟩
  · ext q
    change φ _ ∈ core φ ↔ q.2 = 0
    rw [mem_core_iff e.injective]
    exact and_iff_right (h1 _)
  · refine Subtype.ext ?_
    change φ ((sheetChart u 0 : EuclideanSpace ℝ (Fin (n + 1))), (0 : EuclideanSpace ℝ (Fin l))) = z.1
    rw [sheetChart_zero, ← hpz]
    exact congrArg φ (Prod.ext rfl hp0.symm)

omit [T2Space W] in
include e in
theorem isSliceAt_coreIn (hk : 0 < k) (hl : 2 ≤ l) : ∀ z ∈ coreIn φ K, IsSliceAt (coreIn φ K) z := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  intro z hz
  obtain ⟨f, hf, hpre, rfl⟩ := exists_chart_core e z hz
  refine IsSliceAt.image hf ?_
  rw [hpre]
  exact (isThinAt_and_isSliceAt_snd (E := EuclideanSpace ℝ (Fin n))
    (F := EuclideanSpace ℝ (Fin l))).2 (by rwa [finrank_euclideanSpace_fin])

omit [T2Space W] in
include e in
theorem isThinAt_coreIn (hk : 0 < k) (hl : 3 ≤ l) : ∀ z ∈ coreIn φ K, IsThinAt (coreIn φ K) z := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  intro z hz
  obtain ⟨f, hf, hpre, rfl⟩ := exists_chart_core e z hz
  refine IsThinAt.image hf ?_
  rw [hpre]
  exact (isThinAt_and_isSliceAt_snd (E := EuclideanSpace ℝ (Fin n))
    (F := EuclideanSpace ℝ (Fin l))).1 (by rwa [finrank_euclideanSpace_fin])

omit [T2Space W] in
theorem exists_chart_cocore {n : ℕ} {φ : HandleSpace k (n + 1) → W} {K K' : Set W}
    (e : Exchange φ K K') (z : K') (hz : z ∈ cocoreIn φ K') :
    ∃ f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin k) → K', IsOpenEmbedding f ∧
      f ⁻¹' cocoreIn φ K' = {p | p.2 = 0} ∧ f 0 = z := by
  obtain ⟨p, ⟨hp0, hp⟩, hpz⟩ := hz
  have hr : (0 : ℝ) < sheetRadius 0 := sheetRadius_pos
  have hu : ‖(sheetRadius 0)⁻¹ • p.2‖ = 1 := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hr.le, hp, inv_mul_cancel₀ hr.ne']
  obtain ⟨u, hud⟩ : ∃ u : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
      (u : EuclideanSpace ℝ (Fin (n + 1))) = (sheetRadius 0)⁻¹ • p.2 :=
    ⟨⟨(sheetRadius 0)⁻¹ • p.2, mem_sphere_zero_iff_norm.2 hu⟩, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : Set (HandleSpace k (n + 1)), D = ball 0 1 ×ˢ univ := ⟨_, rfl⟩
  have hnorm (q : ball (0 : EuclideanSpace ℝ (Fin k)) 1 ×
      sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
      ‖sheetRadius ‖q.1.1‖ • q.2.1‖ = sheetRadius ‖q.1.1‖ := by
    rw [norm_smul, Real.norm_of_nonneg sheetRadius_pos.le, mem_sphere_zero_iff_norm.1 q.2.2,
      mul_one]
  have hmem (q : ball (0 : EuclideanSpace ℝ (Fin k)) 1 ×
      sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
      (q.1.1, sheetRadius ‖q.1.1‖ • q.2.1) ∈ newSheet k (n + 1) :=
    mem_newSheet.2 ⟨(mem_ball_zero_iff.1 q.1.2).le, hnorm q⟩
  have hsheet (q : (φ ⁻¹' K' ∩ D : Set (HandleSpace k (n + 1)))) : q.1 ∈ newSheet k (n + 1) :=
    ((e.mem_new_iff _).1 q.2.1).resolve_left fun h =>
      (mem_ball_zero_iff.1 (hD ▸ q.2.2 : q.1 ∈ ball (0 : EuclideanSpace ℝ (Fin k)) 1 ×ˢ
        (univ : Set (EuclideanSpace ℝ (Fin (n + 1))))).1).ne h.1
  have hne (q : (φ ⁻¹' K' ∩ D : Set (HandleSpace k (n + 1)))) : q.1.2 ≠ 0 :=
    norm_pos_iff.1 ((mem_newSheet.1 (hsheet q)).2 ▸ sheetRadius_pos)
  let j : ball (0 : EuclideanSpace ℝ (Fin k)) 1 × sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ≃ₜ
      (φ ⁻¹' K' ∩ D : Set (HandleSpace k (n + 1))) :=
    { toFun := fun q => ⟨(q.1.1, sheetRadius ‖q.1.1‖ • q.2.1),
        (e.mem_new_iff _).2 (Or.inr (hmem q)), hD ▸ ⟨q.1.2, trivial⟩⟩
      invFun := fun q => (⟨q.1.1, (hD ▸ q.2.2 : q.1 ∈ ball (0 : EuclideanSpace ℝ (Fin k)) 1 ×ˢ
        (univ : Set (EuclideanSpace ℝ (Fin (n + 1))))).1⟩, ⟨‖q.1.2‖⁻¹ • q.1.2, mem_sphere_zero_iff_norm.2
        (by rw [norm_smul, norm_inv, norm_norm,
          inv_mul_cancel₀ (norm_ne_zero_iff.2 (hne q))])⟩)
      left_inv := fun q => by
        refine Prod.ext rfl (Subtype.ext ?_)
        change ‖sheetRadius ‖q.1.1‖ • q.2.1‖⁻¹ • sheetRadius ‖q.1.1‖ • q.2.1 = q.2.1
        rw [hnorm, inv_smul_smul₀ sheetRadius_pos.ne']
      right_inv := fun q => by
        refine Subtype.ext (Prod.ext rfl ?_)
        change sheetRadius ‖q.1.1‖ • ‖q.1.2‖⁻¹ • q.1.2 = q.1.2
        rw [← (mem_newSheet.1 (hsheet q)).2, smul_inv_smul₀ (norm_ne_zero_iff.2 (hne q))]
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        exact (continuous_subtype_val.comp continuous_fst).prodMk
          ((continuous_sheetRadius.comp (continuous_subtype_val.comp continuous_fst).norm).smul
            (continuous_subtype_val.comp continuous_snd))
      continuous_invFun := by
        refine (Continuous.subtype_mk ?_ _).prodMk (Continuous.subtype_mk ?_ _)
        · exact continuous_fst.comp continuous_subtype_val
        · have h : Continuous fun q : (φ ⁻¹' K' ∩ D : Set (HandleSpace k (n + 1))) => q.1.2 :=
            continuous_snd.comp continuous_subtype_val
          exact (h.norm.inv₀ fun q => norm_ne_zero_iff.2 (hne q)).smul h }
  have hincl : IsOpenEmbedding (fun q : (φ ⁻¹' K' ∩ D : Set (HandleSpace k (n + 1))) =>
      (⟨q.1, q.2.1⟩ : φ ⁻¹' K')) := by
    refine ⟨IsEmbedding.inclusion inter_subset_left, ?_⟩
    have : range (inclusion (inter_subset_left : φ ⁻¹' K' ∩ D ⊆ φ ⁻¹' K')) =
        Subtype.val ⁻¹' D := by
      rw [range_inclusion]
      ext q
      exact and_iff_right q.2
    change IsOpen (range (inclusion (inter_subset_left : φ ⁻¹' K' ∩ D ⊆ φ ⁻¹' K')))
    rw [this, hD]
    exact (isOpen_ball.prod isOpen_univ).preimage continuous_subtype_val
  obtain ⟨α, hα0⟩ : ∃ α : EuclideanSpace ℝ (Fin k) ≃ₜ ball (0 : EuclideanSpace ℝ (Fin k)) 1,
      (α 0).1 = 0 := ⟨Homeomorph.unitBall, Homeomorph.coe_unitBall_apply_zero⟩
  have hσ : IsOpenEmbedding (Prod.map α (sheetChart u)) :=
    α.isOpenEmbedding.prodMap (isOpenEmbedding_sheetChart u)
  have hg : IsOpenEmbedding fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin k) =>
      j (α q.2, sheetChart u q.1) :=
    j.isOpenEmbedding.comp (hσ.comp (Homeomorph.prodComm _ _).isOpenEmbedding)
  have hf : IsOpenEmbedding fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin k) =>
      K'.restrictPreimage φ ⟨(j (α q.2, sheetChart u q.1)).1, (j (α q.2, sheetChart u q.1)).2.1⟩ :=
    (e.isOpenEmbedding.restrictPreimage K').comp (hincl.comp hg)
  have hfv : ∀ q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin k),
      (K'.restrictPreimage φ ⟨(j (α q.2, sheetChart u q.1)).1,
        (j (α q.2, sheetChart u q.1)).2.1⟩).1 =
      φ ((α q.2).1, sheetRadius ‖(α q.2).1‖ • (sheetChart u q.1).1) := fun _ => rfl
  refine ⟨_, hf, ?_, ?_⟩
  · ext q
    refine (show _ ↔ φ ((α q.2).1, sheetRadius ‖(α q.2).1‖ • (sheetChart u q.1).1) ∈ cocore φ from
      iff_of_eq (congrArg (· ∈ cocore φ) (hfv q))).trans ?_
    show _ ↔ q.2 = 0
    rw [mem_cocore_iff e.injective]
    have h0 : (α q.2).1 = 0 ↔ q.2 = 0 :=
      ⟨fun h => α.injective (Subtype.ext (h.trans hα0.symm)), fun h => by rw [h]; exact hα0⟩
    refine ⟨fun h => h0.1 h.1, fun h => ⟨h0.2 h, ?_⟩⟩
    rw [hnorm (α q.2, sheetChart u q.1), h0.2 h, norm_zero]
  · refine Subtype.ext ((hfv 0).trans ?_)
    change φ ((α 0).1, sheetRadius ‖(α 0).1‖ • (sheetChart u 0).1) = z.1
    rw [hα0, norm_zero, sheetChart_zero, hud, ← hpz]
    refine congrArg φ (Prod.ext hp0.symm ?_)
    exact smul_inv_smul₀ hr.ne' _

omit [T2Space W] in
include e in
theorem exists_joined_notMem_cocore (hk : 0 < k) (hl : 0 < l) (z : K') :
    ∃ z' : K', z' ∉ cocoreIn φ K' ∧ Joined z z' := by
  obtain ⟨n, rfl⟩ : ∃ n, l = n + 1 := ⟨l - 1, by omega⟩
  by_cases hz : z ∈ cocoreIn φ K'
  swap
  · exact ⟨z, hz, Joined.refl z⟩
  obtain ⟨f, hf, hpre, rfl⟩ := exists_chart_cocore e z hz
  set w : EuclideanSpace ℝ (Fin k) := EuclideanSpace.single ⟨0, hk⟩ 1 with hw
  have hw0 : w ≠ 0 := by
    rw [Ne, hw, PiLp.single_eq_zero_iff]
    exact one_ne_zero
  refine ⟨f (0, w), fun h => hw0 ?_, (PathConnectedSpace.joined (0 : _ × _) (0, w)).map hf.continuous⟩
  have : ((0 : EuclideanSpace ℝ (Fin n)), w) ∈ f ⁻¹' cocoreIn φ K' := h
  rw [hpre] at this
  exact this

include e in
theorem exists_surjection_fundamentalGroup (hk : 2 ≤ k) (hl : 3 ≤ l) [PathConnectedSpace K]
    (x : K) (hx : x.1 ∉ tube φ) (hx' : x.1 ∈ K') :
    PathConnectedSpace K' ∧ ∃ χ : FundamentalGroup K x →* FundamentalGroup K' ⟨x.1, hx'⟩,
      Surjective χ ∧ ∀ (q : Path x x), (∀ t, q t ∉ coreIn φ K) →
        ∀ q' : Path (⟨x.1, hx'⟩ : K') ⟨x.1, hx'⟩, (∀ t, (q' t).1 = forward φ (q t).1) →
          χ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q)) =
            FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q') := by
  set A := coreIn φ K with hA
  set B := cocoreIn φ K' with hB
  have hAc : IsClosed A := isClosed_coreIn e
  have hBc : IsClosed B := isClosed_cocoreIn e
  have hcore (w : K) (hw : w.1 ∉ tube φ) : w ∈ Aᶜ := fun h => hw (core_subset_tube h)
  have hthin := isThinAt_coreIn e (by omega) hl
  have hslice : ∀ w ∈ B, IsSliceAt B w := by
    obtain ⟨n, rfl⟩ : ∃ n, l = n + 1 := ⟨l - 1, by omega⟩
    intro w hw
    obtain ⟨f, hf, hpre, rfl⟩ := exists_chart_cocore e w hw
    refine IsSliceAt.image hf ?_
    rw [hpre]
    exact (isThinAt_and_isSliceAt_snd (E := EuclideanSpace ℝ (Fin n))
      (F := EuclideanSpace ℝ (Fin k))).2 (by rwa [finrank_euclideanSpace_fin])
  have hApc : PathConnectedSpace (Aᶜ : Set K) :=
    pathConnectedSpace_compl hAc (isSliceAt_coreIn e (by omega) (by omega)) ⟨x, hcore x hx⟩
  set Ψ : (Aᶜ : Set K) ≃ₜ (Bᶜ : Set K') := e.homeomorph with hΨ
  have hBpc : PathConnectedSpace (Bᶜ : Set K') := Ψ.surjective.pathConnectedSpace Ψ.continuous
  have hK' : PathConnectedSpace K' := by
    have h (w : K') : Joined w ⟨x.1, hx'⟩ := by
      obtain ⟨w', hw', hj⟩ := exists_joined_notMem_cocore e (by omega) (by omega) w
      have hxB : (⟨x.1, hx'⟩ : K') ∈ Bᶜ := by
        have h := (e.forward_mem x.2 (hcore x hx)).2.1
        rwa [forward_of_notMem hx] at h
      exact hj.trans ((hBpc.joined ⟨w', hw'⟩ ⟨_, hxB⟩).map continuous_subtype_val)
    exact ⟨⟨⟨x.1, hx'⟩⟩, fun a b => (h a).trans (h b).symm⟩
  refine ⟨hK', ?_⟩
  set x0 : (Aᶜ : Set K) := ⟨x, hcore x hx⟩ with hx0
  set i : C((Aᶜ : Set K), K) := ⟨Subtype.val, continuous_subtype_val⟩ with hi
  set i' : C((Bᶜ : Set K'), K') := ⟨Subtype.val, continuous_subtype_val⟩ with hi'
  have hinj : Injective (FundamentalGroup.map i x0) :=
    (reflects_of_isThinAt hAc hthin).injective x0
  have hsurj : Surjective (FundamentalGroup.map i x0) :=
    surjective_map_val_compl hAc (isSliceAt_coreIn e (by omega) (by omega)) x0
  set ι := MulEquiv.ofBijective (FundamentalGroup.map i x0) ⟨hinj, hsurj⟩ with hι
  have hfix (w : K) (hw : w.1 ∉ tube φ) (hw' : w.1 ∈ K') : i' (Ψ ⟨w, hcore w hw⟩) = ⟨w.1, hw'⟩ :=
    Subtype.ext (forward_of_notMem hw)
  set χ : FundamentalGroup K x →* FundamentalGroup K' ⟨x.1, hx'⟩ :=
    (FundamentalGroup.mapOfEq i' (hfix x hx hx')).comp
      ((FundamentalGroup.map (Ψ : C((Aᶜ : Set K), (Bᶜ : Set K'))) x0).comp ι.symm.toMonoidHom)
    with hχ
  refine ⟨χ, ?_, ?_⟩
  · have h1 : Surjective (FundamentalGroup.map (Ψ : C((Aᶜ : Set K), (Bᶜ : Set K'))) x0) := by
      intro g
      obtain ⟨p, hp⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath g)
      set q : Path x0 x0 := (p.map Ψ.symm.continuous).cast (Ψ.symm_apply_apply x0).symm
        (Ψ.symm_apply_apply x0).symm with hq
      refine ⟨FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q), ?_⟩
      change FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (q.map Ψ.continuous)) = g
      have : q.map Ψ.continuous = p := by
        ext t
        exact congrArg (fun z : (Bᶜ : Set K') => (z.1.1 : W)) (Ψ.apply_symm_apply (p t))
      rw [this, hp]
      rfl
    have h2 : Surjective (FundamentalGroup.mapOfEq i' (hfix x hx hx')) := by
      intro g
      have hsl := surjective_map_val_compl hBc hslice (Ψ x0)
      have e2 : i' (Ψ x0) = ⟨x.1, hx'⟩ := hfix x hx hx'
      have key : ∀ (z : K') (h : i' (Ψ x0) = z),
          Surjective (FundamentalGroup.mapOfEq i' h) := by
        rintro z rfl g
        obtain ⟨a, ha⟩ := hsl g
        refine ⟨a, ?_⟩
        rw [← ha]
        obtain ⟨p, rfl⟩ : ∃ p : Path (Ψ x0) (Ψ x0),
            FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p) = a := by
          obtain ⟨p, hp⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath a)
          exact ⟨p, congrArg FundamentalGroup.fromPath hp⟩
        rw [FundamentalGroup.mapOfEq_apply]
        rfl
      exact key _ e2 g
    exact h2.comp (h1.comp ι.symm.surjective)
  · intro q hq q' hq'
    set q1 : Path x0 x0 :=
      { toFun := fun t => ⟨q t, hq t⟩
        continuous_toFun := q.continuous.subtype_mk _
        source' := Subtype.ext q.source
        target' := Subtype.ext q.target } with hq1
    have h1 : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q) =
        ι (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q1)) := by
      change _ = FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk (q1.map i.continuous))
      have e1 : q1.map i.continuous = q := by
        ext t
        rfl
      rw [e1]
    rw [h1]
    change FundamentalGroup.mapOfEq i' (hfix x hx hx')
      (FundamentalGroup.map (Ψ : C((Aᶜ : Set K), (Bᶜ : Set K'))) x0
        (ι.symm (ι (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q1))))) = _
    rw [ι.symm_apply_apply, FundamentalGroup.mapOfEq_apply]
    have e2 : ((q1.map Ψ.continuous).map i'.continuous).cast
        (hfix x hx hx').symm (hfix x hx hx').symm = q' := by
      ext t
      exact (hq' t).symm
    exact congrArg (fun z => FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk z)) e2

omit [T2Space W] in
include e in
theorem exists_joined_notMem_core (hk : 0 < k) (hl : 0 < l) (z : K) :
    ∃ z' : K, z' ∉ coreIn φ K ∧ Joined z z' := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  by_cases hz : z ∈ coreIn φ K
  swap
  · exact ⟨z, hz, Joined.refl z⟩
  obtain ⟨f, hf, hpre, rfl⟩ := exists_chart_core e z hz
  set w : EuclideanSpace ℝ (Fin l) := EuclideanSpace.single ⟨0, hl⟩ 1 with hw
  have hw0 : w ≠ 0 := by
    rw [Ne, hw, PiLp.single_eq_zero_iff]
    exact one_ne_zero
  refine ⟨f (0, w), fun h => hw0 ?_, (PathConnectedSpace.joined (0 : _ × _) (0, w)).map hf.continuous⟩
  have : ((0 : EuclideanSpace ℝ (Fin n)), w) ∈ f ⁻¹' coreIn φ K := h
  rw [hpre] at this
  exact this

include e in
theorem card_zerothHomotopy_lt (hk : 0 < k) (hl : 2 ≤ l) [Finite (ZerothHomotopy K)]
    {a b : EuclideanSpace ℝ (Fin k)} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hab : ¬ Joined (⟨φ (a, 0), e.sheet_mem ha⟩ : K) ⟨φ (b, 0), e.sheet_mem hb⟩) :
    Finite (ZerothHomotopy K') ∧ Nat.card (ZerothHomotopy K') < Nat.card (ZerothHomotopy K) := by
  set A := coreIn φ K with hA
  have hAc : IsClosed A := isClosed_coreIn e
  have hsl := isSliceAt_coreIn e hk hl
  set Ψ : (Aᶜ : Set K) ≃ₜ ((cocoreIn φ K')ᶜ : Set K') := e.homeomorph with hΨ
  set g : ZerothHomotopy (Aᶜ : Set K) → ZerothHomotopy K' :=
    Quotient.map (fun z => (Ψ z).1) fun _ _ h =>
      (show Joined _ _ from h).map (continuous_subtype_val.comp Ψ.continuous) with hg
  set h : ZerothHomotopy (Aᶜ : Set K) → ZerothHomotopy K :=
    Quotient.map Subtype.val fun _ _ h => (show Joined _ _ from h).map continuous_subtype_val
    with hh
  have hbij : Bijective h := by
    constructor
    · intro u v huv
      induction u using Quotient.inductionOn with | h u => ?_
      induction v using Quotient.inductionOn with | h v => ?_
      have hj : Joined u.1 v.1 := Quotient.exact huv
      obtain ⟨r, hr, -⟩ := exists_path_disjoint hAc hsl hj.somePath u.2 v.2
      exact Quotient.sound ⟨⟨⟨fun t => ⟨r t, hr t⟩, r.continuous.subtype_mk _⟩,
        Subtype.ext r.source, Subtype.ext r.target⟩⟩
    · intro u
      induction u using Quotient.inductionOn with | h u => ?_
      obtain ⟨z, hz, hj⟩ := exists_joined_notMem_core e hk (by omega) u
      exact ⟨Quotient.mk _ ⟨z, hz⟩, Quotient.sound hj.symm⟩
  set E := Equiv.ofBijective h hbij with hE
  set F : ZerothHomotopy K → ZerothHomotopy K' := g ∘ E.symm with hF
  have hsurj : Surjective F := by
    refine Surjective.comp (fun u => ?_) E.symm.surjective
    induction u using Quotient.inductionOn with | h u => ?_
    obtain ⟨z, hz, hj⟩ := exists_joined_notMem_cocore e hk (by omega) u
    refine ⟨Quotient.mk _ (Ψ.symm ⟨z, hz⟩), Quotient.sound ?_⟩
    change Joined (Ψ (Ψ.symm ⟨z, hz⟩)).1 u
    rw [Ψ.apply_symm_apply]
    exact hj.symm
  have : Finite (ZerothHomotopy K') := Finite.of_surjective F hsurj
  refine ⟨this, (Nat.card_le_card_of_surjective F hsurj).lt_of_ne fun hcard => ?_⟩
  have hinj : Injective F := (hsurj.bijective_of_nat_card_le hcard.ge).injective
  set v : EuclideanSpace ℝ (Fin l) := EuclideanSpace.single ⟨0, by omega⟩ 1 with hv
  have hv1 : ‖v‖ = 1 := by rw [hv, PiLp.norm_single, norm_one]
  have hv0 : v ≠ 0 := norm_ne_zero_iff.1 (by rw [hv1]; exact one_ne_zero)
  have hout (c : EuclideanSpace ℝ (Fin k)) : φ (c, v) ∉ tube φ := fun ht =>
    ((mem_tube_iff e.injective _).1 ht).2.ne hv1
  have hmem (c : EuclideanSpace ℝ (Fin k)) (hc : ‖c‖ = 1) :
      (⟨φ (c, v), e.sheet_mem hc⟩ : K) ∈ Aᶜ := fun h => hout c (core_subset_tube h)
  set a' : (Aᶜ : Set K) := ⟨_, hmem a ha⟩ with ha'
  set b' : (Aᶜ : Set K) := ⟨_, hmem b hb⟩ with hb'
  have hfoot (c : EuclideanSpace ℝ (Fin k)) (hc : ‖c‖ = 1) :
      Joined (⟨φ (c, 0), e.sheet_mem hc⟩ : K) ⟨φ (c, v), e.sheet_mem hc⟩ :=
    ⟨⟨⟨fun t => ⟨φ (c, (t : ℝ) • v), e.sheet_mem hc⟩,
        (e.isOpenEmbedding.continuous.comp (continuous_const.prodMk
          (continuous_subtype_val.smul continuous_const))).subtype_mk _⟩,
      Subtype.ext (by simp), Subtype.ext (by simp)⟩⟩
  have hF' (z : (Aᶜ : Set K)) : F (h (Quotient.mk _ z)) = g (Quotient.mk _ z) :=
    congrArg g (show E.symm (E (Quotient.mk _ z)) = _ from E.symm_apply_apply _)
  have hab' : h (Quotient.mk _ a') = h (Quotient.mk _ b') := by
    refine hinj ?_
    rw [hF', hF']
    refine Quotient.sound ?_
    change Joined (⟨forward φ (φ (a, v)), _⟩ : K') ⟨forward φ (φ (b, v)), _⟩
    set c : ℝ → EuclideanSpace ℝ (Fin k) := fun t => (1 - t) • a + t • b with hc
    have hcc : Continuous c := by fun_prop
    have hc1 (t : unitInterval) : ‖c t‖ ≤ 1 := by
      have := (convex_closedBall (0 : EuclideanSpace ℝ (Fin k)) 1)
        (mem_closedBall_zero_iff.2 ha.le) (mem_closedBall_zero_iff.2 hb.le)
        (sub_nonneg.2 t.2.2) t.2.1 (sub_add_cancel 1 (t : ℝ))
      exact mem_closedBall_zero_iff.1 this
    have hN (t : unitInterval) : (c t, sheetRadius ‖c t‖ • v) ∈ newSheet k l := by
      refine mem_newSheet.2 ⟨hc1 t, ?_⟩
      rw [norm_smul, Real.norm_of_nonneg sheetRadius_pos.le, hv1, mul_one]
    have hend (d : EuclideanSpace ℝ (Fin k)) (hd : ‖d‖ = 1) :
        φ (d, sheetRadius ‖d‖ • v) = forward φ (φ (d, v)) := by
      rw [forward_of_notMem (hout d), hd, sheetRadius_one, one_smul]
    refine ⟨⟨⟨fun t => ⟨φ (c t, sheetRadius ‖c t‖ • v), e.newSheet_mem (hN t)⟩,
      (e.isOpenEmbedding.continuous.comp ((hcc.comp continuous_subtype_val).prodMk
        ((continuous_sheetRadius.comp (hcc.comp continuous_subtype_val).norm).smul
          continuous_const))).subtype_mk _⟩, Subtype.ext ?_, Subtype.ext ?_⟩⟩
    · have h0 : c 0 = a := by simp [hc]
      change φ (c 0, sheetRadius ‖c 0‖ • v) = _
      rw [h0]
      exact hend a ha
    · have h1 : c 1 = b := by simp [hc]
      change φ (c 1, sheetRadius ‖c 1‖ • v) = _
      rw [h1]
      exact hend b hb
  have hj : Joined a'.1 b'.1 := Quotient.exact hab'
  exact hab ((hfoot a ha).trans (hj.trans (hfoot b hb).symm))

end Exchange

end Novikov.EndCollar
