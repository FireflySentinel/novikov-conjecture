module

public import Novikov.HomotopySphere.Basic
public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
public import Mathlib.Geometry.Manifold.SmoothApprox
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import Mathlib.Topology.MetricSpace.Contracting

@[expose] public section

noncomputable section

open Set Function Metric Topology Filter Module MeasureTheory
open scoped Manifold ContDiff unitInterval NNReal

namespace Novikov.HomotopySphere.Framed

open SmoothCobordism (closedModel IsSmoothOpenEmbedding)

section Glue

variable {T Y V : Type*} [TopologicalSpace T] [TopologicalSpace Y] [TopologicalSpace V]
  [T2Space V]

theorem continuous_extend_param {c : Y → V} (hc : IsOpenEmbedding c) {f : T × Y → Y}
    (hf : Continuous f) {K : Set Y} (hK : IsCompact K) (h0 : ∀ t, ∀ y ∉ K, f (t, y) = y) :
    Continuous fun p : T × V => extend c (fun y => c (f (p.1, y))) id p.2 := by
  refine continuous_iff_continuousAt.2 fun p => ?_
  by_cases hp : p.2 ∈ range c
  · obtain ⟨y, hy⟩ := hp
    have hmap : IsOpenEmbedding (Prod.map (id : T → T) c) := IsOpenEmbedding.id.prodMap hc
    have hp' : p = Prod.map id c (p.1, y) := Prod.ext rfl hy.symm
    rw [hp']
    refine hmap.continuousAt_iff.1 ?_
    have e : (fun p : T × V => extend c (fun y => c (f (p.1, y))) id p.2) ∘ Prod.map id c =
        fun q => c (f q) := funext fun q =>
      hc.injective.extend_apply (fun y => c (f (q.1, y))) id q.2
    rw [e]
    exact (hc.continuous.comp hf).continuousAt
  · have hcl : IsClosed (c '' K) := (hK.image hc.continuous).isClosed
    have h : ∀ᶠ q : T × V in 𝓝 p, extend c (fun y => c (f (q.1, y))) id q.2 = q.2 := by
      filter_upwards [(hcl.isOpen_compl.preimage continuous_snd).mem_nhds
        (fun h => hp (image_subset_range _ _ h))] with q hq
      by_cases hr : q.2 ∈ range c
      · obtain ⟨y, hy⟩ := hr
        rw [← hy, hc.injective.extend_apply,
          h0 _ _ fun hyK => hq ⟨y, hyK, hy⟩]
      · exact extend_apply' _ _ _ hr
    exact continuousAt_snd.congr (h.mono fun _ e => e.symm)

end Glue

section Shift

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def bumpShift (a y : E) : E := y + max 0 (1 - ‖y‖) • a

theorem continuous_bumpShift : Continuous fun p : E × E => bumpShift p.1 p.2 := by
  unfold bumpShift
  fun_prop

theorem bumpShift_of_le {a y : E} (h : 1 ≤ ‖y‖) : bumpShift a y = y := by
  rw [bumpShift, max_eq_left (sub_nonpos.2 h), zero_smul, add_zero]

omit [NormedSpace ℝ E] in
theorem abs_bumpWeight_sub_le (y z : E) : |max 0 (1 - ‖y‖) - max 0 (1 - ‖z‖)| ≤ ‖y - z‖ := by
  refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le (by simp) ?_)
  have e : (1 - ‖y‖) - (1 - ‖z‖) = -(‖y‖ - ‖z‖) := by ring
  rw [e, abs_neg]
  exact abs_norm_sub_norm_le y z

theorem le_norm_bumpShift_sub (a y z : E) :
    (1 - ‖a‖) * ‖y - z‖ ≤ ‖bumpShift a y - bumpShift a z‖ := by
  have e : bumpShift a y - bumpShift a z =
      (y - z) + (max 0 (1 - ‖y‖) - max 0 (1 - ‖z‖)) • a := by
    unfold bumpShift
    rw [sub_smul]
    abel
  have h := norm_le_add_norm_add (y - z) ((max 0 (1 - ‖y‖) - max 0 (1 - ‖z‖)) • a)
  rw [← e, norm_smul, Real.norm_eq_abs] at h
  have h2 := mul_le_mul_of_nonneg_right (abs_bumpWeight_sub_le y z) (norm_nonneg a)
  rw [sub_mul, one_mul, mul_comm ‖a‖]
  linarith

theorem exists_bumpHomeomorph [CompleteSpace E] {a : E} (ha : ‖a‖ < 1) :
    ∃ f : E ≃ₜ E, ⇑f = bumpShift a := by
  have h1 : 0 < 1 - ‖a‖ := sub_pos.2 ha
  have hinj : Injective (bumpShift a) := by
    intro y z h
    have h2 := le_norm_bumpShift_sub a y z
    rw [h, sub_self, norm_zero] at h2
    have h3 : ‖y - z‖ ≤ 0 := by
      by_contra hc
      exact h2.not_gt (mul_pos h1 (not_le.mp hc))
    exact sub_eq_zero.mp (norm_le_zero_iff.mp h3)
  have hsurj : Surjective (bumpShift a) := by
    intro z
    have hg : ContractingWith ‖a‖₊ fun y => z - max 0 (1 - ‖y‖) • a := by
      refine ⟨by exact_mod_cast ha, LipschitzWith.of_dist_le_mul fun y w => ?_⟩
      rw [dist_eq_norm, dist_eq_norm, sub_sub_sub_cancel_left, ← sub_smul, norm_smul,
        Real.norm_eq_abs, coe_nnnorm, mul_comm, abs_sub_comm]
      exact mul_le_mul_of_nonneg_left (abs_bumpWeight_sub_le y w) (norm_nonneg _)
    refine ⟨hg.fixedPoint _, ?_⟩
    have h := hg.fixedPoint_isFixedPt
    change z - max 0 (1 - ‖hg.fixedPoint _‖) • a = hg.fixedPoint _ at h
    change hg.fixedPoint _ + max 0 (1 - ‖hg.fixedPoint _‖) • a = z
    exact (eq_sub_iff_add_eq.mp h.symm)
  set e := Equiv.ofBijective (bumpShift a) ⟨hinj, hsurj⟩ with he
  have hc : Continuous (bumpShift a) :=
    continuous_bumpShift.comp (continuous_const.prodMk continuous_id)
  have hi : Continuous e.symm := by
    refine (LipschitzWith.of_dist_le_mul (K := (1 - ‖a‖).toNNReal⁻¹) fun y z => ?_).continuous
    have h := le_norm_bumpShift_sub a (e.symm y) (e.symm z)
    have hy : bumpShift a (e.symm y) = y := e.apply_symm_apply y
    have hz : bumpShift a (e.symm z) = z := e.apply_symm_apply z
    rw [hy, hz] at h
    rw [dist_eq_norm, dist_eq_norm, NNReal.coe_inv, Real.coe_toNNReal _ h1.le,
      le_inv_mul_iff₀ h1]
    exact h
  exact ⟨⟨e, hc, hi⟩, rfl⟩

end Shift

section Move

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace V] [T2Space V]

theorem exists_move {e : E → V} (he : IsOpenEmbedding e) {a : E} (ha : ‖a‖ < 1) :
    ∃ h : V ≃ₜ V, ContinuousMap.Homotopic (ContinuousMap.id V) ⟨h, h.continuous⟩ ∧
      h (e 0) = e a ∧ ∀ x ∉ range e, h x = x := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨f, hf⟩ := exists_bumpHomeomorph ha
  have hK : IsCompact (closedBall (0 : E) 1) := isCompact_closedBall _ _
  have hfar : ∀ y ∉ closedBall (0 : E) 1, bumpShift a y = y := fun y hy => by
    rw [mem_closedBall_zero_iff, not_le] at hy
    exact bumpShift_of_le hy.le
  have hfs : ∀ y ∉ closedBall (0 : E) 1, f.symm y = y := fun y hy => by
    rw [f.symm_apply_eq, hf, hfar y hy]
  set push : (E → E) → V → V := fun g x => extend e (fun y => e (g y)) id x with hpush
  have hin : ∀ g y, push g (e y) = e (g y) := fun g y => he.injective.extend_apply _ _ _
  have hout : ∀ g, ∀ x ∉ range e, push g x = x := fun g x hx => extend_apply' _ _ _ hx
  have hcomp : ∀ g g' : E → E, (∀ y, g' (g y) = y) → ∀ x, push g' (push g x) = x := by
    intro g g' h x
    by_cases hx : x ∈ range e
    · obtain ⟨y, rfl⟩ := hx
      rw [hin, hin, h]
    · rw [hout g x hx, hout g' x hx]
  have hcont : ∀ g : E → E, Continuous g → (∀ y ∉ closedBall (0 : E) 1, g y = y) →
      Continuous (push g) := by
    intro g hg h0
    have h := continuous_extend_param (T := Unit) he (f := fun p => g p.2)
      (hg.comp continuous_snd) hK fun _ => h0
    exact h.comp (continuous_const (y := ()) |>.prodMk continuous_id)
  set h : V ≃ₜ V :=
    { toFun := push f
      invFun := push f.symm
      left_inv := hcomp f f.symm f.symm_apply_apply
      right_inv := hcomp f.symm f f.apply_symm_apply
      continuous_toFun := hcont f f.continuous fun y hy => by rw [hf]; exact hfar y hy
      continuous_invFun := hcont f.symm f.symm.continuous hfs } with hh
  refine ⟨h, ⟨?_⟩, ?_, fun x hx => hout _ x hx⟩
  · have hF : Continuous fun p : I × V =>
        extend e (fun y => e (bumpShift ((p.1 : ℝ) • a) y)) id p.2 := by
      refine continuous_extend_param he (f := fun q : I × E => bumpShift ((q.1 : ℝ) • a) q.2)
        (continuous_bumpShift.comp
          (((continuous_subtype_val.comp continuous_fst).smul continuous_const).prodMk
            continuous_snd)) hK fun t y hy => ?_
      rw [mem_closedBall_zero_iff, not_le] at hy
      exact bumpShift_of_le hy.le
    refine ⟨⟨fun p => extend e (fun y => e (bumpShift ((p.1 : ℝ) • a) y)) id p.2, hF⟩,
      fun x => ?_, fun x => ?_⟩
    · have e0 : (fun y => e (bumpShift (((0 : I) : ℝ) • a) y)) = e :=
        funext fun y => by simp [bumpShift]
      change extend e (fun y => e (bumpShift (((0 : I) : ℝ) • a) y)) id x = x
      rw [e0]
      by_cases hx : x ∈ range e
      · obtain ⟨y, rfl⟩ := hx
        rw [he.injective.extend_apply]
      · exact extend_apply' _ _ _ hx
    · have e1 : (fun y => e (bumpShift (((1 : I) : ℝ) • a) y)) = fun y => e (f y) :=
        funext fun y => by rw [hf, Set.Icc.coe_one, one_smul]
      change extend e (fun y => e (bumpShift (((1 : I) : ℝ) • a) y)) id x = push f x
      rw [e1]
  · change push f (e 0) = e a
    rw [hin, hf]
    simp [bumpShift]

end Move

section Manifold

variable {n : ℕ} {V : Type*} [TopologicalSpace V]
  [ChartedSpace (ManifoldHalfSpace (n + 1)) V] [IsManifold (manifoldModel (n + 1)) ∞ V]

theorem exists_interiorParam {O : Set V} (hO : IsOpen O)
    (hOi : O ⊆ (manifoldModel (n + 1)).interior V) {x : V} (hx : x ∈ O) :
    ∃ e : EuclideanSpace ℝ (Fin (n + 1)) → V, IsOpenEmbedding e ∧ e 0 = x ∧ range e ⊆ O ∧
      ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) (manifoldModel (n + 1)) ∞ e := by
  set J := manifoldModel (n + 1) with hJ
  set c := extChartAt J x with hc
  set S : Set (Fin (n + 1) → ℝ) := interior c.target ∩ c.symm ⁻¹' O with hS
  have hSo : IsOpen S :=
    ((continuousOn_extChartAt_symm x).mono interior_subset).isOpen_inter_preimage
      isOpen_interior hO
  have hxS : c x ∈ S := by
    refine ⟨?_, ?_⟩
    · exact ModelWithCorners.isInteriorPoint_iff.1 (hOi hx)
    · change c.symm (c x) ∈ O
      rw [extChartAt_to_inv]
      exact hx
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hSo (c x) hxS
  set T : EuclideanSpace ℝ (Fin (n + 1)) ≃L[ℝ] (Fin (n + 1) → ℝ) :=
    EuclideanSpace.equiv (Fin (n + 1)) ℝ with hT
  set ρ : ℝ := r / (‖(T : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] (Fin (n + 1) → ℝ))‖ + 1) with hρ
  have hρ0 : 0 < ρ := div_pos hr (by positivity)
  set a : EuclideanSpace ℝ (Fin (n + 1)) → (Fin (n + 1) → ℝ) := fun y =>
    c x + ρ • T (OpenPartialHomeomorph.univUnitBall y) with ha
  have haS : ∀ y, a y ∈ S := by
    intro y
    refine hball ?_
    have h1 : OpenPartialHomeomorph.univUnitBall y ∈ ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 :=
      OpenPartialHomeomorph.univUnitBall.map_source (mem_univ _)
    rw [mem_ball_zero_iff] at h1
    rw [mem_ball, dist_eq_norm, ha]
    dsimp only
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hρ0.le]
    have h2 := (T : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] (Fin (n + 1) → ℝ)).le_opNorm
      (OpenPartialHomeomorph.univUnitBall y)
    have h3 : ‖T (OpenPartialHomeomorph.univUnitBall y)‖ ≤
        ‖(T : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] (Fin (n + 1) → ℝ))‖ :=
      h2.trans (mul_le_of_le_one_right (norm_nonneg _) h1.le)
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left h3 hρ0.le) ?_
    rw [hρ, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    exact mul_lt_mul_of_pos_left (lt_add_one _) hr
  have hau : IsOpenEmbedding (OpenPartialHomeomorph.univUnitBall :
      EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))) :=
    IsOpenEmbedding.of_continuous_injective_isOpenMap
      (continuousOn_univ.1 (OpenPartialHomeomorph.univUnitBall.continuousOn))
      (injOn_univ.1 (OpenPartialHomeomorph.univUnitBall.injOn))
      fun U hU => OpenPartialHomeomorph.univUnitBall.isOpen_image_of_subset_source hU
        (subset_univ _)
  have haoe : IsOpenEmbedding a := by
    have h := ((Homeomorph.addLeft (c x)).isOpenEmbedding.comp
      ((Homeomorph.smulOfNeZero ρ hρ0.ne').isOpenEmbedding.comp
        (T.toHomeomorph.isOpenEmbedding.comp hau)))
    exact h
  set e : EuclideanSpace ℝ (Fin (n + 1)) → V := c.symm ∘ a with he
  have htar : ∀ y, a y ∈ c.target := fun y => interior_subset (haS y).1
  have hopen : ∀ U : Set (Fin (n + 1) → ℝ), IsOpen U → U ⊆ interior c.target →
      IsOpen (c.symm '' U) := by
    intro U hU hsub
    have e1 : c.symm '' U = c.source ∩ c ⁻¹' U := by
      ext p
      constructor
      · rintro ⟨z, hz, rfl⟩
        have hzt := interior_subset (hsub hz)
        refine ⟨c.map_target hzt, ?_⟩
        change c (c.symm z) ∈ U
        rwa [c.right_inv hzt]
      · rintro ⟨hp, hpU⟩
        exact ⟨c p, hpU, c.left_inv hp⟩
    rw [e1, hc, extChartAt_source]
    exact (continuousOn_extChartAt x |>.mono (by rw [extChartAt_source])).isOpen_inter_preimage
      (chartAt _ x).open_source hU
  have heo : IsOpenEmbedding e := by
    refine IsOpenEmbedding.of_continuous_injective_isOpenMap
      ((continuousOn_extChartAt_symm x).comp_continuous haoe.continuous htar)
      (fun y z h => haoe.injective (c.symm.injOn (htar y) (htar z) h)) fun U hU => ?_
    rw [he, image_comp]
    exact hopen _ (haoe.isOpenMap _ hU) (image_subset_iff.2 fun y _ => (haS y).1)
  refine ⟨e, heo, ?_, range_subset_iff.2 fun y => (haS y).2, ?_⟩
  · have h0 : a 0 = c x := by
      simp [ha, OpenPartialHomeomorph.univUnitBall_apply_zero]
    change c.symm (a 0) = x
    rw [h0, extChartAt_to_inv]
  · have has : ContDiff ℝ ∞ a :=
      contDiff_const.add ((T.contDiff.comp OpenPartialHomeomorph.contDiff_univUnitBall).const_smul ρ)
    exact (contMDiffOn_extChartAt_symm x).comp_contMDiff has.contMDiff htar

end Manifold

section Collar

variable {n : ℕ} {V : Type*} [TopologicalSpace V] [T2Space V]
  [ChartedSpace (ManifoldHalfSpace (n + 1)) V] {B : Type*} [TopologicalSpace B]
  [CompactSpace B] {c : B × ℝ≥0 → V}

theorem exists_collarPush (hc : IsOpenEmbedding c)
    (hb : ∀ x, x ∈ (manifoldModel (n + 1)).boundary V ↔ ∃ b, c (b, 0) = x) :
    ∃ push : C(I × V, V), (∀ x, push (0, x) = x) ∧
      (∀ x b r, r < 1 → push (1, x) ≠ c (b, r)) ∧
      (∀ x, x ∈ (manifoldModel (n + 1)).interior V →
        ∀ t, push (t, x) ∈ (manifoldModel (n + 1)).interior V) ∧
      ∀ x, push (1, x) ∈ (manifoldModel (n + 1)).interior V := by
  set f : I × (B × ℝ≥0) → B × ℝ≥0 := fun q =>
    (q.2.1, q.2.2 + Real.toNNReal q.1 * (1 - q.2.2)) with hf
  have hfc : Continuous f := by
    refine (continuous_fst.comp continuous_snd).prodMk ?_
    exact (continuous_snd.comp continuous_snd).add
      ((continuous_real_toNNReal.comp (continuous_subtype_val.comp continuous_fst)).mul
        (continuous_const.sub (continuous_snd.comp continuous_snd)))
  set K : Set (B × ℝ≥0) := univ ×ˢ Iic 1 with hK
  have hKc : IsCompact K := by
    have h : IsCompact (Iic (1 : ℝ≥0)) := by
      have e : Iic (1 : ℝ≥0) = Icc 0 1 := by
        ext r
        simp
      rw [e]
      exact isCompact_Icc
    exact isCompact_univ.prod h
  have h0 : ∀ t : I, ∀ y ∉ K, f (t, y) = y := by
    intro t y hy
    have h1 : 1 ≤ y.2 := by
      by_contra hc'
      exact hy ⟨mem_univ _, (not_le.mp hc').le⟩
    refine Prod.ext rfl ?_
    change y.2 + Real.toNNReal t * (1 - y.2) = y.2
    rw [tsub_eq_zero_of_le h1, mul_zero, add_zero]
  set push : C(I × V, V) := ⟨fun p => extend c (fun y => c (f (p.1, y))) id p.2,
    continuous_extend_param hc hfc hKc h0⟩ with hpush
  have hin : ∀ t y, push (t, c y) = c (f (t, y)) := fun t y =>
    hc.injective.extend_apply (fun y => c (f (t, y))) id y
  have hout : ∀ t x, x ∉ range c → push (t, x) = x := fun t x hx =>
    extend_apply' (fun y => c (f (t, y))) id x hx
  have hint : ∀ b r, c (b, r) ∈ (manifoldModel (n + 1)).interior V ↔ 0 < r := by
    intro b r
    refine ((manifoldModel (n + 1)).isInteriorPoint_iff_not_isBoundaryPoint _).trans ?_
    change c (b, r) ∉ (manifoldModel (n + 1)).boundary V ↔ 0 < r
    rw [hb, pos_iff_ne_zero]
    refine not_congr ⟨fun ⟨b', h⟩ => (Prod.mk.inj (hc.injective h)).2.symm, fun h => ?_⟩
    exact ⟨b, by rw [h]⟩
  have hf1 : ∀ y : B × ℝ≥0, 1 ≤ (f (1, y)).2 := by
    intro y
    change 1 ≤ y.2 + Real.toNNReal ((1 : I) : ℝ) * (1 - y.2)
    rw [Set.Icc.coe_one, Real.toNNReal_one, one_mul]
    exact le_add_tsub
  have hnotb : ∀ x ∉ range c, x ∈ (manifoldModel (n + 1)).interior V := by
    intro x hx
    refine ((manifoldModel (n + 1)).isInteriorPoint_iff_not_isBoundaryPoint _).2 ?_
    change x ∉ (manifoldModel (n + 1)).boundary V
    rw [hb]
    rintro ⟨b, h⟩
    exact hx ⟨_, h⟩
  refine ⟨push, fun x => ?_, fun x b r hr h => ?_, fun x hx t => ?_, fun x => ?_⟩
  · by_cases hx : x ∈ range c
    · obtain ⟨y, rfl⟩ := hx
      rw [hin]
      refine congrArg c (Prod.ext rfl ?_)
      change y.2 + Real.toNNReal ((0 : I) : ℝ) * (1 - y.2) = y.2
      rw [Set.Icc.coe_zero, Real.toNNReal_zero, zero_mul, add_zero]
    · exact hout _ _ hx
  · by_cases hx : x ∈ range c
    · obtain ⟨y, rfl⟩ := hx
      rw [hin] at h
      have h1 := hf1 y
      rw [hc.injective h] at h1
      exact hr.not_ge h1
    · rw [hout _ _ hx] at h
      exact hx ⟨_, h.symm⟩
  · by_cases hxr : x ∈ range c
    · obtain ⟨⟨b, r⟩, rfl⟩ := hxr
      rw [hin]
      have h1 := (hint b r).1 hx
      exact (hint _ _).2 (lt_of_lt_of_le h1 le_self_add)
    · rw [hout _ _ hxr]
      exact hx
  · by_cases hxr : x ∈ range c
    · obtain ⟨y, rfl⟩ := hxr
      rw [hin]
      exact (hint _ _).2 (lt_of_lt_of_le one_pos (hf1 y))
    · rw [hout _ _ hxr]
      exact hnotb x hxr

end Collar

section Points

variable {n : ℕ} {V : Type*} [TopologicalSpace V] [T2Space V]
  [ChartedSpace (ManifoldHalfSpace (n + 1)) V] [IsManifold (manifoldModel (n + 1)) ∞ V]

theorem isPreconnected_sdiff_singleton (hn : 1 ≤ n) {U : Set V} (hU : IsOpen U)
    (hUi : U ⊆ (manifoldModel (n + 1)).interior V) (hUc : IsPreconnected U) (p : V) :
    IsPreconnected (U \ {p}) := by
  by_cases hp : p ∈ U
  swap
  · rwa [sdiff_singleton_eq_self hp]
  obtain ⟨e, he, he0, hsub, -⟩ := exists_interiorParam hU hUi hp
  set N : Set V := e '' {0}ᶜ with hN
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin (n + 1))) := by
    rw [← finrank_eq_rank, finrank_euclideanSpace_fin]
    exact_mod_cast Nat.succ_lt_succ (by omega : 0 < n)
  have hNc : IsPreconnected N :=
    ((isPathConnected_compl_singleton_of_one_lt_rank hrank 0).isConnected.isPreconnected).image
      _ he.continuous.continuousOn
  have hNU : N ⊆ U \ {p} := by
    rintro _ ⟨y, hy, rfl⟩
    refine ⟨hsub (mem_range_self _), fun h => hy (he.injective ?_)⟩
    rw [he0]
    exact h
  have main : ∀ u v : Set V, IsOpen u → IsOpen v → U \ {p} ⊆ u ∪ v → (U \ {p} ∩ u).Nonempty →
      (U \ {p} ∩ v).Nonempty → N ⊆ u → (U \ {p} ∩ (u ∩ v)).Nonempty := by
    intro u v hu hv hcov hau hav hNu
    have h := hUc (u ∪ range e) (v \ {p}) (hu.union he.isOpen_range) (hv.sdiff isClosed_singleton)
      (fun x hx => ?_) (hau.mono fun x hx => ⟨hx.1.1, Or.inl hx.2⟩)
      (hav.mono fun x hx => ⟨hx.1.1, hx.2, hx.1.2⟩)
    · obtain ⟨x, hxU, hxu, hxv, hxp⟩ := h
      refine ⟨x, ⟨hxU, hxp⟩, ?_, hxv⟩
      rcases hxu with h | ⟨y, rfl⟩
      · exact h
      · refine hNu ⟨y, fun h0 => hxp ?_, rfl⟩
        rw [mem_singleton_iff] at h0
        rw [h0, he0]
        rfl
    · by_cases hxp : x = p
      · exact Or.inl (Or.inr ⟨0, he0.trans hxp.symm⟩)
      · rcases hcov ⟨hx, hxp⟩ with h | h
        · exact Or.inl (Or.inl h)
        · exact Or.inr ⟨h, hxp⟩
  intro u v hu hv hcov hau hav
  by_cases h1 : (N ∩ u).Nonempty
  · by_cases h2 : (N ∩ v).Nonempty
    · exact (hNc u v hu hv (hNU.trans hcov) h1 h2).mono fun x hx => ⟨hNU hx.1, hx.2⟩
    · refine main u v hu hv hcov hau hav fun x hx => ?_
      rcases hcov (hNU hx) with h | h
      · exact h
      · exact (h2 ⟨x, hx, h⟩).elim
  · rw [inter_comm u]
    rw [union_comm] at hcov
    refine main v u hv hu hcov hav hau fun x hx => ?_
    rcases hcov (hNU hx) with h | h
    · exact h
    · exact (h1 ⟨x, hx, h⟩).elim

theorem isPreconnected_sdiff_finite (hn : 1 ≤ n) {U : Set V} (hU : IsOpen U)
    (hUi : U ⊆ (manifoldModel (n + 1)).interior V) (hUc : IsPreconnected U) {F : Set V}
    (hF : F.Finite) : IsPreconnected (U \ F) := by
  induction F, hF using Set.Finite.induction_on with
  | empty => rwa [sdiff_empty]
  | @insert p F _ hF ih =>
    have e : U \ insert p F = (U \ F) \ {p} := by
      rw [sdiff_sdiff, union_singleton]
    rw [e]
    exact isPreconnected_sdiff_singleton hn (hU.sdiff hF.isClosed) (sdiff_subset.trans hUi) ih p

def Movable (F : Set V) (h : V ≃ₜ V) : Prop :=
  ContinuousMap.Homotopic (ContinuousMap.id V) ⟨h, h.continuous⟩ ∧ (∀ x ∈ F, h x = x) ∧
    ∀ x ∈ (manifoldModel (n + 1)).boundary V, h x = x

omit [T2Space V] [IsManifold (manifoldModel (n + 1)) ∞ V] in
theorem Movable.trans {F : Set V} {g h : V ≃ₜ V} (hg : Movable (n := n) F g)
    (hh : Movable (n := n) F h) : Movable (n := n) F (g.trans h) := by
  refine ⟨?_, fun x hx => ?_, fun x hx => ?_⟩
  · have h1 := hh.1.comp hg.1
    rw [ContinuousMap.id_comp] at h1
    exact h1
  · rw [Homeomorph.trans_apply, hg.2.1 x hx, hh.2.1 x hx]
  · rw [Homeomorph.trans_apply, hg.2.2 x hx, hh.2.2 x hx]

omit [T2Space V] [IsManifold (manifoldModel (n + 1)) ∞ V] in
theorem Movable.symm {F : Set V} {g : V ≃ₜ V} (hg : Movable (n := n) F g) :
    Movable (n := n) F g.symm := by
  refine ⟨?_, fun x hx => ?_, fun x hx => ?_⟩
  · have h := (ContinuousMap.Homotopic.refl ⟨g.symm, g.symm.continuous⟩).comp hg.1
    have e1 : (⟨g.symm, g.symm.continuous⟩ : C(V, V)).comp ⟨g, g.continuous⟩ =
        ContinuousMap.id V := ContinuousMap.ext g.symm_apply_apply
    rw [e1] at h
    exact h.symm
  · rw [g.symm_apply_eq, hg.2.1 x hx]
  · rw [g.symm_apply_eq, hg.2.2 x hx]

theorem exists_movable (hn : 1 ≤ n) (hc : IsPreconnected ((manifoldModel (n + 1)).interior V))
    {F : Set V} (hF : F.Finite) {y z : V}
    (hy : y ∈ (manifoldModel (n + 1)).interior V \ F)
    (hz : z ∈ (manifoldModel (n + 1)).interior V \ F) :
    ∃ h : V ≃ₜ V, Movable (n := n) F h ∧ h y = z := by
  have hio : IsOpen ((manifoldModel (n + 1)).interior V) :=
    (manifoldModel (n + 1)).isOpen_interior (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  have hpre := isPreconnected_sdiff_finite hn hio subset_rfl hc hF
  have hsymm : ∀ a b : V, (∃ h : V ≃ₜ V, Movable (n := n) F h ∧ h a = b) →
      ∃ h : V ≃ₜ V, Movable (n := n) F h ∧ h b = a := fun a b ⟨g, hg, hga⟩ =>
    ⟨g.symm, hg.symm, by rw [g.symm_apply_eq, hga]⟩
  refine hpre.induction₂' (fun a b => ∃ h : V ≃ₜ V, Movable (n := n) F h ∧ h a = b)
    (fun w hw => ?_) (fun a b d _ _ _ ⟨g, hg, hga⟩ ⟨h, hh, hhb⟩ => ?_) hy hz
  · obtain ⟨e, he, he0, hsub, -⟩ := exists_interiorParam (n := n)
      (hio.sdiff hF.isClosed) sdiff_subset hw
    have hN : e '' ball 0 1 ∈ 𝓝 w :=
      (he.isOpenMap _ isOpen_ball).mem_nhds ⟨0, mem_ball_self one_pos, he0⟩
    refine mem_of_superset (mem_nhdsWithin_of_mem_nhds hN) ?_
    rintro _ ⟨a, ha, rfl⟩
    rw [mem_ball_zero_iff] at ha
    obtain ⟨h, hH, h0, hfix⟩ := exists_move he ha
    have key : ∃ h : V ≃ₜ V, Movable (n := n) F h ∧ h w = e a := by
      refine ⟨h, ⟨hH, fun x hx => hfix x fun hr => (hsub hr).2 hx, fun x hx => hfix x fun hr => ?_⟩,
        he0 ▸ h0⟩
      exact ((ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint x).1 (hsub hr).1) hx
    exact ⟨key, hsymm _ _ key⟩
  · exact ⟨g.trans h, hg.trans hh, by rw [Homeomorph.trans_apply, hga, hhb]⟩

theorem exists_movable_into (hn : 1 ≤ n)
    (hc : IsPreconnected ((manifoldModel (n + 1)).interior V)) {U : Set V} (hU : IsOpen U)
    (hUne : (U ∩ (manifoldModel (n + 1)).interior V).Nonempty) {Z : Set V} (hZ : Z.Finite)
    (hZi : Z ⊆ (manifoldModel (n + 1)).interior V) :
    ∃ h : V ≃ₜ V, Movable (n := n) ∅ h ∧ ∀ z ∈ Z, h z ∈ U := by
  have hio : IsOpen ((manifoldModel (n + 1)).interior V) :=
    (manifoldModel (n + 1)).isOpen_interior (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  have hint : ∀ h : V ≃ₜ V, Movable (n := n) ∅ h → ∀ x ∈ (manifoldModel (n + 1)).interior V,
      h x ∈ (manifoldModel (n + 1)).interior V := by
    intro h hh x hx
    refine (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).2 fun hb => ?_
    have e : h x = x := h.injective (hh.2.2 _ hb)
    rw [e] at hb
    exact (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint x).1 hx hb
  induction Z, hZ using Set.Finite.induction_on with
  | empty => exact ⟨Homeomorph.refl V, ⟨ContinuousMap.Homotopic.refl _, by simp, fun _ _ => rfl⟩,
      by simp⟩
  | @insert z Z hzZ hZ ih =>
    obtain ⟨g, hg, hgU⟩ := ih ((subset_insert _ _).trans hZi)
    set F : Set V := g '' Z with hF
    have hFf : F.Finite := hZ.image _
    obtain ⟨w, hwU, hwF⟩ : ∃ w ∈ U ∩ (manifoldModel (n + 1)).interior V, w ∉ F := by
      obtain ⟨u, hu⟩ := hUne
      obtain ⟨e, he, -, hsub, -⟩ := exists_interiorParam (n := n) (hU.inter hio)
        inter_subset_right hu
      have hinf : (range e).Infinite := infinite_range_of_injective he.injective
      obtain ⟨w, hw, hwF⟩ := (hinf.sdiff hFf).nonempty
      exact ⟨w, hsub hw, hwF⟩
    have hgz : g z ∈ (manifoldModel (n + 1)).interior V \ F := by
      refine ⟨hint g hg z (hZi (mem_insert _ _)), ?_⟩
      rintro ⟨y, hy, e⟩
      exact hzZ (g.injective e ▸ hy)
    obtain ⟨h, hh, hhz⟩ := exists_movable hn hc hFf hgz ⟨hwU.2, hwF⟩
    have hh' : Movable (n := n) ∅ h := ⟨hh.1, by simp, hh.2.2⟩
    refine ⟨g.trans h, hg.trans hh', fun y hy => ?_⟩
    rw [Homeomorph.trans_apply]
    rcases mem_insert_iff.mp hy with rfl | hy
    · rw [hhz]
      exact hwU.1
    · rw [hh.2.1 _ (mem_image_of_mem _ hy)]
      exact hgU y hy

end Points

section Sphere

variable {X F : Type*} [TopologicalSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F]

def normalized (f : C(X, F)) (hf : ∀ x, f x ≠ 0) : C(X, sphere (0 : F) 1) :=
  ⟨fun x => ⟨‖f x‖⁻¹ • f x, mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm (hf x))⟩,
    ((f.continuous.norm.inv₀ fun x => norm_ne_zero_iff.2 (hf x)).smul f.continuous).subtype_mk _⟩

theorem homotopic_normalized {f g : C(X, F)} (hf : ∀ x, f x ≠ 0) (hg : ∀ x, g x ≠ 0)
    (h : ∀ x, ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) • f x + t • g x ≠ 0) :
    ContinuousMap.Homotopic (normalized f hf) (normalized g hg) := by
  let G : C(I × X, F) := ⟨fun p => (1 - (p.1 : ℝ)) • f p.2 + (p.1 : ℝ) • g p.2, by fun_prop⟩
  have hG : ∀ p, G p ≠ 0 := fun p => h p.2 _ p.1.2
  refine ⟨⟨normalized G hG, fun x => ?_, fun x => ?_⟩⟩
  · have e : G (0, x) = f x := by
      change (1 - ((0 : I) : ℝ)) • f x + ((0 : I) : ℝ) • g x = f x
      rw [Set.Icc.coe_zero, sub_zero, one_smul, zero_smul, add_zero]
    refine Subtype.ext ?_
    change ‖G (0, x)‖⁻¹ • G (0, x) = ‖f x‖⁻¹ • f x
    rw [e]
  · have e : G (1, x) = g x := by
      change (1 - ((1 : I) : ℝ)) • f x + ((1 : I) : ℝ) • g x = g x
      rw [Set.Icc.coe_one, sub_self, zero_smul, one_smul, zero_add]
    refine Subtype.ext ?_
    change ‖G (1, x)‖⁻¹ • G (1, x) = ‖g x‖⁻¹ • g x
    rw [e]

end Sphere

section Critical

variable {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem measure_image_critical (μ : Measure F) [μ.IsAddHaarMeasure] {h : F → F} {s : Set F}
    (hd : ∀ z ∈ s, DifferentiableAt ℝ h z) (h0 : ∀ z ∈ s, (fderiv ℝ h z).det = 0) :
    μ (h '' s) = 0 :=
  addHaar_image_eq_zero_of_det_fderivWithin_eq_zero μ (f' := fderiv ℝ h)
    (fun z hz => (hd z hz).hasFDerivAt.hasFDerivWithinAt) h0

omit [MeasurableSpace F] [BorelSpace F] in
theorem det_fderiv_comp_eq_zero {m : G → F} {Q : F →L[ℝ] G} {z k : F} (hk : k ≠ 0) (hQ : Q k = 0)
    (hm : DifferentiableAt ℝ m (Q z)) : (fderiv ℝ (m ∘ Q) z).det = 0 := by
  by_contra h
  refine hk (((fderiv ℝ (m ∘ Q) z).toContinuousLinearEquivOfDetNeZero h).injective ?_)
  rw [map_zero]
  change fderiv ℝ (m ∘ Q) z k = 0
  rw [fderiv_comp z hm Q.differentiableAt, Q.fderiv]
  change fderiv ℝ m (Q z) (Q k) = 0
  rw [hQ, map_zero]

end Critical

section Boundary

variable {n : ℕ} {V : Type*} [TopologicalSpace V] [T2Space V] [SecondCountableTopology V]
  [CompactSpace V] [ChartedSpace (ManifoldHalfSpace (n + 1)) V]
  [IsManifold (manifoldModel (n + 1)) ∞ V] {B : Type*} [TopologicalSpace B] [T2Space B]
  [CompactSpace B] [ChartedSpace (Fin n → ℝ) B] [IsManifold (closedModel n) ∞ B]

theorem exists_homotopy_const_of_boundary (hn : 1 ≤ n) [ConnectedSpace V] [Nonempty B]
    {β : B → V}
    (hβ : Manifold.IsSmoothEmbedding (closedModel n) (manifoldModel (n + 1)) ∞ β)
    (hr : range β = (manifoldModel (n + 1)).boundary V)
    (u : C(V, EuclideanSpace ℝ (Fin (n + 2)))) (hu : ∀ x, ‖u x‖ = 1) :
    ∃ (v : EuclideanSpace ℝ (Fin (n + 2))) (H : C(I × V, EuclideanSpace ℝ (Fin (n + 2)))),
      (∀ p, ‖H p‖ = 1) ∧ (∀ x, H (0, x) = v) ∧ ∀ x, H (1, x) = u x := by
  obtain ⟨κ, hκ, hκ0⟩ := exists_collar hβ (le_of_eq hr)
  set c : B × ℝ≥0 → V := κ ∘ Prod.map id halfLineHomeomorph with hcdef
  have hc : IsOpenEmbedding c :=
    hκ.isOpenEmbedding.comp (IsOpenEmbedding.id.prodMap halfLineHomeomorph.isOpenEmbedding)
  have hc0 : ∀ b, c (b, 0) = β b := hκ0
  have hb : ∀ x, x ∈ (manifoldModel (n + 1)).boundary V ↔ ∃ b, c (b, 0) = x := by
    intro x
    rw [← hr]
    exact exists_congr fun b => by rw [hc0]
  obtain ⟨push, hpush0, hpushc, hpushi, hpush1⟩ := exists_collarPush hc hb
  set W : Set V := (manifoldModel (n + 1)).interior V with hW
  have hWo : IsOpen W := (manifoldModel (n + 1)).isOpen_interior (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  set end₁ : C(V, V) := push.comp ⟨fun x => ((1 : I), x), by fun_prop⟩ with hend₁
  have hWc : IsPreconnected W := by
    obtain ⟨x₀⟩ : Nonempty V := inferInstance
    refine isPreconnected_of_forall (end₁ x₀) fun y hy => ?_
    refine ⟨range end₁ ∪ range fun t : I => push (t, y), union_subset ?_ ?_, Or.inl ⟨x₀, rfl⟩,
      Or.inr ⟨0, hpush0 y⟩, ?_⟩
    · exact range_subset_iff.2 hpush1
    · exact range_subset_iff.2 fun t => hpushi y hy t
    · exact IsPreconnected.union (end₁ y) ⟨y, rfl⟩ ⟨1, rfl⟩ (isPreconnected_range end₁.continuous)
        (isPreconnected_range (by fun_prop))
  obtain ⟨g, hg, -⟩ := u.continuous.exists_contMDiff_approx (manifoldModel (n + 1)) (⊤ : ℕ∞)
    (ε := fun _ => 1 / 2) continuous_const fun _ => by norm_num
  have hnear : ∀ x, ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) • u x + t • g x ≠ 0 := by
    intro x t ht h
    have h1 : (1 - t) • u x + t • g x - u x = t • (g x - u x) := by module
    have h2 : ‖u x‖ = t * ‖g x - u x‖ := by
      have := congrArg norm h1
      rwa [h, zero_sub, norm_neg, norm_smul, Real.norm_of_nonneg ht.1] at this
    rw [hu x] at h2
    have h3 : ‖g x - u x‖ < 1 / 2 := by
      rw [← dist_eq_norm]
      exact hg x
    nlinarith [ht.2, norm_nonneg (g x - u x)]
  have hg0 : ∀ x, g x ≠ 0 := fun x => by
    have := hnear x 1 (by simp)
    simpa using this
  have hrange : 1 < Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) := by
    rw [finrank_euclideanSpace_fin]
    omega
  set L : EuclideanSpace ℝ (Fin (n + 2)) ≃L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) × ℝ :=
    ContinuousLinearEquiv.ofFinrankEq (by simp) with hL
  have hparam : ∀ x : W, ∃ e : EuclideanSpace ℝ (Fin (n + 1)) → V, IsOpenEmbedding e ∧
      e 0 = x ∧ range e ⊆ W ∧
        ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) (manifoldModel (n + 1)) ∞ e :=
    fun x => exists_interiorParam hWo subset_rfl x.2
  choose e he he0 heW hes using hparam
  obtain ⟨S, hS, hcov⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun x : W => e x '' ball 0 1) fun x => (he x).isOpenMap _ isOpen_ball
  set h : W → EuclideanSpace ℝ (Fin (n + 2)) → EuclideanSpace ℝ (Fin (n + 2)) :=
    fun x z => (L z).2 • g (e x (L z).1) with hh
  have hge : ∀ x : W, ContDiff ℝ ∞ fun y => g (e x y) := fun x =>
    (g.contMDiff.comp (hes x)).contDiff
  have hhd : ∀ x : W, ContDiff ℝ ∞ (h x) := fun x =>
    (contDiff_snd.comp L.contDiff).smul ((hge x).comp (contDiff_fst.comp L.contDiff))
  set C : W → Set (EuclideanSpace ℝ (Fin (n + 2))) := fun x =>
    {z | (fderiv ℝ (h x) z).det = 0} with hC
  set P : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] (Fin n → ℝ) :=
    ContinuousLinearMap.pi fun i => (ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin (n + 1) => ℝ) i.castSucc).comp
      (EuclideanSpace.equiv (Fin (n + 1)) ℝ : _ →L[ℝ] (Fin (n + 1) → ℝ)) with hP
  have hPs : Surjective P := by
    intro y
    refine ⟨(EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm (Fin.snoc y 0), funext fun i => ?_⟩
    change (EuclideanSpace.equiv (Fin (n + 1)) ℝ
      ((EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm (Fin.snoc y 0))) i.castSucc = y i
    rw [ContinuousLinearEquiv.apply_symm_apply, Fin.snoc_castSucc]
  obtain ⟨k₀, hk₀, hPk⟩ : ∃ k₀ : EuclideanSpace ℝ (Fin (n + 1)), k₀ ≠ 0 ∧ P k₀ = 0 := by
    refine ⟨(EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm (Pi.single (Fin.last n) 1), ?_, ?_⟩
    · intro h0
      have h1 := congrArg (EuclideanSpace.equiv (Fin (n + 1)) ℝ) h0
      rw [ContinuousLinearEquiv.apply_symm_apply, map_zero] at h1
      have h2 := congrFun h1 (Fin.last n)
      rw [Pi.single_eq_same] at h2
      exact one_ne_zero h2
    · funext i
      change (EuclideanSpace.equiv (Fin (n + 1)) ℝ
        ((EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm (Pi.single (Fin.last n) 1))) i.castSucc = 0
      rw [ContinuousLinearEquiv.apply_symm_apply, Pi.single_eq_of_ne (Fin.castSucc_lt_last i).ne]
  set Lc : EuclideanSpace ℝ (Fin (n + 2)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) × ℝ :=
    (L : EuclideanSpace ℝ (Fin (n + 2)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) × ℝ) with hLc
  set Q : EuclideanSpace ℝ (Fin (n + 2)) →L[ℝ] (Fin n → ℝ) × ℝ :=
    (P.comp ((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin (n + 1))) ℝ).comp Lc)).prod
      ((ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin (n + 1))) ℝ).comp Lc) with hQ
  obtain ⟨T, hT⟩ := isCompact_univ.elim_nhds_subcover
    (fun b : B => (chartAt (Fin n → ℝ) b).source) fun b _ =>
      (chartAt (Fin n → ℝ) b).open_source.mem_nhds (mem_chart_source _ b)
  set m : B → (Fin n → ℝ) × ℝ → EuclideanSpace ℝ (Fin (n + 2)) := fun b q =>
    q.2 • g (β ((chartAt (Fin n → ℝ) b).symm q.1)) with hm
  set D : B → Set (EuclideanSpace ℝ (Fin (n + 2))) := fun b =>
    {z | (Q z).1 ∈ (chartAt (Fin n → ℝ) b).target} with hD
  have hβs : ContMDiff (closedModel n) (manifoldModel (n + 1)) ∞ β := hβ.isImmersion.contMDiff
  have hmd : ∀ b : B, ∀ q : (Fin n → ℝ) × ℝ, q.1 ∈ (chartAt (Fin n → ℝ) b).target →
      DifferentiableAt ℝ (m b) q := by
    intro b q hq
    have h1 : ContMDiffOn (closedModel n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 2))) ∞
        (fun y => g (β ((chartAt (Fin n → ℝ) b).symm y))) (chartAt (Fin n → ℝ) b).target :=
      (g.contMDiff.comp hβs).comp_contMDiffOn
        (contMDiffOn_chart_symm (x := b))
    have h2 : DifferentiableAt ℝ (fun y => g (β ((chartAt (Fin n → ℝ) b).symm y))) q.1 :=
      ((contMDiffOn_iff_contDiffOn.1 h1).contDiffAt
        ((chartAt (Fin n → ℝ) b).open_target.mem_nhds hq)).differentiableAt (by simp)
    exact differentiableAt_snd.smul (h2.comp q differentiableAt_fst)
  have hnullD : ∀ b : B, volume ((m b ∘ Q) '' D b) = 0 := by
    intro b
    refine measure_image_critical volume (fun z hz => ?_) fun z hz => ?_
    · exact (hmd b (Q z) hz).comp z Q.differentiableAt
    · refine det_fderiv_comp_eq_zero (k := L.symm (k₀, 0)) ?_ ?_ (hmd b (Q z) hz)
      · intro h0
        have h1 := congrArg L h0
        rw [ContinuousLinearEquiv.apply_symm_apply, map_zero] at h1
        exact hk₀ (Prod.mk.inj h1).1
      · change (P (L (L.symm (k₀, 0))).1, (L (L.symm (k₀, 0))).2) = 0
        rw [ContinuousLinearEquiv.apply_symm_apply, hPk]
        rfl
  have hnullC : ∀ x : W, volume (h x '' C x) = 0 := fun x =>
    measure_image_critical volume (fun z _ => (hhd x).differentiable (by simp) z) fun _ hz => hz
  obtain ⟨w, hw⟩ : ∃ w, w ∉ {0} ∪ (⋃ x ∈ S, h x '' C x) ∪ ⋃ b ∈ T, (m b ∘ Q) '' D b := by
    have hnull : volume ({0} ∪ (⋃ x ∈ S, h x '' C x) ∪ ⋃ b ∈ T, (m b ∘ Q) '' D b) = 0 := by
      refine measure_union_null (measure_union_null (measure_singleton _) ?_) ?_
      · exact (measure_biUnion_null_iff hS).2 fun x _ => hnullC x
      · exact (measure_biUnion_null_iff T.countable_toSet).2 fun b _ => hnullD b
    by_contra hc'
    push Not at hc'
    rw [eq_univ_of_forall hc'] at hnull
    exact NeZero.ne (volume : Measure (EuclideanSpace ℝ (Fin (n + 2))))
      (Measure.measure_univ_eq_zero.1 hnull)
  have hw0 : w ≠ 0 := fun h0 => hw (Or.inl (Or.inl h0))
  set Z : Set V := {x | ‖w‖ • g x = ‖g x‖ • w} with hZ
  have hZs : ∀ x ∈ Z, (‖w‖ / ‖g x‖) • g x = w := by
    intro x hx
    rw [div_eq_inv_mul, ← smul_smul, hx, inv_smul_smul₀ (norm_ne_zero_iff.2 (hg0 x))]
  have hZc : IsClosed Z := isClosed_eq (g.contMDiff.continuous.const_smul ‖w‖)
    (g.contMDiff.continuous.norm.smul continuous_const)
  have hZW : Z ⊆ W := by
    intro x hx
    refine ((manifoldModel (n + 1)).isInteriorPoint_iff_not_isBoundaryPoint x).2 fun hxb => ?_
    have hxb' : x ∈ range β := by
      rw [hr]
      exact hxb
    obtain ⟨b, rfl⟩ := hxb'
    obtain ⟨b', hb', hbs⟩ : ∃ b' ∈ T, b ∈ (chartAt (Fin n → ℝ) b').source := by
      have h1 := hT.2 (mem_univ b)
      simp only [mem_iUnion] at h1
      obtain ⟨b', hb', h2⟩ := h1
      exact ⟨b', hb', h2⟩
    obtain ⟨k, hk⟩ := hPs (chartAt (Fin n → ℝ) b' b)
    set z := L.symm (k, ‖w‖ / ‖g (β b)‖) with hz
    have hQz : Q z = (chartAt (Fin n → ℝ) b' b, ‖w‖ / ‖g (β b)‖) := by
      change (P (L z).1, (L z).2) = _
      rw [hz, ContinuousLinearEquiv.apply_symm_apply, hk]
    refine hw (Or.inr (mem_biUnion hb' ⟨z, ?_, ?_⟩))
    · change (Q z).1 ∈ (chartAt (Fin n → ℝ) b').target
      rw [hQz]
      exact (chartAt (Fin n → ℝ) b').map_source hbs
    · rw [comp_apply, hQz]
      change (‖w‖ / ‖g (β b)‖) •
        g (β ((chartAt (Fin n → ℝ) b').symm (chartAt (Fin n → ℝ) b' b))) = w
      rw [(chartAt (Fin n → ℝ) b').left_inv hbs]
      exact hZs _ hx
  have hZf : Z.Finite := by
    have hiso : ∀ x ∈ Z, ∃ U ∈ 𝓝 x, U ∩ Z ⊆ {x} := by
      intro x hx
      have hxW : x ∈ ⋃ i ∈ S, e i '' ball 0 1 := by
        rw [hcov]
        exact mem_iUnion.2 ⟨⟨x, hZW hx⟩, 0, mem_ball_self one_pos, he0 _⟩
      simp only [mem_iUnion] at hxW
      obtain ⟨i, hi, y₀, -, hy₀⟩ := hxW
      set ζ : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 2)) := fun y =>
        L.symm (y, ‖w‖ / ‖g (e i y)‖) with hζ
      have hζc : Continuous ζ := by
        refine L.symm.continuous.comp (continuous_id.prodMk (continuous_const.div ?_ fun y =>
          norm_ne_zero_iff.2 (hg0 _)))
        exact (hge i).continuous.norm
      have hhζ : ∀ y, e i y ∈ Z → h i (ζ y) = w := by
        intro y hy
        change (L (ζ y)).2 • g (e i (L (ζ y)).1) = w
        rw [hζ]
        dsimp only
        rw [ContinuousLinearEquiv.apply_symm_apply]
        exact hZs _ hy
      have hx' : e i y₀ ∈ Z := by
        rw [hy₀]
        exact hx
      have hdet : (fderiv ℝ (h i) (ζ y₀)).det ≠ 0 := fun h0 =>
        hw (Or.inl (Or.inr (mem_biUnion hi ⟨ζ y₀, h0, hhζ _ hx'⟩)))
      have hstrict : HasStrictFDerivAt (h i)
          (((fderiv ℝ (h i) (ζ y₀)).toContinuousLinearEquivOfDetNeZero hdet :
            EuclideanSpace ℝ (Fin (n + 2)) ≃L[ℝ] EuclideanSpace ℝ (Fin (n + 2))) :
            EuclideanSpace ℝ (Fin (n + 2)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 2))) (ζ y₀) :=
        ((hhd i).contDiffAt).hasStrictFDerivAt (by simp)
      have hleft := hstrict.eventually_left_inverse
      have hev : ∀ᶠ y in 𝓝 y₀, e i y ∈ Z → y = y₀ := by
        filter_upwards [hζc.continuousAt.eventually hleft] with y hy hyZ
        have h1 := hleft.self_of_nhds
        rw [hhζ y₀ hx'] at h1
        rw [hhζ y hyZ, h1] at hy
        have h2 := congrArg L hy
        rw [hζ] at h2
        dsimp only at h2
        rw [ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply] at h2
        exact (Prod.mk.inj h2).1.symm
      refine ⟨e i '' {y | e i y ∈ Z → y = y₀}, ?_, ?_⟩
      · rw [← hy₀]
        exact (he i).isOpenMap.image_mem_nhds hev
      · rintro _ ⟨⟨y, hy, rfl⟩, hyZ⟩
        rw [mem_singleton_iff, hy hyZ, hy₀]
    choose! U hU hUZ using hiso
    obtain ⟨F, hF, hsub⟩ := hZc.isCompact.elim_nhds_subcover U hU
    refine F.finite_toSet.subset fun x hx => ?_
    have h1 := hsub hx
    simp only [mem_iUnion] at h1
    obtain ⟨y, hy, hxy⟩ := h1
    rw [mem_singleton_iff.1 (hUZ y (hF y hy) ⟨hxy, hx⟩)]
    exact hy
  set N : Set V := c '' (univ ×ˢ Iio 1) with hN
  have hNo : IsOpen N := hc.isOpenMap _ (isOpen_univ.prod isOpen_Iio)
  have hNW : (N ∩ W).Nonempty := by
    obtain ⟨b⟩ : Nonempty B := inferInstance
    refine ⟨c (b, 1 / 2), ⟨(b, 1 / 2), ⟨mem_univ _, by norm_num⟩, rfl⟩,
      ((manifoldModel (n + 1)).isInteriorPoint_iff_not_isBoundaryPoint _).2 fun hxb => ?_⟩
    obtain ⟨b', hb'⟩ := (hb _).1 hxb
    have h1 := (Prod.mk.inj (hc.injective hb')).2
    norm_num at h1
  obtain ⟨φ, hφ, hφN⟩ := exists_movable_into hn hWc hNo hNW hZf hZW
  set f : C(V, V) := (⟨φ.symm, φ.symm.continuous⟩ : C(V, V)).comp end₁ with hf
  have hfZ : ∀ x, f x ∉ Z := by
    intro x hx
    obtain ⟨⟨b, r⟩, ⟨-, hr1⟩, h1⟩ := hφN _ hx
    refine hpushc x b r hr1 ?_
    change c (b, r) = φ (φ.symm (end₁ x)) at h1
    rw [φ.apply_symm_apply] at h1
    exact h1.symm
  have hidf : ContinuousMap.Homotopic (ContinuousMap.id V) f := by
    have h1 : ContinuousMap.Homotopic (ContinuousMap.id V) end₁ :=
      ⟨⟨push, hpush0, fun _ => rfl⟩⟩
    have h2 := hφ.symm.1.comp (ContinuousMap.Homotopic.refl end₁)
    rw [ContinuousMap.id_comp] at h2
    exact h1.trans h2
  set gc : C(V, EuclideanSpace ℝ (Fin (n + 2))) := ⟨g, g.contMDiff.continuous⟩ with hgc
  set v : EuclideanSpace ℝ (Fin (n + 2)) := ‖w‖⁻¹ • w with hv
  have hv1 : ‖v‖ = 1 := norm_smul_inv_norm hw0
  have hv0 : -v ≠ 0 := by
    rw [neg_ne_zero, ← norm_ne_zero_iff, hv1]
    exact one_ne_zero
  set uS := normalized u (fun x => norm_ne_zero_iff.1 (by rw [hu]; exact one_ne_zero)) with huS
  have step1 : ContinuousMap.Homotopic uS (normalized gc hg0) := homotopic_normalized _ _ hnear
  have step2 : ContinuousMap.Homotopic (normalized gc hg0) ((normalized gc hg0).comp f) := by
    have h1 := (ContinuousMap.Homotopic.refl (normalized gc hg0)).comp hidf
    rwa [ContinuousMap.comp_id] at h1
  have step3 : ContinuousMap.Homotopic ((normalized gc hg0).comp f)
      (normalized (ContinuousMap.const V (-v)) fun _ => hv0) := by
    have e1 : (normalized gc hg0).comp f = normalized (gc.comp f) (fun x => hg0 (f x)) := rfl
    rw [e1]
    refine homotopic_normalized _ _ fun x t ht h0 => ?_
    change (1 - t) • g (f x) + t • -v = 0 at h0
    rw [smul_neg, add_neg_eq_zero] at h0
    have ht1 : t < 1 := by
      refine lt_of_le_of_ne ht.2 fun h1 => ?_
      rw [h1, sub_self, zero_smul, one_smul] at h0
      rw [← h0, norm_zero] at hv1
      exact zero_ne_one hv1
    have h1t : 0 < 1 - t := sub_pos.2 ht1
    have htpos : 0 < t := by
      refine lt_of_le_of_ne ht.1 fun h1 => ?_
      rw [← h1, sub_zero, one_smul, zero_smul] at h0
      exact hg0 _ h0
    refine hfZ x ?_
    set a : ℝ := (1 - t)⁻¹ * t * ‖w‖⁻¹ with ha
    have ha0 : 0 < a := mul_pos (mul_pos (inv_pos.2 h1t) htpos)
      (inv_pos.2 (norm_pos_iff.2 hw0))
    have hga : g (f x) = a • w := by
      have h2 := congrArg (fun y => (1 - t)⁻¹ • y) h0
      rw [inv_smul_smul₀ h1t.ne', hv, smul_smul, smul_smul] at h2
      exact h2
    change ‖w‖ • g (f x) = ‖g (f x)‖ • w
    rw [hga, norm_smul, Real.norm_of_nonneg ha0.le, smul_smul, mul_comm]
  have hfinal : ContinuousMap.Homotopic (normalized (ContinuousMap.const V (-v)) fun _ => hv0)
      uS := (step1.trans (step2.trans step3)).symm
  obtain ⟨H⟩ := hfinal
  refine ⟨-v, ⟨fun p => (H p).1, continuous_subtype_val.comp H.continuous⟩,
    fun p => mem_sphere_zero_iff_norm.1 (H p).2, fun x => ?_, fun x => ?_⟩
  · change (H (0, x)).1 = -v
    rw [H.apply_zero]
    change ‖-v‖⁻¹ • -v = -v
    rw [norm_neg, hv1, inv_one, one_smul]
  · change (H (1, x)).1 = u x
    rw [H.apply_one]
    change ‖u x‖⁻¹ • u x = u x
    rw [hu, inv_one, one_smul]

end Boundary

end Novikov.HomotopySphere.Framed
