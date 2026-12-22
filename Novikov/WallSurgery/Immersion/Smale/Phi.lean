module

public import Novikov.WallSurgery.Immersion.Smale.Stretch
public import Novikov.WallSurgery.Immersion.Smale.Lifting
public import Novikov.WallSurgery.Immersion.Smale.CoveringHomotopy
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic

@[expose] public section

noncomputable section

open Set Function Metric Topology ContinuousMap
open scoped ContDiff unitInterval

namespace Novikov.WallSurgery.Smale

variable {k n m : ℕ}

theorem SmoothFamily.of_fderiv {Z X V : Type*} [TopologicalSpace Z] [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup V] [NormedSpace ℝ V] {F : Z → X → V} {s : Set X}
    (h1 : ∀ z, ∀ x ∈ s, ContDiffAt ℝ ∞ (F z) x)
    (h2 : ContinuousOn (fun q : Z × X => F q.1 q.2) (univ ×ˢ s))
    (h3 : SmoothFamily (fun z => _root_.fderiv ℝ (F z)) s) : SmoothFamily F s := by
  refine ⟨h1, fun j => ?_⟩
  rcases j with _ | j
  · exact (continuousMultilinearCurryFin0 ℝ X V).symm.continuous.comp_continuousOn h2
  refine ((continuousMultilinearCurryRightEquiv' ℝ j X V).symm.continuous.comp_continuousOn
    (h3.continuousOn j)).congr fun q _ => ?_
  rw [iteratedFDeriv_succ_eq_comp_right]
  rfl

def flatDisk (g : 𝔼 k →ₗᵢ[ℝ] 𝔼 n) : DiskImm k n :=
  ⟨fun x => g x, g, g.toContinuousLinearMap.contDiff, fun _ => rfl, fun x _ => by
    change Injective (fderiv ℝ g.toContinuousLinearMap x)
    rw [g.toContinuousLinearMap.fderiv]
    exact g.injective⟩

theorem flatDisk_deriv (g : 𝔼 k →ₗᵢ[ℝ] 𝔼 n) (x : Disk k) :
    (flatDisk g).deriv x = g.toContinuousLinearMap := by
  rw [(flatDisk g).deriv_eq_fderiv g.toContinuousLinearMap.contDiff (fun _ => rfl)]
  exact g.toContinuousLinearMap.fderiv

def southDisk (k : ℕ) : Disk (k + 1) :=
  ⟨southPole k, mem_closedBall_zero_iff.2 norm_southPole.le⟩

theorem southLine_mem (x : Disk (k + 1)) (l : I) :
    southPole k + (l : ℝ) • ((x : 𝔼 (k + 1)) - southPole k) ∈ closedBall (0 : 𝔼 (k + 1)) 1 := by
  have h1 : southPole k ∈ closedBall (0 : 𝔼 (k + 1)) 1 := (southDisk k).2
  exact (convex_closedBall (0 : 𝔼 (k + 1)) 1).add_smul_sub_mem h1 x.2 l.2

variable (g : 𝔼 (k + 1) →ₗᵢ[ℝ] 𝔼 n)

abbrev BasedImm := {h : DiskImm (k + 1) n //
  h (southDisk k) = g (southPole k) ∧ h.deriv (southDisk k) = g.toContinuousLinearMap}

abbrev BasedData := {b : BoundaryData (k + 1) n //
  b.g (southPoint k) = g (southPole k) ∧ framing b (southPole k) = g.toContinuousLinearMap}

abbrev BasedDiskFrame := {θ : C(Disk (k + 1), 𝔼 (k + 1) →L[ℝ] 𝔼 n) //
  (∀ x, Injective (θ x)) ∧ θ (southDisk k) = g.toContinuousLinearMap}

abbrev BasedFrame := {φ : C(Sphere (k + 1), 𝔼 (k + 1) →L[ℝ] 𝔼 n) //
  (∀ q, Injective (φ q)) ∧ φ (southPoint k) = g.toContinuousLinearMap}

theorem extends_basedDiskFrame : Extends (BasedDiskFrame g) := by
  let a : I → Disk (k + 1) → Disk (k + 1) := fun l x =>
    ⟨southPole k + (l : ℝ) • ((x : 𝔼 (k + 1)) - southPole k), southLine_mem x l⟩
  have ha : Continuous fun q : I × Disk (k + 1) => a q.1 q.2 :=
    (continuous_const.add ((continuous_subtype_val.comp continuous_fst).smul
      ((continuous_subtype_val.comp continuous_snd).sub continuous_const))).subtype_mk _
  let c : I × BasedDiskFrame g → C(Disk (k + 1), 𝔼 (k + 1) →L[ℝ] 𝔼 n) := fun q =>
    ⟨fun x => q.2.1 (a q.1 x), q.2.1.continuous.comp (ha.comp (Continuous.prodMk_right q.1))⟩
  have hc : Continuous c := by
    refine ContinuousMap.continuous_of_continuous_uncurry c ?_
    exact continuous_eval.comp ((continuous_subtype_val.comp
      (continuous_snd.comp continuous_fst)).prodMk
      (ha.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)))
  have hm : ∀ q, (∀ x, Injective (c q x)) ∧ c q (southDisk k) = g.toContinuousLinearMap := by
    intro q
    refine ⟨fun x => q.2.2.1 _, ?_⟩
    change q.2.1 (a q.1 (southDisk k)) = _
    have h : a q.1 (southDisk k) = southDisk k := by
      refine Subtype.ext ?_
      change southPole k + (q.1 : ℝ) • (southPole k - southPole k) = southPole k
      rw [sub_self, smul_zero, add_zero]
    rw [h]
    exact q.2.2.2
  let θ₀ : BasedDiskFrame g :=
    ⟨ContinuousMap.const _ g.toContinuousLinearMap, fun _ => g.injective, rfl⟩
  refine extends_of_contraction ⟨fun q => ⟨c q, hm q⟩, hc.subtype_mk _⟩ θ₀ (fun θ => ?_)
    fun θ => ?_
  · refine Subtype.ext (ContinuousMap.ext fun x => ?_)
    change θ.1 (a 0 x) = g.toContinuousLinearMap
    have h : a 0 x = southDisk k := by
      refine Subtype.ext ?_
      change southPole k + ((0 : I) : ℝ) • _ = southPole k
      rw [Set.Icc.coe_zero, zero_smul, add_zero]
    rw [h]
    exact θ.2.2
  · refine Subtype.ext (ContinuousMap.ext fun x => ?_)
    change θ.1 (a 1 x) = θ.1 x
    have h : a 1 x = x := by
      refine Subtype.ext ?_
      change southPole k + ((1 : I) : ℝ) • ((x : 𝔼 (k + 1)) - southPole k) = x
      rw [Set.Icc.coe_one, one_smul, add_sub_cancel]
    rw [h]

theorem extends_basedImm : Extends (BasedImm g) := by
  set p := southPole k with hp
  set L := g.toContinuousLinearMap with hL
  have hpd : p ∈ closedBall (0 : 𝔼 (k + 1)) 1 := (southDisk k).2
  let af : I → 𝔼 (k + 1) → 𝔼 (k + 1) := fun l y => p + (l : ℝ) • (y - p)
  have hafs : ∀ l, ContDiff ℝ ∞ (af l) := fun l =>
    contDiff_const.add ((contDiff_id.sub contDiff_const).const_smul (l : ℝ))
  have hafd : ∀ l y, HasFDerivAt (af l) ((l : ℝ) • ContinuousLinearMap.id ℝ (𝔼 (k + 1))) y :=
    fun l y => (((hasFDerivAt_id y).sub_const p).const_smul (l : ℝ)).const_add p
  have hafm : ∀ l, MapsTo (af l) (closedBall 0 1) (closedBall 0 1) := fun l y hy =>
    southLine_mem ⟨y, hy⟩ l
  let F : I × BasedImm g → 𝔼 (k + 1) → 𝔼 n := fun q y =>
    if (q.1 : ℝ) = 0 then g y else g p + (q.1 : ℝ)⁻¹ • (q.2.1.ext (af q.1 y) - q.2.1.ext p)
  have hval : ∀ h : BasedImm g, h.1.ext p = g p := fun h =>
    (h.1.ext_apply (southDisk k)).trans h.2.1
  have hder : ∀ h : BasedImm g, fderiv ℝ h.1.ext p = L := fun h => h.2.2
  have hFs : ∀ q, ContDiff ℝ ∞ (F q) := by
    intro q
    by_cases h0 : (q.1 : ℝ) = 0
    · have he : F q = L := by
        funext y
        exact ite_eq_left h0
      rw [he]
      exact L.contDiff
    have he : F q = fun y => g p + (q.1 : ℝ)⁻¹ • (q.2.1.ext (af q.1 y) - q.2.1.ext p) := by
      funext y
      exact ite_eq_right h0
    rw [he]
    exact contDiff_const.add
      (((q.2.1.contDiff_ext.comp (hafs _)).sub contDiff_const).const_smul _)
  have hFd : ∀ q y, fderiv ℝ (F q) y = fderiv ℝ q.2.1.ext (af q.1 y) := by
    intro q y
    by_cases h0 : (q.1 : ℝ) = 0
    · have he : F q = L := by
        funext y
        exact ite_eq_left h0
      have ha : af q.1 y = p := by simp only [af, h0, zero_smul, add_zero]
      rw [he, L.fderiv, ha, hder]
    have he : F q = fun y => g p + (q.1 : ℝ)⁻¹ • (q.2.1.ext (af q.1 y) - q.2.1.ext p) := by
      funext y
      exact ite_eq_right h0
    have h := ((((q.2.1.contDiff_ext.differentiable (by simp)) (af q.1 y)).hasFDerivAt.comp y
      (hafd q.1 y)).sub_const (q.2.1.ext p)).const_smul (q.1 : ℝ)⁻¹ |>.const_add (g p)
    have h' : HasFDerivAt (F q) ((q.1 : ℝ)⁻¹ • (fderiv ℝ q.2.1.ext (af q.1 y) ∘L
        ((q.1 : ℝ) • ContinuousLinearMap.id ℝ (𝔼 (k + 1))))) y := by
      rw [he]
      exact h
    rw [h'.fderiv, ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_id,
      inv_smul_smul₀ h0]
  have hext : SmoothFamily (fun q : I × BasedImm g => q.2.1.ext) (closedBall 0 1) :=
    smoothFamily_ext (continuous_subtype_val.comp continuous_snd)
  have haff : SmoothFamily (fun q : I × BasedImm g => af q.1) (closedBall 0 1) := by
    have ht : SmoothFamily (fun (q : I × BasedImm g) (_ : 𝔼 (k + 1)) => (q.1 : ℝ))
        (closedBall 0 1) := SmoothFamily.param (by fun_prop)
    exact (SmoothFamily.of_contDiff contDiff_const).add
      (ht.smul (SmoothFamily.of_contDiff (contDiff_id.sub contDiff_const)))
  have hFdf : SmoothFamily (fun q => fderiv ℝ (F q)) (closedBall 0 1) := by
    refine (hext.fderiv.comp haff fun q => hafm q.1).congr fun q y _ => ?_
    exact Filter.Eventually.of_forall fun z => hFd q z
  have hFv : ContinuousOn (fun a : (I × BasedImm g) × 𝔼 (k + 1) => F a.1 a.2)
      (univ ×ˢ closedBall 0 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    set S := ↥((univ : Set (I × BasedImm g)) ×ˢ closedBall (0 : 𝔼 (k + 1)) 1)
    have hs : ∀ a : S × I, af a.2 (af a.1.1.1.1 a.1.1.2) ∈ closedBall (0 : 𝔼 (k + 1)) 1 :=
      fun a => hafm _ (hafm _ a.1.2.2)
    have hMc : Continuous fun a : S × I =>
        ‖fderiv ℝ a.1.1.1.2.1.ext (af a.2 (af a.1.1.1.1 a.1.1.2)) - L‖ := by
      have h1 : Continuous fun a : S × I =>
          (a.1.1.1, af a.2 (af a.1.1.1.1 a.1.1.2)) := by
        have hx : Continuous fun a : S × I => a.1.1 :=
          continuous_subtype_val.comp continuous_fst
        refine (continuous_fst.comp hx).prodMk (continuous_const.add
          ((continuous_subtype_val.comp continuous_snd).smul (Continuous.sub
            (continuous_const.add ((continuous_subtype_val.comp
              (continuous_fst.comp (continuous_fst.comp hx))).smul
              ((continuous_snd.comp hx).sub continuous_const))) continuous_const)))
      exact ((hext.fderiv.continuousOn_eval.comp_continuous h1
        fun a => ⟨mem_univ _, hs a⟩).sub continuous_const).norm
    set M : S → ℝ := fun a => sSup ((fun t : I =>
      ‖fderiv ℝ a.1.1.2.1.ext (af t (af a.1.1.1 a.1.2)) - L‖) '' univ) with hM
    have hMcont : Continuous M :=
      isCompact_univ.continuous_sSup (f := fun (a : S) (t : I) =>
        ‖fderiv ℝ a.1.1.2.1.ext (af t (af a.1.1.1 a.1.2)) - L‖) hMc
    have hbound : ∀ a : S, ‖F a.1.1 a.1.2 - g a.1.2‖ ≤ M a * ‖a.1.2 - p‖ := by
      rintro ⟨⟨⟨l, h⟩, y⟩, hmem⟩
      have hM0 : 0 ≤ M ⟨((l, h), y), hmem⟩ :=
        Real.sSup_nonneg (by
          rintro _ ⟨t, -, rfl⟩
          exact norm_nonneg _)
      change ‖F (l, h) y - g y‖ ≤ M ⟨((l, h), y), hmem⟩ * ‖y - p‖
      by_cases h0 : (l : ℝ) = 0
      · rw [show F (l, h) y = g y from ite_eq_left h0, sub_self, norm_zero]
        exact mul_nonneg hM0 (norm_nonneg _)
      set φ : 𝔼 (k + 1) → 𝔼 n := fun z => h.1.ext z - L z with hφ
      have hMle : ∀ z ∈ segment ℝ p (af l y), ‖fderiv ℝ φ z‖ ≤ M ⟨((l, h), y), hmem⟩ := by
        intro z hz
        rw [segment_eq_image'] at hz
        obtain ⟨t, ht, rfl⟩ := hz
        change ‖fderiv ℝ φ (p + t • (af l y - p))‖ ≤ _
        have he : p + t • (af l y - p) = af ⟨t, ht⟩ (af l y) := rfl
        rw [he, hφ, fderiv_fun_sub (h.1.contDiff_ext.differentiable (by simp) _)
          L.differentiableAt, L.fderiv]
        refine le_csSup ?_ ⟨⟨t, ht⟩, mem_univ _, rfl⟩
        have hc := hMc.comp (Continuous.prodMk_right (⟨((l, h), y), hmem⟩ : S))
        exact (isCompact_univ.image hc).bddAbove
      have hmv := (convex_segment p (af l y)).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
        (fun z _ => (h.1.contDiff_ext.differentiable (by simp) z).sub L.differentiableAt)
        hMle (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
      have haf : af l y - p = (l : ℝ) • (y - p) := add_sub_cancel_left _ _
      have he : F (l, h) y - g y = (l : ℝ)⁻¹ • (φ (af l y) - φ p) := by
        have h1 : F (l, h) y = g p + (l : ℝ)⁻¹ • (h.1.ext (af l y) - h.1.ext p) := ite_eq_right h0
        have h2 : L (af l y) - L p = (l : ℝ) • (g y - g p) := by
          rw [← map_sub, haf, map_smul, map_sub]
          rfl
        have h3 : φ (af l y) - φ p =
            (h.1.ext (af l y) - h.1.ext p) - (l : ℝ) • (g y - g p) := by
          rw [← h2]
          simp only [hφ]
          module
        rw [h1, h3, smul_sub (l : ℝ)⁻¹ (h.1.ext (af l y) - h.1.ext p), inv_smul_smul₀ h0]
        abel
      have hl : 0 < (l : ℝ) := lt_of_le_of_ne l.2.1 (Ne.symm h0)
      rw [he, norm_smul, norm_inv, Real.norm_of_nonneg hl.le, inv_mul_le_iff₀ hl]
      refine hmv.trans_eq ?_
      rw [haf, norm_smul, Real.norm_of_nonneg hl.le]
      ring
    refine continuous_iff_continuousAt.2 fun a => ?_
    have hx : Continuous fun a : S => a.1 := continuous_subtype_val
    by_cases h0 : (a.1.1.1 : ℝ) = 0
    · have hgc : Continuous fun a : S => g a.1.2 := g.continuous.comp (continuous_snd.comp hx)
      have hM0 : M a = 0 := by
        have h : ∀ t : I, ‖fderiv ℝ a.1.1.2.1.ext (af t (af a.1.1.1 a.1.2)) - L‖ = 0 := by
          intro t
          have h1 : af a.1.1.1 a.1.2 = p := by simp only [af, h0, zero_smul, add_zero]
          have h2 : af t p = p := by simp only [af, sub_self, smul_zero, add_zero]
          rw [h1, h2, hder, sub_self, norm_zero]
        have himg : (fun t : I => ‖fderiv ℝ a.1.1.2.1.ext (af t (af a.1.1.1 a.1.2)) - L‖) ''
            univ = {0} := by
          rw [show (fun t : I => ‖fderiv ℝ a.1.1.2.1.ext (af t (af a.1.1.1 a.1.2)) - L‖) =
            fun _ => 0 from funext h, image_univ, range_const]
        rw [hM]
        change sSup _ = 0
        rw [himg, csSup_singleton]
      have hv : F a.1.1 a.1.2 = g a.1.2 := ite_eq_left h0
      have hd : Filter.Tendsto (fun b : S => F b.1.1 b.1.2 - g b.1.2) (𝓝 a) (𝓝 0) := by
        refine squeeze_zero_norm hbound ?_
        have h := (hMcont.mul (((continuous_snd.comp hx).sub
          (continuous_const (y := p))).norm)).tendsto a
        change Filter.Tendsto (fun b : S => M b * ‖b.1.2 - p‖) (𝓝 a) (𝓝 (M a * ‖a.1.2 - p‖)) at h
        rwa [hM0, zero_mul] at h
      have h := hd.add (hgc.tendsto a)
      simp only [sub_add_cancel, zero_add] at h
      change Filter.Tendsto (fun b : S => F b.1.1 b.1.2) (𝓝 a) (𝓝 (F a.1.1 a.1.2))
      rwa [hv]
    have hne : ∀ᶠ b : S in 𝓝 a, (b.1.1.1 : ℝ) ≠ 0 :=
      (continuous_subtype_val.comp (continuous_fst.comp (continuous_fst.comp hx))).continuousAt
        |>.eventually_ne h0
    have hev : (fun b : S => g p + (b.1.1.1 : ℝ)⁻¹ •
        (b.1.1.2.1.ext (af b.1.1.1 b.1.2) - g p)) =ᶠ[𝓝 a] fun b : S => F b.1.1 b.1.2 := by
      filter_upwards [hne] with b hb
      change _ = if (b.1.1.1 : ℝ) = 0 then _ else _
      rw [ite_eq_right hb, hval]
    refine ContinuousAt.congr ?_ hev
    have h1 : Continuous fun b : S => (b.1.1, af b.1.1.1 b.1.2) := by
      refine (continuous_fst.comp hx).prodMk (continuous_const.add
        ((continuous_subtype_val.comp (continuous_fst.comp (continuous_fst.comp hx))).smul
          ((continuous_snd.comp hx).sub continuous_const)))
    have h2 := hext.continuousOn_eval.comp_continuous h1
      fun b => ⟨mem_univ _, hafm _ b.2.2⟩
    exact continuousAt_const.add (((continuous_subtype_val.comp (continuous_fst.comp
      (continuous_fst.comp hx))).continuousAt.inv₀ h0).smul (h2.continuousAt.sub
      continuousAt_const))
  have hFf : SmoothFamily F (closedBall 0 1) :=
    SmoothFamily.of_fderiv (fun q y _ => (hFs q).contDiffAt) hFv hFdf
  have hFi : ∀ q, ∀ y ∈ closedBall (0 : 𝔼 (k + 1)) 1, Injective (fderiv ℝ (F q) y) := by
    intro q y hy
    rw [hFd]
    exact q.2.1.injective_fderiv_ext (hafm _ hy)
  let c₀ : I × BasedImm g → DiskImm (k + 1) n := fun q =>
    ⟨fun x => F q x, F q, hFs q, fun _ => rfl, hFi q⟩
  have hc₀ : Continuous c₀ := continuous_diskImm hFf hFs fun _ _ => rfl
  have hm : ∀ q, c₀ q (southDisk k) = g p ∧ (c₀ q).deriv (southDisk k) = L := by
    intro q
    have ha : af q.1 p = p := by simp only [af, sub_self, smul_zero, add_zero]
    refine ⟨?_, ?_⟩
    · change F q p = g p
      by_cases h0 : (q.1 : ℝ) = 0
      · exact ite_eq_left h0
      rw [show F q p = g p + (q.1 : ℝ)⁻¹ • (q.2.1.ext (af q.1 p) - q.2.1.ext p) from
        ite_eq_right h0, ha, sub_self, smul_zero, add_zero]
    · rw [(c₀ q).deriv_eq_fderiv (hFs q) (fun _ => rfl)]
      change fderiv ℝ (F q) p = L
      rw [hFd, ha, hder]
  let h₀ : BasedImm g := ⟨flatDisk g, rfl, flatDisk_deriv g _⟩
  refine extends_of_contraction ⟨fun q => ⟨c₀ q, hm q⟩, hc₀.subtype_mk _⟩ h₀ (fun h => ?_)
    fun h => ?_
  · refine Subtype.ext (DiskImm.eq_of_apply fun x => ?_)
    change F (0, h) x = g x
    exact ite_eq_left (by simp)
  · refine Subtype.ext (DiskImm.eq_of_apply fun x => ?_)
    change F (1, h) x = h.1 x
    have h1 : ((1 : I) : ℝ) ≠ 0 := by simp
    have ha : af 1 x = x := by
      change p + ((1 : I) : ℝ) • ((x : 𝔼 (k + 1)) - p) = x
      rw [Set.Icc.coe_one, one_smul, add_sub_cancel]
    rw [show F (1, h) x = g p + ((1 : I) : ℝ)⁻¹ • (h.1.ext (af 1 x) - h.1.ext p) from
      ite_eq_right h1, ha, Set.Icc.coe_one, inv_one, one_smul, hval, add_sub_cancel]
    exact h.1.ext_apply x

def basedBoundary : C(BasedImm g, BasedData g) := by
  have h : ∀ h : BasedImm g, (boundaryMap (k + 1) n h.1).g (southPoint k) = g (southPole k) ∧
      framing (boundaryMap (k + 1) n h.1) (southPole k) = g.toContinuousLinearMap := by
    intro h
    refine ⟨h.2.1, ?_⟩
    exact (lift_framing (h := h.1) rfl (southPoint k).2).trans h.2.2
  exact ⟨fun x => ⟨boundaryMap (k + 1) n x.1, h x⟩,
    ((boundaryMap (k + 1) n).continuous.comp continuous_subtype_val).subtype_mk _⟩

theorem isSerreFibration_basedBoundary (hkn : k + 1 < n) :
    Novikov.Serre.IsSerreFibration (basedBoundary g) := by
  intro j f H h0
  obtain ⟨G, hG, hG0⟩ := isSerreFibration_boundaryMap_of_lt hkn j
    (ContinuousMap.comp ⟨Subtype.val, continuous_subtype_val⟩ f)
    (ContinuousMap.comp ⟨Subtype.val, continuous_subtype_val⟩ H)
    fun x => congrArg Subtype.val (h0 x)
  have hm : ∀ z, G z (southDisk k) = g (southPole k) ∧
      (G z).deriv (southDisk k) = g.toContinuousLinearMap := by
    intro z
    have h1 : boundaryMap (k + 1) n (G z) = (H z).1 := hG z
    refine ⟨?_, ?_⟩
    · rw [← (H z).2.1, ← h1]
      rfl
    · have h2 := lift_framing h1 (southPoint k).2
      change framing (H z).1 (southPole k) = (G z).deriv (southDisk k) at h2
      rw [← h2]
      exact (H z).2.2
  refine ⟨⟨fun z => ⟨G z, hm z⟩, G.continuous.subtype_mk _⟩, fun z => Subtype.ext (hG z),
    fun x => Subtype.ext (hG0 x)⟩

def basedDerivative : C(BasedImm g, BasedDiskFrame g) := by
  have h : Continuous fun q : BasedImm g × Disk (k + 1) => q.1.1.deriv q.2 :=
    DiskImm.continuous_deriv.comp ((continuous_subtype_val.comp continuous_fst).prodMk
      continuous_snd)
  let F : BasedImm g → C(Disk (k + 1), 𝔼 (k + 1) →L[ℝ] 𝔼 n) := fun x =>
    ⟨x.1.deriv, h.comp (Continuous.prodMk_right x)⟩
  exact ⟨fun x => ⟨F x, x.1.injective_deriv, x.2.2⟩,
    (ContinuousMap.continuous_of_continuous_uncurry F h).subtype_mk _⟩

def basedFraming : C(BasedData g, BasedFrame g) := by
  have h : Continuous fun q : BasedData g × Sphere (k + 1) => framing q.1.1 q.2 := by
    have hf := (smoothFamily_framing (H := fun b : BoundaryData (k + 1) n => b)
      continuous_id).continuousOn_eval
    exact hf.comp_continuous (f := fun q : BasedData g × Sphere (k + 1) =>
      (q.1.1, (q.2 : 𝔼 (k + 1))))
      ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd)) fun q => ⟨mem_univ _, q.2.2⟩
  let F : BasedData g → C(Sphere (k + 1), 𝔼 (k + 1) →L[ℝ] 𝔼 n) := fun b =>
    ⟨fun q => framing b.1 q, h.comp (Continuous.prodMk_right b)⟩
  exact ⟨fun b => ⟨F b, fun q => injective_framing b.1 q.2, b.2.2⟩,
    (ContinuousMap.continuous_of_continuous_uncurry F h).subtype_mk _⟩

def restrictFrame : C(BasedDiskFrame g, BasedFrame g) := by
  let i : C(Sphere (k + 1), Disk (k + 1)) :=
    ⟨fun q => ⟨q, sphere_subset_closedBall q.2⟩, continuous_subtype_val.subtype_mk _⟩
  exact ⟨fun θ => ⟨θ.1.comp i, fun q => θ.2.1 _, θ.2.2⟩,
    ((ContinuousMap.continuous_precomp i).comp continuous_subtype_val).subtype_mk _⟩

theorem restrict_derivative (h : BasedImm g) :
    restrictFrame g (basedDerivative g h) = basedFraming g (basedBoundary g h) := by
  refine Subtype.ext (ContinuousMap.ext fun q => ?_)
  change h.1.deriv ⟨q, _⟩ = framing (boundaryMap (k + 1) n h.1) q
  rw [lift_framing (h := h.1) rfl q.2]
  rfl

theorem isSerreFibration_restrictFrame :
    Novikov.Serre.IsSerreFibration (restrictFrame g) := by
  intro j f H h0
  let τ : ℝ → I := projIcc 0 1 zero_le_one
  have hτ : Continuous τ := continuous_projIcc
  let ball' : 𝔼 (k + 1) → Disk (k + 1) := fun v =>
    ⟨(max 1 ‖v‖)⁻¹ • v, by
      rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg
        (le_trans zero_le_one (le_max_left _ _)), inv_mul_le_iff₀
        (lt_of_lt_of_le one_pos (le_max_left _ _)), mul_one]
      exact le_max_right _ _⟩
  have hball : Continuous ball' := by
    have hd : Continuous fun v : 𝔼 (k + 1) => max 1 ‖v‖ := continuous_const.max continuous_norm
    exact ((hd.inv₀ fun v => (lt_of_lt_of_le one_pos (le_max_left _ _)).ne').smul
      continuous_id).subtype_mk _
  have hball1 : ∀ v : 𝔼 (k + 1), ‖v‖ ≤ 1 → (ball' v : 𝔼 (k + 1)) = v := fun v hv => by
    change (max 1 ‖v‖)⁻¹ • v = v
    rw [max_eq_left hv, inv_one, one_smul]
  let Z := (Fin j → I) × I × Disk (k + 1)
  let r : Z → ℝ := fun z => ‖(z.2.2 : 𝔼 (k + 1))‖ + (z.2.1 : ℝ) / 2
  have hr : Continuous r := by
    have h1 : Continuous fun z : Z => (z.2.2 : 𝔼 (k + 1)) :=
      continuous_subtype_val.comp (continuous_snd.comp continuous_snd)
    exact h1.norm.add ((continuous_subtype_val.comp (continuous_fst.comp continuous_snd)).div_const
      2)
  let sp : {z : Z // 1 ≤ r z} → Sphere (k + 1) := fun z =>
    ⟨‖(z.1.2.2 : 𝔼 (k + 1))‖⁻¹ • (z.1.2.2 : 𝔼 (k + 1)), by
      refine mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm fun h => ?_)
      have h1 := z.2
      have h2 := z.1.2.1.2.2
      simp only [r, h, norm_zero, zero_add] at h1
      linarith⟩
  have hn0 : ∀ z : {z : Z // 1 ≤ r z}, ‖(z.1.2.2 : 𝔼 (k + 1))‖ ≠ 0 := by
    intro z h
    have h1 := z.2
    have h2 := z.1.2.1.2.2
    simp only [r, h, zero_add] at h1
    linarith
  have hsp : Continuous sp := by
    have h1 : Continuous fun z : {z : Z // 1 ≤ r z} => (z.1.2.2 : 𝔼 (k + 1)) :=
      continuous_subtype_val.comp (continuous_snd.comp (continuous_snd.comp
        continuous_subtype_val))
    exact ((h1.norm.inv₀ hn0).smul h1).subtype_mk _
  let outer : {z : Z // 1 ≤ r z} → 𝔼 (k + 1) →L[ℝ] 𝔼 n := fun z =>
    (H (z.1.1, τ (2 * ‖(z.1.2.2 : 𝔼 (k + 1))‖ + z.1.2.1 - 2))).1 (sp z)
  have houter : Continuous outer := by
    have h1 : Continuous fun z : {z : Z // 1 ≤ r z} =>
        (z.1.1, τ (2 * ‖(z.1.2.2 : 𝔼 (k + 1))‖ + z.1.2.1 - 2)) := by
      have hz : Continuous fun z : {z : Z // 1 ≤ r z} => z.1 := continuous_subtype_val
      refine (continuous_fst.comp hz).prodMk (hτ.comp (((continuous_const.mul
        (continuous_subtype_val.comp (continuous_snd.comp (continuous_snd.comp hz))).norm).add
        (continuous_subtype_val.comp (continuous_fst.comp (continuous_snd.comp hz)))).sub
        continuous_const))
    exact continuous_eval.comp ((continuous_subtype_val.comp (H.continuous.comp h1)).prodMk hsp)
  let inner' : Z → 𝔼 (k + 1) →L[ℝ] 𝔼 n := fun z =>
    (f z.1).1 (ball' ((1 - (z.2.1 : ℝ) / 2)⁻¹ • (z.2.2 : 𝔼 (k + 1))))
  have hden : ∀ z : Z, 0 < 1 - (z.2.1 : ℝ) / 2 := fun z => by
    linarith [z.2.1.2.2]
  have hinner : Continuous inner' := by
    have h1 : Continuous fun z : Z => (1 - (z.2.1 : ℝ) / 2)⁻¹ • (z.2.2 : 𝔼 (k + 1)) := by
      refine ((continuous_const.sub ((continuous_subtype_val.comp
        (continuous_fst.comp continuous_snd)).div_const 2)).inv₀ fun z => (hden z).ne').smul
        (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))
    exact continuous_eval.comp ((continuous_subtype_val.comp (f.continuous.comp
      continuous_fst)).prodMk (hball.comp h1))
  have hH0 : ∀ (x : Fin j → I) (q : Sphere (k + 1)),
      (H (x, 0)).1 q = (f x).1 ⟨q, sphere_subset_closedBall q.2⟩ := fun x q => by
    rw [h0 x]
    rfl
  have hagree : ∀ z (hz : 1 ≤ r z), r z = 1 → outer ⟨z, hz⟩ = inner' z := by
    intro z hz he
    have h1 : ‖(z.2.2 : 𝔼 (k + 1))‖ = 1 - (z.2.1 : ℝ) / 2 := by
      simp only [r] at he
      linarith
    have h2 : τ (2 * ‖(z.2.2 : 𝔼 (k + 1))‖ + z.2.1 - 2) = 0 :=
      projIcc_of_le_left _ (by rw [h1]; linarith)
    have h3 : ball' ((1 - (z.2.1 : ℝ) / 2)⁻¹ • (z.2.2 : 𝔼 (k + 1))) =
        ⟨sp ⟨z, hz⟩, sphere_subset_closedBall (sp ⟨z, hz⟩).2⟩ := by
      refine Subtype.ext ?_
      have h4 : ‖(1 - (z.2.1 : ℝ) / 2)⁻¹ • (z.2.2 : 𝔼 (k + 1))‖ = 1 := by
        rw [norm_smul, norm_inv, Real.norm_of_nonneg (hden z).le, h1,
          inv_mul_cancel₀ (hden z).ne']
      rw [hball1 _ h4.le]
      change _ = ‖(z.2.2 : 𝔼 (k + 1))‖⁻¹ • (z.2.2 : 𝔼 (k + 1))
      rw [h1]
    change (H (z.1, τ (2 * ‖(z.2.2 : 𝔼 (k + 1))‖ + z.2.1 - 2))).1 (sp ⟨z, hz⟩) = inner' z
    rw [h2, hH0]
    change _ = (f z.1).1 (ball' _)
    rw [h3]
  let G : Z → 𝔼 (k + 1) →L[ℝ] 𝔼 n := fun z => if hz : 1 ≤ r z then outer ⟨z, hz⟩ else inner' z
  have hG : Continuous G := continuous_dite_le hr hinner houter hagree
  have hGi : ∀ z, Injective (G z) := by
    intro z
    change Injective ⇑(if hz : 1 ≤ r z then outer ⟨z, hz⟩ else inner' z)
    split_ifs
    exacts [(H _).2.1 _, (f _).2.1 _]
  have hGs : ∀ (x : Fin j → I) (t : I), G (x, t, southDisk k) = g.toContinuousLinearMap := by
    intro x t
    have hn : ‖(southDisk k : 𝔼 (k + 1))‖ = 1 := norm_southPole
    have h1 : 1 ≤ r (x, t, southDisk k) := by
      simp only [r, hn]
      linarith [t.2.1]
    rw [show G (x, t, southDisk k) = outer ⟨_, h1⟩ from dite_eq_left h1]
    change (H (x, _)).1 (sp ⟨_, h1⟩) = _
    have h2 : sp ⟨_, h1⟩ = southPoint k := by
      refine Subtype.ext ?_
      change ‖(southDisk k : 𝔼 (k + 1))‖⁻¹ • (southDisk k : 𝔼 (k + 1)) = southPole k
      rw [hn, inv_one, one_smul]
      rfl
    rw [h2]
    exact (H _).2.2
  let W : (Fin j → I) × I → BasedDiskFrame g := fun q =>
    ⟨⟨fun y => G (q.1, q.2, y), hG.comp (continuous_const.prodMk (continuous_const.prodMk
      continuous_id))⟩, fun y => hGi _, hGs q.1 q.2⟩
  have hW : Continuous W := by
    refine Continuous.subtype_mk (ContinuousMap.continuous_of_continuous_uncurry _ ?_) _
    exact hG.comp ((continuous_fst.comp continuous_fst).prodMk
      ((continuous_snd.comp continuous_fst).prodMk continuous_snd))
  refine ⟨⟨W, hW⟩, fun z => ?_, fun x => ?_⟩
  · obtain ⟨x, t⟩ := z
    refine Subtype.ext (ContinuousMap.ext fun q => ?_)
    have hn : ‖(q : 𝔼 (k + 1))‖ = 1 := mem_sphere_zero_iff_norm.1 q.2
    have h1 : 1 ≤ r (x, t, ⟨q, sphere_subset_closedBall q.2⟩) := by
      simp only [r, hn]
      linarith [t.2.1]
    change G (x, t, ⟨q, _⟩) = (H (x, t)).1 q
    rw [show G (x, t, ⟨q, sphere_subset_closedBall q.2⟩) = outer ⟨_, h1⟩ from dite_eq_left h1]
    have h2 : sp ⟨_, h1⟩ = q := by
      refine Subtype.ext ?_
      change ‖(q : 𝔼 (k + 1))‖⁻¹ • (q : 𝔼 (k + 1)) = q
      rw [hn, inv_one, one_smul]
    have h3 : τ (2 * ‖(q : 𝔼 (k + 1))‖ + t - 2) = t := by
      rw [hn, show 2 * 1 + (t : ℝ) - 2 = t by ring]
      exact projIcc_val _ _
    change (H (x, τ (2 * ‖(q : 𝔼 (k + 1))‖ + t - 2))).1 (sp ⟨_, h1⟩) = _
    rw [h2, h3]
  · refine Subtype.ext (ContinuousMap.ext fun y => ?_)
    change G (x, 0, y) = (f x).1 y
    have hy : ‖(y : 𝔼 (k + 1))‖ ≤ 1 := mem_closedBall_zero_iff.1 y.2
    have h2 : inner' (x, 0, y) = (f x).1 y := by
      change (f x).1 (ball' ((1 - ((0 : I) : ℝ) / 2)⁻¹ • (y : 𝔼 (k + 1)))) = _
      have h : ball' ((1 - ((0 : I) : ℝ) / 2)⁻¹ • (y : 𝔼 (k + 1))) = y := by
        refine Subtype.ext ?_
        rw [Set.Icc.coe_zero, zero_div, sub_zero, inv_one, one_smul, hball1 _ hy]
      rw [h]
    by_cases h1 : 1 ≤ r (x, 0, y)
    · have he : r (x, 0, y) = 1 := by
        refine le_antisymm ?_ h1
        simp only [r, Set.Icc.coe_zero, zero_div, add_zero]
        exact hy
      rw [show G (x, 0, y) = outer ⟨_, h1⟩ from dite_eq_left h1, hagree _ h1 he, h2]
    · rw [show G (x, 0, y) = inner' (x, 0, y) from dite_eq_right h1, h2]

end Novikov.WallSurgery.Smale
