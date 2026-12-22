module

public import Novikov.Fibering.ChapterVI.CutRelative
public import Novikov.Fibering.Exchange.Cutoff
public import Novikov.Fibering.Exchange.Descend
public import Novikov.Fibering.Exchange.Shift

@[expose] public section

noncomputable section

open Set Function Topology Filter Novikov.Fibering.ChapterVI Novikov.Fibering.ChapterII
open Novikov.SmoothCobordism
open scoped Manifold ContDiff

namespace Novikov.Fibering.ChapterVI

variable {k : ℕ} {M : CompactManifold.{0} (manifoldModel (k + 2))}
  {B : CompactManifold.{0} (closedModel (k + 1))} {β : BoundaryParametrization B M}
  {g : C(M, Circle)} (hg : RegularAtOne β g)

def angleFraction (w : (total hg).carrier) : ℝ := (show Cut g from w).1.2 / (2 * Real.pi)

theorem contMDiff_angleFraction :
    ContMDiff (cobordismModel (k + 1)) 𝓘(ℝ) ∞ (angleFraction hg) :=
  (contDiff_id.div_const _).comp_contMDiff (contMDiff_total_snd hg)

theorem angleFraction_mem (w : (total hg).carrier) : angleFraction hg w ∈ Icc (0 : ℝ) 1 := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have h := (show Cut g from w).2.2
  exact ⟨div_nonneg h.1 h2pi.le, (div_le_one h2pi).2 h.2⟩

theorem angleFraction_eq_zero_iff (w : (total hg).carrier) :
    angleFraction hg w = 0 ↔ w ∈ range (lower hg) := by
  have h2pi : (2 * Real.pi) ≠ 0 := by positivity
  constructor
  · intro h
    have h0 : (show Cut g from w).1.2 = 0 := (div_eq_zero_iff.1 h).resolve_right h2pi
    have hm : g (show Cut g from w).1.1 = 1 := by
      rw [← (show Cut g from w).2.1, h0, Circle.exp_zero]
    exact ⟨⟨_, hm⟩, Subtype.ext (Prod.ext rfl h0.symm)⟩
  · rintro ⟨m, rfl⟩
    exact zero_div _

theorem angleFraction_eq_one_iff (w : (total hg).carrier) :
    angleFraction hg w = 1 ↔ w ∈ range (upper hg) := by
  have h2pi : (2 * Real.pi) ≠ 0 := by positivity
  constructor
  · intro h
    have h0 : (show Cut g from w).1.2 = 2 * Real.pi := (div_eq_one_iff_eq h2pi).1 h
    have hm : g (show Cut g from w).1.1 = 1 := by
      rw [← (show Cut g from w).2.1, h0, Circle.exp_two_pi]
    exact ⟨⟨_, hm⟩, Subtype.ext (Prod.ext rfl h0.symm)⟩
  · rintro ⟨m, rfl⟩
    exact div_self h2pi

theorem mem_boundary_total_of_end (z : (total hg).carrier)
    (hz : (show Cut g from z).1.2 = 0 ∨ (show Cut g from z).1.2 = 2 * Real.pi ∨
      (show Cut g from z).1.1 ∈ (manifoldModel (k + 2)).boundary M) :
    z ∈ (cobordismModel (k + 1)).boundary (total hg).carrier := by
  set w : Cut g := z with hw
  have hd := mem_chartData_source hg w
  by_contra hb
  have hi' : (cobordismModel (k + 1)).IsInteriorPoint z := by
    by_contra hcon
    exact hb (((cobordismModel (k + 1)).isInteriorPoint_iff_not_isBoundaryPoint z).not_left.mp
      hcon)
  obtain ⟨h1, h2⟩ := (isInteriorPoint_total_iff hg (chartData hg w) w hd).1 hi'
  by_cases h0 : w.1.2 = 0
  · have hm : g w.1.1 = 1 := by rw [← w.2.1, h0, Circle.exp_zero]
    rw [chartData_of_eq_zero hg w h0 hm] at h2 hd
    change 0 < 1 * (adaptedChart hg ⟨w.1.1, hm⟩ w.1.1).1 (Fin.last (k + 1)) + 0 at h2
    rw [one_mul, add_zero, adaptedChart_last hg ⟨w.1.1, hm⟩ hd.1,
      (eq_one_iff_angle_eq_zero g _).1 hm] at h2
    exact lt_irrefl _ h2
  by_cases h3 : w.1.2 = 2 * Real.pi
  · have hm : g w.1.1 = 1 := by rw [← w.2.1, h3, Circle.exp_two_pi]
    rw [chartData_of_eq_two_pi hg w h3 hm] at h2 hd
    change 0 < -1 * (adaptedChart hg ⟨w.1.1, hm⟩ w.1.1).1 (Fin.last (k + 1)) + 0 at h2
    rw [add_zero, adaptedChart_last hg ⟨w.1.1, hm⟩ hd.1,
      (eq_one_iff_angle_eq_zero g _).1 hm, mul_zero] at h2
    exact lt_irrefl _ h2
  rw [chartData_of_interior hg w h0 h3] at h1 hd
  have hm : w.1.1 ∈ (manifoldModel (k + 2)).boundary M := (hz.resolve_left h0).resolve_left h3
  exact h1.ne' ((Novikov.HomotopySphere.mem_boundary_iff_coordinate (chart_mem_atlas _ _)
    hd.1).1 hm)

end Novikov.Fibering.ChapterVI

namespace Novikov.Fibering.Splitting

variable {k : ℕ} {M : CompactManifold.{0} (manifoldModel (k + 2))} {f : C(M, Circle)}
  {B : CompactManifold.{0} (closedModel (k + 1))} {β : BoundaryParametrization B M}
  {C : CircleCover f} (S : Splitting β C)

theorem regularAtOne : RegularAtOne β S.map :=
  ⟨S.smooth, S.regular, S.regular_boundary⟩

theorem exists_levelSplitting
    (hbs : ∀ b, Surjective (mfderiv (closedModel (k + 1)) (𝓡 1) (S.map ∘ β) b))
    (φ : (total S.regularAtOne).carrier → ℝ)
    (hφ : ContMDiff (cobordismModel (k + 1)) 𝓘(ℝ) ∞ φ) (hI : ∀ x, φ x ∈ Icc (0 : ℝ) 1)
    (h1 : ∀ z : Cut S.map, φ (show (total S.regularAtOne).carrier from z) = 1 →
      z.1.2 = 2 * Real.pi)
    (hnear : ∀ x ∈ (cobordismModel (k + 1)).boundary (total S.regularAtOne).carrier,
      φ =ᶠ[𝓝 x] angleFraction S.regularAtOne)
    {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1)
    (hreg : ∀ x, φ x = b → mfderiv (cobordismModel (k + 1)) 𝓘(ℝ) φ x ≠ 0) :
    ∃ (next : Splitting β C) (ρ : C(M, ℝ)), S.below ⊆ next.below ∧ next.below ⊆ S.belowT ∧
      next.above ⊆ S.above ∧ (∀ m, ρ m ∈ Icc (0 : ℝ) 1) ∧
      (∀ z : Cut S.map, φ (show (total S.regularAtOne).carrier from z) ≠
        z.1.2 / (2 * Real.pi) → ρ z.1.1 = 1) ∧
      (∀ x : ChapterVI.slab S, next.height x =
        2 * Real.pi * (φ (show (total S.regularAtOne).carrier from ChapterVI.slabMap S x) -
          b * ρ (C.proj x))) ∧
      Nonempty (Retraction (C := C) S.below (ChapterVI.slab S ∩ next.below)) ∧
      ∃ F : ℝ × C.total → C.total, Continuous F ∧ (∀ x, F (0, x) = x) ∧
        (∀ s t x, F (s, F (t, x)) = F (s + t, x)) ∧
        ∀ x, ρ (C.proj x) < 1 → S.height x ∈ Icc 0 (2 * Real.pi * b) →
          ∀ t, S.height x + t ∈ Icc 0 (2 * Real.pi * b) →
            S.height (F (t, x)) = S.height x + t ∧ ρ (C.proj (F (t, x))) = ρ (C.proj x) := by
  have hg : RegularAtOne β S.map := S.regularAtOne
  have hpi := Real.pi_pos
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  set bd := (manifoldModel (k + 2)).boundary M with hbd
  set E : Set (total hg).carrier := closure {x | φ x ≠ angleFraction hg x} with hE
  have hEc : IsCompact E := isClosed_closure.isCompact
  have hEbd (x) (hx : x ∈ E) : x ∉ (cobordismModel (k + 1)).boundary (total hg).carrier :=
    fun hb => by
      obtain ⟨y, hy, hne⟩ := mem_closure_iff_nhds.1 hx _ (hnear x hb)
      exact hne hy
  set K : Set M := (fun x : (total hg).carrier => (show Cut S.map from x).1.1) '' E with hK
  have hKc : IsCompact K := hEc.image (contMDiff_total_fst hg).continuous
  have hKb : Disjoint K bd := by
    rw [disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ hb
    exact hEbd x hx (mem_boundary_total_of_end hg x (Or.inr (Or.inr hb)))
  obtain ⟨width, hwidth, hends⟩ : ∃ δ > 0, ∀ z : Cut S.map,
      z.1.2 < δ ∨ 2 * Real.pi - δ < z.1.2 →
        φ (show (total hg).carrier from z) = z.1.2 / (2 * Real.pi) := by
    have hcont : Continuous fun x : (total hg).carrier => min (show Cut S.map from x).1.2
        (2 * Real.pi - (show Cut S.map from x).1.2) := by
      have h : Continuous fun x : (total hg).carrier => (show Cut S.map from x).1.2 :=
        continuous_snd.comp continuous_subtype_val
      exact h.min (continuous_const.sub h)
    have hpos (x) (hx : x ∈ E) : 0 < min (show Cut S.map from x).1.2
        (2 * Real.pi - (show Cut S.map from x).1.2) := by
      have h := (show Cut S.map from x).2.2
      refine lt_min (h.1.lt_of_ne fun e => hEbd x hx ?_)
        (sub_pos.2 (h.2.lt_of_ne fun e => hEbd x hx ?_))
      · exact mem_boundary_total_of_end hg x (Or.inl e.symm)
      · exact mem_boundary_total_of_end hg x (Or.inr (Or.inl e))
    obtain ⟨δ, hδ, hle⟩ : ∃ δ > 0, ∀ x ∈ E, δ ≤ min (show Cut S.map from x).1.2
        (2 * Real.pi - (show Cut S.map from x).1.2) := by
      rcases E.eq_empty_or_nonempty with he | he
      · exact ⟨1, one_pos, by simp [he]⟩
      · obtain ⟨x, hx, hmin⟩ := hEc.exists_isMinOn he hcont.continuousOn
        exact ⟨_, hpos x hx, fun y hy => hmin hy⟩
    refine ⟨δ, hδ, fun z hz => ?_⟩
    by_contra hne
    have h := hle z (subset_closure hne)
    change δ ≤ min z.1.2 (2 * Real.pi - z.1.2) at h
    rcases hz with hz | hz
    · linarith [min_le_left z.1.2 (2 * Real.pi - z.1.2)]
    · linarith [min_le_right z.1.2 (2 * Real.pi - z.1.2)]
  obtain ⟨w, hw, hwz⟩ := exists_descend hg φ hφ hwidth hends
  obtain ⟨Φ, hΦN⟩ := exists_fibreFlow S hg hbs
  obtain ⟨δc, hδc, hδcπ, hcut⟩ := exists_invariantCutoff hg Φ hb0.le hb1
  obtain ⟨ρ, hρ, hρI, hρbd, hρK, hρinv⟩ := hcut K hKc hKb
  have hwK (m : M) (hm : m ∉ K) : w m = 0 := by
    obtain ⟨x, hx⟩ := C.isQuotientCoveringMap.toIsQuotientMap.surjective m
    obtain ⟨z, hz⟩ : ∃ z : Cut S.map, z.1.1 = m := by
      refine ⟨⟨(m, Int.fract (S.height x / (2 * Real.pi)) * (2 * Real.pi)), ?_,
        mul_nonneg (Int.fract_nonneg _) h2pi.le,
        mul_le_of_le_one_left h2pi.le (Int.fract_lt_one _).le⟩, rfl⟩
      change Circle.exp (Int.fract _ * (2 * Real.pi)) = S.map m
      rw [← hx, ← S.exp_height]
      refine Circle.exp_eq_exp.2 ⟨-⌊S.height x / (2 * Real.pi)⌋, ?_⟩
      rw [Int.fract, sub_mul, div_mul_cancel₀ _ h2pi.ne', Int.cast_neg, neg_mul, sub_eq_add_neg]
    have h : φ (show (total hg).carrier from z) = angleFraction hg z := by
      by_contra hne
      exact hm ⟨z, subset_closure hne, hz⟩
    rw [← hz, hwz z, sub_eq_zero]
    exact h
  set δn : ℝ := min width 1 with hδn
  have hδnpos : 0 < δn := lt_min hwidth one_pos
  have hwN (m : M) (hm : |angle S.map 1 m| < δn) : w m = 0 := by
    have he : Circle.exp (angle S.map 1 m) = S.map m := by
      conv_rhs => rw [eq_mul_exp_angle S.map 1 m, one_mul]
    have h := abs_lt.1 (hm.trans_le (min_le_left _ _))
    have h3 := abs_lt.1 (hm.trans_le (min_le_right _ _))
    have hπ3 := Real.pi_gt_three
    rcases le_or_gt 0 (angle S.map 1 m) with h0 | h0
    · let z : Cut S.map := ⟨(m, angle S.map 1 m), he, h0, by linarith⟩
      rw [show m = z.1.1 from rfl, hwz z, hends z (Or.inl h.2), sub_self]
    · let z : Cut S.map := ⟨(m, angle S.map 1 m + 2 * Real.pi), by
        rw [Circle.exp_add, Circle.exp_two_pi, mul_one, he], by linarith, by linarith⟩
      have h4 : 2 * Real.pi - width < z.1.2 := by
        change _ < angle S.map 1 m + 2 * Real.pi
        linarith
      rw [show m = z.1.1 from rfl, hwz z, hends z (Or.inr h4), sub_self]
  let u : C(M, ℝ) := ⟨fun m => 2 * Real.pi * (b * ρ m - w m),
    continuous_const.mul ((continuous_const.mul ρ.continuous).sub w.continuous)⟩
  have hu : ContMDiff (manifoldModel (k + 2)) 𝓘(ℝ) ∞ u :=
    (contDiff_const.mul contDiff_id).comp_contMDiff
      (((contDiff_const.mul contDiff_id).comp_contMDiff hρ).sub hw)
  have hub (c) : u (β c) = 0 := by
    have hc : β c ∈ bd := by
      rw [hbd, ← β.range_eq]
      exact mem_range_self c
    change 2 * Real.pi * (b * ρ (β c) - w (β c)) = 0
    rw [hρbd _ hc, hwK _ fun h => hKb.le_bot ⟨h, hc⟩, mul_zero, sub_zero, mul_zero]
  set zc := Circle.exp (Real.pi * b) with hzc
  have hzcN (m : M) (t : ℝ) (ht : S.map m = Circle.exp t) (h0 : 0 ≤ t) (h2 : t ≤ Real.pi * b + δc) :
      angle S.map zc m = t - Real.pi * b := by
    have hb' : 0 ≤ Real.pi * b := mul_nonneg hpi.le hb0.le
    change Complex.arg ((zc⁻¹ * S.map m : Circle) : ℂ) = _
    rw [ht, hzc, ← Circle.exp_neg, ← Circle.exp_add, neg_add_eq_sub,
      Circle.arg_exp (by linarith) (by linarith)]
  have hreg' (m : M) (hm : S.shiftMap u m = 1) :
      Surjective (mfderiv (manifoldModel (k + 2)) (𝓡 1) (S.shiftMap u) m) := by
    have hsm : ContMDiff (manifoldModel (k + 2)) (𝓡 1) ∞ (S.shiftMap u) :=
      S.smooth.mul (contMDiff_circleExp.comp hu.neg)
    have hsmd := (hsm m).mdifferentiableAt (by simp)
    have hgm : S.map m = Circle.exp (u m) := by
      change S.map m * Circle.exp (-u m) = 1 at hm
      rwa [Circle.exp_neg, mul_inv_eq_one] at hm
    rcases (hρI m).2.lt_or_eq with hlt | heq
    · have hmK : m ∉ K := fun h => hlt.ne (hρK m h)
      have hwm := hwK m hmK
      have hum : u m = 2 * Real.pi * b * ρ m := by
        change 2 * Real.pi * (b * ρ m - w m) = _
        rw [hwm, sub_zero, ← mul_assoc]
      have hρ0 := (hρI m).1
      have h2b : 2 * Real.pi * b * ρ m ≤ 2 * Real.pi * b :=
        mul_le_of_le_one_right (by positivity) hlt.le
      have hang : angle S.map zc m = 2 * Real.pi * b * ρ m - Real.pi * b := by
        have h3 : 0 ≤ 2 * Real.pi * b * ρ m := mul_nonneg (by positivity) hρ0
        change Complex.arg ((zc⁻¹ * S.map m : Circle) : ℂ) = _
        have h4 : Real.pi * b < Real.pi := mul_lt_of_lt_one_right hpi hb1
        rw [hgm, hum, hzc, ← Circle.exp_neg, ← Circle.exp_add, neg_add_eq_sub,
          Circle.arg_exp (by linarith) (by linarith)]
      have habs : |angle S.map zc m| ≤ Real.pi * b := by
        have h3 : 0 ≤ 2 * Real.pi * b * ρ m := mul_nonneg (by positivity) hρ0
        rw [hang]
        exact abs_le.2 ⟨by linarith, by linarith⟩
      have hflow : ∀ᶠ t in 𝓝 (0 : ℝ), S.shiftMap u (Φ.map m t) = Circle.exp t := by
        have hc : Continuous fun t => Φ.map m t :=
          Φ.continuous.comp (continuous_const.prodMk continuous_id)
        have h0 : ∀ᶠ t in 𝓝 (0 : ℝ), Φ.map m t ∉ K := by
          refine hc.continuousAt.preimage_mem_nhds (hKc.isClosed.isOpen_compl.mem_nhds ?_)
          change Φ.map m 0 ∉ K
          rwa [Φ.zero]
        have h5 : ∀ᶠ t in 𝓝 (0 : ℝ), |t| < δc := by
          refine continuous_abs.continuousAt.eventually_lt_const ?_
          rwa [abs_zero]
        filter_upwards [h0, h5] with t htK htδ
        have htar : |angle S.map zc m + t| ≤ Real.pi * b + δc :=
          (abs_add_le _ _).trans (add_le_add habs htδ.le)
        obtain ⟨hS, hρt⟩ := hρinv m (habs.trans (by linarith)) hlt t htar
        have hu' : u (Φ.map m t) = u m := by
          change 2 * Real.pi * (b * ρ (Φ.map m t) - w (Φ.map m t)) =
            2 * Real.pi * (b * ρ m - w m)
          rw [hρt, hwK _ htK, hwm]
        change S.map (Φ.map m t) * Circle.exp (-u (Φ.map m t)) = Circle.exp t
        rw [Φ.angle_map m t hS, hu', hgm, mul_right_comm, ← Circle.exp_add, add_neg_cancel,
          Circle.exp_zero, one_mul]
      have he : Surjective (mfderiv 𝓘(ℝ) (𝓡 1) (fun t : ℝ => Circle.exp t) 0) := by
        refine (surjective_mfderiv_iff_of_eventuallyEq_exp (I := 𝓘(ℝ)) (z := 1) (θ := id)
          ((contMDiff_circleExp (m := ∞) 0).mdifferentiableAt (by simp)) mdifferentiableAt_id
          (Eventually.of_forall fun t => (one_mul _).symm)).2 fun h => ?_
        rw [mfderiv_id] at h
        exact one_ne_zero (α := ℝ) (DFunLike.congr_fun h (1 : ℝ))
      have hγ : MDifferentiableAt 𝓘(ℝ) (manifoldModel (k + 2)) (fun t => Φ.map m t) 0 :=
        (Φ.contMDiff.comp (contMDiff_const.prodMk contMDiff_id) 0).mdifferentiableAt (by simp)
      have hsmd' : MDifferentiableAt (manifoldModel (k + 2)) (𝓡 1) (S.shiftMap u) (Φ.map m 0) :=
        (hsm _).mdifferentiableAt (by simp)
      have hchain := mfderiv_comp (0 : ℝ) hsmd' hγ
      have h6 : mfderiv 𝓘(ℝ) (𝓡 1) (S.shiftMap u ∘ fun t => Φ.map m t) 0 =
          mfderiv 𝓘(ℝ) (𝓡 1) (fun t : ℝ => Circle.exp t) 0 :=
        Filter.EventuallyEq.mfderiv_eq hflow
      have h7 : Surjective (mfderiv (manifoldModel (k + 2)) (𝓡 1) (S.shiftMap u)
          (Φ.map m 0)) := by
        intro v
        have h8 : Surjective (mfderiv 𝓘(ℝ) (𝓡 1) (S.shiftMap u ∘ fun t => Φ.map m t) 0) := by
          rw [h6]
          exact he
        rw [hchain] at h8
        have h0 : (S.shiftMap u ∘ fun t => Φ.map m t) 0 = Circle.exp 0 :=
          hflow.self_of_nhds
        obtain ⟨a, ha⟩ := h8 v
        exact ⟨mfderiv 𝓘(ℝ) (manifoldModel (k + 2)) (fun t => Φ.map m t) 0 a, ha⟩
      rwa [Φ.zero] at h7
    · have hmbd : m ∉ bd := fun h => by
        rw [hρbd m h] at heq
        exact zero_ne_one heq
      have hgm1 : S.map m ≠ 1 := fun h => by
        have h0 : angle S.map 1 m = 0 := (eq_one_iff_angle_eq_zero S.map m).1 h
        have hwm : w m = 0 := hwN m (by rwa [h0, abs_zero])
        have h3 : Circle.exp (2 * Real.pi * b) = 1 := by
          have h4 : u m = 2 * Real.pi * b := by
            change 2 * Real.pi * (b * ρ m - w m) = _
            rw [heq, hwm, mul_one, sub_zero]
          rw [← h4, ← hgm, h]
        obtain ⟨n, hn⟩ := Circle.exp_eq_one.1 h3
        have h5 : b = n := by
          refine mul_left_cancel₀ h2pi.ne' ?_
          rw [hn, mul_comm]
        have h6 : 0 < n := by exact_mod_cast h5 ▸ hb0
        have h7 : n < 1 := by exact_mod_cast h5 ▸ hb1
        omega
      set z : Circle := Circle.exp Real.pi with hz
      have hdom (y : M) (hy : S.map y ≠ 1) : y ∈ angleDomain S.map z := by
        change ((z⁻¹ * S.map y : Circle) : ℂ) ∈ Complex.slitPlane
        refine Complex.mem_slitPlane_iff_arg.2 ⟨fun h => hy ?_, Circle.coe_ne_zero _⟩
        have h1 : z⁻¹ * S.map y = Circle.exp Real.pi := by
          rw [← Circle.exp_arg (z⁻¹ * S.map y), h]
        rw [inv_mul_eq_iff_eq_mul] at h1
        rw [h1, hz, ← Circle.exp_add, ← two_mul, Circle.exp_two_pi]
      let t : M → ℝ := fun y => Real.pi + angle S.map z y
      have ht0 (y : M) : 0 < t y := by
        have := neg_pi_lt_angle S.map z y
        change 0 < Real.pi + angle S.map z y
        linarith
      have ht1 (y : M) (hy : S.map y ≠ 1) : t y < 2 * Real.pi := by
        have := angle_ne_pi S.map (hdom y hy)
        change Real.pi + angle S.map z y < 2 * Real.pi
        linarith
      have hte (y : M) : Circle.exp (t y) = S.map y := by
        rw [Circle.exp_add, ← hz]
        exact (eq_mul_exp_angle S.map z y).symm
      classical
      let σ : M → (total hg).carrier := fun y =>
        if h : S.map y = 1 then (show Cut S.map from ChapterVI.slabMap S
          (ChapterVI.surjective_slabMap S (lowerPoint ⟨y, h⟩)).choose)
        else (show Cut S.map from ⟨(y, t y), hte y, (ht0 y).le, (ht1 y h).le⟩)
      have hne : ∀ᶠ y in 𝓝 m, S.map y ≠ 1 := S.map.continuous.continuousAt.eventually_ne hgm1
      have hσ : ∀ᶠ y in 𝓝 m, (show Cut S.map from σ y).1 = (y, t y) := by
        filter_upwards [hne] with y hy
        exact congrArg (fun a : Cut S.map => a.1) (dite_eq_right hy)
      have htc : ContMDiffAt (manifoldModel (k + 2)) 𝓘(ℝ) ∞ t m :=
        contMDiffAt_const.add ((contMDiffOn_angle (z := z) S.smooth).contMDiffAt
          ((isOpen_angleDomain S.map.continuous z).mem_nhds (hdom m hgm1)))
      have hσm : (show Cut S.map from σ m).1 = (m, t m) := hσ.self_of_nhds
      have hsec := contMDiffAt_section hg t σ (show Cut S.map from σ m) hσ htc.continuousAt rfl
        (by rw [hσm]; exact ht0 m) (by rw [hσm]; exact ht1 m hgm1)
      have hlocal (y : M) (hy : (show Cut S.map from σ y).1 = (y, t y)) :
          S.shiftMap u y = 1 * Circle.exp (2 * Real.pi * (φ (σ y) - b * ρ y)) := by
        have h3 := hwz (show Cut S.map from σ y)
        rw [show (show Cut S.map from σ y).1.1 = y from congrArg Prod.fst hy,
          show (show Cut S.map from σ y).1.2 = t y from congrArg Prod.snd hy] at h3
        have h4 : 2 * Real.pi * (φ (σ y) - b * ρ y) = t y + -u y := by
          change _ = t y + -(2 * Real.pi * (b * ρ y - w y))
          rw [h3]
          change 2 * Real.pi * (φ (σ y) - b * ρ y) =
            t y + -(2 * Real.pi * (b * ρ y - (φ (σ y) - t y / (2 * Real.pi))))
          field_simp
          ring
        rw [one_mul, h4, Circle.exp_add, hte]
        rfl
      have hφm : φ (σ m) = b := by
        have h3 : Circle.exp (2 * Real.pi * (φ (σ m) - b * ρ m)) = 1 := by
          rw [← one_mul (Circle.exp _), ← hlocal m hσm]
          exact hm
        obtain ⟨n, hn⟩ := Circle.exp_eq_one.1 h3
        rw [heq, mul_one, mul_comm (n : ℝ)] at hn
        have h4 := mul_left_cancel₀ h2pi.ne' hn
        have h5 := hI (σ m)
        have h6 : -1 < (n : ℝ) := by linarith [h5.1]
        have h7 : (n : ℝ) < 1 := by linarith [h5.2]
        have h8 : n = 0 := by
          have h9 : -1 < n := by exact_mod_cast h6
          have h10 : n < 1 := by exact_mod_cast h7
          omega
        rw [h8, Int.cast_zero] at h4
        linarith
      have hρ0 : mfderiv (manifoldModel (k + 2)) 𝓘(ℝ) ρ m = 0 := by
        have hint : (manifoldModel (k + 2)).IsInteriorPoint m := by
          by_contra hcon
          exact hmbd (((manifoldModel (k + 2)).isInteriorPoint_iff_not_isBoundaryPoint
            m).not_left.mp hcon)
        set e := extChartAt (manifoldModel (k + 2)) m with he
        have hmax : IsLocalMax (ρ ∘ e.symm) (e m) := by
          refine Eventually.of_forall fun y => ?_
          change ρ (e.symm y) ≤ ρ (e.symm (e m))
          rw [e.left_inv (mem_extChartAt_source m), heq]
          exact (hρI _).2
        have hrange : range (manifoldModel (k + 2)) ∈ 𝓝 (e m) :=
          mem_interior_iff_mem_nhds.1 hint
        rw [((hρ m).mdifferentiableAt (by simp)).mfderiv]
        change fderivWithin ℝ (ρ ∘ e.symm) (range (manifoldModel (k + 2))) (e m) = 0
        rw [fderivWithin_of_mem_nhds hrange]
        exact hmax.fderiv_eq_zero
      have hfst : ∀ᶠ x in 𝓝 (σ m), σ (show Cut S.map from x).1.1 = x := by
        have h3 : Continuous fun x : (total hg).carrier => (show Cut S.map from x).1.2 :=
          continuous_snd.comp continuous_subtype_val
        have h4 : ∀ᶠ x in 𝓝 (σ m), (show Cut S.map from x).1.2 ∈ Ioo 0 (2 * Real.pi) := by
          refine h3.continuousAt.preimage_mem_nhds (Ioo_mem_nhds ?_ ?_)
          · change 0 < (show Cut S.map from σ m).1.2
            rw [hσm]
            exact ht0 m
          · change (show Cut S.map from σ m).1.2 < 2 * Real.pi
            rw [hσm]
            exact ht1 m hgm1
        filter_upwards [h4] with x hx
        set a : Cut S.map := x with ha
        have hy : S.map a.1.1 ≠ 1 := fun h => by
          obtain ⟨n, hn⟩ := Circle.exp_eq_one.1 (a.2.1.trans h)
          have h5 : (0 : ℝ) < n := by
            refine pos_of_mul_pos_left (hn ▸ hx.1) h2pi.le
          have h6 : (n : ℝ) < 1 := by
            refine lt_of_mul_lt_mul_right ?_ h2pi.le
            rw [one_mul, ← hn]
            exact hx.2
          have h7 : 0 < n := by exact_mod_cast h5
          have h8 : n < 1 := by exact_mod_cast h6
          omega
        have h9 : t a.1.1 = a.1.2 := by
          have h10 : Circle.exp (t a.1.1) = Circle.exp a.1.2 := by rw [hte, a.2.1]
          obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 h10
          have h11 := ht0 a.1.1
          have h12 := ht1 a.1.1 hy
          have h13 : (n : ℝ) < 1 := by
            refine lt_of_mul_lt_mul_right ?_ h2pi.le
            linarith [hx.1]
          have h14 : -1 < (n : ℝ) := by
            refine lt_of_mul_lt_mul_right ?_ h2pi.le
            linarith [hx.2]
          have h15 : n = 0 := by
            have h16 : -1 < n := by exact_mod_cast h14
            have h17 : n < 1 := by exact_mod_cast h13
            omega
          rw [hn, h15, Int.cast_zero, zero_mul, add_zero]
        refine (dite_eq_right hy).trans (Subtype.ext (Prod.ext rfl h9))
      have hσs : Surjective (mfderiv (manifoldModel (k + 2)) (cobordismModel (k + 1)) σ m) := by
        have hfm : (show Cut S.map from σ m).1.1 = m := congrArg Prod.fst hσm
        have hsec' : MDifferentiableAt (manifoldModel (k + 2)) (cobordismModel (k + 1)) σ
            (show Cut S.map from σ m).1.1 := by
          rw [hfm]
          exact hsec.mdifferentiableAt (by simp)
        have h3 := mfderiv_comp (σ m) (g := σ)
          (f := fun x : (total hg).carrier => (show Cut S.map from x).1.1) hsec'
          (((contMDiff_total_fst hg) (σ m)).mdifferentiableAt (by simp))
        have h4 : mfderiv (cobordismModel (k + 1)) (cobordismModel (k + 1))
            (σ ∘ fun x : (total hg).carrier => (show Cut S.map from x).1.1) (σ m) =
              mfderiv (cobordismModel (k + 1)) (cobordismModel (k + 1)) id (σ m) :=
          Filter.EventuallyEq.mfderiv_eq hfst
        rw [mfderiv_id] at h4
        have h5 := h4.symm.trans h3
        intro v
        have h6 := DFunLike.congr_fun h5 v
        rw [hfm] at h6
        exact ⟨_, h6.symm⟩
      have hφσ : MDifferentiableAt (manifoldModel (k + 2)) 𝓘(ℝ) (φ ∘ σ) m :=
        ((hφ _).comp m hsec).mdifferentiableAt (by simp)
      have hφσ0 : mfderiv (manifoldModel (k + 2)) 𝓘(ℝ) (φ ∘ σ) m ≠ 0 := by
        rw [mfderiv_comp m ((hφ _).mdifferentiableAt (by simp)) (hsec.mdifferentiableAt (by simp))]
        intro h
        refine hreg (σ m) hφm (DFunLike.ext _ _ fun v => ?_)
        obtain ⟨a, ha⟩ := hσs v
        rw [← ha]
        exact DFunLike.congr_fun h a
      set θ : M → ℝ := fun y => 2 * Real.pi * (φ (σ y) - b * ρ y) with hθ
      have hθs : MDifferentiableAt (manifoldModel (k + 2)) 𝓘(ℝ) θ m := by
        have h3 : ContMDiffAt (manifoldModel (k + 2)) 𝓘(ℝ) ∞ (fun y => φ (σ y) - b * ρ y) m :=
          ((hφ _).comp m hsec).sub
            ((contDiff_const.mul contDiff_id).comp_contMDiffAt (hρ m))
        exact ((contDiff_const.mul contDiff_id).comp_contMDiffAt h3).mdifferentiableAt (by simp)
      refine (surjective_mfderiv_iff_of_eventuallyEq_exp (z := 1) (θ := θ) hsmd hθs
        (by filter_upwards [hσ] with y hy using hlocal y hy)).2 fun h => hφσ0 ?_
      have h3 : φ ∘ σ = (2 * Real.pi)⁻¹ • θ + b • (ρ : M → ℝ) := by
        funext y
        change φ (σ y) = (2 * Real.pi)⁻¹ * (2 * Real.pi * (φ (σ y) - b * ρ y)) + b * ρ y
        rw [inv_mul_cancel_left₀ h2pi.ne', sub_add_cancel]
      have h4 := (hθs.hasMFDerivAt.const_smul (2 * Real.pi)⁻¹).add
        (((hρ m).mdifferentiableAt (by simp)).hasMFDerivAt.const_smul b)
      rw [← h3, h, hρ0] at h4
      refine h4.mfderiv.trans (DFunLike.ext _ _ fun v => ?_)
      change (2 * Real.pi)⁻¹ * (0 : ℝ) + b * (0 : ℝ) = 0
      rw [mul_zero, mul_zero, add_zero]
  set next := S.shift u hu hub hreg' with hnext
  have hslab (x : ChapterVI.slab S) : next.height x =
      2 * Real.pi *
        (φ (show (total hg).carrier from ChapterVI.slabMap S x) - b * ρ (C.proj x)) := by
    have h3 : w (C.proj x) =
        φ (show (total hg).carrier from ChapterVI.slabMap S x) - S.height x / (2 * Real.pi) :=
      hwz (ChapterVI.slabMap S x)
    change S.height x - 2 * Real.pi * (b * ρ (C.proj x) - w (C.proj x)) = _
    rw [h3]
    field_simp
    ring
  have key (x : C.total) : ∃ (n : ℤ) (x₀ : ChapterVI.slab S), S.height x₀ < 2 * Real.pi ∧
      S.height x = S.height x₀ + 2 * Real.pi * n ∧
      next.height x = 2 * Real.pi *
        (φ (show (total hg).carrier from ChapterVI.slabMap S x₀) - b * ρ (C.proj x₀) + n) ∧
      φ (show (total hg).carrier from ChapterVI.slabMap S x₀) < 1 := by
    set n : ℤ := ⌊S.height x / (2 * Real.pi)⌋ with hn
    have hlo : (n : ℝ) * (2 * Real.pi) ≤ S.height x := (le_div_iff₀ h2pi).1 (Int.floor_le _)
    have hhi : S.height x < ((n : ℝ) + 1) * (2 * Real.pi) :=
      (div_lt_iff₀ h2pi).1 (Int.lt_floor_add_one _)
    have hd : (Multiplicative.toAdd (C.degree (C.t ^ (-n))) : ℤ) = -n := by
      rw [map_zpow, C.degree_t, toAdd_zpow, toAdd_ofAdd, zsmul_eq_mul, mul_one, Int.cast_id]
    have hh : S.height (C.t ^ (-n) • x) = S.height x - 2 * Real.pi * n := by
      rw [S.height_smul, hd]
      push_cast
      ring
    have hx₀ : C.t ^ (-n) • x ∈ ChapterVI.slab S := by
      refine ⟨?_, ?_⟩
      · rw [hh]
        linarith
      · change S.height (C.t ^ (-n) • x) ≤ 2 * Real.pi
        rw [hh]
        linarith
    have hlt : S.height (C.t ^ (-n) • x) < 2 * Real.pi := by
      rw [hh]
      linarith
    refine ⟨n, ⟨_, hx₀⟩, hlt, ?_, ?_, ?_⟩
    · change _ = S.height (C.t ^ (-n) • x) + _
      rw [hh]
      ring
    · have h3 : next.height (C.t ^ (-n) • x) = next.height x - 2 * Real.pi * n := by
        rw [next.height_smul, hd]
        push_cast
        ring
      have h4 := hslab ⟨_, hx₀⟩
      change next.height (C.t ^ (-n) • x) = _ at h4
      change next.height x = 2 * Real.pi *
        (φ (show (total hg).carrier from ChapterVI.slabMap S ⟨_, hx₀⟩) -
          b * ρ (C.proj (C.t ^ (-n) • x)) + n)
      rw [mul_add, ← h4, h3]
      ring
    · refine lt_of_le_of_ne (hI _).2 fun h => ?_
      exact hlt.ne (h1 _ h)
  have hbρ (m : M) : 0 ≤ b * ρ m ∧ b * ρ m < 1 :=
    ⟨mul_nonneg hb0.le (hρI m).1, (mul_le_of_le_one_right hb0.le (hρI m).2).trans_lt hb1⟩
  have hbelow : S.below ⊆ next.below := fun x hx => by
    obtain ⟨n, x₀, hlt, hH, hnx, h3⟩ := key x
    have hx' : S.height x ≤ 0 := hx
    change next.height x ≤ 0
    rw [hnx]
    refine mul_nonpos_of_nonneg_of_nonpos h2pi.le ?_
    have h0 : 0 ≤ S.height x₀ := x₀.2.1
    have hn : n ≤ 0 := by
      by_contra h
      have h4 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : (1 : ℤ) ≤ n)
      have := mul_le_mul_of_nonneg_left h4 h2pi.le
      linarith
    rcases hn.lt_or_eq with hn | hn
    · have h4 : (n : ℝ) ≤ -1 := by exact_mod_cast (by omega : n ≤ (-1 : ℤ))
      linarith [(hbρ (C.proj x₀)).1]
    · rw [hn, Int.cast_zero, mul_zero, add_zero] at hH
      have h4 : S.height x₀ = 0 := le_antisymm (hH ▸ hx') h0
      have h5 : φ (show (total hg).carrier from ChapterVI.slabMap S x₀) =
          S.height x₀ / (2 * Real.pi) :=
        hends (ChapterVI.slabMap S x₀) (Or.inl (by
          change S.height x₀ < width
          rw [h4]
          exact hwidth))
      rw [h5, h4, zero_div, hn, Int.cast_zero, add_zero, zero_sub, neg_nonpos]
      exact (hbρ _).1
  have hbelowT : next.below ⊆ S.belowT := fun x hx => by
    obtain ⟨n, x₀, hlt, hH, hnx, h3⟩ := key x
    have hx' : next.height x ≤ 0 := hx
    change S.height x ≤ 2 * Real.pi
    have h4 :
        φ (show (total hg).carrier from ChapterVI.slabMap S x₀) - b * ρ (C.proj x₀) + n ≤ 0 := by
      refine le_of_mul_le_mul_left ?_ h2pi
      rwa [mul_zero, ← hnx]
    have hn : n ≤ 0 := by
      by_contra h
      have h5 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : (1 : ℤ) ≤ n)
      linarith [(hbρ (C.proj x₀)).2, (hI (show (total hg).carrier from ChapterVI.slabMap S x₀)).1]
    have h5 : (n : ℝ) ≤ 0 := by exact_mod_cast hn
    have := mul_nonpos_of_nonneg_of_nonpos h2pi.le h5
    linarith
  have habove : next.above ⊆ S.above := fun x hx => by
    obtain ⟨n, x₀, hlt, hH, hnx, h3⟩ := key x
    have hx' : 0 ≤ next.height x := hx
    change 0 ≤ S.height x
    have h4 :
        0 ≤ φ (show (total hg).carrier from ChapterVI.slabMap S x₀) - b * ρ (C.proj x₀) + n := by
      refine le_of_mul_le_mul_left ?_ h2pi
      rwa [mul_zero, ← hnx]
    have hn : 0 ≤ n := by
      by_contra h
      have h5 : (n : ℝ) ≤ -1 := by exact_mod_cast (by omega : n ≤ (-1 : ℤ))
      linarith [(hbρ (C.proj x₀)).1]
    have h5 : (0 : ℝ) ≤ n := by exact_mod_cast hn
    have := mul_nonneg h2pi.le h5
    have h0 : 0 ≤ S.height x₀ := x₀.2.1
    linarith
  obtain ⟨δf, hδf, -, hflowS⟩ := exists_flow_width S Φ hΦN
  obtain ⟨F, hF, hF0, hFp⟩ := exists_liftedFlow S Φ
  have hFg (s t : ℝ) (x : C.total) : F (s, F (t, x)) = F (s + t, x) := by
    have h := C.isQuotientCoveringMap.isCoveringMap.eq_of_comp_eq
      (g₁ := fun s => F (s, F (t, x))) (g₂ := fun s => F (s + t, x))
      (hF.comp (continuous_id.prodMk continuous_const))
      (hF.comp ((continuous_id.add continuous_const).prodMk continuous_const))
      (funext fun q => by
        change C.proj (F (q, F (t, x))) = C.proj (F (q + t, x))
        rw [hFp, hFp, hFp, Φ.group, add_comm t q]) 0 (by rw [hF0, zero_add])
    exact congrFun h s
  have hflowF (x : C.total) (hρx : ρ (C.proj x) < 1)
      (hx : S.height x ∈ Icc 0 (2 * Real.pi * b)) (t : ℝ)
      (ht : S.height x + t ∈ Icc 0 (2 * Real.pi * b)) :
      S.height (F (t, x)) = S.height x + t ∧ ρ (C.proj (F (t, x))) = ρ (C.proj x) := by
    have h4 : Real.pi * b < Real.pi := mul_lt_of_lt_one_right hpi hb1
    have hb' : 0 ≤ Real.pi * b := mul_nonneg hpi.le hb0.le
    have hang : angle S.map zc (C.proj x) = S.height x - Real.pi * b := by
      change Complex.arg ((zc⁻¹ * S.map (C.proj x) : Circle) : ℂ) = _
      rw [← S.exp_height, hzc, ← Circle.exp_neg, ← Circle.exp_add, neg_add_eq_sub,
        Circle.arg_exp (by linarith [hx.1]) (by linarith [hx.2])]
    have h1 : |angle S.map zc (C.proj x)| ≤ Real.pi * b + δc := by
      rw [hang]
      exact abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have h2 : |angle S.map zc (C.proj x) + t| ≤ Real.pi * b + δc := by
      rw [hang]
      exact abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
    obtain ⟨hS, hρt⟩ := hρinv (C.proj x) h1 hρx t h2
    refine ⟨height_liftedFlow S Φ hF hF0 hFp t x hS, ?_⟩
    rw [hFp, hρt]
  refine ⟨next, ρ, hbelow, hbelowT, habove, hρI, fun z hz => hρK _ ⟨z, subset_closure hz, rfl⟩,
    hslab, ?_, F, hF, hF0, hFg, hflowF⟩
  set ε : ℝ := min (min δc (δf / 2)) (δn / 2) with hε
  have hεpos : 0 < ε := lt_min (lt_min hδc (half_pos hδf)) (half_pos hδnpos)
  have hεc : ε ≤ δc := (min_le_left _ _).trans (min_le_left _ _)
  have hεf : ε < δf := ((min_le_left _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hδf)
  have hεδ : ε < δn := (min_le_right _ _).trans_lt (half_lt_self hδnpos)
  have hε1 : ε ≤ 1 / 2 := (min_le_right _ _).trans
    (div_le_div_of_nonneg_right (min_le_right _ _) zero_le_two)
  let cH : C.total → ℝ := fun x => max 0 (min (S.height x) ε)
  have hcH : Continuous cH := continuous_const.max (S.height.continuous.min continuous_const)
  let Λ : unitInterval × C.total → C.total := fun p => F (-((p.1 : ℝ) * cH p.2), p.2)
  have hΛc : Continuous Λ := hF.comp ((((continuous_subtype_val.comp continuous_fst).mul
    (hcH.comp continuous_snd)).neg).prodMk continuous_snd)
  have hΛ0 (x : C.total) : Λ (0, x) = x := by
    change F (-(((0 : unitInterval) : ℝ) * cH x), x) = x
    rw [Set.Icc.coe_zero, zero_mul, neg_zero, hF0]
  have hΛfix (s : unitInterval) (x : C.total) (hx : S.height x ≤ 0) : Λ (s, x) = x := by
    have hc0 : cH x = 0 := max_eq_left ((min_le_left _ _).trans hx)
    change F (-((s : ℝ) * cH x), x) = x
    rw [hc0, mul_zero, neg_zero, hF0]
  have hflowx (x : C.total) (h0 : 0 ≤ S.height x) (hx : S.height x < ε) (s : unitInterval) :
      S.height (Λ (s, x)) = S.height x - s * S.height x ∧
        u (C.proj (Λ (s, x))) = u (C.proj x) := by
    have hcx : cH x = S.height x := by
      change max 0 (min (S.height x) ε) = _
      rw [min_eq_left hx.le, max_eq_right h0]
    set m := C.proj x with hm
    have hgm : S.map m = Circle.exp (S.height x) := (S.exp_height x).symm
    have hang : angle S.map 1 m = S.height x := by
      change Complex.arg ((1⁻¹ * S.map m : Circle) : ℂ) = _
      have hπ3 := Real.pi_gt_three
      rw [inv_one, one_mul, hgm, Circle.arg_exp (by linarith) (by linarith)]
    have hpath (r : ℝ) (hr0 : -S.height x ≤ r) (hr1 : r ≤ 0) :
        ∀ q ∈ uIcc 0 r, Φ.map m q ∈ Φ.S := by
      intro q hq
      rw [uIcc_of_ge hr1] at hq
      refine hflowS m ?_ q ?_
      · rw [hang, abs_of_nonneg h0]
        exact hx.trans hεf
      · rw [abs_of_nonpos hq.2]
        linarith [hq.1, hx.trans hεf]
    have hs0 : 0 ≤ (s : ℝ) * S.height x := mul_nonneg s.2.1 h0
    have hs1 : (s : ℝ) * S.height x ≤ S.height x := mul_le_of_le_one_left h0 s.2.2
    have hmap (q : unitInterval) : S.map (Φ.map m (-((q : ℝ) * S.height x))) =
        Circle.exp (S.height x - q * S.height x) := by
      have hq0 : 0 ≤ (q : ℝ) * S.height x := mul_nonneg q.2.1 h0
      have hq1 : (q : ℝ) * S.height x ≤ S.height x := mul_le_of_le_one_left h0 q.2.2
      rw [Φ.angle_map _ _ (hpath _ (neg_le_neg hq1) (neg_nonpos.2 hq0)), hgm, ← Circle.exp_add,
        ← sub_eq_add_neg]
    have hH : S.height (Λ (s, x)) = S.height x - s * S.height x := by
      change S.height (F (-((s : ℝ) * cH x), x)) = _
      rw [hcx, height_liftedFlow S Φ hF hF0 hFp _ x (hpath _ (neg_le_neg hs1) (neg_nonpos.2 hs0)),
        ← sub_eq_add_neg]
    refine ⟨hH, ?_⟩
    have hΛm : C.proj (Λ (s, x)) = Φ.map m (-((s : ℝ) * S.height x)) := by
      change C.proj (F (-((s : ℝ) * cH x), x)) = _
      rw [hFp, hcx]
    set m' := Φ.map m (-((s : ℝ) * S.height x)) with hm'
    have hang' : angle S.map 1 m' = S.height x - s * S.height x := by
      change Complex.arg ((1⁻¹ * S.map m' : Circle) : ℂ) = _
      have hπ3 := Real.pi_gt_three
      rw [inv_one, one_mul, hmap s, Circle.arg_exp (by linarith) (by linarith)]
    have hum (y : M) (hy : |angle S.map 1 y| < δn) : u y = 2 * Real.pi * (b * ρ y) := by
      change 2 * Real.pi * (b * ρ y - w y) = _
      rw [hwN y hy, sub_zero]
    have hρeq : ρ m' = ρ m := by
      have hb' : 0 ≤ Real.pi * b := mul_nonneg hpi.le hb0.le
      have h3 : angle S.map zc m = S.height x - Real.pi * b :=
        hzcN m _ hgm h0 (by linarith [hx.le.trans hεc])
      have h4 : angle S.map zc m' = S.height x - s * S.height x - Real.pi * b :=
        hzcN m' _ (hmap s) (by linarith) (by linarith [hx.le.trans hεc])
      have hwin (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ S.height x) :
          |a - Real.pi * b| ≤ Real.pi * b + δc :=
        abs_le.2 ⟨by linarith, by linarith [hx.le.trans hεc]⟩
      rcases (hρI m).2.lt_or_eq with hlt | heq
      · refine (hρinv m (h3 ▸ hwin _ h0 le_rfl) hlt _ ?_).2
        rw [h3, show S.height x - Real.pi * b + -((s : ℝ) * S.height x) =
          S.height x - s * S.height x - Real.pi * b by ring]
        exact hwin _ (by linarith) (by linarith)
      · refine le_antisymm (heq ▸ (hρI m').2) ?_
        by_contra hcon
        push Not at hcon
        have h5 := (hρinv m' (h4 ▸ hwin _ (by linarith) (by linarith)) (heq ▸ hcon)
          (s * S.height x) (by
            rw [h4, show S.height x - s * S.height x - Real.pi * b + s * S.height x =
              S.height x - Real.pi * b by ring]
            exact hwin _ h0 le_rfl)).2
        rw [hm', Φ.group, neg_add_cancel, Φ.zero] at h5
        exact hcon.ne' h5
    rw [hΛm, hum m' (by
        rw [hang', abs_of_nonneg (by linarith)]
        linarith [hx.trans hεδ]),
      hum m (by
        rw [hang, abs_of_nonneg h0]
        exact hx.trans hεδ), hρeq]
  have hmemY (x : C.total) (hx : x ∈ S.below ∪ ChapterVI.slab S ∩ next.below) (hxε : S.height x < ε)
      (s : unitInterval) (hpos : 0 < S.height x) :
      Λ (s, x) ∈ ChapterVI.slab S ∩ next.below ∧ S.height (Λ (s, x)) < ε := by
    have hxY : x ∈ ChapterVI.slab S ∩ next.below := hx.resolve_left fun h => not_le.2 hpos h
    obtain ⟨hH, hu'⟩ := hflowx x hpos.le hxε s
    have hs0 : 0 ≤ (s : ℝ) * S.height x := mul_nonneg s.2.1 hpos.le
    have hs1 : (s : ℝ) * S.height x ≤ S.height x := mul_le_of_le_one_left hpos.le s.2.2
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, by rw [hH]; linarith⟩
    · rw [hH]
      linarith
    · change S.height (Λ (s, x)) ≤ 2 * Real.pi
      have : S.height x ≤ 2 * Real.pi := hxY.1.2
      rw [hH]
      linarith
    · have h3 : next.height x ≤ 0 := hxY.2
      change S.height x - u (C.proj x) ≤ 0 at h3
      change S.height (Λ (s, x)) - u (C.proj (Λ (s, x))) ≤ 0
      rw [hH, hu']
      linarith
  have hsymm : Continuous fun p : unitInterval ×
      ({x | S.height x < ε} ∩ (S.below ∪ ChapterVI.slab S ∩ next.below) : Set C.total) =>
        Λ (unitInterval.symm p.1, p.2.1) :=
    hΛc.comp ((unitInterval.continuous_symm.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd))
  refine ⟨{
    nbhd := {x | S.height x < ε}
    isOpen := isOpen_lt S.height.continuous continuous_const
    subset := fun x (hx : S.height x ≤ 0) => lt_of_le_of_lt hx hεpos
    map := ⟨_, hsymm⟩
    one := fun x => ?_
    zero := fun x => ?_
    mem := fun t x => ?_
    fix := fun t x hx => hΛfix _ _ hx
    preserve := fun t x hx => ?_ }⟩
  · change Λ (unitInterval.symm 1, x.1) = x.1
    rw [unitInterval.symm_one, hΛ0]
  · change Λ (unitInterval.symm 0, x.1) ∈ S.below
    rw [unitInterval.symm_zero]
    rcases le_or_gt (S.height x.1) 0 with h | h
    · rw [hΛfix _ _ h]
      exact h
    · change S.height (Λ (1, x.1)) ≤ 0
      rw [(hflowx x.1 h.le x.2.1 1).1, Set.Icc.coe_one, one_mul, sub_self]
  · change Λ (unitInterval.symm t, x.1) ∈
      {x | S.height x < ε} ∩ (S.below ∪ ChapterVI.slab S ∩ next.below)
    rcases le_or_gt (S.height x.1) 0 with h | h
    · rw [hΛfix _ _ h]
      exact x.2
    · have := hmemY x.1 x.2.2 x.2.1 (unitInterval.symm t) h
      exact ⟨this.2, Or.inr this.1⟩
  · change Λ (unitInterval.symm t, x.1) ∈ ChapterVI.slab S ∩ next.below
    rcases le_or_gt (S.height x.1) 0 with h | h
    · rw [hΛfix _ _ h]
      exact hx
    · exact (hmemY x.1 x.2.2 x.2.1 (unitInterval.symm t) h).1

end Novikov.Fibering.Splitting
