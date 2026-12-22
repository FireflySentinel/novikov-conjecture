module

public import Novikov.HomotopySphere.EvenSurgery.SphereSumFrame

@[expose] public section

noncomputable section

open Set Function Metric Topology Filter Module
open scoped Manifold ContDiff RealInnerProductSpace

namespace Novikov.HomotopySphere.EvenSurgery

open SmoothCobordism (HandleSphere)

universe u

local instance factFinrankPaste (m : ℕ) :
    Fact (finrank ℝ (EuclideanSpace ℝ (Fin (m + 3))) = m + 2 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

variable {n m : ℕ} {V : Type u} [TopologicalSpace V] [T2Space V]
  [ChartedSpace (Fin (n + 1) → ℝ) V]

def southChart (z : EuclideanSpace ℝ (Fin (m + 2))) : HandleSphere (m + 3) :=
  chartPointSphere (-1) neg_one_sq z

theorem continuous_height : Continuous fun s : HandleSphere (m + 3) => s.1 0 :=
  (PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val

theorem exists_southChart_lt {R : ℝ} {s : HandleSphere (m + 3)} (hs : capHeight R < s.1 0)
    (hR : 0 ≤ R) : ∃ z, southChart z = s ∧ ‖z‖ < R := by
  obtain ⟨z, rfl⟩ := exists_chartPointSphere_eq neg_one_sq ((neg_one_lt_capHeight R).trans hs)
  refine ⟨z, rfl, lt_of_not_ge fun hc => ?_⟩
  rw [chartPointSphere_zero] at hs
  exact not_lt.2 (capHeight_le hR hc) hs

theorem exists_southChart_le {R : ℝ} {s : HandleSphere (m + 3)} (hs : capHeight R ≤ s.1 0)
    (hR : 0 ≤ R) : ∃ z, southChart z = s ∧ ‖z‖ ≤ R := by
  obtain ⟨z, rfl⟩ := exists_chartPointSphere_eq neg_one_sq ((neg_one_lt_capHeight R).trans_le hs)
  refine ⟨z, rfl, le_of_not_gt fun hc => ?_⟩
  rw [chartPointSphere_zero] at hs
  exact not_lt.2 hs (capHeight_lt hR hc)

theorem le_norm_of_southChart {R : ℝ} {z : EuclideanSpace ℝ (Fin (m + 2))}
    (hz : (southChart z).1 0 ≤ capHeight R) : R ≤ ‖z‖ := by
  refine le_of_not_gt fun hc => ?_
  change (chartPointSphere (-1) neg_one_sq z).1 0 ≤ capHeight R at hz
  rw [chartPointSphere_zero] at hz
  exact not_lt.2 hz (capHeight_lt (norm_nonneg z) hc)

structure Pasting (n m : ℕ) [ChartedSpace (Fin (n + 1) → ℝ) V]
    (f g H : C(HandleSphere (m + 3), V)) where
  map : C(HandleSphere (m + 3), V)
  isSphereImmersion : IsSphereImmersion n map
  inner : Set (HandleSphere (m + 3))
  outer : Set (HandleSphere (m + 3))
  isOpen_inner : IsOpen inner
  isOpen_outer : IsOpen outer
  cover : inner ∪ outer = univ
  map_inner : EqOn map g inner
  map_outer : EqOn map f outer
  other_inner : EqOn H f inner
  other_outer : EqOn H g outer
  retractInner : C(HandleSphere (m + 3), HandleSphere (m + 3))
  retractOuter : C(HandleSphere (m + 3), HandleSphere (m + 3))
  retractInner_eq : ∀ s ∈ inner, retractInner s = s
  retractOuter_eq : ∀ s ∈ outer, retractOuter s = s
  germ_inner : ∀ s, (f : HandleSphere (m + 3) → V) =ᶠ[𝓝 (retractInner s)] H
  germ_outer : ∀ s, (g : HandleSphere (m + 3) → V) =ᶠ[𝓝 (retractOuter s)] H

theorem nonempty_pasting {f g H : C(HandleSphere (m + 3), V)} (hf : IsSphereImmersion n f)
    (hg : IsSphereImmersion n g) {r a : ℝ} (hr : 0 < r) (ha : 0 < a) (har : a ≤ r / 16)
    (hfH : ∀ s : HandleSphere (m + 3), capHeight (r / 2) < s.1 0 → f s = H s)
    (hgH : ∀ s : HandleSphere (m + 3), s.1 0 < capHeight a → g s = H s) (O : Set V)
    (hneck : ∀ z : EuclideanSpace ℝ (Fin (m + 2)), r / 2 ≤ ‖z‖ → ‖z‖ ≤ r →
      f (southChart z) ∈ O)
    (hcore : ∀ z : EuclideanSpace ℝ (Fin (m + 2)), ‖z‖ < a → g (southChart z) ∉ O)
    (hfar : ∀ s : HandleSphere (m + 3), s.1 0 < capHeight r → f s ∉ range g) :
    Nonempty (Pasting n m f g H) := by
  classical
  have hlt : capHeight (r / 2) < capHeight a := capHeight_lt ha.le (by linarith)
  have hc1 : capHeight (r / 2) < capHeight (3 * r / 8) := capHeight_lt (by linarith) (by linarith)
  have hc2 : capHeight (3 * r / 8) < capHeight (r / 4) := capHeight_lt (by linarith) (by linarith)
  have hc3 : capHeight (r / 4) < capHeight (r / 8) := capHeight_lt (by linarith) (by linarith)
  have hc4 : capHeight (r / 8) < capHeight a := capHeight_lt ha.le (by linarith)
  have hρR₁ : 0 < 7 * r / 16 := by linarith
  have hρR₂ : 0 < 3 * r / 32 := by linarith
  have hc5 : capHeight (7 * r / 16) ≤ capHeight (3 * r / 8) :=
    capHeight_le (by linarith) (by linarith)
  have hc6 : capHeight (r / 2) < capHeight (7 * r / 16) := capHeight_lt hρR₁.le (by linarith)
  have hc7 : capHeight (r / 8) ≤ capHeight (3 * r / 32) := capHeight_le hρR₂.le (by linarith)
  have hc8 : capHeight (3 * r / 32) < capHeight a := capHeight_lt ha.le (by linarith)
  have hagree : ∀ s : HandleSphere (m + 3), capHeight (r / 2) < s.1 0 → s.1 0 < capHeight a →
      f s = g s := fun s h1 h2 => (hfH s h1).trans (hgH s h2).symm
  obtain ⟨e, he⟩ : ∃ e : HandleSphere (m + 3) → V,
      e = fun s => if capHeight (r / 4) < s.1 0 then g s else f s := ⟨_, rfl⟩
  have hU₁o : IsOpen {s : HandleSphere (m + 3) | capHeight (3 * r / 8) < s.1 0} :=
    isOpen_lt continuous_const continuous_height
  have hV₁o : IsOpen {s : HandleSphere (m + 3) | s.1 0 < capHeight (r / 8)} :=
    isOpen_lt continuous_height continuous_const
  have hcover : {s : HandleSphere (m + 3) | capHeight (3 * r / 8) < s.1 0} ∪
      {s | s.1 0 < capHeight (r / 8)} = univ := eq_univ_of_forall fun s => by
    rcases lt_or_ge (capHeight (3 * r / 8)) (s.1 0) with h1 | h1
    · exact Or.inl h1
    · exact Or.inr (show s.1 0 < capHeight (r / 8) from h1.trans_lt (hc2.trans hc3))
  have heU : EqOn e g {s | capHeight (3 * r / 8) < s.1 0} := by
    intro s (hs : capHeight (3 * r / 8) < s.1 0)
    rw [he]
    change (if capHeight (r / 4) < s.1 0 then g s else f s) = g s
    split_ifs with h1
    · rfl
    · exact hagree s (hc1.trans hs) ((not_lt.1 h1).trans_lt (hc3.trans hc4))
  have heV : EqOn e f {s | s.1 0 < capHeight (r / 8)} := by
    intro s (hs : s.1 0 < capHeight (r / 8))
    rw [he]
    change (if capHeight (r / 4) < s.1 0 then g s else f s) = f s
    split_ifs with h1
    · exact (hagree s (hc1.trans (hc2.trans h1)) (hs.trans hc4)).symm
    · rfl
  have hloc (s : HandleSphere (m + 3)) :
      ∃ w : C(HandleSphere (m + 3), V), IsSphereImmersion n w ∧ e =ᶠ[𝓝 s] w := by
    rcases (hcover.symm ▸ mem_univ s :
      s ∈ {s : HandleSphere (m + 3) | capHeight (3 * r / 8) < s.1 0} ∪
        {s | s.1 0 < capHeight (r / 8)}) with h1 | h1
    · exact ⟨g, hg, heU.eventuallyEq_of_mem (hU₁o.mem_nhds h1)⟩
    · exact ⟨f, hf, heV.eventuallyEq_of_mem (hV₁o.mem_nhds h1)⟩
  have hec : Continuous e := continuous_iff_continuousAt.2 fun s => by
    obtain ⟨w, -, h1⟩ := hloc s
    exact w.continuous.continuousAt.congr h1.symm
  have hmixed : ∀ s t : HandleSphere (m + 3), capHeight (r / 4) < s.1 0 →
      ¬capHeight (r / 4) < t.1 0 → g s ≠ f t := by
    intro s t hs ht hst
    rw [not_lt] at ht
    obtain ⟨z, rfl, hz⟩ := exists_southChart_lt hs (by linarith)
    rcases lt_or_ge ‖z‖ a with h1 | h1
    swap
    · have h2 : f (southChart z) = g (southChart z) := by
        refine (hfH _ ((capHeight_lt (by linarith) (by linarith)).trans hs)).trans ?_
        rcases h1.lt_or_eq with h1 | h1
        · refine (hgH _ ?_).symm
          change (chartPointSphere (-1) neg_one_sq z).1 0 < capHeight a
          rw [chartPointSphere_zero]
          exact capHeight_lt ha.le h1
        · have h3 : (southChart z).1 0 = capHeight a := by
            change (chartPointSphere (-1) neg_one_sq z).1 0 = capHeight a
            rw [chartPointSphere_zero, h1]
          have h4 : EqOn g H (closure {s : HandleSphere (m + 3) | s.1 0 < capHeight a}) :=
            EqOn.closure (fun t ht => hgH t ht) g.continuous H.continuous
          refine (h4 ?_).symm
          have h5 : Tendsto (fun c : ℝ => southChart (c • z)) (𝓝[>] 1) (𝓝 (southChart z)) := by
            have h6 : Continuous fun c : ℝ => southChart (m := m) (c • z) :=
              (contMDiff_chartPointSphere (-1) neg_one_sq).continuous.comp
                (continuous_id.smul continuous_const)
            have h7 := h6.tendsto 1
            rw [one_smul] at h7
            exact h7.mono_left nhdsWithin_le_nhds
          refine mem_closure_of_tendsto h5 (eventually_nhdsWithin_of_forall fun c (hc : 1 < c) => ?_)
          change (chartPointSphere (-1) neg_one_sq (c • z)).1 0 < capHeight a
          rw [chartPointSphere_zero, norm_smul, Real.norm_of_nonneg (by linarith), ← h1]
          exact capHeight_lt ha.le (lt_mul_of_one_lt_left ha hc)
      have h3 := hf.injective (h2.trans hst)
      rw [h3] at hs
      exact not_lt.2 ht hs
    have hnO := hcore z h1
    rcases lt_or_ge (capHeight (r / 2)) (t.1 0) with h2 | h2
    · have h3 := hagree t h2 (ht.trans_lt (hc3.trans hc4))
      have h4 := hg.injective (hst.trans h3)
      rw [h4] at hs
      exact not_lt.2 ht hs
    rcases le_or_gt (capHeight r) (t.1 0) with h3 | h3
    · obtain ⟨z', rfl, hz'⟩ := exists_southChart_le h3 hr.le
      have hz'' : r / 2 ≤ ‖z'‖ := le_norm_of_southChart h2
      exact hnO (hst ▸ hneck z' hz'' hz')
    · exact hfar t h3 ⟨_, hst⟩
  have hei : Injective e := by
    intro s t hst
    rw [he] at hst
    change (if capHeight (r / 4) < s.1 0 then g s else f s) =
      (if capHeight (r / 4) < t.1 0 then g t else f t) at hst
    split_ifs at hst with hs ht ht
    · exact hg.injective hst
    · exact absurd hst (hmixed s t hs ht)
    · exact absurd hst.symm (hmixed t s ht hs)
    · exact hf.injective hst
  have hsm : IsSphereImmersion n (⟨e, hec⟩ : C(HandleSphere (m + 3), V)) := by
    refine ⟨fun s => ?_, hei, fun s => ?_⟩
    · obtain ⟨w, hw, h1⟩ := hloc s
      exact (hw.contMDiff s).congr_of_eventuallyEq h1
    · obtain ⟨w, hw, h1⟩ := hloc s
      change Injective (mfderiv (𝓡 (m + 2)) 𝓘(ℝ, Fin (n + 1) → ℝ) e s)
      rw [h1.mfderiv_eq]
      exact hw.injective_mfderiv s
  refine ⟨⟨⟨e, hec⟩, hsm, _, _, hU₁o, hV₁o, hcover, heU, heV,
    fun s hs => (hfH s (hc1.trans hs)).symm, fun s hs => (hgH s (hs.trans hc4)).symm,
    capRetraction (7 * r / 16) hρR₁ 1 (one_pow 2), capRetraction (3 * r / 32) hρR₂ (-1) neg_one_sq,
    fun s (hs : capHeight (3 * r / 8) < s.1 0) => capRetraction_eq_self _ _ _ _ s (by
      rw [one_mul]
      exact sub_nonneg.2 (hc5.trans hs.le)),
    fun s (hs : s.1 0 < capHeight (r / 8)) => capRetraction_eq_self _ _ _ _ s (by
      rw [neg_one_mul, neg_sub]
      exact sub_nonneg.2 (hs.le.trans hc7)),
    fun s => ?_, fun s => ?_⟩⟩
  · have h1 := capRetraction_mem (m := m) (7 * r / 16) hρR₁ 1 (one_pow 2) s
    rw [one_mul, sub_nonneg] at h1
    filter_upwards [(isOpen_lt continuous_const continuous_height).mem_nhds (hc6.trans_le h1)]
      with t ht
    exact hfH t ht
  · have h1 := capRetraction_mem (m := m) (3 * r / 32) hρR₂ (-1) neg_one_sq s
    rw [neg_one_mul, neg_sub, sub_nonneg] at h1
    filter_upwards [(isOpen_lt continuous_height continuous_const).mem_nhds (h1.trans_lt hc8)]
      with t ht
    exact hgH t ht

end Novikov.HomotopySphere.EvenSurgery
