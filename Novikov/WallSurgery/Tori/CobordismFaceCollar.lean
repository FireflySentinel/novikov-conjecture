module

public import Novikov.WallSurgery.Tori.CobordismFace
public import Novikov.WallSurgery.Tori.CobordismEquiv
public import Novikov.SmoothStructure.Collar.Boundary
public import Novikov.HomotopySphere.ArcTubeBasic

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace Filter
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Tori

open SmoothCobordism (HandleSphere closedModel)
open SmoothCobordism.Slide (ManifoldInterior)
open SmoothCobordism.MorseExistence (isInteriorPoint_iff_of_maximalAtlas)
open Novikov.HomotopySphere
open Novikov.Collaring (atTime time)

variable {k n : ℕ} {y y' : StructureRep k n}

theorem strictMono_stretchProfile {ε : ℝ} (ε0 : 0 < ε) (ε1 : ε ≤ 1) :
    StrictMono (stretchProfile ε) := by
  set g : ℝ → ℝ := fun s => ε + (1 - ε) * Real.smoothTransition (4 * s - 2) with hg
  have gmono : Monotone g := fun a b hab =>
    add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (Real.smoothTransition.monotone (by linarith)) (sub_nonneg.2 ε1))
  have gpos : ∀ s, 0 < g s := fun s => ε0.trans_le
    (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.2 ε1) (Real.smoothTransition.nonneg _)))
  intro a b hab
  change a * g a < b * g b
  rcases lt_or_ge a 0 with ha | ha
  · rcases lt_or_ge b 0 with hb | hb
    · have ea : a * g a = ε * a := stretchProfile_of_le (by linarith)
      have eb : b * g b = ε * b := stretchProfile_of_le (by linarith)
      rw [ea, eb]
      exact mul_lt_mul_of_pos_left hab ε0
    · exact (mul_neg_of_neg_of_pos ha (gpos a)).trans_le (mul_nonneg hb (gpos b).le)
  · exact (mul_le_mul_of_nonneg_left (gmono hab.le) ha).trans_lt
      (mul_lt_mul_of_pos_right hab (gpos b))

theorem contDiff_stretchProfile :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ => stretchProfile p.1 p.2) :=
  contDiff_snd.mul (contDiff_fst.add ((contDiff_const.sub contDiff_fst).mul
    (Real.smoothTransition.contDiff.comp
      ((contDiff_const.mul contDiff_snd).sub contDiff_const))))

theorem surjective_stretchProfile {ε : ℝ} (ε0 : 0 < ε) : Surjective (stretchProfile ε) := by
  intro t
  have hc : Continuous (stretchProfile ε) :=
    contDiff_stretchProfile.continuous.comp (continuous_const.prodMk continuous_id)
  rcases le_or_gt t 0 with ht | ht
  · refine ⟨t / ε, ?_⟩
    have h : t / ε ≤ 0 := div_nonpos_of_nonpos_of_nonneg ht ε0.le
    rw [stretchProfile_of_le (h.trans (by norm_num)), mul_div_cancel₀ _ ε0.ne']
  rcases le_or_gt (3 / 4) t with ht' | ht'
  · exact ⟨t, stretchProfile_of_ge ht'⟩
  have h := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 3 / 4) hc.continuousOn
  rw [stretchProfile_of_ge le_rfl, show stretchProfile ε 0 = 0 from zero_mul _] at h
  obtain ⟨s, -, hs⟩ := h ⟨ht.le, ht'.le⟩
  exact ⟨s, hs⟩

def unstretch (ε v : ℝ) : ℝ := invFun (stretchProfile ε) v

theorem stretch_unstretch {ε : ℝ} (ε0 : 0 < ε) (v : ℝ) :
    stretchProfile ε (unstretch ε v) = v :=
  invFun_eq (surjective_stretchProfile ε0 v)

theorem unstretch_stretch {ε : ℝ} (ε0 : 0 < ε) (ε1 : ε ≤ 1) (s : ℝ) :
    unstretch ε (stretchProfile ε s) = s :=
  leftInverse_invFun (strictMono_stretchProfile ε0 ε1).injective s

theorem stretchProfile_mapsTo {ε : ℝ} (ε0 : 0 < ε) (ε1 : ε ≤ 1) :
    MapsTo (stretchProfile ε) (Ico 0 1) (Ico 0 1) := by
  intro s hs
  have h := strictMono_stretchProfile ε0 ε1
  have h0 : stretchProfile ε 0 = 0 := zero_mul _
  have h1 : stretchProfile ε 1 = 1 := stretchProfile_of_ge (by norm_num)
  exact ⟨h0 ▸ h.monotone hs.1, h1 ▸ h hs.2⟩

theorem unstretch_mapsTo {ε : ℝ} (ε0 : 0 < ε) (ε1 : ε ≤ 1) :
    MapsTo (unstretch ε) (Ico 0 1) (Ico 0 1) := by
  intro v hv
  have h := strictMono_stretchProfile ε0 ε1
  have h0 : stretchProfile ε 0 = 0 := zero_mul _
  have h1 : stretchProfile ε 1 = 1 := stretchProfile_of_ge (by norm_num)
  refine ⟨h.le_iff_le.1 ?_, h.lt_iff_lt.1 ?_⟩
  · rw [h0, stretch_unstretch ε0]
    exact hv.1
  · rw [h1, stretch_unstretch ε0]
    exact hv.2

theorem contDiffWithinAt_unstretch {p : ℝ × ℝ} (hp : p.1 ∈ Ioc (0 : ℝ) 1) :
    ContDiffWithinAt ℝ ∞ (fun q : ℝ × ℝ => unstretch q.1 q.2) (Prod.fst ⁻¹' Ioc 0 1) p := by
  obtain ⟨ε, v⟩ := p
  change ε ∈ Ioc (0 : ℝ) 1 at hp
  set s := unstretch ε v with hs
  set F : ℝ × ℝ → ℝ × ℝ := fun q => (q.1, stretchProfile q.1 q.2) with hF
  have hFs : ContDiff ℝ ∞ F := contDiff_fst.prodMk contDiff_stretchProfile
  have hFv : F (ε, s) = (ε, v) := Prod.ext rfl (stretch_unstretch hp.1 v)
  set L : (ℝ × ℝ) →L[ℝ] ℝ := fderiv ℝ (fun q : ℝ × ℝ => stretchProfile q.1 q.2) (ε, s) with hL
  have hLd : HasFDerivAt (fun q : ℝ × ℝ => stretchProfile q.1 q.2) L (ε, s) :=
    (contDiff_stretchProfile.differentiable (by simp) _).hasFDerivAt
  set d : ℝ := L (0, 1) with hd
  have hd0 : d ≠ 0 := by
    have h1 : HasDerivAt (stretchProfile ε) d s :=
      hLd.comp_hasDerivAt s ((hasDerivAt_const s ε).prodMk (hasDerivAt_id s))
    have h2 : Monotone fun t => stretchProfile ε t - ε * t := by
      have e : (fun t => stretchProfile ε t - ε * t) =
          fun t => (1 - ε) * (t * Real.smoothTransition (4 * t - 2)) := by
        funext t
        unfold stretchProfile
        ring
      rw [e]
      intro a b hab
      refine mul_le_mul_of_nonneg_left ?_ (sub_nonneg.2 hp.2)
      rcases le_or_gt b (1 / 2) with hb | hb
      · rw [Real.smoothTransition.zero_of_nonpos (by linarith),
          Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero, mul_zero]
      rcases le_or_gt a (1 / 2) with ha | ha
      · rw [Real.smoothTransition.zero_of_nonpos (x := 4 * a - 2) (by linarith), mul_zero]
        exact mul_nonneg (by linarith) (Real.smoothTransition.nonneg _)
      exact mul_le_mul hab (Real.smoothTransition.monotone (by linarith))
        (Real.smoothTransition.nonneg _) (by linarith)
    have h3 : HasDerivAt (fun t => stretchProfile ε t - ε * t) (d - ε) s := by
      have h4 := h1.sub ((hasDerivAt_id s).const_mul ε)
      rw [mul_one] at h4
      exact h4
    have h5 := h2.deriv_nonneg (x := s)
    rw [h3.deriv] at h5
    exact (lt_of_lt_of_le hp.1 (by linarith)).ne'
  have hLapply : ∀ a b : ℝ, L (a, b) = a * L (1, 0) + b * d := fun a b => by
    have e : ((a, b) : ℝ × ℝ) = a • (1, 0) + b • (0, 1) := by
      ext <;> simp
    rw [e, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  let fwd : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := (ContinuousLinearMap.fst ℝ ℝ ℝ).prod L
  let back : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := (ContinuousLinearMap.fst ℝ ℝ ℝ).prod
    (d⁻¹ • (ContinuousLinearMap.snd ℝ ℝ ℝ - L (1, 0) • ContinuousLinearMap.fst ℝ ℝ ℝ))
  let A : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) := ContinuousLinearEquiv.equivOfInverse fwd back
    (fun q => by
      refine Prod.ext rfl ?_
      change d⁻¹ * (L (q.1, q.2) - L (1, 0) * q.1) = q.2
      rw [hLapply]
      field_simp
      ring)
    (fun q => by
      refine Prod.ext rfl ?_
      change L (q.1, d⁻¹ * (q.2 - L (1, 0) * q.1)) = q.2
      rw [hLapply]
      field_simp
      ring)
  have hA : HasFDerivAt F (A : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (ε, s) := hasFDerivAt_fst.prodMk hLd
  have hFa : ContDiffAt ℝ ∞ F (ε, s) := hFs.contDiffAt
  have hG := hFa.to_localInverse hA (by simp)
  have hright := (hFa.hasStrictFDerivAt' hA (by simp)).eventually_right_inverse
  rw [hFv] at hG hright
  refine (contDiff_snd.contDiffAt.comp (ε, v) hG).contDiffWithinAt.congr_of_eventuallyEq ?_ ?_
  · filter_upwards [hright.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with q hq hq1
    have h1 := congrArg Prod.fst hq
    have h2 := congrArg Prod.snd hq
    change (hFa.localInverse hA (by simp) q).1 = q.1 at h1
    change stretchProfile (hFa.localInverse hA (by simp) q).1
      (hFa.localInverse hA (by simp) q).2 = q.2 at h2
    rw [h1] at h2
    change unstretch q.1 q.2 = (hFa.localInverse hA (by simp) q).2
    conv_lhs => rw [← h2]
    exact unstretch_stretch hq1.1 hq1.2 _
  · have h := (hFa.hasStrictFDerivAt' hA (by simp)).localInverse_apply_image
    rw [hFv] at h
    change unstretch ε v = (hFa.localInverse hA (by simp) (ε, v)).2
    exact (congrArg Prod.snd h).symm

def faceRate (a₀ x : ℝ) : ℝ :=
  1 - Real.smoothTransition ((Real.sin (3 * Real.pi / 32) ^ 2 - x ^ 2) /
    (Real.sin (3 * Real.pi / 32) ^ 2 - Real.sin (Real.pi / 16) ^ 2)) * (1 - a₀)

theorem sin_face_lt :
    0 < Real.sin (Real.pi / 16) ∧ Real.sin (Real.pi / 16) < Real.sin (3 * Real.pi / 32) ∧
      Real.sin (3 * Real.pi / 32) < Real.sin (Real.pi / 8) := by
  have h := Real.pi_pos
  exact ⟨Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith),
    Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) (by linarith) (by linarith),
    Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) (by linarith) (by linarith)⟩

theorem faceRate_mem {a₀ : ℝ} (h0 : 0 < a₀) (h1 : a₀ ≤ 1) (x : ℝ) :
    faceRate a₀ x ∈ Ioc (0 : ℝ) 1 := by
  unfold faceRate
  set T := Real.smoothTransition ((Real.sin (3 * Real.pi / 32) ^ 2 - x ^ 2) /
    (Real.sin (3 * Real.pi / 32) ^ 2 - Real.sin (Real.pi / 16) ^ 2)) with hT
  have T0 : 0 ≤ T := Real.smoothTransition.nonneg _
  have T1 : T ≤ 1 := Real.smoothTransition.le_one _
  have h2 : T * (1 - a₀) ≤ 1 - a₀ := mul_le_of_le_one_left (by linarith) T1
  have h3 : 0 ≤ T * (1 - a₀) := mul_nonneg T0 (by linarith)
  exact ⟨by linarith, by linarith⟩

theorem faceRate_den_pos :
    0 < Real.sin (3 * Real.pi / 32) ^ 2 - Real.sin (Real.pi / 16) ^ 2 := by
  obtain ⟨h0, h1, -⟩ := sin_face_lt
  exact sub_pos.2 (pow_lt_pow_left₀ h1 h0.le two_ne_zero)

theorem faceRate_inner {a₀ x : ℝ} (hx : |x| ≤ Real.sin (Real.pi / 16)) :
    faceRate a₀ x = a₀ := by
  have h : x ^ 2 ≤ Real.sin (Real.pi / 16) ^ 2 :=
    sq_le_sq' (abs_le.1 hx).1 (abs_le.1 hx).2
  rw [faceRate, Real.smoothTransition.one_of_one_le, one_mul, sub_sub_cancel]
  rw [one_le_div faceRate_den_pos]
  linarith

theorem faceRate_outer {a₀ x : ℝ} (hx : Real.sin (3 * Real.pi / 32) ≤ |x|) :
    faceRate a₀ x = 1 := by
  obtain ⟨h0, h1, -⟩ := sin_face_lt
  have h : Real.sin (3 * Real.pi / 32) ^ 2 ≤ x ^ 2 := by
    rw [← sq_abs x]
    exact pow_le_pow_left₀ (h0.trans h1).le hx 2
  rw [faceRate, Real.smoothTransition.zero_of_nonpos, zero_mul, sub_zero]
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) faceRate_den_pos.le

theorem contDiff_faceRate (a₀ : ℝ) : ContDiff ℝ ∞ (faceRate a₀) :=
  contDiff_const.sub ((Real.smoothTransition.contDiff.comp
    ((contDiff_const.sub (contDiff_id.pow 2)).div_const _)).mul contDiff_const)

def lastCoord (u : HandleSphere (k + 1)) : ℝ :=
  (u : EuclideanSpace ℝ (Fin (k + 1))) (Fin.last k)

theorem contMDiff_lastCoord :
    ContMDiff (𝓡 (k + 1 - 1)) 𝓘(ℝ, ℝ) ∞ (lastCoord (k := k)) :=
  (EuclideanSpace.proj (𝕜 := ℝ) (Fin.last k)).contDiff.contMDiff.comp
    (contMDiff_coe_handleSphere (k + 1))

section Side

variable {d : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (ManifoldHalfSpace d) M]
  (e : collarDomain (k + 1) n (equatorBand k) → M)

def sideRetime (h : HandleSphere (k + 1) → ℝ → ℝ)
    (hh : ∀ u, MapsTo (h u) (Ico 0 1) (Ico 0 1))
    (a : collarDomain (k + 1) n (equatorBand k)) : collarDomain (k + 1) n (equatorBand k) :=
  ⟨(a.1.1, a.1.2.1, projIcc 0 1 zero_le_one (h a.1.1 a.1.2.2)), a.2.1, by
    have h1 := hh a.1.1 ⟨a.1.2.2.2.1, a.2.2⟩
    change (projIcc (0 : ℝ) 1 zero_le_one (h a.1.1 a.1.2.2) : ℝ) < 1
    rw [projIcc_of_mem zero_le_one ⟨h1.1, h1.2.le⟩]
    exact h1.2⟩

theorem sideRetime_time (h : HandleSphere (k + 1) → ℝ → ℝ)
    (hh : ∀ u, MapsTo (h u) (Ico 0 1) (Ico 0 1))
    (a : collarDomain (k + 1) n (equatorBand k)) :
    ((sideRetime h hh a).1.2.2 : ℝ) = h a.1.1 a.1.2.2 := by
  have h1 := hh a.1.1 ⟨a.1.2.2.2.1, a.2.2⟩
  exact congrArg Subtype.val (projIcc_of_mem zero_le_one ⟨h1.1, h1.2.le⟩)

theorem contMDiff_sideRetime (h : HandleSphere (k + 1) → ℝ → ℝ)
    (hh : ∀ u, MapsTo (h u) (Ico 0 1) (Ico 0 1))
    (hs : ContMDiff (collarModel (k + 1) n) 𝓘(ℝ, ℝ) ∞
      fun a : collarDomain (k + 1) n (equatorBand k) => h a.1.1 a.1.2.2) :
    ContMDiff (collarModel (k + 1) n) (collarModel (k + 1) n) ∞ (sideRetime (n := n) h hh) := by
  intro a
  refine (ContMDiffAt.subtypeVal_comp_iff _ _ _).1 ?_
  have h0 : ContMDiff (collarModel (k + 1) n) (collarModel (k + 1) n) ∞
      (Subtype.val : collarDomain (k + 1) n (equatorBand k) → _) := contMDiff_subtype_val
  have hp : ContMDiff (collarModel (k + 1) n) (𝓡∂ 1) ∞
      fun a : collarDomain (k + 1) n (equatorBand k) =>
        projIcc (0 : ℝ) 1 zero_le_one (h a.1.1 a.1.2.2) :=
    contMDiffOn_projIcc.comp_contMDiff hs fun a => by
      have h1 := hh a.1.1 ⟨a.1.2.2.2.1, a.2.2⟩
      exact ⟨h1.1, h1.2.le⟩
  exact ((contMDiff_fst.comp h0).prodMk
    ((contMDiff_fst.comp (contMDiff_snd.comp h0)).prodMk hp)).contMDiffAt

open scoped Classical in
def sideExtend (ψ : collarDomain (k + 1) n (equatorBand k) →
    collarDomain (k + 1) n (equatorBand k)) (w : M) : M :=
  if h : w ∈ range e then e (ψ h.choose) else w

open scoped Classical in
def sideTime (w : M) : ℝ := if h : w ∈ range e then (h.choose.1.2.2 : ℝ) else 0

variable {e} (heq : ∀ a b, e a = e b ↔
  a.1.1 = b.1.1 ∧ torusMk a.1.2.1 = torusMk b.1.2.1 ∧ a.1.2.2 = b.1.2.2)

include heq

omit [TopologicalSpace M] in
theorem sideTime_apply (a : collarDomain (k + 1) n (equatorBand k)) :
    sideTime e (e a) = a.1.2.2 := by
  have h : e a ∈ range e := mem_range_self a
  rw [sideTime, dite_eq_left h]
  exact congrArg Subtype.val ((heq _ _).1 h.choose_spec).2.2

omit [TopologicalSpace M] in
theorem sideExtend_retime (h : HandleSphere (k + 1) → ℝ → ℝ)
    (hh : ∀ u, MapsTo (h u) (Ico 0 1) (Ico 0 1))
    (a : collarDomain (k + 1) n (equatorBand k)) :
    sideExtend e (sideRetime h hh) (e a) = e (sideRetime h hh a) := by
  have hm : e a ∈ range e := mem_range_self a
  rw [sideExtend, dite_eq_left hm]
  obtain ⟨h1, h2, h3⟩ := (heq _ _).1 hm.choose_spec
  refine (heq _ _).2 ⟨h1, h2, Subtype.ext ?_⟩
  rw [sideRetime_time, sideRetime_time, h1, h3]

variable (he : IsLocalDiffeomorph (collarModel (k + 1) n) (manifoldModel d) ∞ e)

include he

theorem contMDiffAt_sideExtend (h : HandleSphere (k + 1) → ℝ → ℝ)
    (hh : ∀ u, MapsTo (h u) (Ico 0 1) (Ico 0 1))
    (hs : ContMDiff (collarModel (k + 1) n) 𝓘(ℝ, ℝ) ∞
      fun a : collarDomain (k + 1) n (equatorBand k) => h a.1.1 a.1.2.2)
    {w : M} (hw : w ∈ range e) :
    ContMDiffAt (manifoldModel d) (manifoldModel d) ∞ (sideExtend e (sideRetime h hh)) w := by
  obtain ⟨a, rfl⟩ := hw
  have h1 := (he a).contMDiffAt_localInverse
  have h2 := (he a).localInverse_eventuallyEq_right
  have h3 : ContMDiffAt (manifoldModel d) (manifoldModel d) ∞
      (fun z => e (sideRetime h hh ((he a).localInverse z))) (e a) :=
    (he.contMDiff.comp (contMDiff_sideRetime h hh hs)).contMDiffAt.comp (e a) h1
  refine h3.congr_of_eventuallyEq ?_
  filter_upwards [h2] with z hz
  change e ((he a).localInverse z) = z at hz
  conv_lhs => rw [← hz]
  exact sideExtend_retime heq h hh _

theorem contMDiffAt_sideTime {w : M} (hw : w ∈ range e) :
    ContMDiffAt (manifoldModel d) 𝓘(ℝ, ℝ) ∞ (sideTime e) w := by
  obtain ⟨a, rfl⟩ := hw
  have h1 := (he a).contMDiffAt_localInverse
  have h2 := (he a).localInverse_eventuallyEq_right
  have h0 : ContMDiff (collarModel (k + 1) n) 𝓘(ℝ, ℝ) ∞
      (fun a : collarDomain (k + 1) n (equatorBand k) => (a.1.2.2 : ℝ)) :=
    contMDiff_subtypeVal_Icc.comp
      (contMDiff_snd.comp (contMDiff_snd.comp contMDiff_subtype_val))
  refine (h0.contMDiffAt.comp (e a) h1).congr_of_eventuallyEq ?_
  filter_upwards [h2] with z hz
  change e ((he a).localInverse z) = z at hz
  conv_lhs => rw [← hz]
  exact sideTime_apply heq _

theorem isCompact_sideSet {c s₁ : ℝ} (hc : c < Real.sin (Real.pi / 8)) (hs : s₁ < 1) :
    ∃ K : Set M, IsCompact K ∧ K ⊆ range e ∧
      (∀ a : collarDomain (k + 1) n (equatorBand k), |lastCoord a.1.1| ≤ c →
        (a.1.2.2 : ℝ) ≤ s₁ → e a ∈ K) ∧
      ∀ w ∈ K, ∃ a : collarDomain (k + 1) n (equatorBand k), e a = w ∧ |lastCoord a.1.1| ≤ c ∧
        (a.1.2.2 : ℝ) ≤ s₁ := by
  set T : Set (HandleSphere (k + 1) × (Fin n → ℝ) × unitInterval) :=
    {u | |lastCoord u.1| ≤ c ∧ (∀ i, u.2.1 i ∈ Icc (0 : ℝ) 1) ∧ (u.2.2 : ℝ) ≤ s₁} with hT
  have hTc : IsCompact T := by
    have hA : IsCompact {u : HandleSphere (k + 1) | |lastCoord u| ≤ c} :=
      (isClosed_le (contMDiff_lastCoord.continuous.abs) continuous_const).isCompact
    have hB : IsCompact {s : unitInterval | (s : ℝ) ≤ s₁} :=
      (isClosed_le continuous_subtype_val continuous_const).isCompact
    have hC : IsCompact (univ.pi fun _ : Fin n => Icc (0 : ℝ) 1) :=
      isCompact_univ_pi fun _ => isCompact_Icc
    have e : T = {u : HandleSphere (k + 1) | |lastCoord u| ≤ c} ×ˢ
        (univ.pi fun _ : Fin n => Icc (0 : ℝ) 1) ×ˢ {s : unitInterval | (s : ℝ) ≤ s₁} := by
      ext u
      simp only [hT, mem_ofPred_eq, mem_prod, mem_univ_pi]
    rw [e]
    exact hA.prod (hC.prod hB)
  have hTD : T ⊆ (collarDomain (k + 1) n (equatorBand k) : Set _) := by
    rintro ⟨u, t, s⟩ ⟨hu, -, hs'⟩
    exact ⟨lt_of_le_of_lt hu hc, lt_of_le_of_lt hs' hs⟩
  have hTc' : IsCompact (Subtype.val ⁻¹' T : Set (collarDomain (k + 1) n (equatorBand k))) := by
    refine Topology.IsEmbedding.subtypeVal.isCompact_iff.2 ?_
    have e : Subtype.val '' (Subtype.val ⁻¹' T : Set (collarDomain (k + 1) n (equatorBand k)))
        = T := by
      rw [image_preimage_eq_of_subset]
      exact fun x hx => ⟨⟨x, hTD hx⟩, rfl⟩
    rw [e]
    exact hTc
  refine ⟨e '' (Subtype.val ⁻¹' T), hTc'.image he.contMDiff.continuous,
    image_subset_range _ _, fun a ha hs' => ?_, ?_⟩
  · set t' : Fin n → ℝ := fun i => Int.fract (a.1.2.1 i) with ht'
    have hmem : (a.1.1, t', a.1.2.2) ∈ T :=
      ⟨ha, fun i => ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, hs'⟩
    refine ⟨⟨_, hTD hmem⟩, hmem, (heq _ _).2 ⟨rfl, ?_, rfl⟩⟩
    funext i
    change ((Int.fract (a.1.2.1 i) : ℝ) : AddCircle (1 : ℝ)) = (a.1.2.1 i : AddCircle (1 : ℝ))
    rw [Int.fract, AddCircle.coe_sub, sub_eq_self, AddCircle.coe_eq_zero_iff]
    exact ⟨⌊a.1.2.1 i⌋, by simp⟩
  · rintro _ ⟨a, ha, rfl⟩
    exact ⟨a, rfl, ha.1, ha.2.2⟩

end Side

theorem isLocalDiffeomorphAt_boundaryLift {N : ℕ} {Y : Type} [TopologicalSpace Y]
    [ChartedSpace (ManifoldHalfSpace N) Y] [IsManifold (manifoldModel N) ∞ Y] {M : Type}
    [TopologicalSpace M] [ChartedSpace (ManifoldHalfSpace (N + 1)) M]
    [IsManifold (manifoldModel (N + 1)) ∞ M] {upper : Y → M}
    (hu : Manifold.IsSmoothEmbedding (manifoldModel N) (manifoldModel (N + 1)) ∞ upper)
    (i : Y → (manifoldModel (N + 1)).boundary M) (hi : ∀ q, (i q).1 = upper q)
    (his : ContMDiff (manifoldModel N) (closedModel N) ∞ i) {q : Y}
    (hq : q ∉ (manifoldModel N).boundary Y) :
    IsLocalDiffeomorphAt (manifoldModel N) (closedModel N) ∞ i q := by
  have hqi : (manifoldModel N).IsInteriorPoint q := by
    by_contra h
    exact hq ((ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint _).2 h)
  have himm := hu.isImmersion.isImmersionAt q
  set χ := himm.domChart with hχdef
  set ψ := himm.codChart with hψdef
  have hχ : χ ∈ IsManifold.maximalAtlas (manifoldModel N) ∞ Y := himm.domChart_mem_maximalAtlas
  have hψ : ψ ∈ IsManifold.maximalAtlas (manifoldModel (N + 1)) ∞ M :=
    himm.codChart_mem_maximalAtlas
  have hqχ : q ∈ χ.source := himm.mem_domChart_source
  have hsrc : χ.source ⊆ upper ⁻¹' ψ.source := himm.source_subset_preimage_source
  set P : (Fin (N + 1) → ℝ) →L[ℝ] (Fin N → ℝ) :=
    (ContinuousLinearMap.fst ℝ _ _).comp himm.equiv.symm.toContinuousLinearMap with hP
  set l : M → Y := fun w =>
    (χ.extend (manifoldModel N)).symm (P (ψ.extend (manifoldModel (N + 1)) w)) with hl
  have hleft : ∀ z ∈ χ.source, l (upper z) = z := by
    intro z hz
    have hz' : z ∈ (χ.extend (manifoldModel N)).source := by rwa [χ.extend_source]
    have hv := (χ.extend (manifoldModel N)).map_source hz'
    have h1 := himm.writtenInCharts hv
    have h2 : (χ.extend (manifoldModel N)).symm (χ.extend (manifoldModel N) z) = z :=
      (χ.extend (manifoldModel N)).left_inv hz'
    change ψ.extend (manifoldModel (N + 1)) (upper ((χ.extend (manifoldModel N)).symm
      (χ.extend (manifoldModel N) z))) = himm.equiv (χ.extend (manifoldModel N) z, 0) at h1
    rw [h2] at h1
    change (χ.extend (manifoldModel N)).symm (P (ψ.extend (manifoldModel (N + 1)) (upper z))) = z
    rw [h1]
    have h3 : P (himm.equiv (χ.extend (manifoldModel N) z, 0)) = χ.extend (manifoldModel N) z := by
      simp [hP]
    rw [h3, h2]
  have hPq : P (ψ.extend (manifoldModel (N + 1)) (upper q)) = χ.extend (manifoldModel N) q := by
    have hz' : q ∈ (χ.extend (manifoldModel N)).source := by rwa [χ.extend_source]
    have h1 := himm.writtenInCharts ((χ.extend (manifoldModel N)).map_source hz')
    change ψ.extend (manifoldModel (N + 1)) (upper ((χ.extend (manifoldModel N)).symm
      (χ.extend (manifoldModel N) q))) = himm.equiv (χ.extend (manifoldModel N) q, 0) at h1
    rw [(χ.extend (manifoldModel N)).left_inv hz'] at h1
    rw [h1]
    simp [hP]
  have hnhds : manifoldModel N '' χ.target ∈ 𝓝 (χ.extend (manifoldModel N) q) := by
    have h1 := (isInteriorPoint_iff_of_maximalAtlas hχ hqχ).1 hqi
    have h2 : χ.extend (manifoldModel N) q ∈ (χ.extend (manifoldModel N)).target :=
      (χ.extend (manifoldModel N)).map_source (by rwa [χ.extend_source])
    rw [χ.extend_target'] at h2
    have h3 := χ.extend_target_mem_nhdsWithin (I := manifoldModel N) hqχ
    rw [χ.extend_target'] at h3
    exact (nhdsWithin_eq_nhds.2 (mem_interior_iff_mem_nhds.1 h1)) ▸ h3
  have hld : MDifferentiableAt (manifoldModel (N + 1)) (manifoldModel N) l (upper q) := by
    have h1 : ContMDiffAt (manifoldModel (N + 1)) 𝓘(ℝ, Fin (N + 1) → ℝ) ∞
        (ψ.extend (manifoldModel (N + 1))) (upper q) :=
      (ψ.contMDiffOn_extend hψ).contMDiffAt (ψ.open_source.mem_nhds (hsrc hqχ))
    have h2 : ContMDiffAt 𝓘(ℝ, Fin N → ℝ) (manifoldModel N) ∞
        (χ.extend (manifoldModel N)).symm (χ.extend (manifoldModel N) q) :=
      (contMDiffOn_extend_symm (I := manifoldModel N) hχ).contMDiffAt hnhds
    have h3 : ContMDiffAt (manifoldModel (N + 1)) (manifoldModel N) ∞ l (upper q) :=
      (hPq ▸ h2 :).comp (upper q) (P.contDiff.contMDiff.contMDiffAt.comp (upper q) h1)
    exact h3.mdifferentiableAt (by simp)
  have hinju : Injective (mfderiv (manifoldModel N) (manifoldModel (N + 1)) upper q) := by
    have h1 := mfderiv_comp q hld (hu.isImmersion.contMDiff.mdifferentiableAt (by simp) (x := q))
    have h2 : l ∘ upper =ᶠ[𝓝 q] id := by
      filter_upwards [χ.open_source.mem_nhds hqχ] with z hz
      exact hleft z hz
    rw [h2.mfderiv_eq, mfderiv_id] at h1
    intro a b hab
    have ha := DFunLike.congr_fun h1 a
    have hb := DFunLike.congr_fun h1 b
    exact ha.trans ((congrArg (mfderiv (manifoldModel (N + 1)) (manifoldModel N) l (upper q))
      hab).trans hb.symm)
  have hinji : Injective (mfderiv (manifoldModel N) (closedModel N) i q) := by
    have e : upper = Subtype.val ∘ i := funext fun z => (hi z).symm
    have h1 := mfderiv_comp (I := manifoldModel N) (I' := closedModel N)
      (I'' := manifoldModel (N + 1)) q
      ((Novikov.Collaring.boundary_isSmoothEmbedding (n := N) (M := M)).isImmersion.contMDiff
        |>.mdifferentiableAt (by simp) (x := i q))
      (his.mdifferentiableAt (by simp))
    rw [← e] at h1
    intro a b hab
    apply hinju
    rw [h1]
    exact congrArg (mfderiv (closedModel N) (manifoldModel (N + 1))
      (Subtype.val : (manifoldModel (N + 1)).boundary M → M) (i q)) hab
  have hval := ManifoldInterior.isLocalDiffeomorphAt_val (I := manifoldModel N) (M := Y)
    (ManifoldInterior.mk q hqi)
  set x₀ : ManifoldInterior (manifoldModel N) Y := ManifoldInterior.mk q hqi with hx₀
  set G : ManifoldInterior (manifoldModel N) Y → (manifoldModel (N + 1)).boundary M :=
    fun z => i z.val with hG
  have hGs : ContMDiff 𝓘(ℝ, Fin N → ℝ) (closedModel N) ∞ G :=
    his.comp ManifoldInterior.contMDiff_val
  have hGi : Injective (mfderiv 𝓘(ℝ, Fin N → ℝ) (closedModel N) G x₀) := by
    have h1 := mfderiv_comp (I := 𝓘(ℝ, Fin N → ℝ)) (I' := manifoldModel N) (I'' := closedModel N)
      x₀ (his.mdifferentiableAt (by simp) (x := ManifoldInterior.val x₀))
      (hval.mdifferentiableAt (by simp))
    change mfderiv 𝓘(ℝ, Fin N → ℝ) (closedModel N) G x₀ = _ at h1
    rw [h1]
    exact hinji.comp (hval.mfderivToContinuousLinearEquiv (by simp)).injective
  set D : (Fin N → ℝ) →L[ℝ] (Fin N → ℝ) := mfderiv 𝓘(ℝ, Fin N → ℝ) (closedModel N) G x₀ with hD
  have hDb : Bijective D := ⟨hGi, (LinearMap.injective_iff_surjective (f := D.toLinearMap)).1 hGi⟩
  set A : (Fin N → ℝ) ≃L[ℝ] (Fin N → ℝ) :=
    (LinearEquiv.ofBijective D.toLinearMap hDb).toContinuousLinearEquiv
  have hA : HasMFDerivAt 𝓘(ℝ, Fin N → ℝ) (closedModel N) G x₀
      (A : (Fin N → ℝ) →L[ℝ] (Fin N → ℝ)) :=
    (hGs.mdifferentiableAt (by simp)).hasMFDerivAt
  have hGl := Novikov.EndCollar.isLocalDiffeomorphAt_of_hasMFDerivAt isOpen_univ hGs.contMDiffOn
    (mem_univ x₀) A hA
  have hinv : hval.localInverse q = x₀ := hval.localInverse_left_inv hval.localInverse_mem_target
  have h1 := hval.localInverse_isLocalDiffeomorphAt
  have h2 : IsLocalDiffeomorphAt (manifoldModel N) (closedModel N) ∞ (G ∘ hval.localInverse) q :=
    IsLocalDiffeomorphAt.comp (K := closedModel N) (P := (manifoldModel (N + 1)).boundary M) h1
      (hinv.symm ▸ hGl :)
  refine isLocalDiffeomorphAt_congr h2 ?_
  filter_upwards [hval.localInverse_eventuallyEq_right] with z hz
  change (hval.localInverse z).val = z at hz
  change i z = i (hval.localInverse z).val
  rw [hz]

theorem differentiableWithinAt_comp_extChartAt_symm {m : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (ManifoldHalfSpace (m + 1)) M] [IsManifold (manifoldModel (m + 1)) ∞ M]
    {g : M → ℝ} {p : M} (hg : ContMDiffAt (manifoldModel (m + 1)) 𝓘(ℝ, ℝ) ∞ g p) :
    DifferentiableWithinAt ℝ (g ∘ (extChartAt (manifoldModel (m + 1)) p).symm)
      (closedHalfSpace m) (extChartAt (manifoldModel (m + 1)) p p) := by
  have h := (hg.mdifferentiableAt (by simp)).differentiableWithinAt_writtenInExtChartAt
  rw [range_manifoldModel] at h
  exact h

section Derivative

variable {m : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (ManifoldHalfSpace (m + 1)) M]
  [IsManifold (manifoldModel (m + 1)) ∞ M] {e : collarDomain (k + 1) n (equatorBand k) → M}
  (heq : ∀ a b, e a = e b ↔
    a.1.1 = b.1.1 ∧ torusMk a.1.2.1 = torusMk b.1.2.1 ∧ a.1.2.2 = b.1.2.2)
  (he : IsLocalDiffeomorph (collarModel (k + 1) n) (manifoldModel (m + 1)) ∞ e)
  (hbd : ∀ a, e a ∈ (manifoldModel (m + 1)).boundary M ↔ (a.1.2.2 : ℝ) = 0)

include heq he hbd

theorem exists_derivative_sideTime (a : collarDomain (k + 1) n (equatorBand k))
    (ha : (a.1.2.2 : ℝ) = 0) :
    ∃ D : (Fin (m + 1) → ℝ) →L[ℝ] ℝ,
      HasFDerivWithinAt (sideTime e ∘ (extChartAt (manifoldModel (m + 1)) (e a)).symm) D
        (closedHalfSpace m) (extChartAt (manifoldModel (m + 1)) (e a) (e a)) ∧
      0 < D (Pi.single 0 1) := by
  set p := e a with hp
  set ψ := extChartAt (manifoldModel (m + 1)) p with hψ
  set y₀ := ψ p with hy₀
  have hpr : p ∈ range e := mem_range_self a
  have hpb : p ∈ (manifoldModel (m + 1)).boundary M := (hbd a).2 ha
  have hS : ContMDiffAt (manifoldModel (m + 1)) 𝓘(ℝ, ℝ) ∞ (sideTime e) p :=
    contMDiffAt_sideTime heq he hpr
  have hD : HasFDerivWithinAt (sideTime e ∘ ψ.symm)
      (fderivWithin ℝ (sideTime e ∘ ψ.symm) (closedHalfSpace m) y₀) (closedHalfSpace m) y₀ :=
    (differentiableWithinAt_comp_extChartAt_symm hS).hasFDerivWithinAt
  set D := fderivWithin ℝ (sideTime e ∘ ψ.symm) (closedHalfSpace m) y₀ with hDdef
  refine ⟨D, hD, ?_⟩
  have hy₀0 : y₀ 0 = 0 := coordinate_extChartAt_eq_zero (mem_extChartAt_source p) hpb
  have hψp : ψ.symm y₀ = p := extChartAt_to_inv p
  have hsymm : ContinuousAt ψ.symm y₀ := continuousAt_extChartAt_symm p
  have htangent : ∀ w : Fin (m + 1) → ℝ, w 0 = 0 → D w = 0 := by
    intro w hw
    set l : ℝ → Fin (m + 1) → ℝ := fun h => y₀ + h • w with hl
    have hld : HasDerivAt l w 0 := by
      have h := ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add y₀
      rw [one_smul] at h
      exact h
    have hl0 : l 0 = y₀ := by simp [hl]
    have hlc : ∀ h, l h 0 = 0 := fun h => by simp [hl, hy₀0, hw]
    have hlH : MapsTo l univ (closedHalfSpace m) := fun h _ => (hlc h).ge
    have hcomp : HasDerivAt (sideTime e ∘ ψ.symm ∘ l) (D w) 0 := by
      have h := (hl0.symm ▸ hD :).comp_hasDerivWithinAt (0 : ℝ) hld.hasDerivWithinAt hlH
      exact hasDerivWithinAt_univ.1 h
    have hlt : Tendsto l (𝓝 0) (𝓝[closedHalfSpace m] y₀) :=
      tendsto_nhdsWithin_iff.2 ⟨hl0 ▸ hld.continuousAt.tendsto,
        Eventually.of_forall fun h => hlH (mem_univ h)⟩
    have htarget : ψ.target ∈ 𝓝[closedHalfSpace m] y₀ := by
      rw [← range_manifoldModel]
      exact extChartAt_target_mem_nhdsWithin p
    have hrange : ∀ᶠ h in 𝓝 (0 : ℝ), ψ.symm (l h) ∈ range e := by
      have h1 : ContinuousAt (ψ.symm ∘ l) 0 :=
        (hl0.symm ▸ hsymm :).comp hld.continuousAt
      refine h1.preimage_mem_nhds (he.isOpen_range.mem_nhds ?_)
      rw [comp_apply, hl0, hψp]
      exact hpr
    have hzero : (sideTime e ∘ ψ.symm ∘ l) =ᶠ[𝓝 0] fun _ => 0 := by
      filter_upwards [hlt.eventually htarget, hrange] with h hh hr
      obtain ⟨a', ha'⟩ := hr
      have hsrc := ψ.map_target hh
      have hb : ψ.symm (l h) ∈ (manifoldModel (m + 1)).boundary M := by
        rw [hψ, extChartAt_source] at hsrc
        refine (mem_boundary_iff_coordinate (chart_mem_atlas _ p) hsrc).2 ?_
        change ψ (ψ.symm (l h)) 0 = 0
        rw [ψ.right_inv hh]
        exact hlc h
      rw [← ha'] at hb
      change sideTime e (ψ.symm (l h)) = 0
      rw [← ha', sideTime_apply heq]
      exact (hbd a').1 hb
    exact hcomp.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hzero)
  set c : ℝ → collarDomain (k + 1) n (equatorBand k) := fun τ =>
    ⟨(a.1.1, a.1.2.1, projIcc 0 1 zero_le_one (min τ (1 / 2))), a.2.1, by
      have h : (projIcc (0 : ℝ) 1 zero_le_one (min τ (1 / 2)) : ℝ) ≤ 1 / 2 := by
        rw [coe_projIcc]
        exact max_le (by norm_num) ((min_le_right _ _).trans (min_le_right _ _))
      exact h.trans_lt (by norm_num)⟩ with hc
  set J : Set ℝ := Icc 0 (1 / 2) with hJ
  have h0J : (0 : ℝ) ∈ J := ⟨le_rfl, by norm_num⟩
  have hctime : ∀ τ ∈ J, ((c τ).1.2.2 : ℝ) = τ := by
    intro τ hτ
    change (projIcc (0 : ℝ) 1 zero_le_one (min τ (1 / 2)) : ℝ) = τ
    rw [min_eq_left hτ.2, projIcc_of_mem zero_le_one ⟨hτ.1, hτ.2.trans (by norm_num)⟩]
  have hc0 : c 0 = a := by
    refine Subtype.ext (Prod.ext rfl (Prod.ext rfl (Subtype.ext ?_)))
    exact (hctime 0 h0J).trans ha.symm
  have hcs : ContMDiffWithinAt 𝓘(ℝ, ℝ) (collarModel (k + 1) n) ∞ c J 0 := by
    refine (ContMDiffWithinAt.subtypeVal_comp_iff _ _ _ _).1 ?_
    have hp : ContMDiffWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 1) ∞
        (fun τ => projIcc (0 : ℝ) 1 zero_le_one (min τ (1 / 2))) J 0 := by
      have h : ∀ τ ∈ J, projIcc (0 : ℝ) 1 zero_le_one (min τ (1 / 2))
          = projIcc (0 : ℝ) 1 zero_le_one τ := fun τ hτ => by rw [min_eq_left hτ.2]
      exact ((contMDiffOn_projIcc.mono (Icc_subset_Icc_right (by norm_num))) 0 h0J).congr h
        (h 0 h0J)
    exact contMDiffWithinAt_const.prodMk (contMDiffWithinAt_const.prodMk hp)
  set γ : ℝ → Fin (m + 1) → ℝ := fun τ => ψ (e (c τ)) with hγ
  have hecs : ContMDiffWithinAt 𝓘(ℝ, ℝ) (manifoldModel (m + 1)) ∞ (e ∘ c) J 0 :=
    (he.contMDiff (c 0)).comp_contMDiffWithinAt 0 hcs
  have hec0 : e (c 0) = p := by rw [hc0]
  have hγd : DifferentiableWithinAt ℝ γ J 0 := by
    have h1 : ContMDiffAt (manifoldModel (m + 1)) 𝓘(ℝ, Fin (m + 1) → ℝ) ∞ ψ ((e ∘ c) 0) := by
      rw [comp_apply, hec0]
      exact contMDiffAt_extChartAt
    have h2 := h1.comp_contMDiffWithinAt 0 hecs
    exact (contMDiffWithinAt_iff_contDiffWithinAt.1 h2).differentiableWithinAt (by simp)
  set v := derivWithin γ J 0 with hv
  have hγv : HasDerivWithinAt γ v J 0 := hγd.hasDerivWithinAt
  have hγ0 : γ 0 = y₀ := by rw [hγ]; exact congrArg ψ hec0
  have hγH : MapsTo γ J (closedHalfSpace m) := fun τ _ => by
    rw [← range_manifoldModel]
    exact mem_range_self (f := manifoldModel (m + 1)) (chartAt _ p (e (c τ)))
  have hone : D v = 1 := by
    have h1 : HasDerivWithinAt (sideTime e ∘ ψ.symm ∘ γ) (D v) J 0 :=
      (hγ0.symm ▸ hD :).comp_hasDerivWithinAt (0 : ℝ) hγv hγH
    have h2 : ∀ᶠ τ in 𝓝[J] 0, e (c τ) ∈ ψ.source := by
      refine hecs.continuousWithinAt.preimage_mem_nhdsWithin ?_
      rw [comp_apply, hec0]
      exact extChartAt_source_mem_nhds p
    have h3 : (sideTime e ∘ ψ.symm ∘ γ) =ᶠ[𝓝[J] 0] id := by
      filter_upwards [h2, self_mem_nhdsWithin] with τ hτ hτJ
      change sideTime e (ψ.symm (ψ (e (c τ)))) = τ
      rw [ψ.left_inv hτ, sideTime_apply heq]
      exact hctime τ hτJ
    have h4 : HasDerivWithinAt (sideTime e ∘ ψ.symm ∘ γ) 1 J 0 := by
      refine (hasDerivWithinAt_id (0 : ℝ) J).congr_of_eventuallyEq h3 ?_
      change sideTime e (ψ.symm (γ 0)) = 0
      rw [hγ0, hψp, hp, sideTime_apply heq]
      exact ha
    exact (uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1 / 2) 0 h0J).eq_deriv J h1 h4
  have hv0 : 0 ≤ v 0 := by
    have h1 : HasDerivWithinAt (fun τ => γ τ 0) (v 0) J 0 := hasDerivWithinAt_pi.1 hγv 0
    have h2 : IsLocalMinOn (fun τ => γ τ 0) J 0 := by
      refine IsMinOn.isLocalMinOn (isMinOn_iff.2 fun τ hτ => ?_)
      rw [hγ0, hy₀0]
      exact hγH hτ
    have h3 : (1 / 2 : ℝ) ∈ posTangentConeAt J 0 := by
      refine mem_posTangentConeAt_of_segment_subset ?_
      rw [zero_add, segment_eq_Icc (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have h4 := h2.hasFDerivWithinAt_nonneg h1.hasFDerivWithinAt h3
    change 0 ≤ (1 / 2 : ℝ) • v 0 at h4
    rw [smul_eq_mul] at h4
    linarith
  have hsplit : D v = v 0 * D (Pi.single 0 1) := by
    have h := htangent (v - v 0 • Pi.single 0 1) (by simp)
    rw [map_sub, map_smul, sub_eq_zero, smul_eq_mul] at h
    exact h
  have hpos : 0 < v 0 * D (Pi.single 0 1) := by
    rw [← hsplit, hone]
    exact one_pos
  exact pos_of_mul_pos_right hpos hv0

end Derivative

theorem exists_slidCollar {d : ℕ} (hd : d = k + n + 1) {M : Type} [TopologicalSpace M]
    [T2Space M] [CompactSpace M] [ChartedSpace (ManifoldHalfSpace d) M]
    [IsManifold (manifoldModel d) ∞ M] {Y : Type} [TopologicalSpace Y]
    [ChartedSpace (ManifoldHalfSpace (k + n)) Y] [IsManifold (manifoldModel (k + n)) ∞ Y]
    {e : collarDomain (k + 1) n (equatorBand k) → M}
    (he : IsLocalDiffeomorph (collarModel (k + 1) n) (manifoldModel d) ∞ e)
    (heq : ∀ a b, e a = e b ↔
      a.1.1 = b.1.1 ∧ torusMk a.1.2.1 = torusMk b.1.2.1 ∧ a.1.2.2 = b.1.2.2)
    {upper : Y → M}
    (hu : Manifold.IsSmoothEmbedding (manifoldModel (k + n)) (manifoldModel d) ∞ upper)
    (hub : ∀ q, upper q ∈ (manifoldModel d).boundary M) :
    ∃ κ : Y × unitInterval → M, Continuous κ ∧ (∀ q, κ (q, 0) = upper q) ∧ Injective κ ∧
      (∀ q ∉ (manifoldModel (k + n)).boundary Y, ∀ τ : unitInterval, (τ : ℝ) < 1 →
        IsLocalDiffeomorphAt ((manifoldModel (k + n)).prod (𝓡∂ 1)) (manifoldModel d) ∞ κ (q, τ)) ∧
      ∀ (q : Y) (a b : collarDomain (k + 1) n (equatorBand k)) (τ : unitInterval),
        upper q = e a → (a.1.2.2 : ℝ) = 0 → |lastCoord a.1.1| ≤ Real.sin (Real.pi / 16) →
        b.1.1 = a.1.1 → torusMk b.1.2.1 = torusMk a.1.2.1 → b.1.2.2 = τ → (τ : ℝ) ≤ 1 / 2 →
          κ (q, τ) = e b := by
  rcases isEmpty_or_nonempty Y with hY | ⟨⟨q₀⟩⟩
  · exact ⟨fun p => isEmptyElim p.1, continuous_of_discreteTopology, fun q => isEmptyElim q,
      fun p => isEmptyElim p.1, fun q => isEmptyElim q, fun q => isEmptyElim q⟩
  subst hd
  have : CompactSpace ((manifoldModel (k + n + 1)).boundary M) :=
    isCompact_iff_compactSpace.1
      (Novikov.Collaring.isClosed_manifoldBoundary (n := k + n) (M := M)).isCompact
  have : Nonempty ((manifoldModel (k + n + 1)).boundary M) := ⟨⟨upper q₀, hub q₀⟩⟩
  have hemb := Novikov.Collaring.boundary_isSmoothEmbedding (n := k + n) (M := M)
  obtain ⟨Ω₀, r₀, hΩ₀, hBΩ₀, hr₀, hr₀v⟩ := exists_boundary_retraction hemb
  obtain ⟨A, _, _, _, eB, ρ, U₀, hU₀, heU, heB, hρ, hρe⟩ :=
    exists_ambient_retraction (n := k + n) ((manifoldModel (k + n + 1)).boundary M)
  have hbd : ∀ a, e a ∈ (manifoldModel (k + n + 1)).boundary M ↔ (a.1.2.2 : ℝ) = 0 := by
    intro a
    have h1 := (he a).isInteriorPoint_iff (by simp)
    have h2 := (isLocalDiffeomorphAt_opensVal (I := collarModel (k + 1) n)
      (collarDomain (k + 1) n (equatorBand k)) a).isInteriorPoint_iff (by simp)
    change (manifoldModel (k + n + 1)).IsBoundaryPoint (e a) ↔ _
    rw [ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint, ← h1, h2,
      ← ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint]
    change a.1 ∈ (collarModel (k + 1) n).boundary _ ↔ _
    rw [ModelWithCorners.boundary_prod, ModelWithCorners.boundary_prod, boundary_Icc,
      ModelWithCorners.Boundaryless.boundary_eq_empty,
      ModelWithCorners.Boundaryless.boundary_eq_empty]
    have htop : a.1.2.2 ≠ ⊤ := fun h => by
      have h1 : (a.1.2.2 : ℝ) < 1 := a.2.2
      rw [h] at h1
      exact lt_irrefl (1 : ℝ) h1
    change a.1 ∈ univ ×ˢ (univ ×ˢ {⊥, ⊤} ∪ ∅ ×ˢ univ) ∪ ∅ ×ˢ univ ↔ _
    simp only [mem_union, mem_prod, mem_univ, mem_empty_iff_false, true_and, false_and,
      or_false, mem_insert_iff, mem_singleton_iff, htop]
    exact ⟨fun h => by rw [h]; rfl, fun h => Subtype.ext h⟩
  obtain ⟨hs0, hs1, hs2⟩ := sin_face_lt
  obtain ⟨L, hLc, hLe, hLm, hLi⟩ := isCompact_sideSet heq he (c := Real.sin (Real.pi / 16))
    (s₁ := 1 / 4) (hs1.trans hs2) (by norm_num)
  obtain ⟨lam, hl0, hl1, hl01⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed
    (manifoldModel (k + n + 1)) (n := ⊤) he.isOpen_range.isClosed_compl hLc.isClosed
    (disjoint_compl_left_iff_subset.2 hLe)
  have hlz : ∀ w ∉ range e, ∀ᶠ z in 𝓝 w, lam z = 0 := fun w hw =>
    hl0.filter_mono (nhds_le_nhdsSet hw)
  have hlL : ∀ w ∈ L, lam w = 1 := fun w hw =>
    (hl1.filter_mono (nhds_le_nhdsSet hw)).self_of_nhds
  have h0m : ∀ u : HandleSphere (k + 1), MapsTo (fun _ : ℝ => (0 : ℝ)) (Ico 0 1) (Ico 0 1) :=
    fun _ _ _ => ⟨le_rfl, one_pos⟩
  set π : M → M := sideExtend e (sideRetime (fun _ _ => 0) h0m) with hπ
  have hπe : ∀ a, π (e a) = e (sideRetime (fun _ _ => 0) h0m a) := fun a =>
    sideExtend_retime heq _ h0m a
  have hπbd : ∀ w ∈ range e, π w ∈ (manifoldModel (k + n + 1)).boundary M := by
    rintro _ ⟨a, rfl⟩
    rw [hπe]
    exact (hbd _).2 (sideRetime_time _ _ _)
  have hπfix : ∀ w ∈ range e, w ∈ (manifoldModel (k + n + 1)).boundary M → π w = w := by
    rintro _ ⟨a, rfl⟩ h
    rw [hπe]
    refine congrArg e (Subtype.ext (Prod.ext rfl (Prod.ext rfl (Subtype.ext ?_))))
    exact (sideRetime_time _ _ _).trans ((hbd a).1 h).symm
  have hπs : ∀ w ∈ range e, ContMDiffAt (manifoldModel (k + n + 1))
      (manifoldModel (k + n + 1)) ∞ π w := fun w hw =>
    contMDiffAt_sideExtend heq he _ h0m contMDiff_const hw
  set E : M → A := eB ∘ r₀ with hE
  have hEs : ∀ w ∈ Ω₀, ContMDiffAt (manifoldModel (k + n + 1)) 𝓘(ℝ, A) ∞ E w := fun w hw =>
    heB.contMDiffAt.comp w (hr₀.contMDiffAt (hΩ₀.mem_nhds hw))
  set G : M → A := fun w => E w + lam w • (E (π w) - E w) with hG
  have hGs : ∀ w ∈ Ω₀, ContMDiffAt (manifoldModel (k + n + 1)) 𝓘(ℝ, A) ∞ G w := by
    intro w hw
    by_cases hwr : w ∈ range e
    · have hπΩ : π w ∈ Ω₀ := hBΩ₀ ⟨⟨π w, hπbd w hwr⟩, rfl⟩
      exact (hEs w hw).add ((lam.contMDiff w).smul
        (((hEs _ hπΩ).comp w (hπs w hwr)).sub (hEs w hw)))
    · refine (hEs w hw).congr_of_eventuallyEq ?_
      filter_upwards [hlz w hwr] with z hz
      change E z + lam z • (E (π z) - E z) = E z
      rw [hz, zero_smul, add_zero]
  set Ω : Set M := Ω₀ ∩ G ⁻¹' U₀ with hΩdef
  have hΩ : IsOpen Ω := ContinuousOn.isOpen_inter_preimage
    (fun w hw => (hGs w hw).continuousAt.continuousWithinAt) hΩ₀ hU₀
  set r : M → (manifoldModel (k + n + 1)).boundary M := ρ ∘ G with hr
  have hrs : ContMDiffOn (manifoldModel (k + n + 1)) (closedModel (k + n)) ∞ r Ω := fun w hw =>
    ((hρ.contMDiffAt (hU₀.mem_nhds hw.2)).comp w (hGs w hw.1)).contMDiffWithinAt
  have hGB : ∀ b : (manifoldModel (k + n + 1)).boundary M, G b = eB b := by
    intro b
    have hEb : E b = eB b := congrArg eB (hr₀v b)
    by_cases h : (b : M) ∈ range e
    · change E b + lam b • (E (π b) - E b) = eB b
      rw [hπfix _ h b.2, sub_self, smul_zero, add_zero, hEb]
    · change E b + lam b • (E (π b) - E b) = eB b
      rw [(hlz _ h).self_of_nhds, zero_smul, add_zero, hEb]
  have hri : ∀ b : (manifoldModel (k + n + 1)).boundary M, r b = b := fun b => by
    change ρ (G b) = b
    rw [hGB, hρe]
  have hBΩ : range (Subtype.val : (manifoldModel (k + n + 1)).boundary M → M) ⊆ Ω := by
    rintro _ ⟨b, rfl⟩
    refine ⟨hBΩ₀ ⟨b, rfl⟩, ?_⟩
    change G b ∈ U₀
    rw [hGB]
    exact heU ⟨b, rfl⟩
  have hrL : ∀ w ∈ L, (r w : M) = π w := by
    intro w hw
    have hwr := hLe hw
    have h1 : G w = eB ⟨π w, hπbd w hwr⟩ := by
      change E w + lam w • (E (π w) - E w) = _
      rw [hlL w hw, one_smul, add_sub_cancel]
      exact congrArg eB (hr₀v ⟨π w, hπbd w hwr⟩)
    change (ρ (G w) : M) = π w
    rw [h1, hρe]
  obtain ⟨f₀, hf₀s, hf₀n, hf₀b, hf₀d⟩ := exists_boundaryFunction (n := k + n) (W := M)
  set S : M → ℝ := sideTime e with hSdef
  have hSn : ∀ w, 0 ≤ S w := fun w => by
    rw [hSdef, sideTime]
    split_ifs with h
    · exact h.choose.1.2.2.2.1
    · exact le_rfl
  set f : M → ℝ := fun w => f₀ w + lam w * (S w - f₀ w) with hf
  have hfs : ContMDiff (manifoldModel (k + n + 1)) 𝓘(ℝ, ℝ) ∞ f := by
    intro w
    by_cases hwr : w ∈ range e
    · exact (hf₀s w).add ((lam.contMDiff w).mul
        ((contMDiffAt_sideTime heq he hwr).sub (hf₀s w)))
    · refine (hf₀s w).congr_of_eventuallyEq ?_
      filter_upwards [hlz w hwr] with z hz
      change f₀ z + lam z * (S z - f₀ z) = f₀ z
      rw [hz, zero_mul, add_zero]
  have hfn : ∀ w, 0 ≤ f w := fun w => by
    have h : f w = (1 - lam w) * f₀ w + lam w * S w := by
      change f₀ w + lam w * (S w - f₀ w) = _
      ring
    rw [h]
    exact add_nonneg (mul_nonneg (sub_nonneg.2 (hl01 w).2) (hf₀n w))
      (mul_nonneg (hl01 w).1 (hSn w))
  have hfb : ∀ w ∈ (manifoldModel (k + n + 1)).boundary M, f w = 0 := by
    intro w hw
    change f₀ w + lam w * (S w - f₀ w) = 0
    rw [hf₀b w hw, zero_add, sub_zero]
    by_cases h : w ∈ range e
    · obtain ⟨a, rfl⟩ := h
      rw [hSdef, sideTime_apply heq, (hbd a).1 hw, mul_zero]
    · rw [(hlz _ h).self_of_nhds, zero_mul]
  have hfd : ∀ p ∈ (manifoldModel (k + n + 1)).boundary M,
      0 < fderivWithin ℝ (f ∘ (extChartAt (manifoldModel (k + n + 1)) p).symm)
        (closedHalfSpace (k + n)) (extChartAt (manifoldModel (k + n + 1)) p p)
        (Pi.single 0 1) := by
    intro p hp
    set ψ := extChartAt (manifoldModel (k + n + 1)) p with hψ
    have hψp : ψ.symm (ψ p) = p := extChartAt_to_inv p
    by_cases h : p ∈ range e
    swap
    · have h1 : f =ᶠ[𝓝 p] f₀ := by
        filter_upwards [hlz p h] with z hz
        change f₀ z + lam z * (S z - f₀ z) = f₀ z
        rw [hz, zero_mul, add_zero]
      have h2 : Tendsto ψ.symm (𝓝 (ψ p)) (𝓝 p) := by
        have h3 := (continuousAt_extChartAt_symm (I := manifoldModel (k + n + 1)) p).tendsto
        rwa [← hψ, hψp] at h3
      have h3 : f ∘ ψ.symm =ᶠ[𝓝[closedHalfSpace (k + n)] (ψ p)] f₀ ∘ ψ.symm :=
        (h2.eventually h1).filter_mono nhdsWithin_le_nhds
      rw [h3.fderivWithin_eq (by rw [comp_apply, comp_apply, hψp]; exact h1.self_of_nhds)]
      exact hf₀d p hp
    obtain ⟨a, rfl⟩ := h
    obtain ⟨DS, hDS, hDS0⟩ := exists_derivative_sideTime heq he hbd a ((hbd a).1 hp)
    have h0 : DifferentiableWithinAt ℝ (f₀ ∘ ψ.symm) (closedHalfSpace (k + n)) (ψ (e a)) :=
      differentiableWithinAt_comp_extChartAt_symm (hf₀s _)
    have hl : DifferentiableWithinAt ℝ (lam ∘ ψ.symm) (closedHalfSpace (k + n)) (ψ (e a)) :=
      differentiableWithinAt_comp_extChartAt_symm (lam.contMDiff _)
    have hsum := h0.hasFDerivWithinAt.add
      (hl.hasFDerivWithinAt.mul (hDS.sub h0.hasFDerivWithinAt))
    have hu : UniqueDiffWithinAt ℝ (closedHalfSpace (k + n)) (ψ (e a)) := by
      rw [← range_manifoldModel]
      exact (manifoldModel (k + n + 1)).uniqueDiffOn _
        (mem_range_self (f := manifoldModel (k + n + 1)) (chartAt _ (e a) (e a)))
    have hfeq : f ∘ ψ.symm = f₀ ∘ ψ.symm + (lam ∘ ψ.symm) * (S ∘ ψ.symm - f₀ ∘ ψ.symm) := rfl
    have h00 : (S ∘ ψ.symm - f₀ ∘ ψ.symm) (ψ (e a)) = 0 := by
      change S (ψ.symm (ψ (e a))) - f₀ (ψ.symm (ψ (e a))) = 0
      rw [hψp, hf₀b _ hp, hSdef, sideTime_apply heq, (hbd a).1 hp, sub_zero]
    have hlv : (lam ∘ ψ.symm) (ψ (e a)) = lam (e a) := congrArg lam hψp
    rw [hfeq, hsum.fderivWithin hu, h00, hlv, zero_smul, add_zero]
    have hD0 := hf₀d _ hp
    set D₀ := fderivWithin ℝ (f₀ ∘ ψ.symm) (closedHalfSpace (k + n)) (ψ (e a)) with hD₀
    change 0 < D₀ (Pi.single 0 1) + lam (e a) * (DS (Pi.single 0 1) - D₀ (Pi.single 0 1))
    have h1 := (hl01 (e a)).1
    have h2 := (hl01 (e a)).2
    rcases h2.lt_or_eq with h3 | h3
    · nlinarith [mul_pos (sub_pos.2 h3) hD0, mul_nonneg h1 hDS0.le]
    · rw [h3, one_mul, add_sub_cancel]
      exact hDS0
  choose N V Θ hNo hVo hiN hNΩ hΦN hΘV hleft hright hΘs using
    exists_local_collar hemb Subtype.range_coe.le hfs hfn hfb hfd hΩ hBΩ hrs hri
  set Φ : M → (manifoldModel (k + n + 1)).boundary M × EuclideanHalfSpace 1 :=
    fun w => (r w, Novikov.HomotopySphere.halfLine (f w) (hfn w)) with hΦ
  have hhalf : Continuous fun w => Novikov.HomotopySphere.halfLine (f w) (hfn w) :=
    ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ => hfs.continuous)).subtype_mk _
  have hΦc : ContinuousOn Φ Ω := hrs.continuousOn.prodMk hhalf.continuousOn
  have hat : ∀ w, Novikov.HomotopySphere.halfLine (f w) (hfn w) = atTime (f w) := fun w =>
    (Novikov.Collaring.atTime_time (Novikov.HomotopySphere.halfLine (f w) (hfn w))).symm
  have hΦi : ∀ b : (manifoldModel (k + n + 1)).boundary M, Φ b = (b, atTime 0) := fun b => by
    refine Prod.ext (hri b) ?_
    change Novikov.HomotopySphere.halfLine (f b) (hfn b) = atTime 0
    rw [hat, hfb _ b.2]
  have hinj : InjOn Φ (range (Subtype.val : (manifoldModel (k + n + 1)).boundary M → M)) := by
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ h
    rw [hΦi, hΦi] at h
    exact congrArg (fun v => (v.1 : M)) h
  have : T2Space (EuclideanHalfSpace 1) :=
    inferInstanceAs (T2Space {x : EuclideanSpace ℝ (Fin 1) // 0 ≤ x 0})
  obtain ⟨t, ht, hinjt⟩ := hinj.exists_mem_nhdsSet (isCompact_range continuous_subtype_val)
    (by
      rintro _ ⟨x, rfl⟩
      exact hΦc.continuousAt (hΩ.mem_nhds (hBΩ (mem_range_self x))))
    (by
      rintro _ ⟨x, rfl⟩
      refine ⟨N x, (hNo x).mem_nhds (hiN x), fun a ha b hb' h => ?_⟩
      rw [← hleft x a ha, ← hleft x b hb']
      exact congrArg (Θ x) h)
  set U := interior t ∩ ⋃ x, N x with hU
  have hUo : IsOpen U := isOpen_interior.inter (isOpen_iUnion hNo)
  have hinjU : InjOn Φ U := hinjt.mono fun w hw => interior_subset hw.1
  have hiU : ∀ b : (manifoldModel (k + n + 1)).boundary M, (b : M) ∈ U := fun x =>
    ⟨subset_interior_iff_mem_nhdsSet.2 ht (mem_range_self x), mem_iUnion.2 ⟨x, hiN x⟩⟩
  have himage : ∀ x, Φ '' (U ∩ N x) = V x ∩ Θ x ⁻¹' U := fun x => by
    ext v
    constructor
    · rintro ⟨w, ⟨hwU, hwN⟩, rfl⟩
      refine ⟨hΦN x hwN, ?_⟩
      change Θ x (Φ w) ∈ U
      rw [hleft x w hwN]
      exact hwU
    · rintro ⟨hv, hvU⟩
      exact ⟨Θ x v, ⟨hvU, hΘV x hv⟩, hright x v hv⟩
  have hopen : IsOpen (Φ '' U) := by
    have h : Φ '' U = ⋃ x, V x ∩ Θ x ⁻¹' U := by
      simp_rw [← himage, ← image_iUnion, ← inter_iUnion]
      rw [inter_eq_left.2 (show U ⊆ ⋃ x, N x from inter_subset_right)]
    rw [h]
    exact isOpen_iUnion fun x => (hΘs x).continuousOn.isOpen_inter_preimage (hVo x) hUo
  have hatc : Continuous atTime := Novikov.Collaring.continuous_atTime
  obtain ⟨ε, hε, hεU⟩ : ∃ ε > (0 : ℝ), ∀ (x : (manifoldModel (k + n + 1)).boundary M) (s : ℝ),
      0 ≤ s → s < ε → (x, atTime s) ∈ Φ '' U := by
    have h₁ : (univ : Set ((manifoldModel (k + n + 1)).boundary M)) ×ˢ
        ({atTime 0} : Set (EuclideanHalfSpace 1)) ⊆ Φ '' U := by
      rintro ⟨x, s⟩ ⟨-, rfl⟩
      exact ⟨x, hiU x, hΦi x⟩
    obtain ⟨u, v, -, hv, hu', h0v, huv⟩ :=
      generalized_tube_lemma isCompact_univ isCompact_singleton hopen h₁
    have h₃ : atTime ⁻¹' v ∈ 𝓝 (0 : ℝ) := (hv.preimage hatc).mem_nhds (h0v rfl)
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 h₃
    refine ⟨ε, hε, fun x s h0 hs => huv ⟨hu' (mem_univ x), hball ?_⟩⟩
    rwa [mem_ball_zero_iff, Real.norm_of_nonneg h0]
  obtain ⟨K, hKc, hKe, hKm, hKi⟩ := isCompact_sideSet heq he (c := Real.sin (Real.pi / 16))
    (s₁ := 0) (hs1.trans hs2) one_pos
  obtain ⟨δ, hδ, hδU⟩ : ∃ δ > (0 : ℝ), ∀ a : collarDomain (k + 1) n (equatorBand k),
      |lastCoord a.1.1| ≤ Real.sin (Real.pi / 16) → (a.1.2.2 : ℝ) < δ → e a ∈ U := by
    set T : Set (HandleSphere (k + 1) × (Fin n → ℝ)) :=
      {u | |lastCoord u| ≤ Real.sin (Real.pi / 16)} ×ˢ
        (univ.pi fun _ : Fin n => Icc (0 : ℝ) 1) with hT
    have hTc : IsCompact T :=
      (isClosed_le (contMDiff_lastCoord.continuous.abs) continuous_const).isCompact.prod
        (isCompact_univ_pi fun _ => isCompact_Icc)
    set c : (HandleSphere (k + 1) × (Fin n → ℝ)) × ℝ →
        HandleSphere (k + 1) × (Fin n → ℝ) × unitInterval :=
      fun p => (p.1.1, p.1.2, projIcc 0 1 zero_le_one p.2) with hc
    have hcc : Continuous c :=
      (continuous_fst.comp continuous_fst).prodMk ((continuous_snd.comp continuous_fst).prodMk
        (continuous_projIcc.comp continuous_snd))
    set W : Set (HandleSphere (k + 1) × (Fin n → ℝ) × unitInterval) :=
      Subtype.val '' (e ⁻¹' U) with hW
    have hWo : IsOpen W := (collarDomain (k + 1) n (equatorBand k)).isOpen.isOpenMap_subtype_val
      _ (hUo.preimage he.contMDiff.continuous)
    have hsub : T ×ˢ ({0} : Set ℝ) ⊆ c ⁻¹' W := by
      rintro ⟨⟨u, t'⟩, s⟩ ⟨⟨hu', -⟩, hs⟩
      obtain rfl : s = 0 := hs
      have hmem : c ((u, t'), 0) ∈ collarDomain (k + 1) n (equatorBand k) := by
        refine ⟨lt_of_le_of_lt hu' (hs1.trans hs2), ?_⟩
        change (projIcc (0 : ℝ) 1 zero_le_one 0 : ℝ) < 1
        rw [projIcc_left]
        exact one_pos
      refine ⟨⟨_, hmem⟩, ?_, rfl⟩
      have hb : e ⟨_, hmem⟩ ∈ (manifoldModel (k + n + 1)).boundary M :=
        (hbd _).2 (congrArg Subtype.val (projIcc_left (zero_le_one (α := ℝ))))
      exact hiU ⟨_, hb⟩
    obtain ⟨u, v, -, hv, hTu, h0v, huv⟩ :=
      generalized_tube_lemma hTc isCompact_singleton (hWo.preimage hcc) hsub
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (hv.mem_nhds (h0v rfl))
    refine ⟨δ, hδ, fun a ha has => ?_⟩
    set t' : Fin n → ℝ := fun i => Int.fract (a.1.2.1 i) with ht'
    have hmemT : (a.1.1, t') ∈ T :=
      ⟨ha, fun i _ => ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩⟩
    have hsv : (a.1.2.2 : ℝ) ∈ v := hball (by
      rw [mem_ball_zero_iff, Real.norm_of_nonneg a.1.2.2.2.1]
      exact has)
    obtain ⟨b, hbU, hb⟩ := huv (show ((a.1.1, t'), (a.1.2.2 : ℝ)) ∈ u ×ˢ v from
      ⟨hTu hmemT, hsv⟩)
    have hab : e a = e b := by
      refine (heq _ _).2 ?_
      rw [hb]
      refine ⟨rfl, ?_, (projIcc_val zero_le_one a.1.2.2).symm⟩
      funext i
      change (a.1.2.1 i : AddCircle (1 : ℝ)) = ((Int.fract (a.1.2.1 i) : ℝ) : AddCircle (1 : ℝ))
      rw [Int.fract, AddCircle.coe_sub, eq_comm, sub_eq_self, AddCircle.coe_eq_zero_iff]
      exact ⟨⌊a.1.2.1 i⌋, by simp⟩
    rw [hab]
    exact hbU
  set a₀ : ℝ := min (1 / 4) (min (ε / 2) (δ / 2)) with ha₀def
  have ha₀ : 0 < a₀ := lt_min (by norm_num) (lt_min (half_pos hε) (half_pos hδ))
  have ha₀4 : a₀ ≤ 1 / 4 := min_le_left _ _
  have ha₀ε : a₀ < ε := lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _))
    (half_lt_self hε)
  have ha₀δ : a₀ < δ := lt_of_le_of_lt ((min_le_right _ _).trans (min_le_right _ _))
    (half_lt_self hδ)
  have ha₀1 : a₀ ≤ 1 := ha₀4.trans (by norm_num)
  have hex : ∀ (b : (manifoldModel (k + n + 1)).boundary M) (τ : unitInterval),
      ∃ w ∈ U, Φ w = (b, atTime (a₀ * τ)) := fun b τ =>
    hεU b _ (mul_nonneg ha₀.le τ.2.1)
      (lt_of_le_of_lt (mul_le_of_le_one_right ha₀.le τ.2.2) ha₀ε)
  choose C hCU hCΦ using hex
  have hC0 : ∀ b, C b 0 = b := fun b => by
    refine hinjU (hCU _ _) (hiU b) ?_
    rw [hCΦ, hΦi]
    exact congrArg (fun s => (b, atTime s)) (mul_zero a₀)
  set v : (manifoldModel (k + n + 1)).boundary M × unitInterval →
      (manifoldModel (k + n + 1)).boundary M × EuclideanHalfSpace 1 :=
    fun p => (p.1, atTime (a₀ * p.2)) with hv
  have hvc : Continuous v := continuous_fst.prodMk
    (hatc.comp (continuous_const.mul (continuous_subtype_val.comp continuous_snd)))
  have hCloc : ∀ p, ∃ x, v p ∈ V x ∧ (fun q => C q.1 q.2) =ᶠ[𝓝 p] Θ x ∘ v := by
    intro p
    obtain ⟨x, hx⟩ := mem_iUnion.1 (hCU p.1 p.2).2
    have hvV : v p ∈ V x := by
      have h := hΦN x hx
      change Φ (C p.1 p.2) ∈ V x at h
      rwa [hCΦ] at h
    have hΘp : Θ x (v p) = C p.1 p.2 := by
      have h := hleft x _ hx
      change Θ x (Φ (C p.1 p.2)) = C p.1 p.2 at h
      rwa [hCΦ] at h
    have h1 : ∀ᶠ q in 𝓝 p, v q ∈ V x ∩ Θ x ⁻¹' U := by
      refine hvc.continuousAt.preimage_mem_nhds
        (((hΘs x).continuousOn.isOpen_inter_preimage (hVo x) hUo).mem_nhds ⟨hvV, ?_⟩)
      change Θ x (v p) ∈ U
      rw [hΘp]
      exact (hCU _ _)
    refine ⟨x, hvV, ?_⟩
    filter_upwards [h1] with q hq
    refine hinjU (hCU _ _) hq.2 ?_
    rw [hCΦ]
    exact (hright x _ hq.1).symm
  have hCc : Continuous fun p : (manifoldModel (k + n + 1)).boundary M × unitInterval =>
      C p.1 p.2 := by
    refine continuous_iff_continuousAt.2 fun p => ?_
    obtain ⟨x, hvV, h⟩ := hCloc p
    exact (((hΘs x).continuousOn.continuousAt ((hVo x).mem_nhds hvV)).comp
      hvc.continuousAt).congr h.symm
  set iY : Y → (manifoldModel (k + n + 1)).boundary M := fun q => ⟨upper q, hub q⟩ with hiY
  have hiYs : ContMDiff (manifoldModel (k + n)) (closedModel (k + n)) ∞ iY := by
    have h : iY = r₀ ∘ upper := funext fun q => (hr₀v (iY q)).symm
    rw [h]
    exact fun q => (hr₀.contMDiffAt (hΩ₀.mem_nhds (hBΩ₀ ⟨iY q, rfl⟩))).comp q
      (hu.isImmersion.contMDiff q)
  have h1m : ∀ u : HandleSphere (k + 1),
      MapsTo (stretchProfile (faceRate a₀ (lastCoord u))) (Ico 0 1) (Ico 0 1) := fun u =>
    stretchProfile_mapsTo (faceRate_mem ha₀ ha₀1 _).1 (faceRate_mem ha₀ ha₀1 _).2
  have h2m : ∀ u : HandleSphere (k + 1),
      MapsTo (unstretch (faceRate a₀ (lastCoord u))) (Ico 0 1) (Ico 0 1) := fun u =>
    unstretch_mapsTo (faceRate_mem ha₀ ha₀1 _).1 (faceRate_mem ha₀ ha₀1 _).2
  have hrate : ContMDiff (collarModel (k + 1) n) 𝓘(ℝ, ℝ × ℝ) ∞
      fun a : collarDomain (k + 1) n (equatorBand k) =>
        (faceRate a₀ (lastCoord a.1.1), (a.1.2.2 : ℝ)) :=
    ((contDiff_faceRate a₀).contMDiff.comp (contMDiff_lastCoord.comp
      (contMDiff_fst.comp contMDiff_subtype_val))).prodMk_space
        (contMDiff_subtypeVal_Icc.comp
          (contMDiff_snd.comp (contMDiff_snd.comp contMDiff_subtype_val)))
  have h1s : ContMDiff (collarModel (k + 1) n) 𝓘(ℝ, ℝ) ∞
      fun a : collarDomain (k + 1) n (equatorBand k) =>
        stretchProfile (faceRate a₀ (lastCoord a.1.1)) a.1.2.2 :=
    contDiff_stretchProfile.contMDiff.comp hrate
  have h2s : ContMDiff (collarModel (k + 1) n) 𝓘(ℝ, ℝ) ∞
      fun a : collarDomain (k + 1) n (equatorBand k) =>
        unstretch (faceRate a₀ (lastCoord a.1.1)) a.1.2.2 := by
    intro a
    have h : ContDiffWithinAt ℝ ∞ (fun q : ℝ × ℝ => unstretch q.1 q.2)
        (Prod.fst ⁻¹' Ioc 0 1) (faceRate a₀ (lastCoord a.1.1), (a.1.2.2 : ℝ)) :=
      contDiffWithinAt_unstretch (faceRate_mem ha₀ ha₀1 _)
    exact contMDiffWithinAt_univ.1 (h.contMDiffWithinAt.comp a
      (hrate a).contMDiffWithinAt fun b _ => faceRate_mem ha₀ ha₀1 _)
  set H : M → M := sideExtend e
    (sideRetime (fun u => unstretch (faceRate a₀ (lastCoord u))) h2m) with hH
  set H' : M → M := sideExtend e
    (sideRetime (fun u => stretchProfile (faceRate a₀ (lastCoord u))) h1m) with hH'
  have hfix : ∀ (g : HandleSphere (k + 1) → ℝ → ℝ) (hg : ∀ u, MapsTo (g u) (Ico 0 1) (Ico 0 1)),
      (∀ (u) (s : ℝ), s ∈ Ico (0 : ℝ) 1 →
        Real.sin (3 * Real.pi / 32) < |lastCoord u| ∨ 3 / 4 < s → g u s = s) →
      ContMDiff (collarModel (k + 1) n) 𝓘(ℝ, ℝ) ∞
        (fun a : collarDomain (k + 1) n (equatorBand k) => g a.1.1 a.1.2.2) →
      ContMDiff (manifoldModel (k + n + 1)) (manifoldModel (k + n + 1)) ∞
        (sideExtend e (sideRetime g hg)) := by
    intro g hg hid hgs w
    by_cases hwr : w ∈ range e
    · exact contMDiffAt_sideExtend heq he g hg hgs hwr
    obtain ⟨K', hK'c, hK'e, hK'm, -⟩ := isCompact_sideSet heq he
      (c := Real.sin (3 * Real.pi / 32)) (s₁ := 3 / 4) hs2 (by norm_num)
    refine contMDiffAt_id.congr_of_eventuallyEq ?_
    filter_upwards [hK'c.isClosed.isOpen_compl.mem_nhds fun h => hwr (hK'e h)] with z hz
    by_cases hzr : z ∈ range e
    swap
    · exact dite_eq_right hzr
    obtain ⟨a, rfl⟩ := hzr
    rw [sideExtend_retime heq]
    refine congrArg e (Subtype.ext (Prod.ext rfl (Prod.ext rfl (Subtype.ext ?_))))
    rw [sideRetime_time]
    refine hid _ _ ⟨a.1.2.2.2.1, a.2.2⟩ ?_
    by_contra h
    rw [not_or, not_lt, not_lt] at h
    exact hz (hK'm a h.1 h.2)
  have hstretch : ∀ (u : HandleSphere (k + 1)) (s : ℝ),
      Real.sin (3 * Real.pi / 32) < |lastCoord u| ∨ 3 / 4 < s →
        stretchProfile (faceRate a₀ (lastCoord u)) s = s := by
    rintro u s (h | h)
    · rw [faceRate_outer h.le, stretchProfile, sub_self, zero_mul, add_zero, mul_one]
    · exact stretchProfile_of_ge h.le
  have hHs := hfix (fun u => unstretch (faceRate a₀ (lastCoord u))) h2m (fun u s _ h => by
    have h1 := faceRate_mem ha₀ ha₀1 (lastCoord u)
    conv_lhs => rw [← hstretch u s h]
    exact unstretch_stretch h1.1 h1.2 s) h2s
  have hH's := hfix (fun u => stretchProfile (faceRate a₀ (lastCoord u))) h1m
    (fun u s _ h => hstretch u s h) h1s
  have hHH' : ∀ w, H (H' w) = w ∧ H' (H w) = w := by
    intro w
    by_cases hwr : w ∈ range e
    swap
    · have h1 : H w = w := dite_eq_right hwr
      have h2 : H' w = w := dite_eq_right hwr
      rw [h2, h1, h2]
      exact ⟨rfl, rfl⟩
    obtain ⟨a, rfl⟩ := hwr
    have h1 := faceRate_mem ha₀ ha₀1 (lastCoord a.1.1)
    constructor
    · rw [hH', sideExtend_retime heq, hH, sideExtend_retime heq]
      refine congrArg e (Subtype.ext (Prod.ext rfl (Prod.ext rfl (Subtype.ext ?_))))
      rw [sideRetime_time, sideRetime_time]
      exact unstretch_stretch h1.1 h1.2 _
    · rw [hH, sideExtend_retime heq, hH', sideExtend_retime heq]
      refine congrArg e (Subtype.ext (Prod.ext rfl (Prod.ext rfl (Subtype.ext ?_))))
      rw [sideRetime_time, sideRetime_time]
      exact stretch_unstretch h1.1 _
  let Hd : M ≃ₘ⟮manifoldModel (k + n + 1), manifoldModel (k + n + 1)⟯ M :=
    { toFun := H
      invFun := H'
      left_inv := fun w => (hHH' w).2
      right_inv := fun w => (hHH' w).1
      contMDiff_toFun := hHs
      contMDiff_invFun := hH's }
  have hHb : ∀ w ∈ (manifoldModel (k + n + 1)).boundary M, H w = w := by
    intro w hw
    by_cases hwr : w ∈ range e
    swap
    · exact dite_eq_right hwr
    obtain ⟨a, rfl⟩ := hwr
    have h1 := faceRate_mem ha₀ ha₀1 (lastCoord a.1.1)
    rw [hH, sideExtend_retime heq]
    refine congrArg e (Subtype.ext (Prod.ext rfl (Prod.ext rfl (Subtype.ext ?_))))
    rw [sideRetime_time, (hbd a).1 hw]
    have h2 : stretchProfile (faceRate a₀ (lastCoord a.1.1)) 0 = 0 := zero_mul _
    conv_lhs => rw [← h2]
    exact unstretch_stretch h1.1 h1.2 0
  refine ⟨fun p => H (C (iY p.1) p.2), ?_, fun q => ?_, ?_, ?_, ?_⟩
  · exact hHs.continuous.comp (hCc.comp
      ((hiYs.continuous.comp continuous_fst).prodMk continuous_snd))
  · change H (C (iY q) 0) = upper q
    rw [hC0]
    exact hHb _ (hub q)
  · rintro ⟨q, τ⟩ ⟨q', τ'⟩ h
    have h1 : C (iY q) τ = C (iY q') τ' := Hd.injective h
    have h2 := congrArg Φ h1
    rw [hCΦ, hCΦ, Prod.mk.injEq] at h2
    have h3 : upper q = upper q' := congrArg Subtype.val h2.1
    have h4 := congrArg Novikov.Collaring.time h2.2
    rw [Novikov.Collaring.time_atTime_of_nonneg (mul_nonneg ha₀.le τ.2.1),
      Novikov.Collaring.time_atTime_of_nonneg (mul_nonneg ha₀.le τ'.2.1)] at h4
    exact Prod.ext (hu.isEmbedding.injective h3) (Subtype.ext (mul_left_cancel₀ ha₀.ne' h4))
  · intro q hq τ hτ
    obtain ⟨x, hvV, h⟩ := hCloc (iY q, τ)
    have h1 : IsLocalDiffeomorphAt ((manifoldModel (k + n)).prod (𝓡∂ 1))
        ((closedModel (k + n)).prod (𝓡∂ 1)) ∞ (v ∘ Prod.map iY id) (q, τ) :=
      IsLocalDiffeomorphAt.comp (K := (closedModel (k + n)).prod (𝓡∂ 1))
        (P := (manifoldModel (k + n + 1)).boundary M × EuclideanHalfSpace 1)
        (Novikov.WallSurgery.Normal.isLocalDiffeomorphAt_prodMap
          (isLocalDiffeomorphAt_boundaryLift hu iY (fun _ => rfl) hiYs hq)
          (show IsLocalDiffeomorphAt (𝓡∂ 1) (𝓡∂ 1) ∞ (id : unitInterval → unitInterval) τ from
            (Diffeomorph.refl (𝓡∂ 1) unitInterval ∞).isLocalDiffeomorph τ))
        (show IsLocalDiffeomorphAt ((closedModel (k + n)).prod (𝓡∂ 1))
            ((closedModel (k + n)).prod (𝓡∂ 1)) ∞ v (iY q, τ) from
          Novikov.WallSurgery.Normal.isLocalDiffeomorphAt_prodMap
            (show IsLocalDiffeomorphAt (closedModel (k + n)) (closedModel (k + n)) ∞
                (id : (manifoldModel (k + n + 1)).boundary M → _) (iY q) from
              (Diffeomorph.refl (closedModel (k + n))
                ((manifoldModel (k + n + 1)).boundary M) ∞).isLocalDiffeomorph (iY q))
            (isLocalDiffeomorphAt_scaleCollarTime ha₀ τ hτ))
    have hΘ : IsLocalDiffeomorphAt ((closedModel (k + n)).prod (𝓡∂ 1))
        (manifoldModel (k + n + 1)) ∞ (Θ x) (v (iY q, τ)) := by
      have hΦs : ContMDiffOn (manifoldModel (k + n + 1))
          ((closedModel (k + n)).prod (𝓡∂ 1)) ∞ Φ (N x) := by
        refine (hrs.mono (hNΩ x)).prodMk (contMDiff_halfLine ?_)
        exact (contMDiff_timeCoordinate.comp hfs).contMDiffOn
      let Ψ : PartialDiffeomorph ((closedModel (k + n)).prod (𝓡∂ 1))
          (manifoldModel (k + n + 1))
          ((manifoldModel (k + n + 1)).boundary M × EuclideanHalfSpace 1) M ∞ :=
        { toFun := Θ x
          invFun := Φ
          source := V x
          target := N x
          map_source' := fun z hz => hΘV x hz
          map_target' := fun z hz => hΦN x hz
          left_inv' := fun z hz => hright x z hz
          right_inv' := fun z hz => hleft x z hz
          open_source := hVo x
          open_target := hNo x
          contMDiffOn_toFun := hΘs x
          contMDiffOn_invFun := hΦs }
      exact Ψ.isLocalDiffeomorphAt _ _ _ hvV
    have h2 : IsLocalDiffeomorphAt ((manifoldModel (k + n)).prod (𝓡∂ 1))
        (manifoldModel (k + n + 1)) ∞ (Θ x ∘ v ∘ Prod.map iY id) (q, τ) :=
      IsLocalDiffeomorphAt.comp (K := manifoldModel (k + n + 1)) (P := M) h1 hΘ
    have h3 : IsLocalDiffeomorphAt ((manifoldModel (k + n)).prod (𝓡∂ 1))
        (manifoldModel (k + n + 1)) ∞ (H ∘ Θ x ∘ v ∘ Prod.map iY id) (q, τ) :=
      IsLocalDiffeomorphAt.comp (K := manifoldModel (k + n + 1)) (P := M) h2
        (Hd.isLocalDiffeomorph _)
    refine isLocalDiffeomorphAt_congr h3 ?_
    have hmap : Tendsto (Prod.map iY (id : unitInterval → unitInterval)) (𝓝 (q, τ))
        (𝓝 (iY q, τ)) :=
      (hiYs.continuous.prodMap continuous_id).tendsto _
    filter_upwards [hmap.eventually h] with z hz
    exact congrArg H hz
  · intro q a b τ hq ha0 ha hb1 hb2 hb3 hτ
    have hcτ : a₀ * (τ : ℝ) ∈ Icc (0 : ℝ) 1 :=
      ⟨mul_nonneg ha₀.le τ.2.1, (mul_le_of_le_one_right ha₀.le τ.2.2).trans ha₀1⟩
    have hcle : a₀ * (τ : ℝ) ≤ a₀ := mul_le_of_le_one_right ha₀.le τ.2.2
    set c : collarDomain (k + 1) n (equatorBand k) :=
      ⟨(a.1.1, a.1.2.1, ⟨a₀ * τ, hcτ⟩), a.2.1,
        lt_of_le_of_lt (hcle.trans ha₀4) (by norm_num)⟩ with hc
    have hcU : e c ∈ U := hδU c ha (lt_of_le_of_lt hcle ha₀δ)
    have hcL : e c ∈ L := hLm c ha (hcle.trans ha₀4)
    have hCc' : C (iY q) τ = e c := by
      refine hinjU (hCU _ _) hcU ?_
      rw [hCΦ]
      refine Prod.ext (Subtype.ext ?_) ?_
      · change upper q = (r (e c) : M)
        rw [hrL _ hcL, hq, hπe]
        refine congrArg e (Subtype.ext (Prod.ext rfl (Prod.ext rfl (Subtype.ext ?_))))
        exact ha0.trans (sideRetime_time (fun _ _ => 0) h0m c).symm
      · change atTime (a₀ * τ) = Novikov.HomotopySphere.halfLine (f (e c)) (hfn _)
        rw [hat]
        refine congrArg atTime ?_
        change a₀ * (τ : ℝ) = f₀ (e c) + lam (e c) * (S (e c) - f₀ (e c))
        rw [hlL _ hcL, one_mul, add_sub_cancel, hSdef, sideTime_apply heq]
    change H (C (iY q) τ) = e b
    rw [hCc', hH, sideExtend_retime heq]
    refine (heq _ _).2 ⟨hb1.symm, hb2.symm, Subtype.ext ?_⟩
    rw [sideRetime_time, hb3]
    change unstretch (faceRate a₀ (lastCoord a.1.1)) (a₀ * τ) = τ
    rw [faceRate_inner ha, ← stretchProfile_of_le (ε := a₀) hτ]
    exact unstretch_stretch ha₀ ha₀1 _

theorem Cobordism.Marking.exists_isFaceCollar {c : Cobordism y y'}
    (m : c.Marking) :
    ∃ κ : y'.manifold × unitInterval → c.data.2.manifold, m.IsFaceCollar κ := by
  obtain ⟨κ, hκc, hκ0, hκi, hκd, hκe⟩ := exists_slidCollar (k := k) (n := n)
    (d := k + 1 + n) (Nat.add_right_comm k 1 n) c.data.2.collar.isLocalDiffeomorph
    c.data.2.collar.eq_iff m.isSmoothEmbedding_upper fun q => by
      have hq : m.upper q ∈ upperFace c.data.2 := m.range_upper ▸ mem_range_self q
      exact hq.1
  refine ⟨κ, ⟨hκc, hκ0, hκi.injOn, hκd, fun a τ b ha hτ hb => ?_⟩⟩
  have hπ := Real.pi_pos
  have hσ0 : (0 : ℝ) ≤ a.1.2.2 := a.1.2.2.2.1
  have hσle : Real.pi * (a.1.2.2 : ℝ) / 4 ≤ Real.pi / 16 := by
    have h1 := mul_le_mul_of_nonneg_left ha hπ.le
    linarith
  have hσn : 0 ≤ Real.pi * (a.1.2.2 : ℝ) / 4 := by
    have h1 := mul_nonneg hπ.le hσ0
    linarith
  have hlast : lastCoord (faceSphere a.1.1 (a.1.2.2 : ℝ)) =
      Real.sin (Real.pi * (a.1.2.2 : ℝ) / 4) := by
    simp [lastCoord, faceSphere]
  have hface : |lastCoord (faceSphere a.1.1 (a.1.2.2 : ℝ))| ≤ Real.sin (Real.pi / 16) := by
    rw [hlast, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hσn (by linarith))]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) hσle
  have hnorm : ‖(a.1.1 : EuclideanSpace ℝ (Fin k))‖ = 1 := mem_sphere_zero_iff_norm.1 a.1.1.2
  have hhemi : hemisphere ((1 - (a.1.2.2 : ℝ) / 2) • (a.1.1 : EuclideanSpace ℝ (Fin k))) =
      (faceSphere a.1.1 (a.1.2.2 : ℝ) : EuclideanSpace ℝ (Fin (k + 1))) := by
    have hr : (0 : ℝ) < 1 - (a.1.2.2 : ℝ) / 2 := by linarith
    have hn : ‖(1 - (a.1.2.2 : ℝ) / 2) • (a.1.1 : EuclideanSpace ℝ (Fin k))‖ =
        1 - (a.1.2.2 : ℝ) / 2 := by
      rw [norm_smul, hnorm, mul_one, Real.norm_of_nonneg hr.le]
    have hang : Real.pi / 2 * (1 - (a.1.2.2 : ℝ) / 2) =
        Real.pi / 2 - Real.pi * (a.1.2.2 : ℝ) / 4 := by ring
    refine congrArg (WithLp.toLp 2) (funext fun i => ?_)
    induction i using Fin.lastCases with
    | last => rw [Fin.snoc_last, Fin.snoc_last, hn, hang, Real.cos_pi_div_two_sub]
    | cast i =>
      rw [Fin.snoc_castSucc, Fin.snoc_castSucc, hn, hang, Real.sin_pi_div_two_sub,
        PiLp.smul_apply, smul_eq_mul, div_mul_eq_mul_div, mul_left_comm,
        mul_div_cancel_left₀ _ hr.ne']
  set q := y'.collar.toFun a with hq
  have hmap : ((c.data.2.map (m.upper q)).1 : EuclideanSpace ℝ (Fin (k + 1))) =
        (faceSphere a.1.1 (a.1.2.2 : ℝ) : EuclideanSpace ℝ (Fin (k + 1))) ∧
      (c.data.2.map (m.upper q)).2 = torusMk a.1.2.1 := by
    have h1 := m.map_upper q
    rw [hq, y'.collar.map_toFun] at h1
    exact ⟨h1.1.trans hhemi, h1.2⟩
  have hband : faceSphere a.1.1 (a.1.2.2 : ℝ) ∈ equatorBand k :=
    lt_of_le_of_lt hface (sin_face_lt.2.1.trans sin_face_lt.2.2)
  have hrange : m.upper q ∈ range c.data.2.collar.toFun := by
    rw [c.data.2.collar.range_toFun]
    exact ⟨_, hband, 1, ⟨by norm_num, le_rfl⟩, hmap.1.trans (one_smul _ _).symm⟩
  obtain ⟨a', ha'⟩ := hrange
  have hm' := c.data.2.collar.map_toFun a'
  rw [ha'] at hm'
  have hsphere : (1 - (a'.1.2.2 : ℝ) / 2) • (a'.1.1 : EuclideanSpace ℝ (Fin (k + 1))) =
      (faceSphere a.1.1 (a.1.2.2 : ℝ) : EuclideanSpace ℝ (Fin (k + 1))) := by
    rw [← hmap.1, hm']
    rfl
  have htorus : torusMk a'.1.2.1 = torusMk a.1.2.1 := by
    rw [← hmap.2, hm']
    rfl
  have hr' : (0 : ℝ) < 1 - (a'.1.2.2 : ℝ) / 2 := by
    have h1 : (a'.1.2.2 : ℝ) ≤ 1 := a'.1.2.2.2.2
    linarith
  have hs' : (a'.1.2.2 : ℝ) = 0 := by
    have h1 := congrArg norm hsphere
    rw [norm_smul, Real.norm_of_nonneg hr'.le,
      mem_sphere_zero_iff_norm.1 a'.1.1.2, mem_sphere_zero_iff_norm.1
        (faceSphere a.1.1 (a.1.2.2 : ℝ)).2, mul_one] at h1
    linarith
  have hu' : a'.1.1 = faceSphere a.1.1 (a.1.2.2 : ℝ) := by
    rw [hs', zero_div, sub_zero, one_smul] at hsphere
    exact Subtype.ext hsphere
  refine hκe q a' b τ ha'.symm hs' (hu' ▸ hface) ?_ ?_ ?_ hτ
  · rw [hb, hu']
    rfl
  · rw [hb, htorus]
    rfl
  · rw [hb]
    rfl

end Novikov.WallSurgery.Tori
