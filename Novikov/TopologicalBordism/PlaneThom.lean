module

public import Novikov.TopologicalBordism.TautologicalOrientation
public import Novikov.TopologicalBordism.Thom.Suspension
public import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

@[expose] public section

noncomputable section

open Set Topology Matrix Function Metric
open OpenPartialHomeomorph (univUnitBall)

namespace Novikov

open MicrobundleThomSpace

variable {q e p : ℕ} (hq : q = e + p) (Y : Type) [TopologicalSpace Y]

def planeExpand (v : EuclideanSpace ℝ (Fin q)) : EuclideanSpace ℝ (Fin q) :=
  (univUnitBall : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin q)) _).symm v

def planeShrink (v : EuclideanSpace ℝ (Fin q)) : EuclideanSpace ℝ (Fin q) := univUnitBall v

theorem planeExpand_eq (v : EuclideanSpace ℝ (Fin q)) :
    planeExpand v = (√(1 - ‖v‖ ^ 2))⁻¹ • v := rfl

theorem planeShrink_eq (v : EuclideanSpace ℝ (Fin q)) :
    planeShrink v = (√(1 + ‖v‖ ^ 2))⁻¹ • v := rfl

theorem norm_planeShrink_lt (v : EuclideanSpace ℝ (Fin q)) : ‖planeShrink v‖ < 1 :=
  mem_ball_zero_iff.mp ((univUnitBall (E := EuclideanSpace ℝ (Fin q))).map_source (mem_univ v))

theorem planeExpand_planeShrink (v : EuclideanSpace ℝ (Fin q)) : planeExpand (planeShrink v) = v :=
  (univUnitBall (E := EuclideanSpace ℝ (Fin q))).left_inv (mem_univ v)

theorem planeShrink_planeExpand {v : EuclideanSpace ℝ (Fin q)} (hv : ‖v‖ < 1) :
    planeShrink (planeExpand v) = v :=
  (univUnitBall (E := EuclideanSpace ℝ (Fin q))).right_inv (mem_ball_zero_iff.mpr hv)

theorem continuous_planeShrink : Continuous (planeShrink (q := q)) := by
  have h := (univUnitBall (E := EuclideanSpace ℝ (Fin q))).continuousOn
  exact continuousOn_univ.mp h

theorem continuousOn_planeExpand : ContinuousOn (planeExpand (q := q)) (ball 0 1) :=
  (univUnitBall (E := EuclideanSpace ℝ (Fin q))).continuousOn_symm

theorem norm_planeExpand {v : EuclideanSpace ℝ (Fin q)} (hv : ‖v‖ < 1) :
    ‖planeExpand v‖ ^ 2 * (1 - ‖v‖ ^ 2) = ‖v‖ ^ 2 := by
  have h : 0 < 1 - ‖v‖ ^ 2 := by nlinarith [norm_nonneg v]
  rw [planeExpand_eq, norm_smul, norm_inv, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
    inv_pow, Real.sq_sqrt h.le, mul_comm (1 - ‖v‖ ^ 2)⁻¹, mul_assoc, inv_mul_cancel₀ h.ne',
    mul_one]

abbrev planeBundle : TopologicalMicrobundle (OrientedPlane q e × Y) (TautologicalTotal q e × Y)
    (Fin e → ℝ) :=
  (tautologicalMicrobundle (e := e) hq).prodSpace Y

theorem projection_planeExpand (A : Frame q e) (w : EuclideanSpace ℝ (Fin e)) :
    OrientedPlane.projection (Quotient.mk (frameSetoid q e) A) (planeExpand (frameMap A.1 w)) =
      planeExpand (frameMap A.1 w) := by
  rw [planeExpand_eq, map_smul, projection_mk_frameMap]

def planeThomValue (A : Frame q e) (w : EuclideanSpace ℝ (Fin e)) : TautologicalTotal q e :=
  ⟨(Quotient.mk (frameSetoid q e) A, planeExpand (frameMap A.1 w)), projection_planeExpand A w⟩

open Classical in
def planeThomPoint (A : Frame q e) (w : EuclideanSpace ℝ (Fin e)) (y : Y) :
    MicrobundleThomSpace (planeBundle (e := e) hq Y) :=
  if ‖w‖ < 1 then of (planeBundle hq Y) (planeThomValue A w, y)
  else infinity (planeBundle hq Y)

def planeThomRep : ThomRep q e Y → MicrobundleThomSpace (planeBundle (e := e) hq Y)
  | .inl z => planeThomPoint hq Y ⟨z.1.1.1, z.1.2.1⟩ z.1.1.2 z.2
  | .inr _ => infinity (planeBundle hq Y)

theorem planeThomRep_congr (a b : ThomRep q e Y) (h : (thomSetoid q e Y).r a b) :
    planeThomRep hq Y a = planeThomRep hq Y b := by
  rcases h with h | h
  · have key (c : ThomRep q e Y) (hc : c.IsBase) :
        planeThomRep hq Y c = infinity (planeBundle hq Y) := by
      rcases c with z | u
      · exact ite_eq_right (not_lt.mpr (le_of_eq (show ‖z.1.1.2‖ = 1 from hc).symm))
      · rfl
    rw [key a h.1, key b h.2]
  · rcases a with z | u <;> rcases b with z' | u'
    · obtain ⟨⟨g, hg, hA⟩, hv, hy⟩ := h
      have hn : ‖z'.1.1.2‖ = ‖z.1.1.2‖ := by
        rw [← norm_frameMap z'.1.2.1 z'.1.1.2, ← norm_frameMap z.1.2.1 z.1.1.2, hv]
      have hP : Quotient.mk (frameSetoid q e) (⟨z'.1.1.1, z'.1.2.1⟩ : Frame q e) =
          Quotient.mk (frameSetoid q e) ⟨z.1.1.1, z.1.2.1⟩ :=
        (Quotient.sound (s := frameSetoid q e)
          (show (⟨z.1.1.1, z.1.2.1⟩ : Frame q e) ≈ ⟨z'.1.1.1, z'.1.2.1⟩ from ⟨g, hg, hA⟩)).symm
      have hval : planeThomValue ⟨z'.1.1.1, z'.1.2.1⟩ z'.1.1.2 =
          planeThomValue ⟨z.1.1.1, z.1.2.1⟩ z.1.1.2 :=
        Subtype.ext (Prod.ext hP (congrArg planeExpand hv))
      change planeThomPoint hq Y _ _ _ = planeThomPoint hq Y _ _ _
      unfold planeThomPoint
      rw [hn, hval, hy]
    · exact h.elim
    · exact h.elim
    · rfl

def planeThomMap : ThomSpace q e Y → MicrobundleThomSpace (planeBundle (e := e) hq Y) :=
  Quotient.lift (planeThomRep hq Y) (planeThomRep_congr hq Y)

def planeThomInverse : MicrobundleThomSpace (planeBundle (e := e) hq Y) → ThomSpace q e Y :=
  fun z => Option.elim z ThomSpace.base fun w =>
    ThomSpace.point w.1.1.1 (planeShrink w.1.1.2) w.2

theorem planeThomInverse_of (w : TautologicalTotal q e × Y) :
    planeThomInverse hq Y (of (planeBundle hq Y) w) =
      ThomSpace.point w.1.1.1 (planeShrink w.1.1.2) w.2 := rfl

theorem planeThomInverse_map (t : ThomSpace q e Y) :
    planeThomInverse hq Y (planeThomMap hq Y t) = t := by
  obtain ⟨a, rfl⟩ := Quotient.exists_rep t
  change planeThomInverse hq Y (planeThomRep hq Y a) = ThomSpace.mk a
  rcases a with z | u
  · change planeThomInverse hq Y (planeThomPoint hq Y _ _ _) = _
    unfold planeThomPoint
    split
    · next h =>
      let A : Frame q e := ⟨z.1.1.1, z.1.2.1⟩
      have hn : ‖frameMap A.1 z.1.1.2‖ < 1 := by rwa [norm_frameMap A.2]
      rw [planeThomInverse_of]
      change ThomSpace.point (Quotient.mk (frameSetoid q e) A)
        (planeShrink (planeExpand (frameMap A.1 z.1.1.2))) z.2 = _
      rw [planeShrink_planeExpand hn]
      change ThomSpace.mk (ThomSpace.pointRep A (frameMap A.1 z.1.1.2) z.2) = _
      have hw : frameMap A.1ᵀ (frameMap A.1 z.1.1.2) = z.1.1.2 := by
        change (frameMap A.1ᵀ).comp (frameMap A.1) z.1.1.2 = z.1.1.2
        rw [← frameMap_mul, A.2, frameMap_one]
        rfl
      refine congrArg (fun c => ThomSpace.mk (.inl c)) (Prod.ext (Subtype.ext (Prod.ext rfl ?_))
        rfl)
      change clampToBall (frameMap A.1ᵀ (frameMap A.1 z.1.1.2)) = z.1.1.2
      rw [hw, clampToBall_of_le h.le]
    · next h =>
      exact (ThomSpace.mk_eq_base (a := Sum.inl z) (le_antisymm z.1.2.2 (not_lt.mp h))).symm
  · rfl

theorem planeThomMap_inverse (z : MicrobundleThomSpace (planeBundle (e := e) hq Y)) :
    planeThomMap hq Y (planeThomInverse hq Y z) = z := by
  obtain - | ⟨⟨⟨P, v⟩, hv⟩, y⟩ := z
  · rfl
  obtain ⟨A, rfl⟩ := Quotient.exists_rep P
  let s := planeShrink v
  have hs : frameProjection A.1 s = s := by
    have hv' : frameProjection A.1 v = v := hv
    change frameProjection A.1 (planeShrink v) = planeShrink v
    rw [planeShrink_eq, map_smul, hv']
  have hn : ‖s‖ < 1 := norm_planeShrink_lt v
  obtain ⟨hc, hw⟩ := ThomSpace.norm_clampToBall_frameMap hs hn.le
  change planeThomPoint hq Y ⟨A.1, A.2⟩ (clampToBall (frameMap A.1ᵀ s)) y = _
  unfold planeThomPoint
  rw [hc, ite_eq_left (hw.trans_lt hn)]
  refine congrArg (fun c => of (planeBundle hq Y) (c, y)) (Subtype.ext (Prod.ext rfl ?_))
  change planeExpand (frameMap A.1 (frameMap A.1ᵀ s)) = v
  have h : frameMap A.1 (frameMap A.1ᵀ s) = s := hs
  rw [h]
  exact planeExpand_planeShrink v

variable [CompactSpace Y] [T2Space Y]

omit [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] in
theorem isCompact_thomFrame : CompactSpace (ThomFrame q e) := by
  have : CompactSpace (Frame q e) := Serre.compactSpace_frame q e
  let f : Frame q e × closedBall (0 : EuclideanSpace ℝ (Fin e)) 1 → ThomFrame q e :=
    fun z => ⟨(z.1.1, z.2.1), z.1.2, mem_closedBall_zero_iff.mp z.2.2⟩
  have hf : Continuous f :=
    ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd)).subtype_mk _
  have : CompactSpace (closedBall (0 : EuclideanSpace ℝ (Fin e)) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have hs : Surjective f := fun z =>
    ⟨(⟨z.1.1, z.2.1⟩, ⟨z.1.2, mem_closedBall_zero_iff.mpr z.2.2⟩), rfl⟩
  exact hs.compactSpace hf

omit [T2Space Y] in
theorem continuous_planeThomMap : Continuous (planeThomMap (e := e) hq Y) := by
  have hm : Continuous (planeThomRep (e := e) hq Y) := by
    refine continuous_sum_dom.mpr ⟨continuous_iff_continuousAt.mpr fun z => ?_, continuous_const⟩
    let n : ThomFrame q e × Y → ℝ := fun z => ‖z.1.1.2‖
    have hnc : Continuous n :=
      ((continuous_snd.comp continuous_subtype_val).comp continuous_fst).norm
    rcases lt_or_ge (n z) 1 with h | h
    · let S : Set (ThomFrame q e × Y) := {z | n z < 1}
      have hS : IsOpen S := isOpen_lt hnc continuous_const
      have hfm : Continuous fun z : ThomFrame q e × Y => frameMap z.1.1.1 z.1.1.2 :=
        (continuous_frameMap.comp ((continuous_fst.comp continuous_subtype_val).comp
          continuous_fst)).clm_apply ((continuous_snd.comp continuous_subtype_val).comp
            continuous_fst)
      have hex : Continuous fun z : S => planeExpand (frameMap z.1.1.1.1 z.1.1.1.2) := by
        refine continuousOn_planeExpand.comp_continuous (hfm.comp continuous_subtype_val)
          fun z => mem_ball_zero_iff.mpr ?_
        rw [norm_frameMap z.1.1.2.1]
        exact z.2
      have hc : Continuous fun z : S =>
          of (planeBundle (e := e) hq Y)
            (planeThomValue ⟨z.1.1.1.1, z.1.1.2.1⟩ z.1.1.1.2, z.1.2) := by
        refine (isOpenEmbedding_of _).continuous.comp (Continuous.prodMk
          (Continuous.subtype_mk (Continuous.prodMk ?_ hex) _)
          (continuous_snd.comp continuous_subtype_val))
        exact continuous_quotient_mk'.comp ((((continuous_fst.comp continuous_subtype_val).comp
          continuous_fst).comp continuous_subtype_val).subtype_mk _)
      have hon : ContinuousOn (planeThomRep (e := e) hq Y ∘ Sum.inl) S := by
        refine continuousOn_iff_continuous_domRestrict.mpr (hc.congr fun z => ?_)
        exact (ite_eq_left (show ‖z.1.1.1.2‖ < 1 from z.2)).symm
      exact hon.continuousAt (hS.mem_nhds h)
    · have hz : planeThomRep (e := e) hq Y (.inl z) = infinity (planeBundle hq Y) :=
        ite_eq_right (not_lt.mpr h)
      refine tendsto_nhds.mpr fun U hU hzU => ?_
      change planeThomRep hq Y (.inl z) ∈ U at hzU
      rw [hz] at hzU
      let D : Set (TautologicalTotal q e × Y) := (of (planeBundle hq Y) ⁻¹' U)ᶜ
      have : CompactSpace (Frame q e) := Serre.compactSpace_frame q e
      have : CompactSpace (OrientedPlane q e) := Quotient.compactSpace
      have hD : IsCompact D := by
        have h1 := ((hU.2 hzU).isCompact_preimage isCompact_univ).image continuous_subtype_val
        rwa [preimage_univ, image_univ, Subtype.range_coe] at h1
      obtain ⟨R, hR⟩ := (hD.image (show Continuous fun w : TautologicalTotal q e × Y => ‖w.1.1.2‖
        from ((continuous_snd.comp continuous_subtype_val).comp
          continuous_fst).norm)).bddAbove
      let R' := max R 0
      have hO : IsOpen {z : ThomFrame q e × Y | R' ^ 2 < n z ^ 2 * (1 + R' ^ 2)} :=
        isOpen_lt continuous_const ((hnc.pow 2).mul continuous_const)
      have hn1 : n z = 1 := le_antisymm z.1.2.2 h
      refine Filter.mem_of_superset (hO.mem_nhds ?_) fun w hw => ?_
      · change R' ^ 2 < n z ^ 2 * (1 + R' ^ 2)
        rw [hn1]
        linarith
      change planeThomPoint hq Y ⟨w.1.1.1, w.1.2.1⟩ w.1.1.2 w.2 ∈ U
      unfold planeThomPoint
      split
      · next hlt =>
        by_contra hc
        have hmem : (planeThomValue ⟨w.1.1.1, w.1.2.1⟩ w.1.1.2, w.2) ∈ D := hc
        have h1 : ‖planeExpand (frameMap w.1.1.1 w.1.1.2)‖ ≤ R' :=
          (hR (mem_image_of_mem _ hmem)).trans (le_max_left _ _)
        have h2 : ‖frameMap w.1.1.1 w.1.1.2‖ = n w := norm_frameMap w.1.2.1 _
        have h3 := norm_planeExpand (v := frameMap w.1.1.1 w.1.1.2) (h2.trans_lt hlt)
        rw [h2] at h3
        have h4 : ‖planeExpand (frameMap w.1.1.1 w.1.1.2)‖ ^ 2 ≤ R' ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h1 2
        have h5 : 0 ≤ 1 - n w ^ 2 := by
          have : 0 ≤ n w := norm_nonneg _
          have : n w < 1 := hlt
          nlinarith
        have h6 := mul_le_mul_of_nonneg_right h4 h5
        rw [h3] at h6
        change R' ^ 2 < n w ^ 2 * (1 + R' ^ 2) at hw
        nlinarith
      · exact hzU
  exact continuous_quot_lift _ hm

theorem continuous_planeThomInverse : Continuous (planeThomInverse (e := e) hq Y) := by
  have : CompactSpace (ThomFrame q e) := isCompact_thomFrame
  have : CompactSpace (ThomSpace q e Y) := Quotient.compactSpace
  have : CompactSpace (Frame q e) := Serre.compactSpace_frame q e
  have : CompactSpace (OrientedPlane q e) := Quotient.compactSpace
  have hof : Continuous fun w : TautologicalTotal q e × Y =>
      planeThomInverse hq Y (of (planeBundle hq Y) w) := by
    have hv : Continuous fun w : TautologicalTotal q e × Y => w.1.1 :=
      continuous_subtype_val.comp continuous_fst
    exact ThomSpace.continuous_point (continuous_fst.comp hv)
      (continuous_planeShrink.comp (continuous_snd.comp hv)) continuous_snd
  refine continuous_def.mpr fun W hW => ⟨hW.preimage hof, fun hbase => ?_⟩
  change ThomSpace.base ∈ W at hbase
  let K : Set (MicrobundleThomSpace (planeBundle (e := e) hq Y)) := planeThomMap hq Y '' Wᶜ
  have hK : IsCompact K := hW.isClosed_compl.isCompact.image (continuous_planeThomMap hq Y)
  have hsub : K ⊆ range (of (planeBundle (e := e) hq Y)) := by
    rintro _ ⟨t, ht, rfl⟩
    cases h : planeThomMap (e := e) hq Y t with
    | none =>
      refine (ht ?_).elim
      have e1 : t = ThomSpace.base := by
        rw [← planeThomInverse_map hq Y t, h]
        rfl
      exact e1 ▸ hbase
    | some w => exact ⟨w, rfl⟩
  have e1 : (of (planeBundle (e := e) hq Y) ⁻¹' (planeThomInverse hq Y ⁻¹' W))ᶜ =
      of (planeBundle hq Y) ⁻¹' K := by
    ext w
    constructor
    · intro hw
      exact ⟨_, hw, planeThomMap_inverse hq Y _⟩
    · rintro ⟨t, ht, h⟩ hw
      refine ht ?_
      rw [← planeThomInverse_map hq Y t, h]
      exact hw
  have hc : IsCompact (of (planeBundle (e := e) hq Y) ⁻¹' K) := by
    refine (isOpenEmbedding_of (planeBundle (e := e) hq Y)).isEmbedding.isCompact_iff.mpr ?_
    rwa [image_preimage_eq_of_subset hsub]
  unfold ProperOver
  rw [e1]
  have : CompactSpace (of (planeBundle (e := e) hq Y) ⁻¹' K) := isCompact_iff_compactSpace.mp hc
  exact (continuous_restrict_projection (planeBundle hq Y) _).isProperMap

def planeThomHomeomorph : ThomSpace q e Y ≃ₜ MicrobundleThomSpace (planeBundle (e := e) hq Y) where
  toFun := planeThomMap hq Y
  invFun := planeThomInverse hq Y
  left_inv := planeThomInverse_map hq Y
  right_inv := planeThomMap_inverse hq Y
  continuous_toFun := continuous_planeThomMap hq Y
  continuous_invFun := continuous_planeThomInverse hq Y

theorem projection_planeExpand_of (P : OrientedPlane q e) {v : EuclideanSpace ℝ (Fin q)}
    (hv : P.projection v = v) : P.projection (planeExpand v) = planeExpand v := by
  rw [planeExpand_eq, map_smul, hv]

theorem planeThomHomeomorph_point (P : OrientedPlane q e) (v : EuclideanSpace ℝ (Fin q))
    (hv : P.projection v = v) (hn : ‖v‖ < 1) (y : Y) :
    planeThomHomeomorph hq Y (ThomSpace.point P v y) =
      of (planeBundle hq Y) (⟨(P, planeExpand v), projection_planeExpand_of P hv⟩, y) := by
  refine (planeThomHomeomorph (e := e) hq Y).symm.injective ?_
  rw [Homeomorph.symm_apply_apply]
  change _ = ThomSpace.point P (planeShrink (planeExpand v)) y
  rw [planeShrink_planeExpand hn]

theorem height_of_planeThomHomeomorph_mem_zeroSection (t : ThomSpace q e Y)
    (h : planeThomHomeomorph (e := e) hq Y t ∈ zeroSection (planeBundle hq Y)) :
    ThomSpace.height t = 0 := by
  obtain ⟨⟨P, y⟩, h⟩ := h
  have e1 : t = ThomSpace.point P (planeShrink 0) y := by
    rw [← (planeThomHomeomorph (e := e) hq Y).symm_apply_apply t, ← h]
    rfl
  have e2 : planeShrink (0 : EuclideanSpace ℝ (Fin q)) = 0 := by
    rw [planeShrink_eq, smul_zero]
  rw [e1, e2, (ThomSpace.exists_point (g := P) (v := 0) (map_zero _)
    (by rw [norm_zero]; exact zero_le_one) y).1, norm_zero]

end Novikov
