module

public import Novikov.WallSurgery.Tori.Normal.Double
public import Novikov.WallSurgery.Tori.CobordismNormal
public import Mathlib.Topology.Maps.Proper.Basic

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace Filter
open scoped Manifold ContDiff unitInterval NNReal

namespace Novikov.WallSurgery.Tori

open SmoothCobordism (HandleSphere)
open _root_.Novikov.WallSurgery.Normal (Glued glueInl glueInr continuous_glueInl
  continuous_glueInr glueInl_eq_glueInr range_glueInl_union_range_glueInr t2Space_glued
  secondCountableTopology_glued compactSpace_glued exists_isManifold_glued)

variable {k n : ℕ} (y : StructureRep k n)

abbrev Double := Glued (isPartialMatching_matched y)

instance : T2Space (Double y) :=
  t2Space_glued _ (isSmoothMatching_matched y).isOpenMatching (isSmoothMatching_matched y).isClosed

instance : SecondCountableTopology (CoreInterior y) :=
  inferInstanceAs (SecondCountableTopology
    (SmoothCobordism.Slide.ManifoldInterior (manifoldModel (k + n)) y.manifold))

instance : SecondCountableTopology (Double y) :=
  secondCountableTopology_glued _ (isSmoothMatching_matched y).isOpenMatching

def Double.core (a : CoreInterior y) : Double y := glueInl (isPartialMatching_matched y) a

def Double.outer (b : outerSet k n) : Double y := glueInr (isPartialMatching_matched y) b

theorem Double.core_eq_outer (a : CoreInterior y) (b : outerSet k n) (h : Matched y a b) :
    Double.core y a = Double.outer y b :=
  (glueInl_eq_glueInr (isPartialMatching_matched y)).2 h

def Double.map : C(Double y, SphereProduct k n) :=
  ⟨Quotient.lift (Sum.elim (fun a => doubleMap (y.map a.val)) Subtype.val) fun p q h => by
    rcases p with a | b <;> rcases q with a' | b'
    · have e : a = a' := h
      rw [e]
    · exact Eq.symm h
    · exact h
    · have e : b = b' := h
      rw [e], by
    refine Continuous.quotient_lift (Continuous.sumElim ?_ continuous_subtype_val) _
    exact continuous_doubleMap.comp (y.map.continuous.comp
      SmoothCobordism.Slide.ManifoldInterior.continuous_val)⟩

theorem Double.map_core (a : CoreInterior y) :
    Double.map y (Double.core y a) = doubleMap (y.map a.val) := rfl

theorem Double.map_outer (b : outerSet k n) : Double.map y (Double.outer y b) = b.1 := rfl

open Classical in
def Double.point (x : y.manifold) : Double y :=
  if h : 7 / 8 < ‖discVec y x‖ then
    Double.outer y ⟨doubleMap (y.map x), (doubleMap_mem_outer (y.map x)).2 h⟩
  else Double.core y (SmoothCobordism.Slide.ManifoldInterior.mk x
    (mem_interior_of_norm_lt y (by linarith [not_lt.mp h])))

theorem Double.point_of_lt (x : y.manifold) (h : 7 / 8 < ‖discVec y x‖) :
    Double.point y x =
      Double.outer y ⟨doubleMap (y.map x), (doubleMap_mem_outer (y.map x)).2 h⟩ :=
  dite_eq_left h

theorem Double.point_of_interior (x : y.manifold)
    (hx : x ∈ (manifoldModel (k + n)).interior y.manifold) :
    Double.point y x = Double.core y (SmoothCobordism.Slide.ManifoldInterior.mk x hx) := by
  by_cases h : 7 / 8 < ‖discVec y x‖
  · rw [Double.point_of_lt y x h]
    exact (Double.core_eq_outer y (SmoothCobordism.Slide.ManifoldInterior.mk x hx)
      ⟨doubleMap (y.map x), (doubleMap_mem_outer (y.map x)).2 h⟩ rfl).symm
  · exact dite_eq_right h

theorem Double.continuous_point : Continuous (Double.point y) := by
  set U : Set y.manifold := {x | 7 / 8 < ‖discVec y x‖} with hU
  set V : Set y.manifold := (manifoldModel (k + n)).interior y.manifold with hV
  have Uo : IsOpen U := isOpen_lt continuous_const (continuous_discVec y).norm
  have Vo : IsOpen V := by
    rw [hV, ← SmoothCobordism.Slide.ManifoldInterior.range_val]
    exact SmoothCobordism.Slide.ManifoldInterior.isOpenEmbedding_val.isOpen_range
  have onU : ContinuousOn (Double.point y) U := by
    rw [continuousOn_iff_continuous_domRestrict]
    have e : U.domRestrict (Double.point y) = fun x : U => Double.outer y
        ⟨doubleMap (y.map x.1), (doubleMap_mem_outer (y.map x.1)).2 x.2⟩ :=
      funext fun x => Double.point_of_lt y x.1 x.2
    rw [e]
    exact (continuous_glueInr _).comp ((continuous_doubleMap.comp
      (y.map.continuous.comp continuous_subtype_val)).subtype_mk _)
  have onV : ContinuousOn (Double.point y) V := by
    rw [continuousOn_iff_continuous_domRestrict]
    have e : V.domRestrict (Double.point y) = fun x : V =>
        Double.core y (SmoothCobordism.Slide.ManifoldInterior.mk x.1 x.2) :=
      funext fun x => Double.point_of_interior y x.1 x.2
    rw [e]
    refine (continuous_glueInl _).comp ?_
    exact SmoothCobordism.Slide.ManifoldInterior.isOpenEmbedding_val.isInducing.continuous_iff.2
      continuous_subtype_val
  refine continuous_iff_continuousAt.2 fun x => ?_
  by_cases h : x ∈ U
  · exact onU.continuousAt (Uo.mem_nhds h)
  refine onV.continuousAt (Vo.mem_nhds (mem_interior_of_norm_lt y ?_))
  have := not_lt.mp (show ¬7 / 8 < ‖discVec y x‖ from h)
  linarith

theorem Double.map_point (x : y.manifold) :
    Double.map y (Double.point y x) = doubleMap (y.map x) := by
  by_cases h : 7 / 8 < ‖discVec y x‖
  · rw [Double.point_of_lt y x h, Double.map_outer]
  · rw [Double.point_of_interior y x
      (mem_interior_of_norm_lt y (by linarith [not_lt.mp h])), Double.map_core]
    rfl

theorem exists_core_eq {b : SphereProduct k n} (hb : b ∈ outerSet k n)
    (up : 0 < (b.2 : EuclideanSpace ℝ (Fin (k+1))) (Fin.last k)) :
    ∃ x : y.manifold, doubleMap (y.map x) = b := by
  set v := stereoCoord false (b.2 : EuclideanSpace ℝ (Fin (k+1))) with hv
  have pole : 1 + poleSign false * (b.2 : EuclideanSpace ℝ (Fin (k+1))) (Fin.last k) ≠ 0 := by
    change 1 + 1 * _ ≠ 0
    rw [one_mul]
    exact (by linarith : (0 : ℝ) < 1 + _).ne'
  have back : stereoSphere false v = (b.2 : EuclideanSpace ℝ (Fin (k+1))) :=
    stereoSphere_stereoCoord false (mem_sphere_zero_iff_norm.1 b.2.2) pole
  have v1 : ‖v‖ ≤ 1 := by
    have e := stereoUp_last v
    have e' : stereoUp v (Fin.last k) = (b.2 : EuclideanSpace ℝ (Fin (k+1))) (Fin.last k) :=
      congrArg (fun z : EuclideanSpace ℝ (Fin (k+1)) => z (Fin.last k)) back
    rw [e'] at e
    have d : (0 : ℝ) < 1 + ‖v‖ ^ 2 := by positivity
    rw [e] at up
    have := (div_pos_iff_of_pos_right d).1 up
    nlinarith [norm_nonneg v]
  set p : Target k n := (⟨v, mem_closedBall_zero_iff.2 v1⟩, b.1) with hp
  have pb : doubleMap p = b := Prod.ext rfl (Subtype.ext back)
  have big : 7 / 8 < ‖v‖ := (doubleMap_mem_outer p).1 (pb.symm ▸ hb)
  obtain ⟨c, hc⟩ := exists_collarPoint_eq (z := p) (by
    change 1 / 2 < ‖v‖
    linarith)
  refine ⟨y.collar.toFun c, ?_⟩
  rw [y.collar.map_toFun, hc, pb]

instance : CompactSpace (Double y) := by
  set K : Set (CoreInterior y) := {a | ‖discVec y a.val‖ ≤ 15 / 16} with hK
  set c : ℝ := (1 - (29 / 32) ^ 2) / (1 + (29 / 32) ^ 2) with hc
  set L : Set (outerSet k n) :=
    {b | (b.1.2 : EuclideanSpace ℝ (Fin (k+1))) (Fin.last k) ≤ c} with hL
  have Kc : IsCompact K := by
    have e : SmoothCobordism.Slide.ManifoldInterior.val '' K =
        {x : y.manifold | ‖discVec y x‖ ≤ 15 / 16} := by
      ext x
      constructor
      · rintro ⟨a, ha, rfl⟩
        exact ha
      · intro hx
        have m := mem_interior_of_norm_lt y (x := x)
          (lt_of_le_of_lt (show ‖discVec y x‖ ≤ 15 / 16 from hx) (by norm_num))
        exact ⟨SmoothCobordism.Slide.ManifoldInterior.mk x m, hx, rfl⟩
    refine SmoothCobordism.Slide.ManifoldInterior.isOpenEmbedding_val.isInducing.isCompact_iff.2
      ?_
    rw [e]
    exact (isClosed_le (continuous_discVec y).norm continuous_const).isCompact
  have Lc : IsCompact L := by
    refine IsEmbedding.subtypeVal.isCompact_iff.2 ?_
    have e : Subtype.val '' L = {z : SphereProduct k n |
        (z.2 : EuclideanSpace ℝ (Fin (k+1))) (Fin.last k) ≤ c} := by
      ext z
      constructor
      · rintro ⟨b, hb, rfl⟩
        exact hb
      · intro hz
        have m : z ∈ outerSet k n :=
          lt_of_le_of_lt (show (z.2 : EuclideanSpace ℝ (Fin (k+1))) (Fin.last k) ≤ c from hz)
            (by rw [hc]; norm_num)
        exact ⟨⟨z, m⟩, hz, rfl⟩
    rw [e]
    exact (isClosed_le ((PiLp.continuous_apply 2 _ (Fin.last k)).comp
      (continuous_subtype_val.comp continuous_snd)) continuous_const).isCompact
  refine compactSpace_glued _ Kc Lc fun z _ => ?_
  obtain ⟨p, rfl⟩ : ∃ p : CoreInterior y ⊕ outerSet k n, Quotient.mk _ p = z :=
    Quotient.exists_rep z
  rcases p with a | b
  · by_cases h : ‖discVec y a.val‖ ≤ 15 / 16
    · exact Or.inl ⟨a, h, rfl⟩
    have big : 7 / 8 < ‖discVec y a.val‖ := by linarith [not_le.mp h]
    set b : outerSet k n :=
      ⟨doubleMap (y.map a.val), (doubleMap_mem_outer (y.map a.val)).2 big⟩ with hb
    refine Or.inr ⟨b, ?_, (Double.core_eq_outer y a b rfl).symm⟩
    change ((doubleMap (y.map a.val)).2 : EuclideanSpace ℝ (Fin (k+1))) (Fin.last k) ≤ c
    rw [doubleMap_last]
    refine le_of_lt ((last_lt_iff _ _ (norm_nonneg _) (by norm_num)).2 ?_)
    change 29 / 32 < ‖discVec y a.val‖
    linarith [not_le.mp h]
  · by_cases h : (b.1.2 : EuclideanSpace ℝ (Fin (k+1))) (Fin.last k) ≤ c
    · exact Or.inr ⟨b, h, rfl⟩
    have cpos : 0 < c := by
      rw [hc]
      norm_num
    obtain ⟨x, hx⟩ := exists_core_eq y b.2 (cpos.trans (not_le.mp h))
    have small : ‖discVec y x‖ < 29 / 32 := by
      have l : c < ((doubleMap (y.map x)).2 : EuclideanSpace ℝ (Fin (k+1))) (Fin.last k) := by
        rw [hx]
        exact not_le.mp h
      rw [doubleMap_last] at l
      exact (last_lt_iff _ _ (by norm_num) (norm_nonneg _)).1 l
    have m := mem_interior_of_norm_lt y (x := x) (small.trans (by norm_num))
    refine Or.inl ⟨SmoothCobordism.Slide.ManifoldInterior.mk x m,
      show ‖discVec y x‖ ≤ 15 / 16 from le_of_lt (small.trans (by norm_num)), ?_⟩
    exact Double.core_eq_outer y _ b hx.symm

end Novikov.WallSurgery.Tori
