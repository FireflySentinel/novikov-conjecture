module

public import Novikov.WallSurgery.Tori.CobordismOfEquivBij
public import Novikov.WallSurgery.Tori.CobordismOfEquivCollarFrame
public import Novikov.WallSurgery.Tori.CobordismOfEquivEnds
public import Novikov.WallSurgery.Tori.CobordismOfEquivHomotopy

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Tori

open SmoothCobordism (CompactManifold)

variable {k n : ℕ} (y : StructureRep k n)

theorem faceIncl_neg_one_mem (x : y.manifold) :
    faceIncl y (-1) neg_one_sq x ∈ faceBottom y := by
  change -1 * faceRootFn y x = -Real.sqrt (faceHeight y (faceShift y x))
  rw [← faceRootFn_sq, Real.sqrt_sq (faceRootFn_nonneg y x), neg_one_mul]

theorem faceIncl_one_mem (x : y.manifold) : faceIncl y 1 (one_pow 2) x ∈ faceTop y := by
  change 1 * faceRootFn y x = Real.sqrt (faceHeight y (faceShift y x))
  rw [← faceRootFn_sq, Real.sqrt_sq (faceRootFn_nonneg y x), one_mul]

theorem faceBase_faceIncl (ε : ℝ) (hε : ε ^ 2 = 1) (x : y.manifold) :
    faceBase y (faceIncl y ε hε x) = x :=
  (faceShiftHomeo y).symm_apply_apply x

theorem eq_faceIncl_of_mem_top {p : FaceProduct y} (h : p ∈ faceTop y) :
    faceIncl y 1 (one_pow 2) (faceBase y p) = p := by
  refine FaceProduct.injective_val y (Prod.ext (faceShift_faceBase y p) ?_)
  change 1 * faceRootFn y (faceBase y p) = (p.val y).2
  have h1 : faceRootFn y (faceBase y p) ^ 2 = faceHeight y (p.val y).1 := by
    rw [faceRootFn_sq, faceShift_faceBase]
  rw [one_mul, show (p.val y).2 = Real.sqrt (faceHeight y (p.val y).1) from h, ← h1,
    Real.sqrt_sq (faceRootFn_nonneg y _)]

theorem eq_faceIncl_of_mem_bottom {p : FaceProduct y} (h : p ∈ faceBottom y) :
    faceIncl y (-1) neg_one_sq (faceBase y p) = p := by
  refine FaceProduct.injective_val y (Prod.ext (faceShift_faceBase y p) ?_)
  change -1 * faceRootFn y (faceBase y p) = (p.val y).2
  have h1 : faceRootFn y (faceBase y p) ^ 2 = faceHeight y (p.val y).1 := by
    rw [faceRootFn_sq, faceShift_faceBase]
  rw [neg_one_mul, show (p.val y).2 = -Real.sqrt (faceHeight y (p.val y).1) from h, ← h1,
    Real.sqrt_sq (faceRootFn_nonneg y _)]

theorem hemisphere_last_nonneg {v : EuclideanSpace ℝ (Fin k)} (hv : ‖v‖ ≤ 1) :
    0 ≤ hemisphere v (Fin.last k) := by
  have h : hemisphere v (Fin.last k) = Real.cos (Real.pi / 2 * ‖v‖) := by simp [hemisphere]
  have hp := Real.pi_pos
  have h0 := norm_nonneg v
  rw [h]
  refine Real.cos_nonneg_of_mem_Icc ⟨?_, ?_⟩
  · have := mul_nonneg (div_nonneg hp.le (by norm_num : (0 : ℝ) ≤ 2)) h0
    linarith
  · exact mul_le_of_le_one_right (by linarith) hv

theorem reflectedHemisphere_last (v : EuclideanSpace ℝ (Fin k)) :
    reflectedHemisphere v (Fin.last k) = -hemisphere v (Fin.last k) := by
  simp [hemisphere, reflectedHemisphere]

theorem norm_eq_one_of_hemisphere_last {v : EuclideanSpace ℝ (Fin k)} (hv : ‖v‖ ≤ 1)
    (h : hemisphere v (Fin.last k) = 0) : ‖v‖ = 1 := by
  have h1 : hemisphere v (Fin.last k) = Real.cos (Real.pi / 2 * ‖v‖) := by simp [hemisphere]
  have hp := Real.pi_pos
  have h0 := norm_nonneg v
  rw [h1] at h
  refine le_antisymm hv (not_lt.1 fun h2 => ?_)
  have h3 : 0 < Real.cos (Real.pi / 2 * ‖v‖) := by
    refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩
    · have := mul_nonneg (div_nonneg hp.le (by norm_num : (0 : ℝ) ≤ 2)) h0
      linarith
    · exact mul_lt_of_lt_one_right (by linarith) h2
  exact h3.ne' h

theorem faceDepth_eq_zero_of_norm {x : y.manifold}
    (h : ‖((y.map x).1 : EuclideanSpace ℝ (Fin k))‖ = 1) : faceDepth y x = 0 := by
  rw [faceDepth, h, sub_self, mul_zero, min_eq_right zero_le_one]

theorem sq_eq_of_faceDepth_eq_zero {p : FaceProduct y}
    (h : faceDepth y (faceBase y p) = 0) :
    (p.val y).2 = 0 ∧ faceHeight y (p.val y).1 = 0 := by
  have h1 : faceDepth y (p.val y).1 = 0 := by
    rw [← faceStretch_faceDepth_faceBase, h, faceStretch_zero]
  have h2 : faceHeight y (p.val y).1 = 0 := by
    rw [faceHeight, h1, faceWeight_of_le (by norm_num)]
  refine ⟨?_, h2⟩
  have h3 := p.sq_le y
  rw [h2] at h3
  exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h3 (sq_nonneg _))

variable {y' : StructureRep k n}

theorem Cobordism.exists_homotopyEquiv_of_sEquiv (e : SEquiv y y') :
    ∃ (c : Cobordism y y') (w : ContinuousMap.HomotopyEquiv c.data.2.manifold (Target (k + 1) n)),
      ⇑w.toFun = c.data.2.map := by
  obtain ⟨D⟩ := nonempty_faceHomotopy y e
  obtain ⟨ξ, F₀, hF₀⟩ := exists_stableFraming_of_structure y
  obtain ⟨T, hT, hT1⟩ := exists_faceTransport y D ξ
  let x : NormalRep (faceCoefficient (n := n) (k := k) ξ) :=
    { manifold := { carrier := FaceProduct y }
      map := faceMap y D
      norm_map := norm_faceMap_boundary y D
      collar := faceCollar y D
      stab := 0
      framing := faceStableFraming y D ξ F₀ T hT
      framing_collar := fun a ha v w u => faceFraming_collar y D ξ F₀ hF₀ T hT1 a ha v w u }
  have disc_top : ∀ p ∈ faceTop y, ((x.map p).1 : EuclideanSpace ℝ (Fin (k + 1))) =
      faceUpper y y' D.diffeo p := fun p hp => faceDisc_top y y' D.diffeo D.diffeo_collar hp
  have disc_bottom : ∀ p ∈ faceBottom y, ((x.map p).1 : EuclideanSpace ℝ (Fin (k + 1))) =
      faceLower y p := fun p hp => faceDisc_bottom y y' D.diffeo D.diffeo_collar hp
  have hle : ∀ (z : StructureRep k n) (q : z.manifold),
      ‖((z.map q).1 : EuclideanSpace ℝ (Fin k))‖ ≤ 1 := fun z q =>
    mem_closedBall_zero_iff.1 (z.map q).1.2
  have lower : IsLowerBoundary ⟨faceCoefficient ξ, x⟩ y := by
    refine ⟨faceIncl y (-1) neg_one_sq, isSmoothEmbedding_faceIncl y (-1) neg_one_sq, ?_,
      fun q => ⟨?_, ?_⟩⟩
    · refine Subset.antisymm ?_ ?_
      · rintro _ ⟨q, rfl⟩
        have hm := faceIncl_neg_one_mem y q
        have hb := (mem_boundary_faceProduct y _).2
          ((sq_eq_iff_mem_faces y _).2 (Or.inr hm))
        refine ⟨hb, norm_faceMap_boundary y D _ hb, ?_⟩
        rw [disc_bottom _ hm, faceLower, reflectedHemisphere_last]
        exact neg_nonpos.2 (hemisphere_last_nonneg (hle y _))
      · rintro p ⟨hp, -, hl⟩
        rcases (sq_eq_iff_mem_faces y p).1 ((mem_boundary_faceProduct y p).1 hp) with ht | hb
        · rw [disc_top p ht, faceUpper] at hl
          have h0 := le_antisymm hl (hemisphere_last_nonneg (hle y' _))
          have h1 := norm_eq_one_of_hemisphere_last (hle y' _) h0
          have h2 : faceDepth y (faceBase y p) = 0 := by
            have h3 := faceDepth_eq_zero_of_norm y' h1
            have h4 : faceDepth y (faceBase y p) < 1 / 2 := by
              refine not_le.1 fun h5 => ?_
              have h6 := half_le_faceDepth y y' D.diffeo D.diffeo_collar h5
              rw [h3] at h6
              norm_num at h6
            rw [map_of_faceDepth_le y y' D.diffeo D.diffeo_collar h4.le] at h1
            exact faceDepth_eq_zero_of_norm y h1
          obtain ⟨h5, h6⟩ := sq_eq_of_faceDepth_eq_zero y h2
          have hm : p ∈ faceBottom y := by
            change (p.val y).2 = -Real.sqrt (faceHeight y (p.val y).1)
            rw [h5, h6, Real.sqrt_zero, neg_zero]
          exact ⟨faceBase y p, eq_faceIncl_of_mem_bottom y hm⟩
        · exact ⟨faceBase y p, eq_faceIncl_of_mem_bottom y hb⟩
    · rw [disc_bottom _ (faceIncl_neg_one_mem y q), faceLower, faceBase_faceIncl]
    · change faceTorus y D (faceIncl y (-1) neg_one_sq q) = _
      rw [faceTorus_bottom y D (faceIncl_neg_one_mem y q), faceBase_faceIncl]
  have upper : IsUpperBoundary ⟨faceCoefficient ξ, x⟩ y' := by
    refine ⟨faceIncl y 1 (one_pow 2) ∘ D.diffeo.symm,
      SmoothCobordism.isSmoothEmbedding_comp_diffeomorph D.diffeo.symm
        (isSmoothEmbedding_faceIncl y 1 (one_pow 2)), ?_, fun q => ⟨?_, ?_⟩⟩
    · have hr : range (faceIncl y 1 (one_pow 2) ∘ D.diffeo.symm) =
          range (faceIncl y 1 (one_pow 2)) :=
        Function.Surjective.range_comp D.diffeo.symm.surjective _
      rw [hr]
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨q, rfl⟩
        have hm := faceIncl_one_mem y q
        have hb := (mem_boundary_faceProduct y _).2
          ((sq_eq_iff_mem_faces y _).2 (Or.inl hm))
        refine ⟨hb, norm_faceMap_boundary y D _ hb, ?_⟩
        change 0 ≤ ((x.map (faceIncl y 1 (one_pow 2) q)).1 :
          EuclideanSpace ℝ (Fin (k + 1))) (Fin.last k)
        rw [disc_top _ hm, faceUpper]
        exact hemisphere_last_nonneg (hle y' _)
      · rintro p ⟨hp, -, hl⟩
        rcases (sq_eq_iff_mem_faces y p).1 ((mem_boundary_faceProduct y p).1 hp) with ht | hb
        · exact ⟨faceBase y p, eq_faceIncl_of_mem_top y ht⟩
        · change 0 ≤ ((x.map p).1 : EuclideanSpace ℝ (Fin (k + 1))) (Fin.last k) at hl
          rw [disc_bottom p hb, faceLower, reflectedHemisphere_last] at hl
          have h0 := le_antisymm (neg_nonneg.1 hl) (hemisphere_last_nonneg (hle y _))
          have h1 := norm_eq_one_of_hemisphere_last (hle y _) h0
          obtain ⟨h5, h6⟩ := sq_eq_of_faceDepth_eq_zero y (faceDepth_eq_zero_of_norm y h1)
          have hm : p ∈ faceTop y := by
            change (p.val y).2 = Real.sqrt (faceHeight y (p.val y).1)
            rw [h5, h6, Real.sqrt_zero]
          exact ⟨faceBase y p, eq_faceIncl_of_mem_top y hm⟩
    · rw [comp_apply, disc_top _ (faceIncl_one_mem y _), faceUpper, faceBase_faceIncl,
        D.diffeo.apply_symm_apply]
    · change faceTorus y D (faceIncl y 1 (one_pow 2) (D.diffeo.symm q)) = _
      rw [faceTorus_top y D (faceIncl_one_mem y _), faceBase_faceIncl,
        D.diffeo.apply_symm_apply]
  exact ⟨⟨⟨faceCoefficient ξ, x⟩, lower, upper⟩, exists_faceHomotopyEquiv y D⟩

end Novikov.WallSurgery.Tori
