module

public import Novikov.SmoothCobordism.LevelGroup.Basic
public import Novikov.SmoothCobordism.Slide.LevelDiffeomorph
public import Novikov.SmoothCobordism.HandleSlide.Point
public import Novikov.SmoothCobordism.MorseExistence.Quadrant

@[expose] public section

noncomputable section

open Set Function Filter Metric Topology TopologicalSpace Module
open scoped Manifold ContDiff

namespace Novikov.SmoothCobordism.Slide

open RelativeCobordism RelativeCobordism.MorseFunction
  RelativeCobordism.MorseFunction.GradientLikeField Rearrange Level LevelGroup HandleSlide

universe u

theorem isThinAt_boundary_of_convex {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] (hI : Convex ℝ (range I)) (x : M) :
    IsThinAt (I.boundary M) x := by
  intro N hN
  set e := chartAt H x with he
  have hxs : x ∈ e.source := mem_chart_source H x
  set z : E := I (e x) with hz
  have hsrc : IsEmbedding fun y : e.source => I (e y) :=
    I.isClosedEmbedding.isEmbedding.comp e.isOpenEmbedding_restrict.isEmbedding
  have hW : (e.symm ∘ I.symm) ⁻¹' interior N ∩ I.symm ⁻¹' e.target ∈ 𝓝[range I] z := by
    have h1 : e.target ∈ 𝓝 (I.symm z) := by
      rw [hz, I.left_inv]
      exact e.open_target.mem_nhds (e.map_source hxs)
    have h2 : e.symm ⁻¹' interior N ∈ 𝓝 (I.symm z) := by
      rw [hz, I.left_inv]
      refine (e.symm.continuousAt (e.map_source hxs)).preimage_mem_nhds ?_
      rw [e.left_inv hxs]
      exact interior_mem_nhds.2 hN
    exact mem_nhdsWithin_of_mem_nhds (I.continuous_symm.continuousAt.preimage_mem_nhds
      (inter_mem h2 h1))
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhdsWithin_iff.1 hW
  set U : Set M := e.source ∩ (fun y => I (e y)) ⁻¹' ball z r with hU
  have hUo : IsOpen U := by
    have h : U = e.source ∩ e ⁻¹' (I ⁻¹' ball z r) := rfl
    rw [h]
    exact e.isOpen_inter_preimage (isOpen_ball.preimage I.continuous)
  have hxU : x ∈ U := ⟨hxs, mem_ball_self hr⟩
  have hback : ∀ w ∈ ball z r ∩ range I, e.symm (I.symm w) ∈ U ∧ I (e (e.symm (I.symm w))) = w ∧
      e.symm (I.symm w) ∈ N := by
    intro w hw
    have h := hball hw
    have h1 : I (e (e.symm (I.symm w))) = w := by rw [e.right_inv h.2, I.right_inv hw.2]
    refine ⟨⟨e.map_target h.2, ?_⟩, h1, ?_⟩
    · rw [mem_preimage, h1]
      exact hw.1
    · exact interior_subset (show e.symm (I.symm w) ∈ interior N from h.1)
  have hUN : U ⊆ N := by
    intro y hy
    have h := (hback (I (e y)) ⟨hy.2, mem_range_self _⟩).2.2
    rwa [I.left_inv, e.left_inv hy.1] at h
  have himg : ∀ (A : Set E), A ⊆ ball z r ∩ range I → ∀ S : Set M, S ⊆ U →
      (∀ y ∈ U, y ∈ S ↔ I (e y) ∈ A) → Convex ℝ A → A.Nonempty → IsSimplyConnected S := by
    intro A hA S hS hmem hc hne
    set S' : Set e.source := Subtype.val ⁻¹' S with hS'
    have h1 : (fun y : e.source => I (e y)) '' S' = A := by
      refine Subset.antisymm ?_ fun w hw => ?_
      · rintro _ ⟨y, hy, rfl⟩
        exact (hmem y.1 (hS hy)).1 hy
      · obtain ⟨hU1, hU2, -⟩ := hback w (hA hw)
        refine ⟨⟨e.symm (I.symm w), hU1.1⟩, (hmem _ hU1).2 ?_, hU2⟩
        rw [hU2]
        exact hw
    have h2 : Subtype.val '' S' = S := by
      refine Subset.antisymm (image_preimage_subset _ _) fun y hy => ?_
      exact ⟨⟨y, (hS hy).1⟩, hy, rfl⟩
    rw [← h2]
    refine IsEmbedding.subtypeVal.isSimplyConnected_image.mpr (hsrc.isSimplyConnected_image.mp ?_)
    rw [h1]
    exact isSimplyConnected_of_convex hc hne
  have hbd : ∀ y ∈ U, y ∉ I.boundary M ↔ I (e y) ∈ interior (range I) := by
    intro y hy
    rw [show y ∉ I.boundary M ↔ I.IsInteriorPoint y from
      (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint y).symm]
    exact MorseExistence.isInteriorPoint_iff_of_maximalAtlas
      (IsManifold.chart_mem_maximalAtlas (I := I) (n := ∞) x) hy.1
  refine ⟨U, hUo, hxU, hUN, ?_, ?_⟩
  · refine himg (ball z r ∩ range I) Subset.rfl U Subset.rfl (fun y hy => ?_)
      ((convex_ball _ _).inter hI) ⟨z, mem_ball_self hr, mem_range_self _⟩
    exact ⟨fun _ => ⟨hy.2, mem_range_self _⟩, fun _ => hy⟩
  · refine himg (ball z r ∩ interior (range I)) (inter_subset_inter_right _ interior_subset) _
      sdiff_subset (fun y hy => ?_) ((convex_ball _ _).inter hI.interior) ?_
    · exact ⟨fun h => ⟨hy.2, (hbd y hy).1 h.2⟩, fun h => ⟨hy, (hbd y hy).2 h.2⟩⟩
    · have h : z ∈ closure (interior (range I)) := I.range_subset_closure_interior (mem_range_self _)
      obtain ⟨w, hw, hwz⟩ := Metric.mem_closure_iff.1 h r hr
      exact ⟨w, mem_ball'.2 hwz, hw⟩

variable {k : ℕ} {V V' : CompactManifold.{u} (manifoldModel (k + 1))}
  {B : CompactManifold.{u} (closedModel k)} {c : RelativeCobordism V V' B} {f : c.MorseFunction}

theorem interior_reflects (c : RelativeCobordism V V' B) [ConnectedSpace c.total] :
    PathConnectedSpace ((cobordismModel (k + 1)).interior c.total) ∧
      Reflects (⟨Subtype.val, continuous_subtype_val⟩ :
        C((cobordismModel (k + 1)).interior c.total, c.total)) := by
  have hconv : Convex ℝ (range (cobordismModel (k + 1))) := by
    have h : LocallyPathConnectedSpace c.total := locallyPathConnected_total c
    have h1 : Convex ℝ {v : Fin (k + 1) → ℝ | ∀ i : Fin (k + 1), i.val = 0 → 0 ≤ v i} :=
      fun _ hu _ hv _ _ ha hb _ i hi =>
        add_nonneg (mul_nonneg ha (hu i hi)) (mul_nonneg hb (hv i hi))
    have h2 : Convex ℝ (range (𝓡∂ 1)) := by
      rw [range_modelWithCornersEuclideanHalfSpace]
      exact convex_halfSpace_ge (PiLp.projₗ (𝕜 := ℝ) 2 (fun _ : Fin 1 => ℝ) 0).isLinear 0
    have h3 : range (manifoldModel (k + 1)) =
        {v : Fin (k + 1) → ℝ | ∀ i : Fin (k + 1), i.val = 0 → 0 ≤ v i} := by
      refine Set.ext fun v => ⟨?_, fun hv => ⟨⟨v, hv⟩, rfl⟩⟩
      rintro ⟨w, rfl⟩
      exact w.2
    have h4 : range (cobordismModel (k + 1)) = range (manifoldModel (k + 1)) ×ˢ range (𝓡∂ 1) := by
      rw [modelWithCorners_prod_coe]
      exact range_prodMap
    rw [h4, h3]
    exact h1.prod h2
  set bd := (cobordismModel (k + 1)).boundary c.total with hbd
  have hbdc : IsClosed bd :=
    (cobordismModel (k + 1)).isClosed_boundary (M := c.total) (n := ∞) (by simp)
  have hthin : ∀ x ∈ bd, IsThinAt bd x := fun x _ =>
    isThinAt_boundary_of_convex (cobordismModel (k + 1)) hconv x
  have hint : (cobordismModel (k + 1)).interior c.total = bdᶜ := by
    rw [hbd, ModelWithCorners.compl_boundary]
  have := locallyPathConnected_total c
  have : PathConnectedSpace c.total := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have hne : (bdᶜ : Set c.total).Nonempty := by
    obtain ⟨v⟩ : Nonempty c.total := inferInstance
    by_cases hv : v ∈ bd
    · obtain ⟨U, -, -, -, -, hU⟩ := hthin v hv univ univ_mem
      obtain ⟨w, -, hw⟩ := hU.nonempty
      exact ⟨w, hw⟩
    · exact ⟨v, hv⟩
  have hpc : PathConnectedSpace (bdᶜ : Set c.total) := by
    refine ⟨hne.to_subtype, fun x y => ?_⟩
    obtain ⟨r, hr, -⟩ := exists_path_disjoint hbdc (fun z hz => (hthin z hz).isSliceAt)
      (PathConnectedSpace.somePath x.1 y.1) x.2 y.2
    exact ⟨⟨⟨fun t => ⟨r t, hr t⟩, r.continuous.subtype_mk _⟩, Subtype.ext r.source,
      Subtype.ext r.target⟩⟩
  have := reflects_of_isThinAt hbdc hthin
  rw [hint]
  exact ⟨hpc, this⟩

theorem value_mem_Ioo_of_isInteriorPoint (f : c.MorseFunction) {x : c.total}
    (hx : x ∈ (cobordismModel (k + 1)).interior c.total) : f x ∈ Ioo (0 : ℝ) 1 := by
  have hnb : x ∉ (cobordismModel (k + 1)).boundary c.total := by
    rw [← ModelWithCorners.compl_interior]
    exact fun h => h hx
  rw [c.boundary_total] at hnb
  have hm := f.mem_Icc x
  exact ⟨lt_of_le_of_ne hm.1 fun h => hnb (Or.inl (Or.inl ((f.eq_zero_iff x).1 h.symm))),
    lt_of_le_of_ne hm.2 fun h => hnb (Or.inr ((f.eq_one_iff x).1 h))⟩

theorem nonempty_upper [ConnectedSpace c.total] (ξ : f.GradientLikeField)
    (htop : ξ.criticalOfIndex (k + 2) = ∅) : Nonempty V' := by
  by_contra hV'
  rw [not_nonempty_iff] at hV'
  obtain ⟨x, -, hmax⟩ := isCompact_univ.exists_isMaxOn (univ_nonempty (α := c.total))
    f.contMDiff.continuous.continuousOn
  have hmax' : ∀ y, f y ≤ f x := fun y => hmax (mem_univ y)
  have hint : x ∈ (cobordismModel (k + 1)).interior c.total := by
    by_contra h
    have hb : x ∈ (cobordismModel (k + 1)).boundary c.total := by
      rw [← ModelWithCorners.compl_interior]
      exact h
    rw [c.boundary_total] at hb
    rcases hb with (⟨v, rfl⟩ | ⟨⟨β, t⟩, rfl⟩) | ⟨v, -⟩
    · have h0 : f (c.lower v) = 0 := (f.eq_zero_iff _).2 (mem_range_self v)
      have : PathConnectedSpace ((cobordismModel (k + 1)).interior c.total) :=
        (interior_reflects c).1
      obtain ⟨⟨y, hy⟩⟩ : Nonempty ((cobordismModel (k + 1)).interior c.total) := inferInstance
      have h1 := (value_mem_Ioo_of_isInteriorPoint f hy).1
      have h2 := hmax' y
      rw [h0] at h2
      exact absurd h1 (not_lt.2 h2)
    · have h1 := hmax' (c.side (β, 1))
      rw [c.side_one] at h1
      exact (hV'.false (c.boundary₁ β)).elim
    · exact hV'.false v
  have hx01 := value_mem_Ioo_of_isInteriorPoint f hint
  have hcrit : x ∈ f.criticalPoints := by
    have h := mfderiv_eq_zero_of_isLocalMin (J := cobordismModel (k + 1)) (F := fun y => -f y)
      (y := x) hint (f.contMDiff.neg.mdifferentiableAt (by simp))
      (Eventually.of_forall fun y => neg_le_neg (hmax' y))
    change mfderiv (cobordismModel (k + 1)) 𝓘(ℝ) f x = 0
    have h2 : mfderiv (cobordismModel (k + 1)) 𝓘(ℝ) (fun y => -f y) x =
        -mfderiv (cobordismModel (k + 1)) 𝓘(ℝ) f x := mfderiv_neg (f := f) (x := x)
    rw [h2] at h
    exact neg_eq_zero.1 h
  refine (htop.le (show x ∈ ξ.criticalOfIndex (k + 2) from ⟨hcrit, ?_⟩))
  set D := Classical.choice (ξ.criticalChart x hcrit) with hD
  change D.index = k + 2
  by_contra hne
  have hlt : D.index < k + 2 := lt_of_le_of_ne D.index_le hne
  set e : EuclideanSpace ℝ (Fin (k + 2 - D.index)) :=
    EuclideanSpace.single ⟨0, by omega⟩ 1 with he
  have hen : ‖e‖ = 1 := by rw [he, PiLp.norm_single, norm_one]
  have hev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), ((0 : EuclideanSpace ℝ (Fin D.index)), t • e) ∈ D.domain := by
    have h : Continuous fun t : ℝ => ((0 : EuclideanSpace ℝ (Fin D.index)), t • e) :=
      continuous_const.prodMk (continuous_id.smul continuous_const)
    refine nhdsWithin_le_nhds (h.continuousAt.preimage_mem_nhds (D.domain.isOpen.mem_nhds ?_))
    change ((0 : EuclideanSpace ℝ (Fin D.index)), (0 : ℝ) • e) ∈ D.domain
    rw [zero_smul]
    exact D.zero_mem
  obtain ⟨t, ht, ht0⟩ := (hev.and self_mem_nhdsWithin).exists
  have hv := D.value ⟨_, ht⟩
  have h1 := hmax' (D.toFun ⟨_, ht⟩)
  rw [hv] at h1
  change f x - ‖(0 : EuclideanSpace ℝ (Fin D.index))‖ ^ 2 + ‖t • e‖ ^ 2 ≤ f x at h1
  rw [norm_zero, norm_smul, hen, mul_one, Real.norm_of_nonneg (le_of_lt ht0)] at h1
  have h3 : 0 < t ^ 2 := pow_pos ht0 2
  linarith

theorem levelPush_mem_levelSet (ξ : f.GradientLikeField) {b : ℝ} {x : c.total}
    (hx : x ∈ (cobordismModel (k + 1)).interior c.total) (h : x ∈ hitSet ξ b) :
    hitPoint ξ b x ∈ levelSet f b := by
  refine ⟨value_hitPoint h, fun hs => ?_⟩
  have h1 : x ∈ range c.side := (flow_mem_side_iff ξ (hitTime ξ b x) x).1 hs
  have h2 : x ∈ (cobordismModel (k + 1)).boundary c.total := by
    rw [c.boundary_total]
    exact Or.inl (Or.inr h1)
  rw [← ModelWithCorners.compl_interior] at h2
  exact h2 hx

theorem mem_interior_of_mem_levelSet (f : c.MorseFunction) {b : ℝ} (hb : b ∈ Ioo (0 : ℝ) 1)
    {x : c.total} (hx : x ∈ levelSet f b) : x ∈ (cobordismModel (k + 1)).interior c.total := by
  by_contra h
  have h1 : x ∈ (cobordismModel (k + 1)).boundary c.total := by
    rw [← ModelWithCorners.compl_interior]
    exact h
  rw [c.boundary_total] at h1
  rcases h1 with (h1 | h1) | h1
  · exact hb.1.ne' (hx.1.symm.trans ((f.eq_zero_iff x).2 h1))
  · exact hx.2 h1
  · exact hb.2.ne (hx.1.symm.trans ((f.eq_one_iff x).2 h1))

theorem hitPoint_eq_self (ξ : f.GradientLikeField) {b : ℝ} (hb : b ∈ Ioo (0 : ℝ) 1)
    (hreg : ∀ r ∈ f.criticalPoints, f r ≠ b) {x : c.total} (hx : f x = b) :
    x ∈ hitSet ξ b ∧ hitPoint ξ b x = x := by
  have h : x ∈ hitSet ξ b := ⟨hx ▸ hb, fun h => hreg x h hx, 0, by rw [flow_zero, hx]⟩
  refine ⟨h, ?_⟩
  unfold hitPoint
  rw [hitTime_eq h (t := 0) (by rw [flow_zero, hx]), flow_zero]

end Novikov.SmoothCobordism.Slide
