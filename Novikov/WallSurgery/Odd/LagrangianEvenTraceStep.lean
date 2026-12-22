module

public import Novikov.WallSurgery.Odd.LagrangianEvenTraceSingle

@[expose] public section

noncomputable section

open Set Function Metric Topology
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Odd

open Novikov.WallSurgery.Normal
open Novikov.SmoothCobordism
open WithLp

universe u v

section Trace

variable {k : ℕ} {V V' : CompactManifold.{u} (manifoldModel (2 * k + 1))}
  {B : CompactManifold.{u} (closedModel (2 * k))} {T : SurgeryTube V (k + 1) k} {s : Surgery T V'}
  {c : RelativeCobordism V V' B}

def tubeMap (T : SurgeryTube V (k + 1) k) :
    C(HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1)), V) :=
  ⟨T.toFun, T.isSmoothOpenEmbedding.isOpenEmbedding.continuous⟩

variable (τ : SurgeryTrace T s c)

def cylinderChart (p : HandleSphere (k + 1) × ManifoldHalfSpace (k + 2)) : V × unitInterval :=
  τ.tube.toFun p

theorem isOpenEmbedding_cylinderChart : IsOpenEmbedding (cylinderChart τ) :=
  τ.tube.isSmoothOpenEmbedding.isOpenEmbedding

theorem cylinderChart_apply (a : HandleSphere (k + 1)) (v : ManifoldHalfSpace (k + 2)) :
    cylinderChart τ (a, v) = (T.toFun (a, halfTail v), collarTime (v.1 0) (v.2 0 rfl)) :=
  τ.tube_apply a v

theorem cylinderChart_halfPack_zero (a : HandleSphere (k + 1))
    (b : EuclideanSpace ℝ (Fin (k + 1))) :
    cylinderChart τ (a, halfPack 0 le_rfl b) = (T.toFun (a, b), 1) := by
  rw [cylinderChart_apply]
  exact Prod.ext rfl (collarTime_of_eq_zero _ le_rfl rfl)

open Classical in
def cylinderPush (w : V × unitInterval) : V × unitInterval :=
  if h : ∃ p, cylinderChart τ p = w then cylinderChart τ (h.choose.1, halfPush h.choose.2) else w

theorem cylinderPush_chart (p : HandleSphere (k + 1) × ManifoldHalfSpace (k + 2)) :
    cylinderPush τ (cylinderChart τ p) = cylinderChart τ (p.1, halfPush p.2) := by
  have h : ∃ p', cylinderChart τ p' = cylinderChart τ p := ⟨p, rfl⟩
  refine (dite_eq_left h).trans ?_
  rw [(isOpenEmbedding_cylinderChart τ).injective h.choose_spec]

theorem cylinderPush_of_notMem {w : V × unitInterval} (hw : w ∉ range (cylinderChart τ)) :
    cylinderPush τ w = w :=
  dite_eq_right (show ¬∃ p, cylinderChart τ p = w from hw)

theorem cylinderPush_of_le_half (x : V) {t : unitInterval} (ht : (t : ℝ) ≤ 1 / 2) :
    cylinderPush τ (x, t) = (x, t) := by
  refine cylinderPush_of_notMem τ fun ⟨p, hp⟩ => ?_
  rw [cylinderChart_apply] at hp
  have h := half_lt_collarTime (p.2.1 0) (p.2.2 0 rfl)
  have e := congrArg Prod.snd hp
  change collarTime (p.2.1 0) (p.2.2 0 rfl) = t at e
  rw [e] at h
  exact absurd h (not_lt.2 ht)

theorem cylinderPush_of_notMem_range {x : V} (hx : x ∉ range T.toFun) (t : unitInterval) :
    cylinderPush τ (x, t) = (x, t) := by
  refine cylinderPush_of_notMem τ fun ⟨p, hp⟩ => hx ?_
  rw [cylinderChart_apply] at hp
  exact ⟨_, (Prod.ext_iff.1 hp).1⟩

theorem injective_cylinderPush : Injective (cylinderPush τ) := by
  have hm : ∀ w ∈ range (cylinderChart τ), cylinderPush τ w ∈ range (cylinderChart τ) := by
    rintro _ ⟨p, rfl⟩
    rw [cylinderPush_chart]
    exact mem_range_self _
  intro w w' e
  by_cases h : w ∈ range (cylinderChart τ)
  · by_cases h' : w' ∈ range (cylinderChart τ)
    · obtain ⟨p, rfl⟩ := h
      obtain ⟨p', rfl⟩ := h'
      rw [cylinderPush_chart, cylinderPush_chart] at e
      have e' := (isOpenEmbedding_cylinderChart τ).injective e
      rw [show p = p' from Prod.ext (Prod.ext_iff.1 e').1
        (injective_halfPush (Prod.ext_iff.1 e').2)]
    · have := hm w h
      rw [e, cylinderPush_of_notMem τ h'] at this
      exact absurd this h'
  · by_cases h' : w' ∈ range (cylinderChart τ)
    · have := hm w' h'
      rw [← e, cylinderPush_of_notMem τ h] at this
      exact absurd this h
    · rwa [cylinderPush_of_notMem τ h, cylinderPush_of_notMem τ h'] at e

theorem continuous_cylinderPush : Continuous (cylinderPush τ) := by
  have hA := isOpenEmbedding_cylinderChart τ
  set K : Set (HandleSphere (k + 1) × ManifoldHalfSpace (k + 2)) :=
    range fun q : HandleSphere (k + 1) × Icc (0 : ℝ) 1 ×
      closedBall (0 : EuclideanSpace ℝ (Fin (k + 1))) 2 =>
        (q.1, halfPack q.2.1.1 q.2.1.2.1 q.2.2.1) with hK
  have hKc : IsCompact K := by
    have : CompactSpace (closedBall (0 : EuclideanSpace ℝ (Fin (k + 1))) 2) :=
      isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
    refine isCompact_range (continuous_fst.prodMk (Continuous.subtype_mk ?_ _))
    exact Continuous.finCons (continuous_subtype_val.comp (continuous_fst.comp continuous_snd))
      ((PiLp.continuous_ofLp 2 _).comp
        (continuous_subtype_val.comp (continuous_snd.comp continuous_snd)))
  have off : ∀ w ∉ cylinderChart τ '' K, cylinderPush τ w = w := by
    intro w hw
    by_cases h : w ∈ range (cylinderChart τ)
    · obtain ⟨⟨a, v⟩, rfl⟩ := h
      have hv : 1 ≤ v.1 0 ∨ 2 ≤ ‖halfTail v‖ := by
        by_contra hc
        rw [not_or, not_le, not_le] at hc
        refine hw ⟨(a, v), ⟨(a, ⟨v.1 0, v.2 0 rfl, hc.1.le⟩,
          ⟨halfTail v, mem_closedBall_zero_iff.2 hc.2.le⟩), ?_⟩, rfl⟩
        exact Prod.ext rfl (halfPack_eta v)
      rw [cylinderPush_chart, halfPush_eq_self v hv]
    · exact cylinderPush_of_notMem τ h
  refine continuous_iff_continuousAt.2 fun w => ?_
  by_cases hw : w ∈ range (cylinderChart τ)
  · obtain ⟨p, rfl⟩ := hw
    refine hA.continuousAt_iff.1 ?_
    have e : cylinderPush τ ∘ cylinderChart τ =
        cylinderChart τ ∘ fun p => (p.1, halfPush p.2) := funext (cylinderPush_chart τ)
    rw [e]
    exact (hA.continuous.comp
      (continuous_fst.prodMk (continuous_halfPush.comp continuous_snd))).continuousAt
  · have hc : IsClosed (cylinderChart τ '' K) := (hKc.image hA.continuous).isClosed
    have hn : w ∉ cylinderChart τ '' K := fun h => hw (image_subset_range _ _ h)
    refine continuousAt_id.congr ?_
    filter_upwards [hc.isOpen_compl.mem_nhds hn] with y hy
    exact (off y hy).symm

theorem mem_range_cylinderPush_of_chart (a : HandleSphere (k + 1)) (v : ManifoldHalfSpace (k + 2))
    (hv : 1 / 2 ≤ radius v) : cylinderChart τ (a, v) ∈ range (cylinderPush τ) := by
  obtain ⟨u, rfl⟩ := exists_halfPush_eq v hv
  exact ⟨cylinderChart τ (a, u), cylinderPush_chart τ (a, u)⟩

theorem cylinderPush_mem_complement (w : V × unitInterval) :
    (show (cylinder V).carrier from cylinderPush τ w) ∈ τ.tube.complement := by
  rintro ⟨a, ha⟩
  change cylinderChart τ (a, halfSpaceOrigin (k + 2)) = cylinderPush τ w at ha
  by_cases h : w ∈ range (cylinderChart τ)
  · obtain ⟨p, rfl⟩ := h
    rw [cylinderPush_chart] at ha
    have e := (Prod.ext_iff.1 ((isOpenEmbedding_cylinderChart τ).injective ha)).2
    have hr := half_le_radius_halfPush p.2
    have h0 : radius (halfSpaceOrigin (k + 2)) = 0 := by
      change ‖toLp 2 (0 : Fin (k + 2) → ℝ)‖ = 0
      rw [toLp_zero, norm_zero]
    rw [← show halfSpaceOrigin (k + 2) = halfPush p.2 from e, h0] at hr
    norm_num at hr
  · rw [cylinderPush_of_notMem τ h] at ha
    exact h ⟨_, ha⟩

def traceCollar : C(V × unitInterval, c.total) :=
  ⟨fun w => τ.handle.old ⟨cylinderPush τ w, cylinderPush_mem_complement τ w⟩,
    τ.handle.old_isSmoothOpenEmbedding.isOpenEmbedding.continuous.comp
      ((continuous_cylinderPush τ).subtype_mk _)⟩

def rimCoord (z : EuclideanSpace ℝ (Fin (k + 1))) (h₁ : ‖z‖ ≤ 1) (h₂ : 1 / 2 < ‖z‖) :
    handleCollar (k + 1) :=
  ⟨(⟨‖z‖⁻¹ • z, by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (by linarith : (0 : ℝ) < ‖z‖).ne']⟩,
    ⟨1 - ‖z‖, ⟨by linarith, by linarith⟩⟩), show 1 - ‖z‖ < 1 / 2 by linarith⟩

theorem rimPoint_rimCoord (z : EuclideanSpace ℝ (Fin (k + 1))) (h₁ : ‖z‖ ≤ 1)
    (h₂ : 1 / 2 < ‖z‖) : rimPoint (rimCoord z h₁ h₂) = z := by
  change (1 - (1 - ‖z‖)) • (‖z‖⁻¹ • z) = z
  rw [sub_sub_cancel, smul_inv_smul₀ (by linarith : (0 : ℝ) < ‖z‖).ne']

theorem rimCoord_rimPoint (p : handleCollar (k + 1)) (h₁ : ‖rimPoint p‖ ≤ 1)
    (h₂ : 1 / 2 < ‖rimPoint p‖) : rimCoord (rimPoint p) h₁ h₂ = p := by
  have hn : ‖rimPoint p‖ = 1 - (p.1.2 : ℝ) := norm_rimPoint p
  have hpos : (0 : ℝ) < 1 - (p.1.2 : ℝ) := by
    rw [← hn]
    linarith
  refine Subtype.ext (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_))
  · change ‖rimPoint p‖⁻¹ • rimPoint p = p.1.1.1
    rw [hn, rimPoint, inv_smul_smul₀ hpos.ne']
  · change 1 - ‖rimPoint p‖ = (p.1.2 : ℝ)
    rw [hn, sub_sub_cancel]

def bodyMap (p : openUnitBall (k + 1) × handleDisc k) : c.total :=
  if h : ‖p.2.1‖ ≤ 3 / 4 then
    τ.handle.disc (p.1, ⟨p.2.1, mem_ball_zero_iff.2 (lt_of_le_of_lt h (by norm_num))⟩)
  else
    τ.handle.rim (p.1, rimCoord p.2.1 (mem_closedBall_zero_iff.1 p.2.2)
      (lt_trans (by norm_num) (not_le.1 h)))

theorem bodyMap_disc (x : openUnitBall (k + 1)) (z : handleDisc k) (h : ‖z.1‖ < 1) :
    bodyMap τ (x, z) = τ.handle.disc (x, ⟨z.1, mem_ball_zero_iff.2 h⟩) := by
  unfold bodyMap
  split_ifs with h'
  · rfl
  · have h'' : 1 / 2 < ‖z.1‖ := lt_trans (by norm_num) (not_le.1 h')
    exact ((τ.handle.disc_eq_rim x x ⟨z.1, mem_ball_zero_iff.2 h⟩
      (rimCoord z.1 (mem_closedBall_zero_iff.1 z.2) h'')).2
        ⟨rfl, (rimPoint_rimCoord _ _ _).symm⟩).symm

theorem bodyMap_rim (x : openUnitBall (k + 1)) (z : handleDisc k) (h : 1 / 2 < ‖z.1‖) :
    bodyMap τ (x, z) = τ.handle.rim (x, rimCoord z.1 (mem_closedBall_zero_iff.1 z.2) h) := by
  unfold bodyMap
  split_ifs with h'
  · exact (τ.handle.disc_eq_rim x x
      ⟨z.1, mem_ball_zero_iff.2 (lt_of_le_of_lt h' (by norm_num))⟩
      (rimCoord z.1 (mem_closedBall_zero_iff.1 z.2) h)).2
        ⟨rfl, (rimPoint_rimCoord _ _ _).symm⟩
  · rfl

theorem bodyMap_rimPoint (x : openUnitBall (k + 1)) (p : handleCollar (k + 1)) :
    bodyMap τ (x, ⟨rimPoint p, mem_closedBall_zero_iff.2 (norm_rimPoint_le p)⟩) =
      τ.handle.rim (x, p) := by
  have h : 1 / 2 < ‖rimPoint p‖ := half_lt_norm_rimPoint p
  rw [bodyMap_rim τ x ⟨rimPoint p, mem_closedBall_zero_iff.2 (norm_rimPoint_le p)⟩ h,
    rimCoord_rimPoint p (norm_rimPoint_le p) h]

theorem continuous_bodyMap : Continuous (bodyMap τ) := by
  have hn : Continuous fun p : openUnitBall (k + 1) × handleDisc k => ‖p.2.1‖ :=
    (continuous_subtype_val.comp continuous_snd).norm
  refine continuous_iff_continuousAt.2 fun p => ?_
  rcases lt_or_ge ‖p.2.1‖ (3 / 4) with h | h
  · have ho : IsOpen {p : openUnitBall (k + 1) × handleDisc k | ‖p.2.1‖ < 1} :=
      isOpen_lt hn continuous_const
    refine ContinuousOn.continuousAt ?_ (ho.mem_nhds (h.trans (by norm_num)))
    rw [continuousOn_iff_continuous_domRestrict]
    have e : ({p : openUnitBall (k + 1) × handleDisc k | ‖p.2.1‖ < 1}.domRestrict (bodyMap τ)) =
        fun q => τ.handle.disc (q.1.1, ⟨q.1.2.1, mem_ball_zero_iff.2 q.2⟩) :=
      funext fun q => bodyMap_disc τ q.1.1 q.1.2 q.2
    rw [e]
    exact τ.handle.disc_isSmoothOpenEmbedding.isOpenEmbedding.continuous.comp
      ((continuous_fst.comp continuous_subtype_val).prodMk
        ((continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)).subtype_mk _))
  · have ho : IsOpen {p : openUnitBall (k + 1) × handleDisc k | 1 / 2 < ‖p.2.1‖} :=
      isOpen_lt continuous_const hn
    refine ContinuousOn.continuousAt ?_ (ho.mem_nhds (lt_of_lt_of_le (by norm_num) h))
    rw [continuousOn_iff_continuous_domRestrict]
    have e : ({p : openUnitBall (k + 1) × handleDisc k | 1 / 2 < ‖p.2.1‖}.domRestrict (bodyMap τ)) =
        fun q => τ.handle.rim (q.1.1, rimCoord q.1.2.1 (mem_closedBall_zero_iff.1 q.1.2.2) q.2) :=
      funext fun q => bodyMap_rim τ q.1.1 q.1.2 q.2
    rw [e]
    have hz : Continuous fun q : {p : openUnitBall (k + 1) × handleDisc k | 1 / 2 < ‖p.2.1‖} =>
        q.1.2.1 := continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)
    refine τ.handle.rim_isSmoothOpenEmbedding.isOpenEmbedding.continuous.comp
      ((continuous_fst.comp continuous_subtype_val).prodMk
        (Continuous.subtype_mk (Continuous.prodMk (Continuous.subtype_mk ?_ _)
          ((continuous_const.sub hz.norm).subtype_mk _)) _))
    exact (hz.norm.inv₀ fun q => (lt_trans (by norm_num : (0 : ℝ) < 1 / 2) q.2).ne').smul hz

theorem bodyMap_injective : Injective (bodyMap τ) := by
  rintro ⟨x, z⟩ ⟨x', z'⟩ e
  have hd := τ.handle.disc_isSmoothOpenEmbedding.isOpenEmbedding.injective
  have hr := τ.handle.rim_isSmoothOpenEmbedding.isOpenEmbedding.injective
  have big : ∀ z : handleDisc k, ¬‖z.1‖ < 1 → 1 / 2 < ‖z.1‖ := fun z h =>
    lt_of_lt_of_le (by norm_num) (not_lt.1 h)
  have mixed : ∀ (x x' : openUnitBall (k + 1)) (z z' : handleDisc k) (h : ‖z.1‖ < 1)
      (h' : ¬‖z'.1‖ < 1), bodyMap τ (x, z) = bodyMap τ (x', z') → (x, z) = (x', z') := by
    intro x x' z z' h h' e
    rw [bodyMap_disc τ x z h, bodyMap_rim τ x' z' (big z' h'), τ.handle.disc_eq_rim,
      rimPoint_rimCoord] at e
    exact Prod.ext e.1 (Subtype.ext e.2)
  by_cases h : ‖z.1‖ < 1
  · by_cases h' : ‖z'.1‖ < 1
    · rw [bodyMap_disc τ x z h, bodyMap_disc τ x' z' h'] at e
      have e' := hd e
      exact Prod.ext (Prod.ext_iff.1 e').1
        (Subtype.ext (congrArg Subtype.val (Prod.ext_iff.1 e').2 :))
    · exact mixed x x' z z' h h' e
  · by_cases h' : ‖z'.1‖ < 1
    · exact (mixed x' x z' z h' h e.symm).symm
    · rw [bodyMap_rim τ x z (big z h), bodyMap_rim τ x' z' (big z' h')] at e
      have e' := hr e
      have e2 := congrArg rimPoint (Prod.ext_iff.1 e').2
      rw [rimPoint_rimCoord, rimPoint_rimCoord] at e2
      exact Prod.ext (Prod.ext_iff.1 e').1 (Subtype.ext e2)

theorem old_eq_bodyMap (a : τ.tube.complement) (x : openUnitBall (k + 1)) (z : handleDisc k) :
    τ.handle.old a = bodyMap τ (x, z) ↔
      (x : EuclideanSpace ℝ (Fin (k + 1))) ≠ 0 ∧ ∃ a' : HandleSphere (k + 1),
        (x : EuclideanSpace ℝ (Fin (k + 1))) = ‖x.1‖ • a'.1 ∧
          (show V × unitInterval from a.1) = cylinderChart τ
            (a', handlePoint ‖x.1‖ (norm_nonneg _) z.1 (mem_closedBall_zero_iff.1 z.2)) := by
  by_cases h : ‖z.1‖ < 1
  · rw [bodyMap_disc τ x z h, τ.handle.old_eq_disc]
    exact Iff.rfl
  · have h' : 1 / 2 < ‖z.1‖ := lt_of_lt_of_le (by norm_num) (not_lt.1 h)
    rw [bodyMap_rim τ x z h', τ.handle.old_eq_rim]
    refine and_congr_right fun _ => exists_congr fun a' => and_congr_right fun _ => ?_
    have e : handlePoint ‖x.1‖ (norm_nonneg _)
          (rimPoint (rimCoord z.1 (mem_closedBall_zero_iff.1 z.2) h')) (norm_rimPoint_le _) =
        handlePoint ‖x.1‖ (norm_nonneg _) z.1 (mem_closedBall_zero_iff.1 z.2) := by
      congr 1
      exact rimPoint_rimCoord _ _ _
    rw [e]
    exact Iff.rfl

theorem bodyMap_mem_boundary (x : openUnitBall (k + 1)) (z : handleDisc k) :
    bodyMap τ (x, z) ∈ (cobordismModel (2 * k + 1)).boundary c.total ↔ ‖z.1‖ = 1 := by
  change (cobordismModel (2 * k + 1)).IsBoundaryPoint _ ↔ _
  by_cases h : ‖z.1‖ < 1
  · rw [bodyMap_disc τ x z h]
    refine iff_of_false (fun hb => ?_) h.ne
    exact (ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint _).1 hb
      (((τ.handle.disc_isSmoothOpenEmbedding.isLocalDiffeomorph _).isInteriorPoint_iff
        (by simp)).1 BoundarylessManifold.isInteriorPoint)
  have h' : 1 / 2 < ‖z.1‖ := lt_of_lt_of_le (by norm_num) (not_lt.1 h)
  have h1 : ‖z.1‖ = 1 := le_antisymm (mem_closedBall_zero_iff.1 z.2) (not_lt.1 h)
  refine iff_of_true ?_ h1
  rw [bodyMap_rim τ x z h']
  set e : openUnitBall (k + 1) × handleCollar (k + 1) :=
    (x, rimCoord z.1 (mem_closedBall_zero_iff.1 z.2) h') with he
  refine ((τ.handle.rim_isSmoothOpenEmbedding.isLocalDiffeomorph e).isBoundaryPoint_iff
    (by simp)).1 ?_
  change e ∈ ((𝓡 (k + 1)).prod ((𝓡 (k + 1 - 1)).prod (𝓡∂ 1))).boundary
    (openUnitBall (k + 1) × handleCollar (k + 1))
  rw [ModelWithCorners.boundary_of_boundaryless_left]
  refine ⟨mem_univ _, ?_⟩
  refine (((𝓡 (k + 1 - 1)).prod (𝓡∂ 1)).isBoundaryPoint_iff_isBoundaryPoint_val).2 ?_
  change e.2.1 ∈ ((𝓡 (k + 1 - 1)).prod (𝓡∂ 1)).boundary (HandleSphere (k + 1) × unitInterval)
  rw [ModelWithCorners.boundary_of_boundaryless_left, boundary_Icc]
  refine ⟨mem_univ _, Or.inl (Subtype.ext ?_)⟩
  change 1 - ‖z.1‖ = 0
  rw [h1, sub_self]

def traceArg (p : handleDisc k × handleDisc k) : openUnitBall (k + 1) × handleDisc k :=
  (⟨(1 / 2 : ℝ) • p.1.1, by
      refine mem_ball_zero_iff.2 ?_
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      linarith [mem_closedBall_zero_iff.1 p.1.2]⟩,
    ⟨discShrink p.2.1, mem_closedBall_zero_iff.2
      (norm_discShrink_le (mem_closedBall_zero_iff.1 p.2.2))⟩)

theorem continuous_traceArg : Continuous (traceArg (k := k)) :=
  (((continuous_subtype_val.comp continuous_fst).const_smul (1 / 2 : ℝ)).subtype_mk _).prodMk
    ((continuous_discShrink.comp (continuous_subtype_val.comp continuous_snd)).subtype_mk _)

def traceHandle : C(handleDisc k × handleDisc k, c.total) :=
  ⟨fun p => bodyMap τ (traceArg p), (continuous_bodyMap τ).comp continuous_traceArg⟩

theorem traceHandle_apply (p : handleDisc k × handleDisc k) :
    traceHandle τ p = bodyMap τ (traceArg p) :=
  rfl

theorem traceCollar_apply (w : V × unitInterval) :
    traceCollar τ w = τ.handle.old ⟨cylinderPush τ w, cylinderPush_mem_complement τ w⟩ :=
  rfl

attribute [local irreducible] bodyMap

theorem injective_traceHandle : Injective (traceHandle τ) := by
  intro p q e
  rw [traceHandle_apply, traceHandle_apply] at e
  have e' := bodyMap_injective τ e
  have f1 : ∀ r : handleDisc k × handleDisc k, (traceArg r).1.1 = (1 / 2 : ℝ) • r.1.1 :=
    fun _ => rfl
  have f2 : ∀ r : handleDisc k × handleDisc k, (traceArg r).2.1 = discShrink r.2.1 :=
    fun _ => rfl
  have e1 : (1 / 2 : ℝ) • p.1.1 = (1 / 2 : ℝ) • q.1.1 := by
    rw [← f1, ← f1, e']
  have e3 : discShrink p.2.1 = discShrink q.2.1 := by
    rw [← f2, ← f2, e']
  have e2 : p.2.1 = q.2.1 := by
    rw [← discGrow_discShrink (mem_closedBall_zero_iff.1 p.2.2), e3,
      discGrow_discShrink (mem_closedBall_zero_iff.1 q.2.2)]
  exact Prod.ext (Subtype.ext (smul_right_injective (EuclideanSpace ℝ (Fin (k + 1)))
    (by norm_num : (1 / 2 : ℝ) ≠ 0) e1)) (Subtype.ext e2)

end Trace

end Novikov.WallSurgery.Odd
