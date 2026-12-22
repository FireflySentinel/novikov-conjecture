module

public import Novikov.WallSurgery.Tori.InteriorSurgery
public import Novikov.WallSurgery.Immersion.Shrink
public import Novikov.WallSurgery.Normal.Complete
public import Novikov.WallSurgery.Normal.ImmersionClass
public import Novikov.WallSurgery.Normal.BelowMiddle.Embed
public import Novikov.WallSurgery.Normal.Extend
public import Novikov.WallSurgery.Normal.Framed
public import Novikov.WallSurgery.Odd.FingerStraightSetup

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace Module
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Normal

open SmoothCobordism (CompactManifold SurgeryTube HandleSphere)

universe u v

theorem exists_surgeryTube_disjoint_boundary {n q m : ℕ}
    {V : CompactManifold.{u} (manifoldModel n)} (T : SurgeryTube V q m) :
    ∃ T' : SurgeryTube V q m, RegularHomotopic T.toFun T'.toFun ∧
      Disjoint (closure (range T'.toFun)) ((manifoldModel n).boundary V) := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  cases q with
  | zero =>
    have he : IsEmpty (HandleSphere 0 × EuclideanSpace ℝ (Fin (m + 1))) := inferInstance
    refine ⟨T, ⟨fun _ => T.toFun, rfl, rfl,
      fun _ => T.isSmoothOpenEmbedding.isLocalDiffeomorph, ?_⟩, ?_⟩
    · have : IsEmpty (unitInterval × TangentBundle (tubeModel 0 m)
          (HandleSphere 0 × EuclideanSpace ℝ (Fin (m + 1)))) :=
        ⟨fun p => he.false p.2.proj⟩
      exact continuous_of_discreteTopology
    · rw [range_eq_empty, closure_empty]
      exact empty_disjoint _
  | succ d =>
    have hσ : ∀ t : unitInterval, IsLocalDiffeomorph (tubeModel (d + 1) m) (tubeModel (d + 1) m) ∞
        (capShrink (d := d) (m := m) 1 (t : ℝ)) := fun t =>
      Odd.isLocalDiffeomorph_of_bijective_mfderiv (contMDiff_capShrink 1 (t : ℝ))
        (bijective_mfderiv_capShrink one_pos t.2) fun _ => BoundarylessManifold.isInteriorPoint
    have hT : ∀ t : unitInterval, IsLocalDiffeomorph (tubeModel (d + 1) m) (manifoldModel n) ∞
        (T.toFun ∘ capShrink (d := d) (m := m) 1 (t : ℝ)) := fun t p =>
      (hσ t p).comp (manifoldModel n) V (T.isSmoothOpenEmbedding.isLocalDiffeomorph _)
    have h1 : IsLocalDiffeomorph (tubeModel (d + 1) m) (manifoldModel n) ∞
        (T.toFun ∘ capShrink (d := d) (m := m) 1 1) := hT 1
    refine ⟨⟨T.dim_eq, T.toFun ∘ capShrink (d := d) (m := m) 1 1,
      ⟨T.isSmoothOpenEmbedding.isOpenEmbedding.comp (isOpenEmbedding_capShrink one_ne_zero), h1⟩⟩,
      ⟨fun t => T.toFun ∘ capShrink (d := d) (m := m) 1 (t : ℝ), ?_, rfl, hT, ?_⟩, ?_⟩
    · funext p
      change T.toFun (p.1, capRadial 1 0 p.2) = T.toFun p
      rw [capRadial_zero]
    · have hs : ContMDiff (tubeModel (d + 1) m) (manifoldModel n) ∞ T.toFun :=
        T.isSmoothOpenEmbedding.isLocalDiffeomorph.contMDiff
      exact Odd.continuous_tangentMap_slice (hs.comp (contMDiff_capShrink_time (d := d) (m := m) 1))
    · set K := T.toFun '' (univ ×ˢ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) with hK
      have hKc : IsClosed K := ((isCompact_univ.prod (isCompact_closedBall _ _)).image
        T.isSmoothOpenEmbedding.isOpenEmbedding.continuous).isClosed
      have hr : range (T.toFun ∘ capShrink (d := d) (m := m) 1 1) ⊆ K := by
        rintro _ ⟨p, rfl⟩
        refine ⟨_, ⟨mem_univ _, mem_closedBall_zero_iff.2 ?_⟩, rfl⟩
        have h := capShrink_one_mem (d := d) (m := m) one_pos p
        exact le_of_lt h
      refine disjoint_left.2 fun x hx hb => ?_
      obtain ⟨y, -, rfl⟩ := closure_minimal hr hKc hx
      exact ((manifoldModel n).isBoundaryPoint_iff_not_isInteriorPoint _).1 hb
        (((T.isSmoothOpenEmbedding.isLocalDiffeomorph y).isInteriorPoint_iff hn).1
          BoundarylessManifold.isInteriorPoint)

theorem exists_normalSurgery_of_sphereDatum {X : Type v} [TopologicalSpace X]
    {ξ : ProjectionBundle X} {N : ℕ} (P : NormalMap.{u} ξ (N + 1)) {q : ℕ} (hq : 2 * q ≤ N + 1)
    (γ : SphereDatum P.map q) :
    ∃ (P' : NormalMap.{u} ξ (N + 1)) (S : NormalSurgery P P' q), γ.Homotopic S.sphere := by
  obtain ⟨m, h⟩ : ∃ m, q + m = N + 1 := ⟨N + 1 - q, by omega⟩
  have hm : 1 ≤ m := by omega
  obtain ⟨f, hf, hclass⟩ := exists_immersionClass P h hm γ
  obtain ⟨T₀, hT₀⟩ := exists_surgeryTube_regularHomotopic_of_two_mul_le h hq f hf.1
  have h₀ : InImmersionClass P.framing γ T₀.toFun :=
    (hclass T₀.toFun).2 ⟨T₀.isSmoothOpenEmbedding.isLocalDiffeomorph, Or.inl hT₀⟩
  obtain ⟨T, hR, hd⟩ := exists_surgeryTube_disjoint_boundary T₀
  have hT : InImmersionClass P.framing γ T.toFun := h₀.of_regularHomotopic hR
  obtain ⟨j, V', φ', F', B, s, c, τ, G, β, L, hL, h1, h2, h3, h4, h5, h6, h7⟩ :=
    exists_surgery_of_inImmersionClass_product P γ T hT
  obtain ⟨hi, β', hγ, hs, hF⟩ := hT
  exact ⟨⟨V', φ', P.stab + j, F'⟩,
    { normalDim := m
      tube := T
      disjoint_closure := hd
      sphere := β
      sphere_eq := h2
      inImmersionClass := ⟨hi, β', h1.symm.trans hγ, hs, hF⟩
      surgery := s
      boundary := B
      total := c
      trace := τ
      bordism := G
      map_coreDisc := fun x => (h3 x).symm
      extra := j
      twist := L
      twist_pos := hL
      stab_eq := rfl
      map_old := fun a ha => (h4 a ha).1
      framing_old := fun a ha v w c₁ c₂ => (h4 a ha).2 v w c₁ c₂
      product_old := h5
      inward_old := h6
      inward'_old := h7 }, h1⟩

end Novikov.WallSurgery.Normal
