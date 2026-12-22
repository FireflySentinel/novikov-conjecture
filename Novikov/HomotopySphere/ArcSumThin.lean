module

public import Novikov.HomotopySphere.SumDefinition
public import Novikov.SmoothCobordism.LevelGroup.Complement

@[expose] public section

noncomputable section

open Set Function Metric Topology Filter TopologicalSpace CategoryTheory
open scoped Manifold ContDiff unitInterval

namespace Novikov.HomotopySphere

universe u

open SmoothCobordism (closedModel CompactManifold IsSmoothOpenEmbedding openUnitBall)

variable {n : ℕ}

theorem isThinAt_ballCenter (hn : 3 ≤ n) :
    SmoothCobordism.LevelGroup.IsThinAt ({ballCenter n} : Set (openUnitBall n)) (ballCenter n) := by
  have h₀ : SmoothCobordism.LevelGroup.IsThinAt ({0} : Set (EuclideanSpace ℝ (Fin n))) 0 := by
    have h₁ := (SmoothCobordism.LevelGroup.isThinAt_and_isSliceAt_snd (E := Fin 0 → ℝ)
      (F := EuclideanSpace ℝ (Fin n))).1 (by rwa [finrank_euclideanSpace_fin])
    set h := Homeomorph.uniqueProd (Fin 0 → ℝ) (EuclideanSpace ℝ (Fin n)) with hh
    have e : h ⁻¹' {0} = {z : (Fin 0 → ℝ) × EuclideanSpace ℝ (Fin n) | z.2 = 0} := rfl
    exact SmoothCobordism.LevelGroup.IsThinAt.image (f := h) h.isOpenEmbedding
      (S := ({0} : Set (EuclideanSpace ℝ (Fin n)))) (x := 0) (e ▸ h₁)
  have e : (Subtype.val : openUnitBall n → EuclideanSpace ℝ (Fin n)) ⁻¹' {0} =
      {ballCenter n} := by
    ext z
    exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
  exact e ▸ SmoothCobordism.LevelGroup.IsThinAt.preimage (x := ballCenter n)
    (openUnitBall n).isOpen.isOpenEmbedding_subtypeVal h₀

theorem isThinAt_prod_interval {X : Type*} [TopologicalSpace X] {x : X}
    (h : SmoothCobordism.LevelGroup.IsThinAt ({x} : Set X) x) (t : I) :
    SmoothCobordism.LevelGroup.IsThinAt (({x} : Set X) ×ˢ (univ : Set I)) (x, t) := by
  intro N hN
  obtain ⟨N₁, hN₁, N₂, hN₂, hsub⟩ := mem_nhds_prod_iff.1 hN
  obtain ⟨U, hU, hxU, hUN, hUs, hUd⟩ := h N₁ hN₁
  obtain ⟨ε, hε, hεN⟩ := Metric.mem_nhds_iff.1 hN₂
  set V : Set I := ball t ε with hV
  have hVs : IsSimplyConnected V := by
    refine IsEmbedding.subtypeVal.isSimplyConnected_image.mp ?_
    have e : Subtype.val '' V = ball (t : ℝ) ε ∩ Icc 0 1 := by
      ext r
      constructor
      · rintro ⟨q, hq, rfl⟩
        exact ⟨hq, q.2⟩
      · rintro ⟨hr, hr'⟩
        exact ⟨⟨r, hr'⟩, hr, rfl⟩
    rw [e]
    exact SmoothCobordism.LevelGroup.isSimplyConnected_of_convex
      ((convex_ball _ _).inter (convex_Icc _ _)) ⟨t, mem_ball_self hε, t.2⟩
  have prod : ∀ A : Set X, IsSimplyConnected A → IsSimplyConnected (A ×ˢ V) := by
    intro A hA
    have := hA.simplyConnectedSpace
    have := hVs.simplyConnectedSpace
    have := SmoothCobordism.LevelGroup.simplyConnectedSpace_prod (X := A) (Y := V)
    have : SimplyConnectedSpace (A ×ˢ V : Set (X × I)) :=
      (Homeomorph.Set.prod A V).toHomotopyEquiv.simplyConnectedSpace
    exact this
  refine ⟨U ×ˢ V, hU.prod isOpen_ball, ⟨hxU, mem_ball_self hε⟩,
    (prod_mono hUN hεN).trans hsub, prod U hUs, ?_⟩
  have e : (U ×ˢ V) \ (({x} : Set X) ×ˢ (univ : Set I)) = (U \ {x}) ×ˢ V := by
    ext z
    exact ⟨fun hz => ⟨⟨hz.1.1, fun k => hz.2 ⟨k, mem_univ _⟩⟩, hz.1.2⟩,
      fun hz => ⟨⟨hz.1.1, hz.2⟩, fun k => hz.1.2 k.1⟩⟩
  rw [e]
  exact prod _ hUd

theorem simplyConnectedSpace_compl_of_isThinAt {X : Type*} [TopologicalSpace X]
    [SimplyConnectedSpace X] {S : Set X} (hS : IsClosed S)
    (h : ∀ x ∈ S, SmoothCobordism.LevelGroup.IsThinAt S x) (hne : (Sᶜ : Set X).Nonempty) :
    SimplyConnectedSpace (Sᶜ : Set X) := by
  have : PathConnectedSpace (Sᶜ : Set X) := by
    refine isPathConnected_iff_pathConnectedSpace.1 ?_
    obtain ⟨b, hb⟩ := hne
    refine ⟨b, hb, fun {y} hy => ?_⟩
    obtain ⟨p⟩ := PathConnectedSpace.joined b y
    obtain ⟨r, hr, -⟩ := SmoothCobordism.LevelGroup.exists_path_disjoint hS
      (fun x hx => (h x hx).isSliceAt) p hb hy
    exact ⟨r, hr⟩
  have hR := SmoothCobordism.LevelGroup.reflects_of_isThinAt (S := S) hS h
  exact simply_connected_iff_loops_nullhomotopic.2 ⟨this, fun x p =>
    hR x p (SimplyConnectedSpace.paths_homotopic _ _)⟩

end Novikov.HomotopySphere
