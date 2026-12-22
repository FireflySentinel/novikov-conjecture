module

public import Novikov.WallSurgery.Normal.Basic
public import Novikov.WallSurgery.Normal.Complete
public import Novikov.WallSurgery.Realization.ComposeCobordism

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Normal

open SmoothCobordism (CompactManifold closedModel cobordismModel RelativeCobordism SurgeryTube
  Surgery)

universe u v

variable {X : Type v} [TopologicalSpace X] {ξ : ProjectionBundle X} {N : ℕ}

structure NormalSurgery (P P' : NormalMap.{u} ξ (N + 1)) (q : ℕ) where
  normalDim : ℕ
  tube : SurgeryTube P.manifold q normalDim
  disjoint_closure : Disjoint (closure (range tube.toFun))
    ((manifoldModel (N + 1)).boundary P.manifold)
  sphere : SphereDatum P.map q
  sphere_eq : ∀ z, sphere.sphere z = tube.toFun (z, 0)
  inImmersionClass : InImmersionClass P.framing sphere tube.toFun
  surgery : Surgery tube P'.manifold
  boundary : CompactManifold.{u} (closedModel N)
  total : RelativeCobordism P.manifold P'.manifold boundary
  trace : SurgeryTrace tube surgery total
  bordism : NormalBordism P P' total
  map_coreDisc : ∀ x, bordism.map (trace.coreDisc x) = sphere.disc x
  extra : ℕ
  twist : (Fin extra → ℝ) ≃L[ℝ] (Fin extra → ℝ)
  twist_pos : 0 < LinearMap.det (twist.toLinearEquiv : (Fin extra → ℝ) →ₗ[ℝ] Fin extra → ℝ)
  stab_eq : P'.stab = P.stab + extra
  map_old : ∀ a : tube.complement, a.1 ∉ range tube.toFun → P'.map (surgery.old a) = P.map a.1
  framing_old : ∀ a : tube.complement, a.1 ∉ range tube.toFun →
    ∀ (v : Fin (N + 1) → ℝ) (w : Fin ξ.amb → ℝ) (c₁ : Fin P.stab → ℝ) (c₂ : Fin extra → ℝ),
      let z := P.framing.toFun a.1 (v, w, c₁)
      P'.framing.toFun (surgery.old a)
          (mfderiv (manifoldModel (N + 1)) (manifoldModel (N + 1)) surgery.old a v, w,
            appendStab P.stab extra (c₁, c₂) ∘ Fin.cast stab_eq) =
        (z.1, z.2.1, appendStab P.stab extra (z.2.2, twist c₂) ∘ Fin.cast stab_eq)
  product_old : ∃ (j₀ : ℕ) (e : P.stab + j₀ = bordism.stab), ∀ a : trace.tube.complement,
    (∀ s v, a.1.1 = tube.toFun (s, v) → 2 ≤ modelRadius (clampBack a.1.2) v) →
      bordism.map (trace.handle.old a) = P.map a.1.1 ∧
        Represents (cobordismModel (N + 1)) (cobordismModel (N + 1)) trace.handle.old a
          (show (((Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) × (Fin ξ.amb → ℝ) ×
              (Fin bordism.stab → ℝ)) →L[ℝ] ((Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) ×
              (Fin ξ.rank → ℝ) × (Fin bordism.stab → ℝ) from
            bordism.framing.toFun (trace.handle.old a))
          (cylinderFrame (η := ξ.pullback P.map) (e ▸ P.framing.stabilize j₀) a.1)
  inward_old : ∀ (x : P.manifold)
    (hx : (show (cylinder P.manifold).carrier from (x, 0)) ∈ trace.tube.complement),
    (show (Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from bordism.inward x) =
      mfderiv (cobordismModel (N + 1)) (cobordismModel (N + 1)) trace.handle.old ⟨_, hx⟩
        (show (Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from (0, unitTau 0))
  inward'_old : ∀ a : tube.complement, a.1 ∉ range tube.toFun →
    ∀ hx : (show (cylinder P.manifold).carrier from (a.1, 1)) ∈ trace.tube.complement,
    (show (Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from bordism.inward' (surgery.old a)) =
      (-(1 / 2) : ℝ) • (show (Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from
        mfderiv (cobordismModel (N + 1)) (cobordismModel (N + 1)) trace.handle.old ⟨_, hx⟩
          (show (Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from (0, unitTau 1)))

def InteriorStep (P P' : NormalMap.{u} ξ (N + 1)) : Prop :=
  ∃ q, Nonempty (NormalSurgery P P' q)

theorem NormalSurgery.exists_boundaryTransfer {P P' : NormalMap.{u} ξ (N + 1)} {q : ℕ}
    (S : NormalSurgery P P' q) :
    ∃ β : (manifoldModel (N + 1)).boundary P.manifold → P'.manifold,
      (∀ a, ∃ ha : a.1 ∈ S.tube.complement, β a = S.surgery.old ⟨a.1, ha⟩) ∧
      (∀ a, P'.map (β a) = P.map a.1) ∧
      range β = (manifoldModel (N + 1)).boundary P'.manifold ∧
      ∀ {Y : Type} [TopologicalSpace Y] [CompactSpace Y] {E H : Type} [NormedAddCommGroup E]
        [NormedSpace ℝ E] [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [ChartedSpace H Y]
        [IsManifold I ∞ Y] (i : Y → P.manifold),
        Manifold.IsSmoothEmbedding I (manifoldModel (N + 1)) ∞ i →
          ∀ hb : ∀ y, i y ∈ (manifoldModel (N + 1)).boundary P.manifold,
            Manifold.IsSmoothEmbedding I (manifoldModel (N + 1)) ∞ fun y => β ⟨i y, hb y⟩ := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have newInt (p) : (manifoldModel (N + 1)).IsInteriorPoint (S.surgery.new p) :=
    ((S.surgery.new_isSmoothOpenEmbedding.isLocalDiffeomorph p).isInteriorPoint_iff hn).1
      BoundarylessManifold.isInteriorPoint
  have notInt (M : Type u) [TopologicalSpace M] [ChartedSpace (ManifoldHalfSpace (N + 1)) M]
      (x : M) : x ∈ (manifoldModel (N + 1)).boundary M ↔
        ¬(manifoldModel (N + 1)).IsInteriorPoint x :=
    (manifoldModel (N + 1)).isBoundaryPoint_iff_not_isInteriorPoint x
  have off (a : P.manifold) (ha : a ∈ (manifoldModel (N + 1)).boundary P.manifold) :
      a ∉ range S.tube.toFun := fun h =>
    disjoint_left.1 S.disjoint_closure (subset_closure h) ha
  have mem (a : (manifoldModel (N + 1)).boundary P.manifold) : a.1 ∈ S.tube.complement := by
    rintro ⟨p, hp⟩
    exact off a.1 a.2 ⟨_, hp⟩
  have old (z : S.tube.complement) :
      (manifoldModel (N + 1)).IsInteriorPoint (S.surgery.old z) ↔
        (manifoldModel (N + 1)).IsInteriorPoint z.1 :=
    ((S.surgery.old_isSmoothOpenEmbedding.isLocalDiffeomorph z).isInteriorPoint_iff hn).symm.trans
      (manifoldModel (N + 1)).isInteriorPoint_iff_isInteriorPoint_val
  refine ⟨fun a => S.surgery.old ⟨a.1, mem a⟩, fun a => ⟨mem a, rfl⟩,
    fun a => S.map_old ⟨a.1, mem a⟩ (off a.1 a.2), ?_, fun I _ _ i hi hb => ?_⟩
  · ext z
    constructor
    · rintro ⟨a, rfl⟩
      exact (notInt _ _).2 fun h => (notInt _ _).1 a.2 ((old _).1 h)
    · intro hz
      rcases (show z ∈ range S.surgery.old ∪ range S.surgery.new by
        rw [S.surgery.covers]; trivial) with ⟨y, rfl⟩ | ⟨p, rfl⟩
      · exact ⟨⟨y.1, (notInt _ _).2 fun h => (notInt _ _).1 hz ((old _).2 h)⟩, rfl⟩
      · exact ((notInt _ _).1 hz (newInt p)).elim
  · exact Novikov.WallSurgery.Realization.isSmoothEmbedding_comp_opens hi S.tube.complement
      (fun y => mem ⟨i y, hb y⟩) S.surgery.old_isSmoothOpenEmbedding.isLocalDiffeomorph
      S.surgery.old_isSmoothOpenEmbedding.isOpenEmbedding.injective

end Novikov.WallSurgery.Normal
