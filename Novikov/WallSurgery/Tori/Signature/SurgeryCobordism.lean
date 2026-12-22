module

public import Novikov.WallSurgery.Tori.Signature.CollarBox
public import Novikov.WallSurgery.Tori.Signature.Marking
public import Novikov.SmoothCobordism.Slide.Transfer
public import Novikov.WallSurgery.Tori.Signature.FrameSign

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace Filter
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Tori

open SmoothCobordism (CompactManifold HandleSphere closedModel)
open HomotopySphere (IsParallelizable)

variable {k n r m s : ℕ} {y : StructureRep k n}

theorem exists_surgeryCobordism_of_normalBox {c₀ : Cobordism y y} (m₀ : c₀.Marking)
    (B : NormalBox (shrinkRep c₀.data.2) r m)
    (outside_of : ∀ p : c₀.data.2.manifold,
      ‖((c₀.data.2.map p).1 : EuclideanSpace ℝ (Fin (k + 1)))‖ = 1 → p ∈ B.outside) :
    ∃ (c : Cobordism y y) (mc : c.Marking) (L : c₀.data.2.manifold → c.data.2.manifold)
      (R : (Fin r → ℝ) × B.manifold → c.data.2.manifold) (hs : c.data.2.stab = c₀.data.2.stab)
      (ha : c.data.1.bundle.amb = c₀.data.1.bundle.amb + ((m + 1) + (m + 1)))
      (hr : c.data.1.bundle.rank = c₀.data.1.bundle.rank + (m + 1)),
      (∀ p ∈ B.outside, IsLocalDiffeomorphAt (manifoldModel (k + 1 + n))
        (manifoldModel (k + 1 + n)) ∞ L p) ∧
      (∀ a : (Fin r → ℝ) × B.manifold, a.2 ∈ B.disc.core →
        IsLocalDiffeomorphAt (𝓘(ℝ, Fin r → ℝ).prod (closedModel (m + 1)))
          (manifoldModel (k + 1 + n)) ∞ R a) ∧
      (∀ z, (∃ p ∈ B.outside, L p = z) ∨ ∃ a : (Fin r → ℝ) × B.manifold, a.2 ∈ B.disc.core ∧ R a = z) ∧
      InjOn L B.outside ∧
      (∀ a b : (Fin r → ℝ) × B.manifold, a.2 ∈ B.disc.core → b.2 ∈ B.disc.core →
        (R a = R b ↔ torusMk a.1 = torusMk b.1 ∧ a.2 = b.2)) ∧
      (∀ p ∈ B.outside, ∀ a : (Fin r → ℝ) × B.manifold, a.2 ∈ B.disc.core →
        (L p = R a ↔ p = B.box (a.1, discProjection B.disc a.2))) ∧
      (∀ a : (Fin r → ℝ) × B.manifold, a.2 ∈ B.disc.core → ∀ z, R a = z →
        (manifoldModel (k + 1 + n)).IsInteriorPoint z) ∧
      (∀ a, c.data.2.collar.toFun a = L (c₀.data.2.collar.toFun (halveCollar a))) ∧
      (∀ p ∈ B.outside, c.data.2.map (L p) = shrinkTarget (k + 1) n (c₀.data.2.map p)) ∧
      (∀ a : (Fin r → ℝ) × B.manifold, a.2 ∈ B.disc.core → c.data.2.map (R a) =
        shrinkTarget (k + 1) n (c₀.data.2.map (B.box (a.1, discProjection B.disc a.2)))) ∧
      (∀ p ∈ B.outside, ∀ (v : Fin (k + 1 + n) → ℝ) (w₁ : Fin c₀.data.1.bundle.amb → ℝ)
          (w₂ : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) (u : Fin c₀.data.2.stab → ℝ),
        let y₀ := c₀.data.2.framing.toFun p (v, w₁, u)
        let y₁ := c.data.2.framing.toFun (L p)
          (mfderiv (manifoldModel (k + 1 + n)) (manifoldModel (k + 1 + n)) L p v,
            (doubleEquiv c₀.data.1.bundle.amb (m + 1)).symm (w₁, w₂) ∘ Fin.cast ha,
            u ∘ Fin.cast hs)
        y₁.1 = shrinkOutput (c₀.data.2.map p) y₀.1 ∧
          y₁.2.1 = (splitEquiv c₀.data.1.bundle.rank (m + 1)).symm (y₀.2.1, w₂.2) ∘ Fin.cast hr ∧
          y₁.2.2 = y₀.2.2 ∘ Fin.cast hs) ∧
      (∀ q, mc.lower q = L (m₀.lower q)) ∧ (∀ q, mc.upper q = L (m₀.upper q)) ∧
      (∀ q, m₀.lower q ∈ B.outside) ∧ (∀ q, m₀.upper q ∈ B.outside) ∧
      (0 < m → c₀.FrameSignCompatible c B.outside ha hr) := by
  obtain ⟨ξ', x', L, R, hs, ha, hr, hL, hR, hcover, Linj, hRR, hLR, hint, col, fL, fR, -, fr,
    frames⟩ := B.exists_normalSurgery
  have h1 : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have fixed (p : c₀.data.2.manifold) (hp : ‖((c₀.data.2.map p).1 : EuclideanSpace ℝ (Fin (k + 1)))‖ = 1) :
      x'.map (L p) = c₀.data.2.map p :=
    (fL p (outside_of p hp)).trans (shrinkTarget_of_norm_one _ hp)
  have face (T : Set (Target (k + 1) n))
      (hT : ∀ z ∈ T, ‖(z.1 : EuclideanSpace ℝ (Fin (k + 1)))‖ = 1) :
      {p | p ∈ (manifoldModel (k + 1 + n)).boundary x'.manifold ∧ x'.map p ∈ T} =
        L '' {p | p ∈ (manifoldModel (k + 1 + n)).boundary c₀.data.2.manifold ∧ c₀.data.2.map p ∈ T} := by
    have bd (p : c₀.data.2.manifold) (hp : p ∈ B.outside) :
        L p ∈ (manifoldModel (k + 1 + n)).boundary x'.manifold ↔
          p ∈ (manifoldModel (k + 1 + n)).boundary c₀.data.2.manifold := by
      change (manifoldModel (k + 1 + n)).IsBoundaryPoint (L p) ↔
        (manifoldModel (k + 1 + n)).IsBoundaryPoint p
      rw [ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint,
        ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint]
      exact not_congr ((hL p hp).isInteriorPoint_iff h1).symm
    refine Subset.antisymm ?_ ?_
    · rintro z ⟨hz, hzT⟩
      have nint : ¬ (manifoldModel (k + 1 + n)).IsInteriorPoint z :=
        (ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint _).1 hz
      rcases hcover z with ⟨p, hp, rfl⟩ | ⟨a, ha', e⟩
      · have pb := (bd p hp).1 hz
        refine ⟨p, ⟨pb, ?_⟩, rfl⟩
        rwa [fixed p (c₀.data.2.norm_map p pb)] at hzT
      · exact absurd (hint a ha' z e) nint
    · rintro _ ⟨p, ⟨pb, pT⟩, rfl⟩
      have np := c₀.data.2.norm_map p pb
      refine ⟨(bd p (outside_of p np)).2 pb, ?_⟩
      rwa [fixed p np]
  have boundary_of (q : y.manifold) (i : y.manifold → c₀.data.2.manifold)
      (T : Set (Target (k + 1) n))
      (hi : range i = {p | p ∈ (manifoldModel (k + 1 + n)).boundary c₀.data.2.manifold ∧ c₀.data.2.map p ∈ T}) :
      ‖((c₀.data.2.map (i q)).1 : EuclideanSpace ℝ (Fin (k + 1)))‖ = 1 := by
    have : i q ∈ {p | p ∈ (manifoldModel (k + 1 + n)).boundary c₀.data.2.manifold ∧ c₀.data.2.map p ∈ T} :=
      hi ▸ mem_range_self q
    exact c₀.data.2.norm_map _ this.1
  have lower_norm (q : y.manifold) :=
    boundary_of q m₀.lower (lowerTarget k n) m₀.range_lower
  have upper_norm (q : y.manifold) :=
    boundary_of q m₀.upper (upperTarget k n)
      (m₀.range_upper.trans rfl)
  have Out : IsOpen B.outside :=
    ((exists_boxSurgery B.dimension c₀.data.2.manifold B.box B.isLocalDiffeomorph_box B.box_eq_iff
      B.manifold B.disc).1).isOpen_compl
  have embed (i : y.manifold → c₀.data.2.manifold)
      (hi : Manifold.IsSmoothEmbedding (manifoldModel (k + n)) (manifoldModel (k + 1 + n)) ∞ i)
      (ho : ∀ q, i q ∈ B.outside) :
      Manifold.IsSmoothEmbedding (manifoldModel (k + n)) (manifoldModel (k + 1 + n)) ∞ (L ∘ i) :=
    SmoothCobordism.Slide.isSmoothEmbedding_comp_of_isLocalDiffeomorphAt (O := B.outside) hi ho
      hL Linj
  have lo (q) : m₀.lower q ∈ B.outside := outside_of _ (lower_norm q)
  have uo (q) : m₀.upper q ∈ B.outside := outside_of _ (upper_norm q)
  have lrange : range (L ∘ m₀.lower) = lowerFace x' := by
    rw [range_comp, m₀.range_lower]
    exact (face (lowerTarget k n) fun z hz => hz.1).symm
  have urange : range (L ∘ m₀.upper) = upperFace x' := by
    rw [range_comp, m₀.range_upper]
    refine (face (upperTarget k n) fun z hz => hz.1).symm
  have lmap (q : y.manifold) : x'.map (L (m₀.lower q)) = c₀.data.2.map (m₀.lower q) :=
    fixed _ (lower_norm q)
  have umap (q : y.manifold) : x'.map (L (m₀.upper q)) = c₀.data.2.map (m₀.upper q) :=
    fixed _ (upper_norm q)
  let c : Cobordism y y :=
    { data := ⟨ξ', x'⟩
      lower := ⟨L ∘ m₀.lower, embed _ m₀.isSmoothEmbedding_lower lo, lrange, fun q => by
        change ((x'.map (L (m₀.lower q))).1 : EuclideanSpace ℝ (Fin (k + 1))) = _ ∧
          (x'.map (L (m₀.lower q))).2 = _
        rw [lmap q]
        exact m₀.map_lower q⟩
      upper := ⟨L ∘ m₀.upper, embed _ m₀.isSmoothEmbedding_upper uo, urange, fun q => by
        change ((x'.map (L (m₀.upper q))).1 : EuclideanSpace ℝ (Fin (k + 1))) = _ ∧
          (x'.map (L (m₀.upper q))).2 = _
        rw [umap q]
        exact m₀.map_upper q⟩ }
  let mc : c.Marking :=
    { lower := L ∘ m₀.lower
      upper := L ∘ m₀.upper
      isSmoothEmbedding_lower := embed _ m₀.isSmoothEmbedding_lower lo
      isSmoothEmbedding_upper := embed _ m₀.isSmoothEmbedding_upper uo
      range_lower := lrange
      range_upper := urange
      map_lower := fun q => by
        change ((x'.map (L (m₀.lower q))).1 : EuclideanSpace ℝ (Fin (k + 1))) = _ ∧
          (x'.map (L (m₀.lower q))).2 = _
        rw [lmap q]
        exact m₀.map_lower q
      map_upper := fun q => by
        change ((x'.map (L (m₀.upper q))).1 : EuclideanSpace ℝ (Fin (k + 1))) = _ ∧
          (x'.map (L (m₀.upper q))).2 = _
        rw [umap q]
        exact m₀.map_upper q }
  refine ⟨c, mc, L, (show (Fin r → ℝ) × B.manifold → c.data.2.manifold from R), hs, ha, hr, hL, hR, hcover, Linj, hRR, hLR, hint, col, fL, fR, ?_,
    fun _ => rfl, fun _ => rfl, lo, uo, fun hm ε₀ ε₁ => ?_⟩
  · intro p hp v w₁ w₂ u
    exact fr p hp v w₁ w₂ u
  · exact frameSignCompatible_of_frames B ha hr (frames hm) ε₀ ε₁

end Novikov.WallSurgery.Tori
