module

public import Novikov.WallSurgery.Normal.Compose
public import Novikov.SmoothCobordism.Level.Manifold
public import Novikov.SmoothCobordism.Slide.Ordered

@[expose] public section

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Odd

open Novikov.WallSurgery.Normal
open Novikov.SmoothCobordism (CompactManifold closedModel cobordismModel RelativeCobordism)

universe u v

section Levels

variable {X : Type v} [TopologicalSpace X] {ξ : ProjectionBundle X} {k : ℕ}
  {P Q : NormalMap.{u} ξ (2 * k + 1)} {B : CompactManifold.{u} (closedModel (2 * k))}
  {c : RelativeCobordism P.manifold Q.manifold B}

def IsLevelNormalMap (G : NormalBordism P Q c) (g : c.MorseFunction) (a : ℝ)
    (R : NormalMap.{u} ξ (2 * k + 1)) : Prop :=
  ∃ (j : R.manifold → c.total)
    (ν : (x : R.manifold) → TangentSpace (cobordismModel (2 * k + 1)) (j x)),
    Manifold.IsSmoothEmbedding (manifoldModel (2 * k + 1)) (cobordismModel (2 * k + 1)) ∞ j ∧
    range j = g ⁻¹' {a} ∧ (∀ x, R.map x = G.map (j x)) ∧
    Continuous (fun x => (⟨j x, ν x⟩ : TangentBundle (cobordismModel (2 * k + 1)) c.total)) ∧
    (∀ x, (0 : ℝ) < mfderiv (cobordismModel (2 * k + 1)) 𝓘(ℝ) g (j x) (ν x)) ∧
    ∃ F : StableFraming (manifoldModel (2 * k + 1)) (ξ.pullback R.map) (G.stab + 1),
      IsBoundaryRestriction G.framing j ν F ∧ R.framing.StablyHomotopic F

theorem exists_isLevelNormalMap (hk : 2 ≤ k) (G : NormalBordism P Q c) (g : c.MorseFunction)
    (η : g.GradientLikeField) {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1)
    (hreg : ∀ p ∈ g.criticalPoints, g p ≠ a) :
    ∃ R : NormalMap.{u} ξ (2 * k + 1), IsLevelNormalMap G g a R := by
  obtain ⟨L⟩ := g.exists_level (by omega : 1 ≤ 2 * k) ha.1 ha.2 hreg
  have hj := L.isSmoothEmbedding
  have hjc : Continuous L.incl := hj.isEmbedding.continuous
  have hlev : ∀ x, g (L.incl x) = a := fun x => by
    have h : L.incl x ∈ g ⁻¹' {a} := L.range_eq ▸ mem_range_self x
    exact h
  have hpos : ∀ x, (0 : ℝ) <
      mfderiv (cobordismModel (2 * k + 1)) 𝓘(ℝ) g (L.incl x) (η.toFun (L.incl x)) :=
    fun x => η.pos _ fun h => hreg _ h (hlev x)
  have hνc : Continuous fun x => (⟨L.incl x, η.toFun (L.incl x)⟩ :
      TangentBundle (cobordismModel (2 * k + 1)) c.total) := η.contMDiff.continuous.comp hjc
  have hνr : ∀ x, η.toFun (L.incl x) ∉ range (mfderiv (manifoldModel (2 * k + 1))
      (cobordismModel (2 * k + 1)) L.incl x) := by
    rintro x ⟨u, hu⟩
    have hcomp := mfderiv_comp (I' := cobordismModel (2 * k + 1)) x
      (g.contMDiff.mdifferentiableAt (x := L.incl x) (by simp))
      (hj.contMDiff.mdifferentiableAt (x := x) (by simp))
    have hconst : (g.toFun ∘ L.incl) = fun _ => a := funext hlev
    rw [hconst, mfderiv_const] at hcomp
    have h := DFunLike.congr_fun hcomp u
    have h' := hpos x
    rw [← hu] at h'
    exact h'.ne h
  obtain ⟨F, hF⟩ := exists_boundaryRestriction (φ := G.map.comp ⟨L.incl, hjc⟩) G.framing L.incl
    hj.contMDiff (fun _ => rfl) (fun x => η.toFun (L.incl x)) hνc hνr
    fun x => hj.isImmersion.mfderiv_injective (by simp) x
  exact ⟨⟨L.manifold, G.map.comp ⟨L.incl, hjc⟩, G.stab + 1, F⟩, L.incl,
    fun x => η.toFun (L.incl x), hj, L.range_eq, fun _ => rfl, hνc, hpos, F, hF,
    stablyHomotopic_of_homotopic (StableFraming.homotopic_self F)⟩

theorem mfderiv_ne_zero_of_notMem_range {M : Type u} [TopologicalSpace M]
    [ChartedSpace (ManifoldHalfSpace (2 * k + 1)) M]
    {W : Type u} [TopologicalSpace W]
    [ChartedSpace (ModelProd (ManifoldHalfSpace (2 * k + 1)) (EuclideanHalfSpace 1)) W]
    {g : W → ℝ} {j : M → W} {x : M} {a : ℝ}
    (hg : MDifferentiableAt (cobordismModel (2 * k + 1)) 𝓘(ℝ) g (j x))
    (hj : MDifferentiableAt (manifoldModel (2 * k + 1)) (cobordismModel (2 * k + 1)) j x)
    (hinj : Injective (mfderiv (manifoldModel (2 * k + 1)) (cobordismModel (2 * k + 1)) j x))
    (hconst : ∀ y, g (j y) = a)
    (hcrit : mfderiv (cobordismModel (2 * k + 1)) 𝓘(ℝ) g (j x) ≠ 0)
    {ν : TangentSpace (cobordismModel (2 * k + 1)) (j x)}
    (hν : ν ∉ range (mfderiv (manifoldModel (2 * k + 1)) (cobordismModel (2 * k + 1)) j x)) :
    mfderiv (cobordismModel (2 * k + 1)) 𝓘(ℝ) g (j x) ν ≠ 0 := by
  intro h0
  set D : (Fin (2 * k + 1) → ℝ) →L[ℝ] (Fin (2 * k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) :=
    mfderiv (manifoldModel (2 * k + 1)) (cobordismModel (2 * k + 1)) j x with hD
  set l : ((Fin (2 * k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) →L[ℝ] ℝ :=
    mfderiv (cobordismModel (2 * k + 1)) 𝓘(ℝ) g (j x) with hl
  have hcomp := mfderiv_comp (I' := cobordismModel (2 * k + 1)) x hg hj
  have hc : (g ∘ j) = fun _ => a := funext hconst
  rw [hc, mfderiv_const] at hcomp
  have hle : LinearMap.range D.toLinearMap ≤ LinearMap.ker l.toLinearMap := by
    rintro _ ⟨u, rfl⟩
    exact (DFunLike.congr_fun hcomp u).symm
  have hdim : Module.finrank ℝ (LinearMap.ker l.toLinearMap) ≤
      Module.finrank ℝ (LinearMap.range D.toLinearMap) := by
    have hlt : LinearMap.ker l.toLinearMap < ⊤ := by
      refine lt_top_iff_ne_top.2 fun h => hcrit ?_
      change l = 0
      exact ContinuousLinearMap.coe_injective (LinearMap.ker_eq_top.1 h)
    have h₁ := Submodule.finrank_lt hlt.ne
    have h₂ := LinearMap.finrank_range_of_inj (f := D.toLinearMap) hinj
    rw [Module.finrank_prod, Module.finrank_fin_fun, finrank_euclideanSpace_fin] at h₁
    rw [Module.finrank_fin_fun] at h₂
    omega
  have heq := Submodule.eq_of_le_of_finrank_le hle hdim
  have hmem : (show (Fin (2 * k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from ν) ∈
      LinearMap.ker l.toLinearMap := h0
  rw [← heq] at hmem
  exact hν hmem

theorem isLevelNormalMap_lower (G : NormalBordism P Q c) (g : c.MorseFunction) :
    IsLevelNormalMap G g 0 P := by
  obtain ⟨F, hF, hPF⟩ := G.restrict_lower
  have hj := c.lower_isSmoothEmbedding
  have hrange : range c.lower = g ⁻¹' {(0 : ℝ)} := by
    ext x
    exact (g.eq_zero_iff x).symm
  have h0 : ∀ y, g (c.lower y) = 0 := fun y => (g.eq_zero_iff _).2 (mem_range_self y)
  refine ⟨c.lower, G.inward, hj, hrange, fun x => (G.map_lower x).symm,
    G.isInwardNormal_inward.continuous, fun y => ?_, F, hF, hPF⟩
  have hg : MDifferentiableAt (cobordismModel (2 * k + 1)) 𝓘(ℝ) g (c.lower y) :=
    g.contMDiff.mdifferentiableAt (by simp)
  have hcrit : mfderiv (cobordismModel (2 * k + 1)) 𝓘(ℝ) g (c.lower y) ≠ 0 := by
    intro h
    have hint := g.isInteriorPoint_of_isCriticalPoint _ h
    have hb : (cobordismModel (2 * k + 1)).IsBoundaryPoint (c.lower y) := by
      change c.lower y ∈ (cobordismModel (2 * k + 1)).boundary c.total
      rw [c.boundary_total]
      exact Or.inl (Or.inl (mem_range_self y))
    exact ((cobordismModel (2 * k + 1)).isInteriorPoint_iff_not_isBoundaryPoint _).1 hint hb
  have hne := mfderiv_ne_zero_of_notMem_range (a := 0) hg
    (hj.contMDiff.mdifferentiableAt (by simp)) (hj.isImmersion.mfderiv_injective (by simp) y)
    h0 hcrit (G.isInwardNormal_inward.notMem_range y)
  have hmin : IsLocalMinOn
      (g.toFun ∘ (extChartAt (cobordismModel (2 * k + 1)) (c.lower y)).symm)
      (range (cobordismModel (2 * k + 1)))
      (extChartAt (cobordismModel (2 * k + 1)) (c.lower y) (c.lower y)) := by
    refine Filter.Eventually.of_forall fun b => ?_
    change g ((extChartAt (cobordismModel (2 * k + 1)) (c.lower y)).symm
      (extChartAt (cobordismModel (2 * k + 1)) (c.lower y) (c.lower y))) ≤
      g ((extChartAt (cobordismModel (2 * k + 1)) (c.lower y)).symm b)
    rw [extChartAt_to_inv, h0]
    exact (g.mem_Icc _).1
  have hnonneg := hmin.hasFDerivWithinAt_nonneg hg.hasMFDerivAt.2
    (G.isInwardNormal_inward.mem_cone y)
  exact lt_of_le_of_ne hnonneg hne.symm

theorem isLevelNormalMap_upper (G : NormalBordism P Q c) (g : c.MorseFunction) :
    IsLevelNormalMap G g 1 Q := by
  obtain ⟨F, hF, hQF⟩ := G.restrict_upper
  have hj := c.upper_isSmoothEmbedding
  have hrange : range c.upper = g ⁻¹' {(1 : ℝ)} := by
    ext x
    exact (g.eq_one_iff x).symm
  have h1 : ∀ y, g (c.upper y) = 1 := fun y => (g.eq_one_iff _).2 (mem_range_self y)
  have hνc : Continuous fun x => (⟨c.upper x, -G.inward' x⟩ :
      TangentBundle (cobordismModel (2 * k + 1)) c.total) := by
    have h := continuous_smul_tangent (J := cobordismModel (2 * k + 1))
      G.isInwardNormal_inward'.continuous (continuous_const (y := (-1 : ℝ)))
    refine h.congr fun x => ?_
    exact congrArg (Bundle.TotalSpace.mk (c.upper x)) (neg_one_smul ℝ (G.inward' x))
  refine ⟨c.upper, fun x => -G.inward' x, hj, hrange, fun x => (G.map_upper x).symm, hνc,
    fun y => ?_, F, hF, hQF⟩
  have hg : MDifferentiableAt (cobordismModel (2 * k + 1)) 𝓘(ℝ) g (c.upper y) :=
    g.contMDiff.mdifferentiableAt (by simp)
  have hcrit : mfderiv (cobordismModel (2 * k + 1)) 𝓘(ℝ) g (c.upper y) ≠ 0 := by
    intro h
    have hint := g.isInteriorPoint_of_isCriticalPoint _ h
    have hb : (cobordismModel (2 * k + 1)).IsBoundaryPoint (c.upper y) := by
      change c.upper y ∈ (cobordismModel (2 * k + 1)).boundary c.total
      rw [c.boundary_total]
      exact Or.inr (mem_range_self y)
    exact ((cobordismModel (2 * k + 1)).isInteriorPoint_iff_not_isBoundaryPoint _).1 hint hb
  have hne := mfderiv_ne_zero_of_notMem_range (a := 1) hg
    (hj.contMDiff.mdifferentiableAt (by simp)) (hj.isImmersion.mfderiv_injective (by simp) y)
    h1 hcrit (G.isInwardNormal_inward'.notMem_range y)
  have hmax : IsLocalMaxOn
      (g.toFun ∘ (extChartAt (cobordismModel (2 * k + 1)) (c.upper y)).symm)
      (range (cobordismModel (2 * k + 1)))
      (extChartAt (cobordismModel (2 * k + 1)) (c.upper y) (c.upper y)) := by
    refine Filter.Eventually.of_forall fun b => ?_
    change g ((extChartAt (cobordismModel (2 * k + 1)) (c.upper y)).symm b) ≤
      g ((extChartAt (cobordismModel (2 * k + 1)) (c.upper y)).symm
        (extChartAt (cobordismModel (2 * k + 1)) (c.upper y) (c.upper y)))
    rw [extChartAt_to_inv, h1]
    exact (g.mem_Icc _).2
  have hnonpos := hmax.hasFDerivWithinAt_nonpos hg.hasMFDerivAt.2
    (G.isInwardNormal_inward'.mem_cone y)
  have hlt : (show ℝ from mfderiv (cobordismModel (2 * k + 1)) 𝓘(ℝ) g (c.upper y)
      (G.inward' y)) < 0 := lt_of_le_of_ne hnonpos hne
  change (0 : ℝ) < mfderiv (cobordismModel (2 * k + 1)) 𝓘(ℝ) g (c.upper y) (-G.inward' y)
  rw [map_neg]
  exact neg_pos.2 hlt

end Levels

end Novikov.WallSurgery.Odd
