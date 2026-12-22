module

public import Novikov.WallSurgery.Odd.LagrangianFormModel

@[expose] public section

noncomputable section

open Set Function Metric Topology Filter Module
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open OAI.AlgebraicGeometry.CycleClass.Geometric
open scoped Manifold ContDiff RealInnerProductSpace NNReal

namespace Novikov.WallSurgery.Odd

open Novikov.Wall Novikov.LefschetzDuality
open Novikov.WallSurgery.Normal
open Novikov.SmoothCobordism (HandleSphere IsSmoothOpenEmbedding)
open Novikov.WallSurgery.Even (UniversalCover Cover sphereSign Orientation)

universe u v

theorem sub_germChain_mem_of_collar {Z : Type} [TopologicalSpace Z] [T2Space Z] {A' : Set Z}
    (hA'c : IsClosed A') {m : ℕ} {z0 : Chains ℤ Z (2 * m + 3 + 1 + 1)}
    (hz0 : IsFundamentalChain A' (2 * m + 3 + 1) z0) {edge : Chains ℤ A' (2 * m + 3 + 1)}
    (hedge : push ℤ (inclusion A') (2 * m + 3 + 1) edge = boundary ℤ (2 * m + 3 + 1) z0)
    {T : Type} [TopologicalSpace T] [T2Space T] (t : C(T, A')) (ht : IsOpenEmbedding t)
    (τ : Chains ℤ T (2 * m + 3 + 1))
    (hrest : edge - push ℤ t (2 * m + 3 + 1) τ ∈
      supportedIn ℤ (range t)ᶜ (2 * m + 3 + 1))
    (χ : C(Fin (2 * m + 3 + 1) → ℝ, T)) (p : T) (hχ0 : χ 0 = p)
    (fc : C(ℝ≥0 × (Fin (2 * m + 3 + 1) → ℝ), Z)) (hfc : IsOpenEmbedding fc)
    (hf0 : ∀ u, fc (0, u) = (t (χ u)).1) (hfA : ∀ s u, fc (s, u) ∈ A' → s = 0) (k : ℤ)
    (hx : boundary ℤ (2 * m + 3 + 1) z0 ∈
      supportedIn ℤ ({fc (1 / 4, 0)}ᶜ : Set Z) (2 * m + 3 + 1))
    (hk : relativeClass z0 hx = k • chartClass (halfCoordinates fc) (fc (1 / 4, 0))
      (halfCoordinates_mapsTo fc hfc.injective)) :
    τ - (k * collarSign (2 * m + 3 + 1)) • germChain χ ∈ pointBoundaries p (2 * m + 3) := by
  let D : ManifoldCollar.CollaredFundamentalCycle (W := TopCat.of Z) (A := A') (2 * m + 3 + 1) :=
    { boundaryClosed := hA'c
      chain := z0
      edge := edge
      edge_eq := hedge.symm
      localOrientation := fun x hx => by
        obtain ⟨h, e, he⟩ := hz0.isLocalGenerator x hx
        exact ⟨e, he⟩ }
  set g : C(Fin (2 * m + 3 + 1) → ℝ, A') := t.comp χ with hg
  have hedgeg := edge_sub_germ_mem (n := 2 * m + 3) D fc hfc g (fun u => (hf0 u).symm) hfA k hx hk
  change edge - (k * collarSign (2 * m + 3 + 1)) • germChain g ∈
    pointBoundaries (g 0) (2 * m + 3) at hedgeg
  have hg0 : g 0 = t p := congrArg t hχ0
  rw [hg0] at hedgeg
  have hgg : germChain g = push ℤ t (2 * m + 3 + 1) (germChain χ) := by
    rw [germChain, germChain, push_comp]
  have hrest' : edge - push ℤ t (2 * m + 3 + 1) τ ∈
      supportedIn ℤ ({t p}ᶜ : Set A') (2 * m + 3 + 1) :=
    supportedComplex_mono
      (subset_compl_singleton_iff.2 (notMem_compl_iff.2 (mem_range_self p))) _ hrest
  have hpush : push ℤ t (2 * m + 3 + 1) (τ - (k * collarSign (2 * m + 3 + 1)) • germChain χ) ∈
      pointBoundaries (t p) (2 * m + 3) := by
    have e : push ℤ t (2 * m + 3 + 1) (τ - (k * collarSign (2 * m + 3 + 1)) • germChain χ) =
        (edge - (k * collarSign (2 * m + 3 + 1)) • germChain g) -
          (edge - push ℤ t (2 * m + 3 + 1) τ) := by
      rw [map_sub, map_zsmul, ← hgg]
      abel
    rw [e]
    exact sub_mem hedgeg (Submodule.mem_sup_right hrest')
  exact mem_pointBoundaries_of_push_mem t ht p hpush

theorem relativeClass_eq_smul_chartClass_collar {N : Type} [TopologicalSpace N] [T2Space N]
    {S : Set N} {m : ℕ} (z0 : Chains ℤ S (2 * m + 3 + 1 + 1))
    (z' : Chains ℤ N (2 * m + 3 + 1 + 1))
    (fc : C(ℝ≥0 × (Fin (2 * m + 3 + 1) → ℝ), S)) (hfc : IsOpenEmbedding fc)
    (x1 : N) (hx1 : (fc (1 / 4, 0)).1 = x1) (hx1S : x1 ∈ interior S)
    (g1 g2 : C(Fin (2 * m + 3 + 2) → ℝ, N))
    (hm1 : MapsTo g1 ({0}ᶜ : Set (Fin (2 * m + 3 + 2) → ℝ)) ({x1}ᶜ : Set N))
    (hm2 : MapsTo g2 ({0}ᶜ : Set (Fin (2 * m + 3 + 2) → ℝ)) ({x1}ᶜ : Set N))
    (hφg2 : (inclusion S).comp ((halfCoordinates fc).comp (cubeMap (2 * m + 3 + 2) (1 / 4))) =
      g2.comp (cubeMap (2 * m + 3 + 2) (1 / 4)))
    (κ sL : ℤ) (hsL : sL * sL = 1) (hchart : chartClass g2 x1 hm2 = sL • chartClass g1 x1 hm1)
    (hinc : push ℤ (inclusion S) (2 * m + 3 + 2) z0 - z' ∈ pointBoundaries x1 (2 * m + 3 + 1))
    (hz' : z' - κ • germChain g1 ∈ pointBoundaries x1 (2 * m + 3 + 1))
    (hx : boundary ℤ (2 * m + 3 + 1) z0 ∈
      supportedIn ℤ ({fc (1 / 4, 0)}ᶜ : Set S) (2 * m + 3 + 1)) :
    relativeClass z0 hx = (κ * sL) • chartClass (halfCoordinates fc) (fc (1 / 4, 0))
      (halfCoordinates_mapsTo fc hfc.injective) := by
  have hr : (0 : ℝ) < 1 / 4 := by norm_num
  have hcq : MapsTo (cubeMap (2 * m + 3 + 2) (1 / 4))
      ({0}ᶜ : Set (Fin (2 * m + 3 + 2) → ℝ)) ({0}ᶜ : Set _) :=
    mapsTo_compl_of_injective (isOpenEmbedding_cubeMap hr).injective cubeMap_zero
  set x2 : S := fc (1 / 4, 0) with hx2
  set φ : C(Fin (2 * m + 3 + 2) → ℝ, S) :=
    (halfCoordinates fc).comp (cubeMap (2 * m + 3 + 2) (1 / 4)) with hφ
  have hφm : MapsTo φ ({0}ᶜ : Set (Fin (2 * m + 3 + 2) → ℝ)) ({x2}ᶜ : Set S) :=
    (halfCoordinates_mapsTo fc hfc.injective).comp hcq
  have hgerm : germChain g2 - sL • germChain g1 ∈ pointBoundaries x1 (2 * m + 3 + 1) := by
    refine mem_pointBoundaries_of_relativeClass_eq sL (boundary_germChain g2 hm2)
      (boundary_germChain g1 hm1) ?_
    rw [← germClass_eq_relativeClass g2 hm2, ← germClass_eq_relativeClass g1 hm1]
    exact hchart
  have hcomp : MapsTo (g2.comp (cubeMap (2 * m + 3 + 2) (1 / 4)))
      ({0}ᶜ : Set (Fin (2 * m + 3 + 2) → ℝ)) ({x1}ᶜ : Set N) := fun y hy => hm2 (hcq hy)
  have hgermc : germChain (g2.comp (cubeMap (2 * m + 3 + 2) (1 / 4))) - germChain g2 ∈
      pointBoundaries x1 (2 * m + 3 + 1) := by
    have h := chartClass_comp_cubeMap g2 x1 hm2 (r := 1 / 4) hr hcomp
    have h' := mem_pointBoundaries_of_relativeClass_eq 1
      (boundary_germChain (g2.comp (cubeMap (2 * m + 3 + 2) (1 / 4))) hcomp)
      (boundary_germChain g2 hm2) (by
        rw [one_zsmul, ← germClass_eq_relativeClass _ hcomp,
          ← germClass_eq_relativeClass g2 hm2]
        exact h)
    rwa [one_zsmul] at h'
  have hfin : push ℤ (inclusion S) (2 * m + 3 + 2) (z0 - (κ * sL) • germChain φ) ∈
      pointBoundaries x2.1 (2 * m + 3 + 1) := by
    rw [hx1, map_sub, map_zsmul]
    have e1 : push ℤ (inclusion S) (2 * m + 3 + 2) (germChain φ) =
        germChain (g2.comp (cubeMap (2 * m + 3 + 2) (1 / 4))) := by
      rw [germChain, germChain, push_comp, hφg2]
    rw [e1]
    have e2 : push ℤ (inclusion S) (2 * m + 3 + 2) z0 -
          (κ * sL) • germChain (g2.comp (cubeMap (2 * m + 3 + 2) (1 / 4))) =
        (push ℤ (inclusion S) (2 * m + 3 + 2) z0 - z') + (z' - κ • germChain g1) -
          (κ * sL) • (germChain (g2.comp (cubeMap (2 * m + 3 + 2) (1 / 4))) - germChain g2) -
          (κ * sL) • (germChain g2 - sL • germChain g1) := by
      have e3 : κ * sL * sL = κ := by
        rw [mul_assoc, hsL, mul_one]
      rw [smul_sub, smul_sub, smul_smul, e3]
      abel
    rw [e2]
    exact sub_mem (sub_mem (add_mem hinc hz') (Submodule.smul_mem _ _ hgermc))
      (Submodule.smul_mem _ _ hgerm)
  have hφb : boundary ℤ (2 * m + 3 + 1) (germChain φ) ∈
      supportedIn ℤ ({x2}ᶜ : Set S) (2 * m + 3 + 1) := boundary_germChain φ hφm
  have hpb : z0 - (κ * sL) • germChain φ ∈ pointBoundaries x2 (2 * m + 3 + 1) := by
    refine mem_pointBoundaries_of_mem_interior (x := x2) (hx1 ▸ hx1S) _ ?_ hfin
    rw [map_sub, map_zsmul]
    exact sub_mem hx (Submodule.smul_mem _ _ hφb)
  have hcls : relativeClass z0 hx = (κ * sL) • relativeClass (germChain φ) hφb :=
    relativeClass_eq_of_mem_pointBoundaries _ hx hφb hpb
  have hcube1 : chartClass φ x2 hφm =
      chartClass (halfCoordinates fc) x2 (halfCoordinates_mapsTo fc hfc.injective) :=
    chartClass_comp_cubeMap (halfCoordinates fc) x2 (halfCoordinates_mapsTo fc hfc.injective)
      hr hφm
  rw [hcls, ← germClass_eq_relativeClass φ hφm]
  exact congrArg ((κ * sL) • ·) hcube1

end Novikov.WallSurgery.Odd
