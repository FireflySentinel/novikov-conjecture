module

public import Novikov.WallSurgery.Normal.Frame
public import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

@[expose] public section

noncomputable section

open Set Function Metric Filter Topology TopologicalSpace Module
open scoped Manifold ContDiff RealInnerProductSpace

namespace Novikov.WallSurgery.Normal

universe u v

section Diffeo

variable {E H E' H' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'} {Y M : Type*} [TopologicalSpace Y]
  [ChartedSpace H Y] [TopologicalSpace M] [ChartedSpace H' M]

theorem exists_partialDiffeomorph {f : Y → M} {y : Y} (hf : IsLocalDiffeomorphAt I J ∞ f y) :
    ∃ Φ : PartialDiffeomorph I J Y M ∞, y ∈ Φ.source ∧ EqOn f Φ.toFun Φ.source := by
  refine ⟨hf.localInverse.symm, hf.localInverse_mem_target, fun z hz => ?_⟩
  set inv := hf.localInverse with hinv
  have h₁ : inv.toPartialEquiv.symm z ∈ inv.source := inv.toPartialEquiv.map_target hz
  have h₂ : inv (inv.toPartialEquiv.symm z) = z := inv.toPartialEquiv.right_inv hz
  change f z = inv.toPartialEquiv.symm z
  conv_lhs => rw [← h₂]
  exact hf.localInverse_right_inv h₁

theorem isLocalDiffeomorphAt_codRestrict {f : Y → M} {y : Y} (hf : IsLocalDiffeomorphAt I J ∞ f y)
    (U : Opens M) (h : ∀ y, f y ∈ U) :
    IsLocalDiffeomorphAt I J ∞ (fun y => (⟨f y, h y⟩ : U)) y := by
  obtain ⟨Φ, hy, he⟩ := exists_partialDiffeomorph hf
  let Ψ : PartialDiffeomorph I J Y U ∞ := {
    toFun := fun y => ⟨f y, h y⟩
    invFun := fun u => Φ.invFun u.1
    source := Φ.source
    target := Subtype.val ⁻¹' Φ.target
    map_source' := fun z hz => by
      change f z ∈ Φ.target
      rw [he hz]
      exact Φ.map_source' hz
    map_target' := fun u hu => Φ.map_target' hu
    left_inv' := fun z hz => by
      change Φ.invFun (f z) = z
      rw [he hz]
      exact Φ.left_inv' hz
    right_inv' := fun u hu => by
      refine Subtype.ext ?_
      change f (Φ.invFun u.1) = u.1
      rw [he (Φ.map_target' hu)]
      exact Φ.right_inv' hu
    open_source := Φ.open_source
    open_target := Φ.open_target.preimage continuous_subtype_val
    contMDiffOn_toFun := fun z hz => by
      have h₁ : ContMDiffWithinAt I J ∞ f Φ.source z :=
        (Φ.contMDiffOn_toFun z hz).congr (fun w hw => he hw) (he hz)
      exact (ContMDiffWithinAt.subtypeVal_comp_iff _ _ _ _).1 h₁
    contMDiffOn_invFun :=
      Φ.contMDiffOn_invFun.comp contMDiff_subtype_val.contMDiffOn fun u hu => hu }
  exact Ψ.isLocalDiffeomorphAt I J ∞ hy

theorem isLocalDiffeomorphAt_prodMap {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace G] {F' G' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
    [TopologicalSpace G'] {I' : ModelWithCorners ℝ F G} {J' : ModelWithCorners ℝ F' G'}
    {Y' M' : Type*} [TopologicalSpace Y'] [ChartedSpace G Y'] [TopologicalSpace M']
    [ChartedSpace G' M'] {f : Y → M} {g : Y' → M'} {y : Y} {y' : Y'}
    (hf : IsLocalDiffeomorphAt I J ∞ f y) (hg : IsLocalDiffeomorphAt I' J' ∞ g y') :
    IsLocalDiffeomorphAt (I.prod I') (J.prod J') ∞ (Prod.map f g) (y, y') := by
  obtain ⟨Φ, hy, he⟩ := exists_partialDiffeomorph hf
  obtain ⟨Ψ, hy', he'⟩ := exists_partialDiffeomorph hg
  let Θ : PartialDiffeomorph (I.prod I') (J.prod J') (Y × Y') (M × M') ∞ := {
    toFun := Prod.map f g
    invFun := Prod.map Φ.invFun Ψ.invFun
    source := Φ.source ×ˢ Ψ.source
    target := Φ.target ×ˢ Ψ.target
    map_source' := fun z hz => by
      refine ⟨?_, ?_⟩
      · change f z.1 ∈ Φ.target
        rw [he hz.1]
        exact Φ.map_source' hz.1
      · change g z.2 ∈ Ψ.target
        rw [he' hz.2]
        exact Ψ.map_source' hz.2
    map_target' := fun z hz => ⟨Φ.map_target' hz.1, Ψ.map_target' hz.2⟩
    left_inv' := fun z hz => by
      refine Prod.ext ?_ ?_
      · change Φ.invFun (f z.1) = z.1
        rw [he hz.1]
        exact Φ.left_inv' hz.1
      · change Ψ.invFun (g z.2) = z.2
        rw [he' hz.2]
        exact Ψ.left_inv' hz.2
    right_inv' := fun z hz => by
      refine Prod.ext ?_ ?_
      · change f (Φ.invFun z.1) = z.1
        rw [he (Φ.map_target' hz.1)]
        exact Φ.right_inv' hz.1
      · change g (Ψ.invFun z.2) = z.2
        rw [he' (Ψ.map_target' hz.2)]
        exact Ψ.right_inv' hz.2
    open_source := Φ.open_source.prod Ψ.open_source
    open_target := Φ.open_target.prod Ψ.open_target
    contMDiffOn_toFun := (Φ.contMDiffOn_toFun.congr he).prodMap (Ψ.contMDiffOn_toFun.congr he')
    contMDiffOn_invFun := Φ.contMDiffOn_invFun.prodMap Ψ.contMDiffOn_invFun }
  exact Θ.isLocalDiffeomorphAt (I.prod I') (J.prod J') ∞ ⟨hy, hy'⟩

end Diffeo

end Novikov.WallSurgery.Normal
