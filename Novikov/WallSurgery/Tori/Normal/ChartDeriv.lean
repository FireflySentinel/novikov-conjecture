module

public import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

@[expose] public section

noncomputable section

open Set Function Topology Filter
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Tori

theorem injective_fderiv_affine {E F W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {a : E → W} {b : E → F →L[ℝ] W} {z : E} (ha : DifferentiableAt ℝ a z)
    (hb : DifferentiableAt ℝ b z) (s : E →L[ℝ] E) (D : E →L[ℝ] W) (hs : Injective s)
    (haD : fderiv ℝ a z = D.comp s) (hD : Injective (D.coprod (b z))) :
    Injective (fderiv ℝ (fun p : E × F => a p.1 + b p.1 p.2) (z, 0)) := by
  have h₁ : HasFDerivAt (fun p : E × F => a p.1) ((D.comp s).comp (ContinuousLinearMap.fst ℝ E F))
      (z, 0) := by
    have h : HasFDerivAt a (D.comp s) z := haD ▸ ha.hasFDerivAt
    exact h.comp (z, (0 : F)) hasFDerivAt_fst
  have h₂ : HasFDerivAt (fun p : E × F => b p.1)
      ((fderiv ℝ b z).comp (ContinuousLinearMap.fst ℝ E F)) (z, 0) :=
    hb.hasFDerivAt.comp (z, (0 : F)) hasFDerivAt_fst
  have h := h₁.add (h₂.clm_apply hasFDerivAt_snd)
  have e : ∀ w : E × F, fderiv ℝ (fun p : E × F => a p.1 + b p.1 p.2) (z, 0) w =
      D.coprod (b z) (s w.1, w.2) := by
    intro w
    refine (DFunLike.congr_fun h.fderiv w).trans ?_
    change D (s w.1) + (b z w.2 + fderiv ℝ b z w.1 0) = D (s w.1) + b z w.2
    rw [map_zero, add_zero]
  intro u v huv
  rw [e, e] at huv
  have h := hD huv
  exact Prod.ext (hs (Prod.ext_iff.1 h).1) (Prod.ext_iff.1 h).2

section Chart

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

def coordInteriorChart (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M] (x₀ : M) :
    OpenPartialHomeomorph M E where
  toFun := extChartAt I x₀
  invFun := (extChartAt I x₀).symm
  source := (extChartAt I x₀).source ∩ extChartAt I x₀ ⁻¹' interior (extChartAt I x₀).target
  target := interior (extChartAt I x₀).target
  map_source' _ hx := hx.2
  map_target' z hz := ⟨(extChartAt I x₀).map_target (interior_subset hz), by
    change extChartAt I x₀ ((extChartAt I x₀).symm z) ∈ interior (extChartAt I x₀).target
    rwa [(extChartAt I x₀).right_inv (interior_subset hz)]⟩
  left_inv' _ hx := (extChartAt I x₀).left_inv hx.1
  right_inv' _ hz := (extChartAt I x₀).right_inv (interior_subset hz)
  open_source := (continuousOn_extChartAt x₀).isOpen_inter_preimage
    (isOpen_extChartAt_source x₀) isOpen_interior
  open_target := isOpen_interior
  continuousOn_toFun := (continuousOn_extChartAt x₀).mono inter_subset_left
  continuousOn_invFun := (continuousOn_extChartAt_symm x₀).mono interior_subset

theorem mem_interiorChart_source {x₀ : M} (hx₀ : I.IsInteriorPoint x₀) :
    x₀ ∈ (coordInteriorChart I x₀).source :=
  ⟨mem_extChartAt_source x₀, (ModelWithCorners.isInteriorPoint_iff (I := I)).1 hx₀⟩

theorem contMDiffOn_interiorChart_symm (x₀ : M) :
    ContMDiffOn 𝓘(ℝ, E) I ∞ (coordInteriorChart I x₀).symm (coordInteriorChart I x₀).target :=
  (contMDiffOn_extChartAt_symm x₀).mono interior_subset

theorem exists_fderiv_comp_interiorChart_symm {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] {x₀ : M} (hx₀ : I.IsInteriorPoint x₀) {f : M → W}
    (hf : MDifferentiableAt I 𝓘(ℝ, W) f x₀) :
    ∃ s : E →L[ℝ] E, Injective s ∧ fderiv ℝ (f ∘ (coordInteriorChart I x₀).symm)
      (coordInteriorChart I x₀ x₀) =
        (show E →L[ℝ] W from mfderiv I 𝓘(ℝ, W) f x₀).comp s := by
  set C := coordInteriorChart I x₀ with hC
  have hx : x₀ ∈ C.source := mem_interiorChart_source hx₀
  have hcx : C x₀ ∈ C.target := C.map_source hx
  have hsymm : MDifferentiableAt 𝓘(ℝ, E) I C.symm (C x₀) :=
    ((contMDiffOn_interiorChart_symm x₀).contMDiffAt (C.open_target.mem_nhds hcx)).mdifferentiableAt
      (by simp)
  have h₁ : C.symm (C x₀) = x₀ := C.left_inv hx
  refine ⟨mfderiv 𝓘(ℝ, E) I C.symm (C x₀), ?_, ?_⟩
  · have h₂ : MDifferentiableAt I 𝓘(ℝ, E) (extChartAt I x₀) (C.symm (C x₀)) := by
      rw [h₁]
      exact mdifferentiableAt_extChartAt (mem_chart_source H x₀)
    have h := mfderiv_comp (C x₀) h₂ hsymm
    have he : extChartAt I x₀ ∘ C.symm =ᶠ[𝓝 (C x₀)] id := by
      filter_upwards [C.open_target.mem_nhds hcx] with z hz
      exact C.right_inv hz
    rw [he.mfderiv_eq, mfderiv_id] at h
    intro u v huv
    have hu := DFunLike.congr_fun h u
    have hv := DFunLike.congr_fun h v
    change u = mfderiv I 𝓘(ℝ, E) (extChartAt I x₀) (C.symm (C x₀))
      (mfderiv 𝓘(ℝ, E) I C.symm (C x₀) u) at hu
    change v = mfderiv I 𝓘(ℝ, E) (extChartAt I x₀) (C.symm (C x₀))
      (mfderiv 𝓘(ℝ, E) I C.symm (C x₀) v) at hv
    exact hu.trans ((congrArg _ huv).trans hv.symm)
  · have h₂ : MDifferentiableAt I 𝓘(ℝ, W) f (C.symm (C x₀)) := by rwa [h₁]
    have h := mfderiv_comp (C x₀) h₂ hsymm
    rw [mfderiv_eq_fderiv] at h
    refine h.trans ?_
    rw [h₁]
    rfl

omit [IsManifold I ∞ M] in
theorem injective_mfderiv_of_leftInverse {E' H' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {N : Type*}
    [TopologicalSpace N] [ChartedSpace H' N] {f : M → N} {g : N → M} {x : M}
    (hf : MDifferentiableAt I J f x) (hg : MDifferentiableAt J I g (f x))
    (h : g ∘ f =ᶠ[𝓝 x] id) : Injective (mfderiv I J f x) := by
  have hc := mfderiv_comp x hg hf
  rw [h.mfderiv_eq, mfderiv_id] at hc
  intro u v huv
  have hu := DFunLike.congr_fun hc u
  have hv := DFunLike.congr_fun hc v
  change u = mfderiv J I g (f x) (mfderiv I J f x u) at hu
  change v = mfderiv J I g (f x) (mfderiv I J f x v) at hv
  exact hu.trans ((congrArg _ huv).trans hv.symm)

end Chart

end Novikov.WallSurgery.Tori
