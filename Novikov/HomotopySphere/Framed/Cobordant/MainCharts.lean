module

public import Novikov.HomotopySphere.Framed.Cobordant.MainBase

@[expose] public section

noncomputable section

open Set Function Metric Topology Filter Module
open scoped Manifold ContDiff RealInnerProductSpace
open CategoryTheory AlgebraicTopology
open OAI.Topology.SingularHomology
open OAI.AlgebraicGeometry.CycleClass.Geometric

namespace Novikov.HomotopySphere

universe u


open SmoothCobordism (closedModel CompactManifold IsSmoothOpenEmbedding)

namespace CobordantStep

set_option maxHeartbeats 40000000

theorem hchartint {n : ℕ} {M₀ M₁ : OrientedHomotopySphere.{u} n} (c : HCobordism M₀ M₁)
    (_ : FramedEmbedding M₀ (n + 2)) :
    haveI : NeZero (n + (n + 2)) := ⟨by omega⟩;
    ∀ (_ : IsClosed ((manifoldModel (n + 1)).boundary c.total)),
    ∀ y : c.total, y ∉ (manifoldModel (n + 1)).boundary c.total →
      ∃ r > (0 : ℝ), ball (extChartAt (manifoldModel (n + 1)) y y) r ⊆
          (extChartAt (manifoldModel (n + 1)) y).target ∩
            interior (range (manifoldModel (n + 1))) ∧
        ∀ a ∈ ball (extChartAt (manifoldModel (n + 1)) y y) r,
          (extChartAt (manifoldModel (n + 1)) y).symm a ∉
            (manifoldModel (n + 1)).boundary c.total := by
  have : NeZero (n + (n + 2)) := ⟨by omega⟩
  intro hbclosed y hy
  set ψ := extChartAt (manifoldModel (n + 1)) y with hψ
  have hint : ψ y ∈ interior (range (manifoldModel (n + 1))) := by
    have h : (manifoldModel (n + 1)).IsInteriorPoint y := by
      rcases (manifoldModel (n + 1)).isInteriorPoint_or_isBoundaryPoint y with h | h
      · exact h
      · exact absurd h hy
    exact h
  have hopen : IsOpen (ψ.target ∩ interior (range (manifoldModel (n + 1)))) := by
    have e : ψ.target ∩ interior (range (manifoldModel (n + 1))) =
        interior (range (manifoldModel (n + 1))) ∩ (manifoldModel (n + 1)).symm ⁻¹'
          (chartAt (ManifoldHalfSpace (n + 1)) y).target := by
      rw [hψ, extChartAt_target]
      ext a
      exact ⟨fun h => ⟨h.2, h.1.1⟩, fun h => ⟨⟨h.2, interior_subset h.1⟩, h.1⟩⟩
    rw [e]
    exact isOpen_interior.inter ((chartAt (ManifoldHalfSpace (n + 1)) y).open_target.preimage
      (manifoldModel (n + 1)).continuous_symm)
  have hmem : ψ y ∈ ψ.target ∩ interior (range (manifoldModel (n + 1))) :=
    ⟨mem_extChartAt_target y, hint⟩
  have hsymm : ∀ᶠ a in 𝓝 (ψ y), ψ.symm a ∉ (manifoldModel (n + 1)).boundary c.total := by
    have hc : ContinuousAt ψ.symm (ψ y) :=
      continuousAt_extChartAt_symm'' (mem_extChartAt_target y)
    refine hc.preimage_mem_nhds (hbclosed.isOpen_compl.mem_nhds ?_)
    rw [hψ, extChartAt_to_inv]
    exact hy
  obtain ⟨r, hr, h⟩ := Metric.mem_nhds_iff.1 (inter_mem (hopen.mem_nhds hmem) hsymm)
  exact ⟨r, hr, fun a ha => (h ha).1, fun a ha => (h ha).2⟩

theorem hparamD {n : ℕ} {M₀ M₁ : OrientedHomotopySphere.{u} n} (c : HCobordism M₀ M₁)
    (F : FramedEmbedding M₀ (n + 2)) :
    haveI : NeZero (n + (n + 2)) := ⟨by omega⟩;
    ∀ (_ : (∞ : WithTop ℕ∞) ≠ 0),
    let i₀ : M₀.space → c.total := (⇑c.inl);
    let i₁ : M₁.space → c.total := (⇑c.inr);
    let j₀ : M₀.space → Fin (n + (n + 2)) → ℝ := (fun x => F.cubeTube (x, 0));
    ∀ (E : Framed.CollaredEmbedding n (n + (n + 2)) i₀ i₁ j₀),
    let T : ((Fin (n + (n + 2)) → ℝ) × ℝ) ≃L[ℝ] (AmbientSpace (n + (n + 2))) := (ambientEquiv (n + (n + 2)));
    let f : c.total → (AmbientSpace (n + (n + 2))) := (fun w => T (E.embed w));
    ∀ (_ : ContMDiff (manifoldModel (n + 1)) 𝓘(ℝ, (AmbientSpace (n + (n + 2)))) ∞ f),
    let D : c.total → (Fin (n + 1) → ℝ) →L[ℝ] (AmbientSpace (n + (n + 2))) := (fun w =>
    mfderiv (manifoldModel (n + 1)) 𝓘(ℝ, (AmbientSpace (n + (n + 2)))) f w);
    ∀ (_ : ∀ w (v : TangentSpace (manifoldModel (n + 1)) w),
      mfderiv (manifoldModel (n + 1)) 𝓘(ℝ, (AmbientSpace (n + (n + 2)))) f w v = 0 → v = 0),
    ∀ (y : c.total) (a : Fin (n + 1) → ℝ),
      a ∈ (extChartAt (manifoldModel (n + 1)) y).target ∩
        interior (range (manifoldModel (n + 1))) →
      DifferentiableAt ℝ (f ∘ (extChartAt (manifoldModel (n + 1)) y).symm) a ∧
      LinearMap.range (fderiv ℝ (f ∘ (extChartAt (manifoldModel (n + 1)) y).symm) a).toLinearMap =
        LinearMap.range (D ((extChartAt (manifoldModel (n + 1)) y).symm a)).toLinearMap ∧
      Function.Injective (fderiv ℝ (f ∘ (extChartAt (manifoldModel (n + 1)) y).symm) a) := by
  have : NeZero (n + (n + 2)) := ⟨by omega⟩
  intro h1inf _ _ _ _ _ f hfs D hfimm y a ha
  set ψ := extChartAt (manifoldModel (n + 1)) y with hψ
  have hsymm : ContMDiffOn 𝓘(ℝ, Fin (n + 1) → ℝ) (manifoldModel (n + 1)) ∞ ψ.symm ψ.target :=
    contMDiffOn_extChartAt_symm y
  have htn : ψ.target ∈ 𝓝 a := by
    refine Filter.mem_of_superset (isOpen_interior.mem_nhds ha.2 |> fun h =>
      inter_mem ?_ h) (show (manifoldModel (n + 1)).symm ⁻¹'
        (chartAt (ManifoldHalfSpace (n + 1)) y).target ∩
          interior (range (manifoldModel (n + 1))) ⊆ ψ.target from fun b hb => by
        rw [hψ, extChartAt_target]
        exact ⟨hb.1, interior_subset hb.2⟩)
    refine (manifoldModel (n + 1)).continuous_symm.continuousAt.preimage_mem_nhds
      ((chartAt (ManifoldHalfSpace (n + 1)) y).open_target.mem_nhds ?_)
    have h := ha.1
    rw [hψ, extChartAt_target] at h
    exact h.1
  have hdiff : DifferentiableAt ℝ (f ∘ ψ.symm) a :=
    ((contMDiffOn_iff_contDiffOn.1 (hfs.comp_contMDiffOn hsymm)).contDiffAt htn).differentiableAt
      h1inf
  set w := ψ.symm a with hw
  have hws : w ∈ ψ.source := ψ.map_target ha.1
  have hψw : ψ w = a := ψ.right_inv ha.1
  have hmem : ψ ⁻¹' ψ.target ∈ 𝓝 w := by
    filter_upwards [(isOpen_extChartAt_source y).mem_nhds hws] with b hb
    exact ψ.map_source hb
  have h1 : ∀ v : TangentSpace (manifoldModel (n + 1)) w,
      fderiv ℝ (f ∘ ψ.symm) a (mfderiv (manifoldModel (n + 1)) 𝓘(ℝ, Fin (n + 1) → ℝ) ψ w v) =
        D w v := by
    intro v
    have h := Framed.fderivWithin_comp_mfderiv_extChartAt hfs hws hsymm (ψ.map_source hws)
      hmem v
    rw [← hψ, hψw, fderivWithin_of_mem_nhds htn] at h
    exact h
  have hinv := isInvertible_mfderiv_extChartAt (I := manifoldModel (n + 1)) (x := y) (y := w) hws
  have hsurj : ∀ b : Fin (n + 1) → ℝ, ∃ v : TangentSpace (manifoldModel (n + 1)) w,
      mfderiv (manifoldModel (n + 1)) 𝓘(ℝ, Fin (n + 1) → ℝ) ψ w v = b := fun b =>
    hinv.bijective.2 b
  refine ⟨hdiff, ?_, ?_⟩
  · ext z
    constructor
    · rintro ⟨b, rfl⟩
      obtain ⟨v, hv⟩ := hsurj b
      refine ⟨v, ?_⟩
      change D w v = fderiv ℝ (f ∘ ψ.symm) a b
      rw [← hv]
      exact (h1 v).symm
    · rintro ⟨v, rfl⟩
      exact ⟨_, h1 v⟩
  · refine (injective_iff_map_eq_zero _).2 fun b hb => ?_
    obtain ⟨v, rfl⟩ := hsurj b
    rw [h1] at hb
    rw [hfimm w v hb, map_zero]
    rfl

end CobordantStep

end Novikov.HomotopySphere
