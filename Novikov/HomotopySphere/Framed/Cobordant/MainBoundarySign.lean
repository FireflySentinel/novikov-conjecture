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

theorem hτ1 {n : ℕ} {M₀ M₁ : OrientedHomotopySphere.{u} n} (c : HCobordism M₀ M₁)
    (F : FramedEmbedding M₀ (n + 2)) :
    haveI : NeZero (n + (n + 2)) := ⟨by omega⟩;
    let i₀ : M₀.space → c.total := (⇑c.inl);
    let i₁ : M₁.space → c.total := (⇑c.inr);
    let j₀ : M₀.space → Fin (n + (n + 2)) → ℝ := (fun x => F.cubeTube (x, 0));
    ∀ (E : Framed.CollaredEmbedding n (n + (n + 2)) i₀ i₁ j₀),
    let T : ((Fin (n + (n + 2)) → ℝ) × ℝ) ≃L[ℝ] (AmbientSpace (n + (n + 2))) := (ambientEquiv (n + (n + 2)));
    let yV : (AmbientSpace (n + (n + 2))) →L[ℝ] (Fin (n + (n + 2)) → ℝ) := ((ContinuousLinearMap.fst ℝ _ ℝ).comp (T.symm : (AmbientSpace (n + (n + 2))) →L[ℝ] (Fin (n + (n + 2)) → ℝ) × ℝ));
    let ek : EuclideanSpace ℝ (Fin (n + 2)) ≃L[ℝ] (Fin (n + 2) → ℝ) := (EuclideanSpace.equiv (Fin (n + 2)) ℝ);
    ∀ (B : c.total → EuclideanSpace ℝ (Fin (n + 2)) →L[ℝ] (AmbientSpace (n + (n + 2)))),
    let b₁ : M₁.space → (Fin (n + 2) → ℝ) →L[ℝ] (Fin (n + (n + 2)) → ℝ) := (fun x =>
    yV.comp ((B (i₁ x)).comp
      (ek.symm : (Fin (n + 2) → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (n + 2)))));
    let S := (appendCoordinates n (n + 2));
    let e₁ : M₁.space ≃ₜ range E.j₁ := ((E.contMDiff_j₁.continuous.isClosedEmbedding E.injective_j₁).isEmbedding.toHomeomorph);
    haveI : CompactSpace (range E.j₁) := e₁.compactSpace;
    let N₁ := (transported M₁ e₁);
    let γu : ℤ := (relativeGeneratorSign.{u} n);
    let s₁ : M₁.space → ℤ := (fun x =>
    chartSign N₁ (transportChart M₁ e₁ (chartAt (Fin n → ℝ) x)) (e₁ x)
        (mem_transportChart_source M₁ e₁ (mem_chart_source _ x)) *
      (SignType.sign (Framed.splitDet S (Framed.chartDeriv E.j₁ (chartAt (Fin n → ℝ) x) x)
        (b₁ x)) : ℤ));
    let τ : range E.j₁ → ℤ := (fun z => γu * s₁ (e₁.symm z));
    let z₁ := (fundamentalCycle M₁ e₁);
    ∀ (Tw : (m : ℕ) → Chains ℤ (range E.j₁) m →ₗ[ℤ] Chains ℤ (range E.j₁) m),
    let tw := (Tw n);
    let z₁' := (tw z₁);
    ∀ (hz₁'mem : z₁' ∈ (singularComplex ℤ (range E.j₁)).cycles n),
    ∀ (_ : ∀ z : range E.j₁, pointClass n z₁' hz₁'mem z =
      τ z • pointClass n z₁ (fundamentalCycle_mem M₁ e₁) z),
    ∀ (_ : (singularComplex ℤ (range E.j₁)).cycleClass z₁ (fundamentalCycle_mem M₁ e₁) =
      (singularComplex ℤ (range E.j₁)).cycleClass z₁' hz₁'mem),
    ∀ z : range E.j₁, τ z = 1 := by
  have : NeZero (n + (n + 2)) := ⟨by omega⟩
  intro _ _ _ E _ _ _ _ _ _ e₁ _ _ _ τ z₁ _ _ z₁' hz₁'mem htwpoint hz11
  have : CompactSpace (range E.j₁) := e₁.compactSpace
  intro z
  set x := e₁.symm z with hx
  set φ := chartAt (Fin n → ℝ) x with hφ
  have hzφ : z ∈ (transportChart M₁ e₁ φ).source := by
    have h := mem_transportChart_source M₁ e₁ (mem_chart_source (Fin n → ℝ) x)
    rwa [hx, e₁.apply_symm_apply] at h
  obtain ⟨ρ₀, hρ₀, hbox, g, hg, hg0, hgv, hgm, hcl⟩ := exists_box M₁ e₁
    (transportChart M₁ e₁ φ) z hzφ univ isOpen_univ (mem_univ _)
  have h1 := htwpoint z
  have h2 : pointClass n z₁' hz₁'mem z = pointClass n z₁ (fundamentalCycle_mem M₁ e₁) z := by
    unfold pointClass
    rw [hz11]
  rw [h2] at h1
  change pointClass n z₁ _ z = _ at hcl
  rw [hcl] at h1
  set σz := chartSign (transported M₁ e₁) (transportChart M₁ e₁ φ) z hzφ with hσz
  have hσu : IsUnit σz := isUnit_chartSign _ _ _ _
  set std := (Relative.inducedMap ℤ ({0}ᶜ : Set (Fin n → ℝ)) ({z}ᶜ : Set (range E.j₁)) g
    hgm).homologyMap n (localStandardClass n) with hstd
  have hfree : ∀ m : ℤ, m • std = 0 → m = 0 := by
    intro m hm
    have hq : (Relative.inducedMap ℤ ({0}ᶜ : Set (Fin n → ℝ)) ({z}ᶜ : Set (range E.j₁)) g
        hgm).QuasiIso := by
      refine relativeExcision_of_preimage g (Set.ext fun u => ?_) hgm isOpen_compl_singleton hg
        (eq_univ_of_forall fun w => ?_)
      · exact ⟨fun hu h => hu (hg.injective (h.trans hg0.symm)),
          fun hu h => hu (by rw [mem_singleton_iff] at h; rw [h]; exact hg0)⟩
      · by_cases hw : w = z
        · exact Or.inl ⟨0, hg0.trans hw.symm⟩
        · exact Or.inr hw
    rw [hstd, ← map_zsmul] at hm
    have h3 := (hq n).1 (hm.trans (map_zero _).symm)
    have h4 := congrArg (RealLocalHomology.Cycles.topEquiv n) h3
    rwa [map_zsmul, map_zero, localStandardClass, LinearEquiv.apply_symm_apply,
      smul_eq_mul, mul_one] at h4
  have h3 : ((1 - τ z) * σz) • std = 0 := by
    rw [sub_mul, one_mul, sub_smul, mul_smul]
    exact sub_eq_zero.2 h1
  have h4 := hfree _ h3
  rcases mul_eq_zero.1 h4 with h | h
  · exact (sub_eq_zero.1 h).symm
  · exact absurd h hσu.ne_zero

end CobordantStep

end Novikov.HomotopySphere
