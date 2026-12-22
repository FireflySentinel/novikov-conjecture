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

theorem htwpoint {n : ℕ} {M₀ M₁ : OrientedHomotopySphere.{u} n} (c : HCobordism M₀ M₁)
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
    ∀ (_ : IsLocallyConstant τ),
    let z₁ := (fundamentalCycle M₁ e₁);
    ∀ (Tw : (m : ℕ) → Chains ℤ (range E.j₁) m →ₗ[ℤ] Chains ℤ (range E.j₁) m),
    ∀ (_ : ∀ (m : ℕ) (σ : SingularSimplex (range E.j₁) m) (a : ℤ),
      Tw m (Finsupp.single σ a) = τ (σ (vertex 0)) • Finsupp.single σ a),
    let tw := (Tw n);
    let z₁' := (tw z₁);
    ∀ (hz₁'mem : z₁' ∈ (singularComplex ℤ (range E.j₁)).cycles n),
    ∀ z : range E.j₁, pointClass n z₁' hz₁'mem z =
      τ z • pointClass n z₁ (fundamentalCycle_mem M₁ e₁) z := by
  have : NeZero (n + (n + 2)) := ⟨by omega⟩
  intro _ _ _ E T _ _ _ _ _ e₁ _ _ _ τ hτlc z₁ Tw hTw tw z₁' hz₁'mem
  have : CompactSpace (range E.j₁) := e₁.compactSpace
  have htw : tw = (Tw n) := rfl
  set f : c.total → (AmbientSpace (n + (n + 2))) := fun w => T (E.embed w)
  intro z
  set π := (Chains.supportedComplex ℤ ({z}ᶜ : Set (range E.j₁))).projection with hπ
  have h : ∀ a : Chains ℤ (range E.j₁) n, π.f n (tw a) = τ z • π.f n a := by
    intro a
    have h : (π.f n).comp tw = τ z • π.f n := by
      refine Chains.hom_ext fun σ => ?_
      change π.f n (tw (Finsupp.single σ 1)) = τ z • π.f n (Chains.generator σ)
      rw [htw]
      refine (congrArg (π.f n) (hTw n σ 1)).trans (((π.f n).map_smul _ _).trans ?_)
      change τ (σ (vertex 0)) • π.f n (Chains.generator σ) = τ z • π.f n (Chains.generator σ)
      by_cases hz : z ∈ range σ
      · obtain ⟨t, ht⟩ := hz
        rw [show τ (σ (vertex 0)) = τ z by
          rw [← ht]
          exact (hτlc.comp_continuous σ.continuous).apply_eq_of_preconnectedSpace _ _]
      · have h0 : π.f n (Chains.generator σ) = 0 := by
          have hs : Chains.generator σ ∈ Chains.supportedIn ℤ ({z}ᶜ : Set (range E.j₁)) n := by
            have h1 : MapsTo σ univ ({z}ᶜ : Set (range E.j₁)) := fun t _ ht => hz ⟨t, ht⟩
            have h2 := Chains.push_supportedIn ℤ σ h1 n (Chains.mem_supportedIn_univ
              (Chains.generator (ContinuousMap.id (Simplex n))))
            have h3 : Chains.push ℤ σ n (Chains.generator (ContinuousMap.id (Simplex n))) =
                Chains.generator σ := by
              rw [Chains.push_generator, ContinuousMap.comp_id]
            exact h3 ▸ h2
          exact (Submodule.Quotient.mk_eq_zero _).2 hs
        rw [h0, smul_zero, smul_zero]
    exact DFunLike.congr_fun h a
  unfold pointClass
  change (Relative.complex ℤ ({z}ᶜ : Set (range E.j₁))).cycleClass (π.f n z₁')
      (π.maps_cycles hz₁'mem) =
    τ z • (Relative.complex ℤ ({z}ᶜ : Set (range E.j₁))).cycleClass (π.f n z₁)
      (π.maps_cycles (fundamentalCycle_mem M₁ e₁))
  exact congrArg ((Relative.complex ℤ ({z}ᶜ : Set (range E.j₁))).quotientMap n)
    (show (⟨π.f n z₁', π.maps_cycles hz₁'mem⟩ :
        (Relative.complex ℤ ({z}ᶜ : Set (range E.j₁))).cycles n) =
      τ z • ⟨π.f n z₁, π.maps_cycles (fundamentalCycle_mem M₁ e₁)⟩ from
        Subtype.ext (h z₁)) |>.trans (map_zsmul _ _ _)

end CobordantStep

end Novikov.HomotopySphere
