module

public import Novikov.WallSurgery.Tori.Signature.NullFillingAssembly

@[expose] public section

noncomputable section

open CategoryTheory Set Function Topology TopologicalSpace
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
  OAI.AlgebraicGeometry.CycleClass.Geometric Novikov.LefschetzDuality Novikov.CollarPinch
open scoped Manifold ContDiff unitInterval NNReal

namespace Novikov.WallSurgery.Tori

theorem exists_generator_of_dense_closed {m : ℕ} {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (Fin (m + 2) → ℝ) M] (u : Chains ℤ M (m + 2))
    (hu : u ∈ (singularComplex ℤ M).cycles (m + 2)) (S : Set M) (hS : Dense S)
    (h : ∀ x ∈ S, ∃ e : Relative.Homology ℤ ({x}ᶜ : Set M) (m + 2) ≃ₗ[ℤ] ℤ,
      e (pointClass (m + 2) u hu x) = 1) (x : M) :
    ∃ e : Relative.Homology ℤ ({x}ᶜ : Set M) (m + 2) ≃ₗ[ℤ] ℤ,
      e (pointClass (m + 2) u hu x) = 1 := by
  have : T2Space (TopCat.of M) := inferInstanceAs (T2Space M)
  have hb : boundary ℤ (m + 1) u = 0 := ((singularComplex ℤ M).mem_cycles_succ (m + 1) u).1 hu
  let A : Set (TopCat.of M) := ∅
  have : ChartedSpace (Fin (m + 2) → ℝ) (↥(Aᶜ)) := by
    have e : (↥(Aᶜ)) ≃ₜ M := (Homeomorph.setCongr (compl_empty (α := M))).trans
      (Homeomorph.Set.univ M)
    let : ChartedSpace M (↥(Aᶜ)) := e.toOpenPartialHomeomorph.singletonChartedSpace rfl
    exact ChartedSpace.comp (Fin (m + 2) → ℝ) M (↥(Aᶜ))
  have hc : ∀ y ∉ A, boundary ℤ (m + 1) u ∈ supportedIn ℤ ({y}ᶜ : Set M) (m + 1) :=
    fun _ _ => hb ▸ zero_mem _
  have hcA : boundary ℤ (m + 1) u ∈ supportedIn ℤ A (m + 1) := hb ▸ zero_mem _
  have e (y : M) (hy : y ∉ A) :
      ManifoldCollar.integralRelativeChainClass (W := TopCat.of M) u ({y}ᶜ : Set M) (hc y hy) =
        pointClass (m + 2) u hu y := by
    unfold ManifoldCollar.integralRelativeChainClass pointClass
    exact (ChainMap.homologyMap_cycleClass _ _).symm
  obtain ⟨N, hN, hn⟩ := exists_nhds_generator_iff (W := TopCat.of M) (A := A) isClosed_empty u hc
    hcA x (notMem_empty x)
  obtain ⟨y, hyN, hyS⟩ := mem_closure_iff_nhds.1 (hS x) N hN
  obtain ⟨hy, hiff⟩ := hn y hyN
  obtain ⟨φ, hφ⟩ := h y hyS
  obtain ⟨φ', hφ'⟩ := hiff.1 ⟨φ, (congrArg φ (e y hy)).trans hφ⟩
  exact ⟨φ', (congrArg φ' (e x (notMem_empty x))).symm.trans hφ'⟩

theorem quasiIso_of_open_nhds {M N : Type} [TopologicalSpace M] [T1Space M] [TopologicalSpace N]
    [T1Space N] (f : C(M, N)) (v : M) (U : Set M) (hU : IsOpen U) (hv : v ∈ U)
    (hf : IsOpenEmbedding fun q : U => f q.1) (hfv : ∀ q, f q = f v → q = v) :
    (Relative.inducedMap ℤ ({v}ᶜ : Set M) ({f v}ᶜ : Set N) f
      (fun q hq e => hq (hfv q e))).QuasiIso := by
  let i : C(U, M) := ⟨Subtype.val, continuous_subtype_val⟩
  let g : C(U, N) := f.comp i
  have hmi : MapsTo i (i ⁻¹' {v}ᶜ) ({v}ᶜ : Set M) := fun _ h => h
  have hmg : MapsTo g (i ⁻¹' {v}ᶜ) ({f v}ᶜ : Set N) := fun q h e => h (hfv _ e)
  have h₁ := relativeExcision_of_preimage i rfl hmi isOpen_compl_singleton
    hU.isOpenEmbedding_subtypeVal (by
      refine eq_univ_of_forall fun q => ?_
      by_cases h : q = v
      · exact Or.inl ⟨⟨v, hv⟩, h.symm⟩
      · exact Or.inr h)
  have e : i ⁻¹' {v}ᶜ = g ⁻¹' {f v}ᶜ := by
    ext q
    exact ⟨fun h c => h (hfv _ c), fun h c => h (congrArg f c)⟩
  have h₂ := relativeExcision_of_preimage g e hmg isOpen_compl_singleton hf (by
    refine eq_univ_of_forall fun q => ?_
    by_cases h : q = f v
    · exact Or.inl ⟨⟨v, hv⟩, h.symm⟩
    · exact Or.inr h)
  have hm : MapsTo f ({v}ᶜ : Set M) ({f v}ᶜ : Set N) := fun q hq e => hq (hfv q e)
  intro k
  have key : ((Relative.inducedMap ℤ ({v}ᶜ : Set M) ({f v}ᶜ : Set N) f hm).homologyMap k).comp
      ((Relative.inducedMap ℤ (i ⁻¹' {v}ᶜ) ({v}ᶜ : Set M) i hmi).homologyMap k) =
        (Relative.inducedMap ℤ (i ⁻¹' {v}ᶜ) ({f v}ᶜ : Set N) g hmg).homologyMap k :=
    LinearMap.ext fun a => relativeInducedMap_comp i f hmi hm k a
  refine (Bijective.of_comp_iff _ (h₁ k)).1 ?_
  rw [← LinearMap.coe_comp, key]
  exact h₂ k

end Novikov.WallSurgery.Tori
