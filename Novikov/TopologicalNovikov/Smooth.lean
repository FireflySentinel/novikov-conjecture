module

public import Novikov.NovikovTheorem
public import Novikov.ClosedManifoldSumSignature

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite OAI.Topology.SingularHomology
  OAI.Analysis
open scoped Simplicial Manifold ContDiff

namespace Novikov

open RationalStableSemiSimplicialData ThomSpace PontryaginDef

attribute [local instance] ClosedOrientedManifold.charts

theorem complexSymmetricSignature_of_isEmpty {G : Type} [Group G] {d : ℕ}
    (M : ClosedOrientedManifold.{0} d) [IsEmpty M.space] (f : M.space ⟶ classifyingSpace G) :
    complexSymmetricSignature M f = 0 := by
  let g : sumSpace M M ⟶ classifyingSpace G :=
    TopCat.ofHom ⟨Sum.elim f f, f.hom.continuous.sumElim f.hom.continuous⟩
  let ψ : ContinuousMap.HomotopyEquiv (sumClosedManifold M M).space M.space :=
    (Homeomorph.empty (X := M.space ⊕ M.space) (Y := M.space)).toHomotopyEquiv
  have hψ : OrientationPreserving M (sumClosedManifold M M) ψ := by
    have h0 (c : integralHomology M.space d) : c = 0 := by
      have : Subsingleton (integralHomology M.space d) := by
        apply (integralAbsoluteHomologyEquiv M.space d).injective.subsingleton
      exact Subsingleton.elim _ _
    exact (h0 _).trans (h0 _).symm
  have h := complexSymmetricSignature_natural (f := f) ψ hψ
  have hg : TopCat.ofHom ψ.toFun ≫ f = g := by
    ext x
    rcases x with x | x <;> exact isEmptyElim x
  rw [hg, complexSymmetricSignature_sumClosedManifold] at h
  have h1 : sumLeft M M ≫ g = f := by
    ext x
    rfl
  have h2 : sumRight M M ≫ g = f := by
    ext x
    rfl
  rw [h1, h2] at h
  exact add_eq_right.mp h

theorem cupCharacteristicNumber_eq_of_stableClass_smul_eq (G : Type) [Group G] [Countable G]
    {d : ℕ} (M M' : ClosedOrientedManifold.{0} d) (hM : IsSmoothAtlas M) (hM' : IsSmoothAtlas M')
    (f : M.space ⟶ classifyingSpace G) (f' : M'.space ⟶ classifyingSpace G) (k k' : ℤ)
    (hsig : k • complexSymmetricSignatureStableClass M f =
      k' • complexSymmetricSignatureStableClass M' f')
    (i : ℕ) (hi : 4*i ≤ d) (hi0 : 0 < i) (x : rationalCohomology (classifyingSpace G) (d-4*i))
    (L : rationalCohomology M.space (4*i)) (L' : rationalCohomology M'.space (4*i))
    (hL : IsSmoothHirzebruchLClass M i L) (hL' : IsSmoothHirzebruchLClass M' i L') :
    (k : ℚ) * cupCharacteristicNumber M f (d-4*i) (4*i) (Nat.sub_add_cancel hi) x L =
      (k' : ℚ) * cupCharacteristicNumber M' f' (d-4*i) (4*i) (Nat.sub_add_cancel hi) x L' := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m+1 := ⟨d-1, by omega⟩
  obtain ⟨r₀, hpt⟩ := exists_pointSlant i hi0 G
    (fun K => freeOrbitAugmentation_quasiIso G (regularOrbitHurewicz_bijective G) K)
  have := M.hausdorff
  have := M.compact
  have := M'.hausdorff
  have := M'.compact
  have : IsManifold 𝓘(ℝ, Fin (m+1) → ℝ) ∞ M.space := hM
  have : IsManifold 𝓘(ℝ, Fin (m+1) → ℝ) ∞ M'.space := hM'
  have embeddings (N : ClosedOrientedManifold.{0} (m+1)) (hN : IsSmoothAtlas N) :
      ∃ e : ℕ, Nonempty N.space → ∀ n, e ≤ n → Nonempty (TubularEmbedding N.space (m+1) n) := by
    by_cases hne : Nonempty N.space
    · have := N.hausdorff
      have := N.compact
      have : IsManifold 𝓘(ℝ, Fin (m+1) → ℝ) ∞ N.space := hN
      obtain ⟨e, h⟩ := exists_tubularEmbedding_forall N.space (n := m+1)
      exact ⟨e, fun _ => h⟩
    · exact ⟨0, fun h => (hne h).elim⟩
  obtain ⟨d₁, h₁⟩ := embeddings M hM
  obtain ⟨d₂, h₂⟩ := embeddings M' hM'
  let r := r₀ + d₁ + d₂
  obtain ⟨F⟩ := nonempty_fiberClass r
  obtain ⟨t, ht, hc⟩ := exists_transverseSignatureClass r m F
  obtain ⟨μ, hμ⟩ := hpt r (by omega) m (by omega) F (by omega)
  have hq' : r+2+m+2 = (r+2)+(m+2) := by omega
  have hq'' : r+2+m+1+1 = (r+2)+(m+1+1) := by omega
  have data (N : ClosedOrientedManifold.{0} (m+1)) (hN : IsSmoothAtlas N)
      (g : N.space ⟶ classifyingSpace G) (e : ℕ)
      (he : Nonempty N.space → ∀ n, e ≤ n → Nonempty (TubularEmbedding N.space (m+1) n))
      (hle : e ≤ r)
      (LN : rationalCohomology N.space (4*i)) (hLN : IsSmoothHirzebruchLClass N i LN) :
      ∃ (z : (transverseAdChains (r+2+m+2) (r+2) (classifyingSpace G)).cycles ((m+1 : ℕ):ℤ))
        (c : Chains ℚ (OrientedPlane (r+2+m+2) (r+2) × classifyingSpace G) (m+1))
        (hc : c ∈ (singularComplex ℚ
          (OrientedPlane (r+2+m+2) (r+2) × classifyingSpace G)).cycles (m+1))
        (w : (shiftedSingular 0 (OrientedPlane (r+2+m+2) (r+2) × classifyingSpace G)).cycles
          ((m+1 : ℕ):ℤ)),
        homologyMap (transverseAdTotalComparison G (r+2+m+2) (r+2) ≫
            (terminalAlgebraicTransportSpectrumIso strictProjectiveAdTransport G).hom) ((m+1 : ℕ):ℤ)
          ((transverseAdChains (r+2+m+2) (r+2) (classifyingSpace G)).homologyπ _ z) =
          complexSymmetricSignatureStableClass N g ∧
        singularShiftedEquiv 0 (OrientedPlane (r+2+m+2) (r+2) × classifyingSpace G) (m+1) _
          (sub_zero _) ((shiftedSingular 0
            (OrientedPlane (r+2+m+2) (r+2) × classifyingSpace G)).iCycles ((m+1 : ℕ):ℤ) w) = c ∧
        homologyMap (ThomSpace.thomChain F) ((m+1 : ℕ):ℤ)
            ((shiftedSingular 0 (OrientedPlane (r+2+m+2) (r+2) × classifyingSpace G)).homologyπ _ w) =
          homologyMap (shiftedSetChainMap
              (transverseAdSimplexMap (r+2+m+2) (r+2) (classifyingSpace G)) ((r+2 : ℕ):ℤ) ≫
              ThomSpace.thomProjection) ((m+1 : ℕ):ℤ)
            ((transverseAdChains (r+2+m+2) (r+2) (classifyingSpace G)).homologyπ _ z) ∧
        rationalCupProduct (TopCat.of (OrientedPlane (r+2+m+2) (r+2) × classifyingSpace G))
            (m+1-4*i) (4*i) (m+1) (Nat.sub_add_cancel hi)
            (rationalCohomologyMap (TopCat.ofHom (⟨Prod.snd, continuous_snd⟩ :
              C(OrientedPlane (r+2+m+2) (r+2) × classifyingSpace G, classifyingSpace G))) (m+1-4*i) x)
            (rationalCohomologyMap (TopCat.ofHom (⟨Prod.fst, continuous_fst⟩ :
              C(OrientedPlane (r+2+m+2) (r+2) × classifyingSpace G,
                OrientedPlane (r+2+m+2) (r+2)))) (4*i) (planeHirzebruchClass hq' i))
            ((rationalOAIEquiv (TopCat.of (OrientedPlane (r+2+m+2) (r+2) × classifyingSpace G))
              (m+1)).symm ((singularComplex ℚ
                (OrientedPlane (r+2+m+2) (r+2) × classifyingSpace G)).cycleClass c hc)) =
          t * cupCharacteristicNumber N g (m+1-4*i) (4*i) (Nat.sub_add_cancel hi) x LN := by
    by_cases hne : Nonempty N.space
    · have := N.hausdorff
      have := N.compact
      have : IsManifold 𝓘(ℝ, Fin (m+1) → ℝ) ∞ N.space := hN
      obtain ⟨T⟩ := he hne (r+2+m+1) (by omega)
      obtain ⟨D⟩ := hc G N hN hne g T
      refine ⟨D.adCycle, D.chain, D.chain_cycle, D.baseCycle, D.signature_eq, D.base_eq, D.thom_eq, ?_⟩
      have hq : r+2+m+1 = (r+2)+(m+1) := by omega
      have eL := (isSmoothHirzebruchLClass_existsUnique N hN i).unique hLN
        (isSmoothHirzebruchLClass_gaussMap N D.tubular D.normal D.normal_projection hq hq'' i)
      rw [eL]
      exact cup_eval_of_fundamentalClass (OrientedPlane (r+2+m+2) (r+2)) (classifyingSpace G)
        (m+1-4*i) (4*i) (m+1) (Nat.sub_add_cancel hi) N (planeInclusion.comp D.normal) g x
        (planeHirzebruchClass hq' i) t D.chain D.chain_cycle D.chain_class
    · have : IsEmpty N.space := not_nonempty_iff.mp hne
      refine ⟨0, 0, zero_mem _, 0, ?_, ?_, ?_, ?_⟩
      · have h0 : complexSymmetricSignatureStableClass N g = 0 := by
          rw [complexSymmetricSignatureStableClass_eq_hurewicz,
            complexSymmetricSignature_of_isEmpty, TensorProduct.tmul_zero, map_zero]
        rw [h0, map_zero, map_zero]
      · rw [map_zero, map_zero]
      · simp only [map_zero]
      · rw [cupCharacteristicNumber_of_isEmpty, mul_zero]
        have h0 : (singularComplex ℚ
            (OrientedPlane (r+2+m+2) (r+2) × classifyingSpace G)).cycleClass 0 (zero_mem _) = 0 :=
          map_zero ((singularComplex ℚ
            (OrientedPlane (r+2+m+2) (r+2) × classifyingSpace G)).quotientMap (m+1))
        exact (congrArg _ ((congrArg _ h0).trans (map_zero _))).trans (map_zero _)
  obtain ⟨z, c, hc₁, w, hs, hw, hth, hev⟩ :=
    data M hM f d₁ h₁ (by omega) L hL
  obtain ⟨z', c', hc₁', w', hs', hw', hth', hev'⟩ :=
    data M' hM' f' d₂ h₂ (by omega) L' hL'
  have key := cup_eval_eq_of_transverse F G (m+1-4*i) i (m+1) (Nat.sub_add_cancel hi)
    (fun K => freeOrbitAugmentation_quasiIso G (regularOrbitHurewicz_bijective G) K)
    ((actualAssemblyMap_bijective_iff G ((m+1 : ℕ):ℤ)).mp (assembly G _)).injective
    (fun K => quasiIso_transverseAdSimplexMap_borelOrbit (r+2+m+2) (r+2) G K)
    (quasiIso_transverseAdSimplexMap_classifyingSpace (r+2+m+2) (r+2) G)
    μ (planeHirzebruchClass hq' i) hμ x ((k : ℚ) • z) ((k' : ℚ) • z')
    (by
      simp only [map_smul]
      rw [hs, hs', Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul]
      exact hsig)
    ((k : ℚ) • c) ((k' : ℚ) • c') (Submodule.smul_mem _ _ hc₁) (Submodule.smul_mem _ _ hc₁')
    ((k : ℚ) • w) ((k' : ℚ) • w')
    (by rw [map_smul, map_smul, hw]) (by rw [map_smul, map_smul, hw'])
    (by simp only [map_smul]; rw [hth]) (by simp only [map_smul]; rw [hth'])
  have hsm (a : ℚ) (c : Chains ℚ (OrientedPlane (r+2+m+2) (r+2) × classifyingSpace G) (m+1))
      (hc : c ∈ (singularComplex ℚ
        (OrientedPlane (r+2+m+2) (r+2) × classifyingSpace G)).cycles (m+1)) :
      (singularComplex ℚ (OrientedPlane (r+2+m+2) (r+2) × classifyingSpace G)).cycleClass (a • c)
          (Submodule.smul_mem _ _ hc) =
        a • (singularComplex ℚ
          (OrientedPlane (r+2+m+2) (r+2) × classifyingSpace G)).cycleClass c hc :=
    map_smul ((singularComplex ℚ
      (OrientedPlane (r+2+m+2) (r+2) × classifyingSpace G)).quotientMap (m+1)) a ⟨c, hc⟩
  rw [hsm (k : ℚ) c hc₁, hsm (k' : ℚ) c' hc₁'] at key
  simp only [map_smul] at key
  rw [hev, hev', smul_eq_mul, smul_eq_mul, mul_left_comm, mul_left_comm (k' : ℚ)] at key
  exact mul_left_cancel₀ ht key

end Novikov
