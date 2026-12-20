module

public import Novikov.PointSlantGauss
public import Novikov.PointSignatureData
public import Novikov.GaussMapSpanning
public import Novikov.TransverseAdStabilizeChain

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite
  OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains Set
open scoped Simplicial Classical Manifold ContDiff

namespace Novikov

open RationalStableSemiSimplicialData ThomSpace PontryaginDef

attribute [local instance] ClosedOrientedManifold.charts

theorem planeHirzebruchClass_shift {N k d e : ℕ} (hq : N = k+d) (i n : ℕ) (hq' : N+n = k+e) :
    rationalCohomologyMap (TopCat.ofHom (planeShift N k n) :
        TopCat.of (OrientedPlane N k) ⟶ TopCat.of (OrientedPlane (N+n) k)) (4*i)
      (planeHirzebruchClass hq' i) = planeHirzebruchClass hq i := by
  obtain rfl : e = d+n := by omega
  refine (hirzebruchClassFromPontryagin_pullback _ i i _).trans ?_
  exact congrArg (hirzebruchClassFromPontryagin _ i i)
    (funext fun j => planeTangentClass_shift hq
      (exists_linearNormalizedPontryagin j.val).choose_spec.1 n hq')

theorem exists_stabilizedPointData (H : Type) [Group H] {r : ℕ} (F : FiberClass r) (a : ℕ)
    {ι : Type} (M : ι → ClosedOrientedManifold.{0} (a+1)) (N : ℕ)
    (γ : ∀ I, C((M I).space, OrientedPlane N (r+2))) (t : ℚ) (d : ℤ)
    (x₀ : ∀ _ : ι, (transverseAdChains (N+1) (r+2) PUnit).homology d)
    (w₀ : ∀ _ : ι, (shiftedSingular 0 (OrientedPlane (N+1) (r+2) × PUnit)).cycles d)
    (hd : ((a+1 : ℕ):ℤ) - 0 = d)
    (c₀ : ∀ _ : ι, Chains ℚ (OrientedPlane (N+1) (r+2) × PUnit) (a+1))
    (hc₀ : ∀ I, c₀ I ∈ (singularComplex ℚ (OrientedPlane (N+1) (r+2) × PUnit)).cycles (a+1))
    (hw₀ : ∀ I, singularShiftedEquiv 0 (OrientedPlane (N+1) (r+2) × PUnit) (a+1) d hd
      ((shiftedSingular 0 (OrientedPlane (N+1) (r+2) × PUnit)).iCycles d (w₀ I)) = c₀ I)
    (hcl₀ : ∀ I, (singularComplex ℚ (OrientedPlane (N+1) (r+2) × PUnit)).cycleClass (c₀ I) (hc₀ I) =
      t • rationalOAIEquiv (TopCat.of (OrientedPlane (N+1) (r+2) × PUnit)) (a+1)
        (rationalHomologyMap (TopCat.ofHom ((planeShift N (r+2) 1 |>.comp (γ I)).prodMk
            (ContinuousMap.const (M I).space PUnit.unit)) :
          (M I).space ⟶ TopCat.of (OrientedPlane (N+1) (r+2) × PUnit)) (a+1)
          (M I).rationalFundamentalClass))
    (hthom₀ : ∀ I, homologyMap (ThomSpace.thomChain F) d
        ((shiftedSingular 0 (OrientedPlane (N+1) (r+2) × PUnit)).homologyπ d (w₀ I)) =
      homologyMap (shiftedSetChainMap (transverseAdSimplexMap (N+1) (r+2) PUnit)
        ((r+2 : ℕ):ℤ) ≫ ThomSpace.thomProjection) d (x₀ I))
    (y : ∀ _ : ι, (algebraicTransportProjectiveChains H H).homology d)
    (hpc₀ : ∀ I, homologyMap (transverseAdPointComparison H (N+1) (r+2)) d (x₀ I) = y I)
    (n : ℕ) :
    ∃ (x : ∀ _ : ι, (transverseAdChains (N+(n+1)) (r+2) PUnit).homology d)
      (w : ∀ _ : ι, (shiftedSingular 0 (OrientedPlane (N+(n+1)) (r+2) × PUnit)).cycles d)
      (c : ∀ _ : ι, Chains ℚ (OrientedPlane (N+(n+1)) (r+2) × PUnit) (a+1))
      (hc : ∀ I, c I ∈ (singularComplex ℚ (OrientedPlane (N+(n+1)) (r+2) × PUnit)).cycles (a+1)),
      (∀ I, singularShiftedEquiv 0 (OrientedPlane (N+(n+1)) (r+2) × PUnit) (a+1) d hd
        ((shiftedSingular 0 (OrientedPlane (N+(n+1)) (r+2) × PUnit)).iCycles d (w I)) = c I) ∧
      (∀ I, (singularComplex ℚ (OrientedPlane (N+(n+1)) (r+2) × PUnit)).cycleClass (c I) (hc I) =
        t • rationalOAIEquiv (TopCat.of (OrientedPlane (N+(n+1)) (r+2) × PUnit)) (a+1)
          (rationalHomologyMap (TopCat.ofHom (((planeShift N (r+2) (n+1)).comp (γ I)).prodMk
              (ContinuousMap.const (M I).space PUnit.unit)) :
            (M I).space ⟶ TopCat.of (OrientedPlane (N+(n+1)) (r+2) × PUnit)) (a+1)
            (M I).rationalFundamentalClass)) ∧
      (∀ I, homologyMap (ThomSpace.thomChain F) d
          ((shiftedSingular 0 (OrientedPlane (N+(n+1)) (r+2) × PUnit)).homologyπ d (w I)) =
        homologyMap (shiftedSetChainMap (transverseAdSimplexMap (N+(n+1)) (r+2) PUnit)
          ((r+2 : ℕ):ℤ) ≫ ThomSpace.thomProjection) d (x I)) ∧
      (∀ I, homologyMap (transverseAdPointComparison H (N+(n+1)) (r+2)) d (x I) = y I) := by
  induction n with
  | zero => exact ⟨x₀, w₀, c₀, hc₀, hw₀, hcl₀, hthom₀, hpc₀⟩
  | succ n ih =>
    obtain ⟨x, w, c, hc, hw, hcl, hthom, hpc⟩ := ih
    let q := N+(n+1)
    let j : C(OrientedPlane q (r+2) × PUnit, OrientedPlane (q+1) (r+2) × PUnit) :=
      (planeInclusion (q:=q) (k:=r+2)).prodMap (ContinuousMap.id PUnit)
    let J := shiftedSetChainMap (singularDeltaMap j) 0
    have nat {K L : ChainComplex (ModuleCat.{1} ℚ) ℤ} (f : K ⟶ L) (z : K.cycles d) :
        homologyMap f d (K.homologyπ d z) = L.homologyπ d (cyclesMap f d z) :=
      ConcreteCategory.congr_hom (homologyπ_naturality f d) z
    refine ⟨fun I => homologyMap (transverseAdStabilization q (r+2) PUnit) d (x I),
      fun I => cyclesMap J d (w I), fun I => Chains.push ℚ j (a+1) (c I),
      fun I => (inducedMap ℚ j).maps_cycles (hc I), fun I => ?_, fun I => ?_, fun I => ?_,
      fun I => ?_⟩
    · have e : (shiftedSingular 0 (OrientedPlane (q+1) (r+2) × PUnit)).iCycles d
            (cyclesMap J d (w I)) =
          J.f d ((shiftedSingular 0 (OrientedPlane q (r+2) × PUnit)).iCycles d (w I)) :=
        ConcreteCategory.congr_hom (cyclesMap_i J d) (w I)
      refine (congrArg (singularShiftedEquiv 0 (OrientedPlane (q+1) (r+2) × PUnit) (a+1) d hd)
        e).trans ?_
      exact (singularShiftedEquiv_map 0 j (a+1) d hd _).trans (congrArg _ (hw I))
    · refine ((inducedMap ℚ j).homologyMap_cycleClass (hc I)).symm.trans ?_
      refine (congrArg (Homology.map ℚ j (a+1)) (hcl I)).trans ?_
      rw [map_smul]
      refine congrArg (t • ·) ((rationalOAIEquiv_natural (TopCat.ofHom j) (a+1) _).symm.trans
        (congrArg (rationalOAIEquiv _ (a+1)) ?_))
      refine (LinearMap.comp_apply _ _ _).symm.trans ?_
      rw [← rationalHomologyMap_comp]
      rfl
    · have h := thom_eq_stabilize F PUnit d (x I)
        ((shiftedSingular 0 (OrientedPlane q (r+2) × PUnit)).homologyπ d (w I)) (hthom I)
      exact (congrArg (homologyMap (ThomSpace.thomChain F) d) (nat J (w I)).symm).trans h
    · have e := congrArg (fun f => homologyMap f d)
        (transverseAdStabilization_pointComparison H q (r+2))
      rw [homologyMap_comp] at e
      exact (ConcreteCategory.congr_hom e (x I)).trans (hpc I)

theorem exists_pointSlant (i : ℕ) (hi : 0 < i) (H : Type) [Group H] [Countable H]
    (hreg : ∀ K : (Orbit.TrivialOrbits H).FullSubcategory,
      QuasiIso (algebraicTransportRegularAugmentation (G:=H) (S:=H ⧸ K.obj.subgroup)
        strictProjectiveAdTransport)) :
    ∃ r₀ : ℕ, ∀ r, r₀ ≤ r → ∀ (m : ℕ), 4*i ≤ m+1 → ∀ (F : FiberClass r)
      (hq' : r+2+m+2 = (r+2)+(m+2)),
      ∃ μ : algebraicTransportProjectiveChains H H ⟶ slantTarget (4*i) 0,
        ∀ (z : (transverseAdChains (r+2+m+2) (r+2) PUnit).homology (((4*i : ℕ):ℤ) - 0))
          (w : (shiftedSingular 0 (OrientedPlane (r+2+m+2) (r+2) × PUnit)).homology
            (((4*i : ℕ):ℤ) - 0)),
          homologyMap (ThomSpace.thomChain F) (((4*i : ℕ):ℤ) - 0) w =
            homologyMap (shiftedSetChainMap (transverseAdSimplexMap (r+2+m+2) (r+2) PUnit)
              ((r+2 : ℕ):ℤ) ≫ ThomSpace.thomProjection) (((4*i : ℕ):ℤ) - 0) z →
          homologyMap (transverseAdPointComparison H (r+2+m+2) (r+2) ≫ μ) (((4*i : ℕ):ℤ) - 0) z =
            homologyMap (borelSlicePoint 0 (4*i)
              (slantCochain (OrientedPlane (r+2+m+2) (r+2)) (4*i) (planeHirzebruchClass hq' i))
              (slantCochain_cocycle (OrientedPlane (r+2+m+2) (r+2)) (4*i)
                (planeHirzebruchClass hq' i))) (((4*i : ℕ):ℤ) - 0) w := by
  obtain ⟨j, rfl⟩ : ∃ j, i = j+1 := ⟨i-1, by omega⟩
  obtain ⟨M, hM, hne, hL, hsig, k₀, hk⟩ := exists_gaussSpanning (j+1)
  refine ⟨k₀, fun r hr m hm F hq' => ?_⟩
  obtain ⟨htub, hsp⟩ := hk (r+2) (by omega)
  let a := 4*j+3
  let N := r+2+a+1
  have hN : 4*(j+1)+(r+2) = N := by omega
  have transport (M0 : ℕ) (h : 4*(j+1)+(r+2) = M0) :
      (∀ I, Nonempty (TubularEmbedding (M I).space (4*(j+1)) M0)) ∧
      ∀ (T : ∀ I, TubularEmbedding (M I).space (4*(j+1)) M0)
        (γ : ∀ I, C((M I).space, OrientedPlane M0 (r+2))),
        (∀ I x, (γ I x).projection = (T I).normalProjection ((T I).embed x)) →
        ∀ n, 0 < n → Submodule.span ℚ (range fun I =>
          rationalHomologyMap (TopCat.ofHom ((planeShift M0 (r+2) n).comp (γ I))) (4*(j+1))
            (M I).rationalFundamentalClass) = ⊤ := by
    subst h
    exact ⟨htub, hsp⟩
  obtain ⟨htubN, hspN⟩ := transport N hN
  obtain ⟨t, ht, hdata⟩ := exists_pointSignatureData r a F
  choose γ x w c hc hw hγ hwc hcl hthom hsigx using fun I : Nat.Partition (j+1) =>
    hdata H (M I) (hM I) (hne I) (Classical.choice (htubN I))
  have hspan := hspN (fun I => Classical.choice (htubN I)) γ hγ
  obtain ⟨σ, hσ, hσM⟩ := exists_stableClass_point H (j+1) (pointClassifyingPoint.{0} H PUnit.unit)
  obtain ⟨n, hn⟩ : ∃ n, m = a+n := ⟨m-a, by omega⟩
  obtain ⟨xs, ws, cs, hcs, hws, hcls, hthoms, hpcs⟩ :=
    exists_stabilizedPointData H F a M N γ t (((4*(j+1) : ℕ):ℤ) - 0)
      (fun I => (transverseAdChains (N+1) (r+2) PUnit).homologyπ _ (x I)) w rfl c hc
      (fun I => hwc I) (fun I => hcl I) (fun I => hthom I)
      (fun I => homologyMap (transverseAdPointComparison H (N+1) (r+2)) _
        ((transverseAdChains (N+1) (r+2) PUnit).homologyπ _ (x I)))
      (fun I => rfl) n
  have key : ∀ (q : ℕ), q = N+(n+1) → ∀ hq'' : q = (r+2)+(m+2),
      ∃ μ : algebraicTransportProjectiveChains H H ⟶ slantTarget (4*(j+1)) 0,
        ∀ (z : (transverseAdChains q (r+2) PUnit).homology (((4*(j+1) : ℕ):ℤ) - 0))
          (v : (shiftedSingular 0 (OrientedPlane q (r+2) × PUnit)).homology
            (((4*(j+1) : ℕ):ℤ) - 0)),
          homologyMap (ThomSpace.thomChain F) (((4*(j+1) : ℕ):ℤ) - 0) v =
            homologyMap (shiftedSetChainMap (transverseAdSimplexMap q (r+2) PUnit)
              ((r+2 : ℕ):ℤ) ≫ ThomSpace.thomProjection) (((4*(j+1) : ℕ):ℤ) - 0) z →
          homologyMap (transverseAdPointComparison H q (r+2) ≫ μ) (((4*(j+1) : ℕ):ℤ) - 0) z =
            homologyMap (borelSlicePoint 0 (4*(j+1))
              (slantCochain (OrientedPlane q (r+2)) (4*(j+1)) (planeHirzebruchClass hq'' (j+1)))
              (slantCochain_cocycle (OrientedPlane q (r+2)) (4*(j+1))
                (planeHirzebruchClass hq'' (j+1)))) (((4*(j+1) : ℕ):ℤ) - 0) v := by
    intro q hq hq''
    subst hq
    have hNa : N = (r+2)+(a+1) := by omega
    have hNa' : N+1 = (r+2)+(a+1+1) := by omega
    refine exists_pointSlant_of_gaussData H hreg F (j+1) (m+2) hq'' M hL
      (fun I => (planeShift N (r+2) (n+1)).comp (γ I)) (fun I => ?_) (hspan (n+1) (by omega))
      xs ws t ht cs hcs hws hcls hthoms σ hσ (fun I => ?_)
    · have : IsManifold 𝓘(ℝ, Fin (a+1) → ℝ) ∞ (M I).space := hM I
      have h₁ := isSmoothHirzebruchLClass_gaussMap (M I) (Classical.choice (htubN I)) (γ I) (hγ I)
        hNa hNa' (j+1)
      have e : rationalCohomologyMap (TopCat.ofHom ((planeShift N (r+2) (n+1)).comp (γ I)) :
              (M I).space ⟶ TopCat.of (OrientedPlane (N+(n+1)) (r+2))) (4*(j+1))
            (planeHirzebruchClass hq'' (j+1)) =
          rationalCohomologyMap (TopCat.ofHom (planeInclusion.comp (γ I)) :
              (M I).space ⟶ TopCat.of (OrientedPlane (N+1) (r+2))) (4*(j+1))
            (planeHirzebruchClass hNa' (j+1)) := by
        have h₂ := congrArg (rationalCohomologyMap (TopCat.ofHom (γ I) :
          (M I).space ⟶ TopCat.of (OrientedPlane N (r+2))) (4*(j+1)))
          ((planeHirzebruchClass_shift hNa (j+1) (n+1) hq'').trans
            (planeHirzebruchClass_shift hNa (j+1) 1 hNa').symm)
        rw [rationalCohomologyMap_map, rationalCohomologyMap_map] at h₂
        exact h₂
      rw [e]
      exact h₁
    · have hg := transverseAdPointComparison_groupRing H (N+(n+1)) (r+2)
      have hg₀ := transverseAdPointComparison_groupRing H (N+1) (r+2)
      have e := congrArg (fun f => homologyMap f (((4*(j+1) : ℕ):ℤ) - 0)) hg
      have e₀ := congrArg (fun f => homologyMap f (((4*(j+1) : ℕ):ℤ) - 0)) hg₀
      rw [homologyMap_comp] at e e₀
      refine (ConcreteCategory.congr_hom e (xs I)).symm.trans ?_
      refine (congrArg (homologyMap (pointGroupRingComparison H) _) (hpcs I)).trans ?_
      refine (ConcreteCategory.congr_hom e₀ _).trans ?_
      exact (hsigx I).trans (hσM (M I) (hsig I))
  exact key (r+2+m+2) (by omega) hq'

end Novikov
