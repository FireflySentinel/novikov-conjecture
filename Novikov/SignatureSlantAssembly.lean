module

public import Novikov.BorelTransverseSlant
public import Novikov.SlantPairing
public import Novikov.GaussMapSignature

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite OAI.Topology.SingularHomology
  Matrix
open scoped Simplicial Classical Manifold ContDiff

namespace Novikov

open RationalStableSemiSimplicialData ThomSpace PontryaginDef

attribute [local instance] ClosedOrientedManifold.charts

theorem cup_eval_of_fundamentalClass (B Y : Type) [TopologicalSpace B] [TopologicalSpace Y]
    (p m d : ℕ) (hp : p+m = d) (M : ClosedOrientedManifold.{0} d) (γ : C(M.space, B))
    (f : M.space ⟶ TopCat.of Y) (y : rationalCohomology (TopCat.of Y) p)
    (L : rationalCohomology (TopCat.of B) m) (t : ℚ) (c : Chains ℚ (B × Y) d)
    (hc : c ∈ (singularComplex ℚ (B × Y)).cycles d)
    (e : (singularComplex ℚ (B × Y)).cycleClass c hc =
      t • rationalOAIEquiv (TopCat.of (B × Y)) d
        (rationalHomologyMap (TopCat.ofHom (γ.prodMk f.hom) : M.space ⟶ TopCat.of (B × Y)) d
          M.rationalFundamentalClass)) :
    rationalCupProduct (TopCat.of (B × Y)) p m d hp
        (rationalCohomologyMap (TopCat.ofHom (⟨Prod.snd, continuous_snd⟩ : C(B × Y, Y))) p y)
        (rationalCohomologyMap (TopCat.ofHom (⟨Prod.fst, continuous_fst⟩ : C(B × Y, B))) m L)
        ((rationalOAIEquiv (TopCat.of (B × Y)) d).symm
          ((singularComplex ℚ (B × Y)).cycleClass c hc)) =
      t * rationalCupProduct M.space p m d hp (rationalCohomologyMap f p y)
        (rationalCohomologyMap (TopCat.ofHom γ : M.space ⟶ TopCat.of B) m L)
        M.rationalFundamentalClass := by
  let g : M.space ⟶ TopCat.of (B × Y) := TopCat.ofHom (γ.prodMk f.hom)
  let prY : TopCat.of (B × Y) ⟶ TopCat.of Y := TopCat.ofHom ⟨Prod.snd, continuous_snd⟩
  let prB : TopCat.of (B × Y) ⟶ TopCat.of B := TopCat.ofHom ⟨Prod.fst, continuous_fst⟩
  let φ : rationalCohomology (TopCat.of (B × Y)) d := rationalCupProduct (TopCat.of (B × Y)) p m d hp
    (rationalCohomologyMap prY p y) (rationalCohomologyMap prB m L)
  have hf : g ≫ prY = f := rfl
  have hγ : g ≫ prB = TopCat.ofHom γ := rfl
  have hg : rationalCohomologyMap g d φ = rationalCupProduct M.space p m d hp
      (rationalCohomologyMap f p y)
      (rationalCohomologyMap (TopCat.ofHom γ : M.space ⟶ TopCat.of B) m L) := by
    refine (rationalCupProduct_pullback g p m d hp _ _).trans ?_
    rw [rationalCohomologyMap_map, rationalCohomologyMap_map, hf, hγ]
  have he : (rationalOAIEquiv (TopCat.of (B × Y)) d).symm
      ((singularComplex ℚ (B × Y)).cycleClass c hc) =
      t • rationalHomologyMap g d M.rationalFundamentalClass := by
    rw [e]
    exact (map_smul (rationalOAIEquiv (TopCat.of (B × Y)) d).symm t _).trans
      (congrArg (t • ·) (LinearEquiv.symm_apply_apply _ _))
  change φ _ = t * _
  rw [he, map_smul, smul_eq_mul]
  exact congrArg (t * ·) (congrArg (fun a : rationalCohomology M.space d =>
    a M.rationalFundamentalClass) hg)

theorem cup_eval_eq_of_transverse {r q : ℕ} (F : FiberClass r) (G : Type) [Group G]
    (p i d : ℕ) (hp : p + 4*i = d)
    (h : ∀ K : (Orbit.TrivialOrbits G).FullSubcategory,
      QuasiIso (algebraicTransportRegularAugmentation (G:=G) (S:=G ⧸ K.obj.subgroup)
        strictProjectiveAdTransport))
    (hcomplete : Function.Injective
      ((actualAssemblySpectrumData strictProjectiveAdTransport G).assemblyMap (d:ℤ)))
    (hE : ∀ x : (Orbit.TrivialOrbits G).FullSubcategory, QuasiIso (shiftedSetChainMap
      (transverseAdSimplexMap q (r+2) (borelOrbitSpace G (G ⧸ x.obj.subgroup)))
        ((r+2 : ℕ):ℤ)))
    (hBG : QuasiIso (shiftedSetChainMap
      (transverseAdSimplexMap q (r+2) (classifyingSpace G)) ((r+2 : ℕ):ℤ)))
    (μ : algebraicTransportProjectiveChains G G ⟶ slantTarget (4*i) 0)
    (L : rationalCohomology (TopCat.of (OrientedPlane q (r+2))) (4*i))
    (hμ : ∀ (z : (transverseAdChains q (r+2) PUnit).homology (((4*i : ℕ):ℤ) - 0))
      (w : (shiftedSingular 0 (OrientedPlane q (r+2) × PUnit)).homology (((4*i : ℕ):ℤ) - 0)),
      homologyMap (ThomSpace.thomChain F) (((4*i : ℕ):ℤ) - 0) w =
        homologyMap (shiftedSetChainMap (transverseAdSimplexMap q (r+2) PUnit)
          ((r+2 : ℕ):ℤ) ≫ ThomSpace.thomProjection) (((4*i : ℕ):ℤ) - 0) z →
      homologyMap (transverseAdPointComparison G q (r+2) ≫ μ) (((4*i : ℕ):ℤ) - 0) z =
        homologyMap (borelSlicePoint 0 (4*i)
          (slantCochain (OrientedPlane q (r+2)) (4*i) L)
          (slantCochain_cocycle (OrientedPlane q (r+2)) (4*i) L)) (((4*i : ℕ):ℤ) - 0) w)
    (y : rationalCohomology (classifyingSpace G) p)
    (x x' : (transverseAdChains q (r+2) (classifyingSpace G)).cycles (d:ℤ))
    (hx : homologyMap (transverseAdTotalComparison G q (r+2) ≫
          (terminalAlgebraicTransportSpectrumIso strictProjectiveAdTransport G).hom) (d:ℤ)
          ((transverseAdChains q (r+2) (classifyingSpace G)).homologyπ (d:ℤ) x) =
        homologyMap (transverseAdTotalComparison G q (r+2) ≫
          (terminalAlgebraicTransportSpectrumIso strictProjectiveAdTransport G).hom) (d:ℤ)
          ((transverseAdChains q (r+2) (classifyingSpace G)).homologyπ (d:ℤ) x'))
    (c c' : Chains ℚ (OrientedPlane q (r+2) × classifyingSpace G) d)
    (hc : c ∈ (singularComplex ℚ (OrientedPlane q (r+2) × classifyingSpace G)).cycles d)
    (hc' : c' ∈ (singularComplex ℚ (OrientedPlane q (r+2) × classifyingSpace G)).cycles d)
    (w w' : (shiftedSingular 0 (OrientedPlane q (r+2) × classifyingSpace G)).cycles (d:ℤ))
    (hw : singularShiftedEquiv 0 (OrientedPlane q (r+2) × classifyingSpace G) d (d:ℤ) (sub_zero _)
      ((shiftedSingular 0 (OrientedPlane q (r+2) × classifyingSpace G)).iCycles (d:ℤ) w) = c)
    (hw' : singularShiftedEquiv 0 (OrientedPlane q (r+2) × classifyingSpace G) d (d:ℤ) (sub_zero _)
      ((shiftedSingular 0 (OrientedPlane q (r+2) × classifyingSpace G)).iCycles (d:ℤ) w') = c')
    (hwx : homologyMap (ThomSpace.thomChain F) (d:ℤ)
        ((shiftedSingular 0 (OrientedPlane q (r+2) × classifyingSpace G)).homologyπ (d:ℤ) w) =
      homologyMap (shiftedSetChainMap (transverseAdSimplexMap q (r+2) (classifyingSpace G))
          ((r+2 : ℕ):ℤ) ≫ ThomSpace.thomProjection) (d:ℤ)
        ((transverseAdChains q (r+2) (classifyingSpace G)).homologyπ (d:ℤ) x))
    (hwx' : homologyMap (ThomSpace.thomChain F) (d:ℤ)
        ((shiftedSingular 0 (OrientedPlane q (r+2) × classifyingSpace G)).homologyπ (d:ℤ) w') =
      homologyMap (shiftedSetChainMap (transverseAdSimplexMap q (r+2) (classifyingSpace G))
          ((r+2 : ℕ):ℤ) ≫ ThomSpace.thomProjection) (d:ℤ)
        ((transverseAdChains q (r+2) (classifyingSpace G)).homologyπ (d:ℤ) x')) :
    rationalCupProduct (TopCat.of (OrientedPlane q (r+2) × classifyingSpace G)) p (4*i) d hp
        (rationalCohomologyMap (TopCat.ofHom (⟨Prod.snd, continuous_snd⟩ :
          C(OrientedPlane q (r+2) × classifyingSpace G, classifyingSpace G))) p y)
        (rationalCohomologyMap (TopCat.ofHom (⟨Prod.fst, continuous_fst⟩ :
          C(OrientedPlane q (r+2) × classifyingSpace G, OrientedPlane q (r+2)))) (4*i) L)
        ((rationalOAIEquiv (TopCat.of (OrientedPlane q (r+2) × classifyingSpace G)) d).symm
          ((singularComplex ℚ (OrientedPlane q (r+2) × classifyingSpace G)).cycleClass c hc)) =
      rationalCupProduct (TopCat.of (OrientedPlane q (r+2) × classifyingSpace G)) p (4*i) d hp
        (rationalCohomologyMap (TopCat.ofHom (⟨Prod.snd, continuous_snd⟩ :
          C(OrientedPlane q (r+2) × classifyingSpace G, classifyingSpace G))) p y)
        (rationalCohomologyMap (TopCat.ofHom (⟨Prod.fst, continuous_fst⟩ :
          C(OrientedPlane q (r+2) × classifyingSpace G, OrientedPlane q (r+2)))) (4*i) L)
        ((rationalOAIEquiv (TopCat.of (OrientedPlane q (r+2) × classifyingSpace G)) d).symm
          ((singularComplex ℚ (OrientedPlane q (r+2) × classifyingSpace G)).cycleClass c' hc')) :=
  cup_eval_eq_of_slant_eq (OrientedPlane q (r+2)) (classifyingSpace G) (4*i) p d
    (even_iff_two_dvd.mpr (dvd_mul_of_dvd_left (by norm_num) i)) hp y L c c' hc hc' w w' hw hw'
    (borelTransverseSlant_eq G q r F (4*i) _ _ h (d:ℤ) (Int.natCast_nonneg d) hcomplete hE hBG
      μ hμ _ _ hx _ _ hwx hwx')

def planeHirzebruchClass {q k d : ℕ} (hq : q = k+d) (i : ℕ) :
    rationalCohomology (TopCat.of (OrientedPlane q k)) (4*i) :=
  hirzebruchClassFromPontryagin (TopCat.of (OrientedPlane q k)) i i
    (fun j => planeTangentClass hq (exists_linearNormalizedPontryagin j.val).choose)

theorem isSmoothHirzebruchLClass_gaussMap {m k N : ℕ} (M : ClosedOrientedManifold.{0} (m+1))
    [IsManifold 𝓘(ℝ, Fin (m+1) → ℝ) ∞ M.space] (T : TubularEmbedding M.space (m+1) N)
    (γ : C(M.space, OrientedPlane N k))
    (hγ : ∀ y, (γ y).projection = T.normalProjection (T.embed y))
    (hq : N = k+(m+1)) (hq' : N+1 = k+(m+1+1)) (i : ℕ) :
    IsSmoothHirzebruchLClass M i (rationalCohomologyMap
      (TopCat.ofHom (planeInclusion.comp γ) : M.space ⟶ TopCat.of (OrientedPlane (N+1) k)) (4*i)
      (planeHirzebruchClass hq' i)) := by
  let c : ∀ j : Fin i, _ := fun j => (exists_linearNormalizedPontryagin j.val).choose
  have hc := fun j : Fin i => (exists_linearNormalizedPontryagin j.val).choose_spec
  let γT : M.space ⟶ TopCat.of (OrientedPlane N k) := TopCat.ofHom γ
  let ιB : TopCat.of (OrientedPlane N k) ⟶ TopCat.of (OrientedPlane (N+1) k) :=
    TopCat.ofHom planeInclusion
  have hι : rationalCohomologyMap ιB (4*i) (planeHirzebruchClass hq' i) =
      planeHirzebruchClass hq i := by
    refine (hirzebruchClassFromPontryagin_pullback ιB i i _).trans ?_
    exact congrArg (hirzebruchClassFromPontryagin _ i i)
      (funext fun j => planeTangentClass_inclusion hq (hc j).1 hq')
  have e : rationalCohomologyMap (TopCat.ofHom (planeInclusion.comp γ) :
        M.space ⟶ TopCat.of (OrientedPlane (N+1) k)) (4*i) (planeHirzebruchClass hq' i) =
      rationalCohomologyMap γT (4*i) (planeHirzebruchClass hq i) := by
    rw [← hι, rationalCohomologyMap_map]
    rfl
  rw [e]
  exact ⟨fun j => rationalCohomologyMap γT _ (planeTangentClass hq (c j)),
    fun j => isSmoothRationalPontryagin_gaussMap M T γ hγ hq j.val (hc j).1 (hc j).2,
    hirzebruchClassFromPontryagin_pullback γT i i _⟩

structure TransverseSignatureClass {r m : ℕ} (F : FiberClass r) (t : ℚ) (G : Type) [Group G]
    (M : ClosedOrientedManifold.{0} (m+1)) (f : M.space ⟶ classifyingSpace G) : Type 1 where
  tubular : TubularEmbedding M.space (m+1) (r+2+m+1)
  normal : C(M.space, OrientedPlane (r+2+m+1) (r+2))
  normal_projection : ∀ y, (normal y).projection = tubular.normalProjection (tubular.embed y)
  adCycle : (transverseAdChains (r+2+m+2) (r+2) (classifyingSpace G)).cycles ((m+1 : ℕ):ℤ)
  baseCycle : (shiftedSingular 0 (OrientedPlane (r+2+m+2) (r+2) × classifyingSpace G)).cycles
    ((m+1 : ℕ):ℤ)
  chain : Chains ℚ (OrientedPlane (r+2+m+2) (r+2) × classifyingSpace G) (m+1)
  chain_cycle : chain ∈
    (singularComplex ℚ (OrientedPlane (r+2+m+2) (r+2) × classifyingSpace G)).cycles (m+1)
  chain_class : (singularComplex ℚ _).cycleClass chain chain_cycle =
    t • rationalOAIEquiv (TopCat.of (OrientedPlane (r+2+m+2) (r+2) × classifyingSpace G)) (m+1)
      (rationalHomologyMap (TopCat.ofHom ((planeInclusion.comp normal).prodMk f.hom) :
        M.space ⟶ TopCat.of (OrientedPlane (r+2+m+2) (r+2) × classifyingSpace G)) (m+1)
        M.rationalFundamentalClass)
  base_eq : singularShiftedEquiv 0 (OrientedPlane (r+2+m+2) (r+2) × classifyingSpace G) (m+1) _
    (sub_zero _) ((shiftedSingular 0 (OrientedPlane (r+2+m+2) (r+2) × classifyingSpace G)).iCycles
      ((m+1 : ℕ):ℤ) baseCycle) = chain
  thom_eq : homologyMap (ThomSpace.thomChain F) ((m+1 : ℕ):ℤ)
      ((shiftedSingular 0 (OrientedPlane (r+2+m+2) (r+2) × classifyingSpace G)).homologyπ _
        baseCycle) =
    homologyMap (shiftedSetChainMap
        (transverseAdSimplexMap (r+2+m+2) (r+2) (classifyingSpace G)) ((r+2 : ℕ):ℤ) ≫
        ThomSpace.thomProjection) ((m+1 : ℕ):ℤ)
      ((transverseAdChains (r+2+m+2) (r+2) (classifyingSpace G)).homologyπ _ adCycle)
  signature_eq : homologyMap (transverseAdTotalComparison G (r+2+m+2) (r+2) ≫
        (terminalAlgebraicTransportSpectrumIso strictProjectiveAdTransport G).hom) ((m+1 : ℕ):ℤ)
      ((transverseAdChains (r+2+m+2) (r+2) (classifyingSpace G)).homologyπ _ adCycle) =
    complexSymmetricSignatureStableClass M f

theorem cupCharacteristicNumber_eq_of_transverseSignatureClass {r m : ℕ} (F : FiberClass r)
    (t : ℚ) (ht : t ≠ 0) (G : Type) [Group G] (p i : ℕ) (hp : p + 4*i = m+1)
    (h : ∀ K : (Orbit.TrivialOrbits G).FullSubcategory,
      QuasiIso (algebraicTransportRegularAugmentation (G:=G) (S:=G ⧸ K.obj.subgroup)
        strictProjectiveAdTransport))
    (hcomplete : Function.Injective
      ((actualAssemblySpectrumData strictProjectiveAdTransport G).assemblyMap ((m+1 : ℕ):ℤ)))
    (hE : ∀ x : (Orbit.TrivialOrbits G).FullSubcategory, QuasiIso (shiftedSetChainMap
      (transverseAdSimplexMap (r+2+m+2) (r+2) (borelOrbitSpace G (G ⧸ x.obj.subgroup)))
        ((r+2 : ℕ):ℤ)))
    (hBG : QuasiIso (shiftedSetChainMap
      (transverseAdSimplexMap (r+2+m+2) (r+2) (classifyingSpace G)) ((r+2 : ℕ):ℤ)))
    (hq' : r+2+m+2 = (r+2)+(m+2))
    (μ : algebraicTransportProjectiveChains G G ⟶ slantTarget (4*i) 0)
    (hμ : ∀ (z : (transverseAdChains (r+2+m+2) (r+2) PUnit).homology (((4*i : ℕ):ℤ) - 0))
      (w : (shiftedSingular 0 (OrientedPlane (r+2+m+2) (r+2) × PUnit)).homology
        (((4*i : ℕ):ℤ) - 0)),
      homologyMap (ThomSpace.thomChain F) (((4*i : ℕ):ℤ) - 0) w =
        homologyMap (shiftedSetChainMap (transverseAdSimplexMap (r+2+m+2) (r+2) PUnit)
          ((r+2 : ℕ):ℤ) ≫ ThomSpace.thomProjection) (((4*i : ℕ):ℤ) - 0) z →
      homologyMap (transverseAdPointComparison G (r+2+m+2) (r+2) ≫ μ) (((4*i : ℕ):ℤ) - 0) z =
        homologyMap (borelSlicePoint 0 (4*i)
          (slantCochain (OrientedPlane (r+2+m+2) (r+2)) (4*i) (planeHirzebruchClass hq' i))
          (slantCochain_cocycle (OrientedPlane (r+2+m+2) (r+2)) (4*i)
            (planeHirzebruchClass hq' i))) (((4*i : ℕ):ℤ) - 0) w)
    (y : rationalCohomology (classifyingSpace G) p)
    (M M' : ClosedOrientedManifold.{0} (m+1))
    (hM : IsSmoothAtlas M) (hM' : IsSmoothAtlas M')
    (f : M.space ⟶ classifyingSpace G) (f' : M'.space ⟶ classifyingSpace G)
    (D : TransverseSignatureClass F t G M f) (D' : TransverseSignatureClass F t G M' f')
    (hsig : complexSymmetricSignatureStableClass M f = complexSymmetricSignatureStableClass M' f')
    (L : rationalCohomology M.space (4*i)) (L' : rationalCohomology M'.space (4*i))
    (hL : IsSmoothHirzebruchLClass M i L) (hL' : IsSmoothHirzebruchLClass M' i L') :
    cupCharacteristicNumber M f p (4*i) hp y L =
      cupCharacteristicNumber M' f' p (4*i) hp y L' := by
  have : IsManifold 𝓘(ℝ, Fin (m+1) → ℝ) ∞ M.space := hM
  have : IsManifold 𝓘(ℝ, Fin (m+1) → ℝ) ∞ M'.space := hM'
  have hq : r+2+m+1 = (r+2)+(m+1) := by omega
  have hq'' : r+2+m+1+1 = (r+2)+(m+1+1) := by omega
  have eL := (isSmoothHirzebruchLClass_existsUnique M hM i).unique hL
    (isSmoothHirzebruchLClass_gaussMap M D.tubular D.normal D.normal_projection hq hq'' i)
  have eL' := (isSmoothHirzebruchLClass_existsUnique M' hM' i).unique hL'
    (isSmoothHirzebruchLClass_gaussMap M' D'.tubular D'.normal D'.normal_projection hq hq'' i)
  have key := cup_eval_eq_of_transverse F G p i (m+1) hp h hcomplete hE hBG μ
    (planeHirzebruchClass hq' i) hμ y D.adCycle D'.adCycle
    (D.signature_eq.trans (hsig.trans D'.signature_eq.symm)) D.chain D'.chain D.chain_cycle
    D'.chain_cycle D.baseCycle D'.baseCycle D.base_eq D'.base_eq D.thom_eq D'.thom_eq
  have ev := cup_eval_of_fundamentalClass (OrientedPlane (r+2+m+2) (r+2)) (classifyingSpace G)
    p (4*i) (m+1) hp M (planeInclusion.comp D.normal) f y (planeHirzebruchClass hq' i) t D.chain
    D.chain_cycle D.chain_class
  have ev' := cup_eval_of_fundamentalClass (OrientedPlane (r+2+m+2) (r+2)) (classifyingSpace G)
    p (4*i) (m+1) hp M' (planeInclusion.comp D'.normal) f' y (planeHirzebruchClass hq' i) t
    D'.chain D'.chain_cycle D'.chain_class
  have := mul_left_cancel₀ ht (ev.symm.trans (key.trans ev'))
  rw [eL, eL']
  exact this

end Novikov
