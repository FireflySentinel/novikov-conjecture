module

public import Novikov.NovikovTheorem
public import Novikov.WallSurgery.Tori.Signature.Symmetric
public import Novikov.WallSurgery.Tori.Signature.TorusClassifying

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite OAI.Topology.SingularHomology
  OAI.Analysis
open scoped Simplicial Manifold ContDiff TensorProduct

namespace Novikov

open RationalStableSemiSimplicialData ThomSpace PontryaginDef

attribute [local instance] ClosedOrientedManifold.charts

section

attribute [-instance] CategoryTheory.ReflQuiver.toQuiver

theorem sum_cupCharacteristicNumber_eq_zero_of_sum_complexSymmetricSignature (G : Type) [Group G]
    [Countable G] (m p i : ℕ) (hi : 0 < i) (hp : p + 4 * i = m + 1) {ι : Type} [Fintype ι]
    (M : ι → ClosedOrientedManifold.{0} (m + 1)) (hM : ∀ j, IsSmoothAtlas (M j))
    (hne : ∀ j, Nonempty (M j).space) (f : ∀ j, (M j).space ⟶ classifyingSpace G)
    (hsig : ∑ j, complexSymmetricSignature (M j) (f j) = 0)
    (y : rationalCohomology (classifyingSpace G) p)
    (L : ∀ j, rationalCohomology (M j).space (4 * i))
    (hL : ∀ j, IsSmoothHirzebruchLClass (M j) i (L j)) :
    ∑ j, cupCharacteristicNumber (M j) (f j) p (4 * i) hp y (L j) = 0 := by
  obtain ⟨r₀, hpt⟩ := exists_pointSlant i hi G
    (fun K => freeOrbitAugmentation_quasiIso G (regularOrbitHurewicz_bijective G) K)
  have htub (j : ι) : ∃ d : ℕ, ∀ N, d ≤ N →
      Nonempty (TubularEmbedding (M j).space (m + 1) N) := by
    have := (M j).hausdorff
    have := (M j).compact
    have := hne j
    have : IsManifold 𝓘(ℝ, Fin (m + 1) → ℝ) ∞ (M j).space := hM j
    exact exists_tubularEmbedding_forall (M j).space (n := m + 1)
  choose d hd using htub
  let r := r₀ + ∑ j, d j
  obtain ⟨F⟩ := nonempty_fiberClass r
  obtain ⟨t, ht, hc⟩ := exists_transverseSignatureClass r m F
  have hD (j : ι) : Nonempty (TransverseSignatureClass F t G (M j) (f j)) := by
    have hdj : d j ≤ ∑ j, d j := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    obtain ⟨T⟩ := hd j (r + 2 + m + 1) (by omega)
    exact hc G (M j) (hM j) (hne j) (f j) T
  let D := fun j => (hD j).some
  obtain ⟨μ, hμ⟩ := hpt r (by omega) m (by omega) F (by omega)
  have hq' : r + 2 + m + 2 = (r + 2) + (m + 2) := by omega
  have hq : r + 2 + m + 1 = (r + 2) + (m + 1) := by omega
  have hq'' : r + 2 + m + 1 + 1 = (r + 2) + (m + 1 + 1) := by omega
  have hst : ∑ j, complexSymmetricSignatureStableClass (M j) (f j) = 0 := by
    simp_rw [complexSymmetricSignatureStableClass_eq_hurewicz]
    rw [← map_sum, ← TensorProduct.tmul_sum, hsig, TensorProduct.tmul_zero, map_zero]
  have hcyc : ∑ j, (D j).chain ∈
      (singularComplex ℚ (OrientedPlane (r+2+m+2) (r+2) × classifyingSpace G)).cycles (m+1) :=
    Submodule.sum_mem _ fun j _ => (D j).chain_cycle
  have key := cup_eval_eq_of_transverse F G p i (m+1) hp
    (fun K => freeOrbitAugmentation_quasiIso G (regularOrbitHurewicz_bijective G) K)
    ((actualAssemblyMap_bijective_iff G ((m+1 : ℕ):ℤ)).mp (assembly G _)).injective
    (fun K => quasiIso_transverseAdSimplexMap_borelOrbit (r+2+m+2) (r+2) G K)
    (quasiIso_transverseAdSimplexMap_classifyingSpace (r+2+m+2) (r+2) G) μ
    (planeHirzebruchClass hq' i) hμ y (∑ j, (D j).adCycle) 0
    (by
      rw [map_sum, map_sum, map_zero, map_zero]
      exact (Finset.sum_congr rfl fun j _ => (D j).signature_eq).trans hst)
    (∑ j, (D j).chain) 0 hcyc (Submodule.zero_mem _) (∑ j, (D j).baseCycle) 0
    (by
      rw [map_sum, map_sum]
      exact Finset.sum_congr rfl fun j _ => (D j).base_eq)
    (by rw [map_zero, map_zero])
    (by
      rw [map_sum, map_sum, map_sum, map_sum]
      exact Finset.sum_congr rfl fun j _ => (D j).thom_eq)
    (by simp only [map_zero])
  have hclass : (singularComplex ℚ (OrientedPlane (r+2+m+2) (r+2) × classifyingSpace G)).cycleClass
      (∑ j, (D j).chain) hcyc =
        ∑ j, (singularComplex ℚ (OrientedPlane (r+2+m+2) (r+2) × classifyingSpace G)).cycleClass
          (D j).chain (D j).chain_cycle := by
    refine (congrArg
      ((singularComplex ℚ (OrientedPlane (r+2+m+2) (r+2) × classifyingSpace G)).quotientMap (m+1))
      (Subtype.ext ?_ : (⟨_, hcyc⟩ : (singularComplex ℚ _).cycles (m+1)) =
        ∑ j, ⟨(D j).chain, (D j).chain_cycle⟩)).trans (map_sum _ _ _)
    simp only [AddSubmonoidClass.coe_finsetSum]
    rfl
  have hzero : (singularComplex ℚ (OrientedPlane (r+2+m+2) (r+2) × classifyingSpace G)).cycleClass
      0 (Submodule.zero_mem _) = 0 :=
    map_zero ((singularComplex ℚ (OrientedPlane (r+2+m+2) (r+2) × classifyingSpace G)).quotientMap
      (m+1))
  have ev (j : ι) := cup_eval_of_fundamentalClass (OrientedPlane (r+2+m+2) (r+2))
    (classifyingSpace G) p (4*i) (m+1) hp (M j) (planeInclusion.comp (D j).normal) (f j) y
    (planeHirzebruchClass hq' i) t (D j).chain (D j).chain_cycle (D j).chain_class
  have eL (j : ι) : rationalCohomologyMap (TopCat.ofHom (planeInclusion.comp (D j).normal) :
        (M j).space ⟶ TopCat.of (OrientedPlane (r+2+m+2) (r+2))) (4*i)
        (planeHirzebruchClass hq' i) = L j := by
    have : IsManifold 𝓘(ℝ, Fin (m+1) → ℝ) ∞ (M j).space := hM j
    exact (isSmoothHirzebruchLClass_existsUnique (M j) (hM j) i).unique
      (isSmoothHirzebruchLClass_gaussMap (M j) (D j).tubular (D j).normal (D j).normal_projection
        hq hq'' i) (hL j)
  let Φ := (rationalCupProduct
      (TopCat.of (OrientedPlane (r+2+m+2) (r+2) × classifyingSpace G)) p (4*i) (m+1) hp
      (rationalCohomologyMap (TopCat.ofHom (⟨Prod.snd, continuous_snd⟩ :
        C(OrientedPlane (r+2+m+2) (r+2) × classifyingSpace G, classifyingSpace G))) p y)
      (rationalCohomologyMap (TopCat.ofHom (⟨Prod.fst, continuous_fst⟩ :
        C(OrientedPlane (r+2+m+2) (r+2) × classifyingSpace G, OrientedPlane (r+2+m+2) (r+2))))
        (4*i) (planeHirzebruchClass hq' i))) ∘ₗ
    (rationalOAIEquiv (TopCat.of (OrientedPlane (r+2+m+2) (r+2) × classifyingSpace G))
      (m+1)).symm.toLinearMap
  have key' : Φ ((singularComplex ℚ (OrientedPlane (r+2+m+2) (r+2) × classifyingSpace G)).cycleClass
        (∑ j, (D j).chain) hcyc) =
      Φ ((singularComplex ℚ (OrientedPlane (r+2+m+2) (r+2) × classifyingSpace G)).cycleClass
        0 (Submodule.zero_mem _)) := key
  rw [hclass, hzero, map_sum, map_zero] at key'
  have h : ∑ j, t * cupCharacteristicNumber (M j) (f j) p (4 * i) hp y (L j) = 0 := by
    refine (Finset.sum_congr rfl fun j _ => ?_).trans key'
    refine Eq.trans ?_ (ev j).symm
    rw [eL]
    rfl
  rw [← Finset.mul_sum] at h
  exact (mul_eq_zero.mp h).resolve_left ht

end

end Novikov

namespace Novikov.PontryaginDef

theorem isSmoothHirzebruchLClass_unitOrientation {d : ℕ} (M : ClosedOrientedManifold.{0} d)
    (e : ℤ) (he : IsUnit e) (i : ℕ) (a : rationalCohomology M.space (4 * i))
    (h : IsSmoothHirzebruchLClass M i a) :
    IsSmoothHirzebruchLClass (unitOrientation M e he) i a := by
  obtain ⟨p, hp, ha⟩ := h
  refine ⟨p, fun j => ?_, ha⟩
  obtain ⟨c, hc, hn, b, hb, C, hC, correction, hcor⟩ := hp j
  exact ⟨c, hc, hn, b, hb, ⟨C.U, C.open_U, C.covers, C.charts, C.chart_contains⟩, hC, correction,
    fun s g hg ht => hcor s g hg ht⟩

end Novikov.PontryaginDef

namespace Novikov.WallSurgery.Tori

open PontryaginDef

theorem torusFilling_sum_cup_eq_zero {m n : ℕ} {ι : Type} [Fintype ι] [Nonempty ι]
    {M : ι → ClosedOrientedManifold.{0} (m + 1)} {ε : ι → ℤ}
    {f : ∀ i, (M i).space ⟶ TopCat.of (Torus n)}
    (W : TopologicalFilling (Y := TopCat.of (Torus n)) M ε f) (hε : ∀ i, IsUnit (ε i))
    (hM : ∀ i, IsSmoothAtlas (M i)) (hne : ∀ i, Nonempty (M i).space) (p j : ℕ) (hj : 0 < j)
    (hp : p + 4 * j = m + 1) (x : rationalCohomology (TopCat.of (Torus n)) p)
    (L : ∀ i, rationalCohomology (M i).space (4 * j))
    (hL : ∀ i, IsSmoothHirzebruchLClass (M i) j (L i)) :
    ∑ i, (ε i : ℚ) * rationalCupProduct (M i).space p (4 * j) (m + 1) hp
      (rationalCohomologyMap (f i) p x) (L i) (M i).rationalFundamentalClass = 0 := by
  obtain ⟨g, r, hgr⟩ := exists_torus_classifyingSpace n
  have : Countable (FreeAbelian n) := inferInstanceAs (Countable (Fin n → ℤ))
  let W' : TopologicalFilling (Y := classifyingSpace (FreeAbelian n)) M ε (fun i => f i ≫ g) :=
    { W with
      map := W.map ≫ g
      map_boundary := fun i y => congrArg g (W.map_boundary i y) }
  have hsig := W'.sum_complexSymmetricSignature_eq_zero hε
  have h := sum_cupCharacteristicNumber_eq_zero_of_sum_complexSymmetricSignature (FreeAbelian n)
    m p j hj hp (fun i => unitOrientation (M i) (ε i) (hε i)) hM hne (fun i => f i ≫ g) hsig
    (rationalCohomologyMap r p x) L
    (fun i => isSmoothHirzebruchLClass_unitOrientation (M i) (ε i) (hε i) j (L i) (hL i))
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h
  have e : rationalCohomologyMap (f i ≫ g) p (rationalCohomologyMap r p x) =
      rationalCohomologyMap (f i) p x := by
    rw [rationalCohomologyMap_map, Category.assoc, hgr, Category.comp_id]
  change _ = rationalCupProduct (M i).space p (4 * j) (m + 1) hp
    (rationalCohomologyMap (f i ≫ g) p (rationalCohomologyMap r p x)) (L i)
    (unitOrientation (M i) (ε i) (hε i)).rationalFundamentalClass
  rw [e, unitOrientation_rationalFundamentalClass, map_zsmul, zsmul_eq_mul]

end Novikov.WallSurgery.Tori
