module

public import Novikov.ClassifyingSupport
public import Novikov.CollapseSignatureClass
public import Novikov.PointSlantFinal
public import Novikov.AssemblyFinal
public import Novikov.SignatureZeroDegree
public import Novikov.SmoothTubular
public import Novikov.FiberInjective
public import Novikov.TransverseAdSimplexQuasiIso
public import Novikov.AssemblyInjectivity
public import Novikov.StableHurewiczKernel
public import Novikov.StableHurewiczSurjectivity

@[expose] public section

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite OAI.Topology.SingularHomology
  OAI.Analysis
open scoped Simplicial Manifold ContDiff

namespace Novikov

open RationalStableSemiSimplicialData ThomSpace PontryaginDef

attribute [local instance] ClosedOrientedManifold.charts

theorem regularOrbitHurewicz_bijective (G : Type) [Group G] (k : ℤ) :
    Function.Bijective (regularOrbitHurewicz G k) :=
  ⟨stableHurewicz_injective _ _ _ _,stableHurewicz_surjective _ _ _ _⟩

theorem novikov_reduce_countable (d : ℕ)
    (M M' : ClosedOrientedManifold d)
    (ψ : ContinuousMap.HomotopyEquiv M'.space M.space)
    (hcountable : ∀ (H : Type) [Group H] [Countable H]
      (f : M.space ⟶ classifyingSpace H)
      (i : ℕ) (hi : 4 * i ≤ d)
      (x : rationalCohomology (classifyingSpace H) (d - 4 * i)),
      (∃! L, PontryaginDef.IsSmoothHirzebruchLClass M i L) ∧
      (∃! L', PontryaginDef.IsSmoothHirzebruchLClass M' i L') ∧
      ∀ L L', PontryaginDef.IsSmoothHirzebruchLClass M i L →
        PontryaginDef.IsSmoothHirzebruchLClass M' i L' →
        cupCharacteristicNumber M' (TopCat.ofHom ψ.toFun ≫ f) (d - 4 * i) (4 * i)
          (by omega) x L' =
        cupCharacteristicNumber M f (d - 4 * i) (4 * i)
          (by omega) x L)
    (G : Type) [Group G]
    (f : M.space ⟶ classifyingSpace G)
    (i : ℕ) (hi : 4 * i ≤ d)
    (x : rationalCohomology (classifyingSpace G) (d - 4 * i)) :
    (∃! L, PontryaginDef.IsSmoothHirzebruchLClass M i L) ∧
    (∃! L', PontryaginDef.IsSmoothHirzebruchLClass M' i L') ∧
    ∀ L L', PontryaginDef.IsSmoothHirzebruchLClass M i L →
      PontryaginDef.IsSmoothHirzebruchLClass M' i L' →
      cupCharacteristicNumber M' (TopCat.ofHom ψ.toFun ≫ f) (d - 4 * i) (4 * i)
        (by omega) x L' =
      cupCharacteristicNumber M f (d - 4 * i) (4 * i)
        (by omega) x L := by
  let : CompactSpace M.space := M.compact
  obtain ⟨H, _, hc, g, hg⟩ := classifyingSpace_map_factors_finitely_generated M.space f
  let : Countable H := hc
  obtain ⟨he, he', hsign⟩ := hcountable H g i hi
    (rationalCohomologyMap (classifyingSpaceMap H.subtype) (d - 4 * i) x)
  refine ⟨he, he', ?_⟩
  intro L L' hL hL'
  rw [← hg, ← Category.assoc, cupCharacteristicNumber_factor, cupCharacteristicNumber_factor]
  exact hsign L L' hL hL'

theorem cupCharacteristicNumber_of_isEmpty {d p q : ℕ} {G : Type} [Group G]
    (M : ClosedOrientedManifold.{0} d) [IsEmpty M.space] (f : M.space ⟶ classifyingSpace G)
    (h : p+q = d) (x : rationalCohomology (classifyingSpace G) p)
    (c : rationalCohomology M.space q) : cupCharacteristicNumber M f p q h x c = 0 := by
  have h0 : M.rationalFundamentalClass = 0 := by
    refine (rationalOAIEquiv M.space d).injective ?_
    obtain ⟨z, hz, e⟩ := (singularComplex ℚ M.space).exists_representative d
      (rationalOAIEquiv M.space d M.rationalFundamentalClass)
    have : IsEmpty C(Simplex d, M.space) :=
      ⟨fun σ => isEmptyElim (σ (FunctionSimplex.stdSimplex.vertex 0))⟩
    have hz0 : z = 0 := Finsupp.ext fun σ => isEmptyElim σ
    rw [map_zero, ← e]
    exact (congrArg ((singularComplex ℚ M.space).quotientMap d)
      (Subtype.ext hz0 : (⟨z, hz⟩ : (singularComplex ℚ M.space).cycles d) = 0)).trans
      (map_zero _)
  unfold cupCharacteristicNumber
  rw [h0, map_zero]

section

attribute [-instance] CategoryTheory.ReflQuiver.toQuiver

theorem smoothNovikov (G : Type) [Group G] (d : ℕ)
    (M M' : ClosedOrientedManifold d)
    (hM : PontryaginDef.IsSmoothAtlas M) (hM' : PontryaginDef.IsSmoothAtlas M')
    (ψ : ContinuousMap.HomotopyEquiv M'.space M.space)
    (hψ : OrientationPreserving M M' ψ)
    (f : M.space ⟶ classifyingSpace G)
    (i : ℕ) (hi : 4 * i ≤ d)
    (x : rationalCohomology (classifyingSpace G) (d - 4 * i)) :
    (∃! L, PontryaginDef.IsSmoothHirzebruchLClass M i L) ∧
    (∃! L', PontryaginDef.IsSmoothHirzebruchLClass M' i L') ∧
    ∀ L L', PontryaginDef.IsSmoothHirzebruchLClass M i L →
      PontryaginDef.IsSmoothHirzebruchLClass M' i L' →
      cupCharacteristicNumber M' (TopCat.ofHom ψ.toFun ≫ f) (d - 4 * i) (4 * i)
        (Nat.sub_add_cancel hi) x L' =
      cupCharacteristicNumber M f (d - 4 * i) (4 * i)
        (Nat.sub_add_cancel hi) x L := by
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · exact novikov_zero_degree G d M M' ψ hψ f x
  obtain ⟨m, rfl⟩ : ∃ m, d = m+1 := ⟨d-1, by omega⟩
  refine novikov_reduce_countable (m+1) M M' ψ (fun H _ _ g j hj y => ?_) G f i hi x
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · exact novikov_zero_degree H (m+1) M M' ψ hψ g y
  refine ⟨isSmoothHirzebruchLClass_existsUnique M hM j,
    isSmoothHirzebruchLClass_existsUnique M' hM' j, fun L L' hL hL' => ?_⟩
  by_cases hne : Nonempty M.space
  swap
  · have : IsEmpty M.space := not_nonempty_iff.mp hne
    have : IsEmpty M'.space := ⟨fun a => hne ⟨ψ.toFun a⟩⟩
    rw [cupCharacteristicNumber_of_isEmpty, cupCharacteristicNumber_of_isEmpty]
  have hne' : Nonempty M'.space := hne.map ψ.invFun
  have := M.hausdorff
  have := M.compact
  have := M'.hausdorff
  have := M'.compact
  have : IsManifold 𝓘(ℝ, Fin (m+1) → ℝ) ∞ M.space := hM
  have : IsManifold 𝓘(ℝ, Fin (m+1) → ℝ) ∞ M'.space := hM'
  obtain ⟨r₀, hpt⟩ := exists_pointSlant j hj0 H
    (fun K => freeOrbitAugmentation_quasiIso H (regularOrbitHurewicz_bijective H) K)
  obtain ⟨d₁, h₁⟩ := exists_tubularEmbedding_forall M.space (n := m+1)
  obtain ⟨d₂, h₂⟩ := exists_tubularEmbedding_forall M'.space (n := m+1)
  let r := r₀ + d₁ + d₂
  obtain ⟨F⟩ := nonempty_fiberClass r
  obtain ⟨t, ht, hc⟩ := exists_transverseSignatureClass r m F
  obtain ⟨T⟩ := h₁ (r+2+m+1) (by omega)
  obtain ⟨T'⟩ := h₂ (r+2+m+1) (by omega)
  obtain ⟨D⟩ := hc H M hM hne g T
  obtain ⟨D'⟩ := hc H M' hM' hne' (TopCat.ofHom ψ.toFun ≫ g) T'
  obtain ⟨μ, hμ⟩ := hpt r (by omega) m hj F (by omega)
  refine (cupCharacteristicNumber_eq_of_transverseSignatureClass F t ht H (m+1-4*j) j (by omega)
    (fun K => freeOrbitAugmentation_quasiIso H (regularOrbitHurewicz_bijective H) K)
    ((actualAssemblyMap_bijective_iff H ((m+1 : ℕ):ℤ)).mp (assembly H _)).injective
    (fun K => quasiIso_transverseAdSimplexMap_borelOrbit (r+2+m+2) (r+2) H K)
    (quasiIso_transverseAdSimplexMap_classifyingSpace (r+2+m+2) (r+2) H)
    (by omega) μ hμ y M M' hM hM' g (TopCat.ofHom ψ.toFun ≫ g) D D'
    (complexSymmetricSignatureStableClass_natural ψ hψ).symm L L' hL hL').symm

end

end Novikov
