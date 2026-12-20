module

public import Novikov.SignatureSlantAssembly
public import Novikov.CollapseOrientation
public import Novikov.ZeroSimplexSignature
public import Novikov.TransverseAdSimplexQuasiIso

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite
  OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains OAI.Analysis
open scoped Simplicial Manifold ContDiff

namespace Novikov

open RationalStableSemiSimplicialData ThomSpace PontryaginDef

attribute [local instance] ClosedOrientedManifold.charts

theorem exists_transverseSignatureClass (r m : ℕ) (F : FiberClass r) : ∃ t : ℚ, t ≠ 0 ∧
    ∀ (H : Type) [Group H] [Countable H] (M : ClosedOrientedManifold.{0} (m+1)),
      IsSmoothAtlas M → Nonempty M.space → ∀ (f : M.space ⟶ classifyingSpace H),
      TubularEmbedding M.space (m+1) (r+2+m+1) →
      Nonempty (TransverseSignatureClass F t H M f) := by
  obtain ⟨t₀, ht₀, hcol⟩ := exists_collapseTransverseClass (m := m) F
  obtain ⟨u, hu⟩ := isUnit_orientationSign (m+1)
  have huu : orientationSign (m+1) * orientationSign (m+1) = 1 := by
    rw [← hu]
    exact congrArg Units.val (Int.units_mul_self u)
  refine ⟨(orientationSign (m+1) : ℚ) * t₀, mul_ne_zero ?_ ht₀, ?_⟩
  · refine Int.cast_ne_zero.mpr fun h => ?_
    rw [h, mul_zero] at huu
    exact zero_ne_one huu
  intro H _ _ M hM hne f T
  have : IsManifold 𝓘(ℝ, Fin (m+1) → ℝ) ∞ M.space := hM
  have : Nonempty M.space := hne
  have : Nonempty (classifyingSpace H) := hne.map f
  have hY := exists_classifyingRetract_classifyingSpace H
  obtain ⟨γ, X, ψ, x, w, z, hz, hx, hw, hγ, ⟨cc, s, hcs, hc, hs, hsign, hγc⟩, -, hlab,
      hcoord, hXf, hxa, ez, hwz, heq, ε, O, hε, hO, hOsub, hOemb, hXO⟩ :=
    hcol M (classifyingSpace H) T f.hom (exists_projectiveCoverModel hY)
      (boundaryNondegeneracy hY)
  obtain ⟨c, hcc, hfund, hcycle⟩ := collapse_orientation M T f.hom γ hγ cc s hcs hc hs hsign
    (fun y w hw A hA => ((hγc y w hw A).mp hA).2) X ψ hcoord ε hε O hO hOsub hOemb hXO
  have hX : AdditiveAdjoint.projectiveSphericalSimplexAt
      (pathMatrixAdjoint (classifyingSpace H)) (canonicalZeroProjectiveChain _)
      (canonicalZeroProjectiveChain_isZero _) ((r+2 : ℕ):ℤ) (r+2+m+1) X.ad := fun i =>
    congrArg TransverseAdSimplex.ad (hXf (semiSimplexFace i))
  have hsig := transverseAdTotalComparison_zeroFaces (G := H) (q := r+2+m+2) (k := r+2)
    (N := r+2+m+1) (m := m) M f hx X
    (TransverseAdSimplex.zeroSimplex (r+2+m+2) (r+2) (classifyingSpace H) (r+2+m+1)) hX rfl ψ
    (ContinuousMap.ext hlab) u c hcc hfund (by rw [hu]; exact hcycle) x hxa
  rw [hu] at hsig
  refine ⟨{
    tubular := T
    normal := γ
    normal_projection := hγ
    adCycle := orientationSign (m+1) • x
    baseCycle := orientationSign (m+1) • w
    chain := orientationSign (m+1) • z
    chain_cycle := Submodule.smul_mem _ _ hz
    chain_class := ?_
    base_eq := ?_
    thom_eq := ?_
    signature_eq := ?_ }⟩
  · refine (map_zsmul ((singularComplex ℚ (OrientedPlane (r+2+m+2) (r+2) ×
      classifyingSpace H)).quotientMap (m+1)) (orientationSign (m+1)) ⟨z, hz⟩).trans ?_
    refine (congrArg (orientationSign (m+1) • ·) ez).trans ?_
    rw [← Int.cast_smul_eq_zsmul ℚ, smul_smul]
  · rw [map_zsmul, map_zsmul]
    exact congrArg (orientationSign (m+1) • ·) hwz
  · rw [map_zsmul, map_zsmul, map_zsmul, map_zsmul]
    exact congrArg (orientationSign (m+1) • ·) heq
  · rw [map_zsmul, map_zsmul]
    refine (congrArg (orientationSign (m+1) • ·) hsig).trans ?_
    rw [smul_smul, huu, one_smul]

end Novikov
