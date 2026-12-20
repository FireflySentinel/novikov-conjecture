module
public import Novikov.TransverseAdLabelHomotopy
public import Novikov.TransverseAdEdge
public import Novikov.TransverseAdBoundaryExtension
public import Novikov.TransverseAdCoverTransport
public import Novikov.CollaredSymmetricSignature
public import Novikov.ZeroBoundaryCover

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive CategoryTheory.Idempotents
  HomologicalComplex Opposite OAI.Topology.SingularHomology
  OAI.Topology.SingularHomology.Chains OAI.Analysis
open scoped Simplicial Classical

namespace Novikov

theorem rationalization_cycleClass (X : TopCat.{0}) (n : ℕ) (c : Chains ℤ X n)
    (hc : c ∈ (singularComplex ℤ X).cycles n)
    (z : LinearMap.ker (chainDegreeShortComplex
      (freeSimplicialComplex (TopCat.toSSet.obj X)) n).g.hom)
    (hz : z.val = oaiIntegralChainToRationalFree X n c) :
    homologyMap (simpChainFreeComplexIso (TopCat.toSSet.obj X)).inv n
        (chainClass (freeSimplicialComplex (TopCat.toSSet.obj X)) n z) =
      integralToRationalHomology X n
        ((integralAbsoluteHomologyEquiv X n).symm ((singularComplex ℤ X).cycleClass c hc)) := by
  let S := TopCat.toSSet.obj X
  let A := singularComplex ℤ X
  let zi := (oaiIntegralCyclesEquiv A n).symm ⟨c, hc⟩
  have hzi : (oaiIntegralCyclesEquiv A n zi).val = c :=
    congrArg Subtype.val ((oaiIntegralCyclesEquiv A n).apply_symm_apply ⟨c, hc⟩)
  have hzi' : zi.val = c := hzi
  have h₁ : (integralAbsoluteHomologyEquiv X n).symm (A.cycleClass c hc) =
      integralChainClass (integralSingularChainFunctor.obj X) n
        (integralShortComplexCycleMap ((shortComplexFunctor' _ _ (n+1) n (n-1)).map
          (integralSingularOAI_iso X).inv) zi) := by
    have he := oaiIntegralHomologyEquiv_class A n zi
    have ht : A.cycleClass (oaiIntegralCyclesEquiv A n zi).val
        (oaiIntegralCyclesEquiv A n zi).property = A.cycleClass c hc := by
      apply congrArg (A.quotientMap n)
      exact Subtype.ext hzi
    rw [ht] at he
    change homologyMap (integralSingularOAI_iso X).inv n
      ((oaiIntegralHomologyEquiv A n).symm (A.cycleClass c hc)) = _
    rw [← he, LinearEquiv.symm_apply_apply]
    exact integralChainClass_natural (integralSingularOAI_iso X).inv n zi
  have h₂ : chainClass (freeSimplicialComplex S) n z =
      homologyMap (simpChainFreeComplexIso S).hom n
        (chainClass (rationalSingularChainFunctor.obj X) n
          (shortComplexCycleMap ((HomologicalComplex.shortComplexFunctor' _ _ (n+1) n (n-1)).map
            (simpChainFreeComplexIso S).inv) z)) := by
    have e := chainClass_natural (simpChainFreeComplexIso S).inv n z
    have e' := congrArg (homologyMap (simpChainFreeComplexIso S).hom n) e
    have i := ConcreteCategory.congr_hom (congrArg (fun g => homologyMap g n)
      (simpChainFreeComplexIso S).inv_hom_id) (chainClass (freeSimplicialComplex S) n z)
    rw [homologyMap_comp, homologyMap_id] at i
    exact i.symm.trans e'
  have h₃ : homologyMap (simpChainFreeComplexIso S).inv n
        (chainClass (freeSimplicialComplex S) n z) =
      chainClass (rationalSingularChainFunctor.obj X) n
        (shortComplexCycleMap ((HomologicalComplex.shortComplexFunctor' _ _ (n+1) n (n-1)).map
          (simpChainFreeComplexIso S).inv) z) :=
    chainClass_natural (simpChainFreeComplexIso S).inv n z
  rw [h₃, h₁, integralChainClass_eq_homologyπ, rationalChainClass_eq_homologyπ]
  symm
  apply integralToRationalHomology_cycle
  change integralToRationalChainDegree X n (oaiToIntegralSingular X n zi.val) =
    freeToSimpChain S n z.val
  have e := integerFreeChainToRational_integralToRational X n ((integerFreeChainToOAI X n).symm c)
  rw [LinearEquiv.apply_symm_apply] at e
  rw [hzi', hz]
  exact e

def ClosedOrientedManifold.withClass {d : ℕ} (M : ClosedOrientedManifold.{0} d) (u : ℤˣ)
    (c : integralHomology M.space d) (hc : c = (u : ℤ) • M.fundamentalClass) :
    ClosedOrientedManifold.{0} d where
  space := M.space
  hausdorff := M.hausdorff
  compact := M.compact
  secondCountable := M.secondCountable
  charts := M.charts
  fundamentalClass := c
  localOrientation x := by
    obtain ⟨e, he⟩ := M.localOrientation x
    refine ⟨e.trans (LinearEquiv.smulOfUnit u), ?_⟩
    change (u : ℤ) • e (localIntegralHomologyMap M.space x d c) = 1
    rw [hc, map_zsmul, map_zsmul, he, smul_eq_mul, smul_eq_mul, mul_one]
    exact congrArg Units.val (Int.units_mul_self u)

variable {q k : ℕ} {Y : Type} [TopologicalSpace Y]

theorem pushPairing_injective_of_split
    {X X' : AdditiveAdjoint.ProjectiveChain (C := PathMatrix Y)} (g : X ⟶ X')
    (hg : ∀ i, IsSplitMono (g.f i)) (n : ℤ)
    {a b : AdditiveAdjoint.GradedPairing (pathMatrixAdjoint Y) X n}
    (h : AdditiveAdjoint.pushPairing (pathMatrixAdjoint Y) g n a =
      AdditiveAdjoint.pushPairing (pathMatrixAdjoint Y) g n b) : a = b := by
  funext t
  have e := congrFun h t
  change AdditiveAdjoint.projectiveAdjoint (pathMatrixAdjoint Y) (g.f t.val.1) ≫ a t ≫
      g.f t.val.2 =
    AdditiveAdjoint.projectiveAdjoint (pathMatrixAdjoint Y) (g.f t.val.1) ≫ b t ≫
      g.f t.val.2 at e
  have := hg t.val.1
  have := hg t.val.2
  have : Epi (AdditiveAdjoint.projectiveAdjoint (pathMatrixAdjoint Y) (g.f t.val.1)) := by
    have : IsSplitEpi (AdditiveAdjoint.projectiveAdjoint (pathMatrixAdjoint Y) (g.f t.val.1)) :=
      ⟨⟨{ section_ := AdditiveAdjoint.projectiveAdjoint (pathMatrixAdjoint Y)
              (retraction (g.f t.val.1))
          id := by
            rw [← AdditiveAdjoint.projectiveAdjoint_comp, IsSplitMono.id,
              AdditiveAdjoint.projectiveAdjoint_id] }⟩⟩
    infer_instance
  exact (cancel_mono (g.f t.val.2)).1 ((cancel_epi _).1 e)

theorem exists_collaredNondegenerate (e : ℕ)
    {τ : C(Simplex (e+k+1), ThomSpace q k Y)} (hτ : IsTransverseSimplex τ)
    {G : Type} [Group G] (ψ : C(RealizationModel (groupNerve G), Y))
    (c : C(Y, RealizationModel (groupNerve G))) (hc : (ψ.comp c).Homotopic (ContinuousMap.id Y))
    (zf : ∀ i : Fin (e+k+2), ∀ p,
      Chains ℤ (zeroSet τ (facetMorphism i ≫ 𝟙 ⦋e+k+1⦌ₛ)) p)
    (hzf : ∀ i p, IsOrientedZeroChain τ (facetMorphism i ≫ 𝟙 ⦋e+k+1⦌ₛ) p (zf i p))
    (z : ∀ p, Chains ℤ (zeroSet τ (𝟙 ⦋e+k+1⦌ₛ)) p)
    (hzor : ∀ p, IsOrientedZeroChain τ (𝟙 ⦋e+k+1⦌ₛ) p (z p))
    (hz : ∀ p, boundary ℤ p (z (p+1)) = ∑ i : Fin (e+k+2), (-1 : ℤ)^i.val •
      push ℤ (zeroInclusion τ (𝟙 ⦋e+k+1⦌ₛ) (facetMorphism i)) p (zf i p))
    (T : ChainComplex (Karoubi (PathMatrix Y)) ℤ)
    (vt : ∀ (p : ℕ) (σ : C(Simplex p, zeroSet τ (𝟙 ⦋e+k+1⦌ₛ))),
      pathObj (zeroLabel τ (𝟙 ⦋e+k+1⦌ₛ) (σ (FunctionSimplex.stdSimplex.vertex 0))) ⟶ T.X p)
    (hv : IsVertexChain (zeroLabel τ (𝟙 ⦋e+k+1⦌ₛ)) T vt)
    (hcm : IsCoverModel (zeroLabel τ (𝟙 ⦋e+k+1⦌ₛ)) T vt)
    (hT0 : ∀ j : ℤ, j < 0 → IsZero (T.X j))
    (B : ChainComplex (Karoubi (PathMatrix Y)) ℤ) (hB0 : ∀ j : ℤ, j < 0 → IsZero (B.X j))
    (g : B ⟶ T) (hg : ∀ i, IsSplitMono (g.f i))
    (Φ : sieveChains (zeroLabel τ (𝟙 ⦋e+k+1⦌ₛ)) (boundarySieve τ) ⟶ naturalModule B)
    [QuasiIso Φ]
    (sq : Φ ≫ naturalModuleMap g =
      sieveChainsToCover (zeroLabel τ (𝟙 ⦋e+k+1⦌ₛ)) (boundarySieve τ) ≫
        coverChainMap (zeroLabel τ (𝟙 ⦋e+k+1⦌ₛ)) T vt hv.1)
    (s : AdditiveAdjoint.RelativeSymmetricStructure (pathMatrixAdjoint Y) g ((e+1 : ℕ) : ℤ))
    (hs : s.leading = averageDiagonal (zeroLabel τ (𝟙 ⦋e+k+1⦌ₛ)) T vt ((e+1 : ℕ) : ℤ) z) :
    AdditiveAdjoint.relativeSymmetricNondegenerate (pathMatrixAdjoint Y) s := by
  let F₀ : ⦋e+k+1⦌ₛ ⟶ ⦋e+k+1⦌ₛ := 𝟙 ⦋e+k+1⦌ₛ
  let f := zeroLabel τ F₀
  let V : Set (zeroSet τ F₀) := zeroEdge τ F₀
  let A : Set (TopCat.of (zeroSet τ F₀)) := zeroEdge τ F₀
  have hrank : e+k+1 = e+1+k := by omega
  obtain ⟨csA⟩ := hτ.exists_edge_chartedSpace F₀ hrank
  let := csA
  obtain ⟨csI, -, -⟩ := exists_interior_charted hτ F₀ hrank (Nat.succ_pos e)
  let := csI
  have : T2Space (TopCat.of (zeroSet τ F₀)) := inferInstanceAs (T2Space (zeroSet τ F₀))
  have : CompactSpace (TopCat.of (zeroSet τ F₀)) := inferInstanceAs (CompactSpace (zeroSet τ F₀))
  have : SecondCountableTopology (TopCat.of (zeroSet τ F₀)) :=
    inferInstanceAs (SecondCountableTopology (zeroSet τ F₀))
  obtain ⟨δ, hδ, hδ1, hcol⟩ := (hτ.comp F₀).isGoodSimplex.1
  obtain ⟨K⟩ : Nonempty (ManifoldCollar (TopCat.of (zeroSet τ F₀)) A) :=
    exists_manifoldCollar (τ.comp (simplexFace F₀)) hδ hδ1 hcol
  let y₀ : ∀ p, Chains ℤ (zeroEdge τ F₀) p := fun p =>
    ∑ i : Fin (e+k+2), (-1 : ℤ)^i.val • push ℤ (edgeInclusion τ F₀ i) p (zf i p)
  have hy₀ (p : ℕ) : push ℤ (subspaceVal V) p (y₀ p) = boundary ℤ p (z (p+1)) := by
    refine (map_sum _ _ _).trans (Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (hz p).symm)
    refine (map_zsmul _ _ _).trans (congrArg _ ?_)
    exact OAI.Topology.SingularHomology.push_comp ℤ (edgeInclusion τ F₀ i) (subspaceVal V) p (zf i p)
  have hzbc : zeroBoundaryChain τ F₀ e (fun i => zf i e) = orientationSign (e+1) • y₀ e := rfl
  have hmc : zeroBoundaryChain τ F₀ e (fun i => zf i e) ∈
      (singularComplex ℤ (zeroEdge τ F₀)).cycles e := by
    refine zeroBoundaryChain_cycle τ F₀ e (fun i => zf i e) ?_
    refine (hz e) ▸ ?_
    cases e with
    | zero => exact trivial
    | succ e => exact (singularComplex ℤ (zeroSet τ F₀)).d_sq _ _
  obtain ⟨u, hu⟩ := isUnit_orientationSign (e+1)
  have huu : (u : ℤ) * (u : ℤ) = 1 := congrArg Units.val (Int.units_mul_self u)
  have hy₀u : y₀ e = (u : ℤ) • zeroBoundaryChain τ F₀ e (fun i => zf i e) := by
    rw [hzbc, ← hu, smul_smul, huu, one_smul]
  have hy₀c : y₀ e ∈ (singularComplex ℤ (zeroEdge τ F₀)).cycles e := by
    rw [hy₀u]
    exact Submodule.smul_mem _ _ hmc
  let D₀ := zeroCollaredCycle hτ F₀ (fun i => zf i e) (z (e+1)) (hz e) (hzor (e+1))
  have hzD : z (e+1) = (u : ℤ) • D₀.chain := by
    change z (e+1) = (u : ℤ) • (orientationSign (e+1) • z (e+1))
    rw [← hu, smul_smul, huu, one_smul]
  have hD : boundary ℤ e (z (e+1)) = push ℤ (Chains.inclusion A) e (y₀ e) :=
    (hy₀ e).symm
  let D : ManifoldCollar.CollaredFundamentalCycle (W := TopCat.of (zeroSet τ F₀)) (A := A) e :=
    { boundaryClosed := D₀.boundaryClosed
      chain := z (e+1)
      edge := y₀ e
      edge_eq := hD
      localOrientation := fun x hx => by
        obtain ⟨g₀, hg₀⟩ := D₀.localOrientation x hx
        refine ⟨g₀.trans (LinearEquiv.smulOfUnit u), ?_⟩
        have key : ∀ (w : Chains ℤ (zeroSet τ F₀) (e+1)) (hw : w = (u : ℤ) • D₀.chain)
            (hcyc : Chains.boundary ℤ e w ∈
              Chains.supportedIn ℤ ({x}ᶜ : Set (zeroSet τ F₀)) e),
            ManifoldCollar.integralRelativeChainClass (W := TopCat.of (zeroSet τ F₀)) w
                ({x}ᶜ : Set (zeroSet τ F₀)) hcyc =
              (u : ℤ) • ManifoldCollar.integralRelativeChainClass
                (W := TopCat.of (zeroSet τ F₀)) D₀.chain ({x}ᶜ : Set (zeroSet τ F₀))
                (ManifoldCollar.integralRelativeChainClass_cycle D₀.chain D₀.edge D₀.edge_eq
                  x hx) := by
          intro w hw hcyc
          subst hw
          exact (congrArg ((Relative.complex ℤ ({x}ᶜ : Set (zeroSet τ F₀))).quotientMap (e+1))
            (Subtype.ext (map_zsmul ((Chains.supportedComplex ℤ
              ({x}ᶜ : Set (zeroSet τ F₀))).projection.f (e+1)) (u : ℤ) D₀.chain))).trans
            (map_zsmul ((Relative.complex ℤ ({x}ᶜ : Set (zeroSet τ F₀))).quotientMap (e+1))
              (u : ℤ) ⟨_, (Chains.supportedComplex ℤ
                ({x}ᶜ : Set (zeroSet τ F₀))).projection_mem_cycles.mpr
                (ManifoldCollar.integralRelativeChainClass_cycle D₀.chain D₀.edge D₀.edge_eq
                  x hx)⟩)
        change (u : ℤ) • g₀ _ = 1
        rw [key _ hzD, map_zsmul, hg₀, smul_eq_mul, smul_eq_mul, mul_one, huu] }
  let M₀ := zeroBoundaryManifold hτ F₀ (fun i => zf i e) (fun i => hzf i e) hmc
  let M : ClosedOrientedManifold.{0} e := M₀.withClass u
    ((integralAbsoluteHomologyEquiv (TopCat.of (zeroEdge τ F₀)) e).symm
      ((singularComplex ℤ (zeroEdge τ F₀)).cycleClass (y₀ e) hy₀c)) (by
      change _ = (u : ℤ) • (integralAbsoluteHomologyEquiv (TopCat.of (zeroEdge τ F₀)) e).symm
        ((singularComplex ℤ (zeroEdge τ F₀)).cycleClass _ hmc)
      refine Eq.trans ?_ (map_zsmul _ _ _)
      refine congrArg _ (Eq.trans ?_ (map_zsmul
        ((singularComplex ℤ (zeroEdge τ F₀)).quotientMap e) (u : ℤ) ⟨_, hmc⟩))
      exact congrArg ((singularComplex ℤ (zeroEdge τ F₀)).quotientMap e) (Subtype.ext hy₀u))
  let h' : M.space ≅ TopCat.of A := Iso.refl _
  have hedge : homologyMap (simpChainFreeComplexIso (TopCat.toSSet.obj (TopCat.of A))).inv e
        (chainClass _ e ⟨oaiIntegralChainToRationalFree (TopCat.of A) e D.edge,
          collaredEdge_rational_cycle D⟩) =
      rationalHomologyMap h'.hom e M.rationalFundamentalClass := by
    refine (rationalization_cycleClass (TopCat.of A) e (y₀ e) hy₀c _ rfl).trans ?_
    refine Eq.symm ?_
    exact (LinearMap.congr_fun (rationalHomologyMap_id (TopCat.of A) e) _).trans rfl
  obtain ⟨w, hw⟩ := exists_collaredEdgeChain M h' D hedge
  obtain ⟨H₀⟩ := hc
  let Fc : TopCat.of (zeroSet τ F₀) ⟶ classifyingSpace G :=
    TopCat.ofHom (c.comp f) ≫ (realizationModelIso (groupNerve G)).inv
  have hFc : classifyingModelMap Fc = c.comp f :=
    congrArg TopCat.Hom.hom ((Category.assoc _ _ _).trans
      ((congrArg (TopCat.ofHom (c.comp f) ≫ ·) (realizationModelIso (groupNerve G)).inv_hom_id).trans
        (Category.comp_id _)))
  obtain ⟨B₀, C₀, g₀, v₀, u₀, pair₀, hBz, hCz, hnd, hcmv, hcmu⟩ :=
    exists_collaredPathPair ψ K D Fc M h' w hw z y₀ rfl (by
      change push ℤ (ContinuousMap.id _) e (y₀ e) = y₀ e
      exact OAI.Topology.SingularHomology.push_id ℤ e (y₀ e))
  have H : ContinuousMap.Homotopy (coverBaseMap ψ Fc) f := by
    have e₁ : coverBaseMap ψ Fc = (ψ.comp c).comp f := by
      unfold coverBaseMap
      rw [hFc]
      rfl
    have e₂ : (ContinuousMap.id Y).comp f = f := ContinuousMap.id_comp f
    exact (H₀.comp (ContinuousMap.Homotopy.refl f)).cast e₁.symm e₂
  have pairT := vertexPair_traceVertex H C₀ (subspaceVal V) B₀ g₀ v₀ u₀ pair₀
  have hcmT := isCoverModel_traceVertex H C₀ v₀ hcmv
  have hcmU : IsCoverModel (f.comp (subspaceVal V)) B₀
      (traceVertex H (subspaceVal V) B₀ u₀) :=
    isCoverModel_traceVertex (f₀ := (coverBaseMap ψ Fc).comp (subspaceVal V))
      (f₁ := f.comp (subspaceVal V)) (H.comp (ContinuousMap.Homotopy.refl (subspaceVal V)))
      B₀ u₀ hcmu
  have hA : ∀ x : AdditiveAdjoint.ProperFaceOrder ⦋e+k+1⦌ₛ,
      ∃ i, faceSet τ x.val.face ⊆ facetSet τ i := fun x => by
    have hns : ¬ Function.Surjective (SemiSimplexCategory.homEquiv x.val.face.hom) := fun hs => by
      have h₁ := Fintype.card_le_of_surjective _ hs
      rw [Fintype.card_fin, Fintype.card_fin] at h₁
      exact absurd x.property (not_lt.mpr (Nat.le_of_succ_le_succ h₁))
    obtain ⟨b, hb⟩ := not_forall.mp hns
    exact ⟨b, fun w hw => hw b fun i hi => hb ⟨i, hi⟩⟩
  have hB : ∀ i : Fin (e+k+1+1), (facetSet τ i).Nonempty →
      ∃ x : AdditiveAdjoint.ProperFaceOrder ⦋e+k+1⦌ₛ, facetSet τ i ⊆ faceSet τ x.val.face := by
    intro i _
    refine ⟨⟨⟨(AdditiveAdjoint.projectiveAdFacet ⦋e+k+1⦌ₛ (Nat.succ_pos _) i).obj⟩,
      (AdditiveAdjoint.projectiveAdFacet ⦋e+k+1⦌ₛ (Nat.succ_pos _) i).property⟩,
      fun w hw b hb => ?_⟩
    have : b = i := by
      by_contra hne
      obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hne
      exact hb j hj
    rw [this]
    exact hw
  have hQ : ∀ (p : ℕ) (σ : C(Simplex p, zeroSet τ F₀)), (boundarySieve τ).mem p σ →
      ∀ a, σ a ∈ V := by
    rintro p σ ⟨x, -, hx⟩ a
    obtain ⟨i, hi⟩ := hA x
    exact ⟨i, hi (hx (Set.mem_range_self a))⟩
  have : QuasiIso (sieveToSubspace f V (boundarySieve τ) hQ) :=
    quasiIso_sieveToSubspace_faceSieve τ hτ.product
      (fun x : AdditiveAdjoint.ProperFaceOrder ⦋e+k+1⦌ₛ => faceSet τ x.val.face) hA hB hQ
  let W := Σ i : Fin (e+k+2), zeroSet τ (facetMorphism i ≫ F₀)
  let π : C(W, V) := ContinuousMap.sigma fun i => edgeInclusion τ F₀ i
  have hW : ∀ (p : ℕ) (σ : C(Simplex p, W)),
      (boundarySieve τ).mem p (((subspaceVal V).comp π).comp σ) := fun p σ => by
    obtain ⟨i, σ', rfl⟩ := σ.exists_lift_sigma
    refine ⟨⟨⟨(AdditiveAdjoint.projectiveAdFacet ⦋e+k+1⦌ₛ (Nat.succ_pos _) i).obj⟩,
      (AdditiveAdjoint.projectiveAdFacet ⦋e+k+1⦌ₛ (Nat.succ_pos _) i).property⟩, trivial, ?_⟩
    rintro _ ⟨a, rfl⟩ b hb
    have : b = i := by
      by_contra hne
      obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hne
      exact hb j hj
    subst this
    exact facet_apply_self b (σ' a).1
  let y : ∀ p, Chains ℤ W p := fun p =>
    ∑ i : Fin (e+k+2), (-1 : ℤ)^i.val •
      push ℤ (ContinuousMap.sigmaMk (X := fun i => zeroSet τ (facetMorphism i ≫ F₀)) i) p (zf i p)
  have hy (p : ℕ) : push ℤ π p (y p) = y₀ p := by
    refine (map_sum _ _ _).trans (Finset.sum_congr rfl fun i _ => ?_)
    refine (map_zsmul _ _ _).trans (congrArg _ ?_)
    exact OAI.Topology.SingularHomology.push_comp ℤ (ContinuousMap.sigmaMk i) π p (zf i p)
  obtain ⟨pair, hiff⟩ := isNondegeneratePair_iff_of_coverModels f V (boundarySieve τ) hQ
    π hW T vt hv hcm hT0 B hB0 g hg Φ sq
    C₀ _ B₀ _ g₀ pairT hcmT hcmU (fun j hj => hCz j (Or.inl hj)) (fun j hj => hBz j (Or.inl hj))
  have hz₀ : ∀ p : ℕ, (p : ℤ) = ((e+1 : ℕ) : ℤ)-1 → boundary ℤ p (z (p+1)) =
      push ℤ (subspaceVal V) p (push ℤ π p (y p)) := fun p _ =>
    (hy₀ p).symm.trans (congrArg (push ℤ (subspaceVal V) p) (hy p).symm)
  have hz₁ : ∀ p : ℕ, (p : ℤ) = ((e+1 : ℕ) : ℤ)-1 → boundary ℤ p (z (p+1)) =
      push ℤ ((subspaceVal V).comp π) p (y p) := fun p hp =>
    (hz₀ p hp).trans (OAI.Topology.SingularHomology.push_comp ℤ π (subspaceVal V) p (y p))
  have hz₂ : ∀ p : ℕ, (p : ℤ) = ((e+1 : ℕ) : ℤ)-1 → boundary ℤ p (z (p+1)) =
      push ℤ (subspaceVal V) p (y₀ p) := fun p _ => (hy₀ p).symm
  have hndT : IsNondegeneratePair pairT ((e+1 : ℕ) : ℤ) z y₀ hz₂ :=
    (isNondegeneratePair_traceVertex H C₀ (subspaceVal V) B₀ g₀ v₀ u₀ pair₀ pairT
      ((e+1 : ℕ) : ℤ) z y₀ hz₂).mpr (hnd _)
  have key : ∀ (y' : ∀ p : ℕ, Chains ℤ V p) (hy' : y' = y₀) hb,
      IsNondegeneratePair pairT ((e+1 : ℕ) : ℤ) z y' hb := by
    rintro y' rfl hb
    exact hndT
  have hpair : IsNondegeneratePair pair ((e+1 : ℕ) : ℤ) z y hz₁ :=
    (hiff ((e+1 : ℕ) : ℤ) z y hz₁ hz₀).mpr (key _ (funext hy) _)
  let vs := vertexStructure pair ((e+1 : ℕ) : ℤ) z y hz₁
  have hlead : s.leading = vs.leading := hs
  have hbd : s.boundaryStructure.leading = vs.boundaryStructure.leading := by
    refine pushPairing_injective_of_split g hg _ ?_
    exact s.leadingBoundary.symm.trans
      ((congrArg (AdditiveAdjoint.pairingBoundary (pathMatrixAdjoint Y) T _) hlead).trans
        vs.leadingBoundary)
  refine (AdditiveAdjoint.relativeSymmetricNondegenerate_iff_of_boundary (pathMatrixAdjoint Y)
    vs s 0 ?_ ?_).mp hpair
  · rw [map_zero, add_zero]
    exact hbd
  · rw [map_zero, add_zero]
    exact hlead

end Novikov

end
