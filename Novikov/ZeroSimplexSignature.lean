module

public import Novikov.StableSymmetricSignature
public import Novikov.TransverseAdCoverTransport
public import Novikov.TransverseAdModelComparison
public import Novikov.TransverseAdBorel
public import Novikov.ProjectiveGeneralCylinder
public import Novikov.SurgeryPairingHomotopy
public import Novikov.InducedSpectrum
public import Novikov.ProjectiveAdEdgeComparison
public import Novikov.TransverseAdHurewicz
public import Novikov.TransverseFilling
public import Novikov.CollaredBoundaryClass
public import Novikov.TransferOrientation
public import Novikov.StableSphericalClass
public import Novikov.ProjectiveStableHurewiczAdditivity
public import Novikov.ComplexRingLPeriodicity
public import Novikov.ProjectiveVertexComparison
public import Novikov.ProjectiveAdVertexIdentity

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits HomologicalComplex Opposite
  OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open scoped Simplicial Classical

namespace Novikov

open OAI.Analysis

open AdditiveAdjoint

local instance zeroSimplexSingleObjLinear (R : Type) [Ring R] [Algebra ℂ R] :
    CategoryTheory.Linear ℂ (SingleObj R) where
  homModule _ _ := inferInstanceAs (Module ℂ R)
  smul_comp _ _ _ c a b := mul_smul_comm c (b : R) (a : R)
  comp_smul _ _ _ a c b := smul_mul_assoc c (b : R) (a : R)

section Pairing

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C] (d : AdditiveAdjoint C)
  (H : ProjectiveHomUniqueHalf (C := C))

theorem pairingBoundaryNext_averageGradedPairing
    (X : AdditiveAdjoint.ProjectiveChain (C := C)) (n : ℤ)
    (p : d.GradedPairing X (n+1)) :
    d.pairingBoundaryNext X n (d.averageGradedPairing H X (n+1) p) =
      d.averageGradedPairing H X n (d.pairingBoundaryNext X n p) := by
  have key (r : ℤ) (h : r = n) (a : d.GradedPairing X r) (b : d.GradedPairing X n)
      (e : ∀ q : AdditiveAdjoint.GradingIndex n,
        a ⟨q.val, by have := q.property; omega⟩ = b q) (q : AdditiveAdjoint.GradingIndex n) :
      d.averageGradedPairing H X r a ⟨q.val, by have := q.property; omega⟩ =
        d.averageGradedPairing H X n b q := by
    subst h
    obtain rfl : a = b := funext e
    rfl
  funext q
  refine (congrFun (d.averageGradedPairing_boundary H X (n+1) p)
    ⟨q.val, by have := q.property; omega⟩).trans ?_
  exact key (n+1-1) (by omega) _ _ (fun _ => rfl) q

include H in
theorem structureHomotopic_of_higher_zero {X : AdditiveAdjoint.ProjectiveChain (C := C)} {n : ℤ}
    (p q : d.SymmetricStructure X n) (hp : p.higher = 0) (hq : q.higher = 0)
    (b : d.GradedPairing X (n+1))
    (hb : d.pairingBoundaryNext X n b = q.leading - p.leading) :
    d.structureHomotopic p q := by
  have sym (r : d.SymmetricStructure X n) (hr : r.higher = 0) :
      d.gradedTranspose X n r.leading = r.leading := by
    funext t
    have h := r.firstBoundary t
    rw [hr] at h
    simp only [Pi.zero_apply, map_zero] at h
    exact (sub_eq_zero.mp h.symm).symm
  have avg (x : d.GradedPairing X n) (hx : d.gradedTranspose X n x = x) :
      d.averageGradedPairing H X n x = x := by
    rw [d.averageGradedPairing_apply, hx, map_add]
    exact d.halfPairing_double H X n x
  refine ⟨d.averageGradedPairing H X (n+1) b, fun _ => 0, ?_, ?_, ?_⟩
  · intro t
    have h : d.pairingBoundaryNext X n (d.averageGradedPairing H X (n+1) b) =
        q.leading - p.leading := by
      rw [pairingBoundaryNext_averageGradedPairing, hb, map_sub, avg _ (sym q hq),
        avg _ (sym p hp)]
    exact congrFun h t
  · intro t
    rw [hp, hq, d.averageGradedPairing_transpose]
    simp
  · intro s t
    rw [hp, hq]
    simp

theorem homologyπ_eq_stableVertexHurewicz (P : RationalStableSemiSimplicialData.{v}) (k : ℤ)
    (B : (P.level k).obj (op ⦋0⦌ₛ)) (y : P.stableChains.cycles (-k))
    (hy : P.stableChains.iCycles (-k) y = P.stableGenerator k 0 (-k) (zero_sub k) B) :
    P.stableChains.homologyπ (-k) y = P.stableVertexHurewicz k B := by
  let φ := P.stableChains.isoSc' (1-k) (-k) (-k-1)
    (by simp only [ChainComplex.prev]; omega) (by simp)
  have h : ShortComplex.homologyMap φ.hom (P.stableChains.homologyπ (-k) y) =
      P.stableVertexHomologyClass k B := by
    refine (ConcreteCategory.congr_hom (ShortComplex.homologyπ_naturality φ.hom) y).trans ?_
    refine congrArg (P.stableVertexShortComplex k).homologyπ ?_
    apply (ModuleCat.mono_iff_injective (P.stableVertexShortComplex k).iCycles).mp inferInstance
    have h₁ := ConcreteCategory.congr_hom (ShortComplex.cyclesMap_i φ.hom) y
    refine h₁.trans (Eq.trans ?_ (ConcreteCategory.congr_hom
      (P.stableVertexShortComplex k).moduleCatCyclesIso_inv_iCycles
      ⟨P.stableGenerator k 0 (-k) (zero_sub k) B,
        P.stableGenerator_boundary_vertex k (-k) (zero_sub k) B⟩).symm)
    exact hy
  change _ = (ShortComplex.homologyMapIso φ).inv (P.stableVertexHomologyClass k B)
  rw [← h]
  exact (ConcreteCategory.congr_hom (ShortComplex.homologyMapIso φ).hom_inv_id _).symm

end Pairing

section Models

variable {Z W Y : Type} [TopologicalSpace Z] [TopologicalSpace W] [TopologicalSpace Y]

theorem isIso_coverChainsMap_homeomorph (g : C(Z, Y)) (ψ : W ≃ₜ Z) :
    IsIso (coverChainsMap g (ψ : C(W, Z))) := by
  have h (p : ℕ) : IsIso ((coverChainsMap g (ψ : C(W, Z))).f p) := by
    let f : C(W, Y) := g.comp (ψ : C(W, Z))
    have e (σ : C(Simplex p, Z)) : (ψ : C(W, Z)).comp ((ψ.symm : C(Z, W)).comp σ) = σ :=
      ContinuousMap.ext fun x => ψ.apply_symm_apply _
    have e' (τ : C(Simplex p, W)) : (ψ.symm : C(Z, W)).comp ((ψ : C(W, Z)).comp τ) = τ :=
      ContinuousMap.ext fun x => ψ.symm_apply_apply _
    have hv (σ : C(Simplex p, Z)) :
        coverComponent g σ =
          coverComponent f ((ψ.symm : C(Z, W)).comp σ) := by
      change coverComponent g σ = coverComponent g ((ψ : C(W, Z)).comp ((ψ.symm : C(Z, W)).comp σ))
      rw [e σ]
    have key (σ σ' : C(Simplex p, Z)) (h : σ' = σ)
        (h' : coverComponent g σ = coverComponent g σ') :
        eqToHom h' ≫ coverInclusion g σ' = coverInclusion g σ := by
      subst h
      exact Category.id_comp _
    have key' (τ τ' : C(Simplex p, W)) (h : τ' = τ)
        (h' : coverComponent f τ = coverComponent f τ') :
        eqToHom h' ≫ coverInclusion f τ' = coverInclusion f τ := by
      subst h
      exact Category.id_comp _
    refine ⟨Sigma.desc fun σ => eqToHom (hv σ) ≫
      coverInclusion f ((ψ.symm : C(Z, W)).comp σ), ?_, ?_⟩
    · refine Sigma.hom_ext _ _ fun τ => ?_
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
        (coverInclusion_coverChainsMap g (ψ : C(W, Z)) p τ)).trans ?_)
      refine (Sigma.ι_comp_desc _ _).trans (Eq.trans ?_ (Category.comp_id _).symm)
      exact key' τ _ (e' τ) (hv ((ψ : C(W, Z)).comp τ))
    · refine Sigma.hom_ext _ _ fun σ => ?_
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
        (Sigma.ι_comp_desc _ _)).trans ?_)
      refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
        (coverInclusion_coverChainsMap g (ψ : C(W, Z)) p
          ((ψ.symm : C(Z, W)).comp σ))).trans ?_)
      exact (key σ _ (e σ) (hv σ)).trans (Category.comp_id _).symm
  exact HomologicalComplex.Hom.isIso_of_components _

theorem isCoverModel_comp_homeomorph (g : C(Z, Y)) (ψ : W ≃ₜ Z)
    (K : ChainComplex (Karoubi (PathMatrix Y)) ℤ)
    (v : ∀ (p : ℕ) (σ : C(Simplex p, Z)),
      pathObj (g (σ (FunctionSimplex.stdSimplex.vertex 0))) ⟶ K.X p)
    (hv : IsVertexChain g K v) (hK : IsZero (K.X (-1))) (model : IsCoverModel g K v) :
    IsVertexChain (g.comp (ψ : C(W, Z))) K (fun p σ => v p ((ψ : C(W, Z)).comp σ)) ∧
      IsCoverModel (g.comp (ψ : C(W, Z))) K (fun p σ => v p ((ψ : C(W, Z)).comp σ)) := by
  have := isIso_coverChainsMap_homeomorph g ψ
  have := quasiIso_coverChainMap g K v hv.1 hK model
  let φ : coverChains (g.comp (ψ : C(W, Z))) ⟶ naturalModule K :=
    coverChainsMap g (ψ : C(W, Z)) ≫ coverChainMap g K v hv.1
  have : QuasiIso φ := inferInstance
  have e : chainMapVertex (g.comp (ψ : C(W, Z))) K φ =
      fun p σ => v p ((ψ : C(W, Z)).comp σ) := by
    funext p σ
    refine (pathYoneda Y).map_injective ?_
    rw [map_chainMapVertex]
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
      (coverInclusion_coverChainsMap g (ψ : C(W, Z)) p σ)).trans (Sigma.ι_comp_desc _ _))
  have hc := isCoverModel_chainMapVertex (g.comp (ψ : C(W, Z))) K φ hK
  have hb := chainMapVertex_boundary (g.comp (ψ : C(W, Z))) K φ
  rw [e] at hc hb
  exact ⟨⟨hb, fun σ => hv.2 ((ψ : C(W, Z)).comp σ)⟩, hc⟩

theorem exists_coverModel_vertexComparison (f : C(Z, Y))
    (K L : ChainComplex (Karoubi (PathMatrix Y)) ℤ)
    (v : ∀ (p : ℕ) (σ : C(Simplex p, Z)),
      pathObj (f (σ (FunctionSimplex.stdSimplex.vertex 0))) ⟶ K.X p)
    (u : ∀ (p : ℕ) (σ : C(Simplex p, Z)),
      pathObj (f (σ (FunctionSimplex.stdSimplex.vertex 0))) ⟶ L.X p)
    (hv : IsVertexChain f K v) (hu : IsVertexChain f L u)
    (hcv : IsCoverModel f K v) (hcu : IsCoverModel f L u)
    (hK : ∀ j : ℤ, j < 0 → IsZero (K.X j)) (hL : ∀ j : ℤ, j < 0 → IsZero (L.X j)) :
    ∃ (e : HomotopyEquiv L K)
      (H : ∀ (p : ℕ) (σ : C(Simplex p, Z)),
        pathObj (f (σ (FunctionSimplex.stdSimplex.vertex 0))) ⟶ K.X (p+1)),
      IsVertexHomotopy (f := f) (fun p σ => u p σ ≫ e.hom.f p) v H := by
  obtain ⟨φK, hφK⟩ := exists_coverModel_homotopyEquiv f K v hv.1 hK hcv
  obtain ⟨φL, hφL⟩ := exists_coverModel_homotopyEquiv f L u hu.1 hL hcu
  let E := φL.symm.trans φK
  let a : L ⟶ K := preimageChainMap (pathYoneda Y) E.hom
  have ea : ((pathYoneda Y).mapHomologicalComplex (ComplexShape.down ℤ)).map a = E.hom :=
    map_preimageChainMap _ _
  obtain ⟨e, he⟩ := homotopyEquivalences_of_map (pathYoneda Y) a (by rw [ea]; exact ⟨E, rfl⟩)
  have m : extendMap (coverChainMap f L u hu.1 ≫ naturalModuleMap a) naturalChainEmbedding ≫
      naturalModuleExtend K hK = φL.hom ≫ E.hom := by
    rw [extendMap_comp, Category.assoc, naturalModuleExtend_naturality a hL hK, ea, hφL,
      Category.assoc]
  let H₀ : Homotopy (φL.hom ≫ E.hom) φK.hom :=
    (Homotopy.ofEq (Category.assoc _ _ _).symm).trans
      ((φL.homotopyHomInvId.compRight φK.hom).trans (Homotopy.ofEq (Category.id_comp _)))
  have H₁ := (Homotopy.ofEq m).trans (H₀.trans (Homotopy.ofEq hφK))
  have v₁ : chainMapVertex f K (coverChainMap f L u hu.1 ≫ naturalModuleMap a) =
      fun p σ => u p σ ≫ a.f p := by
    funext p σ
    refine (pathYoneda Y).map_injective ?_
    rw [map_chainMapVertex, (pathYoneda Y).map_comp]
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (Sigma.ι_comp_desc _ _))
  have v₂ : chainMapVertex f K (coverChainMap f K v hv.1) = v := by
    funext p σ
    refine (pathYoneda Y).map_injective ?_
    rw [map_chainMapVertex]
    exact Sigma.ι_comp_desc _ _
  have h := isVertexHomotopy_of_homotopy f hK _ _ H₁
  rw [v₁, v₂] at h
  generalize homotopyVertex f H₁.hom = H at h
  rw [show a = e.hom from he.symm] at h
  exact ⟨e, H, h⟩

theorem exists_averageDiagonal_sub_of_vertexHomotopy (f : C(Z, Y))
    (K : ChainComplex (Karoubi (PathMatrix Y)) ℤ)
    (v v' : ∀ (p : ℕ) (σ : C(Simplex p, Z)),
      pathObj (f (σ (FunctionSimplex.stdSimplex.vertex 0))) ⟶ K.X p)
    (H : ∀ (p : ℕ) (σ : C(Simplex p, Z)),
      pathObj (f (σ (FunctionSimplex.stdSimplex.vertex 0))) ⟶ K.X (p+1))
    (hv : IsVertexChain f K v) (hv' : IsVertexChain f K v') (hH : IsVertexHomotopy v v' H)
    (n : ℤ) (z : ∀ p : ℕ, Chains ℤ Z p)
    (hz : ∀ p : ℕ, (p : ℤ) = n-1 → boundary ℤ p (z (p+1)) = 0) :
    ∃ b : (pathMatrixAdjoint Y).GradedPairing K (n+1),
      (pathMatrixAdjoint Y).pairingBoundaryNext K n b =
        averageDiagonal f K v n z - averageDiagonal f K v' n z := by
  let V := cylinderVertex K v v' H
  have hV := isVertexChain_cylinder hv hv' hH
  let D := averageDiagonal f (K ⊞ coverPath K) V n z
  have hD : (pathMatrixAdjoint Y).pairingBoundary (K ⊞ coverPath K) n D = 0 := by
    refine (pairingBoundary_averageDiagonal f _ V hV n z (fun _ => 0) hz).trans ?_
    refine (congrArg (AdditiveAdjoint.averageGradedPairing _ _ _ _) ?_).trans (map_zero _)
    exact map_zero (cycleDiagonalHom f (K ⊞ coverPath K) V (n-1))
  have h₁ : (pathMatrixAdjoint Y).pushPairing (coverCylinderFirst K) n D =
      averageDiagonal f K v' n z :=
    pushPairing_averageDiagonal_self f K v' _ V (coverCylinderFirst K)
      (fun p σ => (cylinderVertex_first v v' H p σ).symm) n z
  have h₀ : (pathMatrixAdjoint Y).pushPairing (coverCylinderZeroth K) n D =
      averageDiagonal f K v n z :=
    pushPairing_averageDiagonal_self f K v _ V (coverCylinderZeroth K)
      (fun p σ => (cylinderVertex_zeroth v v' H p σ).symm) n z
  let h₂ : Homotopy
      ((biprod.snd : K ⊞ coverPath K ⟶ coverPath K) ≫ coverPathProjection K) 0 :=
    (Homotopy.ofEq (by rw [Category.id_comp])).trans
      ((((coverPathContraction K).compRight (coverPathProjection K)).compLeft
        (biprod.snd : K ⊞ coverPath K ⟶ coverPath K)).trans
          (Homotopy.ofEq (by rw [zero_comp, comp_zero])))
  have h : Homotopy (coverCylinderZeroth K) (coverCylinderFirst K) :=
    ((Homotopy.refl (biprod.fst : K ⊞ coverPath K ⟶ K)).add h₂).trans
      (Homotopy.ofEq (add_zero _))
  exact ⟨_, ((pathMatrixAdjoint Y).pushPairingDifference_boundary n D hD h).trans
    (congrArg₂ (· - ·) h₀ h₁)⟩

end Models

section Ring

variable (G : Type) [Group G]

def classifyingRingFunctor :
    PathLinear (classifyingSpace G) ⥤ SingleObj (MonoidAlgebra ℂ G) :=
  (classifyingBorelLabelling G).functor ⋙ terminalAlgebraicTransportToRing G

instance classifyingRingFunctor_additive : (classifyingRingFunctor G).Additive := by
  unfold classifyingRingFunctor
  infer_instance

theorem classifyingRingFunctor_adj {X Z : PathLinear (classifyingSpace G)} (a : X ⟶ Z) :
    (classifyingRingFunctor G).map ((pathLinearAdjoint (classifyingSpace G)).adj X Z a) =
      (singleObjAdjointData (MonoidAlgebra ℂ G)).adj _ _ ((classifyingRingFunctor G).map a) :=
  (congrArg (terminalAlgebraicTransportToRing G).map
    ((classifyingBorelLabelling G).functor_adj a)).trans
      (terminalAlgebraicTransportToRing_adjoint G _)

theorem transverseAdTotalComparison_terminal (q k : ℕ) :
    transverseAdTotalComparison G q k ≫
        (terminalAlgebraicTransportSpectrumIso strictProjectiveAdTransport G).hom =
      transverseAdStableMap q k (classifyingSpace G) ≫
        projectiveStableMap strictProjectiveAdTransport (classifyingRingFunctor G)
          (pathLinearAdjoint (classifyingSpace G)) (singleObjAdjointData (MonoidAlgebra ℂ G))
          (fun a => classifyingRingFunctor_adj G a) := by
  refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
  exact (projectiveStableMap_comp strictProjectiveAdTransport (classifyingBorelLabelling G).functor
    (pathLinearAdjoint (classifyingSpace G)) (algebraicAdjointData G _)
    (fun f => (classifyingBorelLabelling G).functor_adj f) (terminalAlgebraicTransportToRing G)
    (singleObjAdjointData (MonoidAlgebra ℂ G))
    (fun f => terminalAlgebraicTransportToRing_adjoint G f)).symm

theorem borelDeck_universalLoop (g k : G) {c : RealizationModel (groupNerve G)}
    (hk : borelBaseLift G c = k • universalBaseVertex G)
    (γ : Path (universalBaseVertex G) (g⁻¹ • universalBaseVertex G)) (δ : Path c c)
    (hδ : ∀ t, δ t = universalGroupProjection G (γ t)) :
    borelDeck G (Path.Homotopic.Quotient.mk δ) = k * g⁻¹ * k⁻¹ := by
  let cov := universalGroupProjection_isCoveringMap G
  have ha : universalGroupProjection G (universalBaseVertex G) = c := by
    rw [← universalGroupProjection_borelBaseLift G c, hk, universalGroupProjection_smul]
  have h₁ : (cov.monodromy (Path.Homotopic.Quotient.mk δ) ⟨universalBaseVertex G, ha⟩).1 =
      g⁻¹ • universalBaseVertex G := by
    refine (cov.monodromy_eq_apply_one (Γ := γ.toContinuousMap) (funext fun t => (hδ t).symm)
      γ.source).trans ?_
    exact γ.target
  refine borelDeck_eq G _ _ ?_
  have h₂ := universalGroup_monodromy_smul G (Path.Homotopic.Quotient.mk δ) k
    ⟨universalBaseVertex G, ha⟩
  have h₃ : (⟨borelBaseLift G c, universalGroupProjection_borelBaseLift G c⟩ :
      universalGroupProjection G ⁻¹' {c}) =
        ⟨k • universalBaseVertex G, (universalGroupProjection_smul k _).trans ha⟩ :=
    Subtype.ext hk
  rw [h₃, h₂, h₁, hk, ← mul_smul, ← mul_smul]
  congr 1
  group

theorem exists_classifyingRingFunctor_natIso :
    ∃ e : ringFunctor (rationalGroupRingComplexification G) ≅
        coverPathFunctor (realizationModelIso (groupNerve G)).inv.hom ⋙ classifyingRingFunctor G,
      ∀ X, (singleObjAdjointData (MonoidAlgebra ℂ G)).adj _ _ (e.hom.app X) = e.inv.app X := by
  let ψ : C(RealizationModel (groupNerve G), classifyingSpace G) :=
    (realizationModelIso (groupNerve G)).inv.hom
  let L := classifyingBorelLabelling G
  let c : RealizationModel (groupNerve G) := L.model (coverBasepoint ψ)
  have hc : c = universalGroupProjection G (universalBaseVertex G) :=
    ConcreteCategory.congr_hom (realizationModelIso (groupNerve G)).inv_hom_id
      (universalProjectionMap G (universalBaseVertex G))
  obtain ⟨k, hk⟩ := (universalGroupProjection_isQuotientCoveringMap G).apply_eq_iff_mem_orbit.mp
    ((universalGroupProjection_borelBaseLift G c).trans hc)
  change k • universalBaseVertex G = borelBaseLift G c at hk
  have hdeck (g : G) : borelDeck G (Path.Homotopic.Quotient.map (coverLoop ψ g) L.model) =
      k * g⁻¹ * k⁻¹ := by
    let γ := PathConnectedSpace.somePath (universalBaseVertex G) (g⁻¹ • universalBaseVertex G)
    have he (e : UniversalGroupSpace G) :
        L.model (classifyingPathProjection ψ e) = universalGroupProjection G e :=
      ConcreteCategory.congr_hom (realizationModelIso (groupNerve G)).inv_hom_id
        (universalProjectionMap G e)
    let δ : Path c c :=
      { toFun := fun t => universalGroupProjection G (γ t)
        continuous_toFun := (universalProjectionMap G).continuous.comp γ.continuous
        source' := by rw [γ.source, hc]
        target' := by rw [γ.target, universalGroupProjection_smul, hc] }
    have e : Path.Homotopic.Quotient.map (coverLoop ψ g) L.model =
        Path.Homotopic.Quotient.mk δ := by
      unfold coverLoop coverArrow
      exact congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t => he (γ t)))
    rw [e]
    exact borelDeck_universalLoop G g k hk.symm γ δ (fun _ => rfl)
  let K := coverPathFunctor ψ ⋙ classifyingRingFunctor G
  have hK (a : coverGroupRing G) :
      (show MonoidAlgebra ℂ G from K.map (X := SingleObj.star _) (Y := SingleObj.star _) a) =
        MonoidAlgebra.single k 1 * rationalGroupRingComplexification G a *
          MonoidAlgebra.single k⁻¹ 1 := by
    induction a using MonoidAlgebra.induction_linear with
    | zero =>
      rw [map_zero, mul_zero, zero_mul]
      exact Functor.map_zero K _ _
    | add a b ha hb =>
      rw [map_add, mul_add, add_mul, ← ha, ← hb]
      exact K.map_add
    | single g r =>
      have h₁ : K.map (X := SingleObj.star _) (Y := SingleObj.star _)
            (MonoidAlgebra.single g r) =
          (classifyingRingFunctor G).map (Finsupp.single (coverLoopArrow ψ g) (r : ℂ)) :=
        congrArg (classifyingRingFunctor G).map (coverGroupRingPath_single ψ g r)
      rw [h₁]
      refine (congrArg (terminalAlgebraicTransportToRing G).map
        (L.functor_single (coverLoopArrow ψ g) (r : ℂ))).trans ?_
      change MonoidAlgebra.single (borelDeck G (Path.Homotopic.Quotient.map
        (coverLoop ψ g) L.model))⁻¹ (r : ℂ) = _
      rw [hdeck g]
      change _ = MonoidAlgebra.single k 1 *
        MonoidAlgebra.mapRingHom G (Rat.castHom ℂ) (MonoidAlgebra.single g r) *
          MonoidAlgebra.single k⁻¹ 1
      rw [MonoidAlgebra.mapRingHom_single, MonoidAlgebra.single_mul_single,
        MonoidAlgebra.single_mul_single, one_mul, mul_one]
      congr 1
      group
  have h₁ : (MonoidAlgebra.single k⁻¹ (1:ℂ)) * MonoidAlgebra.single k 1 = 1 := by
    rw [MonoidAlgebra.single_mul_single, inv_mul_cancel, one_mul]
    rfl
  have h₂ : (MonoidAlgebra.single k (1:ℂ)) * MonoidAlgebra.single k⁻¹ 1 = 1 := by
    rw [MonoidAlgebra.single_mul_single, mul_inv_cancel, one_mul]
    rfl
  let η : ringFunctor (rationalGroupRingComplexification G) ≅ K :=
    NatIso.ofComponents (fun _ =>
      { hom := (MonoidAlgebra.single k 1 : MonoidAlgebra ℂ G)
        inv := (MonoidAlgebra.single k⁻¹ 1 : MonoidAlgebra ℂ G)
        hom_inv_id := h₁
        inv_hom_id := h₂ }) (by
      intro X Y a
      change (MonoidAlgebra.single k 1 : MonoidAlgebra ℂ G) *
          rationalGroupRingComplexification G a =
        (show MonoidAlgebra ℂ G from K.map (X := SingleObj.star _) (Y := SingleObj.star _) a) *
          MonoidAlgebra.single k 1
      rw [hK, mul_assoc _ (MonoidAlgebra.single k⁻¹ (1:ℂ)), h₁, mul_one])
  refine ⟨η, fun X => ?_⟩
  change star (MonoidAlgebra.single k (1:ℂ) : MonoidAlgebra ℂ G) = MonoidAlgebra.single k⁻¹ 1
  rw [groupRingStar_single, star_one]

end Ring

section Signature

variable {G : Type} [Group G] {m : ℕ} (M : ClosedOrientedManifold.{0} m)
  (f : M.space ⟶ classifyingSpace G)

theorem exists_closedCoverSignature_comparison
    (C : ChainComplex (Karoubi (PathMatrix (classifyingSpace G))) ℤ)
    (v : ∀ (p : ℕ) (σ : C(Simplex p, M.space)),
      pathObj (f.hom (σ (FunctionSimplex.stdSimplex.vertex 0))) ⟶ C.X p)
    (hv : IsVertexChain f.hom C v) (hcm : IsCoverModel f.hom C v)
    (hC : ∀ j : ℤ, j < 0 → IsZero (C.X j))
    (z : ∀ p : ℕ, Chains ℤ M.space p)
    (hz : ∀ p : ℕ, (p : ℤ) = m-1 → boundary ℤ p (z (p+1)) = 0)
    (w : freeSimplicialChain (TopCat.toSSet.obj M.space) (m+1))
    (hw : M.fundamentalFreeCycle = oaiIntegralChainToRationalFree M.space m (z m) +
      freeSimplicialBoundary (TopCat.toSSet.obj M.space) m w) :
    ∃ (E : HomotopyEquiv (complexSymmetricSignaturePoincare M f).chain
        ((projectiveChainMapFunctor (classifyingRingFunctor G)).obj C))
      (b : (complexGroupRingAdjoint G).GradedPairing
        ((projectiveChainMapFunctor (classifyingRingFunctor G)).obj C) ((m:ℤ)+1)),
      (complexGroupRingAdjoint G).pairingBoundaryNext _ (m:ℤ) b =
        mapGradedPairing (classifyingRingFunctor G)
            (pathLinearAdjoint (classifyingSpace G)) (singleObjAdjointData (MonoidAlgebra ℂ G))
            (fun a => classifyingRingFunctor_adj G a) C m (averageDiagonal f.hom C v m z) -
          (complexGroupRingAdjoint G).pushPairing E.hom m
            (complexSymmetricSignaturePoincare M f).structureData.leading := by
  let ψ : C(RealizationModel (groupNerve G), classifyingSpace G) :=
    (realizationModelIso (groupNerve G)).inv.hom
  let P := (matrixCoverModel_exists M f).some
  let K := matrixCoverModelExtended P
  let B := coverPathChain ψ K
  let u := coverChainVertex ψ f P
  have hbase : coverBaseMap ψ f = f.hom := by
    refine ContinuousMap.ext fun x => ?_
    exact ConcreteCategory.congr_hom (realizationModelIso (groupNerve G)).hom_inv_id (f x)
  have hu₀ : IsVertexChain (coverBaseMap ψ f) B u := coverChainVertex_isVertexChain ψ f P
  have hcu₀ : IsCoverModel (coverBaseMap ψ f) B u := coverChainVertex_isCoverModel ψ f P
  have hB : ∀ j : ℤ, j < 0 → IsZero (B.X j) := fun j hj =>
    (coverPathCompleted ψ).map_isZero (matrixCoverModelExtended_bounded P j (Or.inl hj))
  have hdiag : mapGradedPairing (coverPathFunctor ψ) (singleObjAdjointData (coverGroupRing G))
        (pathLinearAdjoint (classifyingSpace G)) (coverPathFunctor_adj ψ) K (m:ℤ)
        (projectiveDiagonal (classifyingCoverSingularAction f) (coverAdjoint G)
          (matrixCoverEquivariantPath P) (classifyingCoverSingularFreeOrbit f) m
          (oaiIntegralChainToRationalFree M.space m (z m))) =
      cycleDiagonal (coverBaseMap ψ f) B u (m:ℤ) z :=
    coverDiagonal_transport ψ f P m z
  have key : ∀ (g : C(M.space, classifyingSpace G)) (hg : g = f.hom)
      (u' : ∀ (p : ℕ) (σ : C(Simplex p, M.space)),
        pathObj (g (σ (FunctionSimplex.stdSimplex.vertex 0))) ⟶ B.X p),
      IsVertexChain g B u' → IsCoverModel g B u' →
      ∀ D, D = cycleDiagonal g B u' (m:ℤ) z →
      ∃ (e : HomotopyEquiv B C) (β : (pathMatrixAdjoint (classifyingSpace G)).GradedPairing C
          ((m:ℤ)+1)),
        (pathMatrixAdjoint (classifyingSpace G)).pairingBoundaryNext C (m:ℤ) β =
          averageDiagonal f.hom C v m z -
            (pathMatrixAdjoint (classifyingSpace G)).pushPairing e.hom (m:ℤ)
              (AdditiveAdjoint.averageGradedPairing (pathMatrixAdjoint (classifyingSpace G))
                (AdditiveAdjoint.karoubiComplexUniqueHalf
                  (C := PathMatrix (classifyingSpace G))) B (m:ℤ) D) := by
    intro g hg u' hu hcu D hD
    subst hg
    obtain ⟨e, H, hH⟩ := exists_coverModel_vertexComparison f.hom C B v u' hv hu hcm hcu hC hB
    have hue : IsVertexChain f.hom C (fun p σ => u' p σ ≫ e.hom.f p) :=
      isVertexChain_map f.hom e.hom hC u' hu
    obtain ⟨β, hβ⟩ := exists_averageDiagonal_sub_of_vertexHomotopy f.hom C v
      (fun p σ => u' p σ ≫ e.hom.f p) (fun p σ => -H p σ) hv hue (by
        constructor
        · intro σ
          have h := hH.zero σ
          rw [Preadditive.neg_comp, ← h, neg_sub]
        · intro p σ
          have h := hH.succ p σ
          have e₁ : ∑ i : Fin (p+2), (-1 : ℤ)^i.val •
                (pathHom (singularEdge f.hom σ (FunctionSimplex.stdSimplex.vertex 0)
                  (facet i (FunctionSimplex.stdSimplex.vertex 0))) ≫ (-H p (σ.comp (facet i))) :
                    pathObj (f.hom (σ (FunctionSimplex.stdSimplex.vertex 0))) ⟶
                      C.X (p+1 : ℕ)) =
              -∑ i : Fin (p+2), (-1 : ℤ)^i.val •
                (pathHom (singularEdge f.hom σ (FunctionSimplex.stdSimplex.vertex 0)
                  (facet i (FunctionSimplex.stdSimplex.vertex 0))) ≫ H p (σ.comp (facet i)) :
                    pathObj (f.hom (σ (FunctionSimplex.stdSimplex.vertex 0))) ⟶
                      C.X (p+1 : ℕ)) := by
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Preadditive.comp_neg, smul_neg]
          rw [e₁, Preadditive.neg_comp, ← neg_add, ← h, neg_sub]) m z hz
    refine ⟨e, β, hβ.trans (congrArg (averageDiagonal f.hom C v m z - ·) ?_)⟩
    rw [hD]
    exact ((AdditiveAdjoint.averageGradedPairing_push (pathMatrixAdjoint (classifyingSpace G))
      (AdditiveAdjoint.karoubiComplexUniqueHalf (C := PathMatrix (classifyingSpace G))) e.hom
      (m:ℤ) _).trans (congrArg _ (pushPairing_cycleDiagonal f.hom C
        (fun p σ => u' p σ ≫ e.hom.f p) (ContinuousMap.id M.space) f.hom rfl B u' e.hom
        (fun p σ => (Category.id_comp _).symm) (m:ℤ) z) |>.trans (congrArg _ (by
          exact congrArg (cycleDiagonal f.hom C (fun p σ => u' p σ ≫ e.hom.f p) (m:ℤ))
            (funext fun p => push_id ℤ p (z p)))))).symm
  obtain ⟨e, β, hβ⟩ := key (coverBaseMap ψ f) hbase u hu₀ hcu₀ _ hdiag
  obtain ⟨η, hη⟩ := exists_classifyingRingFunctor_natIso G
  let F := classifyingRingFunctor G
  let Fc := coverPathFunctor ψ
  let c := ringFunctor (rationalGroupRingComplexification G)
  let dℚ := singleObjAdjointData (coverGroupRing G)
  let dP := pathLinearAdjoint (classifyingSpace G)
  let dℂ := singleObjAdjointData (MonoidAlgebra ℂ G)
  have hc : ∀ {X Y : SingleObj (coverGroupRing G)} (a : X ⟶ Y),
      c.map (dℚ.adj X Y a) = dℂ.adj (c.obj X) (c.obj Y) (c.map a) :=
    fun a => rationalGroupRingComplexification_star a
  have hFc : ∀ {X Y : SingleObj (coverGroupRing G)} (a : X ⟶ Y),
      (Fc ⋙ F).map (dℚ.adj X Y a) = dℂ.adj ((Fc ⋙ F).obj X) ((Fc ⋙ F).obj Y) ((Fc ⋙ F).map a) :=
    fun a => (congrArg F.map (coverPathFunctor_adj ψ a)).trans
      (classifyingRingFunctor_adj G (Fc.map a))
  have : (Fc ⋙ F).Additive := inferInstance
  let T := (projectiveChainNatIso c (Fc ⋙ F) η).app K
  let E₀ : HomotopyEquiv ((projectiveChainMapFunctor c).obj K)
      ((projectiveChainMapFunctor F).obj C) :=
    (HomotopyEquiv.ofIso T).trans ((completedProjectiveFunctor F).mapHomotopyEquiv e)
  let DK := coverMatrixDiagonal P
  let Dz := projectiveDiagonal (classifyingCoverSingularAction f) (coverAdjoint G)
    (matrixCoverEquivariantPath P) (classifyingCoverSingularFreeOrbit f) m
    (oaiIntegralChainToRationalFree M.space m (z m))
  let Dw : (coverAdjoint G).GradedPairing K ((m:ℤ)+1) :=
    projectiveDiagonal (classifyingCoverSingularAction f) (coverAdjoint G)
      (matrixCoverEquivariantPath P) (classifyingCoverSingularFreeOrbit f) (m+1) w
  have hDK : DK = Dz + (coverAdjoint G).pairingBoundaryNext K (m:ℤ) Dw := by
    have h₁ : DK = Dz + projectiveDiagonal (classifyingCoverSingularAction f) (coverAdjoint G)
        (matrixCoverEquivariantPath P) (classifyingCoverSingularFreeOrbit f) m
        (freeSimplicialBoundary (TopCat.toSSet.obj M.space) m w) := by
      change projectiveDiagonal (classifyingCoverSingularAction f) (coverAdjoint G)
        (matrixCoverEquivariantPath P) (classifyingCoverSingularFreeOrbit f) m
        M.fundamentalFreeCycle = _
      rw [hw]
      exact coverProjectiveDiagonal_add f P (matrixCoverEquivariantPath P) m _ _
    refine h₁.trans (congrArg (Dz + ·) (funext fun t => ?_))
    exact (projectiveDiagonal_boundary (classifyingCoverSingularAction f) (coverAdjoint G)
      (matrixCoverEquivariantPath P) (classifyingCoverSingularFreeOrbit f) m w t).symm
  let H := coverUniqueHalf (G := G)
  let A := AdditiveAdjoint.averageGradedPairing (coverAdjoint G) H K (m:ℤ) Dz
  have hlead : (complexSymmetricSignaturePoincare M f).structureData.leading =
      mapGradedPairing c dℚ dℂ hc K (m:ℤ)
        (AdditiveAdjoint.averageGradedPairing (coverAdjoint G) H K (m:ℤ) DK) := rfl
  have hA : AdditiveAdjoint.averageGradedPairing (coverAdjoint G) H K (m:ℤ) DK =
      A + (coverAdjoint G).pairingBoundaryNext K (m:ℤ)
        (AdditiveAdjoint.averageGradedPairing (coverAdjoint G) H K ((m:ℤ)+1) Dw) := by
    rw [hDK, map_add]
    exact congrArg (A + ·)
      (pairingBoundaryNext_averageGradedPairing (coverAdjoint G) H K (m:ℤ) Dw).symm
  let γ := mapGradedPairing c dℚ dℂ hc K ((m:ℤ)+1)
    (AdditiveAdjoint.averageGradedPairing (coverAdjoint G) H K ((m:ℤ)+1) Dw)
  let β' := mapGradedPairing F dP dℂ (fun a => classifyingRingFunctor_adj G a) C ((m:ℤ)+1) β
  have hpushγ : (complexGroupRingAdjoint G).pairingBoundaryNext _ (m:ℤ)
        ((complexGroupRingAdjoint G).pushPairing E₀.hom ((m:ℤ)+1) γ) =
      (complexGroupRingAdjoint G).pushPairing E₀.hom (m:ℤ)
        ((complexGroupRingAdjoint G).pairingBoundaryNext _ (m:ℤ) γ) := by
    funext t
    exact congrFun ((complexGroupRingAdjoint G).pushPairing_boundary E₀.hom ((m:ℤ)+1) γ)
      ⟨t.val, by have := t.property; omega⟩
  have hγ : (complexGroupRingAdjoint G).pairingBoundaryNext _ (m:ℤ) γ =
      mapGradedPairing c dℚ dℂ hc K (m:ℤ) ((coverAdjoint G).pairingBoundaryNext K (m:ℤ)
        (AdditiveAdjoint.averageGradedPairing (coverAdjoint G) H K ((m:ℤ)+1) Dw)) := by
    funext t
    exact (congrFun (mapGradedPairing_boundary c dℚ dℂ hc K ((m:ℤ)+1)
      (AdditiveAdjoint.averageGradedPairing (coverAdjoint G) H K ((m:ℤ)+1) Dw))
      ⟨t.val, by have := t.property; omega⟩).symm
  have hβ' : (complexGroupRingAdjoint G).pairingBoundaryNext _ (m:ℤ) β' =
      mapGradedPairing F dP dℂ (fun a => classifyingRingFunctor_adj G a) C (m:ℤ)
        ((pathMatrixAdjoint (classifyingSpace G)).pairingBoundaryNext C (m:ℤ) β) := by
    funext t
    exact (congrFun (mapGradedPairing_boundary F dP dℂ (fun a => classifyingRingFunctor_adj G a)
      C ((m:ℤ)+1) β) ⟨t.val, by have := t.property; omega⟩).symm
  have htransport : (complexGroupRingAdjoint G).pushPairing E₀.hom (m:ℤ)
        (mapGradedPairing c dℚ dℂ hc K (m:ℤ) A) =
      mapGradedPairing F dP dℂ (fun a => classifyingRingFunctor_adj G a) C (m:ℤ)
        ((pathMatrixAdjoint (classifyingSpace G)).pushPairing e.hom (m:ℤ)
          (AdditiveAdjoint.averageGradedPairing (pathMatrixAdjoint (classifyingSpace G))
            (AdditiveAdjoint.karoubiComplexUniqueHalf (C := PathMatrix (classifyingSpace G)))
            B (m:ℤ) (mapGradedPairing Fc dℚ dP (coverPathFunctor_adj ψ) K (m:ℤ) Dz))) := by
    have h₁ : (complexGroupRingAdjoint G).pushPairing T.hom (m:ℤ)
          (mapGradedPairing c dℚ dℂ hc K (m:ℤ) A) =
        mapGradedPairing (Fc ⋙ F) dℚ dℂ hFc K (m:ℤ) A :=
      mapGradedPairing_natIso c (Fc ⋙ F) η dℚ dℂ hc hFc hη A
    have h₂ : mapGradedPairing Fc dℚ dP (coverPathFunctor_adj ψ) K (m:ℤ) A =
        AdditiveAdjoint.averageGradedPairing (pathMatrixAdjoint (classifyingSpace G))
          (AdditiveAdjoint.karoubiComplexUniqueHalf (C := PathMatrix (classifyingSpace G)))
          B (m:ℤ) (mapGradedPairing Fc dℚ dP (coverPathFunctor_adj ψ) K (m:ℤ) Dz) :=
      coverMapGradedPairing_average ψ K (m:ℤ) Dz
    refine ((complexGroupRingAdjoint G).pushPairing_comp
      T.hom ((completedProjectiveFunctor F).mapHomotopyEquiv e).hom (m:ℤ) _).trans ?_
    refine (congrArg ((complexGroupRingAdjoint G).pushPairing
      ((completedProjectiveFunctor F).mapHomotopyEquiv e).hom (m:ℤ)) h₁).trans ?_
    rw [← h₂]
    have h₃ : mapGradedPairing (Fc ⋙ F) dℚ dℂ hFc K (m:ℤ) A =
        mapGradedPairing F dP dℂ (fun a => classifyingRingFunctor_adj G a) B (m:ℤ)
          (mapGradedPairing Fc dℚ dP (coverPathFunctor_adj ψ) K (m:ℤ) A) := by
      funext q
      apply Karoubi.hom_ext
      change (mapProjectivePairing (Fc ⋙ F) dℚ dℂ hFc (A q)).f =
        (mapProjectivePairing F dP dℂ (fun a => classifyingRingFunctor_adj G a)
          (mapProjectivePairing Fc dℚ dP (coverPathFunctor_adj ψ) (A q))).f
      rw [mapProjectivePairing_f, mapProjectivePairing_f, mapProjectivePairing_f]
      rfl
    exact (congrArg ((complexGroupRingAdjoint G).pushPairing
      ((completedProjectiveFunctor F).mapHomotopyEquiv e).hom (m:ℤ)) h₃).trans
      (mapGradedPairing_push F dP dℂ (fun a => classifyingRingFunctor_adj G a) e.hom
      (m:ℤ) (mapGradedPairing Fc dℚ dP (coverPathFunctor_adj ψ) K (m:ℤ) A)).symm
  refine ⟨E₀, β' - (complexGroupRingAdjoint G).pushPairing E₀.hom ((m:ℤ)+1) γ, ?_⟩
  refine (map_sub ((complexGroupRingAdjoint G).pairingBoundaryNext _ (m:ℤ)) _ _).trans ?_
  have h₃ : (complexGroupRingAdjoint G).pushPairing E₀.hom (m:ℤ)
        (complexSymmetricSignaturePoincare M f).structureData.leading =
      (complexGroupRingAdjoint G).pushPairing E₀.hom (m:ℤ) (mapGradedPairing c dℚ dℂ hc K (m:ℤ) A) +
        (complexGroupRingAdjoint G).pushPairing E₀.hom (m:ℤ)
          ((complexGroupRingAdjoint G).pairingBoundaryNext _ (m:ℤ) γ) := by
    rw [hlead, hA, map_add, ← hγ]
    exact map_add _ _ _
  have h₄ := hβ'.trans ((congrArg (mapGradedPairing F dP dℂ
    (fun a => classifyingRingFunctor_adj G a) C (m:ℤ)) hβ).trans (map_sub _ _ _))
  exact (congrArg₂ (· - ·) h₄ hpushγ).trans ((sub_sub _ _ _).trans
    (congrArg₂ (· - ·) rfl ((congrArg (· + _) htransport.symm).trans h₃.symm)))

end Signature

section Orientation

theorem relative_inducedMap_homologyMap_comp {X Y W : Type} [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace W] {U : Set X} {V : Set Y} {T : Set W}
    (g : C(X, Y)) (f : C(Y, W)) (hg : Set.MapsTo g U V) (hf : Set.MapsTo f V T)
    (hfg : Set.MapsTo (f.comp g) U T) (n : ℕ) (a : Relative.Homology ℤ U n) :
    (Relative.inducedMap ℤ V T f hf).homologyMap n
        ((Relative.inducedMap ℤ U V g hg).homologyMap n a) =
      (Relative.inducedMap ℤ U T (f.comp g) hfg).homologyMap n a := by
  obtain ⟨c, h, rfl⟩ := (Relative.complex ℤ U).exists_representative n a
  have e : (Relative.inducedMap ℤ V T f hf).f n ((Relative.inducedMap ℤ U V g hg).f n c) =
      (Relative.inducedMap ℤ U T (f.comp g) hfg).f n c := by
    obtain ⟨b, rfl⟩ := (Chains.supportedComplex ℤ U).shortExact.surjective n c
    exact congrArg ((Chains.supportedComplex ℤ T).projection.f n) (push_push g f n b)
  simp only [ChainMap.homologyMap_cycleClass, e]

theorem localEquivRelative_eq_relativeEquivChains (X : TopCat.{0}) (x : X) (n : ℕ)
    (a : OAI.AlgebraicGeometry.CycleClass.Geometric.LocalHomology.Cycles.localSingularHomology
      X x n) :
    OAI.AlgebraicGeometry.CycleClass.Geometric.RealLocalHomology.Cycles.localEquivRelative
      X x n a = relativeEquivChains X ({x}ᶜ : Set X) n a := by
  have e : (OAI.AlgebraicGeometry.CycleClass.Geometric.RealLocalHomology.Cycles.localChainsIso
        X x).hom ≫ (integralLocalChainOAI_iso X x).hom =
      (relativeChainsIso X ({x}ᶜ : Set X)).hom := by
    apply (cancel_epi
      (OAI.AlgebraicGeometry.CycleClass.Geometric.LocalHomology.Cycles.relativeChainProjection
        X ({x}ᶜ : Set X))).mp
    refine Eq.trans ?_ (relativeChainsIso_projection X ({x}ᶜ : Set X)).symm
    refine (Category.assoc _ _ _).symm.trans ?_
    refine (congrArg (· ≫ (integralLocalChainOAI_iso X x).hom)
      (cokernel.π_desc _ _ _)).trans ?_
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (_ ≫ ·) (integralLocalChainOAI_iso_projection X x)).trans ?_
    exact (Category.assoc _ _ _).symm
  have h := congrArg (fun φ => HomologicalComplex.homologyMap φ n) e
  simp only [HomologicalComplex.homologyMap_comp] at h
  exact congrArg (oaiIntegralHomologyEquiv (Relative.complex ℤ ({x}ᶜ : Set X)) n)
    (ConcreteCategory.congr_hom h a)

theorem boundary_zeroFace_cycle {q k m : ℕ} {Y : Type} [TopologicalSpace Y]
    (X : TransverseAdSimplex q k Y m)
    (hpos : ∀ (y : zeroSet X.simplex (𝟙 ⦋m⦌ₛ)) i, 0 < y.1.1 i) (p : ℕ) :
    boundary ℤ p (X.cycle (𝟙 ⦋m⦌ₛ) (p+1)) = 0 := by
  cases m with
  | zero =>
    rw [X.cycle_eq_zero (𝟙 ⦋0⦌ₛ) (p+1) (by omega), map_zero]
  | succ r =>
    rw [X.cycle_boundary (𝟙 ⦋r+1⦌ₛ) p]
    refine Finset.sum_eq_zero fun i _ => ?_
    have he : IsEmpty (zeroSet X.simplex (facetMorphism i ≫ 𝟙 ⦋r+1⦌ₛ)) := by
      refine ⟨fun y => ?_⟩
      have h := hpos (zeroInclusion X.simplex (𝟙 ⦋r+1⦌ₛ) (facetMorphism i) y) i
      have h0 : (zeroInclusion X.simplex (𝟙 ⦋r+1⦌ₛ) (facetMorphism i) y).1.1 i = 0 := by
        change (facet i y.1).1 i = 0
        exact facet_apply_self i y.1
      exact h.ne' h0
    have hs : Subsingleton (Chains ℤ (zeroSet X.simplex (facetMorphism i ≫ 𝟙 ⦋r+1⦌ₛ)) p) := by
      have : IsEmpty (C(Simplex p, zeroSet X.simplex (facetMorphism i ≫ 𝟙 ⦋r+1⦌ₛ))) :=
        ⟨fun σ => he.false (σ (FunctionSimplex.stdSimplex.vertex 0))⟩
      exact inferInstanceAs (Subsingleton (C(Simplex p,
        zeroSet X.simplex (facetMorphism i ≫ 𝟙 ⦋r+1⦌ₛ)) →₀ ℤ))
    rw [Subsingleton.elim (X.cycle (facetMorphism i ≫ 𝟙 ⦋r+1⦌ₛ) p) 0, map_zero, smul_zero]

theorem exists_fundamentalCycle_of_signedParametrization {q k m : ℕ} {Y : Type}
    [TopologicalSpace Y] (M : ClosedOrientedManifold.{0} (m+1))
    (X : TransverseAdSimplex q k Y (m+1+k))
    (ψ : M.space ≃ₜ zeroSet X.simplex (𝟙 ⦋m+1+k⦌ₛ))
    (c : M.space → OpenPartialHomeomorph M.space (Fin (m+1) → ℝ)) (s : M.space → ℤˣ)
    (hc : ∀ x, x ∈ (c x).source)
    (hs : ∀ x, chartSign M (c x) x (hc x) = s x)
    (hpos : ∀ x i, 0 < (ψ x).1.1 i)
    (hpar : ∀ x, IsSignedParametrization X.simplex (𝟙 ⦋m+1+k⦌ₛ) (ψ x)
      (ψ.symm.toOpenPartialHomeomorph.trans (c x)) (s x)) :
    ∃ (ε : ℤˣ) (z : Chains ℤ M.space (m+1))
      (hz : z ∈ (singularComplex ℤ M.space).cycles (m+1)),
      (ε:ℤ) = orientationSign (m+1) ∧
      integralAbsoluteHomologyEquiv M.space (m+1) M.fundamentalClass =
        (singularComplex ℤ M.space).cycleClass z hz ∧
      X.cycle (𝟙 ⦋m+1+k⦌ₛ) (m+1) =
        push ℤ (ψ : C(M.space, zeroSet X.simplex (𝟙 ⦋m+1+k⦌ₛ))) (m+1) ((ε:ℤ) • z) := by
  have := M.hausdorff
  have := M.compact
  let cs := M.charts
  let ε : ℤˣ := (isUnit_orientationSign (m+1)).unit
  have hε : (ε:ℤ) = orientationSign (m+1) := rfl
  have hεε : (ε:ℤ) * (ε:ℤ) = 1 := by
    rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
  let c₀ := X.cycle (𝟙 ⦋m+1+k⦌ₛ) (m+1)
  let φ : C(zeroSet X.simplex (𝟙 ⦋m+1+k⦌ₛ), M.space) := ψ.symm
  let c₁ := push ℤ φ (m+1) c₀
  have hφψ : (ψ : C(M.space, zeroSet X.simplex (𝟙 ⦋m+1+k⦌ₛ))).comp φ = ContinuousMap.id _ :=
    ContinuousMap.ext ψ.apply_symm_apply
  have hpos' (y : zeroSet X.simplex (𝟙 ⦋m+1+k⦌ₛ)) (i : Fin (m+1+k+1)) : 0 < y.1.1 i := by
    have h := hpos (ψ.symm y) i
    rwa [ψ.apply_symm_apply] at h
  have hb₁ : boundary ℤ m c₁ = 0 := by
    refine (push_boundary ℤ φ m c₀).symm.trans ?_
    rw [boundary_zeroFace_cycle X hpos' m, map_zero]
  have hc₁ : c₁ ∈ (singularComplex ℤ M.space).cycles (m+1) :=
    ((singularComplex ℤ M.space).mem_cycles_succ m c₁).mpr hb₁
  obtain ⟨z₀, hz₀, hfund₀⟩ := (singularComplex ℤ M.space).exists_representative (m+1)
    (integralAbsoluteHomologyEquiv M.space (m+1) M.fundamentalClass)
  let z : Chains ℤ M.space (m+1) := z₀
  have hz : z ∈ (singularComplex ℤ M.space).cycles (m+1) := hz₀
  have hfund : (singularComplex ℤ M.space).cycleClass z hz =
      integralAbsoluteHomologyEquiv M.space (m+1) M.fundamentalClass := hfund₀
  have hpoint (x : M.space) : pointClass (m+1) c₁ hc₁ x =
      pointClass (m+1) ((ε:ℤ) • z) (Submodule.smul_mem _ _ hz) x := by
    let e := ψ.symm.toOpenPartialHomeomorph.trans (c x)
    have hxe : ψ x ∈ e.source := (hpar x).1
    have H := X.cycle_oriented (p := m+1) (𝟙 _) (ψ x) e (s x) (hpos x) (hpar x)
    obtain ⟨hcy, hcl⟩ := H
    obtain ⟨ρ, hρ, g, hg, hg0, hgu, hmem, hm, hgcl⟩ :=
      exists_box_parametrization (c x) x (hc x) Set.univ isOpen_univ trivial
    let g' : C(Fin (m+1) → ℝ, zeroSet X.simplex (𝟙 ⦋m+1+k⦌ₛ)) :=
      (ψ : C(M.space, zeroSet X.simplex (𝟙 ⦋m+1+k⦌ₛ))).comp g
    have hg' : Topology.IsOpenEmbedding g' := ψ.isOpenEmbedding.comp hg
    have hg'0 : g' 0 = ψ x := congrArg ψ hg0
    have hm' : Set.MapsTo g' ({0}ᶜ : Set (Fin (m+1) → ℝ)) ({ψ x}ᶜ) := fun u hu h =>
      hm hu (ψ.injective h)
    have hZcl : relativeEquivChains (TopCat.of (zeroSet X.simplex (𝟙 ⦋m+1+k⦌ₛ)))
          ({ψ x}ᶜ) (m+1) (chartLocalClass (m+1) e (ψ x) hxe) =
        (Relative.inducedMap ℤ ({0}ᶜ : Set (Fin (m+1) → ℝ)) ({ψ x}ᶜ) g' hm').homologyMap (m+1)
          (localStandardClass (m+1)) := by
      let c' := (hg'.toOpenPartialHomeomorph g').symm
      have hxc : ψ x ∈ c'.source := by
        change ψ x ∈ (hg'.toOpenPartialHomeomorph g').target
        rw [Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target]
        exact ⟨0, hg'0⟩
      have hc0 : c' (ψ x) = 0 := by
        rw [← hg'0]
        exact hg'.toOpenPartialHomeomorph_left_inv g'
      have htr : ⇑(c'.symm.trans e) = boxBall (c x x) ρ := funext fun u => by
        change c x (ψ.symm (ψ (g u))) = boxBall (c x x) ρ u
        rw [ψ.symm_apply_apply, hgu]
        exact (c x).right_inv (hmem u).2
      have hd : fderiv ℝ (c'.symm.trans e) (c' (ψ x)) =
          ρ • ContinuousLinearMap.id ℝ (Fin (m+1) → ℝ) := by
        rw [htr, hc0]
        exact (hasFDerivAt_boxBall _ hρ).fderiv
      have hdet : 0 < (fderiv ℝ (c'.symm.trans e) (c' (ψ x))).det := by
        rw [hd]
        change 0 < LinearMap.det (ρ • (LinearMap.id :
          (Fin (m+1) → ℝ) →ₗ[ℝ] (Fin (m+1) → ℝ)))
        rw [LinearMap.det_smul, LinearMap.det_id, mul_one]
        exact pow_pos hρ _
      rw [chartLocalClass_of_transition c' e (ψ x) hxc hxe hdet.ne', sign_pos hdet,
        SignType.coe_one, one_smul]
      exact relativeEquivChains_embedding g' hg' (ψ x) hg'0 hm' hxc
    have hmapsφ : Set.MapsTo φ ({ψ x}ᶜ) ({x}ᶜ : Set M.space) := fun y hy h =>
      hy (by
        have h' := congrArg ψ (show ψ.symm y = x from h)
        rwa [ψ.apply_symm_apply] at h')
    have hφg : φ.comp g' = g := ContinuousMap.ext fun u => ψ.symm_apply_apply (g u)
    have htransport := congrArg
      ((Relative.inducedMap ℤ ({ψ x}ᶜ) ({x}ᶜ : Set M.space) φ hmapsφ).homologyMap (m+1))
      (hcl.trans hZcl)
    have hR : (Relative.inducedMap ℤ ({ψ x}ᶜ) ({x}ᶜ : Set M.space) φ hmapsφ).homologyMap (m+1)
          ((Relative.inducedMap ℤ ({0}ᶜ : Set (Fin (m+1) → ℝ)) ({ψ x}ᶜ) g' hm').homologyMap
            (m+1) (localStandardClass (m+1))) =
        relativeEquivChains (TopCat.of M.space) ({x}ᶜ : Set M.space) (m+1)
          (chartLocalClass (m+1) (c x) x (hc x)) := by
      have hmaps : Set.MapsTo (φ.comp g') ({0}ᶜ : Set (Fin (m+1) → ℝ)) ({x}ᶜ : Set M.space) :=
        hmapsφ.comp hm'
      rw [relative_inducedMap_homologyMap_comp g' φ hm' hmapsφ hmaps, hgcl]
      congr 2
      simp only [hφg]
    have hsmul : pointClass (m+1) ((orientationSign (m+1) * (s x : ℤ)) • c₁)
          (Submodule.smul_mem _ _ hc₁) x =
        relativeEquivChains (TopCat.of M.space) ({x}ᶜ : Set M.space) (m+1)
          (chartLocalClass (m+1) (c x) x (hc x)) := by
      refine Eq.trans ?_ (htransport.trans hR)
      have e₁ : (Chains.supportedComplex ℤ ({x}ᶜ : Set M.space)).projection.f (m+1)
            ((orientationSign (m+1) * (s x : ℤ)) • c₁) =
          (Relative.inducedMap ℤ ({ψ x}ᶜ) ({x}ᶜ : Set M.space) φ hmapsφ).f (m+1)
            ((Chains.supportedComplex ℤ ({ψ x}ᶜ)).projection.f (m+1)
              ((orientationSign (m+1) * (s x : ℤ)) • c₀)) :=
        congrArg ((Chains.supportedComplex ℤ ({x}ᶜ : Set M.space)).projection.f (m+1))
          (map_zsmul (push ℤ φ (m+1)) _ c₀).symm
      have key (a b : (Relative.complex ℤ ({x}ᶜ : Set M.space)).M (m+1))
          (ha : a ∈ (Relative.complex ℤ ({x}ᶜ : Set M.space)).cycles (m+1))
          (hb : b ∈ (Relative.complex ℤ ({x}ᶜ : Set M.space)).cycles (m+1)) (e : a = b) :
          (Relative.complex ℤ ({x}ᶜ : Set M.space)).cycleClass a ha =
            (Relative.complex ℤ ({x}ᶜ : Set M.space)).cycleClass b hb := by
        subst e
        rfl
      exact key _ _ ((Chains.supportedComplex ℤ ({x}ᶜ : Set M.space)).projection.maps_cycles
          (Submodule.smul_mem _ _ hc₁))
        ((Relative.inducedMap ℤ ({ψ x}ᶜ) ({x}ᶜ : Set M.space) φ hmapsφ).maps_cycles hcy) e₁
    have hfundx : pointClass (m+1) z hz x =
        (s x : ℤ) • relativeEquivChains (TopCat.of M.space) ({x}ᶜ : Set M.space) (m+1)
          (chartLocalClass (m+1) (c x) x (hc x)) := by
      have h₁ : pointClass (m+1) z hz x =
          OAI.AlgebraicGeometry.CycleClass.Geometric.RealLocalHomology.Cycles.localEquivRelative
            M.space x (m+1) (manifoldLocalClass M x) := by
        unfold manifoldLocalClass pointClass
        rw [localEquivRelative_inv, integralLocalHomologyEquiv_projection, hfund]
      have h₂ : manifoldLocalClass M x = (s x : ℤ) • chartLocalClass (m+1) (c x) x (hc x) := by
        rw [← hs x]
        exact manifoldLocalClass_eq_chartSign_smul M (c x) x (hc x)
      rw [h₁, h₂, map_zsmul, localEquivRelative_eq_relativeEquivChains]
    have hsm (a : ℤ) (u : Chains ℤ M.space (m+1))
        (hu : u ∈ (singularComplex ℤ M.space).cycles (m+1)) :
        pointClass (m+1) (a • u) (Submodule.smul_mem _ _ hu) x =
          a • pointClass (m+1) u hu x := by
      exact (congrArg
        ((Chains.supportedComplex ℤ ({x}ᶜ : Set M.space)).projection.homologyMap (m+1))
        ((singularComplex ℤ M.space).cycleClass_smul a hu)).trans (map_zsmul _ _ _)
    rw [hsm _ _ hc₁] at hsmul
    rw [hsm _ _ hz, hfundx]
    have hss : (s x : ℤ) * (s x : ℤ) = 1 := by
      rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
    have h := congrArg (fun u => (orientationSign (m+1) * (s x : ℤ)) • u) hsmul
    have hu : (orientationSign (m+1) * (s x : ℤ)) * (orientationSign (m+1) * (s x : ℤ)) = 1 := by
      rw [mul_mul_mul_comm, hss, mul_one, ← hε, hεε]
    rw [smul_smul, hu, one_smul] at h
    rw [h, smul_smul, hε]
  obtain ⟨b, hbound⟩ := exists_boundary_of_pointClass_eq (m+1) c₁ ((ε:ℤ) • z) hc₁
    (Submodule.smul_mem _ _ hz) hpoint
  have hclass : (singularComplex ℤ M.space).cycleClass c₁ hc₁ =
      (singularComplex ℤ M.space).cycleClass ((ε:ℤ) • z) (Submodule.smul_mem _ _ hz) := by
    refine ((singularComplex ℤ M.space).cycleClass_eq_iff hc₁ (Submodule.smul_mem _ _ hz)).mpr
      ⟨b, ?_⟩
    rw [hbound]
    exact (add_sub_cancel_left _ _).symm
  have hz₁ : (ε:ℤ) • c₁ ∈ (singularComplex ℤ M.space).cycles (m+1) :=
    Submodule.smul_mem _ _ hc₁
  refine ⟨ε, (ε:ℤ) • c₁, hz₁, hε, ?_, ?_⟩
  · refine hfund.symm.trans (Eq.symm ?_)
    refine ((singularComplex ℤ M.space).cycleClass_smul (ε:ℤ) hc₁).trans ?_
    refine (congrArg ((ε:ℤ) • ·) (hclass.trans
      ((singularComplex ℤ M.space).cycleClass_smul (ε:ℤ) hz))).trans ?_
    exact (smul_smul (ε:ℤ) (ε:ℤ) _).trans ((congrArg (· • _) hεε).trans (one_smul ℤ _))
  · rw [smul_smul, hεε, one_smul]
    refine Eq.symm ((push_push φ
      (ψ : C(M.space, zeroSet X.simplex (𝟙 ⦋m+1+k⦌ₛ))) (m+1) c₀).trans ?_)
    rw [hφψ, push_id]

end Orientation

section ZeroFaces

variable {G : Type} [Group G] {n : ℕ} (M : ClosedOrientedManifold.{0} n)
  (f : M.space ⟶ classifyingSpace G)

theorem symmetricLClass_closedCover
    (C : ChainComplex (Karoubi (PathMatrix (classifyingSpace G))) ℤ)
    (v : ∀ (p : ℕ) (σ : C(Simplex p, M.space)),
      pathObj (f.hom (σ (FunctionSimplex.stdSimplex.vertex 0))) ⟶ C.X p)
    (hv : IsVertexChain f.hom C v) (hcm : IsCoverModel f.hom C v)
    (hC : ∀ j : ℤ, j < 0 → IsZero (C.X j))
    (z : ∀ p : ℕ, Chains ℤ M.space p)
    (hz : ∀ p : ℕ, (p : ℤ) = n-1 → boundary ℤ p (z (p+1)) = 0)
    (w : freeSimplicialChain (TopCat.toSSet.obj M.space) (n+1))
    (hw : M.fundamentalFreeCycle = oaiIntegralChainToRationalFree M.space n (z n) +
      freeSimplicialBoundary (TopCat.toSSet.obj M.space) n w)
    (s : ℤˣ) (Q : (complexGroupRingAdjoint G).SymmetricPoincareComplex (n:ℤ))
    (hQ : Q.chain = (projectiveChainMapFunctor (classifyingRingFunctor G)).obj C)
    (hp : HEq (quasiOfSymmetric (complexGroupRingAdjoint G) Q.structureData)
      ((((s:ℤ) • mapGradedPairing (classifyingRingFunctor G)
          (pathLinearAdjoint (classifyingSpace G)) (singleObjAdjointData (MonoidAlgebra ℂ G))
          (fun a => classifyingRingFunctor_adj G a) C n (averageDiagonal f.hom C v n z), 0)) :
        (complexGroupRingAdjoint G).QuasiSymmetricStructure
          ((projectiveChainMapFunctor (classifyingRingFunctor G)).obj C) n)) :
    (complexGroupRingAdjoint G).symmetricLClass Q =
      (s:ℤ) • (complexGroupRingAdjoint G).symmetricLClass
        (complexSymmetricSignaturePoincare M f) := by
  obtain ⟨E, b, hb⟩ := exists_closedCoverSignature_comparison M f C v hv hcm hC z hz w hw
  let d := complexGroupRingAdjoint G
  let H := AdditiveAdjoint.karoubiComplexUniqueHalf (C := Mat_ (SingleObj (MonoidAlgebra ℂ G)))
  let S := complexSymmetricSignaturePoincare M f
  have h₀ (j : ℕ) : S.structureData.higher j = 0 := map_zero _
  have hS : (d.pushSymmetricStructure E.hom S.structureData).higher = 0 := by
    funext j
    exact (congrArg (d.pushPairing E.hom _) (h₀ j)).trans (map_zero _)
  obtain ⟨c, bd, str, inv, h₁, h₂⟩ := Q
  dsimp only at hQ hp
  subst hQ
  have e := eq_of_heq hp
  have lead : str.leading = (s:ℤ) • mapGradedPairing (classifyingRingFunctor G)
      (pathLinearAdjoint (classifyingSpace G)) (singleObjAdjointData (MonoidAlgebra ℂ G))
      (fun a => classifyingRingFunctor_adj G a) C n (averageDiagonal f.hom C v n z) :=
    congrArg Prod.fst e
  have high : str.higher = 0 := congrArg Prod.snd e
  obtain rfl | rfl := Int.units_eq_one_or s
  · rw [Units.val_one, one_smul]
    rw [Units.val_one, one_smul] at lead
    refine (d.symmetricLClass_equivalent S _ ?_).symm
    refine ⟨E, structureHomotopic_of_higher_zero d H
      (d.pushSymmetricStructure E.hom S.structureData) str hS high b ?_⟩
    exact hb.trans (congrArg (· - _) lead.symm)
  · rw [Units.val_neg, Units.val_one, neg_one_zsmul, ← d.negativeSymmetricComplex_class]
    rw [Units.val_neg, Units.val_one, neg_one_zsmul] at lead
    refine (d.symmetricLClass_equivalent (d.negativeSymmetricComplex S) _ ?_).symm
    have hN : (d.pushSymmetricStructure E.hom
        (d.negativeSymmetricStructure S.structureData)).higher = 0 := by
      funext j
      refine (congrArg (d.pushPairing E.hom _)
        (show (d.negativeSymmetricStructure S.structureData).higher j = 0 from ?_)).trans
        (map_zero _)
      change -S.structureData.higher j = 0
      rw [h₀, neg_zero]
    refine ⟨E, structureHomotopic_of_higher_zero d H
      (d.pushSymmetricStructure E.hom (d.negativeSymmetricStructure S.structureData))
      str hN high (-b) ?_⟩
    have h : (d.pushSymmetricStructure E.hom
        (d.negativeSymmetricStructure S.structureData)).leading =
        -d.pushPairing E.hom n S.structureData.leading :=
      map_neg (d.pushPairing E.hom n) S.structureData.leading
    rw [map_neg, hb, lead, h]
    abel

theorem transverseAdTotalComparison_zeroFaces_shifted {q k N : ℕ} (t : ℤ)
    (ht : t = -(-(n:ℤ))) (h : (N:ℤ) - k = t)
    (X Z : TransverseAdSimplex q k (classifyingSpace G) N)
    (hX : AdditiveAdjoint.projectiveSphericalSimplexAt (pathMatrixAdjoint (classifyingSpace G))
      (canonicalZeroProjectiveChain _) (canonicalZeroProjectiveChain_isZero _) (k:ℤ) N X.ad)
    (hZ : Z.ad = AdditiveAdjoint.zeroProjectiveAdAt (pathMatrixAdjoint (classifyingSpace G))
      (canonicalZeroProjectiveChain _) (canonicalZeroProjectiveChain_isZero _) (k:ℤ) ⦋N⦌ₛ)
    (ψ : M.space ≃ₜ zeroSet X.simplex (𝟙 ⦋N⦌ₛ))
    (hf : (zeroLabel X.simplex (𝟙 ⦋N⦌ₛ)).comp (ψ : C(M.space, zeroSet X.simplex (𝟙 ⦋N⦌ₛ))) =
      f.hom)
    (s : ℤˣ) (z : ∀ p : ℕ, Chains ℤ M.space p)
    (hz : ∀ p : ℕ, (p : ℤ) = n-1 → boundary ℤ p (z (p+1)) = 0)
    (w : freeSimplicialChain (TopCat.toSSet.obj M.space) (n+1))
    (hw : M.fundamentalFreeCycle = oaiIntegralChainToRationalFree M.space n (z n) +
      freeSimplicialBoundary (TopCat.toSSet.obj M.space) n w)
    (hc : X.cycle (𝟙 ⦋N⦌ₛ) n =
      push ℤ (ψ : C(M.space, zeroSet X.simplex (𝟙 ⦋N⦌ₛ))) n ((s:ℤ) • z n))
    (x : (transverseAdChains q k (classifyingSpace G)).cycles t)
    (hx : (transverseAdChains q k (classifyingSpace G)).iCycles t x =
      ((semiSimplicialModuleChains
          (TransverseAdSimplex.level q k (classifyingSpace G) ⋙ stableRationalFree.{1})).extendXIso
        (stableLevelEmbedding (k:ℤ)) h).inv (Finsupp.single X (1:ℚ)) -
      ((semiSimplicialModuleChains
          (TransverseAdSimplex.level q k (classifyingSpace G) ⋙ stableRationalFree.{1})).extendXIso
        (stableLevelEmbedding (k:ℤ)) h).inv (Finsupp.single Z (1:ℚ))) :
    homologyMap (transverseAdTotalComparison G q k ≫
        (terminalAlgebraicTransportSpectrumIso strictProjectiveAdTransport G).hom) t
      ((transverseAdChains q k (classifyingSpace G)).homologyπ t x) =
      (s:ℤ) • cast (congrArg (fun j => ((canonicalProjectiveStableChains
          (singleObjAdjointData (MonoidAlgebra ℂ G))).homology j : Type 1)) ht.symm)
        ((canonicalProjectiveStableData
          (singleObjAdjointData (MonoidAlgebra ℂ G))).stableVertexHurewicz (-(n:ℤ))
            (complexSymmetricSignatureAd M f)) := by
  subst ht
  change _ = (s:ℤ) • (canonicalProjectiveStableData
    (singleObjAdjointData (MonoidAlgebra ℂ G))).stableVertexHurewicz (-(n:ℤ))
      (complexSymmetricSignatureAd M f)
  let dP := pathLinearAdjoint (classifyingSpace G)
  let dℂ := singleObjAdjointData (MonoidAlgebra ℂ G)
  let d := complexGroupRingAdjoint G
  let F := classifyingRingFunctor G
  let P := canonicalProjectiveStableData dℂ
  let H := AdditiveAdjoint.karoubiComplexUniqueHalf (C := Mat_ (SingleObj (MonoidAlgebra ℂ G)))
  let J := complexRingProjectiveImaginary (MonoidAlgebra ℂ G)
  let Φ := projectiveStableMap strictProjectiveAdTransport F dP dℂ
    (fun a => classifyingRingFunctor_adj G a)
  have hF {a b : PathLinear (classifyingSpace G)} (u : a ⟶ b) :
      F.map (dP.adj a b u) = dℂ.adj (F.obj a) (F.obj b) (F.map u) :=
    classifyingRingFunctor_adj G u
  have valid {k : ℤ} {S : SemiSimplexCategory}
      (A : (pathMatrixAdjoint (classifyingSpace G)).ProjectiveAd k S) :
      (mapProjectiveAdData F dP dℂ (fun a => hF a) A.val).IsAd d :=
    strictProjectiveAdTransport F dP dℂ (fun a => hF a) A
  let image (U : TransverseAdSimplex q k (classifyingSpace G) N) :
      d.ProjectiveAd (k:ℤ) ⦋N⦌ₛ :=
    ⟨mapProjectiveAdData F dP dℂ (fun a => hF a) U.ad.val, valid U.ad⟩
  have hgen (U : TransverseAdSimplex q k (classifyingSpace G) N) :
      (transverseAdStableMap q k (classifyingSpace G) ≫ Φ).f (-(-(n:ℤ)))
          (((semiSimplicialModuleChains
              (TransverseAdSimplex.level q k (classifyingSpace G) ⋙
                stableRationalFree.{1})).extendXIso
            (stableLevelEmbedding (k:ℤ)) h).inv (Finsupp.single U (1:ℚ))) =
        P.stableGenerator (k:ℤ) N _ h (image U) := by
    refine (congrArg (Φ.f _)
      (transverseAdStableMap_generator q k (classifyingSpace G) N _ h U)).trans ?_
    exact (canonicalProjectiveStableData dP).stableGenerator_map P
      (fun j => mapProjectiveAdLevel F dP dℂ (fun a => hF a) valid j) _ _ (k:ℤ) N _ h U.ad
  have hZ₀ : P.stableGenerator (k:ℤ) N _ h (image Z) = 0 := by
    refine P.stableGenerator_zero (k:ℤ) N _ h _ ?_
    change mapProjectiveAdData F dP dℂ (fun a => hF a) Z.ad.val =
      zeroProjectiveAdDataAt d (canonicalZeroProjectiveChain _) (k:ℤ) ⦋N⦌ₛ
    rw [hZ]
    exact mapZeroProjectiveAdDataAt F dP dℂ (fun a => hF a) (k:ℤ) ⦋N⦌ₛ
  have hA : AdditiveAdjoint.projectiveSphericalSimplexAt d (canonicalZeroProjectiveChain _)
      (canonicalZeroProjectiveChain_isZero _) (k:ℤ) N (image X) := by
    clear hgen hZ₀ hx hc x
    cases N with
    | zero => trivial
    | succ m =>
      intro i
      have hi : X.ad.val.restrict (pathMatrixAdjoint (classifyingSpace G)) (semiSimplexFace i) =
          zeroProjectiveAdDataAt (pathMatrixAdjoint (classifyingSpace G))
            (canonicalZeroProjectiveChain _) (k:ℤ) ⦋m⦌ₛ :=
        congrArg Subtype.val (hX i)
      apply Subtype.ext
      change (mapProjectiveAdData F dP dℂ (fun a => hF a) X.ad.val).restrict d
          (semiSimplexFace i) =
        zeroProjectiveAdDataAt d (canonicalZeroProjectiveChain _) (k:ℤ) ⦋m⦌ₛ
      refine (mapProjectiveAdData_restrict F dP dℂ (fun a => hF a) (semiSimplexFace i)
        X.ad.val).symm.trans ?_
      exact (congrArg (mapProjectiveAdData F dP dℂ (fun a => hF a)) hi).trans
        (mapZeroProjectiveAdDataAt F dP dℂ (fun a => hF a) (k:ℤ) ⦋m⦌ₛ)
  obtain ⟨B, hB, hBX, hBp⟩ := AdditiveAdjoint.projectiveSphericalSimplexAt_stable_vertex d
    (canonicalZeroProjectiveChain _) (canonicalZeroProjectiveChain_isZero _) N (k:ℤ) (-(n:ℤ)) h
    (image X) hA
  let Φt := transverseAdTotalComparison G q k ≫
    (terminalAlgebraicTransportSpectrumIso strictProjectiveAdTransport G).hom
  have hΦ : Φt = transverseAdStableMap q k (classifyingSpace G) ≫ Φ :=
    transverseAdTotalComparison_terminal G q k
  let y := HomologicalComplex.cyclesMap Φt (-(-(n:ℤ))) x
  have hy : P.stableChains.iCycles (-(-(n:ℤ))) y =
      P.stableGenerator (-(n:ℤ)) 0 (-(-(n:ℤ))) (zero_sub _) B := by
    refine (ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i Φt _) x).trans ?_
    change Φt.f _ ((transverseAdChains q k (classifyingSpace G)).iCycles _ x) = _
    rw [hx, map_sub, hΦ, hgen, hgen, hZ₀, sub_zero]
    exact hB
  have himage : homologyMap Φt (-(-(n:ℤ)))
        ((transverseAdChains q k (classifyingSpace G)).homologyπ _ x) =
      P.stableVertexHurewicz (-(n:ℤ)) B :=
    (ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality Φt _) x).trans
      (homologyπ_eq_stableVertexHurewicz P (-(n:ℤ)) B y hy)
  refine himage.trans ?_
  let L := AdditiveAdjoint.projectiveStableHurewiczL d H J (canonicalZeroProjectiveChain _)
    (canonicalZeroProjectiveChain_isZero _) (-(n:ℤ))
  have hL (A : d.ProjectiveAd (-(n:ℤ)) ⦋0⦌ₛ) :
      L (d.projectiveAdVertexClass (-(n:ℤ)) A) = P.stableVertexHurewicz (-(n:ℤ)) A := by
    let e := AdditiveAdjoint.projectiveCobordismPiZeroEquiv d H J (-(n:ℤ))
    change AdditiveAdjoint.projectiveStableHurewiczAt d (canonicalZeroProjectiveChain _)
      (canonicalZeroProjectiveChain_isZero _) (-(n:ℤ)) (e.symm (e (Quot.mk _ A))) = _
    rw [e.symm_apply_apply]
    rfl
  rw [← hL, ← hL]
  refine (congrArg L ?_).trans (map_zsmul L (s:ℤ) _)
  have en : -(-(n:ℤ)) = n := neg_neg _
  let Q := cast (congrArg d.SymmetricPoincareComplex en)
    (d.projectiveAdVertexComplex (-(n:ℤ)) B)
  let K := X.ad.val.chain.obj (Over.mk (𝟙 ⦋N⦌ₛ))
  let g := zeroLabel X.simplex (𝟙 ⦋N⦌ₛ)
  obtain rfl : f = TopCat.ofHom (g.comp (ψ : C(M.space, zeroSet X.simplex (𝟙 ⦋N⦌ₛ)))) :=
    TopCat.hom_ext hf.symm
  have hvK : IsVertexChain g K (X.vertex (𝟙 ⦋N⦌ₛ)) :=
    ⟨X.vertex_boundary (𝟙 ⦋N⦌ₛ), X.vertex_boundary_zero (𝟙 ⦋N⦌ₛ)⟩
  have hK : ∀ j : ℤ, j < 0 → IsZero (K.X j) := X.chain_negative (𝟙 ⦋N⦌ₛ)
  obtain ⟨hv', hcm'⟩ := isCoverModel_comp_homeomorph g ψ K (X.vertex (𝟙 ⦋N⦌ₛ)) hvK
    (hK (-1) (by omega)) (X.cover_model (𝟙 ⦋N⦌ₛ))
  let v' : ∀ (p : ℕ) (σ : C(Simplex p, M.space)),
      pathObj ((g.comp (ψ : C(M.space, zeroSet X.simplex (𝟙 ⦋N⦌ₛ))))
        (σ (FunctionSimplex.stdSimplex.vertex 0))) ⟶ K.X p :=
    fun p σ => X.vertex (𝟙 ⦋N⦌ₛ) p ((ψ : C(M.space, zeroSet X.simplex (𝟙 ⦋N⦌ₛ))).comp σ)
  have hdiag : cycleDiagonal g K (X.vertex (𝟙 ⦋N⦌ₛ)) n (X.cycle (𝟙 ⦋N⦌ₛ)) =
      (s:ℤ) • cycleDiagonal (g.comp (ψ : C(M.space, zeroSet X.simplex (𝟙 ⦋N⦌ₛ)))) K v' n z := by
    have h₁ : cycleDiagonal g K (X.vertex (𝟙 ⦋N⦌ₛ)) n (X.cycle (𝟙 ⦋N⦌ₛ)) =
        cycleDiagonal g K (X.vertex (𝟙 ⦋N⦌ₛ)) n
          (fun p => push ℤ (ψ : C(M.space, zeroSet X.simplex (𝟙 ⦋N⦌ₛ))) p ((s:ℤ) • z p)) := by
      refine cycleDiagonal_congr _ _ _ _ _ _ fun p hp => ?_
      obtain rfl : p = n := by exact_mod_cast hp
      exact hc
    have h₂ := pushPairing_cycleDiagonal g K (X.vertex (𝟙 ⦋N⦌ₛ))
      (ψ : C(M.space, zeroSet X.simplex (𝟙 ⦋N⦌ₛ)))
      (g.comp (ψ : C(M.space, zeroSet X.simplex (𝟙 ⦋N⦌ₛ)))) rfl K v' (𝟙 K)
      (fun p σ => by
        simp only [eqToHom_refl, Category.id_comp, HomologicalComplex.id_f, Category.comp_id, v'])
      n (fun p => (s:ℤ) • z p)
    rw [h₁, ← h₂, (pathMatrixAdjoint (classifyingSpace G)).pushPairing_id]
    exact map_zsmul (cycleDiagonalHom (g.comp (ψ : C(M.space, zeroSet X.simplex (𝟙 ⦋N⦌ₛ)))) K v'
      n) (s:ℤ) z
  have htop : ∀ (a : ℤ), a = n →
      HEq (mapQuasiSymmetric F dP dℂ (fun a => hF a) K a
          (AdditiveAdjoint.averageGradedPairing (pathMatrixAdjoint (classifyingSpace G))
            (AdditiveAdjoint.karoubiComplexUniqueHalf (C := PathMatrix (classifyingSpace G))) K a
            (cycleDiagonal g K (X.vertex (𝟙 ⦋N⦌ₛ)) a (X.cycle (𝟙 ⦋N⦌ₛ))), 0))
        ((((s:ℤ) • mapGradedPairing F dP dℂ (fun a => hF a) K n
            (averageDiagonal (g.comp (ψ : C(M.space, zeroSet X.simplex (𝟙 ⦋N⦌ₛ)))) K v' n z),
            0)) :
          d.QuasiSymmetricStructure ((projectiveChainMapFunctor F).obj K) n) := by
    intro a ha
    subst ha
    apply heq_of_eq
    refine Prod.ext ?_ (funext fun j => map_zero _)
    refine (congrArg (mapGradedPairing F dP dℂ (fun a => hF a) K n) ?_).trans
      (map_zsmul (mapGradedPairing F dP dℂ (fun a => hF a) K n) (s:ℤ) _)
    refine (congrArg _ hdiag).trans (map_zsmul _ (s:ℤ) _)
  have hQc : Q.chain = (projectiveChainMapFunctor F).obj K :=
    (d.castPoincareComplex_chain en _).trans ((d.projectiveAdVertexComplex_chain _ B).trans hBX)
  have hQp : HEq (quasiOfSymmetric d Q.structureData)
      ((((s:ℤ) • mapGradedPairing F dP dℂ (fun a => hF a) K n
          (averageDiagonal (g.comp (ψ : C(M.space, zeroSet X.simplex (𝟙 ⦋N⦌ₛ)))) K v' n z), 0)) :
        d.QuasiSymmetricStructure ((projectiveChainMapFunctor F).obj K) n) := by
    refine (d.castPoincareComplex_pairing en _).trans
      ((d.projectiveAdVertexComplex_pairing_heq _ B).trans (hBp.trans ?_))
    change HEq (mapQuasiSymmetric F dP dℂ (fun a => hF a) K ((N:ℤ) - k)
      (X.ad.val.pairing (Over.mk (𝟙 ⦋N⦌ₛ)))) _
    rw [X.ad_pairing (𝟙 ⦋N⦌ₛ)]
    exact htop _ (h.trans en)
  have hclass := symmetricLClass_closedCover M (TopCat.ofHom (g.comp
    (ψ : C(M.space, zeroSet X.simplex (𝟙 ⦋N⦌ₛ))))) K v' hv' hcm' hK z hz w hw s Q hQc hQp
  have hB' : d.projectiveAdVertexClass (-(n:ℤ)) B =
      cast (congrArg d.ProjectiveSymmetricL en.symm) (d.symmetricLClass Q) := by
    rw [d.castProjectiveSymmetricL_class en.symm]
    simp only [Q, cast_cast, cast_eq]
    rfl
  have hS : d.projectiveAdVertexClass (-(n:ℤ)) (complexSymmetricSignatureAd M (TopCat.ofHom
        (g.comp (ψ : C(M.space, zeroSet X.simplex (𝟙 ⦋N⦌ₛ)))))) =
      cast (congrArg d.ProjectiveSymmetricL en.symm) (d.symmetricLClass
        (complexSymmetricSignaturePoincare M (TopCat.ofHom (g.comp
          (ψ : C(M.space, zeroSet X.simplex (𝟙 ⦋N⦌ₛ))))))) := by
    rw [d.castProjectiveSymmetricL_class en.symm]
    exact d.projectiveAdOfVertexComplex_class _ _
  refine hB'.trans (Eq.trans ?_ (congrArg ((s:ℤ) • ·) hS.symm))
  refine (congrArg (cast (congrArg d.ProjectiveSymmetricL en.symm)) hclass).trans ?_
  have hcast (a b : ℤ) (e : a = b) (j : ℤ) (u : d.ProjectiveSymmetricL a) :
      cast (congrArg d.ProjectiveSymmetricL e) (j • u) =
        j • cast (congrArg d.ProjectiveSymmetricL e) u := by
    subst e
    rfl
  exact hcast _ _ en.symm _ _

theorem transverseAdTotalComparison_zeroFaces {G : Type} [Group G] {q k N m : ℕ}
    (M : ClosedOrientedManifold.{0} (m+1)) (f : M.space ⟶ classifyingSpace G)
    (h : (N:ℤ) - k = (m+1 : ℕ))
    (X Z : TransverseAdSimplex q k (classifyingSpace G) N)
    (hX : AdditiveAdjoint.projectiveSphericalSimplexAt (pathMatrixAdjoint (classifyingSpace G))
      (canonicalZeroProjectiveChain _) (canonicalZeroProjectiveChain_isZero _) (k:ℤ) N X.ad)
    (hZ : Z.ad = AdditiveAdjoint.zeroProjectiveAdAt (pathMatrixAdjoint (classifyingSpace G))
      (canonicalZeroProjectiveChain _) (canonicalZeroProjectiveChain_isZero _) (k:ℤ) ⦋N⦌ₛ)
    (ψ : M.space ≃ₜ zeroSet X.simplex (𝟙 ⦋N⦌ₛ))
    (hf : (zeroLabel X.simplex (𝟙 ⦋N⦌ₛ)).comp (ψ : C(M.space, zeroSet X.simplex (𝟙 ⦋N⦌ₛ))) =
      f.hom)
    (s : ℤˣ) (c : Chains ℤ M.space (m+1))
    (hc : c ∈ (singularComplex ℤ M.space).cycles (m+1))
    (hfund : integralAbsoluteHomologyEquiv M.space (m+1) M.fundamentalClass =
      (singularComplex ℤ M.space).cycleClass c hc)
    (hcycle : X.cycle (𝟙 ⦋N⦌ₛ) (m+1) =
      push ℤ (ψ : C(M.space, zeroSet X.simplex (𝟙 ⦋N⦌ₛ))) (m+1) ((s:ℤ) • c))
    (x : (transverseAdChains q k (classifyingSpace G)).cycles (m+1 : ℕ))
    (hx : (transverseAdChains q k (classifyingSpace G)).iCycles (m+1 : ℕ) x =
      ((semiSimplicialModuleChains
          (TransverseAdSimplex.level q k (classifyingSpace G) ⋙ stableRationalFree.{1})).extendXIso
        (stableLevelEmbedding (k:ℤ)) h).inv (Finsupp.single X (1:ℚ)) -
      ((semiSimplicialModuleChains
          (TransverseAdSimplex.level q k (classifyingSpace G) ⋙ stableRationalFree.{1})).extendXIso
        (stableLevelEmbedding (k:ℤ)) h).inv (Finsupp.single Z (1:ℚ))) :
    homologyMap (transverseAdTotalComparison G q k ≫
        (terminalAlgebraicTransportSpectrumIso strictProjectiveAdTransport G).hom) (m+1 : ℕ)
      ((transverseAdChains q k (classifyingSpace G)).homologyπ (m+1 : ℕ) x) =
      (s:ℤ) • complexSymmetricSignatureStableClass M f := by
  have hb : boundary ℤ m c = 0 := ((singularComplex ℤ M.space).mem_cycles_succ m c).mp hc
  have h₁ := oaiIntegralChainToRationalFree_class M.space m c hb
  have e : (integralAbsoluteHomologyEquiv M.space (m+1)).symm
      ((singularComplex ℤ M.space).cycleClass c
        (((singularComplex ℤ M.space).mem_cycles_succ m c).mpr hb)) = M.fundamentalClass :=
    (integralAbsoluteHomologyEquiv M.space (m+1)).symm_apply_eq.mpr hfund.symm
  rw [e] at h₁
  have h₂ := h₁.trans M.fundamentalFreeCycle_class.symm
  rw [← sub_eq_zero, ← map_sub, chainClass_zero_iff_boundary] at h₂
  obtain ⟨v, hv⟩ := h₂
  let w : freeSimplicialChain (TopCat.toSSet.obj M.space) (m+1+1) := v
  have hw' : freeSimplicialBoundary (TopCat.toSSet.obj M.space) (m+1) w =
      oaiIntegralChainToRationalFree M.space (m+1) c - M.fundamentalFreeCycle :=
    (ConcreteCategory.congr_hom (freeSimplicialComplex_d (TopCat.toSSet.obj M.space) (m+1)) v).symm.trans
      hv
  let z : ∀ p : ℕ, Chains ℤ M.space p := Pi.single (M := fun p => Chains ℤ M.space p) (m+1) c
  have hz : z (m+1) = c := Pi.single_eq_same _ _
  refine transverseAdTotalComparison_zeroFaces_shifted M f ((m+1 : ℕ):ℤ) (neg_neg _).symm h X Z
    hX hZ ψ hf s z ?_ (-w) ?_ ?_ x hx
  · intro p hp
    obtain rfl : p = m := by omega
    rw [hz]
    exact hb
  · rw [hz, map_neg, hw']
    abel
  · rw [hz]
    exact hcycle

theorem transverseAdTotalComparison_signedParametrization {G : Type} [Group G] {q k m : ℕ}
    (M : ClosedOrientedManifold.{0} (m+1)) (f : M.space ⟶ classifyingSpace G)
    (h : ((m+1+k : ℕ):ℤ) - k = (m+1 : ℕ))
    (X Z : TransverseAdSimplex q k (classifyingSpace G) (m+1+k))
    (hX : AdditiveAdjoint.projectiveSphericalSimplexAt (pathMatrixAdjoint (classifyingSpace G))
      (canonicalZeroProjectiveChain _) (canonicalZeroProjectiveChain_isZero _) (k:ℤ) (m+1+k) X.ad)
    (hZ : Z.ad = AdditiveAdjoint.zeroProjectiveAdAt (pathMatrixAdjoint (classifyingSpace G))
      (canonicalZeroProjectiveChain _) (canonicalZeroProjectiveChain_isZero _) (k:ℤ) ⦋m+1+k⦌ₛ)
    (ψ : M.space ≃ₜ zeroSet X.simplex (𝟙 ⦋m+1+k⦌ₛ))
    (hf : (zeroLabel X.simplex (𝟙 ⦋m+1+k⦌ₛ)).comp
      (ψ : C(M.space, zeroSet X.simplex (𝟙 ⦋m+1+k⦌ₛ))) = f.hom)
    (c : M.space → OpenPartialHomeomorph M.space (Fin (m+1) → ℝ)) (s : M.space → ℤˣ)
    (hc : ∀ x, x ∈ (c x).source)
    (hs : ∀ x, chartSign M (c x) x (hc x) = s x)
    (hpos : ∀ x i, 0 < (ψ x).1.1 i)
    (hpar : ∀ x, IsSignedParametrization X.simplex (𝟙 ⦋m+1+k⦌ₛ) (ψ x)
      (ψ.symm.toOpenPartialHomeomorph.trans (c x)) (s x))
    (x : (transverseAdChains q k (classifyingSpace G)).cycles (m+1 : ℕ))
    (hx : (transverseAdChains q k (classifyingSpace G)).iCycles (m+1 : ℕ) x =
      ((semiSimplicialModuleChains
          (TransverseAdSimplex.level q k (classifyingSpace G) ⋙ stableRationalFree.{1})).extendXIso
        (stableLevelEmbedding (k:ℤ)) h).inv (Finsupp.single X (1:ℚ)) -
      ((semiSimplicialModuleChains
          (TransverseAdSimplex.level q k (classifyingSpace G) ⋙ stableRationalFree.{1})).extendXIso
        (stableLevelEmbedding (k:ℤ)) h).inv (Finsupp.single Z (1:ℚ))) :
    homologyMap (transverseAdTotalComparison G q k ≫
        (terminalAlgebraicTransportSpectrumIso strictProjectiveAdTransport G).hom) (m+1 : ℕ)
      ((transverseAdChains q k (classifyingSpace G)).homologyπ (m+1 : ℕ) x) =
      orientationSign (m+1) • complexSymmetricSignatureStableClass M f := by
  obtain ⟨ε, z, hz, hε, hfund, hcycle⟩ :=
    exists_fundamentalCycle_of_signedParametrization M X ψ c s hc hs hpos hpar
  rw [← hε]
  exact transverseAdTotalComparison_zeroFaces M f h X Z hX hZ ψ hf ε z hz hfund hcycle x hx

end ZeroFaces

end Novikov
