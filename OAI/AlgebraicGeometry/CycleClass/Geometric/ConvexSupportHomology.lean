module

public import OAI.AlgebraicGeometry.CycleClass.Geometric.ClosedBall
public import OAI.AlgebraicGeometry.CycleClass.Geometric.ConvexComplement
public import OAI.AlgebraicGeometry.CycleClass.Geometric.HomologyWithSupports
public import OAI.AlgebraicGeometry.CycleClass.Geometric.LocalHomologyPresheaf

@[expose] public section

namespace OAI.AlgebraicGeometry.CycleClass.Geometric.ConvexSupportHomology.Cycles

noncomputable section

open _root_.CategoryTheory _root_.CategoryTheory.Limits

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

@[reassoc]
theorem relativeComplementHomologyRestriction_toPoint (X : TopCat.{0})
    {K L : Set X} (hKL : K ⊆ L) (x : X) (hx : x ∈ K) (n : ℕ) :
    HomologicalComplex.homologyMap (LocalHomologyPresheaf.Cycles.relativeComplementChainRestriction X hKL) n ≫
        LocalHomologyPresheaf.Cycles.localHomologyToPoint X K x hx n =
      LocalHomologyPresheaf.Cycles.localHomologyToPoint X L x (hKL hx) n := by
  unfold LocalHomologyPresheaf.Cycles.localHomologyToPoint
  rw [← HomologicalComplex.homologyMap_comp, LocalHomologyPresheaf.Cycles.relativeComplementChainRestriction_toPoint]

variable (E : Type) [NormedAddCommGroup E]

theorem compactSupport_exists_pos_radius (K : Set E) (hK : IsCompact K) :
    ∃ r : ℝ, 0 < r ∧ K ⊆ Metric.closedBall (0 : E) r :=
  hK.isBounded.subset_closedBall_lt 0 0

def compactSupportRadius (K : Set E) (hK : IsCompact K) : ℝ :=
  (compactSupport_exists_pos_radius E K hK).choose

theorem compactSupportRadius_pos (K : Set E) (hK : IsCompact K) :
    0 < compactSupportRadius E K hK :=
  (compactSupport_exists_pos_radius E K hK).choose_spec.1

theorem compactSupport_subset_closedBall (K : Set E) (hK : IsCompact K) :
    K ⊆ Metric.closedBall (0 : E) (compactSupportRadius E K hK) :=
  (compactSupport_exists_pos_radius E K hK).choose_spec.2

theorem localHomologyToPoint_closedBall (r : ℝ) (x : E)
    (hx : x ∈ Metric.closedBall (0 : E) r) (n : ℕ) :
    LocalHomologyPresheaf.Cycles.localHomologyToPoint (TopCat.of E) (Metric.closedBall (0 : E) r) x hx n =
      ClosedBall.Cycles.closedBallPointHomologyMap E r x hx n := rfl

def realCompactSupportClass (p : ℕ) (K : Set (Fin p → ℝ)) (hK : IsCompact K) :
    HomologyWithSupports.Cycles.singularHomologyWithSupport (TopCat.of (Fin p → ℝ)) K p :=
  HomologicalComplex.homologyMap
    (LocalHomologyPresheaf.Cycles.relativeComplementChainRestriction (TopCat.of (Fin p → ℝ))
      (compactSupport_subset_closedBall (Fin p → ℝ) K hK)) (p)
    (ClosedBall.Cycles.realClosedBallClass p (compactSupportRadius (Fin p → ℝ) K hK)
      (compactSupportRadius_pos (Fin p → ℝ) K hK).le)

theorem realCompactSupportClass_atPoint (p : ℕ) (K : Set (Fin p → ℝ))
    (hK : IsCompact K) (x : Fin p → ℝ) (hx : x ∈ K) :
    LocalHomologyPresheaf.Cycles.localHomologyToPoint (TopCat.of (Fin p → ℝ)) K x hx (p)
        (realCompactSupportClass p K hK) = ClosedBall.Cycles.realCoordinatePointClass p x := by
  let r := compactSupportRadius (Fin p → ℝ) K hK
  have hr : 0 ≤ r := (compactSupportRadius_pos (Fin p → ℝ) K hK).le
  have hKR : K ⊆ Metric.closedBall (0 : Fin p → ℝ) r :=
    compactSupport_subset_closedBall (Fin p → ℝ) K hK
  change LocalHomologyPresheaf.Cycles.localHomologyToPoint (TopCat.of (Fin p → ℝ)) K x hx (p)
      (HomologicalComplex.homologyMap
        (LocalHomologyPresheaf.Cycles.relativeComplementChainRestriction (TopCat.of (Fin p → ℝ)) hKR) (p)
        (ClosedBall.Cycles.realClosedBallClass p r hr)) = _
  calc
    _ = LocalHomologyPresheaf.Cycles.localHomologyToPoint (TopCat.of (Fin p → ℝ))
        (Metric.closedBall (0 : Fin p → ℝ) r) x (hKR hx) (p)
        (ClosedBall.Cycles.realClosedBallClass p r hr) :=
      ConcreteCategory.congr_hom
        (relativeComplementHomologyRestriction_toPoint
          (TopCat.of (Fin p → ℝ)) hKR x hx p) _
    _ = _ := ClosedBall.Cycles.realClosedBallClass_atPoint p r hr x (hKR hx)

variable [NormedSpace ℝ E]

theorem convexSupportPointChainMap_quasiIso (K : Set E) (hK : IsCompact K)
    (hconv : Convex ℝ K) (x : E) (hx : x ∈ K) :
    QuasiIso (LocalHomologyPresheaf.Cycles.relativeComplementChainToPoint (TopCat.of E) K x hx) := by
  let hm : Set.MapsTo (𝟙 (TopCat.of E)) Kᶜ ({x}ᶜ : Set E) := by
    intro y hy
    change y ≠ x
    intro hyx
    exact hy (hyx.symm ▸ hx)
  let φ := RelativeHomologyExact.Cycles.relativeChainSequenceMap (𝟙 (TopCat.of E)) hm
  apply HomologicalComplex.HomologySequence.quasiIso_τ₃ φ
    (LocalHomology.Cycles.relativeChainSequence_shortExact (TopCat.of E) Kᶜ)
    (LocalHomology.Cycles.relativeChainSequence_shortExact (TopCat.of E) ({x}ᶜ : Set E))
  · change QuasiIso (LocalHomology.Cycles.integralSingularChainFunctor.map (LocalHomology.Cycles.subspaceMap (𝟙 (TopCat.of E)) hm))
    have hinc : LocalHomology.Cycles.subspaceMap (𝟙 (TopCat.of E)) hm =
        TopCat.ofHom (ConvexComplement.Cycles.convexComplementHomotopyEquiv K x hK hconv hx).toFun := by
      rw [ConvexComplement.Cycles.convexComplementHomotopyEquiv_toFun]
      rfl
    rw [hinc]
    exact (ContractibleModel.Cycles.singularChainsHomotopyEquiv (ModuleCat.of ℤ ℤ)
      (X := TopCat.of (Kᶜ : Set E)) (Y := TopCat.of ({x}ᶜ : Set E))
      (ConvexComplement.Cycles.convexComplementHomotopyEquiv K x hK hconv hx)).quasiIso_hom
  · change QuasiIso (LocalHomology.Cycles.integralSingularChainFunctor.map (𝟙 (TopCat.of E)))
    rw [CategoryTheory.Functor.map_id]
    infer_instance

def convexSupportPointHomologyIso (K : Set E) (hK : IsCompact K)
    (hconv : Convex ℝ K) (x : E) (hx : x ∈ K) (n : ℕ) :
    HomologyWithSupports.Cycles.singularHomologyWithSupport (TopCat.of E) K n ≅
      LocalHomology.Cycles.localSingularHomology (TopCat.of E) x n := by
  have := convexSupportPointChainMap_quasiIso E K hK hconv x hx
  exact isoOfQuasiIsoAt (LocalHomologyPresheaf.Cycles.relativeComplementChainToPoint (TopCat.of E) K x hx) n

@[simp]
theorem convexSupportPointHomologyIso_hom (K : Set E) (hK : IsCompact K)
    (hconv : Convex ℝ K) (x : E) (hx : x ∈ K) (n : ℕ) :
    (convexSupportPointHomologyIso E K hK hconv x hx n).hom =
      LocalHomologyPresheaf.Cycles.localHomologyToPoint (TopCat.of E) K x hx n := rfl

theorem convexSupportPointHomologyMap_bijective (K : Set E) (hK : IsCompact K)
    (hconv : Convex ℝ K) (x : E) (hx : x ∈ K) (n : ℕ) :
    Function.Bijective (LocalHomologyPresheaf.Cycles.localHomologyToPoint (TopCat.of E) K x hx n) :=
  ConcreteCategory.bijective_of_isIso (convexSupportPointHomologyIso E K hK hconv x hx n).hom

def realConvexSupportTopHomologyIso (p : ℕ) (K : Set (Fin p → ℝ))
    (hK : IsCompact K) (hconv : Convex ℝ K) (x : Fin p → ℝ) (hx : x ∈ K) :
    HomologyWithSupports.Cycles.singularHomologyWithSupport (TopCat.of (Fin p → ℝ)) K p ≅ ModuleCat.of ℤ ℤ :=
  convexSupportPointHomologyIso (Fin p → ℝ) K hK hconv x hx p ≪≫
    ClosedBall.Cycles.realCoordinatePointHomologyIso p x

theorem realConvexSupportTopHomologyIso_class (p : ℕ) (K : Set (Fin p → ℝ))
    (hK : IsCompact K) (hconv : Convex ℝ K) (x : Fin p → ℝ) (hx : x ∈ K) :
    (realConvexSupportTopHomologyIso p K hK hconv x hx).hom
        (realCompactSupportClass p K hK) = 1 := by
  change (ClosedBall.Cycles.realCoordinatePointHomologyIso p x).hom
    (LocalHomologyPresheaf.Cycles.localHomologyToPoint (TopCat.of (Fin p → ℝ)) K x hx (p)
      (realCompactSupportClass p K hK)) = 1
  rw [realCompactSupportClass_atPoint]
  exact ConcreteCategory.congr_hom (ClosedBall.Cycles.realCoordinatePointHomologyIso p x).inv_hom_id 1

theorem realConvexSupportClass_unique (p : ℕ) (K : Set (Fin p → ℝ))
    (hK : IsCompact K) (hconv : Convex ℝ K) (hne : K.Nonempty)
    (a : HomologyWithSupports.Cycles.singularHomologyWithSupport (TopCat.of (Fin p → ℝ)) K p)
    (ha : ∀ x (hx : x ∈ K),
      LocalHomologyPresheaf.Cycles.localHomologyToPoint (TopCat.of (Fin p → ℝ)) K x hx p a =
        ClosedBall.Cycles.realCoordinatePointClass p x) :
    a = realCompactSupportClass p K hK := by
  obtain ⟨x, hx⟩ := hne
  apply (convexSupportPointHomologyMap_bijective (Fin p → ℝ) K hK hconv x hx p).1
  rw [ha x hx, realCompactSupportClass_atPoint]

theorem realConvexSupportClass_eq_ballRestriction (p : ℕ) (K : Set (Fin p → ℝ))
    (hK : IsCompact K) (hconv : Convex ℝ K) (hne : K.Nonempty)
    (r : ℝ) (hr : 0 ≤ r) (hKR : K ⊆ Metric.closedBall (0 : Fin p → ℝ) r) :
    realCompactSupportClass p K hK =
      HomologicalComplex.homologyMap
        (LocalHomologyPresheaf.Cycles.relativeComplementChainRestriction (TopCat.of (Fin p → ℝ)) hKR) (p)
        (ClosedBall.Cycles.realClosedBallClass p r hr) := by
  symm
  apply realConvexSupportClass_unique p K hK hconv hne
  intro x hx
  calc
    _ = LocalHomologyPresheaf.Cycles.localHomologyToPoint (TopCat.of (Fin p → ℝ))
        (Metric.closedBall (0 : Fin p → ℝ) r) x (hKR hx) (p)
        (ClosedBall.Cycles.realClosedBallClass p r hr) :=
      ConcreteCategory.congr_hom
        (relativeComplementHomologyRestriction_toPoint
          (TopCat.of (Fin p → ℝ)) hKR x hx p) _
    _ = _ := ClosedBall.Cycles.realClosedBallClass_atPoint p r hr x (hKR hx)

theorem realConvexSupportHomology_isZero (p : ℕ) (K : Set (Fin p → ℝ))
    (hK : IsCompact K) (hconv : Convex ℝ K) (hne : K.Nonempty)
    (n : ℕ) (hn : p < n) :
    IsZero (HomologyWithSupports.Cycles.singularHomologyWithSupport (TopCat.of (Fin p → ℝ)) K n) := by
  obtain ⟨x, hx⟩ := hne
  exact (RealLocalHomology.Cycles.isZero_of_lt p n hn).of_iso
    (convexSupportPointHomologyIso (Fin p → ℝ) K hK hconv x hx n ≪≫
      ClosedBall.Cycles.localTranslationHomologyIso (Fin p → ℝ) x n)

end

end OAI.AlgebraicGeometry.CycleClass.Geometric.ConvexSupportHomology.Cycles
