module

public import Novikov.TopologicalBordism.StableRange
public import Novikov.TopologicalBordism.CrossPreimage
public import Novikov.TopologicalBordism.PlaneThom
public import Novikov.TopologicalBordism.ThomLabel
public import Novikov.TopologicalBordism.Thom.Rational
public import Novikov.TopologicalBordism.Thom.Classifying
public import Novikov.TopologicalBordism.PowerLoop
public import Novikov.SerreClass.HomotopyTorsion
public import Novikov.SerreClass.HomotopyMap

@[expose] public section

noncomputable section

open CategoryTheory Opposite HomologicalComplex Set Topology Function
open OAI.Topology.HomotopyGroup Novikov.Serre Novikov.PontryaginDef
open scoped Simplicial unitInterval Topology Topology.Homotopy

namespace Novikov

open MicrobundleThomSpace

theorem relativeSingular_empty_boundary (B : TopCat.{0}) (m : ℕ)
    (c : relativeSingularDegree (∅ : Set B) (m + 1)) :
    (chainD (relativeSingularComplex (∅ : Set B)) (m + 1) m c :
        relativeSingularDegree (∅ : Set B) m).1 =
      freeSimplicialBoundary (TopCat.toSSet.obj B) m c.1 := by
  have h₁ : chainD (relativeSingularComplex (∅ : Set B)) (m + 1) m c =
      relativeSingularProject (∅ : Set B) m
        (freeSimplicialBoundary (TopCat.toSSet.obj B) m c.1) := by
    refine (relativeSingularComplex_chainD (∅ : Set B) m c).trans ?_
    rw [← relativeSingularBoundary_project]
    exact congrArg _ (basisProjection_retract _ c).symm
  exact (congrArg Subtype.val h₁).trans (relativeSingularProject_empty_coe m _)

theorem cycle_of_relativeSingular_empty (B : TopCat.{0}) (m : ℕ)
    (c : relativeSingularDegree (∅ : Set B) m)
    (h : chainD (relativeSingularComplex (∅ : Set B)) m (m - 1) c = 0) :
    (freeSimplicialComplex (TopCat.toSSet.obj B)).d m (m - 1) c.1 = 0 := by
  cases m with
  | zero =>
    rw [HomologicalComplex.shape _ _ _ (by simp)]
    rfl
  | succ m =>
    change (freeSimplicialComplex (TopCat.toSSet.obj B)).d (m + 1) m c.1 = 0
    rw [freeSimplicialComplex_d]
    change freeSimplicialBoundary (TopCat.toSSet.obj B) m c.1 = 0
    rw [← relativeSingular_empty_boundary]
    exact congrArg Subtype.val h

theorem relativeSingular_empty_of_cycle (B : TopCat.{0}) (m : ℕ)
    (c : relativeSingularDegree (∅ : Set B) m)
    (h : (freeSimplicialComplex (TopCat.toSSet.obj B)).d m (m - 1) c.1 = 0) :
    chainD (relativeSingularComplex (∅ : Set B)) m (m - 1) c = 0 := by
  cases m with
  | zero => exact chainD_zero (relativeSingularComplex (∅ : Set B)) _
  | succ m =>
    change chainD (relativeSingularComplex (∅ : Set B)) (m + 1) m c = 0
    refine Subtype.ext ?_
    rw [relativeSingular_empty_boundary]
    change (freeSimplicialComplex (TopCat.toSSet.obj B)).d (m + 1) m c.1 = 0 at h
    rw [freeSimplicialComplex_d] at h
    exact h

theorem exists_classValue_basedClassMap {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (x : X) (n : ℕ) (a : BasedSimplex.HomotopyClasses x (n + 2)) :
    classValue (basedClassMap f x n a) = homotopyGroupMap f x (n + 1) (classValue a) := by
  obtain ⟨a, rfl⟩ := Quotient.exists_rep a
  rfl

theorem exists_compact_graph {T : SSet.{0}} {Y : Type} [TopologicalSpace Y] [CompactSpace Y]
    (f : C(Y, SSet.toTop.obj T)) :
    IsClosed (Set.ofPred fun p : SSet.toTop.obj T × Y => p.1 = f p.2) := by
  let e := TopCat.homeoOfIso (realizationModelIso T)
  obtain ⟨A, hAfin, hA⟩ := realizationModel_compact_finite_subcomplex T
    (isCompact_range (e.continuous.comp f.continuous))
  have hι := realizationModel_subcomplex_closedEmbedding A
  have : T2Space (SSet.toTop.obj (A : SSet.{0})) :=
    OAI.Thomason.Construction.RealizationPrism.finite_realization_t2Space _
  have : T2Space (RealizationModel (A : SSet.{0})) :=
    (TopCat.homeoOfIso (realizationModelIso (A : SSet.{0}))).t2Space
  let j : RealizationModel (A : SSet.{0}) → SSet.toTop.obj T :=
    fun z => e.symm (realizationModelMap A.ι z)
  have hj : IsClosedEmbedding j := e.symm.isClosedEmbedding.comp hι
  have hlift (y : Y) : ∃ z, j z = f y := by
    obtain ⟨z, hz⟩ := hA (mem_range_self (f := e ∘ f) y)
    refine ⟨z, ?_⟩
    change e.symm (realizationModelMap A.ι z) = f y
    rw [hz]
    exact e.symm_apply_apply _
  choose g hg using hlift
  have hgc : Continuous g := by
    refine hj.isEmbedding.continuous_iff.mpr ?_
    have h : j ∘ g = f := funext hg
    rw [h]
    exact f.continuous
  have h : (Set.ofPred fun p : SSet.toTop.obj T × Y => p.1 = f p.2) =
      Prod.map j (_root_.id : Y → Y) ''
        (Set.ofPred fun p : RealizationModel (A : SSet.{0}) × Y => p.1 = g p.2) := by
    ext p
    constructor
    · intro hp
      change p.1 = f p.2 at hp
      exact ⟨(g p.2, p.2), rfl, Prod.ext ((hg p.2).trans hp.symm) rfl⟩
    · rintro ⟨q, hq, rfl⟩
      change j q.1 = f q.2
      rw [show q.1 = g q.2 from hq]
      exact hg _
  rw [h]
  exact (hj.prodMap IsClosedEmbedding.id).isClosedMap _
    (isClosed_eq continuous_fst (hgc.comp continuous_snd))

@[instance_reducible]
def orientedPlaneChartedSpace {q e p : ℕ} (hq : q = e + p) :
    ChartedSpace (Fin (p * e) → ℝ) (OrientedPlane q e) where
  atlas := range (orientedPlaneChart hq)
  chartAt P := orientedPlaneChart hq P.out
  mem_chart_source P := by
    have h := mem_planeDomain_self P.out
    rwa [P.out_eq] at h
  chart_mem_atlas _ := mem_range_self _

theorem exists_tautological_classifyingMap {q e p : ℕ} (hq : q = e + p) :
    ∃ (gB : C(OrientedPlane q e, OrientedBase e))
      (h : TautologicalTotal q e ≃ₜ
        PullbackTotal (orientedUniversalTwist e).universalMicrobundle gB),
      (∀ z, (h z).1.1 = z.1.1) ∧
      (∀ P, (h ((tautologicalMicrobundle hq).sectionMap P)).1 =
        (P, (orientedUniversalTwist e).universalMicrobundle.sectionMap (gB P))) ∧
      ∀ (P : OrientedPlane q e) (t : RealFiber e → TautologicalTotal q e),
        IsFiberFrame (tautologicalMicrobundle hq) P t →
        (tautologicalOrientation hq).Positive P t →
        FiberPositive (gB P) (fun v => (h (t v)).1.2) := by
  have : CompactSpace (Frame q e) := Serre.compactSpace_frame q e
  have : CompactSpace (OrientedPlane q e) := Quotient.compactSpace
  let := orientedPlaneChartedSpace hq
  exact exists_orientedUniversalBundleIso e (p * e) (tautologicalMicrobundle hq)
    (tautologicalNeighborhood hq) rfl (tautologicalOrientation hq)
    (isEuclideanNeighborhoodRetract_orientedPlane hq)

theorem exists_smooth_thom_loop (d m k q p : ℕ) (hm : m = d + k) (he : d + 2 ≤ k)
    (hq : q = k + p) (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    (X : Type) [TopologicalSpace X] (gS : C(M, OrientedBase k))
    (gB : C(OrientedPlane q k, OrientedBase k))
    (h : TautologicalTotal q k ≃ₜ
      PullbackTotal (orientedUniversalTwist k).universalMicrobundle gB)
    (hhp : ∀ z, (h z).1.1 = z.1.1)
    (hsec : ∀ P, (h ((tautologicalMicrobundle hq).sectionMap P)).1 =
      (P, (orientedUniversalTwist k).universalMicrobundle.sectionMap (gB P)))
    (hhom : ∀ i ≤ d, ∀ a : (freeSimplicialComplex (TopCat.toSSet.obj (TopCat.of M))).homology i,
      ∃ a' : (freeSimplicialComplex
          (TopCat.toSSet.obj (TopCat.of (OrientedPlane q k)))).homology i,
        freeHomologyMap (TopCat.toSSet.map (TopCat.ofHom gB)) i a' =
          freeHomologyMap (TopCat.toSSet.map (TopCat.ofHom gS)) i a)
    (lab : C(M ⊕ PUnit.{1}, X))
    (hlab : IsClosed (Set.ofPred fun p : X × (M ⊕ PUnit.{1}) => p.1 = lab p.2))
    (γY : C(Fin m → ℝ, MicrobundleThomSpace
      (((orientedUniversalTwist k).universalMicrobundle.comap gS).prodSpace (M ⊕ PUnit.{1}))))
    (R : ℝ) (hR : 0 < R) (hγ : ∀ y, R ≤ ‖y‖ → γY y = infinity _)
    (g : C(Fin m → ℝ, MicrobundleThomSpace (orientedThomBundle k X)))
    (hg : ∀ y, R ≤ ‖y‖ → g y = infinity _)
    (hfac : ∀ y, g y = thomLabelValue (orientedUniversalTwist k).universalMicrobundle lab
      (thomPullbackMap (orientedUniversalTwist k).universalMicrobundle gS (M ⊕ PUnit.{1})
        (γY y))) :
    ∃ (N : ℕ) (_ : 0 < N)
      (ι : C(ThomSpace q k (M ⊕ PUnit.{1}), MicrobundleThomSpace (orientedThomBundle k X)))
      (c' : Ω^ (Fin m) (ThomSpace q k (M ⊕ PUnit.{1})) ThomSpace.base)
      (hι : ∀ t ∈ Cube.boundary (Fin m), ι (c' t) = infinity _),
      ι ThomSpace.base = infinity _ ∧
      (∀ t, ι t ∈ zeroSection (orientedThomBundle k X) → ThomSpace.height t = 0) ∧
      (∀ P : OrientedPlane q k, ∃ (b : OrientedBase k)
        (F : {v : EuclideanSpace ℝ (Fin q) // P.projection v = v ∧ ‖v‖ < 1} →
          {z : (orientedUniversalTwist k).Total //
            (orientedUniversalTwist k).universalMicrobundle.projection z = b}),
        IsOpenEmbedding F ∧
        (∀ h0, (F ⟨0, h0⟩).1 = (orientedUniversalTwist k).universalMicrobundle.sectionMap b) ∧
        ∀ (y : M ⊕ PUnit.{1}) v,
          ι (ThomSpace.point P v.1 y) = of (orientedThomBundle k X) ((F v).1, lab y)) ∧
      (have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
       loopClass ⟨ι.comp c'.1, hι⟩ = loopClass (cubeLoop g hR hg) ^ N) := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 2 := ⟨m - 2, by omega⟩
  have hn : n + 2 = d + k := hm
  let Y := M ⊕ PUnit.{1}
  let T := orientedBundleClassifyingSimplicialSet k
  let ξ := (orientedUniversalTwist k).universalMicrobundle
  have hr : IsClosed (range ξ.sectionMap) :=
    (orientedUniversalTwist k).isClosed_range_universalSection
  have hξ : ∀ b, ∃ j : RadialChart ξ.projection ξ.sectionMap k, b ∈ j.base :=
    (orientedUniversalTwist k).exists_radialChart (orientedUniversalTwist k).exists_chart
  choose rep hrep using fun b : OrientedBase k => Quot.mk_surjective b
  let ιf : RealizationModel T → (euclideanSpace k ⟶ orientedTotal k) := fun b =>
    orientedFiberInclusion k (rep b).1 (rep b).2.1 (rep b).2.2
  have hA (b : RealizationModel T) (v : euclideanSpace k) (hv : v ≠ 0) :
      ιf b v ∉ range ξ.sectionMap :=
    mapsTo_orientedFiberInclusion k (rep b).1 (rep b).2.1 (rep b).2.2 hv
  have hcharts (b : RealizationModel T) :=
    exists_orientedThomChart b ιf rep hrep (fun _ => rfl)
  have hπ (b : RealizationModel T) (v : euclideanSpace k) : ξ.projection (ιf b v) = b := hrep b
  have hinf (y : Fin (n + 2) → ℝ) (hy : R ≤ ‖y‖) := hγ y hy
  let cY := cubeLoop γY hR hγ
  obtain ⟨α, hα⟩ := classValue_surjective (X := MicrobundleThomSpace ((ξ.comap gS).prodSpace Y))
    (x := infinity _) (n + 2) (loopClass cY)
  obtain ⟨a₀, rfl⟩ := Quotient.exists_rep α
  obtain ⟨x₀, hx₀, hA₀⟩ := exists_zsmul_thomSphere (ξ := ξ) (X := Y) hr hξ ιf hπ hA hcharts gS n d
    (by omega) (by omega) a₀
  let c₀ : freeSimplicialChain (TopCat.toSSet.obj (TopCat.of (M × Y))) d := x₀.1
  have hc₀ : (freeSimplicialComplex (TopCat.toSSet.obj (TopCat.of (M × Y)))).d d (d - 1) c₀ = 0 :=
    cycle_of_relativeSingular_empty (TopCat.of (M × Y)) d x₀ hx₀
  let z₀ := chainClass (freeSimplicialComplex (TopCat.toSSet.obj (TopCat.of (M × Y)))) d
    ⟨c₀, hc₀⟩
  obtain ⟨z', hz'⟩ := exists_singular_product_preimage (A := TopCat.of M)
    (B := TopCat.of (OrientedBase k)) (C := TopCat.of (OrientedPlane q k)) (Y := TopCat.of Y)
    (TopCat.ofHom gS) (TopCat.ofHom gB) d hhom z₀
  obtain ⟨c', rfl⟩ := chainClass_surjective (freeSimplicialComplex
    (TopCat.toSSet.obj (TopCat.of (OrientedPlane q k × Y)))) d z'
  let x' : relativeSingularDegree (∅ : Set (TopCat.of (OrientedPlane q k × Y))) d :=
    relativeSingularProject (∅ : Set (TopCat.of (OrientedPlane q k × Y))) d c'.1
  have hx'v : x'.1 = c'.1 := relativeSingularProject_empty_coe d _
  have hx' : chainD (relativeSingularComplex
      (∅ : Set (TopCat.of (OrientedPlane q k × Y)))) d (d - 1) x' = 0 := by
    refine relativeSingular_empty_of_cycle _ d x' ?_
    rw [hx'v]
    exact c'.2
  let m₁ : TopCat.of (OrientedPlane q k × Y) ⟶ TopCat.of (RealizationModel T × Y) :=
    TopCat.ofHom ⟨Prod.map gB _root_.id, gB.continuous.prodMap continuous_id⟩
  let m₀ : TopCat.of (M × Y) ⟶ TopCat.of (RealizationModel T × Y) :=
    TopCat.ofHom ⟨Prod.map gS _root_.id, gS.continuous.prodMap continuous_id⟩
  have hw : ∃ w : freeSimplicialChain
      (TopCat.toSSet.obj (TopCat.of (RealizationModel T × Y))) (d + 1),
      freeSimplicialBoundary (TopCat.toSSet.obj (TopCat.of (RealizationModel T × Y))) d w =
        freeSimplicialMap (TopCat.toSSet.map m₁) d x'.1 -
          freeSimplicialMap (TopCat.toSSet.map m₀) d x₀.1 := by
    have e1 : HomologicalComplex.homologyMap
        (freeSimplicialComplexMap (TopCat.toSSet.map m₁)) d
        (chainClass (freeSimplicialComplex
          (TopCat.toSSet.obj (TopCat.of (OrientedPlane q k × Y)))) d c') =
        HomologicalComplex.homologyMap
        (freeSimplicialComplexMap (TopCat.toSSet.map m₀)) d z₀ := hz'
    unfold z₀ at e1
    rw [chainClass_natural, chainClass_natural, ← sub_eq_zero, ← map_sub,
      chainClass_zero_iff_boundary] at e1
    obtain ⟨w, hw⟩ := e1
    refine ⟨w, ?_⟩
    rw [freeSimplicialComplex_d] at hw
    rw [hx'v]
    exact hw
  obtain ⟨M₀, hM₀, β, hβ⟩ := hA₀ (OrientedPlane q k) gB x' hx' hw
  obtain ⟨β', hβ'⟩ : ∃ β' : BasedSimplex.HomotopyClasses
      (infinity ((ξ.comap gB).prodSpace Y)) (n + 2),
      basedClassMap ⟨thomPullbackMap ξ gB Y, continuous_thomPullbackMap hξ gB⟩
          (infinity ((ξ.comap gB).prodSpace Y)) n β' =
        M₀.natAbs • (basedMap ⟨thomPullbackMap ξ gS Y, continuous_thomPullbackMap hξ gS⟩
          (infinity ((ξ.comap gS).prodSpace Y)) a₀).homotopyClass := by
    have hs := Int.natAbs_eq M₀
    generalize M₀.natAbs = K at hs ⊢
    rcases hs with hs | hs
    · exact ⟨β, (hβ.trans (congrArg (· • _) hs)).trans (natCast_zsmul _ _)⟩
    · refine ⟨-β, ?_⟩
      exact (map_neg _ β).trans ((congrArg Neg.neg ((hβ.trans (congrArg (· • _) hs)).trans
        (neg_smul _ _))).trans ((neg_neg _).trans (natCast_zsmul _ _)))
  obtain ⟨c'', hc''⟩ := Quotient.exists_rep
    (classValue β' : π_ (n + 2) (MicrobundleThomSpace ((ξ.comap gB).prodSpace Y)) (infinity _))
  let κ := planeThomHomeomorph (e := k) hq Y
  let Φ := thomFiberwiseHomeomorph (X := Y) (tautologicalMicrobundle hq) (ξ.comap gB) h
    (fun z => hhp z)
  let Ψ := κ.trans Φ
  let lm := thomLabelMap ξ lab hlab
  let Tm : C(MicrobundleThomSpace ((ξ.comap gB).prodSpace Y),
      MicrobundleThomSpace (ξ.prodSpace Y)) :=
    ⟨thomPullbackMap ξ gB Y, continuous_thomPullbackMap hξ gB⟩
  let ι : C(ThomSpace q k Y, MicrobundleThomSpace (ξ.prodSpace X)) :=
    (lm.comp Tm).comp ⟨Ψ, Ψ.continuous⟩
  have hbase : Ψ ThomSpace.base = infinity ((ξ.comap gB).prodSpace Y) := rfl
  have hinfΨ : Ψ.symm (infinity ((ξ.comap gB).prodSpace Y)) = ThomSpace.base :=
    Ψ.symm_apply_eq.mpr hbase.symm
  let c1 : Ω^ (Fin (n + 2)) (ThomSpace q k Y) ThomSpace.base :=
    ⟨(⟨Ψ.symm, Ψ.symm.continuous⟩ : C(_, _)).comp c''.1, fun t ht => by
      change Ψ.symm (c''.1 t) = ThomSpace.base
      exact (congrArg Ψ.symm (c''.2 t ht)).trans hinfΨ⟩
  have hι (t : Fin (n + 2) → I) (ht : t ∈ Cube.boundary (Fin (n + 2))) :
      ι (c1 t) = infinity (ξ.prodSpace X) := by
    exact (congrArg ι (c1.2 t ht)).trans rfl
  have hN : 0 < M₀.natAbs := Int.natAbs_pos.mpr hM₀
  refine ⟨M₀.natAbs, hN, ι, c1, hι, rfl, fun t ht => ?_, fun P => ?_, ?_⟩
  · obtain ⟨⟨b, x⟩, hb⟩ := ht
    have h1 : Ψ t ∈ zeroSection ((ξ.comap gB).prodSpace Y) := by
      have hb' : lm (Tm (Ψ t)) =
          of (ξ.prodSpace X) ((ξ.prodSpace X).sectionMap (b, x)) := hb.symm
      cases hc : Ψ t with
      | none =>
        rw [hc] at hb'
        exact (Option.some_ne_none _ hb'.symm).elim
      | some w =>
        rw [hc] at hb'
        have h2 := Option.some_injective _ hb'.symm
        have h3 : ξ.sectionMap b = w.1.1.2 := congrArg Prod.fst h2
        have h4 : b = gB w.1.1.1 := by
          rw [w.1.2, ← h3, ξ.projection_section]
        refine ⟨(w.1.1.1, w.2), congrArg some (Prod.ext (Subtype.ext (Prod.ext rfl ?_)) rfl)⟩
        change ξ.sectionMap (gB w.1.1.1) = w.1.1.2
        rw [← h4, h3]
    obtain ⟨⟨P, y⟩, hP⟩ := h1
    refine height_of_planeThomHomeomorph_mem_zeroSection hq Y t ⟨(P, y), ?_⟩
    refine Φ.injective (Eq.trans ?_ hP)
    refine congrArg some (Prod.ext (Subtype.ext ?_) rfl)
    exact hsec P
  · have hF1 (z : TautologicalTotal q k) (hz : z.1.1 = P) : ξ.projection (h z).1.2 = gB P := by
      rw [← (h z).2, hhp, hz]
    let V := {v : EuclideanSpace ℝ (Fin q) // P.projection v = v ∧ ‖v‖ < 1}
    let tp (v : V) : TautologicalTotal q k :=
      ⟨(P, planeExpand v.1), projection_planeExpand_of P v.2.1⟩
    have hgw (w : {z : (orientedUniversalTwist k).Total // ξ.projection z = gB P}) :
        gB (P, w.1).1 = ξ.projection (P, w.1).2 := w.2.symm
    let tw (w : {z : (orientedUniversalTwist k).Total // ξ.projection z = gB P}) :
        TautologicalTotal q k := h.symm ⟨(P, w.1), hgw w⟩
    have htw (w) : (tw w).1.1 = P := by
      have h4 := hhp (tw w)
      unfold tw at h4 ⊢
      rw [h.apply_symm_apply] at h4
      exact h4.symm
    have htwp (w) : P.projection (tw w).1.2 = (tw w).1.2 := by
      have h4 := (tw w).2
      rwa [htw] at h4
    have hshr (w) : P.projection (planeShrink (tw w).1.2) = planeShrink (tw w).1.2 := by
      rw [planeShrink_eq, map_smul, htwp]
    let G : V ≃ₜ {z : (orientedUniversalTwist k).Total // ξ.projection z = gB P} :=
      { toFun := fun v => ⟨(h (tp v)).1.2, hF1 _ rfl⟩
        invFun := fun w => ⟨planeShrink (tw w).1.2, hshr w, norm_planeShrink_lt _⟩
        left_inv := fun v => by
          have h4 : tw ⟨(h (tp v)).1.2, hF1 (tp v) rfl⟩ = tp v := by
            unfold tw
            refine h.symm_apply_eq.mpr (Subtype.ext (Prod.ext ?_ rfl))
            exact (hhp (tp v)).symm
          refine Subtype.ext ?_
          change planeShrink (tw ⟨(h (tp v)).1.2, hF1 (tp v) rfl⟩).1.2 = v.1
          rw [h4]
          exact planeShrink_planeExpand v.2.2
        right_inv := fun w => by
          have h4 : tp ⟨planeShrink (tw w).1.2, hshr w, norm_planeShrink_lt _⟩ = tw w :=
            Subtype.ext (Prod.ext (htw w).symm (planeExpand_planeShrink _))
          refine Subtype.ext ?_
          change (h (tp ⟨planeShrink (tw w).1.2, hshr w, norm_planeShrink_lt _⟩)).1.2 = w.1
          rw [h4]
          unfold tw
          rw [h.apply_symm_apply]
        continuous_toFun := by
          have hex : Continuous fun v : V => planeExpand v.1 :=
            continuousOn_planeExpand.comp_continuous continuous_subtype_val
              fun v => mem_ball_zero_iff.mpr v.2.2
          refine Continuous.subtype_mk (continuous_snd.comp (continuous_subtype_val.comp
            (h.continuous.comp ((continuous_const.prodMk hex).subtype_mk _)))) _
        continuous_invFun := by
          refine Continuous.subtype_mk (continuous_planeShrink.comp (continuous_snd.comp
            (continuous_subtype_val.comp (h.symm.continuous.comp
              ((continuous_const.prodMk continuous_subtype_val).subtype_mk _))))) _ }
    refine ⟨gB P, G, G.isOpenEmbedding, fun h0 => ?_, fun y v => ?_⟩
    · have h4 : tp ⟨0, h0⟩ = (tautologicalMicrobundle hq).sectionMap P := by
        refine Subtype.ext (Prod.ext rfl ?_)
        change planeExpand (0 : EuclideanSpace ℝ (Fin q)) = 0
        rw [planeExpand_eq, smul_zero]
      change (h (tp ⟨0, h0⟩)).1.2 = _
      rw [h4, hsec]
    · have h4 := planeThomHomeomorph_point hq Y P v.1 v.2.1 v.2.2 y
      change lm (Tm (Φ (κ (ThomSpace.point P v.1 y)))) = _
      rw [h4]
      rfl
  · let TB : C(MicrobundleThomSpace ((ξ.comap gB).prodSpace Y),
        MicrobundleThomSpace (ξ.prodSpace X)) := lm.comp Tm
    let TS : C(MicrobundleThomSpace ((ξ.comap gS).prodSpace Y),
        MicrobundleThomSpace (ξ.prodSpace X)) :=
      lm.comp ⟨thomPullbackMap ξ gS Y, continuous_thomPullbackMap hξ gS⟩
    have e1 : loopClass ⟨ι.comp c1.1, hι⟩ =
        (homotopyGroupMap TB (infinity _) (n + 1) (classValue β') :
          π_ (n + 2) (MicrobundleThomSpace (ξ.prodSpace X)) (infinity _)) := by
      rw [← hc'']
      refine congrArg (fun r => (⟦r⟧ : π_ (n + 2)
        (MicrobundleThomSpace (ξ.prodSpace X)) (infinity _))) (GenLoop.ext _ _ fun t => ?_)
      change lm (Tm (Ψ (Ψ.symm (c'' t)))) = lm (Tm (c'' t))
      rw [Ψ.apply_symm_apply]
    have e2 : (homotopyGroupMap TB (infinity _) (n + 1) (classValue β') :
          π_ (n + 2) (MicrobundleThomSpace (ξ.prodSpace X)) (infinity _)) =
        (homotopyGroupMap TS (infinity _) (n + 1) (loopClass cY) :
          π_ (n + 2) (MicrobundleThomSpace (ξ.prodSpace X)) (infinity _)) ^ M₀.natAbs := by
      have h1 : (show BasedSimplex.HomotopyClasses (infinity (ξ.prodSpace X)) (n + 2) from
            basedClassMap TB (infinity _) n β') =
          M₀.natAbs • (show BasedSimplex.HomotopyClasses (infinity (ξ.prodSpace X)) (n + 2) from
            basedClassMap TS (infinity _) n a₀.homotopyClass) := by
        have h2 := (congrArg (basedClassMap lm (infinity (ξ.prodSpace Y)) n) hβ').trans
          (map_nsmul (basedClassMap lm (infinity (ξ.prodSpace Y)) n) _ _)
        obtain ⟨b, rfl⟩ := Quotient.exists_rep β'
        exact h2
      have h3 := congrArg Additive.toMul ((congrArg (classHom n) h1).trans
        (map_nsmul (classHom (x := infinity (ξ.prodSpace X)) n) _ _))
      exact (exists_classValue_basedClassMap TB _ n β').symm.trans (h3.trans
        (congrArg (fun y : π_ (n + 2) (MicrobundleThomSpace (ξ.prodSpace X)) (infinity _) =>
          y ^ M₀.natAbs) ((exists_classValue_basedClassMap TS _ n a₀.homotopyClass).trans
            (congrArg (homotopyGroupMap TS (infinity _) (n + 1)) hα))))
    have e3 : (homotopyGroupMap TS (infinity _) (n + 1) (loopClass cY) :
        π_ (n + 2) (MicrobundleThomSpace (ξ.prodSpace X)) (infinity _)) =
        loopClass (cubeLoop g hR hg) := by
      refine congrArg (fun r => (⟦r⟧ : π_ (n + 2)
        (MicrobundleThomSpace (ξ.prodSpace X)) (infinity _))) (GenLoop.ext _ _ fun t => ?_)
      exact (hfac (cubePoint (n + 2) R t)).symm
    rw [e1, e2, e3]
    rfl

end Novikov
