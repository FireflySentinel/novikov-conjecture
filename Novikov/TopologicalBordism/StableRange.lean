module

public import Novikov.TopologicalBordism.StableHomotopy
public import Novikov.TopologicalBordism.RealizationRational
public import Novikov.TopologicalBordism.CollapseStable
public import Novikov.TopologicalBordism.Thom.Stable
public import Novikov.EuclideanLocalHomology
public import Novikov.SingularHomotopy

@[expose] public section

noncomputable section

open CategoryTheory Opposite Set Topology Function
open Novikov.StableSmoothing Novikov.PontryaginDef
open scoped Simplicial

namespace Novikov

theorem freeHomologyMap_singular_homotopic {X Y : TopCat.{0}} (f g : X ⟶ Y)
    (h : ContinuousMap.Homotopic f.hom g.hom) (n : ℕ)
    (x : (freeSimplicialComplex (TopCat.toSSet.obj X)).homology n) :
    freeHomologyMap (TopCat.toSSet.map f) n x = freeHomologyMap (TopCat.toSSet.map g) n x := by
  obtain ⟨H⟩ := h
  have e (u : X ⟶ Y) : (freeSingularHomologyIso Y n).hom
      (freeHomologyMap (TopCat.toSSet.map u) n x) =
      rationalHomologyMap u n ((freeSingularHomologyIso X n).hom x) :=
    ConcreteCategory.congr_hom (freeSingularHomologyIso_natural u n) x
  refine (freeSingularHomologyIso Y n).toLinearEquiv.injective ?_
  change (freeSingularHomologyIso Y n).hom (freeHomologyMap (TopCat.toSSet.map f) n x) =
    (freeSingularHomologyIso Y n).hom (freeHomologyMap (TopCat.toSSet.map g) n x)
  rw [e, e, rationalHomologyMap_homotopy H n]

theorem realizationModelNat_naturality {S T : SSet.{0}} (f : S ⟶ T) :
    realizationModelNat S ≫ TopCat.toSSet.map (TopCat.ofHom
        ⟨realizationModelMap f, realizationModelMap_continuous f⟩) =
      f ≫ realizationModelNat T := by
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro x
  apply ((TopCat.of (RealizationModel T)).toSSetObjEquiv n).injective
  apply ContinuousMap.ext
  intro t
  rfl

theorem exists_finite_subcomplex_cycle (S : SSet.{0}) (i : ℕ) (z : simplicialCycles S i) :
    ∃ A : S.Subcomplex, SSet.Finite (A : SSet.{0}) ∧
      ∃ zA : simplicialCycles (A : SSet.{0}) i, simplicialCycleMap A.ι i zA = z := by
  let c : freeSimplicialChain S i := z.1
  let A : S.Subcomplex := ⨆ s : c.support, SSet.Subcomplex.ofSimplex s.1
  have hfin : SSet.Finite (A : SSet.{0}) :=
    (SSet.finite_iSup_iff (fun s : c.support => SSet.Subcomplex.ofSimplex s.1)).mpr
      fun s => inferInstance
  have hrange : (c.support : Set (S _⦋i⦌)) ⊆ range (A.ι.app (op ⦋i⦌)) := fun s hs => by
    have hle : SSet.Subcomplex.ofSimplex s ≤ A :=
      le_iSup (fun s : c.support => SSet.Subcomplex.ofSimplex s.1) ⟨s, hs⟩
    exact ⟨⟨s, hle _ (SSet.Subcomplex.mem_ofSimplex_obj s)⟩, rfl⟩
  have hinj : Injective (A.ι.app (op ⦋i⦌)) := fun a b h => Subtype.ext h
  let cA : freeSimplicialChain (A : SSet.{0}) i := Finsupp.comapDomain (A.ι.app (op ⦋i⦌)) c
    hinj.injOn
  have hc : freeSimplicialMap A.ι i cA = c := by
    rw [freeSimplicialMap_eq_mapDomain]
    exact Finsupp.mapDomain_comapDomain _ hinj c hrange
  have hci (j : ℕ) : Injective (freeSimplicialMap A.ι j) := by
    intro a b h
    rw [freeSimplicialMap_eq_mapDomain] at h
    exact Finsupp.mapDomain_injective (fun a b h => Subtype.ext h) h
  have hz : (freeSimplicialComplex S).d i (i - 1) c = 0 := z.2
  have hcA : (freeSimplicialComplex (A : SSet.{0})).d i (i - 1) cA = 0 := by
    cases i with
    | zero =>
      rw [HomologicalComplex.shape _ _ _ (by simp)]
      rfl
    | succ m =>
      change (freeSimplicialComplex (A : SSet.{0})).d (m + 1) m cA = 0
      change (freeSimplicialComplex S).d (m + 1) m c = 0 at hz
      rw [freeSimplicialComplex_d] at hz ⊢
      refine hci m ?_
      have h := ConcreteCategory.congr_hom
        ((freeSimplicialComplexMap A.ι).comm (m + 1) m) cA
      change (freeSimplicialComplex S).d (m + 1) m (freeSimplicialMap A.ι (m + 1) cA) =
        freeSimplicialMap A.ι m ((freeSimplicialComplex (A : SSet.{0})).d (m + 1) m cA) at h
      rw [freeSimplicialComplex_d, freeSimplicialComplex_d, hc, hz] at h
      exact h.symm.trans (map_zero _).symm
  exact ⟨A, hfin, ⟨cA, hcA⟩, Subtype.ext hc⟩

theorem orientedBaseStabilizeIter_eq (k s : ℕ) (b : OrientedBase k) :
    orientedBaseStabilizeIter k s b =
      realizationModelMap (stageMap orientedClassifyingStabilize k (k + s)
        (Nat.le_add_right k s)) b := by
  induction s with
  | zero =>
    have h : stageMap orientedClassifyingStabilize k (k + 0) (Nat.le_add_right k 0) = 𝟙 _ :=
      (Functor.ofSequence orientedClassifyingStabilize).map_id k
    rw [h]
    obtain ⟨r, rfl⟩ := Quot.mk_surjective b
    rfl
  | succ s ih =>
    have h : stageMap orientedClassifyingStabilize k (k + (s + 1)) (Nat.le_add_right k (s + 1)) =
        stageMap orientedClassifyingStabilize k (k + s) (Nat.le_add_right k s) ≫
          orientedClassifyingStabilize (k + s) := by
      unfold stageMap
      rw [show homOfLE (Nat.le_add_right k (s + 1)) =
        homOfLE (Nat.le_add_right k s) ≫ homOfLE (Nat.le_succ (k + s)) from rfl, Functor.map_comp,
        Functor.ofSequence_map_homOfLE_succ]
      rfl
    change orientedBaseStabilize (k + s) (orientedBaseStabilizeIter k s b) = _
    rw [ih, h]
    obtain ⟨r, rfl⟩ := Quot.mk_surjective b
    rfl

theorem specialOrientedFiber_eq (e : ℕ) :
    simplicialMonoidClassifyingSpace_map (specialOrientedFiber e) =
      specialOrientedClassifying e ≫ orientedOrthogonalToTopologicalBundleClassifying e := by
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro x
  rfl

theorem exists_finite_frame_class (d e q i : ℕ) (hq : q = (d + 1) + e) (hi : i ≤ d)
    (y : (freeSimplicialComplex (orientedOrthogonalBundleClassifyingSimplicialSet e)).homology i) :
    ∃ (A : (planeBorel hq d.succ_pos).Subcomplex) (_ : SSet.Finite (A : SSet.{0}))
      (w : (freeSimplicialComplex (A : SSet.{0})).homology i),
      freeHomologyMap (frameClassifyingMap hq d.succ_pos A) i w =
        freeHomologyMap (orientedOrthogonalToTopologicalBundleClassifying e) i y := by
  obtain ⟨y', hy'⟩ := surjective_specialOrientedClassifying e i y
  obtain ⟨v, hv⟩ := planeBorelBase_surjective hq d.succ_pos i (Nat.lt_succ_of_le hi) y'
  obtain ⟨z, rfl⟩ := chainClass_surjective (freeSimplicialComplex
    (planeBorel hq d.succ_pos)) i v
  obtain ⟨A, hA, zA, hzA⟩ := exists_finite_subcomplex_cycle _ i z
  refine ⟨A, hA, chainClass (freeSimplicialComplex (A : SSet.{0})) i zA, ?_⟩
  have h1 : freeHomologyMap A.ι i (chainClass (freeSimplicialComplex (A : SSet.{0})) i zA) =
      chainClass (freeSimplicialComplex (planeBorel hq d.succ_pos)) i z := by
    rw [← hzA]
    exact chainClass_natural (freeSimplicialComplexMap A.ι) i zA
  have h2 : freeHomologyMap (frameClassifyingMap hq d.succ_pos A) i
      (chainClass (freeSimplicialComplex (A : SSet.{0})) i zA) =
      freeHomologyMap (simplicialMonoidClassifyingSpace_map (specialOrientedFiber e)) i
        (freeHomologyMap (planeBorelBase hq d.succ_pos) i (freeHomologyMap A.ι i
          (chainClass (freeSimplicialComplex (A : SSet.{0})) i zA))) :=
    (freeHomologyMap_comp_apply A.ι (planeBorelBase hq d.succ_pos ≫
      simplicialMonoidClassifyingSpace_map (specialOrientedFiber e)) i _).trans
      (freeHomologyMap_comp_apply (planeBorelBase hq d.succ_pos)
        (simplicialMonoidClassifyingSpace_map (specialOrientedFiber e)) i _)
  rw [h2, h1, hv]
  refine (congrArg (fun φ => freeHomologyMap φ i y') (specialOrientedFiber_eq e)).trans ?_
  refine (freeHomologyMap_comp_apply (specialOrientedClassifying e)
    (orientedOrthogonalToTopologicalBundleClassifying e) i y').trans ?_
  rw [hy']

theorem exists_stable_plane_class (d k : ℕ) (M : Type) [TopologicalSpace M] (φ₀ : C(M, OrientedBase k))
    (i : ℕ) (hi : i ≤ d)
    (a : (freeSimplicialComplex (TopCat.toSSet.obj (TopCat.of M))).homology i) :
    ∃ s₀ : ℕ, ∀ s, s₀ ≤ s → ∀ (q : ℕ) (_ : q = (d + 1) + (k + s)) (hq' : q = (k + s) + (d + 1))
      (gB : C(OrientedPlane q (k + s), OrientedBase (k + s)))
      (h : TautologicalTotal q (k + s) ≃ₜ
        PullbackTotal (orientedUniversalTwist (k + s)).universalMicrobundle gB),
      (∀ z, (h z).1.1 = z.1.1) →
      (∀ P, (h ((tautologicalMicrobundle hq').sectionMap P)).1 =
        (P, (orientedUniversalTwist (k + s)).universalMicrobundle.sectionMap (gB P))) →
      (∀ (P : OrientedPlane q (k + s)) (t : RealFiber (k + s) → TautologicalTotal q (k + s)),
        IsFiberFrame (tautologicalMicrobundle hq') P t →
        (tautologicalOrientation hq').Positive P t →
        FiberPositive (gB P) (fun v => (h (t v)).1.2)) →
      ∃ a' : (freeSimplicialComplex
          (TopCat.toSSet.obj (TopCat.of (OrientedPlane q (k + s))))).homology i,
        freeHomologyMap (TopCat.toSSet.map (TopCat.ofHom gB)) i a' =
          freeHomologyMap (TopCat.toSSet.map
            (TopCat.ofHom ((orientedBaseStabilizeIter k s).comp φ₀))) i a := by
  obtain ⟨x0, hx0⟩ := surjective_freeHomologyMap_realizationModelNat
    (orientedBundleClassifyingSimplicialSet k) i
    (freeHomologyMap (TopCat.toSSet.map (TopCat.ofHom φ₀)) i a)
  obtain ⟨s₀, hs₀⟩ := exists_stable_orthogonal_homology_preimage k i x0
  refine ⟨s₀, fun s hs q hq hq' gB h hproj hsec hpos => ?_⟩
  obtain ⟨y, hy⟩ := hs₀ (k + s) (Nat.le_add_right k s) (le_trans hs (Nat.le_add_left s k))
  obtain ⟨A, hA, w, hw⟩ := exists_finite_frame_class d (k + s) q i hq hi y
  have hH := homotopic_frameBaseMap hq' hq d.succ_pos A gB h hproj hsec hpos
  let u := freeHomologyMap (realizationModelNat (A : SSet.{0})) i w
  refine ⟨freeHomologyMap (TopCat.toSSet.map (TopCat.ofHom (framePlaneMap hq d.succ_pos A))) i u,
    ?_⟩
  have hnat {S T : SSet.{0}} (f : S ⟶ T) (x : (freeSimplicialComplex S).homology i) :
      freeHomologyMap (TopCat.toSSet.map (TopCat.ofHom
          ⟨realizationModelMap f, realizationModelMap_continuous f⟩)) i
          (freeHomologyMap (realizationModelNat S) i x) =
        freeHomologyMap (realizationModelNat T) i (freeHomologyMap f i x) := by
    rw [← freeHomologyMap_comp_apply, realizationModelNat_naturality,
      freeHomologyMap_comp_apply]
  have h1 : freeHomologyMap (TopCat.toSSet.map (TopCat.ofHom gB)) i
      (freeHomologyMap (TopCat.toSSet.map (TopCat.ofHom (framePlaneMap hq d.succ_pos A))) i u) =
      freeHomologyMap (TopCat.toSSet.map (TopCat.ofHom (frameBaseMap hq d.succ_pos A))) i u := by
    rw [← freeHomologyMap_comp_apply, ← Functor.map_comp]
    exact freeHomologyMap_singular_homotopic
      (TopCat.ofHom (framePlaneMap hq d.succ_pos A) ≫ TopCat.ofHom gB)
      (TopCat.ofHom (frameBaseMap hq d.succ_pos A)) hH.symm i u
  rw [h1]
  have h2 : freeHomologyMap (TopCat.toSSet.map (TopCat.ofHom (frameBaseMap hq d.succ_pos A))) i u =
      freeHomologyMap (realizationModelNat (orientedBundleClassifyingSimplicialSet (k + s))) i
        (freeHomologyMap (frameClassifyingMap hq d.succ_pos A) i w) :=
    hnat (frameClassifyingMap hq d.succ_pos A) w
  rw [h2, hw, hy, ← hnat (stageMap orientedClassifyingStabilize k (k + s)
    (Nat.le_add_right k s)) x0, hx0, ← freeHomologyMap_comp_apply, ← Functor.map_comp]
  have h3 : TopCat.ofHom φ₀ ≫ TopCat.ofHom
      ⟨realizationModelMap (stageMap orientedClassifyingStabilize k (k + s)
        (Nat.le_add_right k s)), realizationModelMap_continuous _⟩ =
      TopCat.ofHom ((orientedBaseStabilizeIter k s).comp φ₀) := by
    refine TopCat.ext fun m => ?_
    exact (orientedBaseStabilizeIter_eq k s (φ₀ m)).symm
  rw [h3]

theorem exists_stable_plane_classifying (d k : ℕ) (M : Type) [TopologicalSpace M]
    (hfin : ∀ i, Module.Finite ℚ
      ((freeSimplicialComplex (TopCat.toSSet.obj (TopCat.of M))).homology i))
    (φ₀ : C(M, OrientedBase k)) :
    ∃ s₀ : ℕ, ∀ s, s₀ ≤ s → ∀ (q : ℕ) (_ : q = (d + 1) + (k + s)) (hq' : q = (k + s) + (d + 1))
      (gB : C(OrientedPlane q (k + s), OrientedBase (k + s)))
      (h : TautologicalTotal q (k + s) ≃ₜ
        PullbackTotal (orientedUniversalTwist (k + s)).universalMicrobundle gB),
      (∀ z, (h z).1.1 = z.1.1) →
      (∀ P, (h ((tautologicalMicrobundle hq').sectionMap P)).1 =
        (P, (orientedUniversalTwist (k + s)).universalMicrobundle.sectionMap (gB P))) →
      (∀ (P : OrientedPlane q (k + s)) (t : RealFiber (k + s) → TautologicalTotal q (k + s)),
        IsFiberFrame (tautologicalMicrobundle hq') P t →
        (tautologicalOrientation hq').Positive P t →
        FiberPositive (gB P) (fun v => (h (t v)).1.2)) →
      ∀ i ≤ d, ∀ a : (freeSimplicialComplex (TopCat.toSSet.obj (TopCat.of M))).homology i,
      ∃ a' : (freeSimplicialComplex
          (TopCat.toSSet.obj (TopCat.of (OrientedPlane q (k + s))))).homology i,
        freeHomologyMap (TopCat.toSSet.map (TopCat.ofHom gB)) i a' =
          freeHomologyMap (TopCat.toSSet.map
            (TopCat.ofHom ((orientedBaseStabilizeIter k s).comp φ₀))) i a := by
  have hgen (i : ℕ) := (Module.finite_def.mp (hfin i))
  choose G hG using hgen
  choose f hf using fun (p : Σ i : Fin (d + 1), {a // a ∈ G i.val}) =>
    exists_stable_plane_class d k M φ₀ p.1.val (Nat.lt_succ_iff.mp p.1.2) p.2.1
  refine ⟨Finset.univ.sup f, fun s hs q hq hq' gB h hproj hsec hpos i hi a => ?_⟩
  have ha : a ∈ Submodule.span ℚ (G i : Set _) := by
    rw [hG i]
    exact Submodule.mem_top
  induction ha using Submodule.span_induction with
  | mem x hx =>
    let p : Σ i : Fin (d + 1), {a // a ∈ G i.val} := ⟨⟨i, Nat.lt_succ_of_le hi⟩, ⟨x, hx⟩⟩
    exact hf p s ((Finset.le_sup (Finset.mem_univ p)).trans hs) q hq hq' gB h hproj hsec hpos
  | zero => exact ⟨0, by rw [map_zero, map_zero]⟩
  | add x y _ _ hx hy =>
    obtain ⟨x', hx'⟩ := hx
    obtain ⟨y', hy'⟩ := hy
    exact ⟨x' + y', by rw [map_add, map_add, hx', hy']⟩
  | smul c x _ hx =>
    obtain ⟨x', hx'⟩ := hx
    exact ⟨c • x', by rw [map_smul, map_smul, hx']⟩

end Novikov
