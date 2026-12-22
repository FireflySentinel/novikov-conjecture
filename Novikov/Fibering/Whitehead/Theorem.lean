module

public import Novikov.Fibering.Whitehead.Comparison
public import Novikov.Fibering.Whitehead.Fibre
public import Novikov.Fibering.Whitehead.Lifting
public import Novikov.Microbundle.Basic
public import Novikov.SerreClass.CubeSingular
public import Novikov.SerreClass.PropSix
public import OAI.Topology.HomologySphere.HomotopyEquivalence
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance

@[expose] public section

noncomputable section

open Set Function Topology ContinuousMap CategoryTheory HomologicalComplex
open scoped unitInterval Topology.Homotopy

namespace Novikov.Fibering.Whitehead

open Novikov.Serre Novikov.TopologicalMicrobundle OAI.Topology.SingularHomology
  OAI.Topology.HomotopyGroup OAI.Topology.HomologySphere

variable {X Y E : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace E]

abbrev PullbackCover (i : C(X, Y)) (p : C(E, Y)) := {z : X × E // i z.1 = p z.2}

def pullbackFst (i : C(X, Y)) (p : C(E, Y)) : C(PullbackCover i p, X) :=
  ⟨fun z => z.1.1, continuous_fst.comp continuous_subtype_val⟩

def pullbackSnd (i : C(X, Y)) (p : C(E, Y)) : C(PullbackCover i p, E) :=
  ⟨fun z => z.1.2, continuous_snd.comp continuous_subtype_val⟩

theorem isCoveringMap_pullbackFst (i : C(X, Y)) (p : C(E, Y)) (hp : IsCoveringMap p) :
    IsCoveringMap (pullbackFst i p) := by
  intro x
  obtain ⟨hI, U, hxU, hU, hpU, H, hH⟩ := hp (i x)
  have mem : ∀ w : pullbackFst i p ⁻¹' (i ⁻¹' U), w.1.1.2 ∈ p ⁻¹' U := fun w => by
    have h : i w.1.1.1 ∈ U := w.2
    rwa [w.1.2] at h
  have val : ∀ (a : U) (j : p ⁻¹' {i x}), p (H.symm (a, j)).1 = a.1 := fun a j => by
    rw [← hH, H.apply_symm_apply]
  let H' : pullbackFst i p ⁻¹' (i ⁻¹' U) ≃ₜ (i ⁻¹' U) × (p ⁻¹' {i x}) :=
    { toFun := fun w => (⟨w.1.1.1, w.2⟩, (H ⟨w.1.1.2, mem w⟩).2)
      invFun := fun u => ⟨⟨(u.1.1, (H.symm (⟨i u.1.1, u.1.2⟩, u.2)).1),
        (val ⟨i u.1.1, u.1.2⟩ u.2).symm⟩, u.1.2⟩
      left_inv := fun w => by
        refine Subtype.ext (Subtype.ext (Prod.ext rfl ?_))
        have e : (⟨i w.1.1.1, w.2⟩, (H ⟨w.1.1.2, mem w⟩).2) = H ⟨w.1.1.2, mem w⟩ :=
          Prod.ext (Subtype.ext ((w.1.2).trans (hH ⟨w.1.1.2, mem w⟩).symm)) rfl
        change (H.symm (⟨i w.1.1.1, w.2⟩, (H ⟨w.1.1.2, mem w⟩).2)).1 = w.1.1.2
        rw [e, H.symm_apply_apply]
      right_inv := fun u => by
        refine Prod.ext rfl ?_
        have e : (⟨(H.symm (⟨i u.1.1, u.1.2⟩, u.2)).1, (H.symm (⟨i u.1.1, u.1.2⟩, u.2)).2⟩ :
            p ⁻¹' U) = H.symm (⟨i u.1.1, u.1.2⟩, u.2) := rfl
        change (H ⟨(H.symm (⟨i u.1.1, u.1.2⟩, u.2)).1, _⟩).2 = u.2
        rw [e, H.apply_symm_apply]
      continuous_toFun := by
        have c : Continuous fun w : pullbackFst i p ⁻¹' (i ⁻¹' U) => w.1.1.1 :=
          continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)
        refine (c.subtype_mk _).prodMk (continuous_snd.comp (H.continuous.comp ?_))
        exact (continuous_snd.comp (continuous_subtype_val.comp
          continuous_subtype_val)).subtype_mk _
      continuous_invFun := by
        have c : Continuous fun u : (i ⁻¹' U) × (p ⁻¹' {i x}) => u.1.1 :=
          continuous_subtype_val.comp continuous_fst
        refine Continuous.subtype_mk (Continuous.subtype_mk (c.prodMk
          (continuous_subtype_val.comp (H.symm.continuous.comp ?_))) _) _
        exact ((i.continuous.comp c).subtype_mk _).prodMk continuous_snd }
  exact (show IsEvenlyCovered (pullbackFst i p) x (p ⁻¹' {i x}) from
    ⟨hI, i ⁻¹' U, hxU, hU.preimage i.continuous,
      (hU.preimage i.continuous).preimage (pullbackFst i p).continuous, H',
      fun _ => rfl⟩).to_isEvenlyCovered_preimage

theorem simplyConnectedSpace_pullbackCover (i : C(X, Y)) (p : C(E, Y)) (hp : IsCoveringMap p)
    [PathConnectedSpace X] [PathConnectedSpace Y] [SimplyConnectedSpace E]
    (hπ : ∀ x, Bijective (FundamentalGroup.map i x)) :
    SimplyConnectedSpace (PullbackCover i p) := by
  have joined : ∀ a b : PullbackCover i p, Joined a b := by
    intro a b
    let α := PathConnectedSpace.somePath a.1.1 b.1.1
    have s : (α.map i.continuous) 0 = p a.1.2 := (α.map i.continuous).source.trans a.2
    let A := hp.liftPath (α.map i.continuous).toContinuousMap a.1.2 s
    have pA : ∀ t, p (A t) = i (α t) := fun t =>
      congrFun (hp.liftPath_lifts (α.map i.continuous).toContinuousMap a.1.2 s) t
    have A1 : p (A 1) = i b.1.1 := (pA 1).trans (congrArg i α.target)
    let δ := PathConnectedSpace.somePath (A 1) b.1.2
    let loop : Path (i b.1.1) (i b.1.1) := (δ.map p.continuous).cast A1.symm b.2
    obtain ⟨β, hβ⟩ := (hπ b.1.1).2
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk loop))
    obtain ⟨β, rfl⟩ : ∃ β' : Path b.1.1 b.1.1,
        β = FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk β') := by
      obtain ⟨β', h⟩ := Quotient.exists_rep (FundamentalGroup.toPath β)
      exact ⟨β', (congrArg FundamentalGroup.fromPath h).symm⟩
    have hom : Path.Homotopic (β.map i.continuous) loop :=
      Path.Homotopic.Quotient.eq.mp (congrArg FundamentalGroup.toPath hβ)
    have sB : (β.map i.continuous) 0 = p (A 1) := (β.map i.continuous).source.trans A1.symm
    have sL : loop 0 = p (A 1) := loop.source.trans A1.symm
    let B := hp.liftPath (β.map i.continuous).toContinuousMap (A 1) sB
    have pB : ∀ t, p (B t) = i (β t) := fun t =>
      congrFun (hp.liftPath_lifts (β.map i.continuous).toContinuousMap (A 1) sB) t
    have δlift : δ.toContinuousMap = hp.liftPath loop.toContinuousMap (A 1) sL :=
      (hp.eq_liftPath_iff' sL).mpr ⟨funext fun _ => rfl, δ.source⟩
    have B1 : B 1 = b.1.2 := by
      have h := hp.liftPath_apply_one_eq_of_homotopicRel
        (show (β.map i.continuous).toContinuousMap.HomotopicRel loop.toContinuousMap {0, 1}
          from hom) (A 1) sB sL
      refine h.trans ?_
      rw [← δlift]
      exact δ.target
    let PA : Path a ⟨(b.1.1, A 1), A1.symm⟩ :=
      { toFun := fun t => ⟨(α t, A t), (pA t).symm⟩
        continuous_toFun := (α.continuous.prodMk A.continuous).subtype_mk _
        source' := Subtype.ext (Prod.ext α.source (hp.liftPath_zero _ _ s))
        target' := Subtype.ext (Prod.ext α.target rfl) }
    let PB : Path (⟨(b.1.1, A 1), A1.symm⟩ : PullbackCover i p) b :=
      { toFun := fun t => ⟨(β t, B t), (pB t).symm⟩
        continuous_toFun := (β.continuous.prodMk B.continuous).subtype_mk _
        source' := Subtype.ext (Prod.ext β.source (hp.liftPath_zero _ _ sB))
        target' := Subtype.ext (Prod.ext β.target B1) }
    exact ⟨PA.trans PB⟩
  have : Nonempty (PullbackCover i p) := by
    obtain ⟨x⟩ := (inferInstance : Nonempty X)
    obtain ⟨e⟩ := (inferInstance : Nonempty E)
    let γ := PathConnectedSpace.somePath (p e) (i x)
    have s : γ 0 = p e := γ.source
    have h : p (hp.liftPath γ.toContinuousMap e s 1) = i x :=
      (congrFun (hp.liftPath_lifts γ.toContinuousMap e s) 1).trans γ.target
    exact ⟨⟨(x, _), h.symm⟩⟩
  have : PathConnectedSpace (PullbackCover i p) := ⟨this, joined⟩
  refine simply_connected_iff_loops_nullhomotopic.mpr ⟨this, fun z γ => ?_⟩
  let α : Path z.1.1 z.1.1 := γ.map (pullbackFst i p).continuous
  let αt : Path z.1.2 z.1.2 := γ.map (pullbackSnd i p).continuous
  have hover : α.map i.continuous = (αt.map p.continuous).cast z.2 z.2 :=
    Path.ext (funext fun t => (γ t).2)
  have n1 : Path.Homotopic αt (Path.refl z.1.2) := SimplyConnectedSpace.paths_homotopic _ _
  have n2 : Path.Homotopic (α.map i.continuous) (Path.refl (i z.1.1)) := by
    have h := Path.Homotopic.pathCast (n1.map p) z.2 z.2
    have e : ((Path.refl z.1.2).map p.continuous).cast z.2 z.2 = Path.refl (i z.1.1) :=
      Path.ext (funext fun _ => z.2.symm)
    rw [hover, ← e]
    exact h
  have n3 : Path.Homotopic α (Path.refl z.1.1) := by
    have h : FundamentalGroup.map i z.1.1
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk α)) =
        FundamentalGroup.map i z.1.1
          (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (Path.refl z.1.1))) :=
      congrArg FundamentalGroup.fromPath (Path.Homotopic.Quotient.eq.mpr n2)
    exact Path.Homotopic.Quotient.eq.mp (congrArg FundamentalGroup.toPath ((hπ z.1.1).1 h))
  obtain ⟨H⟩ := n3
  let h : C(I × I, Y) := i.comp H.toHomotopy.toContinuousMap
  have h0 : ∀ t, h (0, t) = p (αt t) := fun t =>
    (congrArg i (H.apply_zero t)).trans (γ t).2
  let K := hp.liftHomotopy h αt.toContinuousMap h0
  have pK : ∀ q, p (K q) = i (H q) := fun q =>
    congrFun (hp.liftHomotopy_lifts h αt.toContinuousMap h0) q
  have K0 : ∀ t, K (0, t) = αt t := fun t => hp.liftHomotopy_zero h αt.toContinuousMap h0 t
  have side : ∀ (u : I), (∀ s, H (s, u) = z.1.1) → αt u = z.1.2 → ∀ s, K (s, u) = z.1.2 := by
    intro u hu hαu s
    have c : (fun s => K (s, u)) = fun _ => z.1.2 :=
      hp.eq_of_comp_eq (K.continuous.comp (continuous_id.prodMk continuous_const))
        continuous_const (funext fun s => (pK (s, u)).trans ((congrArg i (hu s)).trans z.2)) 0
        ((K0 u).trans hαu)
    exact congrFun c s
  have Ks : ∀ s, K (s, 0) = z.1.2 := side 0 (fun s => H.source s) αt.source
  have Kt : ∀ s, K (s, 1) = z.1.2 := side 1 (fun s => H.target s) αt.target
  have K1 : ∀ t, K (1, t) = z.1.2 := by
    have c : (fun t => K (1, t)) = fun _ => z.1.2 :=
      hp.eq_of_comp_eq (K.continuous.comp (continuous_const.prodMk continuous_id))
        continuous_const (funext fun t => (pK (1, t)).trans
          ((congrArg i (H.apply_one t)).trans z.2)) 0 (Ks 1)
    exact congrFun c
  refine ⟨{ toFun := fun q => ⟨(H q, K q), (pK q).symm⟩
            continuous_toFun := (H.continuous.prodMk K.continuous).subtype_mk _
            map_zero_left := fun t => Subtype.ext (Prod.ext (H.apply_zero t) (K0 t))
            map_one_left := fun t => Subtype.ext (Prod.ext (H.apply_one t) (K1 t))
            prop' := fun s t ht => ?_ }⟩
  rcases ht with rfl | ht
  · refine Subtype.ext (Prod.ext ((H.source s).trans ?_) ((Ks s).trans ?_))
    · exact (congrArg (fun w : PullbackCover i p => w.1.1) γ.source).symm
    · exact (congrArg (fun w : PullbackCover i p => w.1.2) γ.source).symm
  · obtain rfl : t = 1 := ht
    refine Subtype.ext (Prod.ext ((H.target s).trans ?_) ((Kt s).trans ?_))
    · exact (congrArg (fun w : PullbackCover i p => w.1.1) γ.target).symm
    · exact (congrArg (fun w : PullbackCover i p => w.1.2) γ.target).symm

abbrev IsHomologyIso {A B : Type} [TopologicalSpace A] [TopologicalSpace B] (f : C(A, B)) : Prop :=
  ∀ n, IsIso (homologyMap ((singularFunctor ℤ).map (TopCat.ofHom f)) n)

theorem isHomologyIso_of_inverse {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    (f : C(A, B)) (r : C(B, A)) (h1 : (r.comp f).Homotopic (ContinuousMap.id A))
    (h2 : (f.comp r).Homotopic (ContinuousMap.id B)) : IsHomologyIso f := by
  intro n
  have key : ∀ {C : Type} [TopologicalSpace C] (g : C(C, C)), g.Homotopic (ContinuousMap.id C) →
      homologyMap ((singularFunctor ℤ).map (TopCat.ofHom g)) n = 𝟙 _ := by
    intro C _ g hg
    obtain ⟨H⟩ := hg
    have G : TopCat.Homotopy (TopCat.ofHom g) (𝟙 (TopCat.of C)) := H
    have e := TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor G
      (coefficientModule.{0} ℤ) n
    change homologyMap ((singularFunctor ℤ).map (TopCat.ofHom g)) n =
      homologyMap ((singularFunctor ℤ).map (𝟙 (TopCat.of C))) n at e
    rw [e, (singularFunctor ℤ).map_id, homologyMap_id]
  refine ⟨homologyMap ((singularFunctor ℤ).map (TopCat.ofHom r)) n, ?_, ?_⟩
  · rw [← homologyMap_comp, ← (singularFunctor ℤ).map_comp]
    exact key (r.comp f) h1
  · rw [← homologyMap_comp, ← (singularFunctor ℤ).map_comp]
    exact key (f.comp r) h2

theorem exists_boundary_of_injective_homology.{w} {A B : Type w} [TopologicalSpace A]
    [TopologicalSpace B] (f : C(A, B)) (n : ℕ)
    (hf : Injective (homologyMap ((singularFunctor ℤ).map (TopCat.ofHom f)) (n + 1))) :
    ∀ z : NChains ℤ A (n + 1), Serre.boundary ℤ A n z = 0 → pushChains f (n + 1) z = 0 →
      ∃ c, Serre.boundary ℤ A (n + 1) c = z := by
  let K := (cubeFunctor ℤ).obj (TopCat.of A)
  let L := (cubeFunctor ℤ).obj (TopCat.of B)
  let φ : K ⟶ L := (cubeFunctor ℤ).map (TopCat.ofHom f)
  have e : homologyMap φ (n + 1) = (cubeHomologyIso ℤ (TopCat.of A) (n + 1)).hom ≫
      homologyMap ((singularFunctor ℤ).map (TopCat.ofHom f)) (n + 1) ≫
        (cubeHomologyIso ℤ (TopCat.of B) (n + 1)).inv := by
    rw [← Category.assoc, ← cubeHomologyIso_natural, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  have inj : Injective (homologyMap φ (n + 1)) := by
    rw [e]
    intro a b h
    exact (cubeHomologyIso ℤ (TopCat.of A) (n + 1)).toLinearEquiv.injective
      (hf ((cubeHomologyIso ℤ (TopCat.of B) (n + 1)).symm.toLinearEquiv.injective h))
  have nat : ∀ Z : K.cycles (n + 1), homologyMap φ (n + 1) (K.homologyπ (n + 1) Z) =
      L.homologyπ (n + 1) (cyclesMap φ (n + 1) Z) := fun Z =>
    ConcreteCategory.congr_hom (homologyπ_naturality φ (n + 1)) Z
  have inc : ∀ Z : K.cycles (n + 1), L.iCycles (n + 1) (cyclesMap φ (n + 1) Z) =
      pushChains f (n + 1) (K.iCycles (n + 1) Z) := fun Z =>
    ConcreteCategory.congr_hom (cyclesMap_i φ (n + 1)) Z
  have dK : ∀ (m : ℕ) (x : NChains ℤ A (m + 1)), K.d (m + 1) m x = Serre.boundary ℤ A m x :=
    fun m x => cubeFunctor_d (TopCat.of A) m x
  intro z hz pz
  let Z := K.cyclesMk (i := n + 1) z n (ChainComplex.next_nat_succ n) ((dK n z).trans hz)
  have iZ : K.iCycles (n + 1) Z = z :=
    K.i_cyclesMk z n (ChainComplex.next_nat_succ n) ((dK n z).trans hz)
  have zero : cyclesMap φ (n + 1) Z = 0 := by
    refine (ModuleCat.mono_iff_injective (L.iCycles (n + 1))).mp inferInstance ?_
    rw [inc, iZ, map_zero]
    exact pz
  have h : K.homologyπ (n + 1) Z = 0 := by
    refine inj ?_
    rw [nat, zero, map_zero, map_zero]
  obtain ⟨w, hw⟩ := (Novikov.Serre.homologyπ_eq_zero_iff K (n + 1) Z).mp h
  exact ⟨w, (dK (n + 1) w).symm.trans (hw.trans iZ)⟩

theorem exists_cycle_of_surjective_homology.{w} {A B : Type w} [TopologicalSpace A]
    [TopologicalSpace B] (f : C(A, B)) (n : ℕ)
    (hf : Surjective (homologyMap ((singularFunctor ℤ).map (TopCat.ofHom f)) (n + 1))) :
    ∀ w : NChains ℤ B (n + 1), Serre.boundary ℤ B n w = 0 →
      ∃ z b, Serre.boundary ℤ A n z = 0 ∧
        Serre.boundary ℤ B (n + 1) b = w - pushChains f (n + 1) z := by
  let K := (cubeFunctor ℤ).obj (TopCat.of A)
  let L := (cubeFunctor ℤ).obj (TopCat.of B)
  let φ : K ⟶ L := (cubeFunctor ℤ).map (TopCat.ofHom f)
  have e : homologyMap φ (n + 1) = (cubeHomologyIso ℤ (TopCat.of A) (n + 1)).hom ≫
      homologyMap ((singularFunctor ℤ).map (TopCat.ofHom f)) (n + 1) ≫
        (cubeHomologyIso ℤ (TopCat.of B) (n + 1)).inv := by
    rw [← Category.assoc, ← cubeHomologyIso_natural, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  have surj : Surjective (homologyMap φ (n + 1)) := by
    rw [e]
    exact (cubeHomologyIso ℤ (TopCat.of B) (n + 1)).symm.toLinearEquiv.surjective.comp
      (hf.comp (cubeHomologyIso ℤ (TopCat.of A) (n + 1)).toLinearEquiv.surjective)
  have πs : Surjective (K.homologyπ (n + 1)) :=
    (ModuleCat.epi_iff_surjective _).mp inferInstance
  have nat : ∀ Z : K.cycles (n + 1), homologyMap φ (n + 1) (K.homologyπ (n + 1) Z) =
      L.homologyπ (n + 1) (cyclesMap φ (n + 1) Z) := fun Z =>
    ConcreteCategory.congr_hom (homologyπ_naturality φ (n + 1)) Z
  have inc : ∀ Z : K.cycles (n + 1), L.iCycles (n + 1) (cyclesMap φ (n + 1) Z) =
      pushChains f (n + 1) (K.iCycles (n + 1) Z) := fun Z =>
    ConcreteCategory.congr_hom (cyclesMap_i φ (n + 1)) Z
  have dK : ∀ (m : ℕ) (x : NChains ℤ A (m + 1)), K.d (m + 1) m x = Serre.boundary ℤ A m x :=
    fun m x => cubeFunctor_d (TopCat.of A) m x
  have dL : ∀ (m : ℕ) (x : NChains ℤ B (m + 1)), L.d (m + 1) m x = Serre.boundary ℤ B m x :=
    fun m x => cubeFunctor_d (TopCat.of B) m x
  intro w hw
  let W := L.cyclesMk (i := n + 1) w n (ChainComplex.next_nat_succ n) ((dL n w).trans hw)
  have iW : L.iCycles (n + 1) W = w :=
    L.i_cyclesMk w n (ChainComplex.next_nat_succ n) ((dL n w).trans hw)
  obtain ⟨a, ha⟩ := surj (L.homologyπ (n + 1) W)
  obtain ⟨Z, rfl⟩ := πs a
  have h : L.homologyπ (n + 1) (W - cyclesMap φ (n + 1) Z) = 0 := by
    rw [map_sub, ← nat, ha, sub_self]
  obtain ⟨b, hb⟩ := (Novikov.Serre.homologyπ_eq_zero_iff L (n + 1) _).mp h
  refine ⟨K.iCycles (n + 1) Z, b, (dK n _).symm.trans
    (ConcreteCategory.congr_hom (K.iCycles_d (n + 1) n) Z), ?_⟩
  refine (dL (n + 1) b).symm.trans (hb.trans ?_)
  rw [map_sub, iW, inc]
  rfl

theorem subsingleton_pi_one_of_simplyConnected (A : Type*) [TopologicalSpace A]
    [SimplyConnectedSpace A] (a : A) : Subsingleton (π_ 1 A a) := by
  have : Subsingleton (FundamentalGroup A a) :=
    ⟨fun g h => congrArg FundamentalGroup.fromPath
      (Subsingleton.elim (FundamentalGroup.toPath g) (FundamentalGroup.toPath h))⟩
  exact (HomotopyGroup.pi1EquivFundamentalGroup (X := A) (x := a)).subsingleton

theorem boundary_isFaceUnion (m : ℕ) :
    SimplexFace.IsFaceUnion (SimplexBoundary.boundary m) := by
  intro x hx
  obtain ⟨j, hj⟩ := hx
  cases m with
  | zero =>
    have h : (∑ k, x.1 k) = 1 := x.2.2
    rw [Fin.sum_univ_one] at h
    rw [Fin.fin_one_eq_zero j] at hj
    exact absurd (hj.symm.trans h) zero_ne_one
  | succ m =>
    have e : SimplexFace.inclusion (Fin.succAboveOrderEmb j) = facet j := rfl
    refine ⟨m, Fin.succAboveOrderEmb j, ?_, ?_⟩
    · rw [e]
      exact (SimplexBoundary.mem_range_facet x j).mpr hj
    · rintro _ ⟨y, rfl⟩
      exact SimplexBoundary.facet_mem_boundary j y

theorem homotopic_const_of_cover (f : C(X, E)) [SimplyConnectedSpace X] [SimplyConnectedSpace E]
    (hf : IsHomologyIso f) (x₀ : MappingPathSpace f) (m : ℕ)
    (v : C(SimplexBoundary.boundary m, Fibre (pathEnd f) x₀)) :
    ∃ z, v.Homotopic (ContinuousMap.const _ z) := by
  have total : ContinuousMap.HomotopyEquiv (MappingPathSpace f) X :=
    { toFun := pathRetraction f
      invFun := pathSection f
      left_inv := ⟨pathShrink f⟩
      right_inv := by
        rw [pathRetraction_comp_pathSection] }
  have : SimplyConnectedSpace (MappingPathSpace f) := total.simplyConnectedSpace
  have := subsingleton_pi_one_of_simplyConnected (MappingPathSpace f) x₀
  have := subsingleton_pi_one_of_simplyConnected E (pathEnd f x₀)
  have hp := isSerreFibration_pathEnd f
  have : PathConnectedSpace (Fibre (pathEnd f) x₀) := pathConnectedSpace_fibre hp
  have hpath : ∀ e, pathEnd f e = pathEnd f x₀ →
      ∃ γ : Path e x₀, ∀ t, pathEnd f (γ t) = pathEnd f x₀ := by
    intro e he
    let γ := PathConnectedSpace.somePath (⟨e, he⟩ : Fibre (pathEnd f) x₀) (fibreBase _ x₀)
    exact ⟨γ.map continuous_subtype_val, fun t => (γ t).2⟩
  have sec : IsHomologyIso (pathSection f) :=
    isHomologyIso_of_inverse (pathSection f) (pathRetraction f)
      (by rw [pathRetraction_comp_pathSection]) ⟨pathShrink f⟩
  have hom : IsHomologyIso (pathEnd f) := by
    intro n
    have h1 := sec n
    have h2 := hf n
    have e : homologyMap ((singularFunctor ℤ).map (TopCat.ofHom f)) n =
        homologyMap ((singularFunctor ℤ).map (TopCat.ofHom (pathSection f))) n ≫
          homologyMap ((singularFunctor ℤ).map (TopCat.ofHom (pathEnd f))) n := by
      rw [← homologyMap_comp, ← (singularFunctor ℤ).map_comp]
      rfl
    rw [e] at h2
    exact IsIso.of_isIso_comp_left
      (homologyMap ((singularFunctor ℤ).map (TopCat.ofHom (pathSection f))) n) _
  have acy : ∀ N, FibreAcyclicity ℤ (pathEnd f) x₀ N := fun N =>
    fibreAcyclicity_of_homology hp hpath N
      (fun n _ => exists_boundary_of_injective_homology (pathEnd f) n
        ((ConcreteCategory.isIso_iff_bijective _).mp (hom (n + 1))).1)
      (fun n _ => exists_cycle_of_surjective_homology (pathEnd f) (n + 1)
        ((ConcreteCategory.isIso_iff_bijective _).mp (hom (n + 1 + 1))).2)
  have cyc := fun n (z : NChains ℤ (Fibre (pathEnd f) x₀) (n + 1)) hz =>
    exists_boundary_of_fibreAcyclicity n (acy (n + 1)) z hz
  have comm : ∀ a b : FundamentalGroup (Fibre (pathEnd f) x₀) (fibreBase _ x₀), a * b = b * a := by
    intro a b
    let μ := HomotopyGroup.pi1MulEquivFundamentalGroup (X := Fibre (pathEnd f) x₀)
      (x := fibreBase (pathEnd f) x₀)
    refine μ.symm.injective ?_
    rw [map_mul, map_mul]
    exact fibre_mul_comm hp _ _
  have : SimplyConnectedSpace (Fibre (pathEnd f) x₀) :=
    simplyConnectedSpace_of_firstHomology (fibreBase _ x₀) comm (cyc 0)
  exact ⟨fibreBase _ x₀, homotopic_const_of_faceUnion
    (subsingleton_homology_of_cubical cyc) (boundary_isFaceUnion m) v _⟩

theorem exists_faceUnion_domination [CompactSpace Y] [Nonempty Y]
    (hY : IsEuclideanNeighborhoodRetract Y) :
    ∃ (n : ℕ) (B : Set (Simplex n)), SimplexFace.IsFaceUnion B ∧
      ∃ (α : C(Y, B)) (β : C(B, Y)), (β.comp α).Homotopic (ContinuousMap.id Y) := by
  obtain ⟨N, V, hV, j, r, hr⟩ := hY
  let J : C(Y, Fin N → ℝ) := ⟨fun y => (j y).1, continuous_subtype_val.comp j.continuous⟩
  have sub : range J ⊆ V := by
    rintro _ ⟨y, rfl⟩
    exact (j y).2
  obtain ⟨n, B, hB, f, g, ⟨H⟩⟩ := NerveApproximation.factors_up_to_homotopy hV
    (isCompact_range J.continuous) (range_nonempty J) sub
  let J' : C(Y, range J) := ⟨fun y => ⟨J y, mem_range_self y⟩, J.continuous.subtype_mk _⟩
  refine ⟨n, B, hB, f.comp J', r.comp g, ?_⟩
  have h := ((ContinuousMap.Homotopic.refl r).comp
    (ContinuousMap.Homotopic.comp ⟨H⟩ (ContinuousMap.Homotopic.refl J'))).symm
  have e : r.comp ((ContinuousMap.inclusion sub).comp J') = ContinuousMap.id Y :=
    ContinuousMap.ext fun y => hr y
  rw [e] at h
  exact h

theorem exists_nullhomotopy_pathFibre (i : C(X, Y)) (p : C(E, Y)) (hp : IsCoveringMap p)
    [SimplyConnectedSpace E] [SimplyConnectedSpace (PullbackCover i p)] [PathConnectedSpace Y]
    (hom : IsHomologyIso (pullbackSnd i p)) (y : Y) (m : ℕ)
    (v : C(SimplexBoundary.boundary m, PathFibre i y)) :
    ∃ z, v.Homotopic (ContinuousMap.const _ z) := by
  obtain ⟨e, he⟩ : ∃ e, p e = y := by
    obtain ⟨e₀⟩ := (inferInstance : Nonempty E)
    let γ := PathConnectedSpace.somePath (p e₀) y
    have s : γ 0 = p e₀ := γ.source
    exact ⟨hp.liftPath γ.toContinuousMap e₀ s 1,
      (congrFun (hp.liftPath_lifts γ.toContinuousMap e₀ s) 1).trans γ.target⟩
  obtain ⟨z₀⟩ := (inferInstance : Nonempty (PullbackCover i p))
  let δ := PathConnectedSpace.somePath (pullbackSnd i p z₀) e
  let w₀ : MappingPathSpace (pullbackSnd i p) := ⟨(z₀, δ.toContinuousMap), δ.source⟩
  have w₀e : pathEnd (pullbackSnd i p) w₀ = e := δ.target
  let H : C(I × PathFibre i y, Y) :=
    ⟨fun q => q.2.1.1.2 (unitInterval.symm q.1), continuous_eval.comp
      (((continuous_snd.comp (continuous_subtype_val.comp
        (continuous_subtype_val.comp continuous_snd)))).prodMk
        (unitInterval.continuous_symm.comp continuous_fst))⟩
  have H0 : ∀ w, H (0, w) = p (ContinuousMap.const (PathFibre i y) e w) := fun w => by
    change w.1.1.2 (unitInterval.symm 0) = p e
    rw [unitInterval.symm_zero, he]
    exact w.2
  let Γ := hp.liftHomotopy H (ContinuousMap.const _ e) H0
  have pΓ : ∀ q, p (Γ q) = H q := fun q =>
    congrFun (hp.liftHomotopy_lifts H (ContinuousMap.const _ e) H0) q
  have Γ0 : ∀ w, Γ (0, w) = e := fun w => hp.liftHomotopy_zero H _ H0 w
  have hover : ∀ (w : PathFibre i y) (t : I), p (Γ (unitInterval.symm t, w)) = w.1.1.2 t := by
    intro w t
    rw [pΓ]
    change w.1.1.2 (unitInterval.symm (unitInterval.symm t)) = _
    rw [unitInterval.symm_symm]
  have start : ∀ w : PathFibre i y, i w.1.1.1 = p (Γ (1, w)) := by
    intro w
    have h := hover w 0
    rw [unitInterval.symm_zero] at h
    rw [h]
    exact w.1.2.symm
  let z : PathFibre i y → PullbackCover i p := fun w => ⟨(w.1.1.1, Γ (1, w)), start w⟩
  have zc : Continuous z := by
    refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
    · exact continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)
    · exact Γ.continuous.comp (continuous_const.prodMk continuous_id)
  let lifted : PathFibre i y → C(I, E) := fun w =>
    Γ.curry.comp ⟨unitInterval.symm, unitInterval.continuous_symm⟩ |> fun G =>
      ⟨fun t => G t w, (continuous_eval_const w).comp G.continuous⟩
  have liftedc : Continuous lifted := by
    refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    exact Γ.continuous.comp ((unitInterval.continuous_symm.comp continuous_snd).prodMk
      continuous_fst)
  have s0 : ∀ w, lifted w 0 = pullbackSnd i p (z w) := fun w => by
    change Γ (unitInterval.symm 0, w) = Γ (1, w)
    rw [unitInterval.symm_zero]
  have s1 : ∀ w, pathEnd (pullbackSnd i p) ⟨(z w, lifted w), s0 w⟩ =
      pathEnd (pullbackSnd i p) w₀ := fun w => by
    rw [w₀e]
    change Γ (unitInterval.symm 1, w) = e
    rw [unitInterval.symm_one, Γ0]
  let Λ : C(PathFibre i y, Fibre (pathEnd (pullbackSnd i p)) w₀) :=
    ⟨fun w => ⟨⟨(z w, lifted w), s0 w⟩, s1 w⟩,
      ((zc.prodMk liftedc).subtype_mk _).subtype_mk _⟩
  have down : ∀ u : Fibre (pathEnd (pullbackSnd i p)) w₀,
      (p.comp u.1.1.2) 0 = i u.1.1.1.1.1 ∧ (p.comp u.1.1.2) 1 = y := by
    intro u
    refine ⟨?_, ?_⟩
    · change p (u.1.1.2 0) = _
      rw [u.1.2]
      exact u.1.1.1.2.symm
    · change p (pathEnd (pullbackSnd i p) u.1) = y
      rw [u.2, w₀e, he]
  let Back : C(Fibre (pathEnd (pullbackSnd i p)) w₀, PathFibre i y) :=
    ⟨fun u => ⟨⟨(u.1.1.1.1.1, p.comp u.1.1.2), (down u).1⟩, (down u).2⟩, by
      have c : Continuous fun u : Fibre (pathEnd (pullbackSnd i p)) w₀ => u.1.1 :=
        continuous_subtype_val.comp continuous_subtype_val
      refine Continuous.subtype_mk (Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _) _
      · exact continuous_fst.comp (continuous_subtype_val.comp (continuous_fst.comp c))
      · exact (ContinuousMap.continuous_postcomp p).comp (continuous_snd.comp c)⟩
  have retr : Back.comp Λ = ContinuousMap.id _ := by
    refine ContinuousMap.ext fun w => Subtype.ext (Subtype.ext (Prod.ext rfl ?_))
    exact ContinuousMap.ext fun t => hover w t
  obtain ⟨u, hu⟩ := homotopic_const_of_cover (pullbackSnd i p) hom w₀ m (Λ.comp v)
  refine ⟨Back u, ?_⟩
  have h := (ContinuousMap.Homotopic.refl Back).comp hu
  have e1 : Back.comp (Λ.comp v) = v := by
    rw [← ContinuousMap.comp_assoc, retr, ContinuousMap.id_comp]
  rw [e1] at h
  exact h

theorem exists_rightHomotopyInverse (i : C(X, Y)) (p : C(E, Y)) (hp : IsCoveringMap p)
    [SimplyConnectedSpace E] [SimplyConnectedSpace (PullbackCover i p)] [PathConnectedSpace Y]
    [CompactSpace Y] (hY : IsEuclideanNeighborhoodRetract Y)
    (hom : IsHomologyIso (pullbackSnd i p)) :
    ∃ g : C(Y, X), (i.comp g).Homotopic (ContinuousMap.id Y) := by
  have null := exists_nullhomotopy_pathFibre i p hp hom
  obtain ⟨n, B, hB, α, β, h⟩ := exists_faceUnion_domination hY
  obtain ⟨a, ha⟩ := exists_lift_faceUnion i null hB β
  refine ⟨a.comp α, ?_⟩
  exact (ha.comp (ContinuousMap.Homotopic.refl α)).trans h

theorem exists_homotopyEquiv_of_rightInverse (i : C(X, Y)) (p : C(E, Y)) (hp : IsCoveringMap p)
    [SimplyConnectedSpace E] [SimplyConnectedSpace (PullbackCover i p)] [PathConnectedSpace X]
    [PathConnectedSpace Y] [CompactSpace X]
    (hX : IsEuclideanNeighborhoodRetract X) (g : C(Y, X))
    (hg : (i.comp g).Homotopic (ContinuousMap.id Y))
    (hom : IsHomologyIso (pullbackSnd i p)) :
    ∃ h : ContinuousMap.HomotopyEquiv X Y, ⇑h.toFun = i := by
  obtain ⟨H⟩ := hg
  let H₁ : C(I × E, Y) := ⟨fun q => H (unitInterval.symm q.1, p q.2), H.continuous.comp
    ((unitInterval.continuous_symm.comp continuous_fst).prodMk (p.continuous.comp continuous_snd))⟩
  have H₁0 : ∀ e, H₁ (0, e) = p (ContinuousMap.id E e) := fun e => by
    change H (unitInterval.symm 0, p e) = p e
    rw [unitInterval.symm_zero, H.apply_one]
    rfl
  let Γ := hp.liftHomotopy H₁ (ContinuousMap.id E) H₁0
  have pΓ : ∀ q, p (Γ q) = H₁ q := fun q =>
    congrFun (hp.liftHomotopy_lifts H₁ (ContinuousMap.id E) H₁0) q
  have Γ0 : ∀ e, Γ (0, e) = e := fun e => hp.liftHomotopy_zero H₁ _ H₁0 e
  let τ : C(E, E) := Γ.comp ⟨fun e => (1, e), continuous_const.prodMk continuous_id⟩
  have τid : τ.Homotopic (ContinuousMap.id E) :=
    ContinuousMap.Homotopic.symm ⟨⟨Γ, Γ0, fun _ => rfl⟩⟩
  have pτ : ∀ e, p (τ e) = i (g (p e)) := fun e => by
    change p (Γ (1, e)) = _
    rw [pΓ]
    change H (unitInterval.symm 1, p e) = _
    rw [unitInterval.symm_one, H.apply_zero]
    rfl
  let q := pullbackFst i p
  have hq : IsCoveringMap q := isCoveringMap_pullbackFst i p hp
  let gt : C(E, PullbackCover i p) :=
    ⟨fun e => ⟨(g (p e), τ e), (pτ e).symm⟩,
      ((g.continuous.comp p.continuous).prodMk τ.continuous).subtype_mk _⟩
  let H₂ : C(I × PullbackCover g q, Y) := ⟨fun z => H (z.1, z.2.1.1),
    H.continuous.comp (continuous_fst.prodMk (continuous_fst.comp
      (continuous_subtype_val.comp continuous_snd)))⟩
  let f₂ : C(PullbackCover g q, E) := (pullbackSnd i p).comp (pullbackSnd g q)
  have H₂0 : ∀ z, H₂ (0, z) = p (f₂ z) := fun z => by
    change H (0, z.1.1) = p z.1.2.1.2
    rw [H.apply_zero]
    change i (g z.1.1) = _
    rw [z.2]
    exact z.1.2.2
  let Δ := hp.liftHomotopy H₂ f₂ H₂0
  have pΔ : ∀ z, p (Δ z) = H₂ z := fun z => congrFun (hp.liftHomotopy_lifts H₂ f₂ H₂0) z
  have Δ0 : ∀ z, Δ (0, z) = f₂ z := fun z => hp.liftHomotopy_zero H₂ f₂ H₂0 z
  let Ψ : C(PullbackCover g q, E) :=
    Δ.comp ⟨fun z => (1, z), continuous_const.prodMk continuous_id⟩
  have pΨ : ∀ z, p (Ψ z) = z.1.1 := fun z => by
    change p (Δ (1, z)) = _
    rw [pΔ]
    exact H.apply_one _
  let Φ₀ : C(E, PullbackCover g q) :=
    ⟨fun e => ⟨(p e, gt e), rfl⟩, (p.continuous.prodMk gt.continuous).subtype_mk _⟩
  have left : ∀ e, Ψ (Φ₀ e) = e := by
    intro e
    have c : (fun t => Δ (t, Φ₀ e)) = fun t => Γ (unitInterval.symm t, e) := by
      refine hp.eq_of_comp_eq (Δ.continuous.comp (continuous_id.prodMk continuous_const))
        (Γ.continuous.comp (unitInterval.continuous_symm.prodMk continuous_const))
        (funext fun t => ?_) 0 ?_
      · change p (Δ (t, Φ₀ e)) = p (Γ (unitInterval.symm t, e))
        rw [pΔ, pΓ]
        change H (t, p e) = H (unitInterval.symm (unitInterval.symm t), p e)
        rw [unitInterval.symm_symm]
      · rw [Δ0, unitInterval.symm_zero]
        rfl
    have h := congrFun c 1
    rw [unitInterval.symm_one, Γ0] at h
    exact h
  have right : ∀ z, Φ₀ (Ψ z) = z := by
    intro z
    have c : (fun t => Γ (t, Ψ z)) = fun t => Δ (unitInterval.symm t, z) := by
      refine hp.eq_of_comp_eq (Γ.continuous.comp (continuous_id.prodMk continuous_const))
        (Δ.continuous.comp (unitInterval.continuous_symm.prodMk continuous_const))
        (funext fun t => ?_) 0 ?_
      · change p (Γ (t, Ψ z)) = p (Δ (unitInterval.symm t, z))
        rw [pΓ, pΔ]
        change H (unitInterval.symm t, p (Ψ z)) = H (unitInterval.symm t, z.1.1)
        rw [pΨ]
      · rw [Γ0, unitInterval.symm_zero]
        rfl
    have h : τ (Ψ z) = z.1.2.1.2 := by
      have h := congrFun c 1
      rw [unitInterval.symm_one, Δ0] at h
      exact h
    refine Subtype.ext (Prod.ext (pΨ z) (Subtype.ext (Prod.ext ?_ h)))
    change g (p (Ψ z)) = z.1.2.1.1
    rw [pΨ]
    exact z.2
  let Φ : E ≃ₜ PullbackCover g q :=
    { toFun := Φ₀
      invFun := Ψ
      left_inv := left
      right_inv := right
      continuous_toFun := Φ₀.continuous
      continuous_invFun := Ψ.continuous }
  have : SimplyConnectedSpace (PullbackCover g q) := Φ.symm.toHomotopyEquiv.simplyConnectedSpace
  have gtiso : IsHomologyIso gt := by
    intro n
    have h1 := hom n
    have e : homologyMap ((singularFunctor ℤ).map (TopCat.ofHom τ)) n =
        homologyMap ((singularFunctor ℤ).map (TopCat.ofHom gt)) n ≫
          homologyMap ((singularFunctor ℤ).map (TopCat.ofHom (pullbackSnd i p))) n := by
      rw [← homologyMap_comp, ← (singularFunctor ℤ).map_comp]
      rfl
    have h2 : IsIso (homologyMap ((singularFunctor ℤ).map (TopCat.ofHom τ)) n) := by
      obtain ⟨K⟩ := τid
      exact isHomologyIso_of_inverse τ (ContinuousMap.id E)
        (by rw [ContinuousMap.id_comp]; exact ⟨K⟩) (by rw [ContinuousMap.comp_id]; exact ⟨K⟩) n
    rw [e] at h2
    exact IsIso.of_isIso_comp_right _
      (homologyMap ((singularFunctor ℤ).map (TopCat.ofHom (pullbackSnd i p))) n)
  have hom' : IsHomologyIso (pullbackSnd g q) := by
    intro n
    have h1 := gtiso n
    have h2 : IsHomologyIso (Φ.symm : C(PullbackCover g q, E)) := by
      refine isHomologyIso_of_inverse _ (Φ : C(E, PullbackCover g q)) ?_ ?_
      · rw [show (Φ : C(E, PullbackCover g q)).comp (Φ.symm : C(PullbackCover g q, E)) =
          ContinuousMap.id _ from ContinuousMap.ext Φ.apply_symm_apply]
      · rw [show (Φ.symm : C(PullbackCover g q, E)).comp (Φ : C(E, PullbackCover g q)) =
          ContinuousMap.id _ from ContinuousMap.ext Φ.symm_apply_apply]
    have h3 := h2 n
    have e : (pullbackSnd g q) = gt.comp (Φ.symm : C(PullbackCover g q, E)) := by
      refine ContinuousMap.ext fun z => ?_
      exact (congrArg (fun w : PullbackCover g q => w.1.2) (Φ.apply_symm_apply z)).symm
    rw [e, TopCat.ofHom_comp, (singularFunctor ℤ).map_comp, homologyMap_comp]
    infer_instance
  obtain ⟨g', hg'⟩ := exists_rightHomotopyInverse g q hq hX hom'
  have ig' : i.Homotopic g' := by
    have a : (i.comp (g.comp g')).Homotopic i := by
      have := (ContinuousMap.Homotopic.refl i).comp hg'
      rwa [ContinuousMap.comp_id] at this
    have b : (i.comp (g.comp g')).Homotopic g' := by
      have := ContinuousMap.Homotopic.comp ⟨H⟩ (ContinuousMap.Homotopic.refl g')
      rwa [ContinuousMap.id_comp, ContinuousMap.comp_assoc] at this
    exact a.symm.trans b
  have gi : (g.comp i).Homotopic (ContinuousMap.id X) :=
    ((ContinuousMap.Homotopic.refl g).comp ig').trans hg'
  exact ⟨⟨i, g, gi, ⟨H⟩⟩, rfl⟩

theorem exists_homotopyEquiv_of_cover (i : C(X, Y)) (p : C(E, Y)) (hp : IsCoveringMap p)
    [SimplyConnectedSpace E] [SimplyConnectedSpace (PullbackCover i p)] [PathConnectedSpace X]
    [PathConnectedSpace Y] [CompactSpace X] [CompactSpace Y]
    (hX : IsEuclideanNeighborhoodRetract X) (hY : IsEuclideanNeighborhoodRetract Y)
    (hom : IsHomologyIso (pullbackSnd i p)) :
    ∃ h : ContinuousMap.HomotopyEquiv X Y, ⇑h.toFun = i := by
  obtain ⟨g, hg⟩ := exists_rightHomotopyInverse i p hp hY hom
  exact exists_homotopyEquiv_of_rightInverse i p hp hX g hg hom

theorem exists_homotopyEquiv_of_fundamentalGroup (i : C(X, Y)) (p : C(E, Y))
    (hp : IsCoveringMap p) [SimplyConnectedSpace E] [PathConnectedSpace X] [PathConnectedSpace Y]
    [CompactSpace X] [CompactSpace Y] (hX : IsEuclideanNeighborhoodRetract X)
    (hY : IsEuclideanNeighborhoodRetract Y) (hπ : ∀ x, Bijective (FundamentalGroup.map i x))
    (hom : IsHomologyIso (pullbackSnd i p)) :
    ∃ h : ContinuousMap.HomotopyEquiv X Y, ⇑h.toFun = i :=
  have := simplyConnectedSpace_pullbackCover i p hp hπ
  exists_homotopyEquiv_of_cover i p hp hX hY hom

end Novikov.Fibering.Whitehead
