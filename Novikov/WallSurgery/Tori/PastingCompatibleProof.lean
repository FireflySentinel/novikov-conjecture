module

public import Novikov.WallSurgery.Tori.PastingMain
public import Novikov.WallSurgery.Tori.Signature.SimplexDegree

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Tori

open _root_.Novikov.WallSurgery.Even (Cover Orientation IsOrientationChain BundleOrientation
  IsNormalFrame framingAt)
open _root_.Novikov.WallSurgery.Odd (pointBoundaries)
open _root_.Novikov.LefschetzDuality (IsLocalGenerator)

variable {k n : ℕ} {y y' y'' : StructureRep k n}

theorem eq_zero_of_zsmul_mem_pointBoundaries {X : Type*} [TopologicalSpace X] {x : X} {N : ℕ}
    {z : Chains ℤ X (N + 1)} (h : IsLocalGenerator (N + 1) x z) (m : ℤ)
    (hm : m • z ∈ pointBoundaries x N) : m = 0 := by
  obtain ⟨hc, φ, hφ⟩ := h
  have zero : (supportedComplex ℤ ({x}ᶜ : Set X)).projection.f (N + 1) (m • z) ∈
      (Relative.complex ℤ ({x}ᶜ : Set X)).cycles (N + 1) :=
    (map_zsmul ((supportedComplex ℤ ({x}ᶜ : Set X)).projection.f (N + 1)) _ _).symm ▸
      Submodule.smul_mem _ _ hc
  have z0 : (Relative.complex ℤ ({x}ᶜ : Set X)).cycleClass _ zero = 0 := by
    refine (Complex.cycleClass_eq_zero_iff _ _).2 ((Subcomplex.projection_mem_boundaries _).2 ?_)
    obtain ⟨a, ⟨w, rfl⟩, b, hb, e⟩ := Submodule.mem_sup.1 hm
    refine ⟨w, ?_⟩
    change m • z - boundary ℤ (N + 1) w ∈ supportedIn ℤ ({x}ᶜ : Set X) (N + 1)
    rw [← e, add_sub_cancel_left]
    exact hb
  have smul : (Relative.complex ℤ ({x}ᶜ : Set X)).cycleClass _ zero =
      m • (Relative.complex ℤ ({x}ᶜ : Set X)).cycleClass _ hc := by
    change (Relative.complex ℤ ({x}ᶜ : Set X)).quotientMap (N + 1) _ =
      m • (Relative.complex ℤ ({x}ᶜ : Set X)).quotientMap (N + 1) _
    rw [← map_zsmul]
    refine congrArg _ (Subtype.ext ?_)
    exact map_zsmul ((supportedComplex ℤ ({x}ᶜ : Set X)).projection.f (N + 1)) _ _
  rw [smul] at z0
  have e := congrArg φ z0
  rwa [map_zsmul, hφ, map_zero, smul_eq_mul, mul_one] at e

theorem sign_eq_one_of_local {X : Type*} [TopologicalSpace X] {x : X} {N : ℕ} (δ : ℤˣ)
    {zd a : Chains ℤ X (N + 1)} (h : IsLocalGenerator (N + 1) x zd)
    (h₁ : zd - (δ : ℤ) • a ∈ pointBoundaries x N) (h₂ : zd - a ∈ pointBoundaries x N) :
    δ = 1 := by
  have key : (1 - (δ : ℤ)) • zd ∈ pointBoundaries x N := by
    have e : (1 - (δ : ℤ)) • zd =
        (zd - (δ : ℤ) • a) - (zd - a) + (1 - (δ : ℤ)) • (zd - a) := by
      rw [sub_smul 1 (δ : ℤ) zd, one_smul, sub_smul 1 (δ : ℤ) (zd - a), one_smul, smul_sub]
      abel
    rw [e]
    exact add_mem (sub_mem h₁ h₂) (Submodule.smul_mem _ _ h₂)
  have z := eq_zero_of_zsmul_mem_pointBoundaries h _ key
  exact Units.ext (by rw [Units.val_one]; omega)

theorem Cobordism.exists_interior_point (c : Cobordism y y') (m : c.Marking) :
    ∃ w : c.data.2.manifold, w ∉ c.boundarySet := by
  obtain ⟨g, -⟩ := y.isHomotopyEquiv
  have t : Target k n := (⟨0, mem_closedBall_self zero_le_one⟩, 0)
  obtain ⟨w, -, hw⟩ := exists_isInteriorPoint_mem (manifoldModel (k + 1 + n)) univ isOpen_univ
    (m.lower (g.invFun t)) (mem_univ _)
  exact ⟨w, fun h => (manifoldModel (k + 1 + n)).disjoint_interior_boundary.le_bot ⟨hw, h⟩⟩

theorem Cobordism.Pasting.isShiftCompatible_of_fundamentalData (h : 5 ≤ k + n)
    {c : Cobordism y y'} {c' : Cobordism y' y''} {d : Cobordism y y''} {m : c.Marking}
    {m' : c'.Marking} {md : d.Marking} (P : Cobordism.Pasting m m' md)
    {o : Orientation (manifoldModel (k + 1 + n)) (1 : FreeAbelian n →* ℤˣ)
      (targetCover (k + 1) n) c.data.2.map}
    {o' : Orientation (manifoldModel (k + 1 + n)) (1 : FreeAbelian n →* ℤˣ)
      (targetCover (k + 1) n) c'.data.2.map}
    {od : Orientation (manifoldModel (k + 1 + n)) (1 : FreeAbelian n →* ℤˣ)
      (targetCover (k + 1) n) d.data.2.map}
    {εc : BundleOrientation (1 : FreeAbelian n →* ℤˣ) (targetCover (k + 1) n) c.data.1.bundle}
    {εc' : BundleOrientation (1 : FreeAbelian n →* ℤˣ) (targetCover (k + 1) n)
      c'.data.1.bundle}
    {εd : BundleOrientation (1 : FreeAbelian n →* ℤˣ) (targetCover (k + 1) n) d.data.1.bundle}
    (hc : ∀ (x : Cover (targetCover (k + 1) n) c.data.2.map) β,
      IsNormalFrame c.data.1.bundle (c.data.2.map x.1.1) β →
        (o.sign x : ℤ) = εc.sign x.1.2 β *
          (SignType.sign (LinearMap.det (framingAt c.data.2.framing x.1.1 β)) : ℤ))
    (hc' : ∀ (x : Cover (targetCover (k + 1) n) c'.data.2.map) β,
      IsNormalFrame c'.data.1.bundle (c'.data.2.map x.1.1) β →
        (o'.sign x : ℤ) = εc'.sign x.1.2 β *
          (SignType.sign (LinearMap.det (framingAt c'.data.2.framing x.1.1 β)) : ℤ))
    (hd : ∀ (x : Cover (targetCover (k + 1) n) d.data.2.map) β,
      IsNormalFrame d.data.1.bundle (d.data.2.map x.1.1) β →
        (od.sign x : ℤ) = εd.sign x.1.2 β *
          (SignType.sign (LinearMap.det (framingAt d.data.2.framing x.1.1 β)) : ℤ))
    {l : Chains ℤ (Cover (targetCover (k + 1) n) c.data.2.map) (k + n + 1)}
    {l' : Chains ℤ (Cover (targetCover (k + 1) n) c'.data.2.map) (k + n + 1)}
    {ld : Chains ℤ (Cover (targetCover (k + 1) n) d.data.2.map) (k + n + 1)}
    (hl : IsOrientationChain (manifoldModel (k + 1 + n)) o (dimensionCongr k n) l)
    (hl' : IsOrientationChain (manifoldModel (k + 1 + n)) o' (dimensionCongr k n) l')
    (hld : IsOrientationChain (manifoldModel (k + 1 + n)) od (dimensionCongr k n) ld)
    (hz : c.IsFundamentalChain
      (push ℤ (Cover.base (targetCover (k + 1) n) c.data.2.map) (k + n + 1) l))
    (hz' : c'.IsFundamentalChain
      (push ℤ (Cover.base (targetCover (k + 1) n) c'.data.2.map) (k + n + 1) l'))
    (hzd : d.IsFundamentalChain
      (push ℤ (Cover.base (targetCover (k + 1) n) d.data.2.map) (k + n + 1) ld))
    (hzb : boundary ℤ (k + n) (push ℤ (Cover.base (targetCover (k + 1) n) c.data.2.map)
      (k + n + 1) l) ∈ supportedIn ℤ c.boundarySet (k + n))
    (hzb' : boundary ℤ (k + n) (push ℤ (Cover.base (targetCover (k + 1) n) c'.data.2.map)
      (k + n + 1) l') ∈ supportedIn ℤ c'.boundarySet (k + n))
    (hzdb : boundary ℤ (k + n) (push ℤ (Cover.base (targetCover (k + 1) n) d.data.2.map)
      (k + n + 1) ld) ∈ supportedIn ℤ d.boundarySet (k + n)) :
    IsShiftCompatible P.left.fold P.left.framingIso.bundleMap P.left.shift
        P.left.framingIso.rank_add P.left.rank_eq εc εd ∧
      IsShiftCompatible P.right.fold P.right.framingIso.bundleMap P.right.shift
        P.right.framingIso.rank_add P.right.rank_eq εc' εd := by
  have hzdf := hzd.isFundamentalChain (by omega)
  have hsum : push ℤ (Cover.base (targetCover (k + 1) n) d.data.2.map) (k + n + 1) ld -
      (push ℤ P.left.incl (k + n + 1)
          (push ℤ (Cover.base (targetCover (k + 1) n) c.data.2.map) (k + n + 1) l) +
        push ℤ P.right.incl (k + n + 1)
          (push ℤ (Cover.base (targetCover (k + 1) n) c'.data.2.map) (k + n + 1) l')) ∈
      LinearMap.range (boundary ℤ (k + n + 1)) ⊔
        supportedIn ℤ (d.boundarySet ∪ P.left.incl '' c.boundarySet) (k + n + 1) := by
    obtain ⟨z, z', zd, fz, fz', fzd, hs⟩ := P.exists_fundamentalChain_sum h
    set A := d.boundarySet ∪ P.left.incl '' c.boundarySet with hA
    have move : ∀ {X : Type} [TopologicalSpace X] (f : C(X, d.data.2.manifold)) (S : Set X),
        MapsTo f S A → ∀ a ∈ LinearMap.range (boundary ℤ (k + n + 1)) ⊔
          supportedIn ℤ S (k + n + 1),
        push ℤ f (k + n + 1) a ∈ LinearMap.range (boundary ℤ (k + n + 1)) ⊔
          supportedIn ℤ A (k + n + 1) := by
      intro X _ f S hf a ha
      obtain ⟨u, ⟨w, rfl⟩, v, hv, rfl⟩ := Submodule.mem_sup.1 ha
      rw [map_add, push_boundary]
      exact Submodule.add_mem_sup (LinearMap.mem_range_self _ _) (push_supportedIn ℤ f hf _ hv)
    have RB : MapsTo P.right.incl c'.boundarySet A := by
      intro p hp
      rcases c'.boundarySet_eq_faces m' p hp with ⟨q, rfl⟩ | ⟨q, rfl⟩
      · exact Or.inr ⟨m.upper q, m.upper_mem_boundary q, (P.eq_iff _ _).2 ⟨q, rfl, rfl⟩⟩
      · refine Or.inl ?_
        rw [← P.upper_eq]
        exact md.upper_mem_boundary q
    have e1 := move P.left.incl c.boundarySet (fun p hp => Or.inr ⟨p, hp, rfl⟩) _ (hz.sub_mem fz)
    have e2 := move P.right.incl c'.boundarySet RB _ (hz'.sub_mem fz')
    have e3 := move (ContinuousMap.id _) d.boundarySet (fun p hp => Or.inl hp) _ (hzd.sub_mem fzd)
    rw [push_id] at e3
    have total := add_mem (_root_.sub_mem (_root_.sub_mem e3 e1) e2) hs
    refine (congrArg (· ∈ _) ?_).mp total
    rw [map_sub, map_sub]
    abel
  obtain ⟨δL, hmL, hsL⟩ := P.left.exists_shift_unit o εc hc od εd hd
  obtain ⟨δR, hmR, hsR⟩ := P.right.exists_shift_unit o' εc' hc' od εd hd
  have le : ∀ x : d.data.2.manifold, x ∉ d.boundarySet ∪ P.left.incl '' c.boundarySet →
      LinearMap.range (boundary ℤ (k + n + 1)) ⊔
          supportedIn ℤ (d.boundarySet ∪ P.left.incl '' c.boundarySet) (k + n + 1) ≤
        pointBoundaries x (k + n) := fun x hx =>
    sup_le_sup le_rfl fun a ha => (mem_supportedIn _).2
      (((mem_supportedIn _).1 ha).trans (subset_compl_singleton_iff.2 hx))
  have eL : δL = 1 := by
    obtain ⟨w, hw⟩ := c.exists_interior_point m
    have hx : P.left.incl w ∉ d.boundarySet ∪ P.left.incl '' c.boundarySet := by
      rintro (hx | ⟨p, hp, e⟩)
      · exact P.left.incl_notMem_boundary w hw hx
      · exact hw (P.injective_left e ▸ hp)
    have other : push ℤ P.right.incl (k + n + 1)
        (push ℤ (Cover.base (targetCover (k + 1) n) c'.data.2.map) (k + n + 1) l') ∈
          pointBoundaries (P.left.incl w) (k + n) := by
      have mt : MapsTo P.right.incl univ ({P.left.incl w}ᶜ : Set d.data.2.manifold) := by
        intro p _ e
        obtain ⟨q, rfl, -⟩ := (P.eq_iff _ _).1 (show P.left.incl w = P.right.incl p from e.symm)
        exact hw (m.upper_mem_boundary q)
      exact Submodule.mem_sup_right (push_supportedIn ℤ P.right.incl mt _ (mem_supportedIn_univ _))
    refine sign_eq_one_of_local δL (hzdf.isLocalGenerator (P.left.incl w)
      (P.left.incl_notMem_boundary w hw))
      (P.left.local_degree P.injective_left o l hl hzb od ld hld hzdb δL hmL w hw) ?_
    have s := add_mem (le _ hx hsum) other
    rwa [sub_add_eq_sub_sub, sub_add_cancel] at s
  have eR : δR = 1 := by
    obtain ⟨w, hw⟩ := c'.exists_interior_point m'
    have hx : P.right.incl w ∉ d.boundarySet ∪ P.left.incl '' c.boundarySet := by
      rintro (hx | ⟨p, -, e⟩)
      · exact P.right.incl_notMem_boundary w hw hx
      · obtain ⟨q, -, rfl⟩ := (P.eq_iff _ _).1 e
        exact hw (m'.lower_mem_boundary q)
    have other : push ℤ P.left.incl (k + n + 1)
        (push ℤ (Cover.base (targetCover (k + 1) n) c.data.2.map) (k + n + 1) l) ∈
          pointBoundaries (P.right.incl w) (k + n) := by
      have mt : MapsTo P.left.incl univ ({P.right.incl w}ᶜ : Set d.data.2.manifold) := by
        intro p _ e
        obtain ⟨q, -, rfl⟩ := (P.eq_iff _ _).1 (show P.left.incl p = P.right.incl w from e)
        exact hw (m'.lower_mem_boundary q)
      exact Submodule.mem_sup_right (push_supportedIn ℤ P.left.incl mt _ (mem_supportedIn_univ _))
    refine sign_eq_one_of_local δR (hzdf.isLocalGenerator (P.right.incl w)
      (P.right.incl_notMem_boundary w hw))
      (P.right.local_degree P.injective_right o' l' hl' hzb' od ld hld hzdb δR hmR w hw) ?_
    have s := add_mem (le _ hx hsum) other
    rwa [sub_add_eq_sub_sub_swap, sub_add_cancel] at s
  subst eL eR
  exact ⟨hsL, hsR⟩

end Novikov.WallSurgery.Tori
