module

public import Novikov.HomotopySphere.EvenSurgery.Assembly
public import Novikov.HomotopySphere.EvenSurgery.Commutativity
public import Novikov.HomotopySphere.EvenSurgery.Contractible
public import Novikov.HomotopySphere.EvenSurgery.Hurewicz
public import Novikov.HomotopySphere.EvenSurgery.Kronecker
public import Novikov.HomotopySphere.EvenSurgery.Pair
public import Novikov.HomotopySphere.OddSurgery.Comparison
public import Novikov.HomotopySphere.OddSurgery.Finiteness
public import Novikov.LefschetzDuality.Statements
public import Novikov.HomotopySphere.ContractibleFilling
public import Novikov.HomotopySphere.SphereLemmas

@[expose] public section

noncomputable section

open Set Function Metric Topology
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open scoped Manifold ContDiff

namespace Novikov.HomotopySphere.EvenSurgery

open SmoothCobordism (closedModel CompactManifold BoundaryParametrization SurgeryTube
  HandleSphere)
open OddSurgery (IsConnectedBelow)
open LefschetzDuality (compactCocycles compactClass CompactCohomology capAt intCast coboundary)

universe u

variable {n k : ℕ}

structure IsFundamentalChain (M : OrientedHomotopySphere.{u} n)
    {V : CompactManifold.{u} (manifoldModel (n + 1))}
    (β : BoundaryParametrization M.toCompactManifold V) (z : Chains ℤ V (n + 1)) : Prop where
  relative : LefschetzDuality.IsFundamentalChain (range β.toFun) n z
  oriented : ∃ (hβ : Continuous fun x => β x) (c : (singularComplex ℤ M.space).cycles n),
    (singularComplex ℤ M.space).cycleClass c.1 c.2 =
      OddSurgery.homologyEquiv M.space n M.fundamentalClass ∧
    Chains.boundary ℤ n z = push ℤ ⟨fun x => β x, hβ⟩ n c.1

structure Filling (k : ℕ) (M : OrientedHomotopySphere.{u} n) where
  total : CompactManifold.{u} (manifoldModel (n + 1))
  boundary : BoundaryParametrization M.toCompactManifold total
  isParallelizable : IsParallelizable total
  isConnectedBelow : IsConnectedBelow k total
  chain : Chains ℤ total (n + 1)
  isFundamentalChain : IsFundamentalChain M boundary chain

namespace Filling

variable {M : OrientedHomotopySphere.{u} n} (F : Filling k M)

abbrev homology : Type u := Homology ℤ F.total k

instance instAddCommGroupHomology : AddCommGroup F.homology :=
  inferInstanceAs (AddCommGroup ((singularComplex ℤ F.total).cycles k ⧸
    (singularComplex ℤ F.total).boundariesInCycles k))

def boundaryMap : C(M.space, F.total) :=
  ⟨F.boundary, F.boundary.isSmoothEmbedding.isEmbedding.continuous⟩

theorem projective_homology_zero : Module.Projective ℤ (Homology ℤ F.total 0) :=
  have := F.isConnectedBelow.1
  EvenSurgery.projective_homology_zero

theorem subsingleton_homology {i : ℕ} (h0 : 0 < i) (hi : i < k) :
    Subsingleton (Homology ℤ F.total i) := by
  have := F.isConnectedBelow.1
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  exact subsingleton_homology_of_homotopyGroup k F.isConnectedBelow.2 j hi

theorem subsingleton_homology_boundary {i : ℕ} (h0 : 0 < i) (hi : i < n) : Subsingleton (Homology ℤ (range F.boundaryMap) i) := by
  have := subsingleton_homology_of_homotopySphere M h0 hi
  let e : M.space ≃ₜ range F.boundaryMap :=
    F.boundary.isSmoothEmbedding.isEmbedding.toHomeomorph
  have hinj := OddSurgery.injective_of_retraction (e.symm : C(range F.boundaryMap, M.space))
    (e : C(M.space, range F.boundaryMap))
    (by
      rw [show (e : C(M.space, range F.boundaryMap)).comp
        (e.symm : C(range F.boundaryMap, M.space)) = ContinuousMap.id _ from
        ContinuousMap.ext e.apply_symm_apply]) i
  exact ⟨fun a b => hinj (Subsingleton.elim (α := Homology ℤ M.space i) _ _)⟩

def Related (h : k + k = n + 1) (x : (singularComplex ℤ F.total).cycles k)
    (φ : compactCocycles ℤ (∅ : Set F.total) k) : Prop :=
  ∃ (hx : (supportedComplex ℤ (range F.boundaryMap)).projection.f k x.1 ∈
        (Relative.complex ℤ (range F.boundaryMap)).cycles k)
      (hc : (supportedComplex ℤ (range F.boundaryMap)).projection.f k
        (capAt ℤ k k (n + 1) h φ.1 (intCast ℤ (n + 1) F.chain)) ∈
        (Relative.complex ℤ (range F.boundaryMap)).cycles k),
    (Relative.complex ℤ (range F.boundaryMap)).cycleClass _ hx =
      (Relative.complex ℤ (range F.boundaryMap)).cycleClass _ hc

theorem exists_dualEquiv (hk : 3 ≤ k) (h : k + k = n + 1) :
    ∃ Φ : F.homology ≃ₗ[ℤ] Module.Dual ℤ F.homology,
      (∀ x, ∃ φ, F.Related h x φ) ∧ ∀ x φ, F.Related h x φ →
        ∀ y : (singularComplex ℤ F.total).cycles k,
          Φ ((singularComplex ℤ F.total).cycleClass x.1 x.2)
            ((singularComplex ℤ F.total).cycleClass y.1 y.2) = φ.1 y.1 := by
  have hcol : LefschetzDuality.IsCollaredManifold n (range F.boundaryMap) :=
    LefschetzDuality.isCollaredManifold_range_boundaryParametrization F.boundary
  obtain ⟨D, hD⟩ := LefschetzDuality.exists_lefschetzDuality_absolute ℤ hcol
    F.isFundamentalChain.relative k k h
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  obtain ⟨κ, hκ⟩ := exists_kroneckerEquiv (R := ℤ) (X := F.total) j F.projective_homology_zero
    fun i h0 hi => F.subsingleton_homology h0 hi
  have hq := bijective_projection (range F.boundaryMap) j
    (F.subsingleton_homology_boundary (by omega) (by omega))
    (F.subsingleton_homology_boundary (by omega) (by omega))
  let q := LinearEquiv.ofBijective _ hq
  refine ⟨q.trans (D.symm.trans κ), fun x => ?_, fun x φ ⟨hx, hc, he⟩ y => ?_⟩
  · obtain ⟨φ, hφ⟩ := Submodule.Quotient.mk_surjective _
      (D.symm (q ((singularComplex ℤ F.total).cycleClass x.1 x.2)))
    obtain ⟨hc, hDφ⟩ := hD φ
    have e : D (compactClass ℤ φ) = q ((singularComplex ℤ F.total).cycleClass x.1 x.2) := by
      rw [show compactClass ℤ φ = _ from hφ, D.apply_symm_apply]
    exact ⟨φ, (supportedComplex ℤ (range F.boundaryMap)).projection.maps_cycles x.2, hc,
      e.symm.trans hDφ⟩
  · obtain ⟨hc', hDφ⟩ := hD φ
    have hq : q ((singularComplex ℤ F.total).cycleClass x.1 x.2) = D (compactClass ℤ φ) := by
      rw [hDφ]
      exact he
    change κ (D.symm (q _)) _ = _
    rw [hq, D.symm_apply_apply]
    exact hκ φ y

def dualEquiv (hk : 3 ≤ k) (h : k + k = n + 1) :
    F.homology ≃ₗ[ℤ] Module.Dual ℤ F.homology :=
  (F.exists_dualEquiv hk h).choose

open Classical in
def form : LinearMap.BilinForm ℤ F.homology :=
  if h : 3 ≤ k ∧ k + k = n + 1 then (F.dualEquiv h.1 h.2).toLinearMap else 0

theorem form_eq (hk : 3 ≤ k) (h : k + k = n + 1) :
    F.form = (F.dualEquiv hk h).toLinearMap :=
  dite_eq_left ⟨hk, h⟩

theorem exists_related (hk : 3 ≤ k) (h : k + k = n + 1)
    (x : (singularComplex ℤ F.total).cycles k) : ∃ φ, F.Related h x φ :=
  (F.exists_dualEquiv hk h).choose_spec.1 x

theorem form_of_related (hk : 3 ≤ k) (h : k + k = n + 1)
    {x : (singularComplex ℤ F.total).cycles k} {φ : compactCocycles ℤ (∅ : Set F.total) k}
    (hr : F.Related h x φ) (y : (singularComplex ℤ F.total).cycles k) :
    F.form ((singularComplex ℤ F.total).cycleClass x.1 x.2)
      ((singularComplex ℤ F.total).cycleClass y.1 y.2) = φ.1 y.1 := by
  rw [F.form_eq hk h]
  exact (F.exists_dualEquiv hk h).choose_spec.2 x φ hr y

theorem finite_homology : Module.Finite ℤ F.homology := by
  have : Nonempty M.space := by
    obtain ⟨e⟩ := M.homotopyEquivSphere
    exact ⟨e.invFun ⟨EuclideanSpace.single 0 1, mem_sphere_zero_iff_norm.2 (by simp)⟩⟩
  have : Nonempty M.toCompactManifold := this
  have := OddSurgery.fg_integralHomology_of_boundary F.boundary k
  have : Module.Finite ℤ (integralHomology (TopCat.of F.total) k) := by
    have e : (AddCommGroup.toIntModule (integralHomology (TopCat.of F.total) k)) =
        (integralHomology (TopCat.of F.total) k).isModule := Subsingleton.elim _ _
    exact e ▸ Module.Finite.iff_addGroup_fg.2 this
  exact Module.Finite.equiv (OddSurgery.homologyEquiv F.total k)

theorem free_homology (hk : 3 ≤ k) (h : k + k = n + 1) : Module.Free ℤ F.homology := by
  have := F.finite_homology
  have : Module.IsTorsionFree ℤ F.homology :=
    (F.dualEquiv hk h).injective.moduleIsTorsionFree (F.dualEquiv hk h) fun a x => map_smul _ a x
  exact Module.free_of_finite_type_torsion_free'

theorem bijective_form (hk : 3 ≤ k) (h : k + k = n + 1) : Bijective F.form := by
  rw [F.form_eq hk h]
  exact (F.dualEquiv hk h).bijective

theorem pathConnectedSpace_boundary (h2 : 2 ≤ n) :
    PathConnectedSpace (range F.boundaryMap) := by
  obtain ⟨e⟩ := M.homotopyEquivSphere
  have : PathConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
    isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_sphere
      (by
        rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
        exact_mod_cast (by omega : 1 < n + 1)) 0 zero_le_one)
  have : PathConnectedSpace M.space := by
    refine ⟨⟨e.invFun (Classical.arbitrary _)⟩, fun x y => ?_⟩
    obtain ⟨H⟩ := e.left_inv
    have back (z : M.space) : Joined (e.invFun (e.toFun z)) z :=
      ⟨⟨⟨fun t => H (t, z), H.continuous.comp (continuous_id.prodMk continuous_const)⟩,
        H.apply_zero z, H.apply_one z⟩⟩
    exact (back x).symm.trans (((PathConnectedSpace.joined (e.toFun x) (e.toFun y)).map
      e.invFun.continuous).trans (back y))
  exact isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_range F.boundaryMap.continuous)

theorem exists_vanishing_representative (j : ℕ) (A : Set F.total)
    (h0 : Module.Projective ℤ (Homology ℤ A 0))
    (hA : ∀ i, 0 < i → i < j + 2 → Subsingleton (Homology ℤ A i))
    (φ : compactCocycles ℤ (∅ : Set F.total) (j + 1)) :
    ∃ φ' : compactCocycles ℤ (∅ : Set F.total) (j + 1), compactClass ℤ φ' = compactClass ℤ φ ∧
      ∀ c ∈ supportedIn ℤ A (j + 1), φ'.1 c = 0 := by
  have hφ : coboundary ℤ (j + 1) φ.1 = 0 := LinearMap.mem_ker.1 φ.2.2
  obtain ⟨ψ, hψ⟩ := exists_cochain_eq_coboundary_on A j h0 hA φ.1
    fun c _ => LinearMap.congr_fun hφ c
  have hδ : coboundary ℤ j ψ ∈ LefschetzDuality.compactCochains ℤ (∅ : Set F.total) (j + 1) := by
    rw [compactCochains_empty]
    exact Submodule.mem_top
  refine ⟨⟨φ.1 - coboundary ℤ j ψ, sub_mem φ.2.1 hδ, LinearMap.mem_ker.2 (by
    rw [map_sub, hφ, coboundary_coboundary, sub_zero])⟩, ?_, fun c hc => ?_⟩
  · refine (Submodule.Quotient.eq _).2 ?_
    change φ.1 - coboundary ℤ j ψ - φ.1 ∈
      (LefschetzDuality.compactCochains ℤ (∅ : Set F.total) j).map (coboundary ℤ j)
    rw [sub_sub_cancel_left]
    exact neg_mem ⟨ψ, by rw [compactCochains_empty]; exact Submodule.mem_top, rfl⟩
  · change φ.1 c - coboundary ℤ j ψ c = 0
    rw [hψ c hc, sub_self]

theorem related_of_compactClass_eq (h : k + k = n + 1)
    {x : (singularComplex ℤ F.total).cycles k} {φ φ' : compactCocycles ℤ (∅ : Set F.total) k}
    (hclass : compactClass ℤ φ' = compactClass ℤ φ) (hr : F.Related h x φ) : F.Related h x φ' := by
  have hcol : LefschetzDuality.IsCollaredManifold n (range F.boundaryMap) :=
    LefschetzDuality.isCollaredManifold_range_boundaryParametrization F.boundary
  obtain ⟨D, hD⟩ := LefschetzDuality.exists_lefschetzDuality_absolute ℤ hcol
    F.isFundamentalChain.relative k k h
  obtain ⟨hx, hc, he⟩ := hr
  obtain ⟨hc₁, hD₁⟩ := hD φ
  obtain ⟨hc₂, hD₂⟩ := hD φ'
  exact ⟨hx, hc₂, he.trans (hD₁.symm.trans ((congrArg D hclass.symm).trans hD₂))⟩

theorem exists_vanishing_related (hk : 3 ≤ k) (h : k + k = n + 1)
    {x : (singularComplex ℤ F.total).cycles k} {φ : compactCocycles ℤ (∅ : Set F.total) k}
    (hr : F.Related h x φ) :
    ∃ φ', F.Related h x φ' ∧ ∀ c ∈ supportedIn ℤ (range F.boundaryMap) k, φ'.1 c = 0 := by
  have := F.pathConnectedSpace_boundary (by omega)
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  obtain ⟨φ', hclass, hv⟩ := F.exists_vanishing_representative j (range F.boundaryMap)
    EvenSurgery.projective_homology_zero
    (fun i h0 hi => F.subsingleton_homology_boundary h0 (by omega)) φ
  exact ⟨φ', F.related_of_compactClass_eq h hclass hr, hv⟩

theorem exists_cycle_related (hk : 3 ≤ k) (h : k + k = n + 1)
    (φ : compactCocycles ℤ (∅ : Set F.total) k) : ∃ x, F.Related h x φ := by
  have hcol : LefschetzDuality.IsCollaredManifold n (range F.boundaryMap) :=
    LefschetzDuality.isCollaredManifold_range_boundaryParametrization F.boundary
  obtain ⟨D, hD⟩ := LefschetzDuality.exists_lefschetzDuality_absolute ℤ hcol
    F.isFundamentalChain.relative k k h
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have hq := bijective_projection (range F.boundaryMap) j
    (F.subsingleton_homology_boundary (by omega) (by omega))
    (F.subsingleton_homology_boundary (by omega) (by omega))
  obtain ⟨a, ha⟩ := hq.2 (D (compactClass ℤ φ))
  obtain ⟨x, hx, rfl⟩ := (singularComplex ℤ F.total).exists_representative (j + 1) a
  obtain ⟨hc, hDφ⟩ := hD φ
  exact ⟨⟨x, hx⟩, (supportedComplex ℤ (range F.boundaryMap)).projection.maps_cycles hx, hc,
    ha.trans hDφ⟩

theorem apply_eq_apply_cap (hk : 3 ≤ k) (h : k + k = n + 1)
    {x : (singularComplex ℤ F.total).cycles k} {φ χ : compactCocycles ℤ (∅ : Set F.total) k}
    (hr : F.Related h x φ) (hχ : ∀ c ∈ supportedIn ℤ (range F.boundaryMap) k, χ.1 c = 0) :
    χ.1 x.1 = χ.1 (capAt ℤ k k (n + 1) h φ.1 F.chain) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  obtain ⟨hx, hc, he⟩ := hr
  obtain ⟨w, hw⟩ := exists_boundary_of_relative_cycleClass_eq (range F.boundaryMap) j _ _ hx hc he
  have hcast : intCast ℤ (n + 1) F.chain = F.chain := Finsupp.ext fun _ => rfl
  rw [hcast] at hw
  have h₁ : χ.1 (Chains.boundary ℤ (j + 1) w) = 0 :=
    LinearMap.congr_fun (LinearMap.mem_ker.1 χ.2.2) w
  have h₂ := hχ _ hw
  refine sub_eq_zero.1 (Eq.trans ?_ h₂)
  refine Eq.symm (((χ.1.map_sub _ _).trans ?_))
  rw [h₁, sub_zero]
  exact χ.1.map_sub _ _

theorem form_swap (hk : 3 ≤ k) (h : k + k = n + 1) (x y : F.homology) :
    F.form y x = (-1) ^ k * F.form x y := by
  obtain ⟨a, ha, rfl⟩ := (singularComplex ℤ F.total).exists_representative k x
  obtain ⟨b, hb, rfl⟩ := (singularComplex ℤ F.total).exists_representative k y
  obtain ⟨φ₀, hφ₀⟩ := F.exists_related hk h ⟨a, ha⟩
  obtain ⟨χ₀, hχ₀⟩ := F.exists_related hk h ⟨b, hb⟩
  obtain ⟨φ, hφ, hφA⟩ := F.exists_vanishing_related hk h hφ₀
  obtain ⟨χ, hχ, hχA⟩ := F.exists_vanishing_related hk h hχ₀
  have h₁ : F.form ((singularComplex ℤ F.total).cycleClass a ha)
      ((singularComplex ℤ F.total).cycleClass b hb) = φ.1 b :=
    F.form_of_related hk h hφ ⟨b, hb⟩
  have h₂ : F.form ((singularComplex ℤ F.total).cycleClass b hb)
      ((singularComplex ℤ F.total).cycleClass a ha) = χ.1 a :=
    F.form_of_related hk h hχ ⟨a, ha⟩
  rw [h₁, h₂, F.apply_eq_apply_cap hk h hφ hχA, F.apply_eq_apply_cap hk h hχ hφA]
  have h2 : k + k = (n + 1 - 1) + 1 := by omega
  obtain ⟨m, rfl⟩ : ∃ m, n = m := ⟨n, rfl⟩
  exact cochain_cap_comm (range F.boundaryMap) h χ.1 φ.1 (LinearMap.mem_ker.1 χ.2.2)
    (LinearMap.mem_ker.1 φ.2.2) hχA F.chain F.isFundamentalChain.relative.boundary_mem

theorem form_self (hk : 3 ≤ k) (h : k + k = n + 1) (hodd : Odd k) (x : F.homology) :
    F.form x x = 0 := by
  have := F.form_swap hk h x x
  rw [hodd.neg_one_pow, neg_one_mul] at this
  omega

def neg : Filling k M.neg where
  total := F.total
  boundary := F.boundary
  isParallelizable := F.isParallelizable
  isConnectedBelow := F.isConnectedBelow
  chain := -F.chain
  isFundamentalChain := by
    have hr := F.isFundamentalChain.relative
    obtain ⟨hβ, c, hc, hb⟩ := F.isFundamentalChain.oriented
    refine ⟨⟨?_, fun x hx => ?_⟩, hβ, -c, ?_, ?_⟩
    · rw [map_neg]
      exact neg_mem hr.boundary_mem
    · obtain ⟨hz, e, he⟩ := hr.isLocalGenerator x hx
      have hz' : (supportedComplex ℤ ({x}ᶜ : Set F.total)).projection.f (n + 1) (-F.chain) ∈
          (Relative.complex ℤ ({x}ᶜ : Set F.total)).cycles (n + 1) := by
        exact (congrArg (· ∈ (Relative.complex ℤ ({x}ᶜ : Set F.total)).cycles (n + 1))
          (LinearMap.map_neg _ _)).mpr (neg_mem hz)
      refine ⟨hz', e.trans (LinearEquiv.neg ℤ), ?_⟩
      have h : (Relative.complex ℤ ({x}ᶜ : Set F.total)).cycleClass _ hz' =
          -(Relative.complex ℤ ({x}ᶜ : Set F.total)).cycleClass _ hz := by
        change Submodule.Quotient.mk _ = -Submodule.Quotient.mk _
        rw [← Submodule.Quotient.mk_neg]
        exact congrArg _ (Subtype.ext (map_neg _ _))
      rw [h, map_neg, LinearEquiv.trans_apply, he, LinearEquiv.neg_apply, neg_neg]
    · have h : (singularComplex ℤ M.space).cycleClass (-c : (singularComplex ℤ M.space).cycles n).1
          (-c).2 = -(singularComplex ℤ M.space).cycleClass c.1 c.2 := rfl
      refine h.trans ?_
      rw [hc]
      exact (map_neg (OddSurgery.homologyEquiv M.space n) M.fundamentalClass).symm
    · rw [map_neg, hb]
      exact (map_neg (push ℤ ⟨fun x => F.boundary x, hβ⟩ n) c.1).symm

theorem neg_form (hk : 3 ≤ k) (h : k + k = n + 1) (a b : F.homology) :
    F.neg.form a b = -F.form a b := by
  obtain ⟨x, hx, rfl⟩ := (singularComplex ℤ F.total).exists_representative k a
  obtain ⟨y, hy, rfl⟩ := (singularComplex ℤ F.total).exists_representative k b
  obtain ⟨φ, hφ⟩ := F.neg.exists_related hk h ⟨x, hx⟩
  have h₁ := F.neg.form_of_related hk h hφ ⟨y, hy⟩
  have hrel : F.Related h (-⟨x, hx⟩) φ := by
    obtain ⟨hx', hc', he⟩ := hφ
    have hcap : capAt ℤ k k (n + 1) h φ.1 (intCast ℤ (n + 1) F.neg.chain) =
        -capAt ℤ k k (n + 1) h φ.1 (intCast ℤ (n + 1) F.chain) := by
      change capAt ℤ k k (n + 1) h φ.1 (intCast ℤ (n + 1) (-F.chain)) = _
      exact (congrArg _ (map_neg (intCast ℤ (n + 1)) F.chain)).trans (LinearMap.map_neg _ _)
    have e₁ : (supportedComplex ℤ (range F.boundaryMap)).projection.f k
        (-⟨x, hx⟩ : (singularComplex ℤ F.total).cycles k).1 =
        -(supportedComplex ℤ (range F.boundaryMap)).projection.f k x := map_neg _ _
    have e₂ : (supportedComplex ℤ (range F.boundaryMap)).projection.f k
        (capAt ℤ k k (n + 1) h φ.1 (intCast ℤ (n + 1) F.chain)) =
        -(supportedComplex ℤ (range F.boundaryMap)).projection.f k
          (capAt ℤ k k (n + 1) h φ.1 (intCast ℤ (n + 1) F.neg.chain)) := by
      exact ((congrArg (fun c => -(supportedComplex ℤ (range F.boundaryMap)).projection.f k c)
        hcap).trans ((congrArg Neg.neg (LinearMap.map_neg _ _)).trans (neg_neg _))).symm
    refine ⟨e₁ ▸ neg_mem hx', e₂ ▸ neg_mem hc', ?_⟩
    have key := congrArg Neg.neg he
    have m₁ : (Relative.complex ℤ (range F.boundaryMap)).cycleClass _ (e₁ ▸ neg_mem hx') =
        -(Relative.complex ℤ (range F.boundaryMap)).cycleClass _ hx' := by
      change Submodule.Quotient.mk _ = -Submodule.Quotient.mk _
      rw [← Submodule.Quotient.mk_neg]
      exact congrArg _ (Subtype.ext e₁)
    have m₂ : (Relative.complex ℤ (range F.boundaryMap)).cycleClass _ (e₂ ▸ neg_mem hc') =
        -(Relative.complex ℤ (range F.boundaryMap)).cycleClass _ hc' := by
      change Submodule.Quotient.mk _ = -Submodule.Quotient.mk _
      rw [← Submodule.Quotient.mk_neg]
      exact congrArg _ (Subtype.ext e₂)
    exact m₁.trans (key.trans m₂.symm)
  have h₂ := F.form_of_related hk h hrel ⟨y, hy⟩
  have e : (singularComplex ℤ F.total).cycleClass
      (-⟨x, hx⟩ : (singularComplex ℤ F.total).cycles k).1 (-⟨x, hx⟩ :
        (singularComplex ℤ F.total).cycles k).2 =
      -(singularComplex ℤ F.total).cycleClass x hx := rfl
  rw [e, map_neg, LinearMap.neg_apply] at h₂
  exact h₁.trans h₂.symm

def Represented (x : F.homology) : Prop :=
  ∃ (T : SurgeryTube F.total (k + 1) (k - 1))
    (g : Homology ℤ (HandleSphere (k + 1)) k), AddSubgroup.zmultiples g = ⊤ ∧
      Homology.map ℤ ⟨fun a => T.toFun (a, 0),
        T.isSmoothOpenEmbedding.isOpenEmbedding.continuous.comp
          (continuous_id.prodMk continuous_const)⟩ k g = x

theorem contractibleSpace_total (hk : 3 ≤ k) (h : k + k = n + 1)
    [Subsingleton F.homology] : ContractibleSpace F.total := by
  have := F.isConnectedBelow.1
  have : SimplyConnectedSpace F.total :=
    simplyConnectedSpace_of_subsingleton_pi (F.isConnectedBelow.2 1 one_pos (by omega))
  have : Nonempty M.space := by
    obtain ⟨e⟩ := M.homotopyEquivSphere
    exact ⟨e.invFun ⟨EuclideanSpace.single 0 1, mem_sphere_zero_iff_norm.2 (by simp)⟩⟩
  have : Nonempty M.toCompactManifold := this
  have := F.pathConnectedSpace_boundary (by omega)
  refine contractibleSpace_of_homology F.boundary fun p hp => ?_
  refine subsingleton_homology_of_middle (range F.boundaryMap)
    (LefschetzDuality.isCollaredManifold_range_boundaryParametrization F.boundary)
    F.isFundamentalChain.relative F.boundary h
    (fun i h0 hi => F.subsingleton_homology_boundary h0 hi) (fun i h0 hi => ?_) rfl p hp
  rcases lt_or_eq_of_le hi with hi | rfl
  · exact F.subsingleton_homology h0 hi
  · infer_instance

theorem theta_mk_eq_zero (hk : 3 ≤ k) (h : k + k = n + 1) (hn : 5 ≤ n)
    [Subsingleton F.homology] :
    letI := thetaAddCommGroup.{u} n hn
    Theta.mk M = 0 := by
  have := F.contractibleSpace_total hk h
  exact theta_mk_eq_zero_of_boundsContractible hn M F.total F.boundary

end Filling

theorem boundsParallelizable_of_filling {M : OrientedHomotopySphere.{u} n} (F : Filling k M) :
    BoundsParallelizable M :=
  ⟨F.total, ⟨F.boundary⟩, F.isParallelizable⟩

theorem theta_mk_neg (hn : 5 ≤ n) (M : OrientedHomotopySphere.{u} n) :
    letI := thetaAddCommGroup.{u} n hn
    Theta.mk M.neg = -Theta.mk M := by
  let := thetaAddCommGroup.{u} n hn
  obtain ⟨P, hP⟩ := exists_connectedSum hn M M.neg
  have hsum := (exists_addCommGroup_theta.{u} n hn).choose_spec _ _ _ hP
  obtain ⟨V, β, hV⟩ := exists_contractible_bound_connectedSum_neg hn (Classical.choice hP)
  have h0 := theta_mk_eq_zero_of_boundsContractible hn P V β
  exact eq_neg_of_add_eq_zero_right (hsum.symm.trans h0)

theorem exists_filling_neg (hk : 3 ≤ k) (h : k + k = n + 1) (hn : 5 ≤ n)
    {M : OrientedHomotopySphere.{u} n} (F : Filling k M) :
    letI := thetaAddCommGroup.{u} n hn
    ∃ M' : OrientedHomotopySphere.{u} n, Theta.mk M' = -Theta.mk M ∧
      ∃ (F' : Filling k M') (e : F'.homology ≃ₗ[ℤ] F.homology),
        ∀ a b, F'.form a b = -F.form (e a) (e b) :=
  ⟨M.neg, theta_mk_neg hn M, F.neg, LinearEquiv.refl ℤ _, F.neg_form hk h⟩

end Novikov.HomotopySphere.EvenSurgery
