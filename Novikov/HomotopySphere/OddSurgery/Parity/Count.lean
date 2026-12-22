module

public import Novikov.HomotopySphere.OddSurgery.Wu.Trace
public import Novikov.HomotopySphere.OddSurgery.Parity.Dimensions
public import Novikov.HomotopySphere.OddSurgery.Finiteness
public import Novikov.HomotopySphere.OddSurgery.Connectivity
public import Novikov.HomotopySphere.OddSurgery.Contractibility
public import Mathlib.LinearAlgebra.Isomorphisms

@[expose] public section

noncomputable section

open Set Function Metric Topology Module OAI.Topology.SingularHomology
  OAI.Topology.SingularHomology.Chains
open Novikov.LefschetzDuality
open scoped Manifold ContDiff unitInterval

namespace Novikov.HomotopySphere.OddSurgery.Parity

open SmoothCobordism (closedModel cobordismModel CompactManifold BoundaryParametrization
  SurgeryTube Surgery RelativeCobordism openUnitBall)
open WallSurgery.Normal (SurgeryTrace ProjectionBundle StableFraming)
open Wu (cycles boundaries RelSurj RelInj Small Acyclic Essential IsRelCocycle)

universe u

local notation "F" => ZMod 2

lemma exists_cycle_of_relative {X : Type u} [TopologicalSpace X] (U : Set X) (d : ℕ)
    (a : Relative.Homology F U d) :
    ∃ x ∈ cycles U d, ∃ h : (supportedComplex F U).projection.f d x ∈
      (Relative.complex F U).cycles d, (Relative.complex F U).cycleClass _ h = a := by
  obtain ⟨z, hz, rfl⟩ := (Relative.complex F U).exists_representative d a
  obtain ⟨x, rfl⟩ := (supportedComplex F U).shortExact.surjective d z
  refine ⟨x, ?_, hz, rfl⟩
  cases d with
  | zero => exact Submodule.mem_top
  | succ d => exact (supportedComplex F U).projection_mem_cycles.1 hz

lemma relative_class_eq_zero {X : Type u} [TopologicalSpace X] {U : Set X} {d : ℕ}
    {x : Chains F X d} (h : (supportedComplex F U).projection.f d x ∈
      (Relative.complex F U).cycles d) :
    (Relative.complex F U).cycleClass _ h = 0 ↔ x ∈ boundaries U d := by
  rw [(Relative.complex F U).cycleClass_eq_zero_iff]
  refine (supportedComplex F U).projection_mem_boundaries.trans ?_
  rw [Wu.mem_boundaries]
  constructor
  · rintro ⟨e, he⟩
    exact ⟨e, _, he, add_sub_cancel _ _⟩
  · rintro ⟨e, a, ha, rfl⟩
    exact ⟨e, (add_sub_cancel_left (boundary F d e) a).symm ▸ ha⟩

lemma subsingleton_relative_of_acyclic {X : Type u} [TopologicalSpace X] {U : Set X} {d : ℕ}
    (h : Acyclic U d) : Subsingleton (Relative.Homology F U d) := by
  refine subsingleton_of_forall_eq 0 fun a => ?_
  obtain ⟨x, hx, hx', rfl⟩ := exists_cycle_of_relative U d a
  exact (relative_class_eq_zero hx').2 (h hx)

lemma finrank_relative_of_small {X : Type u} [TopologicalSpace X] {U : Set X} {d : ℕ}
    (hs : Small U d) (he : Essential U d) : finrank F (Relative.Homology F U d) = 1 := by
  obtain ⟨x, hx, hxn⟩ := he
  have hx' : (supportedComplex F U).projection.f d x ∈ (Relative.complex F U).cycles d := by
    cases d with
    | zero => exact Complex.mem_cycles_zero _ _
    | succ d => exact (supportedComplex F U).projection_mem_cycles.2 hx
  refine finrank_eq_one ((Relative.complex F U).cycleClass _ hx')
    (fun h => hxn ((relative_class_eq_zero hx').1 h)) fun a => ?_
  obtain ⟨y, hy, hy', rfl⟩ := exists_cycle_of_relative U d a
  rcases hs y hy x hx with h | h | h
  · exact ⟨0, by rw [zero_smul, (relative_class_eq_zero hy').2 h]⟩
  · exact absurd h hxn
  · refine ⟨1, ?_⟩
    rw [one_smul, eq_comm, (Relative.complex F U).cycleClass_eq_iff]
    obtain ⟨e, b, hb, h⟩ := Wu.mem_boundaries.1 h
    have h1 : y - x - boundary F d e ∈ supportedIn F U d := by
      rw [← h, add_sub_cancel_left]
      exact hb
    have h2 := (supportedComplex F U).projection_mem_boundaries.2 ⟨e, h1⟩
    exact Eq.mp (congrArg (· ∈ (Relative.complex F U).boundaries d) (map_sub _ _ _)) h2

lemma nonempty_quotient_equiv_dual {M R : Type*} [AddCommGroup M] [Module F M]
    [AddCommGroup R] [Module F R] (C : Submodule F M) (p : C →ₗ[F] R) (hp : Surjective p)
    (Z : Submodule F (Dual F M)) (B : Submodule F Z)
    (hZ : ∀ φ : Dual F M, φ ∈ Z ↔ ∀ x : C, p x = 0 → φ x = 0)
    (hB : ∀ φ : Z, φ ∈ B ↔ ∀ x : C, φ.1 x = 0) :
    ∃ L : Z →ₗ[F] Dual F R, Surjective L ∧ LinearMap.ker L = B := by
  obtain ⟨s, hs⟩ := p.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hp)
  let L : Z →ₗ[F] Dual F R := (C.subtype ∘ₗ s).dualMap ∘ₗ Z.subtype
  have hL (φ : Z) (x : C) : L φ (p x) = φ.1 x := by
    have h0 : p (s (p x) - x) = 0 := by
      rw [map_sub, sub_eq_zero]
      exact LinearMap.congr_fun hs (p x)
    have h1 := (hZ φ.1).1 φ.2 _ h0
    rwa [Submodule.coe_sub, map_sub, sub_eq_zero] at h1
  have hLs : Surjective L := fun f => by
    obtain ⟨φ, hφ⟩ := LinearMap.exists_extend (f ∘ₗ p)
    have hφC (x : C) : φ x = f (p x) := LinearMap.congr_fun hφ x
    refine ⟨⟨φ, (hZ φ).2 fun x hx => by rw [hφC, hx, map_zero]⟩, LinearMap.ext fun a => ?_⟩
    obtain ⟨x, rfl⟩ := hp a
    rw [hL]
    exact hφC x
  have hLk : LinearMap.ker L = B := by
    ext φ
    rw [LinearMap.mem_ker, hB]
    constructor
    · intro h x
      rw [← hL, h, LinearMap.zero_apply]
    · intro h
      refine LinearMap.ext fun a => ?_
      obtain ⟨x, rfl⟩ := hp a
      rw [hL, h, LinearMap.zero_apply]
  exact ⟨L, hLs, hLk⟩

lemma nonempty_compactCohomology_equiv_dual {X : Type u} [TopologicalSpace X] [CompactSpace X]
    (A : Set X)
    (q : ℕ) :
    Nonempty (CompactCohomology F A (q + 1) ≃ₗ[F]
      Dual F (Relative.Homology F A (q + 1))) := by
  have hC (x : cycles A (q + 1)) : (supportedComplex F A).projection.f (q + 1) x.1 ∈
      (Relative.complex F A).cycles (q + 1) :=
    (supportedComplex F A).projection_mem_cycles.2 x.2
  let p : cycles A (q + 1) →ₗ[F] Relative.Homology F A (q + 1) :=
    ((Relative.complex F A).quotientMap (q + 1)) ∘ₗ
      LinearMap.codRestrict _ (((supportedComplex F A).projection.f (q + 1)) ∘ₗ
        (cycles A (q + 1)).subtype) hC
  have hp (x : cycles A (q + 1)) : p x = 0 ↔ x.1 ∈ boundaries A (q + 1) :=
    relative_class_eq_zero (hC x)
  have hps : Surjective p := fun a => by
    obtain ⟨x, hx, hx', rfl⟩ := exists_cycle_of_relative A (q + 1) a
    exact ⟨⟨x, hx⟩, rfl⟩
  have hZ (φ : Dual F (Chains F X (q + 1))) :
      φ ∈ compactCocycles F A (q + 1) ↔ ∀ x : cycles A (q + 1), p x = 0 → φ x = 0 := by
    refine ⟨fun h x hx =>
      (Wu.isRelCocycle_of (LinearMap.mem_ker.1 h.2) h.1.1) _ ((hp x).1 hx), fun h => ?_⟩
    have hrel : IsRelCocycle A (q + 1) φ := fun c hc =>
      h ⟨c, Wu.boundaries_le_cycles A (q + 1) hc⟩ ((hp _).2 hc)
    exact ⟨⟨hrel.vanishes, univ, isCompact_univ, vanishes_compl_univ F φ⟩,
      hrel.coboundary_eq_zero⟩
  have hB (φ : compactCocycles F A (q + 1)) :
      φ ∈ (compactCoboundaries F A (q + 1)).comap (compactCocycles F A (q + 1)).subtype ↔
        ∀ x : cycles A (q + 1), φ.1 x = 0 := by
    refine ⟨fun h x => ?_, fun h => ?_⟩
    · obtain ⟨ψ, hψ, e⟩ := h
      change coboundary F q ψ = φ.1 at e
      rw [← e]
      exact hψ.1 _ x.2
    · obtain ⟨ψ, hψ, e⟩ := Wu.exists_coboundary_of_cycles (A := A) (u := φ.1)
        fun c hc => h ⟨c, hc⟩
      exact ⟨ψ, ⟨hψ, univ, isCompact_univ, vanishes_compl_univ F ψ⟩, e⟩
  obtain ⟨L, hL, hk⟩ := nonempty_quotient_equiv_dual (cycles A (q + 1)) p hps
    (compactCocycles F A (q + 1)) _ hZ hB
  exact ⟨(Submodule.quotEquivOfEq _ _ hk.symm).trans (LinearMap.quotKerEquivOfSurjective L hL)⟩

lemma cup_zero_eq_comp_capAt {X : Type u} [TopologicalSpace X] (p q n : ℕ) (h : p + q = n)
    (v : Cochain F X p) (φ : Cochain F X q) :
    Wu.cup 0 p q n v φ = v.comp (capAt F p q n h φ) := by
  refine Chains.hom_ext fun s => ?_
  have haw (n : ℕ) : Wu.alexanderWhitney n =
      ∑ j ∈ Finset.range (n + 1), Finsupp.single (List.range (j + 1), List.range' j (n + 1 - j))
        1 := by
    induction n with
    | zero =>
      rw [Finset.sum_range_one]
      rfl
    | succ n ih =>
      change Wu.cone (Wu.face 0 (Wu.alexanderWhitney n)) = _
      rw [ih, map_sum, map_sum, Finset.sum_range_succ' _ (n + 1)]
      have hs (a k : ℕ) : (List.range' a k).map (Wu.shift 0) = List.range' (a + 1) k := by
        rw [show (Wu.shift 0) = fun v => 1 + v from funext fun v => by
          rw [Wu.shift, ite_eq_right (Nat.not_lt_zero v), Nat.add_comm], List.map_add_range',
          Nat.add_comm]
      have hterm (j : ℕ) (hj : j < n + 1) :
          Wu.cone (Wu.face 0 (Finsupp.single (List.range (j + 1), List.range' j (n + 1 - j))
            1)) =
            Finsupp.single (List.range (j + 1 + 1), List.range' (j + 1) (n + 1 + 1 - (j + 1))) 1 +
              if j = 0 then Finsupp.single ([0], List.range (n + 2)) 1 else 0 := by
        have e1 : (List.range (j + 1)).map (Wu.shift 0) = List.range' 1 (j + 1) := by
          rw [List.range_eq_range', hs]
        have e2 : (0 :: List.range' 1 (j + 1)) = List.range (j + 1 + 1) := by
          rw [List.range_eq_range', List.range'_succ (s := 0) (n := j + 1)]
        rw [Wu.face_single, Wu.cone_single, e1, hs, e2, show n + 1 + 1 - (j + 1) = n + 1 - j by
          omega, List.length_range']
        congr 1
        by_cases h0 : j = 0
        · subst h0
          rw [ite_eq_left rfl, ite_eq_left rfl]
          have e3 : (0 :: List.range' (0 + 1) (n + 1 - 0)) = List.range (n + 2) := by
            rw [List.range_eq_range', Nat.zero_add, Nat.sub_zero,
              List.range'_succ (s := 0) (n := n + 1)]
          rw [e3]
        · rw [ite_eq_right (by omega), ite_eq_right h0]
      rw [Finset.sum_congr rfl fun j hj => hterm j (Finset.mem_range.1 hj),
        Finset.sum_add_distrib, Finset.sum_ite_eq' (Finset.range (n + 1)) 0,
        ite_eq_left (Finset.mem_range.2 n.succ_pos),
        show (List.range (0 + 1), List.range' 0 (n + 1 + 1 - 0)) = ([0], List.range (n + 2)) by
          rw [Nat.sub_zero, ← List.range_eq_range']
          rfl]
  rw [Wu.cup, linearExtend_generator, LinearMap.comp_apply, capAt, linearExtend_generator,
    map_smul, smul_eq_mul, mul_comm]
  change Wu.evaluate p q n v φ s (Wu.alexanderWhitney n) = _
  rw [haw, map_sum, Finset.sum_eq_single p]
  · have h1 : Wu.simplexOfList p n (List.range (p + 1)) = LefschetzDuality.frontFace p n (by omega) := by
      refine congrArg vertexMap (funext fun i => Fin.ext ?_)
      change min ((List.range (p + 1)).getD i.val 0) n = i.val
      rw [List.getD_eq_getElem?_getD, List.getElem?_range i.isLt, Option.getD_some]
      exact Nat.min_eq_left (by omega)
    have h2 : Wu.simplexOfList q n (List.range' p (n + 1 - p)) = LefschetzDuality.backFace q n (by omega) := by
      refine congrArg vertexMap (funext fun i => Fin.ext ?_)
      change min ((List.range' p (n + 1 - p)).getD i.val 0) n = n - q + i.val
      rw [List.getD_eq_getElem?_getD, List.getElem?_range' (by omega), Option.getD_some]
      omega
    rw [Wu.evaluate_single, Wu.term, ite_eq_left ⟨by simp, by
      rw [List.length_range']
      omega⟩, h1, h2]
  · intro j _ hj
    rw [Wu.evaluate_single, Wu.term, ite_eq_right]
    rintro ⟨h1, -⟩
    rw [List.length_range] at h1
    omega
  · intro hp
    exact absurd (Finset.mem_range.2 (by omega : p < n + 1)) hp

def homologyEquivOfHomotopyTwo {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (e : ContinuousMap.HomotopyEquiv X Y) (n : ℕ) : Homology F X n ≃ₗ[F] Homology F Y n :=
  LinearEquiv.ofLinearMap (Homology.map F e.toFun n) (Homology.map F e.invFun n)
    (by rw [← Homology.map_comp, Homology.map_eq_of_homotopic F e.right_inv, Homology.map_id])
    (by rw [← Homology.map_comp, Homology.map_eq_of_homotopic F e.left_inv, Homology.map_id])

lemma acyclic_of_relSurj {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {f : C(X, Y)}
    {A : Set X} {B : Set Y} (h : MapsTo f A B) (hf : RelSurj f A B) {d : ℕ} (ha : Acyclic A d) :
    Acyclic B d := fun y hy => by
  obtain ⟨x, hx, e⟩ := hf d y hy
  have := add_mem e (Wu.push_mem_boundaries f h (ha hx))
  rwa [sub_add_cancel] at this

lemma acyclic_of_relInj {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {f : C(X, Y)}
    {A : Set X} {B : Set Y} (h : MapsTo f A B) (hf : RelInj f A B) {d : ℕ} (ha : Acyclic B d) :
    Acyclic A d := fun x hx => hf d x hx (ha (Wu.push_mem_cycles f h hx))

lemma essential_of_relInj {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {f : C(X, Y)}
    {A : Set X} {B : Set Y} (h : MapsTo f A B) (hf : RelInj f A B) {d : ℕ} (he : Essential A d) :
    Essential B d := by
  obtain ⟨x, hx, hxn⟩ := he
  exact ⟨_, Wu.push_mem_cycles f h hx, fun hb => hxn (hf d x hx hb)⟩

lemma essential_of_relSurj {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {f : C(X, Y)}
    {A : Set X} {B : Set Y} (h : MapsTo f A B) (hf : RelSurj f A B) {d : ℕ} (he : Essential B d) :
    Essential A d := by
  obtain ⟨y, hy, hyn⟩ := he
  obtain ⟨x, hx, e⟩ := hf d y hy
  refine ⟨x, hx, fun hb => hyn ?_⟩
  have := add_mem e (Wu.push_mem_boundaries f h hb)
  rwa [sub_add_cancel] at this

section Cell

variable {m : ℕ} {V V' : CompactManifold.{u} (manifoldModel (2 * (m + 2) + 1))}
  {B : CompactManifold.{u} (closedModel (2 * (m + 2)))}
  {T : SurgeryTube V (m + 2 + 1) (m + 2)} {s : Surgery T V'}
  {c : RelativeCobordism V V' B} (τ : SurgeryTrace T s c)

lemma cell_homology :
    (∀ d ≠ m + 3, Acyclic (range τ.handle.old) d) ∧ Small (range τ.handle.old) (m + 3) ∧
      Essential (range τ.handle.old) (m + 3) := by
  let q := m + 2 + 1
  let E' := EuclideanSpace ℝ (Fin q)
  let hb : openUnitBall q ≃ₜ E' := (Homeomorph.unitBall (E := E')).symm
  let e : E' ≃L[ℝ] (Fin q → ℝ) := EuclideanSpace.equiv (Fin q) ℝ
  have hb0 (p : openUnitBall q) : hb p = 0 ↔ (p : E') = 0 := by
    have h0 : ((hb.symm 0 : openUnitBall q) : E') = 0 :=
      OpenPartialHomeomorph.univUnitBall_apply_zero
    constructor
    · intro h
      have e1 : p = hb.symm 0 := (hb.symm_apply_apply p).symm.trans (congrArg hb.symm h)
      rw [e1]
      exact h0
    · intro h
      have e1 : p = hb.symm 0 := Subtype.ext (h.trans h0.symm)
      rw [e1, hb.apply_symm_apply]
  let C := ULift.{u} (HandleCell q q)
  let g : C(C, Wu.Space.{u} q) := ⟨fun p => ⟨e (hb p.down.1)⟩, continuous_uliftUp.comp
    (e.continuous.comp (hb.continuous.comp (continuous_fst.comp continuous_uliftDown)))⟩
  have h00 : (0 : E') ∈ closedBall (0 : E') 1 := mem_closedBall_self zero_le_one
  let g' : C(Wu.Space.{u} q, C) := ⟨fun y => ⟨(hb.symm (e.symm y.down), ⟨0, h00⟩)⟩,
    continuous_uliftUp.comp ((hb.symm.continuous.comp
      (e.symm.continuous.comp continuous_uliftDown)).prodMk continuous_const)⟩
  have hgg' : g.comp g' = ContinuousMap.id _ := ContinuousMap.ext fun y => by
    refine ULift.ext ?_
    change e (hb (hb.symm (e.symm y.down))) = y.down
    rw [hb.apply_symm_apply, e.apply_symm_apply]
  have hg'g (p : C) : g' (g p) = ⟨(p.down.1, ⟨0, h00⟩)⟩ := by
    refine ULift.ext (Prod.ext ?_ rfl)
    change hb.symm (e.symm (e (hb p.down.1))) = p.down.1
    rw [e.symm_apply_apply, hb.symm_apply_apply]
  have hmem (t : I) (v : closedBall (0 : E') 1) : (t : ℝ) • v.1 ∈ closedBall (0 : E') 1 := by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg t.2.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) t.2.2).trans (mem_closedBall_zero_iff.1 v.2)
  let H (t : I) (p : C) : C := ⟨(p.down.1, ⟨(t : ℝ) • p.down.2.1, hmem t p.down.2⟩)⟩
  have hH : Continuous fun z : I × C => H z.1 z.2 := by
    have h : Continuous fun z : I × C => z.2.down := continuous_uliftDown.comp continuous_snd
    refine continuous_uliftUp.comp ((continuous_fst.comp h).prodMk (Continuous.subtype_mk ?_ _))
    exact (continuous_subtype_val.comp continuous_fst).smul
      (continuous_subtype_val.comp (continuous_snd.comp h))
  have hH0 (p : C) : H 0 p = g' (g p) := by
    rw [hg'g]
    exact ULift.ext (Prod.ext rfl (Subtype.ext (zero_smul ℝ _)))
  have hH1 (p : C) : H 1 p = p := ULift.ext (Prod.ext rfl (Subtype.ext (one_smul ℝ _)))
  have hq : (inducedMap F g).QuasiIso := by
    refine Homology.quasiIso_of_homotopy_inverse F g g' ?_ (hgg' ▸ ContinuousMap.Homotopic.refl _)
    exact ⟨{ toFun := fun z => H z.1 z.2, continuous_toFun := hH
             map_zero_left := hH0, map_one_left := hH1 }⟩
  let A' : Set C := {p | p.down ∈ puncturedCells q q}
  have hA' (p : C) : p ∈ A' ↔ (p.down.1 : E') ≠ 0 := Iff.rfl
  have ho (y : Wu.Space.{u} q) : y ∈ Wu.outside 0 0 ↔ y.down ≠ 0 := by
    change 0 < ‖y.down - 0‖ ↔ _
    rw [sub_zero, norm_pos_iff]
  have hm : MapsTo g A' (Wu.outside.{u} (0 : Fin q → ℝ) 0) := fun p hp => by
    rw [ho]
    change e (hb p.down.1) ≠ 0
    rw [Ne, e.map_eq_zero_iff, hb0]
    exact hp
  let gA : C(A', Wu.outside.{u} (0 : Fin q → ℝ) 0) :=
    ⟨fun p => ⟨g p.1, hm p.2⟩, (g.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hm' : MapsTo g' (Wu.outside.{u} (0 : Fin q → ℝ) 0) A' := fun y hy => by
    change (hb.symm (e.symm y.down) : E') ≠ 0
    rw [Ne, ← hb0, hb.apply_symm_apply, e.symm.map_eq_zero_iff]
    exact (ho y).1 hy
  let gA' : C(Wu.outside.{u} (0 : Fin q → ℝ) 0, A') :=
    ⟨fun y => ⟨g' y.1, hm' y.2⟩, (g'.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hHm (t : I) (p : A') : H t p.1 ∈ A' := p.2
  have hqA : (inducedMap F gA).QuasiIso := by
    refine Homology.quasiIso_of_homotopy_inverse F gA gA' ?_ ?_
    · refine ⟨{ toFun := fun z => ⟨H z.1 z.2.1, hHm z.1 z.2⟩
                continuous_toFun := (hH.comp (continuous_fst.prodMk
                  (continuous_subtype_val.comp continuous_snd))).subtype_mk _
                map_zero_left := fun p => Subtype.ext (hH0 p.1)
                map_one_left := fun p => Subtype.ext (hH1 p.1) }⟩
    · have h : gA.comp gA' = ContinuousMap.id _ := ContinuousMap.ext fun y =>
        Subtype.ext (DFunLike.congr_fun hgg' y.1)
      rw [h]
  obtain ⟨hs1, hi1⟩ := Wu.relIso_of_quasiIso hm hq hqA rfl
  have hf := isOpenEmbedding_cellMap τ.handle
  let f : C(C, c.total) := ⟨cellMap τ.handle ∘ ULift.down, hf.continuous.comp continuous_uliftDown⟩
  have hfo : IsOpenEmbedding f := hf.comp Homeomorph.ulift.isOpenEmbedding
  let U : Set c.total := range τ.handle.old
  have hU : IsOpen U := τ.handle.old_isSmoothOpenEmbedding.isOpenEmbedding.isOpen_range
  have hcover : range f ∪ U = univ := by
    have e1 : range f = range (cellMap τ.handle) :=
      ULift.down_surjective.range_comp (cellMap τ.handle)
    rw [e1, union_comm]
    exact range_old_union_range_cellMap τ.handle
  have hpre : f ⁻¹' U = A' := by
    ext p
    exact cellMap_mem_range_old τ.handle p.down
  obtain ⟨hs2, hi2⟩ := Wu.excision_relSurj_relInj hU hfo hcover
  rw [hpre] at hs2 hi2
  have hm2 : MapsTo f A' U := fun p hp => hpre.ge hp
  obtain ⟨h1, h2, h3⟩ := Wu.outside_essential_acyclic.{u} (M := q) 0 one_pos
  obtain ⟨hs0, hi0⟩ := Wu.relIso_outside.{u} (M := q) 0 le_rfl zero_le_one
  have hm0 : MapsTo (ContinuousMap.id (Wu.Space.{u} q)) (Wu.outside 0 1) (Wu.outside 0 0) :=
    fun y (hy : 1 < ‖y.down - 0‖) => zero_lt_one.trans hy
  have o1 := essential_of_relInj hm0 hi0 h1
  have o2 := h2.of_relSurj hm0 hs0
  have o3 (d : ℕ) (hd : d ≠ q) := acyclic_of_relSurj hm0 hs0 (h3 d hd)
  have a1 := essential_of_relSurj hm hs1 o1
  have a2 := o2.of_relInj hm hi1
  have a3 (d : ℕ) (hd : d ≠ q) := acyclic_of_relInj hm hi1 (o3 d hd)
  exact ⟨fun d hd => acyclic_of_relSurj hm2 hs2 (a3 d hd), a2.of_relSurj hm2 hs2,
    essential_of_relInj hm2 hi2 a1⟩

end Cell

lemma finrank_of_cover {Z : Type u} [TopologicalSpace Z] {P Q : Set Z} (hP : IsOpen P)
    (hQ : IsOpen Q) (hc : P ∪ Q = univ) (d : ℕ)
    (h1 : ∀ w ∈ (singularComplex F (Subtype.val ⁻¹' P : Set Q)).cycles (d + 1),
      w ∈ (singularComplex F (Subtype.val ⁻¹' P : Set Q)).boundaries (d + 1))
    (h0 : ∀ w ∈ (singularComplex F (Subtype.val ⁻¹' P : Set Q)).cycles d,
      w ∈ (singularComplex F (Subtype.val ⁻¹' P : Set Q)).boundaries d)
    [Module.Finite F (Homology F P (d + 1))] [Module.Finite F (Homology F Q (d + 1))] :
    Module.Finite F (Homology F Z (d + 1)) ∧
      finrank F (Homology F Z (d + 1)) =
        finrank F (Homology F P (d + 1)) + finrank F (Homology F Q (d + 1)) := by
  let f : C(Q, Z) := ⟨Subtype.val, continuous_subtype_val⟩
  have hf : IsOpenEmbedding f := hQ.isOpenEmbedding_subtypeVal
  have hcover : range f ∪ P = univ := by
    rw [show range f = Q from Subtype.range_val, union_comm, hc]
  obtain ⟨hs, hi⟩ := Wu.excision_relSurj_relInj hP hf hcover
  let R : Set Q := f ⁻¹' P
  let ι : C(R, Q) := Chains.inclusion R
  let iP : C(P, Z) := Chains.inclusion P
  have hfR (c : Chains F R (d + 1)) : push F f (d + 1) (push F ι (d + 1) c) ∈
      supportedIn F P (d + 1) :=
    Wu.push_supported f (fun _ h => h) (push_inclusion_mem F R c)
  have hfR2 (c : Chains F R (d + 1 + 1)) : push F f (d + 1 + 1) (push F ι (d + 1 + 1) c) ∈
      supportedIn F P (d + 1 + 1) :=
    Wu.push_supported f (fun _ h => h) (push_inclusion_mem F R c)
  have lift (k : ℕ) (a : Chains F Q (k + 1)) (ha : boundary F k a ∈ supportedIn F R k)
      (hR : ∀ w ∈ (singularComplex F R).cycles k, w ∈ (singularComplex F R).boundaries k) :
      ∃ y : Chains F R (k + 1), boundary F k (a - push F ι (k + 1) y) = 0 := by
    rw [← range_push_inclusion] at ha
    obtain ⟨w, hw⟩ := ha
    have hwc : (show (singularComplex F R).M k from w) ∈ (singularComplex F R).cycles k := by
      cases k with
      | zero => exact Complex.mem_cycles_zero _ _
      | succ k =>
        change boundary F k w = 0
        refine injective_push F ι Subtype.val_injective k ?_
        rw [push_boundary, hw, map_zero]
        exact Wu.boundary_boundary k a
    obtain ⟨y, hy⟩ := hR w hwc
    change boundary F k y = w at hy
    change Chains F R (k + 1) at y
    refine ⟨y, ?_⟩
    rw [map_sub, ← push_boundary, hy, hw, sub_self]
  let Φ : Homology F P (d + 1) × Homology F Q (d + 1) →ₗ[F] Homology F Z (d + 1) :=
    (Homology.map F iP (d + 1)).coprod (Homology.map F f (d + 1))
  have hΦ (α : (singularComplex F P).cycles (d + 1)) (β : (singularComplex F Q).cycles (d + 1)) :
      Φ ((singularComplex F P).cycleClass α.1 α.2, (singularComplex F Q).cycleClass β.1 β.2) =
        (singularComplex F Z).cycleClass (push F iP (d + 1) α.1 + push F f (d + 1) β.1)
          (add_mem ((inducedMap F iP).maps_cycles α.2) ((inducedMap F f).maps_cycles β.2)) := by
    rfl
  have hsurj : Surjective Φ := fun a => by
    obtain ⟨z, hz, rfl⟩ := (singularComplex F Z).exists_representative (d + 1) a
    change boundary F d z = 0 at hz
    have hzP : (show Chains F Z (d + 1) from z) ∈ cycles P (d + 1) := by
      rw [Wu.mem_cycles_succ, hz]
      exact zero_mem _
    obtain ⟨x, hx, e⟩ := hs (d + 1) z hzP
    obtain ⟨y, hy⟩ := lift d x hx h0
    obtain ⟨g, a0, ha0, eg⟩ := Wu.mem_boundaries.1 e
    let x' := x - push F ι (d + 1) y
    let α0 := a0 + push F f (d + 1) (push F ι (d + 1) y)
    have hα0 : α0 ∈ supportedIn F P (d + 1) := add_mem ha0 (hfR y)
    have ez : (show Chains F Z (d + 1) from z) =
        α0 + push F f (d + 1) x' + boundary F (d + 1) g := by
      have e1 : (show Chains F Z (d + 1) from z) =
          boundary F (d + 1) g + a0 + push F f (d + 1) x :=
        (sub_add_cancel _ _).symm.trans (congrArg (· + push F f (d + 1) x) eg.symm)
      rw [e1]
      simp only [α0, x', map_sub]
      abel
    have hα0c : boundary F d α0 = 0 := by
      have e2 : α0 = (show Chains F Z (d + 1) from z) - push F f (d + 1) x' -
          boundary F (d + 1) g := by
        rw [ez]
        abel
      rw [e2, map_sub, map_sub, ← push_boundary, Wu.boundary_boundary]
      change boundary F d z - push F f d (boundary F d x') - 0 = 0
      rw [hz, hy, map_zero, sub_zero, sub_zero]
    rw [← range_push_inclusion] at hα0
    obtain ⟨α, hα⟩ := hα0
    have hαc : (show (singularComplex F P).M (d + 1) from α) ∈
        (singularComplex F P).cycles (d + 1) := by
      change boundary F d α = 0
      refine injective_push F iP Subtype.val_injective d ?_
      rw [push_boundary, map_zero]
      exact (congrArg (boundary F d) hα).trans hα0c
    refine ⟨((singularComplex F P).cycleClass α hαc, (singularComplex F Q).cycleClass x' hy), ?_⟩
    refine (hΦ ⟨α, hαc⟩ ⟨x', hy⟩).trans
      (((singularComplex F Z).cycleClass_eq_iff _ _).2 ⟨-g, ?_⟩)
    change boundary F (d + 1) (-g) = push F iP (d + 1) α + push F f (d + 1) x' -
      (show Chains F Z (d + 1) from z)
    rw [map_neg, show push F iP (d + 1) α = α0 from hα]
    rw [ez]
    abel
  have hinj : Injective Φ := by
    refine (injective_iff_map_eq_zero _).2 fun p hp => ?_
    obtain ⟨α, hα, hα'⟩ := (singularComplex F P).exists_representative (d + 1) p.1
    obtain ⟨β, hβ, hβ'⟩ := (singularComplex F Q).exists_representative (d + 1) p.2
    have ep : p = ((singularComplex F P).cycleClass α hα, (singularComplex F Q).cycleClass β hβ) :=
      Prod.ext hα'.symm hβ'.symm
    rw [ep, hΦ ⟨α, hα⟩ ⟨β, hβ⟩] at hp
    obtain ⟨g, hg⟩ := ((singularComplex F Z).cycleClass_eq_zero_iff _).1 hp
    change boundary F (d + 1) g = push F iP (d + 1) α + push F f (d + 1) β at hg
    change Chains F Z (d + 1 + 1) at g
    change Chains F P (d + 1) at α
    change Chains F Q (d + 1) at β
    change boundary F d α = 0 at hα
    change boundary F d β = 0 at hβ
    have hPα : push F iP (d + 1) α ∈ supportedIn F P (d + 1) := push_inclusion_mem F P α
    have hfβ : push F f (d + 1) β ∈ boundaries P (d + 1) := by
      refine Wu.mem_boundaries.2 ⟨g, -push F iP (d + 1) α, neg_mem hPα, ?_⟩
      rw [hg]
      abel
    have hβc : (show Chains F Q (d + 1) from β) ∈ cycles R (d + 1) := by
      rw [Wu.mem_cycles_succ, hβ]
      exact zero_mem _
    obtain ⟨e1, y, hy, ey⟩ := Wu.mem_boundaries.1 (hi (d + 1) β hβc hfβ)
    rw [← range_push_inclusion] at hy
    obtain ⟨y0, rfl⟩ := hy
    have hy0 : (show (singularComplex F R).M (d + 1) from y0) ∈
        (singularComplex F R).cycles (d + 1) := by
      change boundary F d y0 = 0
      refine injective_push F ι Subtype.val_injective d ?_
      have e2 : push F ι (d + 1) y0 =
          (show Chains F Q (d + 1) from β) - boundary F (d + 1) e1 := eq_sub_of_add_eq' ey
      rw [push_boundary, e2, map_sub, Wu.boundary_boundary, sub_zero, map_zero]
      exact hβ
    obtain ⟨y1, hy1⟩ := h1 y0 hy0
    change boundary F (d + 1) y1 = y0 at hy1
    change Chains F R (d + 1 + 1) at y1
    let e2 := e1 + push F ι (d + 1 + 1) y1
    have eβ : boundary F (d + 1) e2 = (show Chains F Q (d + 1) from β) := by
      simp only [e2]
      rw [map_add, ← push_boundary, hy1]
      exact ey
    let e'' := (show Chains F Z (d + 1 + 1) from g) - push F f (d + 1 + 1) e2
    have he'' : boundary F (d + 1) e'' = push F iP (d + 1) α := by
      simp only [e'']
      rw [map_sub, ← push_boundary, eβ]
      change boundary F (d + 1) g - push F f (d + 1) β = _
      rw [hg, add_sub_cancel_right]
    have he''c : e'' ∈ cycles P (d + 1 + 1) := by
      rw [Wu.mem_cycles_succ, he'']
      exact hPα
    obtain ⟨w, hw, ew⟩ := hs (d + 1 + 1) e'' he''c
    obtain ⟨g2, h2, hh2, eg2⟩ := Wu.mem_boundaries.1 ew
    obtain ⟨w1, hw1⟩ := lift (d + 1) w hw h1
    let βP := push F f (d + 1 + 1) (push F ι (d + 1 + 1) w1) + h2
    have hβP : βP ∈ supportedIn F P (d + 1 + 1) := add_mem (hfR2 w1) hh2
    have eα : boundary F (d + 1) βP = push F iP (d + 1) α := by
      have e3 : e'' = boundary F (d + 1 + 1) g2 + h2 + push F f (d + 1 + 1) w := by
        rw [eg2, sub_add_cancel]
      have e4 : boundary F (d + 1) w =
          boundary F (d + 1) (push F ι (d + 1 + 1) w1) := by
        rw [← sub_eq_zero, ← map_sub]
        exact hw1
      rw [← he'', e3, map_add (boundary F (d + 1)), map_add (boundary F (d + 1)),
        map_add (boundary F (d + 1)), Wu.boundary_boundary, zero_add, ← push_boundary F f (d + 1) w, e4, push_boundary]
      exact add_comm _ _
    rw [← range_push_inclusion] at hβP
    obtain ⟨βP', hβP'⟩ := hβP
    have h3 : boundary F (d + 1) βP' = α := by
      refine injective_push F iP Subtype.val_injective (d + 1) ?_
      rw [push_boundary]
      exact (congrArg (boundary F (d + 1)) hβP').trans eα
    rw [ep]
    exact Prod.ext (((singularComplex F P).cycleClass_eq_zero_iff hα).2 ⟨βP', h3⟩)
      (((singularComplex F Q).cycleClass_eq_zero_iff hβ).2 ⟨e2, eβ⟩)
  let Φe := LinearEquiv.ofBijective Φ ⟨hinj, hsurj⟩
  refine ⟨Module.Finite.equiv Φe, ?_⟩
  rw [← Φe.finrank_eq, finrank_prod]

lemma inclusion_subspaceMap {X : Type u} [TopologicalSpace X] (Z : Set X) (n : ℕ)
    (w : Homology F Z n) :
    (supportedComplex F Z).inclusion.homologyMap n ((subspaceMap F Z).homologyMap n w) =
      Homology.map F (Chains.inclusion Z) n w := by
  obtain ⟨q, hq, rfl⟩ := (singularComplex F Z).exists_representative n w
  rfl

theorem card_doubles_surgery_ne {m : ℕ} (hm : 1 ≤ m)
    (M : OrientedHomotopySphere.{u} (2 * (m + 2))) (V : Filling (m + 2) M.toCompactManifold)
    (h : IsConnectedBelow (m + 2) V.total) [Finite V.homology]
    {T : SurgeryTube V.total (m + 2 + 1) (m + 2)}
    {W : CompactManifold.{u} (manifoldModel (2 * (m + 2) + 1))} (s : Surgery T W)
    (hW : IsConnectedBelow (m + 2) W)
    {B : CompactManifold.{u} (closedModel (2 * (m + 2)))} (c : RelativeCobordism V.total W B)
    (τ : SurgeryTrace T s c) (η : ProjectionBundle c.total) (n : ℕ) (ha : η.amb = 0)
    (hr : η.rank = 0) (Gs : StableFraming (cobordismModel (2 * (m + 2) + 1)) η n) :
    Nat.card (integralHomology (TopCat.of W) (m + 2) ⧸
        doubles (integralHomology (TopCat.of W) (m + 2))) ≠
      Nat.card (V.homology ⧸ doubles V.homology) := by
  have := h.1
  have := hW.1
  have : SimplyConnectedSpace V.total :=
    EvenSurgery.simplyConnectedSpace_of_subsingleton_pi (h.2 1 one_pos (by omega))
  have : SimplyConnectedSpace W :=
    EvenSurgery.simplyConnectedSpace_of_subsingleton_pi (hW.2 1 one_pos (by omega))
  have := simplyConnectedSpace_trace τ
  have hsph : PathConnectedSpace M.space := pathConnectedSpace_homotopySphere (by omega) M
  have : PathConnectedSpace M.toCompactManifold := hsph
  have : Nonempty M.toCompactManifold := inferInstanceAs (Nonempty M.space)
  have hZ (X : Type u) [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
      (hX : IsConnectedBelow (m + 2) X) :
      Subsingleton (Homology ℤ X (m + 1)) := by
    have := hX.1
    exact EvenSurgery.subsingleton_homology_of_homotopyGroup (m + 2) hX.2 m (by omega)
  obtain ⟨β', -⟩ := exists_boundaryParametrization V.boundary s
  have : Finite (integralHomology (TopCat.of V.total) (m + 2)) :=
    inferInstanceAs (Finite V.homology)
  have := fg_integralHomology_of_boundary β' (m + 2)
  obtain ⟨hfV, hcV⟩ := card_quotient_doubles_eq_two_pow (X := V.total) (m + 1) (hZ _ h)
  obtain ⟨hfW, hcW⟩ := card_quotient_doubles_eq_two_pow (X := W) (m + 1) (hZ _ hW)
  obtain ⟨-, hfV1, hV1⟩ := finrank_homology_filling M V h
  have hfVa : Module.Finite F (Homology F V.total (m + 2)) := hfV
  have hfWb : Module.Finite F (Homology F W (m + 2)) := hfW
  have hfVk : Module.Finite F (Homology F V.total (m + 2 + 1)) := hfV1
  set a := finrank F (Homology F V.total (m + 2)) with hadef
  set b := finrank F (Homology F W (m + 2)) with hbdef
  have hab : a ≠ b := by
    obtain ⟨φ⟩ : Nonempty (M.toCompactManifold ≃ₜ B) := by
      obtain ⟨d, -⟩ := EvenSurgery.Closing.exists_diffeomorph_of_boundaryParametrization
        V.boundary c.boundary₀
      exact ⟨d.toHomeomorph⟩
    have hB (i : ℕ) (h0 : 0 < i) (hi : i < 2 * (m + 2)) : Subsingleton (Homology F B i) := by
      have := hsph
      have hM := subsingleton_homology_two (X := M.space) (2 * (m + 2))
        (fun j h0 hj => EvenSurgery.subsingleton_homology_of_homotopySphere M (j := j) h0 hj)
        i h0 hi
      have : Subsingleton (Homology F M.toCompactManifold.carrier i) := hM
      exact (homologyEquivOfHomotopyTwo φ.toHomotopyEquiv i).symm.injective.subsingleton
    obtain ⟨P, Q, hP, hQ, hPQ, ⟨eP⟩, ⟨eQ⟩, ⟨eI⟩⟩ := exists_cover_cobordismBoundary c
    let R : Set Q := Subtype.val ⁻¹' P
    let eR : R ≃ₜ (P ∩ Q : Set (cobordismBoundary c)) :=
      { toFun := fun x => ⟨x.1.1, x.2, x.1.2⟩
        invFun := fun x => ⟨⟨x.1, x.2.2⟩, x.2.1⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun :=
          (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
        continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
    have hR (i : ℕ) (h0 : 0 < i) (hi : i < 2 * (m + 2)) :
        ∀ w ∈ (singularComplex F R).cycles i, w ∈ (singularComplex F R).boundaries i := by
      have := hB i h0 hi
      have : Subsingleton (Homology F R i) :=
        (homologyEquivOfHomotopyTwo (eR.toHomotopyEquiv.trans eI) i).injective.subsingleton
      exact ((singularComplex F R).subsingleton_homology_iff i).1 this
    have eqP := homologyEquivOfHomotopyTwo eP (m + 2)
    have eqQ := homologyEquivOfHomotopyTwo eQ (m + 2)
    have : Module.Finite F (Homology F P (m + 2)) := Module.Finite.equiv eqP.symm
    have : Module.Finite F (Homology F Q (m + 2)) := Module.Finite.equiv eqQ.symm
    obtain ⟨hfA, hA⟩ := finrank_of_cover hP hQ hPQ (m + 1) (hR (m + 2) (by omega) (by omega))
      (hR (m + 1) (by omega) (by omega))
    rw [eqP.finrank_eq, eqQ.finrank_eq, ← hadef, ← hbdef] at hA
    let A : Set c.total := cobordismBoundary c
    let N := singularComplex F c.total
    have hcol : IsCollaredManifold (2 * (m + 2) + 1) A :=
      isCollaredManifold_boundary_cobordism (m := 2 * (m + 2)) c.total
    obtain ⟨z, hz⟩ := exists_isFundamentalChain_of_simplyConnected hcol
    obtain ⟨D, hD⟩ := exists_lefschetzDuality_relative F hcol hz (m + 3) (m + 3) (by omega)
    let ζ : Chains F c.total (2 * (m + 2) + 1 + 1) := intCast F (2 * (m + 2) + 1 + 1) z
    have hζ : ζ ∈ cycles A (2 * (m + 2) + 1 + 1) := by
      rw [Wu.mem_cycles_succ]
      have h1 := hz.boundary_mem
      rw [← range_push_inclusion] at h1
      obtain ⟨d, hd⟩ := h1
      have e : boundary F (2 * (m + 2) + 1) ζ =
          push F (Chains.inclusion A) (2 * (m + 2) + 1)
            (intCast F (2 * (m + 2) + 1) d) := by
        rw [← intCast_push, hd, intCast_boundary]
      rw [e]
      exact push_inclusion_mem F A _
    let cap (φ : Cochain F c.total (m + 3)) : Chains F c.total (m + 3) :=
      capAt F (m + 3) (m + 3) (2 * (m + 2) + 1 + 1) (by omega) φ ζ
    let β (ψ φ : Cochain F c.total (m + 3)) : F :=
      Wu.cup 0 (m + 3) (m + 3) (2 * (m + 2) + 1 + 1) ψ φ ζ
    have hβ (ψ φ : Cochain F c.total (m + 3)) : β ψ φ = ψ (cap φ) :=
      LinearMap.congr_fun (cup_zero_eq_comp_capAt (m + 3) (m + 3) _ (by omega) ψ φ) ζ
    have hco (φ : compactCocycles F A (m + 3)) : IsRelCocycle A (m + 3) φ.1 :=
      Wu.isRelCocycle_of (LinearMap.mem_ker.1 φ.2.2) φ.2.1.1
    have hmk (φ : Cochain F c.total (m + 3)) (hφ : IsRelCocycle A (m + 3) φ) :
        φ ∈ compactCocycles F A (m + 3) :=
      ⟨⟨hφ.vanishes, univ, isCompact_univ, vanishes_compl_univ F φ⟩, hφ.coboundary_eq_zero⟩
    have hW0 (φ : Cochain F c.total (m + 3)) (hφ : IsRelCocycle A (m + 3) φ) : β φ φ = 0 := by
      have hv := Wu.vanishing_cobordism c η n ha hr Gs φ hφ (2 * (m + 2) + 1 + 1) (by omega) ζ hζ
      rw [show m + 3 - (m + 3) = 0 by omega, Wu.square, hφ.coboundary_eq_zero,
        Wu.cup_zero_right, add_zero] at hv
      exact hv
    have hsymm (ψ φ : Cochain F c.total (m + 3)) (hψ : IsRelCocycle A (m + 3) ψ)
        (hφ : IsRelCocycle A (m + 3) φ) : β ψ φ = β φ ψ := by
      have h0 := hW0 (ψ + φ) fun x hx => by
        rw [LinearMap.add_apply, hψ x hx, hφ x hx, add_zero]
      have e : β (ψ + φ) (ψ + φ) = β ψ ψ + β ψ φ + (β φ ψ + β φ φ) := by
        change Wu.cup 0 (m + 3) (m + 3) (2 * (m + 2) + 1 + 1) (ψ + φ) (ψ + φ) ζ = _
        rw [Wu.cup_add_left, Wu.cup_add_right, Wu.cup_add_right]
        rfl
      rw [e, hW0 ψ hψ, hW0 φ hφ, zero_add, add_zero] at h0
      exact (CharTwo.add_eq_zero.1 h0)
    let xc (y : N.cycles (m + 3)) : Chains F c.total (m + 3) := y.1
    have hdual (x : N.cycles (m + 3)) : ∃ φ : compactCocycles F A (m + 3), ∃ e,
        boundary F (m + 3) e = (show Chains F c.total (m + 3) from (xc x)) - cap φ.1 := by
      obtain ⟨φ, hφ⟩ := Submodule.Quotient.mk_surjective _ (D.symm (N.cycleClass (xc x) x.2))
      obtain ⟨hc, e⟩ := hD φ
      have e1 : intCast F (2 * (m + 2) + 1 + 1) z = ζ := rfl
      have e2 : N.cycleClass (xc x) x.2 = N.cycleClass _ hc := by
        rw [← e, show compactClass F φ = D.symm (N.cycleClass (xc x) x.2) from hφ,
          D.apply_symm_apply]
      obtain ⟨g, hg⟩ := (N.cycleClass_eq_iff _ _).1 e2
      exact ⟨φ, g, hg⟩
    obtain ⟨hac, hsm, hes⟩ := cell_homology τ
    let U : Set c.total := range τ.handle.old
    let eU : ContinuousMap.HomotopyEquiv U V.total :=
      (oldEquiv τ.handle).symm.toHomotopyEquiv.trans (complementEquiv τ)
    have : Subsingleton (Relative.Homology F U (m + 2)) :=
      subsingleton_relative_of_acyclic (hac (m + 2) (by omega))
    have : Subsingleton (Relative.Homology F U (m + 2 + 1 + 1)) :=
      subsingleton_relative_of_acyclic (hac _ (by omega))
    have hrel1 : finrank F (Relative.Homology F U (m + 2 + 1)) = 1 :=
      finrank_relative_of_small hsm hes
    have : Module.Finite F (Relative.Homology F U (m + 2 + 1)) :=
      Module.finite_of_finrank_eq_succ hrel1
    let SU := (supportedComplex F U).shortExact
    let eVU (j : ℕ) : Homology F V.total j ≃ₗ[F]
        (supportedComplex F U).complex.Homology j :=
      (homologyEquivOfHomotopyTwo eU j).symm.trans (LinearEquiv.ofBijective _
        (quasiIso_subspaceMap F U j))
    let i1 := (supportedComplex F U).inclusion.homologyMap (m + 2 + 1)
    let i0 := (supportedComplex F U).inclusion.homologyMap (m + 2)
    let p1 := (supportedComplex F U).projection.homologyMap (m + 2 + 1)
    let δ1 := SU.connecting (m + 2)
    have : Module.Finite F ((supportedComplex F U).complex.Homology (m + 2 + 1)) :=
      Module.Finite.equiv (eVU _)
    have : Module.Finite F ((supportedComplex F U).complex.Homology (m + 2)) :=
      Module.Finite.equiv (eVU _)
    have hi1 : Injective i1 := by
      refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
      obtain ⟨y, rfl⟩ := (SU.exact_left (m + 2 + 1) x).1 hx
      rw [Subsingleton.elim y 0, map_zero]
    have hi0 : Surjective i0 := fun x =>
      (SU.exact_middle (m + 2) x).1 (Subsingleton.elim _ _)
    have hk1 : LinearMap.ker p1 = LinearMap.range i1 :=
      LinearMap.exact_iff.1 (SU.exact_middle (m + 2 + 1))
    have hk2 : LinearMap.ker δ1 = LinearMap.range p1 :=
      LinearMap.exact_iff.1 (SU.exact_right (m + 2))
    have hk3 : LinearMap.ker i0 = LinearMap.range δ1 :=
      LinearMap.exact_iff.1 (SU.exact_left (m + 2))
    have hfinN : Module.Finite F (N.Homology (m + 2 + 1)) := by
      have : Module.Finite F (LinearMap.ker p1) := by
        rw [hk1]
        infer_instance
      have : Module.Finite F (N.Homology (m + 2 + 1) ⧸ LinearMap.ker p1) :=
        Module.Finite.equiv p1.quotKerEquivRange.symm
      exact Module.Finite.of_submodule_quotient (LinearMap.ker p1)
    have hfinN0 : Module.Finite F (N.Homology (m + 2)) := Module.Finite.of_surjective i0 hi0
    have hN1 : finrank F (N.Homology (m + 2 + 1)) =
        a + finrank F (LinearMap.range p1) := by
      rw [← LinearMap.finrank_range_add_finrank_ker p1, hk1,
        LinearMap.finrank_range_of_inj hi1, ← (eVU _).finrank_eq, hV1, add_comm]
    have hN0 : finrank F (N.Homology (m + 2)) + finrank F (LinearMap.range δ1) = a := by
      have h1 := LinearMap.finrank_range_add_finrank_ker i0
      rw [hk3, LinearMap.range_eq_top.2 hi0, finrank_top] at h1
      rw [h1, ← (eVU _).finrank_eq]
    have hrk : finrank F (LinearMap.range δ1) + finrank F (LinearMap.range p1) = 1 := by
      have h1 := LinearMap.finrank_range_add_finrank_ker δ1
      rwa [hk2, hrel1] at h1
    obtain ⟨x0, hx0⟩ : ∃ x0 : N.cycles (m + 3),
        ∀ x : N.cycles (m + 3), ∃ t : F, ∃ v : (singularComplex F V.total).cycles (m + 3), ∃ e,
          boundary F (m + 3) e = (xc x) - t • (xc x0) - push F ⟨c.lower,
            c.lower_isSmoothEmbedding.isEmbedding.continuous⟩ (m + 3) v.1 := by
      let lo : C(V.total, c.total) :=
        ⟨c.lower, c.lower_isSmoothEmbedding.isEmbedding.continuous⟩
      obtain ⟨x0, hx0⟩ : ∃ x0 : N.cycles (m + 3),
          ∀ x : N.cycles (m + 3), ∃ t : F, p1 (N.cycleClass (xc x) x.2) =
            t • p1 (N.cycleClass (xc x0) x0.2) := by
        by_cases h0 : ∀ x : N.cycles (m + 3), p1 (N.cycleClass (xc x) x.2) = 0
        · exact ⟨0, fun x => ⟨0, by rw [h0 x, zero_smul]⟩⟩
        obtain ⟨x0, hx0⟩ := not_forall.1 h0
        refine ⟨x0, fun x => ?_⟩
        obtain ⟨t, ht⟩ := (finrank_eq_one_iff_of_nonzero' _ hx0).1 hrel1
          (p1 (N.cycleClass (xc x) x.2))
        exact ⟨t, ht.symm⟩
      refine ⟨x0, fun x => ?_⟩
      obtain ⟨t, ht⟩ := hx0 x
      have hker : N.cycleClass (xc x) x.2 - t • N.cycleClass (xc x0) x0.2 ∈ LinearMap.ker p1 := by
        rw [LinearMap.mem_ker, map_sub, map_smul, ht, sub_self]
      rw [hk1] at hker
      obtain ⟨u, hu⟩ := hker
      obtain ⟨v', hv'⟩ := (eVU (m + 3)).surjective u
      obtain ⟨v, hv, rfl⟩ := (singularComplex F V.total).exists_representative (m + 3) v'
      have hlo : i1 (eVU (m + 3) ((singularComplex F V.total).cycleClass v hv)) =
          N.cycleClass _ ((inducedMap F lo).maps_cycles hv) := by
        let g : C(V.total, U) :=
          ((oldEquiv τ.handle).symm.toHomotopyEquiv.trans (complementEquiv τ)).invFun
        have hg : (Chains.inclusion U).comp g = lo := by
          refine ContinuousMap.ext fun y => ?_
          have h0 : ((y, 0) : V.total × I) ∈ τ.tube.complement :=
            τ.mem_complement y 0 (by norm_num)
          exact (τ.lower_eq y h0).symm
        refine (inclusion_subspaceMap U (m + 3) (Homology.map F g (m + 3)
          ((singularComplex F V.total).cycleClass v hv))).trans ?_
        have e1 : N.cycleClass _ ((inducedMap F lo).maps_cycles hv) =
            Homology.map F lo (m + 3) ((singularComplex F V.total).cycleClass v hv) := rfl
        rw [e1, ← hg, Homology.map_comp]
        rfl
      rw [← hv', hlo] at hu
      have e : N.cycleClass (xc x) x.2 - t • N.cycleClass (xc x0) x0.2 =
          N.cycleClass ((xc x) - t • (xc x0)) (sub_mem x.2 (Submodule.smul_mem _ t x0.2)) := rfl
      rw [e] at hu
      obtain ⟨g, hg⟩ := (N.cycleClass_eq_iff _ _).1 hu.symm
      exact ⟨t, ⟨v, hv⟩, g, hg⟩
    have hψ (ψ : Cochain F c.total (m + 3)) (hψ : IsRelCocycle A (m + 3) ψ)
        (x : N.cycles (m + 3)) :
        ∃ t : F, ψ (xc x) = t * ψ (xc x0) := by
      obtain ⟨t, v, e, he⟩ := hx0 x
      refine ⟨t, ?_⟩
      have h1 : ψ (boundary F (m + 3) e) = 0 := hψ _ (Wu.boundary_mem_boundaries A _ _)
      have h2 : ψ (push F ⟨c.lower, c.lower_isSmoothEmbedding.isEmbedding.continuous⟩ (m + 3)
          v.1) = 0 := by
        refine hψ.vanishes _ (Wu.push_supported _ (A := univ) (fun y _ => ?_)
          (mem_supportedIn_univ _))
        change c.lower y ∈ (cobordismModel (2 * (m + 2) + 1)).boundary c.total
        rw [c.boundary_total]
        exact Or.inl (Or.inl (mem_range_self y))
      rw [he, map_sub, map_sub, map_smul, h2, sub_zero, sub_eq_zero] at h1
      exact h1
    have hzero (x : N.cycles (m + 3)) : (xc x) ∈ boundaries A (m + 3) := by
      by_contra hx
      obtain ⟨ψ, hψx, hψk⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hx inferInstance
      have hψr : IsRelCocycle A (m + 3) ψ := fun y hy => by
        have h1 : ψ y ∈ (boundaries A (m + 3)).map ψ := Submodule.mem_map_of_mem hy
        rwa [hψk, Submodule.mem_bot] at h1
      obtain ⟨φ0, e0, he0⟩ := hdual x0
      have h0 : ψ (xc x0) = β ψ φ0.1 := by
        have h1 := hψr _ (Wu.boundary_mem_boundaries A (m + 3) e0)
        rw [he0, map_sub, sub_eq_zero] at h1
        rw [hβ, h1]
      have hcapψ : cap ψ ∈ N.cycles (m + 3) := by
        obtain ⟨hc, -⟩ := hD ⟨ψ, hmk ψ hψr⟩
        exact hc
      obtain ⟨s, hs⟩ := hψ φ0.1 (hco φ0) ⟨cap ψ, hcapψ⟩
      have h2 : φ0.1 (xc x0) = β φ0.1 φ0.1 := by
        have h1 := hco φ0 _ (Wu.boundary_mem_boundaries A (m + 3) e0)
        rw [he0, map_sub, sub_eq_zero] at h1
        rw [hβ, h1]
      have h3 : ψ (xc x0) = 0 := by
        rw [h0, hsymm ψ φ0.1 hψr (hco φ0), hβ, hs, h2, hW0 φ0.1 (hco φ0), mul_zero]
      obtain ⟨t, ht⟩ := hψ ψ hψr x
      rw [h3, mul_zero] at ht
      exact hψx ht
    let SA := (supportedComplex F A).shortExact
    have hp0 (y : N.Homology (m + 3)) :
        (supportedComplex F A).projection.homologyMap (m + 3) y = 0 := by
      obtain ⟨x, hx, rfl⟩ := N.exists_representative (m + 3) y
      have hb : xc ⟨x, hx⟩ ∈ boundaries A (m + 3) := hzero ⟨x, hx⟩
      obtain ⟨e, a', ha', he⟩ := Wu.mem_boundaries.1 hb
      rw [ChainMap.homologyMap_cycleClass, (Relative.complex F A).cycleClass_eq_zero_iff]
      refine (supportedComplex F A).projection_mem_boundaries.2 ⟨e, ?_⟩
      change (show Chains F c.total (m + 3) from x) - boundary F (m + 3) e ∈ supportedIn F A (m + 3)
      rw [show (show Chains F c.total (m + 3) from x) = boundary F (m + 3) e + a' from he.symm,
        add_sub_cancel_left]
      exact ha'
    have hδ : Injective (SA.connecting (m + 2)) := by
      refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
      obtain ⟨y, rfl⟩ := (SA.exact_right (m + 2) w).1 hw
      exact hp0 y
    have eA : Homology F A (m + 2) ≃ₗ[F] (supportedComplex F A).complex.Homology (m + 2) :=
      LinearEquiv.ofBijective _ (quasiIso_subspaceMap F A (m + 2))
    have : Module.Finite F (Homology F A (m + 2)) := hfA
    have : Module.Finite F ((supportedComplex F A).complex.Homology (m + 2)) :=
      Module.Finite.equiv eA
    let iA := (supportedComplex F A).inclusion.homologyMap (m + 2)
    have hiA : Surjective iA := fun y => by
      obtain ⟨u, rfl⟩ := hi0 y
      obtain ⟨v', hv'⟩ := (eVU (m + 2)).surjective u
      have hmemA (y : V.total) : c.lower y ∈ A := by
        change c.lower y ∈ (cobordismModel (2 * (m + 2) + 1)).boundary c.total
        rw [c.boundary_total]
        exact Or.inl (Or.inl (mem_range_self y))
      let loA : C(V.total, A) := ⟨fun y => ⟨c.lower y, hmemA y⟩,
        c.lower_isSmoothEmbedding.isEmbedding.continuous.subtype_mk hmemA⟩
      refine ⟨(subspaceMap F A).homologyMap (m + 2) (Homology.map F loA (m + 2) v'), ?_⟩
      let g : C(V.total, U) :=
        ((oldEquiv τ.handle).symm.toHomotopyEquiv.trans (complementEquiv τ)).invFun
      have hg : (Chains.inclusion A).comp loA = (Chains.inclusion U).comp g := by
        refine ContinuousMap.ext fun y => ?_
        have h0 : ((y, 0) : V.total × I) ∈ τ.tube.complement :=
          τ.mem_complement y 0 (by norm_num)
        exact τ.lower_eq y h0
      have key : (Homology.map F (Chains.inclusion A) (m + 2)).comp (Homology.map F loA (m + 2)) =
          (Homology.map F (Chains.inclusion U) (m + 2)).comp (Homology.map F g (m + 2)) := by
        rw [← Homology.map_comp, ← Homology.map_comp, hg]
      rw [← hv']
      refine (inclusion_subspaceMap A (m + 2) _).trans ?_
      refine (LinearMap.congr_fun key v').trans ?_
      exact (inclusion_subspaceMap U (m + 2) (Homology.map F g (m + 2) v')).symm
    have hk4 : LinearMap.ker iA = LinearMap.range (SA.connecting (m + 2)) :=
      LinearMap.exact_iff.1 (SA.exact_left (m + 2))
    have hfr : Module.Finite F (Relative.Homology F A (m + 2 + 1)) :=
      Module.Finite.of_injective (SA.connecting (m + 2)) hδ
    have hAN : finrank F (Homology F A (m + 2)) =
        finrank F (Relative.Homology F A (m + 2 + 1)) + finrank F (N.Homology (m + 2)) := by
      have h1 := LinearMap.finrank_range_add_finrank_ker iA
      rw [hk4, LinearMap.range_eq_top.2 hiA, finrank_top,
        LinearMap.finrank_range_of_inj hδ] at h1
      rw [eA.finrank_eq, ← h1, add_comm]
    have hrelN : finrank F (Relative.Homology F A (m + 2 + 1)) =
        finrank F (N.Homology (m + 2 + 1)) := by
      obtain ⟨e⟩ := nonempty_compactCohomology_equiv_dual A (m + 2)
      have e' : Module.Dual F (Relative.Homology F A (m + 2 + 1)) ≃ₗ[F]
          N.Homology (m + 2 + 1) := e.symm.trans D
      rw [← e'.finrank_eq, Subspace.dual_finrank_eq]
    have hA' : finrank F (Homology F A (m + 2)) = a + b := hA
    omega
  rw [hcW, show Nat.card (V.homology ⧸ doubles V.homology) = 2 ^ a from hcV]
  exact fun e => hab (Nat.pow_right_injective le_rfl e).symm

end Novikov.HomotopySphere.OddSurgery.Parity
