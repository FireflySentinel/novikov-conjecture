module

public import Novikov.SerreClass.Aspherical
public import Novikov.SerreClass.Sphere.FibrationFG
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.RingTheory.FiniteType
public import Mathlib.Algebra.Module.Projective

@[expose] public section

noncomputable section

open Set
open scoped Topology Topology.Homotopy unitInterval

namespace Novikov.Serre

universe u

theorem exists_lift_of_range_le {S P M N : Type*} [CommRing S] [AddCommGroup P] [Module S P]
    [AddCommGroup M] [Module S M] [AddCommGroup N] [Module S N] [Module.Projective S P]
    (f : M →ₗ[S] N) (g : P →ₗ[S] N) (h : LinearMap.range g ≤ LinearMap.range f) :
    ∃ l : P →ₗ[S] M, f ∘ₗ l = g := by
  obtain ⟨l, hl⟩ := Module.projective_lifting_property f.rangeRestrict
    (g.codRestrict (LinearMap.range f) fun c => h ⟨c, rfl⟩) f.surjective_rangeRestrict
  exact ⟨l, LinearMap.ext fun c => congrArg Subtype.val (LinearMap.congr_fun hl c)⟩

variable {X : Type u} [TopologicalSpace X] {x : X}

variable (x) in
abbrev BasedCube (n : ℕ) := {u : Cube X n // IsBased x u ∧ ¬Degenerate u}

theorem sum_alternating_pairs {M : Type*} [AddCommGroup M] {n : ℕ}
    (T : Fin (n + 1) → Fin (n + 2) → M)
    (cancel : ∀ i j : Fin (n + 1), i ≤ j →
      (-1 : ℤ) ^ ((j.succ : ℕ) + (i : ℕ)) • T i j.succ +
        (-1 : ℤ) ^ ((i.castSucc : ℕ) + (j : ℕ)) • T j i.castSucc = 0) :
    ∑ q : Fin (n + 2) × Fin (n + 1), (-1 : ℤ) ^ ((q.1 : ℕ) + (q.2 : ℕ)) • T q.2 q.1 = 0 := by
  refine Finset.sum_involution
    (fun p _ => if h : (p.2 : ℕ) < (p.1 : ℕ) then
      (p.2.castSucc, ⟨(p.1 : ℕ) - 1, by have := p.1.isLt; omega⟩)
    else
      (p.2.succ, ⟨(p.1 : ℕ), by have := p.2.isLt; omega⟩)) ?_ ?_ (fun _ _ => Finset.mem_univ _) ?_
  · rintro ⟨a, b⟩ _
    dsimp only
    split_ifs with h
    · have ha : a = Fin.succ ⟨(a : ℕ) - 1, by have := a.isLt; omega⟩ := by
        refine Fin.ext ?_
        rw [Fin.val_succ]
        change (a : ℕ) = (a : ℕ) - 1 + 1
        omega
      have hle : b ≤ ⟨(a : ℕ) - 1, by have := a.isLt; omega⟩ := by
        change (b : ℕ) ≤ (a : ℕ) - 1
        omega
      have := cancel b _ hle
      rwa [← ha] at this
    · have hle : (⟨(a : ℕ), by have := b.isLt; omega⟩ : Fin (n + 1)) ≤ b := by
        change (a : ℕ) ≤ (b : ℕ)
        omega
      have := cancel _ b hle
      rw [add_comm] at this
      exact this
  · rintro ⟨a, b⟩ _ _ hfix
    dsimp only at hfix
    split_ifs at hfix with h
    · have h1 := congrArg (fun q : Fin (n + 2) × Fin (n + 1) => (q.1 : ℕ)) hfix
      simp at h1
      omega
    · have h1 := congrArg (fun q : Fin (n + 2) × Fin (n + 1) => (q.1 : ℕ)) hfix
      simp at h1
      omega
  · rintro ⟨a, b⟩ _
    dsimp only
    split_ifs with h h' h'
    · change (b : ℕ) - 0 < _ at h
      simp at h'
      omega
    · refine Prod.ext (Fin.ext ?_) (Fin.ext rfl)
      simp
      omega
    · refine Prod.ext (Fin.ext rfl) (Fin.ext ?_)
      simp
    · simp at h'
      omega

theorem edgeClass_eq_refl_of_const {n : ℕ} {u : Cube X n} (h : IsBased x u) (i : Fin n)
    (hu : ∀ t, u (Function.update 0 i t) = x) :
    edgeClass h i = Path.Homotopic.Quotient.refl x :=
  congrArg Path.Homotopic.Quotient.mk (Path.ext (funext hu))

section Resolution

variable {G : Type u} [CommGroup G] (φ : Loops x ≃ G)
  (hφ : ∀ a b : Loops x, φ (a.trans b) = φ a * φ b)

include hφ

local notation "S" => MonoidAlgebra ℤ G

def groupElement (g : G) : MonoidAlgebra ℤ G := MonoidAlgebra.of ℤ G g

omit hφ in
theorem groupElement_mul (a b : G) : groupElement (a * b) = groupElement a * groupElement b :=
  map_mul _ _ _

omit hφ in
theorem groupElement_one : groupElement (1 : G) = 1 :=
  map_one _

open Classical in
def cell (n : ℕ) (w : Cube X n) : S →ₗ[S] (BasedCube x n →₀ S) :=
  if h : IsBased x w ∧ ¬Degenerate w then Finsupp.lsingle ⟨w, h⟩ else 0

omit hφ in
theorem cell_degenerate {n : ℕ} {w : Cube X n} (h : Degenerate w) (s : S) :
    cell (x := x) (G := G) n w s = 0 := by
  rw [cell, dite_eq_right (fun hh => hh.2 h)]
  rfl

omit hφ in
theorem cell_based {n : ℕ} (u : BasedCube x n) (s : S) :
    cell (x := x) (G := G) n u.1 s = Finsupp.single u s := by
  rw [cell, dite_eq_left u.2]
  rfl

def edgeElement {n : ℕ} {u : Cube X n} (h : IsBased x u) (i : Fin n) : MonoidAlgebra ℤ G :=
  groupElement (φ (edgeClass h i))

def liftedFace {n : ℕ} {u : Cube X (n + 1)} (h : IsBased x u) (i : Fin (n + 1)) :
    Bool → (S →ₗ[S] (BasedCube x n →₀ S))
  | false => cell n (face i false u)
  | true => cell n (face i true u) ∘ₗ LinearMap.mulLeft S (edgeElement φ h i)

def liftedBoundary (n : ℕ) : (BasedCube x (n + 1) →₀ S) →ₗ[S] (BasedCube x n →₀ S) :=
  Finsupp.lsum S fun u => ∑ i : Fin (n + 1), (-1 : ℤ) ^ (i : ℕ) •
    (liftedFace φ u.2.1 i false - liftedFace φ u.2.1 i true)

theorem liftedBoundary_cell {n : ℕ} {u : Cube X (n + 1)} (h : IsBased x u) (s : S) :
    liftedBoundary φ n (cell (n + 1) u s) =
      ∑ i : Fin (n + 1), (-1 : ℤ) ^ (i : ℕ) •
        (liftedFace φ h i false s - liftedFace φ h i true s) := by
  by_cases hd : Degenerate u
  swap
  · rw [cell_based ⟨u, h, hd⟩, liftedBoundary, Finsupp.lsum_single, LinearMap.sum_apply]
    rfl
  obtain ⟨v, rfl⟩ := hd
  have hv : IsBased x v := by
    have := h.face (Fin.last n) false
    rwa [face_last_degen] at this
  rw [cell_degenerate (show Degenerate (degen v) from ⟨v, rfl⟩), map_zero]
  refine (Finset.sum_eq_zero fun i _ => ?_).symm
  induction i using Fin.lastCases with
  | last =>
    have e : edgeElement φ h (Fin.last n) = 1 := by
      rw [edgeElement, edgeClass_degen_last h]
      have one : φ (Path.Homotopic.Quotient.refl x) = 1 := by
        have h := hφ (Path.Homotopic.Quotient.refl x) (Path.Homotopic.Quotient.refl x)
        rw [Path.Homotopic.Quotient.trans_refl] at h
        exact left_eq_mul.mp h
      rw [one, groupElement_one]
    refine (congrArg _ (sub_eq_zero.mpr ?_)).trans (smul_zero _)
    change cell n (face (Fin.last n) false (degen v)) s =
      cell n (face (Fin.last n) true (degen v)) (edgeElement φ h (Fin.last n) * s)
    rw [face_last_degen, face_last_degen, e, one_mul]
  | cast i =>
    cases n with
    | zero => exact i.elim0
    | succ n =>
      have z : ∀ ε, liftedFace φ h i.castSucc ε s = 0 := by
        intro ε
        cases ε
        · change cell (n + 1) (face i.castSucc false (degen v)) s = 0
          rw [face_castSucc_degen]
          exact cell_degenerate (show Degenerate (degen _) from ⟨_, rfl⟩) _
        · change cell (n + 1) (face i.castSucc true (degen v)) _ = 0
          rw [face_castSucc_degen]
          exact cell_degenerate (show Degenerate (degen _) from ⟨_, rfl⟩) _
      rw [z, z, sub_self, smul_zero]

theorem liftedBoundary_boundary (n : ℕ) (c : BasedCube x (n + 2) →₀ S) :
    liftedBoundary φ n (liftedBoundary φ (n + 1) c) = 0 := by
  have h : liftedBoundary φ n ∘ₗ liftedBoundary (x := x) φ (n + 1) = 0 := by
    refine Finsupp.lhom_ext fun u s => ?_
    change liftedBoundary φ n (liftedBoundary φ (n + 1) (Finsupp.single u s)) = 0
    let T : Fin (n + 1) → Fin (n + 2) → (BasedCube x n →₀ S) := fun i j =>
      liftedFace φ (u.2.1.face j false) i false s -
        liftedFace φ (u.2.1.face j false) i true s -
        liftedFace φ (u.2.1.face j true) i false (edgeElement φ u.2.1 j * s) +
        liftedFace φ (u.2.1.face j true) i true (edgeElement φ u.2.1 j * s)
    have expand : liftedBoundary φ n (liftedBoundary φ (n + 1) (Finsupp.single u s)) =
        ∑ q : Fin (n + 2) × Fin (n + 1), (-1 : ℤ) ^ ((q.1 : ℕ) + (q.2 : ℕ)) • T q.2 q.1 := by
      rw [← cell_based u s, liftedBoundary_cell φ hφ u.2.1, map_sum, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun j _ => ?_
      have t : liftedFace φ u.2.1 j true s =
          cell (n + 1) (face j true u.1) (edgeElement φ u.2.1 j * s) := rfl
      have f : liftedFace φ u.2.1 j false s = cell (n + 1) (face j false u.1) s := rfl
      rw [map_zsmul, map_sub, t, f, liftedBoundary_cell φ hφ (u.2.1.face j false),
        liftedBoundary_cell φ hφ (u.2.1.face j true), ← Finset.sum_sub_distrib, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      change _ = (-1 : ℤ) ^ ((j : ℕ) + (i : ℕ)) • T i j
      simp only [T, pow_add, mul_smul, smul_sub, smul_add]
      abel
    rw [expand]
    have swap : ∀ i j : Fin (n + 1), i ≤ j → T i j.succ = T j i.castSucc := by
      intro i j hij
      have c : ∀ (g : Loops x) (ε η : Bool),
          shiftClass (shiftClass g u.2.1 i.castSucc ε) (u.2.1.face i.castSucc ε) j η =
            shiftClass (shiftClass g u.2.1 j.succ η) (u.2.1.face j.succ η) i ε :=
        fun g ε η => shiftClass_cocycle u.2.1 g i j hij ε η
      have face4 : ∀ ε η : Bool, face i ε (face j.succ η u.1) = face j η (face i.castSucc ε u.1) :=
        fun ε η => face_face hij ε η u.1
      have one : φ (Path.Homotopic.Quotient.refl x) = 1 := by
        have h := hφ (Path.Homotopic.Quotient.refl x) (Path.Homotopic.Quotient.refl x)
        rw [Path.Homotopic.Quotient.trans_refl] at h
        exact left_eq_mul.mp h
      have sh : ∀ {m : ℕ} {w : Cube X m} (h : IsBased x w) (k : Fin m) (ε : Bool) (g : Loops x),
          groupElement (φ (shiftClass g h k ε)) =
            (match ε with
              | false => 1
              | true => edgeElement φ h k) * groupElement (φ g) := by
        intro m w h k ε g
        cases ε
        · exact (one_mul _).symm
        · change groupElement (φ (g.trans (edgeClass h k))) = _
          rw [hφ, groupElement_mul, mul_comm]
          rfl
      have lab : ∀ ε η : Bool,
          (match ε with
            | false => 1
            | true => edgeElement φ (u.2.1.face j.succ η) i) *
            (match η with
              | false => 1
              | true => edgeElement φ u.2.1 j.succ) =
          (match η with
            | false => 1
            | true => edgeElement φ (u.2.1.face i.castSucc ε) j) *
            (match ε with
              | false => 1
              | true => edgeElement φ u.2.1 i.castSucc) := by
        intro ε η
        have r : groupElement (φ (Path.Homotopic.Quotient.refl x)) = (1 : S) := by
          rw [one, groupElement_one]
        have e := congrArg (fun g => groupElement (φ g))
          (c (Path.Homotopic.Quotient.refl x) ε η)
        simp only [sh, r, mul_one] at e
        exact e.symm
      have term : ∀ ε η : Bool,
          liftedFace φ (u.2.1.face j.succ η) i ε
              ((match η with
                | false => 1
                | true => edgeElement φ u.2.1 j.succ) * s) =
            liftedFace φ (u.2.1.face i.castSucc ε) j η
              ((match ε with
                | false => 1
                | true => edgeElement φ u.2.1 i.castSucc) * s) := by
        intro ε η
        have form : ∀ {m : ℕ} {w : Cube X (m + 1)} (h : IsBased x w) (k : Fin (m + 1))
            (ε : Bool) (t : S), liftedFace φ h k ε t =
              cell m (face k ε w) ((match ε with
                | false => 1
                | true => edgeElement φ h k) * t) := by
          intro m w h k ε t
          cases ε
          · rw [one_mul]
            rfl
          · rfl
        rw [form, form, face4, ← mul_assoc, ← mul_assoc, lab]
      have ff := term false false
      have tf := term true false
      have ft := term false true
      have tt := term true true
      simp only [one_mul] at ff tf ft tt
      change _ - _ - _ + _ = _ - _ - _ + _
      rw [ff, tf, ft, tt]
      abel
    have cancel : ∀ i j : Fin (n + 1), i ≤ j →
        (-1 : ℤ) ^ ((j.succ : ℕ) + (i : ℕ)) • T i j.succ +
          (-1 : ℤ) ^ ((i.castSucc : ℕ) + (j : ℕ)) • T j i.castSucc = 0 := by
      intro i j hij
      have e : (-1 : ℤ) ^ ((j.succ : ℕ) + (i : ℕ)) = -(-1) ^ ((i.castSucc : ℕ) + (j : ℕ)) := by
        rw [Fin.val_succ, Fin.val_castSucc, add_right_comm, pow_succ,
          add_comm (j : ℕ) (i : ℕ), mul_neg_one]
      rw [swap i j hij, e, neg_smul, neg_add_cancel]
    exact sum_alternating_pairs T cancel
  exact LinearMap.congr_fun h c

omit hφ in
def aug : MonoidAlgebra ℤ G →ₐ[ℤ] ℤ := MonoidAlgebra.lift ℤ ℤ G 1

omit hφ in
theorem aug_groupElement (g : G) : aug (groupElement g) = 1 := by
  rw [aug, groupElement, MonoidAlgebra.lift_of]
  rfl

def proj (n : ℕ) : (BasedCube x n →₀ MonoidAlgebra ℤ G) →+ (BasedCube x n →₀ ℤ) :=
  Finsupp.mapRange.addMonoidHom (aug (G := G)).toRingHom.toAddMonoidHom

open Classical in
def baseCell (n : ℕ) (w : Cube X n) : ℤ →ₗ[ℤ] (BasedCube x n →₀ ℤ) :=
  if h : IsBased x w ∧ ¬Degenerate w then Finsupp.lsingle ⟨w, h⟩ else 0

omit hφ in
theorem proj_cell (n : ℕ) (w : Cube X n) (s : MonoidAlgebra ℤ G) :
    proj (x := x) n (cell n w s) = baseCell n w (aug s) := by
  classical
  unfold cell baseCell
  split_ifs with h
  · exact Finsupp.mapRange_single (hf := map_zero (aug (G := G)))
  · rw [LinearMap.zero_apply, LinearMap.zero_apply, map_zero]

def baseBoundaryZ (n : ℕ) : (BasedCube x (n + 1) →₀ ℤ) →ₗ[ℤ] (BasedCube x n →₀ ℤ) :=
  Finsupp.lsum ℤ fun u => ∑ i : Fin (n + 1), (-1 : ℤ) ^ (i : ℕ) •
    (baseCell n (face i false u.1) - baseCell n (face i true u.1))

omit hφ in
theorem proj_liftedBoundary (n : ℕ) (c : BasedCube x (n + 1) →₀ MonoidAlgebra ℤ G) :
    proj n (liftedBoundary φ n c) = baseBoundaryZ n (proj (n + 1) c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add a b ha hb => simp only [map_add, ha, hb]
  | single u s =>
    have e : proj (x := x) (n + 1) (Finsupp.single u s) = Finsupp.single u (aug s) :=
      Finsupp.mapRange_single (hf := map_zero (aug (G := G)))
    rw [e, liftedBoundary, baseBoundaryZ, Finsupp.lsum_single, Finsupp.lsum_single,
      LinearMap.sum_apply, LinearMap.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [LinearMap.smul_apply, LinearMap.smul_apply, map_zsmul, LinearMap.sub_apply,
      LinearMap.sub_apply, map_sub]
    have f : liftedFace φ u.2.1 i false s = cell n (face i false u.1) s := rfl
    have t : liftedFace φ u.2.1 i true s =
        cell n (face i true u.1) (edgeElement φ u.2.1 i * s) := rfl
    rw [f, t, proj_cell, proj_cell, map_mul, edgeElement, aug_groupElement, one_mul]

omit hφ in
theorem proj_eq_zero_iff (n : ℕ) (c : BasedCube x n →₀ MonoidAlgebra ℤ G) :
    proj n c = 0 ↔ c ∈ RingHom.ker (aug (G := G)) •
      (⊤ : Submodule (MonoidAlgebra ℤ G) (BasedCube x n →₀ MonoidAlgebra ℤ G)) := by
  constructor
  · intro h
    rw [← Finsupp.sum_single c]
    refine Submodule.sum_mem _ fun u _ => ?_
    have m : c u ∈ RingHom.ker (aug (G := G)) := DFunLike.congr_fun h u
    have e : Finsupp.single u (c u) = c u • Finsupp.single u (1 : MonoidAlgebra ℤ G) := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    change Finsupp.single u (c u) ∈ _
    rw [e]
    exact Submodule.smul_mem_smul m Submodule.mem_top
  · intro h
    refine Submodule.smul_induction_on h (fun r hr m _ => ?_) fun a b ha hb => ?_
    · refine Finsupp.ext fun u => ?_
      change aug (r * m u) = 0
      rw [map_mul, RingHom.mem_ker.mp hr, zero_mul]
    · rw [map_add, ha, hb, add_zero]

variable (c : Loops x → ∀ (n : ℕ) (u : Cube X n), IsBased x u → ConeCube x u)

open Classical in
def coneElement (n : ℕ) (w : Cube X n) (g : G) : BasedCube x (n + 1) →₀ MonoidAlgebra ℤ G :=
  if h : IsBased x w then cell (n + 1) (c (φ.symm g) n w h).cube 1 else 0

def contraction (n : ℕ) : (BasedCube x n →₀ MonoidAlgebra ℤ G) →ₗ[ℤ]
    (BasedCube x (n + 1) →₀ MonoidAlgebra ℤ G) :=
  Finsupp.lsum ℤ fun u => (MonoidAlgebra.basis G ℤ).constr ℤ fun g => coneElement φ c n u.1 g

omit hφ in
theorem groupElement_eq_basis (g : G) : groupElement g = MonoidAlgebra.basis G ℤ g := by
  rw [MonoidAlgebra.basis_apply, groupElement, MonoidAlgebra.of_apply]

variable
  (compat : ∀ (g : Loops x) (n : ℕ) (u : Cube X (n + 1)) (h : IsBased x u) (i : Fin (n + 1))
    (ε : Bool), face i.succ ε (c g (n + 1) u h).cube =
      (c (shiftClass g h i ε) n (face i ε u) (h.face i ε)).cube)
  (degenerate : ∀ (g : Loops x) (n : ℕ) (u : Cube X n) (h : IsBased x u),
    (c g (n + 1) (degen u) h.degen).cube = degen (c g n u h).cube)
  (base : ∀ (g : Loops x) (u : Cube X 0) (h : IsBased x u), (c g 0 u h).cube =
    (Quotient.out g).toContinuousMap.comp ⟨fun z => z 0, continuous_apply 0⟩)

include compat degenerate base

omit hφ compat degenerate base in
theorem isBased_cone {g : Loops x} {n : ℕ} {u : Cube X n} (h : IsBased x u) :
    IsBased x (c g n u h).cube := by
  intro τ
  rw [show τ = Fin.cons (τ 0) (Fin.tail τ) from (Fin.cons_self_tail τ).symm]
  have e : vertexPoint (Fin.cons (τ 0) (Fin.tail τ)) =
      Fin.cons (α := fun _ => unitInterval) (endPoint (τ 0)) (vertexPoint (Fin.tail τ)) := by
    funext k
    induction k using Fin.cases with
    | zero => rfl
    | succ k => rfl
  rw [e]
  cases τ 0
  · exact (c g n u h).zero _
  · exact ((c g n u h).one _).trans (h _)

omit hφ compat base in
theorem coneElement_cell (n : ℕ) (w : Cube X n) (hw : IsBased x w) (g : G) :
    contraction φ c n (cell n w (groupElement g)) =
      cell (n + 1) (c (φ.symm g) n w hw).cube 1 := by
  by_cases hd : Degenerate w
  swap
  · rw [cell_based ⟨w, hw, hd⟩, contraction, Finsupp.lsum_single, groupElement_eq_basis,
      Module.Basis.constr_basis, coneElement, dite_eq_left hw]
  rw [cell_degenerate hd, map_zero]
  cases n with
  | zero => exact hd.elim
  | succ n =>
    obtain ⟨v, rfl⟩ := hd
    have hv : IsBased x v := by
      have := hw.face (Fin.last n) false
      rwa [face_last_degen] at this
    rw [degenerate _ n v hv]
    exact (cell_degenerate (show Degenerate (degen _) from ⟨_, rfl⟩) _).symm

omit hφ compat degenerate base in
theorem edgeClass_cone_succ {g : Loops x} {n : ℕ} {u : Cube X n} (h : IsBased x u) (i : Fin n) :
    edgeClass (isBased_cone c (g := g) h) i.succ = Path.Homotopic.Quotient.refl x := by
  have z : face 0 false (c g n u h).cube = ContinuousMap.const _ x := by
    refine ContinuousMap.ext fun a => ?_
    change (c g n u h).cube (faceInclusion 0 false a) = x
    rw [faceInclusion_zero_cons]
    exact (c g n u h).zero a
  have e := edgeClass_face_zero (isBased_cone c (g := g) h) 0 i
  rw [Fin.zero_succAbove] at e
  rw [← e]
  exact edgeClass_eq_refl_of_const _ _ fun t => by
    rw [z]
    rfl

omit hφ degenerate in
theorem edgeClass_cone_zero (n : ℕ) : ∀ (g : Loops x) (u : Cube X n) (h : IsBased x u),
    edgeClass (isBased_cone c (g := g) h) 0 = g := by
  induction n with
  | zero =>
    intro g u h
    have e : (Quotient.mk (Path.Homotopic.setoid x x) (Quotient.out g)) = g := Quotient.out_eq g
    refine Eq.trans ?_ e
    refine congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t => ?_))
    change (c g 0 u h).cube (Function.update 0 0 t) = Quotient.out g t
    rw [base]
    change Quotient.out g (Function.update (0 : Fin 1 → unitInterval) 0 t 0) = _
    rw [Function.update_self]
  | succ n ih =>
    intro g u h
    have e := edgeClass_face_zero (isBased_cone c (g := g) h) (Fin.succ 0) 0
    rw [Fin.succ_succAbove_zero] at e
    have f := compat g n u h 0 false
    have r := ih (shiftClass g h 0 false) (face 0 false u) (h.face 0 false)
    refine e.symm.trans (Eq.trans ?_ r)
    refine congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t => ?_))
    change face (Fin.succ 0) false (c g (n + 1) u h).cube (Function.update 0 0 t) = _
    rw [f]
    rfl

theorem liftedBoundary_contraction_cell (n : ℕ) (w : Cube X n) (hw : IsBased x w) (g : G) :
    liftedBoundary φ n (contraction φ c n (cell n w (groupElement g))) =
      cell n (face 0 false (c (φ.symm g) n w hw).cube) 1 - cell n w (groupElement g) -
        ∑ i : Fin n, (-1 : ℤ) ^ (i : ℕ) •
          (liftedFace φ (isBased_cone c (g := φ.symm g) hw) i.succ false 1 -
            liftedFace φ (isBased_cone c (g := φ.symm g) hw) i.succ true 1) := by
  have hc := isBased_cone c (g := φ.symm g) hw
  rw [coneElement_cell φ c degenerate n w hw, liftedBoundary_cell φ hφ hc,
    Fin.sum_univ_succ, Fin.val_zero, pow_zero, one_smul, sub_eq_add_neg (_ - _),
    ← Finset.sum_neg_distrib]
  congr 1
  · have f : liftedFace φ hc 0 false 1 = cell n (face 0 false (c (φ.symm g) n w hw).cube) 1 := rfl
    have t : liftedFace φ hc 0 true 1 =
        cell n (face 0 true (c (φ.symm g) n w hw).cube) (edgeElement φ hc 0 * 1) := rfl
    have one : face 0 true (c (φ.symm g) n w hw).cube = w := by
      refine ContinuousMap.ext fun a => ?_
      change (c (φ.symm g) n w hw).cube (faceInclusion 0 true a) = w a
      rw [faceInclusion_zero_cons]
      exact (c (φ.symm g) n w hw).one a
    have e : edgeElement φ hc 0 = groupElement g := by
      rw [edgeElement, edgeClass_cone_zero c compat base, φ.apply_symm_apply]
    rw [f, t, one, e, mul_one]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fin.val_succ, pow_succ, mul_neg_one, neg_smul]

theorem contraction_identity_cell (n : ℕ) (w : Cube X (n + 1)) (hw : IsBased x w) (g : G) :
    liftedBoundary φ (n + 1) (contraction φ c (n + 1) (cell (n + 1) w (groupElement g))) +
      contraction φ c n (liftedBoundary φ n (cell (n + 1) w (groupElement g))) =
        -cell (n + 1) w (groupElement g) := by
  have hc := isBased_cone c (g := φ.symm g) hw
  have const : face 0 false (c (φ.symm g) (n + 1) w hw).cube = ContinuousMap.const _ x := by
    refine ContinuousMap.ext fun a => ?_
    change (c (φ.symm g) (n + 1) w hw).cube (faceInclusion 0 false a) = x
    rw [faceInclusion_zero_cons]
    exact (c (φ.symm g) (n + 1) w hw).zero a
  have deg : Degenerate (ContinuousMap.const (Fin (n + 1) → unitInterval) x) :=
    ⟨ContinuousMap.const _ x, rfl⟩
  have one : φ (Path.Homotopic.Quotient.refl x) = 1 := by
    have h := hφ (Path.Homotopic.Quotient.refl x) (Path.Homotopic.Quotient.refl x)
    rw [Path.Homotopic.Quotient.trans_refl] at h
    exact left_eq_mul.mp h
  have side : ∀ (i : Fin (n + 1)) (ε : Bool),
      liftedFace φ hc i.succ ε 1 =
        cell (n + 1) (c (shiftClass (φ.symm g) hw i ε) n (face i ε w) (hw.face i ε)).cube 1 := by
    intro i ε
    have e : edgeElement φ hc i.succ = 1 := by
      rw [edgeElement, edgeClass_cone_succ c hw i, one, groupElement_one]
    cases ε
    · exact congrArg (fun z => cell (n + 1) z 1) (compat (φ.symm g) n w hw i false)
    · change cell (n + 1) (face i.succ true _) (edgeElement φ hc i.succ * 1) = _
      rw [e, mul_one, compat (φ.symm g) n w hw i true]
  have back : contraction φ c n (liftedBoundary φ n (cell (n + 1) w (groupElement g))) =
      ∑ i : Fin (n + 1), (-1 : ℤ) ^ (i : ℕ) •
        (liftedFace φ hc i.succ false 1 - liftedFace φ hc i.succ true 1) := by
    rw [liftedBoundary_cell φ hφ hw, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have f : liftedFace φ hw i false (groupElement g) =
        cell n (face i false w) (groupElement g) := rfl
    have t : liftedFace φ hw i true (groupElement g) =
        cell n (face i true w) (groupElement (φ (edgeClass hw i) * g)) := by
      rw [groupElement_mul]
      rfl
    have s : φ.symm (φ (edgeClass hw i) * g) = shiftClass (φ.symm g) hw i true := by
      refine φ.injective ?_
      change _ = φ ((φ.symm g).trans (edgeClass hw i))
      rw [φ.apply_symm_apply, hφ, φ.apply_symm_apply, mul_comm]
    have s0 : shiftClass (φ.symm g) hw i false = φ.symm g := rfl
    rw [map_zsmul, map_sub, f, t, coneElement_cell φ c degenerate n _ (hw.face i false),
      coneElement_cell φ c degenerate n _ (hw.face i true), side, side, s, s0]
  rw [liftedBoundary_contraction_cell φ hφ c compat degenerate base (n + 1) w hw, const,
    cell_degenerate deg, zero_sub, back]
  abel

omit hφ compat degenerate base in
theorem chain_induction {n : ℕ} {P : (BasedCube x n →₀ MonoidAlgebra ℤ G) → Prop} (zero : P 0)
    (add : ∀ a b, P a → P b → P (a + b))
    (neg : ∀ a, P a → P (-a))
    (gen : ∀ (w : Cube X n), IsBased x w → ∀ g : G, P (cell n w (groupElement g)))
    (c : BasedCube x n →₀ MonoidAlgebra ℤ G) : P c := by
  induction c using Finsupp.induction_linear with
  | zero => exact zero
  | add a b ha hb => exact add a b ha hb
  | single u s =>
    have h : s ∈ Submodule.span ℤ (Set.range (MonoidAlgebra.basis G ℤ)) := by
      rw [(MonoidAlgebra.basis G ℤ).span_eq]
      exact Submodule.mem_top
    induction h using Submodule.span_induction with
    | mem t ht =>
      obtain ⟨g, rfl⟩ := ht
      rw [← groupElement_eq_basis, ← cell_based u]
      exact gen u.1 u.2.1 g
    | zero => rwa [Finsupp.single_zero]
    | add a b _ _ ha hb =>
      rw [Finsupp.single_add]
      exact add _ _ ha hb
    | smul k a _ ha =>
      rw [← Finsupp.smul_single]
      induction k with
      | zero => rwa [zero_smul]
      | succ k ih =>
        rw [add_smul, one_smul]
        exact add _ _ ih ha
      | pred k ih =>
        rw [sub_smul, one_smul, sub_eq_add_neg]
        exact add _ _ ih (neg _ ha)

theorem contraction_identity (n : ℕ) (z : BasedCube x (n + 1) →₀ MonoidAlgebra ℤ G) :
    liftedBoundary φ (n + 1) (contraction φ c (n + 1) z) +
      contraction φ c n (liftedBoundary φ n z) = -z := by
  induction z using chain_induction with
  | zero => simp only [map_zero, add_zero, neg_zero]
  | add a b ha hb =>
    simp only [map_add]
    rw [neg_add, ← ha, ← hb]
    abel
  | neg a ha =>
    have h : liftedBoundary φ n (-a) = -liftedBoundary φ n a := map_neg _ _
    rw [map_neg, h, map_neg, map_neg, ← neg_add, ha]
  | gen w hw g => exact contraction_identity_cell φ hφ c compat degenerate base n w hw g

theorem exact_liftedBoundary (n : ℕ) (z : BasedCube x (n + 1) →₀ MonoidAlgebra ℤ G)
    (hz : liftedBoundary φ n z = 0) :
    ∃ y, liftedBoundary φ (n + 1) y = z := by
  refine ⟨-contraction φ c (n + 1) z, ?_⟩
  have h := contraction_identity φ hφ c compat degenerate base n z
  rw [hz, map_zero, add_zero] at h
  have m : liftedBoundary φ (n + 1) (-contraction φ c (n + 1) z) =
      -liftedBoundary φ (n + 1) (contraction φ c (n + 1) z) := map_neg _ _
  rw [m, h, neg_neg]

end Resolution

section FiniteResolution

variable {S : Type u} [CommRing S] [IsNoetherianRing S]

theorem exists_finite_cover {a : ℕ} (M : Submodule S (Fin a → S)) :
    ∃ (b : ℕ) (δ : (Fin b → S) →ₗ[S] (Fin a → S)), LinearMap.range δ = M := by
  have : Module.Finite S M := inferInstance
  obtain ⟨b, π, hπ⟩ := Module.Finite.exists_fin' S M
  exact ⟨b, M.subtype ∘ₗ π, by
    rw [LinearMap.range_comp, LinearMap.range_eq_top.mpr hπ, Submodule.map_top,
      Submodule.range_subtype]⟩

variable (C : ℕ → Type u) [∀ n, AddCommGroup (C n)] [∀ n, Module S (C n)]
  [∀ n, Module.Projective S (C n)] (d : ∀ n, C (n + 1) →ₗ[S] C n)

theorem exists_finite_model [Module.Finite S (C 0)] (dd : ∀ n z, d n (d (n + 1) z) = 0)
    (hex : ∀ n z, d n z = 0 → ∃ y, d (n + 1) y = z) (J : Ideal S) (n : ℕ) :
    ∃ (a b : ℕ) (δ : (Fin b → S) →ₗ[S] (Fin a → S)) (f : (Fin b → S) →ₗ[S] C (n + 1)),
      (∀ y, δ y ∈ J • (⊤ : Submodule S (Fin a → S)) →
        d n (f y) ∈ J • (⊤ : Submodule S (C n))) ∧
      (∀ z, d n z ∈ J • (⊤ : Submodule S (C n)) → ∃ y, δ y ∈ J • (⊤ : Submodule S (Fin a → S)) ∧
        ∃ w, ∃ t ∈ J • (⊤ : Submodule S (C (n + 1))), z = f y + d (n + 1) w + t) := by
  classical
  obtain ⟨r0, ε, hε⟩ := Module.Finite.exists_fin' S (C 0)
  obtain ⟨sec0, hsec0⟩ := Module.projective_lifting_property ε LinearMap.id hε
  obtain ⟨r1, δ0, hδ0⟩ := exists_finite_cover ((LinearMap.range (d 0)).comap ε)
  let Step := Σ a : ℕ, Σ b : ℕ, ((Fin b → S) →ₗ[S] (Fin a → S))
  have next : ∀ s : Step, ∃ (c : ℕ) (δ : (Fin c → S) →ₗ[S] (Fin s.2.1 → S)),
      LinearMap.range δ = LinearMap.ker s.2.2 := fun s => exists_finite_cover _
  choose c δ hδ using next
  let chain : ℕ → Step := fun m => Nat.rec ⟨r0, r1, δ0⟩ (fun _ s => ⟨s.2.1, c s, δ s⟩) m
  let F : ℕ → Type u := fun m => Fin (chain m).1 → S
  let D : ∀ m, F (m + 1) →ₗ[S] F m := fun m => (chain m).2.2
  have Dexact : ∀ m, LinearMap.range (D (m + 1)) = LinearMap.ker (D m) := fun m => hδ (chain m)
  have DD : ∀ m y, D m (D (m + 1) y) = 0 := fun m y => by
    have : D (m + 1) y ∈ LinearMap.ker (D m) := Dexact m ▸ ⟨y, rfl⟩
    exact this
  let GS := fun m => {q : (C m →ₗ[S] F m) × (C (m + 1) →ₗ[S] F (m + 1)) //
    D m ∘ₗ q.2 = q.1 ∘ₗ d m}
  have g0 : ∃ q : GS 0, q.1.1 = sec0 := by
    have le : LinearMap.range (sec0 ∘ₗ d 0) ≤ LinearMap.range (D 0) := by
      rintro _ ⟨z, rfl⟩
      change sec0 (d 0 z) ∈ LinearMap.range δ0
      rw [hδ0]
      change ε (sec0 (d 0 z)) ∈ LinearMap.range (d 0)
      have e := LinearMap.congr_fun hsec0 (d 0 z)
      rw [LinearMap.comp_apply, LinearMap.id_apply] at e
      rw [e]
      exact ⟨z, rfl⟩
    obtain ⟨l, hl⟩ := exists_lift_of_range_le (D 0) (sec0 ∘ₗ d 0) le
    exact ⟨⟨(sec0, l), hl⟩, rfl⟩
  have gs : ∀ m (q : GS m), ∃ q' : GS (m + 1), q'.1.1 = q.1.2 := by
    intro m q
    have le : LinearMap.range (q.1.2 ∘ₗ d (m + 1)) ≤ LinearMap.range (D (m + 1)) := by
      rintro _ ⟨z, rfl⟩
      rw [Dexact]
      have e := LinearMap.congr_fun q.2 (d (m + 1) z)
      rw [LinearMap.comp_apply, LinearMap.comp_apply, dd, map_zero] at e
      exact e
    obtain ⟨l, hl⟩ := exists_lift_of_range_le _ _ le
    exact ⟨⟨(q.1.2, l), hl⟩, rfl⟩
  choose G hG using gs
  let gseq : ∀ m, GS m := fun m => Nat.rec g0.choose (fun m q => G m q) m
  let g : ∀ m, C m →ₗ[S] F m := fun m => (gseq m).1.1
  have gcomm : ∀ m z, D m (g (m + 1) z) = g m (d m z) := fun m z => by
    have e : g (m + 1) = (gseq m).1.2 := hG m (gseq m)
    rw [e]
    exact LinearMap.congr_fun (gseq m).2 z
  have gzero : g 0 = sec0 := g0.choose_spec
  let FS := fun m => {q : (F m →ₗ[S] C m) × (F (m + 1) →ₗ[S] C (m + 1)) //
    d m ∘ₗ q.2 = q.1 ∘ₗ D m}
  have f0 : ∃ q : FS 0, q.1.1 = ε := by
    have le : LinearMap.range (ε ∘ₗ D 0) ≤ LinearMap.range (d 0) := by
      rintro _ ⟨y, rfl⟩
      have : D 0 y ∈ LinearMap.range δ0 := ⟨y, rfl⟩
      rw [hδ0] at this
      exact this
    obtain ⟨l, hl⟩ := exists_lift_of_range_le (d 0) (ε ∘ₗ D 0) le
    exact ⟨⟨(ε, l), hl⟩, rfl⟩
  have fs : ∀ m (q : FS m), ∃ q' : FS (m + 1), q'.1.1 = q.1.2 := by
    intro m q
    have le : LinearMap.range (q.1.2 ∘ₗ D (m + 1)) ≤ LinearMap.range (d (m + 1)) := by
      rintro _ ⟨y, rfl⟩
      have e := LinearMap.congr_fun q.2 (D (m + 1) y)
      rw [LinearMap.comp_apply, LinearMap.comp_apply, DD, map_zero] at e
      exact hex m _ e
    obtain ⟨l, hl⟩ := exists_lift_of_range_le _ _ le
    exact ⟨⟨(q.1.2, l), hl⟩, rfl⟩
  choose Fn hFn using fs
  let fseq : ∀ m, FS m := fun m => Nat.rec f0.choose (fun m q => Fn m q) m
  let f : ∀ m, F m →ₗ[S] C m := fun m => (fseq m).1.1
  have fcomm : ∀ m y, d m (f (m + 1) y) = f m (D m y) := fun m y => by
    have e : f (m + 1) = (fseq m).1.2 := hFn m (fseq m)
    rw [e]
    exact LinearMap.congr_fun (fseq m).2 y
  have fzero : f 0 = ε := f0.choose_spec
  let KS := fun m => {q : (C m →ₗ[S] C (m + 1)) × (C (m + 1) →ₗ[S] C (m + 2)) //
    d (m + 1) ∘ₗ q.2 + q.1 ∘ₗ d m = LinearMap.id - f (m + 1) ∘ₗ g (m + 1)}
  have closed : ∀ m (k : C m →ₗ[S] C (m + 1)),
      (∀ z, d m (z - f (m + 1) (g (m + 1) z) - k (d m z)) = 0) →
      ∃ l : C (m + 1) →ₗ[S] C (m + 2),
        d (m + 1) ∘ₗ l + k ∘ₗ d m = LinearMap.id - f (m + 1) ∘ₗ g (m + 1) := by
    intro m k hk
    have le : LinearMap.range (LinearMap.id - f (m + 1) ∘ₗ g (m + 1) - k ∘ₗ d m) ≤
        LinearMap.range (d (m + 1)) := by
      rintro _ ⟨z, rfl⟩
      exact hex m _ (hk z)
    obtain ⟨l, hl⟩ := exists_lift_of_range_le _ _ le
    exact ⟨l, by rw [hl, sub_add_cancel]⟩
  have k0 : ∃ q : KS 0, True := by
    have base : ∀ z : C 0, z - f 0 (g 0 z) = 0 := fun z => by
      rw [fzero, gzero]
      have e := LinearMap.congr_fun hsec0 z
      rw [LinearMap.comp_apply, LinearMap.id_apply] at e
      rw [e, sub_self]
    obtain ⟨l, hl⟩ := closed 0 0 fun z => by
      rw [LinearMap.zero_apply, sub_zero, map_sub, fcomm, gcomm, base]
    exact ⟨⟨(0, l), hl⟩, trivial⟩
  have ks : ∀ m (q : KS m), ∃ q' : KS (m + 1), q'.1.1 = q.1.2 := by
    intro m q
    obtain ⟨l, hl⟩ := closed (m + 1) q.1.2 fun z => by
      have e := LinearMap.congr_fun q.2 (d (m + 1) z)
      rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply, dd, map_zero,
        add_zero] at e
      have gc : D (m + 1) (g (m + 1 + 1) z) = g (m + 1) (d (m + 1) z) := gcomm (m + 1) z
      have fc : d (m + 1) (f (m + 1 + 1) (g (m + 1 + 1) z)) =
          f (m + 1) (D (m + 1) (g (m + 1 + 1) z)) := fcomm (m + 1) _
      rw [map_sub, map_sub, fc, gc, e]
      exact sub_self _
    exact ⟨⟨(q.1.2, l), hl⟩, rfl⟩
  choose K hK using ks
  let kseq : ∀ m, KS m := fun m => Nat.rec k0.choose (fun m q => K m q) m
  refine ⟨(chain n).1, (chain n).2.1, D n, f (n + 1), fun y hy => ?_, fun z hz => ?_⟩
  · rw [fcomm]
    exact Submodule.smul_top_le_comap_smul_top J (f n) hy
  · refine ⟨g (n + 1) z, ?_, (kseq n).1.2 z, (kseq n).1.1 (d n z),
      Submodule.smul_top_le_comap_smul_top J (kseq n).1.1 hz, ?_⟩
    · rw [gcomm]
      exact Submodule.smul_top_le_comap_smul_top J (g n) hz
    · have e := LinearMap.congr_fun (kseq n).2 z
      rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.sub_apply,
        LinearMap.id_apply, LinearMap.comp_apply] at e
      rw [add_assoc, e]
      abel

end FiniteResolution

section Conclusion

variable (x) in
def basedInclusion (n : ℕ) : (BasedCube x n →₀ ℤ) →ₗ[ℤ] NChains ℤ X n :=
  Finsupp.linearCombination ℤ fun u => cube u.1

theorem basedInclusion_baseCell (n : ℕ) (w : Cube X n) (hw : IsBased x w) :
    basedInclusion x n (baseCell n w 1) = cube w := by
  classical
  unfold baseCell
  by_cases hd : Degenerate w
  · rw [dite_eq_right (fun h => h.2 hd), LinearMap.zero_apply, map_zero]
    exact (cube_degenerate hd).symm
  · rw [dite_eq_left ⟨hw, hd⟩, Finsupp.lsingle_apply, basedInclusion,
      Finsupp.linearCombination_single, one_smul]

theorem basedInclusion_boundary (n : ℕ) (c : BasedCube x (n + 1) →₀ ℤ) :
    basedInclusion x n (baseBoundaryZ n c) = boundary ℤ X n (basedInclusion x (n + 1) c) := by
  have h : basedInclusion x n ∘ₗ baseBoundaryZ n =
      boundary ℤ X n ∘ₗ basedInclusion x (n + 1) := by
    refine Finsupp.lhom_ext' fun u => LinearMap.ext_ring ?_
    change basedInclusion x n (baseBoundaryZ n (Finsupp.single u 1)) =
      boundary ℤ X n (basedInclusion x (n + 1) (Finsupp.single u 1))
    have e : basedInclusion x (n + 1) (Finsupp.single u 1) = cube u.1 := by
      rw [basedInclusion, Finsupp.linearCombination_single, one_smul]
    rw [e, baseBoundaryZ, Finsupp.lsum_single, LinearMap.sum_apply, boundary_cube,
      cubeBoundary_eq_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [LinearMap.smul_apply, map_zsmul, LinearMap.sub_apply, map_sub,
      basedInclusion_baseCell n _ (u.2.1.face _ _), basedInclusion_baseCell n _ (u.2.1.face _ _)]
  exact LinearMap.congr_fun h c

open Classical in
variable (x) in
def basedProjection (n : ℕ) : NChains ℤ X n →ₗ[ℤ] (BasedCube x n →₀ ℤ) :=
  NChains.lift (fun w => if h : IsBased x w ∧ ¬Degenerate w then Finsupp.single ⟨w, h⟩ 1 else 0)
    fun _ hw => dite_eq_right fun h => h.2 hw

theorem basedInclusion_injective (n : ℕ) : Function.Injective (basedInclusion x n) := by
  have h : basedProjection x n ∘ₗ basedInclusion x n = LinearMap.id := by
    refine Finsupp.lhom_ext' fun u => LinearMap.ext_ring ?_
    change basedProjection x n (basedInclusion x n (Finsupp.single u 1)) = Finsupp.single u 1
    rw [basedInclusion, Finsupp.linearCombination_single, one_smul, basedProjection,
      NChains.lift_cube, dite_eq_left u.2]
  exact Function.LeftInverse.injective (LinearMap.congr_fun h)

theorem range_basedInclusion (n : ℕ) :
    LinearMap.range (basedInclusion x n) = basedChains ℤ x n := by
  refine le_antisymm ?_ (basedChains_induction fun w hw =>
    ⟨baseCell n w 1, basedInclusion_baseCell n w hw⟩)
  rw [basedInclusion, Finsupp.range_linearCombination, Submodule.span_le]
  rintro _ ⟨u, rfl⟩
  exact cube_mem_basedChains u.2.1

theorem finite_basedCube_zero : Finite (BasedCube x 0) := by
  refine Finite.of_injective (fun _ => ()) fun a b _ => ?_
  refine Subtype.ext (ContinuousMap.ext fun t => ?_)
  have e : t = vertexPoint fun i : Fin 0 => i.elim0 := funext fun i => i.elim0
  rw [e]
  exact (a.2.1 _).trans (b.2.1 _).symm

variable (x) in
def basedCycles : (n : ℕ) → Submodule ℤ (BasedCube x n →₀ ℤ)
  | 0 => ⊤
  | m + 1 => LinearMap.ker (baseBoundaryZ m)

theorem hfg_of_based [PathConnectedSpace X] (x : X) (n : ℕ)
    (h : ((basedCycles x n).map (LinearMap.range (baseBoundaryZ n)).mkQ).FG) : HFG ℤ X n := by
  rw [hfg_iff_reduced (basedReduction x)]
  have red : ∀ n, (basedReduction x).chains ℤ n = basedChains ℤ x n := fun _ => rfl
  have bd : (LinearMap.range (baseBoundaryZ (x := x) n)).map (basedInclusion x n) =
      ((basedReduction x).chains ℤ (n + 1)).map (boundary ℤ X n) := by
    rw [red, ← range_basedInclusion, ← LinearMap.range_comp, ← LinearMap.range_comp]
    congr 1
    exact LinearMap.ext fun c => basedInclusion_boundary n c
  have le : LinearMap.range (baseBoundaryZ (x := x) n) ≤
      (((basedReduction x).chains ℤ (n + 1)).map (boundary ℤ X n)).comap (basedInclusion x n) :=
    Submodule.map_le_iff_le_comap.mp bd.le
  let ψ := Submodule.mapQ _ _ (basedInclusion x n) le
  have img : (((basedCycles x n).map (LinearMap.range (baseBoundaryZ n)).mkQ).map ψ) =
      (homologyCycles ℤ X n ⊓ (basedReduction x).chains ℤ n).map
        (((basedReduction x).chains ℤ (n + 1)).map (boundary ℤ X n)).mkQ := by
    rw [← Submodule.map_comp, Submodule.mapQ_mkQ, Submodule.map_comp]
    congr 1
    rw [red]
    cases n with
    | zero =>
      change Submodule.map _ ⊤ = ⊤ ⊓ _
      rw [Submodule.map_top, top_inf_eq, range_basedInclusion]
    | succ m =>
      refine le_antisymm ?_ ?_
      · rintro _ ⟨c, hc, rfl⟩
        refine ⟨LinearMap.mem_ker.mpr ?_, range_basedInclusion (x := x) (m + 1) ▸ ⟨c, rfl⟩⟩
        rw [← basedInclusion_boundary, LinearMap.mem_ker.mp hc, map_zero]
      · rintro z ⟨hz, hm⟩
        obtain ⟨c, rfl⟩ := (range_basedInclusion (x := x) (m + 1)).symm ▸ hm
        refine ⟨c, LinearMap.mem_ker.mpr (basedInclusion_injective m ?_), rfl⟩
        rw [basedInclusion_boundary, map_zero]
        exact LinearMap.mem_ker.mp hz
  change Submodule.FG _
  rw [← img]
  exact h.map ψ

theorem hfg_of_aspherical {X : Type u} [TopologicalSpace X] [PathConnectedSpace X] (x : X)
    {G : Type u} [CommGroup G] [Group.FG G] (φ : Loops x ≃ G)
    (hφ : ∀ a b : Loops x, φ (a.trans b) = φ a * φ b)
    (asph : ∀ n, Subsingleton (π_ (n + 2) X x)) (n : ℕ) : HFG ℤ X n := by
  classical
  have : Algebra.FiniteType ℤ (MonoidAlgebra ℤ G) := inferInstance
  have : IsNoetherianRing (MonoidAlgebra ℤ G) := Algebra.FiniteType.isNoetherianRing ℤ _
  obtain ⟨c, compat, degenerate, base⟩ := exists_coneCubes x asph
  refine hfg_of_based x n ?_
  cases n with
  | zero =>
    have := finite_basedCube_zero (x := x)
    exact Module.Finite.fg_top.map _
  | succ n =>
    have finite0 : Finite (BasedCube x 0) := finite_basedCube_zero
    let aI : Ideal (MonoidAlgebra ℤ G) := RingHom.ker (aug (G := G))
    obtain ⟨a, b, δ, f, hf1, hf2⟩ := exists_finite_model
      (S := MonoidAlgebra ℤ G) (fun m => BasedCube x m →₀ MonoidAlgebra ℤ G)
      (fun m => liftedBoundary φ m) (fun m z => liftedBoundary_boundary φ hφ m z)
      (fun m z hz => exact_liftedBoundary φ hφ c compat degenerate base m z hz) aI n
    let Q : Submodule (MonoidAlgebra ℤ G) (Fin b → MonoidAlgebra ℤ G) :=
      (aI • (⊤ : Submodule (MonoidAlgebra ℤ G) (Fin a → MonoidAlgebra ℤ G))).comap δ
    let π := proj (G := G) (x := x)
    have πz : ∀ m c, π m c = 0 ↔ c ∈ aI • (⊤ : Submodule (MonoidAlgebra ℤ G)
        (BasedCube x m →₀ MonoidAlgebra ℤ G)) := fun m c => proj_eq_zero_iff m c
    have πsurj : ∀ m, Function.Surjective (π m) := fun m =>
      Finsupp.mapRange_surjective (e := (aug (G := G)).toRingHom.toAddMonoidHom) (map_zero _)
        fun k => ⟨algebraMap ℤ _ k, (aug (G := G)).commutes k⟩
    have πf : ∀ y ∈ Q, baseBoundaryZ n (π (n + 1) (f y)) = 0 := fun y hy => by
      rw [← proj_liftedBoundary φ, πz]
      exact hf1 y hy
    let H := (LinearMap.ker (baseBoundaryZ (x := x) n)).map
      (LinearMap.range (baseBoundaryZ (x := x) (n + 1))).mkQ
    let F := Fin b → MonoidAlgebra ℤ G
    let J : Submodule (MonoidAlgebra ℤ G) F := aI • ⊤
    let coeff : Fin b → F := fun i => Pi.single i 1
    have fgQ : ((Q.restrictScalars ℤ).map (J.restrictScalars ℤ).mkQ).FG := by
      have : Module.Finite ℤ (F ⧸ J.restrictScalars ℤ) := by
        refine ⟨⟨Finset.univ.image fun i => (J.restrictScalars ℤ).mkQ (coeff i), ?_⟩⟩
        refine eq_top_iff.mpr fun q _ => ?_
        obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ q
        have e : (J.restrictScalars ℤ).mkQ y =
            ∑ i, aug (y i) • (J.restrictScalars ℤ).mkQ (coeff i) := by
          have s : ∑ i, aug (y i) • (J.restrictScalars ℤ).mkQ (coeff i) =
              (J.restrictScalars ℤ).mkQ (∑ i, aug (y i) • coeff i) := by
            rw [map_sum]
            exact Finset.sum_congr rfl fun i _ => (map_zsmul _ _ _).symm
          rw [s, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
          have d : y - ∑ i, aug (y i) • coeff i =
              ∑ i, (y i - algebraMap ℤ (MonoidAlgebra ℤ G) (aug (y i))) • coeff i := by
            have e : ∀ i, y i • coeff i = Pi.single i (y i) := fun i => by
              funext k
              change y i * (Pi.single i 1 : Fin b → MonoidAlgebra ℤ G) k =
                (Pi.single i (y i) : Fin b → MonoidAlgebra ℤ G) k
              rw [Pi.single_apply, Pi.single_apply, mul_ite, mul_one, mul_zero]
            have t : ∀ i, (y i - algebraMap ℤ (MonoidAlgebra ℤ G) (aug (y i))) • coeff i =
                Pi.single i (y i) - aug (y i) • coeff i := fun i => by
              rw [sub_smul, algebraMap_smul, e]
            rw [Finset.sum_congr rfl fun i _ => t i, Finset.sum_sub_distrib,
              Finset.univ_sum_single]
          change _ ∈ J
          rw [d]
          refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem_smul ?_ Submodule.mem_top
          change aug (y i - algebraMap ℤ (MonoidAlgebra ℤ G) (aug (y i))) = 0
          rw [map_sub, AlgHom.commutes, Algebra.algebraMap_self_apply, sub_self]
        rw [e]
        refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
        rw [Finset.coe_image]
        exact ⟨i, Finset.mem_univ i, rfl⟩
      exact IsNoetherian.noetherian _
    have πfJ : ∀ y ∈ J, π (n + 1) (f y) = 0 := fun y hy =>
      (πz _ _).mpr (Submodule.smul_top_le_comap_smul_top aI f hy)
    let g : (Q.restrictScalars ℤ) →ₗ[ℤ] (BasedCube x (n + 1) →₀ ℤ) ⧸
        LinearMap.range (baseBoundaryZ (x := x) (n + 1)) :=
      (LinearMap.range (baseBoundaryZ (x := x) (n + 1))).mkQ ∘ₗ
        (π (n + 1)).toIntLinearMap ∘ₗ (f.restrictScalars ℤ) ∘ₗ (Q.restrictScalars ℤ).subtype
    let h : (Q.restrictScalars ℤ) →ₗ[ℤ] F ⧸ J.restrictScalars ℤ :=
      (J.restrictScalars ℤ).mkQ ∘ₗ (Q.restrictScalars ℤ).subtype
    change H.FG
    refine fg_of_fg_ker_range (R := ℤ) g h (E := (Q.restrictScalars ℤ).map
      (J.restrictScalars ℤ).mkQ) (B := ⊥) fgQ ?_ Submodule.fg_bot bot_le ?_ fun y hy => ?_
    · rintro _ ⟨y, rfl⟩
      exact ⟨y.1, y.2, rfl⟩
    · refine le_antisymm ?_ ?_
      · rintro _ ⟨z, hz, rfl⟩
        obtain ⟨z', hz'⟩ := πsurj (n + 1) z
        have dz : liftedBoundary φ n z' ∈ aI • (⊤ : Submodule (MonoidAlgebra ℤ G)
            (BasedCube x n →₀ MonoidAlgebra ℤ G)) := by
          rw [← πz]
          change proj n (liftedBoundary φ n z') = 0
          rw [proj_liftedBoundary φ]
          change baseBoundaryZ n (π (n + 1) z') = 0
          rw [hz']
          exact hz
        obtain ⟨y, hy, w, t, ht, e⟩ := hf2 z' dz
        refine ⟨⟨y, hy⟩, ?_⟩
        change (LinearMap.range (baseBoundaryZ (x := x) (n + 1))).mkQ (π (n + 1) (f y)) =
          (LinearMap.range (baseBoundaryZ (x := x) (n + 1))).mkQ z
        rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
        have t0 : π (n + 1) t = 0 := (πz _ _).mpr ht
        have ew : π (n + 1) (liftedBoundary φ (n + 1) w) = baseBoundaryZ (n + 1) (π (n + 2) w) :=
          proj_liftedBoundary φ (n + 1) w
        have ez : z = π (n + 1) (f y) + baseBoundaryZ (n + 1) (π (n + 2) w) := by
          rw [← hz', e, map_add, map_add, ew, t0, add_zero]
        refine ⟨-π (n + 2) w, ?_⟩
        rw [map_neg, ez, sub_add_cancel_left]
      · rintro _ ⟨y, rfl⟩
        exact ⟨π (n + 1) (f y.1), LinearMap.mem_ker.mpr (πf y.1 y.2), rfl⟩
    · rw [Submodule.mem_bot]
      change (J.restrictScalars ℤ).mkQ y.1 = 0 at hy
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hy
      change (LinearMap.range (baseBoundaryZ (x := x) (n + 1))).mkQ (π (n + 1) (f y.1)) = 0
      rw [πfJ y.1 hy, map_zero]

end Conclusion

end Novikov.Serre
