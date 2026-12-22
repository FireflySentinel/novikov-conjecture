module

public import Novikov.SerreClass.Fibration
public import Novikov.SerreClass.HomotopyMap
public import Mathlib.Topology.CompactOpen
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.QuotientGroup.Finite
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup

@[expose] public section

noncomputable section

open Set ContinuousMap
open scoped Topology Topology.Homotopy unitInterval

namespace Novikov.Serre

universe u v

variable {X : Type u} {Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

abbrev MappingPathSpace (f : C(X, Y)) := {z : X × C(I, Y) // z.2 0 = f z.1}

def pathEnd (f : C(X, Y)) : C(MappingPathSpace f, Y) :=
  ⟨fun z => z.1.2 1, (continuous_eval_const 1).comp (continuous_snd.comp continuous_subtype_val)⟩

def pathSection (f : C(X, Y)) : C(X, MappingPathSpace f) :=
  ⟨fun x => ⟨(x, ContinuousMap.const I (f x)), rfl⟩,
    (continuous_id.prodMk (ContinuousMap.const'.continuous.comp f.continuous)).subtype_mk _⟩

def pathRetraction (f : C(X, Y)) : C(MappingPathSpace f, X) :=
  ⟨fun z => z.1.1, continuous_fst.comp continuous_subtype_val⟩

theorem pathRetraction_comp_pathSection (f : C(X, Y)) :
    (pathRetraction f).comp (pathSection f) = ContinuousMap.id X :=
  ContinuousMap.ext fun _ => rfl

def pathShrink (f : C(X, Y)) :
    ((pathSection f).comp (pathRetraction f)).Homotopy (ContinuousMap.id (MappingPathSpace f)) where
  toFun q := ⟨(q.2.1.1, q.2.1.2.comp ⟨fun s => q.1 * s, by
      exact Continuous.subtype_mk (continuous_const.mul continuous_subtype_val) _⟩), by
    change q.2.1.2 (q.1 * 0) = f q.2.1.1
    rw [mul_zero]
    exact q.2.2⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.prodMk
      (continuous_fst.comp (continuous_subtype_val.comp continuous_snd)) ?_) _
    refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    have h1 : Continuous fun q : (I × MappingPathSpace f) × I => q.1.2.1.2 :=
      continuous_snd.comp (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))
    have h2 : Continuous fun q : (I × MappingPathSpace f) × I => q.1.1 * q.2 :=
      Continuous.subtype_mk ((continuous_subtype_val.comp
        (continuous_fst.comp continuous_fst)).mul
        (continuous_subtype_val.comp continuous_snd)) _
    exact continuous_eval.comp (h1.prodMk h2)
  map_zero_left z := by
    refine Subtype.ext (Prod.ext rfl (ContinuousMap.ext fun s => ?_))
    change z.1.2 (0 * s) = f z.1.1
    rw [zero_mul]
    exact z.2
  map_one_left z := by
    refine Subtype.ext (Prod.ext rfl (ContinuousMap.ext fun s => ?_))
    change z.1.2 (1 * s) = z.1.2 s
    rw [one_mul]

theorem isSerreFibration_pathEnd (f : C(X, Y)) : IsSerreFibration (pathEnd f) := by
  intro n g H hH
  let π : ℝ → I := projIcc 0 1 zero_le_one
  have πc : Continuous π := continuous_projIcc
  have π0 : π 0 = 0 := projIcc_left _
  have π1 : π 1 = 1 := projIcc_right _
  have πv : ∀ x : I, π x = x := fun x => projIcc_val _ x
  let γ : C((Fin n → I) × I, C(I, Y)) := (ContinuousMap.curry
    (⟨fun q : ((Fin n → I) × I) × I =>
      if (q.2 : ℝ) * (1 + q.1.2) ≤ 1 then
        (g q.1.1).1.2 (π ((q.2 : ℝ) * (1 + q.1.2)))
      else H (q.1.1, π ((q.2 : ℝ) * (1 + q.1.2) - 1)), by
    have s : Continuous fun q : ((Fin n → I) × I) × I => (q.2 : ℝ) * (1 + q.1.2) :=
      (continuous_subtype_val.comp continuous_snd).mul
        (continuous_const.add (continuous_subtype_val.comp (continuous_snd.comp continuous_fst)))
    have a : Continuous fun q : ((Fin n → I) × I) × I => ((g q.1.1).1.2 : C(I, Y)) :=
      continuous_snd.comp (continuous_subtype_val.comp
        (g.continuous.comp (continuous_fst.comp continuous_fst)))
    refine Continuous.if_le
      (continuous_eval.comp (a.prodMk (πc.comp s)))
      (H.continuous.comp ((continuous_fst.comp continuous_fst).prodMk
        (πc.comp (s.sub continuous_const)))) s continuous_const ?_
    intro q hq
    rw [hq, sub_self, π1, π0]
    exact (hH q.1.1).symm⟩))
  have γ0 : ∀ z : (Fin n → I) × I, γ z 0 = f (g z.1).1.1 := by
    intro z
    change ite _ _ _ = _
    rw [show ((0 : I) : ℝ) = 0 from rfl, zero_mul, ite_eq_left (zero_le_one' ℝ), π0]
    exact (g z.1).2
  let G : C((Fin n → I) × I, MappingPathSpace f) :=
    ⟨fun z => ⟨((g z.1).1.1, γ z), γ0 z⟩, ((continuous_fst.comp (continuous_subtype_val.comp
      (g.continuous.comp continuous_fst))).prodMk γ.continuous).subtype_mk _⟩
  refine ⟨G, fun z => ?_, fun x => ?_⟩
  · change γ z 1 = H z
    change ite _ _ _ = _
    rw [show ((1 : I) : ℝ) = 1 from rfl, one_mul]
    have h2 := z.2.2
    split_ifs with h
    · have h0 : (z.2 : ℝ) = 0 := le_antisymm (by linarith) h2.1
      have e : z = (z.1, 0) := Prod.ext rfl (Subtype.ext h0)
      have p1 : π (1 + z.2) = 1 := by
        rw [h0, add_zero, π1]
      rw [p1]
      conv_rhs => rw [e]
      exact (hH z.1).symm
    · have p1 : π (1 + z.2 - 1) = z.2 := by
        rw [add_sub_cancel_left]
        exact πv _
      rw [p1]
  · refine Subtype.ext (Prod.ext rfl (ContinuousMap.ext fun s => ?_))
    change ite _ _ _ = (g x).1.2 s
    rw [show ((0 : I) : ℝ) = 0 from rfl, add_zero, mul_one, ite_eq_left s.2.2, πv]

section LongExact

variable {E B : Type u} [TopologicalSpace E] [TopologicalSpace B] (p : C(E, B)) (e : E)

abbrev Fibre := {z : E // p z = p e}

def fibreBase : Fibre p e := ⟨e, rfl⟩

def fibreInclusion : C(Fibre p e, E) := ⟨Subtype.val, continuous_subtype_val⟩

structure NullInTotal {n : ℕ} (a : GenLoop (Fin n) (Fibre p e) (fibreBase p e)) where
  map : C(I × (Fin n → I), E)
  zero : ∀ y, map (0, y) = (a.1 y).1
  one : ∀ y, map (1, y) = e
  side : ∀ s, ∀ y ∈ Cube.boundary (Fin n), map (s, y) = e

variable {p e}

def NullInTotal.cube {n : ℕ} {a : GenLoop (Fin n) (Fibre p e) (fibreBase p e)}
    (α : NullInTotal p e a) : C(Fin (n + 1) → I, E) :=
  α.map.comp ⟨fun t => (t 0, Fin.tail t),
    (continuous_apply 0).prodMk (continuous_pi fun i => continuous_apply i.succ)⟩

def NullInTotal.loop {n : ℕ} {a : GenLoop (Fin n) (Fibre p e) (fibreBase p e)}
    (α : NullInTotal p e a) : GenLoop (Fin (n + 1)) B (p e) :=
  ⟨p.comp α.cube, fun t ht => by
    change p (α.map (t 0, Fin.tail t)) = p e
    obtain ⟨i, hi⟩ := ht
    induction i using Fin.cases with
    | zero =>
      rcases hi with h | h
      · rw [h, α.zero]
        exact (a.1 (Fin.tail t)).2
      · rw [h, α.one]
    | succ i => rw [α.side _ _ ⟨i, hi⟩]⟩

theorem exists_nullInTotal {n : ℕ} (a : GenLoop (Fin n) (Fibre p e) (fibreBase p e))
    (h : GenLoop.Homotopic (genLoopMap (fibreInclusion p e) (fibreBase p e) a) GenLoop.const) :
    Nonempty (NullInTotal p e a) := by
  obtain ⟨H⟩ := h
  refine ⟨⟨H.toContinuousMap, H.apply_zero, H.apply_one, fun s y hy => ?_⟩⟩
  refine (H.eq_fst s hy).trans ?_
  change (a.1 y).1 = e
  rw [a.2 y hy]
  rfl

theorem homotopic_of_loop_homotopic (hp : IsSerreFibration p) {n : ℕ}
    {a b : GenLoop (Fin n) (Fibre p e) (fibreBase p e)} (α : NullInTotal p e a)
    (β : NullInTotal p e b) (h : GenLoop.Homotopic α.loop β.loop) : GenLoop.Homotopic a b := by
  classical
  obtain ⟨H⟩ := h
  let r : (Fin 1 → I) → I := fun c => unitInterval.symm (c 0)
  have rc : Continuous r := unitInterval.continuous_symm.comp (continuous_apply 0)
  let cons : (Fin 1 → I) × (Fin (n + 1) → I) → (Fin (n + 1) → I) :=
    fun z => Fin.cons (r z.1) (Fin.tail z.2)
  have consc : Continuous cons := by
    refine continuous_pi fun i => ?_
    induction i using Fin.cases with
    | zero =>
      change Continuous fun z : (Fin 1 → I) × (Fin (n + 1) → I) => r z.1
      exact rc.comp continuous_fst
    | succ i =>
      change Continuous fun z : (Fin 1 → I) × (Fin (n + 1) → I) => z.2 i.succ
      exact (continuous_apply i.succ).comp continuous_snd
  let f : C((Fin 1 → I) × (Fin (n + 1) → I), B) :=
    ⟨fun z => H (z.2 0, cons z), H.continuous.comp
      (((continuous_apply 0).comp continuous_snd).prodMk consc)⟩
  let g : (Fin 1 → I) × (Fin (n + 1) → I) → E := fun z =>
    if z.1 = 0 ∨ ∃ i : Fin n, z.2 i.succ = 0 ∨ z.2 i.succ = 1 then e
    else if z.2 0 = 0 then α.map (r z.1, Fin.tail z.2) else β.map (r z.1, Fin.tail z.2)
  have r1 : r 0 = 1 := unitInterval.symm_zero
  have gside : ∀ z : (Fin 1 → I) × (Fin (n + 1) → I),
      (z.1 = 0 ∨ ∃ i : Fin n, z.2 i.succ = 0 ∨ z.2 i.succ = 1) → g z = e := fun z h => ite_eq_left h
  have g0 : ∀ z : (Fin 1 → I) × (Fin (n + 1) → I), z.2 0 = 0 → g z = α.map (r z.1, Fin.tail z.2) := by
    intro z h
    simp only [g]
    split_ifs with h1
    · rcases h1 with h1 | ⟨i, hi⟩
      · rw [h1, r1, α.one]
      · exact (α.side _ _ ⟨i, hi⟩).symm
    · rfl
  have g1 : ∀ z : (Fin 1 → I) × (Fin (n + 1) → I), z.2 0 = 1 → g z = β.map (r z.1, Fin.tail z.2) := by
    intro z h
    have h0 : z.2 0 ≠ 0 := by rw [h]; exact one_ne_zero
    simp only [g]
    split_ifs with h1
    · rcases h1 with h1 | ⟨i, hi⟩
      · rw [h1, r1, β.one]
      · exact (β.side _ _ ⟨i, hi⟩).symm
    · rfl
  have gc : ContinuousOn g (boxSet 1 (n + 1)) := by
    let S : Fin (n + 3) → Set ((Fin 1 → I) × (Fin (n + 1) → I)) :=
      Fin.cons {z | z.1 = 0} (Fin.cons {z | z.2 0 = 0} (Fin.cons {z | z.2 0 = 1}
        fun i : Fin n => {z | z.2 i.succ = 0 ∨ z.2 i.succ = 1}) ∘ Fin.cast (by omega))
    have T : boxSet 1 (n + 1) ⊆ {z | z.1 = 0} ∪ {z | z.2 0 = 0} ∪ {z | z.2 0 = 1} ∪
        ⋃ i : Fin n, {z | z.2 i.succ = 0 ∨ z.2 i.succ = 1} := by
      rintro z (h | ⟨j, hj⟩)
      · exact Or.inl (Or.inl (Or.inl h))
      · induction j using Fin.cases with
        | zero =>
          rcases hj with h | h
          · exact Or.inl (Or.inl (Or.inr h))
          · exact Or.inl (Or.inr h)
        | succ j => exact Or.inr (mem_iUnion.mpr ⟨j, hj⟩)
    have c1 : IsClosed {z : (Fin 1 → I) × (Fin (n + 1) → I) | z.1 = 0} :=
      isClosed_eq continuous_fst continuous_const
    have c2 : ∀ (j : Fin (n + 1)) (c : I),
        IsClosed {z : (Fin 1 → I) × (Fin (n + 1) → I) | z.2 j = c} := fun j c =>
      isClosed_eq ((continuous_apply j).comp continuous_snd) continuous_const
    have c3 : ∀ i : Fin n,
        IsClosed {z : (Fin 1 → I) × (Fin (n + 1) → I) | z.2 i.succ = 0 ∨ z.2 i.succ = 1} :=
      fun i => (c2 _ _).union (c2 _ _)
    have k1 : ContinuousOn g {z | z.1 = 0} :=
      (continuousOn_const (c := e)).congr fun z hz => gside z (Or.inl hz)
    have k2 : ContinuousOn g {z | z.2 0 = 0} := by
      have c : Continuous fun z : (Fin 1 → I) × (Fin (n + 1) → I) =>
          α.map (r z.1, Fin.tail z.2) := α.map.continuous.comp ((rc.comp continuous_fst).prodMk
        (continuous_pi fun i => (continuous_apply i.succ).comp continuous_snd))
      exact c.continuousOn.congr fun z hz => g0 z hz
    have k3 : ContinuousOn g {z | z.2 0 = 1} := by
      have c : Continuous fun z : (Fin 1 → I) × (Fin (n + 1) → I) =>
          β.map (r z.1, Fin.tail z.2) := β.map.continuous.comp ((rc.comp continuous_fst).prodMk
        (continuous_pi fun i => (continuous_apply i.succ).comp continuous_snd))
      exact c.continuousOn.congr fun z hz => g1 z hz
    have k4 : ContinuousOn g (⋃ i : Fin n, {z | z.2 i.succ = 0 ∨ z.2 i.succ = 1}) :=
      (locallyFinite_of_finite _).continuousOn_iUnion c3 fun i =>
        (continuousOn_const (c := e)).congr fun z hz => gside z (Or.inr ⟨i, hz⟩)
    exact (((k1.union_of_isClosed k2 c1 (c2 _ _)).union_of_isClosed k3 (c1.union (c2 _ _))
      (c2 _ _)).union_of_isClosed k4 ((c1.union (c2 _ _)).union (c2 _ _))
      (isClosed_iUnion_of_finite c3)).mono T
  have pβ : ∀ t : Fin (n + 1) → I, β.loop.1 t = p (β.map (t 0, Fin.tail t)) := fun _ => rfl
  have pα : ∀ t : Fin (n + 1) → I, α.loop.1 t = p (α.map (t 0, Fin.tail t)) := fun _ => rfl
  have bdry : ∀ z : (Fin 1 → I) × (Fin (n + 1) → I),
      (z.1 = 0 ∨ ∃ i : Fin n, z.2 i.succ = 0 ∨ z.2 i.succ = 1) → f z = p e := by
    intro z h
    have mem : cons z ∈ Cube.boundary (Fin (n + 1)) := by
      rcases h with h | ⟨i, hi⟩
      · refine ⟨0, Or.inr ?_⟩
        change r z.1 = 1
        rw [h, r1]
      · exact ⟨i.succ, hi⟩
    change H (z.2 0, cons z) = p e
    rw [H.eq_fst _ mem]
    exact α.loop.2 _ mem
  have gp : ∀ z ∈ boxSet 1 (n + 1), p (g z) = f z := by
    intro z hz
    by_cases h : z.1 = 0 ∨ ∃ i : Fin n, z.2 i.succ = 0 ∨ z.2 i.succ = 1
    · rw [gside z h, bdry z h]
    · have h0 : z.2 0 = 0 ∨ z.2 0 = 1 := by
        rcases hz with hz | ⟨j, hj⟩
        · exact absurd (Or.inl hz) h
        · induction j using Fin.cases with
          | zero => exact hj
          | succ j => exact absurd (Or.inr ⟨j, hj⟩) h
      have tl : Fin.tail (cons z) = Fin.tail z.2 := Fin.tail_cons _ _
      rcases h0 with h0 | h0
      · rw [g0 z h0]
        change p (α.map (r z.1, Fin.tail z.2)) = H (z.2 0, cons z)
        rw [h0, H.apply_zero]
        change _ = p (α.map (cons z 0, Fin.tail (cons z)))
        rw [tl]
        rfl
      · rw [g1 z h0]
        change p (β.map (r z.1, Fin.tail z.2)) = H (z.2 0, cons z)
        rw [h0, H.apply_one]
        change _ = p (β.map (cons z 0, Fin.tail (cons z)))
        rw [tl]
        rfl
  obtain ⟨h, h1, h2⟩ := hp.lift_box 1 (n + 1) f g gc gp
  let top : C(I × (Fin n → I), (Fin 1 → I) × (Fin (n + 1) → I)) :=
    ⟨fun q => (fun _ => 1, Fin.cons q.1 q.2), continuous_const.prodMk (by
      refine continuous_pi fun i => ?_
      induction i using Fin.cases with
      | zero => exact continuous_fst
      | succ i => exact (continuous_apply i).comp continuous_snd)⟩
  have r2 : r (fun _ => 1) = 0 := unitInterval.symm_one
  have fib : ∀ q, p (h (top q)) = p e := by
    intro q
    rw [h1]
    change H (q.1, Fin.cons (r fun _ => 1) (Fin.tail (Fin.cons (α := fun _ => I) q.1 q.2))) = p e
    have mem : (Fin.cons (r fun _ => 1) (Fin.tail (Fin.cons (α := fun _ => I) q.1 q.2)) :
        Fin (n + 1) → I) ∈ Cube.boundary (Fin (n + 1)) := ⟨0, Or.inl r2⟩
    rw [H.eq_fst _ mem]
    exact α.loop.2 _ mem
  refine ⟨{ toFun := fun q => ⟨h (top q), fib q⟩
            continuous_toFun := (h.continuous.comp top.continuous).subtype_mk _
            map_zero_left := fun y => Subtype.ext ?_
            map_one_left := fun y => Subtype.ext ?_
            prop' := fun s y hy => Subtype.ext ?_ }⟩
  · have mem : top (0, y) ∈ boxSet 1 (n + 1) := Or.inr ⟨0, Or.inl rfl⟩
    change h (top (0, y)) = (a.1 y).1
    rw [h2 _ mem, g0 (top (0, y)) rfl]
    change α.map (r fun _ => 1, Fin.tail (Fin.cons (α := fun _ => I) 0 y)) = _
    rw [r2, Fin.tail_cons, α.zero]
  · have mem : top (1, y) ∈ boxSet 1 (n + 1) := Or.inr ⟨0, Or.inr rfl⟩
    change h (top (1, y)) = (b.1 y).1
    rw [h2 _ mem, g1 (top (1, y)) rfl]
    change β.map (r fun _ => 1, Fin.tail (Fin.cons (α := fun _ => I) 1 y)) = _
    rw [r2, Fin.tail_cons, β.zero]
  · obtain ⟨i, hi⟩ := hy
    have side : (top (s, y)).1 = 0 ∨
        ∃ i : Fin n, (top (s, y)).2 i.succ = 0 ∨ (top (s, y)).2 i.succ = 1 :=
      Or.inr ⟨i, by
        change (Fin.cons (α := fun _ => I) s y) i.succ = 0 ∨
          (Fin.cons (α := fun _ => I) s y) i.succ = 1
        rw [Fin.cons_succ]
        exact hi⟩
    have mem : top (s, y) ∈ boxSet 1 (n + 1) := by
      rcases side with h | ⟨i, hi⟩
      · exact Or.inl h
      · exact Or.inr ⟨i.succ, hi⟩
    change h (top (s, y)) = (a.1 y).1
    rw [h2 _ mem, gside _ side, a.2 y ⟨i, hi⟩]
    rfl

def unitClamp : C(ℝ, I) := ⟨projIcc 0 1 (zero_le_one' ℝ), continuous_projIcc⟩

theorem unitClamp_zero : unitClamp 0 = 0 := projIcc_left (zero_le_one' ℝ)

theorem unitClamp_one : unitClamp 1 = 1 := projIcc_right (zero_le_one' ℝ)

def NullInTotal.extend {n : ℕ} {b : GenLoop (Fin n) (Fibre p e) (fibreBase p e)}
    (β : NullInTotal p e b) (γ : GenLoop (Fin (n + 1)) E e) : NullInTotal p e b where
  map := ⟨fun q => if (q.1 : ℝ) ≤ 1 / 2 then β.map (unitClamp (2 * q.1), q.2)
      else γ.1 (Fin.cons (unitClamp (2 * (q.1 : ℝ) - 1)) q.2), by
    have s : Continuous fun q : I × (Fin n → I) => (q.1 : ℝ) :=
      continuous_subtype_val.comp continuous_fst
    have c : Continuous fun q : I × (Fin n → I) =>
        (Fin.cons (unitClamp (2 * (q.1 : ℝ) - 1)) q.2 : Fin (n + 1) → I) := by
      refine continuous_pi fun i => ?_
      induction i using Fin.cases with
      | zero =>
        change Continuous fun q : I × (Fin n → I) => unitClamp (2 * (q.1 : ℝ) - 1)
        exact unitClamp.continuous.comp ((continuous_const.mul s).sub continuous_const)
      | succ i =>
        change Continuous fun q : I × (Fin n → I) => q.2 i
        exact (continuous_apply i).comp continuous_snd
    refine Continuous.if_le (β.map.continuous.comp
      ((unitClamp.continuous.comp (continuous_const.mul s)).prodMk continuous_snd))
      (γ.1.continuous.comp c) s continuous_const fun q hq => ?_
    have h1 : 2 * (q.1 : ℝ) = 1 := by rw [hq]; norm_num
    rw [h1, sub_self, unitClamp_one, unitClamp_zero]
    exact (β.one q.2).trans (γ.2 _ ⟨0, Or.inl rfl⟩).symm⟩
  zero y := by
    change ite _ _ _ = _
    rw [show ((0 : I) : ℝ) = 0 from rfl, ite_eq_left (by norm_num : (0 : ℝ) ≤ 1 / 2), mul_zero,
      unitClamp_zero]
    exact β.zero y
  one y := by
    change ite _ _ _ = _
    rw [show ((1 : I) : ℝ) = 1 from rfl, ite_eq_right (by norm_num : ¬(1 : ℝ) ≤ 1 / 2)]
    refine γ.2 _ ⟨0, Or.inr ?_⟩
    change unitClamp (2 * 1 - 1) = 1
    rw [show 2 * (1 : ℝ) - 1 = 1 by norm_num, unitClamp_one]
  side s y hy := by
    change ite _ _ _ = _
    split_ifs
    · exact β.side _ _ hy
    · obtain ⟨i, hi⟩ := hy
      refine γ.2 _ ⟨i.succ, ?_⟩
      rwa [Fin.cons_succ]

theorem NullInTotal.loop_extend {n : ℕ} {b : GenLoop (Fin n) (Fibre p e) (fibreBase p e)}
    (β : NullInTotal p e b) (γ : GenLoop (Fin (n + 1)) E e) :
    (β.extend γ).loop = GenLoop.transAt 0 β.loop (genLoopMap p e γ) := by
  refine GenLoop.ext _ _ fun t => ?_
  change p (ite _ _ _) = ite _ _ _
  have upd : ∀ c : I, Function.update t 0 c = Fin.cons c (Fin.tail t) := fun c => by
    conv_lhs => rw [← Fin.cons_self_tail t]
    exact Fin.update_cons_zero _ _ _
  rw [apply_ite p]
  refine if_congr Iff.rfl ?_ ?_
  · change _ = β.loop.1 (Function.update t 0 _)
    rw [upd]
    change p (β.map (_, Fin.tail t)) = p (β.map (_, Fin.tail (Fin.cons _ (Fin.tail t))))
    rw [Fin.tail_cons]
    rfl
  · change _ = p (γ.1 (Function.update t 0 _))
    rw [upd]
    rfl

def fibreMap (n : ℕ) : π_ (n + 1) (Fibre p e) (fibreBase p e) →* π_ (n + 1) E e :=
  homotopyGroupMap (fibreInclusion p e) (fibreBase p e) n

theorem fibreMap_range_le (n : ℕ) : (fibreMap (p := p) (e := e) n).range ≤
    (homotopyGroupMap p e n).ker := by
  rintro _ ⟨a, rfl⟩
  rw [MonoidHom.mem_ker]
  induction a using Quotient.inductionOn with
  | h a =>
    change (⟦genLoopMap p e (genLoopMap (fibreInclusion p e) (fibreBase p e) a)⟧ :
      HomotopyGroup (Fin (n + 1)) B (p e)) = ⟦GenLoop.const⟧
    exact congrArg _ (GenLoop.ext _ _ fun t => (a.1 t).2)

theorem exists_injective_fibreKer (hp : IsSerreFibration p) (n : ℕ) :
    ∃ Φ : (fibreMap (p := p) (e := e) n).ker →
      π_ (n + 2) B (p e) ⧸ (homotopyGroupMap p e (n + 1)).range, Function.Injective Φ := by
  let i := fibreMap (p := p) (e := e) n
  have null : ∀ a : i.ker, ∃ r : GenLoop (Fin (n + 1)) (Fibre p e) (fibreBase p e),
      (⟦r⟧ : π_ (n + 1) (Fibre p e) (fibreBase p e)) = a.1 ∧ Nonempty (NullInTotal p e r) := by
    rintro ⟨a, ha⟩
    induction a using Quotient.inductionOn with
    | h r =>
      refine ⟨r, rfl, exists_nullInTotal r ?_⟩
      exact Quotient.exact (MonoidHom.mem_ker.mp ha)
  choose r hr α using null
  let cls : GenLoop (Fin (n + 2)) B (p e) → π_ (n + 2) B (p e) := fun g =>
    (⟦g⟧ : HomotopyGroup (Fin (n + 2)) B (p e))
  let Φ : i.ker → π_ (n + 2) B (p e) ⧸ (homotopyGroupMap p e (n + 1)).range := fun a =>
    QuotientGroup.mk (cls (α a).some.loop)
  refine ⟨Φ, fun a b hab => Subtype.ext ?_⟩
  rw [← hr a, ← hr b]
  refine Quotient.sound ?_
  obtain ⟨c, hc⟩ := QuotientGroup.eq.mp hab.symm
  revert hc
  induction c using Quotient.inductionOn with
  | h γ =>
    intro hc
    replace hc : cls (genLoopMap p e γ) = (cls (α b).some.loop)⁻¹ * cls (α a).some.loop := hc
    have prod : cls (GenLoop.transAt 0 (α b).some.loop (genLoopMap p e γ)) =
        cls (genLoopMap p e γ) * cls (α b).some.loop :=
      (HomotopyGroup.mul_spec (i := (0 : Fin (n + 2)))).symm
    have key : cls (α a).some.loop = cls ((α b).some.extend γ).loop := by
      rw [(α b).some.loop_extend, prod, hc,
        mul_comm (G := π_ (n + 2) B (p e)) ((cls (α b).some.loop)⁻¹ * cls (α a).some.loop),
        mul_inv_cancel_left]
    exact homotopic_of_loop_homotopic hp (α a).some ((α b).some.extend γ)
      (Quotient.exact (s := GenLoop.Homotopic.setoid (Fin (n + 2)) (p e)) key)

theorem finite_homotopyGroup_fibre (hp : IsSerreFibration p) (n : ℕ)
    (hker : Finite (homotopyGroupMap p e n).ker)
    (hcoker : (homotopyGroupMap p e (n + 1)).range.FiniteIndex) :
    Finite (π_ (n + 1) (Fibre p e) (fibreBase p e)) := by
  have range : Finite (fibreMap (p := p) (e := e) n).range :=
    Finite.of_injective (Subgroup.inclusion (fibreMap_range_le n))
      (Subgroup.inclusion_injective _)
  have kernel : Finite (fibreMap (p := p) (e := e) n).ker := by
    have := hcoker
    obtain ⟨Φ, hΦ⟩ := exists_injective_fibreKer (e := e) hp n
    exact Finite.of_injective Φ hΦ
  have : Finite (π_ (n + 1) (Fibre p e) (fibreBase p e) ⧸ (fibreMap (p := p) (e := e) n).ker) :=
    Finite.of_equiv _ (QuotientGroup.quotientKerEquivRange _).symm.toEquiv
  exact Finite.of_equiv _ (Subgroup.groupEquivQuotientProdSubgroup
    (s := (fibreMap (p := p) (e := e) n).ker)).symm

theorem subsingleton_homotopyGroup_fibre (hp : IsSerreFibration p) (n : ℕ)
    (inj : Function.Injective (homotopyGroupMap p e n))
    (surj : Function.Surjective (homotopyGroupMap p e (n + 1))) :
    Subsingleton (π_ (n + 1) (Fibre p e) (fibreBase p e)) := by
  refine ⟨fun a b => ?_⟩
  have one : ∀ c : π_ (n + 1) (Fibre p e) (fibreBase p e), c = 1 := by
    intro c
    have m : c ∈ (fibreMap (p := p) (e := e) n).ker := by
      have h := fibreMap_range_le (p := p) (e := e) n ⟨c, rfl⟩
      rw [MonoidHom.mem_ker] at h ⊢
      exact inj (h.trans (map_one (homotopyGroupMap p e n)).symm)
    obtain ⟨Φ, hΦ⟩ := exists_injective_fibreKer (e := e) hp n
    have top : (homotopyGroupMap p e (n + 1)).range = ⊤ := MonoidHom.range_eq_top.mpr surj
    have : Subsingleton (π_ (n + 2) B (p e) ⧸ (homotopyGroupMap p e (n + 1)).range) := by
      rw [top]
      exact QuotientGroup.subsingleton_quotient_top
    have e1 : (⟨c, m⟩ : (fibreMap (p := p) (e := e) n).ker) = 1 := hΦ (Subsingleton.elim _ _)
    exact congrArg Subtype.val e1
  rw [one a, one b]

theorem pathConnectedSpace_fibre (hp : IsSerreFibration p) [PathConnectedSpace E]
    [Subsingleton (π_ 1 B (p e))] : PathConnectedSpace (Fibre p e) := by
  refine ⟨⟨fibreBase p e⟩, fun a b => ?_⟩
  let γ := PathConnectedSpace.somePath a.1 b.1
  let loop : Path (p e) (p e) := (γ.map p.continuous).cast a.2.symm b.2.symm
  have : Subsingleton (Path.Homotopic.Quotient (p e) (p e)) :=
    ((homotopyGroupEquivFundamentalGroupOfUnique (Fin 1)).trans
      CategoryTheory.End.homEquiv).symm.subsingleton
  obtain ⟨H⟩ := Path.Homotopic.Quotient.exact
    (Subsingleton.elim (Path.Homotopic.Quotient.mk loop)
      (Path.Homotopic.Quotient.mk (Path.refl (p e))))
  let f : C((Fin 1 → I) × (Fin 1 → I), B) := ⟨fun z => H (z.1 0, z.2 0),
    H.continuous.comp (((continuous_apply 0).comp continuous_fst).prodMk
      ((continuous_apply 0).comp continuous_snd))⟩
  let g : (Fin 1 → I) × (Fin 1 → I) → E := fun z =>
    if z.2 0 = 0 then a.1 else if z.2 0 = 1 then b.1 else γ (z.2 0)
  have g0 : ∀ z : (Fin 1 → I) × (Fin 1 → I), z.1 = 0 → g z = γ (z.2 0) := by
    intro z _
    simp only [g]
    split_ifs with h0 h1
    · rw [h0, γ.source]
    · rw [h1, γ.target]
    · rfl
  have c2 : ∀ c : I, IsClosed {z : (Fin 1 → I) × (Fin 1 → I) | z.2 0 = c} := fun c =>
    isClosed_eq ((continuous_apply 0).comp continuous_snd) continuous_const
  have gc : ContinuousOn g (boxSet 1 1) := by
    have k1 : ContinuousOn g {z | z.1 = 0} :=
      (γ.continuous.comp ((continuous_apply 0).comp continuous_snd)).continuousOn.congr
        fun z hz => g0 z hz
    have k2 : ContinuousOn g {z | z.2 0 = 0} :=
      (continuousOn_const (c := a.1)).congr fun z hz => ite_eq_left hz
    have k3 : ContinuousOn g {z | z.2 0 = 1} :=
      (continuousOn_const (c := b.1)).congr fun z hz => by
        have hz' : z.2 0 = 1 := hz
        have h0 : z.2 0 ≠ 0 := by rw [hz']; exact one_ne_zero
        simp only [g]
        rw [ite_eq_right h0, ite_eq_left hz']
    have c1 : IsClosed {z : (Fin 1 → I) × (Fin 1 → I) | z.1 = 0} :=
      isClosed_eq continuous_fst continuous_const
    refine ((k1.union_of_isClosed k2 c1 (c2 0)).union_of_isClosed k3 (c1.union (c2 0))
      (c2 1)).mono ?_
    rintro z (h | ⟨j, h⟩)
    · exact Or.inl (Or.inl h)
    · obtain rfl : j = 0 := Fin.ext (by omega)
      rcases h with h | h
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
  have gp : ∀ z ∈ boxSet 1 1, p (g z) = f z := by
    intro z hz
    change p (g z) = H (z.1 0, z.2 0)
    by_cases h0 : z.2 0 = 0
    · rw [show g z = a.1 from ite_eq_left h0, h0, a.2]
      exact (H.source _).symm
    by_cases h1 : z.2 0 = 1
    · rw [show g z = b.1 by simp only [g]; rw [ite_eq_right h0, ite_eq_left h1], h1, b.2]
      exact (H.target _).symm
    have z0 : z.1 = 0 := by
      rcases hz with h | ⟨j, h⟩
      · exact h
      · obtain rfl : j = 0 := Fin.ext (by omega)
        rcases h with h | h
        · exact absurd h h0
        · exact absurd h h1
    rw [g0 z z0, z0]
    exact (H.apply_zero (z.2 0)).symm
  obtain ⟨h, h1, h2⟩ := hp.lift_box 1 1 f g gc gp
  let top : I → (Fin 1 → I) × (Fin 1 → I) := fun t => (fun _ => 1, fun _ => t)
  have topc : Continuous top := continuous_const.prodMk (continuous_pi fun _ => continuous_id)
  have fib : ∀ t, p (h (top t)) = p e := by
    intro t
    rw [h1]
    exact H.apply_one t
  refine ⟨{ toFun := fun t => ⟨h (top t), fib t⟩
            continuous_toFun := (h.continuous.comp topc).subtype_mk _
            source' := Subtype.ext ?_
            target' := Subtype.ext ?_ }⟩
  · have mem : top 0 ∈ boxSet 1 1 := Or.inr ⟨0, Or.inl rfl⟩
    change h (top 0) = a.1
    rw [h2 _ mem]
    exact ite_eq_left rfl
  · have mem : top 1 ∈ boxSet 1 1 := Or.inr ⟨0, Or.inr rfl⟩
    change h (top 1) = b.1
    rw [h2 _ mem]
    change (if (1 : I) = 0 then a.1 else if (1 : I) = 1 then b.1 else γ 1) = b.1
    rw [ite_eq_right one_ne_zero, ite_eq_left rfl]

end LongExact

end Novikov.Serre
