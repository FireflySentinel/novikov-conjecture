module

public import Novikov.WallSurgery.Even.Inputs
public import Novikov.WallSurgery.Even.Obstruction
public import Novikov.Fibering.Whitehead.Theorem
public import Novikov.Fibering.ChapterVI.Homology
public import Novikov.Fibering.Finiteness.Domination

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace
open scoped unitInterval ContDiff
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open OAI.Topology.HomotopyGroup

namespace Novikov.WallSurgery.Even

open Novikov.Wall Novikov.LefschetzDuality Novikov.Serre Novikov.Fibering.Whitehead
open Novikov.SmoothCobordism (CompactManifold)
open Novikov.WallSurgery.Normal

universe u

section CoverConnected

variable {π : Type} [Group π] {M : Type u} {Y : Type u} [TopologicalSpace M] [TopologicalSpace Y]
  (U : UniversalCover π Y) (φ : C(M, Y))

theorem nonempty_of_isConnectedMap {k : ℕ} (hφ : IsConnectedMap k φ) (y : Y) : Nonempty M := by
  have he : IsEmpty (Novikov.SmoothCobordism.HandleSphere 0) := inferInstance
  let α : SphereDatum φ 0 :=
    { sphere := ⟨fun z => (he.false z).elim, continuous_of_const fun z => (he.false z).elim⟩
      disc := ContinuousMap.const _ y
      disc_sphere := fun z => (he.false z).elim }
  obtain ⟨h, -⟩ := hφ 0 (Nat.zero_le _) α
  exact ⟨h ⟨0, mem_closedBall_self zero_le_one⟩⟩

theorem simplyConnectedSpace_cover (hφ : IsConnectedMap 2 φ) :
    SimplyConnectedSpace (Cover U φ) := by
  have hne : Nonempty (Cover U φ) := by
    obtain ⟨e⟩ := (inferInstance : Nonempty U.space)
    obtain ⟨m⟩ := nonempty_of_isConnectedMap φ hφ (U.proj e)
    obtain ⟨e', he'⟩ := U.isQuotientCoveringMap.surjective (φ m)
    exact ⟨⟨(m, e'), he'.symm⟩⟩
  have joined : ∀ a b : Cover U φ, Joined a b := by
    intro a b
    obtain ⟨c, hc⟩ := Novikov.HomotopySphere.EvenSurgery.exists_simplex_cube_homeomorph 1
    let γ := PathConnectedSpace.somePath a.1.2 b.1.2
    let D : C(Simplex 1, U.space) :=
      ⟨fun t => γ (c t 0), γ.continuous.comp ((continuous_apply 0).comp c.continuous)⟩
    have hbd : ∀ s : SimplexBoundary.boundary 1, c s.1 0 = 0 ∨ c s.1 0 = 1 := fun s => by
      obtain ⟨j, hj⟩ := (hc s.1).1 s.2
      rwa [Subsingleton.elim j 0] at hj
    have : Finite (SimplexBoundary.boundary 1) := by
      refine Set.Finite.to_subtype (Set.Finite.subset
        ((Set.toFinite ({fun _ => 0, fun _ => 1} : Set (Fin 1 → I))).image c.symm) fun t ht => ?_)
      refine ⟨c t, ?_, c.symm_apply_apply t⟩
      rcases hbd ⟨t, ht⟩ with h | h
      · exact Or.inl (funext fun i => by rw [Subsingleton.elim i 0]; exact h)
      · exact Or.inr (funext fun i => by rw [Subsingleton.elim i 0]; exact h)
    let g : C(SimplexBoundary.boundary 1, Cover U φ) :=
      ⟨fun s => if c s.1 0 = 0 then a else b, continuous_of_discreteTopology⟩
    obtain ⟨h, hg, -⟩ := Novikov.Fibering.Whitehead.exists_relative_lift U φ hφ (by omega) g D
      fun s => by
        change γ (c s.1 0) = Cover.map U φ (if c s.1 0 = 0 then a else b)
        rcases hbd s with h | h
        · rw [h, ite_eq_left rfl, γ.source]
          rfl
        · rw [h, ite_eq_right one_ne_zero, γ.target]
          rfl
    have hend : ∀ (t : I) (x : Cover U φ), (t = 0 ∧ x = a) ∨ (t = 1 ∧ x = b) →
        h (c.symm fun _ => t) = x := by
      intro t x htx
      have hmem : c.symm (fun _ => t) ∈ SimplexBoundary.boundary 1 := by
        rw [hc, c.apply_symm_apply]
        exact ⟨0, htx.imp And.left And.left⟩
      refine (hg ⟨_, hmem⟩).trans ?_
      change (if c (c.symm fun _ => t) 0 = 0 then a else b) = x
      rw [c.apply_symm_apply]
      rcases htx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ite_eq_left rfl
      · exact ite_eq_right one_ne_zero
    exact ⟨{ toFun := fun t => h (c.symm fun _ => t)
             continuous_toFun := h.continuous.comp
              (c.symm.continuous.comp (continuous_pi fun _ => continuous_id))
             source' := hend 0 a (Or.inl ⟨rfl, rfl⟩)
             target' := hend 1 b (Or.inr ⟨rfl, rfl⟩) }⟩
  have : PathConnectedSpace (Cover U φ) := ⟨hne, joined⟩
  refine simply_connected_iff_loops_nullhomotopic.mpr ⟨this, fun x γ => ?_⟩
  obtain ⟨H⟩ : (γ.map (Cover.map U φ).continuous).Homotopic (Path.refl _) :=
    SimplyConnectedSpace.paths_homotopic _ _
  obtain ⟨c, hc⟩ := Novikov.HomotopySphere.EvenSurgery.exists_simplex_cube_homeomorph 2
  let D : C(Simplex 2, U.space) :=
    ⟨fun t => H (c t 0, c t 1), H.continuous.comp
      (((continuous_apply 0).comp c.continuous).prodMk ((continuous_apply 1).comp c.continuous))⟩
  let F : (Fin 2 → I) → Cover U φ := fun v => if v 0 = 0 then γ (v 1) else x
  have hF : ContinuousOn F (Cube.boundary (Fin 2)) := by
    let P : Set (Fin 2 → I) := {v | v 0 = 0}
    let Q : Set (Fin 2 → I) := {v | v 0 = 1 ∨ v 1 = 0 ∨ v 1 = 1}
    have hP : IsClosed P := isClosed_eq (continuous_apply 0) continuous_const
    have hQ : IsClosed Q := (isClosed_eq (continuous_apply 0) continuous_const).union
      ((isClosed_eq (continuous_apply 1) continuous_const).union
        (isClosed_eq (continuous_apply 1) continuous_const))
    have h₁ : ContinuousOn F P :=
      (γ.continuous.comp (continuous_apply 1)).continuousOn.congr fun v (hv : v 0 = 0) =>
        ite_eq_left hv
    have h₂ : ContinuousOn F Q := by
      refine (continuousOn_const (c := x)).congr fun v (hv : v 0 = 1 ∨ v 1 = 0 ∨ v 1 = 1) => ?_
      by_cases h0 : v 0 = 0
      · change (if v 0 = 0 then γ (v 1) else x) = x
        rw [ite_eq_left h0]
        rcases hv with h | h | h
        · exact (zero_ne_one (h0.symm.trans h)).elim
        · rw [h, γ.source]
        · rw [h, γ.target]
      · exact ite_eq_right h0
    refine (h₁.union_of_isClosed h₂ hP hQ).mono fun v hv => ?_
    obtain ⟨j, hj⟩ := hv
    fin_cases j
    · exact hj.imp id Or.inl
    · exact Or.inr (Or.inr hj)
  let g : C(SimplexBoundary.boundary 2, Cover U φ) :=
    ⟨fun s => F (c s.1), hF.comp_continuous (c.continuous.comp continuous_subtype_val)
      fun s => (hc s.1).1 s.2⟩
  have hHs : ∀ s : I, H (s, 0) = x.1.2 := fun s => by
    have h := H.source s
    exact h
  have hHt : ∀ s : I, H (s, 1) = x.1.2 := fun s => by
    have h := H.target s
    exact h
  obtain ⟨h, hg, -⟩ := Novikov.Fibering.Whitehead.exists_relative_lift U φ hφ le_rfl g D fun s => by
    change H (c s.1 0, c s.1 1) = Cover.map U φ (F (c s.1))
    by_cases h0 : c s.1 0 = 0
    · rw [show F (c s.1) = γ (c s.1 1) from ite_eq_left h0, h0]
      exact H.apply_zero _
    · rw [show F (c s.1) = x from ite_eq_right h0]
      change _ = x.1.2
      obtain ⟨j, hj⟩ := (hc s.1).1 s.2
      fin_cases j
      · rcases hj with hj | hj
        · exact (h0 hj).elim
        · rw [show c s.1 0 = 1 from hj]
          exact H.apply_one _
      · rcases hj with hj | hj
        · rw [show c s.1 1 = 0 from hj]
          exact hHs _
        · rw [show c s.1 1 = 1 from hj]
          exact hHt _
  have hbd : ∀ s t : I, (s = 0 ∨ s = 1) ∨ (t = 0 ∨ t = 1) →
      h (c.symm ![s, t]) = F ![s, t] := by
    intro s t hst
    have hmem : c.symm ![s, t] ∈ SimplexBoundary.boundary 2 := by
      rw [hc, c.apply_symm_apply]
      rcases hst with h | h
      · exact ⟨0, h⟩
      · exact ⟨1, h⟩
    refine (hg ⟨_, hmem⟩).trans ?_
    change F (c (c.symm ![s, t])) = F ![s, t]
    rw [c.apply_symm_apply]
  have hcont : Continuous fun q : I × I => h (c.symm ![q.1, q.2]) :=
    h.continuous.comp (c.symm.continuous.comp (continuous_pi fun i => by
      fin_cases i
      · exact continuous_fst
      · exact continuous_snd))
  have h1 : ∀ t : I, h (c.symm ![0, t]) = γ t := fun t => by
    rw [hbd 0 t (Or.inl (Or.inl rfl))]
    exact ite_eq_left rfl
  have h2 : ∀ t : I, h (c.symm ![1, t]) = x := fun t => by
    rw [hbd 1 t (Or.inl (Or.inr rfl))]
    exact ite_eq_right one_ne_zero
  have h3 : ∀ s t : I, t = 0 ∨ t = 1 → h (c.symm ![s, t]) = x := fun s t ht => by
    rw [hbd s t (Or.inr ht)]
    change (if s = 0 then γ t else x) = x
    split_ifs
    · rcases ht with rfl | rfl
      · exact γ.source
      · exact γ.target
    · rfl
  refine ⟨{ toFun := fun q => h (c.symm ![q.1, q.2])
            continuous_toFun := hcont
            map_zero_left := h1
            map_one_left := h2
            prop' := fun s t ht => ?_ }⟩
  change h (c.symm ![s, t]) = γ t
  rcases ht with rfl | ht
  · rw [h3 s 0 (Or.inl rfl), γ.source]
  · obtain rfl : t = 1 := ht
    rw [h3 s 1 (Or.inr rfl), γ.target]

end CoverConnected

section Section

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] (i : C(X, Y))

theorem exists_simplex_closedBall_homeomorph (m : ℕ) :
    ∃ e : Simplex m ≃ₜ closedBall (0 : Fin m → ℝ) 1,
      ∀ t, t ∈ SimplexBoundary.boundary m ↔ ‖(e t : Fin m → ℝ)‖ = 1 := by
  obtain ⟨c, hc⟩ := Novikov.HomotopySphere.EvenSurgery.exists_simplex_cube_homeomorph m
  have hmem : ∀ v : Fin m → I, (fun j => 2 * (v j : ℝ) - 1) ∈ closedBall (0 : Fin m → ℝ) 1 := by
    intro v
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    intro j
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [(v j).2.1, (v j).2.2]
  have hinv : ∀ (x : closedBall (0 : Fin m → ℝ) 1) (j : Fin m), (x.1 j + 1) / 2 ∈ I := by
    intro x j
    have h := (norm_le_pi_norm x.1 j).trans (mem_closedBall_zero_iff.1 x.2)
    rw [Real.norm_eq_abs, abs_le] at h
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  let q : (Fin m → I) ≃ₜ closedBall (0 : Fin m → ℝ) 1 :=
    { toFun := fun v => ⟨fun j => 2 * (v j : ℝ) - 1, hmem v⟩
      invFun := fun x j => ⟨(x.1 j + 1) / 2, hinv x j⟩
      left_inv := fun v => funext fun j => Subtype.ext (by
        change (2 * (v j : ℝ) - 1 + 1) / 2 = v j
        ring)
      right_inv := fun x => Subtype.ext (funext fun j => by
        change 2 * ((x.1 j + 1) / 2) - 1 = x.1 j
        ring)
      continuous_toFun := Continuous.subtype_mk (continuous_pi fun j =>
        (continuous_const.mul (continuous_subtype_val.comp (continuous_apply j))).sub
          continuous_const) _
      continuous_invFun := continuous_pi fun j => Continuous.subtype_mk
        ((((continuous_apply j).comp continuous_subtype_val).add continuous_const).div_const _) _ }
  refine ⟨c.trans q, fun t => ?_⟩
  have hnorm : ∀ x : closedBall (0 : Fin m → ℝ) 1, ‖x.1‖ = 1 ↔ ∃ j, |x.1 j| = 1 := by
    intro x
    have hx : ‖x.1‖ ≤ 1 := mem_closedBall_zero_iff.1 x.2
    constructor
    · intro h
      by_contra hcon
      push Not at hcon
      have hlt : ‖x.1‖ < 1 := by
        refine (pi_norm_lt_iff one_pos).2 fun j => lt_of_le_of_ne ?_ ?_
        · exact (norm_le_pi_norm x.1 j).trans hx
        · rw [Real.norm_eq_abs]
          exact hcon j
      exact hlt.ne h
    · rintro ⟨j, hj⟩
      refine le_antisymm hx ?_
      have h := norm_le_pi_norm x.1 j
      rwa [Real.norm_eq_abs, hj] at h
  rw [hc, hnorm]
  refine exists_congr fun j => ?_
  change (c t j = 0 ∨ c t j = 1) ↔ |2 * (c t j : ℝ) - 1| = 1
  rw [abs_eq zero_le_one, ← Set.Icc.coe_eq_zero, ← Set.Icc.coe_eq_one, or_comm]
  exact or_congr ⟨fun h => by linarith, fun h => by linarith⟩
    ⟨fun h => by linarith, fun h => by linarith⟩

variable (null : ∀ (y : Y) (m : ℕ) (v : C(SimplexBoundary.boundary m, PathFibre i y)),
  ∃ z, v.Homotopic (ContinuousMap.const _ z))

include null

variable [T2Space Y] [CWComplex (univ : Set Y)]

theorem exists_lift_closedCell (n : ℕ) (j : RelCWComplex.cell (univ : Set Y) n)
    (s : C(RelCWComplex.skeletonLT (univ : Set Y) n, MappingPathSpace i))
    (hs : ∀ y, pathEnd i (s y) = y.1) :
    ∃ t : C(RelCWComplex.closedCell (C := (univ : Set Y)) n j, MappingPathSpace i),
      (∀ y, pathEnd i (t y) = y.1) ∧
        ∀ y (hy : y.1 ∈ (RelCWComplex.skeletonLT (univ : Set Y) n : Set Y)),
          t y = s ⟨y.1, hy⟩ := by
  obtain ⟨e, he⟩ := exists_simplex_closedBall_homeomorph n
  set Φ := RelCWComplex.map (C := (univ : Set Y)) n j with hΦ
  have hΦc : ContinuousOn Φ (closedBall 0 1) := RelCWComplex.continuousOn n j
  let q : closedBall (0 : Fin n → ℝ) 1 → RelCWComplex.closedCell (C := (univ : Set Y)) n j :=
    fun b => ⟨Φ b.1, mem_image_of_mem _ b.2⟩
  have hqc : Continuous q := (hΦc.comp_continuous continuous_subtype_val fun b => b.2).subtype_mk _
  have hqs : Surjective q := by
    rintro ⟨y, b, hb, rfl⟩
    exact ⟨⟨b, hb⟩, rfl⟩
  have : CompactSpace (closedBall (0 : Fin n → ℝ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  have hq : IsQuotientMap q := hqc.isClosedMap.isQuotientMap hqc hqs
  have hfr : ∀ b : closedBall (0 : Fin n → ℝ) 1, ‖b.1‖ = 1 →
      Φ b.1 ∈ (RelCWComplex.skeletonLT (univ : Set Y) n : Set Y) := fun b hb =>
    RelCWComplex.cellFrontier_subset_skeletonLT n j
      (mem_image_of_mem _ (mem_sphere_zero_iff_norm.2 hb))
  have hbd : ∀ t : SimplexBoundary.boundary n,
      Φ (e t.1).1 ∈ (RelCWComplex.skeletonLT (univ : Set Y) n : Set Y) := fun t =>
    hfr _ ((he t.1).1 t.2)
  let sig : C(Simplex n, Y) :=
    ⟨fun t => Φ (e t).1, hΦc.comp_continuous (continuous_subtype_val.comp e.continuous)
      fun t => (e t).2⟩
  let g : C(SimplexBoundary.boundary n, MappingPathSpace i) :=
    s.comp ⟨fun t => ⟨Φ (e t.1).1, hbd t⟩,
      (sig.continuous.comp continuous_subtype_val).subtype_mk _⟩
  obtain ⟨G, hG, hGg⟩ := Novikov.Fibering.Whitehead.exists_lift_simplex i n
    (fun y v => null y n v) sig g fun t => hs _
  let G' : C(closedBall (0 : Fin n → ℝ) 1, MappingPathSpace i) :=
    G.comp ⟨e.symm, e.symm.continuous⟩
  have hG'bd : ∀ (b : closedBall (0 : Fin n → ℝ) 1) (hb : ‖b.1‖ = 1),
      G' b = s ⟨Φ b.1, hfr b hb⟩ := by
    intro b hb
    have hmem : e.symm b ∈ SimplexBoundary.boundary n := by
      rw [he, e.apply_symm_apply]
      exact hb
    refine (hGg ⟨_, hmem⟩).trans (congrArg s (Subtype.ext ?_))
    change Φ (e (e.symm b)).1 = Φ b.1
    rw [e.apply_symm_apply]
  have hfactor : FactorsThrough G' q := by
    intro a b hab
    have hv : Φ a.1 = Φ b.1 := congrArg Subtype.val hab
    have hball : ∀ x : closedBall (0 : Fin n → ℝ) 1, ‖x.1‖ ≠ 1 → x.1 ∈ ball (0 : Fin n → ℝ) 1 :=
      fun x hx => mem_ball_zero_iff.2 (lt_of_le_of_ne (mem_closedBall_zero_iff.1 x.2) hx)
    have hdis : ∀ x y : closedBall (0 : Fin n → ℝ) 1, ‖x.1‖ ≠ 1 → ‖y.1‖ = 1 → Φ x.1 ≠ Φ y.1 := by
      intro x y hx hy h
      exact Set.disjoint_left.1 (RelCWComplex.disjoint_skeletonLT_openCell (C := (univ : Set Y))
        (n := (n : ℕ∞)) (m := n) (j := j) le_rfl) (h ▸ hfr y hy) (mem_image_of_mem _ (hball x hx))
    by_cases ha : ‖a.1‖ = 1
    · by_cases hb : ‖b.1‖ = 1
      · rw [hG'bd a ha, hG'bd b hb]
        exact congrArg s (Subtype.ext hv)
      · exact (hdis b a hb ha hv.symm).elim
    · by_cases hb : ‖b.1‖ = 1
      · exact (hdis a b ha hb hv).elim
      · have hsrc : ∀ x : closedBall (0 : Fin n → ℝ) 1, ‖x.1‖ ≠ 1 → x.1 ∈ Φ.source :=
          fun x hx => by
            rw [hΦ, RelCWComplex.source_eq]
            exact hball x hx
        exact congrArg G' (Subtype.ext (Φ.injOn (hsrc a ha) (hsrc b hb) hv))
  let qc : C(closedBall (0 : Fin n → ℝ) 1, RelCWComplex.closedCell (C := (univ : Set Y)) n j) :=
    ⟨q, hqc⟩
  have hqq : IsQuotientMap qc := hq
  let t := hqq.lift G' hfactor
  have ht : ∀ b, t (q b) = G' b := fun b => DFunLike.congr_fun (hqq.lift_comp G' hfactor) b
  refine ⟨t, fun y => ?_, fun y hy => ?_⟩
  · obtain ⟨b, rfl⟩ := hqs y
    rw [ht]
    change pathEnd i (G (e.symm b)) = Φ b.1
    rw [hG]
    change Φ (e (e.symm b)).1 = Φ b.1
    rw [e.apply_symm_apply]
  · obtain ⟨b, rfl⟩ := hqs y
    have hb : ‖b.1‖ = 1 := by
      by_contra hne
      exact Set.disjoint_left.1 (RelCWComplex.disjoint_skeletonLT_openCell (C := (univ : Set Y))
        (n := (n : ℕ∞)) (m := n) (j := j) le_rfl) hy (mem_image_of_mem _
          (mem_ball_zero_iff.2 (lt_of_le_of_ne (mem_closedBall_zero_iff.1 b.2) hne)))
    rw [ht, hG'bd b hb]

variable [RelCWComplex.Finite (univ : Set Y)]

theorem exists_lift_skeletonLT (n : ℕ) :
    ∃ s : C(RelCWComplex.skeletonLT (univ : Set Y) n, MappingPathSpace i),
      ∀ y, pathEnd i (s y) = y.1 := by
  induction n with
  | zero =>
    have h : IsEmpty (RelCWComplex.skeletonLT (univ : Set Y) (0 : ℕ)) := by
      refine ⟨fun y => ?_⟩
      have hy : y.1 ∈ (RelCWComplex.skeletonLT (univ : Set Y) 0 : Set Y) := y.2
      rw [CWComplex.skeletonLT_zero_eq_empty] at hy
      exact hy
    exact ⟨⟨fun y => (h.false y).elim, continuous_of_const fun y => (h.false y).elim⟩,
      fun y => (h.false y).elim⟩
  | succ n ih =>
    obtain ⟨s, hs⟩ := ih
    choose t ht hts using fun j => exists_lift_closedCell i null n j s hs
    have : _root_.Finite (RelCWComplex.cell (univ : Set Y) n) :=
      RelCWComplex.FiniteType.finite_cell n
    set A := (RelCWComplex.skeletonLT (univ : Set Y) n : Set Y) with hA
    set B := (RelCWComplex.skeletonLT (univ : Set Y) (n + 1 : ℕ) : Set Y) with hB
    have hcover : ∀ y ∈ B, y ∉ A → ∃ j, y ∈ RelCWComplex.closedCell (C := (univ : Set Y)) n j := by
      intro y hy hyA
      rw [hB, Nat.cast_add, Nat.cast_one,
        ← RelCWComplex.skeletonLT_union_iUnion_closedCell_eq_skeletonLT_succ] at hy
      exact (hy.resolve_left hyA) |> mem_iUnion.1
    have huniq : ∀ y ∉ A, ∀ j k, y ∈ RelCWComplex.closedCell (C := (univ : Set Y)) n j →
        y ∈ RelCWComplex.closedCell (C := (univ : Set Y)) n k → j = k := by
      intro y hyA j k hj hk
      have hopen : ∀ l, y ∈ RelCWComplex.closedCell (C := (univ : Set Y)) n l →
          y ∈ RelCWComplex.openCell (C := (univ : Set Y)) n l := by
        intro l hl
        rw [← RelCWComplex.cellFrontier_union_openCell_eq_closedCell] at hl
        exact hl.resolve_left fun h => hyA (RelCWComplex.cellFrontier_subset_skeletonLT n l h)
      by_contra hne
      exact Set.disjoint_left.1 (RelCWComplex.disjoint_openCell_of_ne (C := (univ : Set Y))
        (n := n) (m := n) (i := j) (j := k) (by simpa using hne)) (hopen j hj) (hopen k hk)
    classical
    let f : B → MappingPathSpace i := fun y =>
      if hy : y.1 ∈ A then s ⟨y.1, hy⟩
      else t (hcover y.1 y.2 hy).choose ⟨y.1, (hcover y.1 y.2 hy).choose_spec⟩
    have hfA : ∀ (y : B) (hy : y.1 ∈ A), f y = s ⟨y.1, hy⟩ := fun y hy => dite_eq_left hy
    have hfC : ∀ (j) (y : B) (hy : y.1 ∈ RelCWComplex.closedCell (C := (univ : Set Y)) n j),
        f y = t j ⟨y.1, hy⟩ := by
      intro j y hy
      by_cases hyA : y.1 ∈ A
      · rw [hfA y hyA, hts j ⟨y.1, hy⟩ hyA]
      · have h := huniq y.1 hyA _ j (hcover y.1 y.2 hyA).choose_spec hy
        have e : ∀ k (hk : y.1 ∈ RelCWComplex.closedCell (C := (univ : Set Y)) n k), k = j →
            t k ⟨y.1, hk⟩ = t j ⟨y.1, hy⟩ := by
          rintro k hk rfl
          rfl
        exact (dite_eq_right hyA).trans (e _ _ h)
    let S : Option (RelCWComplex.cell (univ : Set Y) n) → Set B := fun o =>
      o.elim (Subtype.val ⁻¹' A) fun j =>
        Subtype.val ⁻¹' RelCWComplex.closedCell (C := (univ : Set Y)) n j
    have hScl : ∀ o, IsClosed (S o) := by
      rintro (_ | j)
      · exact (RelCWComplex.skeletonLT (univ : Set Y) n).closed.preimage continuous_subtype_val
      · exact RelCWComplex.isClosed_closedCell.preimage continuous_subtype_val
    have hScov : ⋃ o, S o = univ := by
      refine eq_univ_of_forall fun y => mem_iUnion.2 ?_
      by_cases hyA : y.1 ∈ A
      · exact ⟨none, hyA⟩
      · obtain ⟨j, hj⟩ := hcover y.1 y.2 hyA
        exact ⟨some j, hj⟩
    have hScont : ∀ o, ContinuousOn f (S o) := by
      rintro (_ | j)
      · rw [continuousOn_iff_continuous_domRestrict]
        have e : (S none).domRestrict f = fun y => s ⟨y.1.1, y.2⟩ := funext fun y => hfA y.1 y.2
        rw [e]
        exact s.continuous.comp
          ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)
      · rw [continuousOn_iff_continuous_domRestrict]
        have e : (S (some j)).domRestrict f = fun y => t j ⟨y.1.1, y.2⟩ :=
          funext fun y => hfC j y.1 y.2
        rw [e]
        exact (t j).continuous.comp
          ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)
    have hfc : Continuous f :=
      (locallyFinite_of_finite S).continuous hScov hScl hScont
    refine ⟨⟨f, hfc⟩, fun y => ?_⟩
    change pathEnd i (f y) = y.1
    by_cases hyA : y.1 ∈ A
    · rw [hfA y hyA]
      exact hs _
    · obtain ⟨j, hj⟩ := hcover y.1 y.2 hyA
      rw [hfC j y hj]
      exact ht _ _

theorem exists_rightHomotopyInverse_of_nullhomotopy :
    ∃ g : C(Y, X), (i.comp g).Homotopic (ContinuousMap.id Y) := by
  have hfd : RelCWComplex.FiniteDimensional (univ : Set Y) := inferInstance
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hfd.eventually_isEmpty_cell
  obtain ⟨s, hs⟩ := exists_lift_skeletonLT i null N
  have htop : ∀ y : Y, y ∈ (RelCWComplex.skeletonLT (univ : Set Y) N : Set Y) := by
    intro y
    have hy : y ∈ ⋃ n, ⋃ j : RelCWComplex.cell (univ : Set Y) n, RelCWComplex.closedCell n j := by
      rw [CWComplex.union (C := (univ : Set Y))]
      exact mem_univ _
    obtain ⟨n, hn⟩ := mem_iUnion.1 hy
    obtain ⟨j, hj⟩ := mem_iUnion.1 hn
    have hnN : n < N := not_le.1 fun h => (hN n h).false j
    rw [RelCWComplex.coe_skeletonLT]
    exact Or.inr (mem_iUnion.2 ⟨n, mem_iUnion.2 ⟨by exact_mod_cast hnN, mem_iUnion.2 ⟨j, hj⟩⟩⟩)
  let sect : C(Y, MappingPathSpace i) :=
    s.comp ⟨fun y => ⟨y, htop y⟩, continuous_id.subtype_mk _⟩
  have hsect : ∀ y, (sect y).1.2 1 = y := fun y => hs _
  refine ⟨(pathRetraction i).comp sect, ⟨⟨⟨fun q => (sect q.2).1.2 q.1, ?_⟩,
    fun y => ?_, hsect⟩⟩⟩
  · exact continuous_eval.comp ((((continuous_snd.comp continuous_subtype_val).comp
      (sect.continuous.comp continuous_snd))).prodMk continuous_fst)
  · exact (sect y).2

end Section

section Equivalence

theorem exists_homeomorph_type_zero (X : Type u) [TopologicalSpace X] [Small.{0} X] :
    ∃ (X₀ : Type) (_ : TopologicalSpace X₀), Nonempty (X₀ ≃ₜ X) := by
  let : TopologicalSpace (Shrink.{0} X) := TopologicalSpace.induced (equivShrink X).symm ‹_›
  exact ⟨Shrink.{0} X, inferInstance,
    ⟨(equivShrink X).symm.toHomeomorphOfIsInducing ⟨rfl⟩⟩⟩

theorem exists_homotopyEquiv_of_simplyConnected_cover {π : Type} [Group π] {k : ℕ} {Y : Type u}
    [TopologicalSpace Y] [T2Space Y] [CWComplex (univ : Set Y)]
    [RelCWComplex.Finite (univ : Set Y)] (U : UniversalCover π Y)
    (M : CompactManifold.{u} (manifoldModel (k + 1))) (φ : C(M, Y))
    (hsc : SimplyConnectedSpace (Cover U φ))
    (hhom : ∀ n, Bijective (Homology.map ℤ (Cover.map U φ) n)) :
    ∃ h : ContinuousMap.HomotopyEquiv M Y, ⇑h.toFun = φ := by
  have hsurj := U.isQuotientCoveringMap.surjective
  have : PathConnectedSpace Y := hsurj.pathConnectedSpace U.proj.continuous
  have : PathConnectedSpace M := by
    refine Surjective.pathConnectedSpace (f := Cover.base U φ) (fun m => ?_)
      (Cover.base U φ).continuous
    obtain ⟨e, he⟩ := hsurj (φ m)
    exact ⟨⟨(m, e), he.symm⟩, rfl⟩
  have : CompactSpace Y := Novikov.Fibering.Finiteness.compactSpace_of_finite_cwComplex Y
  have : Small.{0} M := by
    obtain ⟨g, hg⟩ := TopologicalSpace.exists_isInducing_l_infty M
    exact small_of_injective hg.injective
  have : Small.{0} Y := by
    have hfd : RelCWComplex.FiniteDimensional (univ : Set Y) := inferInstance
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hfd.eventually_isEmpty_cell
    have : ∀ n, _root_.Finite (RelCWComplex.cell (univ : Set Y) n) := fun n =>
      RelCWComplex.FiniteType.finite_cell n
    let f : (Σ p : (Σ n : Fin N, RelCWComplex.cell (univ : Set Y) n),
        closedBall (0 : Fin p.1.val → ℝ) 1) → Y :=
      fun x => RelCWComplex.map (C := (univ : Set Y)) x.1.1.val x.1.2 x.2.1
    refine small_of_surjective (f := f) fun y => ?_
    have hy : y ∈ ⋃ n, ⋃ j : RelCWComplex.cell (univ : Set Y) n, RelCWComplex.closedCell n j := by
      rw [CWComplex.union (C := (univ : Set Y))]
      exact mem_univ _
    obtain ⟨n, hn⟩ := mem_iUnion.1 hy
    obtain ⟨j, b, hb, hby⟩ := mem_iUnion.1 hn
    have hnN : n < N := not_le.1 fun h => (hN n h).false j
    exact ⟨⟨⟨⟨n, hnN⟩, j⟩, ⟨b, hb⟩⟩, hby⟩
  have : Small.{0} U.space := by
    choose sec hsec using hsurj
    refine small_of_surjective (f := fun x : π × Y => x.1 • sec x.2) fun e => ?_
    have h : e ∈ MulAction.orbit π (sec (U.proj e)) :=
      U.isQuotientCoveringMap.apply_eq_iff_mem_orbit.1 (hsec _).symm
    obtain ⟨g, hg⟩ := h
    exact ⟨(g, U.proj e), hg⟩
  obtain ⟨M₀, _, ⟨eM⟩⟩ := exists_homeomorph_type_zero M
  obtain ⟨Y₀, _, ⟨eY⟩⟩ := exists_homeomorph_type_zero Y
  obtain ⟨E₀, _, ⟨eE⟩⟩ := exists_homeomorph_type_zero U.space
  let i₀ : C(M₀, Y₀) := (eY.symm : C(Y, Y₀)).comp (φ.comp (eM : C(M₀, M)))
  let p₀ : C(E₀, Y₀) := (eY.symm : C(Y, Y₀)).comp (U.proj.comp (eE : C(E₀, U.space)))
  have hp₀ : IsCoveringMap p₀ :=
    (U.isQuotientCoveringMap.isCoveringMap.comp_homeomorph eE).homeomorph_comp eY.symm
  have : SimplyConnectedSpace E₀ := eE.toHomotopyEquiv.simplyConnectedSpace
  have : PathConnectedSpace Y₀ := eY.symm.surjective.pathConnectedSpace eY.symm.continuous
  have : PathConnectedSpace M₀ := eM.symm.surjective.pathConnectedSpace eM.symm.continuous
  have : CompactSpace M₀ := eM.symm.compactSpace
  let P : PullbackCover i₀ p₀ ≃ₜ Cover U φ :=
    { toFun := fun z => ⟨(eM z.1.1, eE z.1.2), eY.symm.injective z.2⟩
      invFun := fun x => ⟨(eM.symm x.1.1, eE.symm x.1.2), by
        change eY.symm (φ (eM (eM.symm x.1.1))) = eY.symm (U.proj (eE (eE.symm x.1.2)))
        rw [eM.apply_symm_apply, eE.apply_symm_apply, x.2]⟩
      left_inv := fun z => Subtype.ext (Prod.ext (eM.symm_apply_apply _) (eE.symm_apply_apply _))
      right_inv := fun x => Subtype.ext (Prod.ext (eM.apply_symm_apply _) (eE.apply_symm_apply _))
      continuous_toFun := continuous_induced_rng.2
        (show Continuous fun z : PullbackCover i₀ p₀ => (eM z.1.1, eE z.1.2) from
          (eM.continuous.comp (continuous_fst.comp continuous_subtype_val)).prodMk
            (eE.continuous.comp (continuous_snd.comp continuous_subtype_val)))
      continuous_invFun := continuous_induced_rng.2
        (show Continuous fun x : Cover U φ => (eM.symm x.1.1, eE.symm x.1.2) from
          (eM.symm.continuous.comp ((Cover.base U φ).continuous)).prodMk
            (eE.symm.continuous.comp (Cover.map U φ).continuous)) }
  have : SimplyConnectedSpace (PullbackCover i₀ p₀) := P.toHomotopyEquiv.simplyConnectedSpace
  have hom₀ : IsHomologyIso (pullbackSnd i₀ p₀) := by
    refine Novikov.Fibering.ChapterVI.isHomologyIso_of_bijective _ fun n => ?_
    have e : pullbackSnd i₀ p₀ = (eE.symm : C(U.space, E₀)).comp
        ((Cover.map U φ).comp (P : C(PullbackCover i₀ p₀, Cover U φ))) :=
      ContinuousMap.ext fun z => (eE.symm_apply_apply _).symm
    have hb : ∀ {A B : Type u} [TopologicalSpace A] [TopologicalSpace B] (f : A ≃ₜ B),
        True := fun _ => trivial
    rw [e, Homology.map_comp, Homology.map_comp]
    have h₁ : Bijective (Homology.map ℤ (P : C(PullbackCover i₀ p₀, Cover U φ)) n) :=
      Homology.quasiIso_of_homotopy_inverse ℤ (P : C(PullbackCover i₀ p₀, Cover U φ))
        (P.symm : C(Cover U φ, PullbackCover i₀ p₀))
        (by rw [show (P.symm : C(Cover U φ, PullbackCover i₀ p₀)).comp
          (P : C(PullbackCover i₀ p₀, Cover U φ)) = ContinuousMap.id _ from
            ContinuousMap.ext P.symm_apply_apply])
        (by rw [show (P : C(PullbackCover i₀ p₀, Cover U φ)).comp
          (P.symm : C(Cover U φ, PullbackCover i₀ p₀)) = ContinuousMap.id _ from
            ContinuousMap.ext P.apply_symm_apply]) n
    have h₂ : Bijective (Homology.map ℤ (eE.symm : C(U.space, E₀)) n) :=
      Homology.quasiIso_of_homotopy_inverse ℤ (eE.symm : C(U.space, E₀)) (eE : C(E₀, U.space))
        (by rw [show (eE : C(E₀, U.space)).comp (eE.symm : C(U.space, E₀)) =
          ContinuousMap.id _ from ContinuousMap.ext eE.apply_symm_apply])
        (by rw [show (eE.symm : C(U.space, E₀)).comp (eE : C(E₀, U.space)) =
          ContinuousMap.id _ from ContinuousMap.ext eE.symm_apply_apply]) n
    exact h₂.comp ((hhom n).comp h₁)
  have null : ∀ (y : Y) (m : ℕ) (v : C(SimplexBoundary.boundary m, PathFibre φ y)),
      ∃ z, v.Homotopic (ContinuousMap.const _ z) := by
    intro y m v
    let F : C(PathFibre φ y, PathFibre i₀ (eY.symm y)) :=
      ⟨fun w => ⟨⟨(eM.symm w.1.1.1, (eY.symm : C(Y, Y₀)).comp w.1.1.2), by
          change eY.symm (w.1.1.2 0) = eY.symm (φ (eM (eM.symm w.1.1.1)))
          rw [eM.apply_symm_apply, w.1.2]⟩, congrArg eY.symm w.2⟩, by
        have c : Continuous fun w : PathFibre φ y => w.1.1 :=
          continuous_subtype_val.comp continuous_subtype_val
        exact Continuous.subtype_mk (Continuous.subtype_mk
          ((eM.symm.continuous.comp (continuous_fst.comp c)).prodMk
            ((ContinuousMap.continuous_postcomp (eY.symm : C(Y, Y₀))).comp
              (continuous_snd.comp c))) _) _⟩
    have hback : ∀ w : PathFibre i₀ (eY.symm y),
        (((eY : C(Y₀, Y)).comp w.1.1.2) 0 = φ (eM w.1.1.1)) ∧
          ((eY : C(Y₀, Y)).comp w.1.1.2) 1 = y := by
      intro w
      refine ⟨?_, ?_⟩
      · change eY (w.1.1.2 0) = _
        rw [w.1.2]
        exact eY.apply_symm_apply _
      · change eY (pathEnd i₀ w.1) = y
        rw [w.2, eY.apply_symm_apply]
    let G : C(PathFibre i₀ (eY.symm y), PathFibre φ y) :=
      ⟨fun w => ⟨⟨(eM w.1.1.1, (eY : C(Y₀, Y)).comp w.1.1.2), (hback w).1⟩, (hback w).2⟩, by
        have c : Continuous fun w : PathFibre i₀ (eY.symm y) => w.1.1 :=
          continuous_subtype_val.comp continuous_subtype_val
        exact Continuous.subtype_mk (Continuous.subtype_mk
          ((eM.continuous.comp (continuous_fst.comp c)).prodMk
            ((ContinuousMap.continuous_postcomp (eY : C(Y₀, Y))).comp
              (continuous_snd.comp c))) _) _⟩
    have hGF : G.comp F = ContinuousMap.id _ := by
      refine ContinuousMap.ext fun w => Subtype.ext (Subtype.ext (Prod.ext ?_ ?_))
      · exact eM.apply_symm_apply _
      · exact ContinuousMap.ext fun t => eY.apply_symm_apply _
    obtain ⟨z, hz⟩ := exists_nullhomotopy_pathFibre i₀ p₀ hp₀ hom₀ (eY.symm y) m (F.comp v)
    refine ⟨G z, ?_⟩
    have h := (ContinuousMap.Homotopic.refl G).comp hz
    have e : G.comp (F.comp v) = v := by
      rw [← ContinuousMap.comp_assoc, hGF, ContinuousMap.id_comp]
    rwa [e] at h
  obtain ⟨g, hg⟩ := exists_rightHomotopyInverse_of_nullhomotopy φ null
  have hX : IsEuclideanNeighborhoodRetract M₀ := by
    obtain ⟨N, V, hV, a, b, hab⟩ :=
      Novikov.Fibering.Finiteness.isEuclideanNeighborhoodRetract_compactManifold_halfSpace M
    refine ⟨N, V, hV, a.comp (eM : C(M₀, M)), (eM.symm : C(M, M₀)).comp b, fun x => ?_⟩
    change eM.symm (b (a (eM x))) = x
    rw [hab, eM.symm_apply_apply]
  let g₀ : C(Y₀, M₀) := (eM.symm : C(M, M₀)).comp (g.comp (eY : C(Y₀, Y)))
  have hg₀ : (i₀.comp g₀).Homotopic (ContinuousMap.id Y₀) := by
    have h := (ContinuousMap.Homotopic.refl (eY.symm : C(Y, Y₀))).comp
      (hg.comp (ContinuousMap.Homotopic.refl (eY : C(Y₀, Y))))
    have e₁ : (eY.symm : C(Y, Y₀)).comp ((φ.comp g).comp (eY : C(Y₀, Y))) = i₀.comp g₀ := by
      refine ContinuousMap.ext fun y => ?_
      change eY.symm (φ (g (eY y))) = eY.symm (φ (eM (eM.symm (g (eY y)))))
      rw [eM.apply_symm_apply]
    have e₂ : (eY.symm : C(Y, Y₀)).comp ((ContinuousMap.id Y).comp (eY : C(Y₀, Y))) =
        ContinuousMap.id Y₀ := ContinuousMap.ext fun y => eY.symm_apply_apply y
    rwa [e₁, e₂] at h
  obtain ⟨h₀, hh₀⟩ := exists_homotopyEquiv_of_rightInverse i₀ p₀ hp₀ hX g₀ hg₀ hom₀
  refine ⟨(eM.symm.toHomotopyEquiv.trans h₀).trans eY.toHomotopyEquiv, funext fun x => ?_⟩
  change eY (h₀.toFun (eM.symm x)) = φ x
  rw [hh₀]
  change eY (eY.symm (φ (eM (eM.symm x)))) = φ x
  rw [eY.apply_symm_apply, eM.apply_symm_apply]

theorem exists_homotopyEquiv_of_bijective_coverMap {π : Type} [Group π] {k : ℕ} {Y : Type u}
    [TopologicalSpace Y] [T2Space Y] [CWComplex (univ : Set Y)]
    [RelCWComplex.Finite (univ : Set Y)] (U : UniversalCover π Y)
    (M : CompactManifold.{u} (manifoldModel (k + 1))) (φ : C(M, Y)) (hφ : IsConnectedMap 2 φ)
    (hhom : ∀ n, Bijective (Homology.map ℤ (Cover.map U φ) n)) :
    ∃ h : ContinuousMap.HomotopyEquiv M Y, ⇑h.toFun = φ :=
  exists_homotopyEquiv_of_simplyConnected_cover U M φ (simplyConnectedSpace_cover U φ hφ) hhom

end Equivalence

section Homology

variable {E E' : Type u} [TopologicalSpace E] [TopologicalSpace E'] (f : C(E, E'))

theorem injective_homology_of_chainInjective (n : ℕ) (h : ChainInjective f n)
    (x : Homology ℤ E n) (hx : (inducedMap ℤ f).homologyMap n x = 0) : x = 0 := by
  obtain ⟨c, hc, rfl⟩ := (singularComplex ℤ E).exists_representative n x
  rw [ChainMap.homologyMap_cycleClass,
    (singularComplex ℤ E').cycleClass_eq_zero_iff] at hx
  obtain ⟨b, hb⟩ := hx
  obtain ⟨a, ha⟩ := h c hc b hb.symm
  rw [(singularComplex ℤ E).cycleClass_eq_zero_iff]
  exact ⟨a, ha.symm⟩

theorem surjective_homology_of_chainSurjective (n : ℕ) (h : ChainSurjective f n)
    (y : Homology ℤ E' n) : ∃ x, (inducedMap ℤ f).homologyMap n x = y := by
  obtain ⟨d, hd, rfl⟩ := (singularComplex ℤ E').exists_representative n y
  obtain ⟨x, hx, b, hb⟩ := h d hd
  refine ⟨(singularComplex ℤ E).cycleClass x hx, ?_⟩
  rw [ChainMap.homologyMap_cycleClass, eq_comm, (singularComplex ℤ E').cycleClass_eq_iff]
  refine ⟨b, ?_⟩
  exact eq_sub_of_add_eq' (G := Chains ℤ E' n) hb.symm

end Homology

section Surgery

variable {r j : ℕ} {Y : Type u} [TopologicalSpace Y] [T2Space Y] [CWComplex (univ : Set Y)]
  [RelCWComplex.Finite (univ : Set Y)] {A : RelCWComplex.Subcomplex (univ : Set Y)}
  {U : UniversalCover (Multiplicative (Fin r → ℤ)) Y} {z : Chains ℤ U.space (j + 1 + j + 1)}
  {ξ : ProjectionBundle Y}

local notation "w" => (1 : Multiplicative (Fin r → ℤ) →* ℤˣ)

theorem exists_homotopyEquiv_of_surgeryKernel_eq_bot (hj : 1 ≤ j)
    (hX : IsPoincarePair w U (A : Set Y) (j + 1 + j) z)
    (P : DegreeOneNormalMap.{u} w U (A : Set Y) ξ j z) (hP : IsConnectedMap (j + 1) P.map)
    (hK : surgeryKernel w U P.map (j + 1) = ⊥) :
    ∃ h : ContinuousMap.HomotopyEquiv P.manifold Y, ⇑h.toFun = P.map := by
  obtain ⟨hs, hi, -, -⟩ := kernel_vanishing_of_duality w U P.map (j + 1)
    (mapsTo_boundary_cover P)
    (fun g x hx => by
      change U.proj (g • x) ∈ (A : Set Y)
      rw [U.proj_smul]
      exact hx)
    (isCapDuality_cover P) hX.toIsDualityPair.isCapDuality P.degreeOne.push_chain
    (quasiIso_boundaryMap P) (homology_injective_of_isConnectedMap P hP) fun _ _ => rfl
  refine exists_homotopyEquiv_of_bijective_coverMap (k := j + 1 + j) U P.manifold P.map
    (fun q hq α => hP q (by omega) α) fun n => ⟨?_, fun x => ?_⟩
  · refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
    by_cases hn : n = j + 1
    · subst hn
      have hmem : x ∈ surgeryKernel w U P.map (j + 1) := hx
      rw [hK] at hmem
      exact hmem
    · exact injective_homology_of_chainInjective _ n (hi n hn) x hx
  · exact surjective_homology_of_chainSurjective _ n (hs n) x

end Surgery

end Novikov.WallSurgery.Even
