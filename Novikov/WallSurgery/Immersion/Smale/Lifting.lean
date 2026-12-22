module

public import Novikov.WallSurgery.Immersion.Smale.Compression
public import Mathlib.Topology.CompactOpen
public import Mathlib.Topology.Path
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic

@[expose] public section

noncomputable section

open Set Function Metric Topology ContinuousMap
open scoped unitInterval Topology.Homotopy

namespace Novikov.WallSurgery.Smale

variable {X Y E B : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace E]
  [TopologicalSpace B] {m : ℕ}

abbrev RelMaps (φ : C(Cube.boundary (Fin m), X)) :=
  {f : C(Fin m → I, X) // ∀ z : Cube.boundary (Fin m), f z = φ z}

def pushRel (f : C(X, Y)) (φ : C(Cube.boundary (Fin m), X)) :
    C(RelMaps φ, RelMaps (ContinuousMap.comp f φ)) :=
  ⟨fun a => ⟨ContinuousMap.comp f a.1, fun z => congrArg f (a.2 z)⟩,
    (f.continuous_postcomp.comp continuous_subtype_val).subtype_mk _⟩

def consCube (q : I × (Fin m → I)) : Fin (m + 1) → I := Fin.cons q.1 q.2

theorem continuous_consCube : Continuous (consCube : I × (Fin m → I) → Fin (m + 1) → I) := by
  refine continuous_pi fun i => ?_
  induction i using Fin.cases with
  | zero =>
    change Continuous fun q : I × (Fin m → I) => q.1
    exact continuous_fst
  | succ j =>
    change Continuous fun q : I × (Fin m → I) => q.2 j
    exact (continuous_apply j).comp continuous_snd

def tailCube (z : Fin (m + 1) → I) : Fin m → I := fun i => z i.succ

theorem continuous_tailCube : Continuous (tailCube : (Fin (m + 1) → I) → Fin m → I) :=
  continuous_pi fun i => continuous_apply i.succ

theorem consCube_mem {q : I × (Fin m → I)}
    (h : q.1 = 0 ∨ q.1 = 1 ∨ q.2 ∈ Cube.boundary (Fin m)) :
    consCube q ∈ Cube.boundary (Fin (m + 1)) := by
  rcases h with h | h | ⟨i, hi⟩
  · exact ⟨0, Or.inl h⟩
  · exact ⟨0, Or.inr h⟩
  · exact ⟨i.succ, hi⟩

theorem tailCube_mem {z : Fin (m + 1) → I} (hz : z ∈ Cube.boundary (Fin (m + 1)))
    (h0 : z 0 ≠ 0) (h1 : z 0 ≠ 1) : tailCube z ∈ Cube.boundary (Fin m) := by
  obtain ⟨i, hi⟩ := hz
  induction i using Fin.cases with
  | zero => exact (hi.elim h0 h1).elim
  | succ j => exact ⟨j, hi⟩

variable {φ : C(Cube.boundary (Fin m), X)}

def relCurry (H : C(I × (Fin m → I), X))
    (h : ∀ t, ∀ z : Cube.boundary (Fin m), H (t, z) = φ z) : C(I, RelMaps φ) :=
  ⟨fun t => ⟨H.curry t, h t⟩, H.curry.continuous.subtype_mk _⟩

theorem continuous_uncurry_path {Z : Type*} [TopologicalSpace Z] {f : Z → RelMaps φ}
    (hf : Continuous f) : Continuous fun q : Z × (Fin m → I) => (f q.1).1 q.2 :=
  continuous_eval.comp ((continuous_subtype_val.comp (hf.comp continuous_fst)).prodMk
    continuous_snd)

theorem Compresses.path {f : C(X, Y)} (hf : Compresses f) (a b : RelMaps φ)
    (γ : Path (pushRel f φ a) (pushRel f φ b)) :
    ∃ δ : Path a b, Path.Homotopic (δ.map (pushRel f φ).continuous) γ := by
  have htail : ∀ z : Cube.boundary (Fin (m + 1)), z.1 0 ≠ 0 → z.1 0 ≠ 1 →
      a.1 (tailCube z.1) = b.1 (tailCube z.1) := by
    intro z h0 h1
    have hs := tailCube_mem z.2 h0 h1
    exact (a.2 ⟨_, hs⟩).trans (b.2 ⟨_, hs⟩).symm
  let u : C(Cube.boundary (Fin (m + 1)), X) :=
    ⟨fun z => if (z.1 0 : ℝ) ≤ 1 / 2 then a.1 (tailCube z.1) else b.1 (tailCube z.1), by
      refine Continuous.if_le
        (a.1.continuous.comp (continuous_tailCube.comp continuous_subtype_val))
        (b.1.continuous.comp (continuous_tailCube.comp continuous_subtype_val))
        (continuous_subtype_val.comp ((continuous_apply 0).comp continuous_subtype_val))
        continuous_const fun z hz => ?_
      exact htail z (fun h => by rw [h] at hz; norm_num at hz)
        (fun h => by rw [h] at hz; norm_num at hz)⟩
  have hγc : Continuous fun q : I × (Fin m → I) => (γ q.1).1 q.2 :=
    continuous_uncurry_path γ.continuous
  let v : C(Fin (m + 1) → I, Y) := ⟨fun z => (γ (z 0)).1 (tailCube z),
    hγc.comp ((continuous_apply 0).prodMk continuous_tailCube)⟩
  have hγ0 : ∀ s, (γ 0).1 s = f (a.1 s) := fun s => by
    rw [γ.source]
    rfl
  have hγ1 : ∀ s, (γ 1).1 s = f (b.1 s) := fun s => by
    rw [γ.target]
    rfl
  have hv : ∀ z : Cube.boundary (Fin (m + 1)), v z = f (u z) := by
    intro z
    change (γ (z.1 0)).1 (tailCube z.1) =
      f (if (z.1 0 : ℝ) ≤ 1 / 2 then a.1 (tailCube z.1) else b.1 (tailCube z.1))
    by_cases h0 : z.1 0 = 0
    · rw [h0, hγ0, ite_eq_left (by norm_num)]
    by_cases h1 : z.1 0 = 1
    · rw [h1, hγ1, ite_eq_right (by norm_num)]
    have hs := tailCube_mem z.2 h0 h1
    rw [(γ (z.1 0)).2 ⟨_, hs⟩]
    change f (φ ⟨_, hs⟩) = _
    split_ifs
    · rw [a.2 ⟨_, hs⟩]
    · rw [b.2 ⟨_, hs⟩]
  obtain ⟨w, hw, ⟨H⟩⟩ := hf (m + 1) u v hv
  have hval : ∀ (t : I) (s : Fin m → I) (h : consCube (t, s) ∈ Cube.boundary (Fin (m + 1))),
      w (consCube (t, s)) = if (t : ℝ) ≤ 1 / 2 then a.1 s else b.1 s :=
    fun t s h => hw ⟨_, h⟩
  have h0 : ∀ s, w (consCube (0, s)) = a.1 s := fun s => by
    rw [hval 0 s (consCube_mem (Or.inl rfl)), ite_eq_left (by norm_num)]
  have h1 : ∀ s, w (consCube (1, s)) = b.1 s := fun s => by
    rw [hval 1 s (consCube_mem (Or.inr (Or.inl rfl))), ite_eq_right (by norm_num)]
  have hb : ∀ t, ∀ z : Cube.boundary (Fin m), w (consCube (t, z.1)) = φ z := by
    intro t z
    rw [hval t z (consCube_mem (Or.inr (Or.inr z.2)))]
    split_ifs
    exacts [a.2 z, b.2 z]
  let δ₀ : C(I, RelMaps φ) := relCurry (ContinuousMap.comp w ⟨consCube, continuous_consCube⟩) hb
  let δ : Path a b := ⟨δ₀, Subtype.ext (ContinuousMap.ext h0), Subtype.ext (ContinuousMap.ext h1)⟩
  refine ⟨δ, ?_⟩
  let K : C(I × I × (Fin m → I), Y) := ⟨fun q => H (q.1, consCube (q.2.1, q.2.2)),
    H.continuous.comp (continuous_fst.prodMk (continuous_consCube.comp
      ((continuous_fst.comp continuous_snd).prodMk (continuous_snd.comp continuous_snd))))⟩
  have hKb : ∀ (h t : I) (z : Cube.boundary (Fin m)), K (h, t, z.1) = f (φ z) := by
    intro h t z
    have hz := consCube_mem (q := (t, z.1)) (Or.inr (Or.inr z.2))
    change H (h, consCube (t, z.1)) = _
    rw [H.eq_fst h hz]
    exact congrArg f (hb t z)
  let G : C(I × I, RelMaps (ContinuousMap.comp f φ)) :=
    ⟨fun q => ⟨(ContinuousMap.comp K ⟨fun r : (I × I) × (Fin m → I) => (r.1.1, r.1.2, r.2),
        by fun_prop⟩).curry q, hKb q.1 q.2⟩,
      (ContinuousMap.continuous _).subtype_mk _⟩
  refine ⟨⟨⟨G, G.continuous⟩, fun t => ?_, fun t => ?_⟩, fun h t ht => ?_⟩
  · refine Subtype.ext (ContinuousMap.ext fun s => ?_)
    change H (0, consCube (t, s)) = f (w (consCube (t, s)))
    rw [H.apply_zero]
    rfl
  · refine Subtype.ext (ContinuousMap.ext fun s => ?_)
    change H (1, consCube (t, s)) = (γ t).1 s
    rw [H.apply_one]
    rfl
  · refine Subtype.ext (ContinuousMap.ext fun s => ?_)
    change H (h, consCube (t, s)) = f (w (consCube (t, s)))
    have hm : consCube (t, s) ∈ Cube.boundary (Fin (m + 1)) := by
      rcases ht with ht | ht
      · exact consCube_mem (Or.inl ht)
      · exact consCube_mem (Or.inr (Or.inl ht))
    rw [H.eq_fst h hm]
    rfl

theorem Compresses.path_to {f : C(X, Y)} (hf : Compresses f) {φ : C(Cube.boundary (Fin m), X)}
    {ψ : C(Cube.boundary (Fin m), Y)} (hψ : ψ = ContinuousMap.comp f φ) (a b : RelMaps φ)
    (a' b' : RelMaps ψ) (ha : a'.1 = ContinuousMap.comp f a.1)
    (hb : b'.1 = ContinuousMap.comp f b.1) (γ : Path a' b') :
    ∃ (δ : Path a b) (δ' : Path a' b'), (∀ t, (δ' t).1 = ContinuousMap.comp f (δ t).1) ∧
      Path.Homotopic δ' γ := by
  subst hψ
  obtain rfl : a' = pushRel f φ a := Subtype.ext ha
  obtain rfl : b' = pushRel f φ b := Subtype.ext hb
  obtain ⟨δ, h⟩ := hf.path a b γ
  exact ⟨δ, δ.map (pushRel f φ).continuous, fun _ => rfl, h⟩

theorem homotopic_loop_refl {x y z : Y} (γ : Path x y) (h : Path y z) (δ : Path x z)
    (hδ : Path.Homotopic δ (γ.trans h)) :
    Path.Homotopic ((γ.symm.trans δ).symm.trans h) (Path.refl z) := by
  refine Path.Homotopic.Quotient.exact ?_
  have h1 : Path.Homotopic.Quotient.mk δ =
      (Path.Homotopic.Quotient.mk γ).trans (Path.Homotopic.Quotient.mk h) := by
    rw [← Path.Homotopic.Quotient.mk_trans]
    exact Path.Homotopic.Quotient.eq.2 hδ
  change Path.Homotopic.Quotient.mk _ = Path.Homotopic.Quotient.mk _
  rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm, h1,
    ← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.refl_trans, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.mk_refl]

theorem homotopic_cast_left {x x' y : X} (h : x' = x) {p q : Path x y}
    (hpq : Path.Homotopic p q) : Path.Homotopic (p.cast h rfl) (q.cast h rfl) := by
  subst h
  exact hpq

open Classical in
theorem exists_path_lift {p : C(E, B)} (hp : Novikov.Serre.IsSerreFibration p)
    {φ : C(Cube.boundary (Fin m), E)} (a : RelMaps φ) {b : RelMaps (ContinuousMap.comp p φ)}
    (β : Path (pushRel p φ a) b) :
    ∃ (c : RelMaps φ) (α : Path a c), ∀ t, pushRel p φ (α t) = β t := by
  have hβc : Continuous fun q : I × (Fin m → I) => (β q.1).1 q.2 :=
    continuous_uncurry_path β.continuous
  let f : C((Fin 1 → I) × (Fin m → I), B) :=
    ContinuousMap.comp ⟨_, hβc⟩ ⟨fun z => (z.1 0, z.2), by fun_prop⟩
  let g : (Fin 1 → I) × (Fin m → I) → E := fun z =>
    if h : z.2 ∈ Cube.boundary (Fin m) then φ ⟨z.2, h⟩ else a.1 z.2
  have hg1 : ContinuousOn g {z | z.1 = 0} := by
    refine (a.1.continuous.comp continuous_snd).continuousOn.congr fun z _ => ?_
    by_cases h : z.2 ∈ Cube.boundary (Fin m)
    · exact (dite_eq_left h).trans (a.2 ⟨_, h⟩).symm
    · exact dite_eq_right h
  have hbc : IsClosed (Cube.boundary (Fin m)) := by
    have h : Cube.boundary (Fin m) = ⋃ i : Fin m, {z | z i = 0} ∪ {z | z i = 1} := by
      ext z
      simp [Cube.boundary, mem_iUnion]
    rw [h]
    exact isClosed_iUnion_of_finite fun i =>
      (isClosed_eq (continuous_apply i) continuous_const).union
        (isClosed_eq (continuous_apply i) continuous_const)
  have hg2 : ContinuousOn g {z | z.2 ∈ Cube.boundary (Fin m)} := by
    rw [continuousOn_iff_continuous_domRestrict]
    have h : Continuous fun z : {z : (Fin 1 → I) × (Fin m → I) | z.2 ∈ Cube.boundary (Fin m)} =>
        φ ⟨z.1.2, z.2⟩ :=
      φ.continuous.comp ((continuous_snd.comp continuous_subtype_val).subtype_mk _)
    refine h.congr fun z => ?_
    have hz : z.1.2 ∈ Cube.boundary (Fin m) := z.2
    change φ ⟨z.1.2, _⟩ = if h : z.1.2 ∈ Cube.boundary (Fin m) then φ ⟨z.1.2, h⟩ else a.1 z.1.2
    rw [dite_eq_left hz]
  have hg : ContinuousOn g (Novikov.Serre.boxSet 1 m) :=
    (hg1.union_of_isClosed hg2 (isClosed_eq continuous_fst continuous_const)
      (hbc.preimage continuous_snd)).mono fun z hz => hz
  have hfg : ∀ z ∈ Novikov.Serre.boxSet 1 m, p (g z) = f z := by
    intro z hz
    change p (g z) = (β (z.1 0)).1 z.2
    by_cases h : z.2 ∈ Cube.boundary (Fin m)
    · rw [show g z = φ ⟨z.2, h⟩ from dite_eq_left h, (β (z.1 0)).2 ⟨_, h⟩]
      rfl
    have h0 : z.1 = 0 := hz.resolve_right h
    rw [show g z = a.1 z.2 from dite_eq_right h, h0]
    change p (a.1 z.2) = (β 0).1 z.2
    rw [β.source]
    rfl
  obtain ⟨G, hG1, hG2⟩ := hp.lift_box 1 m f g hg hfg
  let K : C(I × (Fin m → I), E) := ⟨fun q => G (fun _ => q.1, q.2),
    G.continuous.comp ((continuous_pi fun _ => continuous_fst).prodMk continuous_snd)⟩
  have hKb : ∀ t, ∀ z : Cube.boundary (Fin m), K (t, z) = φ z := fun t z => by
    change G (fun _ => t, z.1) = φ z
    rw [hG2 (fun _ => t, z.1) (Or.inr z.2)]
    exact dite_eq_left z.2
  have hK0 : ∀ s, K (0, s) = a.1 s := fun s => by
    change G (fun _ => 0, s) = a.1 s
    rw [hG2 _ (Or.inl rfl)]
    change g (0, s) = a.1 s
    by_cases h : s ∈ Cube.boundary (Fin m)
    · exact (dite_eq_left h).trans (a.2 ⟨_, h⟩).symm
    · exact dite_eq_right h
  let α₀ : C(I, RelMaps φ) := relCurry K hKb
  refine ⟨α₀ 1, ⟨α₀, Subtype.ext (ContinuousMap.ext hK0), rfl⟩, fun t => ?_⟩
  refine Subtype.ext (ContinuousMap.ext fun s => ?_)
  change p (G (fun _ => t, s)) = (β t).1 s
  rw [hG1]
  rfl

theorem exists_path_homotopy_lift {p : C(E, B)} (hp : Novikov.Serre.IsSerreFibration p)
    {φ : C(Cube.boundary (Fin m), E)} {a b : RelMaps φ} (α : Path a b)
    (β : Path (pushRel p φ a) (pushRel p φ b))
    (h : Path.Homotopic (α.map (pushRel p φ).continuous) β) :
    ∃ α' : Path a b, ∀ t, pushRel p φ (α' t) = β t := by
  obtain ⟨H⟩ := h
  have hHc : Continuous fun q : (I × I) × (Fin m → I) => (H q.1).1 q.2 :=
    continuous_uncurry_path H.continuous
  have hαc : Continuous fun q : I × (Fin m → I) => (α q.1).1 q.2 :=
    continuous_uncurry_path α.continuous
  have hmv : Continuous fun z : (Fin 1 → I) × (Fin (m + 1) → I) =>
      ((z.1 0, z.2 0), tailCube z.2) :=
    (((continuous_apply 0).comp continuous_fst).prodMk
      ((continuous_apply 0).comp continuous_snd)).prodMk (continuous_tailCube.comp continuous_snd)
  let f : C((Fin 1 → I) × (Fin (m + 1) → I), B) :=
    ContinuousMap.comp ⟨_, hHc⟩ ⟨_, hmv⟩
  let g : (Fin 1 → I) × (Fin (m + 1) → I) → E := fun z => (α (z.2 0)).1 (tailCube z.2)
  have hg : Continuous g := hαc.comp (((continuous_apply 0).comp continuous_snd).prodMk
    (continuous_tailCube.comp continuous_snd))
  have hfg : ∀ z ∈ Novikov.Serre.boxSet 1 (m + 1), p (g z) = f z := by
    intro z hz
    change p ((α (z.2 0)).1 (tailCube z.2)) = (H (z.1 0, z.2 0)).1 (tailCube z.2)
    rcases hz with hz | hz
    · have h0 : z.1 0 = 0 := by rw [hz]; rfl
      rw [h0, H.apply_zero]
      rfl
    by_cases h0 : z.2 0 = 0
    · rw [h0, H.source, α.source]
      rfl
    by_cases h1 : z.2 0 = 1
    · rw [h1, H.target, α.target]
      rfl
    have hs := tailCube_mem (show z.2 ∈ Cube.boundary (Fin (m + 1)) from hz) h0 h1
    rw [(α (z.2 0)).2 ⟨_, hs⟩, (H (z.1 0, z.2 0)).2 ⟨_, hs⟩]
    rfl
  obtain ⟨G, hG1, hG2⟩ := hp.lift_box 1 (m + 1) f g hg.continuousOn hfg
  let K : C(I × (Fin m → I), E) := ⟨fun q => G (fun _ => 1, consCube q),
    G.continuous.comp (continuous_const.prodMk continuous_consCube)⟩
  have hside : ∀ (t : I) (s : Fin m → I), (t = 0 ∨ t = 1 ∨ s ∈ Cube.boundary (Fin m)) →
      K (t, s) = (α t).1 s := fun t s h => by
    change G (fun _ => 1, consCube (t, s)) = _
    have hm : ∃ j, consCube (t, s) j = 0 ∨ consCube (t, s) j = 1 := consCube_mem h
    rw [hG2 _ (Or.inr hm)]
    rfl
  have hKb : ∀ t, ∀ z : Cube.boundary (Fin m), K (t, z) = φ z := fun t z => by
    rw [hside t z (Or.inr (Or.inr z.2))]
    exact (α t).2 z
  have hK0 : ∀ s, K (0, s) = a.1 s := fun s => by
    rw [hside 0 s (Or.inl rfl), α.source]
  have hK1 : ∀ s, K (1, s) = b.1 s := fun s => by
    rw [hside 1 s (Or.inr (Or.inl rfl)), α.target]
  let α₀ : C(I, RelMaps φ) := relCurry K hKb
  refine ⟨⟨α₀, Subtype.ext (ContinuousMap.ext hK0), Subtype.ext (ContinuousMap.ext hK1)⟩,
    fun t => Subtype.ext (ContinuousMap.ext fun s => ?_)⟩
  change p (G (fun _ => 1, consCube (t, s))) = (β t).1 s
  rw [hG1]
  change (H (1, t)).1 s = (β t).1 s
  rw [H.apply_one]
  rfl

def Extends (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ (m : ℕ) (u : C(Cube.boundary (Fin m), X)),
    ∃ U : C(Fin m → I, X), ∀ z : Cube.boundary (Fin m), U z = u z

theorem extends_of_contraction (c : C(I × X, X)) (x₀ : X) (h0 : ∀ x, c (0, x) = x₀)
    (h1 : ∀ x, c (1, x) = x) : Extends X := by
  intro m u
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm
    refine ⟨ContinuousMap.const _ x₀, fun z => ?_⟩
    obtain ⟨i, _⟩ := z.2
    exact i.elim0
  have hbc : IsClosed (Cube.boundary (Fin m)) := by
    have h : Cube.boundary (Fin m) = ⋃ i : Fin m, {z | z i = 0} ∪ {z | z i = 1} := by
      ext z
      simp [Cube.boundary, mem_iUnion]
    rw [h]
    exact isClosed_iUnion_of_finite fun i =>
      (isClosed_eq (continuous_apply i) continuous_const).union
        (isClosed_eq (continuous_apply i) continuous_const)
  have : CompactSpace (Cube.boundary (Fin m)) := isCompact_iff_compactSpace.1 hbc.isCompact
  let q : I × Cube.boundary (Fin m) → Fin m → I := fun a =>
    cubePoint ((a.1 : ℝ) • centered a.2.1)
  have hq : Continuous q := continuous_cubePoint.comp
    ((continuous_subtype_val.comp continuous_fst).smul
      (continuous_centered.comp (continuous_subtype_val.comp continuous_snd)))
  have hqn : ∀ a : I × Cube.boundary (Fin m), ‖(a.1 : ℝ) • centered a.2.1‖ = a.1 := fun a => by
    rw [norm_smul, Real.norm_of_nonneg a.1.2.1, norm_centered_of_mem a.2.2, mul_one]
  have hqc : ∀ a, centered (q a) = (a.1 : ℝ) • centered a.2.1 := fun a =>
    centered_cubePoint ((hqn a).trans_le a.1.2.2)
  have hsurj : Surjective q := by
    intro z
    by_cases hz : centered z = 0
    · let e : Fin m → I := fun _ => 1
      have he : e ∈ Cube.boundary (Fin m) := ⟨⟨0, hm⟩, Or.inr rfl⟩
      refine ⟨(0, ⟨e, he⟩), ?_⟩
      change cubePoint (((0 : I) : ℝ) • centered e) = z
      rw [Set.Icc.coe_zero, zero_smul, ← hz, cubePoint_centered]
    have hn : 0 < ‖centered z‖ := norm_pos_iff.2 hz
    have hb : ‖‖centered z‖⁻¹ • centered z‖ = 1 := norm_smul_inv_norm hz
    have hmem : cubePoint (‖centered z‖⁻¹ • centered z) ∈ Cube.boundary (Fin m) := by
      refine mem_boundary_of_norm (le_of_eq ?_)
      rw [centered_cubePoint hb.le, hb]
    refine ⟨(⟨‖centered z‖, norm_nonneg _, norm_centered_le z⟩, ⟨_, hmem⟩), ?_⟩
    change cubePoint (‖centered z‖ • centered (cubePoint (‖centered z‖⁻¹ • centered z))) = z
    rw [centered_cubePoint hb.le, smul_inv_smul₀ hn.ne', cubePoint_centered]
  let qc : C(I × Cube.boundary (Fin m), Fin m → I) := ⟨q, hq⟩
  have hquot : IsQuotientMap qc := IsQuotientMap.of_surjective_continuous hsurj hq
  let G : C(I × Cube.boundary (Fin m), X) := ⟨fun a => c (a.1, u a.2),
    c.continuous.comp (continuous_fst.prodMk (u.continuous.comp continuous_snd))⟩
  have hfac : Function.FactorsThrough G qc := by
    intro a b hab
    have h : (a.1 : ℝ) • centered a.2.1 = (b.1 : ℝ) • centered b.2.1 := by
      change q a = q b at hab
      rw [← hqc, ← hqc, hab]
    have ht : a.1 = b.1 := by
      refine Subtype.ext ?_
      rw [← hqn a, ← hqn b, h]
    change c (a.1, u a.2) = c (b.1, u b.2)
    by_cases h0' : a.1 = 0
    · rw [← ht, h0', h0, h0]
    have hne : (a.1 : ℝ) ≠ 0 := fun he => h0' (Subtype.ext he)
    have h2 : centered a.2.1 = centered b.2.1 := by
      rw [← ht] at h
      exact smul_right_injective _ hne h
    have h3 : a.2 = b.2 := Subtype.ext (by
      rw [← cubePoint_centered a.2.1, ← cubePoint_centered b.2.1, h2])
    rw [ht, h3]
  refine ⟨hquot.lift G hfac, fun z => ?_⟩
  have he : q (1, z) = z.1 := by
    change cubePoint (((1 : I) : ℝ) • centered z.1) = z.1
    rw [Set.Icc.coe_one, one_smul, cubePoint_centered]
  have h := DFunLike.congr_fun (hquot.lift_comp G hfac) (1, z)
  change hquot.lift G hfac (q (1, z)) = c (1, u z) at h
  rwa [he, h1] at h

theorem Extends.exists_path (h : Extends X) {φ : C(Cube.boundary (Fin m), X)}
    (a b : RelMaps φ) : Nonempty (Path a b) := by
  have htail : ∀ z : Cube.boundary (Fin (m + 1)), z.1 0 ≠ 0 → z.1 0 ≠ 1 →
      a.1 (tailCube z.1) = b.1 (tailCube z.1) := by
    intro z h0 h1
    have hs := tailCube_mem z.2 h0 h1
    exact (a.2 ⟨_, hs⟩).trans (b.2 ⟨_, hs⟩).symm
  let u : C(Cube.boundary (Fin (m + 1)), X) :=
    ⟨fun z => if (z.1 0 : ℝ) ≤ 1 / 2 then a.1 (tailCube z.1) else b.1 (tailCube z.1), by
      refine Continuous.if_le
        (a.1.continuous.comp (continuous_tailCube.comp continuous_subtype_val))
        (b.1.continuous.comp (continuous_tailCube.comp continuous_subtype_val))
        (continuous_subtype_val.comp ((continuous_apply 0).comp continuous_subtype_val))
        continuous_const fun z hz => ?_
      exact htail z (fun h => by rw [h] at hz; norm_num at hz)
        (fun h => by rw [h] at hz; norm_num at hz)⟩
  obtain ⟨U, hU⟩ := h (m + 1) u
  have hval : ∀ (t : I) (s : Fin m → I) (h : consCube (t, s) ∈ Cube.boundary (Fin (m + 1))),
      U (consCube (t, s)) = if (t : ℝ) ≤ 1 / 2 then a.1 s else b.1 s :=
    fun t s h => hU ⟨_, h⟩
  have h0 : ∀ s, U (consCube (0, s)) = a.1 s := fun s => by
    rw [hval 0 s (consCube_mem (Or.inl rfl)), ite_eq_left (by norm_num)]
  have h1 : ∀ s, U (consCube (1, s)) = b.1 s := fun s => by
    rw [hval 1 s (consCube_mem (Or.inr (Or.inl rfl))), ite_eq_right (by norm_num)]
  have hb : ∀ t, ∀ z : Cube.boundary (Fin m), U (consCube (t, z.1)) = φ z := by
    intro t z
    rw [hval t z (consCube_mem (Or.inr (Or.inr z.2)))]
    split_ifs
    exacts [a.2 z, b.2 z]
  let δ₀ : C(I, RelMaps φ) := relCurry (ContinuousMap.comp U ⟨consCube, continuous_consCube⟩) hb
  exact ⟨⟨δ₀, Subtype.ext (ContinuousMap.ext h0), Subtype.ext (ContinuousMap.ext h1)⟩⟩

theorem compresses_of_fibrations {E E' B B' B₁ F F' : Type*} [TopologicalSpace E]
    [TopologicalSpace E'] [TopologicalSpace B] [TopologicalSpace B'] [TopologicalSpace B₁]
    [TopologicalSpace F] [TopologicalSpace F'] {p : C(E, B)} {r : C(E', B')} {d : C(E, E')}
    {χ : C(B, B')} {j : C(B₁, B)} {Φ : C(F, F')} {i : C(F, E)} {i' : C(F', E')} {b₁ : B₁}
    (hp : Novikov.Serre.IsSerreFibration p) (hr : Novikov.Serre.IsSerreFibration r)
    (hsq : ∀ e, r (d e) = χ (p e)) (hj : Compresses j) (hχj : Compresses (ContinuousMap.comp χ j))
    (hE : Extends E) (hE' : Extends E') (hi : IsEmbedding i) (hi' : IsEmbedding i')
    (hfib : ∀ f, p (i f) = j b₁) (hsurj : ∀ e, p e = j b₁ → ∃ f, i f = e)
    (hfib' : ∀ f, r (i' f) = χ (j b₁)) (hsurj' : ∀ e, r e = χ (j b₁) → ∃ f, i' f = e)
    (hΦ : ∀ f, i' (Φ f) = d (i f)) : Compresses Φ := by
  intro m u v hv
  let φE : C(Cube.boundary (Fin m), E) := ContinuousMap.comp i u
  let φB : C(Cube.boundary (Fin m), B) := ContinuousMap.comp p φE
  let φL : C(Cube.boundary (Fin m), B₁) := ContinuousMap.const _ b₁
  let φF : C(Cube.boundary (Fin m), E') := ContinuousMap.comp d φE
  let ψ : C(Cube.boundary (Fin m), B') := ContinuousMap.comp r φF
  have hφB : ∀ z, φB z = j b₁ := fun z => hfib (u z)
  obtain ⟨U, hU⟩ := hE m φE
  let aU : RelMaps φE := ⟨U, hU⟩
  let πU : RelMaps φB := pushRel p φE aU
  obtain ⟨V₀, hV₀, ⟨K⟩⟩ := hj m φL πU.1 fun z => (πU.2 z).trans (hφB z)
  let a0 : RelMaps φL := ⟨V₀, hV₀⟩
  let a1 : RelMaps φL := ⟨ContinuousMap.const _ b₁, fun _ => rfl⟩
  let jB : C(RelMaps φL, RelMaps φB) :=
    ⟨fun x => ⟨ContinuousMap.comp j x.1, fun z => by
        change j (x.1 z) = φB z
        rw [x.2 z, hφB]
        rfl⟩,
      (j.continuous_postcomp.comp continuous_subtype_val).subtype_mk _⟩
  have hKb : ∀ t, ∀ z : Cube.boundary (Fin m), K (t, z.1) = φB z := fun t z => by
    rw [K.eq_fst t z.2]
    exact (jB a0).2 z
  have γK : Path (jB a0) πU :=
    { toContinuousMap := relCurry K.toContinuousMap hKb
      source' := Subtype.ext (ContinuousMap.ext fun s => K.apply_zero s)
      target' := Subtype.ext (ContinuousMap.ext fun s => K.apply_one s) }
  have hψ : ψ = ContinuousMap.comp (ContinuousMap.comp χ j) φL := by
    refine ContinuousMap.ext fun z => ?_
    change r (d (φE z)) = χ (j b₁)
    rw [hsq]
    exact congrArg χ (hφB z)
  let χr : C(RelMaps φB, RelMaps ψ) :=
    ⟨fun x => ⟨ContinuousMap.comp χ x.1, fun z => by
        change χ (x.1 z) = r (d (φE z))
        rw [x.2 z, hsq]
        rfl⟩,
      (χ.continuous_postcomp.comp continuous_subtype_val).subtype_mk _⟩
  let vF : RelMaps φF := ⟨ContinuousMap.comp i' v, fun z => by
    change i' (v z) = d (i (u z))
    rw [hv z, hΦ]⟩
  let aF : RelMaps φF := pushRel d φE aU
  obtain ⟨H'⟩ := hE'.exists_path aF vF
  let rr : C(RelMaps φF, RelMaps ψ) := pushRel r φF
  let γ' : Path (χr (jB a0)) (χr πU) := γK.map χr.continuous
  have e1 : χr πU = rr aF :=
    Subtype.ext (ContinuousMap.ext fun s => (hsq (U s)).symm)
  let h₀ : Path (χr πU) (rr vF) := (H'.map rr.continuous).cast e1 rfl
  have hvχ : (rr vF).1 = ContinuousMap.comp (ContinuousMap.comp χ j) a1.1 :=
    ContinuousMap.ext fun s => hfib' (v s)
  obtain ⟨δ, δ', hδ', hhom⟩ := hχj.path_to hψ a0 a1 (χr (jB a0)) (rr vF) rfl hvχ (γ'.trans h₀)
  let Vp : Path πU (jB a1) := γK.symm.trans (δ.map jB.continuous)
  obtain ⟨c, α, hα⟩ := exists_path_lift hp aU (b := jB a1) Vp
  have hcπ : ∀ s, p (c.1 s) = j b₁ := by
    intro s
    have h1 := hα 1
    rw [α.target, Vp.target] at h1
    exact congrArg (fun x : RelMaps φB => x.1 s) h1
  choose w hw using fun s => hsurj _ (hcπ s)
  have hwc : Continuous w := by
    refine hi.isInducing.continuous_iff.2 ?_
    exact c.1.continuous.congr fun s => (hw s).symm
  refine ⟨⟨w, hwc⟩, fun z => hi.injective ((hw z).trans (c.2 z)), ?_⟩
  let dd : C(RelMaps φE, RelMaps φF) := pushRel d φE
  let β : Path (dd c) vF := (α.map dd.continuous).symm.trans H'
  have hend : rr (dd c) = rr vF := by
    refine Subtype.ext (ContinuousMap.ext fun s => ?_)
    change r (d (c.1 s)) = r (i' (v s))
    rw [hsq, hcπ, hfib']
  have h2 : ∀ t, χr (jB (δ t)) = δ' t := fun t => Subtype.ext (hδ' t).symm
  have hQ : ∀ t, rr (dd (α t)) = (γ'.symm.trans δ') t := by
    intro t
    have h1 : rr (dd (α t)) = χr (pushRel p φE (α t)) :=
      Subtype.ext (ContinuousMap.ext fun s => hsq ((α t).1 s))
    rw [h1, hα t]
    change χr ((γK.symm.trans (δ.map jB.continuous)) t) = _
    rw [Path.trans_apply, Path.trans_apply]
    split_ifs
    · rfl
    · exact h2 _
  have hβmap : β.map rr.continuous = ((γ'.symm.trans δ').symm.trans h₀).cast hend rfl := by
    have h1 : ∀ t, rr ((α.map dd.continuous).symm t) = (γ'.symm.trans δ').symm t := fun t => hQ _
    refine Path.ext (funext fun t => ?_)
    change rr (((α.map dd.continuous).symm.trans H') t) = ((γ'.symm.trans δ').symm.trans h₀) t
    rw [Path.trans_apply, Path.trans_apply]
    split_ifs
    · exact h1 _
    · rfl
  have hloop : Path.Homotopic (β.map rr.continuous) ((Path.refl (rr vF)).cast hend rfl) := by
    rw [hβmap]
    exact homotopic_cast_left hend (homotopic_loop_refl γ' h₀ δ' hhom)
  obtain ⟨α', hα'⟩ := exists_path_homotopy_lift hr β ((Path.refl (rr vF)).cast hend rfl) hloop
  have hΓ : ∀ (t : I) (s : Fin m → I), r ((α' t).1 s) = χ (j b₁) := by
    intro t s
    have h1 := congrArg (fun a : RelMaps ψ => a.1 s) (hα' t)
    exact h1.trans (hfib' (v s))
  choose Hf hHf using fun a : I × (Fin m → I) => hsurj' _ (hΓ a.1 a.2)
  have hHfc : Continuous Hf := by
    refine hi'.isInducing.continuous_iff.2 ?_
    exact (continuous_uncurry_path α'.continuous).congr fun a => (hHf a).symm
  refine ⟨⟨⟨Hf, hHfc⟩, fun s => ?_, fun s => ?_⟩, fun t s hs => ?_⟩
  · refine hi'.injective ((hHf (0, s)).trans ?_)
    change (α' 0).1 s = i' (Φ (w s))
    rw [α'.source, hΦ, hw]
    rfl
  · refine hi'.injective ((hHf (1, s)).trans ?_)
    change (α' 1).1 s = i' (v s)
    rw [α'.target]
    rfl
  · refine hi'.injective ((hHf (t, s)).trans ?_)
    change (α' t).1 s = i' (Φ (w s))
    rw [hΦ, hw, (α' t).2 ⟨s, hs⟩, c.2 ⟨s, hs⟩]
    rfl

end Novikov.WallSurgery.Smale
