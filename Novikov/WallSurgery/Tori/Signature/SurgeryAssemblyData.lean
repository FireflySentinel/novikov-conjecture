module

public import Novikov.WallSurgery.Tori.Signature.SurgeryAssemblyAux
public import Novikov.WallSurgery.Tori.Signature.SurgeryNumber
public import Novikov.WallSurgery.Tori.Signature.ProductNumber

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace Filter
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Tori

attribute [local instance] ClosedOrientedManifold.charts
attribute [local instance 2000] torusChartedSpace

theorem exists_gluedHomotopy {A B Y Z : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace Y] [TopologicalSpace Z] (eA : C(A, Y)) (heA : IsOpenEmbedding eA)
    (eB : C(B, Y)) (heB : IsOpenEmbedding eB) (cover : range eA ∪ range eB = univ)
    (fA : C(unitInterval × A, Z)) (fB : C(unitInterval × B, Z))
    (h : ∀ s a b, eA a = eB b → fA (s, a) = fB (s, b)) :
    ∃ F : C(unitInterval × Y, Z), (∀ s a, F (s, eA a) = fA (s, a)) ∧
      ∀ s b, F (s, eB b) = fB (s, b) := by
  classical
  have hmem : ∀ y, y ∉ range eA → y ∈ range eB := fun y hy => by
    have h := cover ▸ mem_univ y
    exact h.resolve_left hy
  set f : unitInterval × Y → Z := fun q =>
    if hq : q.2 ∈ range eA then fA (q.1, hq.choose) else fB (q.1, (hmem _ hq).choose) with hf
  have hA : ∀ s a, f (s, eA a) = fA (s, a) := fun s a => by
    have hq : eA a ∈ range eA := mem_range_self a
    have e : f (s, eA a) = fA (s, hq.choose) := dite_eq_left hq
    rw [e, heA.injective hq.choose_spec]
  have hB : ∀ s b, f (s, eB b) = fB (s, b) := fun s b => by
    by_cases hq : eB b ∈ range eA
    · have e : f (s, eB b) = fA (s, hq.choose) := dite_eq_left hq
      rw [e]
      exact h s _ _ hq.choose_spec
    · have e : f (s, eB b) = fB (s, (hmem _ hq).choose) := dite_eq_right hq
      rw [e, heB.injective (hmem _ hq).choose_spec]
  refine ⟨⟨f, continuous_iff_continuousAt.2 fun q => ?_⟩, hA, hB⟩
  obtain ⟨s, y⟩ := q
  by_cases hy : y ∈ range eA
  · obtain ⟨a, rfl⟩ := hy
    have ho := (IsOpenEmbedding.id (X := unitInterval)).prodMap heA
    have h : ContinuousAt (f ∘ Prod.map id eA) (s, a) := by
      have e : f ∘ Prod.map id eA = fA := funext fun q => hA q.1 q.2
      rw [e]
      exact fA.continuous.continuousAt
    exact ho.continuousAt_iff.1 h
  · obtain ⟨b, rfl⟩ := hmem y hy
    have ho := (IsOpenEmbedding.id (X := unitInterval)).prodMap heB
    have h : ContinuousAt (f ∘ Prod.map id eB) (s, b) := by
      have e : f ∘ Prod.map id eB = fB := funext fun q => hB q.1 q.2
      rw [e]
      exact fB.continuous.continuousAt
    exact ho.continuousAt_iff.1 h

section Chart

variable {k n r q s : ℕ} (C : CollarChart (q := q) k n r s)

def chartTorus (t : Torus r) (w : EuclideanSpace ℝ (Fin q)) : Torus n :=
  fun i => Sum.elim t (fun j => ((CollarChart.circleBall ((C.fiber w).2.2 j) : ℝ) :
    AddCircle (1 : ℝ))) (C.torus.symm i)

theorem torusMk_torusPoint (a : Fin r → ℝ) (w : EuclideanSpace ℝ (Fin q)) :
    torusMk (C.torusPoint a w) = chartTorus C (torusMk a) w := by
  funext i
  obtain ⟨x, rfl⟩ := C.torus.surjective i
  rcases x with x | x
  · change ((C.torusPoint a w (C.torus (.inl x)) : ℝ) : AddCircle (1 : ℝ)) = _
    rw [C.torusPoint_inl]
    change _ = Sum.elim _ _ (C.torus.symm (C.torus (.inl x)))
    rw [C.torus.symm_apply_apply]
    rfl
  · change ((C.torusPoint a w (C.torus (.inr x)) : ℝ) : AddCircle (1 : ℝ)) = _
    rw [C.torusPoint_inr]
    change _ = Sum.elim _ _ (C.torus.symm (C.torus (.inr x)))
    rw [C.torus.symm_apply_apply]
    rfl

theorem continuous_chartTorus : Continuous fun p : Torus r × EuclideanSpace ℝ (Fin q) =>
    chartTorus C p.1 p.2 := by
  refine continuous_pi fun i => ?_
  unfold chartTorus
  rcases C.torus.symm i with x | x
  · exact (continuous_apply x).comp continuous_fst
  · have hb : Continuous CollarChart.circleBall := by
      have h := CollarChart.circleBall.continuousOn
      rw [CollarChart.circleBall_source] at h
      exact continuousOn_univ.1 h
    exact (AddCircle.continuous_mk' 1).comp (hb.comp ((continuous_apply x).comp
      (continuous_snd.comp (continuous_snd.comp (C.fiber.continuous.comp continuous_snd)))))

theorem chartTorus_eq_box (a : Fin r → ℝ) (w : EuclideanSpace ℝ (Fin q)) (hk : 0 < k) :
    (collarPoint (C.point hk (a, w)).1 : Target (k + 1) n).2 = chartTorus C (torusMk a) w :=
  torusMk_torusPoint C a w

end Chart

section Box

variable {k n r m : ℕ} {y : StructureRep k n} {c₀ : Cobordism y y}
  {X : Type} [TopologicalSpace X] [ChartedSpace (Fin (k + n + 1) → ℝ) X]
  [IsManifold 𝓘(ℝ, Fin (k + n + 1) → ℝ) ∞ X] [T2Space X]
  (box : (Fin r → ℝ) × EuclideanSpace ℝ (Fin (m + 1)) → c₀.data.2.manifold)
  (hbox : ∀ a b, box a = box b ↔ torusMk a.1 = torusMk b.1 ∧ a.2 = b.2)
  (g : c₀.data.2.manifold → X)
  (hg : IsLocalDiffeomorph (𝓘(ℝ, Fin r → ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))))
    𝓘(ℝ, Fin (k + n + 1) → ℝ) ∞ fun a => g (box a))

def boxDescend (p : Torus r × EuclideanSpace ℝ (Fin (m + 1))) : X :=
  g (box (torusLiftBase p.1, p.2))

include hbox in
omit [TopologicalSpace X] [ChartedSpace (Fin (k + n + 1) → ℝ) X]
  [IsManifold 𝓘(ℝ, Fin (k + n + 1) → ℝ) ∞ X] [T2Space X] in
theorem boxDescend_torusMk (a : Fin r → ℝ) (w : EuclideanSpace ℝ (Fin (m + 1))) :
    boxDescend box g (torusMk a, w) = g (box (a, w)) :=
  congrArg g ((hbox (torusLiftBase (torusMk a), w) (a, w)).2
    ⟨torusMk_torusLiftBase (torusMk a), rfl⟩)

include hbox hg in
omit [T2Space X] in
theorem isLocalDiffeomorph_boxDescend :
    IsLocalDiffeomorph (𝓘(ℝ, Fin r → ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))))
      𝓘(ℝ, Fin (k + n + 1) → ℝ) ∞ (boxDescend box g) := fun p =>
  isLocalDiffeomorphAt_descend (fun a => g (box a)) isOpen_univ
    (fun _ _ _ _ h => congrArg g ((hbox _ _).2 ⟨h, rfl⟩)) (fun a x _ => hg (a, x)) p.1
    (mem_univ p.2)

end Box

theorem closure_glue_eq_of_interior {k n : ℕ} {y : StructureRep k n} {c : Cobordism y y}
    {m : c.Marking} (C : Cobordism.Closure m) {p p' : c.data.2.manifold}
    (h : C.glue p = C.glue p') (hp : (manifoldModel (k + 1 + n)).IsInteriorPoint p') :
    p = p' := by
  have hnb : ¬(manifoldModel (k + 1 + n)).IsBoundaryPoint p' := fun hb =>
    (ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint _).1 hb hp
  rcases (C.glue_eq_iff p p').1 h with e | ⟨q, ⟨-, e⟩ | ⟨-, e⟩⟩
  · exact e
  · have hm : m.upper q ∈ upperFace c.data.2 := m.range_upper ▸ mem_range_self q
    exact absurd (e ▸ hm.1) hnb
  · have hm : m.lower q ∈ lowerFace c.data.2 := m.range_lower ▸ mem_range_self q
    exact absurd (e ▸ hm.1) hnb

section Stretch

variable {r q d : ℕ} (X : ClosedOrientedManifold.{0} d)
  (j : C(Torus r × EuclideanSpace ℝ (Fin q), X.space))

def stretchRate (s : ℝ) (w : EuclideanSpace ℝ (Fin q)) : ℝ :=
  (1 - s) * max 1 (2 / max 1 ‖w‖) + s

theorem stretchRate_of_le (s : ℝ) {w : EuclideanSpace ℝ (Fin q)} (h : 2 ≤ ‖w‖) :
    stretchRate s w = 1 := by
  have h₁ : max 1 ‖w‖ = ‖w‖ := max_eq_right (by linarith)
  have h₂ : 2 / ‖w‖ ≤ 1 := (div_le_one (by linarith)).2 h
  rw [stretchRate, h₁, max_eq_left h₂]
  ring

theorem stretchRate_one (w : EuclideanSpace ℝ (Fin q)) : stretchRate 1 w = 1 := by
  rw [stretchRate]
  ring

theorem stretchRate_zero {w : EuclideanSpace ℝ (Fin q)} (h₁ : 1 ≤ ‖w‖) (h₂ : ‖w‖ ≤ 2) :
    stretchRate 0 w = 2 / ‖w‖ := by
  have h₃ : 1 ≤ 2 / ‖w‖ := (one_le_div (lt_of_lt_of_le one_pos h₁)).2 h₂
  rw [stretchRate, max_eq_right h₁, max_eq_right h₃]
  ring

theorem continuous_stretchRate :
    Continuous fun p : ℝ × EuclideanSpace ℝ (Fin q) => stretchRate p.1 p.2 := by
  have h : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin q) => 2 / max 1 ‖p.2‖ :=
    continuous_const.div (continuous_const.max continuous_snd.norm) fun p =>
      (lt_of_lt_of_le one_pos (le_max_left _ _)).ne'
  exact ((continuous_const.sub continuous_fst).mul (continuous_const.max h)).add continuous_fst

theorem exists_stretch (hj : IsOpenEmbedding j) :
    ∃ S : C(unitInterval × X.space, X.space),
      (∀ s t w, S (s, j (t, w)) = j (t, stretchRate (s : ℝ) w • w)) ∧
      ∀ s u, u ∉ j '' (univ ×ˢ ball 0 2) → S (s, u) = u := by
  classical
  have : T2Space X.space := X.hausdorff
  set g : unitInterval × (Torus r × EuclideanSpace ℝ (Fin q)) → X.space :=
    fun p => j (p.2.1, stretchRate (p.1 : ℝ) p.2.2 • p.2.2) with hg
  have hgc : Continuous g := by
    have h₁ : Continuous fun p : unitInterval × (Torus r × EuclideanSpace ℝ (Fin q)) =>
        stretchRate (p.1 : ℝ) p.2.2 :=
      continuous_stretchRate.comp ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_snd.comp continuous_snd))
    have h₂ : Continuous fun p : unitInterval × (Torus r × EuclideanSpace ℝ (Fin q)) =>
        stretchRate (p.1 : ℝ) p.2.2 • p.2.2 := h₁.smul (continuous_snd.comp continuous_snd)
    exact j.continuous.comp ((continuous_fst.comp continuous_snd).prodMk h₂)
  set f : unitInterval × X.space → X.space := fun p =>
    if h : p.2 ∈ range j then g (p.1, h.choose) else p.2 with hf
  have hfj : ∀ s z, f (s, j z) = g (s, z) := fun s z => by
    have h : j z ∈ range j := mem_range_self z
    have e : f (s, j z) = g (s, h.choose) := dite_eq_left h
    rw [e, hj.injective h.choose_spec]
  have hfix : ∀ s u, u ∉ j '' (univ ×ˢ ball 0 2) → f (s, u) = u := by
    intro s u hu
    by_cases h : u ∈ range j
    · obtain ⟨⟨t, w⟩, rfl⟩ := h
      have hw : 2 ≤ ‖w‖ := by
        refine le_of_not_gt fun hc => hu ⟨(t, w), ⟨mem_univ _, mem_ball_zero_iff.2 hc⟩, rfl⟩
      rw [hfj, hg]
      dsimp only
      rw [stretchRate_of_le _ hw, one_smul]
    · exact dite_eq_right h
  have hK : IsClosed (j '' (univ ×ˢ closedBall 0 2)) :=
    ((isCompact_univ.prod (isCompact_closedBall _ _)).image j.continuous).isClosed
  refine ⟨⟨f, continuous_iff_continuousAt.2 fun p => ?_⟩, fun s t w => hfj s (t, w), hfix⟩
  obtain ⟨s, u⟩ := p
  by_cases h : u ∈ range j
  · obtain ⟨z, rfl⟩ := h
    have ho := (IsOpenEmbedding.id (X := unitInterval)).prodMap hj
    have h : ContinuousAt (f ∘ Prod.map id j) (s, z) := by
      have e : f ∘ Prod.map id j = g := funext fun p => hfj p.1 p.2
      rw [e]
      exact hgc.continuousAt
    exact ho.continuousAt_iff.1 h
  · have hu : u ∉ j '' (univ ×ˢ closedBall 0 2) := fun h' => h (image_subset_range _ _ h')
    refine continuous_snd.continuousAt.congr ?_
    filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds (hK.isOpen_compl.mem_nhds hu)]
      with p hp
    exact (hfix p.1 p.2 fun h' => hp (image_mono (Set.prod_mono Subset.rfl ball_subset_closedBall)
      h')).symm

end Stretch

end Novikov.WallSurgery.Tori
