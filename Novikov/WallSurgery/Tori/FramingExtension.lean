module

public import Novikov.WallSurgery.Tori.FramingLow

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Normal

open SmoothCobordism (CompactManifold closedModel cobordismModel SurgeryTube Surgery HandleSphere
  handlePoint rimPoint)

universe u v

theorem exists_tubeExtension {n q m : ℕ} {V : CompactManifold.{u} (manifoldModel n)}
    (T : SurgeryTube V q m) {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z]
    (g : X × (HandleSphere q × EuclideanSpace ℝ (Fin (m + 1))) → Z) (hg : Continuous g) (z : Z)
    (hlim : ∀ U ∈ 𝓝 z, ∃ R : ℝ, ∀ x p, R < ‖p.2‖ → g (x, p) ∈ U) :
    ∃ G : X × V → Z, Continuous G ∧ (∀ x p, G (x, T.toFun p) = g (x, p)) ∧
      ∀ x y, y ∉ range T.toFun → G (x, y) = z := by
  classical
  have ho := T.isSmoothOpenEmbedding.isOpenEmbedding
  let G : X × V → Z := fun w => if h : w.2 ∈ range T.toFun then g (w.1, h.choose) else z
  have hG : ∀ x p, G (x, T.toFun p) = g (x, p) := fun x p => by
    have h : T.toFun p ∈ range T.toFun := mem_range_self p
    have e : h.choose = p := ho.injective h.choose_spec
    simp only [G, dite_eq_left h, e]
  have hO : ∀ x y, y ∉ range T.toFun → G (x, y) = z := fun x y h => dite_eq_right h
  refine ⟨G, continuous_iff_continuousAt.2 fun ⟨x₀, y₀⟩ => ?_, hG, hO⟩
  by_cases h : y₀ ∈ range T.toFun
  · obtain ⟨p, rfl⟩ := h
    have ho' : IsOpenEmbedding (Prod.map (id : X → X) T.toFun) := IsOpenEmbedding.id.prodMap ho
    refine (ho'.continuousAt_iff (x := (x₀, p))).1 ?_
    have e : G ∘ Prod.map id T.toFun = g := funext fun w => hG w.1 w.2
    rw [e]
    exact hg.continuousAt
  · rw [ContinuousAt, hO x₀ y₀ h]
    refine Filter.tendsto_def.2 fun U hU => ?_
    obtain ⟨R, hR⟩ := hlim U hU
    have hK : IsClosed (T.toFun '' (univ ×ˢ closedBall 0 R)) :=
      ((isCompact_univ.prod (isCompact_closedBall 0 R)).image ho.continuous).isClosed
    have hW : (univ : Set X) ×ˢ (T.toFun '' (univ ×ˢ closedBall 0 R))ᶜ ∈ 𝓝 (x₀, y₀) :=
      (isOpen_univ.prod hK.isOpen_compl).mem_nhds
        ⟨mem_univ _, fun ⟨p, _, hp⟩ => h ⟨p, hp⟩⟩
    refine Filter.mem_of_superset hW fun ⟨x, y⟩ hw => ?_
    change G (x, y) ∈ U
    by_cases hy : y ∈ range T.toFun
    · obtain ⟨p, rfl⟩ := hy
      rw [hG]
      refine hR x p (not_le.1 fun hp => hw.2 ⟨p, ⟨mem_univ _, ?_⟩, rfl⟩)
      exact mem_closedBall_zero_iff.2 hp
    · rw [hO x y hy]
      exact mem_of_mem_nhds hU

theorem norm_tail_handlePoint_le {m : ℕ} (r : ℝ) (hr : 0 ≤ r) (z : EuclideanSpace ℝ (Fin m))
    (hz : ‖z‖ ≤ 1) : ‖WithLp.toLp 2 (Fin.tail (handlePoint r hr z hz).1)‖ ≤ r := by
  have hd : (0 : ℝ) < 1 + ‖z‖ ^ 2 := by positivity
  have e : WithLp.toLp 2 (Fin.tail (handlePoint r hr z hz).1) = (r * (2 / (1 + ‖z‖ ^ 2))) • z := by
    refine PiLp.ext fun i => ?_
    change r * (2 * z i / (1 + ‖z‖ ^ 2)) = r * (2 / (1 + ‖z‖ ^ 2)) * z i
    ring
  rw [e, norm_smul, Real.norm_of_nonneg (by positivity), mul_assoc, div_mul_eq_mul_div]
  refine mul_le_of_le_one_right hr ((div_le_one hd).2 ?_)
  nlinarith [sq_nonneg (‖z‖ - 1)]

theorem exists_handleExtension {k q m : ℕ} {V V' : CompactManifold.{u} (manifoldModel (k + 1))}
    {B : CompactManifold.{u} (closedModel k)} {T : SurgeryTube V q m} {s : Surgery T V'}
    {c : SmoothCobordism.RelativeCobordism V V' B} (τ : SurgeryTrace T s c) {X Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Z] (C : X × V → Z) (hC : Continuous C) (z : Z)
    (h1 : ∀ x (a : HandleSphere q) v, ‖v‖ ≤ 1 → C (x, T.toFun (a, v)) = z) :
    ∃ G : X × c.total → Z, Continuous G ∧
      (∀ x (a : τ.tube.complement), G (x, τ.handle.old a) = C (x, a.1.1)) ∧
      ∀ x y, y ∉ range τ.handle.old → G (x, y) = z := by
  classical
  have ho := τ.handle.old_isSmoothOpenEmbedding.isOpenEmbedding
  let G : X × c.total → Z := fun w =>
    if h : w.2 ∈ range τ.handle.old then C (w.1, h.choose.1.1) else z
  have hG : ∀ x (a : τ.tube.complement), G (x, τ.handle.old a) = C (x, a.1.1) := fun x a => by
    have h : τ.handle.old a ∈ range τ.handle.old := mem_range_self a
    have e : h.choose = a := ho.injective h.choose_spec
    refine (dite_eq_left h).trans ?_
    exact congrArg (fun y : τ.tube.complement => C (x, y.1.1)) e
  have hO : ∀ x y, y ∉ range τ.handle.old → G (x, y) = z := fun x y h => dite_eq_right h
  have htube : ∀ (x : X) (a : τ.tube.complement) (b : HandleSphere q) (r : ℝ) (hr : 0 ≤ r)
      (w : EuclideanSpace ℝ (Fin (m + 1))) (hw : ‖w‖ ≤ 1), r ≤ 1 →
      a.1 = τ.tube.toFun (b, handlePoint r hr w hw) → C (x, a.1.1) = z := by
    intro x a b r hr w hw hr1 e
    have e' := congrArg Prod.fst (e.trans (τ.tube_apply b (handlePoint r hr w hw)))
    change a.1.1 = T.toFun (b, _) at e'
    rw [e']
    exact h1 x b _ ((norm_tail_handlePoint_le r hr w hw).trans hr1)
  refine ⟨G, continuous_iff_continuousAt.2 fun ⟨x₀, y₀⟩ => ?_, hG, hO⟩
  by_cases h : y₀ ∈ range τ.handle.old
  · obtain ⟨a, rfl⟩ := h
    have ho' : IsOpenEmbedding (Prod.map (id : X → X) τ.handle.old) := IsOpenEmbedding.id.prodMap ho
    refine (ho'.continuousAt_iff (x := (x₀, a))).1 ?_
    have e : G ∘ Prod.map id τ.handle.old = fun w => C (w.1, w.2.1.1) :=
      funext fun w => hG w.1 w.2
    rw [e]
    have hcf : Continuous fun a : τ.tube.complement => (show V.carrier × unitInterval from a.1).1 :=
      continuous_fst.comp continuous_subtype_val
    exact (hC.comp (continuous_fst.prodMk (hcf.comp continuous_snd))).continuousAt
  · have hn : y₀ ∈ range τ.handle.disc ∪ range τ.handle.rim := by
      have : y₀ ∈ range τ.handle.old ∪ range τ.handle.disc ∪ range τ.handle.rim :=
        τ.handle.covers ▸ mem_univ y₀
      rcases this with (h' | h') | h'
      exacts [(h h').elim, Or.inl h', Or.inr h']
    have hz : ∀ y ∈ range τ.handle.disc ∪ range τ.handle.rim, ∀ x, G (x, y) = z := by
      intro y hy x
      by_cases hy' : y ∈ range τ.handle.old
      · obtain ⟨a, rfl⟩ := hy'
        rw [hG]
        rcases hy with ⟨⟨b, w⟩, hb⟩ | ⟨⟨b, p⟩, hb⟩
        · obtain ⟨-, a₀, -, e⟩ := (τ.handle.old_eq_disc a b w).1 hb.symm
          exact htube x a a₀ _ (norm_nonneg _) _ _
            (mem_ball_zero_iff.1 b.2).le e
        · obtain ⟨-, a₀, -, e⟩ := (τ.handle.old_eq_rim a b p).1 hb.symm
          exact htube x a a₀ _ (norm_nonneg _) _ _ (mem_ball_zero_iff.1 b.2).le e
      · exact hO x _ hy'
    refine (continuousAt_const (y := z)).congr ?_
    have hW : (univ : Set X) ×ˢ (range τ.handle.disc ∪ range τ.handle.rim) ∈ 𝓝 (x₀, y₀) :=
      (isOpen_univ.prod (τ.handle.disc_isSmoothOpenEmbedding.isOpenEmbedding.isOpen_range.union
        τ.handle.rim_isSmoothOpenEmbedding.isOpenEmbedding.isOpen_range)).mem_nhds
        ⟨mem_univ _, hn⟩
    exact Filter.mem_of_superset hW fun w hw => (hz w.2 hw.2 w.1).symm

theorem isBoundaryRestriction_insertStab {X : Type v} [TopologicalSpace X] {ξ : ProjectionBundle X}
    {k s j : ℕ} {M : CompactManifold.{u} (manifoldModel (k + 1))}
    {W : CompactManifold.{u} (cobordismModel (k + 1))} {φ : C(M, X)} {ψ : C(W, X)}
    {G : StableFraming (cobordismModel (k + 1)) (ξ.pullback ψ) (s + j)} {f : M → W}
    {ν : (x : M) → TangentSpace (cobordismModel (k + 1)) (f x)}
    {F : StableFraming (manifoldModel (k + 1)) (ξ.pullback φ) (s + j + 1)}
    (h : IsBoundaryRestriction G f ν F) (e : ℕ) :
    IsBoundaryRestriction ((G.stabilize e).reindex (coordSwap s j e)) f ν
      ((StableFraming.stabilize (s := s + (j + 1)) F e).reindex (coordSwap s (j + 1) e)) := by
  intro x v w c
  obtain ⟨X₀, l, rfl⟩ : ∃ (X₀ : Fin (s + e + j) → ℝ) (l : ℝ),
      c = Fin.snoc (α := fun _ => ℝ) X₀ l :=
    ⟨Fin.init (α := fun _ => ℝ) c, c (Fin.last _), (Fin.snoc_init_self c).symm⟩
  obtain ⟨X₁, rfl⟩ := (coordSwap s j e).surjective X₀
  obtain ⟨⟨Y, d⟩, rfl⟩ := (appendStab (s + j) e).surjective X₁
  obtain ⟨⟨p, q⟩, rfl⟩ := (appendStab s j).surjective Y
  have snocA : ∀ {a b : ℕ} (y : Fin a → ℝ) (z : Fin b → ℝ) (l : ℝ),
      appendStab a (b + 1) (y, Fin.snoc (α := fun _ => ℝ) z l) =
        Fin.snoc (α := fun _ => ℝ) (appendStab a b (y, z)) l := fun y z l => by
    simp only [appendStab_eq_finAppend]
    exact Fin.append_snoc y z l
  have hc : Fin.snoc (α := fun _ => ℝ)
      (coordSwap s j e (appendStab (s + j) e (appendStab s j (p, q), d))) l =
      coordSwap s (j + 1) e (appendStab (s + (j + 1)) e
        (Fin.snoc (α := fun _ => ℝ) (appendStab s j (p, q)) l, d)) := by
    rw [← snocA p q l, coordSwap_append, coordSwap_append, snocA]
  have hinit : (fun i : Fin (s + e + j) => Fin.snoc (α := fun _ => ℝ)
      (coordSwap s j e (appendStab (s + j) e (appendStab s j (p, q), d))) l i.castSucc) =
      coordSwap s j e (appendStab (s + j) e (appendStab s j (p, q), d)) :=
    funext fun i => Fin.snoc_castSucc (α := fun _ => ℝ) _ _ i
  dsimp only
  rw [Fin.snoc_last, hinit]
  conv_lhs => rw [hc]
  erw [StableFraming.reindex_apply, StableFraming.reindex_apply,
    ContinuousLinearEquiv.symm_apply_apply, ContinuousLinearEquiv.symm_apply_apply]
  have key := h x v w (Fin.snoc (α := fun _ => ℝ) (appendStab s j (p, q)) l)
  have hinit' : (fun i : Fin (s + j) => Fin.snoc (α := fun _ => ℝ) (appendStab s j (p, q)) l
      i.castSucc) = appendStab s j (p, q) :=
    funext fun i => Fin.snoc_castSucc (α := fun _ => ℝ) _ _ i
  dsimp only at key
  rw [Fin.snoc_last, hinit'] at key
  erw [StableFraming.stabilize_append, StableFraming.stabilize_append]
  rw [key]
  generalize G.toFun (f x) (mfderiv (manifoldModel (k + 1)) (cobordismModel (k + 1)) f x v +
    l • ν x, w, appendStab s j (p, q)) = y
  obtain ⟨⟨y₁, y₂⟩, y₃, y₄⟩ := y
  obtain ⟨⟨p', q'⟩, rfl⟩ := (appendStab s j).surjective y₄
  refine Prod.ext rfl (Prod.ext rfl ?_)
  change coordSwap s (j + 1) e (appendStab (s + (j + 1)) e
      (Fin.snoc (α := fun _ => ℝ) (appendStab s j (p', q')) (y₂ 0), d)) =
    Fin.snoc (α := fun _ => ℝ)
      (coordSwap s j e (appendStab (s + j) e (appendStab s j (p', q'), d))) (y₂ 0)
  rw [← snocA p' q' (y₂ 0), coordSwap_append, coordSwap_append, snocA]

theorem isBoundaryRestriction_post {X : Type v} [TopologicalSpace X] {ξ : ProjectionBundle X}
    {k t m : ℕ} {M : CompactManifold.{u} (manifoldModel (k + 1))}
    {W : CompactManifold.{u} (cobordismModel (k + 1))} {φ : C(M, X)} {ψ : C(W, X)}
    {G : StableFraming (cobordismModel (k + 1)) (ξ.pullback ψ) m} {f : M → W}
    {ν : (x : M) → TangentSpace (cobordismModel (k + 1)) (f x)}
    {F : StableFraming (manifoldModel (k + 1)) (ξ.pullback φ) (m + 1)}
    (h : IsBoundaryRestriction G f ν F) (ht : t ≤ m)
    (B : W → ((Fin (k + 1) → ℝ) × (Fin ξ.rank → ℝ) × (Fin t → ℝ)) →L[ℝ]
      (Fin (k + 1) → ℝ) × (Fin ξ.rank → ℝ) × (Fin t → ℝ))
    (hB : Continuous B) (hb : ∀ y, Bijective (B y)) (hf : Continuous f) :
    IsBoundaryRestriction
      (G.post (fun y => liftLow (F := EuclideanSpace ℝ (Fin 1)) ht (B y))
        (continuous_liftLow ht hB) (fun y => bijective_liftLow ht (hb y))) f ν
      (F.post (fun x => lowMap (Nat.le_succ_of_le ht) (B (f x)))
        (continuous_lowMap _ (hB.comp hf)) (fun x => bijective_lowMap _ (hb (f x)))) := by
  intro x v w c
  have key := h x v w c
  dsimp only at key ⊢
  change lowMap (Nat.le_succ_of_le ht) (B (f x)) (F.toFun x (v, w, c)) = _
  rw [key]
  have e : ∀ (u : (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) (w' : Fin ξ.amb → ℝ)
      (c' : Fin m → ℝ),
      (G.post (fun y => liftLow (F := EuclideanSpace ℝ (Fin 1)) ht (B y))
        (continuous_liftLow ht hB) (fun y => bijective_liftLow ht (hb y))).toFun (f x) (u, w', c') =
      liftLow (F := EuclideanSpace ℝ (Fin 1)) ht (B (f x)) (G.toFun (f x) (u, w', c')) :=
    fun _ _ _ => rfl
  erw [e]
  generalize G.toFun (f x) (mfderiv (manifoldModel (k + 1)) (cobordismModel (k + 1)) f x v +
    c (Fin.last m) • ν x, w, fun i => c i.castSucc) = y
  obtain ⟨⟨y₁, y₂⟩, y₃, y₄⟩ := y
  exact lowMap_snoc ht _ (B (f x)) y₁ y₃ y₄ (y₂ 0)

end Novikov.WallSurgery.Normal
