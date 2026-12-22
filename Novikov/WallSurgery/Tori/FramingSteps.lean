module

public import Novikov.WallSurgery.Tori.FramingExtension

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Normal

open SmoothCobordism (CompactManifold closedModel cobordismModel SurgeryTube Surgery HandleSphere)

universe u v

section Generic

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {η : ProjectionBundle M} {s e j a n : ℕ} [FiniteDimensional ℝ E]

theorem StableFraming.exists_blend (F G : StableFraming I η s) (h : F.Homotopic G) :
    ∃ B : unitInterval × M →
        (E × (Fin η.rank → ℝ) × (Fin s → ℝ)) →L[ℝ] E × (Fin η.rank → ℝ) × (Fin s → ℝ),
      Continuous B ∧ (∀ z, Bijective (B z)) ∧ (∀ x, B (0, x) = ContinuousLinearMap.id ℝ _) ∧
        ∀ x p, B (1, x) (F.toFun x p) = G.toFun x p := by
  obtain ⟨Φ, hΦ0, hΦ1, hΦ⟩ := h
  let Pb := {p : (unitInterval × M) × TangentBundle I M × ((Fin η.amb → ℝ) × (Fin s → ℝ)) //
    p.2.1.proj = p.1.2}
  obtain ⟨B, hBc, hB⟩ := exists_frameFactor (I := I) (M := M) (Z := unitInterval × M)
    (b := Prod.snd) continuous_snd (C := (Fin η.amb → ℝ) × (Fin s → ℝ))
    (W := E × (Fin η.rank → ℝ) × (Fin s → ℝ))
    (fun z => F.toFun z.2) (fun z => (Φ z.1).toFun z.2)
    (F.continuous_toFun_comp (fun p : Pb => p.1.2.1)
      (continuous_fst.comp (continuous_snd.comp continuous_subtype_val)) (b := fun p => p.1.1.2)
      (fun p => p.2) (fun p => p.1.2.2.1) (fun p => p.1.2.2.2)
      (continuous_fst.comp (continuous_snd.comp (continuous_snd.comp continuous_subtype_val)))
      (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_subtype_val))))
    ((hΦ.comp (show Continuous fun p : Pb => (p.1.1.1, p.1.2.1, p.1.2.2) from
      (continuous_fst.comp (continuous_fst.comp continuous_subtype_val)).prodMk
        ((continuous_fst.comp (continuous_snd.comp continuous_subtype_val)).prodMk
          (continuous_snd.comp (continuous_snd.comp continuous_subtype_val))))).congr
      fun p => (Φ p.1.1.1).toFun_congr_point p.2 _)
    (fun z => F.surjective_toFun z.2)
    (fun z d h => by
      obtain ⟨u, w, c⟩ := d
      exact ((Φ z.1).toFun_eq_zero_iff z.2 u w c).2 ((F.toFun_eq_zero_iff z.2 u w c).1 h))
  refine ⟨B, hBc, fun z => ?_, fun x => ?_, fun x d => ?_⟩
  · have hsur : Surjective (B z) := fun y => by
      obtain ⟨d, hd⟩ := (Φ z.1).surjective_toFun z.2 y
      exact ⟨F.toFun z.2 d, (hB z d).trans hd⟩
    exact ⟨(LinearMap.injective_iff_surjective (f := (B z).toLinearMap)).2 hsur, hsur⟩
  · refine ContinuousLinearMap.ext fun y => ?_
    obtain ⟨d, rfl⟩ := F.surjective_toFun x y
    refine (hB (0, x) d).trans ?_
    change (Φ 0).toFun x d = F.toFun x d
    rw [hΦ0]
  · refine (hB (1, x) d).trans ?_
    change (Φ 1).toFun x d = G.toFun x d
    rw [hΦ1]

omit [FiniteDimensional ℝ E] in
theorem StableFraming.extendTo_self (F : StableFraming I η s) : F.extendTo s le_rfl = F := by
  refine StableFraming.ext_toFun fun x p => ?_
  obtain ⟨v, w, c⟩ := p
  rw [StableFraming.extendTo_apply]
  exact Prod.ext rfl (Prod.ext rfl (funext fun i => dite_eq_left i.2))

theorem StableFraming.exists_halfAdjust (F : StableFraming I η a) (i : Fin a) (h : a ≤ n)
    (Z : Set M) :
    F.StablyHomotopic ((F.outMap (scaleAt i 2 two_ne_zero)).extendTo n h) ∧
      StableFraming.HomotopicAlong
        (((F.outMap (scaleAt i 2 two_ne_zero)).extendTo n h).extendTo n le_rfl) (F.extendTo n h) Z
        (halfPath (⟨i, i.2.trans_le h⟩ : Fin n)) := by
  let k : Fin n := ⟨i, i.2.trans_le h⟩
  let Fx := F.extendTo n h
  let M₁ := Fx.outMap (scaleAt k 2 two_ne_zero)
  have hM₁ : (F.outMap (scaleAt i 2 two_ne_zero)).extendTo n h = M₁ := by
    refine StableFraming.ext_toFun fun x p => ?_
    obtain ⟨v, w, c⟩ := p
    change _ = ((Fx.toFun x (v, w, c)).1, (Fx.toFun x (v, w, c)).2.1,
      scaleAt k 2 two_ne_zero (Fx.toFun x (v, w, c)).2.2)
    rw [StableFraming.extendTo_apply]
    change _ = (_, _, scaleAt k 2 two_ne_zero ((F.extendTo n h).toFun x (v, w, c)).2.2)
    rw [StableFraming.extendTo_apply]
    refine Prod.ext rfl (Prod.ext rfl (funext fun l => ?_))
    change (if hl : (l : ℕ) < a then
        (if (⟨l, hl⟩ : Fin a) = i then (2 : ℝ) else 1) *
          (F.toFun x (v, w, c ∘ Fin.castLE h)).2.2 ⟨l, hl⟩ else c l) =
      (if l = k then (2 : ℝ) else 1) *
        (if hl : (l : ℕ) < a then (F.toFun x (v, w, c ∘ Fin.castLE h)).2.2 ⟨l, hl⟩ else c l)
    have hik : ∀ hl : (l : ℕ) < a, ((⟨l, hl⟩ : Fin a) = i) = (l = k) := fun hl =>
      propext ⟨fun e => Fin.ext (show (l : ℕ) = i from congrArg Fin.val e),
        fun e => Fin.ext (show (l : ℕ) = i from congrArg Fin.val e)⟩
    by_cases hl : (l : ℕ) < a
    · rw [dite_eq_left hl, dite_eq_left hl]
      simp only [hik hl]
    · have e : l ≠ k := fun e => hl (by rw [e]; exact i.2)
      rw [dite_eq_right hl, dite_eq_right hl, ite_eq_right e, one_mul]
  let Ψ : unitInterval → StableFraming I η n := fun τ => M₁.outMap (halfPath k τ)
  have hΨ0 : Ψ 0 = M₁ := by
    refine StableFraming.ext_toFun fun x p => ?_
    change ((M₁.toFun x p).1, (M₁.toFun x p).2.1, halfPath k 0 (M₁.toFun x p).2.2) = M₁.toFun x p
    rw [halfPath_zero]
  have hΨ1 : Ψ 1 = Fx := by
    refine StableFraming.ext_toFun fun x p => ?_
    change ((Fx.toFun x p).1, (Fx.toFun x p).2.1,
      halfPath k 1 (scaleAt k 2 two_ne_zero (Fx.toFun x p).2.2)) = Fx.toFun x p
    refine Prod.ext rfl (Prod.ext rfl (funext fun l => ?_))
    change (if l = k then 1 - ((1 : unitInterval) : ℝ) / 2 else 1) *
      ((if l = k then 2 else 1) * (Fx.toFun x p).2.2 l) = (Fx.toFun x p).2.2 l
    rw [Set.Icc.coe_one]
    split_ifs
    · ring
    · rw [one_mul, one_mul]
  have hΨc : Continuous fun p : unitInterval × TangentBundle I M × (Fin η.amb → ℝ) ×
      (Fin n → ℝ) => (Ψ p.1).toFun p.2.1.proj (p.2.1.2, p.2.2) := by
    have h : Continuous fun p : unitInterval × TangentBundle I M × (Fin η.amb → ℝ) × (Fin n → ℝ) =>
        M₁.toFun p.2.1.proj (p.2.1.2, p.2.2) := M₁.continuous.comp continuous_snd
    exact h.fst.prodMk (h.snd.fst.prodMk
      ((continuous_halfPath k).comp (continuous_fst.prodMk h.snd.snd)))
  rw [hM₁]
  refine ⟨?_, Ψ, ?_, hΨ1, hΨc, fun τ x _ => ?_⟩
  · have h₁ : Fx.StablyHomotopic M₁ := by
      have h₂ : Fx.Homotopic M₁ := StableFraming.Homotopic.symm ⟨Ψ, hΨ0, hΨ1, hΨc⟩
      exact stablyHomotopic_of_homotopic h₂
    exact (stablyHomotopic_extendTo F h).trans h₁
  · rw [StableFraming.extendTo_self]
    exact hΨ0
  · rw [StableFraming.extendTo_self]

theorem StableFraming.homotopicAlong_blend (Pe G : StableFraming I η s)
    (B : unitInterval × M →
      (E × (Fin η.rank → ℝ) × (Fin s → ℝ)) →L[ℝ] E × (Fin η.rank → ℝ) × (Fin s → ℝ))
    (hBc : Continuous B) (hBb : ∀ z, Bijective (B z))
    (hBG : ∀ x p, B (1, x) (Pe.toFun x p) = G.toFun x p) (lam : M → unitInterval)
    (hlam : Continuous lam) (j : ℕ) (Z : Set M) (hZ : ∀ x ∈ Z, lam x = 1)
    (F : StableFraming I η s) (hF : ∀ x p, F.toFun x p = B (lam x, x) (Pe.toFun x p)) :
    StableFraming.HomotopicAlong (G.stabilize j) (F.stabilize j) Z
      (fun _ => ContinuousLinearEquiv.refl ℝ (Fin (s + j) → ℝ)) := by
  have htj : s ≤ s + j := Nat.le_add_right _ _
  let ρ : unitInterval × M → unitInterval := fun z =>
    ⟨1 - (z.1 : ℝ) * (1 - (lam z.2 : ℝ)), by
      obtain ⟨h₁, h₂⟩ := (lam z.2).2
      obtain ⟨h₃, h₄⟩ := z.1.2
      constructor <;> nlinarith⟩
  have hρ : Continuous ρ := (continuous_const.sub ((continuous_subtype_val.comp
    continuous_fst).mul (continuous_const.sub (continuous_subtype_val.comp
      (hlam.comp continuous_snd))))).subtype_mk _
  have hBρ : Continuous fun z : unitInterval × M => lowMap htj (B (ρ z, z.2)) :=
    continuous_lowMap _ (hBc.comp (hρ.prodMk continuous_snd))
  let Θ : unitInterval → StableFraming I η (s + j) := fun τ =>
    (Pe.stabilize j).post (fun x => lowMap htj (B (ρ (τ, x), x)))
      (hBρ.comp (continuous_const.prodMk continuous_id)) (fun x => bijective_lowMap _ (hBb _))
  have hpost : ∀ (F' : StableFraming I η s)
      (A : (E × (Fin η.rank → ℝ) × (Fin s → ℝ)) →L[ℝ] E × (Fin η.rank → ℝ) × (Fin s → ℝ))
      (x : M), (∀ p, A (Pe.toFun x p) = F'.toFun x p) →
      ∀ p, lowMap htj A ((Pe.stabilize j).toFun x p) = (F'.stabilize j).toFun x p := by
    rintro F' A x h ⟨v, w, c⟩
    obtain ⟨⟨c₀, c₁⟩, rfl⟩ := (appendStab s j).surjective c
    erw [StableFraming.stabilize_append, StableFraming.stabilize_append, lowMap_append]
    rw [h]
  have hρ0 : ∀ x, ρ (0, x) = 1 := fun x => Subtype.ext (by
    change 1 - (0 : ℝ) * (1 - (lam x : ℝ)) = 1
    ring)
  have hρ1 : ∀ x, ρ (1, x) = lam x := fun x => Subtype.ext (by
    change 1 - (1 : ℝ) * (1 - (lam x : ℝ)) = (lam x : ℝ)
    ring)
  refine ⟨Θ, ?_, ?_, ?_, ?_⟩
  · refine StableFraming.ext_toFun fun x p => ?_
    change lowMap htj (B (ρ (0, x), x)) ((Pe.stabilize j).toFun x p) = _
    rw [hρ0]
    exact hpost G _ x (hBG x) p
  · refine StableFraming.ext_toFun fun x p => ?_
    change lowMap htj (B (ρ (1, x), x)) ((Pe.stabilize j).toFun x p) = _
    rw [hρ1]
    exact hpost F _ x (fun p => (hF x p).symm) p
  · exact (hBρ.comp (continuous_fst.prodMk
      ((FiberBundle.continuous_proj E (TangentSpace I : M → Type _)).comp
        (continuous_fst.comp continuous_snd)))).clm_apply
          ((Pe.stabilize j).continuous.comp continuous_snd)
  · intro τ x hx
    have hρx : ρ (τ, x) = 1 := Subtype.ext (by
      change 1 - (τ : ℝ) * (1 - (lam x : ℝ)) = 1
      rw [hZ x hx, Set.Icc.coe_one, sub_self, mul_zero, sub_zero])
    refine ContinuousLinearMap.ext fun p => ?_
    change lowMap htj (B (ρ (τ, x), x)) ((Pe.stabilize j).toFun x p) = (G.stabilize j).toFun x p
    rw [hρx]
    exact hpost G _ x (hBG x) p

theorem StableFraming.stablyHomotopic_insert_post {s' : ℕ} (G : StableFraming I η s')
    (F : StableFraming I η (s + j + 1)) (h : G.StablyHomotopic F) (e : ℕ)
    (C : unitInterval × M →
      (E × (Fin η.rank → ℝ) × (Fin (s + e) → ℝ)) →L[ℝ] E × (Fin η.rank → ℝ) × (Fin (s + e) → ℝ))
    (hC : Continuous C) (hb : ∀ z, Bijective (C z))
    (h0 : ∀ x, C (0, x) = ContinuousLinearMap.id ℝ _) (ht : s + e ≤ s + e + (j + 1))
    (h1 : Continuous fun x => lowMap ht (C (1, x))) :
    (G.stabilize e).StablyHomotopic
      (((StableFraming.stabilize (s := s + (j + 1)) F e).reindex (coordSwap s (j + 1) e)).post
        (fun x => lowMap ht (C (1, x))) h1 (fun _ => bijective_lowMap _ (hb _))) := by
  let F1 := (StableFraming.stabilize (s := s + (j + 1)) F e).reindex (coordSwap s (j + 1) e)
  have h₁ : (G.stabilize e).StablyHomotopic F1 := by
    refine (G.stablyHomotopic_self_stabilize e).symm.trans (h.trans ?_)
    exact (StableFraming.stablyHomotopic_self_stabilize (s := s + (j + 1)) F e).trans
      (StableFraming.stablyHomotopic_reindex _ (coordSwap s (j + 1) e) (by omega))
  have hlc : Continuous fun p : unitInterval × M => lowMap ht (C p) := continuous_lowMap _ hC
  have h₂ := F1.homotopic_post (fun p => lowMap ht (C p)) hlc (fun _ _ => bijective_lowMap _ (hb _))
    (hlc.comp (continuous_const.prodMk continuous_id)) h1
  have e₀ : F1.post (fun x => lowMap ht (C (0, x)))
      (hlc.comp (continuous_const.prodMk continuous_id))
      (fun _ => bijective_lowMap _ (hb _)) = F1 := by
    refine StableFraming.ext_toFun fun x p => ?_
    change lowMap ht (C (0, x)) (F1.toFun x p) = F1.toFun x p
    rw [h0, lowMap_id]
    rfl
  rw [e₀] at h₂
  exact h₁.trans (stablyHomotopic_of_homotopic h₂)

end Generic

section Cylinder

variable {X : Type v} [TopologicalSpace X] {ξ : ProjectionBundle X} {k s j : ℕ}
  {P : CompactManifold.{u} (manifoldModel (k + 1))}
  {W : CompactManifold.{u} (cobordismModel (k + 1))} {φ : C(P, X)} {ψ : C(W, X)}

theorem cylinderFrame_apply {t : ℕ}
    (F : StableFraming (manifoldModel (k + 1)) (ξ.pullback φ) t) (p : P × unitInterval)
    (ζ : (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) (w : Fin ξ.amb → ℝ) (c : Fin t → ℝ) :
    cylinderFrame (η := ξ.pullback φ) F p (ζ, w, c) =
      (((F.toFun p.1 (ζ.1, w, c)).1, tcoordL (dtau p.2 ζ.2)),
        (F.toFun p.1 (ζ.1, w, c)).2.1, (F.toFun p.1 (ζ.1, w, c)).2.2) :=
  rfl

theorem insert_cylinderFrame (G : StableFraming (cobordismModel (k + 1)) (ξ.pullback ψ) (s + j))
    (F : StableFraming (manifoldModel (k + 1)) (ξ.pullback φ) s) (e : ℕ) (y : W)
    (v : (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) (p : P × unitInterval)
    (ζ : (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1))
    (h : ∀ (w : Fin ξ.amb → ℝ) (c : Fin (s + j) → ℝ),
      G.toFun y (v, w, c) = cylinderFrame (η := ξ.pullback φ) (F.stabilize j) p (ζ, w, c))
    (w : Fin ξ.amb → ℝ) (c : Fin (s + e + j) → ℝ) :
    ((G.stabilize e).reindex (coordSwap s j e)).toFun y (v, w, c) =
      cylinderFrame (η := ξ.pullback φ) ((F.stabilize e).stabilize j) p (ζ, w, c) := by
  obtain ⟨X₁, rfl⟩ := (coordSwap s j e).surjective c
  obtain ⟨⟨Y, d⟩, rfl⟩ := (appendStab (s + j) e).surjective X₁
  obtain ⟨⟨q, r⟩, rfl⟩ := (appendStab s j).surjective Y
  have hr := (h w (appendStab s j (q, r))).trans (cylinderFrame_apply _ _ _ _ _)
  erw [StableFraming.stabilize_append] at hr
  erw [StableFraming.reindex_apply, ContinuousLinearEquiv.symm_apply_apply]
  erw [StableFraming.stabilize_append]
  erw [hr]
  dsimp only
  rw [coordSwap_append, coordSwap_append, cylinderFrame_apply]
  erw [StableFraming.stabilize_append, StableFraming.stabilize_append]
  rfl

theorem liftLow_cylinderFrame {t : ℕ}
    (F G : StableFraming (manifoldModel (k + 1)) (ξ.pullback φ) t) (p : P × unitInterval)
    (A : ((Fin (k + 1) → ℝ) × (Fin ξ.rank → ℝ) × (Fin t → ℝ)) →L[ℝ]
      (Fin (k + 1) → ℝ) × (Fin ξ.rank → ℝ) × (Fin t → ℝ))
    (h : ∀ q, A (F.toFun p.1 q) = G.toFun p.1 q) (ht : t ≤ t + j)
    (ζ : (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) (w : Fin ξ.amb → ℝ)
    (c : Fin (t + j) → ℝ) :
    liftLow (F := EuclideanSpace ℝ (Fin 1)) ht A
        (cylinderFrame (η := ξ.pullback φ) (F.stabilize j) p (ζ, w, c)) =
      cylinderFrame (η := ξ.pullback φ) (G.stabilize j) p (ζ, w, c) := by
  obtain ⟨⟨c₀, c₁⟩, rfl⟩ := (appendStab t j).surjective c
  rw [cylinderFrame_apply, cylinderFrame_apply]
  erw [StableFraming.stabilize_append, StableFraming.stabilize_append]
  have h' := h (ζ.1, w, c₀)
  generalize F.toFun p.1 (ζ.1, w, c₀) = y at h' ⊢
  generalize G.toFun p.1 (ζ.1, w, c₀) = z at h' ⊢
  obtain ⟨y₁, y₂, y₃⟩ := y
  obtain ⟨z₁, z₂, z₃⟩ := z
  erw [liftLow_apply, lowMap_append]
  dsimp only
  erw [h']
  rfl

end Cylinder

section Trace

variable {X : Type v} [TopologicalSpace X] {ξ : ProjectionBundle X} {k q m s j : ℕ}
  {V V' : CompactManifold.{u} (manifoldModel (k + 1))} {Bd : CompactManifold.{u} (closedModel k)}
  {T : SurgeryTube V q m} {S : Surgery T V'} {c : SmoothCobordism.RelativeCobordism V V' Bd}

theorem SurgeryTrace.mfderiv_lower (τ : SurgeryTrace T S c) (x : V)
    (h : (show (cylinder V).carrier from (x, 0)) ∈ τ.tube.complement) (v : Fin (k + 1) → ℝ) :
    (show (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from
        mfderiv (manifoldModel (k + 1)) (cobordismModel (k + 1)) c.lower x v) =
      mfderiv (cobordismModel (k + 1)) (cobordismModel (k + 1)) τ.handle.old ⟨_, h⟩
        (show (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from (v, 0)) := by
  have hm : ∀ y : V, (show (cylinder V).carrier from (y, 0)) ∈ τ.tube.complement :=
    fun y => τ.mem_complement y 0 (by norm_num)
  have e₁ : (c.lower : V → c.total) = fun y => τ.handle.old ⟨_, hm y⟩ :=
    funext fun y => τ.lower_eq y (hm y)
  have h₁ := mfderiv_prodSlice (I := manifoldModel (k + 1)) (K := cobordismModel (k + 1))
    (Q := V) (V := V) τ.tube.complement id 0 τ.handle.old hm x contMDiffAt_id
    ((τ.handle.old_isSmoothOpenEmbedding.isLocalDiffeomorph _).contMDiffAt.mdifferentiableAt
      (by simp)) v
  rw [mfderiv_id] at h₁
  rw [e₁]
  exact h₁

theorem SurgeryTrace.mfderiv_upper (τ : SurgeryTrace T S c) (a : T.complement)
    (h : (show (cylinder V).carrier from (a.1, 1)) ∈ τ.tube.complement)
    (hm : ∀ b : T.complement, (show (cylinder V).carrier from (b.1, 1)) ∈ τ.tube.complement)
    (v : Fin (k + 1) → ℝ) :
    (show (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from
        mfderiv (manifoldModel (k + 1)) (cobordismModel (k + 1)) c.upper (S.old a)
          (show Fin (k + 1) → ℝ from
            mfderiv (manifoldModel (k + 1)) (manifoldModel (k + 1)) S.old a v)) =
      mfderiv (cobordismModel (k + 1)) (cobordismModel (k + 1)) τ.handle.old ⟨_, h⟩
        (show (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from (v, 0)) := by
  have e₁ : (c.upper ∘ S.old : T.complement → c.total) = fun b => τ.handle.old ⟨_, hm b⟩ :=
    funext fun b => τ.upper_old b (hm b)
  have h₁ := mfderiv_prodSlice (I := manifoldModel (k + 1)) (K := cobordismModel (k + 1))
    (Q := T.complement) (V := V) τ.tube.complement Subtype.val 1 τ.handle.old hm a
    contMDiff_subtype_val.contMDiffAt
    ((τ.handle.old_isSmoothOpenEmbedding.isLocalDiffeomorph _).contMDiffAt.mdifferentiableAt
      (by simp)) v
  rw [mfderiv_opens_val] at h₁
  have h₂ := mfderiv_comp (I := manifoldModel (k + 1)) (I' := manifoldModel (k + 1))
    (I'' := cobordismModel (k + 1)) a (g := c.upper) (f := S.old)
    (c.upper_isSmoothEmbedding.contMDiff.contMDiffAt.mdifferentiableAt (by simp))
    ((S.old_isSmoothOpenEmbedding.isLocalDiffeomorph a).contMDiffAt.mdifferentiableAt (by simp))
  rw [e₁] at h₂
  exact (DFunLike.congr_fun h₂ v).symm.trans h₁

theorem SurgeryTrace.isBoundaryRestriction_lower (τ : SurgeryTrace T S c) {φ : C(V, X)}
    {ψ : C(c.total, X)} (K : StableFraming (cobordismModel (k + 1)) (ξ.pullback ψ) (s + j))
    (F : StableFraming (manifoldModel (k + 1)) (ξ.pullback φ) s)
    (ν : (x : V) → TangentSpace (cobordismModel (k + 1)) (c.lower x))
    (hm : ∀ x : V, (show (cylinder V).carrier from (x, 0)) ∈ τ.tube.complement)
    (hν : ∀ x, (show (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from ν x) =
      mfderiv (cobordismModel (k + 1)) (cobordismModel (k + 1)) τ.handle.old ⟨_, hm x⟩
        (show (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from (0, unitTau 0)))
    (hK : ∀ (x : V) (ζ : (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) (w : Fin ξ.amb → ℝ)
      (d : Fin (s + j) → ℝ),
      K.toFun (τ.handle.old ⟨_, hm x⟩) (show (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from
        mfderiv (cobordismModel (k + 1)) (cobordismModel (k + 1)) τ.handle.old ⟨_, hm x⟩ ζ, w, d) =
        cylinderFrame (η := ξ.pullback φ) (F.stabilize j) (x, 0) (ζ, w, d)) :
    IsBoundaryRestriction (ψ := ψ) K c.lower ν (F.stabilize (j + 1)) := by
  intro x v w d
  obtain ⟨Y, l, rfl⟩ : ∃ (Y : Fin (s + j) → ℝ) (l : ℝ), d = Fin.snoc (α := fun _ => ℝ) Y l :=
    ⟨Fin.init (α := fun _ => ℝ) d, d (Fin.last _), (Fin.snoc_init_self d).symm⟩
  obtain ⟨⟨c₀, c₁⟩, rfl⟩ := (appendStab s j).surjective Y
  have hinit : (fun i : Fin (s + j) => Fin.snoc (α := fun _ => ℝ) (appendStab s j (c₀, c₁)) l
      i.castSucc) = appendStab s j (c₀, c₁) :=
    funext fun i => Fin.snoc_castSucc (α := fun _ => ℝ) _ _ i
  have hsnoc : Fin.snoc (α := fun _ => ℝ) (appendStab s j (c₀, c₁)) l =
      appendStab s (j + 1) (c₀, Fin.snoc (α := fun _ => ℝ) c₁ l) := by
    simp only [appendStab_eq_finAppend]
    exact (Fin.append_snoc c₀ c₁ l).symm
  dsimp only
  rw [Fin.snoc_last, hinit]
  let D : ((Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) →L[ℝ]
      (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) :=
    mfderiv (cobordismModel (k + 1)) (cobordismModel (k + 1)) τ.handle.old ⟨_, hm x⟩
  have hsum : (show (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from
        mfderiv (manifoldModel (k + 1)) (cobordismModel (k + 1)) c.lower x v + l • ν x) =
      D (v, l • unitTau 0) := by
    have e₂ : ∀ u : Fin (k + 1) → ℝ,
        ((u, l • unitTau 0) : (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) =
        (u, 0) + l • (0, unitTau 0) := fun u =>
      Prod.ext (show u = u + l • (0 : Fin (k + 1) → ℝ) by rw [smul_zero, add_zero])
        (show l • unitTau 0 = 0 + l • unitTau 0 by rw [zero_add])
    have h₁ := τ.mfderiv_lower x (hm x) v
    have h₂ := hν x
    exact (congrArg₂ (fun a b : (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) => a + l • b) h₁
      h₂).trans (((D.map_add _ _).trans
        (congrArg (fun z => D (show Fin (k + 1) → ℝ from v, 0) + z) (D.map_smul l _))).symm.trans
          (congrArg D (e₂ v)).symm)
  have key : K.toFun (c.lower x)
      (show (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from
        mfderiv (manifoldModel (k + 1)) (cobordismModel (k + 1)) c.lower x v + l • ν x, w,
        appendStab s j (c₀, c₁)) =
      cylinderFrame (η := ξ.pullback φ) (F.stabilize j) (x, 0)
        ((v, l • unitTau 0), w, appendStab s j (c₀, c₁)) := by
    rw [hsum]
    refine (K.toFun_congr_point (τ.lower_eq x (hm x)) _).trans ?_
    exact hK x _ _ _
  erw [key]
  rw [cylinderFrame_apply, hsnoc]
  erw [StableFraming.stabilize_append, StableFraming.stabilize_append]
  have ht : tcoordL (dtau 0 (l • unitTau 0)) 0 = l := by
    rw [tcoordL_apply, map_smul, dtau_unitTau, smul_eq_mul, mul_one]
  refine Prod.ext rfl (Prod.ext rfl ?_)
  dsimp only
  rw [ht]
  simp only [appendStab_eq_finAppend]
  exact Fin.append_snoc _ _ _

theorem SurgeryTrace.apply_upper_old (τ : SurgeryTrace T S c) {φ : C(V, X)} {φ' : C(V', X)}
    {ψ : C(c.total, X)} (K : StableFraming (cobordismModel (k + 1)) (ξ.pullback ψ) (s + j))
    (F : StableFraming (manifoldModel (k + 1)) (ξ.pullback φ) s)
    (ν : (x : V') → TangentSpace (cobordismModel (k + 1)) (c.upper x))
    (G : StableFraming (manifoldModel (k + 1)) (ξ.pullback φ') (s + j + 1))
    (hG : IsBoundaryRestriction (ψ := ψ) K c.upper (fun x => -ν x) G) (a : T.complement)
    (hm : ∀ b : T.complement, (show (cylinder V).carrier from (b.1, 1)) ∈ τ.tube.complement)
    (hν : (show (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from ν (S.old a)) =
      (-(1 / 2) : ℝ) • (show (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from
        mfderiv (cobordismModel (k + 1)) (cobordismModel (k + 1)) τ.handle.old ⟨_, hm a⟩
          (show (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from (0, unitTau 1))))
    (hK : ∀ (ζ : (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) (w : Fin ξ.amb → ℝ)
      (d : Fin (s + j) → ℝ),
      K.toFun (τ.handle.old ⟨_, hm a⟩) (show (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from
        mfderiv (cobordismModel (k + 1)) (cobordismModel (k + 1)) τ.handle.old ⟨_, hm a⟩ ζ, w, d) =
        cylinderFrame (η := ξ.pullback φ) (F.stabilize j) (a.1, 1) (ζ, w, d))
    (v : Fin (k + 1) → ℝ) (w : Fin ξ.amb → ℝ) (d : Fin (s + j + 1) → ℝ) :
    (G.outMap (scaleAt (Fin.last (s + j)) 2 two_ne_zero)).toFun (S.old a)
        (show Fin (k + 1) → ℝ from
          mfderiv (manifoldModel (k + 1)) (manifoldModel (k + 1)) S.old a v, w, d) =
      (F.stabilize (j + 1)).toFun a.1 (v, w, d) := by
  obtain ⟨Y, l, rfl⟩ : ∃ (Y : Fin (s + j) → ℝ) (l : ℝ), d = Fin.snoc (α := fun _ => ℝ) Y l :=
    ⟨Fin.init (α := fun _ => ℝ) d, d (Fin.last _), (Fin.snoc_init_self d).symm⟩
  obtain ⟨⟨c₀, c₁⟩, rfl⟩ := (appendStab s j).surjective Y
  have hsnoc : ∀ (z : Fin s → ℝ) (l : ℝ),
      Fin.snoc (α := fun _ => ℝ) (appendStab s j (z, c₁)) l =
        appendStab s (j + 1) (z, Fin.snoc (α := fun _ => ℝ) c₁ l) := fun z l => by
    simp only [appendStab_eq_finAppend]
    exact (Fin.append_snoc z c₁ l).symm
  have h := hG (S.old a) (show Fin (k + 1) → ℝ from
      mfderiv (manifoldModel (k + 1)) (manifoldModel (k + 1)) S.old a v) w
    (Fin.snoc (α := fun _ => ℝ) (appendStab s j (c₀, c₁)) l)
  have hinit : (fun i : Fin (s + j) => Fin.snoc (α := fun _ => ℝ) (appendStab s j (c₀, c₁)) l
      i.castSucc) = appendStab s j (c₀, c₁) :=
    funext fun i => Fin.snoc_castSucc (α := fun _ => ℝ) _ _ i
  dsimp only at h
  rw [Fin.snoc_last, hinit] at h
  let D : ((Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) →L[ℝ]
      (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) :=
    mfderiv (cobordismModel (k + 1)) (cobordismModel (k + 1)) τ.handle.old ⟨_, hm a⟩
  have hsum : (show (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from
        mfderiv (manifoldModel (k + 1)) (cobordismModel (k + 1)) c.upper (S.old a)
          (show Fin (k + 1) → ℝ from
            mfderiv (manifoldModel (k + 1)) (manifoldModel (k + 1)) S.old a v) +
          l • -ν (S.old a)) = D (v, (l / 2) • unitTau 1) := by
    have e₂ : ((v, (l / 2) • unitTau 1) : (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) =
        (v, 0) + (l / 2) • (0, unitTau 1) :=
      Prod.ext (show v = v + (l / 2) • (0 : Fin (k + 1) → ℝ) by rw [smul_zero, add_zero])
        (show (l / 2) • unitTau 1 = 0 + (l / 2) • unitTau 1 by rw [zero_add])
    have h₁ := τ.mfderiv_upper a (hm a) hm v
    have h₂ : l • -(show (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from ν (S.old a)) =
        (l / 2) • D (0, unitTau 1) := by
      refine (congrArg (fun z => l • -z) hν).trans ?_
      change l • -((-(1 / 2) : ℝ) • D (0, unitTau 1)) = _
      rw [neg_smul, neg_neg, smul_smul]
      congr 1
      ring
    rw [e₂]
    exact (congrArg₂ (fun a b : (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) => a + b) h₁ h₂).trans
      ((D.map_add _ _).trans (congrArg (fun z => D (v, 0) + z) (D.map_smul (l / 2) _))).symm
  have key : K.toFun (c.upper (S.old a))
      (show (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from
        mfderiv (manifoldModel (k + 1)) (cobordismModel (k + 1)) c.upper (S.old a)
          (show Fin (k + 1) → ℝ from
            mfderiv (manifoldModel (k + 1)) (manifoldModel (k + 1)) S.old a v) +
          l • -ν (S.old a), w, appendStab s j (c₀, c₁)) =
      cylinderFrame (η := ξ.pullback φ) (F.stabilize j) (a.1, 1)
        ((v, (l / 2) • unitTau 1), w, appendStab s j (c₀, c₁)) := by
    rw [hsum]
    refine (K.toFun_congr_point (τ.upper_old a (hm a)) _).trans ?_
    exact hK _ _ _
  erw [key] at h
  rw [cylinderFrame_apply] at h
  erw [StableFraming.stabilize_append] at h
  have ht : tcoordL (dtau 1 ((l / 2) • unitTau 1)) 0 = l / 2 := by
    rw [tcoordL_apply, map_smul, dtau_unitTau, smul_eq_mul, mul_one]
  dsimp only at h
  rw [ht, hsnoc] at h
  have hscale : ∀ (z : Fin s → ℝ) (l : ℝ),
      scaleAt (Fin.last (s + j)) 2 two_ne_zero
        (appendStab s (j + 1) (z, Fin.snoc (α := fun _ => ℝ) c₁ l)) =
      appendStab s (j + 1) (z, Fin.snoc (α := fun _ => ℝ) c₁ (2 * l)) := by
    intro z l
    rw [← hsnoc, ← hsnoc]
    funext i
    change (if i = Fin.last (s + j) then 2 else 1) *
      Fin.snoc (α := fun _ => ℝ) (appendStab s j (z, c₁)) l i =
      Fin.snoc (α := fun _ => ℝ) (appendStab s j (z, c₁)) (2 * l) i
    induction i using Fin.lastCases with
    | last => rw [ite_eq_left rfl, Fin.snoc_last, Fin.snoc_last]
    | cast i => rw [ite_eq_right (Fin.castSucc_lt_last i).ne, one_mul, Fin.snoc_castSucc,
        Fin.snoc_castSucc]
  rw [hsnoc]
  change ((G.toFun (S.old a) _).1, (G.toFun (S.old a) _).2.1,
    scaleAt (Fin.last (s + j)) 2 two_ne_zero (G.toFun (S.old a) _).2.2) = _
  erw [h]
  erw [StableFraming.stabilize_append]
  dsimp only
  erw [hsnoc, hscale]
  rw [mul_div_cancel₀ l two_ne_zero]
  rfl

end Trace

end Novikov.WallSurgery.Normal
