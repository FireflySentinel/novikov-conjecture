module

public import Novikov.WallSurgery.Tori.InteriorPasteNormal
public import Novikov.WallSurgery.Tori.InteriorPasteFraming
public import Novikov.WallSurgery.Tori.InteriorPasteBordism

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace Bundle
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Tori

open _root_.Novikov.SmoothCobordism (CompactManifold SurgeryTube Surgery cobordismModel)
open _root_.Novikov.WallSurgery.Normal (NormalMap ProjectionBundle StableFraming NormalSurgery
  InteriorStep NormalBordant halfPath)

universe v

theorem homotopicAlong_halfPath_extendTo {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {η : ProjectionBundle M} {s : ℕ}
    {F G : StableFraming I η s} {Z : Set M} {i : Fin s}
    (h : F.HomotopicAlong G Z (halfPath i)) (N : ℕ) (hN : s ≤ N) :
    (F.extendTo N hN).HomotopicAlong (G.extendTo N hN) Z (halfPath (i.castLE hN)) := by
  obtain ⟨Φ, h0, h1, hc, hz⟩ := h
  refine ⟨fun τ => (Φ τ).extendTo N hN, by dsimp only; rw [h0], by dsimp only; rw [h1], ?_,
    fun τ x hx => ?_⟩
  · have hy : Continuous fun p : unitInterval × TangentBundle I M × (Fin η.amb → ℝ) × (Fin N → ℝ) =>
        (Φ p.1).toFun p.2.1.proj (p.2.1.2, p.2.2.1, p.2.2.2 ∘ Fin.castLE hN) :=
      hc.comp (continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk
        ((continuous_fst.comp (continuous_snd.comp continuous_snd)).prodMk
          (continuous_pi fun i => (continuous_apply _).comp
            (continuous_snd.comp (continuous_snd.comp continuous_snd))))))
    have e : (fun p : unitInterval × TangentBundle I M × (Fin η.amb → ℝ) × (Fin N → ℝ) =>
        ((Φ p.1).extendTo N hN).toFun p.2.1.proj (p.2.1.2, p.2.2)) = fun p =>
        (((Φ p.1).toFun p.2.1.proj (p.2.1.2, p.2.2.1, p.2.2.2 ∘ Fin.castLE hN)).1,
          ((Φ p.1).toFun p.2.1.proj (p.2.1.2, p.2.2.1, p.2.2.2 ∘ Fin.castLE hN)).2.1,
          fun i : Fin N => if hi : (i : ℕ) < s then
            ((Φ p.1).toFun p.2.1.proj (p.2.1.2, p.2.2.1, p.2.2.2 ∘ Fin.castLE hN)).2.2 ⟨i, hi⟩
          else p.2.2.2 i) := funext fun p => Normal.StableFraming.extendTo_apply _ _ _ _ _ _
    rw [e]
    refine (continuous_fst.comp hy).prodMk ((continuous_fst.comp (continuous_snd.comp hy)).prodMk
      (continuous_pi fun i => ?_))
    by_cases hi : (i : ℕ) < s
    · simp only [dite_eq_left hi]
      exact (continuous_apply _).comp (continuous_snd.comp (continuous_snd.comp hy))
    · simp only [dite_eq_right hi]
      exact (continuous_apply i).comp (continuous_snd.comp (continuous_snd.comp continuous_snd))
  · refine ContinuousLinearMap.ext fun p => ?_
    obtain ⟨v, w, c⟩ := p
    change ((Φ τ).extendTo N hN).toFun x (v, w, c) =
      (((F.extendTo N hN).toFun x (v, w, c)).1, ((F.extendTo N hN).toFun x (v, w, c)).2.1,
        halfPath (i.castLE hN) τ ((F.extendTo N hN).toFun x (v, w, c)).2.2)
    rw [Normal.StableFraming.extendTo_apply, Normal.StableFraming.extendTo_apply, hz τ x hx]
    refine Prod.ext rfl (Prod.ext rfl (funext fun j => ?_))
    change (if hj : (j : ℕ) < s then
        halfPath i τ (F.toFun x (v, w, c ∘ Fin.castLE hN)).2.2 ⟨j, hj⟩ else c j) =
      (if j = i.castLE hN then 1 - (τ : ℝ) / 2 else 1) *
        (if hj : (j : ℕ) < s then (F.toFun x (v, w, c ∘ Fin.castLE hN)).2.2 ⟨j, hj⟩ else c j)
    by_cases hj : (j : ℕ) < s
    · have e : j = i.castLE hN ↔ (⟨j, hj⟩ : Fin s) = i := by
        rw [Fin.ext_iff, Fin.ext_iff]
        rfl
      simp only [dite_eq_left hj, Normal.halfPath_apply, e]
    · have e : j ≠ i.castLE hN := fun h => hj (by
        rw [h]
        exact i.isLt)
      rw [dite_eq_right hj, dite_eq_right hj, ite_eq_right e, one_mul]

theorem exists_pastingData {X : Type v} [TopologicalSpace X] {ξ : ProjectionBundle X}
    {M N q : ℕ} (h : M = N + 1) (P P₁ : NormalMap.{0} ξ M)
    (S : NormalSurgery (h ▸ P : NormalMap.{0} ξ (N + 1)) (h ▸ P₁ : NormalMap.{0} ξ (N + 1)) q)
    (e : ℕ) (Mid : StableFraming (manifoldModel M) (ξ.pullback P.map) (P.stab + e))
    (H : (P.framing.stabilize e).Homotopic Mid) :
    ∃ (r : ℕ) (tube : SurgeryTube P.manifold q r) (s : Surgery tube P₁.manifold),
      Disjoint (closure (range tube.toFun)) ((manifoldModel M).boundary P.manifold) ∧
      (∀ a : tube.complement, a.1 ∉ range tube.toFun → P₁.map (s.old a) = P.map a.1) ∧
      ∃ (m : ℕ) (M₁ : StableFraming (manifoldModel M) (ξ.pullback P₁.map) (P.stab + e + m))
        (e' : ℕ) (he : P₁.stab + e' = P.stab + e + m),
        (P₁.framing.stabilize e').Homotopic (M₁.extendTo (P₁.stab + e') he.ge) ∧
        (∀ a : tube.complement, a.1 ∉ range tube.toFun →
          ∀ (v : Fin M → ℝ) (w : Fin ξ.amb → ℝ) (c : Fin (P.stab + e + m) → ℝ),
            (show ((Fin M → ℝ) × (Fin ξ.amb → ℝ) × (Fin (P.stab + e + m) → ℝ)) →L[ℝ]
                (Fin M → ℝ) × (Fin ξ.rank → ℝ) × (Fin (P.stab + e + m) → ℝ) from
              M₁.toFun (s.old a))
              (mfderiv (manifoldModel M) (manifoldModel M) s.old a v, w, c) =
            (show ((Fin M → ℝ) × (Fin ξ.amb → ℝ) × (Fin (P.stab + e + m) → ℝ)) →L[ℝ]
                (Fin M → ℝ) × (Fin ξ.rank → ℝ) × (Fin (P.stab + e + m) → ℝ) from
              (Mid.stabilize m).toFun a.1) (v, w, c)) ∧
        ∀ {η : ProjectionBundle X} (R : NormalMap.{0} η M) (ι : C(P.manifold, R.manifold))
          (_ : Injective ι)
          (_ : ∀ w ∉ (manifoldModel M).boundary P.manifold,
            IsLocalDiffeomorphAt (manifoldModel M) (manifoldModel M) ∞ ι w)
          (fold : C(X, X)) (_ : ∀ w, R.map (ι w) = fold (P.map w))
          (T : TransportData ξ η fold (P.stab + e) R.stab)
          (frame : unitInterval × P.manifold → (Fin M → ℝ) →L[ℝ] (Fin M → ℝ))
          (_ : ContinuousOn frame {p | p.2 ∉ (manifoldModel M).boundary P.manifold})
          (_ : ∀ w ∉ (manifoldModel M).boundary P.manifold,
            frame (0, w) = ContinuousLinearMap.id ℝ _)
          (_ : ∀ t, ∀ w ∉ (manifoldModel M).boundary P.manifold, (frame (t, w)).det ≠ 0)
          (_ : ∀ w ∉ (manifoldModel M).boundary P.manifold,
            ∀ (v : Fin M → ℝ) (b : Fin η.amb → ℝ) (u : Fin R.stab → ℝ),
              (show ((Fin M → ℝ) × (Fin η.amb → ℝ) × (Fin R.stab → ℝ)) →L[ℝ]
                  (Fin M → ℝ) × (Fin η.rank → ℝ) × (Fin R.stab → ℝ) from R.framing.toFun (ι w))
                (mfderiv (manifoldModel M) (manifoldModel M) ι w v, b, u) =
                T.shiftMap P.map Mid (fun w => frame (1, w)) w (v, b, u))
          (TR : SurgeryTube R.manifold q r) (_ : ∀ p, TR.toFun p = ι (tube.toFun p))
          {V₁ : CompactManifold.{0} (manifoldModel M)} (sR : Surgery TR V₁) (ψ₁ : C(V₁, X))
          (left : C(P₁.manifold, V₁))
          (_ : ∀ a : tube.complement, ∃ h : ι a.1 ∈ TR.complement,
            left (s.old a) = sR.old ⟨ι a.1, h⟩)
          (_ : ∀ z, left (s.new z) = sR.new z)
          (_ : ∀ w ∉ (manifoldModel M).boundary P₁.manifold,
            IsLocalDiffeomorphAt (manifoldModel M) (manifoldModel M) ∞ left w)
          (_ : ∀ a : TR.complement, a.1 ∉ range TR.toFun → ψ₁ (sR.old a) = R.map a.1)
          (_ : ∀ w, ψ₁ (left w) = fold (P₁.map w))
          (cut : C(P.manifold, unitInterval))
          (_ : ∀ z v, ‖v‖ ≤ 1 → cut (tube.toFun (z, v)) = 0)
          (_ : ∀ x ∉ range tube.toFun, cut x = 1)
          (frame₁ : P₁.manifold → (Fin M → ℝ) →L[ℝ] (Fin M → ℝ))
          (_ : ∀ a : tube.complement, a.1 ∉ (manifoldModel M).boundary P.manifold →
            frame₁ (s.old a) = frame (cut a.1, a.1))
          (_ : ∀ z, frame₁ (s.new z) = ContinuousLinearMap.id ℝ _)
          (F₁ : StableFraming (manifoldModel M) (η.pullback ψ₁) (R.stab + m))
          (_ : ∀ a : TR.complement, a.1 ∉ range TR.toFun →
            ∀ (v : Fin M → ℝ) (b : Fin η.amb → ℝ) (u : Fin (R.stab + m) → ℝ),
              (show ((Fin M → ℝ) × (Fin η.amb → ℝ) × (Fin (R.stab + m) → ℝ)) →L[ℝ]
                  (Fin M → ℝ) × (Fin η.rank → ℝ) × (Fin (R.stab + m) → ℝ) from
                F₁.toFun (sR.old a))
                (mfderiv (manifoldModel M) (manifoldModel M) sR.old a v, b, u) =
              (show ((Fin M → ℝ) × (Fin η.amb → ℝ) × (Fin (R.stab + m) → ℝ)) →L[ℝ]
                  (Fin M → ℝ) × (Fin η.rank → ℝ) × (Fin (R.stab + m) → ℝ) from
                (R.framing.stabilize m).toFun a.1) (v, b, u))
          (_ : ∀ w ∉ (manifoldModel M).boundary P₁.manifold,
            ∀ (v : Fin M → ℝ) (b : Fin η.amb → ℝ) (u : Fin (R.stab + m) → ℝ),
              (show ((Fin M → ℝ) × (Fin η.amb → ℝ) × (Fin (R.stab + m) → ℝ)) →L[ℝ]
                  (Fin M → ℝ) × (Fin η.rank → ℝ) × (Fin (R.stab + m) → ℝ) from F₁.toFun (left w))
                (mfderiv (manifoldModel M) (manifoldModel M) left w v, b, u) =
                (T.stabilize m).shiftMap P₁.map M₁ frame₁ w (v, b, u)),
          NormalBordant (h ▸ R : NormalMap.{0} η (N + 1))
            (h ▸ (⟨V₁, ψ₁, R.stab + m, F₁⟩ : NormalMap.{0} η M) : NormalMap.{0} η (N + 1)) := by
  subst h
  change NormalSurgery P P₁ q at S
  obtain ⟨j₀, hj, hprod⟩ := S.product_old
  obtain ⟨m, hm, M₁, K, hst, hfar, hK, lower, F, hF, n, h₁, h₂, hF'⟩ :=
    S.exists_extendedFraming j₀ hj hprod S.inward_old S.inward'_old e Mid H
  obtain ⟨j, l, hjl, hh⟩ := hst
  have hn₀ : P₁.stab + (e + j) = P.stab + e + (m + l) := by omega
  set M₁' := M₁.extendTo (P.stab + e + (m + l)) (by omega) with hM₁'
  have homo : (P₁.framing.stabilize (e + j)).Homotopic
      (M₁'.extendTo (P₁.stab + (e + j)) hn₀.ge) := by
    have hh' := hh
    rw [Normal.StableFraming.cast_stabilize _ j _ hjl (by omega),
      Normal.StableFraming.stabilize_eq_extendTo] at hh'
    have h₃ := hh'.extendTo (N := P₁.stab + (e + j)) (by omega)
    rw [Normal.StableFraming.extendTo_extendTo, Normal.StableFraming.extendTo_extendTo] at h₃
    rw [Normal.StableFraming.stabilize_eq_extendTo, hM₁',
      Normal.StableFraming.extendTo_extendTo]
    rw [Normal.StableFraming.stabilize_eq_extendTo,
      Normal.StableFraming.extendTo_extendTo] at h₃
    exact h₃
  have far' : ∀ a : S.tube.complement, a.1 ∉ range S.tube.toFun →
      ∀ (v : Fin (N + 1) → ℝ) (w : Fin ξ.amb → ℝ) (c : Fin (P.stab + e + (m + l)) → ℝ),
        (show ((Fin (N + 1) → ℝ) × (Fin ξ.amb → ℝ) × (Fin (P.stab + e + (m + l)) → ℝ)) →L[ℝ]
            (Fin (N + 1) → ℝ) × (Fin ξ.rank → ℝ) × (Fin (P.stab + e + (m + l)) → ℝ) from
          M₁'.toFun (S.surgery.old a))
          (mfderiv (manifoldModel (N + 1)) (manifoldModel (N + 1)) S.surgery.old a v, w, c) =
        (show ((Fin (N + 1) → ℝ) × (Fin ξ.amb → ℝ) × (Fin (P.stab + e + (m + l)) → ℝ)) →L[ℝ]
            (Fin (N + 1) → ℝ) × (Fin ξ.rank → ℝ) × (Fin (P.stab + e + (m + l)) → ℝ) from
          (Mid.stabilize (m + l)).toFun a.1) (v, w, c) := by
    intro a ha v w c
    have le : P.stab + e + m ≤ P.stab + e + (m + l) := by omega
    have e₁ : Mid.stabilize (m + l) = (Mid.stabilize m).extendTo (P.stab + e + (m + l)) le := by
      rw [Normal.StableFraming.stabilize_eq_extendTo, Normal.StableFraming.stabilize_eq_extendTo,
        Normal.StableFraming.extendTo_extendTo]
    rw [e₁]
    have h₄ := Normal.StableFraming.extendTo_apply M₁ le (S.surgery.old a)
      (mfderiv (manifoldModel (N + 1)) (manifoldModel (N + 1)) S.surgery.old a v) w c
    have h₅ := Normal.StableFraming.extendTo_apply (Mid.stabilize m) le a.1 v w c
    refine h₄.trans (Eq.trans ?_ h₅.symm)
    exact congrArg (fun z : (Fin (N + 1) → ℝ) × (Fin ξ.rank → ℝ) × (Fin (P.stab + e + m) → ℝ) =>
      (z.1, z.2.1, fun i : Fin (P.stab + e + (m + l)) =>
        if hi : (i : ℕ) < P.stab + e + m then z.2.2 ⟨i, hi⟩ else c i)) (hfar a ha v w _)
  refine ⟨S.normalDim, S.tube, S.surgery, S.disjoint_closure, S.map_old, m + l, M₁', e + j, hn₀,
    homo, far', ?_⟩
  · intro η R ι hι hl fold map_incl T frame frame_cont frame_zero det_frame framing_incl TR hTR
      V₁ sR ψ₁ left left_old left_new left_local map_old map_left cut cut_zero cut_one frame₁
      frame₁_old frame₁_new F₁ framing_old framing_left
    have upper : ∃ F : StableFraming (manifoldModel (N + 1)) (ξ.pullback P₁.map)
          (P.stab + e + j₀ + 1),
        Normal.IsBoundaryRestriction (ψ := S.bordism.map) K S.total.upper
          (fun x => -S.bordism.inward' x) F ∧
          ∃ (n : ℕ) (h₁ : P.stab + e + (m + l) ≤ n) (h₂ : P.stab + e + j₀ + 1 ≤ n),
            Normal.StableFraming.HomotopicAlong (M₁'.extendTo n h₁) (F.extendTo n h₂)
              (S.surgery.old '' {a | a.1 ∉ range S.tube.toFun})
              (halfPath (⟨P.stab + e + j₀, h₂⟩ : Fin n)) := by
      refine ⟨F, hF, n + l, by omega, by omega, ?_⟩
      have h₃ := homotopicAlong_halfPath_extendTo hF' (n + l) (by omega)
      rw [Normal.StableFraming.extendTo_extendTo, Normal.StableFraming.extendTo_extendTo] at h₃
      rw [hM₁', Normal.StableFraming.extendTo_extendTo]
      exact h₃
    exact normalBordant_of_interiorSurgery S ι hι hl fold map_incl e T Mid frame frame_cont
      frame_zero det_frame framing_incl TR hTR sR ψ₁ left left_old left_new left_local map_old
      map_left (m + l) M₁'
      cut cut_zero cut_one frame₁ frame₁_old frame₁_new F₁ framing_old framing_left j₀ K hK lower
      upper

theorem cast_symm_cast_normalMap {X : Type v} [TopologicalSpace X] {ξ : ProjectionBundle X}
    {M N : ℕ} (h : M = N + 1) (P : NormalMap.{0} ξ (N + 1)) :
    (h ▸ (h.symm ▸ P : NormalMap.{0} ξ M) : NormalMap.{0} ξ (N + 1)) = P := by
  subst h
  rfl

variable {k n : ℕ} {y' : StructureRep k n} {ξ ξ' η : ProjectionBundle (Target (k + 1) n)}
  {P : NormalMap.{0} ξ (k + 1 + n)} {P' : NormalMap.{0} ξ' (k + 1 + n)}
  {R : NormalMap.{0} η (k + 1 + n)}

theorem NormalPasting.exists_of_interiorStep_left (G : NormalPasting P P' R y') {N : ℕ}
    (h : k + 1 + n = N + 1) {P₁ : NormalMap.{0} ξ (N + 1)}
    (S : InteriorStep (h ▸ P : NormalMap.{0} ξ (N + 1)) P₁) :
    ∃ (R₁ : NormalMap.{0} η (k + 1 + n))
      (G₁ : NormalPasting (h.symm ▸ P₁ : NormalMap.{0} ξ (k + 1 + n)) P' R₁ y'),
      NormalBordant (h ▸ R : NormalMap.{0} η (N + 1)) (h ▸ R₁ : NormalMap.{0} η (N + 1)) ∧
        G₁.orient = G.orient ∧ G₁.orient' = G.orient' ∧ G₁.orientR = G.orientR := by
  obtain ⟨q, ⟨S⟩⟩ := S
  rw [← cast_symm_cast_normalMap h P₁] at S
  set Q : NormalMap.{0} ξ (k + 1 + n) := h.symm ▸ P₁ with hQ
  obtain ⟨r, tube, s, hd, map_old, m, M₁, e', he, H₁, far, finish⟩ :=
    exists_pastingData h P Q S G.left.framingIso.extra G.left.framingIso.middle
      G.left.framingIso.homotopic
  obtain ⟨PS⟩ := G.nonempty_surgered tube s
  obtain ⟨ψ₁, F₁, frame₁, G₁, ho, ho', hr, far_map, map_left, frame_old, frame_new,
      far_formula, left_formula⟩ :=
    G.exists_interiorData tube hd Q s PS map_old m M₁ e' he H₁ far
  refine ⟨⟨PS.total, ψ₁, R.stab + m, F₁⟩, G₁, ?_, ho, ho', hr⟩
  exact finish R G.left.incl G.injective_left G.left.isLocalDiffeomorphAt_incl G.left.fold
    G.left.map_incl G.left.transport G.left.frame G.left.continuousOn_frame G.left.frame_zero
    G.left.det_frame G.left.framing_incl_transport PS.tube PS.tube_apply PS.surgery ψ₁ PS.left
    (fun a => ⟨PS.mem_left a, PS.left_old a⟩) PS.left_new PS.isLocalDiffeomorphAt_left far_map
    map_left (tubeCutoff tube)
    (fun z v hv => tubeCutoff_zero tube z v (hv.trans one_le_two)) (tubeCutoff_one tube) frame₁
    frame_old frame_new F₁ far_formula left_formula

theorem NormalPasting.exists_of_interiorStep_right (G : NormalPasting P P' R y') {N : ℕ}
    (h : k + 1 + n = N + 1) {P'₁ : NormalMap.{0} ξ' (N + 1)}
    (S : InteriorStep (h ▸ P' : NormalMap.{0} ξ' (N + 1)) P'₁) :
    ∃ (R₁ : NormalMap.{0} η (k + 1 + n))
      (G₁ : NormalPasting P (h.symm ▸ P'₁ : NormalMap.{0} ξ' (k + 1 + n)) R₁ y'),
      NormalBordant (h ▸ R : NormalMap.{0} η (N + 1)) (h ▸ R₁ : NormalMap.{0} η (N + 1)) ∧
        G₁.orient = G.orient ∧ G₁.orient' = G.orient' ∧ G₁.orientR = G.orientR := by
  obtain ⟨R₁, G₁, hb, ho, ho', hR⟩ := G.symm.exists_of_interiorStep_left h S
  exact ⟨R₁, G₁.symm, hb, ho', ho, hR⟩

end Novikov.WallSurgery.Tori
