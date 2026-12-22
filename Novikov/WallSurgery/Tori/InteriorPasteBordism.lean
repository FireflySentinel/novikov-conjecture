module

public import Novikov.WallSurgery.Tori.InteriorSurgery
public import Novikov.WallSurgery.Tori.InteriorPasteTraceFraming
public import Novikov.WallSurgery.Tori.InteriorPasteLower
public import Novikov.WallSurgery.Tori.InteriorPasteUpper

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace Bundle
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Tori

open _root_.Novikov.SmoothCobordism (CompactManifold closedModel cobordismModel SurgeryTube
  Surgery RelativeCobordism)
open _root_.Novikov.WallSurgery.Normal

universe u v

theorem normalBordant_of_interiorSurgery {X : Type v} [TopologicalSpace X]
    {ξ η : ProjectionBundle X} {N q : ℕ} {P P₁ : NormalMap.{u} ξ (N + 1)}
    (S : NormalSurgery P P₁ q) {R : NormalMap.{u} η (N + 1)}
    (ι : C(P.manifold, R.manifold)) (hι : Injective ι)
    (hl : ∀ w ∉ (manifoldModel (N + 1)).boundary P.manifold,
      IsLocalDiffeomorphAt (manifoldModel (N + 1)) (manifoldModel (N + 1)) ∞ ι w)
    (fold : C(X, X)) (map_incl : ∀ w, R.map (ι w) = fold (P.map w)) (e : ℕ)
    (T : TransportData ξ η fold (P.stab + e) R.stab)
    (M : StableFraming (manifoldModel (N + 1)) (ξ.pullback P.map) (P.stab + e))
    (frame : unitInterval × P.manifold → (Fin (N + 1) → ℝ) →L[ℝ] (Fin (N + 1) → ℝ))
    (frame_cont : ContinuousOn frame {p | p.2 ∉ (manifoldModel (N + 1)).boundary P.manifold})
    (frame_zero : ∀ w ∉ (manifoldModel (N + 1)).boundary P.manifold,
      frame (0, w) = ContinuousLinearMap.id ℝ _)
    (det_frame : ∀ t, ∀ w ∉ (manifoldModel (N + 1)).boundary P.manifold, (frame (t, w)).det ≠ 0)
    (framing_incl : ∀ w ∉ (manifoldModel (N + 1)).boundary P.manifold,
      ∀ (v : Fin (N + 1) → ℝ) (b : Fin η.amb → ℝ) (u : Fin R.stab → ℝ),
        (show ((Fin (N + 1) → ℝ) × (Fin η.amb → ℝ) × (Fin R.stab → ℝ)) →L[ℝ]
            (Fin (N + 1) → ℝ) × (Fin η.rank → ℝ) × (Fin R.stab → ℝ) from R.framing.toFun (ι w))
          (mfderiv (manifoldModel (N + 1)) (manifoldModel (N + 1)) ι w v, b, u) =
          T.shiftMap P.map M (fun w => frame (1, w)) w (v, b, u))
    (TR : SurgeryTube R.manifold q S.normalDim) (hTR : ∀ p, TR.toFun p = ι (S.tube.toFun p))
    {V₁ : CompactManifold.{u} (manifoldModel (N + 1))} (sR : Surgery TR V₁) (ψ₁ : C(V₁, X))
    (left : C(P₁.manifold, V₁))
    (left_old : ∀ a : S.tube.complement, ∃ h : ι a.1 ∈ TR.complement,
      left (S.surgery.old a) = sR.old ⟨ι a.1, h⟩)
    (left_new : ∀ z, left (S.surgery.new z) = sR.new z)
    (left_local : ∀ w ∉ (manifoldModel (N + 1)).boundary P₁.manifold,
      IsLocalDiffeomorphAt (manifoldModel (N + 1)) (manifoldModel (N + 1)) ∞ left w)
    (map_old : ∀ a : TR.complement, a.1 ∉ range TR.toFun → ψ₁ (sR.old a) = R.map a.1)
    (map_left : ∀ w, ψ₁ (left w) = fold (P₁.map w))
    (m : ℕ)
    (M₁ : StableFraming (manifoldModel (N + 1)) (ξ.pullback P₁.map) (P.stab + e + m))
    (cut : C(P.manifold, unitInterval))
    (cut_zero : ∀ s v, ‖v‖ ≤ 1 → cut (S.tube.toFun (s, v)) = 0)
    (cut_one : ∀ x ∉ range S.tube.toFun, cut x = 1)
    (frame₁ : P₁.manifold → (Fin (N + 1) → ℝ) →L[ℝ] (Fin (N + 1) → ℝ))
    (frame₁_old : ∀ a : S.tube.complement, a.1 ∉ (manifoldModel (N + 1)).boundary P.manifold →
      frame₁ (S.surgery.old a) = frame (cut a.1, a.1))
    (frame₁_new : ∀ z, frame₁ (S.surgery.new z) = ContinuousLinearMap.id ℝ _)
    (F₁ : StableFraming (manifoldModel (N + 1)) (η.pullback ψ₁) (R.stab + m))
    (framing_old : ∀ a : TR.complement, a.1 ∉ range TR.toFun →
      ∀ (v : Fin (N + 1) → ℝ) (b : Fin η.amb → ℝ) (u : Fin (R.stab + m) → ℝ),
        (show ((Fin (N + 1) → ℝ) × (Fin η.amb → ℝ) × (Fin (R.stab + m) → ℝ)) →L[ℝ]
            (Fin (N + 1) → ℝ) × (Fin η.rank → ℝ) × (Fin (R.stab + m) → ℝ) from F₁.toFun (sR.old a))
          (mfderiv (manifoldModel (N + 1)) (manifoldModel (N + 1)) sR.old a v, b, u) =
        (show ((Fin (N + 1) → ℝ) × (Fin η.amb → ℝ) × (Fin (R.stab + m) → ℝ)) →L[ℝ]
            (Fin (N + 1) → ℝ) × (Fin η.rank → ℝ) × (Fin (R.stab + m) → ℝ) from
          (R.framing.stabilize m).toFun a.1) (v, b, u))
    (framing_left : ∀ w ∉ (manifoldModel (N + 1)).boundary P₁.manifold,
      ∀ (v : Fin (N + 1) → ℝ) (b : Fin η.amb → ℝ) (u : Fin (R.stab + m) → ℝ),
        (show ((Fin (N + 1) → ℝ) × (Fin η.amb → ℝ) × (Fin (R.stab + m) → ℝ)) →L[ℝ]
            (Fin (N + 1) → ℝ) × (Fin η.rank → ℝ) × (Fin (R.stab + m) → ℝ) from F₁.toFun (left w))
          (mfderiv (manifoldModel (N + 1)) (manifoldModel (N + 1)) left w v, b, u) =
          (T.stabilize m).shiftMap P₁.map M₁ frame₁ w (v, b, u))
    (j₀ : ℕ) (K : StableFraming (cobordismModel (N + 1)) (ξ.pullback S.bordism.map)
      (P.stab + e + j₀))
    (K_far : ∀ a : S.trace.tube.complement, a.1.1 ∉ range S.tube.toFun →
      Represents (cobordismModel (N + 1)) (cobordismModel (N + 1)) S.trace.handle.old a
        (show (((Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) × (Fin ξ.amb → ℝ) ×
            (Fin (P.stab + e + j₀) → ℝ)) →L[ℝ]
            ((Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) × (Fin ξ.rank → ℝ) ×
            (Fin (P.stab + e + j₀) → ℝ) from K.toFun (S.trace.handle.old a))
        (cylinderFrame (η := ξ.pullback P.map) (M.stabilize j₀) a.1))
    (lower : ∃ F : StableFraming (manifoldModel (N + 1)) (ξ.pullback P.map) (P.stab + e + j₀ + 1),
      IsBoundaryRestriction (ψ := S.bordism.map) K S.total.lower S.bordism.inward F ∧
        ∃ (n : ℕ) (h₁ : P.stab + e ≤ n) (h₂ : P.stab + e + j₀ + 1 ≤ n),
          StableFraming.HomotopicAlong (M.extendTo n h₁) (F.extendTo n h₂)
            (range S.tube.toFun)ᶜ (fun _ => ContinuousLinearEquiv.refl ℝ (Fin n → ℝ)))
    (upper : ∃ F : StableFraming (manifoldModel (N + 1)) (ξ.pullback P₁.map)
        (P.stab + e + j₀ + 1),
      IsBoundaryRestriction (ψ := S.bordism.map) K S.total.upper
        (fun x => -S.bordism.inward' x) F ∧
        ∃ (n : ℕ) (h₁ : P.stab + e + m ≤ n) (h₂ : P.stab + e + j₀ + 1 ≤ n),
          StableFraming.HomotopicAlong (M₁.extendTo n h₁) (F.extendTo n h₂)
            (S.surgery.old '' {a | a.1 ∉ range S.tube.toFun})
            (halfPath (⟨P.stab + e + j₀, h₂⟩ : Fin n))) :
    NormalBordant R ⟨V₁, ψ₁, R.stab + m, F₁⟩ := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have rangeTR : range TR.toFun = ι '' range S.tube.toFun := by
    rw [← range_comp]
    exact congrArg range (funext hTR)
  have intP : ∀ x ∈ closure (range S.tube.toFun),
      x ∉ (manifoldModel (N + 1)).boundary P.manifold := fun x hx hb =>
    Set.disjoint_left.1 S.disjoint_closure hx hb
  have notInt : ∀ (V : Type u) [TopologicalSpace V] [ChartedSpace (ManifoldHalfSpace (N + 1)) V]
      (x : V), x ∈ (manifoldModel (N + 1)).boundary V ↔
        ¬(manifoldModel (N + 1)).IsInteriorPoint x := fun V _ _ x =>
    (manifoldModel (N + 1)).isBoundaryPoint_iff_not_isInteriorPoint x
  obtain ⟨tp⟩ := nonempty_tracePaste S.trace ι ι.continuous hι hl S.disjoint_closure hTR sR
  obtain ⟨Fr, Fro, -, Frr, Frc, Frb⟩ := exists_traceFrame S.trace tp.good tp.good_cases
    S.disjoint_closure frame frame_cont frame_zero det_frame cut cut_zero
  have mapFar : ∀ a : S.trace.tube.complement, a.1.1 ∉ range S.tube.toFun →
      S.bordism.map (S.trace.handle.old a) = P.map a.1.1 := by
    intro a ha
    obtain ⟨j₁, e₁, h⟩ := S.product_old
    exact (h a fun s v k => (ha ⟨_, k.symm⟩).elim).1
  obtain ⟨ψ, ψg, ψf⟩ := exists_pasteMap tp hι hTR S.bordism.map P.map R.map fold map_incl mapFar
  have rel : ∀ x ∉ (manifoldModel (N + 1)).boundary P.manifold, ∀ (k : ℕ)
      (v : Fin (N + 1) → ℝ) (b : Fin η.amb → ℝ) (u : Fin (R.stab + k) → ℝ),
      (show ((Fin (N + 1) → ℝ) × (Fin η.amb → ℝ) × (Fin (R.stab + k) → ℝ)) →L[ℝ]
          (Fin (N + 1) → ℝ) × (Fin η.rank → ℝ) × (Fin (R.stab + k) → ℝ) from
        (R.framing.stabilize k).toFun (ι x))
        (mfderiv (manifoldModel (N + 1)) (manifoldModel (N + 1)) ι x v, b, u) =
        (T.stabilize k).shiftMap P.map (M.stabilize k) (fun _ => frame (1, x)) x (v, b, u) := by
    intro x hx k v b u
    have idet : Bijective (frame (1, x)) :=
      ((frame (1, x)).toLinearMap.equivOfDetNeZero (det_frame 1 x hx)).bijective
    set G := T.shiftFraming P.map M (fun _ => frame (1, x)) continuous_const (fun _ => idet)
      with hG
    have h := framing_stabilize_transport (fold.comp P.map) R.map R.framing G x (ι x)
      (show (Fin (N + 1) → ℝ) →L[ℝ] (Fin (N + 1) → ℝ) from
        mfderiv (manifoldModel (N + 1)) (manifoldModel (N + 1)) ι x)
      (fun v b u => framing_incl x hx v b u) k v b u
    refine h.trans ?_
    have s := T.stabilize_shiftFraming P.map k M (fun _ => frame (1, x)) continuous_const
      (fun _ => idet)
    exact DFunLike.congr_fun (congrArg (fun F : StableFraming (manifoldModel (N + 1))
      (η.pullback (fold.comp P.map)) (R.stab + k) =>
        (show ((Fin (N + 1) → ℝ) × (Fin η.amb → ℝ) × (Fin (R.stab + k) → ℝ)) →L[ℝ]
          (Fin (N + 1) → ℝ) × (Fin η.rank → ℝ) × (Fin (R.stab + k) → ℝ) from F.toFun x)) s.symm)
      (v, b, u)
  have Fr_far : ∀ a : S.trace.tube.complement, a.1.1 ∉ range S.tube.toFun →
      a.1.1 ∉ (manifoldModel (N + 1)).boundary P.manifold →
      Fr (S.trace.handle.old a) = frame (1, a.1.1) := by
    intro a far _
    rw [Fro, cut_one _ far]
  obtain ⟨G, Gg, Gf⟩ := exists_pasteFraming T tp hι hl S.disjoint_closure hTR S.bordism.map P.map
    R.map mapFar K M K_far R.framing (fun x => frame (1, x)) rel Fr Fr_far Frc Frb ψ ψg ψf
  obtain ⟨e0, n0, he0, he0s, de0i, hn0, -, -, restrict, -⟩ := exists_pasteInward tp
  have mc : ∀ (x : P.manifold) (t₀ : unitInterval),
      (t₀ = 0) → (show (cylinder P.manifold).carrier from (x, t₀)) ∈ S.trace.tube.complement :=
    fun x t₀ h => h ▸ S.trace.mem_complement x 0 (by simp)
  have cl : ∀ x : P.manifold, S.total.lower x = S.trace.handle.old ⟨_, mc x 0 rfl⟩ := fun x =>
    S.trace.lower_eq x (mc x 0 rfl)
  have Fr_low : ∀ x ∉ (manifoldModel (N + 1)).boundary P.manifold,
      Fr (S.total.lower x) = frame (cut x, x) := by
    intro x _
    rw [cl, Fro]
  obtain ⟨FK, hFK, lower'⟩ := lower
  obtain ⟨F_lo, hF_lo, sh_lo⟩ := exists_pasteLower T tp hι hl S.disjoint_closure hTR
    S.bordism.map P.map R.map map_incl S.bordism.map_lower K M S.bordism.inward S.inward_old FK
    hFK lower' R.framing frame frame_cont det_frame cut cut_one rel ψ ψg ψf Fr Fr_low G Gg Gf
    e0 n0 he0 he0s de0i hn0 restrict
  have up_old : ∀ (a : S.tube.complement),
      ∃ h : (show (cylinder P.manifold).carrier from (a.1, 1)) ∈ S.trace.tube.complement,
        S.total.upper (S.surgery.old a) = S.trace.handle.old ⟨_, h⟩ := by
    intro a
    have h : (show (cylinder P.manifold).carrier from (a.1, 1)) ∈ S.trace.tube.complement := by
      rintro ⟨p, hp⟩
      have k : S.trace.tube.toFun (p, SmoothCobordism.halfSpaceOrigin (S.normalDim + 1 + 1)) =
          (a.1, 1) := hp
      rw [S.trace.tube_apply] at k
      exact a.2 ⟨p, (Prod.ext_iff.1 k).1⟩
    exact ⟨h, S.trace.upper_old a h⟩
  have frame_up : ∀ w ∉ (manifoldModel (N + 1)).boundary P₁.manifold,
      frame₁ w = Fr (S.total.upper w) := by
    intro w hw
    have h : w ∈ range S.surgery.old ∪ range S.surgery.new := S.surgery.covers ▸ mem_univ w
    rcases h with ⟨a, rfl⟩ | ⟨⟨x, y⟩, rfl⟩
    · have ha : a.1 ∉ (manifoldModel (N + 1)).boundary P.manifold := fun h =>
        hw ((notInt _ _).2 fun k => (notInt _ _).1 h
          (((manifoldModel (N + 1)).isInteriorPoint_iff_isInteriorPoint_val).1
            (((S.surgery.old_isSmoothOpenEmbedding.isLocalDiffeomorph a).isInteriorPoint_iff
              hn).2 k)))
      obtain ⟨h', e'⟩ := up_old a
      rw [frame₁_old a ha, e', Fro]
    · rw [frame₁_new, S.trace.upper_new, Frr]
  have framing_left' : ∀ w ∉ (manifoldModel (N + 1)).boundary P₁.manifold,
      ∀ (v : Fin (N + 1) → ℝ) (b : Fin η.amb → ℝ) (u : Fin (R.stab + m) → ℝ),
      (show ((Fin (N + 1) → ℝ) × (Fin η.amb → ℝ) × (Fin (R.stab + m) → ℝ)) →L[ℝ]
          (Fin (N + 1) → ℝ) × (Fin η.rank → ℝ) × (Fin (R.stab + m) → ℝ) from F₁.toFun (left w))
        (mfderiv (manifoldModel (N + 1)) (manifoldModel (N + 1)) left w v, b, u) =
      (T.stabilize m).shiftMap P₁.map M₁ (fun _ => Fr (S.total.upper w)) w (v, b, u) := by
    intro w hw v b u
    refine (framing_left w hw v b u).trans ?_
    set p := (T.stabilize m).coefficientMap P₁.map M₁ w
      (v, (T.stabilize m).shift (P₁.map w) b, u) with hp
    change (frame₁ w p.1, (T.stabilize m).rankCast p.2.1, p.2.2) =
      (Fr (S.total.upper w) p.1, (T.stabilize m).rankCast p.2.1, p.2.2)
    rw [frame_up w hw]
  obtain ⟨FK', hFK', upper'⟩ := upper
  obtain ⟨In, hIn, F_up, hF_up, sh_up⟩ := exists_pasteUpper T tp hι hl S.disjoint_closure hTR
    left left_old left_new left_local S.bordism.map ψ ψg R.map ψf P₁.map ψ₁ map_old map_left
    S.bordism.map_upper K S.bordism.inward' S.bordism.isInwardNormal_inward' S.inward'_old FK'
    hFK' M₁ upper' R.framing F₁ framing_old Fr Frc Frb framing_left' G Gg Gf
  have low : ∀ x : P.manifold, tp.total.lower (ι x) = tp.map (S.total.lower x) := by
    intro x
    obtain ⟨h, k⟩ := tp.map_old ⟨_, mc x 0 rfl⟩
    rw [cl, k]
    exact tp.trace.lower_eq (ι x) h
  have mt : ∀ x : R.manifold, (show (cylinder R.manifold).carrier from (x, 0)) ∈
      tp.trace.tube.complement := fun x => tp.trace.mem_complement x 0 (by simp)
  have map_lower : ∀ x, ψ (tp.total.lower x) = R.map x := by
    intro x
    by_cases h : x ∈ range TR.toFun
    · rw [rangeTR] at h
      obtain ⟨y, hy, rfl⟩ := h
      have int := intP y (subset_closure hy)
      have g : S.total.lower y ∈ tp.good := by
        rw [cl]
        exact tp.old_good _ int
      rw [low, ψg _ g, S.bordism.map_lower, map_incl]
    · rw [tp.trace.lower_eq x (mt x)]
      exact ψf ⟨_, mt x⟩ h
  have map_upper : ∀ y, ψ (tp.total.upper y) = ψ₁ y := by
    have left_case : ∀ w : P₁.manifold, S.total.upper w ∈ tp.good →
        ψ (tp.total.upper (left w)) = ψ₁ (left w) := by
      intro w g
      rw [tp.upper_left left left_old left_new, ψg _ g, S.bordism.map_upper, map_left]
    intro y
    have h : y ∈ range sR.old ∪ range sR.new := sR.covers ▸ mem_univ y
    rcases h with ⟨a, rfl⟩ | ⟨z, rfl⟩
    · by_cases ha : a.1 ∈ range TR.toFun
      · rw [rangeTR] at ha
        obtain ⟨x, hx, e'⟩ := ha
        have xc : x ∈ S.tube.complement := by
          rintro ⟨p, hp⟩
          exact a.2 ⟨p, (hTR _).trans ((congrArg ι hp).trans e')⟩
        have el : left (S.surgery.old ⟨x, xc⟩) = sR.old a := by
          obtain ⟨k, l⟩ := left_old ⟨x, xc⟩
          rw [l]
          exact congrArg sR.old (Subtype.ext e')
        rw [← el]
        refine left_case _ ?_
        obtain ⟨h', k'⟩ := up_old ⟨x, xc⟩
        rw [k']
        exact tp.old_good _ (intP x (subset_closure hx))
      · have m₂ : (show (cylinder R.manifold).carrier from (a.1, 1)) ∈
            tp.trace.tube.complement := by
          rintro ⟨p, hp⟩
          have k : tp.trace.tube.toFun (p, SmoothCobordism.halfSpaceOrigin (S.normalDim + 1 + 1)) =
              (a.1, 1) := hp
          rw [tp.trace.tube_apply] at k
          exact a.2 ⟨p, (Prod.ext_iff.1 k).1⟩
        rw [tp.trace.upper_old a m₂, ψf ⟨_, m₂⟩ ha, map_old a ha]
    · rw [← left_new]
      refine left_case _ ?_
      obtain ⟨x, y⟩ := z
      rw [S.trace.upper_new]
      exact tp.rim_good _
  have map_side : ∀ b t, ψ (tp.total.side (b, t)) = R.map (tp.total.boundary₀ b) := by
    intro b t
    have nTR : tp.total.boundary₀ b ∉ range TR.toFun := by
      intro h
      rw [rangeTR] at h
      obtain ⟨y, hy, e'⟩ := h
      have int := intP y (subset_closure hy)
      have bd : tp.total.boundary₀ b ∈ (manifoldModel (N + 1)).boundary R.manifold :=
        tp.total.boundary₀.range_eq ▸ mem_range_self b
      rw [← e'] at bd
      exact int (((hl y int).isBoundaryPoint_iff hn).2 bd)
    have mb : (show (cylinder R.manifold).carrier from (tp.total.boundary₀ b, t)) ∈
        tp.trace.tube.complement := by
      rintro ⟨p, hp⟩
      have k : tp.trace.tube.toFun (p, SmoothCobordism.halfSpaceOrigin (S.normalDim + 1 + 1)) =
          (tp.total.boundary₀ b, t) := hp
      rw [tp.trace.tube_apply] at k
      exact nTR ⟨_, (Prod.ext_iff.1 k).1⟩
    rw [tp.trace.side_eq b t mb]
    exact ψf ⟨_, mb⟩ nTR
  exact ⟨tp.boundary, tp.total, ⟨{
    map := ψ
    map_lower := map_lower
    map_upper := map_upper
    map_side := map_side
    stab := R.stab + j₀
    framing := G
    inward := n0
    isInwardNormal_inward := hn0
    restrict_lower := ⟨F_lo, hF_lo, sh_lo⟩
    inward' := In
    isInwardNormal_inward' := hIn
    restrict_upper := ⟨F_up, hF_up, sh_up⟩ }⟩⟩

end Novikov.WallSurgery.Tori
