module

public import Novikov.WallSurgery.Tori.InteriorPasteSpace
public import Novikov.WallSurgery.Tori.InteriorPasteFrame
public import Novikov.WallSurgery.Tori.InteriorPasteRestriction
public import Novikov.WallSurgery.Realization.FramingHomotopy

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace Bundle
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Tori

open _root_.Novikov.SmoothCobordism (CompactManifold closedModel cobordismModel SurgeryTube
  Surgery RelativeCobordism)
open _root_.Novikov.WallSurgery.Normal

universe u v

theorem exists_pasteLower {X : Type v} [TopologicalSpace X] {ξ η : ProjectionBundle X}
    {fold : C(X, X)} {N q r s t j : ℕ} (A₀ : TransportData ξ η fold s t)
    {V V' W V₁ : CompactManifold.{u} (manifoldModel (N + 1))}
    {B : CompactManifold.{u} (closedModel N)} {T : SurgeryTube V q r} {sS : Surgery T V'}
    {c : RelativeCobordism V V' B} {τ : SurgeryTrace T sS c} {ι : C(V, W)} {TR : SurgeryTube W q r}
    {sR : Surgery TR V₁} (tp : TracePaste τ ι sR) (hι : Injective ι)
    (hl : ∀ w ∉ (manifoldModel (N + 1)).boundary V,
      IsLocalDiffeomorphAt (manifoldModel (N + 1)) (manifoldModel (N + 1)) ∞ ι w)
    (hdis : Disjoint (closure (range T.toFun)) ((manifoldModel (N + 1)).boundary V))
    (hTR : ∀ p, TR.toFun p = ι (T.toFun p)) (F : C(c.total, X)) (Pm : C(V, X)) (Rm : C(W, X))
    (map_incl : ∀ w, Rm (ι w) = fold (Pm w)) (Flow : ∀ x, F (c.lower x) = Pm x)
    (K : StableFraming (cobordismModel (N + 1)) (ξ.pullback F) (s + j))
    (M : StableFraming (manifoldModel (N + 1)) (ξ.pullback Pm) s)
    (inw : (x : V) → TangentSpace (cobordismModel (N + 1)) (c.lower x))
    (hin : ∀ (x : V) (hx : (show (cylinder V).carrier from (x, 0)) ∈ τ.tube.complement),
      (show (Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from inw x) =
        mfderiv (cobordismModel (N + 1)) (cobordismModel (N + 1)) τ.handle.old ⟨_, hx⟩
          (show (Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from (0, unitTau 0)))
    (FK : StableFraming (manifoldModel (N + 1)) (ξ.pullback Pm) (s + j + 1))
    (hFK : IsBoundaryRestriction (ψ := F) K c.lower inw FK)
    (lower : ∃ (n : ℕ) (h₁ : s ≤ n) (h₂ : s + j + 1 ≤ n),
      StableFraming.HomotopicAlong (M.extendTo n h₁) (FK.extendTo n h₂) (range T.toFun)ᶜ
        (fun _ => ContinuousLinearEquiv.refl ℝ (Fin n → ℝ)))
    (Rf : StableFraming (manifoldModel (N + 1)) (η.pullback Rm) t)
    (frame : unitInterval × V → (Fin (N + 1) → ℝ) →L[ℝ] (Fin (N + 1) → ℝ))
    (frame_cont : ContinuousOn frame {p | p.2 ∉ (manifoldModel (N + 1)).boundary V})
    (det_frame : ∀ τ, ∀ w ∉ (manifoldModel (N + 1)).boundary V, (frame (τ, w)).det ≠ 0)
    (cut : C(V, unitInterval)) (cut_one : ∀ x ∉ range T.toFun, cut x = 1)
    (rel : ∀ x ∉ (manifoldModel (N + 1)).boundary V, ∀ (k : ℕ) (v : Fin (N + 1) → ℝ)
      (b : Fin η.amb → ℝ) (u : Fin (t + k) → ℝ),
      (show ((Fin (N + 1) → ℝ) × (Fin η.amb → ℝ) × (Fin (t + k) → ℝ)) →L[ℝ]
          (Fin (N + 1) → ℝ) × (Fin η.rank → ℝ) × (Fin (t + k) → ℝ) from (Rf.stabilize k).toFun (ι x))
        (mfderiv (manifoldModel (N + 1)) (manifoldModel (N + 1)) ι x v, b, u) =
        (A₀.stabilize k).shiftMap Pm (M.stabilize k) (fun _ => frame (1, x)) x (v, b, u))
    (ψ : C(tp.total.total, X)) (ψg : ∀ w ∈ tp.good, ψ (tp.map w) = fold (F w))
    (ψf : ∀ b : tp.trace.tube.complement, b.1.1 ∉ range TR.toFun →
      ψ (tp.trace.handle.old b) = Rm b.1.1)
    (Fr : c.total → (Fin (N + 1) → ℝ) →L[ℝ] (Fin (N + 1) → ℝ))
    (Fr_low : ∀ x ∉ (manifoldModel (N + 1)).boundary V, Fr (c.lower x) = frame (cut x, x))
    (G : StableFraming (cobordismModel (N + 1)) (η.pullback ψ) (t + j))
    (Gg : ∀ w ∈ tp.good, ∀ (ζ : (Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1))
      (b : Fin η.amb → ℝ) (u : Fin (t + j) → ℝ),
      (show (((Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) × (Fin η.amb → ℝ) ×
          (Fin (t + j) → ℝ)) →L[ℝ] ((Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) ×
          (Fin η.rank → ℝ) × (Fin (t + j) → ℝ) from G.toFun (tp.map w))
        (mfderiv (cobordismModel (N + 1)) (cobordismModel (N + 1)) tp.map w ζ, b, u) =
        (A₀.stabilize j).shiftMap F K (fun _ => (Fr w).prodMap (ContinuousLinearMap.id ℝ _)) w
          (ζ, b, u))
    (Gf : ∀ a : tp.trace.tube.complement, a.1.1 ∉ range TR.toFun →
      ∀ (ζ : (Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) (b : Fin η.amb → ℝ)
        (u : Fin (t + j) → ℝ),
      (show (((Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) × (Fin η.amb → ℝ) ×
          (Fin (t + j) → ℝ)) →L[ℝ] ((Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) ×
          (Fin η.rank → ℝ) × (Fin (t + j) → ℝ) from G.toFun (tp.trace.handle.old a))
        (mfderiv (cobordismModel (N + 1)) (cobordismModel (N + 1)) tp.trace.handle.old a ζ,
          b, u) =
        cylinderFrame (η := η.pullback Rm) (Rf.stabilize j) a.1 (ζ, b, u))
    (e0 : W × unitInterval → tp.total.total)
    (n0 : (x : W) → TangentSpace (cobordismModel (N + 1)) (tp.total.lower x))
    (he0 : ∀ a : tp.trace.tube.complement, e0 a.1 = tp.trace.handle.old a)
    (he0s : ∀ a : W × unitInterval, (show (cylinder W).carrier from a) ∈ tp.trace.tube.complement →
      ContMDiffAt (cobordismModel (N + 1)) (cobordismModel (N + 1)) ∞ e0 a)
    (de0i : ∀ a : W × unitInterval, (show (cylinder W).carrier from a) ∈ tp.trace.tube.complement →
      Injective (show ((Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) →L[ℝ]
        (Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from
          mfderiv (cobordismModel (N + 1)) (cobordismModel (N + 1)) e0 a))
    (hn0 : IsInwardNormal (manifoldModel (N + 1)) (cobordismModel (N + 1)) tp.total.lower n0)
    (restrict : ∀ x (v : Fin (N + 1) → ℝ) (a : ℝ),
      (show (Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from
          mfderiv (manifoldModel (N + 1)) (cobordismModel (N + 1)) tp.total.lower x v) +
        a • (show (Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from n0 x) =
      mfderiv (cobordismModel (N + 1)) (cobordismModel (N + 1)) e0 (x, 0)
        (show (Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from (v, a • unitTau 0))) :
    ∃ F' : StableFraming (manifoldModel (N + 1)) (η.pullback Rm) (t + j + 1),
      IsBoundaryRestriction (ψ := ψ) G tp.total.lower n0 F' ∧ Rf.StablyHomotopic F' := by
  classical
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have so := τ.handle.old_isSmoothOpenEmbedding
  have so' := tp.trace.handle.old_isSmoothOpenEmbedding
  have rangeTR : range TR.toFun = ι '' range T.toFun := by
    rw [← range_comp]
    exact congrArg range (funext hTR)
  have intP : ∀ x ∈ closure (range T.toFun), x ∉ (manifoldModel (N + 1)).boundary V :=
    fun x hx hb => Set.disjoint_left.1 hdis hx hb
  have mc : ∀ x : V, (show (cylinder V).carrier from (x, 0)) ∈ τ.tube.complement := fun x =>
    τ.mem_complement x 0 (by simp)
  have mt : ∀ x : W, (show (cylinder W).carrier from (x, 0)) ∈ tp.trace.tube.complement :=
    fun x => tp.trace.mem_complement x 0 (by simp)
  have cl : ∀ x : V, c.lower x = τ.handle.old ⟨_, mc x⟩ := fun x => τ.lower_eq x (mc x)
  have low : ∀ x : V, tp.total.lower (ι x) = tp.map (c.lower x) := by
    intro x
    obtain ⟨h, k⟩ := tp.map_old ⟨_, mc x⟩
    rw [cl, k]
    exact tp.trace.lower_eq (ι x) h
  have good : ∀ x ∉ (manifoldModel (N + 1)).boundary V, c.lower x ∈ tp.good := by
    intro x hx
    rw [cl]
    exact tp.old_good _ hx
  have nTR : ∀ y : W, y ∉ range TR.toFun ∨ ∃ x ∈ range T.toFun, ι x = y := by
    intro y
    by_cases h : y ∈ range TR.toFun
    · rw [rangeTR] at h
      exact Or.inr h
    · exact Or.inl h
  have ψlow : ∀ y : W, ψ (tp.total.lower y) = Rm y := by
    intro y
    rcases nTR y with h | ⟨x, hx, rfl⟩
    · rw [tp.trace.lower_eq y (mt y)]
      exact ψf ⟨_, mt y⟩ h
    · have int := intP x (subset_closure hx)
      rw [low, ψg _ (good x int), Flow, map_incl]
  have lows : ContMDiff (manifoldModel (N + 1)) (cobordismModel (N + 1)) ∞ tp.total.lower := by
    have e : tp.total.lower = fun x => e0 (x, 0) := funext fun x => by
      rw [tp.trace.lower_eq x (mt x)]
      exact (he0 ⟨_, mt x⟩).symm
    rw [e]
    exact fun x => (he0s _ (mt x)).comp x
      (contMDiff_id.prodMk contMDiff_const :
        ContMDiff (manifoldModel (N + 1)) (cobordismModel (N + 1)) ∞
          fun x : W.carrier => (x, (0 : unitInterval))).contMDiffAt
  have dlow : ∀ x (v : Fin (N + 1) → ℝ),
      (show (Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from
          mfderiv (manifoldModel (N + 1)) (cobordismModel (N + 1)) tp.total.lower x v) =
        mfderiv (cobordismModel (N + 1)) (cobordismModel (N + 1)) e0 (x, 0)
          (show (Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from (v, 0)) := by
    intro x v
    have h := restrict x v 0
    rw [zero_smul, add_zero, zero_smul] at h
    exact h
  have dlowi : ∀ x, Injective
      (mfderiv (manifoldModel (N + 1)) (cobordismModel (N + 1)) tp.total.lower x) := by
    intro x v v' h
    have h' := (dlow x v).symm.trans ((show (show (Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)
      from mfderiv (manifoldModel (N + 1)) (cobordismModel (N + 1)) tp.total.lower x v) =
      mfderiv (manifoldModel (N + 1)) (cobordismModel (N + 1)) tp.total.lower x v' from h).trans
        (dlow x v'))
    exact congrArg (fun z : (Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) => z.1)
      (de0i _ (mt x) h')
  obtain ⟨F', hF'⟩ := exists_boundaryRestriction (φ := Rm) G tp.total.lower lows ψlow n0
    hn0.continuous hn0.notMem_range dlowi
  refine ⟨F', hF', ?_⟩
  have oe : ∀ (b : tp.trace.tube.complement) (ζ : (Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)),
      (show (Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from
          mfderiv (cobordismModel (N + 1)) (cobordismModel (N + 1)) tp.trace.handle.old b ζ) =
        mfderiv (cobordismModel (N + 1)) (cobordismModel (N + 1)) e0 b.1 ζ := by
    intro b ζ
    have e : tp.trace.handle.old = e0 ∘ Subtype.val := (funext he0).symm
    have c₁ := mfderiv_comp b ((he0s _ b.2).mdifferentiableAt hn)
      (contMDiff_subtype_val.mdifferentiableAt (n := ∞) hn)
    rw [e]
    exact (DFunLike.congr_fun c₁ ζ).trans (congrArg _ (DFunLike.congr_fun
      (mfderiv_opens_val (I := cobordismModel (N + 1)) tp.trace.tube.complement b) ζ))
  have far : ∀ y ∉ range TR.toFun, ∀ (v : Fin (N + 1) → ℝ) (b : Fin η.amb → ℝ)
      (c₁ : Fin (t + j + 1) → ℝ),
      (show ((Fin (N + 1) → ℝ) × (Fin η.amb → ℝ) × (Fin (t + j + 1) → ℝ)) →L[ℝ]
          (Fin (N + 1) → ℝ) × (Fin η.rank → ℝ) × (Fin (t + j + 1) → ℝ) from F'.toFun y) (v, b, c₁) =
        (show ((Fin (N + 1) → ℝ) × (Fin η.amb → ℝ) × (Fin (t + j + 1) → ℝ)) →L[ℝ]
          (Fin (N + 1) → ℝ) × (Fin η.rank → ℝ) × (Fin (t + j + 1) → ℝ) from
            ((Rf.stabilize j).stabilize 1).toFun y) (v, b, c₁) := by
    intro y hy v b c₁
    set b₀ : tp.trace.tube.complement := ⟨_, mt y⟩ with hb₀
    have le : tp.total.lower y = tp.trace.handle.old b₀ := tp.trace.lower_eq y (mt y)
    have de := (restrict y v (c₁ (Fin.last (t + j)))).trans (oe b₀ _).symm
    have g := Gf b₀ hy (v, c₁ (Fin.last (t + j)) • unitTau 0) b (fun i => c₁ i.castSucc)
    have g' : (show (((Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) × (Fin η.amb → ℝ) ×
          (Fin (t + j) → ℝ)) →L[ℝ] ((Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) ×
          (Fin η.rank → ℝ) × (Fin (t + j) → ℝ) from G.toFun (tp.total.lower y))
        ((show (Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from
            mfderiv (manifoldModel (N + 1)) (cobordismModel (N + 1)) tp.total.lower y v) +
          c₁ (Fin.last (t + j)) • (show (Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from n0 y),
          b, fun i => c₁ i.castSucc) =
        cylinderFrame (η := η.pullback Rm) (Rf.stabilize j) (y, 0)
          ((v, c₁ (Fin.last (t + j)) • unitTau 0), b, fun i => c₁ i.castSucc) := by
      rw [de, le]
      exact g
    have h := hF' y v b c₁
    dsimp only at h
    have dt : tcoordL (dtau 0 (c₁ (Fin.last (t + j)) • unitTau 0)) 0 = c₁ (Fin.last (t + j)) := by
      rw [map_smul, dtau_unitTau, smul_eq_mul, mul_one]
      exact tcoordL_apply _
    refine h.trans ?_
    refine Eq.trans ?_ (stabilize_apply (Rf.stabilize j) 1 y v b c₁).symm
    refine (congrArg (fun z : ((Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) ×
      (Fin η.rank → ℝ) × (Fin (t + j) → ℝ) => (z.1.1, z.2.1,
        Fin.snoc (α := fun _ => ℝ) z.2.2 (z.1.2 0))) g').trans ?_
    refine Prod.ext rfl (Prod.ext rfl ?_)
    change Fin.snoc (α := fun _ => ℝ) (((Rf.stabilize j).toFun y) (v, b, c₁ ∘ Fin.castAdd 1)).2.2
      (tcoordL (dtau 0 (c₁ (Fin.last (t + j)) • unitTau 0)) 0) =
      Fin.append (((Rf.stabilize j).toFun y) (v, b, c₁ ∘ Fin.castAdd 1)).2.2
        (c₁ ∘ Fin.natAdd (t + j))
    rw [dt, Fin.append_right_eq_snoc]
    rfl
  have intR : ∀ x ∉ (manifoldModel (N + 1)).boundary V,
      ∀ (A : (Fin (N + 1) → ℝ) →L[ℝ] (Fin (N + 1) → ℝ)) (hA : A = frame (cut x, x))
        (hb : Bijective A) (v : Fin (N + 1) → ℝ) (b : Fin η.amb → ℝ)
        (c₁ : Fin (t + j + 1) → ℝ),
      (show ((Fin (N + 1) → ℝ) × (Fin η.amb → ℝ) × (Fin (t + j + 1) → ℝ)) →L[ℝ]
          (Fin (N + 1) → ℝ) × (Fin η.rank → ℝ) × (Fin (t + j + 1) → ℝ) from F'.toFun (ι x))
        (mfderiv (manifoldModel (N + 1)) (manifoldModel (N + 1)) ι x v, b, c₁) =
        ((A₀.stabilize j).stabilize 1).shiftMap Pm FK (fun _ => A) x (v, b, c₁) := by
    intro x hx A hA hb v b c₁
    obtain ⟨e0P, he0P, he0Ps, -, -⟩ := exists_traceCollar τ
    set a₀ : τ.tube.complement := ⟨_, mc x⟩ with ha₀
    set b₀ : tp.trace.tube.complement := ⟨_, mt (ι x)⟩ with hb₀
    have oeP : ∀ ζ : (Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1),
        (show (Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from
            mfderiv (cobordismModel (N + 1)) (cobordismModel (N + 1)) τ.handle.old a₀ ζ) =
          mfderiv (cobordismModel (N + 1)) (cobordismModel (N + 1)) e0P (x, 0) ζ := by
      intro ζ
      have e : τ.handle.old = e0P ∘ Subtype.val := (funext he0P).symm
      have c₂ := mfderiv_comp a₀ ((he0Ps _ a₀.2).mdifferentiableAt hn)
        (contMDiff_subtype_val.mdifferentiableAt (n := ∞) hn)
      rw [e]
      exact (DFunLike.congr_fun c₂ ζ).trans (congrArg _ (DFunLike.congr_fun
        (mfderiv_opens_val (I := cobordismModel (N + 1)) τ.tube.complement a₀) ζ))
    have dcl : (show (Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from
          mfderiv (manifoldModel (N + 1)) (cobordismModel (N + 1)) c.lower x v) =
        mfderiv (cobordismModel (N + 1)) (cobordismModel (N + 1)) e0P (x, 0)
          (show (Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from (v, 0)) := by
      have e : c.lower = e0P ∘ fun x : V.carrier => (x, (0 : unitInterval)) := funext fun y => by
        rw [cl y]
        exact (he0P ⟨_, mc y⟩).symm
      have c₂ := mfderiv_comp (I := manifoldModel (N + 1)) (I' := cobordismModel (N + 1))
        (I'' := cobordismModel (N + 1)) x (g := e0P)
        (f := fun x : V.carrier => (x, (0 : unitInterval)))
        ((he0Ps _ (mc x)).mdifferentiableAt hn)
        ((contMDiff_id.prodMk contMDiff_const :
          ContMDiff (manifoldModel (N + 1)) (cobordismModel (N + 1)) ∞
            fun x : V.carrier => (x, (0 : unitInterval))).contMDiffAt.mdifferentiableAt hn)
      rw [e]
      refine (DFunLike.congr_fun c₂ v).trans ?_
      change mfderiv (cobordismModel (N + 1)) (cobordismModel (N + 1)) e0P (x, 0)
        (mfderiv (manifoldModel (N + 1)) (cobordismModel (N + 1))
          (fun x : V.carrier => (x, (0 : unitInterval))) x v) = _
      rw [mfderiv_prod_left]
      rfl
    set cl₁ := c₁ (Fin.last (t + j)) with hcl₁
    set ζ : (Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) :=
      (show (Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from
          mfderiv (manifoldModel (N + 1)) (cobordismModel (N + 1)) c.lower x v) +
        cl₁ • (show (Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from inw x) with hζ
    have dP : (show (Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from
          mfderiv (cobordismModel (N + 1)) (cobordismModel (N + 1)) τ.handle.old a₀
            (show (Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from (v, cl₁ • unitTau 0))) = ζ := by
      have i₁ : (show (Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from inw x) =
          mfderiv (cobordismModel (N + 1)) (cobordismModel (N + 1)) e0P (x, 0)
            (show (Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from (0, unitTau 0)) :=
        (hin x (mc x)).trans (oeP _)
      rw [hζ, dcl, i₁]
      refine (oeP _).trans ?_
      set L : ((Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) →L[ℝ]
        (Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) :=
        mfderiv (cobordismModel (N + 1)) (cobordismModel (N + 1)) e0P (x, 0) with hL
      change L (v, cl₁ • unitTau 0) = L (v, 0) + cl₁ • L (0, unitTau 0)
      rw [← map_smul, ← map_add]
      refine congrArg L (Prod.ext ?_ ?_)
      · change v = v + cl₁ • (0 : Fin (N + 1) → ℝ)
        rw [smul_zero, add_zero]
      · change cl₁ • unitTau 0 = (0 : EuclideanSpace ℝ (Fin 1)) + cl₁ • unitTau 0
        exact (zero_add _).symm
    have dR : (show (Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from
          mfderiv (manifoldModel (N + 1)) (cobordismModel (N + 1)) tp.total.lower (ι x)
            (mfderiv (manifoldModel (N + 1)) (manifoldModel (N + 1)) ι x v)) +
          cl₁ • (show (Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from n0 (ι x)) =
        mfderiv (cobordismModel (N + 1)) (cobordismModel (N + 1)) tp.map (c.lower x) ζ := by
      have m := tp.mfderiv_map hl a₀ hx b₀ rfl
        (show (Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from (v, cl₁ • unitTau 0))
      have pt : ∀ y, y = τ.handle.old a₀ →
          (show (Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from
            mfderiv (cobordismModel (N + 1)) (cobordismModel (N + 1)) tp.map y ζ) =
          mfderiv (cobordismModel (N + 1)) (cobordismModel (N + 1)) tp.map (τ.handle.old a₀) ζ := by
        rintro y rfl
        rfl
      refine Eq.trans ?_ (pt _ (cl x)).symm
      rw [← dP]
      exact ((restrict (ι x) _ cl₁).trans (oe b₀ _).symm).trans m.symm
    have pt : ∀ y, y = tp.map (c.lower x) → ∀ (ξ₀ : (Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1))
        (b : Fin η.amb → ℝ) (u : Fin (t + j) → ℝ),
        (show (((Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) × (Fin η.amb → ℝ) ×
            (Fin (t + j) → ℝ)) →L[ℝ] ((Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) ×
            (Fin η.rank → ℝ) × (Fin (t + j) → ℝ) from G.toFun y) (ξ₀, b, u) =
        (show (((Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) × (Fin η.amb → ℝ) ×
            (Fin (t + j) → ℝ)) →L[ℝ] ((Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) ×
            (Fin η.rank → ℝ) × (Fin (t + j) → ℝ) from G.toFun (tp.map (c.lower x))) (ξ₀, b, u) := by
      rintro y rfl ξ₀ b u
      rfl
    have fr : Fr (c.lower x) = A := (Fr_low x hx).trans hA.symm
    have g := Gg _ (good x hx) ζ b (fun i => c₁ i.castSucc)
    rw [fr] at g
    set AN : ((Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) →L[ℝ]
      (Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) := A.prodMap (ContinuousLinearMap.id ℝ _)
      with hAN
    have bN : Bijective AN := Bijective.prodMap hb bijective_id
    have res := (A₀.stabilize j).isBoundaryRestriction_shiftFraming (φ := Pm) (ψ := F) c.lower
      (fun x => (Flow x).symm) K inw FK hFK (fun _ => AN) continuous_const (fun _ => bN)
      (fun _ => A) continuous_const (fun _ => hb) (fun _ _ => rfl)
    have r := res x v b c₁
    dsimp only at r
    have h := hF' (ι x) (mfderiv (manifoldModel (N + 1)) (manifoldModel (N + 1)) ι x v) b c₁
    dsimp only at h
    have same : (show (((Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) × (Fin η.amb → ℝ) ×
          (Fin (t + j) → ℝ)) →L[ℝ] ((Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) ×
          (Fin η.rank → ℝ) × (Fin (t + j) → ℝ) from G.toFun (tp.total.lower (ι x)))
        ((show (Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from
            mfderiv (manifoldModel (N + 1)) (cobordismModel (N + 1)) tp.total.lower (ι x)
              (mfderiv (manifoldModel (N + 1)) (manifoldModel (N + 1)) ι x v)) +
          cl₁ • (show (Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from n0 (ι x)),
          b, fun i => c₁ i.castSucc) =
        (A₀.stabilize j).shiftMap F K (fun _ => AN) (c.lower x)
          (ζ, b, fun i => c₁ i.castSucc) := by
      rw [dR]
      exact (pt _ (low x) _ _ _).trans g
    exact h.trans ((congrArg (fun z : ((Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) ×
      (Fin η.rank → ℝ) × (Fin (t + j) → ℝ) => (z.1.1, z.2.1,
        Fin.snoc (α := fun _ => ℝ) z.2.2 (z.1.2 0))) same).trans r.symm)
  obtain ⟨n, h₁, h₂, Φ, Φ0, Φ1, Φc, Φrel⟩ := lower
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h₁
  have hjk : j + 1 ≤ k := by omega
  have Mk : M.extendTo (s + k) h₁ = M.stabilize k := (StableFraming.stabilize_eq_extendTo M k).symm
  have Rk : Rf.extendTo (t + k) (Nat.le_add_right _ _) = Rf.stabilize k :=
    (StableFraming.stabilize_eq_extendTo Rf k).symm
  obtain ⟨σ, hσ⟩ : ∃ σ : unitInterval × V.carrier → unitInterval,
      ∀ p, (σ p : ℝ) = 1 - (p.1 : ℝ) * (1 - (cut p.2 : ℝ)) := by
    refine ⟨fun p => ⟨1 - (p.1 : ℝ) * (1 - (cut p.2 : ℝ)), ?_⟩, fun _ => rfl⟩
    have a₀ := p.1.2.1
    have a₁ := p.1.2.2
    have b₀ := (cut p.2).2.1
    have b₁ := (cut p.2).2.2
    exact ⟨sub_nonneg.2 ((mul_le_mul a₁ (by linarith : 1 - (cut p.2 : ℝ) ≤ 1)
      (sub_nonneg.2 b₁) zero_le_one).trans_eq (one_mul 1)),
      sub_le_self _ (mul_nonneg a₀ (sub_nonneg.2 b₁))⟩
  have σc : Continuous σ := by
    have e : σ = fun p => ⟨1 - (p.1 : ℝ) * (1 - (cut p.2 : ℝ)), hσ p ▸ (σ p).2⟩ :=
      funext fun p => Subtype.ext (hσ p)
    rw [e]
    exact Continuous.subtype_mk (continuous_const.sub
      ((continuous_subtype_val.comp continuous_fst).mul (continuous_const.sub
        (continuous_subtype_val.comp (cut.continuous.comp continuous_snd))))) _
  have σ0 : ∀ x, σ (0, x) = 1 := fun x => Subtype.ext (by
    rw [hσ, Set.Icc.coe_zero, zero_mul, sub_zero]
    rfl)
  have σ1 : ∀ x, σ (1, x) = cut x := fun x => Subtype.ext (by
    rw [hσ, Set.Icc.coe_one, one_mul, sub_sub_cancel])
  have σcut : ∀ τ x, cut x = 1 → σ (τ, x) = 1 := fun τ x h => Subtype.ext (by
    rw [hσ, h, Set.Icc.coe_one, sub_self, mul_zero, sub_zero])
  have fb : ∀ τ x, x ∉ (manifoldModel (N + 1)).boundary V → Bijective (frame (τ, x)) :=
    fun τ x hx => ((frame (τ, x)).toLinearMap.equivOfDetNeZero (det_frame τ x hx)).bijective
  set C₁ : Set W.carrier := ι '' closure (range T.toFun) with hC₁
  have C₁c : IsClosed C₁ := (isClosed_closure.isCompact.image ι.continuous).isClosed
  have C₂c : IsClosed (range TR.toFun)ᶜ :=
    TR.isSmoothOpenEmbedding.isOpenEmbedding.isOpen_range.isClosed_compl
  have notC₁ : ∀ y ∉ C₁, y ∉ range TR.toFun := by
    intro y hy h
    rw [rangeTR] at h
    obtain ⟨x, hx, rfl⟩ := h
    exact hy (mem_image_of_mem _ (subset_closure hx))
  obtain ⟨dI, hdI⟩ : ∃ dI : ∀ x ∉ (manifoldModel (N + 1)).boundary V,
      (Fin (N + 1) → ℝ) ≃L[ℝ] (Fin (N + 1) → ℝ), ∀ x hx v,
      dI x hx v = (show Fin (N + 1) → ℝ from
        mfderiv (manifoldModel (N + 1)) (manifoldModel (N + 1)) ι x v) :=
    ⟨fun x hx => (hl x hx).mfderivToContinuousLinearEquiv hn, fun _ _ _ => rfl⟩
  obtain ⟨Sf, hSf⟩ : ∃ Sf : ∀ (τ : unitInterval) (x : V.carrier),
      x ∉ (manifoldModel (N + 1)).boundary V →
      StableFraming (manifoldModel (N + 1)) (η.pullback (fold.comp Pm)) (t + k),
      ∀ τ x hx, (Sf τ x hx).toFun x =
        (A₀.stabilize k).shiftMap Pm (Φ τ) (fun _ => frame (σ (τ, x), x)) x :=
    ⟨fun τ x hx => (A₀.stabilize k).shiftFraming Pm (Φ τ) (fun _ => frame (σ (τ, x), x))
      continuous_const fun _ => fb _ x hx, fun _ _ _ => rfl⟩
  obtain ⟨Gh, G₁h, G₂h⟩ : ∃ Gh : unitInterval → (y : W.carrier) →
      ((Fin (N + 1) → ℝ) × (Fin η.amb → ℝ) × (Fin (t + k) → ℝ)) →L[ℝ]
        (Fin (N + 1) → ℝ) × (Fin η.rank → ℝ) × (Fin (t + k) → ℝ),
      (∀ τ x (hx : x ∈ closure (range T.toFun)) v b u,
        Gh τ (ι x) (dI x (intP x hx) v, b, u) =
          (A₀.stabilize k).shiftMap Pm (Φ τ) (fun _ => frame (σ (τ, x), x)) x (v, b, u)) ∧
      ∀ τ y, y ∉ C₁ → Gh τ y = (Rf.stabilize k).toFun y := by
    refine ⟨fun τ y => if h : y ∈ C₁ then
      (show ((Fin (N + 1) → ℝ) × (Fin η.amb → ℝ) × (Fin (t + k) → ℝ)) →L[ℝ]
          (Fin (N + 1) → ℝ) × (Fin η.rank → ℝ) × (Fin (t + k) → ℝ) from
        (Sf τ h.choose (intP _ h.choose_spec.1)).toFun h.choose).comp
        ((dI h.choose (intP _ h.choose_spec.1)).symm.toContinuousLinearMap.prodMap
          (ContinuousLinearMap.id ℝ _))
      else (Rf.stabilize k).toFun y, fun τ x hx v b u => ?_, fun τ y h => dite_eq_right h⟩
    have h : ι x ∈ C₁ := mem_image_of_mem _ hx
    have e : h.choose = x := hι h.choose_spec.2
    have gen : ∀ x' (hx' : x' ∈ closure (range T.toFun)), x' = x →
        ((show ((Fin (N + 1) → ℝ) × (Fin η.amb → ℝ) × (Fin (t + k) → ℝ)) →L[ℝ]
            (Fin (N + 1) → ℝ) × (Fin η.rank → ℝ) × (Fin (t + k) → ℝ) from
          (Sf τ x' (intP _ hx')).toFun x').comp ((dI x' (intP _ hx')).symm.toContinuousLinearMap.prodMap
            (ContinuousLinearMap.id ℝ _)))
          (dI x (intP x hx) v, b, u) =
        (A₀.stabilize k).shiftMap Pm (Φ τ) (fun _ => frame (σ (τ, x), x)) x (v, b, u) := by
      rintro x' hx' rfl
      have d : (dI x' (intP _ hx')).symm (dI x' (intP x' hx) v) = v :=
        (dI x' (intP _ hx')).symm_apply_apply v
      change (show ((Fin (N + 1) → ℝ) × (Fin η.amb → ℝ) × (Fin (t + k) → ℝ)) →L[ℝ]
          (Fin (N + 1) → ℝ) × (Fin η.rank → ℝ) × (Fin (t + k) → ℝ) from
        (Sf τ x' (intP _ hx')).toFun x') ((dI x' (intP _ hx')).symm
          (dI x' (intP x' hx) v), b, u) = _
      rw [d]
      exact DFunLike.congr_fun (hSf τ x' _) _
    exact (DFunLike.congr_fun (dite_eq_left h) _).trans (gen _ h.choose_spec.1 e)
  have cg : ∀ (F₁ F₂ : StableFraming (manifoldModel (N + 1)) (ξ.pullback Pm) (s + k))
      (fr : V.carrier → (Fin (N + 1) → ℝ) →L[ℝ] (Fin (N + 1) → ℝ)) (x : V.carrier),
      F₁.toFun x = F₂.toFun x → ∀ (v : Fin (N + 1) → ℝ) (b : Fin η.amb → ℝ)
        (u : Fin (t + k) → ℝ),
      (A₀.stabilize k).shiftMap Pm F₁ fr x (v, b, u) =
        (A₀.stabilize k).shiftMap Pm F₂ fr x (v, b, u) := by
    intro F₁ F₂ fr x h v b u
    set p := (A₀.stabilize k).inverse (Pm x) ((A₀.stabilize k).shift (Pm x) b, u) with hp
    exact congrArg (fun L : ((Fin (N + 1) → ℝ) × (Fin ξ.amb → ℝ) × (Fin (s + k) → ℝ)) →L[ℝ]
        (Fin (N + 1) → ℝ) × (Fin ξ.rank → ℝ) × (Fin (s + k) → ℝ) =>
      (fr x (L (v, p.1, p.2)).1, (A₀.stabilize k).rankCast
        ((A₀.stabilize k).regroup (L (v, p.1, p.2)).2).1,
        ((A₀.stabilize k).regroup (L (v, p.1, p.2)).2).2)) h
  have surj : ∀ x (hx : x ∉ (manifoldModel (N + 1)).boundary V) (v : Fin (N + 1) → ℝ),
      v = dI x hx ((dI x hx).symm v) := fun x hx v => ((dI x hx).apply_symm_apply v).symm
  have reld : ∀ x (hx : x ∉ (manifoldModel (N + 1)).boundary V) (v : Fin (N + 1) → ℝ)
      (b : Fin η.amb → ℝ) (u : Fin (t + k) → ℝ),
      (show ((Fin (N + 1) → ℝ) × (Fin η.amb → ℝ) × (Fin (t + k) → ℝ)) →L[ℝ]
          (Fin (N + 1) → ℝ) × (Fin η.rank → ℝ) × (Fin (t + k) → ℝ) from (Rf.stabilize k).toFun (ι x))
        (dI x hx v, b, u) =
        (A₀.stabilize k).shiftMap Pm (M.stabilize k) (fun _ => frame (1, x)) x (v, b, u) := by
    intro x hx v b u
    rw [hdI]
    exact rel x hx k v b u
  have off : ∀ τ y, y ∉ range TR.toFun → ∀ (v : Fin (N + 1) → ℝ) (b : Fin η.amb → ℝ)
      (u : Fin (t + k) → ℝ), Gh τ y (v, b, u) =
      (show ((Fin (N + 1) → ℝ) × (Fin η.amb → ℝ) × (Fin (t + k) → ℝ)) →L[ℝ]
        (Fin (N + 1) → ℝ) × (Fin η.rank → ℝ) × (Fin (t + k) → ℝ) from
          (Rf.stabilize k).toFun y) (v, b, u) := by
    intro τ y hy v b u
    by_cases h : y ∈ C₁
    · obtain ⟨x, hx, rfl⟩ := h
      have nT : x ∉ range T.toFun := fun h => hy (rangeTR ▸ mem_image_of_mem _ h)
      have int := intP x hx
      rw [surj x int v, G₁h τ x hx]
      have e : (Φ τ).toFun x = (M.stabilize k).toFun x := (Φrel τ x nT).trans (by
        rw [Mk]
        rfl)
      rw [cg _ _ _ x e, σcut τ x (cut_one x nT)]
      exact (reld x int _ b u).symm
    · rw [G₂h τ y h]
  have apj : ∀ τ y (v : Fin (N + 1) → ℝ) (w : Fin η.amb → ℝ) (u : Fin (t + k) → ℝ),
      Gh τ y (v, η.proj (Rm y) w, u) = Gh τ y (v, w, u) := by
    intro τ y v w u
    by_cases h : y ∈ C₁
    · obtain ⟨x, hx, rfl⟩ := h
      have int := intP x hx
      rw [surj x int v, G₁h τ x hx, G₁h τ x hx, map_incl]
      have k₁ := (Sf τ x int).apply_proj x ((dI x int).symm v) w u
      rw [hSf] at k₁
      exact k₁
    · rw [G₂h τ y h]
      exact (Rf.stabilize k).apply_proj y v w u
  have bj : ∀ τ y, BijOn (Gh τ y) {p | η.proj (Rm y) p.2.1 = p.2.1} univ := by
    intro τ y
    by_cases h : y ∈ C₁
    · obtain ⟨x, hx, rfl⟩ := h
      have int := intP x hx
      have e : Gh τ (ι x) = (show ((Fin (N + 1) → ℝ) × (Fin η.amb → ℝ) × (Fin (t + k) → ℝ)) →L[ℝ]
          (Fin (N + 1) → ℝ) × (Fin η.rank → ℝ) × (Fin (t + k) → ℝ) from
            (Sf τ x int).toFun x).comp ((dI x int).symm.toContinuousLinearMap.prodMap
              (ContinuousLinearMap.id ℝ _)) := by
        refine ContinuousLinearMap.ext fun p => ?_
        obtain ⟨v, b, u⟩ := p
        refine Eq.trans ?_ (DFunLike.congr_fun (hSf τ x int)
          ((dI x int).symm v, b, u)).symm
        conv_lhs => rw [surj x int v]
        exact G₁h τ x hx _ b u
      rw [e, map_incl]
      exact bijOn_comp_prodMap (L := (dI x int).symm.toContinuousLinearMap) (dI x int).symm.bijective
        (η.proj (fold (Pm x))) ((Sf τ x int).bijOn x)
    · rw [G₂h τ y h]
      exact (Rf.stabilize k).bijOn y
  have cont : Continuous fun p : unitInterval × TangentBundle (manifoldModel (N + 1)) W.carrier ×
      (Fin η.amb → ℝ) × (Fin (t + k) → ℝ) => Gh p.1 p.2.1.proj (p.2.1.2, p.2.2) := by
    have pc : Continuous fun p : unitInterval × TangentBundle (manifoldModel (N + 1)) W.carrier ×
        (Fin η.amb → ℝ) × (Fin (t + k) → ℝ) => p.2.1.proj :=
      (FiberBundle.continuous_proj _ _).comp (continuous_fst.comp continuous_snd)
    refine continuous_of_isClosed_cover (s := (fun p => p.2.1.proj) ⁻¹' C₁)
      (t := (fun p => p.2.1.proj) ⁻¹' (range TR.toFun)ᶜ) (C₁c.preimage pc) (C₂c.preimage pc)
      ?_ ?_ ?_
    · refine eq_univ_of_forall fun p => ?_
      by_cases h : p.2.1.proj ∈ C₁
      · exact Or.inl h
      · exact Or.inr (notC₁ _ h)
    · refine continuousOn_of_local fun p₀ hp₀ => ?_
      obtain ⟨x₀, hx₀, e₀⟩ := hp₀
      replace e₀ : ι x₀ = p₀.2.1.proj := e₀
      have int₀ := intP x₀ hx₀
      set σι := (hl x₀ int₀).localInverse with hσι
      have σm : p₀.2.1.proj ∈ σι.source := e₀ ▸ (hl x₀ int₀).localInverse_mem_source
      have σw : σι p₀.2.1.proj = x₀ := by
        rw [← e₀]
        exact (hl x₀ int₀).localInverse_left_inv (hl x₀ int₀).localInverse_mem_target
      set tm : TangentBundle (manifoldModel (N + 1)) W.carrier →
          TangentBundle (manifoldModel (N + 1)) V.carrier :=
        tangentMapWithin (manifoldModel (N + 1)) (manifoldModel (N + 1)) σι σι.source with htm
      have So : IsOpen ((fun p : unitInterval × TangentBundle (manifoldModel (N + 1)) W.carrier ×
          (Fin η.amb → ℝ) × (Fin (t + k) → ℝ) => p.2.1.proj) ⁻¹' σι.source) :=
        σι.open_source.preimage pc
      have tmc : ContinuousAt (fun p : unitInterval × TangentBundle (manifoldModel (N + 1))
          W.carrier × (Fin η.amb → ℝ) × (Fin (t + k) → ℝ) => tm p.2.1) p₀ := by
        have h := (hl x₀ int₀).contMDiffOn_localInverse.continuousOn_tangentMapWithin (by simp)
          σι.open_source.uniqueMDiffOn
        exact (h.comp (continuous_fst.comp continuous_snd).continuousOn fun p hp => hp
          ).continuousAt (So.mem_nhds σm)
      have xc : ContinuousAt (fun p : unitInterval × TangentBundle (manifoldModel (N + 1))
          W.carrier × (Fin η.amb → ℝ) × (Fin (t + k) → ℝ) => (tm p.2.1).proj) p₀ :=
        ContinuousAt.comp (FiberBundle.continuous_proj _ _).continuousAt tmc
      have xc₀ : (tm p₀.2.1).proj = x₀ := σw
      have qc : ContinuousAt (fun p : unitInterval × TangentBundle (manifoldModel (N + 1))
          W.carrier × (Fin η.amb → ℝ) × (Fin (t + k) → ℝ) =>
          (A₀.stabilize k).inverse (Pm (tm p.2.1).proj)
            ((A₀.stabilize k).shift (Pm (tm p.2.1).proj) p.2.2.1, p.2.2.2)) p₀ := by
        have b : ContinuousAt (fun p : unitInterval × TangentBundle (manifoldModel (N + 1))
            W.carrier × (Fin η.amb → ℝ) × (Fin (t + k) → ℝ) => Pm (tm p.2.1).proj) p₀ :=
          ContinuousAt.comp Pm.continuous.continuousAt xc
        exact ((A₀.stabilize k).inverse.continuous.continuousAt.comp b).clm_apply
          ((((A₀.stabilize k).shift.continuous.continuousAt.comp b).clm_apply
            (continuous_fst.comp (continuous_snd.comp continuous_snd)).continuousAt).prodMk
            (continuous_snd.comp (continuous_snd.comp continuous_snd)).continuousAt)
      set z : unitInterval × TangentBundle (manifoldModel (N + 1)) W.carrier ×
          (Fin η.amb → ℝ) × (Fin (t + k) → ℝ) →
          (Fin (N + 1) → ℝ) × (Fin ξ.rank → ℝ) × (Fin (s + k) → ℝ) := fun p =>
        (Φ p.1).toFun (tm p.2.1).proj ((tm p.2.1).2,
          ((A₀.stabilize k).inverse (Pm (tm p.2.1).proj)
            ((A₀.stabilize k).shift (Pm (tm p.2.1).proj) p.2.2.1, p.2.2.2)).1,
          ((A₀.stabilize k).inverse (Pm (tm p.2.1).proj)
            ((A₀.stabilize k).shift (Pm (tm p.2.1).proj) p.2.2.1, p.2.2.2)).2) with hz
      have zc : ContinuousAt z p₀ := by
        have h : ContinuousAt (fun p : unitInterval × TangentBundle (manifoldModel (N + 1))
            W.carrier × (Fin η.amb → ℝ) × (Fin (t + k) → ℝ) => (p.1, tm p.2.1,
              ((A₀.stabilize k).inverse (Pm (tm p.2.1).proj)
                ((A₀.stabilize k).shift (Pm (tm p.2.1).proj) p.2.2.1, p.2.2.2)).1,
              ((A₀.stabilize k).inverse (Pm (tm p.2.1).proj)
                ((A₀.stabilize k).shift (Pm (tm p.2.1).proj) p.2.2.1, p.2.2.2)).2)) p₀ :=
          continuous_fst.continuousAt.prodMk (tmc.prodMk (qc.fst.prodMk qc.snd))
        exact Φc.continuousAt.comp h
      have frc : ContinuousAt (fun p : unitInterval × TangentBundle (manifoldModel (N + 1))
          W.carrier × (Fin η.amb → ℝ) × (Fin (t + k) → ℝ) =>
          frame (σ (p.1, (tm p.2.1).proj), (tm p.2.1).proj)) p₀ := by
        have o : IsOpen {p : unitInterval × V.carrier |
            p.2 ∉ (manifoldModel (N + 1)).boundary V} :=
          (ModelWithCorners.isClosed_boundary (I := manifoldModel (N + 1)) (M := V.carrier)
            (n := ∞) (by simp)).isOpen_compl.preimage continuous_snd
        have at₀ : ContinuousAt frame (σ (p₀.1, (tm p₀.2.1).proj), (tm p₀.2.1).proj) :=
          frame_cont.continuousAt (o.mem_nhds (show (tm p₀.2.1).proj ∉
            (manifoldModel (N + 1)).boundary V from xc₀.symm ▸ int₀))
        have h : ContinuousAt (fun p : unitInterval × TangentBundle (manifoldModel (N + 1))
            W.carrier × (Fin η.amb → ℝ) × (Fin (t + k) → ℝ) =>
            (σ (p.1, (tm p.2.1).proj), (tm p.2.1).proj)) p₀ :=
          (σc.continuousAt.comp (continuous_fst.continuousAt.prodMk xc)).prodMk xc
        exact ContinuousAt.comp (g := frame) at₀ h
      set E : unitInterval × TangentBundle (manifoldModel (N + 1)) W.carrier ×
          (Fin η.amb → ℝ) × (Fin (t + k) → ℝ) →
          (Fin (N + 1) → ℝ) × (Fin η.rank → ℝ) × (Fin (t + k) → ℝ) := fun p =>
        (frame (σ (p.1, (tm p.2.1).proj), (tm p.2.1).proj) (z p).1,
          (A₀.stabilize k).rankCast ((A₀.stabilize k).regroup (z p).2).1,
          ((A₀.stabilize k).regroup (z p).2).2) with hE
      have Ec : ContinuousAt E p₀ := by
        have rg : ContinuousAt (fun p => (A₀.stabilize k).regroup (z p).2) p₀ :=
          (A₀.stabilize k).regroup.continuous.continuousAt.comp zc.snd
        exact (frc.clm_apply zc.fst).prodMk
          (((A₀.stabilize k).rankCast.continuous.continuousAt.comp rg.fst).prodMk rg.snd)
      refine ⟨E, Ec, ?_⟩
      filter_upwards [So.mem_nhds σm] with p hp hC
      obtain ⟨x, hx, e⟩ := hC
      replace e : ι x = p.2.1.proj := e
      have pr : p.2.1.proj ∈ σι.source := hp
      have int := intP x hx
      have ex : σι p.2.1.proj = x := hι (((hl x₀ int₀).localInverse_right_inv pr).trans e.symm)
      have σd : MDifferentiableAt (manifoldModel (N + 1)) (manifoldModel (N + 1)) σι
          p.2.1.proj := ((hl x₀ int₀).contMDiffOn_localInverse.contMDiffAt
        (σι.open_source.mem_nhds pr)).mdifferentiableAt hn
      have ds : (show Fin (N + 1) → ℝ from
          mfderiv (manifoldModel (N + 1)) (manifoldModel (N + 1)) σι p.2.1.proj p.2.1.2) =
          (dI x int).symm p.2.1.2 := by
        refine (dI x int).injective (Eq.trans ?_ ((dI x int).apply_symm_apply _).symm)
        refine (hdI x int _).trans ?_
        have ιd : MDifferentiableAt (manifoldModel (N + 1)) (manifoldModel (N + 1)) ι
            (σι p.2.1.proj) := by
          rw [ex]
          exact (hl x int).mdifferentiableAt hn
        have c₃ := mfderiv_comp p.2.1.proj ιd σd
        have ev : ι ∘ σι =ᶠ[𝓝 p.2.1.proj] id := by
          filter_upwards [σι.open_source.mem_nhds pr] with z hz
          exact (hl x₀ int₀).localInverse_right_inv hz
        rw [ev.mfderiv_eq, mfderiv_id] at c₃
        have k₃ := DFunLike.congr_fun c₃ p.2.1.2
        have gen : ∀ x', σι p.2.1.proj = x' → ∀ v : Fin (N + 1) → ℝ,
            (show Fin (N + 1) → ℝ from
              mfderiv (manifoldModel (N + 1)) (manifoldModel (N + 1)) ι (σι p.2.1.proj) v) =
            mfderiv (manifoldModel (N + 1)) (manifoldModel (N + 1)) ι x' v := by
          rintro x' rfl v
          rfl
        exact (gen x ex _).symm.trans k₃.symm
      have tm₁ : tm p.2.1 = ⟨x, (dI x int).symm p.2.1.2⟩ := by
        refine (tangentMapWithin_eq_tangentMap (σι.open_source.uniqueMDiffOn _ pr) σd).trans ?_
        exact TotalSpace.ext ex (heq_of_eq ds)
      change Gh p.1 p.2.1.proj (p.2.1.2, p.2.2) = E p
      have gG : Gh p.1 p.2.1.proj (p.2.1.2, p.2.2) =
          (A₀.stabilize k).shiftMap Pm (Φ p.1) (fun _ => frame (σ (p.1, x), x)) x
            ((dI x int).symm p.2.1.2, p.2.2) := by
        have gen : ∀ y, ι x = y → ∀ w : Fin (N + 1) → ℝ,
            Gh p.1 y (w, p.2.2) = Gh p.1 (ι x) (dI x int ((dI x int).symm w), p.2.2) := by
          rintro y rfl w
          exact congrArg (fun z => Gh p.1 (ι x) (z, p.2.2)) (surj x int w)
        exact (gen _ e p.2.1.2).trans
          (G₁h p.1 x hx ((dI x int).symm p.2.1.2) p.2.2.1 p.2.2.2)
      rw [gG]
      simp only [hE, hz]
      rw [tm₁]
      rfl
    · refine ((Rf.stabilize k).continuous.comp ((continuous_fst.comp continuous_snd).prodMk
        (continuous_snd.comp continuous_snd))).continuousOn.congr fun p hp => ?_
      exact off p.1 _ hp p.2.1.2 p.2.2.1 p.2.2.2
  obtain ⟨H, hH⟩ : ∃ H : unitInterval →
      StableFraming (manifoldModel (N + 1)) (η.pullback Rm) (t + k), ∀ τ y, (H τ).toFun y = Gh τ y :=
    ⟨fun τ => {
      toFun := Gh τ
      continuous := cont.comp (continuous_const (y := τ) |>.prodMk continuous_id)
      apply_proj := apj τ
      bijOn := bj τ }, fun _ _ => rfl⟩
  have H0 : H 0 = Rf.extendTo (t + k) (Nat.le_add_right _ _) := by
    rw [Rk]
    refine StableFraming.ext_toFun fun y p => ?_
    obtain ⟨v, b, u⟩ := p
    change Fin (N + 1) → ℝ at v
    change Fin η.amb → ℝ at b
    refine (DFunLike.congr_fun (hH 0 y) _).trans ?_
    by_cases h : y ∈ C₁
    · obtain ⟨x, hx, rfl⟩ := h
      have int := intP x hx
      change Gh 0 (ι x) (v, b, u) = (show ((Fin (N + 1) → ℝ) × (Fin η.amb → ℝ) ×
        (Fin (t + k) → ℝ)) →L[ℝ] (Fin (N + 1) → ℝ) × (Fin η.rank → ℝ) × (Fin (t + k) → ℝ) from
          (Rf.stabilize k).toFun (ι x)) (v, b, u)
      rw [surj x int v, G₁h 0 x hx, σ0, Φ0, Mk]
      exact (reld x int _ b u).symm
    · exact DFunLike.congr_fun (G₂h 0 y h) _
  have hle : t + j + 1 ≤ t + k := by omega
  have H1 : H 1 = F'.extendTo (t + k) hle := by
    refine StableFraming.ext_toFun fun y p => ?_
    obtain ⟨v, b, u⟩ := p
    change Fin (N + 1) → ℝ at v
    change Fin η.amb → ℝ at b
    refine (DFunLike.congr_fun (hH 1 y) _).trans ?_
    by_cases h : y ∈ C₁
    · obtain ⟨x, hx, rfl⟩ := h
      have int := intP x hx
      have hb : Bijective (frame (cut x, x)) := fb _ x int
      set G₁ := ((A₀.stabilize j).stabilize 1).shiftFraming Pm FK (fun _ => frame (cut x, x))
        continuous_const (fun _ => hb) with hG₁
      have hG : ∀ (v : Fin (N + 1) → ℝ) (b : Fin η.amb → ℝ) (u : Fin (t + (j + 1)) → ℝ),
          (show ((Fin (N + 1) → ℝ) × (Fin η.amb → ℝ) × (Fin (t + (j + 1)) → ℝ)) →L[ℝ]
            (Fin (N + 1) → ℝ) × (Fin η.rank → ℝ) × (Fin (t + (j + 1)) → ℝ) from G₁.toFun x)
              (v, b, u) =
          (A₀.stabilize (j + 1)).shiftMap Pm FK (fun _ => frame (cut x, x)) x (v, b, u) :=
        fun v b u => shiftMap_stabilize_succ A₀ Pm j FK (fun _ => frame (cut x, x)) x v b u
      have t₁ := extendTo_transport (η := η.pullback (fold.comp Pm)) (η' := η.pullback Rm)
        (I := manifoldModel (N + 1)) (I' := manifoldModel (N + 1)) G₁ F' hle x (ι x)
        (show (Fin (N + 1) → ℝ) →L[ℝ] (Fin (N + 1) → ℝ) from
          mfderiv (manifoldModel (N + 1)) (manifoldModel (N + 1)) ι x) id id
        (fun v w u => (intR x int (frame (cut x, x)) rfl hb v w u).symm)
        ((dI x int).symm v) b u
      dsimp only [id] at t₁
      change Gh 1 (ι x) (v, b, u) = (show ((Fin (N + 1) → ℝ) × (Fin η.amb → ℝ) ×
        (Fin (t + k) → ℝ)) →L[ℝ] (Fin (N + 1) → ℝ) × (Fin η.rank → ℝ) × (Fin (t + k) → ℝ) from
          (F'.extendTo (t + k) hle).toFun (ι x)) (v, b, u)
      have e₉ : (show Fin (N + 1) → ℝ from
          mfderiv (manifoldModel (N + 1)) (manifoldModel (N + 1)) ι x ((dI x int).symm v)) = v :=
        (hdI x int _).symm.trans ((dI x int).apply_symm_apply v)
      have t₂ := (show _ = _ from t₁).trans (congrArg (fun w : Fin (N + 1) → ℝ =>
        (show ((Fin (N + 1) → ℝ) × (Fin η.amb → ℝ) × (Fin (t + k) → ℝ)) →L[ℝ]
          (Fin (N + 1) → ℝ) × (Fin η.rank → ℝ) × (Fin (t + k) → ℝ) from
            (F'.extendTo (t + k) hle).toFun (ι x)) (w, b, u)) e₉)
      refine Eq.trans ?_ t₂
      conv_lhs => rw [surj x int v]
      rw [G₁h 1 x hx, σ1, Φ1]
      exact shiftMap_extendTo A₀ Pm (j + 1) k hjk FK (frame (cut x, x)) hb x G₁ hG _ b u
    · have hy := notC₁ y h
      have e₃ : (Rf.stabilize j).stabilize 1 = Rf.extendTo (t + j + 1) (by omega) :=
        (StableFraming.stabilize_eq_extendTo (Rf.stabilize j) 1).trans (by
          rw [StableFraming.stabilize_eq_extendTo Rf j]
          exact StableFraming.extendTo_extendTo _ _ _)
      have t₂ := extendTo_transport (η := η.pullback Rm) (η' := η.pullback Rm)
        (I := manifoldModel (N + 1)) (I' := manifoldModel (N + 1)) F'
        ((Rf.stabilize j).stabilize 1) hle y y (ContinuousLinearMap.id ℝ (Fin (N + 1) → ℝ)) id id
        (fun v w u => far y hy v w u) v b u
      rw [e₃, StableFraming.extendTo_extendTo, Rk] at t₂
      exact (DFunLike.congr_fun (G₂h 1 y h) _).trans (show _ = _ from t₂).symm
  refine (StableFraming.stablyHomotopic_iff Rf F').2 ⟨t + k, Nat.le_add_right _ _, hle, H, H0, H1,
    ?_⟩
  refine cont.congr fun p => ?_
  exact (DFunLike.congr_fun (hH p.1 _) _).symm

end Novikov.WallSurgery.Tori
