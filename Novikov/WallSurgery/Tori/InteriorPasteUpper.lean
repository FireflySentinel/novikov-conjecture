module

public import Novikov.WallSurgery.Tori.InteriorPasteSpace
public import Novikov.WallSurgery.Tori.InteriorPasteFrame
public import Novikov.WallSurgery.Tori.InteriorPasteRestriction
public import Novikov.WallSurgery.Tori.InteriorPasteInward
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

theorem outMap_halfPath_extendTo {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [FiniteDimensional ℝ E] {η : ProjectionBundle M} {s : ℕ}
    (F : StableFraming I η s) (i : Fin s) (τ : unitInterval) (n : ℕ) (h : s ≤ n) :
    (F.outMap (halfPath i τ)).extendTo n h = (F.extendTo n h).outMap (halfPath (i.castLE h) τ) := by
  refine StableFraming.ext_toFun fun x p => ?_
  obtain ⟨v, w, c⟩ := p
  refine (StableFraming.extendTo_apply (F.outMap (halfPath i τ)) h x v w c).trans ?_
  change _ = (((F.extendTo n h).toFun x (v, w, c)).1, ((F.extendTo n h).toFun x (v, w, c)).2.1,
    halfPath (i.castLE h) τ ((F.extendTo n h).toFun x (v, w, c)).2.2)
  rw [show (F.extendTo n h).toFun x (v, w, c) = _ from StableFraming.extendTo_apply F h x v w c]
  refine Prod.ext rfl (Prod.ext rfl (funext fun l => ?_))
  dsimp only
  rw [halfPath_apply]
  by_cases hl : (l : ℕ) < s
  · rw [dite_eq_left hl, dite_eq_left hl]
    change halfPath i τ (F.toFun x (v, w, c ∘ Fin.castLE h)).2.2 ⟨l, hl⟩ = _
    rw [halfPath_apply]
    have e : ((⟨l, hl⟩ : Fin s) = i) ↔ l = i.castLE h := by
      rw [Fin.ext_iff, Fin.ext_iff, Fin.val_castLE]
    simp only [e]
  · rw [dite_eq_right hl, dite_eq_right hl]
    have e : l ≠ i.castLE h := fun e => hl (e ▸ i.2)
    rw [ite_eq_right e, one_mul]

theorem outMap_toFun_apply {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] {η : ProjectionBundle M} {s : ℕ}
    (F : StableFraming I η s) (A : (Fin s → ℝ) ≃L[ℝ] (Fin s → ℝ)) (x : M)
    (v : TangentSpace I x) (w : Fin η.amb → ℝ) (c : Fin s → ℝ) :
    (F.outMap A).toFun x (v, w, c) =
      ((F.toFun x (v, w, c)).1, (F.toFun x (v, w, c)).2.1, A (F.toFun x (v, w, c)).2.2) :=
  rfl

theorem boundaryRestriction_eq {X : Type v} [TopologicalSpace X] {η : ProjectionBundle X}
    {k t : ℕ} {M₁ M₂ : CompactManifold.{u} (manifoldModel (k + 1))}
    {N₁ N₂ : CompactManifold.{u} (cobordismModel (k + 1))} {φ₁ : C(M₁, X)} {ψ₁ : C(N₁, X)}
    {φ₂ : C(M₂, X)} {ψ₂ : C(N₂, X)}
    (G₁ : StableFraming (cobordismModel (k + 1)) (η.pullback ψ₁) t)
    (G₂ : StableFraming (cobordismModel (k + 1)) (η.pullback ψ₂) t) (f₁ : M₁ → N₁)
    (ν₁ : (x : M₁) → TangentSpace (cobordismModel (k + 1)) (f₁ x))
    (F₁ : StableFraming (manifoldModel (k + 1)) (η.pullback φ₁) (t + 1))
    (h₁ : IsBoundaryRestriction G₁ f₁ ν₁ F₁) (f₂ : M₂ → N₂)
    (ν₂ : (x : M₂) → TangentSpace (cobordismModel (k + 1)) (f₂ x))
    (F₂ : StableFraming (manifoldModel (k + 1)) (η.pullback φ₂) (t + 1))
    (h₂ : IsBoundaryRestriction G₂ f₂ ν₂ F₂) (x₁ : M₁) (x₂ : M₂) (v₁ v₂ : Fin (k + 1) → ℝ)
    (H : ∀ (cl : ℝ) (b : Fin η.amb → ℝ) (u : Fin t → ℝ),
      (show (((Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) × (Fin η.amb → ℝ) ×
          (Fin t → ℝ)) →L[ℝ] ((Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) ×
          (Fin η.rank → ℝ) × (Fin t → ℝ) from G₁.toFun (f₁ x₁))
        ((show (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from
            mfderiv (manifoldModel (k + 1)) (cobordismModel (k + 1)) f₁ x₁ v₁) +
          cl • (show (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from ν₁ x₁), b, u) =
      (show (((Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) × (Fin η.amb → ℝ) ×
          (Fin t → ℝ)) →L[ℝ] ((Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) ×
          (Fin η.rank → ℝ) × (Fin t → ℝ) from G₂.toFun (f₂ x₂))
        ((show (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from
            mfderiv (manifoldModel (k + 1)) (cobordismModel (k + 1)) f₂ x₂ v₂) +
          cl • (show (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from ν₂ x₂), b, u))
    (b : Fin η.amb → ℝ) (c : Fin (t + 1) → ℝ) :
    (show ((Fin (k + 1) → ℝ) × (Fin η.amb → ℝ) × (Fin (t + 1) → ℝ)) →L[ℝ]
        (Fin (k + 1) → ℝ) × (Fin η.rank → ℝ) × (Fin (t + 1) → ℝ) from F₁.toFun x₁) (v₁, b, c) =
      (show ((Fin (k + 1) → ℝ) × (Fin η.amb → ℝ) × (Fin (t + 1) → ℝ)) →L[ℝ]
        (Fin (k + 1) → ℝ) × (Fin η.rank → ℝ) × (Fin (t + 1) → ℝ) from F₂.toFun x₂) (v₂, b, c) :=
  (h₁ x₁ v₁ b c).trans ((congrArg (fun z : ((Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) ×
    (Fin η.rank → ℝ) × (Fin t → ℝ) => (z.1.1, z.2.1,
      Fin.snoc (α := fun _ => ℝ) z.2.2 (z.1.2 0)))
    (H (c (Fin.last t)) b fun i => c i.castSucc)).trans (h₂ x₂ v₂ b c).symm)

theorem pasteUpper_far {X : Type v} [TopologicalSpace X] {η : ProjectionBundle X} {N q r t j : ℕ}
    {V V' W V₁ : CompactManifold.{u} (manifoldModel (N + 1))}
    {B : CompactManifold.{u} (closedModel N)} {T : SurgeryTube V q r} {sS : Surgery T V'}
    {c : RelativeCobordism V V' B} {τ : SurgeryTrace T sS c} {ι : V → W} {TR : SurgeryTube W q r}
    {sR : Surgery TR V₁} (tp : TracePaste τ ι sR) (ψ : C(tp.total.total, X)) {Rm : C(W, X)}
    {ψ₁ : C(V₁, X)}
    (Rf : StableFraming (manifoldModel (N + 1)) (η.pullback Rm) t)
    (G : StableFraming (cobordismModel (N + 1)) (η.pullback ψ) (t + j))
    (Gf : ∀ a : tp.trace.tube.complement, a.1.1 ∉ range TR.toFun →
      ∀ (ζ : (Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) (b : Fin η.amb → ℝ)
        (u : Fin (t + j) → ℝ),
      (show (((Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) × (Fin η.amb → ℝ) ×
          (Fin (t + j) → ℝ)) →L[ℝ] ((Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) ×
          (Fin η.rank → ℝ) × (Fin (t + j) → ℝ) from G.toFun (tp.trace.handle.old a))
        (mfderiv (cobordismModel (N + 1)) (cobordismModel (N + 1)) tp.trace.handle.old a ζ,
          b, u) =
        cylinderFrame (η := η.pullback Rm)
          (Rf.stabilize j) a.1 (ζ, b, u))
    (e0 : W × unitInterval → tp.total.total)
    (he0 : ∀ a : tp.trace.tube.complement, e0 a.1 = tp.trace.handle.old a)
    (he0s : ∀ a : W × unitInterval, (show (cylinder W).carrier from a) ∈ tp.trace.tube.complement →
      ContMDiffAt (cobordismModel (N + 1)) (cobordismModel (N + 1)) ∞ e0 a)
    (In : V₁ → (Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1))
    (F' : StableFraming (manifoldModel (N + 1)) (η.pullback ψ₁) (t + j + 1))
    (hF' : IsBoundaryRestriction (ψ := ψ) G tp.total.upper (fun y => -In y) F')
    (b₀ : TR.complement) (hbb : b₀.1 ∉ range TR.toFun)
    (nv : In (sR.old b₀) = (-(1 / 2) : ℝ) •
      (show (Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from
        mfderiv (cobordismModel (N + 1)) (cobordismModel (N + 1)) e0 (b₀.1, 1)
          (show (Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from (0, unitTau 1))))
    (v : Fin (N + 1) → ℝ) (b : Fin η.amb → ℝ) (c₁ : Fin (t + j + 1) → ℝ) :
    (show ((Fin (N + 1) → ℝ) × (Fin η.amb → ℝ) × (Fin (t + j + 1) → ℝ)) →L[ℝ]
        (Fin (N + 1) → ℝ) × (Fin η.rank → ℝ) × (Fin (t + j + 1) → ℝ) from
          (((Rf.stabilize j).stabilize 1).outMap
            (halfPath (⟨t + j, Nat.lt_succ_self _⟩ : Fin (t + j + 1)) 1)).toFun b₀.1)
      (v, b, c₁) =
    (show ((Fin (N + 1) → ℝ) × (Fin η.amb → ℝ) × (Fin (t + j + 1) → ℝ)) →L[ℝ]
        (Fin (N + 1) → ℝ) × (Fin η.rank → ℝ) × (Fin (t + j + 1) → ℝ) from
          F'.toFun (sR.old b₀))
      (mfderiv (manifoldModel (N + 1)) (manifoldModel (N + 1)) sR.old b₀ v, b, c₁) := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have so := sR.old_isSmoothOpenEmbedding.isLocalDiffeomorph
  have udiff : ∀ y : V₁.carrier, MDifferentiableAt (manifoldModel (N + 1))
      (cobordismModel (N + 1)) tp.total.upper y := fun y =>
    tp.total.upper_isSmoothEmbedding.isImmersion.contMDiff.mdifferentiableAt hn
  have m₂ : ∀ a : TR.complement,
      (show (cylinder W).carrier from (a.1, 1)) ∈ tp.trace.tube.complement := by
    rintro a ⟨p, hp⟩
    have k : tp.trace.tube.toFun (p, SmoothCobordism.halfSpaceOrigin (r + 1 + 1)) =
        (a.1, 1) := hp
    rw [tp.trace.tube_apply] at k
    exact a.2 ⟨p, (Prod.ext_iff.1 k).1⟩
  have h := hF' (sR.old b₀) (mfderiv (manifoldModel (N + 1)) (manifoldModel (N + 1))
    sR.old b₀ v) b c₁
  dsimp only at h
  set cl := c₁ (Fin.last (t + j)) with hcl
  set b₁ : tp.trace.tube.complement := ⟨_, m₂ b₀⟩ with hb₁
  have ue : tp.total.upper (sR.old b₀) = tp.trace.handle.old b₁ :=
    tp.trace.upper_old b₀ (m₂ b₀)
  have oe : ∀ ζ : (Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1),
      (show (Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from
        mfderiv (cobordismModel (N + 1)) (cobordismModel (N + 1)) tp.trace.handle.old b₁ ζ) =
      mfderiv (cobordismModel (N + 1)) (cobordismModel (N + 1)) e0 (b₀.1, 1) ζ := by
    intro ζ
    have e : tp.trace.handle.old = e0 ∘ Subtype.val := (funext he0).symm
    have c₂ := mfderiv_comp b₁ ((he0s _ b₁.2).mdifferentiableAt hn)
      (contMDiff_subtype_val.mdifferentiableAt (n := ∞) hn)
    rw [e]
    exact (DFunLike.congr_fun c₂ ζ).trans (congrArg _ (DFunLike.congr_fun
      (mfderiv_opens_val (I := cobordismModel (N + 1)) tp.trace.tube.complement b₁) ζ))
  set ζ : (Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) := (v, (cl / 2) • unitTau 1) with hζ
  have dR : (show (Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from
        mfderiv (manifoldModel (N + 1)) (cobordismModel (N + 1)) tp.total.upper (sR.old b₀)
          (mfderiv (manifoldModel (N + 1)) (manifoldModel (N + 1)) sR.old b₀ v)) +
        cl • -(show (Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from In (sR.old b₀)) =
      mfderiv (cobordismModel (N + 1)) (cobordismModel (N + 1)) tp.trace.handle.old b₁ ζ := by
    have dUv := (show (show (Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from
        mfderiv (manifoldModel (N + 1)) (cobordismModel (N + 1)) tp.total.upper (sR.old b₀)
          (mfderiv (manifoldModel (N + 1)) (manifoldModel (N + 1)) sR.old b₀ v)) =
        mfderiv (cobordismModel (N + 1)) (cobordismModel (N + 1)) e0 (b₀.1, 1)
          (show (Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from (v, 0)) by
      have e : tp.total.upper ∘ sR.old =
          (e0 ∘ fun x : W.carrier => (x, (1 : unitInterval))) ∘ Subtype.val :=
        funext fun a => by
          change tp.total.upper (sR.old a) = e0 (a.1, 1)
          rw [tp.trace.upper_old a (m₂ a)]
          exact (he0 ⟨_, m₂ a⟩).symm
      have d₁ : MDifferentiableAt (manifoldModel (N + 1)) (cobordismModel (N + 1))
          (fun x : W.carrier => (x, (1 : unitInterval))) b₀.1 :=
        (contMDiff_id.prodMk contMDiff_const :
          ContMDiff (manifoldModel (N + 1)) (cobordismModel (N + 1)) ∞
            fun x : W.carrier => (x, (1 : unitInterval))).contMDiffAt.mdifferentiableAt hn
      have d₂ := (he0s _ (m₂ b₀)).mdifferentiableAt hn
      have k₁ := mfderiv_comp b₀ (udiff (sR.old b₀)) ((so b₀).mdifferentiableAt hn)
      have k₂ := mfderiv_comp (I := manifoldModel (N + 1)) (I' := cobordismModel (N + 1))
        (I'' := cobordismModel (N + 1)) b₀.1 (g := e0)
        (f := fun x : W.carrier => (x, (1 : unitInterval))) d₂ d₁
      have k₃ := mfderiv_comp b₀ (d₂.comp b₀.1 d₁)
        (contMDiff_subtype_val.mdifferentiableAt (I := manifoldModel (N + 1))
          (I' := manifoldModel (N + 1)) (n := ∞) hn)
      rw [e] at k₁
      have k := DFunLike.congr_fun (k₁.symm.trans k₃) v
      refine k.trans ?_
      have l := DFunLike.congr_fun (mfderiv_opens_val (I := manifoldModel (N + 1))
        TR.complement b₀) v
      refine (congrArg _ l).trans ?_
      refine (DFunLike.congr_fun k₂ _).trans ?_
      change mfderiv (cobordismModel (N + 1)) (cobordismModel (N + 1)) e0 (b₀.1, 1)
        (mfderiv (manifoldModel (N + 1)) (cobordismModel (N + 1))
          (fun x : W.carrier => (x, (1 : unitInterval))) b₀.1 _) = _
      rw [mfderiv_prod_left]
      rfl)
    refine Eq.trans ?_ (oe ζ).symm
    set L : ((Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) →L[ℝ]
      (Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) :=
      mfderiv (cobordismModel (N + 1)) (cobordismModel (N + 1)) e0 (b₀.1, 1) with hL
    have z₁ : cl • -((-(1 / 2) : ℝ) • L (0, unitTau 1)) =
        L ((cl / 2) • (0, unitTau 1)) := by
      rw [map_smul, neg_smul, neg_neg, smul_smul]
      exact congrArg (· • L (0, unitTau 1)) (by ring)
    rw [dUv, nv]
    refine (congrArg (fun z => (show (Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from
      L (show Fin (N + 1) → ℝ from v, 0)) + z) z₁).trans ?_
    refine (map_add L _ _).symm.trans (congrArg L (Prod.ext ?_ ?_))
    · change v + (cl / 2) • (0 : Fin (N + 1) → ℝ) = v
      rw [smul_zero, add_zero]
    · change (0 : EuclideanSpace ℝ (Fin 1)) + (cl / 2) • unitTau 1 = (cl / 2) • unitTau 1
      exact zero_add _
  have pt : ∀ y, y = tp.trace.handle.old b₁ →
      ∀ (ξ₀ : (Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1))
      (b : Fin η.amb → ℝ) (u : Fin (t + j) → ℝ),
      (show (((Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) × (Fin η.amb → ℝ) ×
          (Fin (t + j) → ℝ)) →L[ℝ] ((Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) ×
          (Fin η.rank → ℝ) × (Fin (t + j) → ℝ) from G.toFun y) (ξ₀, b, u) =
      (show (((Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) × (Fin η.amb → ℝ) ×
          (Fin (t + j) → ℝ)) →L[ℝ] ((Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) ×
          (Fin η.rank → ℝ) × (Fin (t + j) → ℝ) from G.toFun (tp.trace.handle.old b₁))
        (ξ₀, b, u) := by
    rintro y rfl ξ₀ b u
    rfl
  have gg := Gf b₁ hbb ζ b (fun i => c₁ i.castSucc)
  have same : (show (((Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) × (Fin η.amb → ℝ) ×
        (Fin (t + j) → ℝ)) →L[ℝ] ((Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) ×
        (Fin η.rank → ℝ) × (Fin (t + j) → ℝ) from G.toFun (tp.total.upper (sR.old b₀)))
      ((show (Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from
          mfderiv (manifoldModel (N + 1)) (cobordismModel (N + 1)) tp.total.upper (sR.old b₀)
            (mfderiv (manifoldModel (N + 1)) (manifoldModel (N + 1)) sR.old b₀ v)) +
        cl • -(show (Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from In (sR.old b₀)),
        b, fun i => c₁ i.castSucc) =
      cylinderFrame (η := η.pullback Rm)
        (Rf.stabilize j) (b₀.1, 1) (ζ, b, fun i => c₁ i.castSucc) := by
    rw [dR]
    exact (pt _ ue _ _ _).trans gg
  have dt : tcoordL (dtau 1 ((cl / 2) • unitTau 1)) 0 = cl / 2 := by
    rw [map_smul, dtau_unitTau, smul_eq_mul, mul_one]
    exact tcoordL_apply _
  refine Eq.trans ?_ (h.trans (congrArg (fun z : ((Fin (N + 1) → ℝ) ×
    EuclideanSpace ℝ (Fin 1)) × (Fin η.rank → ℝ) × (Fin (t + j) → ℝ) => (z.1.1, z.2.1,
      Fin.snoc (α := fun _ => ℝ) z.2.2 (z.1.2 0))) same)).symm
  set Z := (show ((Fin (N + 1) → ℝ) × (Fin η.amb → ℝ) × (Fin (t + j) → ℝ)) →L[ℝ]
    (Fin (N + 1) → ℝ) × (Fin η.rank → ℝ) × (Fin (t + j) → ℝ) from
      (Rf.stabilize j).toFun b₀.1) (v, b, fun i => c₁ i.castSucc) with hZ
  change _ = (Z.1, Z.2.1, Fin.snoc (α := fun _ => ℝ) Z.2.2
    (tcoordL (dtau 1 ((cl / 2) • unitTau 1)) 0))
  rw [dt]
  have st := stabilize_apply (Rf.stabilize j) 1 b₀.1 v b c₁
  refine (outMap_toFun_apply ((Rf.stabilize j).stabilize 1) _ b₀.1 v b c₁).trans ?_
  refine (congrArg (fun y : (Fin (N + 1) → ℝ) × (Fin η.rank → ℝ) × (Fin (t + j + 1) → ℝ) =>
    (y.1, y.2.1, halfPath (⟨t + j, Nat.lt_succ_self _⟩ : Fin (t + j + 1)) 1 y.2.2)) st).trans ?_
  refine Prod.ext rfl (Prod.ext rfl ?_)
  rw [Fin.append_right_eq_snoc]
  change halfPath (⟨t + j, Nat.lt_succ_self _⟩ : Fin (t + j + 1)) 1
    (Fin.snoc (α := fun _ => ℝ) Z.2.2 cl) = Fin.snoc (α := fun _ => ℝ) Z.2.2 (cl / 2)
  funext l
  rw [halfPath_apply, Set.Icc.coe_one]
  induction l using Fin.lastCases with
  | last =>
    rw [ite_eq_left (show Fin.last (t + j) = (⟨t + j, Nat.lt_succ_self _⟩ : Fin (t + j + 1))
      from rfl), Fin.snoc_last, Fin.snoc_last]
    ring
  | cast l =>
    have ne : l.castSucc ≠ (⟨t + j, Nat.lt_succ_self _⟩ : Fin (t + j + 1)) := fun e =>
      l.2.ne (Fin.val_eq_of_eq e)
    rw [ite_eq_right ne, one_mul, Fin.snoc_castSucc, Fin.snoc_castSucc]

theorem pasteUpper_left {X : Type v} [TopologicalSpace X] {ξ η : ProjectionBundle X}
    {fold : C(X, X)} {N q r s t j : ℕ} (A₀ : TransportData ξ η fold s t)
    {V V' W V₁ : CompactManifold.{u} (manifoldModel (N + 1))}
    {B : CompactManifold.{u} (closedModel N)} {T : SurgeryTube V q r} {sS : Surgery T V'}
    {c : RelativeCobordism V V' B} {τ : SurgeryTrace T sS c} {ι : V → W} {TR : SurgeryTube W q r}
    {sR : Surgery TR V₁} (tp : TracePaste τ ι sR) (left : V' → V₁)
    (F : C(c.total, X)) (ψ : C(tp.total.total, X))
    (Pm₁ : C(V', X)) (Fup : ∀ w, F (c.upper w) = Pm₁ w)
    {ψ₁ : C(V₁, X)}
    (K : StableFraming (cobordismModel (N + 1)) (ξ.pullback F) (s + j))
    (inw' : (x : V') → TangentSpace (cobordismModel (N + 1)) (c.upper x))
    (FK : StableFraming (manifoldModel (N + 1)) (ξ.pullback Pm₁) (s + j + 1))
    (hFK : IsBoundaryRestriction (ψ := F) K c.upper (fun x => -inw' x) FK)
    (Fr : c.total → (Fin (N + 1) → ℝ) →L[ℝ] (Fin (N + 1) → ℝ))
    (G : StableFraming (cobordismModel (N + 1)) (η.pullback ψ) (t + j))
    (Gg : ∀ w ∈ tp.good, ∀ (ζ : (Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1))
      (b : Fin η.amb → ℝ) (u : Fin (t + j) → ℝ),
      (show (((Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) × (Fin η.amb → ℝ) ×
          (Fin (t + j) → ℝ)) →L[ℝ] ((Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) ×
          (Fin η.rank → ℝ) × (Fin (t + j) → ℝ) from G.toFun (tp.map w))
        (mfderiv (cobordismModel (N + 1)) (cobordismModel (N + 1)) tp.map w ζ, b, u) =
        (A₀.stabilize j).shiftMap F K (fun _ => (Fr w).prodMap (ContinuousLinearMap.id ℝ _)) w
          (ζ, b, u))
    (In : V₁ → (Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1))
    (F' : StableFraming (manifoldModel (N + 1)) (η.pullback ψ₁) (t + j + 1))
    (hF' : IsBoundaryRestriction (ψ := ψ) G tp.total.upper (fun y => -In y) F')
    (w : V') (g : c.upper w ∈ tp.good) (upl : ∀ w, tp.total.upper (left w) = tp.map (c.upper w))
    (hfr : Bijective (Fr (c.upper w))) (v : Fin (N + 1) → ℝ)
    (dl : (show (Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from
        mfderiv (manifoldModel (N + 1)) (cobordismModel (N + 1)) tp.total.upper (left w)
          (mfderiv (manifoldModel (N + 1)) (manifoldModel (N + 1)) left w v)) =
      mfderiv (cobordismModel (N + 1)) (cobordismModel (N + 1)) tp.map (c.upper w)
        (mfderiv (manifoldModel (N + 1)) (cobordismModel (N + 1)) c.upper w v))
    (Il : In (left w) = (show (Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from
      mfderiv (cobordismModel (N + 1)) (cobordismModel (N + 1)) tp.map (c.upper w) (inw' w)))
    (b : Fin η.amb → ℝ) (c₁ : Fin (t + j + 1) → ℝ) :
    (show ((Fin (N + 1) → ℝ) × (Fin η.amb → ℝ) × (Fin (t + j + 1) → ℝ)) →L[ℝ]
        (Fin (N + 1) → ℝ) × (Fin η.rank → ℝ) × (Fin (t + j + 1) → ℝ) from F'.toFun (left w))
      (mfderiv (manifoldModel (N + 1)) (manifoldModel (N + 1)) left w v, b, c₁) =
    (((A₀.stabilize j).stabilize 1).shiftMap Pm₁ FK (fun _ => Fr (c.upper w)) w) (v, b, c₁) := by
  set G₁ := ((A₀.stabilize j).stabilize 1).shiftFraming Pm₁ FK (fun _ => Fr (c.upper w))
    continuous_const (fun _ => hfr) with hG₁
  change _ = (show ((Fin (N + 1) → ℝ) × (Fin η.amb → ℝ) × (Fin (t + j + 1) → ℝ)) →L[ℝ]
    (Fin (N + 1) → ℝ) × (Fin η.rank → ℝ) × (Fin (t + j + 1) → ℝ) from G₁.toFun w) (v, b, c₁)
  set AN : ((Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) →L[ℝ]
    (Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) :=
    (Fr (c.upper w)).prodMap (ContinuousLinearMap.id ℝ _) with hAN
  have bN : Bijective AN := Bijective.prodMap hfr bijective_id
  have res := (A₀.stabilize j).isBoundaryRestriction_shiftFraming (φ := Pm₁) (ψ := F)
    c.upper (fun x => (Fup x).symm) K (fun x => -inw' x) FK hFK (fun _ => AN)
    continuous_const (fun _ => bN) (fun _ => Fr (c.upper w)) continuous_const
    (fun _ => hfr) (fun _ _ => rfl)
  refine boundaryRestriction_eq G _ tp.total.upper (fun y => -In y) F' hF' c.upper
    (fun x => -inw' x) G₁ res (left w) w
    (mfderiv (manifoldModel (N + 1)) (manifoldModel (N + 1)) left w v) v
    (fun cl b u => ?_) b c₁
  set ζ : (Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) :=
    (show (Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from
        mfderiv (manifoldModel (N + 1)) (cobordismModel (N + 1)) c.upper w v) +
      cl • -(show (Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from inw' w) with hζ
  have dR : (show (Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from
        mfderiv (manifoldModel (N + 1)) (cobordismModel (N + 1)) tp.total.upper (left w)
          (mfderiv (manifoldModel (N + 1)) (manifoldModel (N + 1)) left w v)) +
        cl • -(show (Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from In (left w)) =
      mfderiv (cobordismModel (N + 1)) (cobordismModel (N + 1)) tp.map (c.upper w) ζ := by
    set L : ((Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) →L[ℝ]
      (Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) :=
      mfderiv (cobordismModel (N + 1)) (cobordismModel (N + 1)) tp.map (c.upper w) with hL
    rw [hζ]
    refine Eq.trans ?_ (((map_add L _ _).trans
      (congrArg (L _ + ·) ((map_smul L cl _).trans (congrArg (cl • ·) (map_neg L _))))).symm)
    exact congrArg₂ (fun a b => a + cl • -b) dl Il
  have pt : ∀ y, y = tp.map (c.upper w) →
      ∀ (ξ₀ : (Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1))
      (b : Fin η.amb → ℝ) (u : Fin (t + j) → ℝ),
      (show (((Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) × (Fin η.amb → ℝ) ×
          (Fin (t + j) → ℝ)) →L[ℝ] ((Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) ×
          (Fin η.rank → ℝ) × (Fin (t + j) → ℝ) from G.toFun y) (ξ₀, b, u) =
      (show (((Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) × (Fin η.amb → ℝ) ×
          (Fin (t + j) → ℝ)) →L[ℝ] ((Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) ×
          (Fin η.rank → ℝ) × (Fin (t + j) → ℝ) from G.toFun (tp.map (c.upper w)))
        (ξ₀, b, u) := by
    rintro y rfl ξ₀ b u
    rfl
  change (show (((Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) × (Fin η.amb → ℝ) ×
        (Fin (t + j) → ℝ)) →L[ℝ] ((Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) ×
        (Fin η.rank → ℝ) × (Fin (t + j) → ℝ) from G.toFun (tp.total.upper (left w)))
      ((show (Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from
          mfderiv (manifoldModel (N + 1)) (cobordismModel (N + 1)) tp.total.upper (left w)
            (mfderiv (manifoldModel (N + 1)) (manifoldModel (N + 1)) left w v)) +
        cl • -(show (Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from In (left w)),
        b, u) =
      (A₀.stabilize j).shiftMap F K (fun _ => AN) (c.upper w) (ζ, b, u)
  rw [dR]
  exact (pt _ (upl w) _ _ _).trans (Gg _ g ζ b u)

theorem farExtend {X : Type v} [TopologicalSpace X] {η : ProjectionBundle X} {N t j k m : ℕ}
    {M M' : CompactManifold.{u} (manifoldModel (N + 1))} {Rm : C(M, X)} (ψ₁ : C(M', X))
    (Rf : StableFraming (manifoldModel (N + 1)) (η.pullback Rm) t)
    (F₁ : StableFraming (manifoldModel (N + 1)) (η.pullback ψ₁) (t + m))
    (F' : StableFraming (manifoldModel (N + 1)) (η.pullback ψ₁) (t + j + 1))
    (le₁ : t + m ≤ t + k) (le₂ : t + j + 1 ≤ t + k) (jk : j < k) (x : M) (y : M')
    (L : (Fin (N + 1) → ℝ) →L[ℝ] (Fin (N + 1) → ℝ)) (hL : Surjective L)
    (h₁ : ∀ (v : Fin (N + 1) → ℝ) (b : Fin η.amb → ℝ) (u : Fin (t + m) → ℝ),
      (show ((Fin (N + 1) → ℝ) × (Fin η.amb → ℝ) × (Fin (t + m) → ℝ)) →L[ℝ]
          (Fin (N + 1) → ℝ) × (Fin η.rank → ℝ) × (Fin (t + m) → ℝ) from
            (Rf.stabilize m).toFun x) (v, b, u) =
        (show ((Fin (N + 1) → ℝ) × (Fin η.amb → ℝ) × (Fin (t + m) → ℝ)) →L[ℝ]
          (Fin (N + 1) → ℝ) × (Fin η.rank → ℝ) × (Fin (t + m) → ℝ) from F₁.toFun y) (L v, b, u))
    (h₂ : ∀ (v : Fin (N + 1) → ℝ) (b : Fin η.amb → ℝ) (u : Fin (t + j + 1) → ℝ),
      (show ((Fin (N + 1) → ℝ) × (Fin η.amb → ℝ) × (Fin (t + j + 1) → ℝ)) →L[ℝ]
          (Fin (N + 1) → ℝ) × (Fin η.rank → ℝ) × (Fin (t + j + 1) → ℝ) from
            (((Rf.stabilize j).stabilize 1).outMap
              (halfPath (⟨t + j, Nat.lt_succ_self _⟩ : Fin (t + j + 1)) 1)).toFun x) (v, b, u) =
        (show ((Fin (N + 1) → ℝ) × (Fin η.amb → ℝ) × (Fin (t + j + 1) → ℝ)) →L[ℝ]
          (Fin (N + 1) → ℝ) × (Fin η.rank → ℝ) × (Fin (t + j + 1) → ℝ) from F'.toFun y)
            (L v, b, u))
    (v : Fin (N + 1) → ℝ) (b : Fin η.amb → ℝ) (u : Fin (t + k) → ℝ) :
    (show ((Fin (N + 1) → ℝ) × (Fin η.amb → ℝ) × (Fin (t + k) → ℝ)) →L[ℝ]
        (Fin (N + 1) → ℝ) × (Fin η.rank → ℝ) × (Fin (t + k) → ℝ) from
          ((F₁.extendTo (t + k) le₁).outMap
            (halfPath (⟨t + j, Nat.add_lt_add_left jk t⟩ : Fin (t + k)) 1)).toFun y) (v, b, u) =
      (show ((Fin (N + 1) → ℝ) × (Fin η.amb → ℝ) × (Fin (t + k) → ℝ)) →L[ℝ]
        (Fin (N + 1) → ℝ) × (Fin η.rank → ℝ) × (Fin (t + k) → ℝ) from
          (F'.extendTo (t + k) le₂).toFun y) (v, b, u) := by
  obtain ⟨v₀, rfl⟩ := hL v
  set ic : Fin (t + k) := ⟨t + j, Nat.add_lt_add_left jk t⟩ with hic
  have e₃ : (Rf.stabilize j).stabilize 1 = Rf.extendTo (t + j + 1) (by omega) :=
    (StableFraming.stabilize_eq_extendTo (Rf.stabilize j) 1).trans (by
      rw [StableFraming.stabilize_eq_extendTo Rf j]
      exact StableFraming.extendTo_extendTo _ _ _)
  have e₄ : (((Rf.stabilize j).stabilize 1).outMap
        (halfPath (⟨t + j, Nat.lt_succ_self _⟩ : Fin (t + j + 1)) 1)).extendTo (t + k) le₂ =
      (Rf.stabilize k).outMap (halfPath ic 1) := by
    rw [e₃, outMap_halfPath_extendTo, StableFraming.extendTo_extendTo,
      (StableFraming.stabilize_eq_extendTo Rf k).symm]
    rfl
  have e₅ : (Rf.stabilize m).extendTo (t + k) le₁ = Rf.stabilize k := by
    rw [StableFraming.stabilize_eq_extendTo Rf m, StableFraming.extendTo_extendTo,
      ← StableFraming.stabilize_eq_extendTo Rf k]
  have t₁ := extendTo_transport (I := manifoldModel (N + 1)) (I' := manifoldModel (N + 1))
    (((Rf.stabilize j).stabilize 1).outMap
      (halfPath (⟨t + j, Nat.lt_succ_self _⟩ : Fin (t + j + 1)) 1)) F' le₂ x y L id id
    (fun v b u => h₂ v b u) v₀ b u
  have t₃ := extendTo_transport (I := manifoldModel (N + 1)) (I' := manifoldModel (N + 1))
    (Rf.stabilize m) F₁ le₁ x y L id id (fun v b u => h₁ v b u) v₀ b u
  have t₂ : (show ((Fin (N + 1) → ℝ) × (Fin η.amb → ℝ) × (Fin (t + k) → ℝ)) →L[ℝ]
        (Fin (N + 1) → ℝ) × (Fin η.rank → ℝ) × (Fin (t + k) → ℝ) from
          ((Rf.stabilize k).outMap (halfPath ic 1)).toFun x) (v₀, b, u) =
      (show ((Fin (N + 1) → ℝ) × (Fin η.amb → ℝ) × (Fin (t + k) → ℝ)) →L[ℝ]
        (Fin (N + 1) → ℝ) × (Fin η.rank → ℝ) × (Fin (t + k) → ℝ) from
          (F'.extendTo (t + k) le₂).toFun y) (L v₀, b, u) := by
    rw [← e₄]
    exact t₁
  have t₄ : (show ((Fin (N + 1) → ℝ) × (Fin η.amb → ℝ) × (Fin (t + k) → ℝ)) →L[ℝ]
        (Fin (N + 1) → ℝ) × (Fin η.rank → ℝ) × (Fin (t + k) → ℝ) from
          (Rf.stabilize k).toFun x) (v₀, b, u) =
      (show ((Fin (N + 1) → ℝ) × (Fin η.amb → ℝ) × (Fin (t + k) → ℝ)) →L[ℝ]
        (Fin (N + 1) → ℝ) × (Fin η.rank → ℝ) × (Fin (t + k) → ℝ) from
          (F₁.extendTo (t + k) le₁).toFun y) (L v₀, b, u) := by
    rw [← e₅]
    exact t₃
  refine (outMap_toFun_apply (F₁.extendTo (t + k) le₁) (halfPath ic 1) y (L v₀) b u).trans
    (Eq.trans ?_ ((outMap_toFun_apply (Rf.stabilize k) (halfPath ic 1) x v₀ b u).symm.trans t₂))
  exact congrArg (fun z : (Fin (N + 1) → ℝ) × (Fin η.rank → ℝ) × (Fin (t + k) → ℝ) =>
    (z.1, z.2.1, halfPath ic 1 z.2.2)) t₄.symm

theorem exists_pasteUpper {X : Type v} [TopologicalSpace X] {ξ η : ProjectionBundle X}
    {fold : C(X, X)} {N q r s t j m : ℕ} (A₀ : TransportData ξ η fold s t)
    {V V' W V₁ : CompactManifold.{u} (manifoldModel (N + 1))}
    {B : CompactManifold.{u} (closedModel N)} {T : SurgeryTube V q r} {sS : Surgery T V'}
    {c : RelativeCobordism V V' B} {τ : SurgeryTrace T sS c} {ι : C(V, W)} {TR : SurgeryTube W q r}
    {sR : Surgery TR V₁} (tp : TracePaste τ ι sR) (hι : Injective ι)
    (hl : ∀ w ∉ (manifoldModel (N + 1)).boundary V,
      IsLocalDiffeomorphAt (manifoldModel (N + 1)) (manifoldModel (N + 1)) ∞ ι w)
    (hdis : Disjoint (closure (range T.toFun)) ((manifoldModel (N + 1)).boundary V))
    (hTR : ∀ p, TR.toFun p = ι (T.toFun p)) (left : C(V', V₁))
    (left_old : ∀ a : T.complement, ∃ h : ι a.1 ∈ TR.complement,
      left (sS.old a) = sR.old ⟨ι a.1, h⟩)
    (left_new : ∀ z, left (sS.new z) = sR.new z)
    (left_local : ∀ w ∉ (manifoldModel (N + 1)).boundary V',
      IsLocalDiffeomorphAt (manifoldModel (N + 1)) (manifoldModel (N + 1)) ∞ left w)
    (F : C(c.total, X)) (ψ : C(tp.total.total, X)) (ψg : ∀ w ∈ tp.good, ψ (tp.map w) = fold (F w))
    (Rm : C(W, X))
    (ψf : ∀ b : tp.trace.tube.complement, b.1.1 ∉ range TR.toFun →
      ψ (tp.trace.handle.old b) = Rm b.1.1)
    (Pm₁ : C(V', X)) (ψ₁ : C(V₁, X))
    (map_old : ∀ a : TR.complement, a.1 ∉ range TR.toFun → ψ₁ (sR.old a) = Rm a.1)
    (map_left : ∀ w, ψ₁ (left w) = fold (Pm₁ w)) (Fup : ∀ w, F (c.upper w) = Pm₁ w)
    (K : StableFraming (cobordismModel (N + 1)) (ξ.pullback F) (s + j))
    (inw' : (x : V') → TangentSpace (cobordismModel (N + 1)) (c.upper x))
    (hinw' : IsInwardNormal (manifoldModel (N + 1)) (cobordismModel (N + 1)) c.upper inw')
    (hout : ∀ a : T.complement, a.1 ∉ range T.toFun →
      ∀ hx : (show (cylinder V).carrier from (a.1, 1)) ∈ τ.tube.complement,
      (show (Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from inw' (sS.old a)) =
        (-(1 / 2) : ℝ) • (show (Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from
          mfderiv (cobordismModel (N + 1)) (cobordismModel (N + 1)) τ.handle.old ⟨_, hx⟩
            (show (Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from (0, unitTau 1))))
    (FK : StableFraming (manifoldModel (N + 1)) (ξ.pullback Pm₁) (s + j + 1))
    (hFK : IsBoundaryRestriction (ψ := F) K c.upper (fun x => -inw' x) FK)
    (M₁ : StableFraming (manifoldModel (N + 1)) (ξ.pullback Pm₁) (s + m))
    (upper : ∃ (n : ℕ) (h₁ : s + m ≤ n) (h₂ : s + j + 1 ≤ n),
      StableFraming.HomotopicAlong (M₁.extendTo n h₁) (FK.extendTo n h₂)
        (sS.old '' {a | a.1 ∉ range T.toFun}) (halfPath (⟨s + j, h₂⟩ : Fin n)))
    (Rf : StableFraming (manifoldModel (N + 1)) (η.pullback Rm) t)
    (F₁ : StableFraming (manifoldModel (N + 1)) (η.pullback ψ₁) (t + m))
    (framing_old : ∀ a : TR.complement, a.1 ∉ range TR.toFun →
      ∀ (v : Fin (N + 1) → ℝ) (b : Fin η.amb → ℝ) (u : Fin (t + m) → ℝ),
      (show ((Fin (N + 1) → ℝ) × (Fin η.amb → ℝ) × (Fin (t + m) → ℝ)) →L[ℝ]
          (Fin (N + 1) → ℝ) × (Fin η.rank → ℝ) × (Fin (t + m) → ℝ) from F₁.toFun (sR.old a))
        (mfderiv (manifoldModel (N + 1)) (manifoldModel (N + 1)) sR.old a v, b, u) =
      (show ((Fin (N + 1) → ℝ) × (Fin η.amb → ℝ) × (Fin (t + m) → ℝ)) →L[ℝ]
          (Fin (N + 1) → ℝ) × (Fin η.rank → ℝ) × (Fin (t + m) → ℝ) from
            (Rf.stabilize m).toFun a.1) (v, b, u))
    (Fr : c.total → (Fin (N + 1) → ℝ) →L[ℝ] (Fin (N + 1) → ℝ))
    (Frc : ∀ w ∈ tp.good, ContinuousAt Fr w) (Frb : ∀ w ∈ tp.good, Bijective (Fr w))
    (framing_left : ∀ w ∉ (manifoldModel (N + 1)).boundary V',
      ∀ (v : Fin (N + 1) → ℝ) (b : Fin η.amb → ℝ) (u : Fin (t + m) → ℝ),
      (show ((Fin (N + 1) → ℝ) × (Fin η.amb → ℝ) × (Fin (t + m) → ℝ)) →L[ℝ]
          (Fin (N + 1) → ℝ) × (Fin η.rank → ℝ) × (Fin (t + m) → ℝ) from F₁.toFun (left w))
        (mfderiv (manifoldModel (N + 1)) (manifoldModel (N + 1)) left w v, b, u) =
      (A₀.stabilize m).shiftMap Pm₁ M₁ (fun _ => Fr (c.upper w)) w (v, b, u))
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
        cylinderFrame (η := η.pullback Rm)
          (Rf.stabilize j) a.1 (ζ, b, u)) :
    ∃ inward' : (y : V₁) → TangentSpace (cobordismModel (N + 1)) (tp.total.upper y),
      IsInwardNormal (manifoldModel (N + 1)) (cobordismModel (N + 1)) tp.total.upper inward' ∧
      ∃ F' : StableFraming (manifoldModel (N + 1)) (η.pullback ψ₁) (t + j + 1),
        IsBoundaryRestriction (ψ := ψ) G tp.total.upper (fun y => -inward' y) F' ∧
          F₁.StablyHomotopic F' := by
  classical
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have so' := tp.trace.handle.old_isSmoothOpenEmbedding
  have rangeTR : range TR.toFun = ι '' range T.toFun := by
    rw [← range_comp]
    exact congrArg range (funext hTR)
  have TRopen : IsOpen (range TR.toFun) := TR.isSmoothOpenEmbedding.isOpenEmbedding.isOpen_range
  have intP : ∀ x ∈ closure (range T.toFun), x ∉ (manifoldModel (N + 1)).boundary V :=
    fun x hx hb => Set.disjoint_left.1 hdis hx hb
  have mem₁ : ∀ a : V, a ∉ closure (range T.toFun) → a ∈ T.complement := by
    rintro a ha ⟨p, hp⟩
    exact ha (subset_closure ⟨_, hp⟩)
  have newInt : ∀ z, (manifoldModel (N + 1)).IsInteriorPoint (sS.new z) := fun z =>
    ((sS.new_isSmoothOpenEmbedding.isLocalDiffeomorph z).isInteriorPoint_iff hn).1
      BoundarylessManifold.isInteriorPoint
  have notInt : ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace (ManifoldHalfSpace (N + 1)) M]
      (x : M), x ∈ (manifoldModel (N + 1)).boundary M ↔
        ¬(manifoldModel (N + 1)).IsInteriorPoint x := fun M _ _ x =>
    (manifoldModel (N + 1)).isBoundaryPoint_iff_not_isInteriorPoint x
  have oldInt : ∀ a : T.complement, a.1 ∉ (manifoldModel (N + 1)).boundary V →
      sS.old a ∉ (manifoldModel (N + 1)).boundary V' := by
    intro a ha h
    have i₁ : (manifoldModel (N + 1)).IsInteriorPoint a.1 := by
      by_contra k
      exact ha ((notInt _ _).2 k)
    exact (notInt _ _).1 h
      (((sS.old_isSmoothOpenEmbedding.isLocalDiffeomorph a).isInteriorPoint_iff hn).1
        ((manifoldModel (N + 1)).isInteriorPoint_iff_isInteriorPoint_val.2 i₁))
  have up_old : ∀ (a : T.complement), c.upper (sS.old a) =
      τ.handle.old ⟨_, show (show (cylinder V).carrier from (a.1, 1)) ∈ τ.tube.complement by
        rintro ⟨p, hp⟩
        have k : τ.tube.toFun (p, SmoothCobordism.halfSpaceOrigin (r + 1 + 1)) = (a.1, 1) := hp
        rw [τ.tube_apply] at k
        exact a.2 ⟨p, (Prod.ext_iff.1 k).1⟩⟩ := fun a => τ.upper_old a _
  have good_up : ∀ w ∉ (manifoldModel (N + 1)).boundary V', c.upper w ∈ tp.good := by
    intro w hw
    have h : w ∈ range sS.old ∪ range sS.new := sS.covers ▸ mem_univ w
    rcases h with ⟨a, rfl⟩ | ⟨⟨x, y⟩, rfl⟩
    · rw [up_old]
      refine tp.old_good _ fun h => hw ((notInt _ _).2 fun k => ?_)
      exact (notInt _ _).1 h (((manifoldModel (N + 1)).isInteriorPoint_iff_isInteriorPoint_val).1
        (((sS.old_isSmoothOpenEmbedding.isLocalDiffeomorph a).isInteriorPoint_iff hn).2 k))
    · rw [τ.upper_new]
      exact tp.rim_good _
  have left_inj : Injective left := by
    have mixed : ∀ (a : T.complement) z, left (sS.old a) = left (sS.new z) →
        sS.old a = sS.new z := by
      intro a z h
      obtain ⟨x, y⟩ := z
      obtain ⟨ha, e⟩ := left_old a
      rw [e, left_new] at h
      obtain ⟨hx, s₀, hs, k⟩ := (sR.old_eq_new _ x y).1 h
      refine (sS.old_eq_new a x y).2 ⟨hx, s₀, hs, hι ?_⟩
      exact k.trans (hTR _)
    intro w₁ w₂ h
    have h₁ : w₁ ∈ range sS.old ∪ range sS.new := sS.covers ▸ mem_univ w₁
    have h₂ : w₂ ∈ range sS.old ∪ range sS.new := sS.covers ▸ mem_univ w₂
    rcases h₁ with ⟨a₁, rfl⟩ | ⟨z₁, rfl⟩ <;> rcases h₂ with ⟨a₂, rfl⟩ | ⟨z₂, rfl⟩
    · obtain ⟨k₁, e₁⟩ := left_old a₁
      obtain ⟨k₂, e₂⟩ := left_old a₂
      rw [e₁, e₂] at h
      have e := sR.old_isSmoothOpenEmbedding.isOpenEmbedding.injective h
      exact congrArg sS.old (Subtype.ext (hι (congrArg Subtype.val e)))
    · exact mixed a₁ z₂ h
    · exact (mixed a₂ z₁ h.symm).symm
    · rw [left_new, left_new] at h
      exact congrArg sS.new (sR.new_isSmoothOpenEmbedding.isOpenEmbedding.injective h)
  set K₀ : Set V'.carrier := closure (range sS.new ∪ sS.old '' {a | a.1 ∈ range T.toFun}) with hK₀
  have Ksub : ∀ w ∈ K₀, w ∈ range sS.new ∨ w ∈ sS.old '' {a | a.1 ∈ closure (range T.toFun)} := by
    intro w hw
    set O : Set V'.carrier := sS.old '' {a | a.1 ∉ closure (range T.toFun)} with hO
    have Oo : IsOpen O := sS.old_isSmoothOpenEmbedding.isOpenEmbedding.isOpenMap _
      (isClosed_closure.isOpen_compl.preimage continuous_subtype_val)
    have dis : Disjoint (range sS.new ∪ sS.old '' {a | a.1 ∈ range T.toFun}) O := by
      refine Set.disjoint_left.2 fun z hz hzO => ?_
      obtain ⟨a, ha, rfl⟩ := hzO
      rcases hz with ⟨⟨x, y⟩, e⟩ | ⟨b, hb, e⟩
      · obtain ⟨-, s₀, -, k⟩ := (sS.old_eq_new a x y).1 e.symm
        exact ha (subset_closure ⟨_, k.symm⟩)
      · have eb := sS.old_isSmoothOpenEmbedding.isOpenEmbedding.injective e
        exact ha (subset_closure (eb ▸ hb))
    have nO : w ∉ O := Set.disjoint_left.1 (dis.closure_left Oo) hw
    have h : w ∈ range sS.old ∪ range sS.new := sS.covers ▸ mem_univ w
    rcases h with ⟨a, rfl⟩ | h
    · exact Or.inr ⟨a, by_contra fun k => nO ⟨a, k, rfl⟩, rfl⟩
    · exact Or.inl h
  have Kint : ∀ w ∈ K₀, w ∉ (manifoldModel (N + 1)).boundary V' := by
    intro w hw h
    rcases Ksub w hw with ⟨z, rfl⟩ | ⟨a, ha, rfl⟩
    · exact (notInt _ _).1 h (newInt z)
    · exact oldInt a (intP _ ha) h
  have Kc : IsCompact K₀ := isClosed_closure.isCompact
  set C₁ : Set V₁.carrier := left '' K₀ with hC₁
  have C₁c : IsClosed C₁ := (Kc.image left.continuous).isClosed
  set D₂ : Set V₁.carrier := {y | ∃ b : TR.complement, b.1 ∉ range TR.toFun ∧ sR.old b = y}
    with hD₂
  have memTR : ∀ b : W.carrier, b ∉ range TR.toFun → b ∈ TR.complement := by
    rintro b hb ⟨p, hp⟩
    exact hb ⟨_, hp⟩
  have D₂c : IsClosed D₂ := by
    set S₂ : Set W.carrier := (range TR.toFun)ᶜ with hS₂
    have : CompactSpace S₂ := isCompact_iff_compactSpace.1 TRopen.isClosed_compl.isCompact
    set o₂ : S₂ → V₁.carrier := fun b => sR.old ⟨b.1, memTR _ b.2⟩ with ho₂
    have o₂c : Continuous o₂ := sR.old_isSmoothOpenEmbedding.isOpenEmbedding.continuous.comp
      (Continuous.subtype_mk continuous_subtype_val _)
    have e : D₂ = range o₂ := by
      ext z
      constructor
      · rintro ⟨b, hb, rfl⟩
        exact ⟨⟨b.1, hb⟩, rfl⟩
      · rintro ⟨b, rfl⟩
        exact ⟨⟨b.1, memTR _ b.2⟩, b.2, rfl⟩
    rw [e]
    exact (isCompact_range o₂c).isClosed
  have cover : ∀ y, y ∈ C₁ ∨ y ∈ D₂ := by
    intro y
    have h : y ∈ range sR.old ∪ range sR.new := sR.covers ▸ mem_univ y
    rcases h with ⟨b, rfl⟩ | ⟨z, rfl⟩
    · by_cases hb : b.1 ∈ range TR.toFun
      · rw [rangeTR] at hb
        obtain ⟨x, hx, e⟩ := hb
        have xc : x ∈ T.complement := by
          rintro ⟨p, hp⟩
          exact b.2 ⟨p, (hTR _).trans ((congrArg ι hp).trans e)⟩
        refine Or.inl ⟨sS.old ⟨x, xc⟩, subset_closure (Or.inr ⟨_, hx, rfl⟩), ?_⟩
        obtain ⟨k, l⟩ := left_old ⟨x, xc⟩
        rw [l]
        exact congrArg sR.old (Subtype.ext e)
      · exact Or.inr ⟨b, hb, rfl⟩
    · exact Or.inl ⟨sS.new z, subset_closure (Or.inl (mem_range_self _)), left_new z⟩
  have overlap : ∀ w ∈ K₀, ∀ b : TR.complement, b.1 ∉ range TR.toFun → sR.old b = left w →
      ∃ a : T.complement, sS.old a = w ∧ a.1 ∉ range T.toFun ∧ a.1 ∈ closure (range T.toFun) ∧
        ι a.1 = b.1 := by
    intro w hw b hb e
    rcases Ksub w hw with ⟨⟨x, y⟩, rfl⟩ | ⟨a, ha, rfl⟩
    · rw [left_new] at e
      obtain ⟨-, s₀, -, k⟩ := (sR.old_eq_new b x y).1 e
      exact (hb ⟨_, k.symm⟩).elim
    · obtain ⟨k, l⟩ := left_old a
      rw [l] at e
      have eb := congrArg Subtype.val (sR.old_isSmoothOpenEmbedding.isOpenEmbedding.injective e)
      replace eb : b.1 = ι a.1 := eb
      exact ⟨a, rfl, fun h => hb (eb ▸ rangeTR ▸ mem_image_of_mem _ h), ha, eb.symm⟩
  have Φl := tp.isLocalDiffeomorphAt_map
  have upl : ∀ w, tp.total.upper (left w) = tp.map (c.upper w) := fun w =>
    tp.upper_left left left_old left_new w
  have ψup : ∀ y, ψ (tp.total.upper y) = ψ₁ y := by
    intro y
    rcases cover y with ⟨w, hw, rfl⟩ | ⟨b, hb, rfl⟩
    · rw [upl, ψg _ (good_up w (Kint w hw)), Fup, map_left]
    · have m₂ : (show (cylinder W).carrier from (b.1, 1)) ∈ tp.trace.tube.complement := by
        rintro ⟨p, hp⟩
        have k : tp.trace.tube.toFun (p, SmoothCobordism.halfSpaceOrigin (r + 1 + 1)) =
            (b.1, 1) := hp
        rw [tp.trace.tube_apply] at k
        exact b.2 ⟨p, (Prod.ext_iff.1 k).1⟩
      rw [tp.trace.upper_old b m₂, ψf ⟨_, m₂⟩ hb, map_old b hb]
  obtain ⟨e0, -, he0, he0s, de0i, -⟩ := exists_pasteInward tp
  obtain ⟨Nn, Nc, Ncone, Nrange, Nfar⟩ := exists_traceUpperNormal tp.trace he0 he0s de0i
  have udiff : ∀ y : V₁.carrier, MDifferentiableAt (manifoldModel (N + 1))
      (cobordismModel (N + 1)) tp.total.upper y := fun y =>
    tp.total.upper_isSmoothEmbedding.isImmersion.contMDiff.mdifferentiableAt hn
  have cdiff : ∀ w : V'.carrier, MDifferentiableAt (manifoldModel (N + 1))
      (cobordismModel (N + 1)) c.upper w := fun w =>
    c.upper_isSmoothEmbedding.isImmersion.contMDiff.mdifferentiableAt hn
  have dup : ∀ w ∉ (manifoldModel (N + 1)).boundary V', ∀ v : Fin (N + 1) → ℝ,
      (show (Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from
        mfderiv (manifoldModel (N + 1)) (cobordismModel (N + 1)) tp.total.upper (left w)
          (mfderiv (manifoldModel (N + 1)) (manifoldModel (N + 1)) left w v)) =
      mfderiv (cobordismModel (N + 1)) (cobordismModel (N + 1)) tp.map (c.upper w)
        (mfderiv (manifoldModel (N + 1)) (cobordismModel (N + 1)) c.upper w v) := by
    intro w hw v
    have c₁ := mfderiv_comp w (udiff (left w)) ((left_local w hw).mdifferentiableAt hn)
    have c₂ := mfderiv_comp w ((Φl _ (good_up w hw)).mdifferentiableAt hn) (cdiff w)
    have e : tp.total.upper ∘ left = tp.map ∘ c.upper := funext upl
    rw [e] at c₁
    exact DFunLike.congr_fun (c₁.symm.trans c₂) v
  obtain ⟨dL, hdL⟩ : ∃ dL : ∀ w ∉ (manifoldModel (N + 1)).boundary V',
      (Fin (N + 1) → ℝ) ≃L[ℝ] (Fin (N + 1) → ℝ), ∀ w hw v,
      dL w hw v = (show Fin (N + 1) → ℝ from
        mfderiv (manifoldModel (N + 1)) (manifoldModel (N + 1)) left w v) :=
    ⟨fun w hw => (left_local w hw).mfderivToContinuousLinearEquiv hn, fun _ _ _ => rfl⟩
  obtain ⟨dΦ, hdΦ⟩ : ∃ dΦ : ∀ w ∈ tp.good, ((Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) ≃L[ℝ]
      (Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1), ∀ w hw ζ,
      dΦ w hw ζ = (show (Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from
        mfderiv (cobordismModel (N + 1)) (cobordismModel (N + 1)) tp.map w ζ) :=
    ⟨fun w hw => (Φl w hw).mfderivToContinuousLinearEquiv hn, fun _ _ _ => rfl⟩
  obtain ⟨In, Inl, Ino⟩ : ∃ In : V₁.carrier → (Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1),
      (∀ w ∈ K₀, In (left w) =
        mfderiv (cobordismModel (N + 1)) (cobordismModel (N + 1)) tp.map (c.upper w) (inw' w)) ∧
      ∀ y ∉ C₁, In y = Nn y := by
    refine ⟨fun y => if h : y ∈ C₁ then
      (show (Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from
        mfderiv (cobordismModel (N + 1)) (cobordismModel (N + 1)) tp.map (c.upper h.choose)
          (inw' h.choose))
      else Nn y, fun w hw => ?_, fun y h => dite_eq_right h⟩
    have h : left w ∈ C₁ := mem_image_of_mem _ hw
    have e : h.choose = w := left_inj h.choose_spec.2
    have gen : ∀ w', w' = w → (show (Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from
        mfderiv (cobordismModel (N + 1)) (cobordismModel (N + 1)) tp.map (c.upper w') (inw' w')) =
        mfderiv (cobordismModel (N + 1)) (cobordismModel (N + 1)) tp.map (c.upper w) (inw' w) := by
      rintro w' rfl
      rfl
    exact (dite_eq_left h).trans (gen _ e)
  have Inr : ∀ b : TR.complement, b.1 ∉ range TR.toFun → In (sR.old b) = Nn (sR.old b) := by
    intro b hb
    by_cases h : sR.old b ∈ C₁
    swap
    · exact Ino _ h
    obtain ⟨w, hw, e⟩ := h
    obtain ⟨a, rfl, far, hcl, eab⟩ := overlap w hw b hb e.symm
    have int := intP _ hcl
    have m₁ : (show (cylinder V).carrier from (a.1, 1)) ∈ τ.tube.complement := by
      rintro ⟨p, hp⟩
      have k : τ.tube.toFun (p, SmoothCobordism.halfSpaceOrigin (r + 1 + 1)) = (a.1, 1) := hp
      rw [τ.tube_apply] at k
      exact a.2 ⟨p, (Prod.ext_iff.1 k).1⟩
    have m₂ : (show (cylinder W).carrier from (b.1, 1)) ∈ tp.trace.tube.complement := by
      rintro ⟨p, hp⟩
      have k : tp.trace.tube.toFun (p, SmoothCobordism.halfSpaceOrigin (r + 1 + 1)) =
          (b.1, 1) := hp
      rw [tp.trace.tube_apply] at k
      exact b.2 ⟨p, (Prod.ext_iff.1 k).1⟩
    set a₁ : τ.tube.complement := ⟨_, m₁⟩ with ha₁
    set b₁ : tp.trace.tube.complement := ⟨_, m₂⟩ with hb₁
    have eb : (b₁.1 : (cylinder W).carrier) = (ι a.1, 1) :=
      Prod.ext eab.symm rfl
    have mm := tp.mfderiv_map hl a₁ int b₁ eb
      (show (Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from (0, unitTau 1))
    have z : (show Fin (N + 1) → ℝ from
        mfderiv (manifoldModel (N + 1)) (manifoldModel (N + 1)) ι a.1
          (show Fin (N + 1) → ℝ from 0)) = 0 :=
      map_zero (mfderiv (manifoldModel (N + 1)) (manifoldModel (N + 1)) ι a.1)
    have oe : (show (Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from
          mfderiv (cobordismModel (N + 1)) (cobordismModel (N + 1)) tp.trace.handle.old b₁
            (show (Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from (0, unitTau 1))) =
        mfderiv (cobordismModel (N + 1)) (cobordismModel (N + 1)) e0 (b.1, 1) (0, unitTau 1) := by
      have e₀ : tp.trace.handle.old = e0 ∘ Subtype.val := (funext he0).symm
      have c₁ := mfderiv_comp b₁ ((he0s _ b₁.2).mdifferentiableAt hn)
        (contMDiff_subtype_val.mdifferentiableAt (n := ∞) hn)
      rw [e₀]
      exact (DFunLike.congr_fun c₁ _).trans (congrArg _ (DFunLike.congr_fun
        (mfderiv_opens_val (I := cobordismModel (N + 1)) tp.trace.tube.complement b₁) _))
    have mm' : (show (Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from
          mfderiv (cobordismModel (N + 1)) (cobordismModel (N + 1)) tp.map (τ.handle.old a₁)
            (mfderiv (cobordismModel (N + 1)) (cobordismModel (N + 1)) τ.handle.old a₁
              (show (Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from (0, unitTau 1)))) =
        mfderiv (cobordismModel (N + 1)) (cobordismModel (N + 1)) e0 (b.1, 1) (0, unitTau 1) := by
      refine mm.trans (Eq.trans ?_ oe)
      exact congrArg (fun z : Fin (N + 1) → ℝ => (show (Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)
        from mfderiv (cobordismModel (N + 1)) (cobordismModel (N + 1)) tp.trace.handle.old b₁
          (show (Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from (z, unitTau 1)))) z
    have eb' : sR.old b = left (sS.old a) := e.symm
    have nn := Nfar b hb
    refine Eq.trans ?_ nn.symm
    rw [eb', Inl _ hw]
    have key : ∀ (y : c.total) (_ : y = τ.handle.old a₁)
        (z : (Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)),
        z = (-(1 / 2) : ℝ) • (show (Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from
          mfderiv (cobordismModel (N + 1)) (cobordismModel (N + 1)) τ.handle.old a₁
            (show (Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from (0, unitTau 1))) →
        (show (Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from
          mfderiv (cobordismModel (N + 1)) (cobordismModel (N + 1)) tp.map y z) =
        (-(1 / 2) : ℝ) • (show (Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from
          mfderiv (cobordismModel (N + 1)) (cobordismModel (N + 1)) e0 (b.1, 1)
            (0, unitTau 1)) := by
      rintro y rfl z rfl
      rw [← mm']
      exact map_smul (show ((Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) →L[ℝ]
        (Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from
          mfderiv (cobordismModel (N + 1)) (cobordismModel (N + 1)) tp.map (τ.handle.old a₁)) _ _
    exact key _ (up_old a) _ (hout a far m₁)
  have pc : Continuous (tp.total.upper) := tp.total.upper_isSmoothEmbedding.isEmbedding.continuous
  have Inc : Continuous fun y : V₁.carrier =>
      (⟨tp.total.upper y, In y⟩ : TangentBundle (cobordismModel (N + 1)) tp.total.total) := by
    refine continuous_of_isClosed_cover C₁c D₂c (eq_univ_of_forall cover) ?_ ?_
    · refine continuousOn_of_local fun y₀ hy₀ => ?_
      obtain ⟨w₀, hw₀, e₀⟩ := hy₀
      have int₀ := Kint w₀ hw₀
      set σ := (left_local w₀ int₀).localInverse with hσ
      have σm : y₀ ∈ σ.source := e₀ ▸ (left_local w₀ int₀).localInverse_mem_source
      have σw : σ y₀ = w₀ := by
        rw [← e₀]
        exact (left_local w₀ int₀).localInverse_left_inv (left_local w₀ int₀).localInverse_mem_target
      set tm : TangentBundle (cobordismModel (N + 1)) c.total →
          TangentBundle (cobordismModel (N + 1)) tp.total.total :=
        tangentMapWithin (cobordismModel (N + 1)) (cobordismModel (N + 1)) tp.map tp.good with htm
      have tmc : ContinuousOn tm (Bundle.TotalSpace.proj ⁻¹' tp.good) :=
        (show ContMDiffOn (cobordismModel (N + 1)) (cobordismModel (N + 1)) ∞ tp.map tp.good from
          fun w hw => (Φl w hw).contMDiffAt.contMDiffWithinAt).continuousOn_tangentMapWithin
            (by simp) tp.isOpen_good.uniqueMDiffOn
      refine ⟨fun y => tm ⟨c.upper (σ y), inw' (σ y)⟩, ?_, ?_⟩
      · have sc : ContinuousAt σ y₀ := ((left_local w₀ int₀).contMDiffOn_localInverse.contMDiffAt
          (σ.open_source.mem_nhds σm)).continuousAt
        have h₁ : ContinuousAt (fun y => (⟨c.upper (σ y), inw' (σ y)⟩ :
            TangentBundle (cobordismModel (N + 1)) c.total)) y₀ :=
          ContinuousAt.comp (g := fun w => (⟨c.upper w, inw' w⟩ :
            TangentBundle (cobordismModel (N + 1)) c.total)) hinw'.continuous.continuousAt sc
        have op : IsOpen (Bundle.TotalSpace.proj ⁻¹' tp.good :
            Set (TangentBundle (cobordismModel (N + 1)) c.total)) :=
          tp.isOpen_good.preimage (FiberBundle.continuous_proj _ _)
        have h₂ : ContinuousAt tm (⟨c.upper (σ y₀), inw' (σ y₀)⟩ :
            TangentBundle (cobordismModel (N + 1)) c.total) := by
          refine tmc.continuousAt (op.mem_nhds ?_)
          change c.upper (σ y₀) ∈ tp.good
          rw [σw]
          exact good_up w₀ int₀
        exact ContinuousAt.comp (g := tm) h₂ h₁
      · filter_upwards [σ.open_source.mem_nhds σm] with y hy hC
        obtain ⟨w, hw, e⟩ := hC
        have int := Kint w hw
        have ey : σ y = w := left_inj (((left_local w₀ int₀).localInverse_right_inv hy).trans e.symm)
        have g := good_up w int
        have t₁ : tm ⟨c.upper w, inw' w⟩ =
            tangentMap (cobordismModel (N + 1)) (cobordismModel (N + 1)) tp.map
              ⟨c.upper w, inw' w⟩ :=
          tangentMapWithin_eq_tangentMap (tp.isOpen_good.uniqueMDiffOn _ g)
            ((Φl _ g).mdifferentiableAt hn)
        change (⟨tp.total.upper y, In y⟩ : TangentBundle (cobordismModel (N + 1)) tp.total.total) =
          tm ⟨c.upper (σ y), inw' (σ y)⟩
        rw [ey, t₁, ← e]
        exact TotalSpace.ext (upl w) (heq_of_eq (Inl w hw))
    · refine Nc.continuousOn.congr fun y hy => ?_
      obtain ⟨b, hb, rfl⟩ := hy
      exact congrArg (TotalSpace.mk _) (Inr b hb)
  have Inn : IsInwardNormal (manifoldModel (N + 1)) (cobordismModel (N + 1)) tp.total.upper In := by
    refine ⟨Inc, fun y => ?_, fun y => ?_⟩
    · rcases cover y with ⟨w, hw, rfl⟩ | ⟨b, hb, rfl⟩
      · have g := good_up w (Kint w hw)
        have h := Novikov.WallSurgery.Realization.cone_map (Φ := tp.map) (y := c.upper w)
          ((Φl _ g).mdifferentiableAt hn) (hinw'.mem_cone w)
        rw [← upl w] at h
        rw [Inl w hw]
        exact h
      · rw [Inr b hb]
        exact Ncone _
    · rcases cover y with ⟨w, hw, rfl⟩ | ⟨b, hb, rfl⟩
      · have int := Kint w hw
        have g := good_up w int
        rintro ⟨v', hv'⟩
        set v : Fin (N + 1) → ℝ := (dL w int).symm (show Fin (N + 1) → ℝ from v') with hv
        have ev : (show Fin (N + 1) → ℝ from
            mfderiv (manifoldModel (N + 1)) (manifoldModel (N + 1)) left w v) = v' :=
          (hdL w int v).symm.trans ((dL w int).apply_symm_apply _)
        have h₁ := dup w int v
        have h₂ : (show (Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from
              mfderiv (cobordismModel (N + 1)) (cobordismModel (N + 1)) tp.map (c.upper w)
                (mfderiv (manifoldModel (N + 1)) (cobordismModel (N + 1)) c.upper w v)) =
            mfderiv (cobordismModel (N + 1)) (cobordismModel (N + 1)) tp.map (c.upper w)
              (inw' w) := by
          refine h₁.symm.trans (Eq.trans ?_ (hv'.trans (Inl w hw)))
          exact congrArg (fun z : Fin (N + 1) → ℝ =>
            (show (Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from
              mfderiv (manifoldModel (N + 1)) (cobordismModel (N + 1)) tp.total.upper (left w) z)) ev
        have h₃ := (dΦ _ g).injective ((hdΦ _ g _).trans (h₂.trans (hdΦ _ g _).symm))
        exact hinw'.notMem_range w ⟨v, h₃⟩
      · rw [Inr b hb]
        rintro ⟨v, hv⟩
        exact Nrange _ v hv
  have negc : Continuous fun y : V₁.carrier =>
      (⟨tp.total.upper y, -(show (Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from In y)⟩ :
        TangentBundle (cobordismModel (N + 1)) tp.total.total) := by
    have h := continuous_smul_tangent (J := cobordismModel (N + 1)) Inc (c := fun _ => (-1 : ℝ))
      continuous_const
    refine h.congr fun y => ?_
    exact congrArg (TotalSpace.mk (tp.total.upper y)) (neg_one_smul ℝ
      (show (Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from In y))
  have upinj : ∀ y, Injective
      (mfderiv (manifoldModel (N + 1)) (cobordismModel (N + 1)) tp.total.upper y) := fun y =>
    (tp.total.upper_isSmoothEmbedding.isImmersion.isImmersionAt y).mfderiv_injective hn
  obtain ⟨F', hF'⟩ := exists_boundaryRestriction (φ := ψ₁) G tp.total.upper
    tp.total.upper_isSmoothEmbedding.isImmersion.contMDiff ψup (fun y => -In y) negc
    (fun y ⟨v, hv⟩ => Inn.notMem_range y ⟨-v, by
      rw [map_neg, hv]
      exact neg_neg _⟩) upinj
  refine ⟨In, Inn, F', hF', ?_⟩
  obtain ⟨n, h₁, h₂, Φ, Φ0, Φ1, Φc, Φrel⟩ := upper
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (le_trans (Nat.le_add_right s m) h₁)
  have hmk : m ≤ k := by omega
  have hjk : j + 1 ≤ k := by omega
  have jk : j < k := by omega
  have le₁ : t + m ≤ t + k := by omega
  have le₂ : t + j + 1 ≤ t + k := by omega
  set Q : StableFraming (manifoldModel (N + 1)) (η.pullback ψ₁) (t + k) := F₁.extendTo (t + k) le₁
    with hQ
  set ic : Fin (t + k) := ⟨t + j, Nat.add_lt_add_left jk t⟩ with hic
  have fb : ∀ w ∈ K₀, Bijective (Fr (c.upper w)) := fun w hw => Frb _ (good_up w (Kint w hw))
  have dLs : ∀ w hw (v : Fin (N + 1) → ℝ), v = dL w hw ((dL w hw).symm v) :=
    fun w hw v => ((dL w hw).apply_symm_apply v).symm
  have Qleft : ∀ w (hw : w ∈ K₀) (v : Fin (N + 1) → ℝ) (b : Fin η.amb → ℝ)
      (u : Fin (t + k) → ℝ),
      (show ((Fin (N + 1) → ℝ) × (Fin η.amb → ℝ) × (Fin (t + k) → ℝ)) →L[ℝ]
          (Fin (N + 1) → ℝ) × (Fin η.rank → ℝ) × (Fin (t + k) → ℝ) from Q.toFun (left w))
        (dL w (Kint w hw) v, b, u) =
      (A₀.stabilize k).shiftMap Pm₁ (M₁.extendTo (s + k) (Nat.add_le_add_left hmk s))
        (fun _ => Fr (c.upper w)) w (v, b, u) := by
    intro w hw v b u
    have int := Kint w hw
    set Gm := (A₀.stabilize m).shiftFraming Pm₁ M₁ (fun _ => Fr (c.upper w)) continuous_const
      (fun _ => fb w hw) with hGm
    have e := shiftMap_extendTo A₀ Pm₁ m k hmk M₁ (Fr (c.upper w)) (fb w hw) w Gm
      (fun _ _ _ => rfl) v b u
    refine Eq.trans ?_ e.symm
    have t₁ := extendTo_transport (η := η.pullback (fold.comp Pm₁)) (η' := η.pullback ψ₁)
      (I := manifoldModel (N + 1)) (I' := manifoldModel (N + 1)) Gm F₁ le₁ w (left w)
      (show (Fin (N + 1) → ℝ) →L[ℝ] (Fin (N + 1) → ℝ) from
        mfderiv (manifoldModel (N + 1)) (manifoldModel (N + 1)) left w) id id
      (fun v b u => (framing_left w int v b u).symm) v b u
    dsimp only [id] at t₁
    have t₂ := (show _ = _ from t₁).trans (congrArg (fun z : Fin (N + 1) → ℝ =>
      (show ((Fin (N + 1) → ℝ) × (Fin η.amb → ℝ) × (Fin (t + k) → ℝ)) →L[ℝ]
        (Fin (N + 1) → ℝ) × (Fin η.rank → ℝ) × (Fin (t + k) → ℝ) from Q.toFun (left w))
          (z, b, u)) (hdL w int v).symm)
    exact t₂.symm
  obtain ⟨Sf, hSf⟩ : ∃ Sf : ∀ (τ : unitInterval) (w : V'.carrier), w ∈ K₀ →
      StableFraming (manifoldModel (N + 1)) (η.pullback (fold.comp Pm₁)) (t + k),
      ∀ τ w hw, (Sf τ w hw).toFun w =
        (A₀.stabilize k).shiftMap Pm₁ (Φ τ) (fun _ => Fr (c.upper w)) w :=
    ⟨fun τ w hw => (A₀.stabilize k).shiftFraming Pm₁ (Φ τ) (fun _ => Fr (c.upper w))
      continuous_const fun _ => fb w hw, fun _ _ _ => rfl⟩
  obtain ⟨Gh, G₁h, G₂h⟩ : ∃ Gh : unitInterval → (y : V₁.carrier) →
      ((Fin (N + 1) → ℝ) × (Fin η.amb → ℝ) × (Fin (t + k) → ℝ)) →L[ℝ]
        (Fin (N + 1) → ℝ) × (Fin η.rank → ℝ) × (Fin (t + k) → ℝ),
      (∀ τ w (hw : w ∈ K₀) v b u,
        Gh τ (left w) (dL w (Kint w hw) v, b, u) =
          (A₀.stabilize k).shiftMap Pm₁ (Φ τ) (fun _ => Fr (c.upper w)) w (v, b, u)) ∧
      ∀ τ y, y ∉ C₁ → Gh τ y = (Q.outMap (halfPath ic τ)).toFun y := by
    refine ⟨fun τ y => if h : y ∈ C₁ then
      (show ((Fin (N + 1) → ℝ) × (Fin η.amb → ℝ) × (Fin (t + k) → ℝ)) →L[ℝ]
          (Fin (N + 1) → ℝ) × (Fin η.rank → ℝ) × (Fin (t + k) → ℝ) from
        (Sf τ h.choose h.choose_spec.1).toFun h.choose).comp
        ((dL h.choose (Kint _ h.choose_spec.1)).symm.toContinuousLinearMap.prodMap
          (ContinuousLinearMap.id ℝ _))
      else (Q.outMap (halfPath ic τ)).toFun y, fun τ w hw v b u => ?_,
      fun τ y h => dite_eq_right h⟩
    have h : left w ∈ C₁ := mem_image_of_mem _ hw
    have e : h.choose = w := left_inj h.choose_spec.2
    have gen : ∀ w' (hw' : w' ∈ K₀), w' = w →
        ((show ((Fin (N + 1) → ℝ) × (Fin η.amb → ℝ) × (Fin (t + k) → ℝ)) →L[ℝ]
            (Fin (N + 1) → ℝ) × (Fin η.rank → ℝ) × (Fin (t + k) → ℝ) from
          (Sf τ w' hw').toFun w').comp ((dL w' (Kint _ hw')).symm.toContinuousLinearMap.prodMap
            (ContinuousLinearMap.id ℝ _))) (dL w (Kint w hw) v, b, u) =
        (A₀.stabilize k).shiftMap Pm₁ (Φ τ) (fun _ => Fr (c.upper w)) w (v, b, u) := by
      rintro w' hw' rfl
      have d : (dL w' (Kint _ hw')).symm (dL w' (Kint w' hw) v) = v :=
        (dL w' (Kint _ hw')).symm_apply_apply v
      change (show ((Fin (N + 1) → ℝ) × (Fin η.amb → ℝ) × (Fin (t + k) → ℝ)) →L[ℝ]
          (Fin (N + 1) → ℝ) × (Fin η.rank → ℝ) × (Fin (t + k) → ℝ) from
        (Sf τ w' hw').toFun w') ((dL w' (Kint _ hw')).symm (dL w' (Kint w' hw) v), b, u) = _
      rw [d]
      exact DFunLike.congr_fun (hSf τ w' _) _
    exact (DFunLike.congr_fun (dite_eq_left h) _).trans (gen _ h.choose_spec.1 e)
  have cg : ∀ (F₂ F₃ : StableFraming (manifoldModel (N + 1)) (ξ.pullback Pm₁) (s + k))
      (fr : V'.carrier → (Fin (N + 1) → ℝ) →L[ℝ] (Fin (N + 1) → ℝ)) (x : V'.carrier),
      F₂.toFun x = F₃.toFun x → ∀ (v : Fin (N + 1) → ℝ) (b : Fin η.amb → ℝ)
        (u : Fin (t + k) → ℝ),
      (A₀.stabilize k).shiftMap Pm₁ F₂ fr x (v, b, u) =
        (A₀.stabilize k).shiftMap Pm₁ F₃ fr x (v, b, u) := by
    intro F₂ F₃ fr x h v b u
    set p := (A₀.stabilize k).inverse (Pm₁ x) ((A₀.stabilize k).shift (Pm₁ x) b, u) with hp
    exact congrArg (fun L : ((Fin (N + 1) → ℝ) × (Fin ξ.amb → ℝ) × (Fin (s + k) → ℝ)) →L[ℝ]
        (Fin (N + 1) → ℝ) × (Fin ξ.rank → ℝ) × (Fin (s + k) → ℝ) =>
      (fr x (L (v, p.1, p.2)).1, (A₀.stabilize k).rankCast
        ((A₀.stabilize k).regroup (L (v, p.1, p.2)).2).1,
        ((A₀.stabilize k).regroup (L (v, p.1, p.2)).2).2)) h
  have off : ∀ τ y, y ∈ D₂ → ∀ (v : Fin (N + 1) → ℝ) (b : Fin η.amb → ℝ)
      (u : Fin (t + k) → ℝ), Gh τ y (v, b, u) =
      (show ((Fin (N + 1) → ℝ) × (Fin η.amb → ℝ) × (Fin (t + k) → ℝ)) →L[ℝ]
        (Fin (N + 1) → ℝ) × (Fin η.rank → ℝ) × (Fin (t + k) → ℝ) from
          (Q.outMap (halfPath ic τ)).toFun y) (v, b, u) := by
    intro τ y hy v b u
    by_cases h : y ∈ C₁
    swap
    · rw [G₂h τ y h]
    obtain ⟨w, hw, rfl⟩ := h
    obtain ⟨bb, hbb, ebb⟩ := hy
    obtain ⟨a, ea, far, -, -⟩ := overlap w hw bb hbb ebb
    have int := Kint w hw
    obtain ⟨v₀, rfl⟩ := (dL w int).surjective v
    rw [G₁h τ w hw]
    have e : (Φ τ).toFun w = ((M₁.extendTo (s + k) h₁).outMap
        (halfPath (⟨s + j, h₂⟩ : Fin (s + k)) τ)).toFun w :=
      Φrel τ w ⟨a, far, ea⟩
    rw [cg _ _ _ w e]
    refine (shiftMap_outMap_halfPath A₀ Pm₁ k j jk τ _ _ w v₀ b u).trans ?_
    exact (congrArg (fun z : (Fin (N + 1) → ℝ) × (Fin η.rank → ℝ) × (Fin (t + k) → ℝ) =>
      (z.1, z.2.1, halfPath ic τ z.2.2)) (Qleft w hw v₀ b u).symm).trans
      (outMap_toFun_apply Q (halfPath ic τ) (left w) (dL w int v₀) b u).symm
  have apj : ∀ τ y (v : Fin (N + 1) → ℝ) (w : Fin η.amb → ℝ) (u : Fin (t + k) → ℝ),
      Gh τ y (v, η.proj (ψ₁ y) w, u) = Gh τ y (v, w, u) := by
    intro τ y v w u
    by_cases h : y ∈ C₁
    · obtain ⟨z, hz, rfl⟩ := h
      have int := Kint z hz
      obtain ⟨v₀, rfl⟩ := (dL z int).surjective v
      rw [G₁h τ z hz, G₁h τ z hz, map_left]
      have k₁ := (Sf τ z hz).apply_proj z v₀ w u
      rw [hSf] at k₁
      exact k₁
    · rw [G₂h τ y h]
      exact (Q.outMap (halfPath ic τ)).apply_proj y v w u
  have bj : ∀ τ y, BijOn (Gh τ y) {p | η.proj (ψ₁ y) p.2.1 = p.2.1} univ := by
    intro τ y
    by_cases h : y ∈ C₁
    · obtain ⟨z, hz, rfl⟩ := h
      have int := Kint z hz
      have e : Gh τ (left z) = (show ((Fin (N + 1) → ℝ) × (Fin η.amb → ℝ) × (Fin (t + k) → ℝ)) →L[ℝ]
          (Fin (N + 1) → ℝ) × (Fin η.rank → ℝ) × (Fin (t + k) → ℝ) from
            (Sf τ z hz).toFun z).comp ((dL z int).symm.toContinuousLinearMap.prodMap
              (ContinuousLinearMap.id ℝ _)) := by
        refine ContinuousLinearMap.ext fun p => ?_
        obtain ⟨v, b, u⟩ := p
        obtain ⟨v₀, rfl⟩ := (dL z int).surjective v
        refine (G₁h τ z hz v₀ b u).trans ?_
        change _ = (show ((Fin (N + 1) → ℝ) × (Fin η.amb → ℝ) × (Fin (t + k) → ℝ)) →L[ℝ]
          (Fin (N + 1) → ℝ) × (Fin η.rank → ℝ) × (Fin (t + k) → ℝ) from
            (Sf τ z hz).toFun z) ((dL z int).symm (dL z int v₀), b, u)
        rw [(dL z int).symm_apply_apply]
        exact (DFunLike.congr_fun (hSf τ z hz) _).symm
      rw [e, map_left]
      exact bijOn_comp_prodMap (L := (dL z int).symm.toContinuousLinearMap) (dL z int).symm.bijective
        (η.proj (fold (Pm₁ z))) ((Sf τ z hz).bijOn z)
    · rw [G₂h τ y h]
      exact (Q.outMap (halfPath ic τ)).bijOn y
  have cont : Continuous fun p : unitInterval × TangentBundle (manifoldModel (N + 1)) V₁.carrier ×
      (Fin η.amb → ℝ) × (Fin (t + k) → ℝ) => Gh p.1 p.2.1.proj (p.2.1.2, p.2.2) := by
    have pc₁ : Continuous fun p : unitInterval × TangentBundle (manifoldModel (N + 1)) V₁.carrier ×
        (Fin η.amb → ℝ) × (Fin (t + k) → ℝ) => p.2.1.proj :=
      (FiberBundle.continuous_proj _ _).comp (continuous_fst.comp continuous_snd)
    refine continuous_of_isClosed_cover (s := (fun p => p.2.1.proj) ⁻¹' C₁)
      (t := (fun p => p.2.1.proj) ⁻¹' D₂) (C₁c.preimage pc₁) (D₂c.preimage pc₁)
      (eq_univ_of_forall fun p => cover p.2.1.proj) ?_ ?_
    · refine continuousOn_of_local fun p₀ hp₀ => ?_
      obtain ⟨x₀, hx₀, e₀⟩ := hp₀
      replace e₀ : left x₀ = p₀.2.1.proj := e₀
      have int₀ := Kint x₀ hx₀
      set σ := (left_local x₀ int₀).localInverse with hσ
      have σm : p₀.2.1.proj ∈ σ.source := e₀ ▸ (left_local x₀ int₀).localInverse_mem_source
      have σw : σ p₀.2.1.proj = x₀ := by
        rw [← e₀]
        exact (left_local x₀ int₀).localInverse_left_inv (left_local x₀ int₀).localInverse_mem_target
      set tm : TangentBundle (manifoldModel (N + 1)) V₁.carrier →
          TangentBundle (manifoldModel (N + 1)) V'.carrier :=
        tangentMapWithin (manifoldModel (N + 1)) (manifoldModel (N + 1)) σ σ.source with htm
      have So : IsOpen ((fun p : unitInterval × TangentBundle (manifoldModel (N + 1)) V₁.carrier ×
          (Fin η.amb → ℝ) × (Fin (t + k) → ℝ) => p.2.1.proj) ⁻¹' σ.source) :=
        σ.open_source.preimage pc₁
      have tmc : ContinuousAt (fun p : unitInterval × TangentBundle (manifoldModel (N + 1))
          V₁.carrier × (Fin η.amb → ℝ) × (Fin (t + k) → ℝ) => tm p.2.1) p₀ := by
        have h := (left_local x₀ int₀).contMDiffOn_localInverse.continuousOn_tangentMapWithin
          (by simp) σ.open_source.uniqueMDiffOn
        exact (h.comp (continuous_fst.comp continuous_snd).continuousOn fun p hp => hp
          ).continuousAt (So.mem_nhds σm)
      have xc : ContinuousAt (fun p : unitInterval × TangentBundle (manifoldModel (N + 1))
          V₁.carrier × (Fin η.amb → ℝ) × (Fin (t + k) → ℝ) => (tm p.2.1).proj) p₀ :=
        ContinuousAt.comp (FiberBundle.continuous_proj _ _).continuousAt tmc
      have xc₀ : (tm p₀.2.1).proj = x₀ := σw
      have qc : ContinuousAt (fun p : unitInterval × TangentBundle (manifoldModel (N + 1))
          V₁.carrier × (Fin η.amb → ℝ) × (Fin (t + k) → ℝ) =>
          (A₀.stabilize k).inverse (Pm₁ (tm p.2.1).proj)
            ((A₀.stabilize k).shift (Pm₁ (tm p.2.1).proj) p.2.2.1, p.2.2.2)) p₀ := by
        have b : ContinuousAt (fun p : unitInterval × TangentBundle (manifoldModel (N + 1))
            V₁.carrier × (Fin η.amb → ℝ) × (Fin (t + k) → ℝ) => Pm₁ (tm p.2.1).proj) p₀ :=
          ContinuousAt.comp Pm₁.continuous.continuousAt xc
        exact ((A₀.stabilize k).inverse.continuous.continuousAt.comp b).clm_apply
          ((((A₀.stabilize k).shift.continuous.continuousAt.comp b).clm_apply
            (continuous_fst.comp (continuous_snd.comp continuous_snd)).continuousAt).prodMk
            (continuous_snd.comp (continuous_snd.comp continuous_snd)).continuousAt)
      set z : unitInterval × TangentBundle (manifoldModel (N + 1)) V₁.carrier ×
          (Fin η.amb → ℝ) × (Fin (t + k) → ℝ) →
          (Fin (N + 1) → ℝ) × (Fin ξ.rank → ℝ) × (Fin (s + k) → ℝ) := fun p =>
        (Φ p.1).toFun (tm p.2.1).proj ((tm p.2.1).2,
          ((A₀.stabilize k).inverse (Pm₁ (tm p.2.1).proj)
            ((A₀.stabilize k).shift (Pm₁ (tm p.2.1).proj) p.2.2.1, p.2.2.2)).1,
          ((A₀.stabilize k).inverse (Pm₁ (tm p.2.1).proj)
            ((A₀.stabilize k).shift (Pm₁ (tm p.2.1).proj) p.2.2.1, p.2.2.2)).2) with hz
      have zc : ContinuousAt z p₀ := by
        have h : ContinuousAt (fun p : unitInterval × TangentBundle (manifoldModel (N + 1))
            V₁.carrier × (Fin η.amb → ℝ) × (Fin (t + k) → ℝ) => (p.1, tm p.2.1,
              ((A₀.stabilize k).inverse (Pm₁ (tm p.2.1).proj)
                ((A₀.stabilize k).shift (Pm₁ (tm p.2.1).proj) p.2.2.1, p.2.2.2)).1,
              ((A₀.stabilize k).inverse (Pm₁ (tm p.2.1).proj)
                ((A₀.stabilize k).shift (Pm₁ (tm p.2.1).proj) p.2.2.1, p.2.2.2)).2)) p₀ :=
          continuous_fst.continuousAt.prodMk (tmc.prodMk (qc.fst.prodMk qc.snd))
        exact Φc.continuousAt.comp h
      have frc : ContinuousAt (fun p : unitInterval × TangentBundle (manifoldModel (N + 1))
          V₁.carrier × (Fin η.amb → ℝ) × (Fin (t + k) → ℝ) => Fr (c.upper (tm p.2.1).proj)) p₀ := by
        have h : ContinuousAt (fun p : unitInterval × TangentBundle (manifoldModel (N + 1))
            V₁.carrier × (Fin η.amb → ℝ) × (Fin (t + k) → ℝ) => c.upper (tm p.2.1).proj) p₀ :=
          ContinuousAt.comp c.upper_isSmoothEmbedding.isEmbedding.continuous.continuousAt xc
        have at₀ : ContinuousAt Fr (c.upper (tm p₀.2.1).proj) := by
          rw [xc₀]
          exact Frc _ (good_up x₀ int₀)
        exact ContinuousAt.comp (g := Fr) at₀ h
      set E : unitInterval × TangentBundle (manifoldModel (N + 1)) V₁.carrier ×
          (Fin η.amb → ℝ) × (Fin (t + k) → ℝ) →
          (Fin (N + 1) → ℝ) × (Fin η.rank → ℝ) × (Fin (t + k) → ℝ) := fun p =>
        (Fr (c.upper (tm p.2.1).proj) (z p).1,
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
      replace e : left x = p.2.1.proj := e
      have pr : p.2.1.proj ∈ σ.source := hp
      have int := Kint x hx
      have ex : σ p.2.1.proj = x :=
        left_inj (((left_local x₀ int₀).localInverse_right_inv pr).trans e.symm)
      have σd : MDifferentiableAt (manifoldModel (N + 1)) (manifoldModel (N + 1)) σ
          p.2.1.proj := ((left_local x₀ int₀).contMDiffOn_localInverse.contMDiffAt
        (σ.open_source.mem_nhds pr)).mdifferentiableAt hn
      have ds : (show Fin (N + 1) → ℝ from
          mfderiv (manifoldModel (N + 1)) (manifoldModel (N + 1)) σ p.2.1.proj p.2.1.2) =
          (dL x int).symm p.2.1.2 := by
        refine (dL x int).injective (Eq.trans ?_ ((dL x int).apply_symm_apply _).symm)
        refine (hdL x int _).trans ?_
        have ld : MDifferentiableAt (manifoldModel (N + 1)) (manifoldModel (N + 1)) left
            (σ p.2.1.proj) := by
          rw [ex]
          exact (left_local x int).mdifferentiableAt hn
        have c₃ := mfderiv_comp p.2.1.proj ld σd
        have ev : left ∘ σ =ᶠ[𝓝 p.2.1.proj] id := by
          filter_upwards [σ.open_source.mem_nhds pr] with z hz
          exact (left_local x₀ int₀).localInverse_right_inv hz
        rw [ev.mfderiv_eq, mfderiv_id] at c₃
        have k₃ := DFunLike.congr_fun c₃ p.2.1.2
        have gen : ∀ x', σ p.2.1.proj = x' → ∀ v : Fin (N + 1) → ℝ,
            (show Fin (N + 1) → ℝ from
              mfderiv (manifoldModel (N + 1)) (manifoldModel (N + 1)) left (σ p.2.1.proj) v) =
            mfderiv (manifoldModel (N + 1)) (manifoldModel (N + 1)) left x' v := by
          rintro x' rfl v
          rfl
        exact (gen x ex _).symm.trans k₃.symm
      have tm₁ : tm p.2.1 = ⟨x, (dL x int).symm p.2.1.2⟩ := by
        refine (tangentMapWithin_eq_tangentMap (σ.open_source.uniqueMDiffOn _ pr) σd).trans ?_
        exact TotalSpace.ext ex (heq_of_eq ds)
      change Gh p.1 p.2.1.proj (p.2.1.2, p.2.2) = E p
      have gG : Gh p.1 p.2.1.proj (p.2.1.2, p.2.2) =
          (A₀.stabilize k).shiftMap Pm₁ (Φ p.1) (fun _ => Fr (c.upper x)) x
            ((dL x int).symm p.2.1.2, p.2.2) := by
        have gen : ∀ y, left x = y → ∀ w : Fin (N + 1) → ℝ,
            Gh p.1 y (w, p.2.2) = Gh p.1 (left x) (dL x int ((dL x int).symm w), p.2.2) := by
          rintro y rfl w
          exact congrArg (fun z => Gh p.1 (left x) (z, p.2.2)) (dLs x int w)
        exact (gen _ e p.2.1.2).trans
          (G₁h p.1 x hx ((dL x int).symm p.2.1.2) p.2.2.1 p.2.2.2)
      rw [gG]
      simp only [hE, hz]
      rw [tm₁]
      rfl
    · set qv : unitInterval × TangentBundle (manifoldModel (N + 1)) V₁.carrier ×
          (Fin η.amb → ℝ) × (Fin (t + k) → ℝ) →
          (Fin (N + 1) → ℝ) × (Fin η.rank → ℝ) × (Fin (t + k) → ℝ) := fun p =>
        (show ((Fin (N + 1) → ℝ) × (Fin η.amb → ℝ) × (Fin (t + k) → ℝ)) →L[ℝ]
          (Fin (N + 1) → ℝ) × (Fin η.rank → ℝ) × (Fin (t + k) → ℝ) from
            Q.toFun p.2.1.proj) (p.2.1.2, p.2.2) with hqv
      have c₀ : Continuous qv := Q.continuous.comp (continuous_snd : Continuous fun p :
        unitInterval × TangentBundle (manifoldModel (N + 1)) V₁.carrier × (Fin η.amb → ℝ) ×
          (Fin (t + k) → ℝ) => p.2)
      have c₁ : Continuous fun p : unitInterval × TangentBundle (manifoldModel (N + 1))
          V₁.carrier × (Fin η.amb → ℝ) × (Fin (t + k) → ℝ) =>
          (show ((Fin (N + 1) → ℝ) × (Fin η.amb → ℝ) × (Fin (t + k) → ℝ)) →L[ℝ]
            (Fin (N + 1) → ℝ) × (Fin η.rank → ℝ) × (Fin (t + k) → ℝ) from
              (Q.outMap (halfPath ic p.1)).toFun p.2.1.proj) (p.2.1.2, p.2.2) :=
        (c₀.fst.prodMk (c₀.snd.fst.prodMk
          ((continuous_halfPath ic).comp (continuous_fst.prodMk c₀.snd.snd)))).congr fun p =>
          (outMap_toFun_apply Q (halfPath ic p.1) p.2.1.proj p.2.1.2 p.2.2.1 p.2.2.2).symm
      refine c₁.continuousOn.congr fun p hp => ?_
      exact off p.1 _ hp p.2.1.2 p.2.2.1 p.2.2.2
  obtain ⟨H, hH⟩ : ∃ H : unitInterval →
      StableFraming (manifoldModel (N + 1)) (η.pullback ψ₁) (t + k), ∀ τ y, (H τ).toFun y = Gh τ y :=
    ⟨fun τ => {
      toFun := Gh τ
      continuous := cont.comp (continuous_const (y := τ) |>.prodMk continuous_id)
      apply_proj := apj τ
      bijOn := bj τ }, fun _ _ => rfl⟩
  have H0 : H 0 = Q := by
    refine StableFraming.ext_toFun fun y p => ?_
    obtain ⟨v, b, u⟩ := p
    change Fin (N + 1) → ℝ at v
    change Fin η.amb → ℝ at b
    refine (DFunLike.congr_fun (hH 0 y) _).trans ?_
    by_cases h : y ∈ C₁
    · obtain ⟨w, hw, rfl⟩ := h
      have int := Kint w hw
      obtain ⟨v₀, rfl⟩ := (dL w int).surjective v
      refine (G₁h 0 w hw v₀ b u).trans ?_
      rw [Φ0]
      exact (Qleft w hw v₀ b u).symm
    · refine (DFunLike.congr_fun (G₂h 0 y h) _).trans ?_
      refine (outMap_toFun_apply Q (halfPath ic 0) y v b u).trans ?_
      rw [halfPath_zero]
  have H1 : H 1 = F'.extendTo (t + k) le₂ := by
    refine StableFraming.ext_toFun fun y p => ?_
    obtain ⟨v, b, u⟩ := p
    change Fin (N + 1) → ℝ at v
    change Fin η.amb → ℝ at b
    refine (DFunLike.congr_fun (hH 1 y) _).trans ?_
    by_cases h : y ∈ C₁
    · obtain ⟨w, hw, rfl⟩ := h
      have int := Kint w hw
      obtain ⟨v₀, rfl⟩ := (dL w int).surjective v
      set G₁ := ((A₀.stabilize j).stabilize 1).shiftFraming Pm₁ FK (fun _ => Fr (c.upper w))
        continuous_const (fun _ => fb w hw) with hG₁
      have hG : ∀ (v : Fin (N + 1) → ℝ) (b : Fin η.amb → ℝ) (u : Fin (t + (j + 1)) → ℝ),
          (show ((Fin (N + 1) → ℝ) × (Fin η.amb → ℝ) × (Fin (t + (j + 1)) → ℝ)) →L[ℝ]
            (Fin (N + 1) → ℝ) × (Fin η.rank → ℝ) × (Fin (t + (j + 1)) → ℝ) from G₁.toFun w)
              (v, b, u) =
          (A₀.stabilize (j + 1)).shiftMap Pm₁ FK (fun _ => Fr (c.upper w)) w (v, b, u) :=
        fun v b u => shiftMap_stabilize_succ A₀ Pm₁ j FK (fun _ => Fr (c.upper w)) w v b u
      have intU : ∀ (v : Fin (N + 1) → ℝ) (b : Fin η.amb → ℝ) (c₁ : Fin (t + j + 1) → ℝ),
          (show ((Fin (N + 1) → ℝ) × (Fin η.amb → ℝ) × (Fin (t + j + 1) → ℝ)) →L[ℝ]
              (Fin (N + 1) → ℝ) × (Fin η.rank → ℝ) × (Fin (t + j + 1) → ℝ) from
                F'.toFun (left w))
            (mfderiv (manifoldModel (N + 1)) (manifoldModel (N + 1)) left w v, b, c₁) =
          (show ((Fin (N + 1) → ℝ) × (Fin η.amb → ℝ) × (Fin (t + j + 1) → ℝ)) →L[ℝ]
              (Fin (N + 1) → ℝ) × (Fin η.rank → ℝ) × (Fin (t + j + 1) → ℝ) from G₁.toFun w)
            (v, b, c₁) := fun v b c₁ =>
        pasteUpper_left A₀ tp left F ψ Pm₁ Fup K inw' FK hFK Fr G Gg In F' hF' w
          (good_up w int) upl (fb w hw) v (dup w int v) (Inl w hw) b c₁
      have t₁ := extendTo_transport (η := η.pullback (fold.comp Pm₁)) (η' := η.pullback ψ₁)
        (I := manifoldModel (N + 1)) (I' := manifoldModel (N + 1)) G₁ F' le₂ w (left w)
        (show (Fin (N + 1) → ℝ) →L[ℝ] (Fin (N + 1) → ℝ) from
          mfderiv (manifoldModel (N + 1)) (manifoldModel (N + 1)) left w) id id
        (fun v b u => (intU v b u).symm) v₀ b u
      dsimp only [id] at t₁
      have t₂ := (show _ = _ from t₁).trans (congrArg (fun z : Fin (N + 1) → ℝ =>
        (show ((Fin (N + 1) → ℝ) × (Fin η.amb → ℝ) × (Fin (t + k) → ℝ)) →L[ℝ]
          (Fin (N + 1) → ℝ) × (Fin η.rank → ℝ) × (Fin (t + k) → ℝ) from
            (F'.extendTo (t + k) le₂).toFun (left w)) (z, b, u)) (hdL w int v₀).symm)
      refine (G₁h 1 w hw v₀ b u).trans (Eq.trans ?_ t₂)
      rw [Φ1]
      exact shiftMap_extendTo A₀ Pm₁ (j + 1) k hjk FK (Fr (c.upper w)) (fb w hw) w G₁ hG _ b u
    · have hy : y ∈ D₂ := (cover y).resolve_left h
      obtain ⟨bb, hbb, rfl⟩ := hy
      have m₂ : ∀ a : TR.complement,
          (show (cylinder W).carrier from (a.1, 1)) ∈ tp.trace.tube.complement := by
        rintro a ⟨p, hp⟩
        have k : tp.trace.tube.toFun (p, SmoothCobordism.halfSpaceOrigin (r + 1 + 1)) =
            (a.1, 1) := hp
        rw [tp.trace.tube_apply] at k
        exact a.2 ⟨p, (Prod.ext_iff.1 k).1⟩
      have so := sR.old_isSmoothOpenEmbedding.isLocalDiffeomorph
      have farU : ∀ (v : Fin (N + 1) → ℝ) (b : Fin η.amb → ℝ) (c₁ : Fin (t + j + 1) → ℝ),
          (show ((Fin (N + 1) → ℝ) × (Fin η.amb → ℝ) × (Fin (t + j + 1) → ℝ)) →L[ℝ]
              (Fin (N + 1) → ℝ) × (Fin η.rank → ℝ) × (Fin (t + j + 1) → ℝ) from
                (((Rf.stabilize j).stabilize 1).outMap
                  (halfPath (⟨t + j, Nat.lt_succ_self _⟩ : Fin (t + j + 1)) 1)).toFun bb.1)
            (v, b, c₁) =
          (show ((Fin (N + 1) → ℝ) × (Fin η.amb → ℝ) × (Fin (t + j + 1) → ℝ)) →L[ℝ]
              (Fin (N + 1) → ℝ) × (Fin η.rank → ℝ) × (Fin (t + j + 1) → ℝ) from
                F'.toFun (sR.old bb))
            (mfderiv (manifoldModel (N + 1)) (manifoldModel (N + 1)) sR.old bb v, b, c₁) :=
        pasteUpper_far tp ψ Rf G Gf e0 he0 he0s In F' hF' bb hbb
          ((Inr bb hbb).trans (Nfar bb hbb))
      refine (DFunLike.congr_fun (G₂h 1 _ h) _).trans ?_
      exact farExtend ψ₁ Rf F₁ F' le₁ le₂ jk bb.1 (sR.old bb)
        (show (Fin (N + 1) → ℝ) →L[ℝ] (Fin (N + 1) → ℝ) from
          mfderiv (manifoldModel (N + 1)) (manifoldModel (N + 1)) sR.old bb)
        (fun v => ((so bb).mfderivToContinuousLinearEquiv hn).surjective v)
        (fun v b u => (framing_old bb hbb v b u).symm) (fun v b u => farU v b u) v b u
  refine (StableFraming.stablyHomotopic_iff F₁ F').2 ⟨t + k, le₁, le₂, H, H0, H1, ?_⟩
  refine cont.congr fun p => ?_
  exact (DFunLike.congr_fun (hH p.1 _) _).symm

end Novikov.WallSurgery.Tori
