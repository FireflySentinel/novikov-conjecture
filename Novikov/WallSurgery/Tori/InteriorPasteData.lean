module

public import Novikov.WallSurgery.Tori.InteriorPasteManifold
public import Novikov.WallSurgery.Tori.AlignParts
public import Novikov.WallSurgery.Tori.FramingTransport
public import Novikov.WallSurgery.Realization.FramingHomotopy
public import Novikov.WallSurgery.Realization.CornerData
public import Novikov.WallSurgery.Normal.Frame

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace Bundle
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Tori

open _root_.Novikov.SmoothCobordism (CompactManifold SurgeryTube Surgery HandleSphere openUnitBall)
open _root_.Novikov.WallSurgery.Normal (NormalMap ProjectionBundle StableFraming appendStab)
open _root_.Novikov.WallSurgery.Even (BundleOrientation IsNormalFrame)
open _root_.Novikov.WallSurgery.Odd (detSign)

def reindexStab {a b : ℕ} (h : a = b) : (Fin a → ℝ) ≃L[ℝ] (Fin b → ℝ) :=
  (LinearEquiv.funCongrLeft ℝ ℝ (finCongr h.symm)).toContinuousLinearEquiv

theorem shiftRegroup_eq_iff {a b s t : ℕ} (h : a + s = b + t) (r : Fin a → ℝ) (c : Fin s → ℝ)
    (r' : Fin b → ℝ) (c' : Fin t → ℝ) :
    shiftRegroup h (r, c) = (r', c') ↔ Fin.append r c = Fin.append r' c' ∘ Fin.cast h := by
  change (appendStab b t).symm (appendStab a s (r, c) ∘ Fin.cast h.symm) = (r', c') ↔ _
  refine ((appendStab b t).toLinearEquiv.symm_apply_eq).trans ?_
  change appendStab a s (r, c) ∘ Fin.cast h.symm = appendStab b t (r', c') ↔ _
  rw [appendStab_eq_append, appendStab_eq_append]
  dsimp only
  constructor
  · intro e
    rw [← e]
    rfl
  · intro e
    rw [e]
    rfl

theorem append_comp_cast_right {a s t : ℕ} (h : t = s) (r : Fin a → ℝ) (c : Fin s → ℝ) :
    Fin.append r (c ∘ Fin.cast h) =
      Fin.append r c ∘ Fin.cast (congrArg (a + ·) h) := by
  subst h
  rfl

theorem append_injective_pair {a s : ℕ} {r r' : Fin a → ℝ} {c c' : Fin s → ℝ}
    (h : Fin.append r c = Fin.append r' c') : r = r' ∧ c = c' := by
  have h' : appendStab a s (r, c) = appendStab a s (r', c') := by
    rw [appendStab_eq_append, appendStab_eq_append]
    exact h
  exact Prod.ext_iff.1 ((appendStab a s).injective h')

def NormalPastedSide.transport {k n : ℕ} {ξ η : ProjectionBundle (Target (k + 1) n)}
    {P : NormalMap.{0} ξ (k + 1 + n)} {R : NormalMap.{0} η (k + 1 + n)}
    (L : NormalPastedSide P R) :
    TransportData ξ η L.fold (P.stab + L.framingIso.extra) R.stab where
  coefficient := L.coefficient
  bundleMap := ⟨fun x => ((ContinuousLinearMap.id ℝ (Fin L.coefficient.amb → ℝ)).prodMap
      (reindexStab L.stab_eq.symm).toContinuousLinearMap).comp
    ((L.framingIso.bundleMap x).comp
      ((ξ.proj x).prodMap (ContinuousLinearMap.id ℝ (Fin (P.stab + L.framingIso.extra) → ℝ)))),
    continuous_const.clm_comp (L.framingIso.bundleMap.continuous.clm_comp
      ((ContinuousLinearMap.prodMapL ℝ (Fin ξ.amb → ℝ) (Fin ξ.amb → ℝ)
        (Fin (P.stab + L.framingIso.extra) → ℝ) (Fin (P.stab + L.framingIso.extra) → ℝ)).continuous.comp
          (ξ.proj.continuous.prodMk continuous_const)))⟩
  bijOn_bundleMap x := by
    have hb := L.framingIso.bijOn_bundleMap x
    have ha : BijOn (fun p : (Fin L.coefficient.amb → ℝ) × (Fin L.stab → ℝ) =>
        (p.1, reindexStab L.stab_eq.symm p.2))
        {p | L.coefficient.proj x p.1 = p.1} {p | L.coefficient.proj x p.1 = p.1} := by
      refine ⟨fun p hp => hp, fun p _ q _ h => ?_, fun q hq => ?_⟩
      · obtain ⟨e1, e2⟩ := Prod.ext_iff.1 h
        exact Prod.ext e1 ((reindexStab L.stab_eq.symm).injective e2)
      · exact ⟨(q.1, (reindexStab L.stab_eq.symm).symm q.2), hq,
          Prod.ext rfl ((reindexStab L.stab_eq.symm).apply_symm_apply q.2)⟩
    refine (ha.comp hb).congr fun p hp => ?_
    have e : ξ.proj x p.1 = p.1 := hp
    change _ = (ContinuousLinearMap.id ℝ (Fin L.coefficient.amb → ℝ)).prodMap
      (reindexStab L.stab_eq.symm).toContinuousLinearMap
        (L.framingIso.bundleMap x (ξ.proj x p.1, p.2))
    rw [e]
    rfl
  rank_add := by
    have h1 := L.framingIso.rank_add
    have h2 := L.stab_eq
    omega
  shift := L.shift
  bijOn_shift := L.bijOn_shift
  proj_shift := L.proj_shift
  rank_eq := L.rank_eq

theorem NormalPastedSide.transport_bundleMap_apply {k n : ℕ}
    {ξ η : ProjectionBundle (Target (k + 1) n)} {P : NormalMap.{0} ξ (k + 1 + n)}
    {R : NormalMap.{0} η (k + 1 + n)} (L : NormalPastedSide P R) (x : Target (k + 1) n)
    (w : Fin ξ.amb → ℝ) (c : Fin (P.stab + L.framingIso.extra) → ℝ) (hw : ξ.proj x w = w) :
    L.transport.bundleMap x (w, c) =
      ((L.framingIso.bundleMap x (w, c)).1,
        reindexStab L.stab_eq.symm (L.framingIso.bundleMap x (w, c)).2) := by
  change (ContinuousLinearMap.id ℝ (Fin L.coefficient.amb → ℝ)).prodMap
    (reindexStab L.stab_eq.symm).toContinuousLinearMap
      (L.framingIso.bundleMap x (ξ.proj x w, c)) = _
  rw [hw]
  rfl

theorem NormalPastedSide.framing_eq_transport {k n : ℕ}
    {ξ η : ProjectionBundle (Target (k + 1) n)} {P : NormalMap.{0} ξ (k + 1 + n)}
    {R : NormalMap.{0} η (k + 1 + n)} (L : NormalPastedSide P R) (a : P.manifold)
    (v : Fin (k + 1 + n) → ℝ) (x : Fin L.coefficient.amb → ℝ) (u : Fin R.stab → ℝ) :
    let y := L.transport.coefficientMap P.map L.framingIso.middle a (v, x, u)
    L.framing.toFun a (v, x, u ∘ Fin.cast L.stab_eq.symm) =
      (y.1, y.2.1, y.2.2 ∘ Fin.cast L.stab_eq.symm) := by
  intro y
  set q := L.coefficient.proj (P.map a) x with hq
  have hqq : L.coefficient.proj (P.map a) q = q :=
    DFunLike.congr_fun (L.coefficient.idem (P.map a)) x
  have e1 : L.framing.toFun a (v, q, u ∘ Fin.cast L.stab_eq.symm) =
      L.framing.toFun a (v, x, u ∘ Fin.cast L.stab_eq.symm) :=
    L.framing.apply_proj a v x _
  have e2 : L.transport.coefficientMap P.map L.framingIso.middle a (v, q, u) = y :=
    L.transport.coefficientMap_proj P.map L.framingIso.middle a v x u
  refine e1.symm.trans ?_
  obtain ⟨h1, h2⟩ := L.transport.bundleMap_inverse (P.map a) (q, u) hqq
  set p := L.transport.inverse (P.map a) (q, u) with hp
  rw [show p = (p.1, p.2) from rfl, L.transport_bundleMap_apply _ _ _ h1] at h2
  obtain ⟨h3, h4⟩ := Prod.ext_iff.1 h2
  have h5 : L.framingIso.bundleMap (P.map a) (p.1, p.2) =
      (q, u ∘ Fin.cast L.stab_eq.symm) := by
    refine Prod.ext h3 (funext fun i => ?_)
    have := congrFun h4 (Fin.cast L.stab_eq.symm i)
    exact this
  have h6 := L.framingIso.framing_bundleMap a v p.1 p.2
  dsimp only at h6
  rw [h5] at h6
  obtain ⟨h7, h8⟩ := h6
  have h9 : y = ((TransportData.framingMap P.map L.framingIso.middle a (v, p.1, p.2)).1,
      L.transport.regroup
        (TransportData.framingMap P.map L.framingIso.middle a (v, p.1, p.2)).2) := by
    rw [← e2]
    exact L.transport.coefficientMap_apply P.map L.framingIso.middle a v q u
  set z := TransportData.framingMap P.map L.framingIso.middle a (v, p.1, p.2) with hz
  set r := L.transport.regroup z.2 with hr
  have h10 := (shiftRegroup_eq_iff L.transport.rank_add z.2.1 z.2.2 r.1 r.2).1 rfl
  rw [h9]
  refine Prod.ext h7 ?_
  set z' := L.framing.toFun a (v, q, u ∘ Fin.cast L.stab_eq.symm) with hz'
  have h11 : Fin.append z'.2.1 z'.2.2 =
      Fin.append r.1 (r.2 ∘ Fin.cast L.stab_eq.symm) := by
    rw [append_comp_cast_right]
    refine h8.trans ?_
    change Fin.append z.2.1 z.2.2 ∘ _ = _
    rw [h10]
    rfl
  obtain ⟨h12, h13⟩ := append_injective_pair h11
  exact Prod.ext h12 h13

theorem NormalPastedSide.framing_incl_transport {k n : ℕ}
    {ξ η : ProjectionBundle (Target (k + 1) n)} {P : NormalMap.{0} ξ (k + 1 + n)}
    {R : NormalMap.{0} η (k + 1 + n)} (L : NormalPastedSide P R) (a : P.manifold)
    (ha : a ∉ (manifoldModel (k + 1 + n)).boundary P.manifold)
    (v : Fin (k + 1 + n) → ℝ) (b : Fin η.amb → ℝ) (u : Fin R.stab → ℝ) :
    (show ((Fin (k + 1 + n) → ℝ) × (Fin η.amb → ℝ) × (Fin R.stab → ℝ)) →L[ℝ]
        (Fin (k + 1 + n) → ℝ) × (Fin η.rank → ℝ) × (Fin R.stab → ℝ) from
      R.framing.toFun (L.incl a))
        (mfderiv (manifoldModel (k + 1 + n)) (manifoldModel (k + 1 + n)) L.incl a v, b, u) =
      L.transport.shiftMap P.map L.framingIso.middle (fun w => L.frame (1, w)) a (v, b, u) := by
  have h := L.framing_incl a ha v b u
  dsimp only at h
  rw [L.framing_eq_transport a v (L.shift (P.map a) b) u] at h
  exact h

def TransportData.pastingIso {k n : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (ManifoldHalfSpace (k + 1 + n)) M]
    [IsManifold (manifoldModel (k + 1 + n)) ∞ M] {X : Type} [TopologicalSpace X]
    {ξ η : ProjectionBundle X} {fold : C(X, X)} {a t s : ℕ} (D : TransportData ξ η fold a t)
    (f : C(M, X)) (F : StableFraming (manifoldModel (k + 1 + n)) (ξ.pullback f) s)
    (M₀ : StableFraming (manifoldModel (k + 1 + n)) (ξ.pullback f) a) (e : ℕ) (he : s + e = a)
    (H : (F.stabilize e).Homotopic (M₀.extendTo (s + e) he.ge)) :
    FramingIso F (D.coefficientFraming f M₀) where
  extra := e
  middle := M₀.extendTo (s + e) he.ge
  homotopic := H
  rank_add := by
    have := D.rank_add
    omega
  bundleMap := ⟨fun x => (D.bundleMap x).comp ((ξ.proj x).prodMap
      (reindexStab he).toContinuousLinearMap),
    D.bundleMap.continuous.clm_comp
      ((ContinuousLinearMap.prodMapL ℝ (Fin ξ.amb → ℝ) (Fin ξ.amb → ℝ)
        (Fin (s + e) → ℝ) (Fin a → ℝ)).continuous.comp
          (ξ.proj.continuous.prodMk continuous_const))⟩
  bijOn_bundleMap x := by
    have h1 : BijOn (fun p : (Fin ξ.amb → ℝ) × (Fin (s + e) → ℝ) =>
        (p.1, reindexStab he p.2)) {p | ξ.proj x p.1 = p.1} {p | ξ.proj x p.1 = p.1} := by
      refine ⟨fun p hp => hp, fun p _ q _ h => ?_, fun q hq => ?_⟩
      · obtain ⟨e1, e2⟩ := Prod.ext_iff.1 h
        exact Prod.ext e1 ((reindexStab he).injective e2)
      · exact ⟨(q.1, (reindexStab he).symm q.2), hq,
          Prod.ext rfl ((reindexStab he).apply_symm_apply q.2)⟩
    refine ((D.bijOn_bundleMap x).comp h1).congr fun p hp => ?_
    have hp' : ξ.proj x p.1 = p.1 := hp
    change D.bundleMap x (p.1, reindexStab he p.2) =
      D.bundleMap x (ξ.proj x p.1, reindexStab he p.2)
    rw [hp']
  framing_bundleMap q v w u := by
    intro z p z'
    set c : Fin a → ℝ := reindexStab he u with hc
    set y := TransportData.framingMap f M₀ q (v, w, c) with hy
    have hz : z = (y.1, y.2.1, y.2.2 ∘ Fin.cast he) := by
      change (M₀.extendTo (s + e) he.ge).toFun q (v, w, u) = _
      rw [Normal.StableFraming.extendTo_apply]
      have ec : u ∘ Fin.castLE he.ge = c := rfl
      rw [ec]
      refine Prod.ext rfl (Prod.ext rfl (funext fun i => ?_))
      exact dite_eq_left (i.isLt.trans_le he.le)
    have hz' : z' = (y.1, D.regroup y.2) := by
      change D.coefficientMap f M₀ q (v, D.bundleMap (f q) (ξ.proj (f q) w, c)) = _
      exact D.coefficientMap_bundleMap f M₀ q v w c
    rw [hz, hz']
    refine ⟨rfl, ?_⟩
    have h := (shiftRegroup_eq_iff D.rank_add y.2.1 y.2.2 (D.regroup y.2).1
      (D.regroup y.2).2).1 rfl
    change Fin.append (D.regroup y.2).1 (D.regroup y.2).2 =
      Fin.append y.2.1 (y.2.2 ∘ Fin.cast he) ∘ _
    rw [append_comp_cast_right, h]
    rfl

theorem shiftRegroup_reindex {a b s s' t : ℕ} (h : a + s = b + t) (h' : a + s' = b + t)
    (hs : s' = s) (r : Fin a → ℝ) (c : Fin s → ℝ) :
    shiftRegroup h (r, c) = shiftRegroup h' (r, c ∘ Fin.cast hs) := by
  subst hs
  rfl

theorem NormalPastedSide.isShiftCompatible_pastingIso {k n : ℕ}
    {ξ η : ProjectionBundle (Target (k + 1) n)} {P : NormalMap.{0} ξ (k + 1 + n)}
    {R : NormalMap.{0} η (k + 1 + n)} (L : NormalPastedSide P R)
    (εξ : BundleOrientation (1 : FreeAbelian n →* ℤˣ) (targetCover (k + 1) n) ξ)
    (εη : BundleOrientation (1 : FreeAbelian n →* ℤˣ) (targetCover (k + 1) n) η)
    (hL : IsShiftCompatible L.fold L.framingIso.bundleMap L.shift L.framingIso.rank_add
      L.rank_eq εξ εη)
    (m s e : ℕ) (he : s + e = P.stab + L.framingIso.extra + m)
    (B : C(Target (k + 1) n, ((Fin ξ.amb → ℝ) × (Fin (s + e) → ℝ)) →L[ℝ]
      (Fin L.coefficient.amb → ℝ) × (Fin (R.stab + m) → ℝ)))
    (hB : ∀ x, B x = ((L.transport.stabilize m).bundleMap x).comp ((ξ.proj x).prodMap
      (reindexStab he).toContinuousLinearMap))
    (h₁ : ξ.rank + (s + e) = L.coefficient.rank + (R.stab + m)) :
    IsShiftCompatible L.fold B L.shift h₁ L.rank_eq εξ εη := by
  intro u u' h2 h3 βξ βη hβξ hβη M' hM'
  set x := (targetCover (k + 1) n).proj u with hx
  set D := L.transport with hD
  let Θ : ((Fin ξ.rank → ℝ) × (Fin (s + e) → ℝ)) ≃ₗ[ℝ]
      ((Fin ξ.rank → ℝ) × (Fin (P.stab + L.framingIso.extra) → ℝ)) × (Fin m → ℝ) :=
    ((LinearEquiv.refl ℝ (Fin ξ.rank → ℝ)).prodCongr
      ((reindexStab he).toLinearEquiv.trans
        (appendStab (P.stab + L.framingIso.extra) m).toLinearEquiv.symm)).trans
      (LinearEquiv.prodAssoc ℝ (Fin ξ.rank → ℝ) (Fin (P.stab + L.framingIso.extra) → ℝ)
        (Fin m → ℝ)).symm
  have hΘ : ∀ (a : (Fin ξ.rank → ℝ) × (Fin (P.stab + L.framingIso.extra) → ℝ))
      (c : Fin m → ℝ), Θ.symm (a, c) =
        (a.1, (reindexStab he).symm (appendStab (P.stab + L.framingIso.extra) m (a.2, c))) :=
    fun a c => rfl
  have hfix : ∀ r, ξ.proj x (βξ r) = βξ r := hβξ.2
  have hBval : ∀ (a : (Fin ξ.rank → ℝ) × (Fin (P.stab + L.framingIso.extra) → ℝ))
      (c : Fin m → ℝ), B x (βξ (Θ.symm (a, c)).1, (Θ.symm (a, c)).2) =
        ((L.framingIso.bundleMap x (βξ a.1, a.2)).1,
          appendStab R.stab m (reindexStab L.stab_eq.symm
            (L.framingIso.bundleMap x (βξ a.1, a.2)).2, c)) := by
    intro a c
    rw [hB, hΘ]
    change (D.stabilize m).bundleMap x (ξ.proj x (βξ a.1), reindexStab he
      ((reindexStab he).symm (appendStab (P.stab + L.framingIso.extra) m (a.2, c)))) = _
    rw [hfix, (reindexStab he).apply_symm_apply, D.stabilize_bundleMap,
      L.transport_bundleMap_apply x (βξ a.1) a.2 (hfix _)]
    rfl
  let N : ((Fin ξ.rank → ℝ) × (Fin (P.stab + L.framingIso.extra) → ℝ)) →ₗ[ℝ]
      (Fin L.coefficient.rank → ℝ) × (Fin L.stab → ℝ) :=
    (((LinearMap.fst ℝ (Fin L.coefficient.rank → ℝ) (Fin (R.stab + m) → ℝ)).prod
      (((reindexStab L.stab_eq).toLinearEquiv.toLinearMap).comp
        ((LinearMap.fst ℝ (Fin R.stab → ℝ) (Fin m → ℝ)).comp
          ((appendStab R.stab m).toLinearEquiv.symm.toLinearMap.comp
            (LinearMap.snd ℝ (Fin L.coefficient.rank → ℝ) (Fin (R.stab + m) → ℝ)))))).comp M').comp
      (Θ.symm.toLinearMap.comp
        (LinearMap.inl ℝ ((Fin ξ.rank → ℝ) × (Fin (P.stab + L.framingIso.extra) → ℝ))
          (Fin m → ℝ)))
  have hN : ∀ a, N a = ((M' (Θ.symm (a, 0))).1, reindexStab L.stab_eq
      ((appendStab R.stab m).symm (M' (Θ.symm (a, 0))).2).1) := fun a => rfl
  have hback : ∀ v : Fin L.stab → ℝ,
      reindexStab L.stab_eq (reindexStab L.stab_eq.symm v) = v := fun v => rfl
  have hGN : ∀ a, L.shift x (βη (LinearEquiv.funCongrLeft ℝ ℝ (finCongr L.rank_eq) (N a).1)) =
        (L.framingIso.bundleMap x (βξ a.1, a.2)).1 ∧
      (N a).2 = (L.framingIso.bundleMap x (βξ a.1, a.2)).2 := by
    intro a
    obtain ⟨h4, h5⟩ := hM' (Θ.symm (a, 0))
    rw [hBval] at h4 h5
    refine ⟨?_, ?_⟩
    · rw [hN]
      exact h4
    · rw [hN]
      change reindexStab L.stab_eq ((appendStab R.stab m).symm (M' (Θ.symm (a, 0))).2).1 = _
      rw [h5, (appendStab R.stab m).symm_apply_apply]
      exact hback _
  have hM : ∀ a c, M' (Θ.symm (a, c)) =
      ((N a).1, appendStab R.stab m (reindexStab L.stab_eq.symm (N a).2, c)) := by
    intro a c
    obtain ⟨h4, h5⟩ := hM' (Θ.symm (a, c))
    rw [hBval] at h4 h5
    refine Prod.ext ?_ ?_
    · have hfib : ∀ r, η.proj (L.fold x) (βη r) = βη r := by
        have hx' : (targetCover (k + 1) n).proj u' = L.fold x := h3
        rw [← hx']
        exact hβη.2
      have h6 := h4.trans (hGN a).1.symm
      have h7 := (L.bijOn_shift x).injOn (hfib _) (hfib _) h6
      exact (LinearEquiv.funCongrLeft ℝ ℝ (finCongr L.rank_eq)).injective (hβη.1 h7)
    · rw [h5, (hGN a).2]
  have hreg : ∀ a, D.regroup ((shiftRegroup L.framingIso.rank_add).symm (N a)) =
      ((N a).1, reindexStab L.stab_eq.symm (N a).2) := by
    intro a
    set w := (shiftRegroup L.framingIso.rank_add).symm (N a) with hw
    have h8 : shiftRegroup L.framingIso.rank_add (w.1, w.2) = ((N a).1, (N a).2) :=
      (shiftRegroup L.framingIso.rank_add).apply_symm_apply (N a)
    rw [shiftRegroup_eq_iff] at h8
    refine (shiftRegroup_eq_iff D.rank_add _ _ _ _).2 ?_
    refine h8.trans ?_
    change _ = Fin.append (N a).1 ((N a).2 ∘ Fin.cast L.stab_eq) ∘ _
    rw [append_comp_cast_right]
    rfl
  have hreg' : ∀ (a : (Fin ξ.rank → ℝ) × (Fin (P.stab + L.framingIso.extra) → ℝ))
      (c : Fin m → ℝ), shiftRegroup h₁ (Θ.symm (a, c)) =
      (D.stabilize m).regroup (a.1, appendStab (P.stab + L.framingIso.extra) m (a.2, c)) := by
    intro a c
    refine (shiftRegroup_reindex h₁ (D.stabilize m).rank_add he.symm _ _).trans ?_
    rfl
  have key : ∀ a c, Θ ((shiftRegroup h₁).symm (M' (Θ.symm (a, c)))) =
      ((shiftRegroup L.framingIso.rank_add).symm (N a), c) := by
    intro a c
    set w := (shiftRegroup L.framingIso.rank_add).symm (N a) with hw
    have h9 : shiftRegroup h₁ (Θ.symm (w, c)) = M' (Θ.symm (a, c)) := by
      rw [hreg', D.stabilize_regroup]
      change ((D.regroup (w.1, w.2)).1, appendStab R.stab m ((D.regroup (w.1, w.2)).2, c)) = _
      rw [Prod.mk.eta, hreg, hM]
      rfl
    rw [← h9, (shiftRegroup h₁).symm_apply_apply, Θ.apply_symm_apply]
  have hconj : Θ.toLinearMap ∘ₗ ((shiftRegroup h₁).symm.toLinearMap ∘ₗ M') ∘ₗ Θ.symm.toLinearMap =
      ((shiftRegroup L.framingIso.rank_add).symm.toLinearMap ∘ₗ N).prodMap LinearMap.id := by
    refine LinearMap.ext fun p => ?_
    exact key p.1 p.2
  have hdet : LinearMap.det ((shiftRegroup h₁).symm.toLinearMap ∘ₗ M') =
      LinearMap.det ((shiftRegroup L.framingIso.rank_add).symm.toLinearMap ∘ₗ N) := by
    rw [← LinearMap.det_conj _ Θ, hconj, LinearMap.det_prodMap, LinearMap.det_id, mul_one]
  rw [hdet]
  exact hL u u' h2 h3 βξ βη hβξ hβη N hGN

def tubeCutoffFun {N q r : ℕ} {V : CompactManifold.{0} (manifoldModel N)}
    (T : SurgeryTube V q r) (a : V) : unitInterval := by
  classical
  exact if h : a ∈ range T.toFun then projIcc (0 : ℝ) 1 zero_le_one (‖h.choose.2‖ - 2) else 1

theorem tubeCutoffFun_tube {N q r : ℕ} {V : CompactManifold.{0} (manifoldModel N)}
    (T : SurgeryTube V q r) (p : HandleSphere q × EuclideanSpace ℝ (Fin (r + 1))) :
    tubeCutoffFun T (T.toFun p) = projIcc (0 : ℝ) 1 zero_le_one (‖p.2‖ - 2) := by
  have h : T.toFun p ∈ range T.toFun := mem_range_self p
  have e : h.choose = p :=
    T.isSmoothOpenEmbedding.isOpenEmbedding.injective h.choose_spec
  unfold tubeCutoffFun
  rw [dite_eq_left h, e]

theorem tubeCutoffFun_of_notMem {N q r : ℕ} {V : CompactManifold.{0} (manifoldModel N)}
    (T : SurgeryTube V q r) {a : V} (h : a ∉ range T.toFun) : tubeCutoffFun T a = 1 := by
  unfold tubeCutoffFun
  rw [dite_eq_right h]

def tubeCutoff {N q r : ℕ} {V : CompactManifold.{0} (manifoldModel N)}
    (T : SurgeryTube V q r) : C(V, unitInterval) := by
  refine ⟨tubeCutoffFun T, continuous_iff_continuousAt.2 fun a => ?_⟩
  by_cases ha : a ∈ range T.toFun
  · obtain ⟨p, rfl⟩ := ha
    refine T.isSmoothOpenEmbedding.isOpenEmbedding.continuousAt_iff.1 ?_
    rw [show tubeCutoffFun T ∘ T.toFun = fun p => projIcc (0 : ℝ) 1 zero_le_one (‖p.2‖ - 2) from
      funext (tubeCutoffFun_tube T)]
    exact (continuous_projIcc.comp (continuous_snd.norm.sub continuous_const)).continuousAt
  · set K := T.toFun '' (univ ×ˢ closedBall 0 3) with hK
    have hKc : IsCompact K := (isCompact_univ.prod (isCompact_closedBall _ _)).image
      T.isSmoothOpenEmbedding.isOpenEmbedding.continuous
    have haK : a ∉ K := fun ⟨p, _, hp⟩ => ha ⟨p, hp⟩
    have h1 : ∀ b ∈ Kᶜ, tubeCutoffFun T b = 1 := by
      intro b hb
      by_cases hb' : b ∈ range T.toFun
      · obtain ⟨p, rfl⟩ := hb'
        have hp : 3 < ‖p.2‖ := by
          by_contra hp
          exact hb ⟨p, ⟨mem_univ _, mem_closedBall_zero_iff.2 (not_lt.1 hp)⟩, rfl⟩
        rw [tubeCutoffFun_tube]
        exact projIcc_of_right_le zero_le_one (by linarith)
      · exact tubeCutoffFun_of_notMem T hb'
    refine (continuousAt_const (y := (1 : unitInterval))).congr ?_
    filter_upwards [hKc.isClosed.isOpen_compl.mem_nhds haK] with b hb
    exact (h1 b hb).symm

theorem tubeCutoff_zero {N q r : ℕ} {V : CompactManifold.{0} (manifoldModel N)}
    (T : SurgeryTube V q r) (z : HandleSphere q) (v : EuclideanSpace ℝ (Fin (r + 1)))
    (hv : ‖v‖ ≤ 2) : tubeCutoff T (T.toFun (z, v)) = 0 := by
  refine (tubeCutoffFun_tube T (z, v)).trans ?_
  exact projIcc_of_le_left zero_le_one (by change ‖v‖ - 2 ≤ 0; linarith)

theorem tubeCutoff_one {N q r : ℕ} {V : CompactManifold.{0} (manifoldModel N)}
    (T : SurgeryTube V q r) (a : V) (ha : a ∉ range T.toFun) : tubeCutoff T a = 1 :=
  tubeCutoffFun_of_notMem T ha

theorem old_mem_boundary_iff {N q r : ℕ} {V W : CompactManifold.{0} (manifoldModel N)}
    {T : SurgeryTube V q r} (s : Surgery T W) (a : T.complement) :
    s.old a ∈ (manifoldModel N).boundary W ↔ a.1 ∈ (manifoldModel N).boundary V := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have old : (manifoldModel N).IsInteriorPoint (s.old a) ↔
      (manifoldModel N).IsInteriorPoint a.1 :=
    ((s.old_isSmoothOpenEmbedding.isLocalDiffeomorph a).isInteriorPoint_iff hn).symm.trans
      (manifoldModel N).isInteriorPoint_iff_isInteriorPoint_val
  exact ((manifoldModel N).isBoundaryPoint_iff_not_isInteriorPoint _).trans
    ((not_congr old).trans ((manifoldModel N).isBoundaryPoint_iff_not_isInteriorPoint _).symm)

end Novikov.WallSurgery.Tori
