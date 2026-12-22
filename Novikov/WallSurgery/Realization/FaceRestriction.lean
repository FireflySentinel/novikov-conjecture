module

public import Novikov.WallSurgery.Realization.CornerData
public import Novikov.WallSurgery.Realization.CornerTransfer
public import Novikov.WallSurgery.Realization.SideMain

@[expose] public section

noncomputable section

open Set Function Metric Filter Topology TopologicalSpace Module Bundle
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Realization

open Novikov.SmoothCobordism (CompactManifold closedModel cobordismModel RelativeCobordism)
open Novikov.SmoothCobordism.MorseExistence
open Novikov.WallSurgery.Normal

universe u v

def restructure {E H E' H' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    {I : ModelWithCorners ℝ E H} (W : CompactManifold.{u} I) (J : ModelWithCorners ℝ E' H')
    [ChartedSpace H' W.carrier] [IsManifold J ∞ W.carrier] : CompactManifold.{u} J where
  carrier := W.carrier
  topology := W.topology
  hausdorff := W.hausdorff
  secondCountable := W.secondCountable
  compact := W.compact

theorem exists_ambient {E H Z W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace Z] [ChartedSpace H Z]
    [IsManifold I ∞ Z] [TopologicalSpace W] [ChartedSpace H W] {A : Opens Z} {Λ : A → W}
    (hΛ : IsLocalDiffeomorph I I ∞ Λ) (z₀ : A) :
    ∃ h : Z → W, ∃ s : Set Z, IsOpen s ∧ z₀.1 ∈ s ∧ ContMDiffOn I I ∞ h s ∧
      IsLocalDiffeomorphAt I I ∞ h z₀.1 ∧
      ∀ z ∈ s, ∃ hz : z ∈ A, h z = Λ ⟨z, hz⟩ ∧ ∀ v : E,
        (show E from mfderiv I I h z v) = mfderiv I I Λ ⟨z, hz⟩ v := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have w := isLocalDiffeomorphAt_val (J := I) A z₀
  set σ := w.localInverse with hσ
  have back : σ z₀.1 = z₀ := w.localInverse_left_inv w.localInverse_mem_target
  refine ⟨Λ ∘ σ, σ.source, σ.open_source, w.localInverse_mem_source,
    hΛ.contMDiff.comp_contMDiffOn w.contMDiffOn_localInverse, ?_, fun z hz => ?_⟩
  · have h₁ : IsLocalDiffeomorphAt I I ∞ Λ (σ z₀.1) := by
      rw [back]
      exact hΛ z₀
    exact IsLocalDiffeomorphAt.comp (hf := w.localInverse_isLocalDiffeomorphAt) (hg := h₁)
  have v : (σ z).1 = z := w.localInverse_right_inv hz
  have zA : z ∈ A := v ▸ (σ z).2
  have e : σ z = ⟨z, zA⟩ := Subtype.ext v
  refine ⟨zA, congrArg Λ e, fun ζ => ?_⟩
  have σd : MDifferentiableAt I I σ z :=
    (w.contMDiffOn_localInverse.contMDiffAt (σ.open_source.mem_nhds hz)).mdifferentiableAt hn
  have c := mfderiv_comp z (show MDifferentiableAt I I Λ (σ z) from
    (hΛ _).mdifferentiableAt hn) σd
  have id' : (show E from mfderiv I I σ z ζ) = ζ := by
    have c' := mfderiv_comp z (contMDiff_subtype_val.mdifferentiableAt hn) σd
    have e' : (Subtype.val : A → Z) ∘ σ =ᶠ[𝓝 z] id := by
      filter_upwards [σ.open_source.mem_nhds hz] with y hy
      exact w.localInverse_right_inv hy
    rw [e'.mfderiv_eq, mfderiv_id] at c'
    exact (mfderiv_opens_val (I := I) (σ z) _).symm.trans (DFunLike.congr_fun c' ζ).symm
  have gen : ∀ q : A, q = ⟨z, zA⟩ → (show E from mfderiv I I Λ q ζ) =
      mfderiv I I Λ ⟨z, zA⟩ ζ := by
    rintro q rfl
    rfl
  exact (DFunLike.congr_fun c ζ).trans ((congrArg _ id').trans (gen _ e))

theorem continuous_tangent_opens {E H Z W M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace Z] [ChartedSpace H Z]
    [IsManifold I ∞ Z] [TopologicalSpace W] [ChartedSpace H W] [IsManifold I ∞ W]
    [TopologicalSpace M] {A : Opens Z} {Λ : A → W} (hΛ : IsLocalDiffeomorph I I ∞ Λ)
    {f : M → Z} (hf : ∀ x, f x ∈ A) {ν : M → E}
    (hν : Continuous fun x => (⟨f x, ν x⟩ : TangentBundle I Z)) :
    Continuous fun x =>
      (⟨Λ ⟨f x, hf x⟩, mfderiv I I Λ ⟨f x, hf x⟩ (ν x)⟩ : TangentBundle I W) := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  refine continuous_iff_continuousAt.2 fun x₀ => ?_
  obtain ⟨h, s, so, ms, sm, -, hs⟩ := exists_ambient hΛ ⟨f x₀, hf x₀⟩
  have t := sm.continuousOn_tangentMapWithin (by simp) so.uniqueMDiffOn
  have fc : Continuous f := (FiberBundle.continuous_proj E (TangentSpace I)).comp hν
  have m : ∀ᶠ x in 𝓝 x₀, f x ∈ s := fc.continuousAt.preimage_mem_nhds (so.mem_nhds ms)
  have c : ContinuousOn (fun x => tangentMapWithin I I h s ⟨f x, ν x⟩) (f ⁻¹' s) :=
    t.comp hν.continuousOn fun x hx => hx
  refine (c.continuousAt ((so.preimage fc).mem_nhds ms)).congr ?_
  filter_upwards [m] with x hx
  obtain ⟨hz, e, d⟩ := hs (f x) hx
  rw [tangentMapWithin_eq_tangentMap (so.uniqueMDiffOn _ hx)
    ((sm.contMDiffAt (so.mem_nhds hx)).mdifferentiableAt hn)]
  exact TotalSpace.ext e (heq_of_eq (d (ν x)))

section Recast

variable {X : Type v} [TopologicalSpace X] {ξ : ProjectionBundle X} {E H : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {t : ℕ} {g φ : C(M, X)}

def recast (h : ∀ x, ξ.proj (g x) = ξ.proj (φ x)) (F : StableFraming I (ξ.pullback g) t) :
    StableFraming I (ξ.pullback φ) t where
  toFun := F.toFun
  continuous := F.continuous
  apply_proj x v w u := by
    have k := F.apply_proj x v w u
    change F.toFun x (v, ξ.proj (g x) w, u) = F.toFun x (v, w, u) at k
    rw [h x] at k
    exact k
  bijOn x := by
    have k := F.bijOn x
    change BijOn (F.toFun x) {p | ξ.proj (g x) p.2.1 = p.2.1} univ at k
    rw [h x] at k
    exact k

theorem stablyHomotopic_recast [FiniteDimensional ℝ E] {s : ℕ}
    (h : ∀ x, ξ.proj (g x) = ξ.proj (φ x)) {F : StableFraming I (ξ.pullback g) t}
    {F' : StableFraming I (ξ.pullback g) s} (k : F.StablyHomotopic F') :
    (recast h F).StablyHomotopic (recast h F') := by
  obtain ⟨N, hF, hF', Φ, h0, h1, hc⟩ := (StableFraming.stablyHomotopic_iff _ _).1 k
  have ext : ∀ {r : ℕ} (K : StableFraming I (ξ.pullback g) r) (hr : r ≤ N),
      (recast h K).extendTo N hr = recast h (K.extendTo N hr) := fun K hr =>
    StableFraming.ext_toFun fun x p => by
      obtain ⟨v, w, c⟩ := p
      exact (StableFraming.extendTo_apply (recast h K) hr x v w c).trans
        (StableFraming.extendTo_apply K hr x v w c).symm
  refine (StableFraming.stablyHomotopic_iff _ _).2
    ⟨N, hF, hF', fun τ => recast h (Φ τ), ?_, ?_, hc⟩
  · exact (congrArg (recast h) h0).trans (ext F hF).symm
  · exact (congrArg (recast h) h1).trans (ext F' hF').symm

end Recast

section Res

variable {EV HV EY HY : Type*} [NormedAddCommGroup EV] [NormedSpace ℝ EV] [FiniteDimensional ℝ EV]
  [TopologicalSpace HV] {IV : ModelWithCorners ℝ EV HV} {V : Type*} [TopologicalSpace V]
  [ChartedSpace HV V] [IsManifold IV ∞ V] [NormedAddCommGroup EY] [NormedSpace ℝ EY]
  [FiniteDimensional ℝ EY] [TopologicalSpace HY] {IY : ModelWithCorners ℝ EY HY} {Y : Type*}
  [TopologicalSpace Y] [ChartedSpace HY Y] [IsManifold IY ∞ Y] {η : ProjectionBundle Y} {r S : ℕ}

def resFraming (K : StableFraming IY η r) (g : C(V, Y)) (N : V → (EV × ℝ) ≃L[ℝ] EY)
    (hN : Continuous fun z : TangentBundle IV V × ℝ =>
      (⟨g z.1.proj, N z.1.proj (z.1.2, z.2)⟩ : TangentBundle IY Y))
    (Λ : (EV × ℝ) ≃L[ℝ] EY) : StableFraming IV (η.pullback g) (r + 1) :=
  pullFraming K g (fun x => resIso (N x))
    ((hN.comp (continuous_fst.prodMk ((continuous_apply (Fin.last r)).comp continuous_snd))).prodMk
      (continuous_pi fun i => (continuous_apply i.castSucc).comp continuous_snd))
    (resOut η.rank r Λ)

theorem resFraming_extendTo (K : StableFraming IY η r) (g : C(V, Y))
    (N : V → (EV × ℝ) ≃L[ℝ] EY)
    (hN : Continuous fun z : TangentBundle IV V × ℝ =>
      (⟨g z.1.proj, N z.1.proj (z.1.2, z.2)⟩ : TangentBundle IY Y))
    (Λ : (EV × ℝ) ≃L[ℝ] EY) (hr : r ≤ S) :
    resFraming (K.extendTo S hr) g N hN Λ =
      ((resFraming K g N hN Λ).extendTo (S + 1) (Nat.succ_le_succ hr)).conj
        (swapCoord ⟨r, Nat.lt_succ_of_le hr⟩ (Fin.last S)) := by
  refine StableFraming.ext_toFun fun x p => ?_
  obtain ⟨v, w, c⟩ := p
  set a : Fin (S + 1) := ⟨r, Nat.lt_succ_of_le hr⟩ with ha
  set σ := swapCoord a (Fin.last S) with hσ
  set d := σ.symm c with hd
  have dv : ∀ l, d l = c (Equiv.swap a (Fin.last S) l) := fun l => rfl
  set c' : Fin (r + 1) → ℝ := d ∘ Fin.castLE (Nat.succ_le_succ hr) with hc'
  have hlast : c' (Fin.last r) = c (Fin.last S) := by
    change d a = _
    rw [dv, Equiv.swap_apply_left]
  have hinit : (fun i : Fin r => c' i.castSucc) =
      (fun i : Fin S => c i.castSucc) ∘ Fin.castLE hr := funext fun i => by
    change d (Fin.castLE (Nat.succ_le_succ hr) i.castSucc) = c (Fin.castLE hr i).castSucc
    rw [dv, Equiv.swap_apply_of_ne_of_ne]
    · rfl
    · exact Fin.ne_of_val_ne (Nat.ne_of_lt i.2)
    · exact Fin.ne_of_val_ne (Nat.ne_of_lt (i.2.trans_le hr))
  set y := K.toFun (g x) (N x (v, c (Fin.last S)), w, (fun i : Fin S => c i.castSucc) ∘
    Fin.castLE hr) with hy
  have key : (resFraming K g N hN Λ).toFun x (v, w, c') =
      ((Λ.symm y.1).1, y.2.1, Fin.snoc (α := fun _ => ℝ) y.2.2 (Λ.symm y.1).2) := by
    change resOut η.rank r Λ (K.toFun (g x) (N x (v, c' (Fin.last r)), w, fun i => c' i.castSucc)) = _
    rw [hlast, hinit]
    rfl
  have lhs : (resFraming (K.extendTo S hr) g N hN Λ).toFun x (v, w, c) =
      ((Λ.symm y.1).1, y.2.1, Fin.snoc (α := fun _ => ℝ)
        (fun i : Fin S => if hi : (i : ℕ) < r then y.2.2 ⟨i, hi⟩ else c i.castSucc)
          (Λ.symm y.1).2) := by
    change resOut η.rank S Λ ((K.extendTo S hr).toFun (g x)
      (N x (v, c (Fin.last S)), w, fun i => c i.castSucc)) = _
    refine (congrArg (resOut η.rank S Λ) (StableFraming.extendTo_apply K hr (g x) _ _ _)).trans ?_
    rfl
  refine lhs.trans (Eq.symm ((StableFraming.conj_apply _ _ _ _ _ _).trans ?_))
  change ((((resFraming K g N hN Λ).extendTo (S + 1) (Nat.succ_le_succ hr)).toFun x (v, w, d)).1,
      (((resFraming K g N hN Λ).extendTo (S + 1) (Nat.succ_le_succ hr)).toFun x (v, w, d)).2.1,
      σ (((resFraming K g N hN Λ).extendTo (S + 1) (Nat.succ_le_succ hr)).toFun x
        (v, w, d)).2.2) = _
  erw [StableFraming.extendTo_apply, ← hc', key]
  refine Prod.ext rfl (Prod.ext rfl (funext fun i => ?_))
  change (fun l : Fin (S + 1) => if hi : (l : ℕ) < r + 1 then
      (Fin.snoc (α := fun _ => ℝ) y.2.2 (Λ.symm y.1).2 : Fin (r + 1) → ℝ) ⟨l, hi⟩ else d l)
      (Equiv.swap a (Fin.last S) i) = _
  dsimp only
  induction i using Fin.lastCases with
  | last =>
    rw [Equiv.swap_apply_right, Fin.snoc_last, dite_eq_left (show (a : ℕ) < r + 1 from
      Nat.lt_succ_self r)]
    exact Fin.snoc_last (α := fun _ => ℝ) _ _
  | cast i =>
    rw [Fin.snoc_castSucc]
    by_cases h₁ : (i : ℕ) < r
    · have e : Equiv.swap a (Fin.last S) i.castSucc = i.castSucc :=
        Equiv.swap_apply_of_ne_of_ne (Fin.ne_of_val_ne (Nat.ne_of_lt h₁))
          (Fin.ne_of_val_ne (Nat.ne_of_lt i.2))
      rw [e, dite_eq_left (show ((i.castSucc : Fin (S + 1)) : ℕ) < r + 1 from
        Nat.lt_succ_of_lt h₁), dite_eq_left h₁]
      exact Fin.snoc_castSucc (α := fun _ => ℝ) (Λ.symm y.1).2 y.2.2 ⟨i, h₁⟩
    · rw [dite_eq_right h₁]
      by_cases h₂ : (i : ℕ) = r
      · have e : Equiv.swap a (Fin.last S) i.castSucc = Fin.last S := by
          rw [show (i.castSucc : Fin (S + 1)) = a from Fin.ext h₂, Equiv.swap_apply_left]
        have h₃ : ¬((Fin.last S : Fin (S + 1)) : ℕ) < r + 1 := by
          rw [Fin.val_last]
          omega
        rw [e, dite_eq_right h₃, dv, Equiv.swap_apply_right]
        exact congrArg c (Fin.ext h₂.symm)
      · have e : Equiv.swap a (Fin.last S) i.castSucc = i.castSucc :=
          Equiv.swap_apply_of_ne_of_ne (Fin.ne_of_val_ne h₂)
            (Fin.ne_of_val_ne (Nat.ne_of_lt i.2))
        have h₃ : ¬((i.castSucc : Fin (S + 1)) : ℕ) < r + 1 := by
          rw [Fin.val_castSucc]
          omega
        rw [e, dite_eq_right h₃, dv, e]

theorem stablyHomotopic_resFraming {q : ℕ} {K₁ : StableFraming IY η r} {K₂ : StableFraming IY η q}
    (h : K₁.StablyHomotopic K₂) (g : C(V, Y)) (N : V → (EV × ℝ) ≃L[ℝ] EY)
    (hN : Continuous fun z : TangentBundle IV V × ℝ =>
      (⟨g z.1.proj, N z.1.proj (z.1.2, z.2)⟩ : TangentBundle IY Y))
    (Λ : (EV × ℝ) ≃L[ℝ] EY) :
    (resFraming K₁ g N hN Λ).StablyHomotopic (resFraming K₂ g N hN Λ) := by
  obtain ⟨S, h₁, h₂, hh⟩ := (StableFraming.stablyHomotopic_iff _ _).1 h
  have e : ∀ {p : ℕ} (K : StableFraming IY η p) (hp : p ≤ S),
      (resFraming K g N hN Λ).StablyHomotopic (resFraming (K.extendTo S hp) g N hN Λ) := by
    intro p K hp
    rw [resFraming_extendTo]
    exact (stablyHomotopic_extendTo _ (Nat.succ_le_succ hp)).trans
      (stablyHomotopic_conj_swapCoord' _ _ _)
  exact (e K₁ h₁).trans ((stablyHomotopic_of_homotopic
    (homotopic_pullFraming hh _ _ _ _)).trans (e K₂ h₂).symm)

end Res

theorem exists_face_restriction {X : Type v} [TopologicalSpace X] {ξ : ProjectionBundle X}
    {m : ℕ} (Z : CompactManifold.{u} (cobordismModel (m + 1)))
    [ChartedSpace (ManifoldHalfSpace (m + 2)) Z.carrier]
    [IsManifold (manifoldModel (m + 2)) ∞ Z.carrier] (ψ : C(Z, X)) {t : ℕ}
    (KG : StableFraming (cobordismModel (m + 1)) (ξ.pullback ψ) t)
    (Ft : StableFraming (manifoldModel (m + 2))
      (M := (restructure Z (manifoldModel (m + 2))).carrier)
      (ξ.pullback (show C((restructure Z (manifoldModel (m + 2))).carrier, X) from ψ)) t)
    (P' : NormalMap.{u} ξ (m + 2))
    [ChartedSpace (ModelProd (ManifoldHalfSpace (m + 1)) (EuclideanHalfSpace 1)) P'.manifold.carrier]
    [IsManifold (cobordismModel (m + 1)) ∞ P'.manifold.carrier]
    {B₂ : CompactManifold.{u} (closedModel (m + 1))}
    (c₂ : RelativeCobordism (restructure Z (manifoldModel (m + 2))) P'.manifold B₂)
    (G₂ : NormalBordism ⟨restructure Z (manifoldModel (m + 2)), ψ, t, Ft⟩ P' c₂)
    (A : Opens Z.carrier) (Λ : A → P'.manifold.carrier)
    (Λc : IsLocalDiffeomorph (cobordismModel (m + 1)) (cobordismModel (m + 1)) ∞ Λ)
    (Λs : IsLocalDiffeomorph (manifoldModel (m + 2)) (manifoldModel (m + 2)) ∞ Λ)
    (T : Z.carrier → (Fin (m + 2) → ℝ) ≃L[ℝ] Model m)
    (T' : P'.manifold.carrier → (Fin (m + 2) → ℝ) ≃L[ℝ] Model m)
    (hTc : Continuous (fun η : TangentBundle (cobordismModel (m + 1)) Z.carrier =>
      (⟨η.proj, (T η.proj).symm η.2⟩ : TangentBundle (manifoldModel (m + 2)) Z.carrier)))
    (compat : ∀ (a : A) (v : Fin (m + 2) → ℝ),
      T' (Λ a) (mfderiv (manifoldModel (m + 2)) (manifoldModel (m + 2)) Λ a v) =
        mfderiv (cobordismModel (m + 1)) (cobordismModel (m + 1)) Λ a (T a.1 v))
    (colZ : B₂ × unitInterval → Z.carrier) (colU : B₂ × unitInterval → P'.manifold.carrier)
    (Zc : Continuous colZ) (Z0 : ∀ b, colZ (b, 0) = c₂.boundary₀.toFun b)
    (Zl : ∀ p : B₂ × unitInterval, (p.2 : ℝ) < 1 → IsLocalDiffeomorphAt
      ((closedModel (m + 1)).prod (𝓡∂ 1)) (manifoldModel (m + 2)) ∞ colZ p)
    (Uc : Continuous colU) (U0 : ∀ b, colU (b, 0) = c₂.boundary₁.toFun b)
    (Ul : ∀ p : B₂ × unitInterval, (p.2 : ℝ) < 1 → IsLocalDiffeomorphAt
      ((closedModel (m + 1)).prod (𝓡∂ 1)) (manifoldModel (m + 2)) ∞ colU p)
    (Λcol : ∀ (a : A) (p : B₂ × unitInterval), (p.2 : ℝ) < 1 → colZ p = a.1 → Λ a = colU p)
    (E₀ : Model m ≃L[ℝ] (Fin (m + 2) → ℝ))
    (hFt : ∀ (x : Z.carrier) (v : Fin (m + 2) → ℝ) (w : Fin ξ.amb → ℝ) (d : Fin t → ℝ),
      Ft.toFun x (v, w, d) =
        (E₀ (show Model m × (Fin ξ.rank → ℝ) × (Fin t → ℝ) from KG.toFun x (T x v, w, d)).1,
          (show Model m × (Fin ξ.rank → ℝ) × (Fin t → ℝ) from KG.toFun x (T x v, w, d)).2))
    (F₃ : StableFraming (cobordismModel (m + 1))
      (M := (restructure P'.manifold (cobordismModel (m + 1))).carrier)
      (ξ.pullback (show C((restructure P'.manifold (cobordismModel (m + 1))).carrier, X)
        from P'.map)) P'.stab)
    (hF₃ : ∀ (x : P'.manifold.carrier) (v : Model m) (w : Fin ξ.amb → ℝ) (d : Fin P'.stab → ℝ),
      F₃.toFun x (v, w, d) =
        (E₀.symm (show (Fin (m + 2) → ℝ) × (Fin ξ.rank → ℝ) × (Fin P'.stab → ℝ) from
            P'.framing.toFun x ((T' x).symm v, w, d)).1,
          (show (Fin (m + 2) → ℝ) × (Fin ξ.rank → ℝ) × (Fin P'.stab → ℝ) from
            P'.framing.toFun x ((T' x).symm v, w, d)).2))
    (M : CompactManifold.{u} (manifoldModel (m + 1))) (f : M → Z.carrier)
    (hf : Manifold.IsSmoothEmbedding (manifoldModel (m + 1)) (cobordismModel (m + 1)) ∞ f)
    (hfA : ∀ x, f x ∈ A) (hfb : ∀ x, f x ∈ range c₂.boundary₀.toFun)
    (ν : (x : M) → TangentSpace (cobordismModel (m + 1)) (f x))
    (hνc : Continuous fun x => (⟨f x, ν x⟩ : TangentBundle (cobordismModel (m + 1)) Z.carrier))
    (hνr : ∀ x, ν x ∉ range (mfderiv (manifoldModel (m + 1)) (cobordismModel (m + 1)) f x))
    (φ : C(M, X)) (hφ : ∀ x, ψ (f x) = φ x)
    (hψ : ∀ x, P'.map (Λ ⟨f x, hfA x⟩) = ψ (f x))
    (F : StableFraming (manifoldModel (m + 1)) (ξ.pullback φ) (t + 1))
    (hF : IsBoundaryRestriction (N := Z) KG f ν F) :
    ∃ F₁ : StableFraming (manifoldModel (m + 1)) (ξ.pullback φ) (P'.stab + 1),
      IsBoundaryRestriction (N := restructure P'.manifold (cobordismModel (m + 1))) F₃
        (fun x => Λ ⟨f x, hfA x⟩)
        (fun x => mfderiv (cobordismModel (m + 1)) (cobordismModel (m + 1)) Λ ⟨f x, hfA x⟩ (ν x))
        F₁ ∧ F.StablyHomotopic F₁ := by
  classical
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have fs : ContMDiff (manifoldModel (m + 1)) (cobordismModel (m + 1)) ∞ f :=
    hf.isImmersion.contMDiff
  have fc : Continuous f := fs.continuous
  have fi : ∀ x, Injective (mfderiv (manifoldModel (m + 1)) (cobordismModel (m + 1)) f x) :=
    fun x => (hf.isImmersion.isImmersionAt x).mfderiv_injective hn
  obtain rfl : φ = ψ.comp ⟨f, fc⟩ := ContinuousMap.ext fun x => (hφ x).symm
  set D : (x : M) → (Fin (m + 1) → ℝ) →L[ℝ] Model m := fun x =>
    mfderiv (manifoldModel (m + 1)) (cobordismModel (m + 1)) f x with hD
  set n : M → Model m := fun x => ν x with hnv
  set Θ : (x : M) → ((Fin (m + 1) → ℝ) × ℝ) →L[ℝ] Model m := fun x =>
    (D x).comp (ContinuousLinearMap.fst ℝ _ ℝ) +
      (ContinuousLinearMap.snd ℝ (Fin (m + 1) → ℝ) ℝ).smulRight (n x) with hΘ
  have Θi : ∀ x, Injective (Θ x) := by
    intro x
    refine (injective_iff_map_eq_zero _).2 fun p hp => ?_
    obtain ⟨u, a⟩ := p
    change D x u + a • n x = 0 at hp
    have a0 : a = 0 := by
      by_contra ha
      refine hνr x ⟨-(a⁻¹ • u), ?_⟩
      change D x (-(a⁻¹ • u)) = n x
      rw [map_neg, map_smul, eq_neg_of_add_eq_zero_left hp, smul_neg, neg_neg,
        inv_smul_smul₀ ha]
    rw [a0, zero_smul, add_zero] at hp
    have u0 := (injective_iff_map_eq_zero (D x)).1 (fi x) u hp
    rw [u0, a0]
    rfl
  set ins : (x : M) → ((Fin (m + 1) → ℝ) × ℝ) ≃L[ℝ] Model m := fun x =>
    (LinearMap.linearEquivOfInjective (Θ x).toLinearMap (Θi x) (by
      rw [finrank_prod, finrank_fin_fun, finrank_self, finrank_model])).toContinuousLinearEquiv
    with hins
  set N : (x : M) → ((Fin (m + 1) → ℝ) × ℝ) ≃L[ℝ] (Fin (m + 2) → ℝ) := fun x =>
    (ins x).trans (T (f x)).symm with hNd
  set f' : M → P'.manifold.carrier := fun x => Λ ⟨f x, hfA x⟩ with hf'd
  set N' : (x : M) → ((Fin (m + 1) → ℝ) × ℝ) ≃L[ℝ] (Fin (m + 2) → ℝ) := fun x =>
    (N x).trans (show (Fin (m + 2) → ℝ) ≃L[ℝ] (Fin (m + 2) → ℝ) from
      (Λs ⟨f x, hfA x⟩).mfderivToContinuousLinearEquiv hn) with hN'd
  have insc : Continuous fun z : TangentBundle (manifoldModel (m + 1)) M × ℝ =>
      (⟨f z.1.proj, ins z.1.proj (z.1.2, z.2)⟩ :
        TangentBundle (cobordismModel (m + 1)) Z.carrier) := by
    have h₁ := (fs.continuous_tangentMap (by simp)).comp
      (continuous_fst : Continuous fun z : TangentBundle (manifoldModel (m + 1)) M × ℝ => z.1)
    have pc : Continuous fun z : TangentBundle (manifoldModel (m + 1)) M × ℝ => z.1.proj :=
      (FiberBundle.continuous_proj _ _).comp continuous_fst
    exact continuous_add_tangent h₁ (continuous_smul_tangent (hνc.comp pc) continuous_snd)
  have Nc : Continuous fun z : TangentBundle (manifoldModel (m + 1)) M × ℝ =>
      (⟨f z.1.proj, N z.1.proj (z.1.2, z.2)⟩ :
        TangentBundle (manifoldModel (m + 2)) Z.carrier) := hTc.comp insc
  have N'c : Continuous fun z : TangentBundle (manifoldModel (m + 1)) M × ℝ =>
      (⟨f' z.1.proj, N' z.1.proj (z.1.2, z.2)⟩ :
        TangentBundle (manifoldModel (m + 2)) P'.manifold.carrier) :=
    continuous_tangent_opens (I := manifoldModel (m + 2)) Λs
      (f := fun z : TangentBundle (manifoldModel (m + 1)) M × ℝ => f z.1.proj)
      (fun z => hfA z.1.proj) Nc
  set ΛE : ((Fin (m + 1) → ℝ) × ℝ) ≃L[ℝ] (Fin (m + 2) → ℝ) := (lastIso m).trans E₀ with hΛE
  have out : ∀ {r : ℕ} (y : Model m × (Fin ξ.rank → ℝ) × (Fin r → ℝ)),
      resOut ξ.rank r ΛE (E₀ y.1, y.2) =
        (y.1.1, y.2.1, Fin.snoc (α := fun _ => ℝ) y.2.2 (y.1.2 0)) := fun y => by
    have e : ΛE.symm (E₀ y.1) = (y.1.1, y.1.2 0) := by
      change (lastIso m).symm (E₀.symm (E₀ y.1)) = _
      rw [E₀.symm_apply_apply]
      exact lastIso_symm_apply y.1
    change ((ΛE.symm (E₀ y.1)).1, y.2.1, Fin.snoc (α := fun _ => ℝ) y.2.2 (ΛE.symm (E₀ y.1)).2) = _
    rw [e]
  have f'c : Continuous f' := by
    have h : Continuous Λ := continuous_iff_continuousAt.2 fun a =>
      (Λs a).contMDiffAt.continuousAt
    exact h.comp (fc.subtype_mk hfA)
  have f's : ContMDiff (manifoldModel (m + 1)) (cobordismModel (m + 1)) ∞ f' := by
    intro x
    obtain ⟨h, s, so, ms, sm, -, hs⟩ := exists_ambient Λc ⟨f x, hfA x⟩
    refine ((sm.contMDiffAt (so.mem_nhds ms)).comp x fs.contMDiffAt).congr_of_eventuallyEq ?_
    filter_upwards [fc.continuousAt.preimage_mem_nhds (so.mem_nhds ms)] with y hy
    obtain ⟨hz, e, -⟩ := hs (f y) hy
    exact e.symm
  have df' : ∀ (x : M) (u : Fin (m + 1) → ℝ), (show Model m from
      mfderiv (manifoldModel (m + 1)) (cobordismModel (m + 1)) f' x u) =
      mfderiv (cobordismModel (m + 1)) (cobordismModel (m + 1)) Λ ⟨f x, hfA x⟩ (D x u) := by
    intro x u
    obtain ⟨h, s, so, ms, sm, -, hs⟩ := exists_ambient Λc ⟨f x, hfA x⟩
    have e : f' =ᶠ[𝓝 x] h ∘ f := by
      filter_upwards [fc.continuousAt.preimage_mem_nhds (so.mem_nhds ms)] with y hy
      obtain ⟨hz, e, -⟩ := hs (f y) hy
      exact e.symm
    have c := mfderiv_comp x ((sm.contMDiffAt (so.mem_nhds ms)).mdifferentiableAt hn)
      (fs.mdifferentiableAt hn)
    rw [e.mfderiv_eq]
    obtain ⟨hz, -, d⟩ := hs (f x) ms
    exact (DFunLike.congr_fun c u).trans (d (D x u))
  have dΛi : ∀ x, Injective (show Model m →L[ℝ] Model m from
      mfderiv (cobordismModel (m + 1)) (cobordismModel (m + 1)) Λ ⟨f x, hfA x⟩) := fun x =>
    ((Λc ⟨f x, hfA x⟩).mfderivToContinuousLinearEquiv hn).injective
  have f'i : ∀ x, Injective (mfderiv (manifoldModel (m + 1)) (cobordismModel (m + 1)) f' x) := by
    intro x u u' e
    exact fi x (dΛi x (((df' x u).symm.trans e).trans (df' x u')))
  have ν'r : ∀ x, mfderiv (cobordismModel (m + 1)) (cobordismModel (m + 1)) Λ ⟨f x, hfA x⟩ (ν x) ∉
      range (mfderiv (manifoldModel (m + 1)) (cobordismModel (m + 1)) f' x) := by
    rintro x ⟨u, hu⟩
    exact hνr x ⟨u, dΛi x ((df' x u).symm.trans hu)⟩
  have ν'c := continuous_tangent_opens (I := cobordismModel (m + 1)) Λc (f := f) hfA
    (ν := fun x => n x) hνc
  obtain ⟨F₁, hF₁⟩ := exists_boundaryRestriction
    (W := restructure P'.manifold (cobordismModel (m + 1))) (φ := ψ.comp ⟨f, fc⟩) F₃ f' f's
    (fun x => hψ x)
    (fun x => mfderiv (cobordismModel (m + 1)) (cobordismModel (m + 1)) Λ ⟨f x, hfA x⟩ (ν x))
    ν'c ν'r f'i
  refine ⟨F₁, hF₁, ?_⟩
  obtain ⟨Flo, hlo, slo⟩ := G₂.restrict_lower
  obtain ⟨Fup, hup, sup⟩ := G₂.restrict_upper
  have P'f : ∀ x, ξ.proj (P'.map (f' x)) = ξ.proj (ψ (f x)) := fun x =>
    congrArg ξ.proj (hψ x)
  set F₀ := resFraming (IY := manifoldModel (m + 2))
    (Y := (restructure Z (manifoldModel (m + 2))).carrier) Flo ⟨f, fc⟩ N Nc ΛE with hF₀d
  set Fu := recast (ξ := ξ) (g := P'.map.comp ⟨f', f'c⟩) (φ := ψ.comp ⟨f, fc⟩) P'f
    (resFraming (IY := manifoldModel (m + 2)) Fup ⟨f', f'c⟩ N' N'c ΛE) with hFud
  have eF : F = resFraming (IY := manifoldModel (m + 2))
      (Y := (restructure Z (manifoldModel (m + 2))).carrier) Ft ⟨f, fc⟩ N Nc ΛE := by
    refine StableFraming.ext_toFun fun x p => ?_
    obtain ⟨u, w, d⟩ := p
    refine (hF x u w d).trans ?_
    have tn : T (f x) (N x (u, d (Fin.last t))) = D x u + d (Fin.last t) • n x :=
      (T (f x)).apply_symm_apply _
    have h := hFt (f x) (N x (u, d (Fin.last t))) w fun i => d i.castSucc
    rw [tn] at h
    exact ((congrArg (resOut ξ.rank t ΛE) h).trans (out _)).symm
  have eF₁ : F₁ = recast (ξ := ξ) (g := P'.map.comp ⟨f', f'c⟩) (φ := ψ.comp ⟨f, fc⟩) P'f
      (resFraming (IY := manifoldModel (m + 2)) P'.framing ⟨f', f'c⟩ N' N'c ΛE) := by
    refine StableFraming.ext_toFun fun x p => ?_
    obtain ⟨u, w, d⟩ := p
    refine (hF₁ x u w d).trans ?_
    have tn : (T' (f' x)).symm ((show Model m from mfderiv (manifoldModel (m + 1))
        (cobordismModel (m + 1)) f' x u) + d (Fin.last P'.stab) •
          (show Model m from mfderiv (cobordismModel (m + 1)) (cobordismModel (m + 1)) Λ
            ⟨f x, hfA x⟩ (ν x))) = N' x (u, d (Fin.last P'.stab)) := by
      refine (T' (f' x)).injective (((T' (f' x)).apply_symm_apply _).trans ?_)
      have c := compat ⟨f x, hfA x⟩ (N x (u, d (Fin.last P'.stab)))
      have tn : T (f x) (N x (u, d (Fin.last P'.stab))) = D x u + d (Fin.last P'.stab) • n x :=
        (T (f x)).apply_symm_apply _
      rw [tn] at c
      set L : Model m →L[ℝ] Model m :=
        mfderiv (cobordismModel (m + 1)) (cobordismModel (m + 1)) Λ ⟨f x, hfA x⟩ with hL
      have l : L (D x u + d (Fin.last P'.stab) • n x) =
          L (D x u) + d (Fin.last P'.stab) • L (n x) := by
        rw [L.map_add, L.map_smul]
      refine Eq.trans ?_ (c.trans l).symm
      exact congrArg (· + _) (df' x u)
    have h := hF₃ (f' x) ((show Model m from mfderiv (manifoldModel (m + 1))
        (cobordismModel (m + 1)) f' x u) + d (Fin.last P'.stab) •
          (show Model m from mfderiv (cobordismModel (m + 1)) (cobordismModel (m + 1)) Λ
            ⟨f x, hfA x⟩ (ν x))) w fun i => d i.castSucc
    rw [tn] at h
    have o := out (r := P'.stab) (E₀.symm (show (Fin (m + 2) → ℝ) × (Fin ξ.rank → ℝ) ×
        (Fin P'.stab → ℝ) from P'.framing.toFun (f' x) (N' x (u, d (Fin.last P'.stab)), w,
          fun i => d i.castSucc)).1, (show (Fin (m + 2) → ℝ) × (Fin ξ.rank → ℝ) ×
        (Fin P'.stab → ℝ) from P'.framing.toFun (f' x) (N' x (u, d (Fin.last P'.stab)), w,
          fun i => d i.castSucc)).2)
    rw [E₀.apply_symm_apply] at o
    refine Eq.trans ?_ o.symm
    exact congrArg (fun y : Model m × (Fin ξ.rank → ℝ) × (Fin P'.stab → ℝ) =>
      (y.1.1, y.2.1, Fin.snoc (α := fun _ => ℝ) y.2.2 (y.1.2 0))) h
  have s₀ : F.StablyHomotopic F₀ := by
    rw [eF]
    exact stablyHomotopic_resFraming slo _ _ _ _
  have s₁ : F₁.StablyHomotopic Fu := by
    rw [eF₁]
    exact stablyHomotopic_recast _ (stablyHomotopic_resFraming sup _ _ _ _)
  refine s₀.trans (StableFraming.StablyHomotopic.trans (stablyHomotopic_of_homotopic ?_) s₁.symm)
  obtain ⟨e₀⟩ := nonempty_endData c₂ Z0 Zl
  obtain ⟨e₁⟩ := nonempty_endData c₂.reverse (col := colU) U0 Ul
  have bex : ∀ x, ∃ b, c₂.boundary₀.toFun b = f x := hfb
  choose b hb using bex
  have col0 : ∀ x, colZ (b x, 0) = f x := fun x => (Z0 _).trans (hb x)
  have col1 : ∀ x, colU (b x, 0) = f' x := fun x =>
    (Λcol ⟨f x, hfA x⟩ (b x, 0) (by simp) (col0 x)).symm
  set dZ : (x : M) → ((Fin (m + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) ≃L[ℝ] (Fin (m + 2) → ℝ) :=
    fun x => (Zl (b x, 0) (by simp)).mfderivToContinuousLinearEquiv hn with hdZ
  set mm : (x : M) → ((Fin (m + 1) → ℝ) × ℝ) ≃L[ℝ] ((Fin (m + 1) → ℝ) × ℝ) := fun x =>
    (N x).trans ((dZ x).symm.trans (lastIso m).symm) with hmm
  have dmm : ∀ x (p : (Fin (m + 1) → ℝ) × ℝ),
      dZ x (show (Fin (m + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from
        ((mm x p).1, (mm x p).2 • unitUp)) = N x p := by
    intro x p
    have e : ((mm x p).1, (mm x p).2 • unitUp) = (dZ x).symm (N x p) := by
      refine Prod.ext rfl ?_
      exact (eq_smul_unitUp _).symm
    exact (congrArg (dZ x) e).trans ((dZ x).apply_symm_apply _)
  have mmc : Continuous fun z : TangentBundle (manifoldModel (m + 1)) M × ℝ =>
      ((⟨b z.1.proj, (mm z.1.proj (z.1.2, z.2)).1⟩ :
        TangentBundle (closedModel (m + 1)) B₂), (mm z.1.proj (z.1.2, z.2)).2) := by
    have pc : Continuous fun z : TangentBundle (manifoldModel (m + 1)) M × ℝ => z.1.proj :=
      (FiberBundle.continuous_proj _ _).comp continuous_fst
    have bc : Continuous b := by
      have emb := c₂.boundary₀.isSmoothEmbedding.isEmbedding
      refine emb.continuous_iff.2 ?_
      have e : c₂.boundary₀.toFun ∘ b = f := funext hb
      rw [e]
      exact fc
    refine continuous_iff_continuousAt.2 fun z₀ => ?_
    have h := Zl (b z₀.1.proj, 0) (by simp)
    set σ := h.localInverse with hσ
    have ms : f z₀.1.proj ∈ σ.source := col0 z₀.1.proj ▸ h.localInverse_mem_source
    have t' := h.contMDiffOn_localInverse.continuousOn_tangentMapWithin (by simp)
      σ.open_source.uniqueMDiffOn
    set S : Set (TangentBundle (manifoldModel (m + 1)) M × ℝ) := (fun z => f z.1.proj) ⁻¹' σ.source
      with hS
    have So : IsOpen S := σ.open_source.preimage (fc.comp pc)
    have c : ContinuousOn (fun z : TangentBundle (manifoldModel (m + 1)) M × ℝ =>
        tangentMapWithin (manifoldModel (m + 2)) ((closedModel (m + 1)).prod (𝓡∂ 1)) σ σ.source
          ⟨f z.1.proj, N z.1.proj (z.1.2, z.2)⟩) S := t'.comp Nc.continuousOn fun z hz => hz
    set Q : TangentBundle (manifoldModel (m + 1)) M × ℝ →
        TangentBundle ((closedModel (m + 1)).prod (𝓡∂ 1)) (B₂ × unitInterval) := fun z =>
      tangentMapWithin (manifoldModel (m + 2)) ((closedModel (m + 1)).prod (𝓡∂ 1)) σ σ.source
        ⟨f z.1.proj, N z.1.proj (z.1.2, z.2)⟩ with hQ
    have qc : ContinuousAt Q z₀ := c.continuousAt (So.mem_nhds ms)
    have q := ((contMDiff_equivTangentBundleProd (I := closedModel (m + 1)) (M := B₂)
      (I' := 𝓡∂ 1) (M' := unitInterval) (n := 0)).continuous.continuousAt).comp qc
    have vc : Continuous fun y : TangentBundle (𝓡∂ 1) unitInterval =>
        (tangentBundleModelSpaceHomeomorph 𝓘(ℝ)
          (tangentMap (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : unitInterval → ℝ) y)).2 :=
      continuous_snd.comp ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ)).continuous.comp
        ((contMDiff_subtypeVal_Icc (x := (0 : ℝ)) (y := 1) (n := 1)).continuous_tangentMap
          le_rfl))
    refine (q.fst.prodMk (vc.continuousAt.comp q.snd)).congr ?_
    have bt : ∀ᶠ z : TangentBundle (manifoldModel (m + 1)) M × ℝ in 𝓝 z₀,
        ((b z.1.proj, (0 : unitInterval)) : B₂ × unitInterval) ∈ σ.target := by
      refine ((bc.comp pc).prodMk continuous_const).continuousAt.preimage_mem_nhds
        (σ.open_target.mem_nhds h.localInverse_mem_target)
    filter_upwards [So.mem_nhds ms, bt] with z hz hz'
    set x := z.1.proj with hx
    set p : (Fin (m + 1) → ℝ) × ℝ := (z.1.2, z.2) with hp
    replace hz : f x ∈ σ.source := hz
    have sv : σ (f x) = (b x, 0) := by
      rw [← col0 x]
      exact h.localInverse_left_inv hz'
    have σd : MDifferentiableAt (manifoldModel (m + 2)) ((closedModel (m + 1)).prod (𝓡∂ 1)) σ
        (f x) := (h.contMDiffOn_localInverse.contMDiffAt
      (σ.open_source.mem_nhds hz)).mdifferentiableAt hn
    have ds : (show (Fin (m + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from
        mfderiv (manifoldModel (m + 2)) ((closedModel (m + 1)).prod (𝓡∂ 1)) σ (f x) (N x p)) =
        (dZ x).symm (N x p) := by
      have dc : MDifferentiableAt ((closedModel (m + 1)).prod (𝓡∂ 1)) (manifoldModel (m + 2)) colZ
          (b x, 0) := (Zl (b x, 0) (by simp)).mdifferentiableAt hn
      have e : σ ∘ colZ =ᶠ[𝓝 (b x, 0)] id := by
        have h₂ : ∀ᶠ q : B₂ × unitInterval in 𝓝 (b x, 0), q ∈ σ.target :=
          σ.open_target.mem_nhds hz'
        filter_upwards [h₂] with q hq
        exact h.localInverse_left_inv hq
      have c := mfderiv_comp (b x, (0 : unitInterval)) (show MDifferentiableAt
        (manifoldModel (m + 2)) ((closedModel (m + 1)).prod (𝓡∂ 1)) σ (colZ (b x, 0)) by
          rw [col0 x]
          exact σd) dc
      rw [e.mfderiv_eq, mfderiv_id] at c
      have k := DFunLike.congr_fun c ((dZ x).symm (N x p))
      have gen : ∀ y, y = f x → ∀ w : Fin (m + 2) → ℝ, w = N x p →
          (show (Fin (m + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from
            mfderiv (manifoldModel (m + 2)) ((closedModel (m + 1)).prod (𝓡∂ 1)) σ y w) =
          mfderiv (manifoldModel (m + 2)) ((closedModel (m + 1)).prod (𝓡∂ 1)) σ (f x)
            (N x p) := by
        rintro y rfl w rfl
        rfl
      exact (gen _ (col0 x) _ ((dZ x).apply_symm_apply _)).symm.trans k.symm
    have Qz : Q z = ⟨(b x, 0), (dZ x).symm (N x p)⟩ := by
      refine (tangentMapWithin_eq_tangentMap (σ.open_source.uniqueMDiffOn _ hz) σd).trans ?_
      exact TotalSpace.ext sv (heq_of_eq ds)
    change ((equivTangentBundleProd (closedModel (m + 1)) B₂ (𝓡∂ 1) unitInterval (Q z)).1,
        (tangentBundleModelSpaceHomeomorph 𝓘(ℝ) (tangentMap (𝓡∂ 1) 𝓘(ℝ)
          (Subtype.val : unitInterval → ℝ)
          (equivTangentBundleProd (closedModel (m + 1)) B₂ (𝓡∂ 1) unitInterval (Q z)).2)).2) =
      ((⟨b x, (mm x p).1⟩ : TangentBundle (closedModel (m + 1)) B₂), (mm x p).2)
    rw [Qz]
    refine Prod.ext rfl ?_
    exact dtau_apply_of_lt 0 (by simp) ((dZ x).symm (N x p)).2
  have hF₀ : ∀ x (v : TangentSpace (manifoldModel (m + 1)) x) (w : Fin ξ.amb → ℝ)
      (d : Fin (G₂.stab + 2) → ℝ), F₀.toFun x (v, w, d) =
        resOut ξ.rank (G₂.stab + 1) ΛE (resOut ξ.rank G₂.stab (lastIso (m + 1))
          (G₂.framing.toFun (c₂.lower (colZ (b x, 0)))
            ((show Model (m + 1) from mfderiv (manifoldModel (m + 2)) (cobordismModel (m + 2))
                c₂.lower (colZ (b x, 0)) (mfderiv ((closedModel (m + 1)).prod (𝓡∂ 1))
                  (manifoldModel (m + 2)) colZ (b x, 0)
                  (show (Fin (m + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from
                    ((mm x (show Fin (m + 1) → ℝ from v, d (Fin.last (G₂.stab + 1)))).1,
                      (mm x (show Fin (m + 1) → ℝ from v,
                        d (Fin.last (G₂.stab + 1)))).2 • unitUp)))) +
              d (Fin.last G₂.stab).castSucc •
                (show Model (m + 1) from G₂.inward (colZ (b x, 0))), w,
              fun i => d i.castSucc.castSucc))) := by
    intro x v w d
    refine (congrArg (resOut ξ.rank (G₂.stab + 1) ΛE)
      (hlo (f x) (N x (show Fin (m + 1) → ℝ from v, d (Fin.last (G₂.stab + 1)))) w
        fun i => d i.castSucc)).trans (congrArg (resOut ξ.rank (G₂.stab + 1) ΛE) ?_)
    have gen : ∀ y, y = f x → ∀ z : Fin (m + 2) → ℝ, z = N x (show Fin (m + 1) → ℝ from v,
        d (Fin.last (G₂.stab + 1))) →
        resOut ξ.rank G₂.stab (lastIso (m + 1)) (G₂.framing.toFun (c₂.lower y)
          ((show Model (m + 1) from mfderiv (manifoldModel (m + 2)) (cobordismModel (m + 2))
              c₂.lower y z) + d (Fin.last G₂.stab).castSucc •
              (show Model (m + 1) from G₂.inward y), w, fun i => d i.castSucc.castSucc)) =
        resOut ξ.rank G₂.stab (lastIso (m + 1)) (G₂.framing.toFun (c₂.lower (f x))
          ((show Model (m + 1) from mfderiv (manifoldModel (m + 2)) (cobordismModel (m + 2))
              c₂.lower (f x) (N x (show Fin (m + 1) → ℝ from v, d (Fin.last (G₂.stab + 1))))) +
            d (Fin.last G₂.stab).castSucc •
              (show Model (m + 1) from G₂.inward (f x)), w, fun i => d i.castSucc.castSucc)) := by
      rintro y rfl z rfl
      rfl
    exact (gen _ (col0 x) _ (dmm x _)).symm
  have dU : ∀ x (p : (Fin (m + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)),
      (show Fin (m + 2) → ℝ from mfderiv ((closedModel (m + 1)).prod (𝓡∂ 1))
        (manifoldModel (m + 2)) colU (b x, 0) p) =
      mfderiv (manifoldModel (m + 2)) (manifoldModel (m + 2)) Λ ⟨f x, hfA x⟩ (dZ x p) := by
    intro x p
    obtain ⟨h, s, so, ms, sm, -, hs⟩ := exists_ambient Λs ⟨f x, hfA x⟩
    have dc : MDifferentiableAt ((closedModel (m + 1)).prod (𝓡∂ 1)) (manifoldModel (m + 2)) colZ
        (b x, 0) := (Zl (b x, 0) (by simp)).mdifferentiableAt hn
    have dh : MDifferentiableAt (manifoldModel (m + 2)) (manifoldModel (m + 2)) h
        (colZ (b x, 0)) := by
      rw [col0 x]
      exact (sm.contMDiffAt (so.mem_nhds ms)).mdifferentiableAt hn
    have e : colU =ᶠ[𝓝 (b x, 0)] h ∘ colZ := by
      have h₁ : ∀ᶠ q : B₂ × unitInterval in 𝓝 (b x, 0), (q.2 : ℝ) < 1 :=
        (continuous_subtype_val.comp continuous_snd).continuousAt.eventually
          (gt_mem_nhds (by simp))
      have h₂ : ∀ᶠ q in 𝓝 (b x, 0), colZ q ∈ s := by
        refine Zc.continuousAt.preimage_mem_nhds (so.mem_nhds ?_)
        rw [col0 x]
        exact ms
      filter_upwards [h₁, h₂] with q q₁ q₂
      obtain ⟨hz, eq, -⟩ := hs (colZ q) q₂
      exact ((eq.trans (Λcol ⟨colZ q, hz⟩ q q₁ rfl))).symm
    have c := mfderiv_comp (b x, (0 : unitInterval)) dh dc
    rw [e.mfderiv_eq]
    obtain ⟨hz, -, d⟩ := hs (f x) ms
    have gen : ∀ y, y = f x → ∀ z : Fin (m + 2) → ℝ,
        (show Fin (m + 2) → ℝ from mfderiv (manifoldModel (m + 2)) (manifoldModel (m + 2)) h y z) =
          mfderiv (manifoldModel (m + 2)) (manifoldModel (m + 2)) h (f x) z := by
      rintro y rfl z
      rfl
    exact (DFunLike.congr_fun c p).trans ((gen _ (col0 x) _).trans (d _))
  have hF₁' : ∀ x (v : TangentSpace (manifoldModel (m + 1)) x) (w : Fin ξ.amb → ℝ)
      (d : Fin (G₂.stab + 2) → ℝ), Fu.toFun x (v, w, d) =
        resOut ξ.rank (G₂.stab + 1) ΛE (resOut ξ.rank G₂.stab (lastIso (m + 1))
          (G₂.framing.toFun (c₂.upper (colU (b x, 0)))
            ((show Model (m + 1) from mfderiv (manifoldModel (m + 2)) (cobordismModel (m + 2))
                c₂.upper (colU (b x, 0)) (mfderiv ((closedModel (m + 1)).prod (𝓡∂ 1))
                  (manifoldModel (m + 2)) colU (b x, 0)
                  (show (Fin (m + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from
                    ((mm x (show Fin (m + 1) → ℝ from v, d (Fin.last (G₂.stab + 1)))).1,
                      (mm x (show Fin (m + 1) → ℝ from v,
                        d (Fin.last (G₂.stab + 1)))).2 • unitUp)))) +
              d (Fin.last G₂.stab).castSucc •
                (-(show Model (m + 1) from G₂.inward' (colU (b x, 0)))), w,
              fun i => d i.castSucc.castSucc))) := by
    intro x v w d
    refine (congrArg (resOut ξ.rank (G₂.stab + 1) ΛE)
      (hup (f' x) (N' x (show Fin (m + 1) → ℝ from v, d (Fin.last (G₂.stab + 1)))) w
        fun i => d i.castSucc)).trans (congrArg (resOut ξ.rank (G₂.stab + 1) ΛE) ?_)
    have gen : ∀ y, y = f' x → ∀ z : Fin (m + 2) → ℝ, z = N' x (show Fin (m + 1) → ℝ from v,
        d (Fin.last (G₂.stab + 1))) →
        resOut ξ.rank G₂.stab (lastIso (m + 1)) (G₂.framing.toFun (c₂.upper y)
          ((show Model (m + 1) from mfderiv (manifoldModel (m + 2)) (cobordismModel (m + 2))
              c₂.upper y z) + d (Fin.last G₂.stab).castSucc •
              (-(show Model (m + 1) from G₂.inward' y)), w, fun i => d i.castSucc.castSucc)) =
        resOut ξ.rank G₂.stab (lastIso (m + 1)) (G₂.framing.toFun (c₂.upper (f' x))
          ((show Model (m + 1) from mfderiv (manifoldModel (m + 2)) (cobordismModel (m + 2))
              c₂.upper (f' x) (N' x (show Fin (m + 1) → ℝ from v, d (Fin.last (G₂.stab + 1))))) +
            d (Fin.last G₂.stab).castSucc •
              (-(show Model (m + 1) from G₂.inward' (f' x))), w,
            fun i => d i.castSucc.castSucc)) := by
      rintro y rfl z rfl
      rfl
    refine (gen _ (col1 x) _ ?_).symm
    refine (dU x _).trans ?_
    exact congrArg (fun z : Fin (m + 2) → ℝ => (show Fin (m + 2) → ℝ from
      mfderiv (manifoldModel (m + 2)) (manifoldModel (m + 2)) Λ ⟨f x, hfA x⟩ z)) (dmm x _)
  refine homotopic_of_side c₂ G₂.map G₂.framing G₂.inward G₂.isInwardNormal_inward G₂.inward'
    G₂.isInwardNormal_inward' e₀ Zc e₁ Uc b mm mmc (ψ.comp ⟨f, fc⟩) (fun x s => ?_) ΛE F₀ Fu
    hF₀ hF₁'
  refine congrArg ξ.proj ((G₂.map_side (b x) s).trans ?_)
  change ψ (c₂.boundary₀.toFun (b x)) = ψ (f x)
  rw [hb x]

end Novikov.WallSurgery.Realization
