module

public import Novikov.WallSurgery.Realization.ComposeCobordism
public import Novikov.WallSurgery.Realization.FramingHomotopy

@[expose] public section

noncomputable section

open Set Function Metric Filter Topology TopologicalSpace Module Bundle
open scoped Manifold ContDiff

universe u v

namespace Novikov.WallSurgery.Normal

open Novikov.SmoothCobordism (CompactManifold closedModel cobordismModel RelativeCobordism)
open Novikov.SmoothCobordism.MorseExistence
open Novikov.WallSurgery.Realization

theorem exists_pushFraming {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {J : ModelWithCorners ℝ E H} {M Z : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold J ∞ M] [TopologicalSpace Z] [ChartedSpace H Z]
    [IsManifold J ∞ Z] {Wa C R : Type*} [NormedAddCommGroup Wa] [NormedSpace ℝ Wa]
    [NormedAddCommGroup C] [NormedSpace ℝ C] [NormedAddCommGroup R] [NormedSpace ℝ R]
    {Ψ : M → Z} {A : Set M} (hA : IsOpen A) (hΨ : ∀ w ∈ A, IsLocalDiffeomorphAt J J ∞ Ψ w)
    (hinj : InjOn Ψ A) (F : M → (E × Wa × C) →L[ℝ] R)
    (hF : ContinuousOn (fun z : TangentBundle J M × Wa × C =>
      F z.1.proj (show E from z.1.2, z.2.1, z.2.2)) {z | z.1.proj ∈ A}) :
    ∃ G : Z → (E × Wa × C) →L[ℝ] R,
      (∀ w ∈ A, ∃ L : E ≃L[ℝ] E, (∀ ζ, L ζ = mfderiv J J Ψ w ζ) ∧
        G (Ψ w) = (F w).comp (L.symm.toContinuousLinearMap.prodMap
          (ContinuousLinearMap.id ℝ (Wa × C)))) ∧
      (∀ w ∈ A, ∀ (ζ : E) (a : Wa) (c : C),
        G (Ψ w) (show E from mfderiv J J Ψ w ζ, a, c) = F w (ζ, a, c)) ∧
      ∀ z : TangentBundle J Z × Wa × C, z.1.proj ∈ Ψ '' A →
        ContinuousAt (fun z : TangentBundle J Z × Wa × C =>
          G z.1.proj (show E from z.1.2, z.2.1, z.2.2)) z := by
  classical
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  let L : ∀ w, w ∈ A → (E ≃L[ℝ] E) := fun w hw => (hΨ w hw).mfderivToContinuousLinearEquiv hn
  have hL : ∀ w (hw : w ∈ A) (ζ : E), L w hw ζ = mfderiv J J Ψ w ζ := fun w hw ζ => rfl
  let G : Z → (E × Wa × C) →L[ℝ] R := fun z =>
    if h : ∃ w, w ∈ A ∧ Ψ w = z then
      (F h.choose).comp ((L h.choose h.choose_spec.1).symm.toContinuousLinearMap.prodMap
        (ContinuousLinearMap.id ℝ (Wa × C))) else 0
  have hG : ∀ w (hw : w ∈ A), G (Ψ w) = (F w).comp ((L w hw).symm.toContinuousLinearMap.prodMap
      (ContinuousLinearMap.id ℝ (Wa × C))) := by
    intro w hw
    have h : ∃ w', w' ∈ A ∧ Ψ w' = Ψ w := ⟨w, hw, rfl⟩
    have e : h.choose = w := hinj h.choose_spec.1 hw h.choose_spec.2
    have key : ∀ w' (hw' : w' ∈ A), w' = w → (F w').comp
        ((L w' hw').symm.toContinuousLinearMap.prodMap (ContinuousLinearMap.id ℝ (Wa × C))) =
        (F w).comp ((L w hw).symm.toContinuousLinearMap.prodMap
          (ContinuousLinearMap.id ℝ (Wa × C))) := by
      rintro w' hw' rfl
      rfl
    exact (dite_eq_left h).trans (key h.choose h.choose_spec.1 e)
  have happ : ∀ w ∈ A, ∀ (ζ : E) (a : Wa) (c : C),
      G (Ψ w) (show E from mfderiv J J Ψ w ζ, a, c) = F w (ζ, a, c) := by
    intro w hw ζ a c
    rw [hG w hw]
    change F w ((L w hw).symm (L w hw ζ), a, c) = _
    rw [(L w hw).symm_apply_apply]
  refine ⟨G, fun w hw => ⟨L w hw, hL w hw, hG w hw⟩, happ, fun z hz => ?_⟩
  obtain ⟨w₀, hw₀, e₀⟩ := hz
  have hl := hΨ w₀ hw₀
  set inv := hl.localInverse with hinv
  set O : Set Z := inv.source ∩ inv ⁻¹' A with hO
  have hOo : IsOpen O := inv.toOpenPartialHomeomorph.isOpen_inter_preimage hA
  have hiw : inv (Ψ w₀) = w₀ := hl.localInverse_left_inv hl.localInverse_mem_target
  have zO : z.1.proj ∈ O := by
    rw [← e₀]
    refine ⟨hl.localInverse_mem_source, ?_⟩
    change inv (Ψ w₀) ∈ A
    rw [hiw]
    exact hw₀
  have hinvs : ContMDiffOn J J ∞ inv O :=
    hl.contMDiffOn_localInverse.mono inter_subset_left
  have htm : ContinuousOn (tangentMapWithin J J inv O) (π E (TangentSpace J) ⁻¹' O) :=
    hinvs.continuousOn_tangentMapWithin (by simp) hOo.uniqueMDiffOn
  have hright : ∀ y ∈ inv.source, Ψ (inv y) = y := fun y hy => hl.localInverse_right_inv hy
  have eq : ∀ y ∈ O, ∀ (ξ : E) (a : Wa) (c : C),
      G y (ξ, a, c) = F (inv y) (show E from mfderiv J J inv y ξ, a, c) := by
    intro y hy ξ a c
    have h₁ : MDifferentiableAt J J inv y :=
      (hinvs.contMDiffAt (hOo.mem_nhds hy)).mdifferentiableAt hn
    have h₂ : MDifferentiableAt J J Ψ (inv y) := (hΨ _ hy.2).mdifferentiableAt hn
    have h₃ : Ψ ∘ inv =ᶠ[𝓝 y] id := by
      filter_upwards [inv.open_source.mem_nhds hy.1] with x hx
      exact hright x hx
    have h₄ := mfderiv_comp (I := J) (I' := J) (I'' := J) y h₂ h₁
    rw [h₃.mfderiv_eq, mfderiv_id] at h₄
    have h₅ : (show E from mfderiv J J Ψ (inv y) (mfderiv J J inv y ξ)) = ξ := by
      have := DFunLike.congr_fun h₄ ξ
      exact this.symm
    have h₆ := happ (inv y) hy.2 (mfderiv J J inv y ξ) a c
    rw [h₅, hright y hy.1] at h₆
    exact h₆
  set S : Set (TangentBundle J Z × Wa × C) := {y | y.1.proj ∈ O} with hS
  have hSo : IsOpen S := hOo.preimage ((FiberBundle.continuous_proj E (TangentSpace J)).comp
    continuous_fst)
  have hc : ContinuousOn (fun y : TangentBundle J Z × Wa × C =>
      (tangentMapWithin J J inv O y.1, y.2.1, y.2.2)) S :=
    (htm.comp continuousOn_fst fun y hy => hy).prodMk
      (continuous_snd.fst.continuousOn.prodMk continuous_snd.snd.continuousOn)
  have hcomp := hF.comp hc fun y hy => (show inv y.1.proj ∈ A from hy.2)
  refine (hcomp.continuousAt (hSo.mem_nhds zO)).congr ?_
  filter_upwards [hSo.mem_nhds zO] with y hy
  rw [eq _ hy]
  change F (inv y.1.proj) (show E from mfderivWithin J J inv O y.1.proj y.1.2, y.2.1, y.2.2) = _
  rw [mfderivWithin_of_isOpen hOo hy]

theorem bijOn_comp_of_proj {E₁ E₂ Wa C₁ C₂ R : Type*} {P : Wa → Prop} {Φ : E₁ × Wa × C₁ → R}
    (hΦ : BijOn Φ {p | P p.2.1} univ) {e : E₂ × Wa × C₂ → E₁ × Wa × C₁} (he : Bijective e)
    (ha : ∀ p, (e p).2.1 = p.2.1) : BijOn (Φ ∘ e) {p | P p.2.1} univ := by
  refine hΦ.comp ⟨fun p hp => ?_, he.injective.injOn, fun q hq => ?_⟩
  · change P (e p).2.1
    rwa [ha]
  · obtain ⟨p, rfl⟩ := he.surjective q
    refine mem_image_of_mem _ ?_
    change P p.2.1
    rw [← ha]
    exact hq

theorem IsBoundaryRestriction.unique {X : Type v} [TopologicalSpace X] {ξ : ProjectionBundle X}
    {k t : ℕ} {M : CompactManifold.{u} (manifoldModel (k + 1))}
    {N : CompactManifold.{u} (cobordismModel (k + 1))} {φ : C(M, X)} {ψ : C(N, X)}
    {G : StableFraming (cobordismModel (k + 1)) (ξ.pullback ψ) t} {f : M → N}
    {ν : (x : M) → TangentSpace (cobordismModel (k + 1)) (f x)}
    {F F' : StableFraming (manifoldModel (k + 1)) (ξ.pullback φ) (t + 1)}
    (h : IsBoundaryRestriction G f ν F) (h' : IsBoundaryRestriction G f ν F') : F = F' :=
  StableFraming.ext_toFun fun x p => by
    obtain ⟨v, w, c⟩ := p
    exact (h x v w c).trans (h' x v w c).symm

def swapCoord {n : ℕ} (i j : Fin n) : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ) :=
  (LinearEquiv.funCongrLeft ℝ ℝ (Equiv.swap i j)).toContinuousLinearEquiv

theorem swapCoord_apply {n : ℕ} (i j : Fin n) (c : Fin n → ℝ) (l : Fin n) :
    swapCoord i j c l = c (Equiv.swap i j l) := rfl

theorem swapCoord_symm_apply {n : ℕ} (i j : Fin n) (c : Fin n → ℝ) (l : Fin n) :
    (swapCoord i j).symm c l = c (Equiv.swap i j l) := rfl

theorem isBoundaryRestriction_extendTo {X : Type v} [TopologicalSpace X] {ξ : ProjectionBundle X}
    {k t N : ℕ} {M : CompactManifold.{u} (manifoldModel (k + 1))}
    {W : CompactManifold.{u} (cobordismModel (k + 1))} {φ : C(M, X)} {ψ : C(W, X)}
    {G : StableFraming (cobordismModel (k + 1)) (ξ.pullback ψ) t} {f : M → W}
    {ν : (x : M) → TangentSpace (cobordismModel (k + 1)) (f x)}
    {F : StableFraming (manifoldModel (k + 1)) (ξ.pullback φ) (t + 1)}
    (h : IsBoundaryRestriction G f ν F) (hN : t ≤ N) :
    IsBoundaryRestriction (G.extendTo N hN) f ν
      ((F.extendTo (N + 1) (Nat.succ_le_succ hN)).conj
        (swapCoord ⟨t, Nat.lt_succ_of_le hN⟩ (Fin.last N))) := by
  intro x v w c
  set a : Fin (N + 1) := ⟨t, Nat.lt_succ_of_le hN⟩ with ha
  set σ := swapCoord a (Fin.last N) with hσ
  set d := σ.symm c with hd
  have dv : ∀ l, d l = c (Equiv.swap a (Fin.last N) l) := fun l => rfl
  set c' : Fin (t + 1) → ℝ := d ∘ Fin.castLE (Nat.succ_le_succ hN) with hc'
  have hlast : c' (Fin.last t) = c (Fin.last N) := by
    change d a = _
    rw [dv, Equiv.swap_apply_left]
  have hinit : (fun i : Fin t => c' i.castSucc) =
      (fun i : Fin N => c i.castSucc) ∘ Fin.castLE hN := funext fun i => by
    change d (Fin.castLE (Nat.succ_le_succ hN) i.castSucc) = c (Fin.castLE hN i).castSucc
    rw [dv, Equiv.swap_apply_of_ne_of_ne]
    · rfl
    · exact Fin.ne_of_val_ne (Nat.ne_of_lt i.2)
    · exact Fin.ne_of_val_ne (Nat.ne_of_lt (i.2.trans_le hN))
  have key := h x v w c'
  dsimp only at key ⊢
  rw [hlast, hinit] at key
  refine (StableFraming.conj_apply _ _ _ _ _ _).trans ?_
  change (((F.extendTo (N + 1) (Nat.succ_le_succ hN)).toFun x (v, w, d)).1,
      ((F.extendTo (N + 1) (Nat.succ_le_succ hN)).toFun x (v, w, d)).2.1,
      σ ((F.extendTo (N + 1) (Nat.succ_le_succ hN)).toFun x (v, w, d)).2.2) = _
  erw [StableFraming.extendTo_apply, ← hc', key, StableFraming.extendTo_apply]
  set y := G.toFun (f x) (mfderiv (manifoldModel (k + 1)) (cobordismModel (k + 1)) f x v +
    c (Fin.last N) • ν x, w, (fun i : Fin N => c i.castSucc) ∘ Fin.castLE hN) with hy
  refine Prod.ext rfl (Prod.ext rfl (funext fun i => ?_))
  change (fun l : Fin (N + 1) => if hi : (l : ℕ) < t + 1 then
      (Fin.snoc (α := fun _ => ℝ) y.2.2 (y.1.2 0) : Fin (t + 1) → ℝ) ⟨l, hi⟩ else d l)
      (Equiv.swap a (Fin.last N) i) = _
  dsimp only
  induction i using Fin.lastCases with
  | last =>
    rw [Equiv.swap_apply_right, Fin.snoc_last, dite_eq_left (show (a : ℕ) < t + 1 from
      Nat.lt_succ_self t)]
    exact Fin.snoc_last (α := fun _ => ℝ) _ _
  | cast i =>
    rw [Fin.snoc_castSucc]
    by_cases h₁ : (i : ℕ) < t
    · have e : Equiv.swap a (Fin.last N) i.castSucc = i.castSucc :=
        Equiv.swap_apply_of_ne_of_ne (Fin.ne_of_val_ne (Nat.ne_of_lt h₁))
          (Fin.ne_of_val_ne (Nat.ne_of_lt i.2))
      rw [e, dite_eq_left (show ((i.castSucc : Fin (N + 1)) : ℕ) < t + 1 from
        Nat.lt_succ_of_lt h₁), dite_eq_left h₁]
      exact Fin.snoc_castSucc (α := fun _ => ℝ) (y.1.2 0) y.2.2 ⟨i, h₁⟩
    · rw [dite_eq_right h₁]
      by_cases h₂ : (i : ℕ) = t
      · have e : Equiv.swap a (Fin.last N) i.castSucc = Fin.last N := by
          rw [show (i.castSucc : Fin (N + 1)) = a from Fin.ext h₂, Equiv.swap_apply_left]
        have h₃ : ¬((Fin.last N : Fin (N + 1)) : ℕ) < t + 1 := by
          rw [Fin.val_last]
          omega
        rw [e, dite_eq_right h₃, dv, Equiv.swap_apply_right]
        exact congrArg c (Fin.ext h₂.symm)
      · have e : Equiv.swap a (Fin.last N) i.castSucc = i.castSucc :=
          Equiv.swap_apply_of_ne_of_ne (Fin.ne_of_val_ne h₂)
            (Fin.ne_of_val_ne (Nat.ne_of_lt i.2))
        have h₃ : ¬((i.castSucc : Fin (N + 1)) : ℕ) < t + 1 := by
          rw [Fin.val_castSucc]
          omega
        rw [e, dite_eq_right h₃, dv, e]

section Framing

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {η : ProjectionBundle M} {s : ℕ}

theorem homotopic_conj_path (F : StableFraming I η s)
    (A : unitInterval → (Fin s → ℝ) ≃L[ℝ] (Fin s → ℝ))
    (hA : Continuous fun p : unitInterval × (Fin s → ℝ) => A p.1 p.2)
    (hA' : Continuous fun p : unitInterval × (Fin s → ℝ) => (A p.1).symm p.2) :
    (F.conj (A 0)).Homotopic (F.conj (A 1)) := by
  refine ⟨fun t => F.conj (A t), rfl, rfl, ?_⟩
  have h : Continuous fun p : unitInterval × TangentBundle I M × (Fin η.amb → ℝ) × (Fin s → ℝ) =>
      F.toFun p.2.1.proj (p.2.1.2, p.2.2.1, (A p.1).symm p.2.2.2) :=
    F.continuous.comp ((continuous_fst.comp continuous_snd).prodMk
      ((continuous_fst.comp (continuous_snd.comp continuous_snd)).prodMk
        (hA'.comp (continuous_fst.prodMk
          (continuous_snd.comp (continuous_snd.comp continuous_snd))))))
  exact (continuous_fst.comp h).prodMk ((continuous_fst.comp (continuous_snd.comp h)).prodMk
    (hA.comp (continuous_fst.prodMk (continuous_snd.comp (continuous_snd.comp h)))))

theorem homotopic_conj {F G : StableFraming I η s} (h : F.Homotopic G)
    (A : (Fin s → ℝ) ≃L[ℝ] (Fin s → ℝ)) : (F.conj A).Homotopic (G.conj A) := by
  obtain ⟨Φ, h0, h1, hc⟩ := h
  refine ⟨fun t => (Φ t).conj A, congrArg (fun F => F.conj A) h0,
    congrArg (fun F => F.conj A) h1, ?_⟩
  have h' : Continuous fun p : unitInterval × TangentBundle I M × (Fin η.amb → ℝ) × (Fin s → ℝ) =>
      (Φ p.1).toFun p.2.1.proj (p.2.1.2, p.2.2.1, A.symm p.2.2.2) :=
    hc.comp (continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk
      ((continuous_fst.comp (continuous_snd.comp continuous_snd)).prodMk
        (A.symm.continuous.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))))))
  exact (continuous_fst.comp h').prodMk ((continuous_fst.comp (continuous_snd.comp h')).prodMk
    (A.continuous.comp (continuous_snd.comp (continuous_snd.comp h'))))

theorem stablyHomotopic_of_homotopic {F G : StableFraming I η s} (h : F.Homotopic G) :
    F.StablyHomotopic G :=
  (StableFraming.stablyHomotopic_iff F G).2 ⟨s, le_rfl, le_rfl, h.extendTo le_rfl⟩

theorem stablyHomotopic_extendTo [FiniteDimensional ℝ E] (F : StableFraming I η s) {N : ℕ}
    (h : s ≤ N) : F.StablyHomotopic (F.extendTo N h) := by
  refine (StableFraming.stablyHomotopic_iff _ _).2 ⟨N, h, le_rfl, ?_⟩
  rw [StableFraming.extendTo_extendTo]
  exact StableFraming.homotopic_self _

theorem stablyHomotopic_conj_swapCoord (F : StableFraming I η s) {a b : Fin s} (hab : a ≠ b) :
    F.StablyHomotopic (F.conj (swapCoord a b)) := by
  set A : unitInterval → (Fin s → ℝ) ≃L[ℝ] (Fin s → ℝ) := fun t =>
    StableFraming.rotate a b hab (Real.pi / 2 * t) with hA
  have rot : ∀ (θ : ℝ) (c : Fin s → ℝ) (l : Fin s), StableFraming.rotate a b hab θ c l =
      if l = a then Real.cos θ * c a - Real.sin θ * c b
      else if l = b then Real.sin θ * c a + Real.cos θ * c b else c l := fun _ _ _ => rfl
  have rot' : ∀ (θ : ℝ) (c : Fin s → ℝ) (l : Fin s),
      (StableFraming.rotate a b hab θ).symm c l =
      if l = a then Real.cos θ * c a + Real.sin θ * c b
      else if l = b then -Real.sin θ * c a + Real.cos θ * c b else c l := fun _ _ _ => rfl
  have cθ : Continuous fun p : unitInterval × (Fin s → ℝ) => Real.pi / 2 * (p.1 : ℝ) :=
    continuous_const.mul (continuous_subtype_val.comp continuous_fst)
  have cd : ∀ l : Fin s, Continuous fun p : unitInterval × (Fin s → ℝ) => p.2 l :=
    fun l => (continuous_apply l).comp continuous_snd
  have c₁ : Continuous fun p : unitInterval × (Fin s → ℝ) => A p.1 p.2 := by
    refine continuous_pi fun l => ?_
    simp only [hA, rot]
    split_ifs
    · exact ((Real.continuous_cos.comp cθ).mul (cd _)).sub ((Real.continuous_sin.comp cθ).mul (cd _))
    · exact ((Real.continuous_sin.comp cθ).mul (cd _)).add ((Real.continuous_cos.comp cθ).mul (cd _))
    · exact cd _
  have c₂ : Continuous fun p : unitInterval × (Fin s → ℝ) => (A p.1).symm p.2 := by
    refine continuous_pi fun l => ?_
    simp only [hA, rot']
    split_ifs
    · exact ((Real.continuous_cos.comp cθ).mul (cd _)).add ((Real.continuous_sin.comp cθ).mul (cd _))
    · exact (((Real.continuous_sin.comp cθ).neg).mul (cd _)).add
        ((Real.continuous_cos.comp cθ).mul (cd _))
    · exact cd _
  have h := homotopic_conj_path F A c₁ c₂
  have e0 : F.conj (A 0) = F := by
    refine StableFraming.ext_toFun fun x p => ?_
    obtain ⟨v, w, c⟩ := p
    have e : ∀ c : Fin s → ℝ, A 0 c = c ∧ (A 0).symm c = c := fun c => by
      constructor <;> funext l <;> simp only [hA, rot, rot', Set.Icc.coe_zero, mul_zero,
        Real.cos_zero, Real.sin_zero, one_mul, zero_mul, sub_zero, add_zero, zero_add, neg_zero] <;>
        split_ifs with h₁ h₂ <;> simp only [*]
    rw [StableFraming.conj_apply, (e c).2, (e _).1]
  have e1 : (F.conj (A 1)).conj (StableFraming.negate a) = F.conj (swapCoord a b) := by
    refine StableFraming.ext_toFun fun x p => ?_
    obtain ⟨v, w, c⟩ := p
    have h₁ : ∀ d : Fin s → ℝ, StableFraming.negate a (A 1 d) = swapCoord a b d := fun d => by
      funext l
      rw [StableFraming.negate_apply, swapCoord_apply]
      simp only [hA, rot, Set.Icc.coe_one, mul_one, Real.cos_pi_div_two, Real.sin_pi_div_two,
        zero_mul, one_mul, zero_sub, add_zero]
      by_cases ha : l = a
      · simp only [ha, ite_true, neg_neg, Equiv.swap_apply_left]
      · rw [ite_eq_right ha, ite_eq_right ha]
        by_cases hb : l = b
        · rw [ite_eq_left hb, hb, Equiv.swap_apply_right]
        · rw [ite_eq_right hb, Equiv.swap_apply_of_ne_of_ne ha hb]
    have h₂ : ∀ d : Fin s → ℝ, (A 1).symm ((StableFraming.negate a).symm d) =
        (swapCoord a b).symm d := fun d => by
      apply (A 1).injective
      rw [(A 1).apply_symm_apply]
      apply (StableFraming.negate a).injective
      rw [h₁]
      refine ((StableFraming.negate a).apply_symm_apply d).trans (funext fun l => ?_)
      rw [swapCoord_apply, swapCoord_symm_apply, Equiv.swap_apply_self]
    rw [StableFraming.conj_apply, StableFraming.conj_apply, StableFraming.conj_apply]
    dsimp only
    rw [h₂, h₁]
  rw [e0] at h
  exact (stablyHomotopic_of_homotopic h).trans
    (e1 ▸ (F.conj (A 1)).stablyHomotopic_conj_negate a)

end Framing

theorem homotopic_boundaryRestriction {X : Type v} [TopologicalSpace X] {ξ : ProjectionBundle X}
    {k t : ℕ} {M : CompactManifold.{u} (manifoldModel (k + 1))}
    {W : CompactManifold.{u} (cobordismModel (k + 1))} {φ : C(M, X)} {ψ : C(W, X)}
    {G : StableFraming (cobordismModel (k + 1)) (ξ.pullback ψ) t} {f : M → W}
    (hfs : ContMDiff (manifoldModel (k + 1)) (cobordismModel (k + 1)) ∞ f)
    (hfψ : ∀ x, ψ (f x) = φ x)
    (hinj : ∀ x, Injective (mfderiv (manifoldModel (k + 1)) (cobordismModel (k + 1)) f x))
    (ν : unitInterval → (x : M) → TangentSpace (cobordismModel (k + 1)) (f x))
    (hνc : Continuous fun p : unitInterval × M =>
      (⟨f p.2, ν p.1 p.2⟩ : TangentBundle (cobordismModel (k + 1)) W))
    (hνr : ∀ τ x, ν τ x ∉ range (mfderiv (manifoldModel (k + 1)) (cobordismModel (k + 1)) f x))
    {F F' : StableFraming (manifoldModel (k + 1)) (ξ.pullback φ) (t + 1)}
    (hF : IsBoundaryRestriction G f (ν 0) F) (hF' : IsBoundaryRestriction G f (ν 1) F') :
    F.Homotopic F' := by
  have h : ∀ τ, ∃ Fτ : StableFraming (manifoldModel (k + 1)) (ξ.pullback φ) (t + 1),
      IsBoundaryRestriction G f (ν τ) Fτ := fun τ =>
    exists_boundaryRestriction G f hfs hfψ (ν τ) (hνc.comp (Continuous.prodMk_right τ))
      (hνr τ) hinj
  choose Φ hΦ using h
  refine ⟨Φ, (hΦ 0).unique hF, (hΦ 1).unique hF', ?_⟩
  have e : (fun p : unitInterval × TangentBundle (manifoldModel (k + 1)) M × (Fin ξ.amb → ℝ) ×
      (Fin (t + 1) → ℝ) => (Φ p.1).toFun p.2.1.proj (p.2.1.2, p.2.2)) = fun p =>
      let y := G.toFun (f p.2.1.proj) (mfderiv (manifoldModel (k + 1)) (cobordismModel (k + 1)) f
        p.2.1.proj p.2.1.2 + p.2.2.2 (Fin.last t) • ν p.1 p.2.1.proj, p.2.2.1,
        fun i => p.2.2.2 i.castSucc)
      (y.1.1, y.2.1, Fin.snoc (α := fun _ => ℝ) y.2.2 (y.1.2 0)) :=
    funext fun p => hΦ p.1 p.2.1.proj p.2.1.2 p.2.2.1 p.2.2.2
  refine Eq.mpr (congrArg Continuous e) ?_
  have hb : Continuous fun p : unitInterval × TangentBundle (manifoldModel (k + 1)) M ×
      (Fin ξ.amb → ℝ) × (Fin (t + 1) → ℝ) => p.2.1.proj :=
    (FiberBundle.continuous_proj _ _).comp (continuous_fst.comp continuous_snd)
  have h₁ : Continuous fun p : unitInterval × TangentBundle (manifoldModel (k + 1)) M ×
      (Fin ξ.amb → ℝ) × (Fin (t + 1) → ℝ) =>
      (⟨f p.2.1.proj, mfderiv (manifoldModel (k + 1)) (cobordismModel (k + 1)) f p.2.1.proj
        p.2.1.2 + p.2.2.2 (Fin.last t) • ν p.1 p.2.1.proj⟩ :
          TangentBundle (cobordismModel (k + 1)) W) := by
    refine continuous_add_tangent (J := cobordismModel (k + 1)) ?_ ?_
    · exact (hfs.continuous_tangentMap (by simp)).comp (continuous_fst.comp continuous_snd)
    · exact continuous_smul_tangent (J := cobordismModel (k + 1))
        (hνc.comp (continuous_fst.prodMk hb)) ((continuous_apply _).comp
          (continuous_snd.comp (continuous_snd.comp continuous_snd)))
  have h₂ : Continuous fun p : unitInterval × TangentBundle (manifoldModel (k + 1)) M ×
      (Fin ξ.amb → ℝ) × (Fin (t + 1) → ℝ) => (p.2.2.1, fun i : Fin t => p.2.2.2 i.castSucc) := by
    fun_prop
  have hy := G.continuous.comp (h₁.prodMk h₂)
  refine (continuous_fst.comp (continuous_fst.comp hy)).prodMk
    ((continuous_fst.comp (continuous_snd.comp hy)).prodMk (continuous_pi fun i => ?_))
  induction i using Fin.lastCases with
  | last =>
    simp only [Fin.snoc_last]
    exact (PiLp.continuous_apply 2 _ 0).comp (continuous_snd.comp (continuous_fst.comp hy))
  | cast j =>
    simp only [Fin.snoc_castSucc]
    exact (continuous_apply j).comp (continuous_snd.comp (continuous_snd.comp hy))

theorem dtau_apply_of_lt (t : unitInterval) (ht : (t : ℝ) < 1) (w : EuclideanSpace ℝ (Fin 1)) :
    dtau t w = w 0 := by
  have h : HasMFDerivAt (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : unitInterval → ℝ) t
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) := by
    refine ⟨continuous_subtype_val.continuousAt, ?_⟩
    have hx : extChartAt (𝓡∂ 1) t t 0 = (t : ℝ) := by
      rw [extChartAt_coe, comp_apply, Icc_chartedSpaceChartAt, ite_eq_left ht]
      change (t : ℝ) - 0 = (t : ℝ)
      rw [sub_zero]
    have key : ∀ y ∈ range (𝓡∂ 1), y 0 < 1 →
        writtenInExtChartAt (𝓡∂ 1) 𝓘(ℝ) t (Subtype.val : unitInterval → ℝ) y = y 0 := by
      intro y hy hy1
      have hy0 : 0 ≤ y 0 := by
        rw [range_modelWithCornersEuclideanHalfSpace] at hy
        exact hy
      have e : ((𝓡∂ 1).symm y).val 0 = y 0 := by
        have := (𝓡∂ 1).right_inv hy
        exact congrArg (fun z : EuclideanSpace ℝ (Fin 1) => z 0) this
      change (((chartAt (EuclideanHalfSpace 1) t).symm ((𝓡∂ 1).symm y) : unitInterval) : ℝ) = y 0
      rw [Icc_chartedSpaceChartAt, ite_eq_left ht]
      change min (((𝓡∂ 1).symm y).val 0 + 0) 1 = y 0
      rw [e, add_zero, min_eq_left hy1.le]
    have hev : writtenInExtChartAt (𝓡∂ 1) 𝓘(ℝ) t (Subtype.val : unitInterval → ℝ)
        =ᶠ[𝓝[range (𝓡∂ 1)] (extChartAt (𝓡∂ 1) t t)] fun y => y 0 := by
      have h1 : ∀ᶠ y : EuclideanSpace ℝ (Fin 1) in 𝓝 (extChartAt (𝓡∂ 1) t t), y 0 < 1 :=
        (isOpen_lt (PiLp.continuous_apply 2 _ 0) continuous_const).mem_nhds (by
          change extChartAt (𝓡∂ 1) t t 0 < 1
          rw [hx]
          exact ht)
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds h1] with y hy hy1
      exact key y hy hy1
    have har : extChartAt (𝓡∂ 1) t t ∈ range (𝓡∂ 1) := by
      rw [extChartAt_coe]
      exact mem_range_self _
    change HasFDerivWithinAt (writtenInExtChartAt (𝓡∂ 1) 𝓘(ℝ) t (Subtype.val : unitInterval → ℝ))
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) (range (𝓡∂ 1)) (extChartAt (𝓡∂ 1) t t)
    exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt.hasFDerivWithinAt.congr_of_eventuallyEq
      hev (key _ har (by rw [hx]; exact ht))
  unfold dtau
  rw [h.mfderiv]
  rfl

theorem continuousAt_tangent_interval {Y : Type*} [TopologicalSpace Y] {τ : Y → unitInterval}
    {w : Y → EuclideanSpace ℝ (Fin 1)} {y : Y} (hτ : ContinuousAt τ y) (hw : ContinuousAt w y)
    (h : (τ y : ℝ) < 1) :
    ContinuousAt (fun y => (⟨τ y, w y⟩ : TangentBundle (𝓡∂ 1) unitInterval)) y := by
  rw [FiberBundle.continuousAt_totalSpace]
  refine ⟨hτ, hw.congr ?_⟩
  have hlt : ∀ᶠ y' in 𝓝 y, (τ y' : ℝ) < 1 :=
    (continuous_subtype_val.continuousAt.comp hτ).eventually (gt_mem_nhds h)
  filter_upwards [hlt] with y' hy'
  have hc : chartAt (EuclideanHalfSpace 1) (τ y') = chartAt (EuclideanHalfSpace 1) (τ y) := by
    rw [Icc_chartedSpaceChartAt, Icc_chartedSpaceChartAt, ite_eq_left hy', ite_eq_left h]
  have he : extChartAt (𝓡∂ 1) (τ y') = extChartAt (𝓡∂ 1) (τ y) := by
    unfold extChartAt
    rw [hc]
  change w y' = tangentCoordChange (𝓡∂ 1) (τ y') (τ y) (τ y') (w y')
  rw [tangentCoordChange_def, he, ← tangentCoordChange_def, tangentCoordChange_self]
  rw [← he]
  exact mem_extChartAt_source (τ y')

theorem mfderiv_halfFlip {t : unitInterval} (h₀ : 0 < (t : ℝ)) (h₁ : (t : ℝ) < 1 / 2)
    (w : EuclideanSpace ℝ (Fin 1)) :
    (show EuclideanSpace ℝ (Fin 1) from mfderiv (𝓡∂ 1) (𝓡∂ 1) halfFlip t w) = -w := by
  have hf := (contMDiffAt_halfFlip h₀ h₁).mdifferentiableAt (by simp)
  have hv : ∀ s : unitInterval, MDifferentiableAt (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : unitInterval → ℝ) s :=
    fun s => (contMDiff_subtypeVal_Icc (x := (0 : ℝ)) (y := 1) (n := ∞)).mdifferentiableAt (by simp)
  have he : (Subtype.val : unitInterval → ℝ) ∘ halfFlip =ᶠ[𝓝 t]
      fun s => 1 / 2 - (s : ℝ) := by
    have : ∀ᶠ s : unitInterval in 𝓝 t, (s : ℝ) < 1 / 2 :=
      (continuous_subtype_val.continuousAt (x := t)).tendsto.eventually (gt_mem_nhds h₁)
    exact this.mono fun s hs => coe_halfFlip hs.le
  have hsub : HasMFDerivAt (𝓡∂ 1) 𝓘(ℝ) (fun s : unitInterval => 1 / 2 - (s : ℝ)) t
      (-(dtau t)) := by
    have h := (hasMFDerivAt_const (I := 𝓡∂ 1) (I' := 𝓘(ℝ)) (1 / 2 : ℝ) t).sub
      (hv t).hasMFDerivAt
    exact h.congr_mfderiv (zero_sub _)
  have hc := (hv (halfFlip t)).hasMFDerivAt.comp t hf.hasMFDerivAt
  have eq := hc.mfderiv.symm.trans (he.mfderiv_eq.trans hsub.mfderiv)
  have h := DFunLike.congr_fun eq w
  have s0 : (halfFlip t : ℝ) < 1 := by
    rw [coe_halfFlip h₁.le]
    linarith
  change dtau (halfFlip t) (mfderiv (𝓡∂ 1) (𝓡∂ 1) halfFlip t w) = -(dtau t w) at h
  have h₂ := (dtau_apply_of_lt _ s0
    (show EuclideanSpace ℝ (Fin 1) from mfderiv (𝓡∂ 1) (𝓡∂ 1) halfFlip t w)).symm.trans
    (h.trans (congrArg Neg.neg (dtau_apply_of_lt t (h₁.trans (by norm_num)) w)))
  refine PiLp.ext fun i => ?_
  rw [Subsingleton.elim i 0]
  exact h₂

def unitUp : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1

theorem unitUp_apply : unitUp 0 = 1 := by
  simp [unitUp]

theorem eq_smul_unitUp (w : EuclideanSpace ℝ (Fin 1)) : w = w 0 • unitUp := by
  refine PiLp.ext fun i => ?_
  rw [Subsingleton.elim i 0]
  change w 0 = w 0 * unitUp 0
  rw [unitUp_apply, mul_one]

theorem mfderiv_face {k : ℕ} {Q W : Type*} [TopologicalSpace Q]
    [ChartedSpace (ManifoldHalfSpace (k + 1)) Q] [IsManifold (manifoldModel (k + 1)) ∞ Q]
    [TopologicalSpace W] [ChartedSpace (ModelProd (ManifoldHalfSpace (k + 1))
      (EuclideanHalfSpace 1)) W] [IsManifold (cobordismModel (k + 1)) ∞ W]
    {κ : Q × unitInterval → W} {q : Q}
    (h : MDifferentiableAt (cobordismModel (k + 1)) (cobordismModel (k + 1)) κ (q, 0))
    (v : Fin (k + 1) → ℝ) :
    (show Model k from mfderiv (manifoldModel (k + 1)) (cobordismModel (k + 1))
        (fun q => κ (q, 0)) q v) =
      mfderiv (cobordismModel (k + 1)) (cobordismModel (k + 1)) κ (q, 0)
        (show Model k from (v, 0)) := by
  have h₁ : MDifferentiableAt (manifoldModel (k + 1)) (cobordismModel (k + 1))
      (fun q : Q => (q, (0 : unitInterval))) q :=
    mdifferentiableAt_id.prodMk mdifferentiableAt_const
  have h₂ := mfderiv_comp (I' := cobordismModel (k + 1)) q h h₁
  have h₃ := mfderiv_prod_left (I := manifoldModel (k + 1)) (I' := 𝓡∂ 1) (x₀ := q)
    (y₀ := (0 : unitInterval))
  have h₄ := DFunLike.congr_fun h₂ v
  change (show Model k from mfderiv (manifoldModel (k + 1)) (cobordismModel (k + 1))
    (κ ∘ fun q => (q, 0)) q v) = _
  refine h₄.trans ?_
  change mfderiv (cobordismModel (k + 1)) (cobordismModel (k + 1)) κ (q, 0)
    (mfderiv (manifoldModel (k + 1)) ((manifoldModel (k + 1)).prod (𝓡∂ 1))
      (fun q => (q, (0 : unitInterval))) q v) = _
  rw [h₃]
  rfl

theorem transverse_path {k : ℕ} {Q W : Type*} [TopologicalSpace Q]
    [ChartedSpace (ManifoldHalfSpace (k + 1)) Q] [IsManifold (manifoldModel (k + 1)) ∞ Q]
    [TopologicalSpace W] [ChartedSpace (ModelProd (ManifoldHalfSpace (k + 1))
      (EuclideanHalfSpace 1)) W] [IsManifold (cobordismModel (k + 1)) ∞ W]
    {κ : Q × unitInterval → W} {q : Q}
    (hκ : IsLocalDiffeomorphAt (cobordismModel (k + 1)) (cobordismModel (k + 1)) ∞ κ (q, 0))
    {v : Model k}
    (hv : v ∈ posTangentConeAt (range (cobordismModel (k + 1)))
      (extChartAt (cobordismModel (k + 1)) (κ (q, 0)) (κ (q, 0))))
    (hr : v ∉ range fun u : Fin (k + 1) → ℝ => (show Model k from
      mfderiv (manifoldModel (k + 1)) (cobordismModel (k + 1)) (fun q => κ (q, 0)) q u))
    (τ : unitInterval) (u : Fin (k + 1) → ℝ) :
    (1 - (τ : ℝ)) • v + (τ : ℝ) • (show Model k from mfderiv (cobordismModel (k + 1))
        (cobordismModel (k + 1)) κ (q, 0) (show Model k from (0, unitUp))) ≠
      mfderiv (manifoldModel (k + 1)) (cobordismModel (k + 1)) (fun q => κ (q, 0)) q u := by
  intro heq
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hd := hκ.mdifferentiableAt hn
  set L := hκ.mfderivToContinuousLinearEquiv hn with hL
  set D : Model k →L[ℝ] Model k :=
    mfderiv (cobordismModel (k + 1)) (cobordismModel (k + 1)) κ (q, 0) with hD
  have hLD : ∀ ζ : Model k, L ζ = D ζ := fun ζ => rfl
  set ζ : Model k := L.symm v with hζ
  have Dζ : D ζ = v := by
    rw [← hLD]
    exact L.apply_symm_apply v
  set inv := hκ.localInverse with hinv
  have hmem := hκ.localInverse_mem_source
  have hiq : inv (κ (q, 0)) = (q, 0) := hκ.localInverse_left_inv hκ.localInverse_mem_target
  have hinvd : MDifferentiableAt (cobordismModel (k + 1)) (cobordismModel (k + 1)) inv
      (κ (q, 0)) :=
    (hκ.contMDiffOn_localInverse.contMDiffAt (inv.open_source.mem_nhds hmem)).mdifferentiableAt hn
  have hζ' : (show Model k from mfderiv (cobordismModel (k + 1)) (cobordismModel (k + 1)) inv
      (κ (q, 0)) v) = ζ := by
    have h₃ : κ ∘ inv =ᶠ[𝓝 (κ (q, 0))] id := by
      filter_upwards [inv.open_source.mem_nhds hmem] with x hx
      exact hκ.localInverse_right_inv hx
    have h₂ : MDifferentiableAt (cobordismModel (k + 1)) (cobordismModel (k + 1)) κ
        (inv (κ (q, 0))) := by
      rw [hiq]
      exact hd
    have h₄ := mfderiv_comp (I' := cobordismModel (k + 1)) (κ (q, 0)) h₂ hinvd
    rw [h₃.mfderiv_eq, mfderiv_id, hiq] at h₄
    have h₅ := DFunLike.congr_fun h₄ v
    refine L.injective ?_
    rw [hLD, hLD, Dζ]
    exact h₅.symm
  have cone := cone_map hinvd hv
  rw [hiq] at cone
  have time0 : Novikov.SmoothCobordism.MorseExistence.coord k 1 (extChartAt (cobordismModel (k + 1)) (q, (0 : unitInterval)) (q, 0)) = 0 := by
    change (extChartAt (𝓡∂ 1) (0 : unitInterval) 0) 0 = 0
    rw [extChartAt_coe, comp_apply, Icc_chartedSpaceChartAt,
      ite_eq_left (show ((0 : unitInterval) : ℝ) < 1 by norm_num)]
    change ((0 : unitInterval) : ℝ) - 0 = 0
    rw [sub_zero]
    rfl
  have nonneg : 0 ≤ ζ.2 0 := by
    have := cone_coord_nonneg cone 1 time0
    exact (congrArg (fun z : Model k => 0 ≤ z.2 0) hζ').mp this
  have pos : 0 < ζ.2 0 := by
    refine lt_of_le_of_ne nonneg fun h => hr ⟨ζ.1, ?_⟩
    have e : ζ = (ζ.1, 0) := by
      refine Prod.ext rfl ?_
      change ζ.2 = 0
      rw [eq_smul_unitUp ζ.2, ← h, zero_smul]
    change (show Model k from mfderiv (manifoldModel (k + 1)) (cobordismModel (k + 1))
      (fun q => κ (q, 0)) q ζ.1) = v
    rw [mfderiv_face hd, ← Dζ]
    exact congrArg D e.symm
  have heq' : D ((1 - (τ : ℝ)) • ζ + (τ : ℝ) • (show Model k from (0, unitUp))) =
      D (show Model k from (u, 0)) := by
    rw [map_add, map_smul, map_smul, Dζ]
    exact heq.trans (mfderiv_face hd u)
  have h₁ := congrArg (fun z : Model k => z.2 0) (L.injective heq')
  change (1 - (τ : ℝ)) * ζ.2 0 + (τ : ℝ) * unitUp 0 = 0 at h₁
  rw [unitUp_apply, mul_one] at h₁
  rcases τ.2.1.eq_or_lt with h | h
  · rw [← h, sub_zero, one_mul, add_zero] at h₁
    exact pos.ne' h₁
  · have := mul_nonneg (sub_nonneg.2 τ.2.2) pos.le
    linarith

theorem continuous_faceVector {k : ℕ} {Q W : Type*} [TopologicalSpace Q]
    [ChartedSpace (ManifoldHalfSpace (k + 1)) Q] [IsManifold (manifoldModel (k + 1)) ∞ Q]
    [TopologicalSpace W] [ChartedSpace (ModelProd (ManifoldHalfSpace (k + 1))
      (EuclideanHalfSpace 1)) W] [IsManifold (cobordismModel (k + 1)) ∞ W]
    {κ : Q × unitInterval → W}
    (hκ : ∀ p : Q × unitInterval, (p.2 : ℝ) < 1 →
      IsLocalDiffeomorphAt (cobordismModel (k + 1)) (cobordismModel (k + 1)) ∞ κ p) :
    Continuous fun q : Q => (⟨κ (q, 0), mfderiv (cobordismModel (k + 1))
      (cobordismModel (k + 1)) κ (q, 0) (show Model k from (0, unitUp))⟩ :
        TangentBundle (cobordismModel (k + 1)) W) := by
  set A : Set (Q × unitInterval) := {p | (p.2 : ℝ) < 1} with hA
  have Ao : IsOpen A := isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const
  have hs : ContMDiffOn (cobordismModel (k + 1)) (cobordismModel (k + 1)) ∞ κ A :=
    fun p hp => (hκ p hp).contMDiffAt.contMDiffWithinAt
  have htm := hs.continuousOn_tangentMapWithin (by simp) Ao.uniqueMDiffOn
  set g : Q → TangentBundle (cobordismModel (k + 1)) (Q × unitInterval) := fun q =>
    (equivTangentBundleProd (manifoldModel (k + 1)) Q (𝓡∂ 1) unitInterval).symm
      (⟨q, 0⟩, ⟨0, unitUp⟩) with hg
  have gc : Continuous g := by
    refine (contMDiff_equivTangentBundleProd_symm (n := ∞)).continuous.comp
      (Continuous.prodMk ?_ continuous_const)
    exact (Bundle.contMDiff_zeroSection ℝ (TangentSpace (manifoldModel (k + 1)) (M := Q))
      (IB := manifoldModel (k + 1)) (n := ∞)).continuous
  have h := htm.comp_continuous gc fun q => by
    change ((0 : unitInterval) : ℝ) < 1
    norm_num
  refine h.congr fun q => ?_
  change tangentMapWithin (cobordismModel (k + 1)) (cobordismModel (k + 1)) κ A (g q) = _
  rw [tangentMapWithin_eq_tangentMap (Ao.uniqueMDiffWithinAt (by
    change ((0 : unitInterval) : ℝ) < 1
    norm_num)) ((hκ (q, 0) (by change ((0 : unitInterval) : ℝ) < 1; norm_num)).mdifferentiableAt
      (by simp))]
  rfl

theorem stablyHomotopic_conj_swapCoord' {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] {η : ProjectionBundle M} {s : ℕ}
    (F : StableFraming I η s) (a b : Fin s) : F.StablyHomotopic (F.conj (swapCoord a b)) := by
  by_cases hab : a = b
  · have e : F.conj (swapCoord a b) = F := by
      refine StableFraming.ext_toFun fun x p => ?_
      obtain ⟨v, w, c⟩ := p
      have h : ∀ c : Fin s → ℝ, swapCoord a b c = c ∧ (swapCoord a b).symm c = c := fun c => by
        constructor <;> funext l <;> simp only [swapCoord_apply, swapCoord_symm_apply, hab,
          Equiv.swap_self, Equiv.refl_apply]
      rw [StableFraming.conj_apply, (h c).2, (h _).1]
    rw [e]
    exact stablyHomotopic_of_homotopic (StableFraming.homotopic_self F)
  · exact stablyHomotopic_conj_swapCoord F hab

theorem IsBoundaryRestriction.congr {X : Type v} [TopologicalSpace X] {ξ : ProjectionBundle X}
    {k t : ℕ} {M : CompactManifold.{u} (manifoldModel (k + 1))}
    {N : CompactManifold.{u} (cobordismModel (k + 1))} {φ : C(M, X)} {ψ : C(N, X)}
    {G : StableFraming (cobordismModel (k + 1)) (ξ.pullback ψ) t} {f g : M → N}
    {ν : (x : M) → TangentSpace (cobordismModel (k + 1)) (f x)}
    {μ : (x : M) → TangentSpace (cobordismModel (k + 1)) (g x)}
    {F : StableFraming (manifoldModel (k + 1)) (ξ.pullback φ) (t + 1)}
    (h : IsBoundaryRestriction G f ν F) (hf : f = g) (hν : ∀ x, (show Model k from ν x) = μ x) :
    IsBoundaryRestriction G g μ F := by
  subst hf
  obtain rfl : ν = μ := funext hν
  exact h

theorem exists_sideRestriction {X : Type v} [TopologicalSpace X] {ξ : ProjectionBundle X}
    {k t n : ℕ} {Q : CompactManifold.{u} (manifoldModel (k + 1))}
    {W : CompactManifold.{u} (cobordismModel (k + 1))} {φ : C(Q, X)} {ψ : C(W, X)}
    (G : StableFraming (cobordismModel (k + 1)) (ξ.pullback ψ) t) (κ : Q × unitInterval → W)
    (hκ : ∀ p : Q × unitInterval, (p.2 : ℝ) < 1 →
      IsLocalDiffeomorphAt (cobordismModel (k + 1)) (cobordismModel (k + 1)) ∞ κ p)
    (hs : ContMDiff (manifoldModel (k + 1)) (cobordismModel (k + 1)) ∞ fun q => κ (q, 0))
    (hi : ∀ q, Injective (mfderiv (manifoldModel (k + 1)) (cobordismModel (k + 1))
      (fun q => κ (q, 0)) q))
    (hψ : ∀ q, ψ (κ (q, 0)) = φ q) (v : Q → Model k)
    (hvc : Continuous fun q => (⟨κ (q, 0), v q⟩ : TangentBundle (cobordismModel (k + 1)) W))
    (hv : ∀ q, v q ∈ posTangentConeAt (range (cobordismModel (k + 1)))
      (extChartAt (cobordismModel (k + 1)) (κ (q, 0)) (κ (q, 0))))
    (hr : ∀ q, v q ∉ range fun u : Fin (k + 1) → ℝ => (show Model k from
      mfderiv (manifoldModel (k + 1)) (cobordismModel (k + 1)) (fun q => κ (q, 0)) q u))
    (ε : ℝ) (hε : ε ≠ 0)
    {F : StableFraming (manifoldModel (k + 1)) (ξ.pullback φ) (t + 1)}
    (hF : IsBoundaryRestriction G (fun q => κ (q, 0)) (fun q => ε • v q) F) (hn : t ≤ n) :
    ∃ F' : StableFraming (manifoldModel (k + 1)) (ξ.pullback φ) (n + 1),
      IsBoundaryRestriction (G.extendTo n hn) (fun q => κ (q, 0))
        (fun q => ε • (show Model k from mfderiv (cobordismModel (k + 1))
          (cobordismModel (k + 1)) κ (q, 0) (show Model k from (0, unitUp)))) F' ∧
      F.StablyHomotopic F' := by
  set d : Q → Model k := fun q => mfderiv (cobordismModel (k + 1)) (cobordismModel (k + 1)) κ
    (q, 0) (show Model k from (0, unitUp)) with hd
  have dc : Continuous fun q => (⟨κ (q, 0), d q⟩ : TangentBundle (cobordismModel (k + 1)) W) :=
    continuous_faceVector hκ
  set ν : unitInterval → Q → Model k := fun τ q => ε • ((1 - (τ : ℝ)) • v q + (τ : ℝ) • d q)
    with hν
  have νc : Continuous fun p : unitInterval × Q =>
      (⟨κ (p.2, 0), ν p.1 p.2⟩ : TangentBundle (cobordismModel (k + 1)) W) := by
    refine continuous_smul_tangent (J := cobordismModel (k + 1))
      (continuous_add_tangent (J := cobordismModel (k + 1))
        (continuous_smul_tangent (J := cobordismModel (k + 1)) (hvc.comp continuous_snd)
          (continuous_const.sub (continuous_subtype_val.comp continuous_fst)))
        (continuous_smul_tangent (J := cobordismModel (k + 1)) (dc.comp continuous_snd)
          (continuous_subtype_val.comp continuous_fst))) continuous_const
  have νr : ∀ (τ : unitInterval) (q : Q), ν τ q ∉ range (mfderiv (manifoldModel (k + 1))
      (cobordismModel (k + 1)) (fun q => κ (q, 0)) q) := by
    rintro τ q ⟨u, hu⟩
    refine transverse_path (hκ (q, 0) (by change ((0 : unitInterval) : ℝ) < 1; norm_num)) (hv q)
      (hr q) τ (ε⁻¹ • (show Fin (k + 1) → ℝ from u)) ?_
    have h : (show Model k from mfderiv (manifoldModel (k + 1)) (cobordismModel (k + 1))
        (fun q => κ (q, 0)) q u) = ν τ q := hu
    set D : (Fin (k + 1) → ℝ) →L[ℝ] Model k := mfderiv (manifoldModel (k + 1))
      (cobordismModel (k + 1)) (fun q => κ (q, 0)) q with hD
    change _ = D (ε⁻¹ • (show Fin (k + 1) → ℝ from u))
    rw [map_smul, show D u = ν τ q from h]
    exact (inv_smul_smul₀ hε _).symm
  have hsw := isBoundaryRestriction_extendTo hF hn
  obtain ⟨F', hF'⟩ := exists_boundaryRestriction (G.extendTo n hn) (fun q => κ (q, 0)) hs hψ
    (ν 1) (νc.comp (Continuous.prodMk_right (1 : unitInterval))) (νr 1) hi
  have h₀ : IsBoundaryRestriction (G.extendTo n hn) (fun q => κ (q, 0)) (ν 0)
      ((F.extendTo (n + 1) (Nat.succ_le_succ hn)).conj
        (swapCoord ⟨t, Nat.lt_succ_of_le hn⟩ (Fin.last n))) := by
    refine hsw.congr rfl fun q => ?_
    change ε • v q = ε • ((1 - ((0 : unitInterval) : ℝ)) • v q + ((0 : unitInterval) : ℝ) • d q)
    rw [Set.Icc.coe_zero, sub_zero, one_smul, zero_smul, add_zero]
  refine ⟨F', hF'.congr rfl fun q => ?_, ?_⟩
  · change ε • ((1 - ((1 : unitInterval) : ℝ)) • v q + ((1 : unitInterval) : ℝ) • d q) = ε • d q
    rw [Set.Icc.coe_one, sub_self, zero_smul, zero_add, one_smul]
  · have hh := homotopic_boundaryRestriction hs hψ hi ν νc νr h₀ hF'
    exact ((stablyHomotopic_extendTo F (Nat.succ_le_succ hn)).trans
      (stablyHomotopic_conj_swapCoord' _ _ _)).trans (stablyHomotopic_of_homotopic hh)

def squashTime (t : unitInterval) : unitInterval :=
  projIcc 0 1 zero_le_one (min (t : ℝ) (3 * t - 3 / 2))

theorem continuous_squashTime : Continuous squashTime :=
  continuous_projIcc.comp (continuous_subtype_val.min
    ((continuous_const.mul continuous_subtype_val).sub continuous_const))

theorem squashTime_of_le {t : unitInterval} (h : (t : ℝ) ≤ 1 / 2) : squashTime t = 0 :=
  projIcc_of_le_left zero_le_one ((min_le_right _ _).trans (by linarith))

theorem squashTime_of_ge {t : unitInterval} (h : 3 / 4 ≤ (t : ℝ)) : squashTime t = t := by
  have e : min (t : ℝ) (3 * t - 3 / 2) = t := min_eq_left (by linarith)
  unfold squashTime
  rw [e, projIcc_val]

theorem squashTime_lt_one {t : unitInterval} (h : (t : ℝ) < 1) : (squashTime t : ℝ) < 1 := by
  change max 0 (min 1 (min (t : ℝ) (3 * t - 3 / 2))) < 1
  exact max_lt one_pos ((min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt h))

theorem isOpen_image_collar {k : ℕ} {Q W : Type*} [TopologicalSpace Q]
    [ChartedSpace (ManifoldHalfSpace (k + 1)) Q] [TopologicalSpace W]
    [ChartedSpace (ModelProd (ManifoldHalfSpace (k + 1)) (EuclideanHalfSpace 1)) W]
    {κ : Q × unitInterval → W}
    (hκ : ∀ p : Q × unitInterval, (p.2 : ℝ) < 1 →
      IsLocalDiffeomorphAt (cobordismModel (k + 1)) (cobordismModel (k + 1)) ∞ κ p) :
    IsOpen (κ '' {p | (p.2 : ℝ) < 1}) := by
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨ψ, hψ, he⟩ := Novikov.SmoothCobordism.Slide.exists_partialDiffeomorph_eqOn (hκ p hp)
  have hO : IsOpen (ψ.source ∩ {p : Q × unitInterval | (p.2 : ℝ) < 1}) :=
    ψ.open_source.inter (isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const)
  have h₁ := ψ.toOpenPartialHomeomorph.isOpen_image_of_subset_source hO inter_subset_left
  refine mem_of_superset (h₁.mem_nhds ⟨p, ⟨hψ, hp⟩, (he hψ).symm⟩) ?_
  rintro _ ⟨z, hz, rfl⟩
  exact ⟨z, hz.2, he hz.1⟩

theorem exists_squash {k : ℕ} {Q W : Type*} [TopologicalSpace Q] [CompactSpace Q]
    [ChartedSpace (ManifoldHalfSpace (k + 1)) Q] [TopologicalSpace W] [T2Space W]
    [ChartedSpace (ModelProd (ManifoldHalfSpace (k + 1)) (EuclideanHalfSpace 1)) W]
    {κ : Q × unitInterval → W} (hc : Continuous κ) (hi : Injective κ)
    (hκ : ∀ p : Q × unitInterval, (p.2 : ℝ) < 1 →
      IsLocalDiffeomorphAt (cobordismModel (k + 1)) (cobordismModel (k + 1)) ∞ κ p) :
    ∃ r : C(W, W), (∀ p, r (κ p) = κ (p.1, squashTime p.2)) ∧ ∀ w ∉ range κ, r w = w := by
  classical
  set r : W → W := fun w => if h : ∃ p, κ p = w then κ (h.choose.1, squashTime h.choose.2) else w
    with hr
  have h₁ : ∀ p, r (κ p) = κ (p.1, squashTime p.2) := fun p => by
    have h : ∃ p', κ p' = κ p := ⟨p, rfl⟩
    refine (dite_eq_left h).trans ?_
    rw [hi h.choose_spec]
  have h₂ : ∀ w ∉ range κ, r w = w := fun w hw => dite_eq_right (show ¬∃ p, κ p = w from hw)
  have emb := hc.isClosedEmbedding hi
  have c₁ : ContinuousOn r (range κ) := by
    rw [← image_univ]
    refine (emb.isEmbedding.isInducing.continuousOn_image_iff).2 ?_
    refine (hc.comp (continuous_fst.prodMk (continuous_squashTime.comp continuous_snd))
      ).continuousOn.congr fun p _ => h₁ p
  have c₂ : ContinuousOn r (κ '' {p | (p.2 : ℝ) < 1})ᶜ := by
    refine continuousOn_id.congr fun w hw => ?_
    by_cases h : w ∈ range κ
    · obtain ⟨p, rfl⟩ := h
      have hp : p.2 = 1 := Subtype.ext (le_antisymm p.2.2.2 (not_lt.1 fun h => hw ⟨p, h, rfl⟩))
      rw [h₁, squashTime_of_ge (by rw [hp]; norm_num)]
      rfl
    · exact h₂ w h
  have cover : range κ ∪ (κ '' {p | (p.2 : ℝ) < 1})ᶜ = univ := by
    refine eq_univ_of_forall fun w => ?_
    by_cases h : w ∈ κ '' {p | (p.2 : ℝ) < 1}
    · exact Or.inl (image_subset_range _ _ h)
    · exact Or.inr h
  have cr : Continuous r := by
    rw [← continuousOn_univ, ← cover]
    exact c₁.union_of_isClosed c₂ emb.isClosed_range (isOpen_image_collar hκ).isClosed_compl
  exact ⟨⟨r, cr⟩, h₁, h₂⟩

def packIn (k N a : ℕ) (ε : ℝ) (hε : ε * ε = 1) :
    (Model k × (Fin a → ℝ) × (Fin N → ℝ)) ≃L[ℝ]
      ((Fin (k + 1) → ℝ) × (Fin a → ℝ) × (Fin (N + 1) → ℝ)) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p => (p.1.1, p.2.1, Fin.snoc (α := fun _ => ℝ) p.2.2 (ε * p.1.2 0))
      map_add' := fun p q => by
        refine Prod.ext rfl (Prod.ext rfl (funext fun i => ?_))
        change (Fin.snoc (α := fun _ => ℝ) (p.2.2 + q.2.2) (ε * (p.1.2 0 + q.1.2 0)) :
          Fin (N + 1) → ℝ) i = (Fin.snoc (α := fun _ => ℝ) p.2.2 (ε * p.1.2 0) : Fin (N + 1) → ℝ) i +
            (Fin.snoc (α := fun _ => ℝ) q.2.2 (ε * q.1.2 0) : Fin (N + 1) → ℝ) i
        induction i using Fin.lastCases with
        | last => simp only [Fin.snoc_last, mul_add]
        | cast i => simp only [Fin.snoc_castSucc, Pi.add_apply]
      map_smul' := fun r p => by
        refine Prod.ext rfl (Prod.ext rfl (funext fun i => ?_))
        change (Fin.snoc (α := fun _ => ℝ) (r • p.2.2) (ε * (r * p.1.2 0)) : Fin (N + 1) → ℝ) i =
          r * (Fin.snoc (α := fun _ => ℝ) p.2.2 (ε * p.1.2 0) : Fin (N + 1) → ℝ) i
        induction i using Fin.lastCases with
        | last => simp only [Fin.snoc_last, mul_left_comm]
        | cast i => simp only [Fin.snoc_castSucc, Pi.smul_apply, smul_eq_mul]
      invFun := fun q => ((q.1, (ε * q.2.2 (Fin.last N)) • unitUp), q.2.1,
        fun i => q.2.2 i.castSucc)
      left_inv := fun p => by
        refine Prod.ext (Prod.ext rfl ?_) (Prod.ext rfl (funext fun i => ?_))
        · change (ε * (Fin.snoc (α := fun _ => ℝ) p.2.2 (ε * p.1.2 0) : Fin (N + 1) → ℝ)
            (Fin.last N)) • unitUp = p.1.2
          rw [Fin.snoc_last, ← mul_assoc, hε, one_mul]
          exact (eq_smul_unitUp p.1.2).symm
        · exact Fin.snoc_castSucc (α := fun _ => ℝ) _ _ _
      right_inv := fun q => by
        refine Prod.ext rfl (Prod.ext rfl (funext fun i => ?_))
        change (Fin.snoc (α := fun _ => ℝ) (fun i => q.2.2 i.castSucc)
          (ε * ((ε * q.2.2 (Fin.last N)) * unitUp 0)) : Fin (N + 1) → ℝ) i = q.2.2 i
        induction i using Fin.lastCases with
        | last => rw [Fin.snoc_last, unitUp_apply, mul_one, ← mul_assoc, hε, one_mul]
        | cast i => rw [Fin.snoc_castSucc] }

def packOut (k N r : ℕ) :
    ((Fin (k + 1) → ℝ) × (Fin r → ℝ) × (Fin (N + 1) → ℝ)) ≃L[ℝ]
      (Model k × (Fin r → ℝ) × (Fin N → ℝ)) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun o => ((o.1, o.2.2 (Fin.last N) • unitUp), o.2.1, fun i => o.2.2 i.castSucc)
      map_add' := fun p q => by
        refine Prod.ext (Prod.ext rfl ?_) rfl
        exact add_smul (p.2.2 (Fin.last N)) (q.2.2 (Fin.last N)) unitUp
      map_smul' := fun c p => by
        refine Prod.ext (Prod.ext rfl ?_) rfl
        exact mul_smul c (p.2.2 (Fin.last N)) unitUp
      invFun := fun p => (p.1.1, p.2.1, Fin.snoc (α := fun _ => ℝ) p.2.2 (p.1.2 0))
      left_inv := fun o => by
        refine Prod.ext rfl (Prod.ext rfl (funext fun i => ?_))
        change (Fin.snoc (α := fun _ => ℝ) (fun i => o.2.2 i.castSucc)
          (o.2.2 (Fin.last N) * unitUp 0) : Fin (N + 1) → ℝ) i = o.2.2 i
        induction i using Fin.lastCases with
        | last => rw [Fin.snoc_last, unitUp_apply, mul_one]
        | cast i => rw [Fin.snoc_castSucc]
      right_inv := fun p => by
        refine Prod.ext (Prod.ext rfl ?_) (Prod.ext rfl (funext fun i => ?_))
        · change (Fin.snoc (α := fun _ => ℝ) p.2.2 (p.1.2 0) : Fin (N + 1) → ℝ) (Fin.last N) •
            unitUp = p.1.2
          rw [Fin.snoc_last]
          exact (eq_smul_unitUp p.1.2).symm
        · exact Fin.snoc_castSucc (α := fun _ => ℝ) _ _ _ }

def midTime : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩

theorem exists_collarFraming {X : Type v} [TopologicalSpace X] {ξ : ProjectionBundle X} {k N : ℕ}
    {Q : CompactManifold.{u} (manifoldModel (k + 1))}
    {W : CompactManifold.{u} (cobordismModel (k + 1))} (ψ : C(W, X)) (φ : C(Q, X))
    (G : StableFraming (cobordismModel (k + 1)) (ξ.pullback ψ) N) (κ : Q × unitInterval → W)
    (hκc : Continuous κ) (hκi : Injective κ)
    (hκ : ∀ p : Q × unitInterval, (p.2 : ℝ) < 1 →
      IsLocalDiffeomorphAt (cobordismModel (k + 1)) (cobordismModel (k + 1)) ∞ κ p)
    (hφ : ∀ q, ψ (κ (q, 0)) = φ q)
    (H : unitInterval → StableFraming (manifoldModel (k + 1)) (ξ.pullback φ) (N + 1))
    (hH : Continuous fun p : unitInterval × TangentBundle (manifoldModel (k + 1)) Q ×
      (Fin ξ.amb → ℝ) × (Fin (N + 1) → ℝ) => (H p.1).toFun p.2.1.proj (p.2.1.2, p.2.2))
    (θ : unitInterval → unitInterval) (hθ : Continuous θ) (ε : ℝ) (hε : ε * ε = 1)
    (hend : IsBoundaryRestriction G (fun q => κ (q, 0))
      (fun q => ε • (show Model k from mfderiv (cobordismModel (k + 1))
        (cobordismModel (k + 1)) κ (q, 0) (show Model k from (0, unitUp)))) (H (θ midTime)))
    (m : C(W, X)) (hm : ∀ p : Q × unitInterval, (p.2 : ℝ) < 1 →
      m (κ p) = ψ (κ (p.1, squashTime p.2)))
    (hm' : ∀ w ∉ κ '' {p | (p.2 : ℝ) ≤ 3 / 4}, m w = ψ w) :
    ∃ F : StableFraming (cobordismModel (k + 1)) (ξ.pullback m) N,
      (∀ w ∉ κ '' {p | (p.2 : ℝ) ≤ 3 / 4}, F.toFun w = G.toFun w) ∧
      ∀ p : Q × unitInterval, (p.2 : ℝ) ≤ 1 / 2 → ∀ (ζ : Model k) (a : Fin ξ.amb → ℝ)
        (c : Fin N → ℝ),
        F.toFun (κ p) (show Model k from mfderiv (cobordismModel (k + 1))
          (cobordismModel (k + 1)) κ p ζ, a, c) =
          packOut k N ξ.rank ((H (θ p.2)).toFun p.1 (packIn k N ξ.amb ε hε (ζ, a, c))) := by
  classical
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  set A : Set (Q × unitInterval) := {p | (p.2 : ℝ) < 1} with hA
  have Ao : IsOpen A := isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const
  let low : Q × unitInterval → (Model k × (Fin ξ.amb → ℝ) × (Fin N → ℝ)) →L[ℝ]
      (Model k × (Fin ξ.rank → ℝ) × (Fin N → ℝ)) := fun p =>
    (packOut k N ξ.rank).toContinuousLinearMap.comp
      ((show ((Fin (k + 1) → ℝ) × (Fin ξ.amb → ℝ) × (Fin (N + 1) → ℝ)) →L[ℝ]
          (Fin (k + 1) → ℝ) × (Fin ξ.rank → ℝ) × (Fin (N + 1) → ℝ) from
        (H (θ p.2)).toFun p.1).comp (packIn k N ξ.amb ε hε).toContinuousLinearMap)
  let high : Q × unitInterval → (Model k × (Fin ξ.amb → ℝ) × (Fin N → ℝ)) →L[ℝ]
      (Model k × (Fin ξ.rank → ℝ) × (Fin N → ℝ)) := fun p =>
    (show (Model k × (Fin ξ.amb → ℝ) × (Fin N → ℝ)) →L[ℝ]
        Model k × (Fin ξ.rank → ℝ) × (Fin N → ℝ) from G.toFun (κ (p.1, squashTime p.2))).comp
      ((show Model k →L[ℝ] Model k from mfderiv (cobordismModel (k + 1)) (cobordismModel (k + 1))
        κ (p.1, squashTime p.2)).prodMap (ContinuousLinearMap.id ℝ ((Fin ξ.amb → ℝ) ×
          (Fin N → ℝ))))
  set Θ : Q × unitInterval → (Model k × (Fin ξ.amb → ℝ) × (Fin N → ℝ)) →L[ℝ]
      (Model k × (Fin ξ.rank → ℝ) × (Fin N → ℝ)) := fun p =>
    if (p.2 : ℝ) ≤ 1 / 2 then low p else high p with hΘ
  have meet : ∀ p : Q × unitInterval, (p.2 : ℝ) = 1 / 2 → low p = high p := by
    intro p hp
    have e : p.2 = midTime := Subtype.ext hp
    have e₀ : squashTime p.2 = 0 := squashTime_of_le hp.le
    have h0 : ((0 : unitInterval) : ℝ) < 1 := by norm_num
    have hd := (hκ (p.1, 0) h0).mdifferentiableAt hn
    refine ContinuousLinearMap.ext fun z => ?_
    obtain ⟨ζ, a, c⟩ := z
    have key := hend p.1 ζ.1 a (Fin.snoc (α := fun _ => ℝ) c (ε * ζ.2 0))
    dsimp only at key
    rw [Fin.snoc_last] at key
    have ec : (fun i : Fin N => (Fin.snoc (α := fun _ => ℝ) c (ε * ζ.2 0) : Fin (N + 1) → ℝ)
        i.castSucc) = c := funext fun i => Fin.snoc_castSucc (α := fun _ => ℝ) _ _ _
    rw [ec] at key
    set D : Model k →L[ℝ] Model k :=
      mfderiv (cobordismModel (k + 1)) (cobordismModel (k + 1)) κ (p.1, 0) with hD
    have ev : (show Model k from mfderiv (manifoldModel (k + 1)) (cobordismModel (k + 1))
        (fun q => κ (q, 0)) p.1 ζ.1) + (ε * ζ.2 0) • ε • D (0, unitUp) = D ζ := by
      rw [mfderiv_face hd, smul_smul, mul_right_comm, hε, one_mul, ← map_smul]
      refine (map_add D _ _).symm.trans (congrArg D (Prod.ext ?_ ?_))
      · change ζ.1 + ζ.2 0 • (0 : Fin (k + 1) → ℝ) = ζ.1
        rw [smul_zero, add_zero]
      · change 0 + ζ.2 0 • unitUp = ζ.2
        rw [zero_add]
        exact (eq_smul_unitUp ζ.2).symm
    have key' : (show (Fin (k + 1) → ℝ) × (Fin ξ.rank → ℝ) × (Fin (N + 1) → ℝ) from
        (H (θ midTime)).toFun p.1 (ζ.1, a, Fin.snoc (α := fun _ => ℝ) c (ε * ζ.2 0))) =
        (packOut k N ξ.rank).symm (show Model k × (Fin ξ.rank → ℝ) × (Fin N → ℝ) from
          G.toFun (κ (p.1, 0)) (show Model k from D ζ, a, c)) := by
      rw [← ev]
      exact key
    change packOut k N ξ.rank ((H (θ p.2)).toFun p.1
        (ζ.1, a, Fin.snoc (α := fun _ => ℝ) c (ε * ζ.2 0))) =
      (show Model k × (Fin ξ.rank → ℝ) × (Fin N → ℝ) from G.toFun (κ (p.1, squashTime p.2))
        (show Model k from mfderiv (cobordismModel (k + 1)) (cobordismModel (k + 1)) κ
          (p.1, squashTime p.2) ζ, a, c))
    rw [e, show squashTime midTime = 0 from e ▸ e₀]
    exact (congrArg (packOut k N ξ.rank) key').trans ((packOut k N ξ.rank).apply_symm_apply _)
  have Θc : ContinuousOn (fun z : TangentBundle (cobordismModel (k + 1)) (Q × unitInterval) ×
      (Fin ξ.amb → ℝ) × (Fin N → ℝ) => Θ z.1.proj (show Model k from z.1.2, z.2.1, z.2.2))
      {z | z.1.proj ∈ A} := by
    rw [continuousOn_iff_continuous_domRestrict]
    set S : Set (TangentBundle (cobordismModel (k + 1)) (Q × unitInterval) × (Fin ξ.amb → ℝ) ×
      (Fin N → ℝ)) := {z | z.1.proj ∈ A} with hS
    have base : Continuous fun z : S => z.1.1.proj :=
      (FiberBundle.continuous_proj (Model k) _).comp (continuous_fst.comp continuous_subtype_val)
    have tq : Continuous fun z : S => (⟨z.1.1.proj.1, (show Model k from z.1.1.2).1⟩ :
        TangentBundle (manifoldModel (k + 1)) Q) := by
      have h := (contMDiff_fst (I := manifoldModel (k + 1)) (J := 𝓡∂ 1) (M := Q)
        (N := unitInterval) (n := ∞)).continuous_tangentMap (by simp)
      refine (h.comp (continuous_fst.comp continuous_subtype_val)).congr fun z => ?_
      change tangentMap ((manifoldModel (k + 1)).prod (𝓡∂ 1)) (manifoldModel (k + 1)) Prod.fst
        z.1.1 = _
      rw [tangentMap_prodFst]
    have tv : Continuous fun z : S => (show Model k from z.1.1.2).2 := by
      have h := continuous_tangent_value (I := cobordismModel (k + 1))
        (f := fun p : Q × unitInterval => (p.2 : ℝ))
        ((contMDiff_subtypeVal_Icc (x := (0 : ℝ)) (y := 1) (n := ∞)).comp
          (contMDiff_snd (I := manifoldModel (k + 1)) (J := 𝓡∂ 1) (M := Q)))
      have h' : Continuous fun z : S => (show Model k from z.1.1.2).2 0 := by
        refine (h.comp (continuous_fst.comp continuous_subtype_val)).congr fun z => ?_
        have hv : MDifferentiableAt (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : unitInterval → ℝ) z.1.1.proj.2 :=
          (contMDiff_subtypeVal_Icc (x := (0 : ℝ)) (y := 1) (n := ∞)).mdifferentiableAt (by simp)
        have hc := mfderiv_comp (I := cobordismModel (k + 1)) (I' := 𝓡∂ 1) (I'' := 𝓘(ℝ))
          z.1.1.proj (g := (Subtype.val : unitInterval → ℝ)) (f := Prod.snd) hv
          mdifferentiableAt_snd
        have e := DFunLike.congr_fun hc z.1.1.2
        refine e.trans ?_
        change dtau z.1.1.proj.2 (mfderiv ((manifoldModel (k + 1)).prod (𝓡∂ 1)) (𝓡∂ 1) Prod.snd
          z.1.1.proj z.1.1.2) = _
        rw [mfderiv_snd]
        exact dtau_apply_of_lt _ z.2 _
      refine (h'.smul (continuous_const (y := unitUp))).congr fun z => ?_
      exact (eq_smul_unitUp _).symm
    have data : Continuous fun z : S => (z.1.2.1, z.1.2.2) :=
      continuous_snd.comp continuous_subtype_val
    have clow : Continuous fun z : S => low z.1.1.proj
        (show Model k from z.1.1.2, z.1.2.1, z.1.2.2) := by
      refine (packOut k N ξ.rank).continuous.comp ?_
      have h₁ : Continuous fun z : S => Fin.snoc (α := fun _ => ℝ) z.1.2.2
          (ε * (show Model k from z.1.1.2).2 0) := by
        refine continuous_pi fun i => ?_
        induction i using Fin.lastCases with
        | last =>
          simp only [Fin.snoc_last]
          exact continuous_const.mul ((PiLp.continuous_apply 2 _ 0).comp tv)
        | cast i =>
          simp only [Fin.snoc_castSucc]
          exact (continuous_apply i).comp (continuous_snd.comp data)
      have h₂ : Continuous fun z : S => (θ z.1.1.proj.2,
          ((⟨z.1.1.proj.1, (show Model k from z.1.1.2).1⟩ :
            TangentBundle (manifoldModel (k + 1)) Q), z.1.2.1,
            (Fin.snoc (α := fun _ => ℝ) z.1.2.2 (ε * (show Model k from z.1.1.2).2 0) :
              Fin (N + 1) → ℝ))) :=
        (hθ.comp (continuous_snd.comp base)).prodMk
          (tq.prodMk ((continuous_fst.comp data).prodMk h₁))
      exact hH.comp h₂
    have chigh : Continuous fun z : S => high z.1.1.proj
        (show Model k from z.1.1.2, z.1.2.1, z.1.2.2) := by
      have htm := (show ContMDiffOn (cobordismModel (k + 1)) (cobordismModel (k + 1)) ∞ κ A from
        fun p hp => (hκ p hp).contMDiffAt.contMDiffWithinAt).continuousOn_tangentMapWithin
          (by simp) Ao.uniqueMDiffOn
      set g : S → TangentBundle (cobordismModel (k + 1)) (Q × unitInterval) := fun z =>
        (equivTangentBundleProd (manifoldModel (k + 1)) Q (𝓡∂ 1) unitInterval).symm
          (⟨z.1.1.proj.1, (show Model k from z.1.1.2).1⟩,
            ⟨squashTime z.1.1.proj.2, (show Model k from z.1.1.2).2⟩) with hg
      have gc : Continuous g := by
        refine (contMDiff_equivTangentBundleProd_symm (n := ∞)).continuous.comp
          (tq.prodMk (continuous_iff_continuousAt.2 fun z => ?_))
        exact continuousAt_tangent_interval
          (continuous_squashTime.comp (continuous_snd.comp base)).continuousAt tv.continuousAt
          (squashTime_lt_one z.2)
      have gA : ∀ z : S, (g z).proj ∈ A := fun z => squashTime_lt_one z.2
      have h := htm.comp_continuous gc gA
      have h' : Continuous fun z : S => (tangentMapWithin (cobordismModel (k + 1))
          (cobordismModel (k + 1)) κ A (g z), z.1.2.1, z.1.2.2) := h.prodMk data
      refine (G.continuous.comp h').congr fun z => ?_
      have e : tangentMapWithin (cobordismModel (k + 1)) (cobordismModel (k + 1)) κ A (g z) =
          tangentMap (cobordismModel (k + 1)) (cobordismModel (k + 1)) κ (g z) :=
        tangentMapWithin_eq_tangentMap (Ao.uniqueMDiffWithinAt (gA z))
          ((hκ _ (gA z)).mdifferentiableAt hn)
      change G.toFun (tangentMapWithin (cobordismModel (k + 1)) (cobordismModel (k + 1)) κ A
        (g z)).proj (show Model k from (tangentMapWithin (cobordismModel (k + 1))
          (cobordismModel (k + 1)) κ A (g z)).2, z.1.2.1, z.1.2.2) = _
      rw [e]
      rfl
    have h := Continuous.if_le clow chigh (continuous_subtype_val.comp (continuous_snd.comp base))
      (continuous_const (y := (1 / 2 : ℝ))) fun z hz => by
        rw [meet _ hz]
    refine h.congr fun z => ?_
    change _ = Θ z.1.1.proj (show Model k from z.1.1.2, z.1.2.1, z.1.2.2)
    simp only [hΘ, comp_apply]
    split_ifs <;> rfl
  obtain ⟨E, hEq, hEapp, hEc⟩ := exists_pushFraming (J := cobordismModel (k + 1)) (Z := W)
    (Ψ := κ) (A := A) Ao (fun p hp => hκ p hp) hκi.injOn Θ Θc
  have outer : ∀ p : Q × unitInterval, (p.2 : ℝ) < 1 → 3 / 4 ≤ (p.2 : ℝ) →
      E (κ p) = G.toFun (κ p) := by
    intro p hp h34
    have e : squashTime p.2 = p.2 := squashTime_of_ge h34
    set L := (hκ p hp).mfderivToContinuousLinearEquiv hn with hL
    refine ContinuousLinearMap.ext fun z => ?_
    obtain ⟨ξ', a, c⟩ := z
    obtain ⟨ζ, rfl⟩ : ∃ ζ : Model k, (show Model k from mfderiv (cobordismModel (k + 1))
        (cobordismModel (k + 1)) κ p ζ) = ξ' := ⟨L.symm ξ', L.apply_symm_apply ξ'⟩
    refine (hEapp p hp ζ a c).trans ?_
    have e₁ : Θ p = high p := ite_eq_right (not_le.2 (by linarith))
    rw [e₁]
    change G.toFun (κ (p.1, squashTime p.2)) (show Model k from mfderiv (cobordismModel (k + 1))
      (cobordismModel (k + 1)) κ (p.1, squashTime p.2) ζ, a, c) = _
    rw [e]
    rfl
  set K : Set W := κ '' {p | (p.2 : ℝ) ≤ 3 / 4} with hK
  have Kc : IsClosed K := ((isClosed_le (continuous_subtype_val.comp continuous_snd)
    continuous_const).isCompact.image hκc).isClosed
  set F : W → (Model k × (Fin ξ.amb → ℝ) × (Fin N → ℝ)) →L[ℝ]
      (Model k × (Fin ξ.rank → ℝ) × (Fin N → ℝ)) := fun w =>
    if w ∈ K then E w else G.toFun w with hF
  have FE : ∀ p : Q × unitInterval, (p.2 : ℝ) < 1 → F (κ p) = E (κ p) := by
    intro p hp
    by_cases h : κ p ∈ K
    · exact ite_eq_left h
    · have h34 : 3 / 4 ≤ (p.2 : ℝ) := le_of_lt (not_le.1 fun h' => h ⟨p, h', rfl⟩)
      exact (ite_eq_right h).trans (outer p hp h34).symm
  have FG : ∀ w ∉ K, F w = G.toFun w := fun w hw => ite_eq_right hw
  have KA : ∀ w ∈ K, w ∈ κ '' A := fun w ⟨p, hp, h⟩ =>
    ⟨p, lt_of_le_of_lt (show (p.2 : ℝ) ≤ 3 / 4 from hp) (by norm_num), h⟩
  have fib : ∀ w, (∀ (v : Model k) (a : Fin ξ.amb → ℝ) (c : Fin N → ℝ),
      F w (v, ξ.proj (m w) a, c) = F w (v, a, c)) ∧
      BijOn (F w) {p | ξ.proj (m w) p.2.1 = p.2.1} univ := by
    intro w
    by_cases hw : w ∈ K
    swap
    · rw [FG w hw, hm' w hw]
      exact ⟨fun v a c => G.apply_proj w v a c, G.bijOn w⟩
    obtain ⟨p, hp, rfl⟩ := KA w hw
    have hp' : (p.2 : ℝ) < 1 := hp
    obtain ⟨L, -, hEL⟩ := hEq p hp
    rw [FE p hp', hm p hp', hEL]
    have key : (∀ (v : Model k) (a : Fin ξ.amb → ℝ) (c : Fin N → ℝ),
        Θ p (v, ξ.proj (ψ (κ (p.1, squashTime p.2))) a, c) = Θ p (v, a, c)) ∧
        BijOn (Θ p) {q | ξ.proj (ψ (κ (p.1, squashTime p.2))) q.2.1 = q.2.1} univ := by
      by_cases h : (p.2 : ℝ) ≤ 1 / 2
      · have e : Θ p = low p := ite_eq_left h
        have eψ : ψ (κ (p.1, squashTime p.2)) = φ p.1 := by
          rw [squashTime_of_le h]
          exact hφ _
        rw [e, eψ]
        have ap : ∀ (v : Fin (k + 1) → ℝ) (a : Fin ξ.amb → ℝ) (c : Fin (N + 1) → ℝ),
            (H (θ p.2)).toFun p.1 (v, ξ.proj (φ p.1) a, c) = (H (θ p.2)).toFun p.1 (v, a, c) :=
          (H (θ p.2)).apply_proj p.1
        refine ⟨fun v a c => congrArg (packOut k N ξ.rank) (ap _ _ _), ?_⟩
        have hb : BijOn (show (Fin (k + 1) → ℝ) × (Fin ξ.amb → ℝ) × (Fin (N + 1) → ℝ) →
              (Fin (k + 1) → ℝ) × (Fin ξ.rank → ℝ) × (Fin (N + 1) → ℝ) from
            (H (θ p.2)).toFun p.1) {q | ξ.proj (φ p.1) q.2.1 = q.2.1} univ :=
          (H (θ p.2)).bijOn p.1
        exact (packOut k N ξ.rank).bijective.bijOn_univ.comp
          (bijOn_comp_of_proj (P := fun a => ξ.proj (φ p.1) a = a) hb
            (packIn k N ξ.amb ε hε).bijective fun _ => rfl)
      · have e : Θ p = high p := ite_eq_right h
        have hs : (squashTime p.2 : ℝ) < 1 := squashTime_lt_one hp'
        set D := (hκ (p.1, squashTime p.2) hs).mfderivToContinuousLinearEquiv hn with hD
        rw [e]
        have ap : ∀ (v : Model k) (a : Fin ξ.amb → ℝ) (c : Fin N → ℝ),
            (show Model k × (Fin ξ.rank → ℝ) × (Fin N → ℝ) from
              G.toFun (κ (p.1, squashTime p.2)) (v, ξ.proj (ψ (κ (p.1, squashTime p.2))) a, c)) =
              G.toFun (κ (p.1, squashTime p.2)) (v, a, c) :=
          G.apply_proj _
        refine ⟨fun v a c => ap _ _ _, ?_⟩
        have hb : BijOn (show Model k × (Fin ξ.amb → ℝ) × (Fin N → ℝ) →
              Model k × (Fin ξ.rank → ℝ) × (Fin N → ℝ) from G.toFun (κ (p.1, squashTime p.2)))
            {q | ξ.proj (ψ (κ (p.1, squashTime p.2))) q.2.1 = q.2.1} univ := G.bijOn _
        exact bijOn_comp_of_proj (P := fun a => ξ.proj (ψ (κ (p.1, squashTime p.2))) a = a) hb
          (D.toLinearEquiv.prodCongr (LinearEquiv.refl ℝ ((Fin ξ.amb → ℝ) × (Fin N → ℝ)))).bijective
          fun _ => rfl
    refine ⟨fun v a c => key.1 _ _ _, ?_⟩
    exact bijOn_comp_of_proj (P := fun a => ξ.proj (ψ (κ (p.1, squashTime p.2))) a = a) key.2
      (L.symm.toLinearEquiv.prodCongr (LinearEquiv.refl ℝ ((Fin ξ.amb → ℝ) ×
        (Fin N → ℝ)))).bijective fun _ => rfl
  have Fc : Continuous fun z : TangentBundle (cobordismModel (k + 1)) W × (Fin ξ.amb → ℝ) ×
      (Fin N → ℝ) => F z.1.proj (show Model k from z.1.2, z.2.1, z.2.2) := by
    have base : Continuous fun z : TangentBundle (cobordismModel (k + 1)) W × (Fin ξ.amb → ℝ) ×
        (Fin N → ℝ) => z.1.proj := (FiberBundle.continuous_proj (Model k) _).comp continuous_fst
    refine continuous_iff_continuousAt.2 fun z => ?_
    by_cases hz : z.1.proj ∈ κ '' A
    · have h := hEc z hz
      refine h.congr ?_
      filter_upwards [base.continuousAt.preimage_mem_nhds
        ((isOpen_image_collar hκ).mem_nhds hz)] with y hy
      have FE' : ∀ w ∈ κ '' A, F w = E w := by
        rintro _ ⟨p, hp, rfl⟩
        exact FE p hp
      rw [FE' _ hy]
    · have hzK : z.1.proj ∉ K := fun h => hz (KA _ h)
      refine (G.continuous.continuousAt (x := z)).congr ?_
      filter_upwards [base.continuousAt.preimage_mem_nhds (Kc.isOpen_compl.mem_nhds hzK)] with y hy
      rw [FG _ hy]
      rfl
  refine ⟨⟨F, Fc, fun w => (fib w).1, fun w => (fib w).2⟩, FG, ?_⟩
  intro p hp ζ a c
  have hp' : (p.2 : ℝ) < 1 := hp.trans_lt (by norm_num)
  change F (κ p) _ = _
  rw [FE p hp']
  refine (hEapp p hp' ζ a c).trans ?_
  have e : Θ p = low p := ite_eq_left hp
  rw [e]
  rfl

theorem squash_side {k : ℕ} {Q W B : Type*} [TopologicalSpace Q]
    [ChartedSpace (ManifoldHalfSpace (k + 1)) Q] [IsManifold (manifoldModel (k + 1)) ∞ Q]
    [TopologicalSpace W]
    [ChartedSpace (ModelProd (ManifoldHalfSpace (k + 1)) (EuclideanHalfSpace 1)) W]
    {κ : Q × unitInterval → W}
    (hκ : ∀ p : Q × unitInterval, (p.2 : ℝ) < 1 →
      IsLocalDiffeomorphAt (cobordismModel (k + 1)) (cobordismModel (k + 1)) ∞ κ p)
    {r : C(W, W)} (hr : ∀ p, r (κ p) = κ (p.1, squashTime p.2)) (hr' : ∀ w ∉ range κ, r w = w)
    (side : B × unitInterval → W) (hinj : Injective side) (β : B → Q)
    (hβ : ∀ q ∈ (manifoldModel (k + 1)).boundary Q, ∃ b, β b = q)
    (hbd : ∀ p, side p ∈ (cobordismModel (k + 1)).boundary W)
    (hside : ∀ b t, ∃ s, κ (β b, t) = side (b, s)) (b : B) (s : unitInterval) :
    ∃ s', r (side (b, s)) = side (b, s') := by
  by_cases h : side (b, s) ∈ range κ
  swap
  · exact ⟨s, hr' _ h⟩
  obtain ⟨⟨q, t⟩, e⟩ := h
  rcases t.2.1.eq_or_lt with h0 | h0
  · have ht : t = 0 := Subtype.ext h0.symm
    refine ⟨s, ?_⟩
    rw [← e, hr]
    change κ (q, squashTime t) = κ (q, t)
    rw [squashTime_of_le (by rw [ht]; norm_num), ht]
  rcases t.2.2.eq_or_lt with h1 | h1
  · refine ⟨s, ?_⟩
    rw [← e, hr]
    change κ (q, squashTime t) = κ (q, t)
    rw [squashTime_of_ge (by rw [h1]; norm_num)]
  have hq := fst_mem_boundary (hκ (q, t) h1) h0 h1 (e ▸ hbd (b, s))
  obtain ⟨b₀, hb₀⟩ := hβ q hq
  obtain ⟨s₀, hs₀⟩ := hside b₀ t
  have eb : b₀ = b := by
    have h₂ : side (b₀, s₀) = side (b, s) := by rw [← hs₀, hb₀, e]
    exact (Prod.ext_iff.1 (hinj h₂)).1
  obtain ⟨s₁, hs₁⟩ := hside b₀ (squashTime t)
  refine ⟨s₁, ?_⟩
  rw [← e, hr]
  change κ (q, squashTime t) = side (b, s₁)
  rw [← hb₀, hs₁, eb]

theorem NormalBordism.exists_composite {X : Type v} [TopologicalSpace X] {ξ : ProjectionBundle X}
    {k : ℕ} {P P' P'' : NormalMap.{u} ξ (k + 1)} {B B' : CompactManifold.{u} (closedModel k)}
    {c : RelativeCobordism P.manifold P'.manifold B}
    {c' : RelativeCobordism P'.manifold P''.manifold B'} (G₁ : NormalBordism P P' c)
    (G₂ : NormalBordism P' P'' c') (C : Composition c c') :
    ∃ (G : NormalBordism P P'' C.d) (r : C(c.total, c.total)),
      (∀ p, r (C.κ₁ p) = C.κ₁ (p.1, squashTime p.2)) ∧ (∀ w ∉ range C.κ₁, r w = w) ∧
      ∀ a, G.map (C.first a) = G₁.map (r a) := by
  classical
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  set d := C.d with hd
  obtain ⟨r₁, r₁κ, r₁o⟩ := exists_squash C.continuous₁ C.injective₁ C.local₁
  obtain ⟨r₂, r₂κ, r₂o⟩ := exists_squash C.continuous₂ C.injective₂ C.local₂
  set m₁ : C(c.total, X) := G₁.map.comp r₁ with hm₁
  set m₂ : C(c'.total, X) := G₂.map.comp r₂ with hm₂
  have h0 : ((0 : unitInterval) : ℝ) < 1 := by norm_num
  have up : (fun q => C.κ₁ (q, 0)) = c.upper := funext C.zero₁
  have low : (fun q => C.κ₂ (q, 0)) = c'.lower := funext C.zero₂
  have ups : ContMDiff (manifoldModel (k + 1)) (cobordismModel (k + 1)) ∞
      fun q => C.κ₁ (q, 0) := by
    rw [up]
    exact c.upper_isSmoothEmbedding.contMDiff
  have lows : ContMDiff (manifoldModel (k + 1)) (cobordismModel (k + 1)) ∞
      fun q => C.κ₂ (q, 0) := by
    rw [low]
    exact c'.lower_isSmoothEmbedding.contMDiff
  have upi : ∀ q, Injective (mfderiv (manifoldModel (k + 1)) (cobordismModel (k + 1))
      (fun q => C.κ₁ (q, 0)) q) := by
    rw [up]
    exact fun q => (c.upper_isSmoothEmbedding.isImmersion.isImmersionAt q).mfderiv_injective hn
  have lowi : ∀ q, Injective (mfderiv (manifoldModel (k + 1)) (cobordismModel (k + 1))
      (fun q => C.κ₂ (q, 0)) q) := by
    rw [low]
    exact fun q => (c'.lower_isSmoothEmbedding.isImmersion.isImmersionAt q).mfderiv_injective hn
  have upψ : ∀ q, G₁.map (C.κ₁ (q, 0)) = P'.map q := fun q => by
    rw [C.zero₁]
    exact G₁.map_upper q
  have lowψ : ∀ q, G₂.map (C.κ₂ (q, 0)) = P'.map q := fun q => by
    rw [C.zero₂]
    exact G₂.map_lower q
  set v₁ : P'.manifold → Model k := fun q => G₁.inward' q with hv₁
  set v₂ : P'.manifold → Model k := fun q => G₂.inward q with hv₂
  have face : ∀ {W : Type u} [TopologicalSpace W]
      [ChartedSpace (ModelProd (ManifoldHalfSpace (k + 1)) (EuclideanHalfSpace 1)) W]
      [IsManifold (cobordismModel (k + 1)) ∞ W] (f g : P'.manifold → W) (v : P'.manifold → Model k),
      f = g → IsInwardNormal (manifoldModel (k + 1)) (cobordismModel (k + 1)) g v →
      (Continuous fun q => (⟨f q, v q⟩ : TangentBundle (cobordismModel (k + 1)) W)) ∧
      (∀ q, v q ∈ posTangentConeAt (range (cobordismModel (k + 1)))
        (extChartAt (cobordismModel (k + 1)) (f q) (f q))) ∧
      ∀ q, v q ∉ range fun u : Fin (k + 1) → ℝ => (show Model k from
        mfderiv (manifoldModel (k + 1)) (cobordismModel (k + 1)) f q u) := by
    intro W _ _ _ f g v e hv
    subst e
    exact ⟨hv.continuous, hv.mem_cone, hv.notMem_range⟩
  obtain ⟨v₁c, v₁m, v₁r⟩ := face _ _ v₁ up G₁.isInwardNormal_inward'
  obtain ⟨v₂c, v₂m, v₂r⟩ := face _ _ v₂ low G₂.isInwardNormal_inward
  obtain ⟨F₁, hF₁, sF₁⟩ := G₁.restrict_upper
  obtain ⟨F₂, hF₂, sF₂⟩ := G₂.restrict_lower
  have hF₁' : IsBoundaryRestriction G₁.framing (fun q => C.κ₁ (q, 0))
      (fun q => (-1 : ℝ) • v₁ q) F₁ := by
    refine hF₁.congr up.symm fun q => ?_
    change -v₁ q = (-1 : ℝ) • v₁ q
    rw [neg_one_smul]
  have hF₂' : IsBoundaryRestriction G₂.framing (fun q => C.κ₂ (q, 0))
      (fun q => (1 : ℝ) • v₂ q) F₂ := by
    refine hF₂.congr low.symm fun q => ?_
    change v₂ q = (1 : ℝ) • v₂ q
    rw [one_smul]
  set N₀ := max G₁.stab G₂.stab with hN₀
  obtain ⟨H₁, hH₁, s₁⟩ := exists_sideRestriction (n := N₀) G₁.framing C.κ₁ C.local₁ ups upi upψ v₁
    v₁c v₁m v₁r (-1) (by norm_num) hF₁' (le_max_left _ _)
  obtain ⟨H₂, hH₂, s₂⟩ := exists_sideRestriction (n := N₀) G₂.framing C.κ₂ C.local₂ lows lowi lowψ
    v₂ v₂c v₂m v₂r 1 one_ne_zero hF₂' (le_max_right _ _)
  have s₁₂ : H₁.StablyHomotopic H₂ :=
    (s₁.symm.trans sF₁.symm).trans (sF₂.trans s₂)
  obtain ⟨N', hN₁, hN₂, hh⟩ := (StableFraming.stablyHomotopic_iff H₁ H₂).1 s₁₂
  set N := max N' (N₀ + 1) with hN
  have hNN : N₀ ≤ N := (Nat.le_succ N₀).trans (le_max_right _ _)
  have h₁N : G₁.stab ≤ N := (le_max_left _ _).trans hNN
  have h₂N : G₂.stab ≤ N := (le_max_right _ _).trans hNN
  have hhN : (H₁.extendTo (N + 1) (Nat.succ_le_succ hNN)).Homotopic
      (H₂.extendTo (N + 1) (Nat.succ_le_succ hNN)) := by
    have h := hh.extendTo (show N' ≤ N + 1 from (le_max_left _ _).trans (Nat.le_succ N))
    rwa [StableFraming.extendTo_extendTo, StableFraming.extendTo_extendTo] at h
  set σ := swapCoord (⟨N₀, Nat.lt_succ_of_le hNN⟩ : Fin (N + 1)) (Fin.last N) with hσ
  have E₁ := isBoundaryRestriction_extendTo hH₁ hNN
  have E₂ := isBoundaryRestriction_extendTo hH₂ hNN
  rw [StableFraming.extendTo_extendTo] at E₁ E₂
  obtain ⟨H, H0, H1, Hc⟩ := homotopic_conj hhN σ
  have half₁ : (projIcc (0 : ℝ) 1 zero_le_one (1 - 2 * (midTime : ℝ)) : unitInterval) = 0 := by
    change projIcc (0 : ℝ) 1 zero_le_one (1 - 2 * (1 / 2)) = 0
    rw [show (1 : ℝ) - 2 * (1 / 2) = 0 by norm_num, projIcc_left]
    rfl
  have half₂ : (projIcc (0 : ℝ) 1 zero_le_one (2 * (midTime : ℝ)) : unitInterval) = 1 := by
    change projIcc (0 : ℝ) 1 zero_le_one (2 * (1 / 2)) = 1
    rw [show (2 : ℝ) * (1 / 2) = 1 by norm_num, projIcc_right]
    rfl
  set θ₁ : unitInterval → unitInterval := fun t => projIcc 0 1 zero_le_one (1 - 2 * (t : ℝ))
    with hθ₁
  set θ₂ : unitInterval → unitInterval := fun t => projIcc 0 1 zero_le_one (2 * (t : ℝ)) with hθ₂
  have θ₁c : Continuous θ₁ := continuous_projIcc.comp
    (continuous_const.sub (continuous_const.mul continuous_subtype_val))
  have θ₂c : Continuous θ₂ := continuous_projIcc.comp
    (continuous_const.mul continuous_subtype_val)
  have out : ∀ {W : Type u} [TopologicalSpace W] (κ : P'.manifold × unitInterval → W)
      (r : C(W, W)), (∀ p, r (κ p) = κ (p.1, squashTime p.2)) →
      (∀ w ∉ range κ, r w = w) → ∀ w ∉ κ '' {p | (p.2 : ℝ) ≤ 3 / 4}, r w = w := by
    intro W _ κ r hr hr' w hw
    by_cases h : w ∈ range κ
    · obtain ⟨p, rfl⟩ := h
      have h34 : 3 / 4 ≤ (p.2 : ℝ) := le_of_lt (not_le.1 fun h' => hw ⟨p, h', rfl⟩)
      rw [hr, squashTime_of_ge h34]
    · exact hr' w h
  have o₁ := out C.κ₁ r₁ r₁κ r₁o
  have o₂ := out C.κ₂ r₂ r₂κ r₂o
  obtain ⟨W₁, W₁out, W₁in⟩ := exists_collarFraming G₁.map P'.map (G₁.framing.extendTo N h₁N)
    C.κ₁ C.continuous₁ C.injective₁ C.local₁ upψ H Hc θ₁ θ₁c (-1) (by norm_num) (by
      rw [show θ₁ midTime = 0 from half₁, H0]
      exact E₁) m₁ (fun p _ => congrArg G₁.map (r₁κ p)) (fun w hw => congrArg G₁.map (o₁ w hw))
  obtain ⟨W₂, W₂out, W₂in⟩ := exists_collarFraming G₂.map P'.map (G₂.framing.extendTo N h₂N)
    C.κ₂ C.continuous₂ C.injective₂ C.local₂ lowψ H Hc θ₂ θ₂c 1 (by norm_num) (by
      rw [show θ₂ midTime = 1 from half₂, H1]
      exact E₂) m₂ (fun p _ => congrArg G₂.map (r₂κ p)) (fun w hw => congrArg G₂.map (o₂ w hw))
  have lowA : ∀ v, c.lower v ∈ upperCompl c := fun v => (C.lower_eq v).1
  have upA : ∀ v, c'.upper v ∈ lowerCompl c' := fun v => (C.upper_eq v).1
  have κ₁A : ∀ (q : P'.manifold) (t : unitInterval), 0 < (t : ℝ) → C.κ₁ (q, t) ∈ upperCompl c := by
    intro q t ht ⟨q', hq'⟩
    rw [← C.zero₁] at hq'
    have h := congrArg (fun p : P'.manifold × unitInterval => (p.2 : ℝ)) (C.injective₁ hq')
    change (0 : ℝ) = t at h
    exact ht.ne h
  have κ₂A : ∀ (q : P'.manifold) (t : unitInterval), 0 < (t : ℝ) → C.κ₂ (q, t) ∈ lowerCompl c' := by
    intro q t ht ⟨q', hq'⟩
    rw [← C.zero₂] at hq'
    have h := congrArg (fun p : P'.manifold × unitInterval => (p.2 : ℝ)) (C.injective₂ hq')
    change (0 : ℝ) = t at h
    exact ht.ne h
  have m₁₂ : ∀ a b, C.first a = C.second b → m₁ a = m₂ b := by
    intro a b hab
    obtain ⟨q, t, t0, t2, ha, hb⟩ := (C.matching a b).1 hab
    have t2' : (halfFlip t : ℝ) ≤ 1 / 2 := by
      rw [coe_halfFlip t2.le]
      linarith
    change G₁.map (r₁ (a : c.total)) = G₂.map (r₂ (b : c'.total))
    rw [ha, hb, r₁κ, r₂κ, squashTime_of_le t2.le, squashTime_of_le t2', upψ, lowψ]
  have side₁ : ∀ b s, m₁ (c.side (b, s)) = P.map (c.boundary₀ b) := by
    intro b s
    obtain ⟨s', hs'⟩ := squash_side C.local₁ r₁κ r₁o c.side
      c.side_isSmoothEmbedding.isEmbedding.injective c.boundary₁
      (fun q hq => show q ∈ range c.boundary₁.toFun from c.boundary₁.range_eq.symm ▸ hq)
      (fun p => by
        rw [c.boundary_total]
        exact Or.inl (Or.inr (mem_range_self _))) C.side₁ b s
    change G₁.map (r₁ (c.side (b, s))) = _
    rw [hs']
    exact G₁.map_side b s'
  have side₂ : ∀ b s, m₂ (c'.side (b, s)) = P'.map (c'.boundary₀ b) := by
    intro b s
    obtain ⟨s', hs'⟩ := squash_side C.local₂ r₂κ r₂o c'.side
      c'.side_isSmoothEmbedding.isEmbedding.injective c'.boundary₀
      (fun q hq => show q ∈ range c'.boundary₀.toFun from c'.boundary₀.range_eq.symm ▸ hq)
      (fun p => by
        rw [c'.boundary_total]
        exact Or.inl (Or.inr (mem_range_self _))) C.side₂ b s
    change G₂.map (r₂ (c'.side (b, s))) = _
    rw [hs']
    exact G₂.map_side b s'
  cases isEmpty_or_nonempty d.total with
  | inl he =>
    have hV : IsEmpty P.manifold := ⟨fun v => he.false (d.lower v)⟩
    have hV'' : IsEmpty P''.manifold := ⟨fun v => he.false (d.upper v)⟩
    have hB : IsEmpty B := ⟨fun b => hV.false (c.boundary₀ b)⟩
    let md₀ : C(d.total, X) := ⟨fun w => (he.false w).elim,
      continuous_iff_continuousAt.2 fun w => (he.false w).elim⟩
    let F₀ : StableFraming (cobordismModel (k + 1)) (ξ.pullback md₀) 0 :=
      { toFun := fun w => (he.false w).elim
        continuous := continuous_iff_continuousAt.2 fun a => (he.false a.1.proj).elim
        apply_proj := fun w => (he.false w).elim
        bijOn := fun w => (he.false w).elim }
    have empty : ∀ {M : Type u} [TopologicalSpace M]
        [ChartedSpace (ManifoldHalfSpace (k + 1)) M] [IsManifold (manifoldModel (k + 1)) ∞ M]
        [IsEmpty M] {η : ProjectionBundle M} {s t : ℕ}
        (F : StableFraming (manifoldModel (k + 1)) η s)
        (F' : StableFraming (manifoldModel (k + 1)) η t), F.StablyHomotopic F' := by
      intro M _ _ _ hM η s t F F'
      refine (StableFraming.stablyHomotopic_iff F F').2
        ⟨max s t, le_max_left _ _, le_max_right _ _, ?_⟩
      have e : F.extendTo (max s t) (le_max_left _ _) = F'.extendTo (max s t) (le_max_right _ _) :=
        StableFraming.ext_toFun fun x => (hM.false x).elim
      rw [e]
      exact StableFraming.homotopic_self _
    let F₅ : StableFraming (manifoldModel (k + 1)) (ξ.pullback P.map) (0 + 1) :=
      { toFun := fun w => (hV.false w).elim
        continuous := continuous_iff_continuousAt.2 fun a => (hV.false a.1.proj).elim
        apply_proj := fun w => (hV.false w).elim
        bijOn := fun w => (hV.false w).elim }
    let F₆ : StableFraming (manifoldModel (k + 1)) (ξ.pullback P''.map) (0 + 1) :=
      { toFun := fun w => (hV''.false w).elim
        continuous := continuous_iff_continuousAt.2 fun a => (hV''.false a.1.proj).elim
        apply_proj := fun w => (hV''.false w).elim
        bijOn := fun w => (hV''.false w).elim }
    refine ⟨{
      map := md₀
      map_lower := fun v => (hV.false v).elim
      map_upper := fun v => (hV''.false v).elim
      map_side := fun b => (hB.false b).elim
      stab := 0
      framing := F₀
      inward := fun v => (hV.false v).elim
      isInwardNormal_inward := ⟨continuous_iff_continuousAt.2 fun a => (hV.false a).elim,
        fun v => (hV.false v).elim, fun v => (hV.false v).elim⟩
      restrict_lower := ⟨F₅, fun v => (hV.false v).elim, empty _ _⟩
      inward' := fun v => (hV''.false v).elim
      isInwardNormal_inward' := ⟨continuous_iff_continuousAt.2 fun a => (hV''.false a).elim,
        fun v => (hV''.false v).elim, fun v => (hV''.false v).elim⟩
      restrict_upper := ⟨F₆, fun v => (hV''.false v).elim, empty _ _⟩ }, r₁, r₁κ, r₁o,
      fun a => (he.false (C.first a)).elim⟩
  | inr hne =>
  obtain ⟨z₀⟩ := hne
  set Ψ₁ : c.total → d.total := fun w => if h : w ∈ upperCompl c then C.first ⟨w, h⟩ else z₀ with hΨ₁
  set Ψ₂ : c'.total → d.total := fun w => if h : w ∈ lowerCompl c' then C.second ⟨w, h⟩ else z₀
    with hΨ₂
  have Ψ₁v : ∀ w (h : w ∈ upperCompl c), Ψ₁ w = C.first ⟨w, h⟩ := fun w h => dite_eq_left h
  have Ψ₂v : ∀ w (h : w ∈ lowerCompl c'), Ψ₂ w = C.second ⟨w, h⟩ := fun w h => dite_eq_left h
  have Ψ₁l : ∀ w ∈ (upperCompl c : Set c.total),
      IsLocalDiffeomorphAt (cobordismModel (k + 1)) (cobordismModel (k + 1)) ∞ Ψ₁ w :=
    fun w hw => isLocalDiffeomorphAt_extend _ C.first_local Ψ₁v w hw
  have Ψ₂l : ∀ w ∈ (lowerCompl c' : Set c'.total),
      IsLocalDiffeomorphAt (cobordismModel (k + 1)) (cobordismModel (k + 1)) ∞ Ψ₂ w :=
    fun w hw => isLocalDiffeomorphAt_extend _ C.second_local Ψ₂v w hw
  have Ψ₁i : InjOn Ψ₁ (upperCompl c : Set c.total) := fun a ha b hb e => by
    rw [Ψ₁v a ha, Ψ₁v b hb] at e
    exact congrArg Subtype.val (C.first_injective e)
  have Ψ₂i : InjOn Ψ₂ (lowerCompl c' : Set c'.total) := fun a ha b hb e => by
    rw [Ψ₂v a ha, Ψ₂v b hb] at e
    exact congrArg Subtype.val (C.second_injective e)
  have img₁ : Ψ₁ '' (upperCompl c : Set c.total) = range C.first := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨⟨w, hw⟩, (Ψ₁v w hw).symm⟩
    · rintro ⟨a, rfl⟩
      exact ⟨a, a.2, Ψ₁v _ a.2⟩
  have img₂ : Ψ₂ '' (lowerCompl c' : Set c'.total) = range C.second := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨⟨w, hw⟩, (Ψ₂v w hw).symm⟩
    · rintro ⟨a, rfl⟩
      exact ⟨a, a.2, Ψ₂v _ a.2⟩
  have cover : ∀ z, z ∈ Ψ₁ '' (upperCompl c : Set c.total) ∨
      z ∈ Ψ₂ '' (lowerCompl c' : Set c'.total) := fun z => by
    rw [img₁, img₂]
    exact C.cover z
  set md : d.total → X := fun z => if h : ∃ a, C.first a = z then m₁ h.choose
    else m₂ (Classical.choose (show ∃ b : lowerCompl c', C.second b = z from
      (C.cover z).resolve_left h)).1 with hmd
  have md₁ : ∀ a, md (C.first a) = m₁ a := fun a => by
    have h : ∃ a', C.first a' = C.first a := ⟨a, rfl⟩
    refine (dite_eq_left h).trans ?_
    rw [C.first_injective h.choose_spec]
  have md₂ : ∀ b, md (C.second b) = m₂ b := fun b => by
    by_cases h : ∃ a, C.first a = C.second b
    · obtain ⟨a, ha⟩ := h
      rw [← ha, md₁]
      exact m₁₂ a b ha
    · refine (dite_eq_right h).trans (congrArg (fun a : lowerCompl c' => m₂ a.1)
        (C.second_injective ?_))
      exact Classical.choose_spec (show ∃ b' : lowerCompl c', C.second b' = C.second b from
        ⟨b, rfl⟩)
  have mdΨ₁ : ∀ w ∈ upperCompl c, md (Ψ₁ w) = m₁ w := fun w hw => by
    rw [Ψ₁v w hw, md₁]
  have mdΨ₂ : ∀ w ∈ lowerCompl c', md (Ψ₂ w) = m₂ w := fun w hw => by
    rw [Ψ₂v w hw, md₂]
  have mdc : Continuous md := by
    have key : ∀ {W : Type u} [TopologicalSpace W]
        [ChartedSpace (ModelProd (ManifoldHalfSpace (k + 1)) (EuclideanHalfSpace 1)) W]
        (Ψ : W → d.total) (m : C(W, X)) (A : Opens W),
        (∀ w ∈ A, IsLocalDiffeomorphAt (cobordismModel (k + 1)) (cobordismModel (k + 1)) ∞ Ψ w) →
        (∀ w ∈ A, md (Ψ w) = m w) → ∀ w ∈ A, ContinuousAt md (Ψ w) := by
      intro W _ _ Ψ m A hl he w hw
      set inv := (hl w hw).localInverse with hinv
      have hmem := (hl w hw).localInverse_mem_source
      have hiw : inv (Ψ w) = w := (hl w hw).localInverse_left_inv
        (hl w hw).localInverse_mem_target
      have ic : ContinuousAt inv (Ψ w) := (hl w hw).continuousAt_localInverse
      have h₁ : ∀ᶠ z in 𝓝 (Ψ w), inv z ∈ A := by
        refine ic.preimage_mem_nhds ?_
        rw [hiw]
        exact A.isOpen.mem_nhds hw
      refine (m.continuous.continuousAt.comp ic).congr ?_
      filter_upwards [inv.open_source.mem_nhds hmem, h₁] with z hz hzA
      change m (inv z) = md z
      rw [← he _ hzA]
      exact congrArg md ((hl w hw).localInverse_right_inv hz)
    refine continuous_iff_continuousAt.2 fun z => ?_
    rcases cover z with ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩
    · exact key Ψ₁ m₁ (upperCompl c) Ψ₁l mdΨ₁ w hw
    · exact key Ψ₂ m₂ (lowerCompl c') Ψ₂l mdΨ₂ w hw
  obtain ⟨E₁f, E₁eq, E₁app, E₁c⟩ := exists_pushFraming (J := cobordismModel (k + 1))
    (Z := d.total) (Ψ := Ψ₁) (A := (upperCompl c : Set c.total)) (upperCompl c).isOpen Ψ₁l Ψ₁i
    (fun w => (show (Model k × (Fin ξ.amb → ℝ) × (Fin N → ℝ)) →L[ℝ]
      Model k × (Fin ξ.rank → ℝ) × (Fin N → ℝ) from W₁.toFun w)) W₁.continuous.continuousOn
  obtain ⟨E₂f, E₂eq, E₂app, E₂c⟩ := exists_pushFraming (J := cobordismModel (k + 1))
    (Z := d.total) (Ψ := Ψ₂) (A := (lowerCompl c' : Set c'.total)) (lowerCompl c').isOpen Ψ₂l Ψ₂i
    (fun w => (show (Model k × (Fin ξ.amb → ℝ) × (Fin N → ℝ)) →L[ℝ]
      Model k × (Fin ξ.rank → ℝ) × (Fin N → ℝ) from W₂.toFun w)) W₂.continuous.continuousOn
  have compat : ∀ z, z ∈ Ψ₁ '' (upperCompl c : Set c.total) →
      z ∈ Ψ₂ '' (lowerCompl c' : Set c'.total) → E₁f z = E₂f z := by
    rintro z ⟨a, ha, rfl⟩ ⟨b, hb, e⟩
    have hm : C.first ⟨a, ha⟩ = C.second ⟨b, hb⟩ := by
      rw [← Ψ₁v a ha, ← Ψ₂v b hb, e]
    obtain ⟨q, t, t0, t2, hat, hbt⟩ := (C.matching _ _).1 hm
    change a = C.κ₁ (q, t) at hat
    change b = C.κ₂ (q, halfFlip t) at hbt
    have t1 : (t : ℝ) < 1 := t2.trans (by norm_num)
    have s2 : (halfFlip t : ℝ) ≤ 1 / 2 := by
      rw [coe_halfFlip t2.le]
      linarith
    have s0 : 0 < (halfFlip t : ℝ) := by
      rw [coe_halfFlip t2.le]
      linarith
    have s1 : (halfFlip t : ℝ) < 1 := s2.trans_lt (by norm_num)
    set p : P'.manifold × unitInterval := (q, t) with hp
    set τ : P'.manifold × unitInterval → P'.manifold × unitInterval :=
      fun p => (p.1, halfFlip p.2) with hτ
    have hτd : MDifferentiableAt (cobordismModel (k + 1)) (cobordismModel (k + 1)) τ p :=
      (show MDifferentiableAt ((manifoldModel (k + 1)).prod (𝓡∂ 1))
          ((manifoldModel (k + 1)).prod (𝓡∂ 1)) τ p from
        mdifferentiableAt_fst.prodMk
          (MDifferentiableAt.comp (g := halfFlip) (f := Prod.snd) p
            ((contMDiffAt_halfFlip t0 t2).mdifferentiableAt hn) mdifferentiableAt_snd))
    have eq : Ψ₁ ∘ C.κ₁ =ᶠ[𝓝 p] (Ψ₂ ∘ C.κ₂) ∘ τ := by
      have ho : ∀ᶠ p' : P'.manifold × unitInterval in 𝓝 p, 0 < (p'.2 : ℝ) ∧ (p'.2 : ℝ) < 1 / 2 := by
        have hc : Continuous fun p' : P'.manifold × unitInterval => (p'.2 : ℝ) :=
          continuous_subtype_val.comp continuous_snd
        exact (hc.continuousAt.eventually (lt_mem_nhds t0)).and
          (hc.continuousAt.eventually (gt_mem_nhds t2))
      filter_upwards [ho] with p' hp'
      obtain ⟨p0, p2⟩ := hp'
      have f0 : 0 < (halfFlip p'.2 : ℝ) := by
        rw [coe_halfFlip p2.le]
        linarith
      change Ψ₁ (C.κ₁ p') = Ψ₂ (C.κ₂ (p'.1, halfFlip p'.2))
      rw [Ψ₁v _ (κ₁A p'.1 p'.2 p0), Ψ₂v _ (κ₂A p'.1 _ f0)]
      exact (C.matching _ _).2 ⟨p'.1, p'.2, p0, p2, rfl, rfl⟩
    have d₁ := (C.local₁ p t1).mdifferentiableAt hn
    have d₂ := (C.local₂ (τ p) s1).mdifferentiableAt hn
    have a' : C.κ₁ p ∈ upperCompl c := κ₁A q t t0
    have b' : C.κ₂ (τ p) ∈ lowerCompl c' := κ₂A q _ s0
    have e₁ := (Ψ₁l _ a').mdifferentiableAt hn
    have e₂ := (Ψ₂l _ b').mdifferentiableAt hn
    have c₁ := mfderiv_comp (I' := cobordismModel (k + 1)) p e₁ d₁
    have c₂₀ := mfderiv_comp (I' := cobordismModel (k + 1)) (τ p) e₂ d₂
    have c₂ := mfderiv_comp (I' := cobordismModel (k + 1)) p (g := Ψ₂ ∘ C.κ₂) (f := τ)
      (e₂.comp (τ p) d₂) hτd
    have τv : ∀ ζ : Model k, (show Model k from mfderiv (cobordismModel (k + 1))
        (cobordismModel (k + 1)) τ p ζ) = (ζ.1, -ζ.2) := by
      intro ζ
      have h₁ : MDifferentiableAt (𝓡∂ 1) (𝓡∂ 1) halfFlip p.2 :=
        (contMDiffAt_halfFlip t0 t2).mdifferentiableAt hn
      have h₂ := (mdifferentiableAt_id (I := manifoldModel (k + 1)) (x := p.1)).hasMFDerivAt.prodMap
        h₁.hasMFDerivAt
      have h₃ := DFunLike.congr_fun h₂.mfderiv ζ
      change (show Model k from mfderiv ((manifoldModel (k + 1)).prod (𝓡∂ 1))
        ((manifoldModel (k + 1)).prod (𝓡∂ 1)) (Prod.map id halfFlip) p ζ) = _
      refine h₃.trans (Prod.ext ?_ ?_)
      · change (mfderiv (manifoldModel (k + 1)) (manifoldModel (k + 1)) id p.1) ζ.1 = ζ.1
        rw [mfderiv_id]
        rfl
      · exact mfderiv_halfFlip t0 t2 ζ.2
    set D₁ := (C.local₁ p t1).mfderivToContinuousLinearEquiv hn with hD₁
    set L₁ := (Ψ₁l _ a').mfderivToContinuousLinearEquiv hn with hL₁
    have E₁v : ∀ (ζ : Model k) (x : Fin ξ.amb → ℝ) (cc : Fin N → ℝ),
        E₁f (Ψ₁ (C.κ₁ p)) (show Model k from mfderiv (cobordismModel (k + 1))
          (cobordismModel (k + 1)) (Ψ₁ ∘ C.κ₁) p ζ, x, cc) =
        packOut k N ξ.rank ((H (θ₁ p.2)).toFun p.1
          (packIn k N ξ.amb (-1) (by norm_num) (ζ, x, cc))) := by
      intro ζ x cc
      rw [c₁]
      exact (E₁app _ a' _ x cc).trans (W₁in p t2.le ζ x cc)
    have E₂v : ∀ (ζ : Model k) (x : Fin ξ.amb → ℝ) (cc : Fin N → ℝ),
        E₂f (Ψ₂ (C.κ₂ (τ p))) (show Model k from mfderiv (cobordismModel (k + 1))
          (cobordismModel (k + 1)) (Ψ₂ ∘ C.κ₂) (τ p) ζ, x, cc) =
        packOut k N ξ.rank ((H (θ₂ (τ p).2)).toFun (τ p).1
          (packIn k N ξ.amb 1 (by norm_num) (ζ, x, cc))) := by
      intro ζ x cc
      rw [c₂₀]
      exact (E₂app _ b' _ x cc).trans (W₂in (τ p) s2 ζ x cc)
    have base : Ψ₂ (C.κ₂ (τ p)) = Ψ₁ (C.κ₁ p) := eq.self_of_nhds.symm
    rw [show a = C.κ₁ p from hat]
    refine ContinuousLinearMap.ext fun y => ?_
    obtain ⟨ξ', x, cc⟩ := y
    obtain ⟨ζ, hζ⟩ : ∃ ζ : Model k, (show Model k from mfderiv (cobordismModel (k + 1))
        (cobordismModel (k + 1)) (Ψ₁ ∘ C.κ₁) p ζ) = ξ' := by
      refine ⟨D₁.symm (L₁.symm ξ'), ?_⟩
      rw [c₁]
      change L₁ (D₁ (D₁.symm (L₁.symm ξ'))) = ξ'
      rw [D₁.apply_symm_apply]
      exact L₁.apply_symm_apply ξ'
    have hζ₂ : (show Model k from mfderiv (cobordismModel (k + 1)) (cobordismModel (k + 1))
        (Ψ₂ ∘ C.κ₂) (τ p) (ζ.1, -ζ.2)) = ξ' := by
      rw [← hζ, eq.mfderiv_eq, c₂]
      exact congrArg (fun z : Model k => (show Model k from mfderiv (cobordismModel (k + 1))
        (cobordismModel (k + 1)) (Ψ₂ ∘ C.κ₂) (τ p) z)) (τv ζ).symm
    have h₁ := E₁v ζ x cc
    have h₂ := E₂v (ζ.1, -ζ.2) x cc
    rw [hζ] at h₁
    rw [hζ₂, base] at h₂
    refine h₁.trans (Eq.trans ?_ h₂.symm)
    have eθ : θ₂ (τ p).2 = θ₁ p.2 := by
      refine congrArg (projIcc (0 : ℝ) 1 zero_le_one) ?_
      change 2 * (halfFlip t : ℝ) = 1 - 2 * (t : ℝ)
      rw [coe_halfFlip t2.le]
      ring
    have epk : packIn k N ξ.amb 1 (by norm_num) ((ζ.1, -ζ.2), x, cc) =
        packIn k N ξ.amb (-1) (by norm_num) (ζ, x, cc) := by
      refine Prod.ext rfl (Prod.ext rfl ?_)
      change (Fin.snoc (α := fun _ => ℝ) cc (1 * -ζ.2 0) : Fin (N + 1) → ℝ) =
        Fin.snoc (α := fun _ => ℝ) cc (-1 * ζ.2 0)
      rw [one_mul, neg_one_mul]
    rw [eθ, epk]
  set Fd : d.total → (Model k × (Fin ξ.amb → ℝ) × (Fin N → ℝ)) →L[ℝ]
      Model k × (Fin ξ.rank → ℝ) × (Fin N → ℝ) := fun z =>
    if z ∈ Ψ₁ '' (upperCompl c : Set c.total) then E₁f z else E₂f z with hFd
  have Fd₁ : ∀ z ∈ Ψ₁ '' (upperCompl c : Set c.total), Fd z = E₁f z := fun z hz => ite_eq_left hz
  have Fd₂ : ∀ z ∈ Ψ₂ '' (lowerCompl c' : Set c'.total), Fd z = E₂f z := fun z hz => by
    by_cases h : z ∈ Ψ₁ '' (upperCompl c : Set c.total)
    · exact (Fd₁ z h).trans (compat z h hz)
    · exact ite_eq_right h
  have Fdc : Continuous fun z : TangentBundle (cobordismModel (k + 1)) d.total ×
      (Fin ξ.amb → ℝ) × (Fin N → ℝ) => Fd z.1.proj (show Model k from z.1.2, z.2.1, z.2.2) := by
    have bc : Continuous fun z : TangentBundle (cobordismModel (k + 1)) d.total ×
        (Fin ξ.amb → ℝ) × (Fin N → ℝ) => z.1.proj :=
      (FiberBundle.continuous_proj (Model k) _).comp continuous_fst
    refine continuous_iff_continuousAt.2 fun z => ?_
    rcases cover z.1.proj with hz | hz
    · refine (E₁c z hz).congr ?_
      have ho : IsOpen (Ψ₁ '' (upperCompl c : Set c.total)) := by
        rw [img₁]
        exact C.first_local.isOpen_range
      filter_upwards [bc.continuousAt.preimage_mem_nhds (ho.mem_nhds hz)] with y hy
      rw [Fd₁ _ hy]
    · refine (E₂c z hz).congr ?_
      have ho : IsOpen (Ψ₂ '' (lowerCompl c' : Set c'.total)) := by
        rw [img₂]
        exact C.second_local.isOpen_range
      filter_upwards [bc.continuousAt.preimage_mem_nhds (ho.mem_nhds hz)] with y hy
      rw [Fd₂ _ hy]
  have fib : ∀ z, (∀ (v : Model k) (a : Fin ξ.amb → ℝ) (cc : Fin N → ℝ),
      Fd z (v, ξ.proj (md z) a, cc) = Fd z (v, a, cc)) ∧
      BijOn (Fd z) {p | ξ.proj (md z) p.2.1 = p.2.1} univ := by
    have side : ∀ {M : Type u} [TopologicalSpace M]
        [ChartedSpace (ModelProd (ManifoldHalfSpace (k + 1)) (EuclideanHalfSpace 1)) M]
        [IsManifold (cobordismModel (k + 1)) ∞ M] (m : C(M, X))
        (F : StableFraming (cobordismModel (k + 1)) (ξ.pullback m) N) (w : M)
        (L : Model k ≃L[ℝ] Model k)
        (E : (Model k × (Fin ξ.amb → ℝ) × (Fin N → ℝ)) →L[ℝ]
          Model k × (Fin ξ.rank → ℝ) × (Fin N → ℝ)),
        E = (show (Model k × (Fin ξ.amb → ℝ) × (Fin N → ℝ)) →L[ℝ]
          Model k × (Fin ξ.rank → ℝ) × (Fin N → ℝ) from F.toFun w).comp
          (L.symm.toContinuousLinearMap.prodMap (ContinuousLinearMap.id ℝ
            ((Fin ξ.amb → ℝ) × (Fin N → ℝ)))) →
        (∀ (v : Model k) (a : Fin ξ.amb → ℝ) (cc : Fin N → ℝ),
          E (v, ξ.proj (m w) a, cc) = E (v, a, cc)) ∧
          BijOn E {p | ξ.proj (m w) p.2.1 = p.2.1} univ := by
      intro M _ _ _ m F w L E hE
      subst hE
      have ap : ∀ (v : Model k) (a : Fin ξ.amb → ℝ) (cc : Fin N → ℝ),
          (show Model k × (Fin ξ.rank → ℝ) × (Fin N → ℝ) from
            F.toFun w (v, ξ.proj (m w) a, cc)) = F.toFun w (v, a, cc) := F.apply_proj w
      refine ⟨fun v a cc => ap _ _ _, ?_⟩
      have hb : BijOn (show Model k × (Fin ξ.amb → ℝ) × (Fin N → ℝ) →
          Model k × (Fin ξ.rank → ℝ) × (Fin N → ℝ) from F.toFun w)
          {q | ξ.proj (m w) q.2.1 = q.2.1} univ := F.bijOn w
      exact bijOn_comp_of_proj (P := fun a => ξ.proj (m w) a = a) hb
        (L.symm.toLinearEquiv.prodCongr (LinearEquiv.refl ℝ ((Fin ξ.amb → ℝ) ×
          (Fin N → ℝ)))).bijective fun _ => rfl
    intro z
    rcases cover z with ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩
    · obtain ⟨L, -, hL⟩ := E₁eq w hw
      rw [Fd₁ _ (mem_image_of_mem _ hw), mdΨ₁ w hw]
      exact side m₁ W₁ w L _ hL
    · obtain ⟨L, -, hL⟩ := E₂eq w hw
      rw [Fd₂ _ (mem_image_of_mem _ hw), mdΨ₂ w hw]
      exact side m₂ W₂ w L _ hL
  set mapd : C(d.total, X) := ⟨md, mdc⟩ with hmapd
  let Fr : StableFraming (cobordismModel (k + 1)) (ξ.pullback mapd) N :=
    ⟨Fd, Fdc, fun z => (fib z).1, fun z => (fib z).2⟩
  have dlow : d.lower = fun v => Ψ₁ (c.lower v) := funext fun v => by
    obtain ⟨hm, e⟩ := C.lower_eq v
    rw [Ψ₁v _ hm]
    exact e
  have dup : d.upper = fun v => Ψ₂ (c'.upper v) := funext fun v => by
    obtain ⟨hm, e⟩ := C.upper_eq v
    rw [Ψ₂v _ hm]
    exact e
  have κ₁low : ∀ v, c.lower v ∉ C.κ₁ '' {p | (p.2 : ℝ) ≤ 3 / 4} := by
    rintro v ⟨p, -, hp⟩
    exact C.notMem₁ p (hp ▸ mem_range_self v)
  have κ₂up : ∀ v, c'.upper v ∉ C.κ₂ '' {p | (p.2 : ℝ) ≤ 3 / 4} := by
    rintro v ⟨p, -, hp⟩
    exact C.notMem₂ p (hp ▸ mem_range_self v)
  have normal : ∀ {V : CompactManifold.{u} (manifoldModel (k + 1))} {M : Type u}
      [TopologicalSpace M]
      [ChartedSpace (ModelProd (ManifoldHalfSpace (k + 1)) (EuclideanHalfSpace 1)) M]
      [IsManifold (cobordismModel (k + 1)) ∞ M] (f : V → M) (Ψ : M → d.total) (A : Opens M)
      (ν : V → Model k),
      (∀ w ∈ A, IsLocalDiffeomorphAt (cobordismModel (k + 1)) (cobordismModel (k + 1)) ∞ Ψ w) →
      (∀ v, f v ∈ A) →
      ContMDiff (manifoldModel (k + 1)) (cobordismModel (k + 1)) ∞ f →
      IsInwardNormal (manifoldModel (k + 1)) (cobordismModel (k + 1)) f ν →
      IsInwardNormal (manifoldModel (k + 1)) (cobordismModel (k + 1)) (fun v => Ψ (f v))
        (fun v => (show Model k from mfderiv (cobordismModel (k + 1)) (cobordismModel (k + 1)) Ψ
          (f v) (ν v))) := by
    intro V M _ _ _ f Ψ A ν hl hfA hf hν
    refine ⟨?_, fun v => ?_, fun v hv => ?_⟩
    · have hs : ContMDiffOn (cobordismModel (k + 1)) (cobordismModel (k + 1)) ∞ Ψ A :=
        fun w hw => (hl w hw).contMDiffAt.contMDiffWithinAt
      have htm := hs.continuousOn_tangentMapWithin (by simp) A.isOpen.uniqueMDiffOn
      refine (htm.comp_continuous (show Continuous fun v =>
        (⟨f v, ν v⟩ : TangentBundle (cobordismModel (k + 1)) M) from hν.continuous)
        fun v => hfA v).congr fun v => ?_
      change tangentMapWithin (cobordismModel (k + 1)) (cobordismModel (k + 1)) Ψ A
        ⟨f v, ν v⟩ = _
      rw [tangentMapWithin_eq_tangentMap (A.isOpen.uniqueMDiffWithinAt (hfA v))
        ((hl _ (hfA v)).mdifferentiableAt hn)]
      rfl
    · exact cone_map ((hl _ (hfA v)).mdifferentiableAt hn) (hν.mem_cone v)
    · obtain ⟨u, hu⟩ := hv
      have hc := mfderiv_comp (I' := cobordismModel (k + 1)) v
        ((hl _ (hfA v)).mdifferentiableAt hn) ((hf v).mdifferentiableAt hn)
      have hu' := (DFunLike.congr_fun hc u).symm.trans hu
      exact hν.notMem_range v ⟨u,
        ((hl _ (hfA v)).mfderivToContinuousLinearEquiv hn).injective hu'⟩
  have restrict : ∀ {V : CompactManifold.{u} (manifoldModel (k + 1))} {M : Type u}
      [TopologicalSpace M]
      [ChartedSpace (ModelProd (ManifoldHalfSpace (k + 1)) (EuclideanHalfSpace 1)) M]
      [IsManifold (cobordismModel (k + 1)) ∞ M] (f : V → M) (Ψ : M → d.total) (A : Opens M)
      (ν : V → Model k) (E : M → (Model k × (Fin ξ.amb → ℝ) × (Fin N → ℝ)) →L[ℝ]
        Model k × (Fin ξ.rank → ℝ) × (Fin N → ℝ)),
      (∀ w ∈ A, IsLocalDiffeomorphAt (cobordismModel (k + 1)) (cobordismModel (k + 1)) ∞ Ψ w) →
      (∀ v, f v ∈ A) →
      ContMDiff (manifoldModel (k + 1)) (cobordismModel (k + 1)) ∞ f →
      (∀ v (z : Model k) (a : Fin ξ.amb → ℝ) (cc : Fin N → ℝ),
        Fd (Ψ (f v)) (show Model k from mfderiv (cobordismModel (k + 1)) (cobordismModel (k + 1))
          Ψ (f v) z, a, cc) = E (f v) (z, a, cc)) →
      ∀ (v : V) (u : Fin (k + 1) → ℝ) (a : Fin ξ.amb → ℝ) (cc : Fin (N + 1) → ℝ),
        Fd (Ψ (f v)) ((show Model k from mfderiv (manifoldModel (k + 1)) (cobordismModel (k + 1))
            (fun v => Ψ (f v)) v u) + cc (Fin.last N) • (show Model k from
            mfderiv (cobordismModel (k + 1)) (cobordismModel (k + 1)) Ψ (f v) (ν v)), a,
            fun i => cc i.castSucc) =
          E (f v) ((show Model k from mfderiv (manifoldModel (k + 1)) (cobordismModel (k + 1))
            f v u) + cc (Fin.last N) • ν v, a, fun i => cc i.castSucc) := by
    intro V M _ _ _ f Ψ A ν E hl hfA hf he v u a cc
    have hc := mfderiv_comp (I' := cobordismModel (k + 1)) v
      ((hl _ (hfA v)).mdifferentiableAt hn) ((hf v).mdifferentiableAt hn)
    rw [← he]
    refine congrArg (fun z : Model k => Fd (Ψ (f v)) (z, a, fun i => cc i.castSucc)) ?_
    set D : Model k →L[ℝ] Model k :=
      mfderiv (cobordismModel (k + 1)) (cobordismModel (k + 1)) Ψ (f v) with hD
    have h₁ : (show Model k from mfderiv (manifoldModel (k + 1)) (cobordismModel (k + 1))
        (fun v => Ψ (f v)) v u) = D (mfderiv (manifoldModel (k + 1)) (cobordismModel (k + 1))
          f v u) := DFunLike.congr_fun hc u
    rw [h₁]
    exact ((map_add D _ _).trans (congrArg _ (map_smul D _ _))).symm
  have push : ∀ {M : Type u} [TopologicalSpace M]
      [ChartedSpace (ModelProd (ManifoldHalfSpace (k + 1)) (EuclideanHalfSpace 1)) M]
      [IsManifold (cobordismModel (k + 1)) ∞ M] (Ψ : M → d.total) (A : Set M)
      (F G : M → (Model k × (Fin ξ.amb → ℝ) × (Fin N → ℝ)) →L[ℝ]
        Model k × (Fin ξ.rank → ℝ) × (Fin N → ℝ))
      (E : d.total → (Model k × (Fin ξ.amb → ℝ) × (Fin N → ℝ)) →L[ℝ]
        Model k × (Fin ξ.rank → ℝ) × (Fin N → ℝ)),
      (∀ z ∈ Ψ '' A, Fd z = E z) →
      (∀ w ∈ A, ∀ (ζ : Model k) (a : Fin ξ.amb → ℝ) (cc : Fin N → ℝ),
        E (Ψ w) (show Model k from mfderiv (cobordismModel (k + 1)) (cobordismModel (k + 1))
          Ψ w ζ, a, cc) = F w (ζ, a, cc)) →
      ∀ w ∈ A, F w = G w → ∀ (ζ : Model k) (a : Fin ξ.amb → ℝ) (cc : Fin N → ℝ),
        Fd (Ψ w) (show Model k from mfderiv (cobordismModel (k + 1)) (cobordismModel (k + 1))
          Ψ w ζ, a, cc) = G w (ζ, a, cc) := by
    intro M _ _ _ Ψ A F G E h₁ h₂ w hw e ζ a cc
    rw [h₁ _ (mem_image_of_mem _ hw), h₂ w hw, e]
  have R₁ := push Ψ₁ (upperCompl c) (fun w => W₁.toFun w)
    (fun w => (G₁.framing.extendTo N h₁N).toFun w) E₁f Fd₁ E₁app
  have R₂ := push Ψ₂ (lowerCompl c') (fun w => W₂.toFun w)
    (fun w => (G₂.framing.extendTo N h₂N).toFun w) E₂f Fd₂ E₂app
  obtain ⟨F₃, hF₃, s₃⟩ := G₁.restrict_lower
  obtain ⟨F₄, hF₄, s₄⟩ := G₂.restrict_upper
  have X₃ := isBoundaryRestriction_extendTo hF₃ h₁N
  have X₄ := isBoundaryRestriction_extendTo hF₄ h₂N
  have S₃ := s₃.trans ((stablyHomotopic_extendTo F₃ (Nat.succ_le_succ h₁N)).trans
    (stablyHomotopic_conj_swapCoord' _ ⟨G₁.stab, Nat.lt_succ_of_le h₁N⟩ (Fin.last N)))
  have S₄ := s₄.trans ((stablyHomotopic_extendTo F₄ (Nat.succ_le_succ h₂N)).trans
    (stablyHomotopic_conj_swapCoord' _ ⟨G₂.stab, Nat.lt_succ_of_le h₂N⟩ (Fin.last N)))
  have n₁ := normal c.lower Ψ₁ (upperCompl c) (fun v => G₁.inward v) Ψ₁l lowA
    c.lower_isSmoothEmbedding.contMDiff G₁.isInwardNormal_inward
  have n₂ := normal c'.upper Ψ₂ (lowerCompl c') (fun v => G₂.inward' v) Ψ₂l upA
    c'.upper_isSmoothEmbedding.contMDiff G₂.isInwardNormal_inward'
  have transfer : ∀ {V : CompactManifold.{u} (manifoldModel (k + 1))} (φ : C(V, X))
      (f g : V → d.total) (e : f = g) (ν : V → Model k) (τ : Model k → Model k)
      (F : StableFraming (manifoldModel (k + 1)) (ξ.pullback φ) (N + 1)),
      IsInwardNormal (manifoldModel (k + 1)) (cobordismModel (k + 1)) g ν →
      (∀ (v : V) (u : Fin (k + 1) → ℝ) (a : Fin ξ.amb → ℝ) (cc : Fin (N + 1) → ℝ),
        F.toFun v (u, a, cc) =
          ((Fd (g v) ((show Model k from mfderiv (manifoldModel (k + 1)) (cobordismModel (k + 1))
              g v u) + cc (Fin.last N) • τ (ν v), a, fun i => cc i.castSucc)).1.1,
            (Fd (g v) ((show Model k from mfderiv (manifoldModel (k + 1)) (cobordismModel (k + 1))
              g v u) + cc (Fin.last N) • τ (ν v), a, fun i => cc i.castSucc)).2.1,
            Fin.snoc (α := fun _ => ℝ)
              (Fd (g v) ((show Model k from mfderiv (manifoldModel (k + 1))
                (cobordismModel (k + 1)) g v u) + cc (Fin.last N) • τ (ν v), a,
                fun i => cc i.castSucc)).2.2
              ((Fd (g v) ((show Model k from mfderiv (manifoldModel (k + 1))
                (cobordismModel (k + 1)) g v u) + cc (Fin.last N) • τ (ν v), a,
                fun i => cc i.castSucc)).1.2 0))) →
      ∃ μ : (v : V) → TangentSpace (cobordismModel (k + 1)) (f v),
        IsInwardNormal (manifoldModel (k + 1)) (cobordismModel (k + 1)) f μ ∧
          IsBoundaryRestriction Fr f (fun v => τ (μ v)) F := by
    intro V φ f g e ν τ F hν hr
    subst e
    exact ⟨ν, hν, fun v u a cc => hr v u a cc⟩
  obtain ⟨μ₁, μ₁n, μ₁r⟩ := transfer P.map d.lower _ dlow _ id _ n₁ (fun v u a cc => by
    have key := X₃ v u a cc
    have e := restrict c.lower Ψ₁ (upperCompl c) (fun v => G₁.inward v)
      (fun w => (G₁.framing.extendTo N h₁N).toFun w)
      Ψ₁l lowA c.lower_isSmoothEmbedding.contMDiff
      (fun v => R₁ (c.lower v) (lowA v) (W₁out _ (κ₁low v))) v u a cc
    dsimp only [id] at key ⊢
    erw [e]
    exact key)
  obtain ⟨μ₂, μ₂n, μ₂r⟩ := transfer P''.map d.upper _ dup _ (fun z => -z) _ n₂ (fun v u a cc => by
    have key := X₄ v u a cc
    have e := restrict c'.upper Ψ₂ (lowerCompl c') (fun v => -G₂.inward' v)
      (fun w => (G₂.framing.extendTo N h₂N).toFun w)
      Ψ₂l upA c'.upper_isSmoothEmbedding.contMDiff
      (fun v => R₂ (c'.upper v) (upA v) (W₂out _ (κ₂up v))) v u a cc
    have neg : (show Model k from mfderiv (cobordismModel (k + 1)) (cobordismModel (k + 1)) Ψ₂
        (c'.upper v) (-G₂.inward' v)) = -(show Model k from mfderiv
        (cobordismModel (k + 1)) (cobordismModel (k + 1)) Ψ₂ (c'.upper v) (G₂.inward' v)) :=
      map_neg (show Model k →L[ℝ] Model k from mfderiv (cobordismModel (k + 1))
        (cobordismModel (k + 1)) Ψ₂ (c'.upper v)) _
    dsimp only at key ⊢
    rw [neg] at e
    erw [e]
    exact key)
  refine ⟨{
    map := mapd
    map_lower := fun v => ?_
    map_upper := fun v => ?_
    map_side := fun b t => ?_
    stab := N
    framing := Fr
    inward := μ₁
    isInwardNormal_inward := μ₁n
    restrict_lower := ⟨_, μ₁r, S₃⟩
    inward' := μ₂
    isInwardNormal_inward' := μ₂n
    restrict_upper := ⟨_, μ₂r, S₄⟩ }, r₁, r₁κ, r₁o, fun a => md₁ a⟩
  · change md (d.lower v) = P.map v
    rw [congrFun dlow v, mdΨ₁ _ (lowA v)]
    change G₁.map (r₁ (c.lower v)) = P.map v
    rw [o₁ _ (κ₁low v), G₁.map_lower]
  · change md (d.upper v) = P''.map v
    rw [congrFun dup v, mdΨ₂ _ (upA v)]
    change G₂.map (r₂ (c'.upper v)) = P''.map v
    rw [o₂ _ (κ₂up v), G₂.map_upper]
  · change md (d.side (b, t)) = P.map (d.boundary₀ b)
    rw [C.boundary₀_eq]
    rcases C.side_eq b t with ⟨s, hs, e⟩ | ⟨b', s, hb, hs, e⟩
    · rw [e, md₁]
      exact side₁ b s
    · rw [e, md₂]
      change m₂ (c'.side (b', s)) = _
      rw [side₂, hb, ← G₁.map_upper]
      refine (congrArg G₁.map (c.side_one b).symm).trans (G₁.map_side b 1)

theorem NormalBordism.nonempty_composite {X : Type v} [TopologicalSpace X] {ξ : ProjectionBundle X}
    {k : ℕ} {P P' P'' : NormalMap.{u} ξ (k + 1)} {B B' : CompactManifold.{u} (closedModel k)}
    {c : RelativeCobordism P.manifold P'.manifold B}
    {c' : RelativeCobordism P'.manifold P''.manifold B'} (G₁ : NormalBordism P P' c)
    (G₂ : NormalBordism P' P'' c') (C : Composition c c') :
    Nonempty (NormalBordism P P'' C.d) :=
  let ⟨G, _⟩ := G₁.exists_composite G₂ C
  ⟨G⟩

theorem NormalBordant.trans {X : Type v} [TopologicalSpace X] {ξ : ProjectionBundle X} {k : ℕ}
    {P P' P'' : NormalMap.{u} ξ (k + 1)} (h : NormalBordant P P') (h' : NormalBordant P' P'') :
    NormalBordant P P'' := by
  obtain ⟨B, c, ⟨G₁⟩⟩ := h
  obtain ⟨B', c', ⟨G₂⟩⟩ := h'
  obtain ⟨C⟩ := nonempty_composition c c'
  exact ⟨B, C.d, G₁.nonempty_composite G₂ C⟩

end Novikov.WallSurgery.Normal
