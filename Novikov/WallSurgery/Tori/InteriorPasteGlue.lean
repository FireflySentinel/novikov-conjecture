module

public import Novikov.WallSurgery.Tori.FramingTransport
public import Novikov.WallSurgery.Tori.FramingOn
public import Novikov.WallSurgery.Tori.AlignParts

@[expose] public section

noncomputable section

open Set Function Metric Topology
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Tori

open _root_.Novikov.WallSurgery.Normal (ProjectionBundle StableFraming appendStab halfPath
  halfPath_apply)

universe u v

theorem continuousOn_image_of_isCompact {A B C : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [T2Space B] [TopologicalSpace C] {s : Set A} (hs : IsCompact s) {f : A → B} (hf : Continuous f)
    {g : B → C} (h : ContinuousOn (g ∘ f) s) : ContinuousOn g (f '' s) := by
  refine continuousOn_iff_isClosed.2 fun t ht => ?_
  obtain ⟨u, hu, e⟩ := continuousOn_iff_isClosed.1 h t ht
  have k : IsCompact (s ∩ u) := hs.inter_right hu
  refine ⟨f '' (s ∩ u), (k.image hf).isClosed, ?_⟩
  ext y
  constructor
  · rintro ⟨hy, x, hx, rfl⟩
    have m : x ∈ (g ∘ f) ⁻¹' t ∩ s := ⟨hy, hx⟩
    rw [e] at m
    exact ⟨⟨x, ⟨hx, m.1⟩, rfl⟩, x, hx, rfl⟩
  · rintro ⟨⟨x, ⟨hx, hu'⟩, rfl⟩, -⟩
    have m : x ∈ u ∩ s := ⟨hu', hx⟩
    rw [← e] at m
    exact ⟨m.1, x, hx, rfl⟩

theorem continuousOn_of_local {A B : Type*} [TopologicalSpace A] [TopologicalSpace B] {g : A → B}
    {s : Set A}
    (h : ∀ p ∈ s, ∃ E : A → B, ContinuousAt E p ∧ ∀ᶠ q in 𝓝 p, q ∈ s → g q = E q) :
    ContinuousOn g s := by
  intro p hp
  obtain ⟨E, c, e⟩ := h p hp
  refine c.continuousWithinAt.congr_of_eventuallyEq ?_ (e.self_of_nhds hp)
  exact eventually_nhdsWithin_iff.2 e

theorem continuous_of_isClosed_cover {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    {g : A → B} {s t : Set A} (hs : IsClosed s) (ht : IsClosed t) (h : s ∪ t = univ)
    (cs : ContinuousOn g s) (ct : ContinuousOn g t) : Continuous g := by
  rw [← continuousOn_univ, ← h]
  exact cs.union_of_isClosed ct hs ht

theorem appendStab_succ (a j : ℕ) (x : Fin a → ℝ) (e : Fin (j + 1) → ℝ) :
    appendStab a (j + 1) (x, e) =
      appendStab (a + j) 1 (appendStab a j (x, e ∘ Fin.castSucc), fun _ => e (Fin.last j)) := by
  rw [appendStab_eq_append, appendStab_eq_append, appendStab_eq_append]
  dsimp only
  funext i
  induction i using Fin.addCases with
  | left i =>
    rw [Fin.append_left]
    have h : Fin.castAdd (j + 1) i = Fin.castAdd 1 (Fin.castAdd j i) := Fin.ext rfl
    rw [h, Fin.append_left, Fin.append_left]
  | right i =>
    rw [Fin.append_right]
    induction i using Fin.lastCases with
    | last =>
      have h : Fin.natAdd a (Fin.last j) = Fin.natAdd (a + j) (0 : Fin 1) := Fin.ext rfl
      rw [h, Fin.append_right]
    | cast i =>
      have h : Fin.natAdd a i.castSucc = Fin.castAdd 1 (Fin.natAdd a i) := Fin.ext rfl
      rw [h, Fin.append_left, Fin.append_right]
      rfl

section Framings

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M']
  [ChartedSpace H' M'] [IsManifold I' ∞ M']

theorem extendTo_transport {η : ProjectionBundle M} {η' : ProjectionBundle M'} {s n : ℕ}
    (F : StableFraming I η s) (F' : StableFraming I' η' s) (h : s ≤ n) (x : M) (x' : M')
    (L : E →L[ℝ] E') (A : (Fin η.amb → ℝ) → (Fin η'.amb → ℝ))
    (B : E' × (Fin η'.rank → ℝ) → E × (Fin η.rank → ℝ))
    (k : ∀ (v : E) (w : Fin η.amb → ℝ) (u : Fin s → ℝ),
      let y := F'.toFun x' (L v, A w, u)
      F.toFun x (v, w, u) = ((B (y.1, y.2.1)).1, (B (y.1, y.2.1)).2, y.2.2))
    (v : E) (w : Fin η.amb → ℝ) (u : Fin n → ℝ) :
    let y := (F'.extendTo n h).toFun x' (L v, A w, u)
    (F.extendTo n h).toFun x (v, w, u) = ((B (y.1, y.2.1)).1, (B (y.1, y.2.1)).2, y.2.2) := by
  have e₁ := StableFraming.extendTo_apply F h x v w u
  have e₂ := StableFraming.extendTo_apply F' h x' (L v) (A w) u
  dsimp only
  refine e₁.trans ?_
  rw [show (F'.extendTo n h).toFun x' (L v, A w, u) = _ from e₂]
  have k' := k v w (u ∘ Fin.castLE h)
  dsimp only at k'
  rw [show F.toFun x (show TangentSpace I x from v, w, u ∘ Fin.castLE h) = _ from k']

variable {X : Type*} [TopologicalSpace X] {ξ η : ProjectionBundle X} {fold : C(X, X)} {s t : ℕ}
  (T : TransportData ξ η fold s t) (f : C(M, X))

theorem shiftMap_stabilize_succ (j : ℕ) (G : StableFraming I (ξ.pullback f) (s + (j + 1)))
    (frame : M → (E →L[ℝ] E)) (x : M) (v : TangentSpace I x) (b : Fin η.amb → ℝ)
    (u : Fin (t + (j + 1)) → ℝ) :
    ((T.stabilize j).stabilize 1).shiftMap f G frame x (v, b, u) =
      (T.stabilize (j + 1)).shiftMap f G frame x (v, b, u) := by
  have key : ∀ (w : Fin T.coefficient.amb → ℝ),
      ((T.stabilize j).stabilize 1).inverse (f x) (w, u) =
        (T.stabilize (j + 1)).inverse (f x) (w, u) := by
    intro w
    obtain ⟨⟨u₀, e⟩, rfl⟩ := (appendStab t (j + 1)).surjective u
    have h₂ := T.stabilize_inverse (j + 1) (f x) w u₀ e
    have h₁ := (T.stabilize j).stabilize_inverse 1 (f x) w (appendStab t j (u₀, e ∘ Fin.castSucc))
      fun _ => e (Fin.last j)
    have h₀ := T.stabilize_inverse j (f x) w u₀ (e ∘ Fin.castSucc)
    rw [h₀] at h₁
    rw [← appendStab_succ t j u₀ e, ← appendStab_succ s j _ e] at h₁
    exact h₁.trans h₂.symm
  have z : ∀ (w : Fin T.coefficient.amb → ℝ),
      ((T.stabilize j).stabilize 1).coefficientMap f G x (v, w, u) =
        (T.stabilize (j + 1)).coefficientMap f G x (v, w, u) := by
    intro w
    refine (((T.stabilize j).stabilize 1).coefficientMap_apply f G x v w u).trans ?_
    refine Eq.trans ?_ ((T.stabilize (j + 1)).coefficientMap_apply f G x v w u).symm
    rw [key]
    rfl
  refine (((T.stabilize j).stabilize 1).shiftMap_apply f G frame x v b u).trans ?_
  refine Eq.trans ?_ ((T.stabilize (j + 1)).shiftMap_apply f G frame x v b u).symm
  have z' := z (T.shift (f x) b)
  exact congrArg (fun y : E × (Fin T.coefficient.rank → ℝ) × (Fin (t + (j + 1)) → ℝ) =>
    (frame x y.1, T.rankCast y.2.1, y.2.2)) z'

end Framings

end Novikov.WallSurgery.Tori
