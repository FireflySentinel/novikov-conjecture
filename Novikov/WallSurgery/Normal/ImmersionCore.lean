module

public import Novikov.WallSurgery.Normal.ImmersionTrivialization

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace Module unitInterval
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Normal

universe u v

open SmoothCobordism (closedModel CompactManifold HandleSphere)

section Core

variable {X : Type v} [TopologicalSpace X] {ξ : ProjectionBundle X} {n q m s j : ℕ}

abbrev CoreMap (n q m r s j : ℕ) :=
  ((EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin (m + 1))) × (Fin r → ℝ) × (Fin s → ℝ) ×
      (Fin j → ℝ)) →L[ℝ]
    (Fin n → ℝ) × (Fin r → ℝ) × (Fin s → ℝ) × ℝ × (Fin j → ℝ)

def coreOfGerm (e : (Fin ξ.rank → ℝ) →L[ℝ] (Fin ξ.amb → ℝ)) (L : GermMap ξ n q m s j) :
    CoreMap n q m ξ.rank s j :=
  let Din := (EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin (m + 1))) × (Fin ξ.rank → ℝ) ×
    (Fin s → ℝ) × (Fin j → ℝ)
  let inp : Din →L[ℝ] (EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin (m + 1))) ×
      (Fin ξ.amb → ℝ) × (Fin (s + j) → ℝ) :=
    (ContinuousLinearMap.fst ℝ _ _).prod
      ((e ∘L ContinuousLinearMap.fst ℝ _ _ ∘L ContinuousLinearMap.snd ℝ _ _).prod
        ((appendStab s j).toContinuousLinearMap ∘L ContinuousLinearMap.snd ℝ _ _ ∘L
          ContinuousLinearMap.snd ℝ _ _))
  let back := (insertStab n ξ.rank s j).symm.toContinuousLinearMap
  let y : Din →L[ℝ] ((Fin n → ℝ) × (Fin ξ.rank → ℝ) × (Fin (s + j) → ℝ)) × ℝ := back ∘L L ∘L inp
  let c : Din →L[ℝ] (Fin s → ℝ) × (Fin j → ℝ) :=
    (appendStab s j).symm.toContinuousLinearMap ∘L ContinuousLinearMap.snd ℝ _ _ ∘L
      ContinuousLinearMap.snd ℝ _ _ ∘L ContinuousLinearMap.fst ℝ _ _ ∘L y
  (ContinuousLinearMap.fst ℝ _ _ ∘L ContinuousLinearMap.fst ℝ _ _ ∘L y).prod
    ((ContinuousLinearMap.fst ℝ _ _ ∘L ContinuousLinearMap.snd ℝ _ _ ∘L
        ContinuousLinearMap.fst ℝ _ _ ∘L y).prod
      ((ContinuousLinearMap.fst ℝ _ _ ∘L c).prod
        ((ContinuousLinearMap.snd ℝ _ _ ∘L y).prod (ContinuousLinearMap.snd ℝ _ _ ∘L c))))

def germOfCore (p : (Fin ξ.amb → ℝ) →L[ℝ] (Fin ξ.rank → ℝ)) (M : CoreMap n q m ξ.rank s j) :
    GermMap ξ n q m s j :=
  let Gin := (EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin (m + 1))) × (Fin ξ.amb → ℝ) ×
    (Fin (s + j) → ℝ)
  let c : Gin →L[ℝ] (Fin s → ℝ) × (Fin j → ℝ) :=
    (appendStab s j).symm.toContinuousLinearMap ∘L ContinuousLinearMap.snd ℝ _ _ ∘L
      ContinuousLinearMap.snd ℝ _ _
  let y := M ∘L (ContinuousLinearMap.fst ℝ _ _).prod
    ((p ∘L ContinuousLinearMap.fst ℝ _ _ ∘L ContinuousLinearMap.snd ℝ _ _).prod c)
  let out : Gin →L[ℝ] ((Fin n → ℝ) × (Fin ξ.rank → ℝ) × (Fin (s + j) → ℝ)) × ℝ :=
    ((ContinuousLinearMap.fst ℝ _ _ ∘L y).prod
      ((ContinuousLinearMap.fst ℝ _ _ ∘L ContinuousLinearMap.snd ℝ _ _ ∘L y).prod
        ((appendStab s j).toContinuousLinearMap ∘L
          (ContinuousLinearMap.fst ℝ _ _ ∘L ContinuousLinearMap.snd ℝ _ _ ∘L
            ContinuousLinearMap.snd ℝ _ _ ∘L y).prod
          (ContinuousLinearMap.snd ℝ _ _ ∘L ContinuousLinearMap.snd ℝ _ _ ∘L
            ContinuousLinearMap.snd ℝ _ _ ∘L ContinuousLinearMap.snd ℝ _ _ ∘L y)))).prod
      (ContinuousLinearMap.fst ℝ _ _ ∘L ContinuousLinearMap.snd ℝ _ _ ∘L
        ContinuousLinearMap.snd ℝ _ _ ∘L ContinuousLinearMap.snd ℝ _ _ ∘L y)
  (insertStab n ξ.rank s j).toContinuousLinearMap ∘L out

theorem coreOfGerm_eq (e : (Fin ξ.rank → ℝ) →L[ℝ] (Fin ξ.amb → ℝ))
    (L : GermMap ξ n q m s j)
    (h : EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin (m + 1))) (η : Fin ξ.rank → ℝ)
    (c₁ : Fin s → ℝ) (cj : Fin j → ℝ) :
    coreOfGerm e L (h, η, c₁, cj) =
      let z := (insertStab n ξ.rank s j).symm (L (h, e η, appendStab s j (c₁, cj)))
      (z.1.1, z.1.2.1, ((appendStab s j).symm z.1.2.2).1, z.2,
        ((appendStab s j).symm z.1.2.2).2) := rfl

theorem coreOfGerm_apply (e : (Fin ξ.rank → ℝ) →L[ℝ] (Fin ξ.amb → ℝ))
    (L : GermMap ξ n q m s j)
    (h : EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin (m + 1))) (η : Fin ξ.rank → ℝ)
    (c₁ : Fin s → ℝ) (cj : Fin j → ℝ) (u : Fin n → ℝ) (v : Fin ξ.rank → ℝ) (c₂ : Fin s → ℝ)
    (ρ : ℝ) (cj' : Fin j → ℝ) (hy : L (h, e η, appendStab s j (c₁, cj)) =
      insertStab n ξ.rank s j ((u, v, appendStab s j (c₂, cj')), ρ)) :
    coreOfGerm e L (h, η, c₁, cj) = (u, v, c₂, ρ, cj') := by
  rw [coreOfGerm_eq, hy]
  dsimp only
  rw [ContinuousLinearEquiv.symm_apply_apply]
  dsimp only
  rw [ContinuousLinearEquiv.symm_apply_apply]

theorem germOfCore_eq (p : (Fin ξ.amb → ℝ) →L[ℝ] (Fin ξ.rank → ℝ))
    (M : CoreMap n q m ξ.rank s j)
    (h : EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin (m + 1))) (w : Fin ξ.amb → ℝ)
    (c : Fin (s + j) → ℝ) :
    germOfCore p M (h, w, c) =
      let y := M (h, p w, (appendStab s j).symm c)
      insertStab n ξ.rank s j ((y.1, y.2.1, appendStab s j (y.2.2.1, y.2.2.2.2)), y.2.2.2.1) := rfl

theorem germOfCore_apply (p : (Fin ξ.amb → ℝ) →L[ℝ] (Fin ξ.rank → ℝ))
    (M : CoreMap n q m ξ.rank s j)
    (h : EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin (m + 1))) (w : Fin ξ.amb → ℝ)
    (c₁ : Fin s → ℝ) (cj : Fin j → ℝ) :
    germOfCore p M (h, w, appendStab s j (c₁, cj)) =
      insertStab n ξ.rank s j (((M (h, p w, c₁, cj)).1, (M (h, p w, c₁, cj)).2.1,
        appendStab s j ((M (h, p w, c₁, cj)).2.2.1, (M (h, p w, c₁, cj)).2.2.2.2)),
          (M (h, p w, c₁, cj)).2.2.2.1) := by
  rw [germOfCore_eq, ContinuousLinearEquiv.symm_apply_apply]

theorem bijective_coreOfGerm {y : X} {L : GermMap ξ n q m s j} (hL : IsGoodGerm y L)
    {e : (Fin ξ.rank → ℝ) →L[ℝ] (Fin ξ.amb → ℝ)} {p : (Fin ξ.amb → ℝ) →L[ℝ] (Fin ξ.rank → ℝ)}
    (h : IsFibreFrame (ξ.proj y) e p) : Bijective (coreOfGerm e L) := by
  have hPe : ∀ η, ξ.proj y (e η) = e η := fun η => by
    rw [← h.right_inv]
    exact congrArg e (DFunLike.congr_fun h.left_inv η)
  refine ⟨fun a b hab => ?_, fun t => ?_⟩
  · obtain ⟨h₁, η₁, c₁, d₁⟩ := a
    obtain ⟨h₂, η₂, c₂, d₂⟩ := b
    rw [coreOfGerm_eq, coreOfGerm_eq] at hab
    simp only [Prod.mk.injEq] at hab
    obtain ⟨a1, a2, a3, a4, a5⟩ := hab
    have h1 : (insertStab n ξ.rank s j).symm (L (h₁, e η₁, appendStab s j (c₁, d₁))) =
        (insertStab n ξ.rank s j).symm (L (h₂, e η₂, appendStab s j (c₂, d₂))) := by
      refine Prod.ext (Prod.ext a1 (Prod.ext a2 ?_)) a4
      exact (appendStab s j).symm.injective (Prod.ext a3 a5)
    have h2 := (insertStab n ξ.rank s j).symm.injective h1
    have h3 := hL.bijOn.injOn (x₁ := (h₁, e η₁, appendStab s j (c₁, d₁))) (hPe η₁)
      (x₂ := (h₂, e η₂, appendStab s j (c₂, d₂))) (hPe η₂) h2
    simp only [Prod.mk.injEq] at h3
    obtain ⟨b1, b2, b3⟩ := h3
    have b4 := (appendStab s j).injective b3
    simp only [Prod.mk.injEq] at b4
    have b5 : η₁ = η₂ := by
      have := congrArg p b2
      rwa [show p (e η₁) = η₁ from DFunLike.congr_fun h.left_inv η₁,
        show p (e η₂) = η₂ from DFunLike.congr_fun h.left_inv η₂] at this
    rw [b1, b5, b4.1, b4.2]
  · obtain ⟨u, v, c₂, ρ, d⟩ := t
    obtain ⟨⟨h₁, w, c⟩, hw, hLw⟩ := hL.bijOn.surjOn
      (mem_univ (insertStab n ξ.rank s j ((u, v, appendStab s j (c₂, d)), ρ)))
    obtain ⟨⟨c₁, d₁⟩, rfl⟩ := (appendStab s j).surjective c
    change ξ.proj y w = w at hw
    have h1 : e (p w) = w := by
      rw [← h.right_inv] at hw
      exact hw
    refine ⟨(h₁, p w, c₁, d₁), coreOfGerm_apply e L h₁ (p w) c₁ d₁ u v c₂ ρ d ?_⟩
    rw [h1]
    exact hLw

theorem isGoodGerm_germOfCore {y : X} {M : CoreMap n q m ξ.rank s j} (hM : Bijective M)
    {e : (Fin ξ.rank → ℝ) →L[ℝ] (Fin ξ.amb → ℝ)} {p : (Fin ξ.amb → ℝ) →L[ℝ] (Fin ξ.rank → ℝ)}
    (h : IsFibreFrame (ξ.proj y) e p) : IsGoodGerm y (germOfCore p M) := by
  have hPe : ∀ η, ξ.proj y (e η) = e η := fun η => by
    rw [← h.right_inv]
    exact congrArg e (DFunLike.congr_fun h.left_inv η)
  have hpP : ∀ w, p (ξ.proj y w) = p w := fun w => by
    rw [← h.right_inv]
    exact DFunLike.congr_fun h.left_inv (p w)
  refine ⟨fun h₁ w c => ?_, fun _ _ => mem_univ _, fun a ha b hb hab => ?_, fun t _ => ?_⟩
  · obtain ⟨⟨c₁, d⟩, rfl⟩ := (appendStab s j).surjective c
    rw [germOfCore_apply, germOfCore_apply, hpP]
  · obtain ⟨h₁, w₁, c⟩ := a
    obtain ⟨h₂, w₂, c'⟩ := b
    obtain ⟨⟨c₁, d₁⟩, rfl⟩ := (appendStab s j).surjective c
    obtain ⟨⟨c₂, d₂⟩, rfl⟩ := (appendStab s j).surjective c'
    change ξ.proj y w₁ = w₁ at ha
    change ξ.proj y w₂ = w₂ at hb
    rw [germOfCore_apply, germOfCore_apply] at hab
    have h1 := (insertStab n ξ.rank s j).injective hab
    simp only [Prod.mk.injEq] at h1
    obtain ⟨⟨a1, a2, a3⟩, a4⟩ := h1
    have a5 := (appendStab s j).injective a3
    simp only [Prod.mk.injEq] at a5
    have h2 : M (h₁, p w₁, c₁, d₁) = M (h₂, p w₂, c₂, d₂) :=
      Prod.ext a1 (Prod.ext a2 (Prod.ext a5.1 (Prod.ext a4 a5.2)))
    have h3 := hM.injective h2
    simp only [Prod.mk.injEq] at h3
    obtain ⟨b1, b2, b3, b4⟩ := h3
    have b5 : w₁ = w₂ := by
      rw [← ha, ← hb, ← h.right_inv]
      exact congrArg e b2
    rw [b1, b3, b4, b5]
  · obtain ⟨z, rfl⟩ := (insertStab n ξ.rank s j).surjective t
    obtain ⟨⟨u, v, c⟩, ρ⟩ := z
    obtain ⟨⟨c₂, d⟩, rfl⟩ := (appendStab s j).surjective c
    obtain ⟨⟨h₁, η, c₁, d₁⟩, hx⟩ := hM.surjective (u, v, c₂, ρ, d)
    refine ⟨(h₁, e η, appendStab s j (c₁, d₁)), hPe η, ?_⟩
    rw [germOfCore_apply, show p (e η) = η from DFunLike.congr_fun h.left_inv η, hx]

theorem germOfCore_coreOfGerm {y : X} {L : GermMap ξ n q m s j} (hL : IsGoodGerm y L)
    {e : (Fin ξ.rank → ℝ) →L[ℝ] (Fin ξ.amb → ℝ)} {p : (Fin ξ.amb → ℝ) →L[ℝ] (Fin ξ.rank → ℝ)}
    (h : IsFibreFrame (ξ.proj y) e p) : germOfCore p (coreOfGerm e L) = L := by
  refine ContinuousLinearMap.ext fun x => ?_
  obtain ⟨h₁, w, c⟩ := x
  obtain ⟨⟨c₁, d⟩, rfl⟩ := (appendStab s j).surjective c
  rw [germOfCore_apply]
  have h1 : L (h₁, e (p w), appendStab s j (c₁, d)) = L (h₁, w, appendStab s j (c₁, d)) := by
    rw [show e (p w) = ξ.proj y w from DFunLike.congr_fun h.right_inv w]
    exact hL.apply_proj _ _ _
  rw [coreOfGerm_eq, h1]
  dsimp only
  rw [Prod.mk.eta, ContinuousLinearEquiv.apply_symm_apply]
  exact (insertStab n ξ.rank s j).apply_symm_apply _

theorem continuous_coreOfGerm {Z : Type*} [TopologicalSpace Z]
    {e : Z → (Fin ξ.rank → ℝ) →L[ℝ] (Fin ξ.amb → ℝ)} (he : Continuous e)
    {L : Z → GermMap ξ n q m s j} (hL : Continuous L) :
    Continuous fun z => coreOfGerm (e z) (L z) := by
  refine continuous_clm_apply.2 fun x => ?_
  obtain ⟨h₁, η, c₁, d⟩ := x
  have h1 : Continuous fun z => L z (h₁, e z η, appendStab s j (c₁, d)) :=
    hL.clm_apply (continuous_const.prodMk
      ((he.clm_apply continuous_const).prodMk continuous_const))
  have h2 := (insertStab n ξ.rank s j).symm.continuous.comp h1
  have h3 : Continuous fun z => (appendStab s j).symm
      ((insertStab n ξ.rank s j).symm (L z (h₁, e z η, appendStab s j (c₁, d)))).1.2.2 :=
    (appendStab s j).symm.continuous.comp (h2.fst.snd.snd)
  exact h2.fst.fst.prodMk (h2.fst.snd.fst.prodMk (h3.fst.prodMk (h2.snd.prodMk h3.snd)))

theorem continuous_germOfCore {Z : Type*} [TopologicalSpace Z]
    {p : Z → (Fin ξ.amb → ℝ) →L[ℝ] (Fin ξ.rank → ℝ)} (hp : Continuous p)
    {M : Z → CoreMap n q m ξ.rank s j} (hM : Continuous M) :
    Continuous fun z => germOfCore (p z) (M z) := by
  refine continuous_clm_apply.2 fun x => ?_
  obtain ⟨h₁, w, c⟩ := x
  obtain ⟨⟨c₁, d⟩, rfl⟩ := (appendStab s j).surjective c
  have h1 : Continuous fun z => M z (h₁, p z w, c₁, d) :=
    hM.clm_apply (continuous_const.prodMk
      ((hp.clm_apply continuous_const).prodMk continuous_const))
  have h2 : Continuous fun z => appendStab s j
      ((M z (h₁, p z w, c₁, d)).2.2.1, (M z (h₁, p z w, c₁, d)).2.2.2.2) :=
    (appendStab s j).continuous.comp (h1.snd.snd.fst.prodMk h1.snd.snd.snd.snd)
  refine ((insertStab n ξ.rank s j).continuous.comp
    ((h1.fst.prodMk (h1.snd.fst.prodMk h2)).prodMk h1.snd.snd.snd.fst)).congr fun z => ?_
  exact (germOfCore_apply (p z) (M z) h₁ w c₁ d).symm

variable {V : CompactManifold.{u} (manifoldModel n)} {φ : C(V, X)}

def tubeCore (F : StableFraming (manifoldModel n) (ξ.pullback φ) s)
    (e : (Fin ξ.rank → ℝ) →L[ℝ] (Fin ξ.amb → ℝ))
    (g : HandleSphere q × EuclideanSpace ℝ (Fin (m + 1)) → V) (z : HandleSphere q) (j : ℕ) :
    CoreMap n q m ξ.rank s j :=
  coreOfGerm e (tubeGerm (F.stabilize j) g z)

theorem tubeCore_apply (F : StableFraming (manifoldModel n) (ξ.pullback φ) s)
    (e : (Fin ξ.rank → ℝ) →L[ℝ] (Fin ξ.amb → ℝ))
    (g : HandleSphere q × EuclideanSpace ℝ (Fin (m + 1)) → V) (z : HandleSphere q) (j : ℕ)
    (h : EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin (m + 1))) (η : Fin ξ.rank → ℝ)
    (c₁ : Fin s → ℝ) (cj : Fin j → ℝ) :
    tubeCore F e g z j (h, η, c₁, cj) =
      let y := F.toFun (g (z, 0)) ((tubeNormal g z h).1, e η, c₁)
      (y.1, y.2.1, y.2.2, (tubeNormal g z h).2, cj) := by
  refine coreOfGerm_apply e _ h η c₁ cj _ _ _ _ _ ?_
  have h1 : (appendStab s j (c₁, cj)) ∘ Fin.castAdd j = c₁ ∧
      (appendStab s j (c₁, cj)) ∘ Fin.natAdd s = cj := by
    have h2 := appendStab_symm_apply s j (appendStab s j (c₁, cj))
    rw [ContinuousLinearEquiv.symm_apply_apply] at h2
    exact ⟨(Prod.mk.inj h2).1.symm, (Prod.mk.inj h2).2.symm⟩
  rw [tubeGerm, frameGerm_apply]
  refine congrArg (fun a => insertStab n ξ.rank s j (a, (tubeNormal g z h).2)) ?_
  refine (stabilize_apply F j _ _ _ _).trans ?_
  rw [h1.1, h1.2, appendStab_apply]
  rfl

end Core

end Novikov.WallSurgery.Normal
