module

public import Novikov.WallSurgery.Odd.FramedHomotopy

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace
open scoped Manifold ContDiff RealInnerProductSpace unitInterval

namespace Novikov.WallSurgery.Odd

open _root_.Novikov.SmoothCobordism (HandleSphere)
open _root_.Novikov.WallSurgery.Normal
open _root_.Novikov.WallSurgery.Even (FramingExtendsIn)

universe u v

variable {Y : Type v} [TopologicalSpace Y] {M : Type u} [TopologicalSpace M] {φ : C(M, Y)}
  {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {J : ModelWithCorners ℝ E H} [ChartedSpace H M] [IsManifold J ∞ M]
  {ξ : ProjectionBundle Y} {q m s : ℕ}

def collarOutputEquiv (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (n s j : ℕ) : ((E × (Fin n → ℝ) × (Fin s → ℝ)) × ℝ × (Fin j → ℝ)) ≃L[ℝ]
      E × (Fin n → ℝ) × (Fin (s + 1 + j) → ℝ) :=
  (LinearEquiv.ofBijective (collarOutput E n s j).toLinearMap
    ⟨collarOutput_injective E n s j, collarOutput_surjective E n s j⟩).toContinuousLinearEquiv

theorem framingExtendsIn_of_split (F : StableFraming J (ξ.pullback φ) s)
    (f : HandleSphere q × EuclideanSpace ℝ (Fin (m + 1)) → M)
    (g : C(closedBall (0 : EuclideanSpace ℝ (Fin q)) 1, Y)) (j : ℕ)
    (Ψ : closedBall (0 : EuclideanSpace ℝ (Fin q)) 1 →
      (((EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin (m + 1))) × (Fin ξ.amb → ℝ) ×
        (Fin (s + j) → ℝ)) →L[ℝ] (E × (Fin ξ.rank → ℝ) × (Fin s → ℝ)) × ℝ × (Fin j → ℝ)))
    (hc : Continuous Ψ) (hp : ∀ x h w c, Ψ x (h, ξ.proj (g x) w, c) = Ψ x (h, w, c))
    (hb : ∀ x, BijOn (Ψ x) {p | ξ.proj (g x) p.2.1 = p.2.1} univ)
    (hz : ∀ (z : HandleSphere q) (v : EuclideanSpace ℝ (Fin (q - 1))) (r : ℝ)
      (e : EuclideanSpace ℝ (Fin (m + 1))) (w : Fin ξ.amb → ℝ) (c : Fin (s + j) → ℝ),
      Ψ (sphereToBall z) (((show EuclideanSpace ℝ (Fin q) from
          mfderiv (𝓡 (q - 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin q))
            ((↑) : HandleSphere q → EuclideanSpace ℝ (Fin q)) z v) + r • z.1, e), w, c) =
        (F.toFun (f (z, 0)) (mfderiv (tubeModel q m) J f (z, 0) (v, e), w,
          fun i => c (Fin.castAdd j i)), r, fun i => c (Fin.natAdd s i))) :
    FramingExtendsIn F f g := by
  refine ⟨j, fun x => (collarOutputEquiv E ξ.rank s j).toContinuousLinearMap.comp (Ψ x),
    continuous_const.clm_comp hc, fun x h w c => ?_,
    fun x => (collarOutputEquiv E ξ.rank s j).bijective.bijOn_univ.comp (hb x), ?_⟩
  · change collarOutputEquiv E ξ.rank s j (Ψ x (h, ξ.proj (g x) w, c)) =
      collarOutputEquiv E ξ.rank s j (Ψ x (h, w, c))
    rw [hp x h w c]
  · intro z v r e w c
    exact congrArg (collarOutputEquiv E ξ.rank s j) (hz z v r e w c)

theorem framingExtendsIn_of_collar {k : ℕ} (F : StableFraming J (ξ.pullback φ) s)
    (f : HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (m + 1)) → M)
    (hf : Continuous fun z => f (z, 0))
    (β₀ : C(closedBall (0 : EuclideanSpace ℝ (Fin (k + 1))) 1, Y))
    (hβ : ∀ z, β₀ (sphereToBall z) = φ (f (z, 0))) (j : ℕ)
    (Ψ₀ : closedBall (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 →
      (((EuclideanSpace ℝ (Fin (k + 1)) × EuclideanSpace ℝ (Fin (m + 1))) × (Fin ξ.amb → ℝ) ×
        (Fin (s + j) → ℝ)) →L[ℝ] (E × (Fin ξ.rank → ℝ) × (Fin s → ℝ)) × ℝ × (Fin j → ℝ)))
    (hc₀ : Continuous Ψ₀)
    (hp₀ : ∀ x h w c, Ψ₀ x (h, ξ.proj (β₀ x) w, c) = Ψ₀ x (h, w, c))
    (hb₀ : ∀ x, BijOn (Ψ₀ x) {p | ξ.proj (β₀ x) p.2.1 = p.2.1} univ)
    (Ψ₁ : I × HandleSphere (k + 1) →
      (((EuclideanSpace ℝ (Fin (k + 1)) × EuclideanSpace ℝ (Fin (m + 1))) × (Fin ξ.amb → ℝ) ×
        (Fin (s + j) → ℝ)) →L[ℝ] (E × (Fin ξ.rank → ℝ) × (Fin s → ℝ)) × ℝ × (Fin j → ℝ)))
    (hc₁ : Continuous Ψ₁)
    (hp₁ : ∀ p h w c, Ψ₁ p (h, ξ.proj (φ (f (p.2, 0))) w, c) = Ψ₁ p (h, w, c))
    (hb₁ : ∀ p, BijOn (Ψ₁ p) {q | ξ.proj (φ (f (p.2, 0))) q.2.1 = q.2.1} univ)
    (h01 : ∀ z, Ψ₀ (sphereToBall z) = Ψ₁ (0, z))
    (hz : ∀ (z : HandleSphere (k + 1)) (v : EuclideanSpace ℝ (Fin (k + 1 - 1))) (r : ℝ)
      (e : EuclideanSpace ℝ (Fin (m + 1))) (w : Fin ξ.amb → ℝ) (c : Fin (s + j) → ℝ),
      Ψ₁ (1, z) (((show EuclideanSpace ℝ (Fin (k + 1)) from
          mfderiv (𝓡 (k + 1 - 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1)))
            ((↑) : HandleSphere (k + 1) → EuclideanSpace ℝ (Fin (k + 1))) z v) + r • z.1, e),
          w, c) =
        (F.toFun (f (z, 0)) (mfderiv (tubeModel (k + 1) m) J f (z, 0) (v, e), w,
          fun i => c (Fin.castAdd j i)), r, fun i => c (Fin.natAdd s i))) :
    ∃ γ : SphereDatum φ (k + 1), (∀ z, γ.sphere z = f (z, 0)) ∧ FramingExtendsIn F f γ.disc := by
  set d : I × HandleSphere (k + 1) → Y := fun p => φ (f (p.2, 0)) with hd
  have hdc : Continuous d := φ.continuous.comp (hf.comp continuous_snd)
  have hd0 : ∀ z, β₀ (sphereToBall z) = d (0, z) := hβ
  set γd : C(closedBall (0 : EuclideanSpace ℝ (Fin (k + 1))) 1, Y) :=
    ⟨collarGlue β₀ d, continuous_collarGlue β₀.continuous hdc hd0⟩ with hγd
  refine ⟨⟨⟨fun z => f (z, 0), hf⟩, γd, fun z => ?_⟩, fun z => rfl, ?_⟩
  · change collarGlue β₀ d (sphereToBall z) = φ (f (z, 0))
    rw [collarGlue_sphereToBall]
  refine framingExtendsIn_of_split F f γd j (collarGlue Ψ₀ Ψ₁)
    (continuous_collarGlue hc₀ hc₁ h01) ?_ ?_ ?_
  · exact collarGlue_rel (fun y (L : ((EuclideanSpace ℝ (Fin (k + 1)) ×
        EuclideanSpace ℝ (Fin (m + 1))) × (Fin ξ.amb → ℝ) × (Fin (s + j) → ℝ)) →L[ℝ]
          (E × (Fin ξ.rank → ℝ) × (Fin s → ℝ)) × ℝ × (Fin j → ℝ)) =>
        ∀ (h : EuclideanSpace ℝ (Fin (k + 1)) × EuclideanSpace ℝ (Fin (m + 1)))
          (w : Fin ξ.amb → ℝ) (c : Fin (s + j) → ℝ), L (h, ξ.proj y w, c) = L (h, w, c))
      hp₀ hp₁
  · exact collarGlue_rel (fun y (L : ((EuclideanSpace ℝ (Fin (k + 1)) ×
        EuclideanSpace ℝ (Fin (m + 1))) × (Fin ξ.amb → ℝ) × (Fin (s + j) → ℝ)) →L[ℝ]
          (E × (Fin ξ.rank → ℝ) × (Fin s → ℝ)) × ℝ × (Fin j → ℝ)) =>
        BijOn L {q | ξ.proj y q.2.1 = q.2.1} univ) hb₀ hb₁
  · intro z v r e w c
    rw [collarGlue_sphereToBall]
    exact hz z v r e w c

end Novikov.WallSurgery.Odd
