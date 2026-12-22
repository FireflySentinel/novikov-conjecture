module

public import Novikov.WallSurgery.Odd.FingerTransport
public import Novikov.WallSurgery.Odd.TrackDefs
public import Novikov.WallSurgery.Odd.TrackLinearizeChart

@[expose] public section

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff unitInterval Classical

namespace Novikov.WallSurgery.Odd

open Novikov.Wall
open Novikov.WallSurgery.Normal
open Novikov.WallSurgery.Even (UniversalCover Cover)
open Novikov.SmoothCobordism (HandleSphere)

universe u v

theorem exists_trackLift {π : Type} [Group π] {Y : Type v} [TopologicalSpace Y]
    {U : UniversalCover π Y} {M : Type u} [TopologicalSpace M] (φ : C(M, Y)) {X : Type*}
    [TopologicalSpace X] (F : C(I × X, M)) (g : C(X, Cover U φ)) (h0 : ∀ x, F (0, x) = (g x).1.1) :
    ∃ W : C(X, Cover U φ), (∀ x, (W x).1.1 = F (1, x)) ∧
      ∀ (x : X) (γ : I → Cover U φ), Continuous γ → (∀ m, (γ m).1.1 = F (m, x)) → γ 0 = g x →
        W x = γ 1 := by
  have cov : IsCoveringMap (Cover.base U φ) :=
    (Even.Cover.isQuotientCoveringMap_base U φ).isCoveringMap
  have H0 (x : X) : F (0, x) = Cover.base U φ (g x) := h0 x
  set Γ := cov.liftHomotopy F g H0 with hΓ
  have hl (m : I) (x : X) : Cover.base U φ (Γ (m, x)) = F (m, x) :=
    congrFun (cov.liftHomotopy_lifts F g H0) (m, x)
  refine ⟨Γ.comp ⟨fun x => (1, x), continuous_const.prodMk continuous_id⟩, fun x => hl 1 x,
    fun x γ hγ hF h0γ => ?_⟩
  have e : (fun m => Γ (m, x)) = γ := by
    refine cov.eq_of_comp_eq (Γ.continuous.comp (continuous_id.prodMk continuous_const)) hγ
      (funext fun m => ?_) 0 ?_
    · exact (hl m x).trans (hF m).symm
    · exact (cov.liftHomotopy_zero F g H0 x).trans h0γ.symm
  exact congrFun e 1

variable {k n : ℕ} {N : Type u} [TopologicalSpace N] [ChartedSpace (Fin n → ℝ) N] {ι : Type}

def gluedMap (j : ι) (D : Set (HandleSphere (k + 1)))
    (B : ι → ℝ → ℝ → HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1)) → N) (Ψ : ℝ → N → N)
    (l : ι) (lam d e : ℝ) (p : HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1))) : N :=
  if l = j ∧ p.1 ∈ D then Ψ lam (B l d e p) else B l d e p

variable {j : ι} {D C : Set (HandleSphere (k + 1))}
  {B : ι → ℝ → ℝ → HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1)) → N} {Ψ : ℝ → N → N}

omit [TopologicalSpace N] in
theorem gluedMap_eventually (hD : IsOpen D) (hC : IsClosed C) (hCD : C ⊆ D)
    (hglue : ∀ lam d e (p : HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1))),
      p.1 ∈ D → p.1 ∉ C → Ψ lam (B j d e p) = B j d e p)
    (l : ι) (p₀ : HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1))) :
    (∀ᶠ p in 𝓝 p₀, ∀ lam d e, gluedMap j D B Ψ l lam d e p = Ψ lam (B l d e p)) ∨
      ∀ᶠ p in 𝓝 p₀, ∀ lam d e, gluedMap j D B Ψ l lam d e p = B l d e p := by
  by_cases h : l = j ∧ p₀.1 ∈ D
  · refine Or.inl ?_
    filter_upwards [(hD.preimage continuous_fst).mem_nhds h.2] with p hp lam d e
    exact ite_eq_left ⟨h.1, hp⟩
  refine Or.inr ?_
  by_cases hl : l = j
  swap
  · exact Eventually.of_forall fun p lam d e => ite_eq_right fun h' => hl h'.1
  have hp₀ : p₀.1 ∉ C := fun hc => h ⟨hl, hCD hc⟩
  filter_upwards [(hC.isOpen_compl.preimage continuous_fst).mem_nhds hp₀] with p hp lam d e
  by_cases hm : p.1 ∈ D
  · subst hl
    exact (ite_eq_left (show l = l ∧ p.1 ∈ D from ⟨rfl, hm⟩)).trans (hglue lam d e p hm hp)
  · exact ite_eq_right fun h' => hm h'.2

theorem contMDiff_gluedMap (hD : IsOpen D) (hC : IsClosed C) (hCD : C ⊆ D)
    (hglue : ∀ lam d e (p : HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1))),
      p.1 ∈ D → p.1 ∉ C → Ψ lam (B j d e p) = B j d e p)
    (hB : ∀ l, ContMDiff ((𝓘(ℝ).prod 𝓘(ℝ)).prod (tubeModel (k + 1) k)) 𝓘(ℝ, Fin n → ℝ) ∞
      fun q : (ℝ × ℝ) × (HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1))) =>
        B l q.1.1 q.1.2 q.2)
    (hΨ : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, Fin n → ℝ)) 𝓘(ℝ, Fin n → ℝ) ∞
      fun z : ℝ × N => Ψ z.1 z.2)
    (l : ι) : ContMDiff ((𝓘(ℝ).prod (𝓘(ℝ).prod 𝓘(ℝ))).prod (tubeModel (k + 1) k))
      𝓘(ℝ, Fin n → ℝ) ∞
      fun q : (ℝ × ℝ × ℝ) × (HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1))) =>
        gluedMap j D B Ψ l q.1.1 q.1.2.1 q.1.2.2 q.2 := by
  intro q₀
  have h₁ : ContMDiff ((𝓘(ℝ).prod (𝓘(ℝ).prod 𝓘(ℝ))).prod (tubeModel (k + 1) k))
      ((𝓘(ℝ).prod 𝓘(ℝ)).prod (tubeModel (k + 1) k)) ∞
      fun q : (ℝ × ℝ × ℝ) × (HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1))) =>
        ((q.1.2.1, q.1.2.2), q.2) :=
    (contMDiff_fst.snd.fst.prodMk contMDiff_fst.snd.snd).prodMk contMDiff_snd
  have hB' := (hB l).comp h₁
  have hΨ' := hΨ.comp ((contMDiff_fst.fst).prodMk hB')
  have hc : Continuous fun q : (ℝ × ℝ × ℝ) × (HandleSphere (k + 1) ×
      EuclideanSpace ℝ (Fin (k + 1))) => q.2 := continuous_snd
  rcases gluedMap_eventually hD hC hCD hglue l q₀.2 with h | h
  · exact (hΨ' q₀).congr_of_eventuallyEq
      ((hc.continuousAt.eventually h).mono fun q hq => hq _ _ _)
  · exact (hB' q₀).congr_of_eventuallyEq
      ((hc.continuousAt.eventually h).mono fun q hq => hq _ _ _)

theorem bijective_mfderiv_gluedMap (hD : IsOpen D) (hC : IsClosed C) (hCD : C ⊆ D)
    (hglue : ∀ lam d e (p : HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1))),
      p.1 ∈ D → p.1 ∉ C → Ψ lam (B j d e p) = B j d e p)
    (hB : ∀ l d e, ContMDiff (tubeModel (k + 1) k) 𝓘(ℝ, Fin n → ℝ) ∞ (B l d e))
    (hΨ : ∀ lam, ContMDiff 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, Fin n → ℝ) ∞ (Ψ lam))
    (hBb : ∀ l d e p, Bijective (mfderiv (tubeModel (k + 1) k) 𝓘(ℝ, Fin n → ℝ) (B l d e) p))
    (hΨb : ∀ lam y, Bijective (mfderiv 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, Fin n → ℝ) (Ψ lam) y))
    (l : ι) (lam d e : ℝ) (p₀ : HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1))) :
    Bijective (mfderiv (tubeModel (k + 1) k) 𝓘(ℝ, Fin n → ℝ)
      (fun p => gluedMap j D B Ψ l lam d e p) p₀) := by
  rcases gluedMap_eventually hD hC hCD hglue l p₀ with h | h
  · have e' : (fun p => gluedMap j D B Ψ l lam d e p) =ᶠ[𝓝 p₀] fun p => Ψ lam (B l d e p) :=
      h.mono fun p hp => hp _ _ _
    rw [e'.mfderiv_eq]
    exact bijective_mfderiv_comp (g := Ψ lam) (f := B l d e)
      ((hΨ lam).mdifferentiableAt (by simp)) ((hB l d e).mdifferentiableAt (by simp)) (hΨb _ _)
      (hBb _ _ _ _)
  · have e' : (fun p => gluedMap j D B Ψ l lam d e p) =ᶠ[𝓝 p₀] fun p => B l d e p :=
      h.mono fun p hp => hp _ _ _
    rw [e'.mfderiv_eq]
    exact hBb _ _ _ _

end Novikov.WallSurgery.Odd
