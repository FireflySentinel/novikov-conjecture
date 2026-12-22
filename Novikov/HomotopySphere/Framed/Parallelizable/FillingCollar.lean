module

public import Novikov.HomotopySphere.Framed.Parallelizable.TubeEmbedding
public import Novikov.HomotopySphere.Framed.Parallelizable.NullHomotopic
public import Novikov.HomotopySphere.Framed.Parallelizable.Orient
public import Novikov.HomotopySphere.Framed.Cobordant.Embedding
public import Mathlib.Geometry.Manifold.ContMDiff.Constructions

@[expose] public section

noncomputable section

open Set Function Metric Topology Filter Module
open scoped Manifold ContDiff unitInterval Topology.Homotopy RealInnerProductSpace

namespace Novikov.HomotopySphere

universe u

open SmoothCobordism (closedModel CompactManifold BoundaryParametrization IsSmoothOpenEmbedding)

namespace Framed

theorem exists_collarSum_partialDiffeomorph {n N k : ℕ} (hN : N = n + k)
    (M : OrientedHomotopySphere.{u} n) (V : CompactManifold.{u} (manifoldModel (n + 1)))
    (β : BoundaryParametrization M.toCompactManifold V) {c : M.space × EuclideanHalfSpace 1 → V}
    (hc0 : ∀ x, c (x, halfLine 0 le_rfl) = β x) {j₀ : M.space → Fin N → ℝ}
    (hj : ContMDiff (closedModel n) 𝓘(ℝ, Fin N → ℝ) ∞ j₀)
    (hjd : ∀ x (v : TangentSpace (closedModel n) x),
      mfderiv (closedModel n) 𝓘(ℝ, Fin N → ℝ) j₀ x v = 0 → v = 0)
    {f : V → (Fin N → ℝ) × ℝ}
    (hfs : ContMDiff (manifoldModel (n + 1)) 𝓘(ℝ, (Fin N → ℝ) × ℝ) ∞ f)
    {δ : ℝ} (hδ : 0 < δ)
    (hfc : ∀ x (s : EuclideanHalfSpace 1), s.1 0 ≤ δ → f (c (x, s)) = (j₀ x, s.1 0))
    {δ' : ℝ} (hδ'0 : 0 < δ') {A₀ : M.space → (Fin k → ℝ) →L[ℝ] (Fin N → ℝ)}
    (hA₀s : ContMDiff (closedModel n) 𝓘(ℝ, (Fin k → ℝ) →L[ℝ] (Fin N → ℝ)) ∞ A₀)
    {A : V → (Fin k → ℝ) →L[ℝ] (Fin N → ℝ) × ℝ}
    (hAcol : ∀ x (s : EuclideanHalfSpace 1), s.1 0 ≤ 2 * δ' →
      A (c (x, s)) = (ContinuousLinearMap.inl ℝ (Fin N → ℝ) ℝ).comp (A₀ x))
    {Pn : V → (Fin N → ℝ) × ℝ →L[ℝ] (Fin N → ℝ) × ℝ}
    (hPdf : ∀ w (z : TangentSpace (manifoldModel (n + 1)) w),
      Pn w (mfderiv (manifoldModel (n + 1)) 𝓘(ℝ, (Fin N → ℝ) × ℝ) f w z) = 0)
    (htr : ∀ w v, Pn w (A w v) = 0 → v = 0) :
    ∀ x, ∃ Φ₀ : PartialDiffeomorph ((closedModel n).prod 𝓘(ℝ, Fin k → ℝ))
      𝓘(ℝ, Fin N → ℝ) (M.space × (Fin k → ℝ)) (Fin N → ℝ) ∞,
        (x, 0) ∈ Φ₀.source ∧ EqOn (fun p => j₀ p.1 + A₀ p.1 p.2) Φ₀ Φ₀.source := by
  have h1 : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  set Ψ₀ : M.space × (Fin k → ℝ) → (Fin N → ℝ) := fun p => j₀ p.1 + A₀ p.1 p.2 with hΨ₀
  have hΨ₀s : ContMDiff ((closedModel n).prod 𝓘(ℝ, Fin k → ℝ)) 𝓘(ℝ, Fin N → ℝ) ∞ Ψ₀ :=
    (hj.comp contMDiff_fst).add ((hA₀s.comp contMDiff_fst).clm_apply contMDiff_snd)
  intro x
  suffices h : Bijective (mfderiv ((closedModel n).prod 𝓘(ℝ, Fin k → ℝ)) 𝓘(ℝ, Fin N → ℝ)
      Ψ₀ (x, 0)) by
    obtain ⟨Φ₀, a, -, b⟩ := exists_partialDiffeomorph_of_bijective_mfderiv _ isOpen_univ
      hΨ₀s.contMDiffOn (x, 0) (mem_univ _) h
    exact ⟨Φ₀, a, b⟩
  set D : (Fin n → ℝ) × (Fin k → ℝ) →L[ℝ] (Fin N → ℝ) :=
    mfderiv ((closedModel n).prod 𝓘(ℝ, Fin k → ℝ)) 𝓘(ℝ, Fin N → ℝ) Ψ₀ (x, 0) with hD
  set Dj : (Fin n → ℝ) →L[ℝ] (Fin N → ℝ) :=
    mfderiv (closedModel n) 𝓘(ℝ, Fin N → ℝ) j₀ x with hDj
  have hdm : MDifferentiableAt ((closedModel n).prod 𝓘(ℝ, Fin k → ℝ)) 𝓘(ℝ, Fin N → ℝ)
      Ψ₀ (x, 0) := hΨ₀s.mdifferentiableAt h1
  have hleft : ∀ z, D (z, 0) = Dj z := by
    intro z
    have h2 := (hdm.hasMFDerivAt.comp x ((hasMFDerivAt_id x).prodMk
      (hasMFDerivAt_const (I' := 𝓘(ℝ, Fin k → ℝ)) (0 : Fin k → ℝ) x))).mfderiv
    have e : Ψ₀ ∘ (fun y : M.space => (id y, (0 : Fin k → ℝ))) = j₀ :=
      funext fun y => by simp [hΨ₀]
    rw [e] at h2
    exact (DFunLike.congr_fun h2 z).symm
  have hright : ∀ v, D (0, v) = A₀ x v := by
    intro v
    have h2 := (hdm.hasMFDerivAt.comp (0 : Fin k → ℝ)
      ((hasMFDerivAt_const x (0 : Fin k → ℝ) :
        HasMFDerivAt 𝓘(ℝ, Fin k → ℝ) (closedModel n) (fun _ => x) (0 : Fin k → ℝ) 0).prodMk
        (hasMFDerivAt_id _))).mfderiv
    have e : Ψ₀ ∘ Prod.mk x = fun v : Fin k → ℝ => j₀ x + A₀ x v := rfl
    rw [e, mfderiv_eq_fderiv, fderiv_const_add, (A₀ x).fderiv] at h2
    exact (DFunLike.congr_fun h2 v).symm
  have hsum : ∀ z v, D (z, v) = Dj z + A₀ x v := by
    intro z v
    rw [← hleft, ← hright, ← map_add, Prod.mk_add_mk, add_zero, zero_add]
  have hinj : Injective D := by
    refine (injective_iff_map_eq_zero D).mpr fun p hp => ?_
    obtain ⟨z, v⟩ := p
    rw [hsum] at hp
    set w := c (x, halfLine 0 le_rfl) with hw
    set z' := mfderiv (closedModel n) (manifoldModel (n + 1)) β x z with hz'
    have hdf : mfderiv (manifoldModel (n + 1)) 𝓘(ℝ, (Fin N → ℝ) × ℝ) f (β x) z' =
        (Dj z, 0) := by
      have e : f ∘ β = fun y : M.space => (j₀ y, (0 : ℝ)) := by
        exact funext fun y => (congrArg f (hc0 y).symm).trans (hfc y _ hδ.le)
      have hβd : MDifferentiableAt (closedModel n) (manifoldModel (n + 1)) β x :=
        (β.isSmoothEmbedding.isImmersion.contMDiff x).mdifferentiableAt h1
      have h2 := mfderiv_comp (I' := manifoldModel (n + 1)) x (g := f) (f := β)
        ((hfs _).mdifferentiableAt h1) hβd
      have h3 := mfderiv_comp (I' := 𝓘(ℝ, Fin N → ℝ)) x
        (g := ContinuousLinearMap.inl ℝ (Fin N → ℝ) ℝ) (f := j₀)
        (ContinuousLinearMap.inl ℝ (Fin N → ℝ) ℝ).differentiableAt.mdifferentiableAt
        ((hj x).mdifferentiableAt h1)
      rw [mfderiv_eq_fderiv, ContinuousLinearMap.fderiv] at h3
      rw [e] at h2
      exact (DFunLike.congr_fun h2 z).symm.trans (DFunLike.congr_fun h3 z)
    have hwβ : w = β x := hc0 x
    have h4 : Pn w (A w v) = 0 := by
      have e : A w v = (A₀ x v, 0) := by
        rw [hw, hAcol x _ (show (0 : ℝ) ≤ 2 * δ' by positivity)]
        rfl
      have e2 : ((A₀ x v, 0) : (Fin N → ℝ) × ℝ) = -(Dj z, 0) := by
        rw [Prod.neg_mk, neg_zero]
        exact Prod.ext (eq_neg_of_add_eq_zero_right hp) rfl
      rw [e, e2, ← hdf]
      refine ((Pn w).map_neg _).trans (neg_eq_zero.2 ?_)
      rw [hwβ]
      exact hPdf _ _
    have hv := htr w v h4
    rw [hv, map_zero, add_zero] at hp
    exact Prod.ext (hjd x z hp) hv
  have hdim : finrank ℝ ((Fin n → ℝ) × (Fin k → ℝ)) = finrank ℝ (Fin N → ℝ) := by
    rw [finrank_prod, finrank_fin_fun, finrank_fin_fun, finrank_fin_fun]
    exact hN.symm
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim
    (f := D.toLinearMap)).mp hinj⟩

end Framed

end Novikov.HomotopySphere
