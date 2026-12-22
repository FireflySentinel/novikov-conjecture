module

public import Novikov.WallSurgery.Tori.Normal.TubeData
public import Novikov.WallSurgery.Tori.Normal.ChartDeriv
public import Novikov.StableHomeomorphism.End.Cut.Disc
public import Novikov.WallSurgery.Normal.Pieces

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace Filter
open scoped Manifold ContDiff Real ComplexConjugate

namespace Novikov.WallSurgery.Tori

open SmoothCobordism (HandleSphere)

namespace TubeData

variable {k n K : ℕ} {y : StructureRep k n} (d : TubeData y K)
  {τ : y.manifold → Fibre K →L[ℝ] TubeLift k n K}

def liftAmb (x₀ : y.manifold) (θ₀ : Fin n → ℝ) (x : y.manifold) : TubeLift k n K :=
  liftFn k K (d.circ x₀) θ₀ (d.amb x)

theorem contMDiffAt_liftAmb (x₀ : y.manifold) (θ₀ : Fin n → ℝ) {x : y.manifold}
    (hx : x ∈ d.localDomain x₀) :
    ContMDiffAt (manifoldModel (k + n)) 𝓘(ℝ, TubeLift k n K) ∞ (d.liftAmb x₀ θ₀) x :=
  (d.contMDiffOn_liftFn_amb x₀ θ₀).contMDiffAt ((d.isOpen_localDomain x₀).mem_nhds hx)

theorem contMDiffAt_localLift
    (hτ : ContMDiff (manifoldModel (k + n)) 𝓘(ℝ, Fibre K →L[ℝ] TubeLift k n K) ∞ τ)
    (x₀ : y.manifold) (θ₀ : Fin n → ℝ) {p : y.manifold × Fibre K} (hp : p.1 ∈ d.localDomain x₀) :
    ContMDiffAt ((manifoldModel (k + n)).prod 𝓘(ℝ, Fibre K)) 𝓘(ℝ, TubeLift k n K) ∞
      (d.localLift τ x₀ θ₀) p :=
  ((d.contMDiffAt_liftAmb x₀ θ₀ hp).comp p contMDiffAt_fst).add
    (((hτ _).comp p contMDiffAt_fst).clm_apply contMDiffAt_snd)

def chartMap (τ : y.manifold → Fibre K →L[ℝ] TubeLift k n K) (x₀ : y.manifold) (θ₀ : Fin n → ℝ)
    (p : (Fin (k + n) → ℝ) × Fibre K) : TubeLift k n K :=
  d.localLift τ x₀ θ₀ ((coordInteriorChart (manifoldModel (k + n)) x₀).symm p.1, p.2)

theorem exists_chartMap_diffeo
    (hτ : ContMDiff (manifoldModel (k + n)) 𝓘(ℝ, Fibre K →L[ℝ] TubeLift k n K) ∞ τ)
    {x₀ : y.manifold} (hx₀ : (manifoldModel (k + n)).IsInteriorPoint x₀)
    (hb : Injective ((d.deriv x₀).coprod (τ x₀))) (θ₀ : Fin n → ℝ) :
    ∃ Φ : PartialDiffeomorph 𝓘(ℝ, (Fin (k + n) → ℝ) × Fibre K) 𝓘(ℝ, TubeLift k n K)
        ((Fin (k + n) → ℝ) × Fibre K) (TubeLift k n K) ∞,
      (coordInteriorChart (manifoldModel (k + n)) x₀ x₀, 0) ∈ Φ.source ∧
      EqOn (d.chartMap τ x₀ θ₀) Φ.toFun Φ.source ∧
      ∀ p ∈ Φ.source, p.1 ∈ (coordInteriorChart (manifoldModel (k + n)) x₀).target ∧
        (coordInteriorChart (manifoldModel (k + n)) x₀).symm p.1 ∈ d.localDomain x₀ := by
  set C := coordInteriorChart (manifoldModel (k + n)) x₀ with hC
  have hx : x₀ ∈ C.source := mem_interiorChart_source hx₀
  have hcx : C x₀ ∈ C.target := C.map_source hx
  have hCx : C.symm (C x₀) = x₀ := C.left_inv hx
  have hsymm := contMDiffOn_interiorChart_symm (I := manifoldModel (k + n)) x₀
  rw [← hC] at hsymm
  obtain ⟨O, hO⟩ : ∃ O, O = C.target ∩ C.symm ⁻¹' d.localDomain x₀ := ⟨_, rfl⟩
  have hOo : IsOpen O := hO ▸ C.isOpen_inter_preimage_symm (d.isOpen_localDomain x₀)
  have hcO : C x₀ ∈ O := by
    rw [hO]
    refine ⟨hcx, ?_⟩
    change C.symm (C x₀) ∈ d.localDomain x₀
    rw [hCx]
    exact d.mem_localDomain x₀
  have hOt : O ⊆ C.target := hO ▸ inter_subset_left
  have has : ContDiffOn ℝ ∞ (d.liftAmb x₀ θ₀ ∘ C.symm) O :=
    ((d.contMDiffOn_liftFn_amb x₀ θ₀).comp (hsymm.mono hOt)
      (fun z hz => (hO ▸ hz : z ∈ C.target ∩ C.symm ⁻¹' d.localDomain x₀).2)).contDiffOn
  have hbs : ContDiffOn ℝ ∞ (τ ∘ C.symm) O := (hτ.comp_contMDiffOn (hsymm.mono hOt)).contDiffOn
  have hgs : ContDiffOn ℝ ∞ (d.chartMap τ x₀ θ₀) (O ×ˢ univ) :=
    (has.comp contDiffOn_fst fun _ h => h.1).add
      ((hbs.comp contDiffOn_fst fun _ h => h.1).clm_apply contDiffOn_snd)
  have hfs : MDifferentiableAt (manifoldModel (k + n)) 𝓘(ℝ, TubeLift k n K)
      (d.liftAmb x₀ θ₀) x₀ :=
    (d.contMDiffAt_liftAmb x₀ θ₀ (d.mem_localDomain x₀)).mdifferentiableAt (by simp)
  obtain ⟨s, hs, hsD⟩ := exists_fderiv_comp_interiorChart_symm hx₀ hfs
  rw [← hC] at hsD
  have hD : (show (Fin (k + n) → ℝ) →L[ℝ] TubeLift k n K from
      mfderiv (manifoldModel (k + n)) 𝓘(ℝ, TubeLift k n K) (d.liftAmb x₀ θ₀) x₀) = d.deriv x₀ :=
    d.mfderiv_liftFn_amb x₀ θ₀ (d.mem_localDomain x₀)
  rw [hD] at hsD
  have hb' : (τ ∘ C.symm) (C x₀) = τ x₀ := congrArg τ hCx
  have hgi : Injective (fderiv ℝ (d.chartMap τ x₀ θ₀) (C x₀, 0)) :=
    injective_fderiv_affine (a := d.liftAmb x₀ θ₀ ∘ C.symm) (b := τ ∘ C.symm)
      ((has.contDiffAt (hOo.mem_nhds hcO)).differentiableAt (by simp))
      ((hbs.contDiffAt (hOo.mem_nhds hcO)).differentiableAt (by simp)) s (d.deriv x₀) hs hsD
      (hb'.symm ▸ hb)
  have hdim : Module.finrank ℝ ((Fin (k + n) → ℝ) × Fibre K) =
      Module.finrank ℝ (TubeLift k n K) := by
    simp [Module.finrank_prod]
  have hld := EndCollar.isLocalDiffeomorphAt_of_injective_fderiv hdim
    (hOo.prod isOpen_univ) hgs (show (C x₀, (0 : Fibre K)) ∈ O ×ˢ univ from ⟨hcO, mem_univ _⟩) hgi
  obtain ⟨Φ, hΦ, heq⟩ := Normal.exists_partialDiffeomorph hld
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : PartialDiffeomorph 𝓘(ℝ, (Fin (k + n) → ℝ) × Fibre K)
      𝓘(ℝ, TubeLift k n K) ((Fin (k + n) → ℝ) × Fibre K) (TubeLift k n K) ∞,
      Ψ.source = Φ.source ∩ O ×ˢ univ ∧ Ψ.toFun = Φ.toFun := by
    refine ⟨{ toPartialEquiv := (Φ.toOpenPartialHomeomorph.restrOpen (O ×ˢ univ)
                (hOo.prod isOpen_univ)).toPartialEquiv
              open_source := (Φ.toOpenPartialHomeomorph.restrOpen (O ×ˢ univ)
                (hOo.prod isOpen_univ)).open_source
              open_target := (Φ.toOpenPartialHomeomorph.restrOpen (O ×ˢ univ)
                (hOo.prod isOpen_univ)).open_target
              contMDiffOn_toFun := Φ.contMDiffOn_toFun.mono inter_subset_left
              contMDiffOn_invFun := Φ.contMDiffOn_invFun.mono inter_subset_left }, rfl, rfl⟩
  refine ⟨Ψ, ?_, ?_, fun p hp => ?_⟩
  · rw [hΨ.1]
    exact ⟨hΦ, hcO, mem_univ _⟩
  · rw [hΨ.1, hΨ.2]
    exact heq.mono inter_subset_left
  · rw [hΨ.1] at hp
    have h : p.1 ∈ C.target ∩ C.symm ⁻¹' d.localDomain x₀ := hO ▸ hp.2.1
    exact h

theorem exists_core_chart
    (hτ : ContMDiff (manifoldModel (k + n)) 𝓘(ℝ, Fibre K →L[ℝ] TubeLift k n K) ∞ τ)
    {x₀ : y.manifold} (hx₀ : (manifoldModel (k + n)).IsInteriorPoint x₀)
    (hb : Injective ((d.deriv x₀).coprod (τ x₀))) {θ₀ : Fin n → ℝ}
    (hθ : ∀ i, (θ₀ i : AddCircle (1 : ℝ)) = circleAngle (d.circ x₀ i) (d.norm_circ x₀ i)) :
    ∃ V : Set (y.manifold × Fibre K), IsOpen V ∧ (x₀, 0) ∈ V ∧ ∀ p ∈ V,
      (∃ e : OpenPartialHomeomorph (y.manifold × Fibre K)
          ((EuclideanSpace ℝ (Fin k) × Torus n) × Fibre K),
        p ∈ e.source ∧ EqOn (d.push τ) e e.source) ∧
      p.1 ∈ d.localDomain x₀ ∧
      Injective (mfderiv ((manifoldModel (k + n)).prod 𝓘(ℝ, Fibre K)) 𝓘(ℝ, TubeLift k n K)
        (d.localLift τ x₀ θ₀) p) := by
  obtain ⟨Φ, hΦ, heq, hsrc⟩ := d.exists_chartMap_diffeo hτ hx₀ hb θ₀
  set C := coordInteriorChart (manifoldModel (k + n)) x₀ with hC
  set P := C.prod (OpenPartialHomeomorph.refl (Fibre K)) with hP
  set V := P.source ∩ P ⁻¹' Φ.source with hV
  have hVo : IsOpen V := P.isOpen_inter_preimage Φ.open_source
  have hL : ∀ q : y.manifold × Fibre K, q.1 ∈ C.source →
      d.localLift τ x₀ θ₀ q = d.chartMap τ x₀ θ₀ (P q) := by
    intro q hq
    change _ = d.localLift τ x₀ θ₀ (C.symm (C q.1), q.2)
    rw [C.left_inv hq]
  have hx : x₀ ∈ C.source := mem_interiorChart_source hx₀
  refine ⟨V, hVo, ⟨⟨hx, mem_univ _⟩, hΦ⟩, fun p hp => ?_⟩
  have hpd : p.1 ∈ d.localDomain x₀ := by
    have h : C.symm (C p.1) ∈ d.localDomain x₀ := (hsrc _ hp.2).2
    rwa [C.left_inv hp.1.1] at h
  refine ⟨?_, hpd, ?_⟩
  · obtain ⟨e₃, he₃, he₃'⟩ := isLocalHomeomorph_tubeProj k n K (d.chartMap τ x₀ θ₀ (P p))
    set Ψ := Φ.toOpenPartialHomeomorph with hΨ
    have hgΨ : ∀ z ∈ Φ.source, Ψ z = d.chartMap τ x₀ θ₀ z := fun z hz => (heq hz).symm
    refine ⟨(P.trans Ψ).trans e₃, ⟨⟨hp.1, hp.2⟩, ?_⟩, fun q hq => ?_⟩
    · change Ψ (P p) ∈ e₃.source
      rw [hgΨ _ hp.2]
      exact he₃
    · change _ = e₃ (Ψ (P q))
      have hq' : P q ∈ Φ.source := hq.1.2
      rw [hgΨ _ hq', ← he₃', ← hL q hq.1.1.1, d.tubeProj_localLift τ x₀ hθ]
  · set H : TubeLift k n K → y.manifold × Fibre K :=
      fun w => (C.symm (Φ.toPartialEquiv.symm w).1, (Φ.toPartialEquiv.symm w).2) with hH
    have hLp : d.localLift τ x₀ θ₀ p = Φ.toFun (P p) := (hL p hp.1.1).trans (heq hp.2)
    have htar : d.localLift τ x₀ θ₀ p ∈ Φ.target := hLp ▸ Φ.toPartialEquiv.map_source hp.2
    have hinv : Φ.toPartialEquiv.symm (d.localLift τ x₀ θ₀ p) = P p := by
      rw [hLp]
      exact Φ.toPartialEquiv.left_inv hp.2
    have hHs : MDifferentiableAt 𝓘(ℝ, TubeLift k n K)
        ((manifoldModel (k + n)).prod 𝓘(ℝ, Fibre K)) H (d.localLift τ x₀ θ₀ p) := by
      have h₁ : ContDiffAt ℝ ∞ Φ.toPartialEquiv.symm (d.localLift τ x₀ θ₀ p) :=
        contMDiffAt_iff_contDiffAt.1
          (Φ.contMDiffOn_invFun.contMDiffAt (Φ.open_target.mem_nhds htar))
      have h₃ : ContMDiffAt 𝓘(ℝ, Fin (k + n) → ℝ) (manifoldModel (k + n)) ∞ C.symm
          (Φ.toPartialEquiv.symm (d.localLift τ x₀ θ₀ p)).1 := by
        rw [hinv]
        exact (contMDiffOn_interiorChart_symm x₀).contMDiffAt
          (C.open_target.mem_nhds (C.map_source hp.1.1))
      have h : ContMDiffAt 𝓘(ℝ, TubeLift k n K) ((manifoldModel (k + n)).prod 𝓘(ℝ, Fibre K)) ∞
          H (d.localLift τ x₀ θ₀ p) :=
        ContMDiffAt.prodMk (h₃.comp (d.localLift τ x₀ θ₀ p) h₁.fst.contMDiffAt)
          h₁.snd.contMDiffAt
      exact h.mdifferentiableAt (by simp)
    have hHL : H ∘ d.localLift τ x₀ θ₀ =ᶠ[𝓝 p] id := by
      filter_upwards [hVo.mem_nhds hp] with q hq
      have e : Φ.toPartialEquiv.symm (d.localLift τ x₀ θ₀ q) = P q := by
        rw [(hL q hq.1.1).trans (heq hq.2)]
        exact Φ.toPartialEquiv.left_inv hq.2
      change (C.symm (Φ.toPartialEquiv.symm _).1, (Φ.toPartialEquiv.symm _).2) = q
      rw [e]
      exact Prod.ext (C.left_inv hq.1.1) rfl
    exact injective_mfderiv_of_leftInverse
      ((d.contMDiffAt_localLift hτ x₀ θ₀ hpd).mdifferentiableAt (by simp)) hHs hHL

end TubeData

end Novikov.WallSurgery.Tori
