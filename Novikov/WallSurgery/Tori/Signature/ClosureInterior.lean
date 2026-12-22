module

public import Novikov.WallSurgery.Tori.Signature.ClosureFold
public import Mathlib.Analysis.InnerProductSpace.Calculus

@[expose] public section

noncomputable section

open Set Function Topology Filter
open scoped Manifold ContDiff NNReal

namespace Novikov.WallSurgery.Tori

open Novikov.HomotopySphere
open SmoothCobordism (closedModel)
open Novikov.LefschetzDuality

theorem exists_ball_embedding {d : ℕ} {U : Set (Fin d → ℝ)} (hU : IsOpen U) {y : Fin d → ℝ}
    (hy : y ∈ U) :
    ∃ (β βi : (Fin d → ℝ) → (Fin d → ℝ)) (V : Set (Fin d → ℝ)), IsOpen V ∧ V ⊆ U ∧ y ∈ V ∧
      ContDiff ℝ ∞ β ∧ ContDiffOn ℝ ∞ βi V ∧ (∀ v, β v ∈ V) ∧ (∀ v, βi (β v) = v) ∧
        ∀ w ∈ V, β (βi w) = w := by
  obtain ⟨e, -⟩ : ∃ e : (Fin d → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin d), True :=
    ⟨(EuclideanSpace.equiv (Fin d) ℝ).symm, trivial⟩
  have o : IsOpen (e.symm ⁻¹' U) := hU.preimage e.symm.continuous
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 o (e y) (by rwa [mem_preimage, e.symm_apply_apply])
  obtain ⟨β, hβ⟩ : ∃ β, β = OpenPartialHomeomorph.univBall (e y) r := ⟨_, rfl⟩
  have βs : β.source = univ := hβ ▸ OpenPartialHomeomorph.univBall_source _ _
  have βt : β.target = Metric.ball (e y) r := hβ ▸ OpenPartialHomeomorph.univBall_target _ hr
  have βm : ∀ v, β v ∈ Metric.ball (e y) r := fun v => βt ▸ β.map_source (βs ▸ mem_univ v)
  have bs : ContDiff ℝ ∞ β := hβ ▸ OpenPartialHomeomorph.contDiff_univBall
  have bi : ContDiffOn ℝ ∞ β.symm (Metric.ball (e y) r) :=
    hβ ▸ OpenPartialHomeomorph.contDiffOn_univBall_symm
  refine ⟨fun v => e.symm (β (e v)), fun w => e.symm (β.symm (e w)), e ⁻¹' Metric.ball (e y) r,
    Metric.isOpen_ball.preimage e.continuous, fun w hw => ?_, Metric.mem_ball_self hr,
    e.symm.contDiff.comp (bs.comp e.contDiff), ?_, fun v => ?_, fun v => ?_, fun w hw => ?_⟩
  · have h := hb hw
    rwa [mem_preimage, e.symm_apply_apply] at h
  · exact e.symm.contDiff.comp_contDiffOn (bi.comp e.contDiff.contDiffOn fun _ h => h)
  · change e (e.symm (β (e v))) ∈ Metric.ball (e y) r
    rw [e.apply_symm_apply]
    exact βm _
  · change e.symm (β.symm (e (e.symm (β (e v))))) = v
    rw [e.apply_symm_apply, β.left_inv (βs ▸ mem_univ _), e.symm_apply_apply]
  · change e.symm (β (e (e.symm (β.symm (e w))))) = w
    rw [e.apply_symm_apply, β.right_inv (βt.symm ▸ hw), e.symm_apply_apply]

section InteriorChart

variable {N : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (ManifoldHalfSpace (N + 1)) M]
  [IsManifold (manifoldModel (N + 1)) ∞ M]

theorem exists_interior_chart {p : M} (hp : p ∉ (manifoldModel (N + 1)).boundary M) :
    ∃ χ : (Fin (N + 1) → ℝ) → M,
      (∀ v, IsLocalDiffeomorphAt 𝓘(ℝ, Fin (N + 1) → ℝ) (manifoldModel (N + 1)) ∞ χ v) ∧
        Injective χ ∧ (∀ v, χ v ∉ (manifoldModel (N + 1)).boundary M) ∧ p ∈ range χ := by
  obtain ⟨ψ, hψ⟩ : ∃ ψ, ψ = extChartAt (manifoldModel (N + 1)) p := ⟨_, rfl⟩
  have ps : p ∈ ψ.source := hψ ▸ mem_extChartAt_source p
  have src : ψ.source = (chartAt (ManifoldHalfSpace (N + 1)) p).source :=
    hψ ▸ extChartAt_source _ p
  have y00 : 0 < ψ p 0 := by
    have c0 : (chartAt (ManifoldHalfSpace (N + 1)) p p).1 0 ≠ 0 := fun h =>
      hp ((mem_boundary_iff_coordinate (chart_mem_atlas _ p) (mem_chart_source _ p)).2 h)
    have e : ψ p = (chartAt (ManifoldHalfSpace (N + 1)) p p).1 := by
      rw [hψ]
      rfl
    rw [e]
    exact lt_of_le_of_ne ((chartAt (ManifoldHalfSpace (N + 1)) p p).2 0 rfl) (Ne.symm c0)
  have open₁ : IsOpen (ψ.target ∩ {y | 0 < y 0}) := by
    have e : ψ.target ∩ {y | 0 < y 0} = (manifoldModel (N + 1)).symm ⁻¹'
        (chartAt (ManifoldHalfSpace (N + 1)) p).target ∩ {y | 0 < y 0} := by
      rw [hψ, extChartAt_target, range_manifoldModel]
      ext y
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, show (0 : ℝ) ≤ y 0 from le_of_lt h.2⟩, h.2⟩⟩
    rw [e]
    exact ((chartAt (ManifoldHalfSpace (N + 1)) p).open_target.preimage
      (manifoldModel (N + 1)).continuous_symm).inter
      (isOpen_lt continuous_const (continuous_apply 0))
  obtain ⟨β, βi, V, Vo, VU, yV, bs, bi, βm, βl, βr⟩ := exists_ball_embedding open₁
    (show ψ p ∈ ψ.target ∩ {y | 0 < y 0} from ⟨ψ.map_source ps, y00⟩)
  obtain ⟨S, hS⟩ : ∃ S : Set M, S = ψ.source ∩ ψ ⁻¹' V := ⟨_, rfl⟩
  have So : IsOpen S := by
    have c : ContinuousOn ψ ψ.source := hψ ▸ continuousOn_extChartAt p
    rw [hS]
    exact c.isOpen_inter_preimage (src ▸ (chartAt (ManifoldHalfSpace (N + 1)) p).open_source) Vo
  have mapS : ∀ v, ψ.symm (β v) ∈ S := fun v => by
    have t := (VU (βm v)).1
    rw [hS]
    exact ⟨ψ.map_target t, by rw [mem_preimage, ψ.right_inv t]; exact βm v⟩
  have f₁ : ContMDiffOn 𝓘(ℝ, Fin (N + 1) → ℝ) (manifoldModel (N + 1)) ∞ (fun v => ψ.symm (β v))
      univ := by
    have a : ContMDiffOn 𝓘(ℝ, Fin (N + 1) → ℝ) (manifoldModel (N + 1)) ∞ ψ.symm ψ.target :=
      hψ ▸ contMDiffOn_extChartAt_symm p
    exact a.comp bs.contMDiff.contMDiffOn fun v _ => (VU (βm v)).1
  have f₂ : ContMDiffOn (manifoldModel (N + 1)) 𝓘(ℝ, Fin (N + 1) → ℝ) ∞ (fun q => βi (ψ q))
      S := by
    have a : ContMDiffOn (manifoldModel (N + 1)) 𝓘(ℝ, Fin (N + 1) → ℝ) ∞ ψ
        (chartAt (ManifoldHalfSpace (N + 1)) p).source := hψ ▸ contMDiffOn_extChartAt
    refine (contMDiffOn_iff_contDiffOn.2 bi).comp (a.mono fun q hq => ?_) fun q hq => ?_
    · rw [hS] at hq
      exact src ▸ hq.1
    · rw [hS] at hq
      exact hq.2
  let Φ : PartialDiffeomorph 𝓘(ℝ, Fin (N + 1) → ℝ) (manifoldModel (N + 1)) (Fin (N + 1) → ℝ) M ∞ :=
    { toFun := fun v => ψ.symm (β v)
      invFun := fun q => βi (ψ q)
      source := univ
      target := S
      map_source' := fun v _ => mapS v
      map_target' := fun _ _ => mem_univ _
      left_inv' := fun v _ => by
        rw [ψ.right_inv (VU (βm v)).1, βl]
      right_inv' := fun q hq => by
        rw [hS] at hq
        rw [βr _ hq.2, ψ.left_inv hq.1]
      open_source := isOpen_univ
      open_target := So
      contMDiffOn_toFun := f₁
      contMDiffOn_invFun := f₂ }
  refine ⟨fun v => ψ.symm (β v), fun v => Φ.isLocalDiffeomorphAt _ _ _ (mem_univ v),
    fun a b h => ?_, fun v h => ?_, ⟨βi (ψ p), ?_⟩⟩
  · have e := congrArg ψ h
    rw [ψ.right_inv (VU (βm a)).1, ψ.right_inv (VU (βm b)).1] at e
    rw [← βl a, ← βl b, e]
  · have t := VU (βm v)
    have m := (mapS v)
    rw [hS] at m
    have m' : ψ.symm (β v) ∈ (chartAt (ManifoldHalfSpace (N + 1)) p).source := src ▸ m.1
    have z := (mem_boundary_iff_coordinate (chart_mem_atlas _ p) m').1 h
    have e : ψ (ψ.symm (β v)) = (chartAt (ManifoldHalfSpace (N + 1)) p (ψ.symm (β v))).1 := by
      conv_lhs => arg 1; rw [hψ]
      rw [hψ]
      rfl
    rw [ψ.right_inv t.1] at e
    have z' : β v 0 = 0 := by
      rw [e]
      exact z
    exact (ne_of_gt t.2) z'
  · change ψ.symm (β (βi (ψ p))) = p
    rw [βr _ yV, ψ.left_inv ps]

end InteriorChart

end Novikov.WallSurgery.Tori
