module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Geometry.Manifold.SmoothApprox
public import Mathlib.Topology.MetricSpace.HausdorffDimension

@[expose] public section

noncomputable section

open Set Function Filter Topology Module Metric
open scoped ContDiff unitInterval RealInnerProductSpace

namespace Novikov.SmoothCobordism.Slide

theorem simplyConnectedSpace_sphere {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (h3 : 3 ≤ finrank ℝ E)
    [PathConnectedSpace (sphere (0 : E) 1)] : SimplyConnectedSpace (sphere (0 : E) 1) := by
  refine simply_connected_iff_loops_nullhomotopic.mpr ⟨inferInstance, fun x₀ γ => ?_⟩
  have hnorm : ∀ y : sphere (0 : E) 1, ‖(y : E)‖ = 1 := fun y => mem_sphere_zero_iff_norm.mp y.2
  let γe : ℝ → E := fun t => (γ (projIcc 0 1 zero_le_one t) : E)
  have hγe : Continuous γe :=
    continuous_subtype_val.comp (γ.continuous.comp continuous_projIcc)
  obtain ⟨g, hg, happ⟩ : ∃ g : ℝ → E, ContDiff ℝ 1 g ∧ ∀ t, dist (g t) (γe t) < 1 / 4 := by
    obtain ⟨g, hg, happ, -⟩ := hγe.exists_contDiff_approx 1 (ε := fun _ => 1 / 4) continuous_const
      fun _ => by norm_num
    exact ⟨g, hg, happ⟩
  let g' : ℝ → E := fun t => g t + (1 - t) • ((x₀ : E) - g 0) + t • ((x₀ : E) - g 1)
  have hg' : ContDiff ℝ 1 g' :=
    (hg.add ((contDiff_const.sub contDiff_id).smul contDiff_const)).add
      (contDiff_id.smul contDiff_const)
  have h₀ : g' 0 = x₀ := by simp [g']
  have h₁ : g' 1 = x₀ := by simp [g']
  have hγe₀ : γe 0 = x₀ := by
    change (γ (projIcc 0 1 zero_le_one 0) : E) = x₀
    rw [projIcc_left]
    exact congrArg Subtype.val γ.source
  have hγe₁ : γe 1 = x₀ := by
    change (γ (projIcc 0 1 zero_le_one 1) : E) = x₀
    rw [projIcc_right]
    exact congrArg Subtype.val γ.target
  have hγeI : ∀ t : I, γe t = γ t := fun t => by
    change (γ (projIcc 0 1 zero_le_one (t : ℝ)) : E) = γ t
    rw [projIcc_val]
  have hclose : ∀ t : I, ‖g' t - γ t‖ ≤ 1 / 2 := by
    intro t
    have e : g' t - γ t = (g t - γe t) + (1 - (t : ℝ)) • (γe 0 - g 0) +
        (t : ℝ) • (γe 1 - g 1) := by
      rw [hγe₀, hγe₁, hγeI]
      simp only [g']
      abel
    have h₂ : ∀ s, ‖γe s - g s‖ ≤ 1 / 4 := fun s => by
      rw [← dist_eq_norm, dist_comm]
      exact (happ s).le
    have h₃ : ‖g t - γe t‖ ≤ 1 / 4 := by
      rw [← dist_eq_norm]
      exact (happ t).le
    have ht₀ : (0 : ℝ) ≤ t := t.2.1
    have ht₁ : (t : ℝ) ≤ 1 := t.2.2
    rw [e]
    refine (norm_add₃_le).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht₁), Real.norm_of_nonneg ht₀]
    nlinarith [h₂ 0, h₂ 1, norm_nonneg (γe 0 - g 0), norm_nonneg (γe 1 - g 1)]
  have hne : ∀ (s t : I), (1 - (s : ℝ)) • (γ t : E) + (s : ℝ) • g' t ≠ 0 := by
    intro s t h
    have e : (γ t : E) = (s : ℝ) • ((γ t : E) - g' t) := by
      rw [smul_sub]
      rw [sub_smul, one_smul] at h
      rw [← sub_eq_zero]
      refine Eq.trans ?_ h
      abel
    have h₂ := congrArg norm e
    rw [hnorm, norm_smul, Real.norm_of_nonneg s.2.1, norm_sub_rev] at h₂
    have := mul_le_mul s.2.2 (hclose t) (norm_nonneg _) zero_le_one
    linarith
  have hmem : ∀ v : E, v ≠ 0 → ‖v‖⁻¹ • v ∈ sphere (0 : E) 1 := fun v hv => by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  have hcontn : ∀ {X : Type} [TopologicalSpace X] (v : X → E), Continuous v → (∀ x, v x ≠ 0) →
      Continuous fun x => ‖v x‖⁻¹ • v x := fun v hv h =>
    (hv.norm.inv₀ fun x => norm_ne_zero_iff.mpr (h x)).smul hv
  have hgne : ∀ t : I, g' t ≠ 0 := fun t => by simpa using hne 1 t
  let η : Path x₀ x₀ :=
    { toFun := fun t => ⟨‖g' t‖⁻¹ • g' t, hmem _ (hgne t)⟩
      continuous_toFun := (hcontn (fun t : I => g' t)
        (hg'.continuous.comp continuous_subtype_val) hgne).subtype_mk _
      source' := Subtype.ext (by
        change ‖g' 0‖⁻¹ • g' 0 = (x₀ : E)
        rw [h₀, hnorm, inv_one, one_smul])
      target' := Subtype.ext (by
        change ‖g' 1‖⁻¹ • g' 1 = (x₀ : E)
        rw [h₁, hnorm, inv_one, one_smul]) }
  have hhom : γ.Homotopic η := by
    refine ⟨{
      toFun := fun p => ⟨‖(1 - (p.1 : ℝ)) • (γ p.2 : E) + (p.1 : ℝ) • g' p.2‖⁻¹ •
        ((1 - (p.1 : ℝ)) • (γ p.2 : E) + (p.1 : ℝ) • g' p.2), hmem _ (hne p.1 p.2)⟩
      continuous_toFun := ?_
      map_zero_left := fun t => Subtype.ext ?_
      map_one_left := fun t => Subtype.ext ?_
      prop' := fun s t ht => Subtype.ext ?_ }⟩
    · refine (hcontn (fun p : I × I => (1 - (p.1 : ℝ)) • (γ p.2 : E) + (p.1 : ℝ) • g' p.2) ?_
        fun p => hne p.1 p.2).subtype_mk _
      have h₂ := hg'.continuous
      fun_prop
    · simp [hnorm]
    · change _ = ‖g' t‖⁻¹ • g' t
      simp
    · have hx : (γ t : E) = x₀ ∧ g' t = x₀ := by
        rcases ht with rfl | ht
        · exact ⟨congrArg Subtype.val γ.source, h₀⟩
        · rw [mem_singleton_iff] at ht
          subst ht
          exact ⟨congrArg Subtype.val γ.target, h₁⟩
      change ‖(1 - (s : ℝ)) • (γ t : E) + (s : ℝ) • g' t‖⁻¹ •
        ((1 - (s : ℝ)) • (γ t : E) + (s : ℝ) • g' t) = (γ t : E)
      rw [hx.1, hx.2, ← add_smul, sub_add_cancel, one_smul, hnorm, inv_one, one_smul]
  obtain ⟨z, hz⟩ : ∃ z : E, z ∉ range (fun p : ℝ × ℝ => p.2 • g' p.1) := by
    have hd : Differentiable ℝ (fun p : ℝ × ℝ => p.2 • g' p.1) :=
      differentiable_snd.smul ((hg'.differentiable one_ne_zero).comp differentiable_fst)
    have hdense := hd.dense_compl_range_of_finrank_lt_finrank (by
      rw [finrank_prod, finrank_self]
      omega)
    exact hdense.nonempty
  have hz0 : z ≠ 0 := by
    rintro rfl
    exact hz ⟨(0, 0), zero_smul _ _⟩
  set p : sphere (0 : E) 1 := ⟨‖z‖⁻¹ • z, hmem z hz0⟩ with hp
  have hmiss : ∀ t : I, η t ∈ ({p}ᶜ : Set (sphere (0 : E) 1)) := by
    intro t h
    have h' : ‖g' t‖⁻¹ • g' t = ‖z‖⁻¹ • z := congrArg Subtype.val h
    refine hz ⟨((t : ℝ), ‖z‖ * ‖g' t‖⁻¹), ?_⟩
    change (‖z‖ * ‖g' t‖⁻¹) • g' t = z
    rw [mul_smul, h', smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hz0), one_smul]
  have : ContractibleSpace ({p}ᶜ : Set (sphere (0 : E) 1)) := by
    have hp1 : ‖(p : E)‖ = 1 := hnorm p
    have hs : (stereographic hp1).source = {p}ᶜ := by
      rw [stereographic_source]
    have ht : (stereographic hp1).target = univ := stereographic_target hp1
    let e : ({p}ᶜ : Set (sphere (0 : E) 1)) ≃ₜ (ℝ ∙ (p : E))ᗮ :=
      (Homeomorph.setCongr hs.symm).trans
        ((stereographic hp1).toHomeomorphSourceTarget.trans
          ((Homeomorph.setCongr ht).trans (Homeomorph.Set.univ _)))
    exact e.contractibleSpace
  have hx₀ : x₀ ∈ ({p}ᶜ : Set (sphere (0 : E) 1)) := by simpa using hmiss 0
  let η' : Path (⟨x₀, hx₀⟩ : ({p}ᶜ : Set (sphere (0 : E) 1))) ⟨x₀, hx₀⟩ :=
    { toFun := fun t => ⟨η t, hmiss t⟩
      continuous_toFun := η.continuous.subtype_mk _
      source' := Subtype.ext η.source
      target' := Subtype.ext η.target }
  have hnull : η'.Homotopic (Path.refl _) := SimplyConnectedSpace.paths_homotopic _ _
  exact hhom.trans (hnull.map ⟨Subtype.val, continuous_subtype_val⟩)

end Novikov.SmoothCobordism.Slide
