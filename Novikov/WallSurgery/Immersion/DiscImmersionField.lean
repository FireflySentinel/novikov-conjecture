module

public import Novikov.WallSurgery.Immersion.DiscImmersionCharts

@[expose] public section

noncomputable section

open Set Function Metric Topology Novikov.WallSurgery.Smale
open Novikov.SmoothCobordism
open scoped Manifold ContDiff

namespace Novikov.WallSurgery

variable {q p n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]

local notation "𝔽" => EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin p)

variable [IsManifold (closedModel n) ∞ M]

theorem exists_fieldStep_of_faceChart [T2Space M] {U : Set 𝔽} (hU : IsOpen U)
    {F : FrameFieldOn n (M := M) U} {Ac : Set 𝔽} (hAco : IsOpen Ac) (hAcU : Ac ⊆ U)
    (hhF : Holonomic F Ac) {s c : ℝ} {m : ℕ} {σ : GridFace q} {hin : σ.dim < n}
    (Θ : FaceChart s c m σ p n hin.le)
    (hnearA : ∀ x, x ∈ Θ.toFun '' roundRim σ.dim n ∨ (x.2 = 0 ∧ x.1 ∈ σ.set s ∧
      x ∉ Θ.toFun '' roundCore σ.dim n) → x ∈ Ac)
    (P : Parametrisation n M) (hσU : ∀ y ∈ σ.set s, ((y, 0) : 𝔽) ∈ U)
    (hcP : ∀ y ∈ σ.set s, fieldBase F (y, 0) ∈ range P.toFun) {E₀ : Set 𝔽} (hE₀c : IsClosed E₀)
    (hE : ∀ y ∈ σ.inner s, ((y, 0) : 𝔽) ∉ E₀) :
    ∃ (F' : FrameFieldOn n (M := M) U) (Ac' K : Set 𝔽), IsOpen Ac' ∧ Ac' ⊆ U ∧
      Holonomic F' Ac' ∧ IsCompact K ∧ Disjoint K E₀ ∧ Nonempty (FieldDeformation F F' K) ∧
      (∀ y, ((y, 0) : 𝔽) ∈ Ac → ((y, 0) : 𝔽) ∈ E₀ → ((y, 0) : 𝔽) ∈ Ac') ∧
      (∀ y ∈ σ.set s, ((y, 0) : 𝔽) ∈ Ac') ∧
      (∀ y, ((y, 0) : 𝔽) ∈ E₀ → fieldBase F' (y, 0) = fieldBase F (y, 0)) ∧
      ∀ x ∈ U, fieldBase F' x = fieldBase F x ∨ fieldBase F' x ∈ range P.toFun := by
  classical
  have hdis : Disjoint E₀ (Θ.toFun '' roundCore σ.dim n) := by
    refine Set.disjoint_left.2 fun x hxE hxc => ?_
    obtain ⟨h0, hxi⟩ := Θ.core x hxc
    have e : x = (x.1, 0) := Prod.ext rfl h0
    exact hE x.1 hxi (e ▸ hxE)
  have hcU : Θ.toFun '' roundCore σ.dim n ⊆ U := by
    intro x hx
    obtain ⟨h1, h2⟩ := Θ.core x hx
    have e : x = (x.1, 0) := Prod.ext rfl h1
    exact e ▸ hσU _ (σ.inner_subset h2)
  have hcP' : ∀ x ∈ Θ.toFun '' roundCore σ.dim n, fieldBase F x ∈ range P.toFun := by
    intro x hx
    obtain ⟨h1, h2⟩ := Θ.core x hx
    have e : x = (x.1, 0) := Prod.ext rfl h1
    rw [e]
    exact hcP _ (σ.inner_subset h2)
  obtain ⟨step⟩ := nonempty_cellStep (i := σ.dim) hU hAco hAcU hhF Θ.contDiff Θ.contDiff_inv
    Θ.left_inv Θ.right_inv hin P hcU hcP' (fun x hx => hnearA x (Or.inl hx)) hE₀c hdis
  have hres : ∀ x v, x ∉ step.support → step.result.toFun (x, v) = F.toFun (x, v) := by
    intro x v hx
    rw [← step.deformation.one]
    exact step.deformation.outside 1 x v hx
  have hhol' : Holonomic step.result ((Ac \ step.support) ∪ step.rim ∪ (step.near ∩ U)) := by
    refine holonomic_of_local fun x hx => ?_
    rcases hx with (hx | hx) | hx
    · refine ⟨fieldBase F, Ac \ step.support,
        hAco.sdiff step.isCompact_support.isClosed, hx,
        ⟨hhF.isImmersionOn.contMDiffOn.mono sdiff_subset,
          fun y hy => hhF.isImmersionOn.injective_mfderiv y hy.1⟩, ?_⟩
      rintro ⟨y, v⟩ ⟨hy, -⟩
      rw [hres y v hy.2]
      exact hhF.eqOn ⟨hy.1, mem_univ _⟩
    · refine ⟨fieldBase F, step.rim, step.isOpen_rim, hx,
        ⟨hhF.isImmersionOn.contMDiffOn.mono step.rim_subset,
          fun y hy => hhF.isImmersionOn.injective_mfderiv y (step.rim_subset hy)⟩, ?_⟩
      rintro ⟨y, v⟩ ⟨hy, -⟩
      rw [step.unchanged_rim y hy v]
      exact hhF.eqOn ⟨step.rim_subset hy, mem_univ _⟩
    · exact ⟨fieldBase step.result, step.near, step.isOpen_near, hx.1,
        step.holonomic_near.isImmersionOn, step.holonomic_near.eqOn⟩
  have hkeep : ∀ y : 𝔼 q, ((y, 0) : 𝔽) ∈ E₀ → ((y, 0) : 𝔽) ∉ step.support := fun y hy h =>
    step.disjoint_support.le_bot ⟨h, hy⟩
  refine ⟨step.result, (Ac \ step.support) ∪ step.rim ∪ (step.near ∩ U), step.support,
    ((hAco.sdiff step.isCompact_support.isClosed).union step.isOpen_rim).union
      (step.isOpen_near.inter hU),
    union_subset (union_subset (sdiff_subset.trans hAcU) (step.rim_subset.trans hAcU))
      inter_subset_right, hhol', step.isCompact_support, step.disjoint_support,
    ⟨step.deformation⟩, fun y h1 h2 => Or.inl (Or.inl ⟨h1, hkeep y h2⟩), fun y hyσ => ?_,
    fun y h => congrArg Bundle.TotalSpace.proj (hres _ 0 (hkeep y h)), step.base_mem⟩
  obtain ⟨u, hu, -, hc⟩ := Θ.onPlane y hyσ
  by_cases hin' : coordinateInclusion σ.dim n u ∈ roundCore σ.dim n
  · have h1 : ((y, 0) : 𝔽) ∈ Θ.toFun '' roundCore σ.dim n := ⟨_, hin', hu⟩
    exact Or.inr ⟨step.core_near h1, hcU h1⟩
  have hu1 := hc.resolve_right hin'
  by_cases hk : ((y, 0) : 𝔽) ∈ step.support
  · refine Or.inl (Or.inr ?_)
    rw [← hu] at hk ⊢
    refine step.outer _ ?_ hk
    rw [prCoords_coordinateInclusion]
    exact hu1.le
  · refine Or.inl (Or.inl ⟨hnearA _ (Or.inr ⟨rfl, hyσ, ?_⟩), hk⟩)
    rintro ⟨w, hw, hwe⟩
    rw [← hu] at hwe
    exact hin' (Θ.left_inv.injective hwe ▸ hw)

end Novikov.WallSurgery
