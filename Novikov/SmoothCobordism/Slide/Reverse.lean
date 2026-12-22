module

public import Novikov.SmoothCobordism.Morse
public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
public import Mathlib.Geometry.Manifold.Instances.Icc

@[expose] public section

noncomputable section

open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Novikov.SmoothCobordism

universe u

theorem isImmersionAtOfComplement_comp_diffeomorph {E E' H G : Type*} {F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H] [TopologicalSpace G]
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' G} {M M' N : Type*}
    [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace M'] [ChartedSpace H M']
    [TopologicalSpace N] [ChartedSpace G N] [IsManifold I ∞ M] [IsManifold I ∞ M']
    [IsManifold J ∞ N] {f : M → N} (Φ : M' ≃ₘ⟮I, I⟯ M) {x : M'}
    (hF : Manifold.IsImmersionAtOfComplement F I J ∞ f (Φ x)) :
    Manifold.IsImmersionAtOfComplement F I J ∞ (f ∘ Φ) x := by
  have hc : ContinuousAt (f ∘ Φ) x := hF.continuousAt.comp Φ.continuous.continuousAt
  refine Manifold.IsImmersionAtOfComplement.mk_of_continuousAt hc hF.equiv
    (Φ.toHomeomorph.transOpenPartialHomeomorph hF.domChart) hF.codChart
    (by simpa using hF.mem_domChart_source) hF.mem_codChart_source ?_ hF.codChart_mem_maximalAtlas
    ?_
  · apply OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn
    · exact (contMDiffOn_of_mem_maximalAtlas hF.domChart_mem_maximalAtlas).comp
        Φ.contMDiff.contMDiffOn fun y hy => by simpa using hy
    · exact Φ.symm.contMDiff.comp_contMDiffOn
        (contMDiffOn_symm_of_mem_maximalAtlas hF.domChart_mem_maximalAtlas)
  · intro y hy
    simpa using hF.writtenInCharts (by simpa using hy)

theorem isSmoothEmbedding_comp_diffeomorph {E E' H G : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H]
    [TopologicalSpace G] {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' G}
    {M M' N : Type*} [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace M']
    [ChartedSpace H M'] [TopologicalSpace N] [ChartedSpace G N] [IsManifold I ∞ M]
    [IsManifold I ∞ M'] [IsManifold J ∞ N] {f : M → N} (Φ : M' ≃ₘ⟮I, I⟯ M)
    (h : Manifold.IsSmoothEmbedding I J ∞ f) : Manifold.IsSmoothEmbedding I J ∞ (f ∘ Φ) := by
  refine ⟨?_, h.isEmbedding.comp Φ.toHomeomorph.isEmbedding⟩
  have hF : Manifold.IsImmersionOfComplement h.isImmersion.complement I J ∞ (f ∘ Φ) := fun x =>
    isImmersionAtOfComplement_comp_diffeomorph Φ
      (h.isImmersion.isImmersionOfComplement_complement (Φ x))
  exact hF.isImmersion

theorem isSmoothEmbedding_diffeomorph_comp {E E' H G : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H]
    [TopologicalSpace G] {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' G}
    {M N N' : Type*} [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N]
    [ChartedSpace G N] [TopologicalSpace N'] [ChartedSpace G N'] [IsManifold I ∞ M]
    [IsManifold J ∞ N] [IsManifold J ∞ N'] {f : M → N} (Φ : N ≃ₘ⟮J, J⟯ N')
    (h : Manifold.IsSmoothEmbedding I J ∞ f) : Manifold.IsSmoothEmbedding I J ∞ (Φ ∘ f) :=
  ⟨h.isImmersion.comp_diffeomorph Φ, Φ.toHomeomorph.isEmbedding.comp h.isEmbedding⟩

theorem contMDiff_unitInterval_symm : ContMDiff (𝓡∂ 1) (𝓡∂ 1) ∞ unitInterval.symm := by
  have h : unitInterval.symm = fun t : unitInterval =>
      projIcc (0 : ℝ) 1 zero_le_one (1 - (t : ℝ)) := by
    funext t
    exact (projIcc_of_mem zero_le_one (unitInterval.symm t).2).symm
  rw [h]
  exact (contMDiffOn_projIcc (x := (0 : ℝ)) (y := 1)).comp_contMDiff
    (contMDiff_const.sub contMDiff_subtypeVal_Icc) fun t => (unitInterval.symm t).2

namespace RelativeCobordism

variable {k : ℕ} {V V' : CompactManifold.{u} (manifoldModel (k + 1))}
  {B : CompactManifold.{u} (closedModel k)}

def reverseInterval : unitInterval ≃ₘ⟮𝓡∂ 1, 𝓡∂ 1⟯ unitInterval where
  toFun := unitInterval.symm
  invFun := unitInterval.symm
  left_inv := unitInterval.symm_symm
  right_inv := unitInterval.symm_symm
  contMDiff_toFun := contMDiff_unitInterval_symm
  contMDiff_invFun := contMDiff_unitInterval_symm

@[reducible] def reverse (c : RelativeCobordism V V' B) : RelativeCobordism V' V B where
  boundary₀ := c.boundary₁
  boundary₁ := c.boundary₀
  total := c.total
  lower := c.upper
  upper := c.lower
  side p := c.side (p.1, unitInterval.symm p.2)
  lower_isSmoothEmbedding := c.upper_isSmoothEmbedding
  upper_isSmoothEmbedding := c.lower_isSmoothEmbedding
  side_isSmoothEmbedding :=
    isSmoothEmbedding_comp_diffeomorph
      ((Diffeomorph.refl (closedModel k) B ∞).prodCongr reverseInterval) c.side_isSmoothEmbedding
  disjoint_lower_upper := c.disjoint_lower_upper.symm
  side_zero b := by rw [unitInterval.symm_zero]; exact c.side_one b
  side_one b := by rw [unitInterval.symm_one]; exact c.side_zero b
  eq_zero_of_side_mem_lower p hp :=
    unitInterval.symm_eq_one.mp (c.eq_one_of_side_mem_upper _ hp)
  eq_one_of_side_mem_upper p hp :=
    unitInterval.symm_eq_zero.mp (c.eq_zero_of_side_mem_lower _ hp)
  boundary_total := by
    have h : range (fun p : B × unitInterval => c.side (p.1, unitInterval.symm p.2)) =
        range c.side := by
      refine Set.ext fun y => ⟨?_, ?_⟩
      · rintro ⟨p, rfl⟩
        exact mem_range_self _
      · rintro ⟨p, rfl⟩
        exact ⟨(p.1, unitInterval.symm p.2), by simp⟩
    rw [h, c.boundary_total, union_right_comm, union_comm (range c.lower),
      union_right_comm, union_comm (range c.upper)]
  isCorner_side_zero b := by rw [unitInterval.symm_zero]; exact c.isCorner_side_one b
  isCorner_side_one b := by rw [unitInterval.symm_one]; exact c.isCorner_side_zero b

end RelativeCobordism

end Novikov.SmoothCobordism
