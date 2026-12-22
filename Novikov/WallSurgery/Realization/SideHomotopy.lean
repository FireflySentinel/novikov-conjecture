module

public import Novikov.WallSurgery.Realization.BoundaryFraming
public import Mathlib.Geometry.Manifold.PartitionOfUnity

@[expose] public section

noncomputable section

open Set Function Metric Filter Topology TopologicalSpace Module Bundle
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Realization

open Novikov.SmoothCobordism (CompactManifold closedModel cobordismModel IsCorner
  RelativeCobordism)
open Novikov.SmoothCobordism.MorseExistence
open Novikov.WallSurgery.Normal

universe u v

theorem mem_cone_iff {k : ℕ} {a w : Model k} (ha : a ∈ range (cobordismModel (k + 1))) :
    w ∈ posTangentConeAt (range (cobordismModel (k + 1))) a ↔
      ∀ i, coord k i a = 0 → 0 ≤ coord k i w := by
  refine ⟨fun h i hi => cone_coord_nonneg h i hi, fun h => ?_⟩
  have h₁ : ∀ᶠ t : NNReal in 𝓝[>] 0, ∀ i, 0 ≤ coord k i (a + (t : ℝ) • w) := by
    refine eventually_all.2 fun i => ?_
    have h₀ : 0 ≤ coord k i a := by
      have := ha
      rw [range_cobordismModel] at this
      exact this i
    rcases h₀.eq_or_lt with h' | h'
    · refine Eventually.of_forall fun t => ?_
      rw [map_add, map_smul, ← h', zero_add, smul_eq_mul]
      exact mul_nonneg t.2 (h i h'.symm)
    · have hc : Continuous fun t : NNReal => coord k i (a + (t : ℝ) • w) := by fun_prop
      have ht : ∀ᶠ t : NNReal in 𝓝 0, 0 < coord k i (a + (t : ℝ) • w) :=
        (hc.tendsto 0).eventually (lt_mem_nhds (by simpa using h'))
      exact (ht.filter_mono nhdsWithin_le_nhds).mono fun t ht => ht.le
  refine mem_tangentConeAt_of_add_smul_mem (𝕜 := NNReal) (l := 𝓝[>] (0 : NNReal)) (c := id)
    (tendsto_id'.mpr (nhdsGT_le_nhdsNE 0)) ?_
  filter_upwards [h₁] with t ht
  rw [range_cobordismModel]
  exact ht

theorem coord_mfderiv_eq_zero {k : ℕ} {E H M W : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [TopologicalSpace W]
    [ChartedSpace (ModelProd (ManifoldHalfSpace (k + 1)) (EuclideanHalfSpace 1)) W]
    {f : M → W} {x : M} (hf : MDifferentiableAt I (cobordismModel (k + 1)) f x)
    (hx : I.IsInteriorPoint x) (j : Fin 2)
    (hj : coord k j (extChartAt (cobordismModel (k + 1)) (f x) (f x)) = 0) (w : E) :
    coord k j (show Model k from mfderiv I (cobordismModel (k + 1)) f x w) = 0 := by
  set a := extChartAt I x x with ha
  set g := writtenInExtChartAt I (cobordismModel (k + 1)) x f with hg
  have hd : HasFDerivWithinAt g
      (show E →L[ℝ] Model k from mfderiv I (cobordismModel (k + 1)) f x) (range I) a :=
    hf.hasMFDerivAt.2
  have nb : range I ∈ 𝓝 a := by
    refine mem_interior_iff_mem_nhds.1 ?_
    exact interior_mono (extChartAt_target_subset_range x)
      (ModelWithCorners.isInteriorPoint_iff.1 hx)
  have hd' := (coord k j).hasFDerivAt.comp a (hd.hasFDerivAt nb)
  have z : coord k j (g a) = 0 := by
    change coord k j (extChartAt (cobordismModel (k + 1)) (f x)
      (f ((extChartAt I x).symm (extChartAt I x x)))) = 0
    rw [extChartAt_to_inv]
    exact hj
  have min : IsLocalMin (coord k j ∘ g) a := Eventually.of_forall fun p => by
    change coord k j (g a) ≤ coord k j (g p)
    rw [z]
    have m : g p ∈ range (cobordismModel (k + 1)) := by
      change extChartAt (cobordismModel (k + 1)) (f x) _ ∈ _
      rw [extChartAt_coe]
      exact mem_range_self _
    rw [range_cobordismModel] at m
    exact m j
  exact DFunLike.congr_fun (min.hasFDerivAt_eq_zero hd') w

theorem continuous_oneTangent :
    Continuous fun t : unitInterval =>
      (⟨t, (1 : TangentSpace (𝓡∂ 1) t)⟩ : TangentBundle (𝓡∂ 1) unitInterval) := by
  have : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  have h := (contMDiffOn_projIcc (x := (0 : ℝ)) (y := 1) (n := 1)).continuousOn_tangentMapWithin
    le_rfl (uniqueDiffOn_Icc one_pos).uniqueMDiffOn
  have c : Continuous fun t : unitInterval =>
      (tangentBundleModelSpaceHomeomorph 𝓘(ℝ)).symm ((t : ℝ), (1 : ℝ)) :=
    (tangentBundleModelSpaceHomeomorph 𝓘(ℝ)).symm.continuous.comp
      (continuous_subtype_val.prodMk continuous_const)
  refine (h.comp_continuous c fun t => t.2).congr fun t => ?_
  have e : projIcc (0 : ℝ) 1 zero_le_one (t : ℝ) = t := projIcc_val zero_le_one t
  refine TotalSpace.ext e (heq_of_eq ?_)
  change mfderivWithin 𝓘(ℝ) (𝓡∂ 1) (projIcc (0 : ℝ) 1 zero_le_one) (Icc 0 1) (t : ℝ) 1 = _
  refine (mfderivWithin_projIcc_one (x := (0 : ℝ)) (y := 1) t.2).trans ?_
  change (show EuclideanSpace ℝ (Fin 1) from
      (1 : TangentSpace (𝓡∂ 1) (projIcc (0 : ℝ) 1 zero_le_one (t : ℝ)))) =
    (1 : TangentSpace (𝓡∂ 1) t)
  rw [e]

theorem oneTangent_ne_zero (t : unitInterval) : (1 : TangentSpace (𝓡∂ 1) t) ≠ 0 := by
  have : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  intro h
  have k := mfderiv_subtypeVal_Icc_one (x := (0 : ℝ)) (y := 1) t
  rw [h, map_zero] at k
  exact zero_ne_one (α := ℝ) k

section Boundary

variable {k : ℕ} {Y : CompactManifold.{u} (manifoldModel (k + 1))}
  {B : CompactManifold.{u} (closedModel k)}
  (β : SmoothCobordism.BoundaryParametrization B Y) {col : B × unitInterval → Y}
  (col0 : ∀ b, col (b, 0) = β b)
  (hcol : ∀ p : B × unitInterval, (p.2 : ℝ) < 1 → IsLocalDiffeomorphAt
    ((closedModel k).prod (𝓡∂ 1)) (manifoldModel (k + 1)) ∞ col p)

include col0 hcol in
theorem mfderiv_col_zero (b : B) (z : Fin k → ℝ) :
    (show Fin (k + 1) → ℝ from mfderiv ((closedModel k).prod (𝓡∂ 1)) (manifoldModel (k + 1))
        col (b, 0) (show (Fin k → ℝ) × EuclideanSpace ℝ (Fin 1) from (z, 0))) =
      mfderiv (closedModel k) (manifoldModel (k + 1)) β.toFun b z := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have e : (fun b => col (b, 0)) = β.toFun := funext col0
  have h := mfderiv_prod_left (I := closedModel k) (I' := 𝓡∂ 1) (x₀ := b)
    (y₀ := (0 : unitInterval))
  have d : MDifferentiableAt ((closedModel k).prod (𝓡∂ 1)) (manifoldModel (k + 1)) col (b, 0) :=
    (hcol (b, 0) (by simp)).mdifferentiableAt hn
  have m : MDifferentiableAt (closedModel k) ((closedModel k).prod (𝓡∂ 1))
      (fun b : B => (b, (0 : unitInterval))) b := by
    exact mdifferentiableAt_id.prodMk mdifferentiableAt_const
  have c := mfderiv_comp b d m
  change mfderiv (closedModel k) (manifoldModel (k + 1)) (fun b => col (b, 0)) b = _ at c
  rw [e, h] at c
  exact (DFunLike.congr_fun c z).symm

include col0 hcol in
theorem exists_boundary_coordinate (b : B) :
    ∃ l : (Fin (k + 1) → ℝ) →L[ℝ] ℝ, (∀ u, l u = u 0) ∧
      (∀ z : Fin k → ℝ, l (mfderiv (closedModel k) (manifoldModel (k + 1)) β.toFun b z) = 0) ∧
      (∀ u, l u = 0 → ∃ z : Fin k → ℝ,
        mfderiv (closedModel k) (manifoldModel (k + 1)) β.toFun b z = u) ∧
      0 < l (mfderiv ((closedModel k).prod (𝓡∂ 1)) (manifoldModel (k + 1)) col (b, 0)
        (show (Fin k → ℝ) × EuclideanSpace ℝ (Fin 1) from (0, unitUp))) := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  set l : (Fin (k + 1) → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 0 with hl
  have mem : ∀ b, β b ∈ (manifoldModel (k + 1)).boundary Y := fun b => by
    rw [← β.range_eq]
    exact mem_range_self _
  set χ := chartAt (ManifoldHalfSpace (k + 1)) (β b) with hχ
  have χm : χ ∈ IsManifold.maximalAtlas (manifoldModel (k + 1)) ∞ Y :=
    IsManifold.chart_mem_maximalAtlas _
  have dβ : MDifferentiableAt (closedModel k) (manifoldModel (k + 1)) β.toFun b :=
    (show ContMDiff (closedModel k) (manifoldModel (k + 1)) ∞ β.toFun from
      β.isSmoothEmbedding.contMDiff).mdifferentiableAt hn
  set D : (Fin k → ℝ) →L[ℝ] (Fin (k + 1) → ℝ) :=
    mfderiv (closedModel k) (manifoldModel (k + 1)) β.toFun b with hD
  have Di : Injective D :=
    (β.isSmoothEmbedding.isImmersion.isImmersionAt b).mfderiv_injective hn
  have lD : ∀ z, l (D z) = 0 := by
    set a := extChartAt (closedModel k) b b with ha
    set g := writtenInExtChartAt (closedModel k) (manifoldModel (k + 1)) b β.toFun with hg
    have hd : HasFDerivWithinAt g D (range (closedModel k)) a := dβ.hasMFDerivAt.2
    have nb : range (closedModel k) ∈ 𝓝 a := by
      rw [show range (closedModel k) = univ from ModelWithCorners.range_eq_univ _]
      exact univ_mem
    have hd' := l.hasFDerivAt.comp a (hd.hasFDerivAt nb)
    have zero : ∀ᶠ p in 𝓝 a, (l ∘ g) p = 0 := by
      have cs : ContinuousAt (extChartAt (closedModel k) b).symm a := continuousAt_extChartAt_symm b
      have e0 : (extChartAt (closedModel k) b).symm a = b := extChartAt_to_inv b
      have ev : ∀ᶠ p in 𝓝 a, β.toFun ((extChartAt (closedModel k) b).symm p) ∈ χ.source := by
        refine (show ContinuousAt (fun p => β.toFun ((extChartAt (closedModel k) b).symm p)) a
          from ?_).preimage_mem_nhds (χ.open_source.mem_nhds ?_)
        · refine ContinuousAt.comp ?_ cs
          rw [e0]
          exact dβ.continuousAt
        · rw [e0]
          exact mem_chart_source _ _
      filter_upwards [ev] with p hp
      exact (mem_boundary_iff_extend_zero χm hp).1 (mem _)
    have z' : HasFDerivAt (l ∘ g) (0 : (Fin k → ℝ) →L[ℝ] ℝ) a :=
      (hasFDerivAt_const (0 : ℝ) a).congr_of_eventuallyEq zero
    exact fun z => DFunLike.congr_fun (hd'.unique z') z
  have ker : ∀ u, l u = 0 → ∃ z, D z = u := by
    set L : (Fin k → ℝ) →ₗ[ℝ] LinearMap.ker l.toLinearMap :=
      D.toLinearMap.codRestrict _ fun z => LinearMap.mem_ker.2 (lD z)
    have Li : Injective L := fun x y h => Di (congrArg Subtype.val h)
    have lsur : Surjective l.toLinearMap := fun r => ⟨fun _ => r, rfl⟩
    have dim : finrank ℝ (LinearMap.ker l.toLinearMap) = k := by
      have := l.toLinearMap.finrank_range_add_finrank_ker
      rw [LinearMap.range_eq_top.mpr lsur, finrank_top, finrank_self, finrank_fin_fun] at this
      omega
    have Ls : Surjective L :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (by rw [finrank_fin_fun, dim])).1 Li
    intro u hu
    obtain ⟨z, hz⟩ := Ls ⟨u, LinearMap.mem_ker.2 hu⟩
    exact ⟨z, congrArg Subtype.val hz⟩
  refine ⟨l, fun u => rfl, lD, ker, ?_⟩
  set T : ((Fin k → ℝ) × EuclideanSpace ℝ (Fin 1)) →L[ℝ] (Fin (k + 1) → ℝ) :=
    mfderiv ((closedModel k).prod (𝓡∂ 1)) (manifoldModel (k + 1)) col (b, 0) with hT
  have nz : l (T (0, unitUp)) ≠ 0 := by
    intro h
    have hs : Surjective T := by
      have h1 := ((hcol (b, 0) (by simp)).mfderivToContinuousLinearEquiv hn).surjective
      exact h1
    obtain ⟨⟨z, r⟩, hz⟩ := hs (fun _ => 1)
    have e : (z, r) = (z, (0 : EuclideanSpace ℝ (Fin 1))) + r 0 • (0, unitUp) := by
      refine Prod.ext ?_ ?_
      · change z = z + r 0 • (0 : Fin k → ℝ)
        rw [smul_zero, add_zero]
      · change r = 0 + r 0 • unitUp
        rw [zero_add]
        exact eq_smul_unitUp r
    have v : l (T (z, r)) = 1 := by
      rw [hz]
      rfl
    have z0 : l (T (z, 0)) = 0 := by
      have := mfderiv_col_zero β col0 hcol b z
      change T (z, 0) = D z at this
      rw [this]
      exact lD z
    rw [e, map_add, map_smul, map_add, map_smul, h, z0, smul_zero, add_zero] at v
    exact zero_ne_one v
  refine lt_of_le_of_ne ?_ (Ne.symm nz)
  have : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  set P : ℝ → unitInterval := projIcc (0 : ℝ) 1 zero_le_one with hP
  have P0 : P 0 = 0 := projIcc_left zero_le_one
  set γ : ℝ → Y := fun r => col (b, P r) with hγ
  have γ0 : γ 0 = β b := by
    rw [hγ]
    change col (b, P 0) = β b
    rw [P0, col0]
  have dP : MDifferentiableWithinAt 𝓘(ℝ) (𝓡∂ 1) P (Icc 0 1) 0 :=
    (contMDiffOn_projIcc (x := (0 : ℝ)) (y := 1) (n := 1) 0
      (left_mem_Icc.2 zero_le_one)).mdifferentiableWithinAt one_ne_zero
  have d : MDifferentiableAt ((closedModel k).prod (𝓡∂ 1)) (manifoldModel (k + 1)) col (b, P 0) := by
    rw [P0]
    exact (hcol (b, 0) (by simp)).mdifferentiableAt hn
  have u : UniqueMDiffWithinAt 𝓘(ℝ) (Icc (0 : ℝ) 1) 0 :=
    uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.mpr
      (uniqueDiffOn_Icc one_pos 0 (left_mem_Icc.2 zero_le_one))
  have dχ : MDifferentiableAt (manifoldModel (k + 1)) 𝓘(ℝ, Fin (k + 1) → ℝ)
      (extChartAt (manifoldModel (k + 1)) (β b)) (col (b, P 0)) := by
    rw [P0, col0]
    exact mdifferentiableAt_extChartAt (mem_chart_source _ _)
  have m : MDifferentiableWithinAt 𝓘(ℝ) ((closedModel k).prod (𝓡∂ 1))
      (fun r => (b, P r)) (Icc 0 1) 0 := mdifferentiableWithinAt_const.prodMk dP
  have h1 := (d.hasMFDerivAt.comp_hasMFDerivWithinAt 0 m.hasMFDerivWithinAt)
  have h2 := dχ.hasMFDerivAt.comp_hasMFDerivWithinAt 0 h1
  have h3 := h2.hasFDerivWithinAt
  have min : IsLocalMinOn (fun r => l (extChartAt (manifoldModel (k + 1)) (β b) (γ r)))
      (Icc 0 1) 0 := by
    refine Eventually.of_forall fun r => ?_
    have z : l (extChartAt (manifoldModel (k + 1)) (β b) (γ 0)) = 0 := by
      rw [γ0]
      exact (mem_boundary_iff_extend_zero χm (mem_chart_source _ _)).1 (mem b)
    change l (extChartAt (manifoldModel (k + 1)) (β b) (γ 0)) ≤
      l (extChartAt (manifoldModel (k + 1)) (β b) (γ r))
    rw [z]
    have m : extChartAt (manifoldModel (k + 1)) (β b) (γ r) ∈ range (manifoldModel (k + 1)) := by
      rw [extChartAt_coe]
      exact mem_range_self _
    rw [range_manifoldModel] at m
    exact m
  have one : (1 : ℝ) ∈ posTangentConeAt (Icc (0 : ℝ) 1) 0 := by
    refine mem_posTangentConeAt_of_segment_subset ?_
    rw [zero_add, segment_eq_Icc zero_le_one]
  have nn := min.hasFDerivWithinAt_nonneg (l.hasFDerivAt.comp_hasFDerivWithinAt 0 h3) one
  have vP : (show EuclideanSpace ℝ (Fin 1) from
      mfderivWithin 𝓘(ℝ) (𝓡∂ 1) P (Icc 0 1) 0 (1 : ℝ)) = unitUp := by
    have h := Novikov.SmoothCobordism.UnitField.mfderivWithin_projIcc_one (0 : unitInterval) unitUp
      (by
        refine (dtau_apply_of_lt 0 (by simp) unitUp).trans ?_
        exact unitUp_apply)
    exact h
  have vprod : (show (Fin k → ℝ) × EuclideanSpace ℝ (Fin 1) from
      mfderivWithin 𝓘(ℝ) ((closedModel k).prod (𝓡∂ 1)) (fun r => (b, P r)) (Icc 0 1) 0
        (1 : ℝ)) = (0, unitUp) := by
    have h := (hasMFDerivWithinAt_const (I := 𝓘(ℝ)) (I' := closedModel k) b (Icc (0 : ℝ) 1)
      (0 : ℝ)).prodMk dP.hasMFDerivWithinAt
    rw [h.mfderivWithin u]
    exact Prod.ext rfl vP
  have key : (l.comp ((show (Fin (k + 1) → ℝ) →L[ℝ] (Fin (k + 1) → ℝ) from
      mfderiv (manifoldModel (k + 1)) 𝓘(ℝ, Fin (k + 1) → ℝ)
        (extChartAt (manifoldModel (k + 1)) (β b)) (col (b, P 0))).comp
      ((show ((Fin k → ℝ) × EuclideanSpace ℝ (Fin 1)) →L[ℝ] (Fin (k + 1) → ℝ) from
        mfderiv ((closedModel k).prod (𝓡∂ 1)) (manifoldModel (k + 1)) col (b, P 0)).comp
        (show ℝ →L[ℝ] ((Fin k → ℝ) × EuclideanSpace ℝ (Fin 1)) from
          mfderivWithin 𝓘(ℝ) ((closedModel k).prod (𝓡∂ 1)) (fun r => (b, P r)) (Icc 0 1)
            0)))) (1 : ℝ) = l (T (0, unitUp)) := by
    have idχ : ∀ q, q = β b → ∀ w : Fin (k + 1) → ℝ,
        (show Fin (k + 1) → ℝ from mfderiv (manifoldModel (k + 1)) 𝓘(ℝ, Fin (k + 1) → ℝ)
          (extChartAt (manifoldModel (k + 1)) (β b)) q w) = w := by
      rintro q rfl w
      rw [mfderiv_extChartAt_self]
      rfl
    have base : col (b, P 0) = β b := by rw [P0, col0]
    change l _ = l _
    refine congrArg l ?_
    refine (idχ _ base _).trans ?_
    have : ∀ q, q = (0 : unitInterval) → (show Fin (k + 1) → ℝ from
        mfderiv ((closedModel k).prod (𝓡∂ 1)) (manifoldModel (k + 1)) col (b, q)
          (show (Fin k → ℝ) × EuclideanSpace ℝ (Fin 1) from (0, unitUp))) = T (0, unitUp) := by
      rintro q rfl
      rfl
    refine Eq.trans ?_ (this _ P0)
    exact congrArg _ vprod
  exact nn.trans_eq key

end Boundary

section Side

variable {k : ℕ} {Y U : CompactManifold.{u} (manifoldModel (k + 1))}
  {B : CompactManifold.{u} (closedModel k)} (c : RelativeCobordism Y U B)

theorem mfderiv_side_injective (p : B × unitInterval) :
    Injective (mfderiv ((closedModel k).prod (𝓡∂ 1)) (cobordismModel (k + 1)) c.side p) :=
  (c.side_isSmoothEmbedding.isImmersion.isImmersionAt p).mfderiv_injective (by simp)

theorem convex_transverse_interior (b : B) (t : unitInterval) (ht₀ : 0 < (t : ℝ))
    (ht₁ : (t : ℝ) < 1) :
    Convex ℝ {w : Model k | w ∈ posTangentConeAt (range (cobordismModel (k + 1)))
        (extChartAt (cobordismModel (k + 1)) (c.side (b, t)) (c.side (b, t))) ∧
      w ∉ range fun z : (Fin k → ℝ) × EuclideanSpace ℝ (Fin 1) => (show Model k from
        mfderiv ((closedModel k).prod (𝓡∂ 1)) (cobordismModel (k + 1)) c.side (b, t) z)} := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  set p := c.side (b, t) with hp
  set a := extChartAt (cobordismModel (k + 1)) p p with ha
  have ar : a ∈ range (cobordismModel (k + 1)) := by
    rw [ha, extChartAt_coe]
    exact mem_range_self _
  set D : ((Fin k → ℝ) × EuclideanSpace ℝ (Fin 1)) →L[ℝ] Model k :=
    mfderiv ((closedModel k).prod (𝓡∂ 1)) (cobordismModel (k + 1)) c.side (b, t) with hD
  have pint : ((closedModel k).prod (𝓡∂ 1)).IsInteriorPoint (b, t) := by
    have h : (𝓡∂ 1).IsInteriorPoint t := by
      rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint]
      intro h
      have h' : t ∈ (𝓡∂ 1).boundary unitInterval := h
      rw [boundary_Icc] at h'
      rcases h' with h' | h'
      · have e : t = 0 := h'
        rw [e] at ht₀
        exact lt_irrefl _ ht₀
      · have e : t = 1 := h'
        rw [e] at ht₁
        exact lt_irrefl _ ht₁
    have hb : (closedModel k).IsInteriorPoint b := BoundarylessManifold.isInteriorPoint
    have : (b, t) ∈ ((closedModel k).prod (𝓡∂ 1)).interior (B × unitInterval) := by
      rw [ModelWithCorners.interior_prod]
      exact ⟨hb, h⟩
    exact this
  have pbd : p ∈ (cobordismModel (k + 1)).boundary c.total := by
    rw [c.boundary_total]
    exact Or.inl (Or.inr (mem_range_self _))
  obtain ⟨j, hj⟩ : ∃ j, coord k j a = 0 :=
    (mem_boundary_iff (IsManifold.chart_mem_maximalAtlas p) (mem_chart_source _ p)).1 pbd
  have zero : ∀ z, coord k j (D z) = 0 := fun z =>
    coord_mfderiv_eq_zero ((show ContMDiff ((closedModel k).prod (𝓡∂ 1))
      (cobordismModel (k + 1)) ∞ c.side from
        c.side_isSmoothEmbedding.isImmersion.contMDiff).mdifferentiableAt hn) pint j hj z
  have ker : ∀ w, coord k j w = 0 → ∃ z, D z = w := by
    set L : ((Fin k → ℝ) × EuclideanSpace ℝ (Fin 1)) →ₗ[ℝ] LinearMap.ker (coord k j).toLinearMap :=
      D.toLinearMap.codRestrict _ fun z => LinearMap.mem_ker.2 (zero z)
    have Li : Injective L := fun x y h => mfderiv_side_injective c (b, t) (congrArg Subtype.val h)
    have lsur : Surjective (coord k j).toLinearMap := fun r => ⟨r • axis k j, by
      simp [coord_axis]⟩
    have dim : finrank ℝ (LinearMap.ker (coord k j).toLinearMap) = k + 1 := by
      have := (coord k j).toLinearMap.finrank_range_add_finrank_ker
      rw [LinearMap.range_eq_top.mpr lsur, finrank_top, finrank_self, finrank_model] at this
      omega
    have Ls : Surjective L :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (by rw [dim, finrank_prod, finrank_fin_fun, finrank_euclideanSpace_fin])).1 Li
    intro w hw
    obtain ⟨z, hz⟩ := Ls ⟨w, LinearMap.mem_ker.2 hw⟩
    exact ⟨z, congrArg Subtype.val hz⟩
  have pos : ∀ w, w ∈ posTangentConeAt (range (cobordismModel (k + 1))) a →
      (w ∉ range fun z => D z) → 0 < coord k j w := fun w hw hr =>
    lt_of_le_of_ne (cone_coord_nonneg hw j hj) fun e => hr (ker w e.symm)
  intro v hv w hw r s hr hs hrs
  refine ⟨?_, fun ⟨z, hz⟩ => ?_⟩
  · rw [mem_cone_iff ar]
    intro i hi
    rw [map_add, map_smul, map_smul]
    exact add_nonneg (mul_nonneg hr (cone_coord_nonneg hv.1 i hi))
      (mul_nonneg hs (cone_coord_nonneg hw.1 i hi))
  · have e : coord k j (r • v + s • w) = 0 := by
      rw [← hz]
      exact zero z
    rw [map_add, map_smul, map_smul] at e
    have pv := pos v hv.1 hv.2
    have pw := pos w hw.1 hw.2
    have : 0 < r * coord k j v + s * coord k j w := by
      rcases hr.eq_or_lt with h | h
      · have s1 : s = 1 := by linarith
        rw [← h, s1, zero_mul, zero_add, one_mul]
        exact pw
      · exact add_pos_of_pos_of_nonneg (mul_pos h pv) (mul_nonneg hs pw.le)
    exact absurd e this.ne'

structure EndData (col : B × unitInterval → Y) where
  κ : Y × unitInterval → c.total
  δ : ℝ
  δ_pos : 0 < δ
  δ_le : δ ≤ 1 / 2
  col_zero : ∀ b, col (b, 0) = c.boundary₀ b
  col_local : ∀ p : B × unitInterval, (p.2 : ℝ) < 1 → IsLocalDiffeomorphAt
    ((closedModel k).prod (𝓡∂ 1)) (manifoldModel (k + 1)) ∞ col p
  κ_zero : ∀ v, κ (v, 0) = c.lower v
  κ_side : ∀ b (t s : unitInterval), (s : ℝ) = δ * t → κ (c.boundary₀ b, t) = c.side (b, s)
  κ_local : ∀ p : Y × unitInterval, (p.2 : ℝ) < 1 → IsLocalDiffeomorphAt
    (cobordismModel (k + 1)) (cobordismModel (k + 1)) ∞ κ p

theorem nonempty_endData {col : B × unitInterval → Y} (col0 : ∀ b, col (b, 0) = c.boundary₀ b)
    (hcol : ∀ p : B × unitInterval, (p.2 : ℝ) < 1 → IsLocalDiffeomorphAt
      ((closedModel k).prod (𝓡∂ 1)) (manifoldModel (k + 1)) ∞ col p) :
    Nonempty (EndData c col) := by
  obtain ⟨κ, δ, d0, d1, -, -, κz, κs, κl, -, -⟩ := exists_endCollar c
  exact ⟨⟨κ, δ, d0, d1, col0, hcol, κz, κs, κl⟩⟩

variable {c} {col : B × unitInterval → Y} (e : EndData c col)

def EndData.frame (b : B) : ((Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) →L[ℝ] Model k :=
  mfderiv (cobordismModel (k + 1)) (cobordismModel (k + 1)) e.κ (c.boundary₀ b, 0)

theorem EndData.frame_bijective (b : B) : Bijective (e.frame b) :=
  ((e.κ_local (c.boundary₀ b, 0) (by simp)).mfderivToContinuousLinearEquiv (by simp)).bijective

theorem EndData.side_eq (b : B) (z : Fin k → ℝ) (r : ℝ) :
    (show Model k from mfderiv ((closedModel k).prod (𝓡∂ 1)) (cobordismModel (k + 1)) c.side (b, 0)
        (show (Fin k → ℝ) × EuclideanSpace ℝ (Fin 1) from (z, (e.δ * r) • unitUp))) =
      e.frame b (mfderiv (closedModel k) (manifoldModel (k + 1)) c.boundary₀.toFun b z,
        r • unitUp) := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have d1 : e.δ ≤ 1 := e.δ_le.trans (by norm_num)
  set σ := shrinkInterval e.δ with hσ
  have σv : ∀ t : unitInterval, (σ t : ℝ) = e.δ * t := coe_shrinkInterval e.δ_pos.le d1
  have σ0 : σ 0 = 0 := Subtype.ext (by rw [σv, Set.Icc.coe_zero, mul_zero])
  have eq : e.κ ∘ Prod.map c.boundary₀.toFun (id : unitInterval → unitInterval) =
      c.side ∘ Prod.map (id : B → B) σ :=
    funext fun p => e.κ_side p.1 p.2 (σ p.2) (σv p.2)
  have dβ : MDifferentiableAt (closedModel k) (manifoldModel (k + 1)) c.boundary₀.toFun b :=
    (show ContMDiff (closedModel k) (manifoldModel (k + 1)) ∞ c.boundary₀.toFun from
      c.boundary₀.isSmoothEmbedding.contMDiff).mdifferentiableAt hn
  have dσ : MDifferentiableAt (𝓡∂ 1) (𝓡∂ 1) σ 0 :=
    (isLocalDiffeomorphAt_shrinkInterval e.δ_pos d1 0 (by simp)).mdifferentiableAt hn
  have P := HasMFDerivAt.prodMap (p := (b, (0 : unitInterval))) dβ.hasMFDerivAt
    (mdifferentiableAt_id (I := 𝓡∂ 1) (x := (0 : unitInterval))).hasMFDerivAt
  have Q := HasMFDerivAt.prodMap (p := (b, (0 : unitInterval)))
    (mdifferentiableAt_id (I := closedModel k) (x := b)).hasMFDerivAt dσ.hasMFDerivAt
  have dκ : MDifferentiableAt (cobordismModel (k + 1)) (cobordismModel (k + 1)) e.κ
      (c.boundary₀ b, 0) := (e.κ_local (c.boundary₀ b, 0) (by simp)).mdifferentiableAt hn
  have ds : MDifferentiableAt ((closedModel k).prod (𝓡∂ 1)) (cobordismModel (k + 1)) c.side
      (b, σ 0) := (show ContMDiff ((closedModel k).prod (𝓡∂ 1))
      (cobordismModel (k + 1)) ∞ c.side from
        c.side_isSmoothEmbedding.isImmersion.contMDiff).mdifferentiableAt hn
  have h₁ := dκ.hasMFDerivAt.comp (b, (0 : unitInterval)) P
  have h₂ := ds.hasMFDerivAt.comp (b, (0 : unitInterval)) Q
  rw [eq] at h₁
  have h := h₂.mfderiv.symm.trans h₁.mfderiv
  have v := DFunLike.congr_fun h (show (Fin k → ℝ) × EuclideanSpace ℝ (Fin 1) from (z, r • unitUp))
  have σd : (show EuclideanSpace ℝ (Fin 1) from mfderiv (𝓡∂ 1) (𝓡∂ 1) σ 0 (r • unitUp)) =
      (e.δ * r) • unitUp := by
    have dv := (contMDiff_subtypeVal_Icc (x := (0 : ℝ)) (y := 1) (n := 1)).mdifferentiable
      one_ne_zero
    have c₁ := (dv (σ 0)).hasMFDerivAt.comp (0 : unitInterval) dσ.hasMFDerivAt
    have c₂ := ((dv 0).hasMFDerivAt).const_smul e.δ
    have fe : (Subtype.val : unitInterval → ℝ) ∘ σ = e.δ • (Subtype.val : unitInterval → ℝ) :=
      funext σv
    rw [fe] at c₁
    have k₁ := DFunLike.congr_fun (c₁.mfderiv.symm.trans c₂.mfderiv) (r • unitUp)
    have s0 : (σ 0 : ℝ) < 1 := by rw [σ0]; simp
    have k₂ := dtau_apply_of_lt (σ 0) s0 (mfderiv (𝓡∂ 1) (𝓡∂ 1) σ 0 (r • unitUp))
    have k₃ := dtau_apply_of_lt 0 (by simp) (r • unitUp)
    have k₄ : (show EuclideanSpace ℝ (Fin 1) from mfderiv (𝓡∂ 1) (𝓡∂ 1) σ 0 (r • unitUp)) 0 =
        e.δ * r := by
      refine k₂.symm.trans (k₁.trans ?_)
      refine congrArg (e.δ * ·) (k₃.trans ?_)
      change r * unitUp 0 = r
      rw [unitUp_apply, mul_one]
    exact (eq_smul_unitUp _).trans (congrArg (· • unitUp) k₄)
  have base : (id b, σ 0) = (b, (0 : unitInterval)) := by rw [σ0]; rfl
  have bs : ∀ q : B × unitInterval, q = (b, 0) → ∀ w : (Fin k → ℝ) × EuclideanSpace ℝ (Fin 1),
      (show Model k from mfderiv ((closedModel k).prod (𝓡∂ 1)) (cobordismModel (k + 1)) c.side q w) =
        mfderiv ((closedModel k).prod (𝓡∂ 1)) (cobordismModel (k + 1)) c.side (b, 0) w := by
    rintro q rfl w
    rfl
  have lhs : (show (Fin k → ℝ) × EuclideanSpace ℝ (Fin 1) from
      ((mfderiv (closedModel k) (closedModel k) (id : B → B) b).prodMap
        (mfderiv (𝓡∂ 1) (𝓡∂ 1) σ 0)) (show (Fin k → ℝ) × EuclideanSpace ℝ (Fin 1) from
          (z, r • unitUp))) = (z, (e.δ * r) • unitUp) := by
    refine Prod.ext ?_ σd
    change mfderiv (closedModel k) (closedModel k) (id : B → B) b z = z
    rw [mfderiv_id]
    rfl
  have rhs : (show (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from
      ((mfderiv (closedModel k) (manifoldModel (k + 1)) c.boundary₀.toFun b).prodMap
        (mfderiv (𝓡∂ 1) (𝓡∂ 1) (id : unitInterval → unitInterval) 0))
          (show (Fin k → ℝ) × EuclideanSpace ℝ (Fin 1) from (z, r • unitUp))) =
      (mfderiv (closedModel k) (manifoldModel (k + 1)) c.boundary₀.toFun b z, r • unitUp) := by
    refine Prod.ext rfl ?_
    change mfderiv (𝓡∂ 1) (𝓡∂ 1) (id : unitInterval → unitInterval) 0 (r • unitUp) = r • unitUp
    rw [mfderiv_id]
    rfl
  have v' := ((congrArg (fun w : (Fin k → ℝ) × EuclideanSpace ℝ (Fin 1) => (show Model k from
    mfderiv ((closedModel k).prod (𝓡∂ 1)) (cobordismModel (k + 1)) c.side (id b, σ 0) w))
      lhs).symm.trans v).trans (congrArg (e.frame b) rhs)
  exact (bs _ base _).symm.trans v'

theorem EndData.side_zero_eq (b : B) (z : Fin k → ℝ) :
    (show Model k from mfderiv ((closedModel k).prod (𝓡∂ 1)) (cobordismModel (k + 1)) c.side (b, 0)
        (show (Fin k → ℝ) × EuclideanSpace ℝ (Fin 1) from (z, 0))) =
      e.frame b (mfderiv (closedModel k) (manifoldModel (k + 1)) c.boundary₀.toFun b z, 0) := by
  have h := e.side_eq b z 0
  rwa [mul_zero, zero_smul] at h

theorem EndData.lower_eq (b : B) (u : Fin (k + 1) → ℝ) :
    (show Model k from mfderiv (manifoldModel (k + 1)) (cobordismModel (k + 1)) c.lower
        (c.boundary₀ b) u) = e.frame b (u, 0) := by
  have h : MDifferentiableAt (cobordismModel (k + 1)) (cobordismModel (k + 1)) e.κ
      (c.boundary₀ b, 0) := (e.κ_local (c.boundary₀ b, 0) (by simp)).mdifferentiableAt (by simp)
  have eq : (fun q => e.κ (q, 0)) = c.lower := funext e.κ_zero
  have := mfderiv_face h u
  rwa [eq] at this

theorem EndData.cone_iff (b : B) (w : (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) :
    e.frame b w ∈ posTangentConeAt (range (cobordismModel (k + 1)))
        (extChartAt (cobordismModel (k + 1)) (e.κ (c.boundary₀ b, 0)) (e.κ (c.boundary₀ b, 0))) ↔
      0 ≤ w.1 0 ∧ 0 ≤ w.2 0 := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  set y : Y × unitInterval := (c.boundary₀ b, 0) with hy
  set a := extChartAt (cobordismModel (k + 1)) y y with ha
  have ar : a ∈ range (cobordismModel (k + 1)) := by
    rw [ha, extChartAt_coe]
    exact mem_range_self _
  have bd : c.boundary₀ b ∈ (manifoldModel (k + 1)).boundary Y := by
    rw [← c.boundary₀.range_eq]
    exact mem_range_self _
  have z₀ : coord k 0 a = 0 :=
    (mem_boundary_iff_extend_zero (IsManifold.chart_mem_maximalAtlas (c.boundary₀ b))
      (mem_chart_source _ _)).1 bd
  have z₁ : coord k 1 a = 0 := by
    have h : (0 : unitInterval) ∈ (𝓡∂ 1).boundary unitInterval := by
      rw [boundary_Icc]
      exact Or.inl rfl
    have h' : (𝓡∂ 1).IsBoundaryPoint (0 : unitInterval) := h
    rw [ModelWithCorners.isBoundaryPoint_iff, frontier_range_modelWithCornersEuclideanHalfSpace] at h'
    exact h'.symm
  have cy : w ∈ posTangentConeAt (range (cobordismModel (k + 1))) a ↔ 0 ≤ w.1 0 ∧ 0 ≤ w.2 0 := by
    rw [mem_cone_iff ar]
    constructor
    · intro h
      exact ⟨h 0 z₀, h 1 z₁⟩
    · rintro ⟨h0, h1⟩ i -
      fin_cases i
      · exact h0
      · exact h1
  have hl := e.κ_local y (by simp [hy])
  rw [← cy]
  constructor
  · intro h
    have g := hl.localInverse_isLocalDiffeomorphAt
    have m := cone_map (g.mdifferentiableAt hn) h
    have back : hl.localInverse (e.κ y) = y := hl.localInverse_left_inv hl.localInverse_mem_target
    have inv : (show Model k from mfderiv (cobordismModel (k + 1)) (cobordismModel (k + 1))
        hl.localInverse (e.κ y) (e.frame b w)) = w := by
      have comp : (fun q => hl.localInverse (e.κ q)) =ᶠ[𝓝 y] id := by
        have s : ∀ᶠ q in 𝓝 y, e.κ q ∈ hl.localInverse.source :=
          (hl.mdifferentiableAt hn).continuousAt.preimage_mem_nhds
            (hl.localInverse.open_source.mem_nhds hl.localInverse_mem_source)
        have t : ∀ᶠ q in 𝓝 y, hl.localInverse.symm (hl.localInverse (e.κ q)) = e.κ q := by
          filter_upwards [s] with q hq
          exact hl.localInverse.left_inv' hq
        have o := hl.localInverse.open_target.mem_nhds hl.localInverse_mem_target
        have o' : ∀ᶠ q in 𝓝 y, q ∈ hl.localInverse.target := o
        have i : InjOn e.κ hl.localInverse.target := fun p hp q hq h => by
          rw [← hl.localInverse_left_inv hp, ← hl.localInverse_left_inv hq, h]
        filter_upwards [s, o'] with q hq hq'
        exact hl.localInverse_left_inv hq'
      have c₁ := mfderiv_comp y (g.mdifferentiableAt hn) (hl.mdifferentiableAt hn)
      change mfderiv (cobordismModel (k + 1)) (cobordismModel (k + 1))
        (fun q => hl.localInverse (e.κ q)) y = _ at c₁
      rw [comp.mfderiv_eq, mfderiv_id] at c₁
      exact (DFunLike.congr_fun c₁ w).symm
    rw [back] at m
    exact Eq.subst (motive := fun z : Model k => z ∈ posTangentConeAt
      (range (cobordismModel (k + 1))) (extChartAt (cobordismModel (k + 1)) y y)) inv m
  · exact cone_map (hl.mdifferentiableAt hn)

include e in
theorem EndData.side_zero_base (b : B) : c.side (b, 0) = e.κ (c.boundary₀ b, 0) := by
  rw [e.κ_zero, c.side_zero]

theorem EndData.transverse_iff (b : B) (w : Model k) :
    w ∈ posTangentConeAt (range (cobordismModel (k + 1)))
        (extChartAt (cobordismModel (k + 1)) (c.side (b, 0)) (c.side (b, 0))) ∧
      (w ∉ range fun z : (Fin k → ℝ) × EuclideanSpace ℝ (Fin 1) => (show Model k from
        mfderiv ((closedModel k).prod (𝓡∂ 1)) (cobordismModel (k + 1)) c.side (b, 0) z)) ↔
      ∃ u : (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1), e.frame b u = w ∧ 0 < u.1 0 ∧
        0 ≤ u.2 0 := by
  obtain ⟨l, lu, lD, ker, -⟩ := exists_boundary_coordinate c.boundary₀ e.col_zero e.col_local b
  rw [e.side_zero_base b]
  have inR : ∀ u : (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1),
      (e.frame b u ∈ range fun z : (Fin k → ℝ) × EuclideanSpace ℝ (Fin 1) => (show Model k from
        mfderiv ((closedModel k).prod (𝓡∂ 1)) (cobordismModel (k + 1)) c.side (b, 0) z)) ↔
        u.1 0 = 0 := by
    intro u
    have img : ∀ (z : Fin k → ℝ) (r : EuclideanSpace ℝ (Fin 1)), (show Model k from
        mfderiv ((closedModel k).prod (𝓡∂ 1)) (cobordismModel (k + 1)) c.side (b, 0)
          (show (Fin k → ℝ) × EuclideanSpace ℝ (Fin 1) from (z, r))) =
        e.frame b (mfderiv (closedModel k) (manifoldModel (k + 1)) c.boundary₀.toFun b z,
          (r 0 / e.δ) • unitUp) := by
      intro z r
      have h := e.side_eq b z (r 0 / e.δ)
      rwa [mul_div_cancel₀ _ e.δ_pos.ne', ← eq_smul_unitUp r] at h
    constructor
    · rintro ⟨⟨z, r⟩, h⟩
      have k₁ := (e.frame_bijective b).1 ((img z r).symm.trans h)
      rw [← k₁]
      exact (lu _).symm.trans (lD z)
    · intro h
      obtain ⟨z, hz⟩ := ker u.1 (by rw [lu]; exact h)
      refine ⟨(z, (e.δ * u.2 0) • unitUp), (e.side_eq b z (u.2 0)).trans ?_⟩
      exact congrArg (e.frame b) (Prod.ext hz (eq_smul_unitUp u.2).symm)
  constructor
  · rintro ⟨h₁, h₂⟩
    obtain ⟨u, hu⟩ := (e.frame_bijective b).2 w
    rw [← hu] at h₁ h₂
    have k₁ := (e.cone_iff b u).1 h₁
    exact ⟨u, hu, lt_of_le_of_ne k₁.1 fun h => h₂ ((inR u).2 h.symm), k₁.2⟩
  · rintro ⟨u, rfl, h₁, h₂⟩
    exact ⟨(e.cone_iff b u).2 ⟨h₁.le, h₂⟩, fun h => h₁.ne' ((inR u).1 h)⟩

include e in
theorem EndData.convex_transverse (b : B) :
    Convex ℝ {w : Model k | w ∈ posTangentConeAt (range (cobordismModel (k + 1)))
        (extChartAt (cobordismModel (k + 1)) (c.side (b, 0)) (c.side (b, 0))) ∧
      w ∉ range fun z : (Fin k → ℝ) × EuclideanSpace ℝ (Fin 1) => (show Model k from
        mfderiv ((closedModel k).prod (𝓡∂ 1)) (cobordismModel (k + 1)) c.side (b, 0) z)} := by
  intro v hv w hw r s hr hs hrs
  obtain ⟨u, hu, u1, u2⟩ := (e.transverse_iff b v).1 hv
  obtain ⟨u', hu', u1', u2'⟩ := (e.transverse_iff b w).1 hw
  refine (e.transverse_iff b _).2 ⟨r • u + s • u', ?_, ?_, ?_⟩
  · rw [map_add, map_smul, map_smul, hu, hu']
  · change 0 < r * u.1 0 + s * u'.1 0
    rcases hr.eq_or_lt with h | h
    · have s1 : s = 1 := by linarith
      rw [← h, s1, zero_mul, zero_add, one_mul]
      exact u1'
    · exact add_pos_of_pos_of_nonneg (mul_pos h u1) (mul_nonneg hs u1'.le)
  · change 0 ≤ r * u.2 0 + s * u'.2 0
    exact add_nonneg (mul_nonneg hr u2) (mul_nonneg hs u2')

end Side

end Novikov.WallSurgery.Realization
