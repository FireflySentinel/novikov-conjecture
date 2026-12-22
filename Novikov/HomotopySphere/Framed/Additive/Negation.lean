module

public import Novikov.HomotopySphere.Framed.Additive.Equivalence
public import Novikov.HomotopySphere.Framed.Obstruction.Normal
public import Novikov.HomotopySphere.Rotation

@[expose] public section

noncomputable section

open Matrix Set Function Topology Filter
open scoped Manifold ContDiff unitInterval Topology.Homotopy

namespace Novikov.HomotopySphere

universe u

open Framed Framed.SumLemma
open SmoothCobordism (closedModel)

variable {n : ℕ}

def reflectSphere (n : ℕ) [NeZero n] : C(Target n, Target n) :=
  ⟨(negFirst n).toHomeomorph.onePointCongr, (negFirst n).toHomeomorph.onePointCongr.continuous⟩

variable [NeZero n]

theorem reflectSphere_reflectSphere (z : Target n) : reflectSphere n (reflectSphere n z) = z := by
  induction z using OnePoint.rec with
  | infty => rfl
  | coe w => exact congrArg ((↑) : (Fin n → ℝ) → Target n) (negFirst_negFirst w)

theorem euclideanNorm_negFirst (w : Fin n → ℝ) : euclideanNorm (negFirst n w) = euclideanNorm w := by
  unfold euclideanNorm
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
  change ‖negFirst n w i‖ ^ 2 = ‖w i‖ ^ 2
  rw [negFirst_apply]
  by_cases h : i = 0
  · subst h
    rw [update_self, norm_neg]
  · rw [update_of_ne h]

theorem radial_negFirst (w : Fin n → ℝ) :
    Framed.radial (negFirst n w) = reflectSphere n (Framed.radial w) := by
  have h : radialWeight (negFirst n w) = radialWeight w := by
    rw [radialWeight_eq_sq, radialWeight_eq_sq, euclideanNorm_negFirst]
  by_cases c : radialWeight w < 1
  · rw [radial_of_lt c, radial_of_lt (h.trans_lt c), h]
    exact congrArg ((↑) : (Fin n → ℝ) → Target n) (map_smul (negFirst n) _ w).symm
  · rw [radial_of_le (not_lt.1 c), radial_of_le (h ▸ not_lt.1 c)]
    rfl

theorem reflectSphere_cubeCollapse (c : Fin n → I) :
    reflectSphere n (cubeCollapse n c) =
      cubeCollapse n (fun j => if j = 0 then σ (c 0) else c j) := by
  set c' : Fin n → I := fun j => if j = 0 then σ (c 0) else c j with hc'
  rcases mem_range_cubeEmbedding_or_mem_boundary c with ⟨y, rfl⟩ | hc
  · have e : c' = cubeEmbedding n (negFirst n y) := by
      funext j
      change (if j = 0 then σ (unitInterval.sigmoid (y 0)) else unitInterval.sigmoid (y j)) =
        unitInterval.sigmoid (negFirst n y j)
      rw [negFirst_apply]
      split_ifs with h
      · subst h
        rw [update_self]
        refine Subtype.ext ?_
        change 1 - Real.sigmoid (y 0) = Real.sigmoid (-y 0)
        rw [Real.sigmoid_neg]
      · rw [update_of_ne h]
    rw [e, cubeCollapse_cubeEmbedding, cubeCollapse_cubeEmbedding]
    rfl
  · have h : c' ∈ Cube.boundary (Fin n) := by
      obtain ⟨i, hi⟩ := hc
      refine ⟨i, ?_⟩
      by_cases h : i = 0
      · subst h
        simp only [hc', ite_true]
        rcases hi with hi | hi
        · exact Or.inr (by rw [hi, unitInterval.symm_zero])
        · exact Or.inl (by rw [hi, unitInterval.symm_one])
      · simp only [hc', ite_eq_right h]
        exact hi
    rw [cubeCollapse_boundary hc, cubeCollapse_boundary h]
    rfl

theorem freeClass_comp_reflectSphere {X : Type*} [TopologicalSpace X] [SimplyConnectedSpace X]
    (x : X) (f : C(OnePoint (Fin n → ℝ), X)) :
    freeClass x (f.comp (reflectSphere n)) = (freeClass x f)⁻¹ := by
  obtain ⟨g, hg, e⟩ := exists_basedMap_homotopic f x
  have hg' : (g.comp (reflectSphere n)) OnePoint.infty = x := hg
  rw [freeClass_eq hg e, freeClass_eq hg' (e.comp (ContinuousMap.Homotopic.refl _))]
  have h : basedLoop (g.comp (reflectSphere n)) hg' = GenLoop.symmAt 0 (basedLoop g hg) :=
    GenLoop.ext _ _ fun c => congrArg g (reflectSphere_cubeCollapse c)
  rw [h]
  exact (HomotopyGroup.inv_spec (i := (0 : Fin n)) (p := basedLoop g hg)).symm

variable {M : OrientedHomotopySphere.{u} n}

theorem isPositiveChart_neg_negFirst {φ : OpenPartialHomeomorph M.space (Fin n → ℝ)}
    (hφ : IsPositiveChart M φ) :
    IsPositiveChart M.neg (φ.transHomeomorph (negFirst n).toHomeomorph) := by
  set ψ := φ.transHomeomorph (negFirst n).toHomeomorph with hψ
  rw [isPositiveChart_iff] at hφ
  refine (isPositiveChart_iff M.neg ψ).2 fun x hx => ?_
  have hx' : x ∈ φ.source := hx
  have he : (φ.symm.trans ψ : (Fin n → ℝ) → (Fin n → ℝ)) =ᶠ[𝓝 (φ x)] negFirst n := by
    have h1 : φ.target ∈ 𝓝 (φ x) := φ.open_target.mem_nhds (φ.map_source hx')
    filter_upwards [h1] with w hw
    change negFirst n (φ (φ.symm w)) = negFirst n w
    rw [φ.right_inv hw]
  have hd : (fderiv ℝ (φ.symm.trans ψ) (φ x)).det = -1 := by
    rw [he.fderiv_eq, (negFirst n).fderiv]
    exact det_negFirst n
  have h := chartSign_eq_mul_sign M φ ψ x hx' hx (by rw [hd]; norm_num)
  rw [hd] at h
  exact (chartSign_neg M ψ x hx).trans (by
    rw [h, hφ x hx']
    simp)

theorem PositiveDisc.exists_neg (D : PositiveDisc M) :
    ∃ D' : PositiveDisc M.neg, ∀ y : M.space,
      D'.collapse y = reflectSphere n (D.collapse y) := by
  set ψ : OpenPartialHomeomorph M.space (Fin n → ℝ) :=
    D.chart.transHomeomorph (negFirst n).toHomeomorph with hψ
  have hw : ∀ w, D.radius⁻¹ • (negFirst n w - D.chart D.center) =
      negFirst n (D.radius⁻¹ • (w - negFirst n (D.chart D.center))) := fun w => by
    rw [map_smul, map_sub, negFirst_negFirst]
  have weight : ∀ w, radialWeight (negFirst n w) = radialWeight w := fun w => by
    rw [radialWeight_eq_sq, radialWeight_eq_sq, euclideanNorm_negFirst]
  have hsub : {w | radialWeight (D.radius⁻¹ • (w - ψ D.center)) ≤ 1} ⊆ ψ.target := by
    intro w h
    change negFirst n w ∈ D.chart.target
    refine D.subset ?_
    change radialWeight (D.radius⁻¹ • (negFirst n w - D.chart D.center)) ≤ 1
    rw [hw, weight]
    exact h
  have hs : SmoothPair 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, Fin n → ℝ) ψ :=
    ⟨(negFirst n).contDiff.contMDiff.comp_contMDiffOn D.smoothPair.toFun,
      D.smoothPair.invFun.comp (negFirst n).symm.contDiff.contMDiff.contMDiffOn fun _ h => h⟩
  set D' : PositiveDisc M.neg :=
    ⟨⟨ψ, D.center, D.radius, D.radius_pos, D.center_mem, hsub⟩,
      ψ.mem_maximalAtlas_of_contMDiffOn hs.toFun hs.invFun,
      isPositiveChart_neg_negFirst D.positive⟩ with hD'
  refine ⟨D', fun y => ?_⟩
  by_cases c : y ∈ D.chart.source
  · have c' : y ∈ D'.chart.source := c
    rw [D'.toDisc.collapse_of_mem c', D.toDisc.collapse_of_mem c, ← radial_negFirst]
    change Framed.radial (D.radius⁻¹ • (negFirst n (D.chart y) - negFirst n (D.chart D.center))) =
      Framed.radial (negFirst n (D.radius⁻¹ • (D.chart y - D.chart D.center)))
    rw [map_smul, map_sub]
  · have c' : y ∉ D'.chart.source := c
    rw [D'.toDisc.collapse_of_notMem fun h => c' h.1, D.toDisc.collapse_of_notMem fun h => c h.1]
    rfl

theorem Good.obstructionClass_eq (hn : 5 ≤ n) {a₁ a₂ : C(OnePoint (Fin n → ℝ), M.space)}
    (h₁ : Good M a₁) (h₂ : Good M a₂) : obstructionClass M a₁ = obstructionClass M a₂ :=
  freeClass_eq_of_homotopic ((ContinuousMap.Homotopic.refl _).comp (h₁.homotopic hn h₂))

theorem projection_orientedComplement_mulVec {q s k : ℕ} (h : s + k = q) (hk : 0 < k)
    (B : Matrix (Fin q) (Fin s) ℝ) (hB : Injective B.mulVec) (v : Fin s → ℝ) :
    (orientedComplement h hk B hB).projection (WithLp.toLp 2 (B *ᵥ v)) = 0 := by
  obtain ⟨A, hA⟩ := exists_isOrientedComplement h hk hB
  rw [orientedComplement_eq h hk hB hA]
  change frameMap A.1 (frameMap A.1.transpose (WithLp.toLp 2 (B *ᵥ v))) = 0
  have h4 : frameMap A.1.transpose (WithLp.toLp 2 (B *ᵥ v)) = 0 := by
    change WithLp.toLp 2 (A.1.transpose *ᵥ (B *ᵥ v)) = 0
    have h3 := congrArg Matrix.transpose hA.orthogonal
    rw [transpose_mul, transpose_transpose, transpose_zero] at h3
    rw [mulVec_mulVec, h3, zero_mulVec]
    rfl
  rw [h4, map_zero]

theorem isNormalGaussMap_stableGaussMap (N : OrientedHomotopySphere.{u} n)
    (D : GaussDatum (closedModel n) N.space 3 (2 * n + 6)) :
    IsNormalGaussMap (D.stabilize (2 * n + 6)) (stableGaussMap D) := by
  intro x v
  have h1n : 1 ≤ n := NeZero.one_le
  obtain ⟨hφ, hx, -, -⟩ := positiveChart_spec N h1n x
  set φ := positiveChart N h1n x with hφd
  set D' := D.stabilize (2 * n + 6) with hD'
  have hsur : Surjective (chartInverseDeriv N φ x) :=
    (LinearMap.injective_iff_surjective
      (f := (chartInverseDeriv N φ x).toLinearMap)).1 (injective_chartInverseDeriv hφ hx)
  obtain ⟨w, hw⟩ := hsur v.1
  have e : D'.chartMatrix N φ x *ᵥ appendEquiv n 3 (w, v.2) = D'.toFun x v := by
    unfold GaussDatum.chartMatrix
    rw [LinearMap.toMatrix'_mulVec]
    change D'.toFun x (chartInverseDeriv N φ x
      ((appendEquiv n 3).symm (appendEquiv n 3 (w, v.2))).1,
        ((appendEquiv n 3).symm (appendEquiv n 3 (w, v.2))).2) = _
    rw [ContinuousLinearEquiv.symm_apply_apply]
    exact congrArg (fun z => D'.toFun x (z, v.2)) hw
  rw [← e]
  exact projection_orientedComplement_mulVec (by omega) (by omega) _
    (injective_chartMatrix D' hφ hx) _

theorem homotopic_stableGaussMap_neg (D₁ : GaussDatum (closedModel n) M.neg.space 3 (2 * n + 6))
    (D₀ : GaussDatum (closedModel n) M.space 3 (2 * n + 6)) :
    (⟨fun x => stableGaussMap D₁ x, (stableGaussMap D₁).continuous⟩ :
      C(M.space, ObstructionPlane n)).Homotopic (stableGaussMap D₀) := by
  set E : GaussDatum (closedModel n) M.space 3 (2 * n + 6) :=
    ⟨D₁.toFun, D₁.injective, D₁.continuous_toFun⟩ with hE
  have hn : IsNormalGaussMap (E.stabilize (2 * n + 6))
      (⟨fun x => stableGaussMap D₁ x, (stableGaussMap D₁).continuous⟩ :
        C(M.space, ObstructionPlane n)) := fun x v =>
    isNormalGaussMap_stableGaussMap M.neg D₁ x v
  have h1 : (stableGaussMap E).Homotopic (stableGaussMap D₀) :=
    homotopic_gaussMap_stabilize E D₀ NeZero.one_le (by omega) (by omega)
  exact (homotopic_stableGaussMap_of_isNormal E _ hn).trans h1

theorem exists_good_neg_obstructionClass_eq_inv
    {a : C(OnePoint (Fin n → ℝ), M.space)} (h : Good M a) :
    ∃ a' : C(OnePoint (Fin n → ℝ), M.neg.space),
      Good M.neg a' ∧ obstructionClass M.neg a' = (obstructionClass M a)⁻¹ := by
  refine ⟨a.comp (reflectSphere n), ?_, ?_⟩
  · obtain ⟨D, hD⟩ := h
    obtain ⟨D', e⟩ := D.exists_neg
    refine ⟨D', ?_⟩
    have h1 := ((ContinuousMap.Homotopic.refl (reflectSphere n)).comp hD).comp
      (ContinuousMap.Homotopic.refl (reflectSphere n))
    have e1 : D'.collapse.comp (a.comp (reflectSphere n)) =
        ((reflectSphere n).comp (D.collapse.comp a)).comp (reflectSphere n) :=
      ContinuousMap.ext fun z => e _
    have e2 : ((reflectSphere n).comp (ContinuousMap.id _)).comp (reflectSphere n) =
        ContinuousMap.id (Target n) :=
      ContinuousMap.ext fun z => reflectSphere_reflectSphere z
    change (D'.collapse.comp (a.comp (reflectSphere n))).Homotopic _
    rw [e1, ← e2]
    exact h1
  · have h1 := homotopic_stableGaussMap_neg (M := M)
      (Classical.choice (nonempty_sphereGaussDatum M.neg))
      (Classical.choice (nonempty_sphereGaussDatum M))
    have e : (stableGaussMap (Classical.choice (nonempty_sphereGaussDatum M.neg))).comp
          (show C(Target n, M.neg.space) from a.comp (reflectSphere n)) =
        (⟨fun x => stableGaussMap (Classical.choice (nonempty_sphereGaussDatum M.neg)) x,
            (stableGaussMap (Classical.choice (nonempty_sphereGaussDatum M.neg))).continuous⟩ :
          C(M.space, ObstructionPlane n)).comp (a.comp (reflectSphere n)) :=
      ContinuousMap.ext fun _ => rfl
    unfold obstructionClass
    rw [e]
    exact (freeClass_eq_of_homotopic
      (h1.comp (ContinuousMap.Homotopic.refl (a.comp (reflectSphere n))))).trans
        (freeClass_comp_reflectSphere (gaussBase n)
          ((stableGaussMap (Classical.choice (nonempty_sphereGaussDatum M))).comp a))

end Novikov.HomotopySphere
