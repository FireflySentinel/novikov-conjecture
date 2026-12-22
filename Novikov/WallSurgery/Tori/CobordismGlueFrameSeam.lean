module

public import Novikov.WallSurgery.Tori.CobordismGlueFrameTools

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace Filter Bundle
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Tori

open _root_.Novikov.WallSurgery.Normal (dtau_apply_of_lt)

variable {k n : ℕ}

def intervalDeriv (τ : unitInterval) (ρ : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  mfderiv (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : unitInterval → ℝ) τ ρ

theorem intervalDeriv_smul (τ : unitInterval) (r : ℝ) (ρ : EuclideanSpace ℝ (Fin 1)) :
    intervalDeriv τ (r • ρ) = r * intervalDeriv τ ρ :=
  map_smul (mfderiv (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : unitInterval → ℝ) τ :
    EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) r ρ

theorem intervalDeriv_surjective (τ : unitInterval) : Surjective (intervalDeriv τ) := by
  intro r
  refine ⟨r • (show EuclideanSpace ℝ (Fin 1) from (1 : TangentSpace (𝓡∂ 1) τ)), ?_⟩
  have h : intervalDeriv τ (show EuclideanSpace ℝ (Fin 1) from (1 : TangentSpace (𝓡∂ 1) τ)) = 1 :=
    mfderiv_subtypeVal_Icc_one τ
  rw [intervalDeriv_smul, h, mul_one]

theorem intervalDeriv_zero_single : intervalDeriv 0 (EuclideanSpace.single 0 1) = 1 :=
  (dtau_apply_of_lt 0 (by norm_num) _).trans (by simp)

theorem hasMFDerivAt_val (τ : unitInterval) :
    HasMFDerivAt (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : unitInterval → ℝ) τ
      (mfderiv (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : unitInterval → ℝ) τ) :=
  ((contMDiff_subtypeVal_Icc (x := (0 : ℝ)) (y := 1) (n := 1)).mdifferentiable
    one_ne_zero τ).hasMFDerivAt

section Sweep

variable {M : Type} [TopologicalSpace M] [ChartedSpace (ManifoldHalfSpace (k + n)) M]
  [IsManifold (manifoldModel (k + n)) ∞ M]

def sweep (e c : ℝ) (p : M × unitInterval) : M × ℝ := (p.1, c + e * (p.2 : ℝ))

omit [IsManifold (manifoldModel (k + n)) ∞ M] in
theorem contMDiff_sweep (e c : ℝ) :
    ContMDiff ((manifoldModel (k + n)).prod (𝓡∂ 1)) ((manifoldModel (k + n)).prod 𝓘(ℝ)) ∞
      (sweep (M := M) e c) :=
  contMDiff_fst.prodMk (((contDiff_const.add (contDiff_const.mul contDiff_id)).contMDiff).comp
    (contMDiff_subtypeVal_Icc.comp contMDiff_snd))

omit [IsManifold (manifoldModel (k + n)) ∞ M] in
theorem mfderiv_sweep (e c : ℝ) (p : M × unitInterval) (a : Fin (k + n) → ℝ)
    (ρ : EuclideanSpace ℝ (Fin 1)) :
    (show (Fin (k + n) → ℝ) × ℝ from mfderiv ((manifoldModel (k + n)).prod (𝓡∂ 1))
        ((manifoldModel (k + n)).prod 𝓘(ℝ)) (sweep e c) p
          (show (Fin (k + n) → ℝ) × EuclideanSpace ℝ (Fin 1) from (a, ρ))) =
      (a, e * intervalDeriv p.2 ρ) := by
  have h₁ : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ) (fun t : ℝ => c + e * t) (p.2 : ℝ)
      (e • ContinuousLinearMap.id ℝ ℝ) :=
    (((hasFDerivAt_id (p.2 : ℝ)).const_mul e).const_add c).hasMFDerivAt
  have h₂ := h₁.comp p.2 (hasMFDerivAt_val p.2)
  have h := HasMFDerivAt.prodMap (p := p)
    (mdifferentiableAt_id (I := manifoldModel (k + n)) (x := p.1)).hasMFDerivAt h₂
  have e' : sweep (M := M) e c = Prod.map id
      ((fun t : ℝ => c + e * t) ∘ (Subtype.val : unitInterval → ℝ)) := rfl
  rw [e', h.mfderiv, mfderiv_id, h₂.mfderiv]
  rfl

end Sweep

section Strip

variable {M N : Type} [TopologicalSpace M] [ChartedSpace (ManifoldHalfSpace (k + n)) M]
  [IsManifold (manifoldModel (k + n)) ∞ M] [TopologicalSpace N]
  [ChartedSpace (ManifoldHalfSpace (k + 1 + n)) N] [IsManifold (manifoldModel (k + 1 + n)) ∞ N]
  {A : Set M} (κ : M × unitInterval → N)

def stripMap (p : M × ℝ) : N := κ (p.1, projIcc 0 1 zero_le_one p.2)

variable (hA : IsOpen A) (hκ : ∀ q ∈ A, ∀ τ : unitInterval, (τ : ℝ) < 1 →
  IsLocalDiffeomorphAt ((manifoldModel (k + n)).prod (𝓡∂ 1)) (manifoldModel (k + 1 + n)) ∞
    κ (q, τ))

omit [IsManifold (manifoldModel (k + n)) ∞ M] [IsManifold (manifoldModel (k + 1 + n)) ∞ N] in
include hκ in
theorem contMDiffOn_stripMap :
    ContMDiffOn ((manifoldModel (k + n)).prod 𝓘(ℝ)) (manifoldModel (k + 1 + n)) ∞
      (stripMap κ) (A ×ˢ Ico (0 : ℝ) 1) := by
  rintro ⟨q, t⟩ ⟨hq, ht⟩
  have htI : t ∈ Icc (0 : ℝ) 1 := Ico_subset_Icc_self ht
  have h₁ : ContMDiffWithinAt ((manifoldModel (k + n)).prod 𝓘(ℝ)) (𝓡∂ 1) ∞
      (fun p : M × ℝ => projIcc (0 : ℝ) 1 zero_le_one p.2) (A ×ˢ Ico (0 : ℝ) 1) (q, t) :=
    ContMDiffWithinAt.comp (q, t) (contMDiffOn_projIcc (x := (0 : ℝ)) (y := 1) t htI)
      contMDiffWithinAt_snd fun p hp => Ico_subset_Icc_self hp.2
  have h₂ := hκ q hq (projIcc 0 1 zero_le_one t) (by rw [projIcc_of_mem _ htI]; exact ht.2)
  exact ContMDiffAt.comp_contMDiffWithinAt (q, t) h₂.contMDiffAt
    (contMDiffWithinAt_fst.prodMk h₁)

omit [IsManifold (manifoldModel (k + n)) ∞ M] in
include hA in
theorem uniqueMDiffOn_strip :
    UniqueMDiffOn ((manifoldModel (k + n)).prod 𝓘(ℝ)) (A ×ˢ Ico (0 : ℝ) 1) :=
  hA.uniqueMDiffOn.prod (uniqueDiffOn_Ico 0 1).uniqueMDiffOn

omit [IsManifold (manifoldModel (k + n)) ∞ M] [IsManifold (manifoldModel (k + 1 + n)) ∞ N] in
include hκ in
theorem mdifferentiableWithinAt_stripMap {q : M} (hq : q ∈ A) :
    MDifferentiableWithinAt ((manifoldModel (k + n)).prod 𝓘(ℝ)) (manifoldModel (k + 1 + n))
      (stripMap κ) (A ×ˢ Ico (0 : ℝ) 1) (q, 0) :=
  (contMDiffOn_stripMap κ hκ (q, 0) ⟨hq, le_rfl, one_pos⟩).mdifferentiableWithinAt (by simp)

omit [IsManifold (manifoldModel (k + n)) ∞ M] [IsManifold (manifoldModel (k + 1 + n)) ∞ N] in
include hA hκ in
theorem surjective_mfderivWithin_stripMap {q : M} (hq : q ∈ A) :
    Surjective (mfderivWithin ((manifoldModel (k + n)).prod 𝓘(ℝ)) (manifoldModel (k + 1 + n))
      (stripMap κ) (A ×ˢ Ico (0 : ℝ) 1) (q, 0)) := by
  set j : M × unitInterval → M × ℝ := sweep 1 0 with hj
  set V : Set (M × unitInterval) := {p | p.1 ∈ A ∧ (p.2 : ℝ) < 1} with hV
  have hVo : IsOpen V := (hA.preimage continuous_fst).inter
    (isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const)
  have hq0 : (q, (0 : unitInterval)) ∈ V := ⟨hq, show (0 : ℝ) < 1 from one_pos⟩
  have hjv : ∀ p : M × unitInterval, j p = (p.1, (p.2 : ℝ)) := fun p => by
    rw [hj, sweep, zero_add, one_mul]
  have hm : V ⊆ j ⁻¹' (A ×ˢ Ico (0 : ℝ) 1) := fun p hp => by
    rw [mem_preimage, hjv]
    exact ⟨hp.1, p.2.2.1, hp.2⟩
  have e : κ =ᶠ[𝓝 (q, 0)] stripMap κ ∘ j := by
    filter_upwards with p
    rw [comp_apply, hjv, stripMap, projIcc_val]
  have hj0 : j (q, 0) = (q, 0) := hjv _
  have hg := mdifferentiableWithinAt_stripMap κ hκ hq
  rw [← hj0] at hg
  have h := mfderivWithin_comp (q, (0 : unitInterval)) hg
    ((contMDiff_sweep 1 0).mdifferentiable (by simp) _).mdifferentiableWithinAt hm
    (hVo.uniqueMDiffOn _ hq0)
  rw [mfderivWithin_of_isOpen hVo hq0, mfderivWithin_of_isOpen hVo hq0] at h
  have e' : ∀ z, (mfderiv ((manifoldModel (k + n)).prod (𝓡∂ 1)) (manifoldModel (k + 1 + n)) κ (q, 0) z :
      Fin (k + 1 + n) → ℝ) = mfderiv ((manifoldModel (k + n)).prod (𝓡∂ 1))
        (manifoldModel (k + 1 + n)) (stripMap κ ∘ j) (q, 0) z := fun z => by
    rw [e.mfderiv_eq]
    rfl
  intro v
  have hs := ((hκ q hq 0 one_pos).mfderivToContinuousLinearEquiv (by simp)).surjective v
  obtain ⟨z, hz⟩ := hs
  change mfderiv ((manifoldModel (k + n)).prod (𝓡∂ 1)) (manifoldModel (k + 1 + n)) κ
    (q, 0) z = v at hz
  replace hz := (e' z).symm.trans hz
  rw [h] at hz
  have h₃ : ∀ p : M × ℝ, p = (q, 0) → ∀ b : (Fin (k + n) → ℝ) × ℝ,
      (mfderivWithin ((manifoldModel (k + n)).prod 𝓘(ℝ)) (manifoldModel (k + 1 + n))
        (stripMap κ) (A ×ˢ Ico (0 : ℝ) 1) p b : Fin (k + 1 + n) → ℝ) =
      mfderivWithin ((manifoldModel (k + n)).prod 𝓘(ℝ)) (manifoldModel (k + 1 + n))
        (stripMap κ) (A ×ˢ Ico (0 : ℝ) 1) (q, 0) b := by
    rintro p rfl b
    rfl
  exact ⟨_, (h₃ _ hj0 _).symm.trans hz⟩

omit [IsManifold (manifoldModel (k + n)) ∞ M] [IsManifold (manifoldModel (k + 1 + n)) ∞ N] in
include hA hκ in
theorem mfderivWithin_stripMap {q : M} (hq : q ∈ A) (a : Fin (k + n) → ℝ) (σ : ℝ) :
    (show Fin (k + 1 + n) → ℝ from mfderivWithin ((manifoldModel (k + n)).prod 𝓘(ℝ))
        (manifoldModel (k + 1 + n)) (stripMap κ) (A ×ˢ Ico (0 : ℝ) 1) (q, 0)
          (show (Fin (k + n) → ℝ) × ℝ from (a, σ))) =
      (show Fin (k + 1 + n) → ℝ from mfderiv (manifoldModel (k + n)) (manifoldModel (k + 1 + n))
        (fun p => κ (p, 0)) q a) +
      σ • (show Fin (k + 1 + n) → ℝ from mfderiv (𝓡∂ 1) (manifoldModel (k + 1 + n))
        (fun τ => κ (q, τ)) 0 (EuclideanSpace.single 0 1)) := by
  have hg := mdifferentiableWithinAt_stripMap κ hκ hq
  set L : (Fin (k + n) → ℝ) × ℝ →L[ℝ] (Fin (k + 1 + n) → ℝ) :=
    mfderivWithin ((manifoldModel (k + n)).prod 𝓘(ℝ)) (manifoldModel (k + 1 + n))
      (stripMap κ) (A ×ˢ Ico (0 : ℝ) 1) (q, 0) with hL
  have h₁ : (show Fin (k + 1 + n) → ℝ from mfderiv (manifoldModel (k + n))
      (manifoldModel (k + 1 + n)) (fun p => κ (p, 0)) q a) = L (a, 0) := by
    have hm : A ⊆ (fun p : M => (p, (0 : ℝ))) ⁻¹' (A ×ˢ Ico (0 : ℝ) 1) :=
      fun p hp => ⟨hp, le_rfl, one_pos⟩
    have hj : MDifferentiableAt (manifoldModel (k + n)) ((manifoldModel (k + n)).prod 𝓘(ℝ))
        (fun p : M => (p, (0 : ℝ))) q := mdifferentiableAt_id.prodMk mdifferentiableAt_const
    have h := mfderivWithin_comp q hg hj.mdifferentiableWithinAt hm (hA.uniqueMDiffOn _ hq)
    have e : (fun p => κ (p, 0)) = stripMap κ ∘ fun p : M => (p, (0 : ℝ)) := by
      funext p
      rw [comp_apply, stripMap, projIcc_left]
      rfl
    rw [mfderivWithin_of_isOpen hA hq, mfderivWithin_of_isOpen hA hq, ← e, mfderiv_prod_left]
      at h
    exact DFunLike.congr_fun h a
  have h₂ : (show Fin (k + 1 + n) → ℝ from mfderiv (𝓡∂ 1) (manifoldModel (k + 1 + n))
      (fun τ => κ (q, τ)) 0 (EuclideanSpace.single 0 1)) = L (0, 1) := by
    set V : Set unitInterval := {τ | (τ : ℝ) < 1} with hV
    have hVo : IsOpen V := isOpen_lt continuous_subtype_val continuous_const
    have h0 : (0 : unitInterval) ∈ V := show (0 : ℝ) < 1 from one_pos
    have hm : V ⊆ (fun τ : unitInterval => (q, (τ : ℝ))) ⁻¹' (A ×ˢ Ico (0 : ℝ) 1) :=
      fun τ hτ => ⟨hq, τ.2.1, hτ⟩
    have hj : HasMFDerivAt (𝓡∂ 1) ((manifoldModel (k + n)).prod 𝓘(ℝ))
        (fun τ : unitInterval => (q, (τ : ℝ))) 0 _ :=
      (hasMFDerivAt_const (I := 𝓡∂ 1) (I' := manifoldModel (k + n)) q 0).prodMk
        (hasMFDerivAt_val 0)
    have h := mfderivWithin_comp (0 : unitInterval) hg hj.mdifferentiableAt.mdifferentiableWithinAt
      hm (hVo.uniqueMDiffOn _ h0)
    have e : (fun τ => κ (q, τ)) = stripMap κ ∘ fun τ : unitInterval => (q, (τ : ℝ)) := by
      funext τ
      rw [comp_apply, stripMap, projIcc_val]
    rw [mfderivWithin_of_isOpen hVo h0, mfderivWithin_of_isOpen hVo h0, ← e, hj.mfderiv] at h
    have h' := DFunLike.congr_fun h (EuclideanSpace.single 0 1)
    refine h'.trans ?_
    change L (0, intervalDeriv 0 (EuclideanSpace.single 0 1)) = L (0, 1)
    rw [intervalDeriv_zero_single]
  change L (a, σ) = _
  rw [h₁, h₂, ← map_smul, ← map_add]
  refine congrArg L (Prod.ext ?_ ?_)
  · simp
  · simp

end Strip

namespace GlueData

variable {y y' y'' : StructureRep k n} {c : Cobordism y y'} {c' : Cobordism y' y''}
  (D : GlueData c c')

def chartMap (p : y'.manifold × unitInterval) : D.Space := D.e3 (D.κ p)

theorem isLocalDiffeomorphAt_chartMap {p : y'.manifold × unitInterval} (hp : p ∈ D.P4) :
    IsLocalDiffeomorphAt ((manifoldModel (k + n)).prod (𝓡∂ 1)) (manifoldModel (k + 1 + n)) ∞
      D.chartMap p := by
  have h₁ := D.hκ.isLocalDiffeomorphAt p.1 (D.notMem_boundary_of_inner hp.1) p.2
    (lt_trans hp.2.2 (by norm_num))
  exact isLocalDiffeomorphAt_chain (I₂ := manifoldModel (k + 1 + n))
    (I₃ := manifoldModel (k + 1 + n)) inferInstance inferInstance inferInstance inferInstance
    D.κ D.e3 id h₁ (D.isLocalDiffeomorphAt_e3 (mem_image_of_mem _ hp))
    ((Diffeomorph.refl (manifoldModel (k + 1 + n)) D.Space ∞).isLocalDiffeomorph _)
    (Eventually.of_forall fun _ => rfl)

theorem isLocalDiffeomorphAt_κ (q : y'.manifold) (hq : q ∈ D.inner) (τ : unitInterval)
    (h : (τ : ℝ) < 1) : IsLocalDiffeomorphAt ((manifoldModel (k + n)).prod (𝓡∂ 1))
      (manifoldModel (k + 1 + n)) ∞ D.κ (q, τ) :=
  D.hκ.isLocalDiffeomorphAt q (D.notMem_boundary_of_inner hq) τ h

theorem isLocalDiffeomorphAt_κ' (q : y'.manifold) (hq : q ∈ D.inner) (τ : unitInterval)
    (h : (τ : ℝ) < 1) : IsLocalDiffeomorphAt ((manifoldModel (k + n)).prod (𝓡∂ 1))
      (manifoldModel (k + 1 + n)) ∞ D.κ' (q, τ) :=
  D.hκ'.isLocalDiffeomorphAt q (D.notMem_boundary_of_inner hq) τ h

def chartMid (_ : GlueData c c') (q : y'.manifold) : y'.manifold × unitInterval := (q, ⟨1 / 4, by norm_num, by norm_num⟩)

theorem chartMid_mem {q : y'.manifold} (hq : q ∈ D.inner) : D.chartMid q ∈ D.P4 :=
  ⟨hq, by change (0 : ℝ) < 1 / 4; norm_num, by change (1 / 4 : ℝ) < 1 / 2; norm_num⟩

theorem chartMap_left {p : y'.manifold × unitInterval} (hp : p ∈ D.P4) (h : (p.2 : ℝ) ≤ 1 / 4) :
    D.chartMap p = D.inl (stripMap D.κ (sweep (-2) (1 / 2) p)) := by
  rw [chartMap, D.e3_κ hp, D.seam_of_nonpos _ (by linarith)]
  refine congrArg (fun t => D.inl (D.κ (p.1, projIcc 0 1 zero_le_one t))) ?_
  change -(2 * (p.2 : ℝ) - 1 / 2) = 1 / 2 + -2 * (p.2 : ℝ)
  ring

theorem chartMap_right {p : y'.manifold × unitInterval} (hp : p ∈ D.P4) (h : 1 / 4 ≤ (p.2 : ℝ)) :
    D.chartMap p = D.inr (stripMap D.κ' (sweep 2 (-(1 / 2)) p)) := by
  rw [chartMap, D.e3_κ hp, D.seam_of_nonneg _ (by linarith)]
  refine congrArg (fun t => D.inr (D.κ' (p.1, projIcc 0 1 zero_le_one t))) ?_
  change 2 * (p.2 : ℝ) - 1 / 2 = -(1 / 2) + 2 * (p.2 : ℝ)
  ring

theorem sweep_left_mid (q : y'.manifold) : sweep (-2) (1 / 2) (D.chartMid q) = (q, 0) :=
  Prod.ext rfl (by change (1 / 2 : ℝ) + -2 * (1 / 4) = 0; norm_num)

theorem sweep_right_mid (q : y'.manifold) : sweep 2 (-(1 / 2)) (D.chartMid q) = (q, 0) :=
  Prod.ext rfl (by change (-(1 / 2) : ℝ) + 2 * (1 / 4) = 0; norm_num)

theorem stripMap_left_zero (q : y'.manifold) : stripMap D.κ (q, 0) = D.u q := by
  rw [stripMap, projIcc_left]
  exact D.hκ.zero q

theorem stripMap_right_zero (q : y'.manifold) : stripMap D.κ' (q, 0) = D.l q := by
  rw [stripMap, projIcc_left]
  exact D.hκ'.zero q

theorem chartMap_mid {q : y'.manifold} (hq : q ∈ D.inner) :
    D.chartMap (D.chartMid q) = D.inl (D.u q) := by
  rw [D.chartMap_left (D.chartMid_mem hq) le_rfl, sweep_left_mid, stripMap_left_zero]

def seamT {N : Type} [TopologicalSpace N] [ChartedSpace (ManifoldHalfSpace (k + 1 + n)) N]
    (κ₀ : y'.manifold × unitInterval → N) (e s : ℝ) (p : y'.manifold × unitInterval) :
    (Fin (k + 1 + n) → ℝ) →L[ℝ] (Fin (k + 1 + n) → ℝ) :=
  (show (Fin (k + n) → ℝ) × ℝ →L[ℝ] (Fin (k + 1 + n) → ℝ) from
    mfderivWithin ((manifoldModel (k + n)).prod 𝓘(ℝ)) (manifoldModel (k + 1 + n))
      (stripMap κ₀) (D.inner ×ˢ Ico (0 : ℝ) 1) (sweep e s p)).comp
  ((show (Fin (k + n) → ℝ) × EuclideanSpace ℝ (Fin 1) →L[ℝ] (Fin (k + n) → ℝ) × ℝ from
    mfderiv ((manifoldModel (k + n)).prod (𝓡∂ 1)) ((manifoldModel (k + n)).prod 𝓘(ℝ))
      (sweep e s) p).comp
  (show (Fin (k + 1 + n) → ℝ) →L[ℝ] (Fin (k + n) → ℝ) × EuclideanSpace ℝ (Fin 1) from
    (mfderiv ((manifoldModel (k + n)).prod (𝓡∂ 1)) (manifoldModel (k + 1 + n))
      D.chartMap p).inverse))

def chartDeriv (p : y'.manifold × unitInterval) (v : Fin (k + 1 + n) → ℝ) :
    (Fin (k + n) → ℝ) × EuclideanSpace ℝ (Fin 1) :=
  (show (Fin (k + 1 + n) → ℝ) →L[ℝ] (Fin (k + n) → ℝ) × EuclideanSpace ℝ (Fin 1) from
    (mfderiv ((manifoldModel (k + n)).prod (𝓡∂ 1)) (manifoldModel (k + 1 + n))
      D.chartMap p).inverse) v

theorem mfderiv_chartMap_chartDeriv {p : y'.manifold × unitInterval} (hp : p ∈ D.P4)
    (v : Fin (k + 1 + n) → ℝ) :
    (show Fin (k + 1 + n) → ℝ from mfderiv ((manifoldModel (k + n)).prod (𝓡∂ 1))
      (manifoldModel (k + 1 + n)) D.chartMap p (D.chartDeriv p v)) = v := by
  set e := (D.isLocalDiffeomorphAt_chartMap hp).mfderivToContinuousLinearEquiv (by simp) with he
  have h : (mfderiv ((manifoldModel (k + n)).prod (𝓡∂ 1)) (manifoldModel (k + 1 + n))
      D.chartMap p).inverse = e.symm := ContinuousLinearMap.inverse_equiv e
  change (show Fin (k + 1 + n) → ℝ from e ((mfderiv ((manifoldModel (k + n)).prod (𝓡∂ 1))
    (manifoldModel (k + 1 + n)) D.chartMap p).inverse v)) = v
  rw [h]
  exact e.apply_symm_apply v

theorem surjective_chartDeriv {p : y'.manifold × unitInterval} (hp : p ∈ D.P4) :
    Surjective (D.chartDeriv p) := by
  set e := (D.isLocalDiffeomorphAt_chartMap hp).mfderivToContinuousLinearEquiv (by simp) with he
  have h : (mfderiv ((manifoldModel (k + n)).prod (𝓡∂ 1)) (manifoldModel (k + 1 + n))
      D.chartMap p).inverse = e.symm := ContinuousLinearMap.inverse_equiv e
  intro z
  refine ⟨e z, ?_⟩
  change (mfderiv ((manifoldModel (k + n)).prod (𝓡∂ 1)) (manifoldModel (k + 1 + n))
    D.chartMap p).inverse (e z) = z
  rw [h]
  exact e.symm_apply_apply z

theorem seamT_apply {N : Type} [TopologicalSpace N]
    [ChartedSpace (ManifoldHalfSpace (k + 1 + n)) N]
    (κ₀ : y'.manifold × unitInterval → N) (e s : ℝ) (p : y'.manifold × unitInterval)
    (v : Fin (k + 1 + n) → ℝ) :
    D.seamT κ₀ e s p v = (show Fin (k + 1 + n) → ℝ from
      mfderivWithin ((manifoldModel (k + n)).prod 𝓘(ℝ)) (manifoldModel (k + 1 + n))
        (stripMap κ₀) (D.inner ×ˢ Ico (0 : ℝ) 1) (sweep e s p)
          (show (Fin (k + n) → ℝ) × ℝ from
            ((D.chartDeriv p v).1, e * intervalDeriv p.2 (D.chartDeriv p v).2))) := by
  have h := mfderiv_sweep (M := y'.manifold) e s p (D.chartDeriv p v).1 (D.chartDeriv p v).2
  exact congrArg (fun z : (Fin (k + n) → ℝ) × ℝ => (show Fin (k + 1 + n) → ℝ from
    mfderivWithin ((manifoldModel (k + n)).prod 𝓘(ℝ)) (manifoldModel (k + 1 + n))
      (stripMap κ₀) (D.inner ×ˢ Ico (0 : ℝ) 1) (sweep e s p) z)) h

variable {N : Type} [TopologicalSpace N] [ChartedSpace (ManifoldHalfSpace (k + 1 + n)) N]
  [IsManifold (manifoldModel (k + 1 + n)) ∞ N] {κ₀ : y'.manifold × unitInterval → N}
  (hκ₀ : ∀ q ∈ D.inner, ∀ τ : unitInterval, (τ : ℝ) < 1 →
    IsLocalDiffeomorphAt ((manifoldModel (k + n)).prod (𝓡∂ 1)) (manifoldModel (k + 1 + n)) ∞
      κ₀ (q, τ))

omit [IsManifold (manifoldModel (k + 1 + n)) ∞ N] in
include hκ₀ in
theorem seamT_mid {q : y'.manifold} (hq : q ∈ D.inner) {e s : ℝ}
    (hs : sweep e s (D.chartMid q) = (q, 0)) (v : Fin (k + 1 + n) → ℝ) :
    D.seamT κ₀ e s (D.chartMid q) v =
      (show Fin (k + 1 + n) → ℝ from mfderiv (manifoldModel (k + n))
        (manifoldModel (k + 1 + n)) (fun p => κ₀ (p, 0)) q (D.chartDeriv (D.chartMid q) v).1) +
      (e * intervalDeriv (D.chartMid q).2 (D.chartDeriv (D.chartMid q) v).2) •
        (show Fin (k + 1 + n) → ℝ from mfderiv (𝓡∂ 1) (manifoldModel (k + 1 + n))
          (fun τ => κ₀ (q, τ)) 0 (EuclideanSpace.single 0 1)) := by
  rw [D.seamT_apply, hs]
  exact mfderivWithin_stripMap κ₀ D.isOpen_inner hκ₀ hq _ _

omit [IsManifold (manifoldModel (k + 1 + n)) ∞ N] in
include hκ₀ in
theorem bijective_seamT_mid {q : y'.manifold} (hq : q ∈ D.inner) {e s : ℝ} (he : e ≠ 0)
    (hs : sweep e s (D.chartMid q) = (q, 0)) : Bijective (D.seamT κ₀ e s (D.chartMid q)) := by
  have h : Surjective (D.seamT κ₀ e s (D.chartMid q)) := by
    intro v
    obtain ⟨⟨a, σ⟩, hz⟩ := surjective_mfderivWithin_stripMap κ₀ D.isOpen_inner hκ₀ hq v
    obtain ⟨ρ, hρ⟩ := intervalDeriv_surjective (D.chartMid q).2 (σ / e)
    obtain ⟨w, hw⟩ := D.surjective_chartDeriv (D.chartMid_mem hq) (a, ρ)
    refine ⟨w, ?_⟩
    rw [D.seamT_apply, hs, hw]
    dsimp only
    rw [hρ, mul_div_cancel₀ _ he]
    exact hz
  exact ⟨(LinearMap.injective_iff_surjective
    (f := (D.seamT κ₀ e s (D.chartMid q)).toLinearMap)).2 h, h⟩

omit [IsManifold (manifoldModel (k + 1 + n)) ∞ N] in
include hκ₀ in
theorem mfderiv_comp_seamT {ι : N → D.Space} {p : y'.manifold × unitInterval} (hp : p ∈ D.P4)
    {e s : ℝ} (hs : (sweep e s p).2 ∈ Ioo (0 : ℝ) 1)
    (hι : IsLocalDiffeomorphAt (manifoldModel (k + 1 + n)) (manifoldModel (k + 1 + n)) ∞ ι
      (stripMap κ₀ (sweep e s p)))
    (h : D.chartMap =ᶠ[𝓝 p] fun z => ι (stripMap κ₀ (sweep e s z))) :
    (mfderiv (manifoldModel (k + 1 + n)) (manifoldModel (k + 1 + n)) ι
      (stripMap κ₀ (sweep e s p))).inverse = D.seamT κ₀ e s p := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  set d := hι.mfderivToContinuousLinearEquiv hn with hd
  have hm : D.inner ×ˢ Ico (0 : ℝ) 1 ∈ 𝓝 (sweep e s p) :=
    prod_mem_nhds (D.isOpen_inner.mem_nhds hp.1) (Ico_mem_nhds hs.1 hs.2)
  have hg : MDifferentiableAt ((manifoldModel (k + n)).prod 𝓘(ℝ)) (manifoldModel (k + 1 + n))
      (stripMap κ₀) (sweep e s p) :=
    ((contMDiffOn_stripMap κ₀ hκ₀).contMDiffAt hm).mdifferentiableAt hn
  have hsw : MDifferentiableAt ((manifoldModel (k + n)).prod (𝓡∂ 1))
      ((manifoldModel (k + n)).prod 𝓘(ℝ)) (sweep e s) p :=
    (contMDiff_sweep e s).mdifferentiable hn p
  have h₁ := (hι.mdifferentiableAt hn).hasMFDerivAt.comp p
    (hg.hasMFDerivAt.comp p hsw.hasMFDerivAt)
  have h₂ := (h₁.congr_of_eventuallyEq h).mfderiv
  have key : ∀ v : Fin (k + 1 + n) → ℝ, d (D.seamT κ₀ e s p v) = v := by
    intro v
    have h₃ := DFunLike.congr_fun h₂ (D.chartDeriv p v)
    have h₄ := D.mfderiv_chartMap_chartDeriv hp v
    refine Eq.trans ?_ (h₃.symm.trans h₄)
    rw [D.seamT_apply, mfderivWithin_of_mem_nhds hm, ← mfderiv_sweep]
    rfl
  have hinv : (mfderiv (manifoldModel (k + 1 + n)) (manifoldModel (k + 1 + n)) ι
      (stripMap κ₀ (sweep e s p))).inverse = d.symm := ContinuousLinearMap.inverse_equiv d
  rw [hinv]
  refine ContinuousLinearMap.ext fun v => ?_
  refine d.injective ?_
  exact (d.apply_symm_apply v).trans (key v).symm

theorem exists_seamChart {q : y'.manifold} (hq : q ∈ D.inner) :
    ∃ (Θ : D.Space → y'.manifold × unitInterval) (U : Set D.Space), IsOpen U ∧
      D.inl (D.u q) ∈ U ∧
      ContMDiffOn (manifoldModel (k + 1 + n)) ((manifoldModel (k + n)).prod (𝓡∂ 1)) ∞ Θ U ∧
      ∀ x ∈ U, Θ x ∈ D.P4 ∧ D.chartMap (Θ x) = x ∧ ∀ v : Fin (k + 1 + n) → ℝ,
        (show (Fin (k + n) → ℝ) × EuclideanSpace ℝ (Fin 1) from
          mfderiv (manifoldModel (k + 1 + n)) ((manifoldModel (k + n)).prod (𝓡∂ 1)) Θ x v) =
          D.chartDeriv (Θ x) v := by
  have hp := D.chartMid_mem hq
  obtain ⟨Θ, U, hU, hm, hΘ, hc, h⟩ :=
    exists_localInverse_mfderiv (D.isLocalDiffeomorphAt_chartMap hp)
  rw [D.chartMap_mid hq] at hm hΘ
  refine ⟨Θ, U ∩ Θ ⁻¹' D.P4, hc.continuousOn.isOpen_inter_preimage hU D.isOpen_P4,
    ⟨hm, by rw [mem_preimage, hΘ]; exact hp⟩, hc.mono inter_subset_left, fun x hx => ?_⟩
  obtain ⟨h₁, h₂, h₃⟩ := h x hx.1
  refine ⟨hx.2, h₁, fun v => ?_⟩
  set e := (D.isLocalDiffeomorphAt_chartMap hx.2).mfderivToContinuousLinearEquiv (by simp) with he
  have hinv : (mfderiv ((manifoldModel (k + n)).prod (𝓡∂ 1)) (manifoldModel (k + 1 + n))
      D.chartMap (Θ x)).inverse = e.symm := ContinuousLinearMap.inverse_equiv e
  change _ = (mfderiv ((manifoldModel (k + n)).prod (𝓡∂ 1)) (manifoldModel (k + 1 + n))
    D.chartMap (Θ x)).inverse v
  rw [hinv]
  refine e.injective ?_
  exact (h₂ v).trans (e.apply_symm_apply v).symm

end GlueData

end Novikov.WallSurgery.Tori
