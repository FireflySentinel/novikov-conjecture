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

theorem exists_ballCompression (k : ℕ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ comp uncomp : (Fin k → ℝ) → (Fin k → ℝ), ContDiff ℝ ∞ comp ∧ (∀ a, ‖comp a‖ < ρ) ∧
      (∀ a, uncomp (comp a) = a) ∧ IsOpen (range comp) ∧
      (∀ b ∈ range comp, ContDiffAt ℝ ∞ uncomp b) ∧ comp 0 = 0 := by
  set T : (Fin k → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin k) :=
    (EuclideanSpace.equiv (Fin k) ℝ).symm with hT
  set C : ℝ := ‖(T.symm : EuclideanSpace ℝ (Fin k) →L[ℝ] (Fin k → ℝ))‖ + 1 with hC
  have hC0 : 0 < C := by positivity
  set r : ℝ := ρ / C with hr
  have hr0 : 0 < r := div_pos hρ hC0
  obtain ⟨comp, hcomp⟩ : ∃ comp : (Fin k → ℝ) → (Fin k → ℝ),
      ∀ a, comp a = r • T.symm (OpenPartialHomeomorph.univUnitBall (T a)) := ⟨_, fun _ => rfl⟩
  obtain ⟨uncomp, huncomp⟩ : ∃ uncomp : (Fin k → ℝ) → (Fin k → ℝ),
      ∀ b, uncomp b = T.symm (OpenPartialHomeomorph.univUnitBall.symm (T (r⁻¹ • b))) :=
    ⟨_, fun _ => rfl⟩
  have hfun : comp = fun a => r • T.symm (OpenPartialHomeomorph.univUnitBall (T a)) :=
    funext hcomp
  have hun : uncomp = fun b => T.symm (OpenPartialHomeomorph.univUnitBall.symm (T (r⁻¹ • b))) :=
    funext huncomp
  have hball : ∀ a, T (r⁻¹ • comp a) = OpenPartialHomeomorph.univUnitBall (T a) := by
    intro a
    rw [hcomp, inv_smul_smul₀ hr0.ne', T.apply_symm_apply]
  have hmem : ∀ a, OpenPartialHomeomorph.univUnitBall (T a) ∈
      ball (0 : EuclideanSpace ℝ (Fin k)) 1 := fun a =>
    OpenPartialHomeomorph.univUnitBall.map_source (mem_univ _)
  have hinv : ∀ a, uncomp (comp a) = a := by
    intro a
    rw [huncomp, hball, OpenPartialHomeomorph.univUnitBall.left_inv (mem_univ _),
      T.symm_apply_apply]
  have hrange : range comp = (fun b => T (r⁻¹ • b)) ⁻¹' ball 0 1 := by
    refine Set.ext fun b => ⟨?_, fun hb => ⟨uncomp b, ?_⟩⟩
    · rintro ⟨a, rfl⟩
      rw [mem_preimage, hball]
      exact hmem a
    · rw [hcomp, huncomp, T.apply_symm_apply, OpenPartialHomeomorph.univUnitBall.right_inv hb,
        T.symm_apply_apply, smul_inv_smul₀ hr0.ne']
  refine ⟨comp, uncomp, ?_, fun a => ?_, hinv, ?_, fun b hb => ?_, ?_⟩
  · rw [hfun]
    exact (T.symm.contDiff.comp
      (OpenPartialHomeomorph.contDiff_univUnitBall.comp T.contDiff)).const_smul r
  · have h2 := hmem a
    rw [mem_ball_zero_iff] at h2
    have h3 : ‖T.symm (OpenPartialHomeomorph.univUnitBall (T a))‖ < C := by
      refine lt_of_le_of_lt
        ((T.symm : EuclideanSpace ℝ (Fin k) →L[ℝ] (Fin k → ℝ)).le_opNorm _) ?_
      exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) h2.le) (lt_add_one _)
    rw [hcomp, norm_smul, Real.norm_of_nonneg hr0.le, hr, div_mul_eq_mul_div, div_lt_iff₀ hC0]
    exact mul_lt_mul_of_pos_left h3 hρ
  · rw [hrange]
    exact isOpen_ball.preimage (T.continuous.comp (continuous_const_smul r⁻¹))
  · rw [hrange] at hb
    have h2 : ContDiffAt ℝ ∞ OpenPartialHomeomorph.univUnitBall.symm (T (r⁻¹ • b)) :=
      OpenPartialHomeomorph.contDiffOn_univUnitBall_symm.contDiffAt (isOpen_ball.mem_nhds hb)
    rw [hun]
    have h3 : ContDiffAt ℝ ∞ (fun b : Fin k → ℝ => T (r⁻¹ • b)) b :=
      (T.contDiff.comp (contDiff_const_smul r⁻¹)).contDiffAt
    exact T.symm.contDiff.contDiffAt.comp b (h2.comp b h3)
  · rw [hcomp, map_zero, OpenPartialHomeomorph.univUnitBall_apply_zero, map_zero, smul_zero]

theorem exists_framedEmbedding_of_radius {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (M : OrientedHomotopySphere.{u} n) {j₀ : M.space → Fin (n + k) → ℝ}
    (hj : ContMDiff (closedModel n) 𝓘(ℝ, Fin (n + k) → ℝ) ∞ j₀)
    {A₀ : M.space → (Fin k → ℝ) →L[ℝ] (Fin (n + k) → ℝ)}
    (hA₀s : ContMDiff (closedModel n) 𝓘(ℝ, (Fin k → ℝ) →L[ℝ] (Fin (n + k) → ℝ)) ∞ A₀)
    {ρ : ℝ} (hρ : 0 < ρ)
    (hsub₂ : ∀ x (v : Fin k → ℝ), ‖v‖ < ρ →
      (∃ Φ₀ : PartialDiffeomorph ((closedModel n).prod 𝓘(ℝ, Fin k → ℝ))
        𝓘(ℝ, Fin (n + k) → ℝ) (M.space × (Fin k → ℝ)) (Fin (n + k) → ℝ) ∞,
          (x, v) ∈ Φ₀.source ∧ EqOn (fun p => j₀ p.1 + A₀ p.1 p.2) Φ₀ Φ₀.source) ∧
        j₀ x + A₀ x v ∈ cubeInterior (n + k))
    (hinj₀ : ∀ x y (a b : Fin k → ℝ), ‖a‖ < ρ → ‖b‖ < ρ →
      j₀ x + A₀ x a = j₀ y + A₀ y b → x = y ∧ a = b) :
    ∃ (comp uncomp : (Fin k → ℝ) → (Fin k → ℝ)) (r : (Fin k → ℝ) ≃L[ℝ] (Fin k → ℝ))
      (Fr : FramedEmbedding M k), (∀ a, ‖comp a‖ < ρ) ∧ (∀ a, uncomp (comp a) = a) ∧
        IsOpen (range comp) ∧ (∀ b ∈ range comp, ContDiffAt ℝ ∞ uncomp b) ∧ comp 0 = 0 ∧
        ∀ x a, Fr.cubeTube (x, a) = j₀ x + A₀ x (comp (r a)) := by
  have h1 : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  set Ψ₀ : M.space × (Fin k → ℝ) → (Fin (n + k) → ℝ) := fun p => j₀ p.1 + A₀ p.1 p.2 with hΨ₀
  have hΨ₀s : ContMDiff ((closedModel n).prod 𝓘(ℝ, Fin k → ℝ)) 𝓘(ℝ, Fin (n + k) → ℝ) ∞ Ψ₀ :=
    (hj.comp contMDiff_fst).add ((hA₀s.comp contMDiff_fst).clm_apply contMDiff_snd)
  obtain ⟨comp, uncomp, hcomps, hcompn, huc, hrange'o, huncompd, hcomp0⟩ :=
    exists_ballCompression k hρ
  set ν := (isOpenEmbedding_cubeCoords (n + k)).toOpenPartialHomeomorph (cubeCoords (n + k)) with hν
  set tube : M.space × (Fin k → ℝ) → (Fin (n + k) → ℝ) := fun p => ν.symm (Ψ₀ (p.1, comp p.2)) with htube
  have hmem₂ : ∀ x a, (∃ Φ₀ : PartialDiffeomorph ((closedModel n).prod 𝓘(ℝ, Fin k → ℝ))
      𝓘(ℝ, Fin (n + k) → ℝ) (M.space × (Fin k → ℝ)) (Fin (n + k) → ℝ) ∞,
        (x, comp a) ∈ Φ₀.source ∧ EqOn Ψ₀ Φ₀ Φ₀.source) ∧ Ψ₀ (x, comp a) ∈ cubeInterior (n + k) :=
    fun x a => hsub₂ x _ (hcompn a)
  have hcube : ∀ x a, cubeCoords (n + k) (tube (x, a)) = Ψ₀ (x, comp a) := by
    intro x a
    have h := (hmem₂ x a).2
    have hr : Ψ₀ (x, comp a) ∈ range (cubeCoords (n + k)) := by
      have h2 : ∀ i, Ψ₀ (x, comp a) i ∈ range Real.sigmoid := fun i => by
        rw [Real.range_sigmoid]
        exact h i (mem_univ i)
      choose y hy using h2
      exact ⟨y, funext hy⟩
    exact (isOpenEmbedding_cubeCoords (n + k)).toOpenPartialHomeomorph_right_inv (cubeCoords (n + k)) hr
  have htubeinj : Injective tube := by
    rintro ⟨x, a⟩ ⟨y, b⟩ h
    have h2 : Ψ₀ (x, comp a) = Ψ₀ (y, comp b) := by rw [← hcube, ← hcube, h]
    obtain ⟨h7, h6⟩ := hinj₀ x y (comp a) (comp b) (hcompn a) (hcompn b) h2
    have h8 : a = b := by rw [← huc a, ← huc b, h6]
    exact Prod.ext h7 h8
  have htubed : IsLocalDiffeomorph ((closedModel n).prod 𝓘(ℝ, Fin k → ℝ)) 𝓘(ℝ, Fin (n + k) → ℝ) ∞
      tube := by
    intro p
    obtain ⟨x, a⟩ := p
    obtain ⟨Φ₀, hp, heq⟩ := (hmem₂ x a).1
    have hcompm : ContMDiff ((closedModel n).prod 𝓘(ℝ, Fin k → ℝ))
        ((closedModel n).prod 𝓘(ℝ, Fin k → ℝ)) ∞ (Prod.map (id : M.space → M.space) comp) :=
      contMDiff_id.prodMap hcomps.contMDiff
    have hcompd : Bijective (fderiv ℝ comp a) := by
      have hid : uncomp ∘ comp = id := funext huc
      have hud : DifferentiableAt ℝ uncomp (comp a) :=
        (huncompd _ (mem_range_self a)).differentiableAt h1
      have hc' := fderiv_comp a hud ((hcomps.differentiable h1) a)
      rw [hid, fderiv_id] at hc'
      have hinj : Injective (fderiv ℝ comp a) := fun y z h => by
        have hy := DFunLike.congr_fun hc' y
        have hz := DFunLike.congr_fun hc' z
        change y = fderiv ℝ uncomp (comp a) (fderiv ℝ comp a y) at hy
        change z = fderiv ℝ uncomp (comp a) (fderiv ℝ comp a z) at hz
        rw [hy, hz, h]
      exact ⟨hinj, (LinearMap.injective_iff_surjective
        (f := (fderiv ℝ comp a).toLinearMap)).mp hinj⟩
    have hΨ₀m : MDifferentiableAt ((closedModel n).prod 𝓘(ℝ, Fin k → ℝ)) 𝓘(ℝ, Fin (n + k) → ℝ) Ψ₀
        (x, comp a) := hΨ₀s.mdifferentiableAt h1
    have hΨ₀b : Bijective (mfderiv ((closedModel n).prod 𝓘(ℝ, Fin k → ℝ)) 𝓘(ℝ, Fin (n + k) → ℝ) Ψ₀
        (x, comp a)) :=
      ((isLocalDiffeomorphAt_of_eqOn Φ₀ hp heq).mfderivToContinuousLinearEquiv h1).bijective
    have hmap : Bijective (mfderiv ((closedModel n).prod 𝓘(ℝ, Fin k → ℝ))
        ((closedModel n).prod 𝓘(ℝ, Fin k → ℝ)) (Prod.map (id : M.space → M.space) comp)
        (x, a)) := by
      have e : mfderiv ((closedModel n).prod 𝓘(ℝ, Fin k → ℝ))
            ((closedModel n).prod 𝓘(ℝ, Fin k → ℝ)) (Prod.map (id : M.space → M.space) comp)
            (x, a) =
          (mfderiv (closedModel n) (closedModel n) (id : M.space → M.space) x).prodMap
            (mfderiv 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, Fin k → ℝ) comp a) :=
        mfderiv_prodMap mdifferentiableAt_id (hcomps.contMDiff.mdifferentiableAt h1)
      rw [e, mfderiv_id, mfderiv_eq_fderiv]
      exact Bijective.prodMap bijective_id hcompd
    have hνd : ContMDiffAt 𝓘(ℝ, Fin (n + k) → ℝ) 𝓘(ℝ, Fin (n + k) → ℝ) ∞ ν.symm (Ψ₀ (x, comp a)) := by
      refine ContDiffAt.contMDiffAt ?_
      have h2 : cubeCoords (n + k) (tube (x, a)) = Ψ₀ (x, comp a) := hcube x a
      rw [← h2]
      have hmem : cubeCoords (n + k) (tube (x, a)) ∈ ν.target := by
        rw [hν, IsOpenEmbedding.toOpenPartialHomeomorph_target]
        exact mem_range_self _
      have hl : ν.symm (cubeCoords (n + k) (tube (x, a))) = tube (x, a) :=
        (isOpenEmbedding_cubeCoords (n + k)).toOpenPartialHomeomorph_left_inv _
      refine ν.contDiffAt_symm (f₀' := (cubeCoordsDeriv (n + k) (tube (x, a))
        ).toContinuousLinearEquivOfDetNeZero (det_cubeCoordsDeriv_pos _ _).ne') hmem ?_ ?_
      · rw [hl]
        exact hasFDerivAt_cubeCoords _ _
      · rw [hl]
        exact (contDiff_cubeCoords _).contDiffAt
    set W₀ : Set (M.space × (Fin k → ℝ)) := univ
    have htubes : ContMDiff ((closedModel n).prod 𝓘(ℝ, Fin k → ℝ)) 𝓘(ℝ, Fin (n + k) → ℝ) ∞ tube := by
      intro q
      have hq : ContMDiffAt 𝓘(ℝ, Fin (n + k) → ℝ) 𝓘(ℝ, Fin (n + k) → ℝ) ∞ ν.symm (Ψ₀ (q.1, comp q.2)) := by
        refine ContDiffAt.contMDiffAt ?_
        rw [← hcube q.1 q.2]
        have hmem : cubeCoords (n + k) (tube (q.1, q.2)) ∈ ν.target := by
          rw [hν, IsOpenEmbedding.toOpenPartialHomeomorph_target]
          exact mem_range_self _
        have hl : ν.symm (cubeCoords (n + k) (tube (q.1, q.2))) = tube (q.1, q.2) :=
          (isOpenEmbedding_cubeCoords (n + k)).toOpenPartialHomeomorph_left_inv _
        refine ν.contDiffAt_symm (f₀' := (cubeCoordsDeriv (n + k) (tube (q.1, q.2))
          ).toContinuousLinearEquivOfDetNeZero (det_cubeCoordsDeriv_pos _ _).ne') hmem ?_ ?_
        · rw [hl]
          exact hasFDerivAt_cubeCoords _ _
        · rw [hl]
          exact (contDiff_cubeCoords _).contDiffAt
      exact hq.comp q ((hΨ₀s.comp (contMDiff_id.prodMap hcomps.contMDiff)) q)
    have hbij : Bijective (mfderiv ((closedModel n).prod 𝓘(ℝ, Fin k → ℝ)) 𝓘(ℝ, Fin (n + k) → ℝ) tube
        (x, a)) := by
      have he : cubeCoords (n + k) ∘ tube = Ψ₀ ∘ Prod.map (id : M.space → M.space) comp :=
        funext fun q => hcube q.1 q.2
      have hcd := (hasFDerivAt_cubeCoords (n + k) (tube (x, a))).hasMFDerivAt.comp (x, a)
        ((htubes.mdifferentiableAt h1 : MDifferentiableAt _ _ tube (x, a)).hasMFDerivAt)
      have h2 := mfderiv_comp (I' := (closedModel n).prod 𝓘(ℝ, Fin k → ℝ)) (x, a) (g := Ψ₀)
        (f := Prod.map (id : M.space → M.space) comp) hΨ₀m (hcompm.mdifferentiableAt h1)
      rw [← he, hcd.mfderiv] at h2
      set Dt : (Fin n → ℝ) × (Fin k → ℝ) →L[ℝ] (Fin (n + k) → ℝ) :=
        mfderiv ((closedModel n).prod 𝓘(ℝ, Fin k → ℝ)) 𝓘(ℝ, Fin (n + k) → ℝ) tube (x, a) with hDt
      have hcomb : Bijective fun y => cubeCoordsDeriv (n + k) (tube (x, a)) (Dt y) := by
        have e : (fun y => cubeCoordsDeriv (n + k) (tube (x, a)) (Dt y)) = fun y =>
            mfderiv ((closedModel n).prod 𝓘(ℝ, Fin k → ℝ)) 𝓘(ℝ, Fin (n + k) → ℝ) Ψ₀ (x, comp a)
              (mfderiv ((closedModel n).prod 𝓘(ℝ, Fin k → ℝ))
                ((closedModel n).prod 𝓘(ℝ, Fin k → ℝ))
                (Prod.map (id : M.space → M.space) comp) (x, a) y) :=
          funext fun y => DFunLike.congr_fun h2 y
        rw [e]
        exact hΨ₀b.comp hmap
      have hA' : Injective (cubeCoordsDeriv (n + k) (tube (x, a))) :=
        ((cubeCoordsDeriv (n + k) (tube (x, a))).toContinuousLinearEquivOfDetNeZero
          (det_cubeCoordsDeriv_pos _ _).ne').injective
      have hDi : Injective Dt := fun y z h => hcomb.1 (congrArg (cubeCoordsDeriv (n + k) _) h)
      have hdim : finrank ℝ ((Fin n → ℝ) × (Fin k → ℝ)) = finrank ℝ (Fin (n + k) → ℝ) := by
        rw [finrank_prod, finrank_fin_fun, finrank_fin_fun, finrank_fin_fun]
      exact ⟨hDi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim
        (f := Dt.toLinearMap)).mp hDi⟩
    obtain ⟨Φ', hΦ', -, heq'⟩ := exists_partialDiffeomorph_of_bijective_mfderiv _ isOpen_univ
      htubes.contMDiffOn (x, a) (mem_univ _) hbij
    exact isLocalDiffeomorphAt_of_eqOn Φ' hΦ' heq'
  obtain ⟨Fr, r, hFr'⟩ := exists_framedEmbedding_of_isSmoothOpenEmbedding M hn (by omega : 1 ≤ k)
    tube ⟨IsOpenEmbedding.of_continuous_injective_isOpenMap htubed.contMDiff.continuous htubeinj
      htubed.isOpenMap, htubed⟩
  have hcubeF : ∀ x a, Fr.cubeTube (x, a) = Ψ₀ (x, comp (r a)) := by
    intro x a
    change cubeCoords (n + k) (Fr.tube (x, a)) = _
    rw [hFr']
    exact hcube x (r a)
  exact ⟨comp, uncomp, r, Fr, hcompn, huc, hrange'o, huncompd, hcomp0, hcubeF⟩

end Framed

end Novikov.HomotopySphere
