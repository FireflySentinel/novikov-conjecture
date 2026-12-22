module

public import Novikov.WallSurgery.Tori.Normal.Grass
public import Novikov.WallSurgery.Tori.Normal.Embedding
public import Novikov.WallSurgery.Tori.CobordismNormal
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Geometry.Manifold.PartitionOfUnity

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace Filter Matrix Module
open scoped Manifold ContDiff unitInterval Topology.Homotopy

namespace Novikov.WallSurgery.Tori

open SmoothCobordism (HandleSphere)

theorem isUnit_of_injective_fibre {K : ℕ} {f : Fibre K →L[ℝ] Fibre K} (h : Injective f) :
    IsUnit f :=
  ⟨(LinearEquiv.ofInjectiveEndo f.toLinearMap h).toContinuousLinearEquiv.toUnit,
    ContinuousLinearMap.ext fun _ => rfl⟩

theorem exists_contDiff_dist_lt {k : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : EuclideanSpace ℝ (Fin k) → F} (hf : Continuous f) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : EuclideanSpace ℝ (Fin k) → F, ContDiff ℝ ∞ g ∧ ∀ v, dist (g v) (f v) < ε := by
  obtain ⟨g, hg⟩ := exists_contMDiffMap_forall_mem_convex_of_local
    𝓘(ℝ, EuclideanSpace ℝ (Fin k)) (n := (⊤ : ℕ∞)) (t := fun v => ball (f v) ε)
    (fun v => convex_ball _ _) fun v => by
      refine ⟨{w | dist (f v) (f w) < ε},
        (isOpen_lt (continuous_const.dist hf) continuous_const).mem_nhds (by simpa using hε),
        fun _ => f v, contMDiffOn_const, fun w hw => hw⟩
  exact ⟨g, g.contMDiff.contDiff, fun v => hg v⟩

theorem exists_frame_representative {k K m : ℕ} (P₀ : NormalGrass m K)
    (A₀ : Fibre K →L[ℝ] EuclideanSpace ℝ (Fin m)) (hA₀ : Function.Injective A₀)
    (hA₀P : ∀ w, Matrix.toEuclideanCLM (𝕜 := ℝ) P₀.1 (A₀ w) = A₀ w)
    (χ : Disc k ≃ₜ (Fin k → unitInterval))
    (hχ : ∀ u : Disc k, ‖(u : EuclideanSpace ℝ (Fin k))‖ = 1 ↔ χ u ∈ Cube.boundary (Fin k))
    (c : Ω^ (Fin k) (NormalGrass m K) P₀) :
    ∃ (γ : Twist k K) (γs : EuclideanSpace ℝ (Fin k) → (Fibre K →L[ℝ] Fibre K))
      (A : C(Disc k, Fibre K →L[ℝ] EuclideanSpace ℝ (Fin m))),
      ContDiff ℝ ∞ γs ∧ (∀ u : HandleSphere k, (γ u : Fibre K →L[ℝ] Fibre K) = γs u) ∧
      (∀ d, Function.Injective (A d)) ∧
      (∀ (d : Disc k) w, Matrix.toEuclideanCLM (𝕜 := ℝ)
          (c (χ (discPoint ((4 : ℝ) • (d : EuclideanSpace ℝ (Fin k)))))).1 (A d w) = A d w) ∧
      (∀ (d : Disc k) (u : HandleSphere k), 1 / 2 ≤ ‖(d : EuclideanSpace ℝ (Fin k))‖ →
        (d : EuclideanSpace ℝ (Fin k)) =
          ‖(d : EuclideanSpace ℝ (Fin k))‖ • (u : EuclideanSpace ℝ (Fin k)) →
        A d = A₀.comp (γs u)) := by
  have hop : Continuous fun M : Matrix (Fin m) (Fin m) ℝ =>
      Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) M :=
    LinearMap.continuous_of_finiteDimensional
      (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ)).toAlgEquiv.toLinearEquiv.toLinearMap
  set P : Disc k → EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) := fun d =>
    Matrix.toEuclideanCLM (𝕜 := ℝ)
      (c (χ (discPoint ((4 : ℝ) • (d : EuclideanSpace ℝ (Fin k)))))).1 with hP
  have hPc : Continuous P :=
    hop.comp (continuous_subtype_val.comp (c.1.continuous.comp (χ.continuous.comp
      (continuous_discPoint.comp (Continuous.const_smul continuous_subtype_val (4 : ℝ))))))
  have hPi : ∀ d v, P d (P d v) = P d v := by
    intro d v
    have h : P d * P d = P d := by
      rw [hP]
      dsimp only
      rw [← map_mul, (c _).2.2.1]
    exact DFunLike.congr_fun h v
  have hrank : ∀ M : Matrix (Fin m) (Fin m) ℝ, M.rank = K →
      finrank ℝ (LinearMap.range
        (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) M).toLinearMap) = K := by
    intro M hM
    have e : (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) M).toLinearMap =
        Matrix.toLin (EuclideanSpace.basisFun (Fin m) ℝ).toBasis
          (EuclideanSpace.basisFun (Fin m) ℝ).toBasis M := by
      rw [← Matrix.toEuclideanLin_eq_toLin_orthonormal]
      rfl
    rw [e, ← Matrix.rank_eq_finrank_range_toLin, hM]
  set z₀ : Disc k := ⟨0, mem_closedBall_self zero_le_one⟩ with hz₀
  set Q : C(unitInterval × Disc k, EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)) :=
    ⟨fun q => P (discPoint ((q.1 : ℝ) • (q.2 : EuclideanSpace ℝ (Fin k)))),
      hPc.comp (continuous_discPoint.comp ((continuous_subtype_val.comp continuous_fst).smul
        (continuous_subtype_val.comp continuous_snd)))⟩ with hQ
  obtain ⟨T, hT, -⟩ := exists_transport Q fun q v => hPi _ v
  have hQ0 : ∀ d, Q (0, d) = P z₀ := fun d => by
    change P _ = P z₀
    refine congrArg P (Subtype.ext ?_)
    change ((discPoint _ : Disc k) : EuclideanSpace ℝ (Fin k)) = 0
    rw [Icc.coe_zero, zero_smul, discPoint_of_le (by simp)]
  have hQ1 : ∀ d, Q (1, d) = P d := fun d => by
    change P _ = P d
    refine congrArg P (Subtype.ext ?_)
    rw [Icc.coe_one, one_smul, discPoint_of_le (norm_coe_disc_le d)]
  have hr0 : finrank ℝ (LinearMap.range (P z₀).toLinearMap) = K := hrank _ (c _).2.2.2
  set Ac : Fibre K ≃ₗ[ℝ] LinearMap.range (P z₀).toLinearMap :=
    LinearEquiv.ofFinrankEq _ _ (by rw [finrank_euclideanSpace_fin, hr0]) with hAc
  set Acl : Fibre K →L[ℝ] EuclideanSpace ℝ (Fin m) :=
    LinearMap.toContinuousLinearMap ((LinearMap.range (P z₀).toLinearMap).subtype.comp
      Ac.toLinearMap) with hAcl
  have hAclfix : ∀ w, P z₀ (Acl w) = Acl w := by
    intro w
    obtain ⟨v, hv⟩ := (Ac w).2
    change P z₀ (Ac w).1 = (Ac w).1
    rw [← hv]
    exact hPi z₀ v
  have hAcli : Injective Acl := fun a b h => Ac.injective (Subtype.ext h)
  set B : C(Disc k, Fibre K →L[ℝ] EuclideanSpace ℝ (Fin m)) :=
    ⟨fun d => (T d).comp Acl, T.continuous.clm_comp continuous_const⟩ with hB
  have hBfix : ∀ d w, P d (B d w) = B d w := by
    intro d w
    have h := (hT d).mapsTo (show Acl w ∈ {v | Q (0, d) v = v} by
      change Q (0, d) (Acl w) = Acl w
      rw [hQ0]
      exact hAclfix w)
    change Q (1, d) (B d w) = B d w at h
    rwa [hQ1] at h
  have hBi : ∀ d, Injective (B d) := by
    intro d a b h
    refine hAcli ((hT d).injOn ?_ ?_ h)
    · change Q (0, d) (Acl a) = Acl a
      rw [hQ0]
      exact hAclfix a
    · change Q (0, d) (Acl b) = Acl b
      rw [hQ0]
      exact hAclfix b
  obtain ⟨L, hL⟩ := (A₀ : Fibre K →ₗ[ℝ] EuclideanSpace ℝ (Fin m)).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 hA₀)
  set Lc : EuclideanSpace ℝ (Fin m) →L[ℝ] Fibre K := LinearMap.toContinuousLinearMap L with hLc
  have hLA : ∀ w, Lc (A₀ w) = w := fun w => DFunLike.congr_fun hL w
  have hfar : ∀ d : Disc k, 1 / 4 ≤ ‖(d : EuclideanSpace ℝ (Fin k))‖ → P d =
      Matrix.toEuclideanCLM (𝕜 := ℝ) P₀.1 := by
    intro d hd
    have h1 : ‖(discPoint ((4 : ℝ) • (d : EuclideanSpace ℝ (Fin k))) :
        EuclideanSpace ℝ (Fin k))‖ = 1 := by
      have h4 : ‖(4 : ℝ) • (d : EuclideanSpace ℝ (Fin k))‖ =
          4 * ‖(d : EuclideanSpace ℝ (Fin k))‖ := by
        rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
      have h5 : max 1 ‖(4 : ℝ) • (d : EuclideanSpace ℝ (Fin k))‖ =
          ‖(4 : ℝ) • (d : EuclideanSpace ℝ (Fin k))‖ := max_eq_right (by linarith)
      change ‖(max 1 ‖(4 : ℝ) • (d : EuclideanSpace ℝ (Fin k))‖)⁻¹ •
        ((4 : ℝ) • (d : EuclideanSpace ℝ (Fin k)))‖ = 1
      rw [h5, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀]
      rw [h4]
      intro h
      linarith
    have h2 := c.2 _ ((hχ _).1 h1)
    change Matrix.toEuclideanCLM (𝕜 := ℝ) (c _).1 = _
    rw [show c (χ (discPoint ((4 : ℝ) • (d : EuclideanSpace ℝ (Fin k))))) = P₀ from h2]
  have hrange : LinearMap.range (A₀ : Fibre K →ₗ[ℝ] EuclideanSpace ℝ (Fin m)) =
      LinearMap.range (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) P₀.1).toLinearMap := by
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · rintro _ ⟨w, rfl⟩
      exact ⟨A₀ w, hA₀P w⟩
    · rw [LinearMap.finrank_range_of_inj (f := (A₀ : Fibre K →ₗ[ℝ] EuclideanSpace ℝ (Fin m))) hA₀,
        finrank_euclideanSpace_fin, hrank _ P₀.2.2.2]
  have hAB : ∀ d : Disc k, 1 / 4 ≤ ‖(d : EuclideanSpace ℝ (Fin k))‖ → ∀ w,
      A₀ (Lc (B d w)) = B d w := by
    intro d hd w
    have h₁ : B d w ∈ LinearMap.range (A₀ : Fibre K →ₗ[ℝ] EuclideanSpace ℝ (Fin m)) := by
      rw [hrange]
      refine ⟨B d w, ?_⟩
      rw [← hfar d hd]
      exact hBfix d w
    obtain ⟨u, hu⟩ := h₁
    change A₀ u = B d w at hu
    rw [← hu, hLA]
  set arg : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k) := fun v =>
    (4 * max ‖v‖ (1 / 2))⁻¹ • v with harg
  have hargc : Continuous arg := by
    refine ((continuous_const.mul (continuous_norm.max continuous_const)).inv₀ fun v => ?_).smul
      continuous_id
    have : (0 : ℝ) < max ‖v‖ (1 / 2) := lt_max_of_lt_right (by norm_num)
    exact (mul_pos (by norm_num) this).ne'
  set Γ : EuclideanSpace ℝ (Fin k) → Fibre K →L[ℝ] Fibre K := fun v =>
    Lc.comp (B (discPoint (arg v))) with hΓ
  have hΓc : Continuous Γ :=
    continuous_const.clm_comp (B.continuous.comp (continuous_discPoint.comp hargc))
  have harg1 : ∀ v : EuclideanSpace ℝ (Fin k), ‖v‖ = 1 →
      (discPoint (arg v) : EuclideanSpace ℝ (Fin k)) = (4 : ℝ)⁻¹ • v := by
    intro v hv
    have h₁ : arg v = (4 : ℝ)⁻¹ • v := by
      rw [harg]
      dsimp only
      rw [hv, max_eq_left (by norm_num : (1 / 2 : ℝ) ≤ 1), mul_one]
    rw [h₁, discPoint_of_le]
    rw [norm_smul, hv, mul_one, Real.norm_of_nonneg (by norm_num)]
    norm_num
  have hn4 : ∀ v : EuclideanSpace ℝ (Fin k), ‖v‖ = 1 →
      1 / 4 ≤ ‖(discPoint (arg v) : EuclideanSpace ℝ (Fin k))‖ := by
    intro v hv
    rw [harg1 v hv, norm_smul, hv, mul_one, Real.norm_of_nonneg (by norm_num)]
    norm_num
  have hΓi : ∀ v : EuclideanSpace ℝ (Fin k), ‖v‖ = 1 → Injective (Γ v) := by
    intro v hv a b h
    refine hBi (discPoint (arg v)) ?_
    rw [← hAB _ (hn4 v hv) a, ← hAB _ (hn4 v hv) b]
    exact congrArg A₀ h
  set S : Set (Fibre K →L[ℝ] Fibre K) := Γ '' sphere 0 1 with hS
  have hSc : IsCompact S := (isCompact_sphere _ _).image hΓc
  have hSu : S ⊆ {f | IsUnit f} := by
    rintro _ ⟨v, hv, rfl⟩
    exact isUnit_of_injective_fibre (hΓi v (mem_sphere_zero_iff_norm.1 hv))
  obtain ⟨ε, hε, hth⟩ := hSc.exists_thickening_subset_open Units.isOpen hSu
  obtain ⟨γs, hγs, hγd⟩ := exists_contDiff_dist_lt hΓc hε
  have hseg : ∀ v : EuclideanSpace ℝ (Fin k), ‖v‖ = 1 → ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      IsUnit ((1 - t) • Γ v + t • γs v) := by
    intro v hv t ht0 ht1
    refine hth (mem_thickening_iff.2 ⟨Γ v, ⟨v, mem_sphere_zero_iff_norm.2 hv, rfl⟩, ?_⟩)
    have h := convex_ball (Γ v) ε (mem_ball_self hε) (mem_ball.2 (hγd v))
      (sub_nonneg.2 ht1) ht0 (by ring)
    exact mem_ball.1 h
  have hγu : ∀ u : HandleSphere k, IsUnit (γs u) := fun u => by
    have h := hseg u.1 (mem_sphere_zero_iff_norm.1 u.2) 1 zero_le_one le_rfl
    have e : (1 - (1 : ℝ)) • Γ u.1 + (1 : ℝ) • γs u.1 = γs u.1 :=
      ContinuousLinearMap.ext fun w => by simp
    rwa [e] at h
  have hγc : Continuous fun u : HandleSphere k => (hγu u).unit := by
    refine Units.continuous_iff.2 ⟨?_, ?_⟩
    · exact (hγs.continuous.comp continuous_subtype_val).congr fun u => (hγu u).unit_spec.symm
    · have h : Continuous fun u : HandleSphere k => Ring.inverse (γs u) := by
        refine continuous_iff_continuousAt.2 fun u => ?_
        have h₁ := NormedRing.inverse_continuousAt (hγu u).unit
        rw [(hγu u).unit_spec] at h₁
        exact h₁.comp (f := fun u : HandleSphere k => γs u)
          (hγs.continuous.comp continuous_subtype_val).continuousAt
      refine h.congr fun u => ?_
      conv_lhs => rw [← (hγu u).unit_spec]
      exact Ring.inverse_unit _
  set hat : Disc k → EuclideanSpace ℝ (Fin k) := fun d =>
    ‖(d : EuclideanSpace ℝ (Fin k))‖⁻¹ • (d : EuclideanSpace ℝ (Fin k)) with hhat
  set lam : Disc k → ℝ := fun d => min 1 (4 * ‖(d : EuclideanSpace ℝ (Fin k))‖ - 1) with hlam
  set hh : Disc k → Fibre K →L[ℝ] Fibre K := fun d =>
    (1 - lam d) • Γ (hat d) + lam d • γs (hat d) with hhh
  have hhat1 : ∀ d : Disc k, 1 / 4 ≤ ‖(d : EuclideanSpace ℝ (Fin k))‖ → ‖hat d‖ = 1 := by
    intro d hd
    rw [hhat]
    dsimp only
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀]
    intro h
    linarith
  have hhi : ∀ d : Disc k, 1 / 4 ≤ ‖(d : EuclideanSpace ℝ (Fin k))‖ → Injective (hh d) := by
    intro d hd
    have h₁ : 0 ≤ lam d := le_min zero_le_one (by linarith)
    obtain ⟨u, hu⟩ := hseg (hat d) (hhat1 d hd) (lam d) h₁ (min_le_left _ _)
    change Injective ((1 - lam d) • Γ (hat d) + lam d • γs (hat d))
    rw [← hu]
    intro a b hab
    have h := congrArg (fun w => (↑u⁻¹ : Fibre K →L[ℝ] Fibre K) w) hab
    have h₂ : ∀ w, (↑u⁻¹ : Fibre K →L[ℝ] Fibre K) ((u : Fibre K →L[ℝ] Fibre K) w) = w := fun w =>
      DFunLike.congr_fun u.inv_mul w
    rwa [h₂, h₂] at h
  classical
  set Af : Disc k → Fibre K →L[ℝ] EuclideanSpace ℝ (Fin m) := fun d =>
    if ‖(d : EuclideanSpace ℝ (Fin k))‖ ≤ 1 / 4 then B d else A₀.comp (hh d) with hAf
  have hglue : ∀ d : Disc k, ‖(d : EuclideanSpace ℝ (Fin k))‖ = 1 / 4 → B d = A₀.comp (hh d) := by
    intro d hd
    have h₁ : lam d = 0 := by
      rw [hlam]
      dsimp only
      rw [hd]
      norm_num
    have h₂ : discPoint (arg (hat d)) = d := by
      refine Subtype.ext ?_
      rw [harg1 _ (hhat1 d hd.ge), hhat]
      dsimp only
      rw [smul_smul, hd]
      norm_num
    have h₃ : hh d = Γ (hat d) := by
      refine ContinuousLinearMap.ext fun w => ?_
      rw [hhh]
      dsimp only
      rw [h₁]
      simp
    refine ContinuousLinearMap.ext fun w => ?_
    change B d w = A₀ (hh d w)
    rw [h₃, hΓ]
    dsimp only
    rw [h₂]
    exact (hAB d hd.ge w).symm
  have hAc' : Continuous Af := by
    have hn : Continuous fun d : Disc k => ‖(d : EuclideanSpace ℝ (Fin k))‖ :=
      continuous_norm.comp continuous_subtype_val
    refine continuous_if_le hn continuous_const B.continuous.continuousOn ?_ hglue
    rw [continuousOn_iff_continuous_domRestrict]
    set s := {d : Disc k | 1 / 4 ≤ ‖(d : EuclideanSpace ℝ (Fin k))‖} with hs
    have hv : Continuous fun d : s => (d.1 : EuclideanSpace ℝ (Fin k)) :=
      continuous_subtype_val.comp continuous_subtype_val
    have hhc : Continuous fun d : s => hat d.1 := by
      refine (hv.norm.inv₀ fun d h => ?_).smul hv
      have h₁ : 1 / 4 ≤ ‖(d.1 : EuclideanSpace ℝ (Fin k))‖ := d.2
      linarith
    have hlc : Continuous fun d : s => lam d.1 :=
      continuous_const.min ((continuous_const.mul hv.norm).sub continuous_const)
    exact continuous_const.clm_comp (((continuous_const.sub hlc).smul (hΓc.comp hhc)).add
      (hlc.smul (hγs.continuous.comp hhc)))
  refine ⟨⟨fun u => (hγu u).unit, hγc⟩, γs, ⟨Af, hAc'⟩, hγs, fun u => (hγu u).unit_spec,
    fun d => ?_, fun d w => ?_, fun d u hd hdu => ?_⟩
  · change Injective (Af d)
    rw [hAf]
    dsimp only
    split_ifs with h
    · exact hBi d
    · exact hA₀.comp (hhi d (not_le.1 h).le)
  · change P d (Af d w) = Af d w
    rw [hAf]
    dsimp only
    split_ifs with h
    · exact hBfix d w
    · rw [hfar d (not_le.1 h).le]
      exact hA₀P _
  · change Af d = A₀.comp (γs u)
    have h₁ : ¬‖(d : EuclideanSpace ℝ (Fin k))‖ ≤ 1 / 4 := by
      intro h
      linarith
    have h₂ : lam d = 1 := by
      rw [hlam]
      exact min_eq_left (by linarith)
    have h₃ : hat d = u := by
      rw [hhat]
      dsimp only
      conv_lhs => arg 2; rw [hdu]
      rw [inv_smul_smul₀]
      intro h
      linarith
    have h₄ : hh d = γs u := by
      refine ContinuousLinearMap.ext fun w => ?_
      rw [hhh]
      dsimp only
      rw [h₂, h₃]
      simp
    rw [hAf]
    dsimp only
    rw [ite_eq_right h₁, h₄]

end Novikov.WallSurgery.Tori
