module

public import Novikov.HomotopySphere.Framed.Obstruction.Gauss
public import Novikov.HomotopySphere.SphereLemmas
public import Novikov.HomotopySphere.Framed.Parallelizable.NormalFrame

@[expose] public section

noncomputable section

open Matrix Function Set Topology Filter Bundle Module Metric
open scoped Manifold ContDiff

namespace Novikov.HomotopySphere

universe u

open SmoothCobordism (closedModel)

variable {n : ℕ} {M : OrientedHomotopySphere.{u} n}

theorem isSParallelizable_of_range_eq {q : ℕ} (hn : 1 ≤ n)
    (D : GaussDatum (closedModel n) M.space 1 q)
    (E : M.space → EuclideanSpace ℝ (Fin (n+1)) →L[ℝ] (Fin q → ℝ)) (hE : Continuous E)
    (hEi : ∀ x, Injective (E x)) (hr : ∀ x, range (E x) = range (D.toFun x)) :
    IsSParallelizable M.toCompactManifold := by
  set e := EuclideanSpace.equiv (Fin q) ℝ with he
  set E' : M.space → EuclideanSpace ℝ (Fin (n+1)) →L[ℝ] EuclideanSpace ℝ (Fin q) := fun x =>
    (e.symm : (Fin q → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin q)).comp (E x) with hE'
  have hE'c : Continuous E' := continuous_const.clm_comp hE
  have hE'i : ∀ x, Injective (E' x) := fun x => e.symm.injective.comp (hEi x)
  set LE : M.space → EuclideanSpace ℝ (Fin q) →L[ℝ] EuclideanSpace ℝ (Fin (n+1)) := fun x =>
    Framed.leftInverseMap (E' x) with hLE
  have hLEc : Continuous LE := by
    rw [← continuousOn_univ]
    exact Framed.continuousOn_leftInverseMap hE'c.continuousOn fun x _ => hE'i x
  set split : EuclideanSpace ℝ (Fin (n+1)) ≃L[ℝ] (Fin n → ℝ) × ℝ :=
    ContinuousLinearEquiv.ofFinrankEq (by
      rw [finrank_euclideanSpace_fin, finrank_prod, finrank_fin_fun, finrank_self]) with hsplit
  set one : ℝ →L[ℝ] (Fin 1 → ℝ) :=
    ContinuousLinearMap.pi fun _ => ContinuousLinearMap.id ℝ ℝ with hone
  have hone0 : ∀ w : Fin 1 → ℝ, one (w 0) = w := fun w =>
    funext fun i => congrArg w (Subsingleton.elim 0 i)
  have hmem : ∀ x z, e.symm (D.toFun x z) = E' x (LE x (e.symm (D.toFun x z))) := by
    intro x z
    have h1 : D.toFun x z ∈ range (E x) := by
      rw [hr]
      exact mem_range_self z
    obtain ⟨y, hy⟩ := h1
    have h2 : e.symm (D.toFun x z) = E' x y := by
      rw [← hy]
      rfl
    rw [h2, hLE]
    dsimp only
    rw [Framed.leftInverseMap_apply_self (hE'i x)]
  have hsurj : ∀ x y, ∃ z, D.toFun x z = E x y := by
    intro x y
    have h1 : E x y ∈ range (D.toFun x) := by
      rw [← hr]
      exact mem_range_self y
    exact h1
  choose bz hbz using hsurj
  set fw : TangentBundle (closedModel n) M.space × ℝ → M.space × ((Fin n → ℝ) × ℝ) := fun p =>
    (p.1.proj, split (LE p.1.proj (e.symm (D.toFun p.1.proj (p.1.2, one p.2))))) with hfw
  set bw : M.space × ((Fin n → ℝ) × ℝ) → TangentBundle (closedModel n) M.space × ℝ := fun p =>
    (⟨p.1, (bz p.1 (split.symm p.2)).1⟩, (bz p.1 (split.symm p.2)).2 0) with hbw
  have hfwbw : ∀ p, fw (bw p) = p := by
    rintro ⟨x, y⟩
    refine Prod.ext rfl ?_
    change split (LE x (e.symm (D.toFun x ((bz x (split.symm y)).1,
      one ((bz x (split.symm y)).2 0))))) = y
    rw [hone0, Prod.mk.eta, hbz]
    change split (LE x (E' x (split.symm y))) = y
    rw [hLE]
    dsimp only
    rw [Framed.leftInverseMap_apply_self (hE'i x), ContinuousLinearEquiv.apply_symm_apply]
  have hbwfw : ∀ p, bw (fw p) = p := by
    rintro ⟨⟨x, v⟩, t⟩
    have h2 : bz x (split.symm (split (LE x (e.symm (D.toFun x (v, one t)))))) = (v, one t) := by
      refine D.injective x ?_
      rw [hbz, ContinuousLinearEquiv.symm_apply_apply]
      exact (e.symm.injective (hmem x (v, one t))).symm
    change ((⟨x, (bz x (split.symm (split (LE x (e.symm (D.toFun x (v, one t))))))).1⟩ :
        TangentBundle (closedModel n) M.space),
      (bz x (split.symm (split (LE x (e.symm (D.toFun x (v, one t))))))).2 0) = (⟨x, v⟩, t)
    rw [h2]
    rfl
  have hfwc : Continuous fw := by
    have hpr : Continuous fun p : TangentBundle (closedModel n) M.space × ℝ => p.1.proj :=
      (FiberBundle.continuous_proj (Fin n → ℝ) (TangentSpace (closedModel n))).comp continuous_fst
    have hD : Continuous fun p : TangentBundle (closedModel n) M.space × ℝ =>
        D.toFun p.1.proj (p.1.2, one p.2) := by
      have hw : Continuous fun p : TangentBundle (closedModel n) M.space × ℝ => one p.2 :=
        one.continuous.comp continuous_snd
      exact D.continuous_toFun.comp (continuous_fst.prodMk hw)
    exact hpr.prodMk (split.continuous.comp
      ((hLEc.comp hpr).clm_apply (e.symm.continuous.comp hD)))
  have hbwc : Continuous bw := by
    refine continuous_iff_continuousAt.2 fun p₀ => ?_
    obtain ⟨hφ, hx₀, -, -⟩ := positiveChart_spec M hn p₀.1
    set φ := positiveChart M hn p₀.1 with hφd
    set U : Set (M.space × ((Fin n → ℝ) × ℝ)) := Prod.fst ⁻¹' φ.source with hU
    have hUo : IsOpen U := φ.open_source.preimage continuous_fst
    set B : M.space → Matrix (Fin q) (Fin (n+1)) ℝ := fun x => D.chartMatrix M φ x with hB
    set LB : M.space → Matrix (Fin (n+1)) (Fin q) ℝ := fun x =>
      ((B x).transpose * B x)⁻¹ * (B x).transpose with hLB
    have hBc : ContinuousOn B φ.source := by
      have h := continuousOn_chartMatrix (T := Unit) (fun _ => D)
        (D.continuous_toFun.comp continuous_snd) hφ
      have h1 : ContinuousOn (fun x : M.space => ((), x)) φ.source :=
        continuousOn_const.prodMk continuousOn_id
      have h2 : MapsTo (fun x : M.space => ((), x)) φ.source (univ ×ˢ φ.source) :=
        fun x hx => ⟨mem_univ _, hx⟩
      exact h.comp h1 h2
    have hBi : ∀ x ∈ φ.source, Injective (B x).mulVec := fun x hx =>
      injective_chartMatrix D hφ hx
    have hLBc : ContinuousOn LB φ.source := by
      rw [continuousOn_iff_continuous_domRestrict] at hBc ⊢
      set B' : φ.source → Matrix (Fin q) (Fin (n+1)) ℝ := fun x => B x.1 with hB'
      have hG : Continuous fun x => (B' x).transpose * B' x := hBc.matrix_transpose.matrix_mul hBc
      have hi : Continuous fun x => ((B' x).transpose * B' x)⁻¹ := by
        simp only [Matrix.inv_def, Ring.inverse_eq_inv']
        exact (hG.matrix_det.inv₀ fun x =>
          det_transpose_mul_self_ne_zero (hBi x.1 x.2)).smul hG.matrix_adjugate
      exact hi.matrix_mul hBc.matrix_transpose
    set z : M.space × ((Fin n → ℝ) × ℝ) → (Fin n → ℝ) × (Fin 1 → ℝ) := fun p =>
      (appendEquiv n 1).symm (LB p.1 *ᵥ E p.1 (split.symm p.2)) with hz
    have huc : Continuous fun p : M.space × ((Fin n → ℝ) × ℝ) => E p.1 (split.symm p.2) :=
      (hE.comp continuous_fst).clm_apply (split.symm.continuous.comp continuous_snd)
    have hzc : ContinuousOn z U := by
      have h2 : ContinuousOn (fun p : M.space × ((Fin n → ℝ) × ℝ) => LB p.1) U :=
        hLBc.comp continuous_fst.continuousOn fun p hp => hp
      have h3 : ContinuousOn (fun p => LB p.1 *ᵥ E p.1 (split.symm p.2)) U := by
        refine continuousOn_iff_continuous_domRestrict.2 ?_
        exact (continuousOn_iff_continuous_domRestrict.1 h2).matrix_mulVec
          (huc.comp continuous_subtype_val)
      exact (appendEquiv n 1).symm.continuous.comp_continuousOn h3
    have hzeq : ∀ p ∈ U, (chartInverseDeriv M φ p.1 (z p).1 = (bz p.1 (split.symm p.2)).1) ∧
        (z p).2 = (bz p.1 (split.symm p.2)).2 := by
      intro p hp
      set b := bz p.1 (split.symm p.2) with hb
      obtain ⟨v₁, hv₁⟩ : ∃ v₁ : Fin n → ℝ, chartInverseDeriv M φ p.1 v₁ = b.1 :=
        (LinearMap.injective_iff_surjective
          (f := (chartInverseDeriv M φ p.1).toLinearMap)).1 (injective_chartInverseDeriv hφ hp) b.1
      set w := appendEquiv n 1 (v₁, b.2) with hw
      have hBw : B p.1 *ᵥ w = E p.1 (split.symm p.2) := by
        unfold B GaussDatum.chartMatrix
        rw [LinearMap.toMatrix'_mulVec]
        change D.toFun p.1 (chartInverseDeriv M φ p.1 ((appendEquiv n 1).symm w).1,
          ((appendEquiv n 1).symm w).2) = _
        rw [hw, ContinuousLinearEquiv.symm_apply_apply]
        dsimp only
        rw [hv₁]
        exact hbz _ _
      have hzw : z p = (v₁, b.2) := by
        have h2 : LB p.1 *ᵥ E p.1 (split.symm p.2) = w := by
          rw [← hBw, mulVec_mulVec, hLB]
          dsimp only
          rw [Matrix.mul_assoc, nonsing_inv_mul _ (det_transpose_mul_self_ne_zero
            (hBi p.1 hp)).isUnit, one_mulVec]
        change (appendEquiv n 1).symm (LB p.1 *ᵥ _) = _
        rw [h2, hw, ContinuousLinearEquiv.symm_apply_apply]
      rw [hzw]
      exact ⟨hv₁, rfl⟩
    have hsec : ContinuousOn (fun p : M.space × (Fin n → ℝ) =>
        (⟨p.1, chartInverseDeriv M φ p.1 p.2⟩ : TangentBundle (closedModel n) M.space))
        (Prod.fst ⁻¹' φ.source) := by
      have htm := (contMDiffOn_symm_of_mem_maximalAtlas hφ).continuousOn_tangentMapWithin
        (mod_cast le_top) φ.open_target.uniqueMDiffOn
      set et := tangentBundleModelSpaceHomeomorph 𝓘(ℝ, Fin n → ℝ) with het
      have hpair : ContinuousOn (fun p : M.space × (Fin n → ℝ) => et.symm (φ p.1, p.2))
          (Prod.fst ⁻¹' φ.source) :=
        et.symm.continuous.comp_continuousOn
          ((φ.continuousOn.comp continuous_fst.continuousOn fun p hp => hp).prodMk
            continuous_snd.continuousOn)
      have h2 := htm.comp hpair fun p hp => show φ p.1 ∈ φ.target from φ.map_source hp
      refine h2.congr fun p hp => ?_
      have h3 : mfderivWithin 𝓘(ℝ, Fin n → ℝ) (closedModel n) φ.symm φ.target (φ p.1) =
          mfderiv 𝓘(ℝ, Fin n → ℝ) (closedModel n) φ.symm (φ p.1) :=
        mfderivWithin_of_isOpen φ.open_target (φ.map_source hp)
      refine TotalSpace.ext (φ.left_inv hp).symm (heq_of_eq ?_)
      exact (DFunLike.congr_fun h3 p.2).symm
    have hres : ContinuousOn bw U := by
      have h2 : ContinuousOn (fun p => ((⟨p.1, chartInverseDeriv M φ p.1 (z p).1⟩ :
          TangentBundle (closedModel n) M.space), (z p).2 0)) U := by
        refine (hsec.comp (continuous_fst.continuousOn.prodMk hzc.fst) fun p hp => hp).prodMk ?_
        exact (continuous_apply 0).comp_continuousOn hzc.snd
      refine h2.congr fun p hp => ?_
      obtain ⟨h3, h4⟩ := hzeq p hp
      exact Prod.ext (congrArg (fun v : Fin n → ℝ =>
        (⟨p.1, v⟩ : TangentBundle (closedModel n) M.space)) h3.symm) (congrFun h4 0).symm
    exact hres.continuousAt (hUo.mem_nhds hx₀)
  refine ⟨⟨⟨fw, bw, hbwfw, hfwbw⟩, hfwc, hbwc⟩, fun _ => rfl, fun x => ?_⟩
  exact (((split : EuclideanSpace ℝ (Fin (n+1)) →L[ℝ] (Fin n → ℝ) × ℝ).comp
    ((LE x).comp ((e.symm : (Fin q → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin q)).comp
      ((D.toFun x).comp ((ContinuousLinearMap.id ℝ (Fin n → ℝ)).prodMap one))))
    )).toLinearMap.isLinear

end Novikov.HomotopySphere
