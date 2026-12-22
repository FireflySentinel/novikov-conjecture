module

public import Novikov.HomotopySphere.EvenSurgery.Closing.CappedFrame
public import Novikov.HomotopySphere.EvenSurgery.Closing.TangentPlanes
public import Novikov.HomotopySphere.EvenSurgery.Closing.ClutchingBott

@[expose] public section

noncomputable section

open Set Function Metric Topology Matrix Novikov.PontryaginDef Novikov.ThomSpace Novikov.Serre
open Novikov.Serre.VectorK
open scoped Manifold ContDiff unitInterval

namespace Novikov.HomotopySphere.EvenSurgery.Closing

open SmoothCobordism (closedModel CompactManifold BoundaryParametrization HandleSphere
  IsSmoothOpenEmbedding)
open WallSurgery.Normal (ProjectionBundle StableFraming)

def collarProfile (r : ℝ) : I := projIcc 0 1 zero_le_one (2 - 4 * r)

theorem continuous_collarProfile : Continuous collarProfile := continuous_projIcc.comp
  (continuous_const.sub (continuous_const.mul continuous_id))

theorem collarProfile_of_lt {r : ℝ} (hr : r < 1 / 4) : collarProfile r = 1 :=
  projIcc_of_right_le _ (by linarith)

theorem collarProfile_one : collarProfile 1 = 0 := projIcc_of_le_left _ (by norm_num)

theorem exists_capped_collapse {n : ℕ} (hs : 0 < n)
    {M : CompactManifold.{0} (closedModel (n + 1))} (d : Disc M) {V : Type} [TopologicalSpace V]
    [CompactSpace V] [Nonempty V] {ι : V → M} (ιe : IsEmbedding ι)
    (ιr : range ι = (d.toFun '' ball 0 1)ᶜ)
    (i : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → V)
    (hi : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
      ι (i u) = d.toFun (u : EuclideanSpace ℝ (Fin (n + 1))))
    (ρ : C(HandleSphere (n + 1) × I, OnePoint (Fin (n + 1) → ℝ)))
    (hρ : ∀ x t, ρ (sphereCube n hs x, t) = cubeCollapse (n + 1) (Fin.snoc x t)) :
    ∃ cmap : C(M, OnePoint (Fin (n + 1) → ℝ)),
      (∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
        cmap (d.toFun y) = ρ (direction y, collarProfile ‖y‖)) ∧
      (∀ v, cmap (ι v) = OnePoint.infty) ∧
      (∀ u t, t = 0 ∨ t = 1 → ρ (u, t) = OnePoint.infty) ∧
      ∃ jj : (Fin (n + 1) → ℝ) → M, IsOpenEmbedding jj ∧ (∀ v, cmap (jj v) = v) ∧
        ∀ (x : M) (v : Fin (n + 1) → ℝ), cmap x = v → x = jj v := by
  have sρ : ∀ (u : HandleSphere (n + 1)) (t : I), t = 0 ∨ t = 1 →
      ρ (u, t) = OnePoint.infty := by
    intro u t ht
    obtain ⟨x, rfl⟩ := surjective_sphereCube hs u
    rw [hρ]
    exact cubeCollapse_boundary (snoc_mem_boundary (Or.inr ht))
  have near0 : ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (1 / 4) ∈ 𝓝 0 :=
    ball_mem_nhds _ (by norm_num)
  set cin : EuclideanSpace ℝ (Fin (n + 1)) → OnePoint (Fin (n + 1) → ℝ) :=
    fun y => ρ (direction y, collarProfile ‖y‖) with hcin
  have cinc : Continuous cin := by
    refine continuous_iff_continuousAt.mpr fun y => ?_
    by_cases hy : y = 0
    · subst hy
      have near : cin =ᶠ[𝓝 0] fun _ => OnePoint.infty := by
        filter_upwards [near0] with w hw
        exact sρ _ _ (Or.inr (collarProfile_of_lt (mem_ball_zero_iff.mp hw)))
      exact continuousAt_const.congr near.symm
    have dir : ContinuousAt (direction (n := n)) y :=
      contMDiffOn_direction.continuousOn.continuousAt (isOpen_compl_singleton.mem_nhds hy)
    exact ρ.continuous.continuousAt.comp
      (dir.prodMk (continuous_collarProfile.comp continuous_norm).continuousAt)
  have cagree : ∀ (u : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) (w : Unit),
      cin (u : EuclideanSpace ℝ (Fin (n + 1))) = OnePoint.infty := fun u _ => by
    refine sρ _ _ (Or.inl ?_)
    rw [mem_sphere_zero_iff_norm.mp u.2]
    exact collarProfile_one
  set cM : M → OnePoint (Fin (n + 1) → ℝ) := fun x =>
    glue d (fun p : _ × Unit => cin p.1) (fun _ : V × Unit => OnePoint.infty) ι (x, ())
    with hcM
  have cM_in : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
      cM (d.toFun y) = cin y := fun y hy => glue_inner d _ _ hy ()
  have cM_out : ∀ v, cM (ι v) = OnePoint.infty := fun v =>
    glue_outer d (fun p : _ × Unit => cin p.1) (fun _ : V × Unit => OnePoint.infty) ιe.injective
      ιr i hi cagree v ()
  have cMc : Continuous cM := by
    have glued : ContinuousOn (fun p : M × Unit =>
        glue d (fun p : _ × Unit => cin p.1) (fun _ : V × Unit => OnePoint.infty) ι p)
        (univ ×ˢ univ) := by
      refine continuousOn_glue d ι Unit (OnePoint (Fin (n + 1) → ℝ)) ιe ιr ?_ ?_
      · exact (cinc.comp continuous_fst).continuousOn.congr fun p hp => cM_in p.1 hp.1.1
      · exact continuousOn_const.congr fun p _ => cM_out p.1
    rw [univ_prod_univ, continuousOn_univ] at glued
    exact glued.comp (continuous_id.prodMk continuous_const)
  set cmap : C(M, OnePoint (Fin (n + 1) → ℝ)) := ⟨cM, cMc⟩ with hcmap
  refine ⟨cmap, cM_in, cM_out, sρ, ?_⟩
  set ra : ℝ → ℝ := fun t => (2 - (unitInterval.sigmoid t : ℝ)) / 4 with hra
  have ra_mem : ∀ t, ra t ∈ Ioo (1 / 4 : ℝ) (1 / 2) := by
    intro t
    have h : unitInterval.sigmoid t ∈ range unitInterval.sigmoid := mem_range_self _
    rw [unitInterval.range_sigmoid] at h
    have a : (0 : ℝ) < unitInterval.sigmoid t := h.1
    have b : (unitInterval.sigmoid t : ℝ) < 1 := h.2
    constructor
    · change 1 / 4 < (2 - (unitInterval.sigmoid t : ℝ)) / 4
      linarith
    · change (2 - (unitInterval.sigmoid t : ℝ)) / 4 < 1 / 2
      linarith
  set Y : (Fin (n + 1) → ℝ) → EuclideanSpace ℝ (Fin (n + 1)) := fun v =>
    ra (v (Fin.last _)) • ((sphereEquiv (n) hs
      ((Fin.init v : Fin (n) → ℝ) : OnePoint (Fin (n) → ℝ)) :
        HandleSphere (n + 1)) : EuclideanSpace ℝ (Fin (n + 1))) with hY
  have Ynorm : ∀ v, ‖Y v‖ = ra (v (Fin.last _)) := by
    intro v
    rw [hY]
    change ‖ra (v (Fin.last _)) • _‖ = _
    rw [norm_smul, Real.norm_of_nonneg (by linarith [(ra_mem (v (Fin.last _))).1]),
      mem_sphere_zero_iff_norm.mp (Subtype.prop _), mul_one]
  have Yball : ∀ v, Y v ∈ closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 := by
    intro v
    rw [mem_closedBall_zero_iff, Ynorm]
    linarith [(ra_mem (v (Fin.last _))).2]
  have Yopen : IsOpenEmbedding Y := by
    have split : IsOpenEmbedding fun v : Fin (n + 1) → ℝ =>
        ((Fin.init v : Fin (n) → ℝ), v (Fin.last _)) := by
      let E : (Fin (n + 1) → ℝ) ≃ₜ (Fin (n) → ℝ) × ℝ :=
        { toFun := fun v => (Fin.init v, v (Fin.last _))
          invFun := fun p => Fin.snoc p.1 p.2
          left_inv := fun v => Fin.snoc_init_self v
          right_inv := fun p => Prod.ext (Fin.init_snoc (α := fun _ => ℝ) _ _)
            (Fin.snoc_last (α := fun _ => ℝ) _ _)
          continuous_toFun := (continuous_pi fun a => continuous_apply a.castSucc).prodMk
            (continuous_apply _)
          continuous_invFun := Continuous.finSnoc (A := fun _ => ℝ) continuous_fst
            continuous_snd }
      exact E.isOpenEmbedding
    have sphere_part : IsOpenEmbedding fun z : Fin (n) → ℝ =>
        sphereEquiv (n) hs (z : OnePoint (Fin (n) → ℝ)) :=
      (sphereEquiv (n) hs).isOpenEmbedding.comp OnePoint.isOpenEmbedding_coe
    have radius : IsOpenEmbedding fun t : ℝ =>
        (⟨ra t, lt_trans (by norm_num) (ra_mem t).1⟩ : Ioi (0 : ℝ)) := by
      have sig : IsOpenEmbedding fun t : ℝ => (unitInterval.sigmoid t : ℝ) := by
        have a : IsOpenEmbedding fun x : Ioo (0 : ℝ) 1 => (x : ℝ) := isOpen_Ioo.isOpenEmbedding_subtypeVal
        have mem : ∀ t, (unitInterval.sigmoid t : ℝ) ∈ Ioo (0 : ℝ) 1 := fun t => by
          have h : unitInterval.sigmoid t ∈ range unitInterval.sigmoid := mem_range_self _
          rw [unitInterval.range_sigmoid] at h
          exact h
        have b : IsOpenEmbedding fun t : ℝ => (⟨_, mem t⟩ : Ioo (0 : ℝ) 1) := by
          refine IsOpenEmbedding.of_continuous_injective_isOpenMap
            ((continuous_subtype_val.comp Topology.isEmbedding_sigmoid.continuous).subtype_mk _)
            (fun x y h => Topology.isEmbedding_sigmoid.injective
              (Subtype.ext (congrArg (fun q : Ioo (0 : ℝ) 1 => (q : ℝ)) h))) fun U hU => ?_
          have o : IsOpen (unitInterval.sigmoid '' U) :=
            (IsOpenEmbedding.mk Topology.isEmbedding_sigmoid (by
              rw [unitInterval.range_sigmoid]
              exact isOpen_Ioo)).isOpenMap U hU
          obtain ⟨W, hW, e'⟩ := isOpen_induced_iff.1 o
          have image : (fun t : ℝ => (⟨_, mem t⟩ : Ioo (0 : ℝ) 1)) '' U =
              Subtype.val ⁻¹' W := by
            ext q
            constructor
            · rintro ⟨x, hx, rfl⟩
              have h : unitInterval.sigmoid x ∈ Subtype.val ⁻¹' W := by
                rw [e']
                exact mem_image_of_mem _ hx
              exact h
            · intro hq
              have h : (⟨q.1, q.2.1.le, q.2.2.le⟩ : I) ∈ unitInterval.sigmoid '' U := by
                rw [← e']
                exact hq
              obtain ⟨x, hx, hxt⟩ := h
              have value := congrArg Subtype.val hxt
              exact ⟨x, hx, Subtype.ext value⟩
          rw [image]
          exact hW.preimage continuous_subtype_val
        exact a.comp b
      have affine : IsOpenEmbedding fun x : ℝ => (2 - x) / 4 :=
        (((Homeomorph.subLeft (2 : ℝ)).trans
          (Homeomorph.mulRight₀ (4 : ℝ)⁻¹ (by norm_num))).isOpenEmbedding)
      have total_ : IsOpenEmbedding ra := affine.comp sig
      refine IsOpenEmbedding.of_continuous_injective_isOpenMap
        (total_.continuous.subtype_mk _)
        (fun x y h => total_.injective (congrArg (fun q : Ioi (0 : ℝ) => (q : ℝ)) h))
        fun U hU => ?_
      have e' : (fun t : ℝ => (⟨ra t, lt_trans (by norm_num) (ra_mem t).1⟩ : Ioi (0 : ℝ))) '' U =
          Subtype.val ⁻¹' (ra '' U) := by
        ext q
        constructor
        · rintro ⟨x, hx, rfl⟩
          exact ⟨x, hx, rfl⟩
        · rintro ⟨x, hx, h⟩
          exact ⟨x, hx, Subtype.ext h⟩
      rw [e']
      exact (total_.isOpenMap U hU).preimage continuous_subtype_val
    have polar : IsOpenEmbedding fun p : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ×
        Ioi (0 : ℝ) => (p.2 : ℝ) • (p.1 : EuclideanSpace ℝ (Fin (n + 1))) := by
      have a := (isOpen_compl_singleton (x := (0 : EuclideanSpace ℝ
        (Fin (n + 1))))).isOpenEmbedding_subtypeVal.comp
        (homeomorphUnitSphereProd (EuclideanSpace ℝ (Fin (n + 1)))).symm.isOpenEmbedding
      exact a
    exact polar.comp ((sphere_part.prodMap radius).comp split)
  set jj : (Fin (n + 1) → ℝ) → M := fun v => d.toFun (Y v) with hjj
  have jopen : IsOpenEmbedding jj := d.isSmoothOpenEmbedding.isOpenEmbedding.comp Yopen
  have cube_split : ∀ v : Fin (n + 1) → ℝ, cubeEmbedding (n + 1) v =
      Fin.snoc (cubeEmbedding (n) (Fin.init v)) (unitInterval.sigmoid (v (Fin.last _))) := by
    intro v
    funext a
    induction a using Fin.lastCases with
    | last => rw [Fin.snoc_last]; rfl
    | cast a => rw [Fin.snoc_castSucc]; rfl
  have cube_value : ∀ v : Fin (n + 1) → ℝ,
      cubeCollapse (n + 1) (cubeEmbedding (n + 1) v) = v := fun v => by
    change extend (cubeEmbedding (n + 1)) (fun x => (x : OnePoint (Fin (n + 1) → ℝ)))
      (fun _ => OnePoint.infty) (cubeEmbedding (n + 1) v) = v
    exact (isOpenEmbedding_cubeEmbedding (n + 1)).injective.extend_apply _ _ v
  have radius_value : ∀ t : ℝ, collarProfile (ra t) = unitInterval.sigmoid t := by
    intro t
    have e' : 2 - 4 * ra t = (unitInterval.sigmoid t : ℝ) := by
      change 2 - 4 * ((2 - (unitInterval.sigmoid t : ℝ)) / 4) = _
      ring
    change projIcc 0 1 zero_le_one (2 - 4 * ra t) = _
    rw [e', projIcc_val]
  have cj : ∀ v, cM (jj v) = (v : OnePoint (Fin (n + 1) → ℝ)) := by
    intro v
    change cM (d.toFun (Y v)) = _
    rw [cM_in _ (Yball v)]
    have dir : direction (Y v) = sphereCube (n) hs
        (cubeEmbedding (n) (Fin.init v)) := by
      rw [sphereCube_interior]
      exact direction_smul (lt_trans (by norm_num) (ra_mem _).1) _
    change ρ (direction (Y v), collarProfile ‖Y v‖) = _
    rw [dir, Ynorm, radius_value, hρ, ← cube_split, cube_value]
  have only : ∀ (x : M) (v : Fin (n + 1) → ℝ),
      cM x = (v : OnePoint (Fin (n + 1) → ℝ)) → x = jj v := by
    intro x v hx
    by_cases mem : x ∈ d.toFun '' ball 0 1
    swap
    · obtain ⟨w, rfl⟩ : x ∈ range ι := ιr ▸ mem
      rw [cM_out] at hx
      exact (OnePoint.infty_ne_coe v hx).elim
    obtain ⟨y, hy, rfl⟩ := mem
    rw [cM_in y (ball_subset_closedBall hy)] at hx
    obtain ⟨a, ha⟩ := surjective_sphereCube hs (direction y)
    change ρ (direction y, collarProfile ‖y‖) = _ at hx
    rw [← ha, hρ] at hx
    have inner : Fin.snoc a (collarProfile ‖y‖) ∈ range (cubeEmbedding (n + 1)) := by
      refine mem_range_cubeEmbedding fun b => ?_
      rw [cubeCollapse_boundary b] at hx
      exact OnePoint.infty_ne_coe v hx
    obtain ⟨w, hw⟩ := inner
    rw [← hw, cube_value] at hx
    have wv : w = v := OnePoint.coe_injective hx
    rw [wv, cube_split] at hw
    have parts := Fin.snoc_injective2 hw
    have radial : collarProfile ‖y‖ = unitInterval.sigmoid (v (Fin.last _)) := parts.2.symm
    have open_ : unitInterval.sigmoid (v (Fin.last _)) ∈ range unitInterval.sigmoid :=
      mem_range_self _
    rw [unitInterval.range_sigmoid] at open_
    have norm : ‖y‖ = ra (v (Fin.last _)) := by
      have p : (0 : ℝ) < unitInterval.sigmoid (v (Fin.last _)) := open_.1
      have q : (unitInterval.sigmoid (v (Fin.last _)) : ℝ) < 1 := open_.2
      have value : (collarProfile ‖y‖ : ℝ) = unitInterval.sigmoid (v (Fin.last _)) :=
        congrArg Subtype.val radial
      change (max 0 (min 1 (2 - 4 * ‖y‖)) : ℝ) = _ at value
      have inside : 2 - 4 * ‖y‖ = unitInterval.sigmoid (v (Fin.last _)) := by
        rcases le_total (2 - 4 * ‖y‖) 0 with h0 | h0
        · rw [min_eq_right (h0.trans zero_le_one), max_eq_left h0] at value
          linarith
        rcases le_total 1 (2 - 4 * ‖y‖) with h2 | h2
        · rw [min_eq_left h2, max_eq_right zero_le_one] at value
          linarith
        rwa [min_eq_right h2, max_eq_right h0] at value
      change ‖y‖ = (2 - (unitInterval.sigmoid (v (Fin.last _)) : ℝ)) / 4
      linarith
    have y0 : y ≠ 0 := by
      intro c0
      rw [c0, norm_zero] at norm
      linarith [(ra_mem (v (Fin.last _))).1]
    refine congrArg d.toFun ?_
    have e' : y = ‖y‖ • (direction y : EuclideanSpace ℝ (Fin (n + 1))) := by
      rw [coe_direction y0, smul_inv_smul₀ (norm_ne_zero_iff.mpr y0)]
    rw [e', norm, ← ha, ← parts.1, sphereCube_interior]
  exact ⟨jj, jopen, cj, only⟩

end Novikov.HomotopySphere.EvenSurgery.Closing
