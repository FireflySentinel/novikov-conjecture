module

public import Novikov.HomotopySphere.PontryaginThom
public import Novikov.HomotopySphere.Framed.Collapse

@[expose] public section

noncomputable section

open Set Function Metric Topology Filter
open scoped Manifold ContDiff unitInterval Topology.Homotopy

namespace Novikov.HomotopySphere

universe u

open SmoothCobordism (closedModel IsSmoothOpenEmbedding)

def cubeCoords (N : ℕ) (z : Fin N → ℝ) : Fin N → ℝ := fun i => Real.sigmoid (z i)

theorem contDiff_cubeCoords (N : ℕ) : ContDiff ℝ ∞ (cubeCoords N) :=
  contDiff_pi.2 fun i => (contDiff_sigmoid.of_le le_top).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => ℝ) i).contDiff

theorem cubeCoords_injective (N : ℕ) : Injective (cubeCoords N) := fun _ _ h =>
  funext fun i => Real.sigmoid_injective (congrFun h i)

theorem isOpenEmbedding_cubeCoords (N : ℕ) : IsOpenEmbedding (cubeCoords N) := by
  have h : IsOpenEmbedding Real.sigmoid :=
    ⟨IsEmbedding.subtypeVal.comp isEmbedding_sigmoid, by
      rw [Real.range_sigmoid]
      exact isOpen_Ioo⟩
  exact IsOpenEmbedding.piMap fun _ => h

theorem cubeCoords_mem_cubeInterior (N : ℕ) (z : Fin N → ℝ) :
    cubeCoords N z ∈ Framed.cubeInterior N :=
  fun i _ => ⟨Real.sigmoid_pos (z i), Real.sigmoid_lt_one (z i)⟩

def cubeCoordsDeriv (N : ℕ) (z : Fin N → ℝ) : (Fin N → ℝ) →L[ℝ] (Fin N → ℝ) :=
  ContinuousLinearMap.pi fun i =>
    (Real.sigmoid (z i) * (1 - Real.sigmoid (z i))) •
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => ℝ) i

theorem hasFDerivAt_cubeCoords (N : ℕ) (z : Fin N → ℝ) :
    HasFDerivAt (cubeCoords N) (cubeCoordsDeriv N z) z :=
  hasFDerivAt_pi.2 fun i =>
    (Real.hasDerivAt_sigmoid (z i)).comp_hasFDerivAt (f := fun w : Fin N → ℝ => w i) z
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => ℝ) i).hasFDerivAt

theorem det_cubeCoordsDeriv_pos (N : ℕ) (z : Fin N → ℝ) : 0 < (cubeCoordsDeriv N z).det := by
  have h : LinearMap.toMatrix' (cubeCoordsDeriv N z).toLinearMap =
      Matrix.diagonal fun i => Real.sigmoid (z i) * (1 - Real.sigmoid (z i)) := by
    ext i j
    rw [LinearMap.toMatrix'_apply, Matrix.diagonal_apply]
    change (Real.sigmoid (z i) * (1 - Real.sigmoid (z i))) * (Pi.single j 1 : Fin N → ℝ) i = _
    by_cases h : i = j
    · subst h
      simp
    · simp [h]
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix', h, Matrix.det_diagonal]
  exact Finset.prod_pos fun i _ =>
    mul_pos (Real.sigmoid_pos _) (sub_pos.2 (Real.sigmoid_lt_one _))

namespace OrientedHomotopySphere

variable {n : ℕ} (M : OrientedHomotopySphere.{u} n)

instance : Nonempty M.space := by
  obtain ⟨e⟩ := M.homotopyEquivSphere
  have : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
    (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
  exact ⟨e.invFun (Classical.arbitrary _)⟩

end OrientedHomotopySphere

namespace FramedEmbedding

variable {n k : ℕ} {M : OrientedHomotopySphere.{u} n} (F : FramedEmbedding M k)

def cubeTube (p : M.space × (Fin k → ℝ)) : Fin (n + k) → ℝ := cubeCoords (n + k) (F.tube p)

theorem isOpenEmbedding_cubeTube : IsOpenEmbedding F.cubeTube :=
  (isOpenEmbedding_cubeCoords _).comp F.isSmoothOpenEmbedding.isOpenEmbedding

theorem contMDiff_cubeTube : ContMDiff ((closedModel n).prod 𝓘(ℝ, Fin k → ℝ))
    𝓘(ℝ, Fin (n + k) → ℝ) ∞ F.cubeTube :=
  (contDiff_cubeCoords _).contMDiff.comp F.isSmoothOpenEmbedding.isLocalDiffeomorph.contMDiff

def cubeChart : OpenPartialHomeomorph (M.space × (Fin k → ℝ)) (Fin (n + k) → ℝ) :=
  F.isOpenEmbedding_cubeTube.toOpenPartialHomeomorph F.cubeTube

theorem cubeChart_symm_cubeTube (p : M.space × (Fin k → ℝ)) :
    F.cubeChart.symm (F.cubeTube p) = p :=
  F.isOpenEmbedding_cubeTube.toOpenPartialHomeomorph_left_inv F.cubeTube

theorem cubeTube_cubeChart_symm {y : Fin (n + k) → ℝ} (hy : y ∈ range F.cubeTube) :
    F.cubeTube (F.cubeChart.symm y) = y :=
  F.isOpenEmbedding_cubeTube.toOpenPartialHomeomorph_right_inv F.cubeTube hy

theorem continuousOn_cubeChart_symm : ContinuousOn F.cubeChart.symm (range F.cubeTube) := by
  refine F.cubeChart.continuousOn_symm.mono ?_
  rw [cubeChart, IsOpenEmbedding.toOpenPartialHomeomorph_target]

def datum : Framed.Datum (n + k) k where
  dom := range F.cubeTube
  isOpen_dom := F.isOpenEmbedding_cubeTube.isOpen_range
  dom_subset := by
    rintro _ ⟨p, rfl⟩
    exact cubeCoords_mem_cubeInterior _ _
  map y := (F.cubeChart.symm y).2
  continuousOn_map := continuous_snd.comp_continuousOn F.continuousOn_cubeChart_symm
  isCompact_zeros := by
    have h : {y | y ∈ range F.cubeTube ∧ (F.cubeChart.symm y).2 = 0} =
        range fun x : M.space => F.cubeTube (x, 0) := by
      ext y
      constructor
      · rintro ⟨hy, h0⟩
        refine ⟨(F.cubeChart.symm y).1, ?_⟩
        change F.cubeTube ((F.cubeChart.symm y).1, 0) = y
        rw [← h0]
        exact F.cubeTube_cubeChart_symm hy
      · rintro ⟨x, rfl⟩
        refine ⟨mem_range_self _, ?_⟩
        rw [F.cubeChart_symm_cubeTube]
    rw [h]
    exact isCompact_range (F.isOpenEmbedding_cubeTube.continuous.comp
      (continuous_id.prodMk continuous_const))

theorem datum_map_cubeTube (p : M.space × (Fin k → ℝ)) : F.datum.map (F.cubeTube p) = p.2 :=
  congrArg Prod.snd (F.cubeChart_symm_cubeTube p)

theorem datum_zeros : F.datum.zeros = range fun x : M.space => F.cubeTube (x, 0) := by
  ext y
  constructor
  · rintro ⟨⟨p, rfl⟩, h0⟩
    rw [datum_map_cubeTube] at h0
    exact ⟨p.1, congrArg F.cubeTube (Prod.ext rfl h0.symm)⟩
  · rintro ⟨x, rfl⟩
    exact ⟨mem_range_self _, F.datum_map_cubeTube (x, 0)⟩

theorem contDiffOn_datum_map : ContDiffOn ℝ ∞ F.datum.map F.datum.dom := by
  rintro _ ⟨p, rfl⟩
  have h := F.isSmoothOpenEmbedding.isLocalDiffeomorph p
  set z := F.tube p with hz
  have hs : ContMDiffAt 𝓘(ℝ, Fin (n + k) → ℝ) 𝓘(ℝ, Fin k → ℝ) ∞
      (fun w => (h.localInverse w).2) z :=
    contMDiff_snd.contMDiffAt.comp z h.contMDiffAt_localInverse
  have hs' : ContDiffAt ℝ ∞ (fun w => (h.localInverse w).2) z := hs.contDiffAt
  set c := (isOpenEmbedding_cubeCoords (n + k)).toOpenPartialHomeomorph (cubeCoords (n + k))
    with hc
  have hcsymm : ContDiffAt ℝ ∞ c.symm (cubeCoords (n + k) z) := by
    have hmem : cubeCoords (n + k) z ∈ c.target := by
      rw [hc, IsOpenEmbedding.toOpenPartialHomeomorph_target]
      exact mem_range_self _
    have hl : c.symm (cubeCoords (n + k) z) = z :=
      (isOpenEmbedding_cubeCoords (n + k)).toOpenPartialHomeomorph_left_inv _
    have hdet : (cubeCoordsDeriv (n + k) z).det ≠ 0 := (det_cubeCoordsDeriv_pos _ _).ne'
    refine c.contDiffAt_symm (f₀' := (cubeCoordsDeriv (n + k) z).toContinuousLinearEquivOfDetNeZero
      hdet) hmem ?_ ?_
    · rw [hl]
      exact hasFDerivAt_cubeCoords _ _
    · rw [hl]
      exact (contDiff_cubeCoords _).contDiffAt
  have hl : c.symm (cubeCoords (n + k) z) = z :=
    (isOpenEmbedding_cubeCoords (n + k)).toOpenPartialHomeomorph_left_inv _
  have hcomp : ContDiffAt ℝ ∞ (fun y => (h.localInverse (c.symm y)).2)
      (cubeCoords (n + k) z) := by
    refine ContDiffAt.comp (g := fun w => (h.localInverse w).2) _ ?_ hcsymm
    rw [hl]
    exact hs'
  refine (hcomp.congr_of_eventuallyEq ?_).contDiffWithinAt
  have himage : F.cubeTube '' h.localInverse.target ∈ 𝓝 (F.cubeTube p) :=
    (F.isOpenEmbedding_cubeTube.isOpenMap _ h.localInverse.open_target).mem_nhds
      (mem_image_of_mem _ h.localInverse_mem_target)
  filter_upwards [himage] with y hy
  obtain ⟨q, hq, rfl⟩ := hy
  have h1 : c.symm (F.cubeTube q) = F.tube q :=
    (isOpenEmbedding_cubeCoords (n + k)).toOpenPartialHomeomorph_left_inv _
  rw [h1, F.datum_map_cubeTube, h.localInverse_left_inv hq]

end FramedEmbedding

namespace Framed

variable {k : ℕ}

def dilation (t : ℝ) (v : Fin k → ℝ) : Target k :=
  if t * radialWeight v < 1 then (((1 - t * radialWeight v)⁻¹ • v : Fin k → ℝ) : Target k)
  else OnePoint.infty

def dilationOnePoint (p : I × Target k) : Target k :=
  p.2.elim OnePoint.infty (dilation p.1)

theorem continuous_dilationOnePoint : Continuous (dilationOnePoint (k := k)) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨t, v⟩
  have hw : ∀ u : Fin k → ℝ, 0 ≤ radialWeight u := fun u =>
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hnorm : ∀ (s : I) (u : Fin k → ℝ), (s : ℝ) * radialWeight u < 1 →
      ‖u‖ ≤ ‖(1 - (s : ℝ) * radialWeight u)⁻¹ • u‖ := fun s u h => by
    have h0 : 0 < 1 - (s : ℝ) * radialWeight u := sub_pos.2 h
    have h1 : 1 - (s : ℝ) * radialWeight u ≤ 1 :=
      sub_le_self 1 (mul_nonneg s.2.1 (hw u))
    rw [norm_smul, norm_inv, Real.norm_of_nonneg h0.le]
    exact le_mul_of_one_le_left (norm_nonneg _) (by rwa [one_le_inv₀ h0])
  induction v using OnePoint.rec with
  | infty =>
    change Tendsto dilationOnePoint (𝓝 (t, OnePoint.infty)) (𝓝 OnePoint.infty)
    refine OnePoint.hasBasis_nhds_infty.tendsto_right_iff.2 fun K hK => ?_
    obtain ⟨R, hR⟩ := hK.2.isBounded.exists_norm_le
    have hn : {x : Target k | ∀ u : Fin k → ℝ, x = u → R < ‖u‖} ∈
        𝓝 (OnePoint.infty : Target k) := by
      refine OnePoint.hasBasis_nhds_infty.mem_iff.2
        ⟨closedBall 0 R, ⟨isClosed_closedBall, isCompact_closedBall _ _⟩, ?_⟩
      rintro x (⟨u, hu, rfl⟩ | hx) w hw'
      · obtain rfl := OnePoint.coe_injective hw'
        simpa using hu
      · exact absurd (hw'.symm.trans hx) (OnePoint.coe_ne_infty w)
    have hev : ∀ᶠ p : I × Target k in 𝓝 (t, OnePoint.infty),
        ∀ u : Fin k → ℝ, p.2 = u → R < ‖u‖ :=
      (continuous_snd.tendsto (t, (OnePoint.infty : Target k))).eventually hn
    filter_upwards [hev] with p hp
    obtain ⟨s, x⟩ := p
    induction x using OnePoint.rec with
    | infty => exact Or.inr rfl
    | coe u =>
      change dilation (s : ℝ) u ∈ _
      unfold dilation
      split_ifs with h
      · exact Or.inl ⟨_, fun hmem => ((hp u rfl).trans_le (hnorm s u h)).not_ge (hR _ hmem), rfl⟩
      · exact Or.inr rfl
  | coe v =>
    have hmap : IsOpenEmbedding (Prod.map (id : I → I) ((↑) : (Fin k → ℝ) → Target k)) :=
      IsOpenEmbedding.id.prodMap OnePoint.isOpenEmbedding_coe
    refine (hmap.continuousAt_iff (x := (t, v))).1 ?_
    change ContinuousAt (fun p : I × (Fin k → ℝ) => dilation (p.1 : ℝ) p.2) (t, v)
    have hc : Continuous fun p : I × (Fin k → ℝ) => (p.1 : ℝ) * radialWeight p.2 :=
      (continuous_subtype_val.comp continuous_fst).mul (continuous_radialWeight.comp continuous_snd)
    by_cases hv : (t : ℝ) * radialWeight v < 1
    · have h : (fun p : I × (Fin k → ℝ) => dilation (p.1 : ℝ) p.2) =ᶠ[𝓝 (t, v)] fun p =>
          (((1 - (p.1 : ℝ) * radialWeight p.2)⁻¹ • p.2 : Fin k → ℝ) : Target k) := by
        filter_upwards [(isOpen_lt hc continuous_const).mem_nhds hv] with p hp
        exact ite_eq_left hp
      refine ContinuousAt.congr ?_ h.symm
      have h1 : ContinuousAt
          (fun p : I × (Fin k → ℝ) => (1 - (p.1 : ℝ) * radialWeight p.2)⁻¹ • p.2) (t, v) :=
        ((continuousAt_const.sub hc.continuousAt).inv₀
          (sub_ne_zero.mpr hv.ne')).smul continuousAt_snd
      exact OnePoint.continuous_coe.continuousAt.comp h1
    · have hv' : 1 ≤ (t : ℝ) * radialWeight v := not_lt.mp hv
      have hv0 : 0 < ‖v‖ := by
        refine norm_pos_iff.2 fun h => ?_
        rw [h] at hv'
        simp [radialWeight] at hv'
        linarith
      have he : dilation (t : ℝ) v = OnePoint.infty := ite_eq_right hv
      rw [ContinuousAt, he]
      refine OnePoint.hasBasis_nhds_infty.tendsto_right_iff.2 fun K hK => ?_
      obtain ⟨R, hR0, hR⟩ := hK.2.isBounded.exists_pos_norm_le
      have hsmall : ∀ᶠ p : I × (Fin k → ℝ) in 𝓝 (t, v),
          1 - (p.1 : ℝ) * radialWeight p.2 < ‖p.2‖ / R := by
        refine (isOpen_lt (continuous_const.sub hc)
          ((continuous_norm.comp continuous_snd).div_const R)).mem_nhds ?_
        exact lt_of_le_of_lt (sub_nonpos.2 hv') (div_pos hv0 hR0)
      filter_upwards [hsmall] with p hp
      unfold dilation
      split_ifs with h
      · refine Or.inl ⟨_, fun hmem => ?_, rfl⟩
        have h0 : 0 < 1 - (p.1 : ℝ) * radialWeight p.2 := sub_pos.2 h
        have h1 := hR _ hmem
        rw [norm_smul, norm_inv, Real.norm_of_nonneg h0.le, inv_mul_le_iff₀ h0] at h1
        exact h1.not_gt ((lt_div_iff₀ hR0).1 hp)
      · exact Or.inr rfl

end Framed

namespace FramedEmbedding

open Framed

variable {n k : ℕ} {M : OrientedHomotopySphere.{u} n} (F : FramedEmbedding M k)

theorem pontryaginThomLoop_apply_cubeTube (y : I^ Fin (n + k)) (p : M.space × (Fin k → ℝ))
    (h : Framed.cubeVal y = F.cubeTube p) : pontryaginThomLoop F y = (p.2 : Target k) := by
  have h' : y = (cubeEmbedding (n + k) ∘ F.tube) p :=
    funext fun i => Subtype.ext (congrFun h i)
  rw [h']
  change extend (cubeEmbedding (n + k) ∘ F.tube) (fun p => (p.2 : Target k))
    (fun _ => OnePoint.infty) _ = _
  exact ((isOpenEmbedding_cubeEmbedding _).injective.comp
    F.isSmoothOpenEmbedding.isOpenEmbedding.injective).extend_apply _ _ _

theorem pontryaginThomLoop_apply_of_notMem (y : I^ Fin (n + k))
    (h : Framed.cubeVal y ∉ range F.cubeTube) : pontryaginThomLoop F y = OnePoint.infty := by
  change extend (cubeEmbedding (n + k) ∘ F.tube) (fun p => (p.2 : Target k))
    (fun _ => OnePoint.infty) y = OnePoint.infty
  refine extend_apply' _ _ _ ?_
  rintro ⟨p, rfl⟩
  exact h ⟨p, rfl⟩

theorem cls_datum [NeZero (n + k)] :
    F.datum.cls = (Quotient.mk _ (pontryaginThomLoop F) : StableGroup (n + k) k) := by
  set K : Set (Fin (n + k) → ℝ) := F.cubeTube '' (univ ×ˢ closedBall 0 1) with hK
  have hKc : IsCompact K :=
    (isCompact_univ.prod (isCompact_closedBall _ _)).image F.isOpenEmbedding_cubeTube.continuous
  have hball : F.cubeTube '' (univ ×ˢ ball 0 1) ⊆ interior K :=
    interior_maximal (image_mono (prod_mono Subset.rfl ball_subset_closedBall))
      (F.isOpenEmbedding_cubeTube.isOpenMap _ (isOpen_univ.prod isOpen_ball))
  have h : F.datum.Admissible K 1 := by
    refine ⟨hKc, image_subset_range _ _, ?_, one_pos, ?_⟩
    · rw [F.datum_zeros]
      rintro _ ⟨x, rfl⟩
      exact hball ⟨(x, 0), ⟨mem_univ _, mem_ball_self one_pos⟩, rfl⟩
    · rintro _ ⟨p, ⟨-, hp⟩, rfl⟩ hi
      rw [F.datum_map_cubeTube]
      rw [mem_closedBall_zero_iff] at hp
      refine le_of_not_gt fun hlt => hi (hball ⟨p, ⟨mem_univ _, ?_⟩, rfl⟩)
      rwa [mem_ball_zero_iff]
  have hfar : ∀ v : Fin k → ℝ, v ∉ closedBall (0 : Fin k → ℝ) 1 → 1 ≤ radialWeight v := by
    intro v hv
    rw [mem_closedBall_zero_iff, not_le] at hv
    exact one_le_radialWeight hv.le
  have hloop : ∀ y : I^ Fin (n + k),
      F.datum.loop h y = dilationOnePoint (1, pontryaginThomLoop F y) := by
    intro y
    rw [Datum.loop_apply]
    unfold Datum.collapse
    rw [inv_one, one_smul]
    by_cases hy : Framed.cubeVal y ∈ range F.cubeTube
    · obtain ⟨p, hp⟩ := hy
      rw [F.pontryaginThomLoop_apply_cubeTube y p hp.symm]
      change _ = dilation 1 p.2
      have hd : dilation 1 p.2 = radial p.2 := by simp [dilation, radial]
      rw [hd, ← hp, F.datum_map_cubeTube]
      split_ifs with hm
      · rfl
      · refine (radial_of_le (hfar _ fun hc => hm ?_)).symm
        exact ⟨p, ⟨mem_univ _, hc⟩, rfl⟩
    · rw [F.pontryaginThomLoop_apply_of_notMem y hy,
        ite_eq_right fun hm => hy (image_subset_range _ _ hm)]
      rfl
  rw [Datum.cls_eq h]
  refine Quotient.sound (GenLoop.Homotopic.symm ⟨?_⟩)
  refine ⟨⟨⟨fun q => dilationOnePoint (q.1, pontryaginThomLoop F q.2),
    continuous_dilationOnePoint.comp (continuous_fst.prodMk
      ((pontryaginThomLoop F).1.continuous.comp continuous_snd))⟩, fun y => ?_, fun y => ?_⟩,
    fun t y hy => ?_⟩
  · change dilationOnePoint (0, pontryaginThomLoop F y) = pontryaginThomLoop F y
    induction pontryaginThomLoop F y using OnePoint.rec with
    | infty => rfl
    | coe v =>
      change dilation ((0 : I) : ℝ) v = _
      simp [dilation]
  · exact (hloop y).symm
  · change dilationOnePoint (t, pontryaginThomLoop F y) = pontryaginThomLoop F y
    have h0 : pontryaginThomLoop F y = OnePoint.infty := (pontryaginThomLoop F).2 y hy
    rw [h0]
    rfl

end FramedEmbedding

end Novikov.HomotopySphere
