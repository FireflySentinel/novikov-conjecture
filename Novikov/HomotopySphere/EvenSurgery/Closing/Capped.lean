module

public import Novikov.HomotopySphere.EvenSurgery.Closing.Puncture
public import Novikov.HomotopySphere.EvenSurgery.Plumbing.Capping
public import Novikov.TopologicalBordism.Boundaryless
public import Novikov.SmoothCobordism.MorseExistence.Quadrant

@[expose] public section

noncomputable section

open Set Function Metric Topology Module
open scoped Manifold ContDiff

namespace Novikov.HomotopySphere.EvenSurgery.Closing

open SmoothCobordism (closedModel CompactManifold BoundaryParametrization IsSmoothOpenEmbedding
  HandleSphere)

variable {n : ℕ}

theorem hasMFDerivAt_halfCoordinate (t : EuclideanHalfSpace 1) :
    HasMFDerivAt (𝓡∂ 1) 𝓘(ℝ, ℝ) (fun s : EuclideanHalfSpace 1 => s.1 0) t
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) := by
  refine ⟨contMDiff_halfLineCoordinate.continuous.continuousAt, ?_⟩
  have value (v : EuclideanSpace ℝ (Fin 1)) (hv : v ∈ range (𝓡∂ 1)) :
      ((𝓡∂ 1).symm v).1 0 = v 0 :=
    congrArg (fun w : EuclideanSpace ℝ (Fin 1) => w 0) ((𝓡∂ 1).right_inv hv)
  exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivWithinAt.congr
    (fun v hv => value v hv) (value _ ⟨t, rfl⟩)

theorem exists_capped_disc (hn : 1 ≤ n) (S : OrientedHomotopySphere.{0} n)
    (e : S.space ≃ₘ⟮closedModel n, 𝓡 n⟯ HandleSphere (n + 1))
    (V : CompactManifold.{0} (manifoldModel (n + 1)))
    (β : BoundaryParametrization S.toCompactManifold V)
    (κ : S.space × EuclideanHalfSpace 1 → V)
    (hκ : IsSmoothOpenEmbedding ((closedModel n).prod (𝓡∂ 1)) (manifoldModel (n + 1)) κ)
    (hκ0 : ∀ x, κ (x, halfLine 0 le_rfl) = β.toFun x) :
    ∃ (M : CompactManifold.{0} (closedModel (n + 1))) (ι : C(V, M)) (d : Disc M),
      ContMDiff (manifoldModel (n + 1)) (closedModel (n + 1)) ∞ ι ∧
      (∀ v, Bijective (mfderiv (manifoldModel (n + 1)) (closedModel (n + 1)) ι v)) ∧
      IsEmbedding ι ∧ range ι = (d.toFun '' ball 0 1)ᶜ ∧
      ∀ x t, 0 ≤ t → ι (κ (x, collarTime t)) =
        d.toFun (Real.exp t • (e x : EuclideanSpace ℝ (Fin (n + 1)))) := by
  have : Nonempty S.space := by
    have := S.pathConnectedSpace hn
    exact PathConnectedSpace.nonempty
  have : Nonempty S.toCompactManifold := this
  obtain ⟨W, ι, D, -, hι, hD, hcover, -, hglue, hpre⟩ := exists_capped hn S e V β
  have h1 : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hκc : Continuous κ := hκ.isOpenEmbedding.continuous
  have hκi : Injective κ := hκ.isOpenEmbedding.injective
  have zeroTime : collarTime 0 = halfLine 0 le_rfl := by
    refine Subtype.ext ?_
    change timeCoordinate (max 0 0) = timeCoordinate 0
    rw [max_self]
  set dir : EuclideanSpace ℝ (Fin (n + 1)) → S.space := fun y => e.symm (direction y) with hdir
  set outer : EuclideanSpace ℝ (Fin (n + 1)) → V :=
    fun y => κ (dir y, collarTime (Real.log ‖y‖)) with houter
  have maxPos (y : EuclideanSpace ℝ (Fin (n + 1))) : (0 : ℝ) < max 1 ‖y‖ :=
    lt_of_lt_of_le one_pos (le_max_left _ _)
  have clampNorm (y : EuclideanSpace ℝ (Fin (n + 1))) : ‖(max 1 ‖y‖)⁻¹ • y‖ ≤ 1 := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg (maxPos y).le, inv_mul_le_iff₀ (maxPos y),
      mul_one]
    exact le_max_right _ _
  have clampLe (y : EuclideanSpace ℝ (Fin (n + 1))) (hy : ‖y‖ ≤ 1) :
      (max 1 ‖y‖)⁻¹ • y = y := by
    rw [max_eq_left hy, inv_one, one_smul]
  set clamp : EuclideanSpace ℝ (Fin (n + 1)) →
      closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 := fun y =>
    ⟨(max 1 ‖y‖)⁻¹ • y, mem_closedBall_zero_iff.mpr (clampNorm y)⟩ with hclamp
  set φ : EuclideanSpace ℝ (Fin (n + 1)) → W := fun y =>
    if ‖y‖ ≤ 1 then D (clamp y) else ι (outer y) with hφ
  have inner (y : EuclideanSpace ℝ (Fin (n + 1))) (hy : ‖y‖ ≤ 1) :
      φ y = D ⟨y, mem_closedBall_zero_iff.mpr hy⟩ := by
    refine (ite_eq_left hy).trans (congrArg D (Subtype.ext ?_))
    exact clampLe y hy
  have unitDir (y : EuclideanSpace ℝ (Fin (n + 1))) (hy : y ≠ 0) :
      (e (dir y) : EuclideanSpace ℝ (Fin (n + 1))) = ‖y‖⁻¹ • y := by
    rw [hdir]
    change ((e (e.symm (direction y)) : HandleSphere (n + 1)) :
      EuclideanSpace ℝ (Fin (n + 1))) = _
    rw [e.apply_symm_apply, coe_direction hy]
  have seam (y : EuclideanSpace ℝ (Fin (n + 1))) (hy : ‖y‖ = 1) :
      D ⟨y, mem_closedBall_zero_iff.mpr hy.le⟩ = ι (outer y) := by
    have y0 : y ≠ 0 := by
      rintro rfl
      rw [norm_zero] at hy
      exact zero_ne_one hy
    have v : (e (dir y) : EuclideanSpace ℝ (Fin (n + 1))) = y := by
      rw [unitDir y y0, hy, inv_one, one_smul]
    have o : outer y = β (dir y) := by
      rw [houter]
      change κ (dir y, collarTime (Real.log ‖y‖)) = _
      rw [hy, Real.log_one, zeroTime]
      exact hκ0 _
    rw [o, ← hglue (dir y)]
    exact congrArg D (Subtype.ext v.symm)
  have outside (y : EuclideanSpace ℝ (Fin (n + 1))) (hy : 1 ≤ ‖y‖) : φ y = ι (outer y) := by
    rcases hy.lt_or_eq with h | h
    · exact ite_eq_right h.not_ge
    · rw [inner y h.ge]
      exact seam y h.symm
  have timeOf (t : ℝ) (ht : 0 ≤ t) : (collarTime t).1 0 = t := by
    rw [collarTime_coordinate, max_eq_left ht]
  have normExp (x : S.space) (t : ℝ) :
      ‖Real.exp t • (e x : EuclideanSpace ℝ (Fin (n + 1)))‖ = Real.exp t := by
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mem_sphere_zero_iff_norm.mp (e x).2,
      mul_one]
  have outerExp (x : S.space) (t : ℝ) :
      outer (Real.exp t • (e x : EuclideanSpace ℝ (Fin (n + 1)))) = κ (x, collarTime t) := by
    rw [houter]
    change κ (dir (Real.exp t • (e x : EuclideanSpace ℝ (Fin (n + 1)))),
      collarTime (Real.log ‖Real.exp t • (e x : EuclideanSpace ℝ (Fin (n + 1)))‖)) = _
    rw [normExp, Real.log_exp, hdir]
    change κ (e.symm (direction (Real.exp t • (e x : EuclideanSpace ℝ (Fin (n + 1))))), _) = _
    rw [direction_smul (Real.exp_pos _), e.symm_apply_apply]
  have collar (x : S.space) (t : ℝ) (ht : 0 ≤ t) :
      ι (κ (x, collarTime t)) = φ (Real.exp t • (e x : EuclideanSpace ℝ (Fin (n + 1)))) := by
    rw [outside _ (by rw [normExp]; exact Real.one_le_exp ht), outerExp]
  have collar' (p : S.space × EuclideanHalfSpace 1) :
      ι (κ p) = φ (Real.exp (p.2.1 0) • (e p.1 : EuclideanSpace ℝ (Fin (n + 1)))) := by
    rw [← collar p.1 (p.2.1 0) p.2.2, collarTime_coordinate_self]
  have meet (v : V) (y : closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) (h : ι v = D y) :
      v ∈ range κ := by
    obtain ⟨x, rfl, -⟩ := hpre v y h
    exact ⟨(x, halfLine 0 le_rfl), hκ0 x⟩
  have far (y : EuclideanSpace ℝ (Fin (n + 1))) (hy : 1 < ‖y‖) : 0 < Real.log ‖y‖ :=
    Real.log_pos hy
  have φi : Injective φ := by
    have mixed (y y' : EuclideanSpace ℝ (Fin (n + 1))) (hy : ‖y‖ ≤ 1) (hy' : 1 < ‖y'‖)
        (h : φ y = φ y') : False := by
      rw [inner y hy, outside y' hy'.le] at h
      obtain ⟨x, hx, -⟩ := hpre _ _ h.symm
      have p : (dir y', collarTime (Real.log ‖y'‖)) = (x, halfLine 0 le_rfl) :=
        hκi (hx.trans (hκ0 x).symm)
      have c := congrArg (fun q : S.space × EuclideanHalfSpace 1 => q.2.1 0) p
      change (collarTime (Real.log ‖y'‖)).1 0 = 0 at c
      rw [timeOf _ (far y' hy').le] at c
      exact (far y' hy').ne' c
    intro y y' h
    rcases le_or_gt ‖y‖ 1 with hy | hy <;> rcases le_or_gt ‖y'‖ 1 with hy' | hy'
    · rw [inner y hy, inner y' hy'] at h
      exact congrArg Subtype.val (hD.injective h)
    · exact (mixed y y' hy hy' h).elim
    · exact (mixed y' y hy' hy h.symm).elim
    · rw [outside y hy.le, outside y' hy'.le] at h
      have p := hκi (hι.injective h)
      have d1 : dir y = dir y' := (Prod.ext_iff.mp p).1
      have c := congrArg (fun q : S.space × EuclideanHalfSpace 1 => q.2.1 0) p
      change (collarTime (Real.log ‖y‖)).1 0 = (collarTime (Real.log ‖y'‖)).1 0 at c
      rw [timeOf _ (far y hy).le, timeOf _ (far y' hy').le] at c
      have norms : ‖y‖ = ‖y'‖ :=
        Real.log_injOn_pos (show (0 : ℝ) < ‖y‖ by linarith) (show (0 : ℝ) < ‖y'‖ by linarith) c
      have ne (z : EuclideanSpace ℝ (Fin (n + 1))) (hz : 1 < ‖z‖) : z ≠ 0 := by
        rintro rfl
        rw [norm_zero] at hz
        linarith
      have v := congrArg (fun x => (e x : EuclideanSpace ℝ (Fin (n + 1)))) d1
      change (e (dir y) : EuclideanSpace ℝ (Fin (n + 1))) = e (dir y') at v
      rw [unitDir y (ne y hy), unitDir y' (ne y' hy'), norms] at v
      exact smul_right_injective _ (inv_ne_zero (by linarith : ‖y'‖ ≠ 0)) v
  have dirc : ContinuousOn outer {y | 1 ≤ ‖y‖} := by
    have ne : MapsTo (fun y : EuclideanSpace ℝ (Fin (n + 1)) => y) {y | 1 ≤ ‖y‖} {0}ᶜ := by
      intro y hy h
      change y = 0 at h
      change (1 : ℝ) ≤ ‖y‖ at hy
      rw [h, norm_zero] at hy
      linarith
    refine hκc.comp_continuousOn (ContinuousOn.prodMk ?_ ?_)
    · exact e.symm.continuous.comp_continuousOn (contMDiffOn_direction.continuousOn.mono ne)
    · exact continuous_collarTime.comp_continuousOn
        (continuous_norm.continuousOn.log fun y hy => (norm_pos_iff.mpr (ne hy)).ne')
  have φc : Continuous φ := by
    refine continuous_if_le continuous_norm continuous_const
      (D.continuous.comp ((((continuous_const.max continuous_norm).inv₀ fun y =>
        (maxPos y).ne').smul continuous_id).subtype_mk _)).continuousOn
      (ι.continuous.comp_continuousOn dirc) fun y hy => ?_
    rw [show clamp y = ⟨y, mem_closedBall_zero_iff.mpr hy.le⟩ from
      Subtype.ext (clampLe y hy.le)]
    exact seam y hy
  have φrange : range φ = (ι '' (range κ)ᶜ)ᶜ := by
    refine Subset.antisymm ?_ fun w hw => ?_
    · rintro _ ⟨y, rfl⟩ ⟨v, hv, h⟩
      rcases le_or_gt ‖y‖ 1 with hy | hy
      · rw [inner y hy] at h
        exact hv (meet v _ h)
      · rw [outside y hy.le] at h
        exact hv (hι.injective h ▸ ⟨_, rfl⟩)
    · rcases (hcover ▸ mem_univ w : w ∈ range ι ∪ range D) with ⟨v, rfl⟩ | ⟨y, rfl⟩
      · have hv : v ∈ range κ := by_contra fun h => hw ⟨v, h, rfl⟩
        obtain ⟨p, rfl⟩ := hv
        exact ⟨_, (collar' p).symm⟩
      · exact ⟨y.1, inner y.1 (mem_closedBall_zero_iff.mp y.2)⟩
  have φopenRange : IsOpen (range φ) := by
    rw [φrange]
    exact ((hκ.isOpenEmbedding.isOpen_range.isClosed_compl.isCompact.image
      ι.continuous).isClosed).isOpen_compl
  have φclosed (C : Set (EuclideanSpace ℝ (Fin (n + 1)))) (hC : IsClosed C) :
      closure (φ '' C) ∩ range φ ⊆ φ '' C := by
    set T : Set (S.space × EuclideanHalfSpace 1) :=
      {p | Real.exp (p.2.1 0) • (e p.1 : EuclideanSpace ℝ (Fin (n + 1))) ∈ C} with hT
    have Tc : IsClosed T := by
      refine hC.preimage ((Real.continuous_exp.comp ?_).smul
        (continuous_subtype_val.comp (e.continuous.comp continuous_fst)))
      exact contMDiff_halfLineCoordinate.continuous.comp continuous_snd
    set K : Set W := D '' {y | (y : EuclideanSpace ℝ (Fin (n + 1))) ∈ C} with hK
    have Kc : IsClosed K :=
      ((hC.preimage continuous_subtype_val).isCompact.image D.continuous).isClosed
    have split : φ '' C ⊆ K ∪ ι '' (κ '' T) := by
      rintro _ ⟨y, hy, rfl⟩
      rcases le_or_gt ‖y‖ 1 with h | h
      · exact Or.inl ⟨⟨y, mem_closedBall_zero_iff.mpr h⟩, hy, (inner y h).symm⟩
      · refine Or.inr ⟨outer y, ⟨(dir y, collarTime (Real.log ‖y‖)), ?_, rfl⟩,
          (outside y h.le).symm⟩
        have y0 : y ≠ 0 := by
          rintro rfl
          rw [norm_zero] at h
          linarith
        change Real.exp ((collarTime (Real.log ‖y‖)).1 0) •
          (e (dir y) : EuclideanSpace ℝ (Fin (n + 1))) ∈ C
        rw [timeOf _ (far y h).le, Real.exp_log (norm_pos_iff.mpr y0), unitDir y y0,
          smul_inv_smul₀ (norm_ne_zero_iff.mpr y0)]
        exact hy
    have back : K ∪ ι '' (κ '' T) ⊆ φ '' C := by
      rintro _ (⟨y, hy, rfl⟩ | ⟨_, ⟨p, hp, rfl⟩, rfl⟩)
      · exact ⟨y.1, hy, inner y.1 (mem_closedBall_zero_iff.mp y.2)⟩
      · exact ⟨_, hp, (collar' p).symm⟩
    rintro w ⟨hw, hr⟩
    have hw' := closure_mono split hw
    rw [closure_union, Kc.closure_eq] at hw'
    rcases hw' with h | h
    · exact back (Or.inl h)
    have h' : w ∈ ι '' closure (κ '' T) := by
      refine closure_minimal (image_mono subset_closure) ?_ h
      exact (ι.continuous.isClosedMap _ isClosed_closure)
    obtain ⟨v, hv, rfl⟩ := h'
    have vr : v ∈ range κ := by
      by_contra hn
      rw [φrange] at hr
      exact hr ⟨v, hn, rfl⟩
    obtain ⟨p, rfl⟩ := vr
    have pT : p ∈ T := by
      rw [← Tc.closure_eq, hκ.isOpenEmbedding.isEmbedding.closure_eq_preimage_closure_image]
      exact hv
    exact back (Or.inr ⟨κ p, ⟨p, pT, rfl⟩, rfl⟩)
  have φopen : IsOpenEmbedding φ := by
    refine IsOpenEmbedding.of_continuous_injective_isOpenMap φc φi fun O hO => ?_
    have eq : φ '' O = range φ \ closure (φ '' Oᶜ) := by
      ext w
      constructor
      · rintro ⟨y, hy, rfl⟩
        refine ⟨mem_range_self _, fun h => ?_⟩
        obtain ⟨y', hy', e'⟩ := φclosed _ hO.isClosed_compl ⟨h, mem_range_self _⟩
        exact hy' (φi e' ▸ hy)
      · rintro ⟨⟨y, rfl⟩, h⟩
        exact ⟨y, by_contra fun hn => h (subset_closure ⟨y, hn, rfl⟩), rfl⟩
    rw [eq]
    exact φopenRange.sdiff isClosed_closure
  set I : Set V := (range β)ᶜ with hI
  have Io : IsOpen I :=
    (isCompact_range β.isSmoothEmbedding.isEmbedding.continuous).isClosed.isOpen_compl
  have notD (v : V) (hv : v ∈ I) (y : closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
      ι v ≠ D y := by
    intro h
    obtain ⟨x, hx, -⟩ := hpre v y h
    exact hv ⟨x, hx.symm⟩
  have Iopen (O : Set V) (hO : IsOpen O) (hOI : O ⊆ I) : IsOpen (ι '' O) := by
    have eq : ι '' O = (range D)ᶜ \ ι '' Oᶜ := by
      ext w
      constructor
      · rintro ⟨v, hv, rfl⟩
        refine ⟨fun ⟨y, hy⟩ => notD v (hOI hv) y hy.symm, fun ⟨v', hv', h⟩ => ?_⟩
        exact hv' (hι.injective h ▸ hv)
      · rintro ⟨hD', hO'⟩
        rcases (hcover ▸ mem_univ w : w ∈ range ι ∪ range D) with ⟨v, rfl⟩ | h
        · exact ⟨v, by_contra fun hn => hO' ⟨v, hn, rfl⟩, rfl⟩
        · exact (hD' h).elim
    rw [eq]
    exact (isCompact_range D.continuous).isClosed.isOpen_compl.sdiff
      (ι.continuous.isClosedMap _ hO.isClosed_compl)
  have : Nonempty V := ⟨β (Classical.arbitrary S.space)⟩
  let J : OpenPartialHomeomorph V W :=
    { toFun := ι
      invFun := invFun ι
      source := I
      target := ι '' I
      map_source' := fun v hv => mem_image_of_mem _ hv
      map_target' := by
        rintro _ ⟨v, hv, rfl⟩
        rwa [leftInverse_invFun hι.injective]
      left_inv' := fun v _ => leftInverse_invFun hι.injective v
      right_inv' := by
        rintro _ ⟨v, -, rfl⟩
        rw [leftInverse_invFun hι.injective]
      open_source := Io
      open_target := Iopen I Io Subset.rfl
      continuousOn_toFun := ι.continuous.continuousOn
      continuousOn_invFun := by
        refine (continuousOn_open_iff (Iopen I Io Subset.rfl)).mpr fun O hO => ?_
        have eq : ι '' I ∩ invFun ι ⁻¹' O = ι '' (I ∩ O) := by
          ext w
          constructor
          · rintro ⟨⟨v, hv, rfl⟩, h⟩
            rw [mem_preimage, leftInverse_invFun hι.injective] at h
            exact ⟨v, ⟨hv, h⟩, rfl⟩
          · rintro ⟨v, ⟨hv, h⟩, rfl⟩
            refine ⟨mem_image_of_mem _ hv, ?_⟩
            rwa [mem_preimage, leftInverse_invFun hι.injective]
        rw [eq]
        exact Iopen _ (Io.inter hO) inter_subset_left }
  let q (v : V) : OpenPartialHomeomorph V (Fin (n + 1) → ℝ) :=
    (chartAt (ManifoldHalfSpace (n + 1)) v).trans (halfSpaceInterior (n + 1))
  have qsource (v : V) (hv : v ∈ I) : v ∈ (q v).source := by
    refine ⟨mem_chart_source _ v, ?_⟩
    have int : (manifoldModel (n + 1)).IsInteriorPoint v := by
      rw [(manifoldModel (n + 1)).isInteriorPoint_iff_not_isBoundaryPoint]
      intro h
      exact hv (β.range_eq ▸ h)
    have pos : extChartAt (manifoldModel (n + 1)) v v ∈ interior (range (manifoldModel (n + 1))) :=
      int
    rw [Novikov.SmoothCobordism.MorseExistence.range_manifoldModel] at pos
    intro i hi
    obtain rfl : i = 0 := Fin.ext hi
    have h0 := (isOpenMap_eval (X := fun _ : Fin (n + 1) => ℝ) 0).image_interior_subset
      {w : Fin (n + 1) → ℝ | 0 ≤ w 0} (mem_image_of_mem _ pos)
    have im : (fun w : Fin (n + 1) → ℝ => w 0) '' {w | 0 ≤ w 0} ⊆ Ici 0 := by
      rintro _ ⟨w, hw, rfl⟩
      exact hw
    have h1' := interior_mono im h0
    rwa [interior_Ici] at h1'
  have qcoe (v u : V) (hu : u ∈ (q v).source) :
      q v u = extChartAt (manifoldModel (n + 1)) v u := rfl
  have qsymm (v : V) (w : Fin (n + 1) → ℝ) (hw : w ∈ (q v).target) :
      (q v).symm w = (extChartAt (manifoldModel (n + 1)) v).symm w ∧
        w ∈ (extChartAt (manifoldModel (n + 1)) v).target := by
    have eq : (halfSpaceInterior (n + 1)).symm w = (manifoldModel (n + 1)).symm w := by
      have pos := hw.1
      have m : w ∈ range (manifoldModel (n + 1)) :=
        ⟨⟨w, fun i hi => (pos i hi).le⟩, rfl⟩
      refine (manifoldModel (n + 1)).injective ?_
      rw [(manifoldModel (n + 1)).right_inv m]
      exact (halfSpaceInterior (n + 1)).right_inv hw.1
    refine ⟨?_, ?_⟩
    · change (chartAt (ManifoldHalfSpace (n + 1)) v).symm ((halfSpaceInterior (n + 1)).symm w) =
        (chartAt (ManifoldHalfSpace (n + 1)) v).symm ((manifoldModel (n + 1)).symm w)
      rw [eq]
    · rw [extChartAt_target]
      refine ⟨?_, ⟨w, fun i hi => (hw.1 i hi).le⟩, rfl⟩
      change (manifoldModel (n + 1)).symm w ∈ (chartAt (ManifoldHalfSpace (n + 1)) v).target
      rw [← eq]
      exact hw.2
  have qfwd (v : V) : ContMDiffOn (manifoldModel (n + 1)) 𝓘(ℝ, Fin (n + 1) → ℝ) ∞ (q v)
      (q v).source := by
    refine (contMDiffOn_extChartAt (I := manifoldModel (n + 1)) (x := v)).mono fun u hu => hu.1
  have qinv (v : V) : ContMDiffOn 𝓘(ℝ, Fin (n + 1) → ℝ) (manifoldModel (n + 1)) ∞ (q v).symm
      (q v).target :=
    ((contMDiffOn_extChartAt_symm (I := manifoldModel (n + 1)) v).mono
      fun w hw => (qsymm v w hw).2).congr fun w hw => (qsymm v w hw).1
  set L : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin (n + 1))) (Fin (n + 1) → ℝ) :=
    (EuclideanSpace.equiv (Fin (n + 1)) ℝ).toHomeomorph.toOpenPartialHomeomorph with hL
  set Φ := φopen.toOpenPartialHomeomorph φ with hΦ
  set A : OpenPartialHomeomorph W (Fin (n + 1) → ℝ) := Φ.symm.trans L with hA
  let c (v : V) : OpenPartialHomeomorph W (Fin (n + 1) → ℝ) := J.symm.trans (q v)
  have Asource : A.source = range φ := by
    rw [hA, OpenPartialHomeomorph.trans_source]
    change Φ.symm.source ∩ Φ.symm ⁻¹' univ = _
    rw [preimage_univ, inter_univ]
    exact φopen.toOpenPartialHomeomorph_target φ
  have csource (v : V) (hv : v ∈ I) : ι v ∈ (c v).source := by
    refine ⟨mem_image_of_mem _ hv, ?_⟩
    change invFun ι (ι v) ∈ (q v).source
    rw [leftInverse_invFun hι.injective]
    exact qsource v hv
  have cover (w : W) : w ∉ range φ → ∃ v ∈ I, ι v = w := by
    intro hw
    rcases (hcover ▸ mem_univ w : w ∈ range ι ∪ range D) with ⟨v, rfl⟩ | ⟨y, rfl⟩
    · refine ⟨v, fun ⟨x, hx⟩ => hw ?_, rfl⟩
      refine ⟨(e x : EuclideanSpace ℝ (Fin (n + 1))), ?_⟩
      have n1 : ‖(e x : EuclideanSpace ℝ (Fin (n + 1)))‖ = 1 := mem_sphere_zero_iff_norm.mp (e x).2
      rw [inner _ n1.le, ← hx]
      exact hglue x
    · exact (hw ⟨y.1, inner y.1 (mem_closedBall_zero_iff.mp y.2)⟩).elim
  let X : Type := W
  let : TopologicalSpace X := inferInstanceAs (TopologicalSpace W)
  have : T2Space X := inferInstanceAs (T2Space W)
  have : CompactSpace X := inferInstanceAs (CompactSpace W)
  have : SecondCountableTopology X := inferInstanceAs (SecondCountableTopology W)
  classical
  let cs : ChartedSpace (Fin (n + 1) → ℝ) X :=
    { atlas := insert A (c '' I)
      chartAt := fun w => if h : w ∈ range φ then A else c (cover w h).choose
      mem_chart_source := fun w => by
        change w ∈ (if h : w ∈ range φ then A else c (cover w h).choose).source
        split_ifs with h
        · rwa [Asource]
        · have s := (cover w h).choose_spec
          have m := csource _ s.1
          rwa [s.2] at m
      chart_mem_atlas := fun w => by
        change (if h : w ∈ range φ then A else c (cover w h).choose) ∈ insert A (c '' I)
        split_ifs with h
        · exact mem_insert _ _
        · exact mem_insert_of_mem _ (mem_image_of_mem _ (cover w h).choose_spec.1) }
  obtain ⟨g, hg, hgs⟩ := exists_smooth_inverse hκ
  set R : V → EuclideanSpace ℝ (Fin (n + 1)) := fun v =>
    Real.exp ((g v).2.1 0) • (e (g v).1 : EuclideanSpace ℝ (Fin (n + 1))) with hR
  set G : S.space × EuclideanHalfSpace 1 → EuclideanSpace ℝ (Fin (n + 1)) := fun p =>
    Real.exp (p.2.1 0) • (e p.1 : EuclideanSpace ℝ (Fin (n + 1))) with hG
  have sphereSmooth : ContMDiff (closedModel n) (𝓡 (n + 1)) ∞
      fun x : S.space => (e x : EuclideanSpace ℝ (Fin (n + 1))) :=
    contMDiff_coe_sphere.comp e.contMDiff
  have Gs : ContMDiff ((closedModel n).prod (𝓡∂ 1)) (𝓡 (n + 1)) ∞ G :=
    ((Real.contDiff_exp.comp_contMDiff (contMDiff_halfLineCoordinate.comp contMDiff_snd)).smul
      (sphereSmooth.comp contMDiff_fst))
  have RG (p : S.space × EuclideanHalfSpace 1) : R (κ p) = G p := by
    rw [hR]
    change Real.exp ((g (κ p)).2.1 0) • (e (g (κ p)).1 : EuclideanSpace ℝ (Fin (n + 1))) = _
    rw [hg]
  have Rs (p : S.space × EuclideanHalfSpace 1) :
      ContMDiffAt (manifoldModel (n + 1)) (𝓡 (n + 1)) ∞ R (κ p) := by
    have a : ContMDiffAt (manifoldModel (n + 1)) ((closedModel n).prod (𝓡∂ 1)) ∞ g (κ p) := hgs p
    have b : ContMDiff ((closedModel n).prod (𝓡∂ 1)) (𝓡 (n + 1)) ∞
        fun p : S.space × EuclideanHalfSpace 1 => G p := Gs
    exact b.contMDiffAt.comp (κ p) a
  have far' (y : EuclideanSpace ℝ (Fin (n + 1))) (v : V) (hv : v ∈ I) (h : φ y = ι v) :
      1 < ‖y‖ := by
    by_contra hn
    rw [inner y (not_lt.mp hn)] at h
    exact notD v hv _ h.symm
  have sourceA (w : Fin (n + 1) → ℝ) : A.symm w = φ (L.symm w) := rfl
  have smoothCharts : IsManifold (closedModel (n + 1)) ∞ X := by
    refine isManifold_of_contDiffOn _ _ _ fun a a' ha ha' => ?_
    change ContDiffOn ℝ ∞ (id ∘ (a.symm.trans a') ∘ id)
      (id ⁻¹' (a.symm.trans a').source ∩ range id)
    rw [range_id, inter_univ, preimage_id_eq, id_eq, Function.id_comp, Function.comp_id]
    rcases ha with ha | ⟨v, hv, rfl⟩ <;> rcases ha' with ha' | ⟨v', hv', rfl⟩
    · subst ha ha'
      exact contDiffOn_id.congr fun w hw => A.right_inv hw.1
    · subst ha
      have key (w : Fin (n + 1) → ℝ) (hw : w ∈ (A.symm.trans (c v')).source) :
          1 < ‖L.symm w‖ ∧ (A.symm.trans (c v')) w = q v' (outer (L.symm w)) ∧
            outer (L.symm w) ∈ (q v').source := by
        have hw2 : φ (L.symm w) ∈ (c v').source := hw.2
        obtain ⟨⟨u, hu, hue⟩, hq⟩ := hw2
        have big := far' _ u hu hue.symm
        have eq : invFun ι (φ (L.symm w)) = outer (L.symm w) := by
          rw [outside _ big.le, leftInverse_invFun hι.injective]
        refine ⟨big, ?_, ?_⟩
        · change q v' (invFun ι (φ (L.symm w))) = _
          rw [eq]
        · change invFun ι (φ (L.symm w)) ∈ (q v').source at hq
          rwa [eq] at hq
      refine contMDiffOn_iff_contDiffOn.mp fun w hw => ?_
      obtain ⟨big, -, hs⟩ := key w hw
      have y0 : L.symm w ≠ 0 := by
        intro h
        rw [h, norm_zero] at big
        linarith
      have o : ContMDiffAt (𝓡 (n + 1)) (manifoldModel (n + 1)) ∞ outer (L.symm w) := by
        have dirs : ContMDiffAt (𝓡 (n + 1)) (closedModel n) ∞ dir (L.symm w) :=
          e.symm.contMDiff.contMDiffAt.comp _
            (contMDiffOn_direction.contMDiffAt (isOpen_compl_singleton.mem_nhds y0))
        have logs : ContMDiffAt (𝓡 (n + 1)) 𝓘(ℝ, ℝ) ∞
            (fun y : EuclideanSpace ℝ (Fin (n + 1)) => Real.log ‖y‖) (L.symm w) :=
          ((contDiffAt_norm ℝ y0).log (norm_ne_zero_iff.mpr y0)).contMDiffAt
        have time : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡∂ 1) ∞ collarTime (Real.log ‖L.symm w‖) :=
          contMDiffOn_collarTime.contMDiffAt (isOpen_Ioi.mem_nhds (far _ big))
        exact hκ.isLocalDiffeomorph.contMDiff.contMDiffAt.comp _
          (dirs.prodMk (ContMDiffAt.comp (g := collarTime)
            (f := fun y : EuclideanSpace ℝ (Fin (n + 1)) => Real.log ‖y‖) (L.symm w) time logs))
      have l : ContMDiffAt 𝓘(ℝ, Fin (n + 1) → ℝ) (𝓡 (n + 1)) ∞ L.symm w :=
        (EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm.contDiff.contMDiff.contMDiffAt
      have full := ((qfwd v').contMDiffAt ((q v').open_source.mem_nhds hs)).comp w (o.comp w l)
      refine (full.congr_of_eventuallyEq ?_).contMDiffWithinAt
      filter_upwards [(A.symm.trans (c v')).open_source.mem_nhds hw] with z hz
      exact (key z hz).2.1
    · subst ha'
      have key (w : Fin (n + 1) → ℝ) (hw : w ∈ ((c v).symm.trans A).source) :
          (q v).symm w ∈ range κ ∧ w ∈ (q v).target ∧
            ((c v).symm.trans A) w = L (R ((q v).symm w)) := by
        obtain ⟨hw1, hw2⟩ := hw
        have wt : w ∈ (q v).target := hw1.1
        have cs' : (c v).symm w = ι ((q v).symm w) := rfl
        change (c v).symm w ∈ A.source at hw2
        rw [Asource, cs'] at hw2
        have vr : (q v).symm w ∈ range κ := by
          by_contra hn
          rw [φrange] at hw2
          exact hw2 ⟨_, hn, rfl⟩
        refine ⟨vr, wt, ?_⟩
        obtain ⟨p, hp⟩ := vr
        change L (Φ.symm ((c v).symm w)) = _
        rw [cs', ← hp, RG, collar' p]
        exact congrArg L (Φ.left_inv (mem_univ (G p)))
      refine contMDiffOn_iff_contDiffOn.mp fun w hw => ?_
      obtain ⟨⟨p, hp⟩, wt, -⟩ := key w hw
      have a := (qinv v).contMDiffAt ((q v).open_target.mem_nhds wt)
      have b := Rs p
      rw [hp] at b
      have l : ContMDiff (𝓡 (n + 1)) 𝓘(ℝ, Fin (n + 1) → ℝ) ∞ L :=
        (EuclideanSpace.equiv (Fin (n + 1)) ℝ).contDiff.contMDiff
      have full := l.contMDiffAt.comp w (b.comp w a)
      refine (full.congr_of_eventuallyEq ?_).contMDiffWithinAt
      filter_upwards [((c v).symm.trans A).open_source.mem_nhds hw] with z hz
      exact (key z hz).2.2
    · have key (w : Fin (n + 1) → ℝ) (hw : w ∈ ((c v).symm.trans (c v')).source) :
          w ∈ (q v).target ∧ (q v).symm w ∈ (q v').source ∧
            ((c v).symm.trans (c v')) w = q v' ((q v).symm w) := by
        obtain ⟨hw1, -, hw3⟩ := hw
        have wt : w ∈ (q v).target := hw1.1
        have eq : invFun ι ((c v).symm w) = (q v).symm w :=
          leftInverse_invFun hι.injective _
        change invFun ι ((c v).symm w) ∈ (q v').source at hw3
        rw [eq] at hw3
        refine ⟨wt, hw3, ?_⟩
        change q v' (invFun ι ((c v).symm w)) = _
        rw [eq]
      refine contMDiffOn_iff_contDiffOn.mp fun w hw => ?_
      obtain ⟨wt, hs, -⟩ := key w hw
      have a := (qinv v).contMDiffAt ((q v).open_target.mem_nhds wt)
      have b := (qfwd v').contMDiffAt ((q v').open_source.mem_nhds hs)
      refine ((b.comp w a).congr_of_eventuallyEq ?_).contMDiffWithinAt
      filter_upwards [((c v).symm.trans (c v')).open_source.mem_nhds hw] with z hz
      exact (key z hz).2.2
  have Amem : A ∈ IsManifold.maximalAtlas (closedModel (n + 1)) ∞ X :=
    IsManifold.subset_maximalAtlas (mem_insert _ _)
  have cmem (v : V) (hv : v ∈ I) : c v ∈ IsManifold.maximalAtlas (closedModel (n + 1)) ∞ X :=
    IsManifold.subset_maximalAtlas (mem_insert_of_mem _ (mem_image_of_mem _ hv))
  let φX : EuclideanSpace ℝ (Fin (n + 1)) → X := φ
  have φs : ContMDiff (𝓡 (n + 1)) (closedModel (n + 1)) ∞ φX := by
    have back := contMDiffOn_symm_of_mem_maximalAtlas Amem
    have l : ContMDiff (𝓡 (n + 1)) 𝓘(ℝ, Fin (n + 1) → ℝ) ∞ L :=
      (EuclideanSpace.equiv (Fin (n + 1)) ℝ).contDiff.contMDiff
    refine (back.comp_contMDiff l fun y => ?_).congr fun y => ?_
    · exact ⟨mem_univ _, mem_univ _⟩
    · change φ y = φ (L.symm (L y))
      exact congrArg φ (L.left_inv (mem_univ y)).symm
  have φinv : ContMDiffOn (closedModel (n + 1)) (𝓡 (n + 1)) ∞
      (Φ.symm : X → EuclideanSpace ℝ (Fin (n + 1))) Φ.target := by
    have a := contMDiffOn_of_mem_maximalAtlas Amem
    have l : ContMDiff 𝓘(ℝ, Fin (n + 1) → ℝ) (𝓡 (n + 1)) ∞ L.symm :=
      (EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm.contDiff.contMDiff
    have sub : Φ.target ⊆ A.source := by
      rw [Asource]
      exact (φopen.toOpenPartialHomeomorph_target φ).subset
    refine (l.comp_contMDiffOn (a.mono sub)).congr fun w _ => ?_
    exact (L.left_inv (mem_univ (Φ.symm w))).symm
  have φdiff : IsLocalDiffeomorph (𝓡 (n + 1)) (closedModel (n + 1)) ∞ φX := by
    intro y
    let P : PartialDiffeomorph (𝓡 (n + 1)) (closedModel (n + 1))
        (EuclideanSpace ℝ (Fin (n + 1))) X ∞ :=
      { toPartialEquiv := Φ.toPartialEquiv
        open_source := Φ.open_source
        open_target := Φ.open_target
        contMDiffOn_toFun := φs.contMDiffOn
        contMDiffOn_invFun := φinv }
    exact P.isLocalDiffeomorphAt _ _ _ (mem_univ y)
  let M : CompactManifold.{0} (closedModel (n + 1)) := { carrier := X }
  let ιM : C(V, M) := ⟨ι, ι.continuous⟩
  let d : Disc M := ⟨φX, ⟨φopen, φdiff⟩⟩
  have local_ (v : V) : (v ∈ I ∧ ∀ᶠ u in 𝓝 v, ιM u = (c v).symm (q v u)) ∨
      ∃ p, κ p = v ∧ ∀ᶠ u in 𝓝 v, ιM u = φX (R u) := by
    by_cases hv : v ∈ range κ
    · obtain ⟨p, rfl⟩ := hv
      refine Or.inr ⟨p, rfl, ?_⟩
      filter_upwards [hκ.isOpenEmbedding.isOpen_range.mem_nhds (mem_range_self p)]
      rintro _ ⟨p', rfl⟩
      change ι (κ p') = φ (R (κ p'))
      rw [RG, collar' p']
    · have vI : v ∈ I := fun ⟨x, hx⟩ => hv ⟨(x, halfLine 0 le_rfl), (hκ0 x).trans hx⟩
      refine Or.inl ⟨vI, ?_⟩
      filter_upwards [(q v).open_source.mem_nhds (qsource v vI)] with u hu
      change ι u = ι ((q v).symm (q v u))
      rw [(q v).left_inv hu]
  have ιs : ContMDiff (manifoldModel (n + 1)) (closedModel (n + 1)) ∞ ιM := by
    intro v
    rcases local_ v with ⟨vI, h⟩ | ⟨p, hp, h⟩
    · have a := (qfwd v).contMDiffAt ((q v).open_source.mem_nhds (qsource v vI))
      have m : q v v ∈ (c v).target := by
        have s := (c v).map_source (csource v vI)
        have e' : c v (ι v) = q v v := by
          change q v (invFun ι (ι v)) = _
          rw [leftInverse_invFun hι.injective]
        rwa [e'] at s
      have b := (contMDiffOn_symm_of_mem_maximalAtlas (cmem v vI)).contMDiffAt
        ((c v).open_target.mem_nhds m)
      exact (b.comp v a).congr_of_eventuallyEq h
    · have a := Rs p
      rw [hp] at a
      exact (φs.contMDiffAt.comp v a).congr_of_eventuallyEq h
  have ιinj (v : V) : Injective (mfderiv (manifoldModel (n + 1)) (closedModel (n + 1)) ιM v) := by
    rcases local_ v with ⟨vI, -⟩ | ⟨p, hp, h⟩
    · have back : ContMDiffAt (closedModel (n + 1)) (manifoldModel (n + 1)) ∞
          (fun w : M => (q v).symm (c v w)) (ιM v) := by
        have a := (contMDiffOn_of_mem_maximalAtlas (cmem v vI)).contMDiffAt
          ((c v).open_source.mem_nhds (csource v vI))
        have m : c v (ι v) ∈ (q v).target := by
          have e' : c v (ι v) = q v v := by
            change q v (invFun ι (ι v)) = _
            rw [leftInverse_invFun hι.injective]
          rw [e']
          exact (q v).map_source (qsource v vI)
        exact ((qinv v).contMDiffAt ((q v).open_target.mem_nhds m)).comp (ιM v) a
      have comp : (fun w : M => (q v).symm (c v w)) ∘ ιM =ᶠ[𝓝 v] id := by
        filter_upwards [(q v).open_source.mem_nhds (qsource v vI)] with u hu
        change (q v).symm (q v (invFun ι (ι u))) = u
        rw [leftInverse_invFun hι.injective, (q v).left_inv hu]
      have chain := mfderiv_comp v (back.mdifferentiableAt h1) (ιs.mdifferentiableAt h1)
      rw [comp.mfderiv_eq, mfderiv_id] at chain
      intro a b hab
      have ea := DFunLike.congr_fun chain a
      have eb := DFunLike.congr_fun chain b
      exact ea.trans ((congrArg _ hab).trans eb.symm)
    · have Rat : MDifferentiableAt (manifoldModel (n + 1)) (𝓡 (n + 1)) R (κ p) :=
        (Rs p).mdifferentiableAt h1
      have κat : MDifferentiableAt ((closedModel n).prod (𝓡∂ 1)) (manifoldModel (n + 1)) κ p :=
        (hκ.isLocalDiffeomorph.contMDiff p).mdifferentiableAt h1
      have Ginj : Injective (mfderiv ((closedModel n).prod (𝓡∂ 1)) (𝓡 (n + 1)) G p) := by
        set polar : EuclideanSpace ℝ (Fin (n + 1)) → S.space × ℝ :=
          fun y => (dir y, Real.log ‖y‖) with hpolar
        set coords : S.space × EuclideanHalfSpace 1 → S.space × ℝ :=
          fun p => (p.1, p.2.1 0) with hcoords
        have G0 : G p ≠ 0 := by
          rw [hG]
          exact smul_ne_zero (Real.exp_ne_zero _) (ne_zero_of_mem_unit_sphere (e p.1))
        have pol : MDifferentiableAt (𝓡 (n + 1)) ((closedModel n).prod 𝓘(ℝ, ℝ)) polar (G p) := by
          have dirs : ContMDiffAt (𝓡 (n + 1)) (closedModel n) ∞ dir (G p) :=
            e.symm.contMDiff.contMDiffAt.comp _
              (contMDiffOn_direction.contMDiffAt (isOpen_compl_singleton.mem_nhds G0))
          have logs : ContMDiffAt (𝓡 (n + 1)) 𝓘(ℝ, ℝ) ∞
              (fun y : EuclideanSpace ℝ (Fin (n + 1)) => Real.log ‖y‖) (G p) :=
            ((contDiffAt_norm ℝ G0).log (norm_ne_zero_iff.mpr G0)).contMDiffAt
          exact (dirs.prodMk logs).mdifferentiableAt h1
        have eq : polar ∘ G = coords := by
          funext p'
          refine Prod.ext ?_ ?_
          · change e.symm (direction (Real.exp (p'.2.1 0) •
              (e p'.1 : EuclideanSpace ℝ (Fin (n + 1))))) = p'.1
            rw [direction_smul (Real.exp_pos _), e.symm_apply_apply]
          · change Real.log ‖Real.exp (p'.2.1 0) • (e p'.1 : EuclideanSpace ℝ (Fin (n + 1)))‖ =
              p'.2.1 0
            rw [normExp, Real.log_exp]
        have chain := mfderiv_comp p pol (Gs.mdifferentiableAt h1)
        rw [eq] at chain
        have cinj : Injective (mfderiv ((closedModel n).prod (𝓡∂ 1))
            ((closedModel n).prod 𝓘(ℝ, ℝ)) coords p) := by
          have der := (hasMFDerivAt_fst (I := closedModel n) (I' := 𝓡∂ 1) (x := p)).prodMk
            ((hasMFDerivAt_halfCoordinate p.2).comp p
              (hasMFDerivAt_snd (I := closedModel n) (I' := 𝓡∂ 1) (x := p)))
          rw [show mfderiv ((closedModel n).prod (𝓡∂ 1)) ((closedModel n).prod 𝓘(ℝ, ℝ)) coords p =
            _ from der.mfderiv]
          intro a b hab
          obtain ⟨a1, a2⟩ := Prod.ext_iff.mp hab
          refine Prod.ext a1 (PiLp.ext fun i => ?_)
          rw [Subsingleton.elim i 0]
          exact a2
        intro a b hab
        refine cinj ?_
        have ea := DFunLike.congr_fun chain a
        have eb := DFunLike.congr_fun chain b
        exact ea.trans ((congrArg _ hab).trans eb.symm)
      have RGf : R ∘ κ = G := funext RG
      have chain := mfderiv_comp p Rat κat
      rw [RGf] at chain
      have κsurj : Surjective (mfderiv ((closedModel n).prod (𝓡∂ 1)) (manifoldModel (n + 1)) κ p) :=
        ((hκ.isLocalDiffeomorph p).mfderivToContinuousLinearEquiv h1).surjective
      have Rinj : Injective (mfderiv (manifoldModel (n + 1)) (𝓡 (n + 1)) R (κ p)) := by
        intro a b hab
        obtain ⟨a', ha'⟩ := κsurj a
        obtain ⟨b', hb'⟩ := κsurj b
        have eq : a' = b' := by
          refine Ginj ?_
          refine (DFunLike.congr_fun chain a').trans (Eq.trans ?_ (DFunLike.congr_fun chain b').symm)
          change mfderiv (manifoldModel (n + 1)) (𝓡 (n + 1)) R (κ p)
              (mfderiv ((closedModel n).prod (𝓡∂ 1)) (manifoldModel (n + 1)) κ p a') =
            mfderiv (manifoldModel (n + 1)) (𝓡 (n + 1)) R (κ p)
              (mfderiv ((closedModel n).prod (𝓡∂ 1)) (manifoldModel (n + 1)) κ p b')
          rw [ha', hb']
          exact hab
        rw [← ha', ← hb', eq]
      subst hp
      have φat : MDifferentiableAt (𝓡 (n + 1)) (closedModel (n + 1)) φX (R (κ p)) :=
        φs.mdifferentiableAt h1
      have chain' := mfderiv_comp (κ p) φat Rat
      have same : mfderiv (manifoldModel (n + 1)) (closedModel (n + 1)) ιM (κ p) =
          mfderiv (manifoldModel (n + 1)) (closedModel (n + 1)) (φX ∘ R) (κ p) :=
        Filter.EventuallyEq.mfderiv_eq h
      have φinj := ((φdiff (R (κ p))).mfderivToContinuousLinearEquiv h1).injective
      intro a b hab
      rw [same] at hab
      have ea := DFunLike.congr_fun chain' a
      have eb := DFunLike.congr_fun chain' b
      exact Rinj (φinj (ea.symm.trans (hab.trans eb)))
  refine ⟨M, ιM, d, ιs, fun v => ?_, ?_, ?_, fun x t ht => collar x t ht⟩
  · let f : (Fin (n + 1) → ℝ) →ₗ[ℝ] (Fin (n + 1) → ℝ) :=
      (mfderiv (manifoldModel (n + 1)) (closedModel (n + 1)) ιM v).toLinearMap
    have fi : Injective f := ιinj v
    exact ⟨ιinj v, LinearMap.surjective_of_injective fi⟩
  · exact (ι.continuous.isClosedEmbedding hι.injective).isEmbedding
  · change range ι = (φ '' ball 0 1)ᶜ
    refine Subset.antisymm ?_ fun w hw => ?_
    · rintro _ ⟨v, rfl⟩ ⟨y, hy, h⟩
      rw [mem_ball_zero_iff] at hy
      rw [inner y hy.le] at h
      obtain ⟨x, -, hx⟩ := hpre v _ h.symm
      change y = (e x : EuclideanSpace ℝ (Fin (n + 1))) at hx
      rw [hx, mem_sphere_zero_iff_norm.mp (e x).2] at hy
      exact lt_irrefl _ hy
    · rcases (hcover ▸ mem_univ w : w ∈ range ι ∪ range D) with h | ⟨y, rfl⟩
      · exact h
      · have le : ‖(y : EuclideanSpace ℝ (Fin (n + 1)))‖ ≤ 1 := mem_closedBall_zero_iff.mp y.2
        rcases le.lt_or_eq with lt | eq
        · exact (hw ⟨y.1, mem_ball_zero_iff.mpr lt, inner y.1 le⟩).elim
        · exact ⟨outer y.1, (seam y.1 eq).symm⟩

end Novikov.HomotopySphere.EvenSurgery.Closing
