module

public import Novikov.SmoothCobordism.MorseExistence.Quadrant
public import Mathlib.Geometry.Manifold.Instances.Real

@[expose] public section

noncomputable section

open Set Function Filter Topology Module Bundle
open scoped Manifold ContDiff

namespace Novikov.SmoothCobordism.MorseExistence

universe u

abbrev SideModel (k : ℕ) := (Fin k → ℝ) × EuclideanSpace ℝ (Fin 1)

abbrev sideModel (k : ℕ) :
    ModelWithCorners ℝ (SideModel k) (ModelProd (Fin k → ℝ) (EuclideanHalfSpace 1)) :=
  (closedModel k).prod (𝓡∂ 1)

def sideCoord (k : ℕ) : SideModel k →L[ℝ] ℝ :=
  (EuclideanSpace.proj (0 : Fin 1)).comp (ContinuousLinearMap.snd ℝ _ _)

def sideAxis (k : ℕ) : SideModel k := (0, EuclideanSpace.single 0 1)

theorem sideCoord_sideAxis (k : ℕ) : sideCoord k (sideAxis k) = 1 := by
  simp [sideCoord, sideAxis]

theorem finrank_sideModel (k : ℕ) : finrank ℝ (SideModel k) = k + 1 := by simp

theorem range_sideModel (k : ℕ) : range (sideModel k) = {w | 0 ≤ sideCoord k w} := by
  have h : range (sideModel k) = range (closedModel k) ×ˢ range (𝓡∂ 1) :=
    ModelWithCorners.range_prod
  rw [h, ModelWithCorners.range_eq_univ, range_modelWithCornersEuclideanHalfSpace]
  ext w
  simp [sideCoord, mem_prod]

theorem mem_interior_range_sideModel (k : ℕ) (w : SideModel k) :
    w ∈ interior (range (sideModel k)) ↔ 0 < sideCoord k w := by
  have h : range (sideModel k) = range (closedModel k) ×ˢ range (𝓡∂ 1) :=
    ModelWithCorners.range_prod
  rw [h, interior_prod_eq, ModelWithCorners.range_eq_univ, interior_univ,
    interior_range_modelWithCornersEuclideanHalfSpace]
  simp [sideCoord, mem_prod]

section Collar

variable {k : ℕ} {B : CompactManifold.{u} (closedModel k)}

theorem isInteriorPoint_side_iff (p : B × unitInterval) :
    (sideModel k).IsInteriorPoint p ↔ (p.2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by
  have h : p ∈ (sideModel k).interior (B × unitInterval) ↔
      p.1 ∈ (closedModel k).interior B ∧ p.2 ∈ (𝓡∂ 1).interior unitInterval := by
    rw [ModelWithCorners.interior_prod]
    rfl
  change p ∈ (sideModel k).interior (B × unitInterval) ↔ _
  rw [h, ModelWithCorners.interior_eq_univ]
  simp only [mem_univ, true_and]
  constructor
  · intro hp
    have hbd : ∀ t : unitInterval, (𝓡∂ 1).IsBoundaryPoint t → p.2 ≠ t := fun t ht h => by
      subst h
      exact (𝓡∂ 1).isInteriorPoint_iff_not_isBoundaryPoint _ |>.mp hp ht
    have h0 := hbd _ (Icc_isBoundaryPoint_bot (x := (0 : ℝ)) (y := 1))
    have h1 := hbd _ (Icc_isBoundaryPoint_top (x := (0 : ℝ)) (y := 1))
    exact ⟨lt_of_le_of_ne p.2.2.1 fun h => h0 (Subtype.ext h.symm),
      lt_of_le_of_ne p.2.2.2 fun h => h1 (Subtype.ext h)⟩
  · exact fun hp => Icc_isInteriorPoint_interior hp

theorem sideCoord_extend_pos_iff
    {χ : OpenPartialHomeomorph (B × unitInterval)
      (ModelProd (Fin k → ℝ) (EuclideanHalfSpace 1))}
    (hχ : χ ∈ IsManifold.maximalAtlas (sideModel k) ∞ (B × unitInterval))
    {p : B × unitInterval} (hp : p ∈ χ.source) :
    0 < sideCoord k (χ.extend (sideModel k) p) ↔ (p.2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by
  rw [← mem_interior_range_sideModel, ← isInteriorPoint_iff_of_maximalAtlas hχ hp,
    isInteriorPoint_side_iff]

def unitField (q : B × unitInterval) : TangentSpace (sideModel k) q :=
  ((0 : Fin k → ℝ), (1 : TangentSpace (𝓡∂ 1) q.2))

theorem contMDiff_unit_unitInterval :
    ContMDiff (𝓡∂ 1) (𝓡∂ 1).tangent ∞ fun t : unitInterval =>
      (⟨t, (1 : TangentSpace (𝓡∂ 1) t)⟩ : TangentBundle (𝓡∂ 1) unitInterval) := by
  have hproj : ContMDiffOn 𝓘(ℝ) (𝓡∂ 1) ∞ (projIcc (0 : ℝ) 1 zero_le_one) (Icc (0 : ℝ) 1) :=
    contMDiffOn_projIcc
  have hu : UniqueMDiffOn 𝓘(ℝ) (Icc (0 : ℝ) 1) :=
    (uniqueDiffOn_Icc zero_lt_one).uniqueMDiffOn
  have hT := hproj.contMDiffOn_tangentMapWithin (m := ∞) (by simp) hu
  have hsec : ContMDiff (𝓡∂ 1) 𝓘(ℝ).tangent ∞ fun t : unitInterval =>
      (⟨(t : ℝ), (1 : ℝ)⟩ : TangentBundle 𝓘(ℝ) ℝ) := by
    have h : ContMDiff (𝓡∂ 1) (𝓘(ℝ).prod 𝓘(ℝ)) ∞ fun t : unitInterval => ((t : ℝ), (1 : ℝ)) :=
      contMDiff_subtypeVal_Icc.prodMk contMDiff_const
    rw [chartedSpaceSelf_prod] at h
    exact contMDiff_tangentBundleModelSpaceHomeomorph_symm.comp h
  have h := hT.comp_contMDiff hsec fun t => t.2
  refine h.congr fun t => ?_
  have ht : projIcc (0 : ℝ) 1 zero_le_one t = t := projIcc_val zero_le_one t
  refine TotalSpace.ext ht.symm (heq_of_eq ?_)
  change (1 : TangentSpace (𝓡∂ 1) t) =
    mfderivWithin 𝓘(ℝ) (𝓡∂ 1) (projIcc (0 : ℝ) 1 zero_le_one) (Icc 0 1) (t : ℝ) (1 : ℝ)
  change oneTangentSpaceIcc t = _
  rw [oneTangentSpaceIcc_def]
  rfl

theorem contMDiff_unitField :
    ContMDiff (sideModel k) (sideModel k).tangent ∞ fun q : B × unitInterval =>
      (⟨q, unitField q⟩ : TangentBundle (sideModel k) (B × unitInterval)) := by
  have h1 : ContMDiff (sideModel k) (closedModel k).tangent ∞ fun q : B × unitInterval =>
      (⟨q.1, 0⟩ : TangentBundle (closedModel k) B) :=
    (contMDiff_zeroSection ℝ (TangentSpace (closedModel k) : B → Type _)).comp contMDiff_fst
  have h2 : ContMDiff (sideModel k) (𝓡∂ 1).tangent ∞ fun q : B × unitInterval =>
      (⟨q.2, 1⟩ : TangentBundle (𝓡∂ 1) unitInterval) :=
    contMDiff_unit_unitInterval.comp contMDiff_snd
  exact contMDiff_equivTangentBundleProd_symm.comp (h1.prodMk h2)

theorem mfderiv_time_unitField (q : B × unitInterval) :
    (show ℝ from mfderiv (sideModel k) 𝓘(ℝ) (fun y : B × unitInterval => (y.2 : ℝ)) q
      (unitField q)) = 1 := by
  have hval : MDifferentiableAt (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : unitInterval → ℝ) q.2 :=
    (contMDiff_subtypeVal_Icc (n := ∞)).mdifferentiable (by simp) _
  have hsnd : MDifferentiableAt (sideModel k) (𝓡∂ 1) (Prod.snd : B × unitInterval → _) q :=
    mdifferentiableAt_snd
  have h := mfderiv_comp_apply q hval hsnd (unitField q)
  rw [mfderiv_snd] at h
  exact h.trans (mfderiv_subtypeVal_Icc_one q.2)

end Collar

section Cobordism

variable {k : ℕ} {V V' : CompactManifold.{u} (manifoldModel (k + 1))}
  {B : CompactManifold.{u} (closedModel k)} (c : RelativeCobordism V V' B)

def endSet (e : Fin 2) : Set c.total := ![range c.lower, range c.upper] e

def endTime (e : Fin 2) : unitInterval := ![0, 1] e

theorem isClosed_endSet (e : Fin 2) : IsClosed (endSet c e) := by
  fin_cases e
  · exact (isCompact_range c.lower_isSmoothEmbedding.isEmbedding.continuous).isClosed
  · exact (isCompact_range c.upper_isSmoothEmbedding.isEmbedding.continuous).isClosed

theorem disjoint_endSet {e e' : Fin 2} (h : e ≠ e') : Disjoint (endSet c e) (endSet c e') := by
  fin_cases e <;> fin_cases e'
  · exact (h rfl).elim
  · exact c.disjoint_lower_upper
  · exact c.disjoint_lower_upper.symm
  · exact (h rfl).elim

theorem side_mem_endSet_iff (p : B × unitInterval) (e : Fin 2) :
    c.side p ∈ endSet c e ↔ p.2 = endTime e := by
  fin_cases e
  · refine ⟨c.eq_zero_of_side_mem_lower p, fun h => ?_⟩
    obtain ⟨b, t⟩ := p
    obtain rfl : t = 0 := h
    exact ⟨_, (c.side_zero b).symm⟩
  · refine ⟨c.eq_one_of_side_mem_upper p, fun h => ?_⟩
    obtain ⟨b, t⟩ := p
    obtain rfl : t = 1 := h
    exact ⟨_, (c.side_one b).symm⟩

theorem mem_boundary_total_iff (x : c.total) :
    x ∈ (cobordismModel (k + 1)).boundary c.total ↔
      x ∈ range c.side ∨ ∃ e, x ∈ endSet c e := by
  rw [c.boundary_total]
  simp [endSet, Fin.exists_fin_two, or_comm, or_assoc, or_left_comm]

theorem exists_face (p : B × unitInterval)
    {χ : OpenPartialHomeomorph (B × unitInterval)
      (ModelProd (Fin k → ℝ) (EuclideanHalfSpace 1))}
    (hχ : χ ∈ IsManifold.maximalAtlas (sideModel k) ∞ (B × unitInterval))
    {ψ : OpenPartialHomeomorph c.total
      (ModelProd (ManifoldHalfSpace (k + 1)) (EuclideanHalfSpace 1))}
    (hψ : ψ ∈ IsManifold.maximalAtlas (cobordismModel (k + 1)) ∞ c.total)
    (hp : p ∈ χ.source) (hq : c.side p ∈ ψ.source)
    (L : SideModel k →L[ℝ] Model k) (hL : Injective L)
    (hmaps : ∀ w ∈ (χ.extend (sideModel k)).target,
      c.side ((χ.extend (sideModel k)).symm w) ∈ ψ.source)
    (hchart : ∀ w ∈ (χ.extend (sideModel k)).target,
      ψ.extend (cobordismModel (k + 1)) (c.side ((χ.extend (sideModel k)).symm w)) = L w) :
    ∃ i : Fin 2, (∀ w, coord k i (L w) = 0) ∧
      (((p.2 : ℝ) ∈ Ioo (0 : ℝ) 1 ∧
          0 < coord k i.rev (ψ.extend (cobordismModel (k + 1)) (c.side p))) ∨
        ((p.2 : ℝ) ∉ Ioo (0 : ℝ) 1 ∧
          ∃ a : ℝ, 0 < a ∧ ∀ w, coord k i.rev (L w) = a * sideCoord k w)) := by
  set I := cobordismModel (k + 1) with hI
  set w0 := χ.extend (sideModel k) p with hw0
  set T := (χ.extend (sideModel k)).target with hT
  have hw0T : w0 ∈ T := (χ.extend (sideModel k)).map_source (by rwa [χ.extend_source])
  have hw0p : (χ.extend (sideModel k)).symm w0 = p :=
    (χ.extend (sideModel k)).left_inv (by rwa [χ.extend_source])
  have hz0 : ψ.extend I (c.side p) = L w0 := by
    rw [← hchart w0 hw0T, hw0p]
  have hTn : T ∈ 𝓝[range (sideModel k)] w0 := χ.extend_target_mem_nhdsWithin hp
  have hnonneg : ∀ j, ∀ w ∈ T, 0 ≤ coord k j (L w) := fun j w hw => by
    rw [← hchart w hw]
    exact coord_extend_nonneg j _
  have hbd : ∀ w ∈ T, ∃ j, coord k j (L w) = 0 := fun w hw => by
    rw [← hchart w hw]
    refine (mem_boundary_iff hψ (hmaps w hw)).mp ?_
    exact (mem_boundary_total_iff c _).mpr (Or.inl (mem_range_self _))
  have hsmul : ∀ (j : Fin 2) (r : ℝ) (v : SideModel k),
      coord k j (L (w0 + r • v)) = coord k j (L w0) + r * coord k j (L v) := by
    simp
  have hnotcorner : ¬∀ v j, coord k j (L v) = 0 := fun h =>
    not_forall_coord_eq_zero (finrank_sideModel k) L.toLinearMap hL h
  by_cases ht : (p.2 : ℝ) ∈ Ioo (0 : ℝ) 1
  · have hint : 0 < sideCoord k w0 := (sideCoord_extend_pos_iff hχ hp).mpr ht
    have hTnn : T ∈ 𝓝 w0 := by
      rwa [nhdsWithin_eq_nhds.mpr (mem_interior_iff_mem_nhds.mp
        ((mem_interior_range_sideModel k w0).mpr hint))] at hTn
    have hline : ∀ v : SideModel k, ∀ᶠ r : ℝ in 𝓝 0, w0 + r • v ∈ T := fun v => by
      have : Continuous fun r : ℝ => w0 + r • v := by fun_prop
      exact (this.tendsto' 0 w0 (by simp)).eventually hTnn
    have hvanish : ∀ j, coord k j (L w0) = 0 → ∀ v, coord k j (L v) = 0 := by
      intro j hj v
      have hmin : IsLocalMin (fun r : ℝ => coord k j (L w0) + r * coord k j (L v)) 0 := by
        filter_upwards [hline v] with r hr
        rw [zero_mul, add_zero, ← hsmul, hj]
        exact hnonneg j _ hr
      exact hmin.hasDerivAt_eq_zero
        ((hasDerivAt_mul_const (coord k j (L v))).const_add _)
    obtain ⟨i, hi⟩ := hbd w0 hw0T
    refine ⟨i, hvanish i hi, Or.inl ⟨ht, ?_⟩⟩
    rw [hz0]
    refine lt_of_le_of_ne (hnonneg _ _ hw0T) fun h => hnotcorner fun v j => ?_
    obtain rfl | rfl : j = i ∨ j = i.rev := by fin_cases i <;> fin_cases j <;> decide
    · exact hvanish _ hi v
    · exact hvanish _ h.symm v
  · have h0 : sideCoord k w0 = 0 := by
      have h1 : 0 ≤ sideCoord k w0 := by
        have : w0 ∈ range (sideModel k) := χ.extend_target_subset_range hw0T
        rwa [range_sideModel] at this
      exact le_antisymm (not_lt.mp fun h => ht ((sideCoord_extend_pos_iff hχ hp).mp h)) h1
    have hcorner : IsCorner (n := k + 1) (c.side p) := by
      obtain ⟨b, t⟩ := p
      obtain rfl | rfl : t = 0 ∨ t = 1 := by
        rcases t.2.1.lt_or_eq with h | h
        · rcases t.2.2.lt_or_eq with h' | h'
          · exact (ht ⟨h, h'⟩).elim
          · exact Or.inr (Subtype.ext h')
        · exact Or.inl (Subtype.ext h.symm)
      exacts [c.isCorner_side_zero b, c.isCorner_side_one b]
    have hzero : ∀ j, coord k j (L w0) = 0 := fun j => by
      rw [← hz0]
      exact coord_extend_eq_zero_of_isCorner hψ hq hcorner j
    have hline : ∀ v : SideModel k, 0 ≤ sideCoord k v →
        ∀ᶠ r : ℝ in 𝓝[≥] 0, w0 + r • v ∈ T := by
      intro v hv
      have hc : Continuous fun r : ℝ => w0 + r • v := by fun_prop
      have : Tendsto (fun r : ℝ => w0 + r • v) (𝓝[≥] 0) (𝓝[range (sideModel k)] w0) := by
        refine tendsto_nhdsWithin_iff.mpr
          ⟨(hc.tendsto' 0 w0 (by simp)).mono_left nhdsWithin_le_nhds, ?_⟩
        filter_upwards [self_mem_nhdsWithin] with r hr
        rw [range_sideModel]
        change 0 ≤ sideCoord k (w0 + r • v)
        rw [map_add, map_smul, h0, zero_add, smul_eq_mul]
        exact mul_nonneg hr hv
      exact this.eventually hTn
    have hdir : ∀ v : SideModel k, 0 ≤ sideCoord k v →
        ∃ r : ℝ, 0 < r ∧ w0 + r • v ∈ T := by
      intro v hv
      have h := ((hline v hv).filter_mono (nhdsWithin_mono 0 Ioi_subset_Ici_self)).and
        (self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0))
      obtain ⟨r, hr, hr0⟩ := h.exists
      exact ⟨r, hr0, hr⟩
    have hdir_nonneg : ∀ j (v : SideModel k), 0 ≤ sideCoord k v → 0 ≤ coord k j (L v) := by
      intro j v hv
      obtain ⟨r, hr, hrT⟩ := hdir v hv
      have := hnonneg j _ hrT
      rw [hsmul, hzero, zero_add] at this
      exact nonneg_of_mul_nonneg_right this hr
    have htangent : ∀ j (v : SideModel k), sideCoord k v = 0 → coord k j (L v) = 0 := by
      intro j v hv
      have h1 := hdir_nonneg j v hv.ge
      have h2 := hdir_nonneg j (-v) (by simp [hv])
      rw [map_neg, map_neg] at h2
      linarith
    have hlin : ∀ j w, coord k j (L w) = coord k j (L (sideAxis k)) * sideCoord k w := by
      intro j w
      have := htangent j (w - sideCoord k w • sideAxis k) (by simp [sideCoord_sideAxis])
      rw [map_sub, map_sub, map_smul, map_smul, smul_eq_mul, sub_eq_zero] at this
      rw [this, mul_comm]
    have haxis : 0 ≤ sideCoord k (sideAxis k) := by simp [sideCoord_sideAxis]
    have hone : ∃ i, coord k i (L (sideAxis k)) = 0 := by
      obtain ⟨r, hr, hrT⟩ := hdir _ haxis
      obtain ⟨j, hj⟩ := hbd _ hrT
      rw [hsmul, hzero, zero_add] at hj
      exact ⟨j, (mul_eq_zero.mp hj).resolve_left hr.ne'⟩
    obtain ⟨i, hi⟩ := hone
    refine ⟨i, fun w => by rw [hlin, hi, zero_mul], Or.inr ⟨ht,
      coord k i.rev (L (sideAxis k)), ?_, hlin _⟩⟩
    refine lt_of_le_of_ne (hdir_nonneg _ _ haxis) fun h => hnotcorner fun v j => ?_
    obtain rfl | rfl : j = i ∨ j = i.rev := by fin_cases i <;> fin_cases j <;> decide
    · rw [hlin, hi, zero_mul]
    · rw [hlin, ← h, zero_mul]

theorem exists_sideCollar (p : B × unitInterval) :
    ∃ U : Set c.total, IsOpen U ∧ c.side p ∈ U ∧
      ∃ (r : c.total → B × unitInterval)
        (X : (x : c.total) → TangentSpace (cobordismModel (k + 1)) x),
        ContMDiffOn (cobordismModel (k + 1)) (sideModel k) ∞ r U ∧
        ContMDiffOn (cobordismModel (k + 1)) (cobordismModel (k + 1)).tangent ∞
          (fun x => (⟨x, X x⟩ : TangentBundle (cobordismModel (k + 1)) c.total)) U ∧
        (∀ q, c.side q ∈ U → r (c.side q) = q) ∧
        (∀ x ∈ U, ∀ e, x ∈ endSet c e ↔ (r x).2 = endTime e) ∧
        (∀ x ∈ U, (show ℝ from mfderiv (cobordismModel (k + 1)) 𝓘(ℝ)
          (fun y => ((r y).2 : ℝ)) x (X x)) = 1) ∧
        (∀ q, c.side q ∈ U →
          X (c.side q) = mfderiv (sideModel k) (cobordismModel (k + 1)) c.side q (unitField q)) := by
  set I := cobordismModel (k + 1) with hI
  have himm := c.side_isSmoothEmbedding.isImmersion.isImmersionAt p
  set χ := himm.domChart with hχdef
  set ψ := himm.codChart with hψdef
  have hχ : χ ∈ IsManifold.maximalAtlas (sideModel k) ∞ (B × unitInterval) :=
    himm.domChart_mem_maximalAtlas
  have hψ : ψ ∈ IsManifold.maximalAtlas I ∞ c.total := himm.codChart_mem_maximalAtlas
  have hp : p ∈ χ.source := himm.mem_domChart_source
  have hq : c.side p ∈ ψ.source := himm.mem_codChart_source
  set L : SideModel k →L[ℝ] Model k :=
    himm.equiv.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ _ _) with hLdef
  set Linv : Model k →L[ℝ] SideModel k :=
    (ContinuousLinearMap.fst ℝ _ _).comp himm.equiv.symm.toContinuousLinearMap with hLinvdef
  have hLinv : ∀ w, Linv (L w) = w := fun w => by simp [hLdef, hLinvdef]
  have hL : Injective L := LeftInverse.injective hLinv
  set T := (χ.extend (sideModel k)).target with hT
  have hsource : ∀ w ∈ T, (χ.extend (sideModel k)).symm w ∈ χ.source := fun w hw => by
    rw [← χ.extend_source (I := sideModel k)]
    exact (χ.extend (sideModel k)).map_target hw
  have hmaps : ∀ w ∈ T, c.side ((χ.extend (sideModel k)).symm w) ∈ ψ.source := fun w hw =>
    himm.source_subset_preimage_source (hsource w hw)
  have hchart : ∀ w ∈ T, ψ.extend I (c.side ((χ.extend (sideModel k)).symm w)) = L w :=
    fun w hw => himm.writtenInCharts hw
  obtain ⟨i, hi, hcases⟩ := exists_face c p hχ hψ hp hq L hL hmaps hchart
  set w0 := χ.extend (sideModel k) p with hw0
  have hw0T : w0 ∈ T := (χ.extend (sideModel k)).map_source (by rwa [χ.extend_source])
  have hw0p : (χ.extend (sideModel k)).symm w0 = p :=
    (χ.extend (sideModel k)).left_inv (by rwa [χ.extend_source])
  set z0 := ψ.extend I (c.side p) with hz0def
  have hz0 : z0 = L w0 := by rw [← hchart w0 hw0T, hw0p]
  set proj : Model k →L[ℝ] Model k :=
    ContinuousLinearMap.id ℝ _ - (coord k i).smulRight (axis k i) with hproj
  have hproj_apply : ∀ z, proj z = z - coord k i z • axis k i := fun z => rfl
  have hproj_self : ∀ z, coord k i (proj z) = 0 := fun z => by
    rw [hproj_apply, map_sub, map_smul, coord_axis_self, smul_eq_mul, mul_one, sub_self]
  have hproj_rev : ∀ z, coord k i.rev (proj z) = coord k i.rev z := fun z => by
    rw [hproj_apply, map_sub, map_smul, coord_axis]
    have : i.rev ≠ i := by fin_cases i <;> decide
    simp [this]
  have hproj_id : ∀ z, coord k i z = 0 → proj z = z := fun z hz => by
    rw [hproj_apply, hz, zero_smul, sub_zero]
  have hz0i : coord k i z0 = 0 := by rw [hz0]; exact hi _
  have hproj_range : ∀ z ∈ range I, proj z ∈ range I := fun z hz => by
    rw [hI, range_cobordismModel] at hz ⊢
    intro j
    obtain rfl | rfl : j = i ∨ j = i.rev := by fin_cases i <;> fin_cases j <;> decide
    · rw [hproj_self]
    · rw [hproj_rev]; exact hz _
  have hprojt : Tendsto proj (𝓝[range I] z0) (𝓝[range I] z0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · exact (proj.continuous.tendsto' z0 z0 (hproj_id z0 hz0i)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with z hz using hproj_range z hz
  have hLinvz0 : Linv z0 = w0 := by rw [hz0, hLinv]
  have hdimL : ∀ z, coord k i z = 0 → L (Linv z) = z := by
    intro z hz
    have hker : ∀ w, L w ∈ LinearMap.ker (coord k i).toLinearMap := hi
    have hsurj : Surjective (L.toLinearMap.codRestrict _ hker) :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (by rw [finrank_sideModel, finrank_ker_coord])).mp
        (fun a b hab => hL (congrArg Subtype.val hab))
    obtain ⟨w, hw⟩ := hsurj ⟨z, hz⟩
    obtain rfl : L w = z := congrArg Subtype.val hw
    rw [hLinv]
  have hcover : ∀ᶠ z in 𝓝[range I] z0, coord k i z = 0 → Linv z ∈ T := by
    have hLinvt : Tendsto Linv (𝓝[range I] z0) (𝓝 w0) :=
      (Linv.continuous.tendsto' z0 w0 hLinvz0).mono_left nhdsWithin_le_nhds
    have hTn : T ∈ 𝓝[range (sideModel k)] w0 := χ.extend_target_mem_nhdsWithin hp
    obtain ⟨O, hOn, hO⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hTn
    rcases hcases with ⟨ht, _⟩ | ⟨_, a, ha, hlin⟩
    · have hint : 0 < sideCoord k w0 := (sideCoord_extend_pos_iff hχ hp).mpr ht
      have hTnn : T ∈ 𝓝 w0 := by
        rwa [nhdsWithin_eq_nhds.mpr (mem_interior_iff_mem_nhds.mp
          ((mem_interior_range_sideModel k w0).mpr hint))] at hTn
      filter_upwards [hLinvt.eventually hTnn] with z hz _ using hz
    · filter_upwards [hLinvt.eventually hOn, self_mem_nhdsWithin] with z hzO hz hzi
      refine hO ⟨hzO, ?_⟩
      rw [range_sideModel]
      have h1 : 0 ≤ coord k i.rev z := by
        rw [hI, range_cobordismModel] at hz
        exact hz _
      rw [← hdimL z hzi, hlin] at h1
      exact nonneg_of_mul_nonneg_right h1 ha
  have hside_cont : Continuous c.side := c.side_isSmoothEmbedding.isEmbedding.continuous
  have hnear : ∀ O : Set (B × unitInterval), O ∈ 𝓝 p →
      ∀ᶠ x in 𝓝 (c.side p), ∀ q, c.side q = x → q ∈ O := by
    intro O hO
    rw [c.side_isSmoothEmbedding.isEmbedding.nhds_eq_comap, mem_comap] at hO
    obtain ⟨N, hN, hNO⟩ := hO
    filter_upwards [hN] with x hx q hq
    exact hNO (show c.side q ∈ N from hq ▸ hx)
  set Φ := (ψ.extend I).symm with hΦ
  have hψq : Φ z0 = c.side p := (ψ.extend I).left_inv (by rwa [ψ.extend_source])
  have hPhi_cont : Tendsto Φ (𝓝[range I] z0) (𝓝 (c.side p)) := by
    have h := (ψ.continuousAt_extend_symm (I := I) hq).tendsto
    rw [← hψq]
    exact h.mono_left nhdsWithin_le_nhds
  have hend : (p.2 : ℝ) ∉ Ioo (0 : ℝ) 1 → ∀ e, p.2 = endTime e →
      ∀ᶠ z in 𝓝[range I] z0, z ∈ (ψ.extend I).target →
        (Φ z ∈ endSet c e ↔ coord k i.rev z = 0) := by
    intro ht e he
    rcases hcases with ⟨ht', _⟩ | ⟨_, a, ha, hlin⟩
    · exact (ht ht').elim
    have hrev : e.rev ≠ e := by fin_cases e <;> decide
    have hfar : ∀ᶠ x in 𝓝 (c.side p), x ∉ endSet c e.rev := by
      refine (isClosed_endSet c e.rev).isOpen_compl.mem_nhds fun h => ?_
      exact (disjoint_endSet c hrev).le_bot
        ⟨h, (side_mem_endSet_iff c p e).mpr he⟩
    have hp2 : ∀ᶠ q in 𝓝 p, q ∈ χ.source ∧ q.2 ≠ endTime e.rev := by
      refine (χ.open_source.eventually_mem hp).and ?_
      have hne : p.2 ≠ endTime e.rev := by
        rw [he]; fin_cases e <;> simp [endTime]
      exact continuous_snd.continuousAt.eventually_ne hne
    filter_upwards [hPhi_cont.eventually (hnear _ hp2), hPhi_cont.eventually hfar, hcover]
      with z hznear hzfar hzcover hzT
    have hzsrc : Φ z ∈ ψ.source := by
      rw [← ψ.extend_source (I := I)]
      exact (ψ.extend I).map_target hzT
    have hψz : ψ.extend I (Φ z) = z := (ψ.extend I).right_inv hzT
    have hbd := mem_boundary_iff hψ hzsrc
    rw [hψz] at hbd
    have hface : coord k i z = 0 → ∃ q, c.side q = Φ z ∧ q ∈ χ.source ∧ q.2 ≠ endTime e.rev ∧
        coord k i.rev z = a * sideCoord k (χ.extend (sideModel k) q) := by
      intro hzi
      have hw := hzcover hzi
      have h1 : c.side ((χ.extend (sideModel k)).symm (Linv z)) = Φ z := by
        refine (ψ.extend I).injOn (by rw [ψ.extend_source]; exact hmaps _ hw)
          ((ψ.extend I).map_target hzT) ?_
        rw [hchart _ hw, hψz, hdimL z hzi]
      refine ⟨_, h1, (hznear _ h1).1, (hznear _ h1).2, ?_⟩
      rw [(χ.extend (sideModel k)).right_inv hw, ← hlin, hdimL z hzi]
    have hτ : ∀ q ∈ χ.source, (sideCoord k (χ.extend (sideModel k) q) = 0 ↔
        (q.2 : ℝ) ∉ Ioo (0 : ℝ) 1) := by
      intro q hq'
      rw [← sideCoord_extend_pos_iff hχ hq', not_lt]
      have h0 : 0 ≤ sideCoord k (χ.extend (sideModel k) q) := by
        have : χ.extend (sideModel k) q ∈ range (sideModel k) := ⟨χ q, rfl⟩
        rwa [range_sideModel] at this
      exact ⟨fun h => h.le, fun h => le_antisymm h h0⟩
    constructor
    · intro hze
      have hzbd : Φ z ∈ I.boundary c.total :=
        (mem_boundary_total_iff c _).mpr (Or.inr ⟨e, hze⟩)
      by_contra hrevz
      have hzi : coord k i z = 0 := by
        obtain ⟨j, hj⟩ := hbd.mp hzbd
        obtain rfl | rfl : j = i ∨ j = i.rev := by fin_cases i <;> fin_cases j <;> decide
        · exact hj
        · exact (hrevz hj).elim
      obtain ⟨q, hq1, hq2, -, hq4⟩ := hface hzi
      have hqI : (q.2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by
        by_contra h
        rw [(hτ q hq2).mpr h, mul_zero] at hq4
        exact hrevz hq4
      rw [← hq1, side_mem_endSet_iff] at hze
      rw [hze] at hqI
      fin_cases e <;> simp [endTime] at hqI
    · intro hrevz
      by_cases hzi : coord k i z = 0
      · obtain ⟨q, hq1, hq2, hq3, hq4⟩ := hface hzi
        have hq0 : sideCoord k (χ.extend (sideModel k) q) = 0 :=
          (mul_eq_zero.mp (hq4.symm.trans hrevz)).resolve_left ha.ne'
        have hqI := (hτ q hq2).mp hq0
        have hqe : q.2 = endTime e := by
          have h01 : q.2 = 0 ∨ q.2 = 1 := by
            rcases q.2.2.1.lt_or_eq with h | h
            · rcases q.2.2.2.lt_or_eq with h' | h'
              · exact (hqI ⟨h, h'⟩).elim
              · exact Or.inr (Subtype.ext h')
            · exact Or.inl (Subtype.ext h.symm)
          fin_cases e <;> rcases h01 with h | h <;> simp_all [endTime]
        rw [← hq1]
        exact (side_mem_endSet_iff c q e).mpr hqe
      · have hzbd : Φ z ∈ I.boundary c.total := hbd.mpr ⟨_, hrevz⟩
        rcases (mem_boundary_total_iff c _).mp hzbd with ⟨q, hq'⟩ | ⟨e', he'⟩
        · have hqs := (hznear q hq').1
          have h := hchart _ ((χ.extend (sideModel k)).map_source
            (by rwa [χ.extend_source]) : χ.extend (sideModel k) q ∈ T)
          rw [(χ.extend (sideModel k)).left_inv (by rwa [χ.extend_source]), hq', hψz] at h
          exact (hzi (h ▸ hi _)).elim
        · obtain rfl | rfl : e' = e ∨ e' = e.rev := by fin_cases e <;> fin_cases e' <;> decide
          · exact he'
          · exact (hzfar he').elim
  set M : Model k →L[ℝ] SideModel k := Linv.comp proj with hM
  set r : c.total → B × unitInterval :=
    fun x => (χ.extend (sideModel k)).symm (M (ψ.extend I x)) with hr
  have hrp : r (c.side p) = p := by
    change (χ.extend (sideModel k)).symm (Linv (proj z0)) = p
    rw [hproj_id z0 hz0i, hLinvz0, hw0p]
  have hgood : ∀ᶠ z in 𝓝[range I] z0, z ∈ (ψ.extend I).target →
      M z ∈ T ∧ (∀ e, Φ z ∈ endSet c e ↔
        ((χ.extend (sideModel k)).symm (M z)).2 = endTime e) := by
    have hMT : ∀ᶠ z in 𝓝[range I] z0, M z ∈ T := by
      filter_upwards [hprojt.eventually hcover] with z hz using hz (hproj_self z)
    have hMt : Tendsto M (𝓝[range I] z0) (𝓝[T] w0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, hMT⟩
      refine (M.continuous.tendsto' z0 w0 ?_).mono_left nhdsWithin_le_nhds
      change Linv (proj z0) = w0
      rw [hproj_id z0 hz0i, hLinvz0]
    have hsymm : Tendsto (χ.extend (sideModel k)).symm (𝓝[T] w0) (𝓝 p) := by
      have h := (χ.continuousOn_extend_symm (I := sideModel k)) w0 hw0T
      have h2 := h.tendsto
      rwa [hw0p] at h2
    have hrt := hsymm.comp hMt
    have hΦside : ∀ z, z ∈ (ψ.extend I).target → M z ∈ T →
        c.side ((χ.extend (sideModel k)).symm (M z)) = Φ (proj z) := by
      intro z _ hMz
      have h1 := hchart _ hMz
      have h2 : L (M z) = proj z := hdimL _ (hproj_self z)
      rw [h2] at h1
      rw [← h1]
      exact ((ψ.extend I).left_inv (by rw [ψ.extend_source]; exact hmaps _ hMz)).symm
    by_cases ht : (p.2 : ℝ) ∈ Ioo (0 : ℝ) 1
    · have hfar0 : ∀ᶠ x in 𝓝 (c.side p), ∀ e, x ∉ endSet c e := by
        refine eventually_all.mpr fun e => ?_
        refine (isClosed_endSet c e).isOpen_compl.mem_nhds fun h => ?_
        have h' : p.2 = endTime e := (side_mem_endSet_iff c p e).mp h
        rw [h'] at ht
        fin_cases e <;> simp [endTime] at ht
      have hfar : ∀ᶠ z in 𝓝[range I] z0, ∀ e, Φ z ∉ endSet c e := hPhi_cont.eventually hfar0
      have htime : ∀ᶠ z in 𝓝[range I] z0,
          (((χ.extend (sideModel k)).symm (M z)).2 : ℝ) ∈ Ioo (0 : ℝ) 1 :=
        ((continuous_subtype_val.comp continuous_snd).continuousAt.tendsto.comp hrt).eventually
          (isOpen_Ioo.mem_nhds ht)
      filter_upwards [hfar, htime, hMT] with z h1 h2 h3 _
      refine ⟨h3, fun e => ⟨fun h => (h1 e h).elim, fun h => ?_⟩⟩
      rw [h] at h2
      fin_cases e <;> simp [endTime] at h2
    · have h01 : ∃ e0, p.2 = endTime e0 := by
        rcases p.2.2.1.lt_or_eq with h | h
        · rcases p.2.2.2.lt_or_eq with h' | h'
          · exact (ht ⟨h, h'⟩).elim
          · exact ⟨1, Subtype.ext h'⟩
        · exact ⟨0, Subtype.ext h.symm⟩
      obtain ⟨e0, he0⟩ := h01
      have hrev : e0.rev ≠ e0 := by fin_cases e0 <;> decide
      have hfar : ∀ᶠ z in 𝓝[range I] z0, Φ z ∉ endSet c e0.rev := by
        refine hPhi_cont.eventually ((isClosed_endSet c _).isOpen_compl.mem_nhds fun h => ?_)
        exact (disjoint_endSet c hrev).le_bot ⟨h, (side_mem_endSet_iff c p e0).mpr he0⟩
      have htime : ∀ᶠ z in 𝓝[range I] z0,
          ((χ.extend (sideModel k)).symm (M z)).2 ≠ endTime e0.rev := by
        have hne : p.2 ≠ endTime e0.rev := by
          rw [he0]; fin_cases e0 <;> simp [endTime]
        exact (continuous_snd.continuousAt.tendsto.comp hrt).eventually_ne hne
      have hmeet := hend ht e0 he0
      filter_upwards [hfar, htime, hMT, hmeet, hprojt.eventually hmeet,
        hprojt.eventually (show (ψ.extend I).target ∈ 𝓝[range I] z0 from
          ψ.extend_target_mem_nhdsWithin hq)]
        with z h1 h2 h3 h4 h5 h6 hzT
      refine ⟨h3, fun e => ?_⟩
      obtain rfl | rfl : e = e0 ∨ e = e0.rev := by fin_cases e0 <;> fin_cases e <;> decide
      · rw [h4 hzT, ← side_mem_endSet_iff c _ e, hΦside z hzT h3, h5 h6, hproj_rev]
      · exact ⟨fun h => (h1 h).elim, fun h => (h2 h).elim⟩
  obtain ⟨N0, hN0, hz0N0, hN0sub⟩ := mem_nhdsWithin.mp hgood
  set U := ψ.source ∩ ψ.extend I ⁻¹' N0 with hU
  have hUo : IsOpen U :=
    ((ψ.continuousOn_extend (I := I)).mono (by rw [ψ.extend_source])).isOpen_inter_preimage
      ψ.open_source hN0
  have hUmem : c.side p ∈ U := ⟨hq, hz0N0⟩
  obtain ⟨U', hU'sub, hU'o, hU'mem⟩ := mem_nhds_iff.mp
    (inter_mem (hUo.mem_nhds hUmem) (hnear _ (χ.open_source.mem_nhds hp)))
  have hU'src : U' ⊆ ψ.source := fun x hx => (hU'sub hx).1.1
  have htarget : ∀ x ∈ U', ψ.extend I x ∈ (ψ.extend I).target := fun x hx =>
    (ψ.extend I).map_source (by rw [ψ.extend_source]; exact hU'src hx)
  have hleft : ∀ x ∈ U', Φ (ψ.extend I x) = x := fun x hx =>
    (ψ.extend I).left_inv (by rw [ψ.extend_source]; exact hU'src hx)
  have hprops : ∀ x ∈ U', M (ψ.extend I x) ∈ T ∧ (∀ e, x ∈ endSet c e ↔ (r x).2 = endTime e) := by
    intro x hx
    have h := hN0sub ⟨(hU'sub hx).1.2, ψ.extend_target_subset_range (htarget x hx)⟩
      (htarget x hx)
    rw [hleft x hx] at h
    exact h
  set Y : c.total → Model k := fun x =>
    L (mfderiv (sideModel k) 𝓘(ℝ, SideModel k) (χ.extend (sideModel k)) (r x) (unitField (r x)))
    with hY
  set X : (x : c.total) → TangentSpace I x := fun x =>
    mfderivWithin 𝓘(ℝ, Model k) I Φ (ψ.extend I).target (ψ.extend I x) (Y x) with hX
  have hr_smooth : ContMDiffOn I (sideModel k) ∞ r U' := by
    have h1 : ContMDiffOn I 𝓘(ℝ, SideModel k) ∞ (fun x => M (ψ.extend I x)) U' :=
      M.contMDiff.comp_contMDiffOn ((ψ.contMDiffOn_extend hψ).mono hU'src)
    exact (contMDiffOn_extend_symm hχ).comp h1 fun x hx => by
      rw [mem_preimage, ← χ.extend_target']
      exact (hprops x hx).1
  have hrsrc : ∀ x ∈ U', r x ∈ χ.source := fun x hx => hsource _ (hprops x hx).1
  have hΦsmooth : ContMDiffOn 𝓘(ℝ, Model k) I ∞ Φ (ψ.extend I).target := by
    rw [ψ.extend_target']
    exact contMDiffOn_extend_symm hψ
  have huniq : UniqueMDiffOn 𝓘(ℝ, Model k) (ψ.extend I).target := by
    refine UniqueDiffOn.uniqueMDiffOn ?_
    rw [ψ.extend_target]
    exact I.uniqueDiffOn_preimage ψ.open_target
  have hY_smooth : ContMDiffOn I 𝓘(ℝ, Model k) ∞ Y U' := by
    have hχs : ContMDiffOn (sideModel k) 𝓘(ℝ, SideModel k) ∞ (χ.extend (sideModel k)) χ.source :=
      χ.contMDiffOn_extend hχ
    have hT1 := hχs.contMDiffOn_tangentMapWithin (m := ∞) (by simp) χ.open_source.uniqueMDiffOn
    have h1 : ContMDiffOn I (sideModel k).tangent ∞
        (fun x => (⟨r x, unitField (r x)⟩ : TangentBundle (sideModel k) (B × unitInterval))) U' :=
      contMDiff_unitField.comp_contMDiffOn hr_smooth
    have h2 := hT1.comp h1 fun x hx => hrsrc x hx
    have h3 : ContMDiffOn I 𝓘(ℝ, SideModel k) ∞ (fun x => (tangentBundleModelSpaceHomeomorph
        𝓘(ℝ, SideModel k) (tangentMapWithin (sideModel k) 𝓘(ℝ, SideModel k)
          (χ.extend (sideModel k)) χ.source ⟨r x, unitField (r x)⟩)).2) U' := by
      exact (contMDiff_snd_tangentBundle_modelSpace (SideModel k)
        𝓘(ℝ, SideModel k)).comp_contMDiffOn h2
    refine L.contMDiff.comp_contMDiffOn (h3.congr fun x hx => ?_)
    change _ = mfderivWithin (sideModel k) 𝓘(ℝ, SideModel k) (χ.extend (sideModel k)) χ.source
      (r x) (unitField (r x))
    rw [mfderivWithin_of_isOpen χ.open_source (hrsrc x hx)]
  have hX_smooth : ContMDiffOn I I.tangent ∞
      (fun x => (⟨x, X x⟩ : TangentBundle I c.total)) U' := by
    have hT1 := hΦsmooth.contMDiffOn_tangentMapWithin (m := ∞) (by simp) huniq
    have h1 : ContMDiffOn I 𝓘(ℝ, Model k).tangent ∞
        (fun x => (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, Model k)).symm (ψ.extend I x, Y x))
        U' := by
      have h2 : ContMDiffOn I (𝓘(ℝ, Model k).prod 𝓘(ℝ, Model k)) ∞
          (fun x => (ψ.extend I x, Y x)) U' :=
        ((ψ.contMDiffOn_extend hψ).mono hU'src).prodMk hY_smooth
      rw [chartedSpaceSelf_prod] at h2
      exact (contMDiff_tangentBundleModelSpaceHomeomorph_symm (n := ∞)
        (I := 𝓘(ℝ, Model k))).comp_contMDiffOn h2
    have h3 := hT1.comp h1 fun x hx => htarget x hx
    refine h3.congr fun x hx => ?_
    exact TotalSpace.ext (hleft x hx).symm (by
      change HEq (X x) (mfderivWithin 𝓘(ℝ, Model k) I Φ (ψ.extend I).target (ψ.extend I x) (Y x))
      rfl)
  refine ⟨U', hU'o, hU'mem, r, X, hr_smooth, hX_smooth, ?_, fun x hx => (hprops x hx).2, ?_, ?_⟩
  · intro q hq'
    have hqs : q ∈ χ.source := (hU'sub hq').2 q rfl
    have hmem : χ.extend (sideModel k) q ∈ T :=
      (χ.extend (sideModel k)).map_source (by rwa [χ.extend_source])
    have hleftq : (χ.extend (sideModel k)).symm (χ.extend (sideModel k) q) = q :=
      (χ.extend (sideModel k)).left_inv (by rwa [χ.extend_source])
    have h := hchart _ hmem
    rw [hleftq] at h
    change (χ.extend (sideModel k)).symm (Linv (proj (ψ.extend I (c.side q)))) = q
    rw [h, hproj_id _ (hi _), hLinv, hleftq]
  · intro x hx
    set g : c.total → ℝ := fun y => ((r y).2 : ℝ) with hg
    have hg_smooth : ContMDiffOn I 𝓘(ℝ) ∞ g U' :=
      (contMDiff_subtypeVal_Icc.comp contMDiff_snd).comp_contMDiffOn hr_smooth
    have hg_at : MDifferentiableAt I 𝓘(ℝ) g x :=
      ((hg_smooth x hx).contMDiffAt (hU'o.mem_nhds hx)).mdifferentiableAt (by simp)
    set z := ψ.extend I x with hz
    have hzT : z ∈ (ψ.extend I).target := htarget x hx
    set S := (ψ.extend I).target ∩ Φ ⁻¹' U' with hS
    have hΦz : MDifferentiableWithinAt 𝓘(ℝ, Model k) I Φ (ψ.extend I).target z :=
      (hΦsmooth z hzT).mdifferentiableWithinAt (by simp)
    have hchain := mfderiv_comp_mfderivWithin z (I'' := 𝓘(ℝ)) (g := g)
      (by rw [hleft x hx]; exact hg_at) hΦz (huniq z hzT)
    set G : SideModel k → ℝ := fun w => (((χ.extend (sideModel k)).symm w).2 : ℝ) with hG
    have hGsmooth : ContMDiffOn 𝓘(ℝ, SideModel k) 𝓘(ℝ) ∞ G T :=
      (contMDiff_subtypeVal_Icc.comp contMDiff_snd).comp_contMDiffOn
        (show ContMDiffOn 𝓘(ℝ, SideModel k) (sideModel k) ∞ (χ.extend (sideModel k)).symm T by
          rw [hT, χ.extend_target']
          exact contMDiffOn_extend_symm hχ)
    have hTuniq : UniqueMDiffOn 𝓘(ℝ, SideModel k) T := by
      refine UniqueDiffOn.uniqueMDiffOn ?_
      rw [hT, χ.extend_target]
      exact (sideModel k).uniqueDiffOn_preimage χ.open_target
    have hMz : M z ∈ T := (hprops x hx).1
    have hSM : MapsTo M S T := fun y hy => by
      have h := (hprops _ hy.2).1
      rwa [(ψ.extend I).right_inv hy.1] at h
    have hSuniq : UniqueMDiffWithinAt 𝓘(ℝ, Model k) S z :=
      (huniq z hzT).inter' ((hΦsmooth.continuousOn z hzT).preimage_mem_nhdsWithin
        (by rw [hleft x hx]; exact hU'o.mem_nhds hx))
    have hcongr : mfderivWithin 𝓘(ℝ, Model k) 𝓘(ℝ) (g ∘ Φ) (ψ.extend I).target z =
        mfderivWithin 𝓘(ℝ, Model k) 𝓘(ℝ) (G ∘ M) S z := by
      rw [← mfderivWithin_subset inter_subset_left hSuniq
        (hg_at.comp_mdifferentiableWithinAt_of_eq z hΦz (hleft x hx))]
      have h : EqOn (g ∘ Φ) (G ∘ M) S := fun y hy => by
        change (((χ.extend (sideModel k)).symm (M (ψ.extend I (Φ y)))).2 : ℝ) = _
        rw [(ψ.extend I).right_inv hy.1]
        rfl
      exact mfderivWithin_congr_of_mem h ⟨hzT, by rw [mem_preimage, hleft x hx]; exact hx⟩
    have hGdiff : MDifferentiableWithinAt 𝓘(ℝ, SideModel k) 𝓘(ℝ) G T (M z) :=
      (hGsmooth _ hMz).mdifferentiableWithinAt (by simp)
    have hMdiff : MDifferentiableWithinAt 𝓘(ℝ, Model k) 𝓘(ℝ, SideModel k) M S z :=
      M.mdifferentiableAt.mdifferentiableWithinAt
    have hchain2 := mfderivWithin_comp z hGdiff hMdiff hSM hSuniq
    have hrx : r x ∈ χ.source := hrsrc x hx
    set u : SideModel k :=
      mfderiv (sideModel k) 𝓘(ℝ, SideModel k) (χ.extend (sideModel k)) (r x) (unitField (r x))
      with hu
    have hMY : M (Y x) = u := by
      change Linv (proj (L u)) = u
      rw [hproj_id _ (hi _), hLinv]
    have hMz' : M z = χ.extend (sideModel k) (r x) := by
      change M z = χ.extend (sideModel k) ((χ.extend (sideModel k)).symm (M z))
      rw [(χ.extend (sideModel k)).right_inv hMz]
    have h5 : (show ℝ from mfderivWithin 𝓘(ℝ, SideModel k) 𝓘(ℝ) G T (M z) u) = 1 := by
      have hχat : MDifferentiableWithinAt (sideModel k) 𝓘(ℝ, SideModel k) (χ.extend (sideModel k))
          χ.source (r x) :=
        (χ.contMDiffOn_extend hχ (r x) hrx).mdifferentiableWithinAt (by simp)
      have hmt : MapsTo (χ.extend (sideModel k)) χ.source T := fun y hy =>
        (χ.extend (sideModel k)).map_source (by rwa [χ.extend_source])
      have h6 := mfderivWithin_comp (r x) (I'' := 𝓘(ℝ)) (g := G) (u := T)
        (hMz' ▸ hGdiff) hχat hmt (χ.open_source.uniqueMDiffOn _ hrx)
      have h7 : mfderivWithin (sideModel k) 𝓘(ℝ) (G ∘ χ.extend (sideModel k)) χ.source (r x) =
          mfderiv (sideModel k) 𝓘(ℝ) (fun y : B × unitInterval => (y.2 : ℝ)) (r x) := by
        rw [← mfderivWithin_of_isOpen χ.open_source hrx]
        have h : EqOn (G ∘ χ.extend (sideModel k)) (fun y : B × unitInterval => (y.2 : ℝ))
            χ.source := fun y hy => by
          change (((χ.extend (sideModel k)).symm (χ.extend (sideModel k) y)).2 : ℝ) = _
          rw [(χ.extend (sideModel k)).left_inv (by rwa [χ.extend_source])]
        exact mfderivWithin_congr_of_mem h hrx
      have h8 := DFunLike.congr_fun (h7.symm.trans h6) (unitField (r x))
      rw [mfderivWithin_of_isOpen χ.open_source hrx, ← hMz'] at h8
      exact h8.symm.trans (mfderiv_time_unitField (r x))
    have h9 := DFunLike.congr_fun hchain (Y x)
    rw [hcongr, hchain2, mfderivWithin_eq_fderivWithin (f := M), M.fderivWithin
      (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.mp hSuniq)] at h9
    have h10 : (show ℝ from mfderivWithin 𝓘(ℝ, SideModel k) 𝓘(ℝ) G T (M z) (M (Y x))) = 1 := by
      rw [hMY]; exact h5
    have h11 := h9.symm.trans h10
    change (show ℝ from mfderiv I 𝓘(ℝ) g (Φ z) (X x)) = 1 at h11
    rwa [hleft x hx] at h11
  · intro q hq'
    have hqs : q ∈ χ.source := (hU'sub hq').2 q rfl
    have hrq : r (c.side q) = q := by
      have hmem : χ.extend (sideModel k) q ∈ T :=
        (χ.extend (sideModel k)).map_source (by rwa [χ.extend_source])
      have hleftq : (χ.extend (sideModel k)).symm (χ.extend (sideModel k) q) = q :=
        (χ.extend (sideModel k)).left_inv (by rwa [χ.extend_source])
      have h := hchart _ hmem
      rw [hleftq] at h
      change (χ.extend (sideModel k)).symm (Linv (proj (ψ.extend I (c.side q)))) = q
      rw [h, hproj_id _ (hi _), hLinv, hleftq]
    have hχq : MDifferentiableAt (sideModel k) 𝓘(ℝ, SideModel k) (χ.extend (sideModel k)) q :=
      ((χ.contMDiffOn_extend hχ q hqs).contMDiffAt
        (χ.open_source.mem_nhds hqs)).mdifferentiableAt (n := ∞) (by simp)
    have hsq : MDifferentiableAt (sideModel k) I c.side q :=
      c.side_isSmoothEmbedding.contMDiff.mdifferentiable (by simp) q
    have hψs : MDifferentiableAt I 𝓘(ℝ, Model k) (ψ.extend I) (c.side q) :=
      ((ψ.contMDiffOn_extend hψ _ (hU'src hq')).contMDiffAt
        (ψ.open_source.mem_nhds (hU'src hq'))).mdifferentiableAt (n := ∞) (by simp)
    have hcomp : mfderiv (sideModel k) 𝓘(ℝ, Model k) (ψ.extend I ∘ c.side) q =
        (L : SideModel k →L[ℝ] Model k).comp
          (mfderiv (sideModel k) 𝓘(ℝ, SideModel k) (χ.extend (sideModel k)) q) := by
      have h : (ψ.extend I ∘ c.side) =ᶠ[𝓝 q] (L ∘ χ.extend (sideModel k)) := by
        filter_upwards [χ.open_source.mem_nhds hqs] with y hy
        have h := hchart _ ((χ.extend (sideModel k)).map_source
          (by rwa [χ.extend_source]) : χ.extend (sideModel k) y ∈ T)
        rwa [(χ.extend (sideModel k)).left_inv (by rwa [χ.extend_source])] at h
      rw [h.mfderiv_eq, mfderiv_comp q L.mdifferentiableAt hχq, mfderiv_eq_fderiv (f := L),
        L.fderiv]
      rfl
    have hopen : IsOpen (c.side ⁻¹' U') := hU'o.preimage hside_cont
    have hzT := htarget _ hq'
    have h := mfderivWithin_comp_of_eq (I := sideModel k) (I' := 𝓘(ℝ, Model k)) (I'' := I)
      (g := Φ) (f := ψ.extend I ∘ c.side) (s := c.side ⁻¹' U') (u := (ψ.extend I).target) (x := q)
      ((hΦsmooth _ hzT).mdifferentiableWithinAt (by simp))
      (hψs.comp q hsq).mdifferentiableWithinAt
      (fun y hy => htarget _ hy) (hopen.uniqueMDiffOn _ hq') rfl
    rw [mfderivWithin_of_isOpen hopen hq', mfderivWithin_of_isOpen hopen hq', hcomp] at h
    have h2 : (Φ ∘ (ψ.extend I ∘ c.side)) =ᶠ[𝓝 q] c.side := by
      filter_upwards [hopen.mem_nhds hq'] with y hy using hleft _ hy
    rw [h2.mfderiv_eq] at h
    have h3 := DFunLike.congr_fun h (unitField q)
    change mfderivWithin 𝓘(ℝ, Model k) I Φ (ψ.extend I).target (ψ.extend I (c.side q))
      (L (mfderiv (sideModel k) 𝓘(ℝ, SideModel k) (χ.extend (sideModel k)) (r (c.side q))
        (unitField (r (c.side q))))) = _
    rw [hrq]
    exact h3.symm

end Cobordism

end Novikov.SmoothCobordism.MorseExistence
