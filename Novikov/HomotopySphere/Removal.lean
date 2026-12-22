module

public import Novikov.HomotopySphere.Rotation

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace Filter Module
open scoped Manifold ContDiff unitInterval

namespace Novikov.HomotopySphere

universe u

open SmoothCobordism (closedModel IsSmoothOpenEmbedding CompactManifold BoundaryParametrization
  HandleSphere)

variable {n : ℕ}

theorem norm_le_coordinateNorm (y : Fin n → ℝ) : ‖y‖ ≤ coordinateNorm y := by
  refine (pi_norm_le_iff_of_nonneg (coordinateNorm_nonneg y)).2 fun i => ?_
  rw [Real.norm_eq_abs, coordinateNorm]
  refine Real.abs_le_sqrt ?_
  exact Finset.single_le_sum (f := fun i => y i ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

theorem exists_interiorBallChart (V : CompactManifold.{u} (manifoldModel (n + 1))) [Nonempty V] :
    ∃ κ : OpenPartialHomeomorph (Fin (n + 1) → ℝ) V,
      κ.source = {y | coordinateNorm y < 3} ∧
      ContMDiffOn 𝓘(ℝ, Fin (n + 1) → ℝ) (manifoldModel (n + 1)) ∞ κ κ.source ∧
      ContMDiffOn (manifoldModel (n + 1)) 𝓘(ℝ, Fin (n + 1) → ℝ) ∞ κ.symm κ.target ∧
      κ.target ⊆ (manifoldModel (n + 1)).interior V := by
  obtain ⟨x⟩ : Nonempty V := inferInstance
  set c := extChartAt (manifoldModel (n + 1)) x with hc
  have h₁ : c.target ∈ 𝓝[range (manifoldModel (n + 1))] (c x) := extChartAt_target_mem_nhdsWithin x
  have h₂ : c x ∈ closure (interior (range (manifoldModel (n + 1)))) :=
    (manifoldModel (n + 1)).range_subset_closure_interior (extChartAt_target_subset_range x (mem_extChartAt_target x))
  have h₃ : (interior (range (manifoldModel (n + 1))) ∩ c.target).Nonempty := by
    have := mem_closure_iff_nhdsWithin_neBot.1 h₂
    have h₄ : c.target ∈ 𝓝[interior (range (manifoldModel (n + 1)))] (c x) := nhdsWithin_mono _ interior_subset h₁
    exact Filter.nonempty_of_mem (Filter.inter_mem self_mem_nhdsWithin h₄)
  have ho : IsOpen (interior (range (manifoldModel (n + 1))) ∩ c.target) := by
    have e : interior (range (manifoldModel (n + 1))) ∩ c.target =
        interior (range (manifoldModel (n + 1))) ∩ (manifoldModel (n + 1)).symm ⁻¹' (chartAt (ManifoldHalfSpace (n + 1)) x).target := by
      rw [hc, extChartAt_target]
      ext y
      exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, interior_subset h.1⟩⟩
    rw [e]
    exact isOpen_interior.inter
      ((chartAt (ManifoldHalfSpace (n + 1)) x).open_target.preimage (manifoldModel (n + 1)).continuous_symm)
  obtain ⟨v, hv⟩ := h₃
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 ho v hv
  set a : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) := fun y => v + (r / 3) • y with ha
  set b : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) := fun w => (3 / r) • (w - v) with hb
  have hr1 : r / 3 * (3 / r) = 1 := by field_simp
  have hr2 : 3 / r * (r / 3) = 1 := by field_simp
  have hab : ∀ w, a (b w) = w := fun w => by
    change v + (r / 3) • ((3 / r) • (w - v)) = w
    rw [smul_smul, hr1, one_smul, add_sub_cancel]
  have hba : ∀ y, b (a y) = y := fun y => by
    change (3 / r) • (v + (r / 3) • y - v) = y
    rw [add_sub_cancel_left, smul_smul, hr2, one_smul]
  have has : ContDiff ℝ ∞ a := by rw [ha]; fun_prop
  have hbs : ContDiff ℝ ∞ b := by rw [hb]; fun_prop
  have haS : ∀ y, coordinateNorm y < 3 → a y ∈ interior (range (manifoldModel (n + 1))) ∩ c.target := fun y hy => by
    refine hball ?_
    change dist (v + (r / 3) • y) v < r
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ r / 3)]
    calc r / 3 * ‖y‖ < r / 3 * 3 :=
          mul_lt_mul_of_pos_left ((norm_le_coordinateNorm y).trans_lt hy) (by positivity)
      _ = r := by ring
  set κ : OpenPartialHomeomorph (Fin (n + 1) → ℝ) V :=
    { toFun := fun y => c.symm (a y)
      invFun := fun z => b (c z)
      source := {y | coordinateNorm y < 3}
      target := c.source ∩ c ⁻¹' {w | coordinateNorm (b w) < 3}
      map_source' := fun y hy => ⟨c.map_target (haS y hy).2, by
        change coordinateNorm (b (c (c.symm (a y)))) < 3
        rw [c.right_inv (haS y hy).2, hba]
        exact hy⟩
      map_target' := fun z hz => hz.2
      left_inv' := fun y hy => by
        rw [c.right_inv (haS y hy).2, hba]
      right_inv' := fun z hz => by
        rw [hab, c.left_inv hz.1]
      open_source := isOpen_lt continuous_coordinateNorm continuous_const
      open_target := (continuousOn_extChartAt x).isOpen_inter_preimage (isOpen_extChartAt_source x)
        (isOpen_lt (continuous_coordinateNorm.comp hbs.continuous) continuous_const)
      continuousOn_toFun := (continuousOn_extChartAt_symm x).comp has.continuous.continuousOn
        fun y hy => (haS y hy).2
      continuousOn_invFun := hbs.continuous.comp_continuousOn
        ((continuousOn_extChartAt x).mono inter_subset_left) } with hκ
  refine ⟨κ, rfl, ?_, ?_, fun z hz => ?_⟩
  · exact (contMDiffOn_extChartAt_symm x).comp has.contMDiff.contMDiffOn
      fun y hy => (haS y hy).2
  · refine hbs.contMDiff.comp_contMDiffOn (contMDiffOn_extChartAt.mono fun z hz => ?_)
    rw [← extChartAt_source (manifoldModel (n + 1))]
    exact hz.1
  · have hm : a (b (c z)) ∈ interior (range (manifoldModel (n + 1))) ∩ c.target := haS _ hz.2
    rw [hab] at hm
    have hzs : z ∈ (chartAt (ManifoldHalfSpace (n + 1)) x).source := by
      rw [← extChartAt_source (manifoldModel (n + 1))]
      exact hz.1
    exact ((manifoldModel (n + 1)).isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp) (chart_mem_atlas _ x) hzs).2
      (interior_maximal inter_subset_right ho hm)

theorem exists_extension_subtype {α γ : Type*} {P : γ → Prop} (f : α → γ) (d : {c // P c}) :
    ∃ G : α → {c // P c}, ∀ a, P (f a) → (G a).1 = f a := by
  classical
  refine ⟨fun a => if h : P (f a) then ⟨f a, h⟩ else d, fun a h => ?_⟩
  exact congrArg Subtype.val (dite_eq_left h)

def sphereCoords {S : Type*} [TopologicalSpace S] [ChartedSpace (Fin n → ℝ) S]
    (Φ : S ≃ₘ⟮closedModel n, 𝓡 n⟯ HandleSphere (n + 1)) (s : S) : Fin (n + 1) → ℝ :=
  (discCoords (n + 1)).symm (Φ s).1

theorem coordinateNorm_sphereCoords {S : Type*} [TopologicalSpace S]
    [ChartedSpace (Fin n → ℝ) S] (Φ : S ≃ₘ⟮closedModel n, 𝓡 n⟯ HandleSphere (n + 1)) (s : S) :
    coordinateNorm (sphereCoords Φ s) = 1 := by
  rw [coordinateNorm_eq_norm, sphereCoords, (discCoords (n + 1)).apply_symm_apply]
  exact mem_sphere_zero_iff_norm.1 (Φ s).2

theorem contMDiff_sphereCoords {S : Type*} [TopologicalSpace S] [ChartedSpace (Fin n → ℝ) S]
    (Φ : S ≃ₘ⟮closedModel n, 𝓡 n⟯ HandleSphere (n + 1)) :
    ContMDiff (closedModel n) 𝓘(ℝ, Fin (n + 1) → ℝ) ∞ (sphereCoords Φ) := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) := ⟨finrank_euclideanSpace_fin⟩
  have h₁ : ContMDiff (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) ∞
      (Subtype.val : HandleSphere (n + 1) → EuclideanSpace ℝ (Fin (n + 1))) :=
    contMDiff_coe_sphere
  exact (discCoords (n + 1)).symm.contDiff.contMDiff.comp (h₁.comp Φ.contMDiff)

def sphereNormalize (n : ℕ) (y : Fin (n + 1) → ℝ) : HandleSphere (n + 1) :=
  ⟨if y = 0 then EuclideanSpace.single 0 1 else (coordinateNorm y)⁻¹ • discCoords (n + 1) y, by
    rw [mem_sphere_zero_iff_norm]
    split
    · simp
    · next h =>
      have h' := coordinateNorm_pos h
      rw [norm_smul, ← coordinateNorm_eq_norm, Real.norm_of_nonneg (inv_nonneg.2 h'.le),
        inv_mul_cancel₀ h'.ne']⟩

theorem sphereNormalize_val {y : Fin (n + 1) → ℝ} (hy : y ≠ 0) :
    (sphereNormalize n y).1 = (coordinateNorm y)⁻¹ • discCoords (n + 1) y :=
  ite_eq_right hy

theorem contMDiffAt_sphereNormalize {y : Fin (n + 1) → ℝ} (hy : y ≠ 0) :
    ContMDiffAt 𝓘(ℝ, Fin (n + 1) → ℝ) (𝓡 n) ∞ (sphereNormalize n) y := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) := ⟨finrank_euclideanSpace_fin⟩
  set U : Opens (Fin (n + 1) → ℝ) := ⟨{0}ᶜ, isOpen_compl_singleton⟩ with hU
  have hs : ContMDiff 𝓘(ℝ, Fin (n + 1) → ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) ∞
      fun z : U => (coordinateNorm z.1)⁻¹ • discCoords (n + 1) z.1 := by
    intro z
    have h₁ : ContDiffAt ℝ ∞ (fun w : Fin (n + 1) → ℝ =>
        (coordinateNorm w)⁻¹ • discCoords (n + 1) w) z.1 :=
      ((contDiffAt_coordinateNorm z.2).inv (coordinateNorm_pos z.2).ne').smul
        (discCoords (n + 1)).contDiff.contDiffAt
    exact h₁.contMDiffAt.comp z contMDiff_subtype_val.contMDiffAt
  have hm : ∀ z : U, (coordinateNorm z.1)⁻¹ • discCoords (n + 1) z.1 ∈
      sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 := fun z => by
    rw [← sphereNormalize_val z.2]
    exact (sphereNormalize n z.1).2
  have h₂ := hs.codRestrict_sphere (n := n) hm
  refine (contMDiffAt_subtype_iff (U := U) (x := ⟨y, hy⟩)).1 ?_
  refine (h₂ ⟨y, hy⟩).congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
  exact Subtype.ext (sphereNormalize_val z.2)

theorem exists_holedManifold [NeZero n] {M S : OrientedHomotopySphere.{u} n}
    (V : CompactManifold.{u} (manifoldModel (n + 1)))
    (β : BoundaryParametrization M.toCompactManifold V) [PathConnectedSpace M.space]
    (Φ : S.space ≃ₘ⟮closedModel n, 𝓡 n⟯ HandleSphere (n + 1))
    (κ : OpenPartialHomeomorph (Fin (n + 1) → ℝ) V)
    (hsrc : κ.source = {y | coordinateNorm y < 3})
    (hκsm : ContMDiffOn 𝓘(ℝ, Fin (n + 1) → ℝ) (manifoldModel (n + 1)) ∞ κ κ.source)
    (hκsymm : ContMDiffOn (manifoldModel (n + 1)) 𝓘(ℝ, Fin (n + 1) → ℝ) ∞ κ.symm κ.target)
    (hint : κ.target ⊆ (manifoldModel (n + 1)).interior V) :
    ∃ (W : CompactManifold.{u} (manifoldModel (n + 1))) (j : C(W, V)) (inl : C(M.space, W))
      (inr : C(S.space, W)), IsEmbedding j ∧ range j = (κ '' {y | coordinateNorm y < 1})ᶜ ∧
      (∀ x, j (inl x) = β.toFun x) ∧ (∀ s, j (inr s) = κ (sphereCoords Φ s)) ∧
      Manifold.IsSmoothEmbedding (closedModel n) (manifoldModel (n + 1)) ∞ inl ∧
      Manifold.IsSmoothEmbedding (closedModel n) (manifoldModel (n + 1)) ∞ inr ∧
      (manifoldModel (n + 1)).boundary W = range inl ∪ range inr := by
  let := productChartedSpaceHalfSpace (n := n) S.space
  have := isManifold_productHalfSpace (n := n) S.space
  set sig := sphereCoords Φ with hsig
  have hsig1 : ∀ s, coordinateNorm (sig s) = 1 := coordinateNorm_sphereCoords Φ
  have hsph : ∀ y, coordinateNorm y < 3 → y ∈ κ.source := fun y hy => by rw [hsrc]; exact hy
  have hcomp : ∀ r < 3, IsCompact (κ '' {y | coordinateNorm y ≤ r}) := fun r hr => by
    refine IsCompact.image_of_continuousOn ?_ (κ.continuousOn.mono fun y hy =>
      hsph y (lt_of_le_of_lt hy hr))
    refine (isCompact_closedBall (0 : Fin (n + 1) → ℝ) r).of_isClosed_subset
      (isClosed_le continuous_coordinateNorm continuous_const) fun y hy => ?_
    rw [mem_closedBall_zero_iff]
    exact (norm_le_coordinateNorm y).trans hy
  have hopen : ∀ O : Set (Fin (n + 1) → ℝ), IsOpen O → O ⊆ {y | coordinateNorm y < 3} →
      IsOpen (κ '' O) := fun O hO hs =>
    κ.isOpen_image_of_subset_source hO (fun y hy => hsph y (hs hy))
  have hmem : ∀ y ∈ κ.source, ∀ (P : ℝ → Prop),
      κ y ∈ κ '' {y : Fin (n + 1) → ℝ | P (coordinateNorm y)} →
      (∀ z : Fin (n + 1) → ℝ, P (coordinateNorm z) → coordinateNorm z < 3) →
      P (coordinateNorm y) := by
    rintro y hy P ⟨z, hz, h⟩ hP
    rw [κ.injOn (hsph z (hP z hz)) hy h] at hz
    exact hz
  set W : Set V := (κ '' {y | coordinateNorm y < 1})ᶜ with hW
  have hWc : IsClosed W := (hopen _ (isOpen_lt continuous_coordinateNorm continuous_const)
    fun y (hy : coordinateNorm y < 1) => show coordinateNorm y < 3 by linarith).isClosed_compl
  set A : Opens V := ⟨(κ '' {y | coordinateNorm y ≤ 1})ᶜ,
    (hcomp 1 (by norm_num)).isClosed.isOpen_compl⟩ with hA
  have hAW : ∀ z ∈ A, z ∈ W := fun z hz ⟨y, hy, h⟩ =>
    hz ⟨y, show coordinateNorm y ≤ 1 from le_of_lt hy, h⟩
  have hβA : ∀ x, β.toFun x ∈ A := by
    rintro x ⟨y, hy, h⟩
    have h₁ : β.toFun x ∈ (manifoldModel (n + 1)).boundary V := by
      rw [← β.range_eq]
      exact mem_range_self x
    have hy' : coordinateNorm y ≤ 1 := hy
    have h₂ : β.toFun x ∈ (manifoldModel (n + 1)).interior V :=
      h ▸ hint (κ.map_source (hsph y (by linarith)))
    exact disjoint_left.1 (manifoldModel (n + 1)).disjoint_interior_boundary h₂ h₁
  set CB : Opens (S.space × I) := ⟨{p | (p.2 : ℝ) < 1},
    isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const⟩ with hCB
  have hprod := contMDiff_halfProduct (n := n) (M := S.space)
  have hnorm : ∀ (s : S.space) (t : I), coordinateNorm ((1 + (t : ℝ)) • sig s) = 1 + t :=
    fun s t => by
    rw [coordinateNorm_smul (by linarith [t.2.1]), hsig1, mul_one]
  have hsrc' : ∀ v : CB, (1 + (v.1.2 : ℝ)) • sig v.1.1 ∈ κ.source := fun v => by
    refine hsph _ ?_
    rw [hnorm]
    have : (v.1.2 : ℝ) < 1 := v.2
    linarith
  have hBW : ∀ v : CB, κ ((1 + (v.1.2 : ℝ)) • sig v.1.1) ∈ W := fun v h => by
    have h₁ := hmem _ (hsrc' v) (fun r => r < 1) h fun z (hz : coordinateNorm z < 1) => by
      linarith
    change coordinateNorm _ < 1 at h₁
    rw [hnorm] at h₁
    linarith [v.1.2.2.1]
  set φA : A → W := fun a => ⟨a.1, hAW a.1 a.2⟩ with hφA
  set φB : CB → W := fun v => ⟨κ ((1 + (v.1.2 : ℝ)) • sig v.1.1), hBW v⟩ with hφB
  set out : (Fin (n + 1) → ℝ) → S.space × I := fun y =>
    (Φ.symm (sphereNormalize n y), projIcc 0 1 zero_le_one (coordinateNorm y - 1)) with hout
  have hne : ∀ y : Fin (n + 1) → ℝ, 0 < coordinateNorm y → y ≠ 0 := fun y hy h => by
    rw [h, coordinateNorm_zero] at hy
    exact lt_irrefl _ hy
  have houtB : ∀ (s : S.space) (t : I), out ((1 + (t : ℝ)) • sig s) = (s, t) := fun s t => by
    have h0 : 0 < 1 + (t : ℝ) := by linarith [t.2.1]
    have h1 : sphereNormalize n ((1 + (t : ℝ)) • sig s) = Φ s := by
      refine Subtype.ext ?_
      rw [sphereNormalize_val (hne _ (by rw [hnorm]; exact h0)), hnorm, map_smul, smul_smul,
        inv_mul_cancel₀ h0.ne', one_smul, hsig, sphereCoords,
        (discCoords (n + 1)).apply_symm_apply]
    refine Prod.ext ?_ ?_
    · change Φ.symm (sphereNormalize n _) = s
      rw [h1, Φ.symm_apply_apply]
    · change projIcc 0 1 zero_le_one (coordinateNorm _ - 1) = t
      rw [hnorm, add_sub_cancel_left, projIcc_val]
  have hinB : ∀ y : Fin (n + 1) → ℝ, 1 ≤ coordinateNorm y → coordinateNorm y < 2 →
      (1 + ((out y).2 : ℝ)) • sig (out y).1 = y ∧ (out y).2.1 = coordinateNorm y - 1 := by
    intro y h1 h2
    have h0 : 0 < coordinateNorm y := by linarith
    have ht : (out y).2.1 = coordinateNorm y - 1 := by
      change (projIcc 0 1 zero_le_one (coordinateNorm y - 1)).1 = _
      rw [projIcc_of_mem _ ⟨by linarith, by linarith⟩]
    refine ⟨?_, ht⟩
    have hs : sig (out y).1 = (coordinateNorm y)⁻¹ • y := by
      change (discCoords (n + 1)).symm (Φ (Φ.symm (sphereNormalize n y))).1 = _
      rw [Φ.apply_symm_apply, sphereNormalize_val (hne y h0), map_smul,
        (discCoords (n + 1)).symm_apply_apply]
    change (1 + (out y).2.1) • sig (out y).1 = y
    rw [ht, hs, add_sub_cancel, smul_smul, mul_inv_cancel₀ h0.ne', one_smul]
  have hφAc : Continuous φA := continuous_subtype_val.subtype_mk _
  have hsigc : Continuous sig := (contMDiff_sphereCoords Φ).continuous
  have hφBc : Continuous φB := by
    refine Continuous.subtype_mk ?_ _
    refine κ.continuousOn.comp_continuous ?_ hsrc'
    exact (continuous_const.add (continuous_subtype_val.comp
      (continuous_snd.comp continuous_subtype_val))).smul
      (hsigc.comp (continuous_fst.comp continuous_subtype_val))
  have hφAe : IsOpenEmbedding φA := by
    refine IsOpenEmbedding.of_continuous_injective_isOpenMap hφAc
      (fun a b h => Subtype.ext (congrArg (fun w : W => w.1) h)) fun O hO => ?_
    have e : φA '' O = (fun w : W => w.1) ⁻¹' (Subtype.val '' O) := by
      ext w
      constructor
      · rintro ⟨a, ha, rfl⟩
        exact ⟨a, ha, rfl⟩
      · rintro ⟨a, ha, h⟩
        exact ⟨a, ha, Subtype.ext h⟩
    rw [e]
    exact (A.isOpen.isOpenMap_subtype_val O hO).preimage continuous_subtype_val
  have hφBinj : Injective φB := fun v v' h => by
    have h₁ : κ ((1 + (v.1.2 : ℝ)) • sig v.1.1) = κ ((1 + (v'.1.2 : ℝ)) • sig v'.1.1) :=
      congrArg (fun w : W => w.1) h
    have h₂ := congrArg out (κ.injOn (hsrc' v) (hsrc' v') h₁)
    rw [houtB, houtB] at h₂
    exact Subtype.ext h₂
  set OB : Set W := (fun w : W => w.1) ⁻¹' (κ '' {y | coordinateNorm y < 2}) with hOB
  have hOBo : IsOpen OB := (hopen _ (isOpen_lt continuous_coordinateNorm continuous_const)
    fun y (hy : coordinateNorm y < 2) => show coordinateNorm y < 3 by linarith).preimage
    continuous_subtype_val
  have hOBy : ∀ w ∈ OB, w.1 ∈ κ.target ∧ 1 ≤ coordinateNorm (κ.symm w.1) ∧
      coordinateNorm (κ.symm w.1) < 2 := by
    rintro w ⟨y, hy, h⟩
    change κ y = w.1 at h
    have hy' : coordinateNorm y < 2 := hy
    have hys := hsph y (by linarith)
    have hk : κ.symm w.1 = y := by rw [← h, κ.left_inv hys]
    refine ⟨h ▸ κ.map_source hys, ?_, hk ▸ hy'⟩
    rw [hk]
    refine le_of_not_gt fun h1 => w.2 ⟨y, h1, h⟩
  have hBrec : ∀ w ∈ OB, κ ((1 + ((out (κ.symm w.1)).2 : ℝ)) • sig (out (κ.symm w.1)).1) = w.1 := by
    intro w hw
    obtain ⟨ht, h1, h2⟩ := hOBy w hw
    rw [(hinB _ h1 h2).1, κ.right_inv ht]
  have hCBmem : ∀ w ∈ OB, out (κ.symm w.1) ∈ CB := fun w hw => by
    obtain ⟨-, h1, h2⟩ := hOBy w hw
    change (out (κ.symm w.1)).2.1 < 1
    rw [(hinB _ h1 h2).2]
    linarith
  have hφBOB : ∀ v, φB v ∈ OB := fun v => by
    refine ⟨_, ?_, rfl⟩
    change coordinateNorm _ < 2
    rw [hnorm]
    have : (v.1.2 : ℝ) < 1 := v.2
    linarith
  have hinvB : ∀ v, out (κ.symm (φB v).1) = v.1 := fun v => by
    change out (κ.symm (κ _)) = _
    rw [κ.left_inv (hsrc' v), houtB]
  have houtc : ContinuousOn (fun w : W => out (κ.symm w.1)) OB := by
    intro w hw
    obtain ⟨ht, h1, h2⟩ := hOBy w hw
    refine ContinuousAt.continuousWithinAt ?_
    have hk : ContinuousAt (fun w : W => κ.symm w.1) w :=
      ContinuousAt.comp (g := κ.symm) (κ.continuousAt_symm ht) continuousAt_subtype_val
    have h0 : κ.symm w.1 ≠ 0 := hne _ (by linarith)
    refine ContinuousAt.prodMk ?_ ?_
    · exact Φ.symm.continuous.continuousAt.comp
        (ContinuousAt.comp (g := sphereNormalize n) (f := fun w : W => κ.symm w.1)
          (contMDiffAt_sphereNormalize h0).continuousAt hk)
    · exact continuous_projIcc.continuousAt.comp
        ((continuous_coordinateNorm.continuousAt.comp hk).sub continuousAt_const)
  have hφBe : IsOpenEmbedding φB := by
    refine IsOpenEmbedding.of_continuous_injective_isOpenMap hφBc hφBinj fun O hO => ?_
    have e : φB '' O = OB ∩ (fun w : W => out (κ.symm w.1)) ⁻¹' (Subtype.val '' O) := by
      ext w
      constructor
      · rintro ⟨v, hv, rfl⟩
        exact ⟨hφBOB v, v, hv, (hinvB v).symm⟩
      · rintro ⟨hw, v, hv, h⟩
        refine ⟨v, hv, Subtype.ext ?_⟩
        change κ ((1 + (v.1.2 : ℝ)) • sig v.1.1) = w.1
        rw [h]
        exact hBrec w hw
    rw [e]
    exact houtc.isOpen_inter_preimage hOBo (CB.isOpen.isOpenMap_subtype_val O hO)
  set U := A ⊕ CB with hU
  set π : U → W := Sum.elim φA φB with hπ
  have hπc : Continuous π := hφAc.sumElim hφBc
  have hπo : IsOpenMap π := hφAe.isOpenMap.sumElim hφBe.isOpenMap
  have hπs : Surjective π := fun w => by
    by_cases h : w.1 ∈ A
    · exact ⟨Sum.inl ⟨w.1, h⟩, rfl⟩
    · have h' : w.1 ∈ κ '' {y | coordinateNorm y ≤ 1} := not_not.1 h
      obtain ⟨y, hy, hyw⟩ := h'
      have hy1 : coordinateNorm y = 1 := by
        refine le_antisymm hy (le_of_not_gt fun h1 => w.2 ⟨y, h1, hyw⟩)
      have hwO : w ∈ OB := ⟨y, show coordinateNorm y < 2 by rw [hy1]; norm_num, hyw⟩
      refine ⟨Sum.inr ⟨_, hCBmem w hwO⟩, Subtype.ext ?_⟩
      exact hBrec w hwO
  have hlocal : IsLocalHomeomorph π := by
    refine isLocalHomeomorph_iff_isOpenEmbedding_restrict.2 fun u => ?_
    have key : ∀ T : Set U, IsOpen T → u ∈ T → InjOn π T →
        ∃ T' ∈ 𝓝 u, IsOpenEmbedding (T'.domRestrict π) := fun T hT hu hinj =>
      ⟨T, hT.mem_nhds hu, IsOpenEmbedding.of_continuous_injective_isOpenMap
        (hπc.comp continuous_subtype_val) hinj.injective
        (hπo.comp hT.isOpenMap_subtype_val)⟩
    rcases u with a | v
    · refine key (range Sum.inl) isOpen_range_inl (mem_range_self a) ?_
      rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ h
      exact congrArg Sum.inl (hφAe.injective h)
    · refine key (range Sum.inr) isOpen_range_inr (mem_range_self v) ?_
      rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ h
      exact congrArg Sum.inr (hφBe.injective h)
  have hφBV : ContMDiff (manifoldModel (n + 1)) (manifoldModel (n + 1)) ∞
      fun v : CB => κ ((1 + (v.1.2 : ℝ)) • sig v.1.1) := by
    intro v
    have h₀ : ContMDiffAt (manifoldModel (n + 1)) ((closedModel n).prod (𝓡∂ 1)) ∞
        (fun v : CB => v.1) v :=
      (hprod.2.comp contMDiff_subtype_val).contMDiffAt
    have h₁ : ContMDiffAt (manifoldModel (n + 1)) 𝓘(ℝ, Fin (n + 1) → ℝ) ∞
        (fun v : CB => (1 + (v.1.2 : ℝ)) • sig v.1.1) v := by
      have h₂ : ContMDiffAt ((closedModel n).prod (𝓡∂ 1)) 𝓘(ℝ, Fin (n + 1) → ℝ) ∞
          (fun p : S.space × I => (1 + (p.2 : ℝ)) • sig p.1) v.1 :=
        (contMDiffAt_const.add (contMDiff_subtypeVal_Icc.contMDiffAt.comp v.1
          contMDiffAt_snd)).smul ((contMDiff_sphereCoords Φ).contMDiffAt.comp v.1 contMDiffAt_fst)
      exact ContMDiffAt.comp (g := fun p : S.space × I => (1 + (p.2 : ℝ)) • sig p.1)
        (f := fun v : CB => v.1) v h₂ h₀
    exact ContMDiffAt.comp (g := κ) (f := fun v : CB => (1 + (v.1.2 : ℝ)) • sig v.1.1) v
      (hκsm.contMDiffAt (κ.open_source.mem_nhds (hsrc' v))) h₁
  have hsame : ∀ a : U, ∃ g : U → U, ContMDiffAt (manifoldModel (n + 1))
      (manifoldModel (n + 1)) ∞ g a ∧ g a = a ∧ ∀ᶠ v in 𝓝 a, π (g v) = π v := fun a =>
    ⟨id, contMDiffAt_id, rfl, Eventually.of_forall fun _ => rfl⟩
  have htransAB : ∀ (a : A) (v : CB), φA a = φB v →
      (∃ g : U → U, ContMDiffAt (manifoldModel (n + 1)) (manifoldModel (n + 1)) ∞ g (Sum.inl a) ∧
        g (Sum.inl a) = Sum.inr v ∧ ∀ᶠ u in 𝓝 (Sum.inl a : U), π (g u) = π u) ∧
      ∃ g : U → U, ContMDiffAt (manifoldModel (n + 1)) (manifoldModel (n + 1)) ∞ g (Sum.inr v) ∧
        g (Sum.inr v) = Sum.inl a ∧ ∀ᶠ u in 𝓝 (Sum.inr v : U), π (g u) = π u := by
    intro a v h
    have haOB : φA a ∈ OB := h ▸ hφBOB v
    have hav : a.1 = κ ((1 + (v.1.2 : ℝ)) • sig v.1.1) := congrArg (fun w : W => w.1) h
    have hvA : κ ((1 + (v.1.2 : ℝ)) • sig v.1.1) ∈ A := hav ▸ a.2
    obtain ⟨hat, h1, h2⟩ := hOBy (φA a) haOB
    change a.1 ∈ κ.target at hat
    change 1 ≤ coordinateNorm (κ.symm a.1) at h1
    change coordinateNorm (κ.symm a.1) < 2 at h2
    have h1' : 1 < coordinateNorm (κ.symm a.1) := by
      refine lt_of_le_of_ne h1 fun h1e => a.2 ⟨κ.symm a.1, le_of_eq h1e.symm, κ.right_inv hat⟩
    constructor
    · obtain ⟨G, hG⟩ : ∃ G : A → CB, ∀ a' : A, out (κ.symm a'.1) ∈ CB →
          (G a').1 = out (κ.symm a'.1) :=
        exists_extension_subtype (P := fun p => p ∈ CB) (fun a' : A => out (κ.symm a'.1)) v
      set g : U → U := fun u => Sum.inr (G (Sum.elim id (fun _ => a) u)) with hg
      have hev : ∀ᶠ a' in 𝓝 a, φA a' ∈ OB :=
        hφAc.continuousAt.preimage_mem_nhds (hOBo.mem_nhds haOB)
      have hGv : ∀ a' : A, φA a' ∈ OB → (G a').1 = out (κ.symm a'.1) := fun a' ha' =>
        hG a' (hCBmem (φA a') ha')
      have hGa : G a = v := by
        refine Subtype.ext ((hGv a haOB).trans ?_)
        rw [hav, κ.left_inv (hsrc' v), houtB]
      have hGs : ContMDiffAt (manifoldModel (n + 1)) (manifoldModel (n + 1)) ∞ G a := by
        refine contMDiffAt_opens ?_
        have h0 : κ.symm a.1 ≠ 0 := hne _ (by linarith)
        have hk : ContMDiffAt (manifoldModel (n + 1)) 𝓘(ℝ, Fin (n + 1) → ℝ) ∞
            (fun a' : A => κ.symm a'.1) a :=
          ContMDiffAt.comp (g := κ.symm) (f := fun a' : A => a'.1) a
            (hκsymm.contMDiffAt (κ.open_target.mem_nhds hat)) contMDiff_subtype_val.contMDiffAt
        have hcn : ContMDiffAt 𝓘(ℝ, Fin (n + 1) → ℝ) 𝓘(ℝ, ℝ) ∞
            (fun y : Fin (n + 1) → ℝ => coordinateNorm y - 1) (κ.symm a.1) :=
          ((contDiffAt_coordinateNorm h0).sub contDiffAt_const).contMDiffAt
        have hpr : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡∂ 1) ∞ (projIcc (0 : ℝ) 1 zero_le_one)
            (coordinateNorm (κ.symm a.1) - 1) :=
          (contMDiffOn_projIcc _ ⟨by linarith, by linarith⟩).contMDiffAt
            (Icc_mem_nhds (by linarith) (by linarith))
        have hos : ContMDiffAt 𝓘(ℝ, Fin (n + 1) → ℝ) ((closedModel n).prod (𝓡∂ 1)) ∞ out
            (κ.symm a.1) :=
          (Φ.symm.contMDiff.contMDiffAt.comp _ (contMDiffAt_sphereNormalize h0)).prodMk
            (ContMDiffAt.comp (g := projIcc (0 : ℝ) 1 zero_le_one)
              (f := fun y : Fin (n + 1) → ℝ => coordinateNorm y - 1) (κ.symm a.1) hpr hcn)
        have h₃ := ContMDiffAt.comp (g := out) (f := fun a' : A => κ.symm a'.1) a hos hk
        have h₄ := hprod.1.contMDiffAt.comp a h₃
        exact h₄.congr_of_eventuallyEq (hev.mono fun a' ha' => hGv a' ha')
      refine ⟨g, ?_, congrArg Sum.inr hGa, ?_⟩
      · have h₁ : ContMDiff (manifoldModel (n + 1)) (manifoldModel (n + 1)) ∞
            (Sum.elim id (fun _ => a) : U → A) := contMDiff_id.sumElim contMDiff_const
        have h₂ : ContMDiff (manifoldModel (n + 1)) (manifoldModel (n + 1)) ∞
            (Sum.inr : CB → U) := ContMDiff.inr
        exact h₂.contMDiffAt.comp _ (hGs.comp (Sum.inl a) h₁.contMDiffAt)
      · have h₁ : ∀ᶠ u in 𝓝 (Sum.inl a : U), u ∈ Sum.inl '' {a' | φA a' ∈ OB} :=
          isOpenMap_inl.image_mem_nhds hev
        filter_upwards [h₁]
        rintro _ ⟨a', ha', rfl⟩
        refine Subtype.ext ?_
        change κ ((1 + ((G a').1.2 : ℝ)) • sig (G a').1.1) = a'.1
        rw [hGv a' ha']
        exact hBrec (φA a') ha'
    · obtain ⟨H, hH⟩ : ∃ H : CB → A, ∀ v' : CB, κ ((1 + (v'.1.2 : ℝ)) • sig v'.1.1) ∈ A →
          (H v').1 = κ ((1 + (v'.1.2 : ℝ)) • sig v'.1.1) :=
        exists_extension_subtype (P := fun z => z ∈ A)
          (fun v' : CB => κ ((1 + (v'.1.2 : ℝ)) • sig v'.1.1)) a
      set g : U → U := fun u => Sum.inl (H (Sum.elim (fun _ => v) id u)) with hg
      have hev : ∀ᶠ v' in 𝓝 v, κ ((1 + (v'.1.2 : ℝ)) • sig v'.1.1) ∈ A :=
        hφBV.continuous.continuousAt.preimage_mem_nhds (A.isOpen.mem_nhds hvA)
      have hHa : H v = a := Subtype.ext ((hH v hvA).trans hav.symm)
      have hHs : ContMDiffAt (manifoldModel (n + 1)) (manifoldModel (n + 1)) ∞ H v := by
        refine contMDiffAt_opens ?_
        exact hφBV.contMDiffAt.congr_of_eventuallyEq (hev.mono fun v' hv' => hH v' hv')
      refine ⟨g, ?_, congrArg Sum.inl hHa, ?_⟩
      · have h₁ : ContMDiff (manifoldModel (n + 1)) (manifoldModel (n + 1)) ∞
            (Sum.elim (fun _ => v) id : U → CB) := contMDiff_const.sumElim contMDiff_id
        have h₂ : ContMDiff (manifoldModel (n + 1)) (manifoldModel (n + 1)) ∞
            (Sum.inl : A → U) := ContMDiff.inl
        exact h₂.contMDiffAt.comp _ (hHs.comp (Sum.inr v) h₁.contMDiffAt)
      · have h₁ : ∀ᶠ u in 𝓝 (Sum.inr v : U),
            u ∈ Sum.inr '' {v' : CB | κ ((1 + (v'.1.2 : ℝ)) • sig v'.1.1) ∈ A} :=
          isOpenMap_inr.image_mem_nhds hev
        filter_upwards [h₁]
        rintro _ ⟨v', hv', rfl⟩
        exact Subtype.ext (hH v' hv')
  have htrans : ∀ a b : U, π a = π b → ∃ g : U → U,
      ContMDiffAt (manifoldModel (n + 1)) (manifoldModel (n + 1)) ∞ g a ∧ g a = b ∧
        ∀ᶠ v in 𝓝 a, π (g v) = π v := by
    rintro (a | v) (a' | v') h
    · obtain rfl := hφAe.injective h
      exact hsame _
    · exact (htransAB a v' h).1
    · exact (htransAB a' v h.symm).2
    · obtain rfl := hφBe.injective h
      exact hsame _
  have : CompactSpace W := isCompact_iff_compactSpace.1 hWc.isCompact
  obtain ⟨cs, hXm, hπsm, hτ⟩ := exists_manifold_of_surjective π hlocal hπs htrans
  have : SecondCountableTopology W :=
    ChartedSpace.secondCountable_of_sigmaCompact (ManifoldHalfSpace (n + 1)) W
  let X : CompactManifold.{u} (manifoldModel (n + 1)) := { carrier := W }
  have hval : ContMDiff (manifoldModel (n + 1)) (manifoldModel (n + 1)) ∞
      (fun w : W => w.1) := by
    intro w
    obtain ⟨a, rfl⟩ := hπs w
    obtain ⟨τ, hτa, hτπ, hτs⟩ := hτ a
    have hm : π a ∈ τ.target := by
      have h := τ.map_source hτa
      rw [hτπ] at h
      exact h
    have hback : τ.symm (π a) = a := by
      have h := τ.left_inv hτa
      rw [hτπ] at h
      exact h
    have hA' : ContMDiff (manifoldModel (n + 1)) (manifoldModel (n + 1)) ∞
        (fun u : U => (π u).1) := by
      have h₁ : ContMDiff (manifoldModel (n + 1)) (manifoldModel (n + 1)) ∞
          (Sum.elim (fun a : A => a.1) fun v : CB => κ ((1 + (v.1.2 : ℝ)) • sig v.1.1)) :=
        contMDiff_subtype_val.sumElim hφBV
      refine h₁.congr fun u => ?_
      rcases u with a | v <;> rfl
    have h₂ := hτs.contMDiffAt (τ.open_target.mem_nhds hm)
    refine (hA'.contMDiffAt.comp _ h₂).congr_of_eventuallyEq ?_
    filter_upwards [τ.open_target.mem_nhds hm] with w hw
    have h := τ.right_inv hw
    rw [hτπ] at h
    exact congrArg (fun w : W => w.1) h.symm
  obtain ⟨x₀⟩ : Nonempty M.space := inferInstance
  have hw₀ : β.toFun x₀ ∈ W := hAW _ (hβA x₀)
  have : Nonempty V := ⟨β.toFun x₀⟩
  classical
  set jA : V → W := fun z => if h : z ∈ W then ⟨z, h⟩ else ⟨_, hw₀⟩ with hjA
  have hjAv : ∀ z (h : z ∈ W), jA z = ⟨z, h⟩ := fun z h => dite_eq_left h
  have hFA : ∃ F : PartialDiffeomorph (manifoldModel (n + 1)) (manifoldModel (n + 1)) V W ∞,
      F.source = A ∧ EqOn jA F F.source := by
    suffices h : ∃ F : PartialDiffeomorph (manifoldModel (n + 1)) (manifoldModel (n + 1))
        V W ∞, F.source = A ∧ EqOn jA F A by
      obtain ⟨F, hF, he⟩ := h
      exact ⟨F, hF, hF.symm ▸ he⟩
    refine exists_partialDiffeomorph_of_inverse A.isOpen (fun z hz z' hz' h => ?_) ?_ ?_ ?_
    · rw [hjAv z (hAW z hz), hjAv z' (hAW z' hz')] at h
      exact congrArg (fun w : W => w.1) h
    · have e : jA '' A = (fun w : W => w.1) ⁻¹' (A : Set V) := by
        ext w
        constructor
        · rintro ⟨z, hz, rfl⟩
          rw [hjAv z (hAW z hz)]
          exact hz
        · exact fun hw => ⟨w.1, hw, hjAv _ w.2⟩
      rw [e]
      exact A.isOpen.preimage continuous_subtype_val
    · intro z hz
      refine ContMDiffAt.contMDiffWithinAt ?_
      refine (contMDiffAt_subtype_iff (U := A) (x := ⟨z, hz⟩)).1 ?_
      have h₁ : ContMDiffAt (manifoldModel (n + 1)) (manifoldModel (n + 1)) ∞
          (fun a : A => π (Sum.inl a)) ⟨z, hz⟩ :=
        (hπsm _).comp _ (ContMDiff.inl.contMDiffAt)
      exact h₁.congr_of_eventuallyEq (Eventually.of_forall fun a => hjAv _ (hAW _ a.2))
    · intro z hz
      refine ⟨fun w : W => w.1, hval.contMDiffAt, ?_⟩
      have h₁ : (jA z).1 ∈ A := by rwa [hjAv z (hAW z hz)]
      have h₂ : ∀ᶠ w : W in 𝓝 (jA z), w.1 ∈ A :=
        continuous_subtype_val.continuousAt.preimage_mem_nhds (A.isOpen.mem_nhds h₁)
      filter_upwards [h₂] with w hw
      exact ⟨hw, hjAv _ w.2⟩
  obtain ⟨FA, hFAs, hFAe⟩ := hFA
  set jB : S.space × I → W := fun p => if h : p ∈ CB then φB ⟨p, h⟩ else ⟨_, hw₀⟩ with hjB
  have hjBv : ∀ v : CB, jB v.1 = φB v := fun v => dite_eq_left v.2
  obtain ⟨s₀⟩ : Nonempty S.space := ⟨Φ.symm (sphereNormalize n 0)⟩
  have hFB : ∃ F : PartialDiffeomorph (manifoldModel (n + 1)) (manifoldModel (n + 1))
      (S.space × I) W ∞, F.source = CB ∧ EqOn jB F F.source := by
    suffices h : ∃ F : PartialDiffeomorph (manifoldModel (n + 1)) (manifoldModel (n + 1))
        (S.space × I) W ∞, F.source = CB ∧ EqOn jB F CB by
      obtain ⟨F, hF, he⟩ := h
      exact ⟨F, hF, hF.symm ▸ he⟩
    have : Nonempty (S.space × I) := ⟨(s₀, 0)⟩
    refine exists_partialDiffeomorph_of_inverse CB.isOpen (fun p hp p' hp' h => ?_) ?_ ?_ ?_
    · rw [hjBv ⟨p, hp⟩, hjBv ⟨p', hp'⟩] at h
      exact congrArg Subtype.val (hφBinj h)
    · have e : jB '' CB = range φB := by
        ext w
        constructor
        · rintro ⟨p, hp, rfl⟩
          exact ⟨⟨p, hp⟩, (hjBv ⟨p, hp⟩).symm⟩
        · rintro ⟨v, rfl⟩
          exact ⟨v.1, v.2, hjBv v⟩
      rw [e]
      exact hφBe.isOpen_range
    · intro p hp
      refine ContMDiffAt.contMDiffWithinAt ?_
      refine (contMDiffAt_subtype_iff (U := CB) (x := ⟨p, hp⟩)).1 ?_
      have h₁ : ContMDiffAt (manifoldModel (n + 1)) (manifoldModel (n + 1)) ∞
          (fun v : CB => π (Sum.inr v)) ⟨p, hp⟩ :=
        (hπsm _).comp _ (ContMDiff.inr.contMDiffAt)
      exact h₁.congr_of_eventuallyEq (Eventually.of_forall fun v => hjBv v)
    · intro p hp
      set v : CB := ⟨p, hp⟩ with hv
      obtain ⟨τ, hτa, hτπ, hτs⟩ := hτ (Sum.inr v)
      have hm : φB v ∈ τ.target := by
        have h := τ.map_source hτa
        rw [hτπ] at h
        exact h
      have hback : τ.symm (φB v) = Sum.inr v := by
        have h := τ.left_inv hτa
        rw [hτπ] at h
        exact h
      have hjp : jB p = φB v := hjBv v
      refine ⟨fun w => (Sum.elim (fun _ => v) id (τ.symm w) : CB).1, ?_, ?_⟩
      · have h₁ : ContMDiff (manifoldModel (n + 1)) (manifoldModel (n + 1)) ∞
            (Sum.elim (fun _ => v) id : U → CB) := contMDiff_const.sumElim contMDiff_id
        have h₂ : ContMDiffAt (manifoldModel (n + 1)) (manifoldModel (n + 1)) ∞
            (fun w => (Sum.elim (fun _ => v) id (τ.symm w) : CB)) (φB v) :=
          h₁.contMDiffAt.comp _ (hτs.contMDiffAt (τ.open_target.mem_nhds hm))
        rw [hjp]
        exact contMDiff_subtype_val.contMDiffAt.comp _ h₂
      · have h₁ : ∀ᶠ w in 𝓝 (φB v), τ.symm w ∈ range Sum.inr := by
          refine (τ.continuousAt_symm hm).preimage_mem_nhds ?_
          rw [hback]
          exact isOpen_range_inr.mem_nhds (mem_range_self v)
        rw [hjp]
        filter_upwards [h₁, τ.open_target.mem_nhds hm] with w ⟨v', hv'⟩ hw
        have h := τ.right_inv hw
        rw [hτπ, ← hv'] at h
        rw [← hv']
        exact ⟨v'.2, (hjBv v').trans h⟩
  obtain ⟨FB, hFBs, hFBe⟩ := hFB
  set inl : C(M.space, W) := ⟨fun x => ⟨β.toFun x, hAW _ (hβA x)⟩,
    β.isSmoothEmbedding.isEmbedding.continuous.subtype_mk _⟩ with hinl
  have hsig0 : ∀ s : S.space, (s, (0 : I)) ∈ CB := fun s => by
    change ((0 : I) : ℝ) < 1
    simp
  set inr : C(S.space, W) := ⟨fun s => φB ⟨(s, 0), hsig0 s⟩,
    hφBc.comp ((continuous_id.prodMk continuous_const).subtype_mk _)⟩ with hinr
  have hinlinj : Injective inl := fun a b h =>
    β.isSmoothEmbedding.isEmbedding.injective (congrArg (fun w : W => w.1) h)
  have hinrinj : Injective inr := fun a b h => by
    have h₁ := congrArg Subtype.val (hφBinj h)
    exact congrArg Prod.fst h₁
  have hinle : Manifold.IsSmoothEmbedding (closedModel n) (manifoldModel (n + 1)) ∞
      (inl : M.space → X) := by
    have : T2Space X := X.hausdorff
    have e : (inl : M.space → X) = jA ∘ β.toFun := by
      funext x
      exact (hjAv _ (hAW _ (hβA x))).symm
    rw [e]
    exact isSmoothEmbedding_comp_of_eqOn_source (M := M.toCompactManifold) β.isSmoothEmbedding
      (e ▸ inl.continuous) (e ▸ hinlinj) FA (fun x => hFAs ▸ hβA x) hFAe
  have hinre : Manifold.IsSmoothEmbedding (closedModel n) (manifoldModel (n + 1)) ∞
      (inr : S.space → X) := by
    have : T2Space X := X.hausdorff
    have e : (inr : S.space → X) = jB ∘ productEnd (n := n) S.space 0 := by
      funext s
      exact (hjBv ⟨(s, 0), hsig0 s⟩).symm
    rw [e]
    have h₀ : (chartAt (EuclideanHalfSpace 1) (0 : I)) = IccLeftChart 0 1 :=
      ite_eq_left zero_lt_one
    exact isSmoothEmbedding_comp_of_eqOn_source (M := S.space)
      (isSmoothEmbedding_productEnd S.space 0 (IccLeftChart 0 1) h₀ (sub_zero 0))
      (e ▸ inr.continuous) (e ▸ hinrinj) FB (fun s => hFBs ▸ hsig0 s) hFBe
  have hn0 : (∞ : ℕ∞ω) ≠ 0 := by simp
  have hbdry : ∀ u : U, π u ∈ (manifoldModel (n + 1)).boundary W ↔
      u ∈ (manifoldModel (n + 1)).boundary U := fun u => by
    obtain ⟨τ, hτa, hτπ, hτs⟩ := hτ u
    let F : PartialDiffeomorph (manifoldModel (n + 1)) (manifoldModel (n + 1)) U W ∞ :=
      { toPartialEquiv := τ.toPartialEquiv
        open_source := τ.open_source
        open_target := τ.open_target
        contMDiffOn_toFun := by
          change ContMDiffOn _ _ ∞ τ τ.source
          rw [hτπ]
          exact fun a _ => (hπsm a).contMDiffWithinAt
        contMDiffOn_invFun := hτs }
    have h := (F.isLocalDiffeomorphAt _ _ _ hτa).isBoundaryPoint_iff hn0
    have hF : F u = π u := by
      change τ u = π u
      rw [hτπ]
    rw [hF] at h
    exact h.symm
  have hbdryA : ∀ a : A, (Sum.inl a : U) ∈ (manifoldModel (n + 1)).boundary U ↔
      a.1 ∈ (manifoldModel (n + 1)).boundary V := fun a => by
    have h₂ : a ∈ (manifoldModel (n + 1)).boundary A ↔
        a.1 ∈ (manifoldModel (n + 1)).boundary V := Iff.rfl
    rw [← h₂, ModelWithCorners.boundary_disjointUnion]
    constructor
    · rintro (⟨y, hy, e⟩ | ⟨y, _, e⟩)
      · exact Sum.inl_injective e ▸ hy
      · exact absurd e Sum.inr_ne_inl
    · exact fun h => Or.inl ⟨a, h, rfl⟩
  have hbdryB : ∀ v : CB, (Sum.inr v : U) ∈ (manifoldModel (n + 1)).boundary U ↔
      v.1.2 = ⊥ := fun v => by
    have h₁ : (Sum.inr v : U) ∈ (manifoldModel (n + 1)).boundary U ↔
        v ∈ (manifoldModel (n + 1)).boundary CB := by
      rw [ModelWithCorners.boundary_disjointUnion]
      constructor
      · rintro (⟨y, _, e⟩ | ⟨y, hy, e⟩)
        · exact absurd e Sum.inl_ne_inr
        · exact Sum.inr_injective e ▸ hy
      · exact fun h => Or.inr ⟨v, h, rfl⟩
    have h₂ : v ∈ (manifoldModel (n + 1)).boundary CB ↔
        v.1 ∈ (manifoldModel (n + 1)).boundary (S.space × I) := Iff.rfl
    rw [h₁, h₂, isBoundaryPoint_halfProduct_iff]
    refine ⟨fun h => h.resolve_right fun h' => ?_, Or.inl⟩
    have h₃ : (v.1.2 : ℝ) < 1 := v.2
    rw [h'] at h₃
    exact lt_irrefl (1 : ℝ) h₃
  refine ⟨X, ⟨fun w : W => w.1, continuous_subtype_val⟩, inl, inr, IsEmbedding.subtypeVal,
    Subtype.range_val, fun _ => rfl, fun s => ?_, hinle, hinre, ?_⟩
  · change κ ((1 + ((0 : I) : ℝ)) • sig s) = κ (sig s)
    simp
  change (manifoldModel (n + 1)).boundary W = range inl ∪ range inr
  refine Subset.antisymm (fun w hw => ?_) (union_subset ?_ ?_)
  · obtain ⟨u, rfl⟩ := hπs w
    rw [hbdry] at hw
    rcases u with a | v
    · rw [hbdryA] at hw
      rw [← β.range_eq] at hw
      obtain ⟨x, hx⟩ := hw
      exact Or.inl ⟨x, Subtype.ext hx⟩
    · rw [hbdryB] at hw
      refine Or.inr ⟨v.1.1, ?_⟩
      have e : (⟨(v.1.1, 0), hsig0 v.1.1⟩ : CB) = v := Subtype.ext (Prod.ext rfl hw.symm)
      exact congrArg φB e
  · rintro _ ⟨x, rfl⟩
    have h : inl x = π (Sum.inl ⟨β.toFun x, hβA x⟩) := rfl
    rw [h, hbdry, hbdryA, ← β.range_eq]
    exact mem_range_self x
  · rintro _ ⟨s, rfl⟩
    have h : inr s = π (Sum.inr ⟨(s, 0), hsig0 s⟩) := rfl
    rw [h, hbdry, hbdryB]
    rfl

end Novikov.HomotopySphere
