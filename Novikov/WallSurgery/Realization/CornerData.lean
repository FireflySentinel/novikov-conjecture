module

public import Novikov.WallSurgery.Realization.Rounding
public import Novikov.SmoothStructure.Collar.Existence

@[expose] public section

noncomputable section

open Set Function Metric Filter Topology TopologicalSpace Module
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Realization

open Novikov.SmoothCobordism (CompactManifold closedModel cobordismModel IsCorner
  RelativeCobordism)
open Novikov.SmoothCobordism.MorseExistence
open Novikov.WallSurgery.Normal

universe u

theorem fderiv_eq_zero_of_interior_min {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] {g : M → ℝ} {p : M} (hg : MDifferentiableAt I 𝓘(ℝ) g p)
    (hp : I.IsInteriorPoint p) (hmin : IsLocalMin g p) :
    mfderiv I 𝓘(ℝ) g p = 0 := by
  have h : range I ∈ 𝓝 (extChartAt I p p) := by
    refine mem_interior_iff_mem_nhds.1 ?_
    exact ModelWithCorners.isInteriorPoint_iff.1 hp |> fun h => interior_mono
      (extChartAt_target_subset_range p) h
  have hm : IsLocalMin (g ∘ (extChartAt I p).symm) (extChartAt I p p) := by
    have c : ContinuousAt (extChartAt I p).symm (extChartAt I p p) :=
      continuousAt_extChartAt_symm p
    have e : (extChartAt I p).symm (extChartAt I p p) = p := extChartAt_to_inv p
    refine c.eventually (p := fun q => g (((extChartAt I p).symm) (extChartAt I p p)) ≤ g q) ?_
    rw [e]
    exact hmin
  have d := hg.mfderiv
  rw [d]
  have e : writtenInExtChartAt I 𝓘(ℝ) p g = g ∘ (extChartAt I p).symm := rfl
  rw [e, fderivWithin_of_mem_nhds h, hm.fderiv_eq_zero]
  rfl

theorem side_not_isCorner {k : ℕ} {V V' : CompactManifold.{u} (manifoldModel (k + 1))}
    {B : CompactManifold.{u} (closedModel k)} (c : RelativeCobordism V V' B) (b : B)
    (t : unitInterval) (ht₀ : 0 < (t : ℝ)) (ht₁ : (t : ℝ) < 1) :
    ¬IsCorner (n := k + 1) (c.side (b, t)) := by
  intro hc
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  set x := c.side (b, t) with hx
  set ψ := chartAt (ModelProd (ManifoldHalfSpace (k + 1)) (EuclideanHalfSpace 1)) x with hψ
  have hψm : ψ ∈ IsManifold.maximalAtlas (cobordismModel (k + 1)) ∞ c.total :=
    IsManifold.chart_mem_maximalAtlas x
  have hxψ : x ∈ ψ.source := mem_chart_source _ x
  set I := (closedModel k).prod (𝓡∂ 1) with hI
  have sm : ContMDiff I (cobordismModel (k + 1)) ∞ c.side :=
    c.side_isSmoothEmbedding.isImmersion.contMDiff
  have ed : MDifferentiableAt (cobordismModel (k + 1)) 𝓘(ℝ, Model k)
      (ψ.extend (cobordismModel (k + 1))) x :=
    ((ψ.contMDiffOn_extend hψm).contMDiffAt (ψ.open_source.mem_nhds hxψ)).mdifferentiableAt hn
  have pint : I.IsInteriorPoint (b, t) := by
    have h : (𝓡∂ 1).IsInteriorPoint t := by
      rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint]
      intro h
      have h' : t ∈ (𝓡∂ 1).boundary unitInterval := h
      rw [boundary_Icc] at h'
      rcases h' with h' | h'
      · have e : t = 0 := h'
        rw [e] at ht₀
        exact lt_irrefl _ ht₀
      · have e : t = 1 := h'
        rw [e] at ht₁
        exact lt_irrefl _ ht₁
    have hb : (closedModel k).IsInteriorPoint b := BoundarylessManifold.isInteriorPoint
    have : (b, t) ∈ I.interior (B × unitInterval) := by
      rw [hI, ModelWithCorners.interior_prod]
      exact ⟨hb, h⟩
    exact this
  set D : ((Fin k → ℝ) × EuclideanSpace ℝ (Fin 1)) →L[ℝ] Model k :=
    mfderiv I (cobordismModel (k + 1)) c.side (b, t) with hD
  set A : Model k →L[ℝ] Model k :=
    mfderiv (cobordismModel (k + 1)) 𝓘(ℝ, Model k) (ψ.extend (cobordismModel (k + 1))) x with hA
  have zero : ∀ i, (coord k i).comp (A.comp D) = 0 := by
    intro i
    set g : B × unitInterval → ℝ := fun p =>
      coord k i (ψ.extend (cobordismModel (k + 1)) (c.side p)) with hg
    have h₁ : HasMFDerivAt I 𝓘(ℝ) g (b, t) ((coord k i).comp (A.comp D)) := by
      have h₂ := (ed.hasMFDerivAt.comp (b, t) ((sm.mdifferentiableAt hn)).hasMFDerivAt)
      exact (coord k i).hasFDerivAt.hasMFDerivAt.comp (b, t) h₂
    have z : g (b, t) = 0 := coord_extend_eq_zero_of_isCorner hψm hxψ hc i
    have min : IsLocalMin g (b, t) := Eventually.of_forall fun p => by
      rw [z]
      exact coord_extend_nonneg _ _
    exact h₁.mfderiv.symm.trans (fderiv_eq_zero_of_interior_min h₁.mdifferentiableAt pint min)
  have Ai : Injective A := by
    exact injective_mfderiv_extend hψm hxψ
  have Di : Injective D :=
    (c.side_isSmoothEmbedding.isImmersion.isImmersionAt (b, t)).mfderiv_injective hn
  set L : ((Fin k → ℝ) × EuclideanSpace ℝ (Fin 1)) →ₗ[ℝ] Model k := (A.comp D).toLinearMap
    with hL
  have Li : Injective L := Ai.comp Di
  set P : Model k →ₗ[ℝ] ℝ × ℝ := (coord k 0).toLinearMap.prod (coord k 1).toLinearMap with hP
  have hsurj : Surjective P := fun q => by
    refine ⟨q.1 • axis k 0 + q.2 • axis k 1, ?_⟩
    simp [hP, coord_axis]
  have hker : finrank ℝ (LinearMap.ker P) = k := by
    have := P.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, finrank_model, finrank_prod,
      finrank_self] at this
    omega
  have hmem : ∀ v, L v ∈ LinearMap.ker P := fun v => by
    refine LinearMap.mem_ker.2 (Prod.ext ?_ ?_)
    · exact DFunLike.congr_fun (zero 0) v
    · exact DFunLike.congr_fun (zero 1) v
  have := LinearMap.finrank_le_finrank_of_injective (f := L.codRestrict _ hmem)
    (fun a b hab => Li (congrArg Subtype.val hab))
  rw [finrank_prod, finrank_fin_fun, finrank_euclideanSpace_fin, hker] at this
  omega

theorem lower_isCorner {k : ℕ} {V V' : CompactManifold.{u} (manifoldModel (k + 1))}
    {B : CompactManifold.{u} (closedModel k)} (c : RelativeCobordism V V' B) (v : V)
    (hc : IsCorner (n := k + 1) (c.lower v)) : v ∈ (manifoldModel (k + 1)).boundary V := by
  by_contra hv
  obtain ⟨χ, ψ, L, P, j, hχ, hψ, hv₀, hsrc, hchart, hj, hPL, hLP, hcorner⟩ :=
    exists_faceChart c v
  set u₀ := χ.extend (manifoldModel (k + 1)) v with hu₀
  have u₀T : u₀ ∈ (χ.extend (manifoldModel (k + 1))).target :=
    (χ.extend _).map_source (by rwa [χ.extend_source])
  have u₀y : (χ.extend (manifoldModel (k + 1))).symm u₀ = v := χ.extend_left_inv hv₀
  have h00 : 0 < u₀ 0 := by
    have h : 0 ≤ u₀ 0 := by
      have h : u₀ ∈ range (manifoldModel (k + 1)) := ⟨χ v, rfl⟩
      rw [range_manifoldModel] at h
      exact h
    exact lt_of_le_of_ne h fun e => hv ((mem_boundary_iff_extend_zero hχ hv₀).2 e.symm)
  have zψ : c.lower v ∈ ψ.source := hsrc hv₀
  have v₀L : ψ.extend (cobordismModel (k + 1)) (c.lower v) = L u₀ := by
    rw [← hchart u₀ u₀T, u₀y]
  have h₀ := coord_extend_eq_zero_of_isCorner hψ zψ hc j.rev
  rw [v₀L] at h₀
  set ℓ := (coord k j.rev).comp L with hℓ
  have hmin : IsLocalMin ℓ u₀ := by
    obtain ⟨O, Oo, uO, hO⟩ := mem_nhdsWithin.1
      (χ.extend_target_mem_nhdsWithin (I := manifoldModel (k + 1)) hv₀)
    filter_upwards [Oo.mem_nhds uO,
      (isOpen_lt continuous_const (continuous_apply 0)).mem_nhds h00] with w hw hw0
    have wT : w ∈ (χ.extend (manifoldModel (k + 1))).target := hO ⟨hw, by
      rw [range_manifoldModel]
      exact le_of_lt (show 0 < w 0 from hw0)⟩
    change coord k j.rev (L u₀) ≤ coord k j.rev (L w)
    rw [h₀, ← hchart w wT]
    exact coord_extend_nonneg _ _
  have hzero : ℓ = 0 := by
    have := hmin.fderiv_eq_zero
    rwa [ℓ.fderiv] at this
  refine not_forall_coord_eq_zero (k := k) (V := Fin (k + 1) → ℝ) (by simp) L.toLinearMap
    (LeftInverse.injective (g := P) hPL) fun w i => ?_
  obtain rfl | rfl : i = j ∨ i = j.rev := by fin_cases i <;> fin_cases j <;> decide
  · exact hj w
  · exact DFunLike.congr_fun hzero w

theorem isLocalDiffeomorphAt_sumFold {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [Nonempty H] {I : ModelWithCorners ℝ E H} {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] (x : M ⊕ M) :
    IsLocalDiffeomorphAt I I ∞ (Sum.elim id id : M ⊕ M → M) x := by
  have key : ∀ (ι : M → M ⊕ M), Continuous ι → IsOpen (range ι) → ContMDiff I I ∞ ι →
      (∀ y, Sum.elim id id (ι y) = y) → ∀ y, IsLocalDiffeomorphAt I I ∞
        (Sum.elim id id : M ⊕ M → M) (ι y) := by
    intro ι hι ho hs he y
    have s : ContMDiff I I ∞ (Sum.elim id id : M ⊕ M → M) := contMDiff_id.sumElim contMDiff_id
    let Φ : PartialDiffeomorph I I (M ⊕ M) M ∞ := {
      toFun := Sum.elim id id
      invFun := ι
      source := range ι
      target := univ
      map_source' := fun _ _ => mem_univ _
      map_target' := fun z _ => mem_range_self z
      left_inv' := fun z ⟨w, hw⟩ => by rw [← hw, he]
      right_inv' := fun z _ => he z
      open_source := ho
      open_target := isOpen_univ
      contMDiffOn_toFun := s.contMDiffOn
      contMDiffOn_invFun := hs.contMDiffOn }
    exact Φ.isLocalDiffeomorphAt I I ∞ (mem_range_self y)
  rcases x with y | y
  · exact key Sum.inl continuous_inl isOpen_range_inl ContMDiff.inl (fun _ => rfl) y
  · exact key Sum.inr continuous_inr isOpen_range_inr ContMDiff.inr (fun _ => rfl) y

def shrinkInterval (ε : ℝ) (t : unitInterval) : unitInterval := projIcc 0 1 zero_le_one (ε * t)

theorem coe_shrinkInterval {ε : ℝ} (h₀ : 0 ≤ ε) (h₁ : ε ≤ 1) (t : unitInterval) :
    (shrinkInterval ε t : ℝ) = ε * t :=
  congrArg Subtype.val (projIcc_of_mem zero_le_one
    ⟨mul_nonneg h₀ t.2.1, (mul_le_of_le_one_right h₀ t.2.2).trans h₁⟩)

theorem isLocalDiffeomorphAt_shrinkInterval {ε : ℝ} (h₀ : 0 < ε) (h₁ : ε ≤ 1)
    (t : unitInterval) (ht : (t : ℝ) < 1) :
    IsLocalDiffeomorphAt (𝓡∂ 1) (𝓡∂ 1) ∞ (shrinkInterval ε) t := by
  set t' := shrinkInterval ε t with ht'
  have ct : (t' : ℝ) = ε * t := coe_shrinkInterval h₀.le h₁ t
  have a1 : 1 ≤ ε⁻¹ := (one_le_inv₀ h₀).2 h₁
  have at' : ε⁻¹ * (t' : ℝ) < 1 := by
    rw [ct, inv_mul_cancel_left₀ h₀.ne']
    exact ht
  have h := isLocalDiffeomorphAt_scaleInterval a1 t' at'
  have e : projIcc (0 : ℝ) 1 zero_le_one (ε⁻¹ * (t' : ℝ)) = t := by
    rw [ct, inv_mul_cancel_left₀ h₀.ne', projIcc_val]
  have g := h.localInverse_isLocalDiffeomorphAt
  rw [e] at g
  refine isLocalDiffeomorphAt_congr' g ?_
  have m : t ∈ h.localInverse.source := by
    have := h.localInverse_mem_source
    rwa [e] at this
  have o : ∀ᶠ s : unitInterval in 𝓝 t, (s : ℝ) < 1 :=
    continuous_subtype_val.continuousAt.eventually (gt_mem_nhds ht)
  have c : ContinuousAt h.localInverse t :=
    (h.contMDiffOn_localInverse.contMDiffAt (h.localInverse.open_source.mem_nhds m)).continuousAt
  have lt : h.localInverse t = t' := by
    have k := h.localInverse_left_inv h.localInverse_mem_target
    rwa [e] at k
  have small : ∀ᶠ s in 𝓝 t, ε⁻¹ * (h.localInverse s : ℝ) < 1 := by
    have cc : ContinuousAt (fun s => ε⁻¹ * (h.localInverse s : ℝ)) t :=
      continuousAt_const.mul (continuous_subtype_val.continuousAt.comp c)
    refine cc.eventually (gt_mem_nhds ?_)
    change ε⁻¹ * (h.localInverse t : ℝ) < 1
    rw [lt]
    exact at'
  filter_upwards [h.localInverse.open_source.mem_nhds m, small] with s hs hs'
  have r := h.localInverse_right_inv hs
  have v := congrArg Subtype.val r
  rw [projIcc_of_mem zero_le_one ⟨mul_nonneg (inv_nonneg.2 h₀.le) (h.localInverse s).2.1,
    hs'.le⟩] at v
  change ε⁻¹ * (h.localInverse s : ℝ) = s at v
  refine Subtype.ext ?_
  rw [coe_shrinkInterval h₀.le h₁, ← v, mul_inv_cancel_left₀ h₀.ne']

def boundaryStrip {m : ℕ} {V : CompactManifold.{u} (manifoldModel (m + 1))}
    {B : CompactManifold.{u} (closedModel m)}
    (cl : (manifoldModel (m + 1)).boundary V × EuclideanHalfSpace 1 → V)
    (β : SmoothCobordism.BoundaryParametrization B V) (p : B × unitInterval) : V :=
  cl (⟨β p.1, β.range_eq ▸ mem_range_self p.1⟩, scaleTime 1 p.2)

theorem boundaryStrip_spec {m : ℕ} {V : CompactManifold.{u} (manifoldModel (m + 1))}
    {B : CompactManifold.{u} (closedModel m)}
    {cl : (manifoldModel (m + 1)).boundary V × EuclideanHalfSpace 1 → V}
    (hcl : Novikov.SmoothCobordism.IsSmoothOpenEmbedding ((closedModel m).prod (𝓡∂ 1))
      (manifoldModel (m + 1)) cl) (hcl0 : ∀ x, cl (x, 0) = x)
    (β : SmoothCobordism.BoundaryParametrization B V) :
    Continuous (boundaryStrip cl β) ∧ Injective (boundaryStrip cl β) ∧
      (∀ b, boundaryStrip cl β (b, 0) = β b) ∧
      (∀ p : B × unitInterval, (p.2 : ℝ) < 1 → IsLocalDiffeomorphAt
        ((closedModel m).prod (𝓡∂ 1)) (manifoldModel (m + 1)) ∞ (boundaryStrip cl β) p) ∧
      boundaryStrip cl β '' {p | (p.2 : ℝ) < 1} = cl '' {q | Collaring.time q.2 < 1} := by
  have mem : ∀ b, β b ∈ (manifoldModel (m + 1)).boundary V := fun b => by
    rw [← β.range_eq]
    exact mem_range_self _
  set γ : B → (manifoldModel (m + 1)).boundary V := fun b => ⟨β b, mem b⟩ with hγ
  have γi : Injective γ := fun a b e => β.isSmoothEmbedding.isEmbedding.injective
    (congrArg Subtype.val e)
  have γsur : Surjective γ := fun x => by
    have h : x.1 ∈ range β.toFun := by
      rw [β.range_eq]
      exact x.2
    obtain ⟨b, hb⟩ := h
    exact ⟨b, Subtype.ext hb⟩
  have γs : ContMDiff (closedModel m) (closedModel m) ∞ γ :=
    Novikov.SmoothCobordism.UnitField.contMDiff_of_comp_isSmoothEmbedding
      (Novikov.Collaring.boundary_isSmoothEmbedding (n := m) (M := V))
      (show ContMDiff (closedModel m) (manifoldModel (m + 1)) ∞ β.toFun from
        β.isSmoothEmbedding.contMDiff)
  set γ' : (manifoldModel (m + 1)).boundary V → B := Function.surjInv γsur with hγ'
  have γγ' : ∀ x, γ (γ' x) = x := Function.surjInv_eq γsur
  have γ'γ : ∀ b, γ' (γ b) = b := fun b => γi (γγ' (γ b))
  have γ's : ContMDiff (closedModel m) (closedModel m) ∞ γ' := by
    refine Novikov.SmoothCobordism.UnitField.contMDiff_of_comp_isSmoothEmbedding
      β.isSmoothEmbedding ?_
    have e : β.toFun ∘ γ' = Subtype.val := funext fun x => congrArg Subtype.val (γγ' x)
    rw [e]
    exact (Novikov.Collaring.boundary_isSmoothEmbedding (n := m) (M := V)).contMDiff
  let Γ : B ≃ₘ⟮closedModel m, closedModel m⟯ (manifoldModel (m + 1)).boundary V :=
    { toFun := γ
      invFun := γ'
      left_inv := γ'γ
      right_inv := γγ'
      contMDiff_toFun := γs
      contMDiff_invFun := γ's }
  have tv : ∀ t : unitInterval, Collaring.time (scaleTime 1 t) = t := fun t => by
    rw [time_scaleTime zero_le_one, one_mul]
  refine ⟨?_, fun p q e => ?_, fun b => ?_, fun p hp => ?_, ?_⟩
  · exact hcl.isOpenEmbedding.continuous.comp
      ((γs.continuous.comp continuous_fst).prodMk ((continuous_scaleTime 1).comp continuous_snd))
  · have h := hcl.isOpenEmbedding.injective e
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
    have h₃ := congrArg Collaring.time h₂
    change Collaring.time (scaleTime 1 p.2) = Collaring.time (scaleTime 1 q.2) at h₃
    rw [tv, tv] at h₃
    exact Prod.ext (γi h₁) (Subtype.ext h₃)
  · have e : scaleTime 1 0 = 0 := by
      unfold scaleTime
      rw [Set.Icc.coe_zero, mul_zero]
      exact Collaring.atTime_time (0 : Collaring.Time)
    change cl (γ b, scaleTime 1 0) = β b
    rw [e]
    exact hcl0 (γ b)
  · have h₁ := Novikov.WallSurgery.Normal.isLocalDiffeomorphAt_prodMap (Γ.isLocalDiffeomorph p.1)
      (isLocalDiffeomorphAt_scaleTime (δ := 1) one_pos p.2 hp)
    exact IsLocalDiffeomorphAt.comp (hf := h₁) (hg := hcl.isLocalDiffeomorph _)
  · ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨(γ p.1, scaleTime 1 p.2), (tv p.2).trans_lt hp, rfl⟩
    · rintro ⟨⟨y, s⟩, hs, rfl⟩
      obtain ⟨b, hb⟩ := γsur y
      have s0 : 0 ≤ Collaring.time s := s.2
      set t : unitInterval := ⟨Collaring.time s, s0, le_of_lt hs⟩ with ht
      have e : scaleTime 1 t = s := by
        unfold scaleTime
        rw [one_mul]
        exact Collaring.atTime_time s
      refine ⟨(b, t), hs, ?_⟩
      change cl (γ b, scaleTime 1 t) = cl (y, s)
      rw [hb, e]

theorem exists_boundaryStrip {m : ℕ} (V : CompactManifold.{u} (manifoldModel (m + 1)))
    {B : CompactManifold.{u} (closedModel m)}
    (β : SmoothCobordism.BoundaryParametrization B V) :
    ∃ col : B × unitInterval → V, Continuous col ∧ Injective col ∧ (∀ b, col (b, 0) = β b) ∧
      ∀ p : B × unitInterval, (p.2 : ℝ) < 1 → IsLocalDiffeomorphAt
        ((closedModel m).prod (𝓡∂ 1)) (manifoldModel (m + 1)) ∞ col p := by
  let _ : MetricSpace V := TopologicalSpace.metrizableSpaceMetric V
  obtain ⟨cl, hcl, hcl0⟩ := Novikov.Collaring.exists_boundary_collar (n := m) (M := V)
  obtain ⟨h₁, h₂, h₃, h₄, -⟩ := boundaryStrip_spec hcl hcl0 β
  exact ⟨_, h₁, h₂, h₃, h₄⟩

theorem exists_cornerData {m : ℕ} {V V' : CompactManifold.{u} (manifoldModel (m + 1))}
    {B : CompactManifold.{u} (closedModel m)} (c : RelativeCobordism V V' B) :
    ∃ (κ : ((B ⊕ B) × unitInterval) × unitInterval → c.total) (col₀ : B × unitInterval → V)
      (col₁ : B × unitInterval → V') (δ₀ δ₁ : ℝ), 0 < δ₀ ∧ δ₀ < 1 ∧ 0 < δ₁ ∧ δ₁ < 1 ∧
      Continuous κ ∧ Injective κ ∧
      (∀ p ∈ cornerQuad, IsLocalDiffeomorphAt (cornerDomainModel m) (cobordismModel (m + 1)) ∞
        κ p) ∧
      (Continuous col₀ ∧ Injective col₀ ∧ (∀ b, col₀ (b, 0) = c.boundary₀ b) ∧
        ∀ p : B × unitInterval, (p.2 : ℝ) < 1 → IsLocalDiffeomorphAt
          ((closedModel m).prod (𝓡∂ 1)) (manifoldModel (m + 1)) ∞ col₀ p) ∧
      (Continuous col₁ ∧ Injective col₁ ∧ (∀ b, col₁ (b, 0) = c.boundary₁ b) ∧
        ∀ p : B × unitInterval, (p.2 : ℝ) < 1 → IsLocalDiffeomorphAt
          ((closedModel m).prod (𝓡∂ 1)) (manifoldModel (m + 1)) ∞ col₁ p) ∧
      (∀ b r, κ ((Sum.inl b, r), 0) = c.lower (col₀ (b, r))) ∧
      (∀ b r, κ ((Sum.inr b, r), 0) = c.upper (col₁ (b, r))) ∧
      (∀ p, κ p ∈ range c.lower → ∃ b, p.1.1 = Sum.inl b ∧ p.2 = 0) ∧
      (∀ p, κ p ∈ range c.upper → ∃ b, p.1.1 = Sum.inr b ∧ p.2 = 0) ∧
      (∀ b (t s : unitInterval), (s : ℝ) = δ₀ * t → κ ((Sum.inl b, 0), t) = c.side (b, s)) ∧
      (∀ b (t s : unitInterval), (s : ℝ) = 1 - δ₁ * t → κ ((Sum.inr b, 0), t) = c.side (b, s)) ∧
      ∀ x : c.total, IsCorner (n := m + 1) x → ∃ n, κ (originC n) = x := by
  classical
  obtain ⟨col₀, c₀c, c₀i, c₀0, c₀l⟩ := exists_boundaryStrip V c.boundary₀
  obtain ⟨col₁, c₁c, c₁i, c₁0, c₁l⟩ := exists_boundaryStrip V' c.boundary₁
  obtain ⟨κ₀, d₀, d₀0, d₀1, κ₀c, κ₀i, κ₀z, κ₀s, κ₀l, κ₀u, κ₀w⟩ := exists_endCollar c
  obtain ⟨κ₁, d₁, d₁0, d₁1, κ₁c, κ₁i, κ₁z, κ₁s, κ₁l, κ₁u, κ₁w⟩ := exists_endCollar c.reverse
  change V' × unitInterval → c.total at κ₁
  have κ₁z' : ∀ v, κ₁ (v, 0) = c.upper v := κ₁z
  have κ₁side : ∀ b (t s : unitInterval), (s : ℝ) = d₁ * t →
      κ₁ (c.boundary₁ b, t) = c.side (b, unitInterval.symm s) := κ₁s
  have κ₁loc : ∀ p : V' × unitInterval, (p.2 : ℝ) < 1 →
      IsLocalDiffeomorphAt (cobordismModel (m + 1)) (cobordismModel (m + 1)) ∞ κ₁ p := κ₁l
  have κ₁cont : Continuous κ₁ := κ₁c
  have κ₁upz : ∀ p, κ₁ p ∈ range c.upper → p.2 = 0 := κ₁w
  obtain ⟨ε, ε0, hε⟩ := exists_small_time (K := V × V') (T := unitInterval × unitInterval) (0, 0)
    (U := {p | κ₀ (p.1.1, p.2.1) ≠ κ₁ (p.1.2, p.2.2)})
    (isOpen_ne_fun (κ₀c.comp ((continuous_fst.comp continuous_fst).prodMk
      (continuous_fst.comp continuous_snd))) (κ₁cont.comp
        ((continuous_snd.comp continuous_fst).prodMk (continuous_snd.comp continuous_snd))))
    fun x => by
      change κ₀ (x.1, 0) ≠ κ₁ (x.2, 0)
      rw [κ₀z, κ₁z']
      exact fun e => Set.disjoint_left.1 c.disjoint_lower_upper (mem_range_self x.1)
        ⟨x.2, e.symm⟩
  set δ : ℝ := min (ε / 2) (1 / 2) with hδ
  have δ0 : 0 < δ := lt_min (half_pos ε0) (by norm_num)
  have δ1 : δ ≤ 1 := (min_le_right _ _).trans (by norm_num)
  have δε : δ < ε := (min_le_left _ _).trans_lt (half_lt_self ε0)
  have sv : ∀ t : unitInterval, (shrinkInterval δ t : ℝ) = δ * t := coe_shrinkInterval δ0.le δ1
  have small : ∀ t : unitInterval, dist (shrinkInterval δ t) 0 < ε := fun t => by
    rw [Subtype.dist_eq, Real.dist_eq, Set.Icc.coe_zero, sub_zero,
      abs_of_nonneg (shrinkInterval δ t).2.1, sv]
    exact lt_of_le_of_lt (mul_le_of_le_one_right δ0.le t.2.2) δε
  have apart : ∀ v w t s, κ₀ (v, shrinkInterval δ t) ≠ κ₁ (w, shrinkInterval δ s) :=
    fun v w t s => hε (v, w) (shrinkInterval δ t, shrinkInterval δ s) (by
      rw [Prod.dist_eq]
      exact max_lt (small t) (small s))
  have shi : Injective (shrinkInterval δ) := fun a b e => by
    have h := congrArg Subtype.val e
    rw [sv, sv] at h
    exact Subtype.ext (mul_left_cancel₀ δ0.ne' h)
  have shc : Continuous (shrinkInterval δ) :=
    continuous_projIcc.comp (continuous_const.mul continuous_subtype_val)
  set f₀ : (B × unitInterval) × unitInterval → c.total := fun p =>
    κ₀ (col₀ p.1, shrinkInterval δ p.2) with hf₀
  set f₁ : (B × unitInterval) × unitInterval → c.total := fun p =>
    κ₁ (col₁ p.1, shrinkInterval δ p.2) with hf₁
  set κ : ((B ⊕ B) × unitInterval) × unitInterval → c.total := fun p =>
    Sum.elim (fun b => f₀ ((b, p.1.2), p.2)) (fun b => f₁ ((b, p.1.2), p.2)) p.1.1 with hκ
  have κc : Continuous κ := by
    have h : Continuous fun q : (B ⊕ B) × (unitInterval × unitInterval) =>
        Sum.elim (fun b => f₀ ((b, q.2.1), q.2.2)) (fun b => f₁ ((b, q.2.1), q.2.2)) q.1 := by
      have e := (Homeomorph.sumProdDistrib (X := B) (Y := B)
        (Z := unitInterval × unitInterval)).symm
      have g : Continuous (Sum.elim (fun q : B × (unitInterval × unitInterval) =>
          f₀ ((q.1, q.2.1), q.2.2)) (fun q : B × (unitInterval × unitInterval) =>
          f₁ ((q.1, q.2.1), q.2.2))) := by
        refine Continuous.sumElim ?_ ?_
        · change Continuous fun q : B × (unitInterval × unitInterval) =>
            κ₀ (col₀ (q.1, q.2.1), shrinkInterval δ q.2.2)
          have a : Continuous fun q : B × (unitInterval × unitInterval) => col₀ (q.1, q.2.1) :=
            c₀c.comp (by fun_prop)
          exact κ₀c.comp (a.prodMk (shc.comp (by fun_prop)))
        · change Continuous fun q : B × (unitInterval × unitInterval) =>
            κ₁ (col₁ (q.1, q.2.1), shrinkInterval δ q.2.2)
          have a : Continuous fun q : B × (unitInterval × unitInterval) => col₁ (q.1, q.2.1) :=
            c₁c.comp (by fun_prop)
          exact κ₁cont.comp (a.prodMk (shc.comp (by fun_prop)))
      refine (g.comp (Homeomorph.sumProdDistrib (X := B) (Y := B)
        (Z := unitInterval × unitInterval)).continuous).congr fun q => ?_
      obtain ⟨b | b, r⟩ := q <;> rfl
    exact h.comp ((continuous_fst.comp continuous_fst).prodMk
      ((continuous_snd.comp continuous_fst).prodMk continuous_snd))
  have κi : Injective κ := by
    rintro ⟨⟨n, r⟩, t⟩ ⟨⟨n', r'⟩, t'⟩ e
    rcases n with b | b <;> rcases n' with b' | b'
    · change κ₀ _ = κ₀ _ at e
      obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 (κ₀i e)
      obtain ⟨h₃, h₄⟩ := Prod.ext_iff.1 (c₀i h₁)
      dsimp only at h₂ h₃ h₄
      rw [h₃, h₄, shi h₂]
    · exact absurd e (apart _ _ _ _)
    · exact absurd e.symm (apart _ _ _ _)
    · change κ₁ _ = κ₁ _ at e
      obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 (κ₁i e)
      obtain ⟨h₃, h₄⟩ := Prod.ext_iff.1 (c₁i h₁)
      dsimp only at h₂ h₃ h₄
      rw [h₃, h₄, shi h₂]
  have κl : ∀ p ∈ cornerQuad,
      IsLocalDiffeomorphAt (cornerDomainModel m) (cobordismModel (m + 1)) ∞ κ p := by
    rintro ⟨⟨n, r⟩, t⟩ ⟨hr, ht⟩
    have st : ((shrinkInterval δ t : unitInterval) : ℝ) < 1 := by
      rw [sv]
      exact lt_of_le_of_lt (mul_le_of_le_one_right δ0.le t.2.2)
        ((min_le_right (ε / 2) (1 / 2 : ℝ)).trans_lt (by norm_num))
    have key : ∀ {Y : CompactManifold.{u} (manifoldModel (m + 1))} (col : B × unitInterval → Y)
        (κe : Y × unitInterval → c.total),
        (∀ p : B × unitInterval, (p.2 : ℝ) < 1 → IsLocalDiffeomorphAt
          ((closedModel m).prod (𝓡∂ 1)) (manifoldModel (m + 1)) ∞ col p) →
        (∀ p : Y × unitInterval, (p.2 : ℝ) < 1 → IsLocalDiffeomorphAt (cobordismModel (m + 1))
          (cobordismModel (m + 1)) ∞ κe p) → ∀ n : B ⊕ B,
        IsLocalDiffeomorphAt (cornerDomainModel m) (cobordismModel (m + 1)) ∞
          (fun p : ((B ⊕ B) × unitInterval) × unitInterval =>
            κe (col (Sum.elim id id p.1.1, p.1.2), shrinkInterval δ p.2)) ((n, r), t) := by
      intro Y col κe hcol hκe n
      have fold := Novikov.WallSurgery.Normal.isLocalDiffeomorphAt_prodMap
        (isLocalDiffeomorphAt_sumFold (I := closedModel m) n)
        (show IsLocalDiffeomorphAt (𝓡∂ 1) (𝓡∂ 1) ∞ (id : unitInterval → unitInterval) r from
          (Diffeomorph.refl (𝓡∂ 1) unitInterval ∞).isLocalDiffeomorph r)
      have h₁ := IsLocalDiffeomorphAt.comp (hf := fold) (hg := hcol (Sum.elim id id n, r) hr)
      have h₂ := Novikov.WallSurgery.Normal.isLocalDiffeomorphAt_prodMap h₁
        (isLocalDiffeomorphAt_shrinkInterval δ0 δ1 t ht)
      exact IsLocalDiffeomorphAt.comp (hf := h₂) (hg := hκe _ st)
    have o : ∀ (side : Set (B ⊕ B)), IsOpen side → n ∈ side →
        ∀ᶠ p : ((B ⊕ B) × unitInterval) × unitInterval in 𝓝 ((n, r), t), p.1.1 ∈ side :=
      fun side hs hn => (continuous_fst.comp continuous_fst).continuousAt.preimage_mem_nhds
        (hs.mem_nhds hn)
    rcases n with b | b
    · refine isLocalDiffeomorphAt_congr' (key col₀ κ₀ c₀l κ₀l (Sum.inl b)) ?_
      filter_upwards [o (range Sum.inl) isOpen_range_inl (mem_range_self b)] with p hp
      obtain ⟨⟨n', r'⟩, t'⟩ := p
      obtain ⟨b', hb'⟩ := hp
      change Sum.inl b' = n' at hb'
      subst hb'
      rfl
    · refine isLocalDiffeomorphAt_congr' (key col₁ κ₁ c₁l κ₁loc (Sum.inr b)) ?_
      filter_upwards [o (range Sum.inr) isOpen_range_inr (mem_range_self b)] with p hp
      obtain ⟨⟨n', r'⟩, t'⟩ := p
      obtain ⟨b', hb'⟩ := hp
      change Sum.inr b' = n' at hb'
      subst hb'
      rfl
  have sh0 : shrinkInterval δ 0 = 0 := Subtype.ext (by rw [sv, Set.Icc.coe_zero, mul_zero])
  have lowers : ∀ b r, κ ((Sum.inl b, r), 0) = c.lower (col₀ (b, r)) := fun b r => by
    change κ₀ (col₀ (b, r), shrinkInterval δ 0) = _
    rw [sh0, κ₀z]
  have uppers : ∀ b r, κ ((Sum.inr b, r), 0) = c.upper (col₁ (b, r)) := fun b r => by
    change κ₁ (col₁ (b, r), shrinkInterval δ 0) = _
    rw [sh0, κ₁z']
  have sh00 : ∀ t : unitInterval, shrinkInterval δ t = 0 → t = 0 := fun t h =>
    shi (h.trans sh0.symm)
  have lowr : ∀ p, κ p ∈ range c.lower → ∃ b, p.1.1 = Sum.inl b ∧ p.2 = 0 := by
    rintro ⟨⟨n, r⟩, t⟩ ⟨v, hv⟩
    rcases n with b | b
    · refine ⟨b, rfl, sh00 t ?_⟩
      exact κ₀w (col₀ (b, r), shrinkInterval δ t) ⟨v, hv⟩
    · refine absurd (show κ₀ (v, shrinkInterval δ 0) = κ₁ (col₁ (b, r), shrinkInterval δ t) from ?_)
        (apart _ _ _ _)
      rw [sh0, κ₀z]
      exact hv
  have uppr : ∀ p, κ p ∈ range c.upper → ∃ b, p.1.1 = Sum.inr b ∧ p.2 = 0 := by
    rintro ⟨⟨n, r⟩, t⟩ ⟨v, hv⟩
    rcases n with b | b
    · refine absurd (show κ₀ (col₀ (b, r), shrinkInterval δ t) = κ₁ (v, shrinkInterval δ 0) from ?_)
        (apart _ _ _ _)
      rw [sh0, κ₁z']
      exact hv.symm
    · refine ⟨b, rfl, sh00 t ?_⟩
      exact κ₁upz (col₁ (b, r), shrinkInterval δ t) ⟨v, hv⟩
  have dd : ∀ d : ℝ, 0 < d → d ≤ 1 / 2 → 0 < d * δ ∧ d * δ < 1 := fun d h₀ h₁ =>
    ⟨mul_pos h₀ δ0, lt_of_le_of_lt (mul_le_mul h₁ δ1 δ0.le (by norm_num)) (by norm_num)⟩
  have side₀ : ∀ b (t s : unitInterval), (s : ℝ) = d₀ * δ * t →
      κ ((Sum.inl b, 0), t) = c.side (b, s) := fun b t s hs => by
    change κ₀ (col₀ (b, 0), shrinkInterval δ t) = _
    rw [c₀0]
    exact κ₀s b _ s (by rw [hs, sv, mul_assoc])
  have side₁ : ∀ b (t s : unitInterval), (s : ℝ) = 1 - d₁ * δ * t →
      κ ((Sum.inr b, 0), t) = c.side (b, s) := fun b t s hs => by
    change κ₁ (col₁ (b, 0), shrinkInterval δ t) = _
    rw [c₁0, κ₁side b _ (unitInterval.symm s)]
    · rw [unitInterval.symm_symm]
    · rw [unitInterval.coe_symm_eq, hs, sv, sub_sub_cancel, mul_assoc]
  refine ⟨κ, col₀, col₁, d₀ * δ, d₁ * δ, (dd d₀ d₀0 d₀1).1, (dd d₀ d₀0 d₀1).2, (dd d₁ d₁0 d₁1).1,
    (dd d₁ d₁0 d₁1).2, κc, κi, κl, ⟨c₀c, c₀i, c₀0, c₀l⟩, ⟨c₁c, c₁i, c₁0, c₁l⟩, lowers,
    uppers, lowr, uppr, side₀, side₁, fun x hx => ?_⟩
  have end₀ : ∀ b, κ (originC (Sum.inl b)) = c.side (b, 0) := fun b =>
    side₀ b 0 0 (by rw [Set.Icc.coe_zero, mul_zero])
  have end₁ : ∀ b, κ (originC (Sum.inr b)) = c.side (b, 1) := fun b =>
    side₁ b 0 1 (by rw [Set.Icc.coe_zero, Set.Icc.coe_one, mul_zero, sub_zero])
  have bd : x ∈ (cobordismModel (m + 1)).boundary c.total := by
    set ψ := chartAt (ModelProd (ManifoldHalfSpace (m + 1)) (EuclideanHalfSpace 1)) x with hψ
    exact (mem_boundary_iff (IsManifold.chart_mem_maximalAtlas x) (mem_chart_source _ x)).2
      ⟨0, coord_extend_eq_zero_of_isCorner (IsManifold.chart_mem_maximalAtlas x)
        (mem_chart_source _ x) hx 0⟩
  rw [c.boundary_total] at bd
  rcases bd with (⟨v, rfl⟩ | ⟨⟨b, t⟩, rfl⟩) | ⟨v, rfl⟩
  · have hv := lower_isCorner c v hx
    have : v ∈ range c.boundary₀.toFun := by
      rw [c.boundary₀.range_eq]
      exact hv
    obtain ⟨b, hb⟩ := this
    change c.boundary₀ b = v at hb
    exact ⟨Sum.inl b, by rw [end₀, c.side_zero, hb]⟩
  · by_cases h₀ : (t : ℝ) = 0
    · have e : t = 0 := Subtype.ext h₀
      exact ⟨Sum.inl b, by rw [end₀, e]⟩
    by_cases h₁ : (t : ℝ) = 1
    · have e : t = 1 := Subtype.ext h₁
      exact ⟨Sum.inr b, by rw [end₁, e]⟩
    exact absurd hx (side_not_isCorner c b t (lt_of_le_of_ne t.2.1 (Ne.symm h₀))
      (lt_of_le_of_ne t.2.2 h₁))
  · have hv := lower_isCorner c.reverse v hx
    have : v ∈ range c.boundary₁.toFun := by
      rw [c.boundary₁.range_eq]
      exact hv
    obtain ⟨b, hb⟩ := this
    change c.boundary₁ b = v at hb
    exact ⟨Sum.inr b, by rw [end₁, c.side_one, hb]⟩

end Novikov.WallSurgery.Realization
