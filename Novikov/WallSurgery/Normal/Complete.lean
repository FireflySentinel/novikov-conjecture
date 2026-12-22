module

public import Novikov.WallSurgery.Normal.Pieces
public import Mathlib.Geometry.Manifold.MFDeriv.Atlas
public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

@[expose] public section

noncomputable section

open Set Function Metric Filter Topology TopologicalSpace Module Bundle
open scoped Manifold ContDiff RealInnerProductSpace NNReal

namespace Novikov.WallSurgery.Normal

universe u v

open SmoothCobordism (closedModel cobordismModel CompactManifold BoundaryParametrization
  RelativeCobordism SurgeryTube Surgery HandleSphere openUnitBall handleCollar rimPoint
  norm_rimPoint_le handlePoint contMDiffAt_of_comp_isLocalDiffeomorphAt)
open HomotopySphere (timeCoordinate)

section Curve

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  [IsManifold J ∞ N]

omit [IsManifold J ∞ N] in
theorem mem_inwardCone_of_curve {f : ℝ → N} {t : ℝ} {σ : ℝ}
    (hσ : ∀ᶠ h : ℝ in 𝓝[>] 0, t + h * σ ∈ Icc (0 : ℝ) 1)
    (hf : ContMDiffWithinAt 𝓘(ℝ) J ∞ f (Icc 0 1) t) :
    (show E from mfderivWithin 𝓘(ℝ) J f (Icc 0 1) t (show ℝ from σ)) ∈
      posTangentConeAt (range J) (extChartAt J (f t) (f t)) := by
  set g : ℝ → E := fun τ => extChartAt J (f t) (f τ) with hg
  set D : ℝ →L[ℝ] E := mfderivWithin 𝓘(ℝ) J f (Icc 0 1) t with hD
  have hd : HasFDerivWithinAt g D (Icc 0 1) t := by
    have h := (hf.mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt.2
    simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_symm,
      PartialEquiv.refl_coe, CompTriple.comp_eq, preimage_id_eq, id_eq,
      modelWithCornersSelf_coe, range_id, inter_univ] at h
    exact h
  have hline : Tendsto (fun h : ℝ => t + h * σ) (𝓝[>] 0) (𝓝[Icc 0 1] t) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, hσ⟩
    have : Continuous fun h : ℝ => t + h * σ := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  have hsmul : Tendsto (fun h : ℝ => h⁻¹ • (g (t + h * σ) - g t)) (𝓝[>] 0) (𝓝 (D σ)) := by
    have h₁ : HasDerivWithinAt (fun h : ℝ => g (t + h * σ)) (D σ)
        {h : ℝ | 0 < h ∧ t + h * σ ∈ Icc (0 : ℝ) 1} 0 := by
      have hl : HasDerivWithinAt (fun h : ℝ => t + h * σ) σ
          {h : ℝ | 0 < h ∧ t + h * σ ∈ Icc (0 : ℝ) 1} 0 := by
        simpa using (((hasDerivAt_id (0 : ℝ)).mul_const σ).const_add t).hasDerivWithinAt
      have h0 : t + (0 : ℝ) * σ = t := by ring
      exact (h0.symm ▸ hd : HasFDerivWithinAt g D (Icc 0 1) (t + 0 * σ)).comp_hasDerivWithinAt
        0 hl fun h hh => hh.2
    have h₂ := hasDerivWithinAt_iff_tendsto_slope.1 h₁
    have hf' : 𝓝[{h : ℝ | 0 < h ∧ t + h * σ ∈ Icc (0 : ℝ) 1} \ {0}] 0 = 𝓝[>] (0 : ℝ) := by
      refine le_antisymm (nhdsWithin_mono _ fun h hh => hh.1.1) (le_inf nhdsWithin_le_nhds ?_)
      refine le_principal_iff.2 ?_
      filter_upwards [hσ, self_mem_nhdsWithin] with h h₃ (h₄ : 0 < h)
      exact ⟨⟨h₄, h₃⟩, h₄.ne'⟩
    rw [hf'] at h₂
    refine h₂.congr fun h => ?_
    rw [slope_def_module, sub_zero, zero_mul, add_zero]
  have hg0 : g t = extChartAt J (f t) (f t) := rfl
  refine mem_tangentConeAt_of_seq (𝓝[>] (0 : ℝ)) (fun h => Real.toNNReal h⁻¹)
    (fun h => g (t + h * σ) - g t) ?_ ?_ ?_
  · have h₁ := (hd.continuousWithinAt.tendsto.comp hline).sub
      (tendsto_const_nhds (x := g t))
    simpa using h₁
  · refine Eventually.of_forall fun h => ?_
    rw [← hg0, add_sub_cancel]
    exact extChartAt_target_subset_range (I := J) (f t) |> fun _ => by
      change (J ((chartAt H (f t)) (f (t + h * σ)))) ∈ range J
      exact mem_range_self _
  · refine hsmul.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    rw [NNReal.smul_def, Real.coe_toNNReal _ (inv_nonneg.2 hh.le)]

end Curve

section Bundle

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  [IsManifold J ∞ N]

theorem continuous_smul_tangent {Y : Type*} [TopologicalSpace Y] {p : Y → N} {w : Y → E}
    (h : Continuous fun y => (⟨p y, w y⟩ : TangentBundle J N)) {c : Y → ℝ} (hc : Continuous c) :
    Continuous fun y => (⟨p y, c y • w y⟩ : TangentBundle J N) := by
  refine continuous_iff_continuousAt.2 fun y₀ => ?_
  have h₀ := h.continuousAt (x := y₀)
  rw [FiberBundle.continuousAt_totalSpace] at h₀ ⊢
  refine ⟨h₀.1, ?_⟩
  set t := trivializationAt E (TangentSpace J) (p y₀) with ht
  have hmem : ∀ᶠ y in 𝓝 y₀, p y ∈ t.baseSet :=
    h₀.1.preimage_mem_nhds (t.open_baseSet.mem_nhds
      (FiberBundle.mem_baseSet_trivializationAt' (p y₀)))
  refine (hc.continuousAt.smul h₀.2).congr ?_
  filter_upwards [hmem] with y hy
  exact ((t.linear ℝ hy).map_smul (c y) (w y)).symm

end Bundle

section Frames

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  [IsManifold J ∞ N] {Wa C W : Type*} [NormedAddCommGroup Wa] [NormedSpace ℝ Wa]
  [NormedAddCommGroup C] [NormedSpace ℝ C] [NormedAddCommGroup W] [NormedSpace ℝ W]
  {F K : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace K]
  {I : ModelWithCorners ℝ F K} {U : Type*} [TopologicalSpace U] [ChartedSpace K U]
  [IsManifold I ∞ U]

def Represents (I : ModelWithCorners ℝ F K) (J : ModelWithCorners ℝ E H) (j : U → N) (x : U)
    (Gp : (E × Wa × C) →L[ℝ] W) (Gx : (F × Wa × C) →L[ℝ] W) : Prop :=
  ∀ (ζ : F) (w : Wa) (c : C),
    Gp (show E from mfderiv I J j x (show TangentSpace I x from ζ), w, c) = Gx (ζ, w, c)

theorem continuousAt_of_represents {G : N → (E × Wa × C) →L[ℝ] W} {j : U → N}
    (hj : IsLocalDiffeomorph I J ∞ j) {Gj : U → (F × Wa × C) →L[ℝ] W}
    (hc : Continuous fun z : TangentBundle I U × Wa × C =>
      Gj z.1.proj (show F from z.1.2, z.2.1, z.2.2))
    (hrep : ∀ x, Represents I J j x (G (j x)) (Gj x)) (x₀ : U)
    (z : TangentBundle J N × Wa × C) (hz : z.1.proj = j x₀) :
    ContinuousAt (fun z : TangentBundle J N × Wa × C =>
      G z.1.proj (show E from z.1.2, z.2.1, z.2.2)) z := by
  set inv := (hj x₀).localInverse with hinv
  set O : Set N := inv.source with hO
  have hOo : IsOpen O := (hj x₀).localInverse_open_source
  have hmem : j x₀ ∈ O := (hj x₀).localInverse_mem_source
  have hinvs : ContMDiffOn J I ∞ inv O := (hj x₀).contMDiffOn_localInverse
  have hright : ∀ y ∈ O, j (inv y) = y := fun y hy => (hj x₀).localInverse_right_inv hy
  have htm : ContinuousOn (tangentMapWithin J I inv O) (π E (TangentSpace J) ⁻¹' O) :=
    hinvs.continuousOn_tangentMapWithin (by simp) hOo.uniqueMDiffOn
  have hkey : ∀ y : TangentBundle J N × Wa × C, y.1.proj ∈ O →
      G y.1.proj (show E from y.1.2, y.2.1, y.2.2) =
        Gj (tangentMapWithin J I inv O y.1).proj
          (show F from (tangentMapWithin J I inv O y.1).2, y.2.1, y.2.2) := by
    rintro ⟨⟨p, v⟩, w, c⟩ hp
    change p ∈ O at hp
    have hd : MDifferentiableAt J I inv p :=
      (hinvs.contMDiffAt (hOo.mem_nhds hp)).mdifferentiableAt (by simp)
    have hcomp : mfderiv J J (j ∘ inv) p = ContinuousLinearMap.id ℝ E := by
      have he : j ∘ inv =ᶠ[𝓝 p] id := by
        filter_upwards [hOo.mem_nhds hp] with y hy
        exact hright y hy
      rw [he.mfderiv_eq]
      exact mfderiv_id
    have hchain := mfderiv_comp (I := J) (I' := I) (I'' := J) p
      ((hj (inv p)).mdifferentiableAt (by simp)) hd
    have hv : (show E from mfderiv I J j (inv p) (mfderiv J I inv p v)) = v := by
      have h₂ := DFunLike.congr_fun (hchain.symm.trans hcomp) v
      exact h₂
    have h₃ : mfderivWithin J I inv O p = mfderiv J I inv p := mfderivWithin_of_isOpen hOo hp
    have h₄ := hrep (inv p) (show F from mfderivWithin J I inv O p v) w c
    rw [h₃] at h₄
    change G p (v, w, c) = Gj (inv p) (show F from mfderivWithin J I inv O p v, w, c)
    rw [h₃]
    refine Eq.trans ?_ h₄
    have e : ∀ p', p' = p → G p' = G p := fun p' h => by rw [h]
    rw [show G (j (inv p)) = G p from e _ (hright p hp)]
    exact congrArg (fun a => G p (a, w, c)) hv.symm
  have hmem' : ∀ᶠ y in 𝓝 z, y.1.proj ∈ O :=
    ((FiberBundle.continuous_proj E (TangentSpace J)).comp continuous_fst).continuousAt.preimage_mem_nhds
      (hOo.mem_nhds (show z.1.proj ∈ O from hz ▸ hmem))
  have hcont : ContinuousAt (fun y : TangentBundle J N × Wa × C =>
      Gj (tangentMapWithin J I inv O y.1).proj
        (show F from (tangentMapWithin J I inv O y.1).2, y.2.1, y.2.2)) z := by
    have hzO : z.1 ∈ π E (TangentSpace J) ⁻¹' O := show z.1.proj ∈ O from hz ▸ hmem
    have h₁ : ContinuousAt (tangentMapWithin J I inv O) z.1 :=
      htm.continuousAt ((hOo.preimage (FiberBundle.continuous_proj E _)).mem_nhds hzO)
    exact hc.continuousAt.comp ((h₁.comp continuousAt_fst).prodMk continuousAt_snd)
  exact hcont.congr (hmem'.mono fun y hy => (hkey y hy).symm)

end Frames

section Helpers

variable {E H E' H' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'} {Y M : Type*} [TopologicalSpace Y]
  [ChartedSpace H Y] [TopologicalSpace M] [ChartedSpace H' M]

theorem isLocalDiffeomorphAt_val (U : Opens M) (y : U) :
    IsLocalDiffeomorphAt J J ∞ (Subtype.val : U → M) y := by
  classical
  let Φ : PartialDiffeomorph J J U M ∞ := {
    toFun := Subtype.val
    invFun := liftTo U y (id : M → M)
    source := univ
    target := U
    map_source' := fun z _ => z.2
    map_target' := fun _ _ => mem_univ _
    left_inv' := fun z _ => by
      change (if h : (z : M) ∈ U then (⟨z, h⟩ : U) else y) = z
      split_ifs with h
      · rfl
      · exact absurd z.2 h
    right_inv' := fun w (hw : w ∈ U) => by
      change ((if h : w ∈ U then (⟨w, h⟩ : U) else y : U) : M) = w
      split_ifs
      rfl
    open_source := isOpen_univ
    open_target := U.isOpen
    contMDiffOn_toFun := contMDiff_subtype_val.contMDiffOn
    contMDiffOn_invFun := fun w hw =>
      (contMDiffAt_liftTo U y contMDiffAt_id hw).contMDiffWithinAt }
  exact Φ.isLocalDiffeomorphAt J J ∞ (mem_univ y)

theorem injective_mfderiv_of_eventually {f : Y → M} {g : M → Y} {y : Y}
    (h : ∀ᶠ z in 𝓝 y, g (f z) = z) (hg : MDifferentiableAt J I g (f y))
    (hf : MDifferentiableAt I J f y) :
    Injective (show E →L[ℝ] E' from mfderiv I J f y) := by
  have hc := mfderiv_comp (I := I) (I' := J) (I'' := I) y hg hf
  have he : g ∘ f =ᶠ[𝓝 y] id := h
  rw [he.mfderiv_eq, mfderiv_id] at hc
  intro a b e
  have ha := DFunLike.congr_fun hc a
  have hb := DFunLike.congr_fun hc b
  exact ha.trans ((congrArg (mfderiv J I g (f y)) e).trans hb.symm)

variable {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] {Wa C W : Type*}
  [NormedAddCommGroup Wa] [NormedSpace ℝ Wa] [NormedAddCommGroup C] [NormedSpace ℝ C]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem represents_push {j : Y → N} {y : Y} (hj : IsLocalDiffeomorphAt I J ∞ j y)
    (Gy : (E × Wa × C) →L[ℝ] W) :
    ∃ Gp : (E' × Wa × C) →L[ℝ] W, Represents I J j y Gp Gy ∧
      ∃ L : E' →L[ℝ] E, Bijective L ∧
        Gp = Gy.comp (L.prodMap (ContinuousLinearMap.id ℝ (Wa × C))) := by
  set e := hj.mfderivToContinuousLinearEquiv (show (∞ : WithTop ℕ∞) ≠ 0 by simp) with he
  let L : E' →L[ℝ] E := e.symm.toContinuousLinearMap
  refine ⟨Gy.comp (L.prodMap (ContinuousLinearMap.id ℝ (Wa × C))), fun ζ w c => ?_, L,
    e.symm.bijective, rfl⟩
  exact congrArg (fun z : E => Gy (z, w, c)) (e.symm_apply_apply ζ)

theorem Represents.unique {j : Y → N} {y : Y} (hj : IsLocalDiffeomorphAt I J ∞ j y)
    {Gp Gp' : (E' × Wa × C) →L[ℝ] W} {Gy : (E × Wa × C) →L[ℝ] W}
    (h : Represents I J j y Gp Gy) (h' : Represents I J j y Gp' Gy) : Gp = Gp' := by
  refine ContinuousLinearMap.ext fun p => ?_
  obtain ⟨v, w, c⟩ := p
  set e := hj.mfderivToContinuousLinearEquiv (show (∞ : WithTop ℕ∞) ≠ 0 by simp) with he
  have hv : v = e (e.symm v) := (e.apply_symm_apply v).symm
  rw [hv]
  exact (h (e.symm v) w c).trans (h' (e.symm v) w c).symm

theorem Represents.transfer {E'' H'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E'']
    [TopologicalSpace H''] {K : ModelWithCorners ℝ E'' H''} {Z : Type*} [TopologicalSpace Z]
    [ChartedSpace H'' Z] {j : Y → N} {j' : Z → N} {κ : Z → Y} {z : Z}
    {Gp : (E' × Wa × C) →L[ℝ] W} {Gy : (E × Wa × C) →L[ℝ] W} {Gz : (E'' × Wa × C) →L[ℝ] W}
    (h : Represents I J j (κ z) Gp Gy) (hjj : j' =ᶠ[𝓝 z] j ∘ κ)
    (hj : MDifferentiableAt I J j (κ z)) (hκ : MDifferentiableAt K I κ z)
    (hG : ∀ (ζ : E'') (w : Wa) (c : C),
      Gy (show E from mfderiv K I κ z (show TangentSpace K z from ζ), w, c) = Gz (ζ, w, c)) :
    Represents K J j' z Gp Gz := by
  intro ζ w c
  have hc := mfderiv_comp (I := K) (I' := I) (I'' := J) z hj hκ
  have hd : (show E' from mfderiv K J j' z (show TangentSpace K z from ζ)) =
      mfderiv I J j (κ z) (mfderiv K I κ z ζ) := by
    rw [hjj.mfderiv_eq, hc]
    rfl
  rw [hd]
  exact (h _ w c).trans (hG ζ w c)

end Helpers

section Data

variable {k q m n : ℕ}

def tcoordL : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
  LinearMap.toContinuousLinearMap
    { toFun := timeCoordinate
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

theorem tcoordL_apply (a : ℝ) : tcoordL a 0 = a := rfl

theorem tcoordL_bijective : Bijective tcoordL :=
  ⟨fun _ _ h => congrArg (fun v : EuclideanSpace ℝ (Fin 1) => v 0) h,
    fun v => ⟨v 0, HomotopySphere.timeCoordinate_apply_zero v⟩⟩

def makeFrame {T TM A C R S U : Type*} [AddCommGroup T] [Module ℝ T] [TopologicalSpace T]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup C] [NormedSpace ℝ C]
    [NormedAddCommGroup R] [NormedSpace ℝ R] [NormedAddCommGroup S] [NormedSpace ℝ S]
    [AddCommGroup TM] [Module ℝ TM] [TopologicalSpace TM] [NormedAddCommGroup U]
    [NormedSpace ℝ U] (W : (TM × A × C) →L[ℝ] (U × R × S)) (L : T →L[ℝ] TM) (δ : T →L[ℝ] ℝ) :
    (T × A × C) →L[ℝ] (U × EuclideanSpace ℝ (Fin 1)) × R × S :=
  let Q := L.prodMap (ContinuousLinearMap.id ℝ (A × C))
  (((ContinuousLinearMap.fst ℝ U (R × S)).comp (W.comp Q)).prod
    (tcoordL.comp (δ.comp (ContinuousLinearMap.fst ℝ T (A × C))))).prod
      ((ContinuousLinearMap.snd ℝ U (R × S)).comp (W.comp Q))

theorem makeFrame_apply {T TM A C R S U : Type*} [AddCommGroup T] [Module ℝ T]
    [TopologicalSpace T] [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup C]
    [NormedSpace ℝ C] [NormedAddCommGroup R] [NormedSpace ℝ R] [NormedAddCommGroup S]
    [NormedSpace ℝ S] [AddCommGroup TM] [Module ℝ TM] [TopologicalSpace TM]
    [NormedAddCommGroup U] [NormedSpace ℝ U] (W : (TM × A × C) →L[ℝ] (U × R × S))
    (L : T →L[ℝ] TM) (δ : T →L[ℝ] ℝ) (ζ : T) (w : A) (c : C) :
    makeFrame W L δ (ζ, w, c) =
      (((W (L ζ, w, c)).1, tcoordL (δ ζ)), (W (L ζ, w, c)).2) := rfl

theorem bijOn_makeFrame {T TM A C R S U : Type*} [AddCommGroup T] [Module ℝ T]
    [TopologicalSpace T] [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup C]
    [NormedSpace ℝ C] [NormedAddCommGroup R] [NormedSpace ℝ R] [NormedAddCommGroup S]
    [NormedSpace ℝ S] [AddCommGroup TM] [Module ℝ TM] [TopologicalSpace TM]
    [NormedAddCommGroup U] [NormedSpace ℝ U] {W : (TM × A × C) →L[ℝ] (U × R × S)}
    {L : T →L[ℝ] TM} {δ : T →L[ℝ] ℝ} (h : Bijective fun ζ => (L ζ, δ ζ)) (Q : A → A)
    (hW : BijOn W {p | Q p.2.1 = p.2.1} univ) :
    BijOn (makeFrame W L δ) {p | Q p.2.1 = p.2.1} univ := by
  refine ⟨fun _ _ => mem_univ _, fun p hp p' hp' e => ?_, fun y _ => ?_⟩
  · obtain ⟨ζ, w, c⟩ := p
    obtain ⟨ζ', w', c'⟩ := p'
    rw [makeFrame_apply, makeFrame_apply] at e
    obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
    obtain ⟨e₃, e₄⟩ := Prod.ext_iff.1 e₁
    have e₅ : W (L ζ, w, c) = W (L ζ', w', c') := Prod.ext e₃ e₂
    have e₆ := hW.injOn (x₁ := (L ζ, w, c)) hp (x₂ := (L ζ', w', c')) hp' e₅
    obtain ⟨e₇, e₈⟩ := Prod.ext_iff.1 e₆
    have e₉ : ζ = ζ' := h.injective (Prod.ext e₇ (tcoordL_bijective.injective e₄))
    exact Prod.ext e₉ e₈
  · obtain ⟨p, hp, e⟩ := hW.surjOn (mem_univ (y.1.1, y.2))
    obtain ⟨δ₀, hδ⟩ := tcoordL_bijective.surjective y.1.2
    obtain ⟨ζ, hζ⟩ := h.surjective (p.1, δ₀)
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 hζ
    refine ⟨(ζ, p.2.1, p.2.2), hp, ?_⟩
    change L ζ = p.1 at h₁
    change δ ζ = δ₀ at h₂
    rw [makeFrame_apply, h₁, h₂, show (p.1, p.2.1, p.2.2) = p from rfl, e, hδ]

theorem bijOn_comp_prodMap {T TM A C Y : Type*} [AddCommGroup T] [Module ℝ T]
    [TopologicalSpace T] [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup C]
    [NormedSpace ℝ C] [AddCommGroup TM] [Module ℝ TM] [TopologicalSpace TM]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {W : (TM × A × C) →L[ℝ] Y} {L : T →L[ℝ] TM}
    (h : Bijective L) (Q : A → A) (hW : BijOn W {p | Q p.2.1 = p.2.1} univ) :
    BijOn (W.comp (L.prodMap (ContinuousLinearMap.id ℝ (A × C)))) {p | Q p.2.1 = p.2.1}
      univ := by
  refine ⟨fun _ _ => mem_univ _, fun p hp p' hp' e => ?_, fun y _ => ?_⟩
  · have e' := hW.injOn (x₁ := (L p.1, p.2)) hp (x₂ := (L p'.1, p'.2)) hp' e
    obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e'
    exact Prod.ext (h.injective e₁) e₂
  · obtain ⟨p, hp, e⟩ := hW.surjOn (mem_univ y)
    obtain ⟨ζ, hζ⟩ := h.surjective p.1
    refine ⟨(ζ, p.2), hp, ?_⟩
    change W (L ζ, p.2) = y
    rw [hζ]
    exact e

end Data

section Interval

def dtau (τ : unitInterval) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
  mfderiv (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : unitInterval → ℝ) τ

def unitTau (τ : unitInterval) : EuclideanSpace ℝ (Fin 1) :=
  (1 : TangentSpace (𝓡∂ 1) τ)

theorem dtau_unitTau (τ : unitInterval) : dtau τ (unitTau τ) = 1 :=
  mfderiv_subtypeVal_Icc_one τ

theorem dtau_bijective (τ : unitInterval) : Bijective (dtau τ) := by
  have hs : Surjective (dtau τ) := fun r => ⟨r • unitTau τ, by
    rw [map_smul, dtau_unitTau, smul_eq_mul, mul_one]⟩
  refine ⟨?_, hs⟩
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (dtau τ).toLinearMap) (by rw [finrank_euclideanSpace_fin, finrank_self])).2 hs

theorem mfderivWithin_projIcc_eq (τ : unitInterval) :
    mfderivWithin 𝓘(ℝ) (𝓡∂ 1) (projIcc (0 : ℝ) 1 zero_le_one) (Icc (0 : ℝ) 1) (τ : ℝ)
      (show ℝ from 1) = unitTau τ := by
  change _ = (1 : TangentSpace (𝓡∂ 1) τ)
  change _ = oneTangentSpaceIcc τ
  rw [oneTangentSpaceIcc_def]
  rfl

end Interval

section Val

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

omit [IsManifold I ∞ M] in
theorem mfderiv_opens_val (U : Opens M) (y : U) :
    mfderiv I I (Subtype.val : U → M) y = ContinuousLinearMap.id ℝ E := by
  refine HasMFDerivAt.mfderiv ⟨continuous_subtype_val.continuousAt,
    (hasFDerivWithinAt_id _ _).congr_of_eventuallyEq ?_ ?_⟩
  · filter_upwards [extChartAt_target_mem_nhdsWithin (I := I) y] with z hz
    exact (extChartAt I y).right_inv hz
  · exact (extChartAt I y).right_inv (mem_extChartAt_target (I := I) y)

omit [IsManifold I ∞ M] in
theorem bijective_mfderiv_val (U : Opens M) (y : U) :
    Bijective (show E →L[ℝ] E from mfderiv I I (Subtype.val : U → M) y) := by
  classical
  have h₁ : ContMDiffAt I I ∞ (liftTo U y (id : M → M)) y.1 :=
    contMDiffAt_liftTo U y contMDiffAt_id y.2
  have hv : ContMDiffAt I I ∞ (Subtype.val : U → M) y := contMDiff_subtype_val.contMDiffAt
  have h₂ : liftTo U y (id : M → M) ∘ (Subtype.val : U → M) = id := funext fun z => by
    change (if h : (z : M) ∈ U then (⟨z, h⟩ : U) else y) = z
    rw [dite_eq_left z.2]
  have h₃ := mfderiv_comp (I := I) (I' := I) (I'' := I) y
    (show MDifferentiableAt I I (liftTo U y (id : M → M)) y.1 from
      h₁.mdifferentiableAt (by simp)) (hv.mdifferentiableAt (by simp))
  rw [h₂, mfderiv_id] at h₃
  have hi : Injective (show E →L[ℝ] E from mfderiv I I (Subtype.val : U → M) y) := by
    intro a b e
    have ha := DFunLike.congr_fun h₃ a
    have hb := DFunLike.congr_fun h₃ b
    exact ha.trans ((congrArg (mfderiv I I (liftTo U y (id : M → M)) y.1) e).trans hb.symm)
  refine ⟨hi, fun v => ?_⟩
  have h₄ : (Subtype.val : U → M) ∘ liftTo U y (id : M → M) =ᶠ[𝓝 y.1] id := by
    filter_upwards [U.isOpen.mem_nhds y.2] with z hz
    change ((if h : z ∈ U then (⟨z, h⟩ : U) else y : U) : M) = z
    split_ifs with h
    · rfl
    · exact absurd hz h
  have h₅ : liftTo U y (id : M → M) y.1 = y := by
    change (if h : y.1 ∈ U then (⟨y.1, h⟩ : U) else y) = y
    rw [dite_eq_left y.2]
  have h₆ := mfderiv_comp (I := I) (I' := I) (I'' := I) y.1
    (show MDifferentiableAt I I (Subtype.val : U → M) (liftTo U y (id : M → M) y.1) by
      rw [h₅]
      exact hv.mdifferentiableAt (by simp)) (h₁.mdifferentiableAt (by simp))
  rw [h₄.mfderiv_eq, mfderiv_id] at h₆
  have h₇ := DFunLike.congr_fun h₆ v
  refine ⟨mfderiv I I (liftTo U y (id : M → M)) y.1 v, ?_⟩
  have h₈ : ∀ z : U, z = y → ∀ w : E, (show E from mfderiv I I (Subtype.val : U → M) z w) =
      mfderiv I I (Subtype.val : U → M) y w := fun z hz w => by subst hz; rfl
  exact (h₈ _ h₅ _).symm.trans h₇.symm

end Val

section Value

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']

theorem continuous_tangent_value {f : M → E'} (hf : ContMDiff I 𝓘(ℝ, E') ∞ f) :
    Continuous fun z : TangentBundle I M =>
      (show E' from mfderiv I 𝓘(ℝ, E') f z.proj z.2) :=
  (continuous_snd.comp (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, E')).continuous).comp
    (hf.continuous_tangentMap (by simp))

end Value

section Pieces

variable {X : Type v} [TopologicalSpace X] {k q m t : ℕ} {r : ℕ} {a : ℕ}
  {V : CompactManifold.{u} (manifoldModel (k + 1))} {η : ProjectionBundle V}
  (F : StableFraming (manifoldModel (k + 1)) η t) (T : SurgeryTube V q m)
  (Φ : closedBall (0 : EuclideanSpace ℝ (Fin q)) 1 →
    (((EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin (m + 1))) × (Fin η.amb → ℝ) ×
      (Fin t → ℝ)) →L[ℝ]
      ((Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) × (Fin η.rank → ℝ) × (Fin t → ℝ)))

def cylinderFrame (p : V × unitInterval) :
    (((Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) × (Fin η.amb → ℝ) × (Fin t → ℝ)) →L[ℝ]
      ((Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) × (Fin η.rank → ℝ) × (Fin t → ℝ) :=
  makeFrame (show ((Fin (k + 1) → ℝ) × (Fin η.amb → ℝ) × (Fin t → ℝ)) →L[ℝ]
      (Fin (k + 1) → ℝ) × (Fin η.rank → ℝ) × (Fin t → ℝ) from F.toFun p.1)
    (ContinuousLinearMap.fst ℝ (Fin (k + 1) → ℝ) (EuclideanSpace ℝ (Fin 1)))
    ((dtau p.2).comp (ContinuousLinearMap.snd ℝ (Fin (k + 1) → ℝ) (EuclideanSpace ℝ (Fin 1))))

def coreDerivative (s : HandleSphere q) :
    EuclideanSpace ℝ (Fin (q - 1)) →L[ℝ] EuclideanSpace ℝ (Fin q) :=
  mfderiv (𝓡 (q - 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin q))
    ((↑) : HandleSphere q → EuclideanSpace ℝ (Fin q)) s

def tubeDerivative (p : HandleSphere q × EuclideanSpace ℝ (Fin (m + 1))) :
    (EuclideanSpace ℝ (Fin (q - 1)) × EuclideanSpace ℝ (Fin (m + 1))) →L[ℝ]
      (Fin (k + 1) → ℝ) :=
  mfderiv (tubeModel q m) (manifoldModel (k + 1)) T.toFun p

def shellTurn (s : HandleSphere q) (τ : unitInterval) :
    ((EuclideanSpace ℝ (Fin (q - 1)) × EuclideanSpace ℝ (Fin (m + 1))) ×
        EuclideanSpace ℝ (Fin 1)) →L[ℝ]
      EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin (m + 1)) :=
  let A := EuclideanSpace ℝ (Fin (q - 1))
  let B := EuclideanSpace ℝ (Fin (m + 1))
  let C := EuclideanSpace ℝ (Fin 1)
  let pairPart : ((A × B) × C) →L[ℝ] A × B := ContinuousLinearMap.fst ℝ (A × B) C
  let timePart : ((A × B) × C) →L[ℝ] C := ContinuousLinearMap.snd ℝ (A × B) C
  ContinuousLinearMap.prod
    ((coreDerivative s).comp ((ContinuousLinearMap.fst ℝ A B).comp pairPart) -
      ((dtau τ).comp timePart).smulRight (s : EuclideanSpace ℝ (Fin q)))
    ((ContinuousLinearMap.snd ℝ A B).comp pairPart)

def tubeRadius (p : (HandleSphere q × EuclideanSpace ℝ (Fin (m + 1))) × unitInterval) : ℝ :=
  modelRadius (clampBack p.2) p.1.2

def tubeFrame (p : (HandleSphere q × EuclideanSpace ℝ (Fin (m + 1))) × unitInterval) :
    (((EuclideanSpace ℝ (Fin (q - 1)) × EuclideanSpace ℝ (Fin (m + 1))) ×
        EuclideanSpace ℝ (Fin 1)) × (Fin η.amb → ℝ) × (Fin t → ℝ)) →L[ℝ]
      ((Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) × (Fin η.rank → ℝ) × (Fin t → ℝ) :=
  if tubeRadius p ≤ 1 then
    (Φ (ballRetract (tubeRadius p • (p.1.1 : EuclideanSpace ℝ (Fin q))))).comp
      ((shellTurn p.1.1 p.2).prodMap (ContinuousLinearMap.id ℝ _))
  else
    let w := min (tubeRadius p - 1) 1 • p.1.2
    makeFrame (show ((Fin (k + 1) → ℝ) × (Fin η.amb → ℝ) × (Fin t → ℝ)) →L[ℝ]
        (Fin (k + 1) → ℝ) × (Fin η.rank → ℝ) × (Fin t → ℝ) from F.toFun (T.toFun (p.1.1, w)))
      ((tubeDerivative T (p.1.1, w)).comp (ContinuousLinearMap.fst ℝ _ _))
      ((dtau p.2).comp (ContinuousLinearMap.snd ℝ _ _))

def ballFrame (p : EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin (m + 1))) :
    (((EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin (m + 1))) × (Fin η.amb → ℝ) ×
        (Fin t → ℝ))) →L[ℝ]
      ((Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) × (Fin η.rank → ℝ) × (Fin t → ℝ) :=
  (Φ (ballRetract p.1)).comp ((handleTwist p.1 p.2).prodMap (ContinuousLinearMap.id ℝ _))

theorem continuous_dtau_snd {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] {f : M → unitInterval}
    (hf : ContMDiff I (𝓡∂ 1) ∞ f) : Continuous fun z : TangentBundle I M =>
      dtau (f z.proj) (show EuclideanSpace ℝ (Fin 1) from
        mfderiv I (𝓡∂ 1) f z.proj z.2) := by
  have h : ContMDiff I 𝓘(ℝ) ∞ fun x => (f x : ℝ) := contMDiff_subtypeVal_Icc.comp hf
  refine (continuous_tangent_value h).congr fun z => ?_
  have hc := mfderiv_comp (I := I) (I' := 𝓡∂ 1) (I'' := 𝓘(ℝ)) z.proj
    (g := (Subtype.val : unitInterval → ℝ)) (f := f)
    ((contMDiff_subtypeVal_Icc (n := ∞)).contMDiffAt.mdifferentiableAt (by simp))
    (hf.contMDiffAt.mdifferentiableAt (by simp))
  change mfderiv I 𝓘(ℝ) (Subtype.val ∘ f) z.proj z.2 = _
  rw [hc]
  rfl

theorem continuous_cylinderFrame : Continuous fun z :
    TangentBundle (cobordismModel (k + 1)) (V × unitInterval) × (Fin η.amb → ℝ) × (Fin t → ℝ) =>
    cylinderFrame F z.1.proj (show (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from z.1.2,
      z.2.1, z.2.2) := by
  have h₁ : Continuous fun z : TangentBundle (cobordismModel (k + 1)) (V × unitInterval) =>
      tangentMap (cobordismModel (k + 1)) (manifoldModel (k + 1)) Prod.fst z :=
    (contMDiff_fst (n := ∞)).continuous_tangentMap (by simp)
  have h₂ : Continuous fun z : TangentBundle (cobordismModel (k + 1)) (V × unitInterval) =>
      dtau z.proj.2 (show EuclideanSpace ℝ (Fin 1) from
        mfderiv (cobordismModel (k + 1)) (𝓡∂ 1) Prod.snd z.proj z.2) :=
    continuous_dtau_snd contMDiff_snd
  have h₃ : Continuous fun z : TangentBundle (cobordismModel (k + 1)) (V × unitInterval) ×
      (Fin η.amb → ℝ) × (Fin t → ℝ) =>
      F.toFun z.1.proj.1 ((tangentMap (cobordismModel (k + 1)) (manifoldModel (k + 1))
        Prod.fst z.1).2, z.2.1, z.2.2) := by
    exact F.continuous.comp ((h₁.comp continuous_fst).prodMk continuous_snd)
  have e₁ : ∀ z : TangentBundle (cobordismModel (k + 1)) (V × unitInterval),
      (tangentMap (cobordismModel (k + 1)) (manifoldModel (k + 1)) Prod.fst z).2 =
        (show (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from z.2).1 := fun z => by
    change mfderiv (cobordismModel (k + 1)) (manifoldModel (k + 1)) Prod.fst z.proj z.2 = _
    rw [mfderiv_fst]
    rfl
  have e₂ : ∀ z : TangentBundle (cobordismModel (k + 1)) (V × unitInterval),
      (show EuclideanSpace ℝ (Fin 1) from
        mfderiv (cobordismModel (k + 1)) (𝓡∂ 1) Prod.snd z.proj z.2) =
        (show (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from z.2).2 := fun z => by
    rw [mfderiv_snd]
    rfl
  have h₄ : Continuous fun z : TangentBundle (cobordismModel (k + 1)) (V × unitInterval) ×
      (Fin η.amb → ℝ) × (Fin t → ℝ) => tcoordL (dtau z.1.proj.2
        (show (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from z.1.2).2) :=
    tcoordL.continuous.comp ((h₂.congr fun z => by rw [e₂]).comp continuous_fst)
  have h₅ := h₃.congr (g := fun z : TangentBundle (cobordismModel (k + 1)) (V × unitInterval) ×
      (Fin η.amb → ℝ) × (Fin t → ℝ) => F.toFun z.1.proj.1
        ((show (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from z.1.2).1, z.2.1, z.2.2))
    fun z => by rw [e₁]
  exact ((h₅.fst.prodMk h₄).prodMk h₅.snd)

theorem bijective_shellTurn (h : q + m = k + 1) (s : HandleSphere q) (τ : unitInterval) :
    Bijective (shellTurn (m := m) s τ) := by
  cases q with
  | zero => exact isEmptyElim s
  | succ p =>
    have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (p + 1))) = p + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    have hinj : Injective (coreDerivative s) := injective_mvfderiv_subtypeVal_sphere (n := p) s
    have horth : ∀ u, ⟪(s : EuclideanSpace ℝ (Fin (p + 1))), coreDerivative s u⟫ = 0 := fun u => by
      have h₁ : coreDerivative s u ∈ (ℝ ∙ (s : EuclideanSpace ℝ (Fin (p + 1))))ᗮ := by
        have h₀ := range_mvfderiv_subtypeVal (n := p) s
        rw [← h₀]
        exact ⟨u, rfl⟩
      exact Submodule.mem_orthogonal_singleton_iff_inner_right.1 h₁
    have hi : Injective (shellTurn (m := m) s τ) := by
      refine (injective_iff_map_eq_zero _).2 fun z hz => ?_
      obtain ⟨⟨u, e⟩, a⟩ := z
      obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 hz
      change coreDerivative s u - dtau τ a • (s : EuclideanSpace ℝ (Fin (p + 1))) = 0 at h₁
      change e = 0 at h₂
      have h₃ := congrArg (fun w => ⟪(s : EuclideanSpace ℝ (Fin (p + 1))), w⟫) h₁
      rw [inner_sub_right, horth, real_inner_smul_right, real_inner_self_eq_norm_sq,
        norm_coe_handleSphere, one_pow, mul_one, zero_sub, inner_zero_right, neg_eq_zero] at h₃
      have ha : a = 0 := (dtau_bijective τ).injective (h₃.trans (map_zero _).symm)
      rw [h₃, zero_smul, sub_zero] at h₁
      have hu : u = 0 := hinj (h₁.trans (map_zero _).symm)
      rw [hu, h₂, ha]
      rfl
    refine ⟨hi, ?_⟩
    have hd : finrank ℝ ((EuclideanSpace ℝ (Fin (p + 1 - 1)) × EuclideanSpace ℝ (Fin (m + 1))) ×
        EuclideanSpace ℝ (Fin 1)) =
        finrank ℝ (EuclideanSpace ℝ (Fin (p + 1)) × EuclideanSpace ℝ (Fin (m + 1))) := by
      simp only [finrank_prod, finrank_euclideanSpace_fin]
      omega
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (shellTurn (m := m) s τ).toLinearMap) hd).1 hi

theorem bijective_tubeDerivative (p : HandleSphere q × EuclideanSpace ℝ (Fin (m + 1))) :
    Bijective (tubeDerivative T p) :=
  ((T.isSmoothOpenEmbedding.isLocalDiffeomorph p).mfderivToContinuousLinearEquiv
    (show (∞ : WithTop ℕ∞) ≠ 0 by simp)).bijective

theorem continuous_tubeFrame (hΦc : Continuous Φ)
    (hΦd : ∀ (z : HandleSphere q) (v : EuclideanSpace ℝ (Fin (q - 1))) (b : ℝ)
      (e : EuclideanSpace ℝ (Fin (m + 1))) (w : Fin η.amb → ℝ) (c : Fin t → ℝ),
      Φ (sphereToBall z) ((coreDerivative z v + b • z.1, e), w, c) =
        (((F.toFun (T.toFun (z, 0)) (tubeDerivative T (z, 0) (v, e), w, c)).1, tcoordL (-b)),
          (F.toFun (T.toFun (z, 0)) (tubeDerivative T (z, 0) (v, e), w, c)).2)) :
    Continuous fun z : TangentBundle ((tubeModel q m).prod (𝓡∂ 1))
        ((HandleSphere q × EuclideanSpace ℝ (Fin (m + 1))) × unitInterval) ×
        (Fin η.amb → ℝ) × (Fin t → ℝ) =>
      tubeFrame F T Φ z.1.proj (show (EuclideanSpace ℝ (Fin (q - 1)) ×
        EuclideanSpace ℝ (Fin (m + 1))) × EuclideanSpace ℝ (Fin 1) from z.1.2, z.2.1, z.2.2) := by
  set D := (HandleSphere q × EuclideanSpace ℝ (Fin (m + 1))) × unitInterval with hD
  set J := (tubeModel q m).prod (𝓡∂ 1) with hJ
  have hbase : Continuous fun z : TangentBundle J D × (Fin η.amb → ℝ) × (Fin t → ℝ) =>
      z.1.proj :=
    (FiberBundle.continuous_proj _ (TangentSpace J)).comp continuous_fst
  have hs : Continuous fun z : TangentBundle J D × (Fin η.amb → ℝ) × (Fin t → ℝ) =>
      z.1.proj.1.1 := continuous_fst.comp (continuous_fst.comp hbase)
  have hv : Continuous fun z : TangentBundle J D × (Fin η.amb → ℝ) × (Fin t → ℝ) =>
      z.1.proj.1.2 := continuous_snd.comp (continuous_fst.comp hbase)
  have hr : Continuous fun z : TangentBundle J D × (Fin η.amb → ℝ) × (Fin t → ℝ) =>
      tubeRadius z.1.proj := by
    refine Real.continuous_sqrt.comp (((continuous_clampBack.comp
      (continuous_snd.comp hbase)).pow 2).add (hv.norm.pow 2))
  have hfst : ContMDiff J (tubeModel q m) ∞ (Prod.fst : D → _) := contMDiff_fst
  have hsph : ContMDiff J (𝓡 (q - 1)) ∞ (fun p : D => p.1.1) := contMDiff_fst.comp hfst
  have hnor : ContMDiff J (𝓡 (m + 1)) ∞ (fun p : D => p.1.2) := contMDiff_snd.comp hfst
  have hsnd : ContMDiff J (𝓡∂ 1) ∞ (Prod.snd : D → unitInterval) := contMDiff_snd
  have hsplit : ∀ z : TangentBundle J D,
      (show EuclideanSpace ℝ (Fin (q - 1)) from
          mfderiv J (𝓡 (q - 1)) (fun p : D => p.1.1) z.proj z.2) =
        (show (EuclideanSpace ℝ (Fin (q - 1)) × EuclideanSpace ℝ (Fin (m + 1))) ×
          EuclideanSpace ℝ (Fin 1) from z.2).1.1 ∧
      (show EuclideanSpace ℝ (Fin (m + 1)) from
          mfderiv J (𝓡 (m + 1)) (fun p : D => p.1.2) z.proj z.2) =
        (show (EuclideanSpace ℝ (Fin (q - 1)) × EuclideanSpace ℝ (Fin (m + 1))) ×
          EuclideanSpace ℝ (Fin 1) from z.2).1.2 ∧
      (show EuclideanSpace ℝ (Fin 1) from mfderiv J (𝓡∂ 1) (Prod.snd : D → _) z.proj z.2) =
        (show (EuclideanSpace ℝ (Fin (q - 1)) × EuclideanSpace ℝ (Fin (m + 1))) ×
          EuclideanSpace ℝ (Fin 1) from z.2).2 := by
    intro z
    have hf : MDifferentiableAt J (tubeModel q m) (Prod.fst : D → _) z.proj :=
      mdifferentiableAt_fst
    have h₁ := mfderiv_comp (I := J) (I' := tubeModel q m) (I'' := 𝓡 (q - 1)) z.proj
      (g := (Prod.fst : HandleSphere q × EuclideanSpace ℝ (Fin (m + 1)) → HandleSphere q))
      (f := (Prod.fst : D → HandleSphere q × EuclideanSpace ℝ (Fin (m + 1))))
      mdifferentiableAt_fst hf
    have h₂ := mfderiv_comp (I := J) (I' := tubeModel q m) (I'' := 𝓡 (m + 1)) z.proj
      (g := (Prod.snd : HandleSphere q × EuclideanSpace ℝ (Fin (m + 1)) →
        EuclideanSpace ℝ (Fin (m + 1))))
      (f := (Prod.fst : D → HandleSphere q × EuclideanSpace ℝ (Fin (m + 1))))
      mdifferentiableAt_snd hf
    refine ⟨?_, ?_, ?_⟩
    · change mfderiv J (𝓡 (q - 1)) (Prod.fst ∘ (Prod.fst : D → _)) z.proj z.2 = _
      rw [h₁, mfderiv_fst, mfderiv_fst]
      rfl
    · change mfderiv J (𝓡 (m + 1)) (Prod.snd ∘ (Prod.fst : D → _)) z.proj z.2 = _
      rw [h₂, mfderiv_snd, mfderiv_fst]
      rfl
    · rw [mfderiv_snd]
      rfl
  have hu : Continuous fun z : TangentBundle J D =>
      (⟨z.proj.1.1, (show (EuclideanSpace ℝ (Fin (q - 1)) × EuclideanSpace ℝ (Fin (m + 1))) ×
        EuclideanSpace ℝ (Fin 1) from z.2).1.1⟩ : TangentBundle (𝓡 (q - 1)) (HandleSphere q)) := by
    refine (hsph.continuous_tangentMap (by simp)).congr fun z => ?_
    exact congrArg (TotalSpace.mk z.proj.1.1) (hsplit z).1
  have he : Continuous fun z : TangentBundle J D =>
      (show (EuclideanSpace ℝ (Fin (q - 1)) × EuclideanSpace ℝ (Fin (m + 1))) ×
        EuclideanSpace ℝ (Fin 1) from z.2).1.2 := by
    have h := continuous_tangent_value (I := J) (M := D)
      (f := fun p : D => p.1.2) hnor
    refine h.congr fun z => ?_
    exact (hsplit z).2.1
  have ha : Continuous fun z : TangentBundle J D => dtau z.proj.2
      (show (EuclideanSpace ℝ (Fin (q - 1)) × EuclideanSpace ℝ (Fin (m + 1))) ×
        EuclideanSpace ℝ (Fin 1) from z.2).2 := by
    refine (continuous_dtau_snd hsnd).congr fun z => ?_
    exact congrArg (dtau z.proj.2) (hsplit z).2.2
  have hcore : Continuous fun z : TangentBundle J D => coreDerivative z.proj.1.1
      (show (EuclideanSpace ℝ (Fin (q - 1)) × EuclideanSpace ℝ (Fin (m + 1))) ×
        EuclideanSpace ℝ (Fin 1) from z.2).1.1 := by
    have h := (continuous_tangent_value (I := 𝓡 (q - 1)) (M := HandleSphere q)
      (f := ((↑) : HandleSphere q → EuclideanSpace ℝ (Fin q)))
      (contMDiff_coe_handleSphere q)).comp hu
    exact h
  have h₁ : Continuous fun z : TangentBundle J D × (Fin η.amb → ℝ) × (Fin t → ℝ) =>
      (Φ (ballRetract (tubeRadius z.1.proj • (z.1.proj.1.1 : EuclideanSpace ℝ (Fin q)))))
        ((coreDerivative z.1.proj.1.1 (show (EuclideanSpace ℝ (Fin (q - 1)) ×
            EuclideanSpace ℝ (Fin (m + 1))) × EuclideanSpace ℝ (Fin 1) from z.1.2).1.1 -
          dtau z.1.proj.2 (show (EuclideanSpace ℝ (Fin (q - 1)) ×
            EuclideanSpace ℝ (Fin (m + 1))) × EuclideanSpace ℝ (Fin 1) from z.1.2).2 •
              (z.1.proj.1.1 : EuclideanSpace ℝ (Fin q)),
          (show (EuclideanSpace ℝ (Fin (q - 1)) × EuclideanSpace ℝ (Fin (m + 1))) ×
            EuclideanSpace ℝ (Fin 1) from z.1.2).1.2), z.2.1, z.2.2) := by
    refine ((hΦc.comp (continuous_ballRetract.comp
      (hr.smul (continuous_subtype_val.comp hs)))).clm_apply
      ((((hcore.comp continuous_fst).sub ((ha.comp continuous_fst).smul
        (continuous_subtype_val.comp hs))).prodMk (he.comp continuous_fst)).prodMk
          continuous_snd))
  have hw : Continuous fun z : TangentBundle J D × (Fin η.amb → ℝ) × (Fin t → ℝ) =>
      min (tubeRadius z.1.proj - 1) 1 • z.1.proj.1.2 :=
    ((hr.sub continuous_const).min continuous_const).smul hv
  have hpt : Continuous fun z : TangentBundle J D × (Fin η.amb → ℝ) × (Fin t → ℝ) =>
      tangentMap (tubeModel q m) (manifoldModel (k + 1)) T.toFun
        ((equivTangentBundleProd (𝓡 (q - 1)) (HandleSphere q) (𝓡 (m + 1))
          (EuclideanSpace ℝ (Fin (m + 1)))).symm
          (⟨z.1.proj.1.1, (show (EuclideanSpace ℝ (Fin (q - 1)) ×
              EuclideanSpace ℝ (Fin (m + 1))) × EuclideanSpace ℝ (Fin 1) from z.1.2).1.1⟩,
            (tangentBundleModelSpaceHomeomorph (𝓡 (m + 1))).symm
              (min (tubeRadius z.1.proj - 1) 1 • z.1.proj.1.2,
                (show (EuclideanSpace ℝ (Fin (q - 1)) × EuclideanSpace ℝ (Fin (m + 1))) ×
                  EuclideanSpace ℝ (Fin 1) from z.1.2).1.2))) := by
    refine (T.isSmoothOpenEmbedding.isLocalDiffeomorph.contMDiff.continuous_tangentMap
      (by simp)).comp ?_
    refine (contMDiff_equivTangentBundleProd_symm (n := ∞)).continuous.comp ?_
    refine (hu.comp continuous_fst).prodMk ?_
    exact (tangentBundleModelSpaceHomeomorph (𝓡 (m + 1))).symm.continuous.comp
      (hw.prodMk (he.comp continuous_fst))
  have h₂ : Continuous fun z : TangentBundle J D × (Fin η.amb → ℝ) × (Fin t → ℝ) =>
      F.toFun (T.toFun (z.1.proj.1.1, min (tubeRadius z.1.proj - 1) 1 • z.1.proj.1.2))
        (tubeDerivative T (z.1.proj.1.1, min (tubeRadius z.1.proj - 1) 1 • z.1.proj.1.2)
          ((show (EuclideanSpace ℝ (Fin (q - 1)) × EuclideanSpace ℝ (Fin (m + 1))) ×
              EuclideanSpace ℝ (Fin 1) from z.1.2).1.1,
            (show (EuclideanSpace ℝ (Fin (q - 1)) × EuclideanSpace ℝ (Fin (m + 1))) ×
              EuclideanSpace ℝ (Fin 1) from z.1.2).1.2), z.2.1, z.2.2) :=
    F.continuous.comp (hpt.prodMk continuous_snd)
  have h₃ : Continuous fun z : TangentBundle J D × (Fin η.amb → ℝ) × (Fin t → ℝ) =>
      tcoordL (dtau z.1.proj.2 (show (EuclideanSpace ℝ (Fin (q - 1)) ×
        EuclideanSpace ℝ (Fin (m + 1))) × EuclideanSpace ℝ (Fin 1) from z.1.2).2) :=
    tcoordL.continuous.comp (ha.comp continuous_fst)
  have h₄ := (h₂.fst.prodMk h₃).prodMk h₂.snd
  have h₅ := continuous_if_le hr continuous_const h₁.continuousOn h₄.continuousOn (fun z hz => by
    set s := z.1.proj.1.1 with hs'
    have h0 : min (tubeRadius z.1.proj - 1) 1 • z.1.proj.1.2 = 0 := by
      rw [hz, sub_self, min_eq_left zero_le_one, zero_smul]
    have hball : ballRetract (tubeRadius z.1.proj • (s : EuclideanSpace ℝ (Fin q))) =
        sphereToBall s := by
      rw [hz, one_smul]
      exact Subtype.ext (ballRetract_of_norm_le (norm_coe_handleSphere s).le)
    have h₅ := hΦd s (show (EuclideanSpace ℝ (Fin (q - 1)) × EuclideanSpace ℝ (Fin (m + 1))) ×
        EuclideanSpace ℝ (Fin 1) from z.1.2).1.1
      (-dtau z.1.proj.2 (show (EuclideanSpace ℝ (Fin (q - 1)) × EuclideanSpace ℝ (Fin (m + 1))) ×
        EuclideanSpace ℝ (Fin 1) from z.1.2).2)
      (show (EuclideanSpace ℝ (Fin (q - 1)) × EuclideanSpace ℝ (Fin (m + 1))) ×
        EuclideanSpace ℝ (Fin 1) from z.1.2).1.2 z.2.1 z.2.2
    rw [neg_neg, neg_smul, ← sub_eq_add_neg] at h₅
    rw [hball, h0]
    exact h₅)
  refine h₅.congr fun z => ?_
  unfold tubeFrame
  split_ifs
  · rfl
  · rfl

theorem continuous_ballFrame (hΦc : Continuous Φ) {E H : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {Y : Type*}
    [TopologicalSpace Y] [ChartedSpace H Y] [IsManifold I ∞ Y]
    {ρ : Y → EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin (m + 1))}
    (hρ : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin (m + 1))) ∞ ρ)
    (hn : ∀ y, ‖(ρ y).2‖ ≤ 1) :
    Continuous fun z : TangentBundle I Y × (Fin η.amb → ℝ) × (Fin t → ℝ) =>
      ballFrame Φ (ρ z.1.proj)
        ((show EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin (m + 1)) from
          mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin (m + 1))) ρ
            z.1.proj z.1.2), z.2.1, z.2.2) := by
  have hbase : Continuous fun z : TangentBundle I Y × (Fin η.amb → ℝ) × (Fin t → ℝ) =>
      ρ z.1.proj :=
    hρ.continuous.comp ((FiberBundle.continuous_proj _ (TangentSpace I)).comp continuous_fst)
  have htw : Continuous fun z : TangentBundle I Y × (Fin η.amb → ℝ) × (Fin t → ℝ) =>
      handleTwist (ρ z.1.proj).1 (ρ z.1.proj).2 :=
    continuousOn_handleTwist.comp_continuous hbase fun z => hn _
  exact (hΦc.comp (continuous_ballRetract.comp (continuous_fst.comp hbase))).clm_apply
    ((htw.clm_apply ((continuous_tangent_value hρ).comp continuous_fst)).prodMk continuous_snd)

theorem injective_mfderiv_rim (e : openUnitBall q × handleCollar (m + 1)) :
    Injective (show (EuclideanSpace ℝ (Fin q) × (EuclideanSpace ℝ (Fin (m + 1 - 1)) ×
        EuclideanSpace ℝ (Fin 1))) →L[ℝ]
      EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin (m + 1)) from
      mfderiv ((𝓡 q).prod ((𝓡 (m + 1 - 1)).prod (𝓡∂ 1)))
        𝓘(ℝ, EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin (m + 1)))
        (fun e : openUnitBall q × handleCollar (m + 1) => (e.1.1, rimPoint e.2)) e) := by
  classical
  set I := (𝓡 q).prod ((𝓡 (m + 1 - 1)).prod (𝓡∂ 1)) with hI
  set ρ : openUnitBall q × handleCollar (m + 1) →
    EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin (m + 1)) := fun e => (e.1.1, rimPoint e.2)
    with hρ
  have hρs : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin (m + 1))) ∞ ρ :=
    (contMDiff_subtype_val.comp contMDiff_fst).prodMk_space
      (contMDiff_rimPoint.comp contMDiff_snd)
  have hz0 : rimPoint e.2 ≠ 0 :=
    norm_ne_zero_iff.1 (by linarith [half_lt_norm_rimPoint e.2] : (0 : ℝ) < _).ne'
  set s₀ := e.2.1.1 with hs₀
  set K : EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin (m + 1)) →
    openUnitBall q × HandleSphere (m + 1) × ℝ := fun p =>
      (liftTo (openUnitBall q) e.1 Prod.fst p, normalizeTo s₀ p.2, 1 - ‖p.2‖) with hK
  set f : openUnitBall q × handleCollar (m + 1) → openUnitBall q × HandleSphere (m + 1) × ℝ :=
    fun y => (y.1, y.2.1.1, (y.2.1.2 : ℝ)) with hf
  set J := (𝓡 q).prod ((𝓡 (m + 1 - 1)).prod 𝓘(ℝ)) with hJ
  have hKf : K ∘ ρ = f := by
    funext y
    have h₁ : ‖rimPoint y.2‖ = 1 - (y.2.1.2 : ℝ) := norm_rimPoint y.2
    have hpos : 0 < 1 - (y.2.1.2 : ℝ) := by
      have : (y.2.1.2 : ℝ) < 1 / 2 := y.2.2
      linarith
    refine Prod.ext ?_ (Prod.ext (normalizeTo_smul s₀ y.2.1.1 hpos) ?_)
    · change (if h : y.1.1 ∈ openUnitBall q then (⟨y.1.1, h⟩ : openUnitBall q) else e.1) = y.1
      rw [dite_eq_left y.1.2]
    · change 1 - ‖rimPoint y.2‖ = _
      rw [h₁, sub_sub_cancel]
  have hKs : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin (m + 1))) J ∞ K
      (ρ e) := by
    have h₁ : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin (m + 1)))
        (𝓡 q) ∞ (liftTo (openUnitBall q) e.1 Prod.fst) (ρ e) :=
      contMDiffAt_liftTo _ _ contDiff_fst.contMDiff.contMDiffAt e.1.2
    have h₂ : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin (m + 1)))
        (𝓡 (m + 1 - 1)) ∞ (fun p => normalizeTo s₀ p.2) (ρ e) :=
      (contMDiffAt_normalizeTo s₀ hz0).comp (ρ e) contDiff_snd.contMDiff.contMDiffAt
    have h₃ : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin (m + 1)))
        𝓘(ℝ) ∞ (fun p => 1 - ‖p.2‖) (ρ e) :=
      (contDiffAt_const.sub (contDiffAt_snd.norm ℝ hz0)).contMDiffAt
    exact h₁.prodMk (h₂.prodMk h₃)
  have hval : ContMDiff ((𝓡 (m + 1 - 1)).prod (𝓡∂ 1)) ((𝓡 (m + 1 - 1)).prod (𝓡∂ 1)) ∞
      (Subtype.val : handleCollar (m + 1) → _) := contMDiff_subtype_val
  have hA : ContMDiff I ((𝓡 (m + 1 - 1)).prod (𝓡∂ 1)) ∞
      (fun y : openUnitBall q × handleCollar (m + 1) => y.2.1) := hval.comp contMDiff_snd
  have hB : ContMDiff I (𝓡 (m + 1 - 1)) ∞
      (fun y : openUnitBall q × handleCollar (m + 1) => y.2.1.1) := contMDiff_fst.comp hA
  have hC : ContMDiff I (𝓡∂ 1) ∞
      (fun y : openUnitBall q × handleCollar (m + 1) => y.2.1.2) := contMDiff_snd.comp hA
  have hD : ContMDiff I 𝓘(ℝ) ∞
      (fun y : openUnitBall q × handleCollar (m + 1) => (y.2.1.2 : ℝ)) :=
    contMDiff_subtypeVal_Icc.comp hC
  have hfs : ContMDiff I J ∞ f := contMDiff_fst.prodMk (hB.prodMk hD)
  have hfi : Injective (show (EuclideanSpace ℝ (Fin q) × (EuclideanSpace ℝ (Fin (m + 1 - 1)) ×
        EuclideanSpace ℝ (Fin 1))) →L[ℝ]
      EuclideanSpace ℝ (Fin q) × (EuclideanSpace ℝ (Fin (m + 1 - 1)) × ℝ) from
      mfderiv I J f e) := by
    set d : (EuclideanSpace ℝ (Fin (m + 1 - 1)) × EuclideanSpace ℝ (Fin 1)) →L[ℝ]
        EuclideanSpace ℝ (Fin (m + 1 - 1)) × EuclideanSpace ℝ (Fin 1) :=
      mfderiv ((𝓡 (m + 1 - 1)).prod (𝓡∂ 1)) ((𝓡 (m + 1 - 1)).prod (𝓡∂ 1))
        (Subtype.val : handleCollar (m + 1) → _) e.2 with hd
    have hdi : Injective d := (bijective_mfderiv_val (handleCollar (m + 1)) e.2).injective
    have key : ∀ ζ : EuclideanSpace ℝ (Fin q) × (EuclideanSpace ℝ (Fin (m + 1 - 1)) ×
        EuclideanSpace ℝ (Fin 1)),
        (show EuclideanSpace ℝ (Fin q) × (EuclideanSpace ℝ (Fin (m + 1 - 1)) × ℝ) from
          mfderiv I J f e ζ) = (ζ.1, (d ζ.2).1, dtau e.2.1.2 (d ζ.2).2) := by
      intro ζ
      have h₁ := mfderiv_prodMk (I := I) (I' := 𝓡 q) (I'' := (𝓡 (m + 1 - 1)).prod 𝓘(ℝ))
        (f := (Prod.fst : openUnitBall q × handleCollar (m + 1) → _))
        (g := fun y => (y.2.1.1, (y.2.1.2 : ℝ))) (x := e) mdifferentiableAt_fst
        ((hB.prodMk hD).contMDiffAt.mdifferentiableAt (by simp))
      have h₂ := mfderiv_prodMk (I := I) (I' := 𝓡 (m + 1 - 1)) (I'' := 𝓘(ℝ))
        (f := fun y : openUnitBall q × handleCollar (m + 1) => y.2.1.1)
        (g := fun y => (y.2.1.2 : ℝ)) (x := e) (hB.contMDiffAt.mdifferentiableAt (by simp))
        (hD.contMDiffAt.mdifferentiableAt (by simp))
      have h₃ := mfderiv_comp (I := I) (I' := (𝓡 (m + 1 - 1)).prod (𝓡∂ 1))
        (I'' := 𝓡 (m + 1 - 1)) e (g := Prod.fst)
        (f := fun y : openUnitBall q × handleCollar (m + 1) => y.2.1) mdifferentiableAt_fst
        (hA.contMDiffAt.mdifferentiableAt (by simp))
      have h₄ := mfderiv_comp (I := I) (I' := (𝓡 (m + 1 - 1)).prod (𝓡∂ 1)) (I'' := 𝓡∂ 1) e
        (g := Prod.snd) (f := fun y : openUnitBall q × handleCollar (m + 1) => y.2.1)
        mdifferentiableAt_snd (hA.contMDiffAt.mdifferentiableAt (by simp))
      have h₅ := mfderiv_comp (I := I) (I' := 𝓡∂ 1) (I'' := 𝓘(ℝ)) e
        (g := (Subtype.val : unitInterval → ℝ))
        (f := fun y : openUnitBall q × handleCollar (m + 1) => y.2.1.2)
        ((contMDiff_subtypeVal_Icc (n := ∞)).contMDiffAt.mdifferentiableAt (by simp))
        (hC.contMDiffAt.mdifferentiableAt (by simp))
      have h₆ := mfderiv_comp (I := I) (I' := (𝓡 (m + 1 - 1)).prod (𝓡∂ 1))
        (I'' := (𝓡 (m + 1 - 1)).prod (𝓡∂ 1)) e
        (g := (Subtype.val : handleCollar (m + 1) → _))
        (f := (Prod.snd : openUnitBall q × handleCollar (m + 1) → _))
        (hval.contMDiffAt.mdifferentiableAt (by simp)) mdifferentiableAt_snd
      change mfderiv I J (fun y => (y.1, (y.2.1.1, (y.2.1.2 : ℝ)))) e ζ = _
      rw [h₁]
      refine Prod.ext ?_ ?_
      · change mfderiv I (𝓡 q) Prod.fst e ζ = ζ.1
        rw [mfderiv_fst]
        rfl
      · change mfderiv I ((𝓡 (m + 1 - 1)).prod 𝓘(ℝ)) (fun y => (y.2.1.1, (y.2.1.2 : ℝ))) e ζ = _
        rw [h₂]
        have hA' : (show EuclideanSpace ℝ (Fin (m + 1 - 1)) × EuclideanSpace ℝ (Fin 1) from
            mfderiv I ((𝓡 (m + 1 - 1)).prod (𝓡∂ 1))
              (fun y : openUnitBall q × handleCollar (m + 1) => y.2.1) e ζ) = d ζ.2 := by
          change mfderiv I ((𝓡 (m + 1 - 1)).prod (𝓡∂ 1))
            ((Subtype.val : handleCollar (m + 1) → _) ∘ Prod.snd) e ζ = _
          rw [h₆, mfderiv_snd]
          rfl
        refine Prod.ext ?_ ?_
        · change mfderiv I (𝓡 (m + 1 - 1)) (fun y => y.2.1.1) e ζ = (d ζ.2).1
          rw [← hA']
          change mfderiv I (𝓡 (m + 1 - 1))
            (Prod.fst ∘ fun y : openUnitBall q × handleCollar (m + 1) => y.2.1) e ζ = _
          rw [h₃, mfderiv_fst]
          rfl
        · change mfderiv I 𝓘(ℝ) (fun y => (y.2.1.2 : ℝ)) e ζ = dtau e.2.1.2 (d ζ.2).2
          rw [← hA']
          change mfderiv I 𝓘(ℝ) ((Subtype.val : unitInterval → ℝ) ∘
            fun y : openUnitBall q × handleCollar (m + 1) => y.2.1.2) e ζ = _
          rw [h₅]
          change dtau e.2.1.2 (mfderiv I (𝓡∂ 1) (Prod.snd ∘
            fun y : openUnitBall q × handleCollar (m + 1) => y.2.1) e ζ) = _
          rw [h₄, mfderiv_snd]
          rfl
    refine (injective_iff_map_eq_zero _).2 fun ζ hζ => ?_
    have h := (key ζ).symm.trans hζ
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
    obtain ⟨h₃, h₄⟩ := Prod.ext_iff.1 h₂
    have h₅ : (d ζ.2).2 = 0 := (dtau_bijective e.2.1.2).injective (h₄.trans (map_zero _).symm)
    have h₆ : d ζ.2 = 0 := Prod.ext h₃ h₅
    exact Prod.ext h₁ (hdi (h₆.trans (map_zero d).symm))
  have hchain := mfderiv_comp (I := I)
    (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin (m + 1)))) (I'' := J) e
    (g := K) (f := ρ) (hKs.mdifferentiableAt (by simp))
    (hρs.contMDiffAt.mdifferentiableAt (by simp))
  rw [hKf] at hchain
  intro a b hab
  refine hfi ?_
  have ha := DFunLike.congr_fun hchain a
  have hb := DFunLike.congr_fun hchain b
  exact ha.trans ((congrArg (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin q) ×
    EuclideanSpace ℝ (Fin (m + 1))) J K (ρ e)) hab).trans hb.symm)

theorem cylinderFrame_eq_tubeFrame (w : (HandleSphere q × EuclideanSpace ℝ (Fin (m + 1))) ×
      unitInterval) (hw : 2 ≤ tubeRadius w)
    (ζ : (EuclideanSpace ℝ (Fin (q - 1)) × EuclideanSpace ℝ (Fin (m + 1))) ×
      EuclideanSpace ℝ (Fin 1)) (wa : Fin η.amb → ℝ) (c : Fin t → ℝ) :
    cylinderFrame F (T.toFun w.1, w.2) ((tubeDerivative T w.1 ζ.1, ζ.2), wa, c) =
      tubeFrame F T Φ w (ζ, wa, c) := by
  have h₁ : ¬tubeRadius w ≤ 1 := by linarith
  have h₂ : min (tubeRadius w - 1) 1 • w.1.2 = w.1.2 := by
    rw [min_eq_right (by linarith), one_smul]
  rw [tubeFrame, ite_eq_right h₁]
  change _ = makeFrame (show ((Fin (k + 1) → ℝ) × (Fin η.amb → ℝ) × (Fin t → ℝ)) →L[ℝ]
      (Fin (k + 1) → ℝ) × (Fin η.rank → ℝ) × (Fin t → ℝ) from
        F.toFun (T.toFun (w.1.1, min (tubeRadius w - 1) 1 • w.1.2)))
    ((tubeDerivative T (w.1.1, min (tubeRadius w - 1) 1 • w.1.2)).comp
      (ContinuousLinearMap.fst ℝ _ _))
    ((dtau w.2).comp (ContinuousLinearMap.snd ℝ _ _)) (ζ, wa, c)
  rw [h₂]
  rfl

theorem tubeFrame_eq_ballFrame {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace H Y] [IsManifold I ∞ Y]
    {ρ : Y → EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin (m + 1))}
    (hρ : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin (m + 1))) ∞ ρ)
    (hz : ∀ y, ‖(ρ y).2‖ ≤ 1) (s₀ : HandleSphere q) {τ : Y → unitInterval}
    (hτs : ContMDiff I (𝓡∂ 1) ∞ τ)
    (hτ : ∀ y, (τ y : ℝ) = 1 - ‖(ρ y).1‖ * sigmaHeight (ρ y).2 /
      (2 * (1 + ‖(ρ y).1‖ * sigmaHeight (ρ y).2)))
    {y : Y} (hx : 1 / 2 ≤ ‖(ρ y).1‖) (hx1 : ‖(ρ y).1‖ < 1) :
    let κ : Y → (HandleSphere q × EuclideanSpace ℝ (Fin (m + 1))) × unitInterval := fun y' =>
      ((normalizeTo s₀ (ρ y').1, ‖(ρ y').1‖ • sigmaFlat (ρ y').2), τ y')
    ContMDiffAt I ((tubeModel q m).prod (𝓡∂ 1)) ∞ κ y ∧ tubeRadius (κ y) = ‖(ρ y).1‖ ∧
      ∀ (ζ : E) (wa : Fin η.amb → ℝ) (c : Fin t → ℝ),
        tubeFrame F T Φ (κ y)
          ((show (EuclideanSpace ℝ (Fin (q - 1)) × EuclideanSpace ℝ (Fin (m + 1))) ×
              EuclideanSpace ℝ (Fin 1) from
            mfderiv I ((tubeModel q m).prod (𝓡∂ 1)) κ y ζ), wa, c) =
        ballFrame Φ (ρ y) ((show EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin (m + 1)) from
          mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin (m + 1))) ρ y ζ),
            wa, c) := by
  intro κ
  have hr0 : (0 : ℝ) < ‖(ρ y).1‖ := by linarith
  have hx0 : (ρ y).1 ≠ 0 := norm_ne_zero_iff.1 hr0.ne'
  have hσ : 0 ≤ sigmaHeight (ρ y).2 := by
    refine div_nonneg ?_ (one_add_norm_sq_pos _).le
    nlinarith [norm_nonneg (ρ y).2, hz y]
  have hσ1 : sigmaHeight (ρ y).2 ≤ 1 := by
    rw [sigmaHeight, div_le_one (one_add_norm_sq_pos _)]
    nlinarith [sq_nonneg ‖(ρ y).2‖]
  set v₀ := ‖(ρ y).1‖ * sigmaHeight (ρ y).2 with hv₀
  have hv0 : 0 ≤ v₀ := mul_nonneg hr0.le hσ
  have hv1 : v₀ < 1 := lt_of_le_of_lt (mul_le_of_le_one_right hr0.le hσ1) hx1
  set N : EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin q) :=
    fun p => ‖p.1‖⁻¹ • p.1 with hN
  set G : EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin (m + 1)) →
    EuclideanSpace ℝ (Fin (m + 1)) := fun p => ‖p.1‖ • sigmaFlat p.2 with hG
  have hnorm : HasFDerivAt (fun p : EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin (m + 1)) =>
      ‖p.1‖) ((innerSL ℝ (‖(ρ y).1‖⁻¹ • (ρ y).1)).comp (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin q))
        (EuclideanSpace ℝ (Fin (m + 1)))))
      (ρ y) := by
    have h₁ : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin q) => ‖x‖)
        (innerSL ℝ (‖(ρ y).1‖⁻¹ • (ρ y).1)) (ρ y).1 := by
      have h₂ := ((hasStrictFDerivAt_norm_sq (ρ y).1).hasFDerivAt).sqrt
        (pow_ne_zero 2 hr0.ne')
      have e : (fun x : EuclideanSpace ℝ (Fin q) => √(‖x‖ ^ 2)) = fun x => ‖x‖ :=
        funext fun x => Real.sqrt_sq (norm_nonneg x)
      rw [e] at h₂
      refine h₂.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
      rw [Real.sqrt_sq hr0.le]
      simp only [smul_apply, innerSL_apply_apply, nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul,
        real_inner_smul_left]
      field_simp
    exact h₁.comp (ρ y) hasFDerivAt_fst
  have hinv : HasFDerivAt (fun p : EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin (m + 1)) =>
      ‖p.1‖⁻¹) ((-(‖(ρ y).1‖ ^ 2)⁻¹) • (innerSL ℝ (‖(ρ y).1‖⁻¹ • (ρ y).1)).comp
        (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin q))
        (EuclideanSpace ℝ (Fin (m + 1))))) (ρ y) :=
    (hasDerivAt_inv hr0.ne').comp_hasFDerivAt (ρ y) hnorm
  have hNd : HasFDerivAt N (‖(ρ y).1‖⁻¹ • ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin q))
        (EuclideanSpace ℝ (Fin (m + 1))) +
      ((-(‖(ρ y).1‖ ^ 2)⁻¹) • (innerSL ℝ (‖(ρ y).1‖⁻¹ • (ρ y).1)).comp
        (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin q))
        (EuclideanSpace ℝ (Fin (m + 1))))).smulRight (ρ y).1) (ρ y) :=
    hinv.smul hasFDerivAt_fst
  have hflat := (hasFDerivAt_sigmaFlat (ρ y).2).comp (ρ y)
    (hasFDerivAt_snd (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin q))
      (F := EuclideanSpace ℝ (Fin (m + 1))) (p := ρ y))
  have hGd : HasFDerivAt G (‖(ρ y).1‖ • (dSigmaFlat (ρ y).2).comp
        (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin q))
        (EuclideanSpace ℝ (Fin (m + 1)))) +
      ((innerSL ℝ (‖(ρ y).1‖⁻¹ • (ρ y).1)).comp (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin q))
        (EuclideanSpace ℝ (Fin (m + 1))))).smulRight
        (sigmaFlat (ρ y).2)) (ρ y) := hnorm.smul hflat
  have hheight := (hasFDerivAt_sigmaHeight (ρ y).2).comp (ρ y)
    (hasFDerivAt_snd (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin q))
      (F := EuclideanSpace ℝ (Fin (m + 1))) (p := ρ y))
  have hv := hnorm.mul hheight
  set c₁ : ℝ → ℝ := fun v => 1 - v / (2 * (1 + v)) with hc₁
  have hcd : HasDerivAt c₁ (slope v₀) v₀ := by
    have hne : (2 : ℝ) * (1 + v₀) ≠ 0 := by positivity
    have h₁ := ((hasDerivAt_id v₀).div (((hasDerivAt_id v₀).const_add 1).const_mul 2)
      hne).const_sub 1
    refine h₁.congr_deriv ?_
    have h2 : (1 : ℝ) + v₀ ≠ 0 := by positivity
    simp only [slope, id_eq]
    field_simp
    ring
  have htime := hcd.comp_hasFDerivAt (ρ y) (show HasFDerivAt
    (fun p : EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin (m + 1)) =>
      ‖p.1‖ * sigmaHeight p.2) _ (ρ y) from hv)
  have hρd : MDifferentiableAt I
      𝓘(ℝ, EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin (m + 1))) ρ y :=
    hρ.contMDiffAt.mdifferentiableAt (by simp)
  have hnear : ∀ᶠ y' in 𝓝 y, (ρ y').1 ≠ 0 :=
    (hρ.continuous.fst.continuousAt).eventually (isOpen_ne.mem_nhds hx0)
  have hκ₁ : ContMDiffAt I (𝓡 (q - 1)) ∞ (fun y' => normalizeTo s₀ (ρ y').1) y :=
    (contMDiffAt_normalizeTo s₀ hx0).comp y
      (contDiff_fst.contMDiff.comp hρ).contMDiffAt
  have hGs : ContDiffAt ℝ ∞ G (ρ y) := by
    refine (contDiffAt_fst.norm ℝ hx0).smul ?_
    have h₁ : ContDiff ℝ ∞ (sigmaFlat : EuclideanSpace ℝ (Fin (m + 1)) → _) := by
      refine (contDiff_const.div (contDiff_const.add (contDiff_norm_sq ℝ)) fun z => ?_).smul
        contDiff_id
      exact (one_add_norm_sq_pos z).ne'
    exact h₁.contDiffAt.comp (ρ y) contDiffAt_snd
  have hκ₂ : ContMDiffAt I (𝓡 (m + 1)) ∞ (fun y' => G (ρ y')) y :=
    hGs.contMDiffAt.comp y hρ.contMDiffAt
  have hκ₁₂ : ContMDiffAt I (tubeModel q m) ∞
      (fun y' => (normalizeTo s₀ (ρ y').1, G (ρ y'))) y := hκ₁.prodMk hκ₂
  have hκs : ContMDiffAt I ((tubeModel q m).prod (𝓡∂ 1)) ∞ κ y := hκ₁₂.prodMk hτs.contMDiffAt
  have hflatn : ‖sigmaFlat (ρ y).2‖ ^ 2 = 1 - sigmaHeight (ρ y).2 ^ 2 := by
    have h₁ := (one_add_norm_sq_pos (ρ y).2).ne'
    rw [sigmaFlat, norm_smul, Real.norm_of_nonneg (div_nonneg zero_le_two
      (one_add_norm_sq_pos _).le), sigmaHeight, mul_pow]
    field_simp
    ring
  have hclamp : clampBack (τ y) = v₀ := by
    have e : τ y = collarTime v₀ hv0 := Subtype.ext (hτ y)
    rw [e]
    exact clampBack_collarTime v₀ hv0 (by linarith)
  have hrad : tubeRadius (κ y) = ‖(ρ y).1‖ := by
    change √(clampBack (τ y) ^ 2 + ‖‖(ρ y).1‖ • sigmaFlat (ρ y).2‖ ^ 2) = _
    rw [hclamp, norm_smul, norm_norm, hv₀]
    simp only [mul_pow]
    rw [hflatn,
      show ‖(ρ y).1‖ ^ 2 * sigmaHeight (ρ y).2 ^ 2 +
        ‖(ρ y).1‖ ^ 2 * (1 - sigmaHeight (ρ y).2 ^ 2) = ‖(ρ y).1‖ ^ 2 by ring,
      Real.sqrt_sq hr0.le]
  refine ⟨hκs, hrad, fun ζ wa c => ?_⟩
  set dρ : EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin (m + 1)) :=
    mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin (m + 1))) ρ y ζ with hdρ
  have hd := mfderiv_prodMk (I := I) (I' := tubeModel q m) (I'' := 𝓡∂ 1)
    (f := fun y' => (normalizeTo s₀ (ρ y').1, G (ρ y'))) (g := τ) (x := y)
    (hκ₁₂.mdifferentiableAt (by simp)) (hτs.contMDiffAt.mdifferentiableAt (by simp))
  have hd' := mfderiv_prodMk (I := I) (I' := 𝓡 (q - 1)) (I'' := 𝓡 (m + 1))
    (f := fun y' => normalizeTo s₀ (ρ y').1) (g := fun y' => G (ρ y')) (x := y)
    (hκ₁.mdifferentiableAt (by simp)) (hκ₂.mdifferentiableAt (by simp))
  set u : EuclideanSpace ℝ (Fin (q - 1)) :=
    mfderiv I (𝓡 (q - 1)) (fun y' => normalizeTo s₀ (ρ y').1) y ζ with hu
  set e' : EuclideanSpace ℝ (Fin (m + 1)) := mfderiv I (𝓡 (m + 1)) (fun y' => G (ρ y')) y ζ
    with he'
  set a : EuclideanSpace ℝ (Fin 1) := mfderiv I (𝓡∂ 1) τ y ζ with ha
  have hz₀ : (show (EuclideanSpace ℝ (Fin (q - 1)) × EuclideanSpace ℝ (Fin (m + 1))) ×
      EuclideanSpace ℝ (Fin 1) from mfderiv I ((tubeModel q m).prod (𝓡∂ 1)) κ y ζ) =
      ((u, e'), a) := by
    change mfderiv I ((tubeModel q m).prod (𝓡∂ 1))
      (fun y' => ((normalizeTo s₀ (ρ y').1, G (ρ y')), τ y')) y ζ = _
    rw [hd]
    refine Prod.ext ?_ rfl
    change mfderiv I (tubeModel q m) (fun y' => (normalizeTo s₀ (ρ y').1, G (ρ y'))) y ζ = _
    rw [hd']
    rfl
  have hvec : ∀ {F' : Type} [NormedAddCommGroup F'] [NormedSpace ℝ F']
      (f : EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin (m + 1)) → F') (f' : _ →L[ℝ] F'),
      HasFDerivAt f f' (ρ y) →
        (show F' from mfderiv I 𝓘(ℝ, F') (fun y' => f (ρ y')) y ζ) = f' dρ := by
    intro F' _ _ f f' hf
    have h := (hf.hasMFDerivAt.comp y hρd.hasMFDerivAt).mfderiv
    change mfderiv I 𝓘(ℝ, F') (f ∘ ρ) y ζ = _
    rw [h]
    rfl
  have he : e' = (‖(ρ y).1‖ • (dSigmaFlat (ρ y).2).comp (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin q))
        (EuclideanSpace ℝ (Fin (m + 1)))) +
      ((innerSL ℝ (‖(ρ y).1‖⁻¹ • (ρ y).1)).comp (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin q))
        (EuclideanSpace ℝ (Fin (m + 1))))).smulRight
        (sigmaFlat (ρ y).2)) dρ := hvec G _ hGd
  have hs : (normalizeTo s₀ (ρ y).1 : EuclideanSpace ℝ (Fin q)) =
      ‖(ρ y).1‖⁻¹ • (ρ y).1 := by
    have h := norm_smul_normalizeTo s₀ (ρ y).1
    conv_rhs => arg 2; rw [← h]
    rw [inv_smul_smul₀ hr0.ne']
  have hcu : coreDerivative (normalizeTo s₀ (ρ y).1) u =
      (‖(ρ y).1‖⁻¹ • ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin q))
        (EuclideanSpace ℝ (Fin (m + 1))) +
        ((-(‖(ρ y).1‖ ^ 2)⁻¹) • (innerSL ℝ (‖(ρ y).1‖⁻¹ • (ρ y).1)).comp
          (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin q))
        (EuclideanSpace ℝ (Fin (m + 1))))).smulRight (ρ y).1) dρ := by
    have h₁ := mfderiv_comp (I := I) (I' := 𝓡 (q - 1)) (I'' := 𝓘(ℝ, EuclideanSpace ℝ (Fin q))) y
      (g := ((↑) : HandleSphere q → EuclideanSpace ℝ (Fin q)))
      (f := fun y' => normalizeTo s₀ (ρ y').1)
      ((contMDiff_coe_handleSphere q).contMDiffAt.mdifferentiableAt (by simp))
      (hκ₁.mdifferentiableAt (by simp))
    have h₂ : (((↑) : HandleSphere q → EuclideanSpace ℝ (Fin q)) ∘
        fun y' => normalizeTo s₀ (ρ y').1) =ᶠ[𝓝 y] fun y' => N (ρ y') := by
      filter_upwards [hnear] with y' hy'
      have h := norm_smul_normalizeTo s₀ (ρ y').1
      change _ = ‖(ρ y').1‖⁻¹ • (ρ y').1
      conv_rhs => arg 2; rw [← h]
      rw [inv_smul_smul₀ (norm_ne_zero_iff.2 hy')]
      rfl
    refine Eq.trans ?_ (hvec N _ hNd)
    exact (DFunLike.congr_fun h₁ ζ).symm.trans (DFunLike.congr_fun h₂.mfderiv_eq ζ)
  have hta : dtau (τ y) a = (slope v₀ • (‖(ρ y).1‖ •
        (dSigmaHeight (ρ y).2).comp (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin q))
        (EuclideanSpace ℝ (Fin (m + 1)))) +
      sigmaHeight (ρ y).2 • (innerSL ℝ (‖(ρ y).1‖⁻¹ • (ρ y).1)).comp
        (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin q))
        (EuclideanSpace ℝ (Fin (m + 1)))))) dρ := by
    have h₁ := mfderiv_comp (I := I) (I' := 𝓡∂ 1) (I'' := 𝓘(ℝ)) y
      (g := (Subtype.val : unitInterval → ℝ)) (f := τ)
      ((contMDiff_subtypeVal_Icc (n := ∞)).contMDiffAt.mdifferentiableAt (by simp))
      (hτs.contMDiffAt.mdifferentiableAt (by simp))
    have h₂ : (Subtype.val : unitInterval → ℝ) ∘ τ =
        fun y' => c₁ (‖(ρ y').1‖ * sigmaHeight (ρ y').2) := funext hτ
    refine Eq.trans ?_ (hvec (fun p => c₁ (‖p.1‖ * sigmaHeight p.2)) _ htime)
    rw [← h₂, h₁]
    rfl
  have hball : ballRetract (tubeRadius (κ y) • (normalizeTo s₀ (ρ y).1 :
      EuclideanSpace ℝ (Fin q))) = ballRetract (ρ y).1 := by
    rw [hrad, norm_smul_normalizeTo]
  have hturn : shellTurn (normalizeTo s₀ (ρ y).1) (τ y) ((u, e'), a) =
      handleTwist (ρ y).1 (ρ y).2 dρ := by
    rw [handleTwist, ite_eq_left hx]
    refine Prod.ext ?_ ?_
    · change coreDerivative (normalizeTo s₀ (ρ y).1) u -
        dtau (τ y) a • (normalizeTo s₀ (ρ y).1 : EuclideanSpace ℝ (Fin q)) = _
      rw [hcu, hta, hs]
      change _ = ‖(ρ y).1‖⁻¹ • (dρ.1 - ⟪‖(ρ y).1‖⁻¹ • (ρ y).1, dρ.1⟫ •
          (‖(ρ y).1‖⁻¹ • (ρ y).1)) - slope v₀ •
        ((sigmaHeight (ρ y).2 • ⟪‖(ρ y).1‖⁻¹ • (ρ y).1, dρ.1⟫ +
          ‖(ρ y).1‖ • dSigmaHeight (ρ y).2 dρ.2) • (‖(ρ y).1‖⁻¹ • (ρ y).1))
      simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', innerSL_apply_apply, smul_eq_mul, real_inner_smul_left]
      match_scalars
      all_goals field_simp
      all_goals ring
    · change e' = ⟪‖(ρ y).1‖⁻¹ • (ρ y).1, dρ.1⟫ • sigmaFlat (ρ y).2 +
        ‖(ρ y).1‖ • dSigmaFlat (ρ y).2 dρ.2
      rw [he]
      simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', innerSL_apply_apply]
      exact add_comm _ _
  rw [hz₀, tubeFrame, ite_eq_left (show tubeRadius (κ y) ≤ 1 by rw [hrad]; exact hx1.le)]
  change Φ (ballRetract (tubeRadius (κ y) • (normalizeTo s₀ (ρ y).1 : EuclideanSpace ℝ (Fin q))))
      (shellTurn (normalizeTo s₀ (ρ y).1) (τ y) ((u, e'), a), wa, c) = _
  rw [hball, hturn]
  rfl

end Pieces

section Normals

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  [IsManifold J ∞ N]

theorem continuous_add_tangent {Y : Type*} [TopologicalSpace Y] {p : Y → N} {w w' : Y → E}
    (h : Continuous fun y => (⟨p y, w y⟩ : TangentBundle J N))
    (h' : Continuous fun y => (⟨p y, w' y⟩ : TangentBundle J N)) :
    Continuous fun y => (⟨p y, w y + w' y⟩ : TangentBundle J N) := by
  refine continuous_iff_continuousAt.2 fun y₀ => ?_
  have h₀ := h.continuousAt (x := y₀)
  have h₁ := h'.continuousAt (x := y₀)
  rw [FiberBundle.continuousAt_totalSpace] at h₀ h₁ ⊢
  refine ⟨h₀.1, ?_⟩
  set t := trivializationAt E (TangentSpace J) (p y₀) with ht
  have hmem : ∀ᶠ y in 𝓝 y₀, p y ∈ t.baseSet :=
    h₀.1.preimage_mem_nhds (t.open_baseSet.mem_nhds
      (FiberBundle.mem_baseSet_trivializationAt' (p y₀)))
  refine (h₀.2.add h₁.2).congr ?_
  filter_upwards [hmem] with y hy
  exact ((t.linear ℝ hy).map_add (w y) (w' y)).symm

omit [IsManifold J ∞ N] in
theorem mem_inwardCone_of_interval {g : unitInterval → N} {t₀ : unitInterval}
    (hg : ContMDiffAt (𝓡∂ 1) J ∞ g t₀) {σ : ℝ}
    (hσ : ∀ᶠ h : ℝ in 𝓝[>] 0, (t₀ : ℝ) + h * σ ∈ Icc (0 : ℝ) 1) :
    (show E from mfderiv (𝓡∂ 1) J g t₀
      (show EuclideanSpace ℝ (Fin 1) from σ • unitTau t₀)) ∈
        posTangentConeAt (range J) (extChartAt J (g t₀) (g t₀)) := by
  have ht : (t₀ : ℝ) ∈ Icc (0 : ℝ) 1 := t₀.2
  have hp : projIcc (0 : ℝ) 1 zero_le_one (t₀ : ℝ) = t₀ := projIcc_val zero_le_one t₀
  have hpr : ContMDiffWithinAt 𝓘(ℝ) (𝓡∂ 1) ∞ (projIcc (0 : ℝ) 1 zero_le_one) (Icc (0 : ℝ) 1)
      (t₀ : ℝ) := contMDiffOn_projIcc _ ht
  have heat : ContMDiffAt (𝓡∂ 1) J ∞ g (projIcc (0 : ℝ) 1 zero_le_one (t₀ : ℝ)) := by
    rw [hp]
    exact hg
  have h := mem_inwardCone_of_curve (J := J) (σ := σ) hσ
    (heat.comp_contMDiffWithinAt (t₀ : ℝ) hpr)
  have hu : UniqueMDiffWithinAt 𝓘(ℝ) (Icc (0 : ℝ) 1) (t₀ : ℝ) :=
    (uniqueDiffOn_Icc zero_lt_one _ ht).uniqueMDiffWithinAt
  have h₁ := mfderiv_comp_mfderivWithin (I := 𝓘(ℝ)) (I' := 𝓡∂ 1) (I'' := J) (t₀ : ℝ) (g := g)
    (f := projIcc (0 : ℝ) 1 zero_le_one)
    (heat.mdifferentiableAt (by simp)) (hpr.mdifferentiableWithinAt (by simp)) hu
  have h₃ : (show EuclideanSpace ℝ (Fin 1) from mfderivWithin 𝓘(ℝ) (𝓡∂ 1)
      (projIcc (0 : ℝ) 1 zero_le_one) (Icc (0 : ℝ) 1) (t₀ : ℝ) (show ℝ from σ)) =
        σ • unitTau t₀ := by
    have h₄ := mfderivWithin_projIcc_eq t₀
    rw [← h₄]
    have h₅ := (show ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) from mfderivWithin 𝓘(ℝ) (𝓡∂ 1)
      (projIcc (0 : ℝ) 1 zero_le_one) (Icc (0 : ℝ) 1) (t₀ : ℝ)).map_smul σ (1 : ℝ)
    rw [smul_eq_mul, mul_one] at h₅
    exact h₅
  have e : ∀ z : unitInterval, z = t₀ → ∀ w : EuclideanSpace ℝ (Fin 1),
      (show E from mfderiv (𝓡∂ 1) J g z w) = mfderiv (𝓡∂ 1) J g t₀ w := fun z hz w => by
    subst hz
    rfl
  have h₄ : (show E from mfderivWithin 𝓘(ℝ) J (g ∘ projIcc (0 : ℝ) 1 zero_le_one)
      (Icc (0 : ℝ) 1) (t₀ : ℝ) (show ℝ from σ)) =
        mfderiv (𝓡∂ 1) J g t₀ (show EuclideanSpace ℝ (Fin 1) from σ • unitTau t₀) := by
    refine (DFunLike.congr_fun h₁ (show ℝ from σ)).trans ?_
    refine (congrArg (mfderiv (𝓡∂ 1) J g (projIcc (0 : ℝ) 1 zero_le_one (t₀ : ℝ))) h₃).trans ?_
    exact e _ hp _
  rw [h₄] at h
  have h₅ : (g ∘ projIcc (0 : ℝ) 1 zero_le_one) (t₀ : ℝ) = g t₀ := congrArg g hp
  rw [h₅] at h
  exact h

theorem exists_boundaryRestriction {X : Type v} [TopologicalSpace X] {ξ : ProjectionBundle X}
    {k t : ℕ} {M : CompactManifold.{u} (manifoldModel (k + 1))}
    {W : CompactManifold.{u} (cobordismModel (k + 1))} {φ : C(M, X)} {ψ : C(W, X)}
    (G : StableFraming (cobordismModel (k + 1)) (ξ.pullback ψ) t) (f : M → W)
    (hfs : ContMDiff (manifoldModel (k + 1)) (cobordismModel (k + 1)) ∞ f)
    (hfψ : ∀ x, ψ (f x) = φ x)
    (ν : (x : M) → TangentSpace (cobordismModel (k + 1)) (f x))
    (hνc : Continuous fun x => (⟨f x, ν x⟩ : TangentBundle (cobordismModel (k + 1)) W))
    (hνr : ∀ x, ν x ∉ range (mfderiv (manifoldModel (k + 1)) (cobordismModel (k + 1)) f x))
    (hinj : ∀ x, Injective (mfderiv (manifoldModel (k + 1)) (cobordismModel (k + 1)) f x)) :
    ∃ F : StableFraming (manifoldModel (k + 1)) (ξ.pullback φ) (t + 1),
      IsBoundaryRestriction G f ν F := by
  let D : (x : M) → (Fin (k + 1) → ℝ) →L[ℝ] (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) :=
    fun x => mfderiv (manifoldModel (k + 1)) (cobordismModel (k + 1)) f x
  let n : M → (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) := fun x => ν x
  let Q : (x : M) → ((Fin (k + 1) → ℝ) × (Fin ξ.amb → ℝ) × (Fin (t + 1) → ℝ)) →L[ℝ]
      ((Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) × (Fin ξ.amb → ℝ) × (Fin t → ℝ) := fun x =>
    ((D x).comp (ContinuousLinearMap.fst ℝ _ _) + ContinuousLinearMap.smulRight
        ((ContinuousLinearMap.proj (Fin.last t)).comp
          ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))) (n x)).prod
      (((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)).prod
        ((ContinuousLinearMap.pi fun i : Fin t => ContinuousLinearMap.proj i.castSucc).comp
          ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))))
  let R : (((Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) × (Fin ξ.rank → ℝ) × (Fin t → ℝ)) →L[ℝ]
      (Fin (k + 1) → ℝ) × (Fin ξ.rank → ℝ) × (Fin (t + 1) → ℝ) :=
    ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ _)).prod
      (((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)).prod
        (ContinuousLinearMap.pi (Fin.lastCases
          ((EuclideanSpace.proj (0 : Fin 1)).comp
            ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ _)))
          fun j => (ContinuousLinearMap.proj j).comp
            ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)))))
  have hR : ∀ y, R y = (y.1.1, y.2.1, Fin.snoc (α := fun _ => ℝ) y.2.2 (y.1.2 0)) := fun y => by
    refine Prod.ext rfl (Prod.ext rfl (funext fun i => ?_))
    dsimp only
    induction i using Fin.lastCases with
    | last =>
      rw [Fin.snoc_last]
      change (Fin.lastCases (motive := fun _ => _ →L[ℝ] ℝ) _ _ (Fin.last t) : _ →L[ℝ] ℝ) y = _
      rw [Fin.lastCases_last]
      rfl
    | cast j =>
      rw [Fin.snoc_castSucc]
      change (Fin.lastCases (motive := fun _ => _ →L[ℝ] ℝ) _ _ j.castSucc : _ →L[ℝ] ℝ) y = _
      rw [Fin.lastCases_castSucc]
      rfl
  have hRb : Bijective R := by
    refine ⟨fun y y' e => ?_, fun z => ?_⟩
    · rw [hR, hR] at e
      obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 e
      obtain ⟨h₃, h₄⟩ := Prod.ext_iff.1 h₂
      have h₅ : y.2.2 = y'.2.2 := funext fun j => by
        have h := congrFun h₄ j.castSucc
        dsimp only at h
        rwa [Fin.snoc_castSucc, Fin.snoc_castSucc] at h
      have h₆ : y.1.2 = y'.1.2 := PiLp.ext fun i => by
        have h := congrFun h₄ (Fin.last t)
        dsimp only at h
        rw [Fin.snoc_last, Fin.snoc_last] at h
        rwa [Subsingleton.elim i 0]
      exact Prod.ext (Prod.ext h₁ h₆) (Prod.ext h₃ h₅)
    · refine ⟨((z.1, WithLp.toLp 2 fun _ => z.2.2 (Fin.last t)), z.2.1,
        fun j => z.2.2 j.castSucc), ?_⟩
      rw [hR]
      refine Prod.ext rfl (Prod.ext rfl (funext fun i => ?_))
      dsimp only
      induction i using Fin.lastCases with
      | last => rw [Fin.snoc_last]
      | cast j => rw [Fin.snoc_castSucc]
  have hT : ∀ x, Bijective fun p : (Fin (k + 1) → ℝ) × ℝ => D x p.1 + p.2 • n x := by
    intro x
    set L : ((Fin (k + 1) → ℝ) × ℝ) →ₗ[ℝ] (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) :=
      (D x).toLinearMap.coprod (LinearMap.toSpanSingleton ℝ _ (n x)) with hL
    have hi : Injective L := by
      refine (injective_iff_map_eq_zero L).2 fun p hp => ?_
      change D x p.1 + p.2 • n x = 0 at hp
      have h₂ : p.2 = 0 := by
        by_contra h₂
        refine hνr x ⟨(show TangentSpace (manifoldModel (k + 1)) x from -(p.2⁻¹ • p.1)), ?_⟩
        change D x (-(p.2⁻¹ • p.1)) = n x
        rw [map_neg, map_smul, eq_neg_of_add_eq_zero_left hp, smul_neg, neg_neg, smul_smul,
          inv_mul_cancel₀ h₂, one_smul]
      rw [h₂, zero_smul, add_zero] at hp
      have h₃ : p.1 = 0 := hinj x (hp.trans (map_zero (D x)).symm)
      exact Prod.ext h₃ h₂
    refine ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := L) ?_).1 hi⟩
    rw [finrank_prod, finrank_prod, finrank_self, finrank_euclideanSpace_fin]
  let G' : (x : M) → (((Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) × (Fin ξ.amb → ℝ) ×
      (Fin t → ℝ)) →L[ℝ] ((Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) × (Fin ξ.rank → ℝ) ×
        (Fin t → ℝ) := fun x => G.toFun (f x)
  let F : (x : M) → ((Fin (k + 1) → ℝ) × (Fin ξ.amb → ℝ) × (Fin (t + 1) → ℝ)) →L[ℝ]
      (Fin (k + 1) → ℝ) × (Fin ξ.rank → ℝ) × (Fin (t + 1) → ℝ) := fun x =>
    R.comp ((G' x).comp (Q x))
  have hFc : Continuous fun z : TangentBundle (manifoldModel (k + 1)) M × (Fin ξ.amb → ℝ) ×
      (Fin (t + 1) → ℝ) => F z.1.proj
        ((show Fin (k + 1) → ℝ from z.1.2), z.2.1, z.2.2) := by
    refine R.continuous.comp ?_
    have h₁ : Continuous fun z : TangentBundle (manifoldModel (k + 1)) M × (Fin ξ.amb → ℝ) ×
        (Fin (t + 1) → ℝ) => (⟨f z.1.proj, D z.1.proj (show Fin (k + 1) → ℝ from z.1.2) +
          z.2.2 (Fin.last t) • n z.1.proj⟩ : TangentBundle (cobordismModel (k + 1)) W) := by
      refine continuous_add_tangent (J := cobordismModel (k + 1)) ?_ ?_
      · exact (hfs.continuous_tangentMap (by simp)).comp continuous_fst
      · have hb : Continuous fun z : TangentBundle (manifoldModel (k + 1)) M × (Fin ξ.amb → ℝ) ×
            (Fin (t + 1) → ℝ) => z.1.proj :=
          (FiberBundle.continuous_proj _ _).comp continuous_fst
        exact continuous_smul_tangent (J := cobordismModel (k + 1)) (hνc.comp hb)
          ((continuous_apply _).comp (continuous_snd.comp continuous_snd))
    have h₂ : Continuous fun z : TangentBundle (manifoldModel (k + 1)) M × (Fin ξ.amb → ℝ) ×
        (Fin (t + 1) → ℝ) => (z.2.1, fun i : Fin t => z.2.2 i.castSucc) := by
      fun_prop
    exact G.continuous.comp (h₁.prodMk h₂)
  refine ⟨{ toFun := F, continuous := hFc, apply_proj := ?_, bijOn := ?_ }, ?_⟩
  · intro x v w c
    have h : ∀ (v : (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) (w : Fin ξ.amb → ℝ)
        (u : Fin t → ℝ), G' x (v, ξ.proj (ψ (f x)) w, u) = G' x (v, w, u) :=
      G.apply_proj (f x)
    rw [hfψ] at h
    exact congrArg R (h _ _ _)
  · intro x
    have hG : BijOn (G' x) {p | ξ.proj (ψ (f x)) p.2.1 = p.2.1} univ := G.bijOn (f x)
    rw [hfψ] at hG
    have hQ : BijOn (Q x) {p | ξ.proj (φ x) p.2.1 = p.2.1} {p | ξ.proj (φ x) p.2.1 = p.2.1} := by
      refine ⟨fun p hp => hp, fun p _ p' _ e => ?_, fun y hy => ?_⟩
      · obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 e
        obtain ⟨h₃, h₄⟩ := Prod.ext_iff.1 h₂
        have h₅ := (hT x).injective (a₁ := (p.1, p.2.2 (Fin.last t)))
          (a₂ := (p'.1, p'.2.2 (Fin.last t))) h₁
        obtain ⟨h₆, h₇⟩ := Prod.ext_iff.1 h₅
        have h₈ : p.2.2 = p'.2.2 := funext fun i => by
          induction i using Fin.lastCases with
          | last => exact h₇
          | cast j => exact congrFun h₄ j
        exact Prod.ext h₆ (Prod.ext h₃ h₈)
      · obtain ⟨⟨v, r⟩, hv⟩ := (hT x).surjective y.1
        refine ⟨(v, y.2.1, Fin.snoc (α := fun _ => ℝ) y.2.2 r), hy, ?_⟩
        refine Prod.ext ?_ (Prod.ext rfl (funext fun i => ?_))
        · change D x v + (Fin.snoc (α := fun _ => ℝ) y.2.2 r : Fin (t + 1) → ℝ) (Fin.last t) •
            n x = y.1
          rw [Fin.snoc_last]
          exact hv
        · exact Fin.snoc_castSucc (α := fun _ => ℝ) r y.2.2 i
    exact ((show BijOn R univ univ from ⟨fun _ _ => mem_univ _, hRb.injective.injOn,
      fun z _ => (hRb.surjective z).imp fun y hy => ⟨mem_univ _, hy⟩⟩).comp hG).comp hQ
  · intro x v w c
    exact hR _

end Normals

section Time

variable {E H EA HA : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  [IsManifold J ∞ N] [NormedAddCommGroup EA] [NormedSpace ℝ EA] [TopologicalSpace HA]
  {I : ModelWithCorners ℝ EA HA} {A : Type*} [TopologicalSpace A] [ChartedSpace HA A]
  [IsManifold I ∞ A]

theorem continuous_timeDerivative
    {g : A × unitInterval → N} {O : Set (A × unitInterval)} (hO : IsOpen O)
    (hg : ∀ a ∈ O, ContMDiffAt (I.prod (𝓡∂ 1)) J ∞ g a) (t₀ : unitInterval) {Y : Type*}
    [TopologicalSpace Y] {f : Y → A} (hf : Continuous f) (hm : ∀ y, (f y, t₀) ∈ O) :
    Continuous fun y => (⟨g (f y, t₀), mfderiv (I.prod (𝓡∂ 1)) J g (f y, t₀)
      (show EA × EuclideanSpace ℝ (Fin 1) from (0, unitTau t₀))⟩ : TangentBundle J N) := by
  have htm : ContinuousOn (tangentMapWithin (I.prod (𝓡∂ 1)) J g O)
      (Bundle.TotalSpace.proj ⁻¹' O) :=
    (show ContMDiffOn (I.prod (𝓡∂ 1)) J ∞ g O from
      fun a ha => (hg a ha).contMDiffWithinAt).continuousOn_tangentMapWithin (by simp)
        hO.uniqueMDiffOn
  have h₀ : Continuous fun y => (equivTangentBundleProd I A (𝓡∂ 1) unitInterval).symm
      (⟨f y, 0⟩, (⟨t₀, unitTau t₀⟩ : TangentBundle (𝓡∂ 1) unitInterval)) := by
    refine (contMDiff_equivTangentBundleProd_symm (I := I) (M := A) (I' := 𝓡∂ 1)
      (M' := unitInterval) (n := ∞)).continuous.comp ?_
    exact ((Bundle.contMDiff_zeroSection ℝ (TangentSpace I : A → Type _) (IB := I) (F := EA)
      (n := ∞)).continuous.comp hf).prodMk continuous_const
  refine (htm.comp_continuous h₀ fun y => hm y).congr fun y => ?_
  change (⟨g (f y, t₀), mfderivWithin (I.prod (𝓡∂ 1)) J g O (f y, t₀) _⟩ : TangentBundle J N) = _
  rw [mfderivWithin_of_isOpen hO (hm y)]
  rfl

omit [IsManifold J ∞ N] [IsManifold I ∞ A] in
theorem mfderiv_time_apply {g : A × unitInterval → N} {a : A} {t₀ : unitInterval}
    (hg : MDifferentiableAt (I.prod (𝓡∂ 1)) J g (a, t₀)) (w : EuclideanSpace ℝ (Fin 1)) :
    (show E from mfderiv (𝓡∂ 1) J (fun τ => g (a, τ)) t₀ w) =
      mfderiv (I.prod (𝓡∂ 1)) J g (a, t₀) (show EA × EuclideanSpace ℝ (Fin 1) from (0, w)) := by
  have h₂ := mfderiv_prod_right (I := I) (I' := 𝓡∂ 1) (M := A) (M' := unitInterval) (x₀ := a)
    (y₀ := t₀)
  have h₃ := mfderiv_comp (I := 𝓡∂ 1) (I' := I.prod (𝓡∂ 1)) (I'' := J) t₀ (g := g)
    (f := fun τ : unitInterval => (a, τ)) hg
    ((contMDiff_const.prodMk contMDiff_id : ContMDiff (𝓡∂ 1) (I.prod (𝓡∂ 1)) ∞
      fun τ : unitInterval => (a, τ)).contMDiffAt.mdifferentiableAt (by simp))
  refine (DFunLike.congr_fun h₃ w).trans ?_
  change mfderiv (I.prod (𝓡∂ 1)) J g (a, t₀)
    (mfderiv (𝓡∂ 1) (I.prod (𝓡∂ 1)) (fun τ : unitInterval => (a, τ)) t₀ w) = _
  rw [h₂]
  rfl

end Time

section Main

variable {X : Type v} [TopologicalSpace X] {ξ : ProjectionBundle X} {k q m : ℕ}

theorem continuous_pullFrame {E H E' H' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'} {M M' : Type*}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [TopologicalSpace M']
    [ChartedSpace H' M'] [IsManifold J ∞ M'] {A C Y : Type*} [NormedAddCommGroup A]
    [NormedSpace ℝ A] [NormedAddCommGroup C] [NormedSpace ℝ C] [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] (f : M → M') (hf : ContMDiff I J ∞ f) (W : M' → (E' × A × C) →L[ℝ] Y)
    (hW : Continuous fun z : TangentBundle J M' × A × C =>
      W z.1.proj (show E' from z.1.2, z.2.1, z.2.2)) :
    Continuous fun z : TangentBundle I M × A × C =>
      ((W (f z.1.proj)).comp ((show E →L[ℝ] E' from mfderiv I J f z.1.proj).prodMap
        (ContinuousLinearMap.id ℝ (A × C)))) (show E from z.1.2, z.2.1, z.2.2) := by
  have htm : Continuous (tangentMap I J f) := hf.continuous_tangentMap (by simp)
  exact hW.comp ((htm.comp continuous_fst).prodMk continuous_snd)

theorem stabilize_zero {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [FiniteDimensional ℝ E] {η : ProjectionBundle M} {s : ℕ}
    (F : StableFraming I η s) : F.stabilize 0 = F := by
  have h : ∀ x p, (F.stabilize 0).toFun x p = F.toFun x p := by
    rintro x ⟨v, w, c⟩
    rw [stabilize_apply]
    have h₁ : c ∘ Fin.castAdd 0 = c := rfl
    rw [h₁]
    refine Prod.ext rfl (Prod.ext rfl ?_)
    exact (Fin.append_right_nil _ _ rfl).trans (funext fun _ => rfl)
  have e : (F.stabilize 0).toFun = F.toFun :=
    funext fun x => ContinuousLinearMap.ext (h x)
  cases F
  change StableFraming.mk _ _ _ _ = _
  congr 1

theorem StableFraming.stablyHomotopic_self_stabilize {E H : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [FiniteDimensional ℝ E]
    {η : ProjectionBundle M} {s : ℕ} (F : StableFraming I η s) (j : ℕ) :
    F.StablyHomotopic (F.stabilize j) := by
  refine ⟨j, 0, rfl, fun _ => F.stabilize j, rfl, (stabilize_zero (F.stabilize j)).symm, ?_⟩
  exact (F.stabilize j).continuous.comp continuous_snd

section Collar

variable {V V' : CompactManifold.{u} (manifoldModel (k + 1))}
  {B : CompactManifold.{u} (closedModel k)}

theorem exists_traceCollar {T : SurgeryTube V q m} {S : Surgery T V'}
    {c : RelativeCobordism V V' B} (τ : SurgeryTrace T S c) :
    ∃ e0 : V × unitInterval → c.total,
      (∀ a : τ.tube.complement, e0 a.1 = τ.handle.old a) ∧
      (∀ a : V × unitInterval, (show (cylinder V).carrier from a) ∈ τ.tube.complement →
        ContMDiffAt (cobordismModel (k + 1)) (cobordismModel (k + 1)) ∞ e0 a) ∧
      (∀ a : V × unitInterval, (show (cylinder V).carrier from a) ∈ τ.tube.complement →
        Injective (show ((Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) →L[ℝ]
          (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from
            mfderiv (cobordismModel (k + 1)) (cobordismModel (k + 1)) e0 a)) ∧
      ∀ (x : V) (t₀ : unitInterval), (show (cylinder V).carrier from (x, t₀)) ∈ τ.tube.complement →
        ∀ σ : ℝ, (∀ᶠ h : ℝ in 𝓝[>] 0, (t₀ : ℝ) + h * σ ∈ Icc (0 : ℝ) 1) →
        (show (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from
          mfderiv (cobordismModel (k + 1)) (cobordismModel (k + 1)) e0 (x, t₀)
            (0, σ • unitTau t₀)) ∈
            posTangentConeAt (range (cobordismModel (k + 1)))
              (extChartAt (cobordismModel (k + 1)) (e0 (x, t₀)) (e0 (x, t₀))) := by
  set I1 := cobordismModel (k + 1) with hI1
  have hold := τ.handle.old_isSmoothOpenEmbedding
  classical
  set e0 : V.carrier × unitInterval → c.total := fun a =>
    if h : (show (cylinder V).carrier from a) ∈ τ.tube.complement then
      τ.handle.old ⟨a, h⟩ else c.lower a.1 with he0d
  have he0 : ∀ (a : τ.tube.complement), e0 a.1 = τ.handle.old a := fun a => by
    change dite _ _ _ = _
    exact dite_eq_left a.2
  set O : Set (V.carrier × unitInterval) :=
    {a | (show (cylinder V).carrier from a) ∈ τ.tube.complement} with hO
  have hOo : IsOpen O := τ.tube.complement.isOpen
  have he0s : ∀ a ∈ O, ContMDiffAt I1 I1 ∞ e0 a := by
    intro a ha
    have hval : IsLocalDiffeomorphAt I1 I1 ∞
        (fun b : τ.tube.complement => (show V.carrier × unitInterval from b.1)) ⟨a, ha⟩ :=
      isLocalDiffeomorphAt_val (J := I1) (M := (cylinder V).carrier) τ.tube.complement
        ⟨a, ha⟩
    refine contMDiffAt_of_comp_isLocalDiffeomorphAt hval ?_
    have e : (e0 ∘ fun b : τ.tube.complement =>
        (show V.carrier × unitInterval from b.1)) = τ.handle.old := funext he0
    rw [e]
    exact hold.isLocalDiffeomorph.contMDiff _
  have de0i : ∀ a ∈ O, Injective (show ((Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) →L[ℝ]
      (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from mfderiv I1 I1 e0 a) := by
    intro a ha
    set b : τ.tube.complement := ⟨a, ha⟩ with hb
    have h₁ := mfderiv_comp (I := I1) (I' := I1) (I'' := I1) b (g := e0)
      (f := fun b : τ.tube.complement => (show V.carrier × unitInterval from b.1))
      ((he0s a ha).mdifferentiableAt (by simp))
      ((contMDiff_subtype_val (n := ∞) (M := (cylinder V).carrier)
        (U := τ.tube.complement)).contMDiffAt.mdifferentiableAt (by simp))
    have e : (e0 ∘ fun b : τ.tube.complement =>
        (show V.carrier × unitInterval from b.1)) = τ.handle.old := funext he0
    rw [e] at h₁
    have hv := bijective_mfderiv_val (I := I1) (M := (cylinder V).carrier)
      τ.tube.complement b
    have ho := ((hold.isLocalDiffeomorph b).mfderivToContinuousLinearEquiv
      (show (∞ : WithTop ℕ∞) ≠ 0 by simp)).bijective
    intro x y hxy
    obtain ⟨x', hx'⟩ := hv.surjective x
    obtain ⟨y', hy'⟩ := hv.surjective y
    have hx := DFunLike.congr_fun h₁ x'
    have hy := DFunLike.congr_fun h₁ y'
    have h₂ : (show (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from
        mfderiv I1 I1 τ.handle.old b x') = mfderiv I1 I1 τ.handle.old b y' := by
      refine hx.trans (Eq.trans ?_ hy.symm)
      change mfderiv I1 I1 e0 a _ = mfderiv I1 I1 e0 a _
      exact (congrArg (mfderiv I1 I1 e0 a) hx').trans (hxy.trans
        (congrArg (mfderiv I1 I1 e0 a) hy').symm)
    have h₃ := ho.injective h₂
    exact hx'.symm.trans ((congrArg _ h₃).trans hy')
  have hcurve : ∀ (x : V.carrier) (t₀ : unitInterval), (x, t₀) ∈ O → ∀ σ : ℝ,
      (∀ᶠ h : ℝ in 𝓝[>] 0, (t₀ : ℝ) + h * σ ∈ Icc (0 : ℝ) 1) →
      (show (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from
        mfderiv I1 I1 e0 (x, t₀) (0, σ • unitTau t₀)) ∈
          posTangentConeAt (range I1) (extChartAt I1 (e0 (x, t₀)) (e0 (x, t₀))) := by
    intro x t₀ hm σ hσ
    have ht : (t₀ : ℝ) ∈ Icc (0 : ℝ) 1 := t₀.2
    set f : ℝ → c.total := fun τ' => e0 (x, projIcc (0 : ℝ) 1 zero_le_one τ') with hf
    have hp : projIcc (0 : ℝ) 1 zero_le_one (t₀ : ℝ) = t₀ := projIcc_val zero_le_one t₀
    have hpr : ContMDiffWithinAt 𝓘(ℝ) (𝓡∂ 1) ∞ (projIcc (0 : ℝ) 1 zero_le_one) (Icc (0 : ℝ) 1)
        (t₀ : ℝ) := contMDiffOn_projIcc _ ht
    have hpair : ContMDiffWithinAt 𝓘(ℝ) I1 ∞
        (fun τ' => (x, projIcc (0 : ℝ) 1 zero_le_one τ')) (Icc (0 : ℝ) 1) (t₀ : ℝ) :=
      contMDiffWithinAt_const.prodMk hpr
    have heat : ContMDiffAt I1 I1 ∞ e0 (x, projIcc (0 : ℝ) 1 zero_le_one (t₀ : ℝ)) := by
      rw [hp]
      exact he0s _ hm
    have hfs : ContMDiffWithinAt 𝓘(ℝ) I1 ∞ f (Icc (0 : ℝ) 1) (t₀ : ℝ) :=
      heat.comp_contMDiffWithinAt (t₀ : ℝ) hpair
    have h := mem_inwardCone_of_curve (J := I1) (σ := σ) hσ hfs
    have hu : UniqueMDiffWithinAt 𝓘(ℝ) (Icc (0 : ℝ) 1) (t₀ : ℝ) :=
      (uniqueDiffOn_Icc zero_lt_one _ ht).uniqueMDiffWithinAt
    have h₁ := mfderiv_comp_mfderivWithin (I := 𝓘(ℝ)) (I' := I1) (I'' := I1) (t₀ : ℝ) (g := e0)
      (f := fun τ' => (x, projIcc (0 : ℝ) 1 zero_le_one τ'))
      (heat.mdifferentiableAt (by simp)) (hpair.mdifferentiableWithinAt (by simp)) hu
    have h₂ := mfderivWithin_prodMk (I := 𝓘(ℝ)) (I' := manifoldModel (k + 1)) (I'' := 𝓡∂ 1)
      (f := fun _ : ℝ => x) (g := projIcc (0 : ℝ) 1 zero_le_one) (s := Icc (0 : ℝ) 1)
      (x := (t₀ : ℝ)) mdifferentiableWithinAt_const (hpr.mdifferentiableWithinAt (by simp)) hu
    have h₃ : (show (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from
        mfderivWithin 𝓘(ℝ) I1 (fun τ' => (x, projIcc (0 : ℝ) 1 zero_le_one τ'))
          (Icc (0 : ℝ) 1) (t₀ : ℝ) (show ℝ from σ)) = (0, σ • unitTau t₀) := by
      refine (DFunLike.congr_fun h₂ (show ℝ from σ)).trans (Prod.ext ?_ ?_)
      · change mfderivWithin 𝓘(ℝ) (manifoldModel (k + 1)) (fun _ : ℝ => x) (Icc (0 : ℝ) 1)
          (t₀ : ℝ) (show ℝ from σ) = 0
        rw [mfderivWithin_const]
        rfl
      · change (show EuclideanSpace ℝ (Fin 1) from mfderivWithin 𝓘(ℝ) (𝓡∂ 1)
          (projIcc (0 : ℝ) 1 zero_le_one) (Icc (0 : ℝ) 1) (t₀ : ℝ) (show ℝ from σ)) =
            σ • unitTau t₀
        have h₄ := mfderivWithin_projIcc_eq t₀
        rw [← h₄]
        have h₅ := (show ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) from mfderivWithin 𝓘(ℝ) (𝓡∂ 1)
          (projIcc (0 : ℝ) 1 zero_le_one) (Icc (0 : ℝ) 1) (t₀ : ℝ)).map_smul σ (1 : ℝ)
        rw [smul_eq_mul, mul_one] at h₅
        exact h₅
    have h₄ : (show (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from
        mfderivWithin 𝓘(ℝ) I1 f (Icc (0 : ℝ) 1) (t₀ : ℝ) (show ℝ from σ)) =
          mfderiv I1 I1 e0 (x, t₀) (0, σ • unitTau t₀) := by
      refine (DFunLike.congr_fun h₁ (show ℝ from σ)).trans ?_
      change mfderiv I1 I1 e0 (x, projIcc (0 : ℝ) 1 zero_le_one (t₀ : ℝ))
        (mfderivWithin 𝓘(ℝ) I1 (fun τ' => (x, projIcc (0 : ℝ) 1 zero_le_one τ'))
          (Icc (0 : ℝ) 1) (t₀ : ℝ) (show ℝ from σ)) = _
      refine (congrArg (mfderiv I1 I1 e0 (x, projIcc (0 : ℝ) 1 zero_le_one (t₀ : ℝ))) h₃).trans ?_
      have e : ∀ z : V.carrier × unitInterval, z = (x, t₀) →
          ∀ w : (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1),
            (show (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from mfderiv I1 I1 e0 z w) =
              mfderiv I1 I1 e0 (x, t₀) w := fun z hz w => by
        subst hz
        rfl
      exact e _ (by rw [hp]) _
    rw [h₄] at h
    have h₅ : f (t₀ : ℝ) = e0 (x, t₀) := by
      change e0 (x, projIcc (0 : ℝ) 1 zero_le_one (t₀ : ℝ)) = _
      rw [hp]
    rw [h₅] at h
    exact h
  exact ⟨e0, he0, he0s, de0i, hcurve⟩

theorem exists_traceUpperNormal {T : SurgeryTube V q m} {S : Surgery T V'}
    {c : RelativeCobordism V V' B} (τ : SurgeryTrace T S c) {e0 : V × unitInterval → c.total}
    (he0 : ∀ a : τ.tube.complement, e0 a.1 = τ.handle.old a)
    (he0s : ∀ a : V × unitInterval, (show (cylinder V).carrier from a) ∈ τ.tube.complement →
      ContMDiffAt (cobordismModel (k + 1)) (cobordismModel (k + 1)) ∞ e0 a)
    (de0i : ∀ a : V × unitInterval, (show (cylinder V).carrier from a) ∈ τ.tube.complement →
      Injective (show ((Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) →L[ℝ]
        (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from
          mfderiv (cobordismModel (k + 1)) (cobordismModel (k + 1)) e0 a)) :
    ∃ N : V' → (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1),
      (Continuous fun y : V' =>
        (⟨c.upper y, N y⟩ : TangentBundle (cobordismModel (k + 1)) c.total)) ∧
      (∀ y : V', (show (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from N y) ∈
        posTangentConeAt (range (cobordismModel (k + 1)))
          (extChartAt (cobordismModel (k + 1)) (c.upper y) (c.upper y))) ∧
      (∀ y v, mfderiv (manifoldModel (k + 1)) (cobordismModel (k + 1)) c.upper y v ≠ N y) ∧
      ∀ a : T.complement, a.1 ∉ range T.toFun → N (S.old a) =
        (-(1 / 2) : ℝ) • (show (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from
          mfderiv (cobordismModel (k + 1)) (cobordismModel (k + 1)) e0 (a.1, 1) (0, unitTau 1)) := by
  have h : q + m = k + 1 := T.dim_eq
  set I1 := cobordismModel (k + 1) with hI1
  have hrim := τ.handle.rim_isSmoothOpenEmbedding
  have hcore : ∀ z : V × unitInterval, z ∈ τ.tube.core ↔ ∃ s, z = (T.toFun (s, 0), 1) := by
    intro z
    have e : ∀ s : HandleSphere q, τ.tube.toFun (s, SmoothCobordism.halfSpaceOrigin (m + 1 + 1)) =
        (T.toFun (s, 0), 1) := fun s => by
      rw [τ.tube_apply]
      exact Prod.ext (by rfl) (collarTime_of_eq_zero _ le_rfl rfl)
    constructor
    · rintro ⟨s, rfl⟩
      exact ⟨s, e s⟩
    · rintro ⟨s, rfl⟩
      exact ⟨s, e s⟩
  have htp : ∀ (s : HandleSphere q) (r : ℝ) (hr : 0 ≤ r) (z : EuclideanSpace ℝ (Fin (m + 1)))
      (hz : ‖z‖ ≤ 1) (h₀ : 0 ≤ r * sigmaHeight z),
      τ.tube.toFun (s, handlePoint r hr z hz) =
        (T.toFun (s, r • sigmaFlat z), collarTime (r * sigmaHeight z) h₀) := by
    intro s r hr z hz h₀
    rw [τ.tube_apply]
    refine Prod.ext (congrArg T.toFun (Prod.ext rfl (PiLp.ext fun i => ?_))) rfl
    change r * (2 * z i / (1 + ‖z‖ ^ 2)) = r * (2 / (1 + ‖z‖ ^ 2) * z i)
    ring
  have hflat1 : ∀ z : EuclideanSpace ℝ (Fin (m + 1)), ‖z‖ = 1 →
      sigmaFlat z = z ∧ sigmaHeight z = 0 := by
    intro z hz
    constructor
    · rw [sigmaFlat, hz, show (2 : ℝ) / (1 + 1 ^ 2) = 1 by norm_num, one_smul]
    · rw [sigmaHeight, hz]
      norm_num
  have hheight : ∀ z : EuclideanSpace ℝ (Fin (m + 1)), ‖z‖ ≤ 1 → 0 ≤ sigmaHeight z := by
    intro z hz
    refine div_nonneg ?_ (one_add_norm_sq_pos _).le
    nlinarith [norm_nonneg z]
  classical
  set O : Set (V.carrier × unitInterval) :=
    {a | (show (cylinder V).carrier from a) ∈ τ.tube.complement} with hO
  have hOo : IsOpen O := τ.tube.complement.isOpen
  have he0s : ∀ a ∈ O, ContMDiffAt I1 I1 ∞ e0 a := he0s
  have hm1' : ∀ a : T.complement, (show (cylinder V).carrier from
      ((a.1 : V), (1 : unitInterval))) ∈ τ.tube.complement := fun a hm => by
    obtain ⟨s, e⟩ := (hcore _).1 hm
    exact a.2 ⟨s, (congrArg Prod.fst e).symm⟩
  have h1O : ∀ a : T.complement, ((a.1 : V), (1 : unitInterval)) ∈ O := hm1'
  have hup_old : ∀ a : T.complement, c.upper (S.old a) = e0 (a.1, 1) := fun a => by
    rw [τ.upper_old a (hm1' a)]
    exact (he0 ⟨_, hm1' a⟩).symm
  set x₀ : handleCollar (m + 1) := ⟨(⟨EuclideanSpace.single 0 1, by
    rw [mem_sphere_zero_iff_norm, PiLp.norm_single, norm_one]⟩, 0),
      show (0 : ℝ) < 1 / 2 by norm_num⟩ with hx₀
  set IA := (𝓡 q).prod (𝓡 (m + 1 - 1)) with hIA
  set kk : (openUnitBall q × HandleSphere (m + 1)) × unitInterval →
      openUnitBall q × handleCollar (m + 1) := fun p =>
    (p.1.1, liftTo (handleCollar (m + 1)) x₀ (fun p : (openUnitBall q × HandleSphere (m + 1)) ×
      unitInterval => (p.1.2, p.2)) p) with hkk
  set g2 : (openUnitBall q × HandleSphere (m + 1)) × unitInterval → c.total :=
    fun p => τ.handle.rim (kk p) with hg2
  set O2 : Set ((openUnitBall q × HandleSphere (m + 1)) × unitInterval) :=
    {p | (p.2 : ℝ) < 1 / 2} with hO2
  have hO2o : IsOpen O2 := isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const
  have hpair : ContMDiff (IA.prod (𝓡∂ 1)) ((𝓡 (m + 1 - 1)).prod (𝓡∂ 1)) ∞
      (fun p : (openUnitBall q × HandleSphere (m + 1)) × unitInterval => (p.1.2, p.2)) :=
    (contMDiff_snd.comp contMDiff_fst).prodMk contMDiff_snd
  have hkks : ∀ p ∈ O2, ContMDiffAt (IA.prod (𝓡∂ 1))
      ((𝓡 q).prod ((𝓡 (m + 1 - 1)).prod (𝓡∂ 1))) ∞ kk p := fun p hp =>
    (contMDiff_fst.comp contMDiff_fst).contMDiffAt.prodMk
      (contMDiffAt_liftTo _ _ hpair.contMDiffAt hp)
  have hkkv : ∀ p ∈ O2, ((kk p).2 : HandleSphere (m + 1) × unitInterval) = (p.1.2, p.2) := by
    intro p hp
    exact (eventually_liftTo (handleCollar (m + 1)) x₀ (y := p) hpair.continuous.continuousAt
      hp).self_of_nhds
  have g2s : ∀ p ∈ O2, ContMDiffAt (IA.prod (𝓡∂ 1)) I1 ∞ g2 p := fun p hp =>
    ((hrim.isLocalDiffeomorph _).contMDiffAt).comp p (hkks p hp)
  have h02 : ∀ b : openUnitBall q × HandleSphere (m + 1), (b, (0 : unitInterval)) ∈ O2 :=
    fun b => show (0 : ℝ) < 1 / 2 by norm_num
  have dg2i : ∀ b : openUnitBall q × HandleSphere (m + 1), Injective
      (show ((EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin (m + 1 - 1))) ×
        EuclideanSpace ℝ (Fin 1)) →L[ℝ] (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from
          mfderiv (IA.prod (𝓡∂ 1)) I1 g2 (b, 0)) := by
    intro b
    set l : openUnitBall q × handleCollar (m + 1) →
        (openUnitBall q × HandleSphere (m + 1)) × unitInterval :=
      fun e => ((e.1, e.2.1.1), e.2.1.2) with hl
    have hls : ContMDiff ((𝓡 q).prod ((𝓡 (m + 1 - 1)).prod (𝓡∂ 1))) (IA.prod (𝓡∂ 1)) ∞ l := by
      have hv : ContMDiff ((𝓡 (m + 1 - 1)).prod (𝓡∂ 1)) ((𝓡 (m + 1 - 1)).prod (𝓡∂ 1)) ∞
          (Subtype.val : handleCollar (m + 1) → _) := contMDiff_subtype_val
      exact (contMDiff_fst.prodMk (contMDiff_fst.comp (hv.comp contMDiff_snd))).prodMk
        (contMDiff_snd.comp (hv.comp contMDiff_snd))
    have hi := injective_mfderiv_of_eventually (I := IA.prod (𝓡∂ 1))
      (J := (𝓡 q).prod ((𝓡 (m + 1 - 1)).prod (𝓡∂ 1))) (f := kk) (g := l) (y := (b, 0))
      (by
        filter_upwards [hO2o.mem_nhds (h02 b)] with p hp
        change ((p.1.1, ((kk p).2.1).1), ((kk p).2.1).2) = p
        rw [hkkv p hp])
      (hls.contMDiffAt.mdifferentiableAt (by simp))
      ((hkks _ (h02 b)).mdifferentiableAt (by simp))
    have hr := ((hrim.isLocalDiffeomorph (kk (b, 0))).mfderivToContinuousLinearEquiv
      (show (∞ : WithTop ℕ∞) ≠ 0 by simp)).injective
    have hc := mfderiv_comp (I := IA.prod (𝓡∂ 1))
      (I' := (𝓡 q).prod ((𝓡 (m + 1 - 1)).prod (𝓡∂ 1))) (I'' := I1) (b, (0 : unitInterval))
      (g := τ.handle.rim) (f := kk)
      ((hrim.isLocalDiffeomorph _).contMDiffAt.mdifferentiableAt (by simp))
      ((hkks _ (h02 b)).mdifferentiableAt (by simp))
    intro x y e
    have hx := DFunLike.congr_fun hc x
    have hy := DFunLike.congr_fun hc y
    exact hi (hr (hx.symm.trans (e.trans hy)))
  set Nn : openUnitBall q × HandleSphere (m + 1) →
      (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) := fun b =>
    mfderiv (IA.prod (𝓡∂ 1)) I1 g2 (b, 0)
      (show (EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin (m + 1 - 1))) ×
        EuclideanSpace ℝ (Fin 1) from (0, unitTau 0)) with hNn
  set μ : V → ℝ := fun y =>
    (if h : y ∈ range T.toFun then min ‖h.choose.2‖ 1 else 1) / 2 with hμ
  have hTinj := T.isSmoothOpenEmbedding.isOpenEmbedding.injective
  have hμT : ∀ p, μ (T.toFun p) = min ‖p.2‖ 1 / 2 := fun p => by
    have h : T.toFun p ∈ range T.toFun := mem_range_self p
    change (dite _ _ _) / 2 = _
    rw [dite_eq_left h, hTinj h.choose_spec]
  have hμc : Continuous μ := by
    refine continuous_iff_continuousAt.2 fun y => ?_
    by_cases hy : y ∈ range T.toFun
    · obtain ⟨p, rfl⟩ := hy
      refine (T.isSmoothOpenEmbedding.isOpenEmbedding.continuousAt_iff).1 ?_
      have e : μ ∘ T.toFun = fun p => min ‖p.2‖ 1 / 2 := funext hμT
      rw [e]
      exact (((continuous_snd.norm).min continuous_const).div_const 2).continuousAt
    · set K1 := T.toFun '' (univ ×ˢ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) with hK1
      have hK1c : IsClosed K1 := ((isCompact_univ.prod (isCompact_closedBall _ _)).image
        T.isSmoothOpenEmbedding.isOpenEmbedding.continuous).isClosed
      have hyK : y ∈ K1ᶜ := fun ⟨p, _, e⟩ => hy ⟨p, e⟩
      refine (continuousAt_const (y := (1 : ℝ) / 2)).congr ?_
      filter_upwards [hK1c.isOpen_compl.mem_nhds hyK] with z hz
      by_cases hzr : z ∈ range T.toFun
      · obtain ⟨p, rfl⟩ := hzr
        rw [hμT]
        have h₁ : (1 : ℝ) < ‖p.2‖ := by
          by_contra h₁
          exact hz ⟨p, ⟨mem_univ _, mem_closedBall_zero_iff.2 (not_lt.1 h₁)⟩, rfl⟩
        rw [min_eq_right h₁.le]
      · change _ = (dite _ _ _) / 2
        rw [dite_eq_right hzr]
  have hμp : ∀ a : T.complement, 0 < μ a.1 := by
    intro a
    by_cases hy : (a.1 : V) ∈ range T.toFun
    · obtain ⟨p, hp⟩ := hy
      rw [← hp, hμT]
      have h₁ : p.2 ≠ 0 := fun h₁ => a.2 ⟨p.1, by
        change T.toFun (p.1, 0) = a.1
        rw [← hp, ← h₁]⟩
      exact div_pos (lt_min (norm_pos_iff.2 h₁) one_pos) two_pos
    · change 0 < (dite _ _ _) / 2
      rw [dite_eq_right hy]
      norm_num
  set No : T.complement → (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) := fun a =>
    (-μ a.1) • (show (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from
      mfderiv I1 I1 e0 (a.1, 1) (0, unitTau 1)) with hNo
  have hcomp : ∀ (a : T.complement) (b : openUnitBall q × HandleSphere (m + 1)),
      S.old a = S.new b → Nn b = No a := by
    intro a b hab
    obtain ⟨x, y⟩ := b
    obtain ⟨hx0, s, hxs, ha⟩ := (S.old_eq_new a x y).1 hab
    set r := ‖(x : EuclideanSpace ℝ (Fin q))‖ with hr
    have hr0 : 0 < r := norm_pos_iff.2 hx0
    have hr1 : r < 1 := mem_ball_zero_iff.1 x.2
    set yv : EuclideanSpace ℝ (Fin (m + 1)) := (y : EuclideanSpace ℝ (Fin (m + 1))) with hyv
    have hy1 : ‖yv‖ = 1 := norm_coe_handleSphere y
    have hz : ∀ τ' : unitInterval, ‖(1 - (τ' : ℝ)) • yv‖ = 1 - τ' := fun τ' => by
      rw [norm_smul, hy1, mul_one, Real.norm_of_nonneg (sub_nonneg.2 τ'.2.2)]
    have hz1 : ∀ τ' : unitInterval, ‖(1 - (τ' : ℝ)) • yv‖ ≤ 1 := fun τ' => by
      rw [hz]
      linarith [τ'.2.1]
    set F₁ : ℝ → EuclideanSpace ℝ (Fin (m + 1)) := fun u => r • sigmaFlat ((1 - u) • yv) with hF₁
    set vv : ℝ → ℝ := fun u => r * ((1 - (1 - u) ^ 2) / (1 + (1 - u) ^ 2)) with hvv
    have hσ : ∀ τ' : unitInterval, sigmaHeight ((1 - (τ' : ℝ)) • yv) =
        (1 - (1 - (τ' : ℝ)) ^ 2) / (1 + (1 - (τ' : ℝ)) ^ 2) := fun τ' => by
      rw [sigmaHeight, hz]
    have hvv0 : ∀ τ' : unitInterval, 0 ≤ vv τ' := fun τ' => by
      change 0 ≤ r * _
      rw [← hσ]
      exact mul_nonneg hr0.le (hheight _ (hz1 τ'))
    set γ₁ : unitInterval → V.carrier := fun τ' => T.toFun (s, F₁ τ') with hγ₁
    set γ₂ : unitInterval → unitInterval := fun τ' => collarTime (vv τ') (hvv0 τ') with hγ₂
    have hF₁s : ContDiff ℝ ∞ F₁ := by
      have h₁ : ContDiff ℝ ∞ fun u : ℝ => (1 - u) • yv :=
        (contDiff_const.sub contDiff_id).smul contDiff_const
      have h₂ : ContDiff ℝ ∞ (sigmaFlat : EuclideanSpace ℝ (Fin (m + 1)) → _) :=
        (contDiff_const.div (contDiff_const.add (contDiff_norm_sq ℝ))
          fun z => (one_add_norm_sq_pos z).ne').smul contDiff_id
      exact (h₂.comp h₁).const_smul r
    have hF₁e : F₁ = fun u => (r * (2 * (1 - u) / (1 + (1 - u) ^ 2))) • yv := by
      funext u
      change r • ((2 / (1 + ‖(1 - u) • yv‖ ^ 2)) • ((1 - u) • yv)) = _
      rw [norm_smul, hy1, mul_one, Real.norm_eq_abs, sq_abs, smul_smul, smul_smul]
      congr 1
      ring
    have hF₁d : HasDerivAt F₁ 0 0 := by
      rw [hF₁e]
      have h₁ : HasDerivAt (fun u : ℝ => 1 - u) (-1) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_sub 1
      have h₂ : HasDerivAt (fun u : ℝ => r * (2 * (1 - u) / (1 + (1 - u) ^ 2))) 0 0 := by
        have h₃ := ((h₁.const_mul 2).div ((h₁.pow 2).const_add 1)
          (show (1 : ℝ) + (1 - 0) ^ 2 ≠ 0 by norm_num)).const_mul r
        refine h₃.congr_deriv ?_
        norm_num
      have h₄ := h₂.smul_const yv
      rwa [zero_smul] at h₄
    have hvvs : ContDiff ℝ ∞ vv := by
      have h₁ : ContDiff ℝ ∞ fun u : ℝ => (1 - u) ^ 2 := (contDiff_const.sub contDiff_id).pow 2
      exact contDiff_const.mul ((contDiff_const.sub h₁).div (contDiff_const.add h₁)
        fun u => by positivity)
    have hvvd : HasDerivAt vv r 0 := by
      have h₁ : HasDerivAt (fun u : ℝ => 1 - u) (-1) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_sub 1
      have h₂ := (((h₁.pow 2).const_sub 1).div ((h₁.pow 2).const_add 1)
        (show (1 : ℝ) + (1 - 0) ^ 2 ≠ 0 by norm_num)).const_mul r
      refine h₂.congr_deriv ?_
      norm_num
    set GG : ℝ → ℝ := fun u => 1 - vv u / (2 * (1 + vv u)) with hGG
    have hvv00 : vv 0 = 0 := by
      change r * ((1 - (1 - 0) ^ 2) / (1 + (1 - 0) ^ 2)) = 0
      norm_num
    have hGd : HasDerivAt GG (-(r / 2)) 0 := by
      have h₁ := (hvvd.div ((hvvd.const_add 1).const_mul 2)
        (show (2 : ℝ) * (1 + vv 0) ≠ 0 by rw [hvv00]; norm_num)).const_sub 1
      refine h₁.congr_deriv ?_
      rw [hvv00]
      ring
    have hvalI : ContMDiff (𝓡∂ 1) 𝓘(ℝ) ∞ (Subtype.val : unitInterval → ℝ) :=
      contMDiff_subtypeVal_Icc
    have hγ₁s : ContMDiff (𝓡∂ 1) (manifoldModel (k + 1)) ∞ γ₁ := by
      have h₁ : ContMDiff (𝓡∂ 1) (tubeModel q m) ∞ fun τ' : unitInterval => (s, F₁ τ') :=
        contMDiff_const.prodMk (hF₁s.contMDiff.comp hvalI)
      exact T.isSmoothOpenEmbedding.isLocalDiffeomorph.contMDiff.comp h₁
    have hγ₂val : (Subtype.val : unitInterval → ℝ) ∘ γ₂ = GG ∘ Subtype.val := rfl
    have hγ₂s : ∀ τ' : unitInterval, ContMDiffAt (𝓡∂ 1) (𝓡∂ 1) ∞ γ₂ τ' := fun τ' => by
      refine contMDiffAt_interval ?_
      have h₁ : ContDiffAt ℝ ∞ GG (τ' : ℝ) := by
        refine contDiffAt_const.sub (hvvs.contDiffAt.div
          (contDiffAt_const.mul (contDiffAt_const.add hvvs.contDiffAt)) ?_)
        have := hvv0 τ'
        positivity
      exact h₁.contMDiffAt.comp τ' hvalI.contMDiffAt
    set γ : unitInterval → V.carrier × unitInterval := fun τ' => (γ₁ τ', γ₂ τ') with hγ
    have htpγ : ∀ τ' : unitInterval, (show V.carrier × unitInterval from
        τ.tube.toFun (s, handlePoint r hr0.le ((1 - (τ' : ℝ)) • yv) (hz1 τ'))) = γ τ' := by
      intro τ'
      refine (htp s r hr0.le _ (hz1 τ') (mul_nonneg hr0.le (hheight _ (hz1 τ')))).trans ?_
      refine Prod.ext rfl ?_
      change collarTime (r * sigmaHeight ((1 - (τ' : ℝ)) • yv))
        (mul_nonneg hr0.le (hheight _ (hz1 τ'))) = collarTime (vv τ') (hvv0 τ')
      have e : r * sigmaHeight ((1 - (τ' : ℝ)) • yv) = vv τ' := by
        rw [hσ]
      simp only [e]
    have hnear : ∀ᶠ τ' in 𝓝 (0 : unitInterval),
        τ' ∈ {t : unitInterval | (t : ℝ) < 1 / 2} :=
      (isOpen_lt continuous_subtype_val continuous_const).mem_nhds
        (show (0 : ℝ) < 1 / 2 by norm_num)
    have heq : (fun τ' => g2 ((x, y), τ')) =ᶠ[𝓝 0] e0 ∘ γ := by
      filter_upwards [hnear] with τ' hτ'
      have h₁ := hkkv ((x, y), τ') hτ'
      have hrp : rimPoint (kk ((x, y), τ')).2 = (1 - (τ' : ℝ)) • yv := by
        change (1 - ((kk ((x, y), τ')).2.1.2 : ℝ)) •
          ((kk ((x, y), τ')).2.1.1 : EuclideanSpace ℝ (Fin (m + 1))) = _
        rw [h₁]
      have hm : (show (cylinder V).carrier from γ τ') ∈ τ.tube.complement := by
        intro hm
        obtain ⟨s', e⟩ := (hcore _).1 hm
        have h₂ : T.toFun (s, F₁ τ') = T.toFun (s', 0) := congrArg Prod.fst e
        have h₃ : F₁ τ' = 0 := congrArg Prod.snd (hTinj h₂)
        have h₄ : (1 - (τ' : ℝ)) • yv = 0 := by
          have h₅ := (smul_eq_zero.1 h₃).resolve_left hr0.ne'
          rw [sigmaFlat] at h₅
          exact (smul_eq_zero.1 h₅).resolve_left
            (div_ne_zero two_ne_zero (one_add_norm_sq_pos _).ne')
        have h₆ := hz τ'
        rw [h₄, norm_zero] at h₆
        linarith
      change τ.handle.rim (kk ((x, y), τ')) = e0 (γ τ')
      rw [show e0 (γ τ') = τ.handle.old ⟨γ τ', hm⟩ from he0 ⟨γ τ', hm⟩]
      refine ((τ.handle.old_eq_rim _ x (kk ((x, y), τ')).2).2 ⟨hx0, s, hxs, ?_⟩).symm
      refine (htpγ τ').symm.trans ?_
      have e : (1 - (τ' : ℝ)) • yv = rimPoint (kk ((x, y), τ')).2 := hrp.symm
      simp only [e]
      rfl
    have hγ0 : γ 0 = ((a.1 : V), (1 : unitInterval)) := by
      refine Prod.ext ?_ ?_
      · change T.toFun (s, F₁ ((0 : unitInterval) : ℝ)) = a.1
        rw [hF₁e, ha]
        refine congrArg T.toFun (Prod.ext rfl ?_)
        change (r * (2 * (1 - (0 : ℝ)) / (1 + (1 - (0 : ℝ)) ^ 2))) • yv = r • yv
        norm_num
      · change collarTime (vv ((0 : unitInterval) : ℝ)) (hvv0 0) = 1
        exact collarTime_of_eq_zero _ (hvv0 0) hvv00
    have d1 : (show Fin (k + 1) → ℝ from
        mfderiv (𝓡∂ 1) (manifoldModel (k + 1)) γ₁ 0 (unitTau 0)) = 0 := by
      set Ts : EuclideanSpace ℝ (Fin (m + 1)) → V.carrier := fun v => T.toFun (s, v)
        with hTs
      have hTss : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) (manifoldModel (k + 1)) ∞ Ts := by
        have h₁ : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) (tubeModel q m) ∞
            fun v : EuclideanSpace ℝ (Fin (m + 1)) => (s, v) :=
          contMDiff_const.prodMk contMDiff_id
        exact T.isSmoothOpenEmbedding.isLocalDiffeomorph.contMDiff.comp h₁
      have hFv : ContMDiff (𝓡∂ 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) ∞
          (F₁ ∘ (Subtype.val : unitInterval → ℝ)) := hF₁s.contMDiff.comp hvalI
      have h₁ := mfderiv_comp (I := 𝓡∂ 1) (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))))
        (I'' := manifoldModel (k + 1)) (0 : unitInterval) (g := Ts)
        (f := F₁ ∘ (Subtype.val : unitInterval → ℝ))
        (hTss.contMDiffAt.mdifferentiableAt (by simp)) (hFv.contMDiffAt.mdifferentiableAt (by simp))
      have h₂ := mfderiv_comp (I := 𝓡∂ 1) (I' := 𝓘(ℝ)) (I'' := 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))))
        (0 : unitInterval) (g := F₁) (f := (Subtype.val : unitInterval → ℝ))
        (hF₁s.contMDiff.contMDiffAt.mdifferentiableAt (by simp))
        (hvalI.contMDiffAt.mdifferentiableAt (by simp))
      have h₃ : (show EuclideanSpace ℝ (Fin (m + 1)) from
          mfderiv (𝓡∂ 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1)))
            (F₁ ∘ (Subtype.val : unitInterval → ℝ)) 0 (unitTau 0)) = 0 := by
        refine (DFunLike.congr_fun h₂ (unitTau 0)).trans ?_
        change mfderiv 𝓘(ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) F₁ (0 : ℝ) _ = 0
        rw [mfderiv_eq_fderiv, hF₁d.hasFDerivAt.fderiv]
        simp
      refine (DFunLike.congr_fun h₁ (unitTau 0)).trans ?_
      refine (congrArg (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) (manifoldModel (k + 1)) Ts
        ((F₁ ∘ (Subtype.val : unitInterval → ℝ)) 0)) h₃).trans ?_
      exact map_zero (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) (manifoldModel (k + 1)) Ts
        ((F₁ ∘ (Subtype.val : unitInterval → ℝ)) 0))
    have d2 : (show EuclideanSpace ℝ (Fin 1) from mfderiv (𝓡∂ 1) (𝓡∂ 1) γ₂ 0 (unitTau 0)) =
        (-(r / 2)) • unitTau (γ₂ 0) := by
      have h₁ := mfderiv_comp (I := 𝓡∂ 1) (I' := 𝓡∂ 1) (I'' := 𝓘(ℝ)) (0 : unitInterval)
        (g := (Subtype.val : unitInterval → ℝ)) (f := γ₂)
        (hvalI.contMDiffAt.mdifferentiableAt (by simp)) ((hγ₂s 0).mdifferentiableAt (by simp))
      have h₂ := mfderiv_comp (I := 𝓡∂ 1) (I' := 𝓘(ℝ)) (I'' := 𝓘(ℝ)) (0 : unitInterval)
        (g := GG) (f := (Subtype.val : unitInterval → ℝ))
        (show MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ) GG ((0 : unitInterval) : ℝ) from
          hGd.differentiableAt.mdifferentiableAt)
        (hvalI.contMDiffAt.mdifferentiableAt (by simp))
      have h₃ : dtau (γ₂ 0) (mfderiv (𝓡∂ 1) (𝓡∂ 1) γ₂ 0 (unitTau 0)) = -(r / 2) := by
        have h₄ := DFunLike.congr_fun (h₁.symm.trans h₂) (unitTau 0)
        refine h₄.trans ?_
        change mfderiv 𝓘(ℝ) 𝓘(ℝ) GG (0 : ℝ) (dtau 0 (unitTau 0)) = _
        rw [dtau_unitTau, mfderiv_eq_fderiv, hGd.hasFDerivAt.fderiv]
        exact one_smul ℝ _
      refine (dtau_bijective (γ₂ 0)).injective (h₃.trans ?_)
      rw [map_smul, dtau_unitTau, smul_eq_mul, mul_one]
    have hγs : ContMDiffAt (𝓡∂ 1) I1 ∞ γ 0 := (hγ₁s.contMDiffAt).prodMk (hγ₂s 0)
    have hmγ : γ 0 ∈ O := by
      rw [hγ0]
      exact h1O a
    have h₁ : (show (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from
        mfderiv (𝓡∂ 1) I1 (fun τ' => g2 ((x, y), τ')) 0 (unitTau 0)) = Nn (x, y) := by
      have h₂ := mfderiv_prod_right (I := IA) (I' := 𝓡∂ 1) (M := openUnitBall q ×
        HandleSphere (m + 1)) (M' := unitInterval) (x₀ := (x, y)) (y₀ := (0 : unitInterval))
      have h₃ := mfderiv_comp (I := 𝓡∂ 1) (I' := IA.prod (𝓡∂ 1)) (I'' := I1) (0 : unitInterval)
        (g := g2) (f := fun τ' : unitInterval => ((x, y), τ'))
        ((g2s _ (h02 (x, y))).mdifferentiableAt (by simp))
        ((contMDiff_const.prodMk contMDiff_id :
          ContMDiff (𝓡∂ 1) (IA.prod (𝓡∂ 1)) ∞ fun τ' : unitInterval =>
            ((x, y), τ')).contMDiffAt.mdifferentiableAt (by simp))
      refine (DFunLike.congr_fun h₃ (unitTau 0)).trans ?_
      change mfderiv (IA.prod (𝓡∂ 1)) I1 g2 ((x, y), 0)
        (mfderiv (𝓡∂ 1) (IA.prod (𝓡∂ 1)) (fun τ' : unitInterval => ((x, y), τ')) 0
          (unitTau 0)) = _
      rw [h₂]
      rfl
    have h₄ : (show (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from
        mfderiv (𝓡∂ 1) I1 (e0 ∘ γ) 0 (unitTau 0)) =
          (-(r / 2)) • (show (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from
            mfderiv I1 I1 e0 (γ 0) (0, unitTau (γ 0).2)) := by
      have h₅ := mfderiv_comp (I := 𝓡∂ 1) (I' := I1) (I'' := I1) (0 : unitInterval) (g := e0)
        (f := γ) ((he0s _ hmγ).mdifferentiableAt (by simp)) (hγs.mdifferentiableAt (by simp))
      have h₆ := mfderiv_prodMk (I := 𝓡∂ 1) (I' := manifoldModel (k + 1)) (I'' := 𝓡∂ 1)
        (f := γ₁) (g := γ₂) (x := (0 : unitInterval))
        (hγ₁s.contMDiffAt.mdifferentiableAt (by simp)) ((hγ₂s 0).mdifferentiableAt (by simp))
      have h₇ : (show (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from
          mfderiv (𝓡∂ 1) I1 γ 0 (unitTau 0)) = (-(r / 2)) •
            (show (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from (0, unitTau (γ 0).2)) := by
        refine (DFunLike.congr_fun h₆ (unitTau 0)).trans (Prod.ext ?_ ?_)
        · exact d1.trans (smul_zero (-(r / 2)) (A := Fin (k + 1) → ℝ)).symm
        · exact d2
      refine (DFunLike.congr_fun h₅ (unitTau 0)).trans ?_
      refine (congrArg (mfderiv I1 I1 e0 (γ 0)) h₇).trans ?_
      exact (mfderiv I1 I1 e0 (γ 0)).map_smul _ _
    have e : ∀ z : V.carrier × unitInterval, z = ((a.1 : V), 1) →
        (show (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from
          mfderiv I1 I1 e0 z (0, unitTau z.2)) =
            mfderiv I1 I1 e0 (a.1, 1) (0, unitTau 1) := fun z hz => by
      subst hz
      rfl
    have hμa : μ a.1 = r / 2 := by
      rw [ha, hμT]
      change min ‖r • yv‖ 1 / 2 = r / 2
      rw [norm_smul, hy1, mul_one, Real.norm_of_nonneg hr0.le, min_eq_left hr1.le]
    rw [← h₁, heq.mfderiv_eq]
    refine h₄.trans ?_
    rw [e _ hγ0]
    change _ = (-μ a.1) • _
    rw [hμa]
  have hN : ∀ y : V', ∃ n : (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1),
      (∀ b, S.new b = y → n = Nn b) ∧ (∀ a, S.old a = y → n = No a) := by
    intro y
    have hni := S.new_isSmoothOpenEmbedding.isOpenEmbedding.injective
    have hoi := S.old_isSmoothOpenEmbedding.isOpenEmbedding.injective
    by_cases hy : ∃ b, S.new b = y
    · obtain ⟨b, rfl⟩ := hy
      exact ⟨Nn b, fun b' e => by rw [hni e], fun a e => hcomp a b e⟩
    have hy' : y ∈ range S.old ∪ range S.new := S.covers ▸ mem_univ y
    rcases hy' with ⟨a, rfl⟩ | ⟨b, e⟩
    · exact ⟨No a, fun b e => (hy ⟨b, e⟩).elim, fun a' e => by rw [hoi e]⟩
    · exact (hy ⟨b, e⟩).elim
  choose N hNn hNo using hN
  have hnew : ∀ b, N (S.new b) = Nn b := fun b => hNn _ b rfl
  have hNold : ∀ a, N (S.old a) = No a := fun a => hNo _ a rfl
  have hup_new : ∀ b, c.upper (S.new b) = g2 (b, 0) := fun b => by
    obtain ⟨x, y⟩ := b
    rw [τ.upper_new x y]
    exact congrArg τ.handle.rim (Prod.ext rfl (Subtype.ext (hkkv _ (h02 (x, y))).symm))
  have hNc : Continuous fun y : V' => (⟨c.upper y, N y⟩ : TangentBundle I1 c.total) := by
    refine continuous_iff_continuousAt.2 fun y => ?_
    have hy' : y ∈ range S.old ∪ range S.new := S.covers ▸ mem_univ y
    rcases hy' with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · refine (S.old_isSmoothOpenEmbedding.isOpenEmbedding.continuousAt_iff).1
        (Continuous.continuousAt ?_)
      have h₀ := continuous_timeDerivative (I := manifoldModel (k + 1)) (J := I1) hOo he0s 1
        (f := fun a : T.complement => (a.1 : V.carrier)) continuous_subtype_val h1O
      have h₁ := continuous_smul_tangent (J := I1) h₀
        (c := fun a : T.complement => -μ a.1) ((hμc.comp continuous_subtype_val).neg)
      refine h₁.congr fun a => ?_
      change _ = (⟨c.upper (S.old a), N (S.old a)⟩ : TangentBundle I1 c.total)
      rw [hup_old, hNold]
    · refine (S.new_isSmoothOpenEmbedding.isOpenEmbedding.continuousAt_iff).1
        (Continuous.continuousAt ?_)
      have h₀ := continuous_timeDerivative (I := IA) (J := I1) hO2o g2s 0
        (f := fun b : openUnitBall q × HandleSphere (m + 1) => b) continuous_id h02
      refine h₀.congr fun b => ?_
      change _ = (⟨c.upper (S.new b), N (S.new b)⟩ : TangentBundle I1 c.total)
      rw [hup_new, hnew]
  have hNcone : ∀ y : V', (show (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from N y) ∈
      posTangentConeAt (range I1) (extChartAt I1 (c.upper y) (c.upper y)) := by
    intro y
    have hy' : y ∈ range S.old ∪ range S.new := S.covers ▸ mem_univ y
    rcases hy' with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · have hg' : ContMDiffAt (𝓡∂ 1) I1 ∞ (fun τ' => e0 (a.1, τ')) 1 :=
        (he0s _ (h1O a)).comp (1 : unitInterval)
          (contMDiff_const.prodMk contMDiff_id :
            ContMDiff (𝓡∂ 1) I1 ∞ fun τ' : unitInterval =>
              ((a.1 : V.carrier), τ')).contMDiffAt
      have h := mem_inwardCone_of_interval (J := I1) (σ := -μ a.1) hg' (by
        filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < (μ a.1)⁻¹ from inv_pos.2 (hμp a))]
          with h hh
        change (1 : ℝ) + h * -μ a.1 ∈ Icc (0 : ℝ) 1
        have h₁ : h * μ a.1 ≤ 1 := by
          have := mul_le_mul_of_nonneg_right hh.2.le (hμp a).le
          rwa [inv_mul_cancel₀ (hμp a).ne'] at this
        have h₂ : 0 ≤ h * μ a.1 := mul_nonneg hh.1.le (hμp a).le
        constructor <;> nlinarith)
      have e : (show (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from
          mfderiv (𝓡∂ 1) I1 (fun τ' => e0 (a.1, τ')) 1
            (show EuclideanSpace ℝ (Fin 1) from -μ a.1 • unitTau 1)) = No a := by
        have h₃ := (mfderiv (𝓡∂ 1) I1 (fun τ' => e0 (a.1, τ')) 1).map_smul (-μ a.1) (unitTau 1)
        refine h₃.trans ?_
        change (-μ a.1) • _ = (-μ a.1) • _
        exact congrArg ((-μ a.1) • ·) (mfderiv_time_apply (I := manifoldModel (k + 1)) (J := I1)
          (g := e0) (a := (a.1 : V.carrier)) (t₀ := 1)
          ((he0s _ (h1O a)).mdifferentiableAt (by simp)) (unitTau 1))
      rw [hup_old, hNold, ← e]
      exact h
    · have hg' : ContMDiffAt (𝓡∂ 1) I1 ∞ (fun τ' => g2 (b, τ')) 0 :=
        (g2s _ (h02 b)).comp (0 : unitInterval)
          (contMDiff_const.prodMk contMDiff_id :
            ContMDiff (𝓡∂ 1) (IA.prod (𝓡∂ 1)) ∞ fun τ' : unitInterval => (b, τ')).contMDiffAt
      have h := mem_inwardCone_of_interval (J := I1) (σ := 1) hg' (by
        filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with h hh
        change (0 : ℝ) + h * 1 ∈ Icc (0 : ℝ) 1
        rw [zero_add, mul_one]
        exact ⟨hh.1.le, hh.2.le⟩)
      have e : (show (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from
          mfderiv (𝓡∂ 1) I1 (fun τ' => g2 (b, τ')) 0
            (show EuclideanSpace ℝ (Fin 1) from (1 : ℝ) • unitTau 0)) = Nn b := by
        rw [one_smul]
        exact mfderiv_time_apply (I := IA) (J := I1) (g := g2) (a := b) (t₀ := 0)
          ((g2s _ (h02 b)).mdifferentiableAt (by simp)) (unitTau 0)
      rw [hup_new, hnew, ← e]
      exact h
  have hus : ContMDiff (manifoldModel (k + 1)) I1 ∞ c.upper :=
    c.upper_isSmoothEmbedding.contMDiff
  have huinj : ∀ y, Injective (mfderiv (manifoldModel (k + 1)) I1 c.upper y) := fun y =>
    c.upper_isSmoothEmbedding.isImmersion.mfderiv_injective (by simp) y
  have hdtau0 : ∀ t₀ : unitInterval, unitTau t₀ ≠ 0 := fun t₀ e => by
    have h := dtau_unitTau t₀
    rw [e, map_zero] at h
    exact zero_ne_one h
  have hNr : ∀ y v, mfderiv (manifoldModel (k + 1)) I1 c.upper y v ≠ N y := by
    intro y v hv
    have hy' : y ∈ range S.old ∪ range S.new := S.covers ▸ mem_univ y
    rcases hy' with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · obtain ⟨w, hw⟩ := ((S.old_isSmoothOpenEmbedding.isLocalDiffeomorph
        a).mfderivToContinuousLinearEquiv (show (∞ : WithTop ℕ∞) ≠ 0 by simp)).surjective v
      have h₃ := mfderiv_comp (I := manifoldModel (k + 1)) (I' := manifoldModel (k + 1))
        (I'' := I1) a (g := c.upper) (f := S.old) (hus.contMDiffAt.mdifferentiableAt (by simp))
        ((S.old_isSmoothOpenEmbedding.isLocalDiffeomorph
          a).contMDiffAt.mdifferentiableAt (by simp))
      have e : c.upper ∘ S.old = fun a : T.complement => e0 (a.1, 1) := funext hup_old
      rw [e] at h₃
      have hval : ContMDiff (manifoldModel (k + 1)) (manifoldModel (k + 1)) ∞
          (Subtype.val : T.complement → V.carrier) := contMDiff_subtype_val
      have h₄ := mfderiv_comp (I := manifoldModel (k + 1)) (I' := I1) (I'' := I1) a (g := e0)
        (f := fun a : T.complement => ((a.1 : V.carrier), (1 : unitInterval)))
        ((he0s _ (h1O a)).mdifferentiableAt (by simp))
        ((hval.prodMk contMDiff_const).contMDiffAt.mdifferentiableAt (by simp))
      have h₅ := mfderiv_prodMk (I := manifoldModel (k + 1)) (I' := manifoldModel (k + 1))
        (I'' := 𝓡∂ 1) (f := fun a : T.complement => (a.1 : V.carrier))
        (g := fun _ : T.complement => (1 : unitInterval)) (x := a)
        (hval.contMDiffAt.mdifferentiableAt (by simp)) mdifferentiableAt_const
      set dv : Fin (k + 1) → ℝ := mfderiv (manifoldModel (k + 1)) (manifoldModel (k + 1))
        (fun a : T.complement => (a.1 : V.carrier)) a w with hdv
      have h₆ : (show (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from
          mfderiv (manifoldModel (k + 1)) I1
            (fun a : T.complement => ((a.1 : V.carrier), (1 : unitInterval))) a w) =
          (dv, 0) := by
        refine (DFunLike.congr_fun h₅ w).trans (Prod.ext rfl ?_)
        change mfderiv (manifoldModel (k + 1)) (𝓡∂ 1)
          (fun _ : T.complement => (1 : unitInterval)) a w = 0
        rw [mfderiv_const]
        rfl
      have h₇ : (show (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from
          mfderiv I1 I1 e0 (a.1, 1) (dv, 0)) =
            mfderiv I1 I1 e0 (a.1, 1) (0, (-μ a.1) • unitTau 1) := by
        have h₈ : (show (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from
            mfderiv I1 I1 e0 (a.1, 1) (dv, 0)) = No a := by
          refine (congrArg (mfderiv I1 I1 e0 (a.1, 1)) h₆).symm.trans ?_
          refine (DFunLike.congr_fun h₄ w).symm.trans ?_
          refine (DFunLike.congr_fun h₃ w).trans ?_
          change mfderiv (manifoldModel (k + 1)) I1 c.upper (S.old a)
            (mfderiv (manifoldModel (k + 1)) (manifoldModel (k + 1)) S.old a w) = _
          exact (congrArg (mfderiv (manifoldModel (k + 1)) I1 c.upper (S.old a)) hw).trans
            (hv.trans (hNold a))
        refine h₈.trans ?_
        change (-μ a.1) • _ = _
        refine ((mfderiv I1 I1 e0 (a.1, 1)).map_smul (-μ a.1)
          (show (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from
            (0, unitTau 1))).symm.trans ?_
        refine congrArg (mfderiv I1 I1 e0 (a.1, 1)) (Prod.ext ?_ rfl)
        exact smul_zero (-μ a.1) (A := Fin (k + 1) → ℝ)
      have h₉ := de0i _ (h1O a) h₇
      have h₁₀ : (0 : EuclideanSpace ℝ (Fin 1)) = (-μ a.1) • unitTau 1 :=
        congrArg (fun z : (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) => z.2) h₉
      exact smul_ne_zero (neg_ne_zero.2 (hμp a).ne') (hdtau0 1) h₁₀.symm
    · obtain ⟨w, hw⟩ := ((S.new_isSmoothOpenEmbedding.isLocalDiffeomorph
        b).mfderivToContinuousLinearEquiv (show (∞ : WithTop ℕ∞) ≠ 0 by simp)).surjective v
      have h₃ := mfderiv_comp (I := (𝓡 q).prod (𝓡 m)) (I' := manifoldModel (k + 1))
        (I'' := I1) b (g := c.upper) (f := S.new) (hus.contMDiffAt.mdifferentiableAt (by simp))
        ((S.new_isSmoothOpenEmbedding.isLocalDiffeomorph
          b).contMDiffAt.mdifferentiableAt (by simp))
      have e : c.upper ∘ S.new =
          fun b : openUnitBall q × HandleSphere (m + 1) => g2 (b, 0) := funext hup_new
      rw [e] at h₃
      have h₄ := mfderiv_comp (I := IA) (I' := IA.prod (𝓡∂ 1)) (I'' := I1) b (g := g2)
        (f := fun b : openUnitBall q × HandleSphere (m + 1) => (b, (0 : unitInterval)))
        ((g2s _ (h02 b)).mdifferentiableAt (by simp))
        ((contMDiff_id.prodMk contMDiff_const : ContMDiff IA (IA.prod (𝓡∂ 1)) ∞
          fun b : openUnitBall q × HandleSphere (m + 1) =>
            (b, (0 : unitInterval))).contMDiffAt.mdifferentiableAt (by simp))
      have h₅ := mfderiv_prod_left (I := IA) (I' := 𝓡∂ 1)
        (M := openUnitBall q × HandleSphere (m + 1)) (M' := unitInterval) (x₀ := b)
        (y₀ := (0 : unitInterval))
      set wv : EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin (m + 1 - 1)) := w with hwv
      have h₆ : (show (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from
          mfderiv (IA.prod (𝓡∂ 1)) I1 g2 (b, 0)
            (show (EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin (m + 1 - 1))) ×
              EuclideanSpace ℝ (Fin 1) from (wv, 0))) = Nn b := by
        have h₇ : (show (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from
            mfderiv IA I1 (fun b : openUnitBall q × HandleSphere (m + 1) => g2 (b, 0)) b wv) =
              mfderiv (IA.prod (𝓡∂ 1)) I1 g2 (b, 0)
                (show (EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin (m + 1 - 1))) ×
                  EuclideanSpace ℝ (Fin 1) from (wv, 0)) := by
          refine (DFunLike.congr_fun h₄ wv).trans ?_
          change mfderiv (IA.prod (𝓡∂ 1)) I1 g2 (b, 0)
            (mfderiv IA (IA.prod (𝓡∂ 1))
              (fun b : openUnitBall q × HandleSphere (m + 1) => (b, (0 : unitInterval))) b wv) = _
          rw [h₅]
          rfl
        refine h₇.symm.trans ?_
        refine (DFunLike.congr_fun h₃ w).trans ?_
        change mfderiv (manifoldModel (k + 1)) I1 c.upper (S.new b)
          (mfderiv ((𝓡 q).prod (𝓡 m)) (manifoldModel (k + 1)) S.new b w) = _
        exact (congrArg (mfderiv (manifoldModel (k + 1)) I1 c.upper (S.new b)) hw).trans
          (hv.trans (hnew b))
      have h₈ := dg2i b h₆
      have h₉ : (0 : EuclideanSpace ℝ (Fin 1)) = unitTau 0 := congrArg (fun z :
        (EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin (m + 1 - 1))) ×
          EuclideanSpace ℝ (Fin 1) => z.2) h₈
      exact hdtau0 0 h₉.symm
  refine ⟨N, hNc, hNcone, hNr, fun a ha => ?_⟩
  have hμa : μ a.1 = 1 / 2 := by
    change (dite _ _ _) / 2 = _
    rw [dite_eq_right ha]
  rw [hNold]
  change (-μ a.1) • _ = _
  rw [hμa]

end Collar

theorem exists_traceFraming (P : NormalMap.{u} ξ (k + 1)) {t : ℕ}
    (F : StableFraming (manifoldModel (k + 1)) (ξ.pullback P.map) t)
    (T : SurgeryTube P.manifold q m)
    (Φ' : closedBall (0 : EuclideanSpace ℝ (Fin q)) 1 →
      (((EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin (m + 1))) × (Fin ξ.amb → ℝ) ×
        (Fin t → ℝ)) →L[ℝ]
        ((Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) × (Fin ξ.rank → ℝ) × (Fin t → ℝ)))
    (hΦc' : Continuous Φ')
    (g : C(closedBall (0 : EuclideanSpace ℝ (Fin q)) 1, X))
    (hΦp' : ∀ x a w c, Φ' x (a, ξ.proj (g x) w, c) = Φ' x (a, w, c))
    (hΦb' : ∀ x, BijOn (Φ' x) {p | ξ.proj (g x) p.2.1 = p.2.1} univ)
    (hΦd' : ∀ (z : HandleSphere q) (v : EuclideanSpace ℝ (Fin (q - 1))) (a : ℝ)
      (e : EuclideanSpace ℝ (Fin (m + 1))) (w : Fin ξ.amb → ℝ) (c : Fin t → ℝ),
      Φ' (sphereToBall z) (((show EuclideanSpace ℝ (Fin q) from
          mfderiv (𝓡 (q - 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin q))
            ((↑) : HandleSphere q → EuclideanSpace ℝ (Fin q)) z v) + a • z.1, e), w, c) =
        (((F.toFun (T.toFun (z, 0))
            (mfderiv (tubeModel q m) (manifoldModel (k + 1)) T.toFun (z, 0) (v, e), w, c)).1,
          tcoordL (-a)),
          (F.toFun (T.toFun (z, 0))
            (mfderiv (tubeModel q m) (manifoldModel (k + 1)) T.toFun (z, 0) (v, e), w, c)).2))
    {B : CompactManifold.{u} (closedModel k)} {V' : CompactManifold.{u} (manifoldModel (k + 1))}
    (S : Surgery T V') (c : RelativeCobordism P.manifold V' B) (τ : SurgeryTrace T S c)
    (Ψ : C(P.manifold.carrier × unitInterval, X))
    (hΨ₁ : ∀ s v t', Ψ (T.toFun (s, v), t') = tubeMap P.map T g s v (clampBack t'))
    (hΨ₂ : ∀ y t', y ∉ range T.toFun → Ψ (y, t') = P.map y) :
    ∃ (ψ : C(c.total, X)) (GF : StableFraming (cobordismModel (k + 1)) (ξ.pullback ψ) t),
      (∀ a : τ.tube.complement, ψ (τ.handle.old a) = Ψ a.1) ∧
      (∀ d : openUnitBall q × openUnitBall (m + 1), ψ (τ.handle.disc d) = g (ballRetract d.1.1)) ∧
      ∀ e0 : P.manifold.carrier × unitInterval → c.total,
        (∀ a : τ.tube.complement, e0 a.1 = τ.handle.old a) →
        (∀ a : P.manifold.carrier × unitInterval,
          (show (cylinder P.manifold).carrier from a) ∈ τ.tube.complement →
            ContMDiffAt (cobordismModel (k + 1)) (cobordismModel (k + 1)) ∞ e0 a) →
        ∀ a : P.manifold.carrier × unitInterval,
          (show (cylinder P.manifold).carrier from a) ∈ τ.tube.complement →
          (∀ s v, a.1 = T.toFun (s, v) → 2 ≤ modelRadius (clampBack a.2) v) →
          Represents (cobordismModel (k + 1)) (cobordismModel (k + 1)) e0 a
            (GF.toFun (e0 a)) (cylinderFrame (η := ξ.pullback P.map) F a) := by
  have h : q + m = k + 1 := T.dim_eq
  have htube : ∀ (s : HandleSphere q) (r : ℝ) (hr : 0 ≤ r) (z : EuclideanSpace ℝ (Fin (m + 1)))
      (hz : ‖z‖ ≤ 1), r < 1 →
      Ψ (τ.tube.toFun (s, handlePoint r hr z hz)) =
        g (ballRetract (r • (s : EuclideanSpace ℝ (Fin q)))) := by
    intro s r hr z hz hr1
    set p := handlePoint r hr z hz with hp
    have h₁ : τ.tube.toFun (s, p) =
        (T.toFun (s, WithLp.toLp 2 (Fin.tail p.1)), collarTime (p.1 0) (p.2 0 rfl)) :=
      τ.tube_apply s p
    have hrad : radius p = r := radius_handlePoint r hr z hz
    have hmr : modelRadius (p.1 0) (WithLp.toLp 2 (Fin.tail p.1)) = r := by
      rw [modelRadius, ← radius_sq, Real.sqrt_sq (radius_nonneg p), hrad]
    have h0 : p.1 0 ≤ 2 := by
      have := (abs_le_modelRadius (p.1 0) (WithLp.toLp 2 (Fin.tail p.1))).1
      rw [hmr] at this
      linarith
    rw [h₁]
    refine (hΨ₁ _ _ _).trans ?_
    rw [clampBack_collarTime _ _ h0, tubeMap, hmr, ite_eq_left hr1.le]
  let gx : openUnitBall q × openUnitBall (m + 1) → X := fun d => g (ballRetract d.1.1)
  let gy : openUnitBall q × handleCollar (m + 1) → X := fun e => g (ballRetract e.1.1)
  have hgx : Continuous gx := g.continuous.comp
    (continuous_ballRetract.comp (continuous_subtype_val.comp continuous_fst))
  have hgy : Continuous gy := g.continuous.comp
    (continuous_ballRetract.comp (continuous_subtype_val.comp continuous_fst))
  have hnorm : ∀ x : openUnitBall q, ‖(x : EuclideanSpace ℝ (Fin q))‖ < 1 := fun x =>
    mem_ball_zero_iff.1 x.2
  have hmix : ∀ (a : τ.tube.complement) (x : openUnitBall q) (z : EuclideanSpace ℝ (Fin (m + 1)))
      (hz : ‖z‖ ≤ 1) (s : HandleSphere q),
      (x : EuclideanSpace ℝ (Fin q)) = ‖(x : EuclideanSpace ℝ (Fin q))‖ •
        (s : EuclideanSpace ℝ (Fin q)) →
      a.1 = τ.tube.toFun (s, handlePoint ‖(x : EuclideanSpace ℝ (Fin q))‖ (norm_nonneg _) z hz) →
      Ψ a.1 = g (ballRetract x.1) := by
    intro a x z hz s hx ha
    rw [ha, htube s _ _ z hz (hnorm x), ← hx]
  obtain ⟨ψ, hψo, hψd, hψr⟩ := exists_continuousMap_of_three
    τ.handle.old_isSmoothOpenEmbedding.isOpenEmbedding
    τ.handle.disc_isSmoothOpenEmbedding.isOpenEmbedding
    τ.handle.rim_isSmoothOpenEmbedding.isOpenEmbedding τ.handle.covers
    (f := fun a => Ψ a.1) (g := gx) (k := gy) (Ψ.continuous.comp continuous_subtype_val) hgx hgy
    (fun a d e => by
      obtain ⟨_, s, hx, ha⟩ := (τ.handle.old_eq_disc a d.1 d.2).1 e
      exact hmix a d.1 _ _ s hx ha)
    (fun a e' e => by
      obtain ⟨_, s, hx, ha⟩ := (τ.handle.old_eq_rim a e'.1 e'.2).1 e
      exact hmix a e'.1 _ _ s hx ha)
    (fun d e' e => by
      have := (τ.handle.disc_eq_rim d.1 e'.1 d.2 e'.2).1 e
      change g (ballRetract d.1.1) = g (ballRetract e'.1.1)
      rw [this.1])
  have hcore : ∀ z : P.manifold.carrier × unitInterval, z ∈ τ.tube.core ↔ ∃ s, z = (T.toFun (s, 0), 1) := by
    intro z
    have e : ∀ s : HandleSphere q, τ.tube.toFun (s, SmoothCobordism.halfSpaceOrigin (m + 1 + 1)) =
        (T.toFun (s, 0), 1) := fun s => by
      rw [τ.tube_apply]
      exact Prod.ext (by rfl) (collarTime_of_eq_zero _ le_rfl rfl)
    constructor
    · rintro ⟨s, rfl⟩
      exact ⟨s, e s⟩
    · rintro ⟨s, rfl⟩
      exact ⟨s, e s⟩
  have htp : ∀ (s : HandleSphere q) (r : ℝ) (hr : 0 ≤ r) (z : EuclideanSpace ℝ (Fin (m + 1)))
      (hz : ‖z‖ ≤ 1) (h₀ : 0 ≤ r * sigmaHeight z),
      τ.tube.toFun (s, handlePoint r hr z hz) =
        (T.toFun (s, r • sigmaFlat z), collarTime (r * sigmaHeight z) h₀) := by
    intro s r hr z hz h₀
    rw [τ.tube_apply]
    refine Prod.ext (congrArg T.toFun (Prod.ext rfl (PiLp.ext fun i => ?_))) rfl
    change r * (2 * z i / (1 + ‖z‖ ^ 2)) = r * (2 / (1 + ‖z‖ ^ 2) * z i)
    ring
  have hflat1 : ∀ z : EuclideanSpace ℝ (Fin (m + 1)), ‖z‖ = 1 →
      sigmaFlat z = z ∧ sigmaHeight z = 0 := by
    intro z hz
    constructor
    · rw [sigmaFlat, hz, show (2 : ℝ) / (1 + 1 ^ 2) = 1 by norm_num, one_smul]
    · rw [sigmaHeight, hz]
      norm_num
  have hheight : ∀ z : EuclideanSpace ℝ (Fin (m + 1)), ‖z‖ ≤ 1 → 0 ≤ sigmaHeight z := by
    intro z hz
    refine div_nonneg ?_ (one_add_norm_sq_pos _).le
    nlinarith [norm_nonneg z]
  set K3 := T.toFun '' (univ ×ˢ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 3) with hK3
  have hTo := T.isSmoothOpenEmbedding.isOpenEmbedding
  have hK3c : IsClosed K3 := ((isCompact_univ.prod (isCompact_closedBall _ _)).image
    hTo.continuous).isClosed
  let P1 : Opens (P.manifold.carrier × unitInterval) := ⟨{a | a.1 ∉ K3}, hK3c.isOpen_compl.preimage continuous_fst⟩
  have hradc : Continuous (tubeRadius (q := q) (m := m)) := by
    refine Real.continuous_sqrt.comp (((continuous_clampBack.comp continuous_snd).pow 2).add
      ((continuous_snd.comp continuous_fst).norm.pow 2))
  let P2 : Opens ((HandleSphere q × EuclideanSpace ℝ (Fin (m + 1))) × unitInterval) :=
    ⟨{w | 1 / 2 < tubeRadius w}, isOpen_lt continuous_const hradc⟩
  have hm1 : ∀ a : P1, (show (cylinder P.manifold).carrier from a.1) ∈ τ.tube.complement := by
    intro a ha
    obtain ⟨s, e⟩ := (hcore a.1).1 ha
    refine a.2 ⟨(s, 0), ⟨mem_univ _, mem_closedBall_self (by norm_num)⟩, ?_⟩
    exact (congrArg Prod.fst e).symm
  have hm2 : ∀ w : P2, (show (cylinder P.manifold).carrier from (T.toFun w.1.1, w.1.2)) ∈
      τ.tube.complement := by
    intro w hw
    obtain ⟨s, e⟩ := (hcore _).1 hw
    obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
    have h₁ := tube_injective T e₁
    have h₂ : tubeRadius w.1 = 0 := by
      have h₃ : clampBack w.1.2 = 0 := by
        rw [show w.1.2 = 1 from e₂, clampBack, collarBack]
        norm_num
      change √(clampBack w.1.2 ^ 2 + ‖w.1.1.2‖ ^ 2) = 0
      rw [h₃, show w.1.1.2 = 0 from congrArg Prod.snd h₁, norm_zero]
      norm_num
    have h₄ : 1 / 2 < tubeRadius w.1 := w.2
    rw [h₂] at h₄
    norm_num at h₄
  let j1 : P1 → c.total := fun a => τ.handle.old ⟨a.1, hm1 a⟩
  let j2 : P2 → c.total := fun w => τ.handle.old ⟨(T.toFun w.1.1, w.1.2), hm2 w⟩
  have hold := τ.handle.old_isSmoothOpenEmbedding
  have hdisc := τ.handle.disc_isSmoothOpenEmbedding
  have hrim := τ.handle.rim_isSmoothOpenEmbedding
  have l1 : IsLocalDiffeomorph (cobordismModel (k + 1)) (cobordismModel (k + 1)) ∞ j1 := fun a => by
    have h₁ : IsLocalDiffeomorphAt (cobordismModel (k + 1)) (cobordismModel (k + 1)) ∞
        (fun a : P1 => (show (cylinder P.manifold).carrier from a.1)) a :=
      isLocalDiffeomorphAt_val P1 a
    have h₂ := isLocalDiffeomorphAt_codRestrict h₁ τ.tube.complement hm1
    exact IsLocalDiffeomorphAt.comp (hf := h₂) (hg := hold.isLocalDiffeomorph _)
  have l2 : IsLocalDiffeomorph ((tubeModel q m).prod (𝓡∂ 1)) (cobordismModel (k + 1)) ∞
      j2 := fun w => by
    have h₁ : IsLocalDiffeomorphAt ((tubeModel q m).prod (𝓡∂ 1)) ((tubeModel q m).prod (𝓡∂ 1)) ∞
        (Subtype.val : P2 → _) w := isLocalDiffeomorphAt_val P2 w
    have h₀ : IsLocalDiffeomorphAt (𝓡∂ 1) (𝓡∂ 1) ∞ (id : unitInterval → unitInterval) w.1.2 :=
      (Diffeomorph.refl (𝓡∂ 1) unitInterval ∞).isLocalDiffeomorph _
    have h₂ := isLocalDiffeomorphAt_prodMap (T.isSmoothOpenEmbedding.isLocalDiffeomorph w.1.1) h₀
    have h₃ : IsLocalDiffeomorphAt ((tubeModel q m).prod (𝓡∂ 1)) (cobordismModel (k + 1)) ∞
        (fun w : P2 => (show (cylinder P.manifold).carrier from (T.toFun w.1.1, w.1.2))) w :=
      IsLocalDiffeomorphAt.comp (hf := h₁) (hg := h₂)
    have h₄ := isLocalDiffeomorphAt_codRestrict h₃ τ.tube.complement hm2
    exact IsLocalDiffeomorphAt.comp (hf := h₄) (hg := hold.isLocalDiffeomorph _)
  let ρ3 : openUnitBall q × openUnitBall (m + 1) →
      EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin (m + 1)) := fun d => (d.1.1, d.2.1)
  let ρ4 : openUnitBall q × handleCollar (m + 1) →
      EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin (m + 1)) := fun e => (e.1.1, rimPoint e.2)
  have ρ3s : ContMDiff ((𝓡 q).prod (𝓡 (m + 1)))
      𝓘(ℝ, EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin (m + 1))) ∞ ρ3 :=
    (contMDiff_subtype_val.comp contMDiff_fst).prodMk_space
      (contMDiff_subtype_val.comp contMDiff_snd)
  have ρ4s : ContMDiff ((𝓡 q).prod ((𝓡 (m + 1 - 1)).prod (𝓡∂ 1)))
      𝓘(ℝ, EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin (m + 1))) ∞ ρ4 :=
    (contMDiff_subtype_val.comp contMDiff_fst).prodMk_space
      (contMDiff_rimPoint.comp contMDiff_snd)
  have ρ3n : ∀ d, ‖(ρ3 d).2‖ ≤ 1 := fun d => (mem_ball_zero_iff.1 d.2.2).le
  have ρ4n : ∀ e, ‖(ρ4 e).2‖ ≤ 1 := fun e => norm_rimPoint_le _
  let G1 : (a : P1) → (((Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) × (Fin ξ.amb → ℝ) ×
      (Fin t → ℝ)) →L[ℝ]
      ((Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) × (Fin ξ.rank → ℝ) × (Fin t → ℝ) := fun a =>
    (cylinderFrame (η := ξ.pullback P.map) F a.1).comp
      ((show ((Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) →L[ℝ]
          (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from
        mfderiv (cobordismModel (k + 1)) (cobordismModel (k + 1))
          (Subtype.val : P1 → P.manifold.carrier × unitInterval) a).prodMap (ContinuousLinearMap.id ℝ _))
  let G2 : (w : P2) → (((EuclideanSpace ℝ (Fin (q - 1)) × EuclideanSpace ℝ (Fin (m + 1))) ×
      EuclideanSpace ℝ (Fin 1)) × (Fin ξ.amb → ℝ) × (Fin t → ℝ)) →L[ℝ]
      ((Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) × (Fin ξ.rank → ℝ) × (Fin t → ℝ) := fun w =>
    (tubeFrame (η := ξ.pullback P.map) F T Φ' w.1).comp
      ((show ((EuclideanSpace ℝ (Fin (q - 1)) × EuclideanSpace ℝ (Fin (m + 1))) ×
          EuclideanSpace ℝ (Fin 1)) →L[ℝ]
          (EuclideanSpace ℝ (Fin (q - 1)) × EuclideanSpace ℝ (Fin (m + 1))) ×
            EuclideanSpace ℝ (Fin 1) from
        mfderiv ((tubeModel q m).prod (𝓡∂ 1)) ((tubeModel q m).prod (𝓡∂ 1))
          (Subtype.val : P2 → _) w).prodMap (ContinuousLinearMap.id ℝ _))
  let G3 : (d : openUnitBall q × openUnitBall (m + 1)) →
      ((EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin (m + 1))) × (Fin ξ.amb → ℝ) ×
      (Fin t → ℝ)) →L[ℝ]
      ((Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) × (Fin ξ.rank → ℝ) × (Fin t → ℝ) := fun d =>
    (ballFrame (η := ξ.pullback P.map) Φ' (ρ3 d)).comp
      ((show (EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin (m + 1))) →L[ℝ]
          EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin (m + 1)) from
        mfderiv ((𝓡 q).prod (𝓡 (m + 1)))
          𝓘(ℝ, EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin (m + 1))) ρ3 d).prodMap
            (ContinuousLinearMap.id ℝ _))
  let G4 : (e : openUnitBall q × handleCollar (m + 1)) →
      ((EuclideanSpace ℝ (Fin q) × (EuclideanSpace ℝ (Fin (m + 1 - 1)) ×
        EuclideanSpace ℝ (Fin 1))) × (Fin ξ.amb → ℝ) × (Fin t → ℝ)) →L[ℝ]
      ((Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) × (Fin ξ.rank → ℝ) × (Fin t → ℝ) := fun e =>
    (ballFrame (η := ξ.pullback P.map) Φ' (ρ4 e)).comp
      ((show (EuclideanSpace ℝ (Fin q) × (EuclideanSpace ℝ (Fin (m + 1 - 1)) ×
            EuclideanSpace ℝ (Fin 1))) →L[ℝ]
          EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin (m + 1)) from
        mfderiv ((𝓡 q).prod ((𝓡 (m + 1 - 1)).prod (𝓡∂ 1)))
          𝓘(ℝ, EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin (m + 1))) ρ4 e).prodMap
            (ContinuousLinearMap.id ℝ _))
  have c1 : Continuous fun z : TangentBundle (cobordismModel (k + 1)) P1 ×
      (Fin ξ.amb → ℝ) × (Fin t → ℝ) =>
      G1 z.1.proj (show (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from z.1.2,
        z.2.1, z.2.2) :=
    continuous_pullFrame (A := Fin ξ.amb → ℝ) (C := Fin t → ℝ)
      (Subtype.val : P1 → P.manifold.carrier × unitInterval) contMDiff_subtype_val
      (cylinderFrame (η := ξ.pullback P.map) F) (continuous_cylinderFrame (η := ξ.pullback P.map) F)
  have c2 : Continuous fun z : TangentBundle ((tubeModel q m).prod (𝓡∂ 1)) P2 ×
      (Fin ξ.amb → ℝ) × (Fin t → ℝ) =>
      G2 z.1.proj (show (EuclideanSpace ℝ (Fin (q - 1)) × EuclideanSpace ℝ (Fin (m + 1))) ×
        EuclideanSpace ℝ (Fin 1) from z.1.2, z.2.1, z.2.2) :=
    continuous_pullFrame (A := Fin ξ.amb → ℝ) (C := Fin t → ℝ)
      (Subtype.val : P2 → _) contMDiff_subtype_val
      (tubeFrame (η := ξ.pullback P.map) F T Φ')
      (continuous_tubeFrame (η := ξ.pullback P.map) F T Φ' hΦc' hΦd')
  have c3 : Continuous fun z : TangentBundle ((𝓡 q).prod (𝓡 (m + 1)))
        (openUnitBall q × openUnitBall (m + 1)) × (Fin ξ.amb → ℝ) × (Fin t → ℝ) =>
      G3 z.1.proj (show EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin (m + 1)) from z.1.2,
        z.2.1, z.2.2) :=
    continuous_ballFrame (η := ξ.pullback P.map) Φ' hΦc' ρ3s ρ3n
  have c4 : Continuous fun z : TangentBundle ((𝓡 q).prod ((𝓡 (m + 1 - 1)).prod (𝓡∂ 1)))
        (openUnitBall q × handleCollar (m + 1)) × (Fin ξ.amb → ℝ) × (Fin t → ℝ) =>
      G4 z.1.proj (show EuclideanSpace ℝ (Fin q) × (EuclideanSpace ℝ (Fin (m + 1 - 1)) ×
        EuclideanSpace ℝ (Fin 1)) from z.1.2, z.2.1, z.2.2) :=
    continuous_ballFrame (η := ξ.pullback P.map) Φ' hΦc' ρ4s ρ4n
  have v1 : ∀ a : P1, Bijective (show ((Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) →L[ℝ]
      (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from
        mfderiv (cobordismModel (k + 1)) (cobordismModel (k + 1))
          (Subtype.val : P1 → P.manifold.carrier × unitInterval) a) := fun a =>
    bijective_mfderiv_val P1 a
  have v2 : ∀ w : P2, Bijective (show ((EuclideanSpace ℝ (Fin (q - 1)) ×
      EuclideanSpace ℝ (Fin (m + 1))) × EuclideanSpace ℝ (Fin 1)) →L[ℝ]
      (EuclideanSpace ℝ (Fin (q - 1)) × EuclideanSpace ℝ (Fin (m + 1))) ×
        EuclideanSpace ℝ (Fin 1) from
        mfderiv ((tubeModel q m).prod (𝓡∂ 1)) ((tubeModel q m).prod (𝓡∂ 1))
          (Subtype.val : P2 → _) w) := fun w =>
    bijective_mfderiv_val P2 w
  have v3 : ∀ d, Bijective (show (EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin (m + 1))) →L[ℝ]
      EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin (m + 1)) from
      mfderiv ((𝓡 q).prod (𝓡 (m + 1)))
        𝓘(ℝ, EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin (m + 1))) ρ3 d) := by
    intro d
    classical
    set inv : EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin (m + 1)) →
      openUnitBall q × openUnitBall (m + 1) :=
      fun p => (liftTo (openUnitBall q) d.1 Prod.fst p, liftTo (openUnitBall (m + 1)) d.2 Prod.snd p)
      with hinv
    have hi : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin (m + 1)))
        ((𝓡 q).prod (𝓡 (m + 1))) ∞ inv (ρ3 d) :=
      (contMDiffAt_liftTo _ _ contDiff_fst.contMDiff.contMDiffAt d.1.2).prodMk
        (contMDiffAt_liftTo _ _ contDiff_snd.contMDiff.contMDiffAt d.2.2)
    have hinj := injective_mfderiv_of_eventually (I := (𝓡 q).prod (𝓡 (m + 1)))
      (J := 𝓘(ℝ, EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin (m + 1)))) (f := ρ3)
      (g := inv) (y := d) (Eventually.of_forall fun z => by
        refine Prod.ext ?_ ?_
        · change (if h : z.1.1 ∈ openUnitBall q then (⟨z.1.1, h⟩ : openUnitBall q) else d.1) = z.1
          rw [dite_eq_left z.1.2]
        · change (if h : z.2.1 ∈ openUnitBall (m + 1) then (⟨z.2.1, h⟩ : openUnitBall (m + 1))
            else d.2) = z.2
          rw [dite_eq_left z.2.2])
      (hi.mdifferentiableAt (by simp)) (ρ3s.contMDiffAt.mdifferentiableAt (by simp))
    exact ⟨hinj, (LinearMap.injective_iff_surjective (f := (show (EuclideanSpace ℝ (Fin q) ×
        EuclideanSpace ℝ (Fin (m + 1))) →L[ℝ] EuclideanSpace ℝ (Fin q) ×
          EuclideanSpace ℝ (Fin (m + 1)) from
        mfderiv ((𝓡 q).prod (𝓡 (m + 1)))
          𝓘(ℝ, EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin (m + 1))) ρ3 d).toLinearMap)).1
            hinj⟩
  have v4 : ∀ e, Bijective (show (EuclideanSpace ℝ (Fin q) × (EuclideanSpace ℝ (Fin (m + 1 - 1)) ×
        EuclideanSpace ℝ (Fin 1))) →L[ℝ]
      EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin (m + 1)) from
      mfderiv ((𝓡 q).prod ((𝓡 (m + 1 - 1)).prod (𝓡∂ 1)))
        𝓘(ℝ, EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin (m + 1))) ρ4 e) := by
    intro e
    have hinj := injective_mfderiv_rim (q := q) (m := m) e
    have hd : finrank ℝ (EuclideanSpace ℝ (Fin q) × (EuclideanSpace ℝ (Fin (m + 1 - 1)) ×
        EuclideanSpace ℝ (Fin 1))) =
        finrank ℝ (EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin (m + 1))) := by
      simp only [finrank_prod, finrank_euclideanSpace_fin]
      omega
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := (show
        (EuclideanSpace ℝ (Fin q) × (EuclideanSpace ℝ (Fin (m + 1 - 1)) ×
          EuclideanSpace ℝ (Fin 1))) →L[ℝ]
        EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin (m + 1)) from
        mfderiv ((𝓡 q).prod ((𝓡 (m + 1 - 1)).prod (𝓡∂ 1)))
          𝓘(ℝ, EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin (m + 1))) ρ4 e).toLinearMap)
            hd).1 hinj⟩
  have htwist : ∀ (x : EuclideanSpace ℝ (Fin q)) (z : EuclideanSpace ℝ (Fin (m + 1))), ‖z‖ ≤ 1 →
      Bijective (handleTwist x z) := fun x z hz =>
    ⟨injective_handleTwist x hz, (LinearMap.injective_iff_surjective
      (f := (handleTwist x z).toLinearMap)).1 (injective_handleTwist x hz)⟩
  have hfar : ∀ (y : P.manifold) (τ' : unitInterval),
      (∀ s v, y = T.toFun (s, v) → 2 ≤ modelRadius (clampBack τ') v) → Ψ (y, τ') = P.map y := by
    intro y τ' hy
    by_cases hr : y ∈ range T.toFun
    · obtain ⟨⟨s, v⟩, e⟩ := hr
      rw [← e, hΨ₁, tubeMap_of_two_le _ _ _ (hy s v e.symm)]
    · exact hΨ₂ _ _ hr
  have p1 : ∀ (a : P1) ζ wa cc, G1 a (ζ, ξ.proj (ψ (j1 a)) wa, cc) = G1 a (ζ, wa, cc) := by
    intro a ζ wa cc
    have hψa : ψ (j1 a) = P.map a.1.1 := by
      refine (hψo _).trans (hfar a.1.1 a.1.2 fun s v e => ?_)
      have hv : 3 < ‖v‖ := by
        by_contra hv
        exact a.2 ⟨(s, v), ⟨mem_univ _, mem_closedBall_zero_iff.2 (not_lt.1 hv)⟩, e.symm⟩
      exact le_trans (by linarith) (abs_le_modelRadius _ _).2
    rw [hψa]
    have h₁ := F.apply_proj a.1.1
    change ∀ v w u, F.toFun a.1.1 (v, ξ.proj (P.map a.1.1) w, u) = F.toFun a.1.1 (v, w, u) at h₁
    change makeFrame _ _ _ (_, ξ.proj (P.map a.1.1) wa, cc) = makeFrame _ _ _ (_, wa, cc)
    exact Prod.ext (Prod.ext (congrArg (fun z : (Fin (k + 1) → ℝ) × (Fin ξ.rank → ℝ) ×
      (Fin t → ℝ) => z.1) (h₁ _ _ _)) rfl) (congrArg (fun z : (Fin (k + 1) → ℝ) ×
      (Fin ξ.rank → ℝ) × (Fin t → ℝ) => z.2) (h₁ _ _ _))
  have p2 : ∀ (w : P2) ζ wa cc, G2 w (ζ, ξ.proj (ψ (j2 w)) wa, cc) = G2 w (ζ, wa, cc) := by
    intro w ζ wa cc
    have hψw : ψ (j2 w) = tubeMap P.map T g w.1.1.1 w.1.1.2 (clampBack w.1.2) :=
      (hψo _).trans (hΨ₁ _ _ _)
    change tubeFrame (η := ξ.pullback P.map) F T Φ' w.1 (_, ξ.proj (ψ (j2 w)) wa, cc) =
      tubeFrame (η := ξ.pullback P.map) F T Φ' w.1 (_, wa, cc)
    rw [hψw]
    by_cases h₁ : tubeRadius w.1 ≤ 1
    · have h₁' : modelRadius (clampBack w.1.2) w.1.1.2 ≤ 1 := h₁
      rw [tubeMap, ite_eq_left h₁']
      unfold tubeFrame
      rw [ite_eq_left h₁]
      exact hΦp' _ _ _ _
    · have h₁' : ¬modelRadius (clampBack w.1.2) w.1.1.2 ≤ 1 := h₁
      rw [tubeMap, ite_eq_right h₁']
      unfold tubeFrame
      rw [ite_eq_right h₁]
      have h₂ := F.apply_proj (T.toFun (w.1.1.1, min (tubeRadius w.1 - 1) 1 • w.1.1.2))
      change ∀ v wa' u, F.toFun (T.toFun (w.1.1.1, min (tubeRadius w.1 - 1) 1 • w.1.1.2))
        (v, ξ.proj (P.map (T.toFun (w.1.1.1, min (tubeRadius w.1 - 1) 1 • w.1.1.2))) wa', u) =
        F.toFun (T.toFun (w.1.1.1, min (tubeRadius w.1 - 1) 1 • w.1.1.2)) (v, wa', u) at h₂
      exact Prod.ext (Prod.ext (congrArg (fun z : (Fin (k + 1) → ℝ) × (Fin ξ.rank → ℝ) ×
        (Fin t → ℝ) => z.1) (h₂ _ _ _)) rfl) (congrArg (fun z : (Fin (k + 1) → ℝ) ×
        (Fin ξ.rank → ℝ) × (Fin t → ℝ) => z.2) (h₂ _ _ _))
  have p3 : ∀ (d : openUnitBall q × openUnitBall (m + 1)) ζ wa cc,
      G3 d (ζ, ξ.proj (ψ (τ.handle.disc d)) wa, cc) = G3 d (ζ, wa, cc) := by
    intro d ζ wa cc
    rw [hψd]
    exact hΦp' _ _ _ _
  have p4 : ∀ (e : openUnitBall q × handleCollar (m + 1)) ζ wa cc,
      G4 e (ζ, ξ.proj (ψ (τ.handle.rim e)) wa, cc) = G4 e (ζ, wa, cc) := by
    intro e ζ wa cc
    rw [hψr]
    exact hΦp' _ _ _ _
  have b1 : ∀ a : P1, BijOn (G1 a) {p | ξ.proj (ψ (j1 a)) p.2.1 = p.2.1} univ := by
    intro a
    have hψa : ψ (j1 a) = P.map a.1.1 := by
      refine (hψo _).trans (hfar a.1.1 a.1.2 fun s v e => ?_)
      have hv : 3 < ‖v‖ := by
        by_contra hv
        exact a.2 ⟨(s, v), ⟨mem_univ _, mem_closedBall_zero_iff.2 (not_lt.1 hv)⟩, e.symm⟩
      exact le_trans (by linarith) (abs_le_modelRadius _ _).2
    rw [hψa]
    refine bijOn_comp_prodMap (v1 a) _ (bijOn_makeFrame ?_ _ (F.bijOn a.1.1))
    exact Prod.map_bijective.2 ⟨bijective_id, dtau_bijective _⟩
  have b2 : ∀ w : P2, BijOn (G2 w) {p | ξ.proj (ψ (j2 w)) p.2.1 = p.2.1} univ := by
    intro w
    have hψw : ψ (j2 w) = tubeMap P.map T g w.1.1.1 w.1.1.2 (clampBack w.1.2) :=
      (hψo _).trans (hΨ₁ _ _ _)
    refine bijOn_comp_prodMap (v2 w) _ ?_
    rw [hψw]
    by_cases h₁ : tubeRadius w.1 ≤ 1
    · have h₁' : modelRadius (clampBack w.1.2) w.1.1.2 ≤ 1 := h₁
      rw [tubeMap, ite_eq_left h₁']
      unfold tubeFrame
      rw [ite_eq_left h₁]
      exact bijOn_comp_prodMap (bijective_shellTurn h _ _) _ (hΦb' _)
    · have h₁' : ¬modelRadius (clampBack w.1.2) w.1.1.2 ≤ 1 := h₁
      rw [tubeMap, ite_eq_right h₁']
      unfold tubeFrame
      rw [ite_eq_right h₁]
      refine bijOn_makeFrame ?_ _ (F.bijOn _)
      exact Prod.map_bijective.2 ⟨bijective_tubeDerivative T _, dtau_bijective _⟩
  have b3 : ∀ d : openUnitBall q × openUnitBall (m + 1),
      BijOn (G3 d) {p | ξ.proj (ψ (τ.handle.disc d)) p.2.1 = p.2.1} univ := by
    intro d
    rw [hψd]
    exact bijOn_comp_prodMap (v3 d) _
      (bijOn_comp_prodMap (htwist _ _ (ρ3n d)) _ (hΦb' _))
  have b4 : ∀ e : openUnitBall q × handleCollar (m + 1),
      BijOn (G4 e) {p | ξ.proj (ψ (τ.handle.rim e)) p.2.1 = p.2.1} univ := by
    intro e
    rw [hψr]
    exact bijOn_comp_prodMap (v4 e) _
      (bijOn_comp_prodMap (htwist _ _ (ρ4n e)) _ (hΦb' _))
  have j1i : Injective j1 := fun a a' e => by
    have h₁ := hold.isOpenEmbedding.injective e
    exact Subtype.ext (congrArg Subtype.val h₁ :)
  have j2i : Injective j2 := fun w w' e => by
    have h₁ := congrArg Subtype.val (hold.isOpenEmbedding.injective e)
    obtain ⟨h₂, h₃⟩ := Prod.ext_iff.1 h₁
    exact Subtype.ext (Prod.ext (tube_injective T h₂) h₃)
  have c12 : ∀ (w : P2) (a : P1), j1 a = j2 w →
      ∀ Gp, Represents (cobordismModel (k + 1)) (cobordismModel (k + 1)) j1 a Gp (G1 a) →
        Represents ((tubeModel q m).prod (𝓡∂ 1)) (cobordismModel (k + 1)) j2 w Gp (G2 w) := by
    intro w a e Gp hGp
    have hval : (a.1 : P.manifold.carrier × unitInterval) = (T.toFun w.1.1, w.1.2) :=
      congrArg Subtype.val (hold.isOpenEmbedding.injective e)
    have hv : 3 < ‖w.1.1.2‖ := by
      by_contra hv
      refine a.2 ⟨w.1.1, ⟨mem_univ _, mem_closedBall_zero_iff.2 (not_lt.1 hv)⟩, ?_⟩
      exact (congrArg Prod.fst hval).symm
    have hr : 2 ≤ tubeRadius w.1 := le_trans (by linarith) (abs_le_modelRadius _ _).2
    classical
    set Φ0 : (HandleSphere q × EuclideanSpace ℝ (Fin (m + 1))) × unitInterval →
      P.manifold.carrier × unitInterval := Prod.map T.toFun id with hΦ0
    have hΦ0s : ContMDiff ((tubeModel q m).prod (𝓡∂ 1)) (cobordismModel (k + 1)) ∞ Φ0 :=
      T.isSmoothOpenEmbedding.isLocalDiffeomorph.contMDiff.prodMap contMDiff_id
    have hval' : ContMDiff ((tubeModel q m).prod (𝓡∂ 1)) ((tubeModel q m).prod (𝓡∂ 1)) ∞
        (Subtype.val : P2 → _) := contMDiff_subtype_val
    set κ : P2 → P1 := liftTo P1 a (fun w' => Φ0 w'.1) with hκ
    have hmem : Φ0 w.1 ∈ P1 := by
      rw [show Φ0 w.1 = a.1 from hval.symm]
      exact a.2
    have hκs : ContMDiffAt ((tubeModel q m).prod (𝓡∂ 1)) (cobordismModel (k + 1)) ∞ κ w :=
      contMDiffAt_liftTo _ _ (hΦ0s.comp hval').contMDiffAt hmem
    have hκv : ∀ᶠ w' in 𝓝 w, ((κ w' : P1) : P.manifold.carrier × unitInterval) = Φ0 w'.1 :=
      eventually_liftTo _ _ (hΦ0s.comp hval').continuous.continuousAt hmem
    have hκa : κ w = a := Subtype.ext (hκv.self_of_nhds.trans hval.symm)
    refine Represents.transfer (κ := κ) (j := j1) (Gy := G1 (κ w)) ?_ ?_
      ((l1 _).contMDiffAt.mdifferentiableAt (by simp)) (hκs.mdifferentiableAt (by simp)) ?_
    · rw [hκa]
      exact hGp
    · filter_upwards [hκv] with w' hw'
      exact congrArg τ.handle.old (Subtype.ext hw'.symm)
    · intro ζ wa cc
      have hvd : MDifferentiableAt (cobordismModel (k + 1)) (cobordismModel (k + 1))
          (Subtype.val : P1 → P.manifold.carrier × unitInterval) (κ w) :=
        (contMDiff_subtype_val (n := ∞)).contMDiffAt.mdifferentiableAt (by simp)
      have h₁ := mfderiv_comp (I := (tubeModel q m).prod (𝓡∂ 1)) (I' := cobordismModel (k + 1))
        (I'' := cobordismModel (k + 1)) w
        (g := (Subtype.val : P1 → P.manifold.carrier × unitInterval)) (f := κ) hvd
        (hκs.mdifferentiableAt (by simp))
      have h₂ := mfderiv_comp (I := (tubeModel q m).prod (𝓡∂ 1))
        (I' := (tubeModel q m).prod (𝓡∂ 1)) (I'' := cobordismModel (k + 1)) w
        (g := Φ0) (f := (Subtype.val : P2 → _))
        (hΦ0s.contMDiffAt.mdifferentiableAt (by simp))
        (hval'.contMDiffAt.mdifferentiableAt (by simp))
      have h₃ : (Subtype.val : P1 → P.manifold.carrier × unitInterval) ∘ κ =ᶠ[𝓝 w]
          Φ0 ∘ (Subtype.val : P2 → _) := hκv
      set ζ' : (EuclideanSpace ℝ (Fin (q - 1)) × EuclideanSpace ℝ (Fin (m + 1))) ×
          EuclideanSpace ℝ (Fin 1) :=
        mfderiv ((tubeModel q m).prod (𝓡∂ 1)) ((tubeModel q m).prod (𝓡∂ 1))
          (Subtype.val : P2 → _) w ζ with hζ'
      have h₄ : (show (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from
          mfderiv (cobordismModel (k + 1)) (cobordismModel (k + 1))
            (Subtype.val : P1 → P.manifold.carrier × unitInterval) (κ w)
              (mfderiv ((tubeModel q m).prod (𝓡∂ 1)) (cobordismModel (k + 1)) κ w ζ)) =
          (tubeDerivative T w.1.1 ζ'.1, ζ'.2) := by
        have h₅ := DFunLike.congr_fun (h₁.symm.trans (h₃.mfderiv_eq.trans h₂)) ζ
        refine h₅.trans ?_
        change mfderiv ((tubeModel q m).prod (𝓡∂ 1)) (cobordismModel (k + 1))
          (Prod.map T.toFun (id : unitInterval → unitInterval)) w.1 ζ' = _
        rw [show mfderiv ((tubeModel q m).prod (𝓡∂ 1)) (cobordismModel (k + 1))
              (Prod.map T.toFun (id : unitInterval → unitInterval)) w.1 = _ from
            mfderiv_prodMap (T.isSmoothOpenEmbedding.isLocalDiffeomorph.contMDiff.contMDiffAt
              |>.mdifferentiableAt (by simp)) mdifferentiableAt_id, mfderiv_id]
        rfl
      have h₆ : (κ w).1 = (T.toFun w.1.1, w.1.2) := hκv.self_of_nhds
      change cylinderFrame (η := ξ.pullback P.map) F (κ w).1
          (mfderiv (cobordismModel (k + 1)) (cobordismModel (k + 1))
            (Subtype.val : P1 → P.manifold.carrier × unitInterval) (κ w)
              (mfderiv ((tubeModel q m).prod (𝓡∂ 1)) (cobordismModel (k + 1)) κ w ζ), wa, cc) =
        tubeFrame (η := ξ.pullback P.map) F T Φ' w.1 (ζ', wa, cc)
      refine (congrArg (fun z => cylinderFrame (η := ξ.pullback P.map) F (κ w).1 (z, wa, cc))
        h₄).trans ?_
      rw [h₆]
      exact cylinderFrame_eq_tubeFrame (η := ξ.pullback P.map) F T Φ' w.1 hr ζ' wa cc
  have handle : ∀ {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
      {I : ModelWithCorners ℝ E H} {Y : Type} [TopologicalSpace Y] [ChartedSpace H Y]
      [IsManifold I ∞ Y]
      (ρ : Y → EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin (m + 1)))
      (hρ : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin (m + 1))) ∞ ρ)
      (hz : ∀ y, ‖(ρ y).2‖ ≤ 1) (jh : Y → c.total)
      (hjh : IsLocalDiffeomorph I (cobordismModel (k + 1)) ∞ jh)
      (hrel : ∀ (y : Y) (s : HandleSphere q) (hm : (show (cylinder P.manifold).carrier from
          τ.tube.toFun (s, handlePoint ‖(ρ y).1‖ (norm_nonneg _) (ρ y).2 (hz y))) ∈
          τ.tube.complement), (ρ y).1 ≠ 0 →
        (ρ y).1 = ‖(ρ y).1‖ • (s : EuclideanSpace ℝ (Fin q)) →
        τ.handle.old ⟨_, hm⟩ = jh y)
      (y : Y) (w : P2), j2 w = jh y → 1 / 2 < ‖(ρ y).1‖ → ‖(ρ y).1‖ < 1 →
        (T.toFun w.1.1, w.1.2) = ((T.toFun (normalizeTo w.1.1.1 (ρ y).1,
          ‖(ρ y).1‖ • sigmaFlat (ρ y).2), collarTime (‖(ρ y).1‖ * sigmaHeight (ρ y).2)
            (mul_nonneg (norm_nonneg _) (hheight _ (hz y)))) :
          P.manifold.carrier × unitInterval) →
      ∀ Gp, Represents ((tubeModel q m).prod (𝓡∂ 1)) (cobordismModel (k + 1)) j2 w Gp (G2 w) →
        Represents I (cobordismModel (k + 1)) jh y Gp
          ((ballFrame (η := ξ.pullback P.map) Φ' (ρ y)).comp
            ((show E →L[ℝ] EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin (m + 1)) from
              mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin (m + 1))) ρ
                y).prodMap (ContinuousLinearMap.id ℝ _))) := by
    intro E H _ _ _ I Y _ _ _ ρ hρ hz jh hjh hrel y w _ hx hx1 hw Gp hGp
    classical
    set s₀ := w.1.1.1 with hs₀
    set τκ : Y → unitInterval := fun y' => collarTime (‖(ρ y').1‖ * sigmaHeight (ρ y').2)
      (mul_nonneg (norm_nonneg _) (hheight _ (hz y'))) with hτκ
    have hnear : ∀ᶠ y' in 𝓝 y, 1 / 2 < ‖(ρ y').1‖ ∧ ‖(ρ y').1‖ < 1 := by
      have hc : Continuous fun y' => ‖(ρ y').1‖ := hρ.continuous.fst.norm
      exact (hc.continuousAt.eventually (lt_mem_nhds hx)).and
        (hc.continuousAt.eventually (gt_mem_nhds hx1))
    have hτs : ContMDiffAt I (𝓡∂ 1) ∞ τκ y := by
      refine contMDiffAt_interval ?_
      have hx0 : (ρ y).1 ≠ 0 := norm_ne_zero_iff.1 (by linarith : (0 : ℝ) < ‖(ρ y).1‖).ne'
      have hv : ContDiffAt ℝ ∞ (fun p : EuclideanSpace ℝ (Fin q) ×
          EuclideanSpace ℝ (Fin (m + 1)) => ‖p.1‖ * sigmaHeight p.2) (ρ y) := by
        refine (contDiffAt_fst.norm ℝ hx0).mul ?_
        have h₁ : ContDiff ℝ ∞ (sigmaHeight : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) :=
          (contDiff_const.sub (contDiff_norm_sq ℝ)).div
            (contDiff_const.add (contDiff_norm_sq ℝ)) fun z => (one_add_norm_sq_pos z).ne'
        exact h₁.contDiffAt.comp (ρ y) contDiffAt_snd
      have h₂ : ContDiffAt ℝ ∞ (fun v : ℝ => 1 - v / (2 * (1 + v)))
          (‖(ρ y).1‖ * sigmaHeight (ρ y).2) := by
        have h0 : 0 ≤ ‖(ρ y).1‖ * sigmaHeight (ρ y).2 :=
          mul_nonneg (norm_nonneg _) (hheight _ (hz y))
        exact contDiffAt_const.sub (contDiffAt_id.div
          (contDiffAt_const.mul (contDiffAt_const.add contDiffAt_id))
          (show (2 : ℝ) * (1 + ‖(ρ y).1‖ * sigmaHeight (ρ y).2) ≠ 0 by positivity))
      exact (h₂.comp (ρ y) hv).contMDiffAt.comp y hρ.contMDiffAt
    obtain ⟨U, hUo, hyU, hU⟩ : ∃ U : Set Y, IsOpen U ∧ y ∈ U ∧
        ∀ y' ∈ U, 1 / 2 < ‖(ρ y').1‖ ∧ ‖(ρ y').1‖ < 1 := by
      obtain ⟨U, hU, hUo, hyU⟩ := eventually_nhds_iff.1 hnear
      exact ⟨U, hUo, hyU, hU⟩
    let Y' : Opens Y := ⟨U, hUo⟩
    set y₀ : Y' := ⟨y, hyU⟩ with hy₀
    have hval : ContMDiff I I ∞ (Subtype.val : Y' → Y) := contMDiff_subtype_val
    set ρ' : Y' → EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin (m + 1)) :=
      fun y' => ρ y'.1 with hρ'
    set τ' : Y' → unitInterval := fun y' => τκ y'.1 with hτ'
    have hρ's : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin (m + 1))) ∞
        ρ' := hρ.comp hval
    have hτ's : ContMDiff I (𝓡∂ 1) ∞ τ' := fun y' => by
      refine contMDiffAt_interval ?_
      have hx' := (hU y'.1 y'.2).1
      have hx0 : (ρ y'.1).1 ≠ 0 :=
        norm_ne_zero_iff.1 (by linarith : (0 : ℝ) < ‖(ρ y'.1).1‖).ne'
      have hv : ContDiffAt ℝ ∞ (fun p : EuclideanSpace ℝ (Fin q) ×
          EuclideanSpace ℝ (Fin (m + 1)) => ‖p.1‖ * sigmaHeight p.2) (ρ y'.1) := by
        refine (contDiffAt_fst.norm ℝ hx0).mul ?_
        have h₁ : ContDiff ℝ ∞ (sigmaHeight : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) :=
          (contDiff_const.sub (contDiff_norm_sq ℝ)).div
            (contDiff_const.add (contDiff_norm_sq ℝ)) fun z => (one_add_norm_sq_pos z).ne'
        exact h₁.contDiffAt.comp (ρ y'.1) contDiffAt_snd
      have h₂ : ContDiffAt ℝ ∞ (fun v : ℝ => 1 - v / (2 * (1 + v)))
          (‖(ρ y'.1).1‖ * sigmaHeight (ρ y'.1).2) := by
        have h0 : 0 ≤ ‖(ρ y'.1).1‖ * sigmaHeight (ρ y'.1).2 :=
          mul_nonneg (norm_nonneg _) (hheight _ (hz _))
        exact contDiffAt_const.sub (contDiffAt_id.div
          (contDiffAt_const.mul (contDiffAt_const.add contDiffAt_id))
          (show (2 : ℝ) * (1 + ‖(ρ y'.1).1‖ * sigmaHeight (ρ y'.1).2) ≠ 0 by positivity))
      have h₃ := ((h₂.comp (ρ y'.1) hv).contMDiffAt (n := ∞)).comp y'
        (show ContMDiffAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin (m + 1))) ∞
          ρ' y' from hρ's.contMDiffAt)
      exact h₃
    have main := tubeFrame_eq_ballFrame (η := ξ.pullback P.map) F T Φ' (I := I) (Y := Y')
      (ρ := ρ') hρ's (fun y' => hz _) s₀ hτ's (fun y' => rfl) (y := y₀) hx.le hx1
    obtain ⟨hκs, hrad, hfr⟩ := main
    set κh : Y' → (HandleSphere q × EuclideanSpace ℝ (Fin (m + 1))) × unitInterval := fun y' =>
      ((normalizeTo s₀ (ρ' y').1, ‖(ρ' y').1‖ • sigmaFlat (ρ' y').2), τ' y') with hκh
    have hw' : w.1 = κh y₀ := by
      obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 hw
      exact Prod.ext (tube_injective T h₁) h₂
    have hκmem : κh y₀ ∈ P2 := by
      rw [← hw']
      exact w.2
    set κ : Y' → P2 := liftTo P2 w κh with hκ
    have hκsm : ContMDiffAt I ((tubeModel q m).prod (𝓡∂ 1)) ∞ κ y₀ :=
      contMDiffAt_liftTo _ _ hκs hκmem
    have hκv : ∀ᶠ y' in 𝓝 y₀, ((κ y' : P2) : (HandleSphere q ×
        EuclideanSpace ℝ (Fin (m + 1))) × unitInterval) = κh y' :=
      eventually_liftTo _ _ hκs.continuousAt hκmem
    have hκw : κ y₀ = w := Subtype.ext (hκv.self_of_nhds.trans hw'.symm)
    have hjκ : ∀ᶠ y' in 𝓝 y₀, jh y'.1 = j2 (κ y') := by
      filter_upwards [hκv] with y' hy'
      have hxy := (hU y'.1 y'.2).1
      have hr0 : (0 : ℝ) < ‖(ρ y'.1).1‖ := by linarith
      have hx0 : (ρ y'.1).1 ≠ 0 := norm_ne_zero_iff.1 hr0.ne'
      have hs : (ρ y'.1).1 = ‖(ρ y'.1).1‖ •
          (normalizeTo s₀ (ρ y'.1).1 : EuclideanSpace ℝ (Fin q)) :=
        (norm_smul_normalizeTo s₀ _).symm
      have h₁ := htp (normalizeTo s₀ (ρ y'.1).1) ‖(ρ y'.1).1‖ (norm_nonneg _) (ρ y'.1).2 (hz _)
        (mul_nonneg (norm_nonneg _) (hheight _ (hz _)))
      have h₂ : (T.toFun (κ y').1.1, (κ y').1.2) =
          (show P.manifold.carrier × unitInterval from
            τ.tube.toFun (normalizeTo s₀ (ρ y'.1).1,
              handlePoint ‖(ρ y'.1).1‖ (norm_nonneg _) (ρ y'.1).2 (hz _))) := by
        rw [hy']
        exact h₁.symm
      have hm : (show (cylinder P.manifold).carrier from
          τ.tube.toFun (normalizeTo s₀ (ρ y'.1).1,
            handlePoint ‖(ρ y'.1).1‖ (norm_nonneg _) (ρ y'.1).2 (hz _))) ∈ τ.tube.complement :=
        h₂ ▸ hm2 (κ y')
      rw [← hrel y'.1 _ hm hx0 hs]
      exact congrArg τ.handle.old (Subtype.ext h₂.symm)
    have hR : Represents I (cobordismModel (k + 1)) (fun y' : Y' => jh y'.1) y₀ Gp
        ((ballFrame (η := ξ.pullback P.map) Φ' (ρ' y₀)).comp
          ((show E →L[ℝ] EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin (m + 1)) from
            mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin (m + 1))) ρ'
              y₀).prodMap (ContinuousLinearMap.id ℝ _))) := by
      refine Represents.transfer (κ := κ) (j := j2) (Gy := G2 (κ y₀)) ?_ hjκ
        ((l2 _).contMDiffAt.mdifferentiableAt (by simp)) (hκsm.mdifferentiableAt (by simp)) ?_
      · rw [hκw]
        exact hGp
      · intro ζ wa cc
        have hvd : ContMDiff ((tubeModel q m).prod (𝓡∂ 1)) ((tubeModel q m).prod (𝓡∂ 1)) ∞
            (Subtype.val : P2 → _) := contMDiff_subtype_val
        have h₁ := mfderiv_comp (I := I) (I' := (tubeModel q m).prod (𝓡∂ 1))
          (I'' := (tubeModel q m).prod (𝓡∂ 1)) y₀ (g := (Subtype.val : P2 → _)) (f := κ)
          (hvd.contMDiffAt.mdifferentiableAt (by simp)) (hκsm.mdifferentiableAt (by simp))
        have h₃ : (Subtype.val : P2 → _) ∘ κ =ᶠ[𝓝 y₀] κh := hκv
        have h₄ := DFunLike.congr_fun (h₁.symm.trans h₃.mfderiv_eq) ζ
        have h₅ : (κ y₀).1 = κh y₀ := hκv.self_of_nhds
        refine Eq.trans ?_ (hfr ζ wa cc)
        change tubeFrame (η := ξ.pullback P.map) F T Φ' (κ y₀).1
          (mfderiv ((tubeModel q m).prod (𝓡∂ 1)) ((tubeModel q m).prod (𝓡∂ 1))
            (Subtype.val : P2 → _) (κ y₀)
              (mfderiv I ((tubeModel q m).prod (𝓡∂ 1)) κ y₀ ζ), wa, cc) = _
        rw [h₅]
        exact congrArg (fun z => tubeFrame (η := ξ.pullback P.map) F T Φ' (κh y₀) (z, wa, cc)) h₄
    have hv : MDifferentiableAt I I (Subtype.val : Y' → Y) y₀ :=
      hval.contMDiffAt.mdifferentiableAt (by simp)
    intro ζ wa cc
    obtain ⟨ζ', hζ'⟩ := (bijective_mfderiv_val (I := I) Y' y₀).surjective ζ
    have h₁ := mfderiv_comp (I := I) (I' := I) (I'' := cobordismModel (k + 1)) y₀
      (g := jh) (f := (Subtype.val : Y' → Y)) ((hjh _).contMDiffAt.mdifferentiableAt (by simp)) hv
    have h₂ := mfderiv_comp (I := I) (I' := I)
      (I'' := 𝓘(ℝ, EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin (m + 1)))) y₀
      (g := ρ) (f := (Subtype.val : Y' → Y)) (hρ.contMDiffAt.mdifferentiableAt (by simp)) hv
    have h₃ := hR ζ' wa cc
    have h₄ : (show (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from
        mfderiv I (cobordismModel (k + 1)) (fun y' : Y' => jh y'.1) y₀ ζ') =
        mfderiv I (cobordismModel (k + 1)) jh y ζ := by
      refine (DFunLike.congr_fun h₁ ζ').trans ?_
      exact congrArg (mfderiv I (cobordismModel (k + 1)) jh y) hζ'
    have h₅ : (show EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin (m + 1)) from
        mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin (m + 1))) ρ' y₀ ζ') =
        mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin (m + 1))) ρ y ζ := by
      refine (DFunLike.congr_fun h₂ ζ').trans ?_
      exact congrArg (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin q) ×
        EuclideanSpace ℝ (Fin (m + 1))) ρ y) hζ'
    rw [← h₄]
    refine h₃.trans ?_
    exact congrArg (fun z => ballFrame (η := ξ.pullback P.map) Φ' (ρ y) (z, wa, cc)) h₅
  have c23 : ∀ (d : openUnitBall q × openUnitBall (m + 1)) (w : P2),
      j2 w = τ.handle.disc d → 1 / 2 < ‖(ρ3 d).1‖ →
      (T.toFun w.1.1, w.1.2) = ((T.toFun (normalizeTo w.1.1.1 (ρ3 d).1,
        ‖(ρ3 d).1‖ • sigmaFlat (ρ3 d).2), collarTime (‖(ρ3 d).1‖ * sigmaHeight (ρ3 d).2)
          (mul_nonneg (norm_nonneg _) (hheight _ (ρ3n d)))) : P.manifold.carrier × unitInterval) →
      ∀ Gp, Represents ((tubeModel q m).prod (𝓡∂ 1)) (cobordismModel (k + 1)) j2 w Gp (G2 w) →
        Represents ((𝓡 q).prod (𝓡 (m + 1))) (cobordismModel (k + 1)) τ.handle.disc d Gp
          (G3 d) := by
    intro d w e hx hw Gp hGp
    refine handle ρ3 ρ3s ρ3n τ.handle.disc hdisc.isLocalDiffeomorph ?_ d w e hx
      (mem_ball_zero_iff.1 d.1.2) hw Gp hGp
    intro y s hm hx0 hs
    exact (τ.handle.old_eq_disc _ y.1 y.2).2 ⟨hx0, s, hs, rfl⟩
  have c24 : ∀ (d : openUnitBall q × handleCollar (m + 1)) (w : P2),
      j2 w = τ.handle.rim d → 1 / 2 < ‖(ρ4 d).1‖ →
      (T.toFun w.1.1, w.1.2) = ((T.toFun (normalizeTo w.1.1.1 (ρ4 d).1,
        ‖(ρ4 d).1‖ • sigmaFlat (ρ4 d).2), collarTime (‖(ρ4 d).1‖ * sigmaHeight (ρ4 d).2)
          (mul_nonneg (norm_nonneg _) (hheight _ (ρ4n d)))) : P.manifold.carrier × unitInterval) →
      ∀ Gp, Represents ((tubeModel q m).prod (𝓡∂ 1)) (cobordismModel (k + 1)) j2 w Gp (G2 w) →
        Represents ((𝓡 q).prod ((𝓡 (m + 1 - 1)).prod (𝓡∂ 1))) (cobordismModel (k + 1))
          τ.handle.rim d Gp (G4 d) := by
    intro d w e hx hw Gp hGp
    refine handle ρ4 ρ4s ρ4n τ.handle.rim hrim.isLocalDiffeomorph ?_ d w e hx
      (mem_ball_zero_iff.1 d.1.2) hw Gp hGp
    intro y s hm hx0 hs
    exact (τ.handle.old_eq_rim _ y.1 y.2).2 ⟨hx0, s, hs, rfl⟩
  have c34 : ∀ (e : openUnitBall q × handleCollar (m + 1))
      (d : openUnitBall q × openUnitBall (m + 1)), τ.handle.disc d = τ.handle.rim e →
      ∀ Gp, Represents ((𝓡 q).prod (𝓡 (m + 1))) (cobordismModel (k + 1)) τ.handle.disc d Gp
          (G3 d) →
        Represents ((𝓡 q).prod ((𝓡 (m + 1 - 1)).prod (𝓡∂ 1))) (cobordismModel (k + 1))
          τ.handle.rim e Gp (G4 e) := by
    intro e d hde Gp hGp
    classical
    obtain ⟨h₁, h₂⟩ := (τ.handle.disc_eq_rim d.1 e.1 d.2 e.2).1 hde
    set κ : openUnitBall q × handleCollar (m + 1) → openUnitBall q × openUnitBall (m + 1) :=
      fun e' => (e'.1, liftTo (openUnitBall (m + 1)) d.2 (fun e'' => rimPoint e''.2) e') with hκ
    have hR : ContMDiff ((𝓡 q).prod ((𝓡 (m + 1 - 1)).prod (𝓡∂ 1)))
        𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) ∞
        (fun e'' : openUnitBall q × handleCollar (m + 1) => rimPoint e''.2) :=
      contMDiff_rimPoint.comp contMDiff_snd
    have hmem : rimPoint e.2 ∈ openUnitBall (m + 1) := by
      rw [← h₂]
      exact d.2.2
    have hκs : ContMDiffAt ((𝓡 q).prod ((𝓡 (m + 1 - 1)).prod (𝓡∂ 1)))
        ((𝓡 q).prod (𝓡 (m + 1))) ∞ κ e :=
      contMDiffAt_fst.prodMk (contMDiffAt_liftTo _ _ hR.contMDiffAt hmem)
    have hκv : ∀ᶠ e' in 𝓝 e, ((κ e').2 : EuclideanSpace ℝ (Fin (m + 1))) = rimPoint e'.2 :=
      eventually_liftTo _ _ hR.continuous.continuousAt hmem
    have hκd : κ e = d := Prod.ext h₁.symm (Subtype.ext (hκv.self_of_nhds.trans h₂.symm))
    refine Represents.transfer (κ := κ) (j := τ.handle.disc) (Gy := G3 (κ e)) ?_ ?_
      ((hdisc.isLocalDiffeomorph _).contMDiffAt.mdifferentiableAt (by simp))
      (hκs.mdifferentiableAt (by simp)) ?_
    · rw [hκd]
      exact hGp
    · filter_upwards [hκv] with e' he'
      exact ((τ.handle.disc_eq_rim _ _ _ _).2 ⟨rfl, he'⟩).symm
    · intro ζ wa cc
      have h₃ := mfderiv_comp (I := (𝓡 q).prod ((𝓡 (m + 1 - 1)).prod (𝓡∂ 1)))
        (I' := (𝓡 q).prod (𝓡 (m + 1)))
        (I'' := 𝓘(ℝ, EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin (m + 1)))) e
        (g := ρ3) (f := κ) (ρ3s.contMDiffAt.mdifferentiableAt (by simp))
        (hκs.mdifferentiableAt (by simp))
      have h₄ : ρ3 ∘ κ =ᶠ[𝓝 e] ρ4 := by
        filter_upwards [hκv] with e' he'
        exact Prod.ext rfl he'
      have h₅ := DFunLike.congr_fun (h₃.symm.trans h₄.mfderiv_eq) ζ
      have h₆ : ρ3 (κ e) = ρ4 e := h₄.self_of_nhds
      change ballFrame (η := ξ.pullback P.map) Φ' (ρ3 (κ e))
        (mfderiv ((𝓡 q).prod (𝓡 (m + 1)))
          𝓘(ℝ, EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin (m + 1))) ρ3 (κ e)
            (mfderiv ((𝓡 q).prod ((𝓡 (m + 1 - 1)).prod (𝓡∂ 1)))
              ((𝓡 q).prod (𝓡 (m + 1))) κ e ζ), wa, cc) = _
      rw [h₆]
      exact congrArg (fun z => ballFrame (η := ξ.pullback P.map) Φ' (ρ4 e) (z, wa, cc)) h₅
  set I1 := cobordismModel (k + 1) with hI1
  have hfromold : ∀ (w : P2) (x : openUnitBall q) (z : EuclideanSpace ℝ (Fin (m + 1)))
      (hz : ‖z‖ ≤ 1) (s : HandleSphere q), (x : EuclideanSpace ℝ (Fin q)) ≠ 0 →
      (x : EuclideanSpace ℝ (Fin q)) = ‖(x : EuclideanSpace ℝ (Fin q))‖ •
        (s : EuclideanSpace ℝ (Fin q)) →
      (show P.manifold.carrier × unitInterval from (T.toFun w.1.1, w.1.2)) =
        τ.tube.toFun (s, handlePoint ‖(x : EuclideanSpace ℝ (Fin q))‖ (norm_nonneg _) z hz) →
      1 / 2 < ‖(x : EuclideanSpace ℝ (Fin q))‖ ∧
        (show P.manifold.carrier × unitInterval from (T.toFun w.1.1, w.1.2)) =
          (T.toFun (normalizeTo w.1.1.1 (x : EuclideanSpace ℝ (Fin q)),
              ‖(x : EuclideanSpace ℝ (Fin q))‖ • sigmaFlat z),
            collarTime (‖(x : EuclideanSpace ℝ (Fin q))‖ * sigmaHeight z)
              (mul_nonneg (norm_nonneg _) (hheight _ hz))) := by
    intro w x z hz s hx0 hs e
    set r := ‖(x : EuclideanSpace ℝ (Fin q))‖ with hr
    have hr0 : 0 < r := norm_pos_iff.2 hx0
    have hr1 : r < 1 := mem_ball_zero_iff.1 x.2
    have h₁ := e.trans (htp s r (norm_nonneg _) z hz
      (mul_nonneg (norm_nonneg _) (hheight _ hz)))
    obtain ⟨h₂, h₃⟩ := Prod.ext_iff.1 h₁
    have h₄ := tube_injective T h₂
    have hσ1 : sigmaHeight z ≤ 1 := by
      rw [sigmaHeight, div_le_one (one_add_norm_sq_pos _)]
      nlinarith [sq_nonneg ‖z‖]
    have hv0 : 0 ≤ r * sigmaHeight z := mul_nonneg hr0.le (hheight _ hz)
    have hrad : tubeRadius w.1 = r := by
      have h₅ : clampBack w.1.2 = r * sigmaHeight z := by
        rw [show w.1.2 = _ from h₃]
        exact clampBack_collarTime _ hv0
          (le_trans (mul_le_of_le_one_right hr0.le hσ1) (by linarith))
      have h₆ : w.1.1.2 = r • sigmaFlat z := congrArg Prod.snd h₄
      change √(clampBack w.1.2 ^ 2 + ‖w.1.1.2‖ ^ 2) = r
      have h₇ : ‖sigmaFlat z‖ ^ 2 = 1 - sigmaHeight z ^ 2 := by
        have h₈ := (one_add_norm_sq_pos z).ne'
        rw [sigmaFlat, norm_smul, Real.norm_of_nonneg (div_nonneg zero_le_two
          (one_add_norm_sq_pos _).le), sigmaHeight, mul_pow]
        field_simp
        ring
      rw [h₅, h₆, norm_smul, Real.norm_of_nonneg hr0.le]
      simp only [mul_pow]
      rw [h₇, show r ^ 2 * sigmaHeight z ^ 2 + r ^ 2 * (1 - sigmaHeight z ^ 2) = r ^ 2 by ring,
        Real.sqrt_sq hr0.le]
    have hs' : normalizeTo w.1.1.1 (x : EuclideanSpace ℝ (Fin q)) = s := by
      conv_lhs => rw [hs]
      exact normalizeTo_smul _ s hr0
    refine ⟨?_, ?_⟩
    · have : 1 / 2 < tubeRadius w.1 := w.2
      rwa [hrad] at this
    · rw [hs']
      exact h₁
  have key : ∀ p : c.total, ∃ Gp : (((Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) ×
      (Fin ξ.amb → ℝ) × (Fin t → ℝ)) →L[ℝ]
      ((Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) × (Fin ξ.rank → ℝ) × (Fin t → ℝ),
      (∀ a, j1 a = p → Represents I1 I1 j1 a Gp (G1 a)) ∧
      (∀ w, j2 w = p → Represents ((tubeModel q m).prod (𝓡∂ 1)) I1 j2 w Gp (G2 w)) ∧
      (∀ d, τ.handle.disc d = p →
        Represents ((𝓡 q).prod (𝓡 (m + 1))) I1 τ.handle.disc d Gp (G3 d)) ∧
      (∀ e, τ.handle.rim e = p →
        Represents ((𝓡 q).prod ((𝓡 (m + 1 - 1)).prod (𝓡∂ 1))) I1 τ.handle.rim e Gp (G4 e)) := by
    intro p
    have hoi := hold.isOpenEmbedding.injective
    have old12 : ∀ a w, j1 a = j2 w → 3 < ‖w.1.1.2‖ := by
      intro a w e
      have hval : (a.1 : P.manifold.carrier × unitInterval) = (T.toFun w.1.1, w.1.2) :=
        congrArg Subtype.val (hoi e)
      by_contra hv
      refine a.2 ⟨w.1.1, ⟨mem_univ _, mem_closedBall_zero_iff.2 (not_lt.1 hv)⟩, ?_⟩
      exact (congrArg Prod.fst hval).symm
    have no13 : ∀ a d, j1 a = τ.handle.disc d → False := by
      intro a d e
      obtain ⟨_, s, _, ha⟩ := (τ.handle.old_eq_disc _ d.1 d.2).1 e
      have h₁ := ha.trans (htp s _ (norm_nonneg _) _ (ρ3n d)
        (mul_nonneg (norm_nonneg _) (hheight _ (ρ3n d))))
      refine a.2 ⟨(s, ‖(d.1 : EuclideanSpace ℝ (Fin q))‖ • sigmaFlat d.2.1),
        ⟨mem_univ _, mem_closedBall_zero_iff.2 ?_⟩, (congrArg Prod.fst h₁).symm⟩
      have h₂ : ‖sigmaFlat (d.2 : EuclideanSpace ℝ (Fin (m + 1)))‖ ≤ 2 := by
        have h₃ := one_add_norm_sq_pos (d.2 : EuclideanSpace ℝ (Fin (m + 1)))
        rw [sigmaFlat, norm_smul, Real.norm_of_nonneg (div_nonneg zero_le_two h₃.le),
          div_mul_eq_mul_div, div_le_iff₀ h₃]
        nlinarith [(ρ3n d), norm_nonneg (d.2 : EuclideanSpace ℝ (Fin (m + 1)))]
      rw [norm_smul, norm_norm]
      have h₄ : ‖(d.1 : EuclideanSpace ℝ (Fin q))‖ ≤ 1 := (mem_ball_zero_iff.1 d.1.2).le
      calc ‖(d.1 : EuclideanSpace ℝ (Fin q))‖ * ‖sigmaFlat (d.2 : EuclideanSpace ℝ (Fin (m + 1)))‖
          ≤ 1 * 2 := mul_le_mul h₄ h₂ (norm_nonneg _) zero_le_one
        _ ≤ 3 := by norm_num
    have no14 : ∀ a e, j1 a = τ.handle.rim e → False := by
      intro a d e
      obtain ⟨_, s, _, ha⟩ := (τ.handle.old_eq_rim _ d.1 d.2).1 e
      have h₁ := ha.trans (htp s _ (norm_nonneg _) _ (ρ4n d)
        (mul_nonneg (norm_nonneg _) (hheight _ (ρ4n d))))
      refine a.2 ⟨(s, ‖(d.1 : EuclideanSpace ℝ (Fin q))‖ • sigmaFlat (rimPoint d.2)),
        ⟨mem_univ _, mem_closedBall_zero_iff.2 ?_⟩, (congrArg Prod.fst h₁).symm⟩
      have h₂ : ‖sigmaFlat (rimPoint d.2)‖ ≤ 2 := by
        have h₃ := one_add_norm_sq_pos (rimPoint d.2)
        rw [sigmaFlat, norm_smul, Real.norm_of_nonneg (div_nonneg zero_le_two h₃.le),
          div_mul_eq_mul_div, div_le_iff₀ h₃]
        nlinarith [norm_rimPoint_le d.2, norm_nonneg (rimPoint d.2)]
      rw [norm_smul, norm_norm]
      have h₄ : ‖(d.1 : EuclideanSpace ℝ (Fin q))‖ ≤ 1 := (mem_ball_zero_iff.1 d.1.2).le
      calc ‖(d.1 : EuclideanSpace ℝ (Fin q))‖ * ‖sigmaFlat (rimPoint d.2)‖
          ≤ 1 * 2 := mul_le_mul h₄ h₂ (norm_nonneg _) zero_le_one
        _ ≤ 3 := by norm_num
    by_cases h2 : ∃ w, j2 w = p
    · obtain ⟨w, hw⟩ := h2
      obtain ⟨Gp, hGp, _⟩ := represents_push (l2 w) (G2 w)
      refine ⟨Gp, fun a ha => ?_, fun w' hw' => ?_, fun d hd => ?_, fun e he => ?_⟩
      · obtain ⟨G', hG', _⟩ := represents_push (l1 a) (G1 a)
        have h₁ := c12 w a (ha.trans hw.symm) G' hG'
        have h₂ : G' = Gp := Represents.unique (l2 w) h₁ hGp
        exact h₂ ▸ hG'
      · have h₁ : w' = w := j2i (hw'.trans hw.symm)
        subst h₁
        exact hGp
      · have e₀ : j2 w = τ.handle.disc d := hw.trans hd.symm
        obtain ⟨hx0, s, hs, ha⟩ := (τ.handle.old_eq_disc _ d.1 d.2).1 e₀
        obtain ⟨hx, hw'⟩ := hfromold w d.1 d.2.1 (ρ3n d) s hx0 hs ha
        exact c23 d w e₀ hx hw' Gp hGp
      · have e₀ : j2 w = τ.handle.rim e := hw.trans he.symm
        obtain ⟨hx0, s, hs, ha⟩ := (τ.handle.old_eq_rim _ e.1 e.2).1 e₀
        obtain ⟨hx, hw'⟩ := hfromold w e.1 (rimPoint e.2) (ρ4n e) s hx0 hs ha
        exact c24 e w e₀ hx hw' Gp hGp
    by_cases h3 : ∃ d, τ.handle.disc d = p
    · obtain ⟨d, hd⟩ := h3
      obtain ⟨Gp, hGp, _⟩ := represents_push (hdisc.isLocalDiffeomorph d) (G3 d)
      refine ⟨Gp, fun a ha => (no13 a d (ha.trans hd.symm)).elim,
        fun w hw => (h2 ⟨w, hw⟩).elim, fun d' hd' => ?_, fun e he => ?_⟩
      · have h₁ : d' = d := hdisc.isOpenEmbedding.injective (hd'.trans hd.symm)
        subst h₁
        exact hGp
      · exact c34 e d (hd.trans he.symm) Gp hGp
    by_cases h4 : ∃ e, τ.handle.rim e = p
    · obtain ⟨e, he⟩ := h4
      obtain ⟨Gp, hGp, _⟩ := represents_push (hrim.isLocalDiffeomorph e) (G4 e)
      refine ⟨Gp, fun a ha => (no14 a e (ha.trans he.symm)).elim,
        fun w hw => (h2 ⟨w, hw⟩).elim, fun d hd => (h3 ⟨d, hd⟩).elim, fun e' he' => ?_⟩
      have h₁ : e' = e := hrim.isOpenEmbedding.injective (he'.trans he.symm)
      subst h₁
      exact hGp
    by_cases h1 : ∃ a, j1 a = p
    · obtain ⟨a, ha⟩ := h1
      obtain ⟨Gp, hGp, _⟩ := represents_push (l1 a) (G1 a)
      refine ⟨Gp, fun a' ha' => ?_, fun w hw => (h2 ⟨w, hw⟩).elim,
        fun d hd => (h3 ⟨d, hd⟩).elim, fun e he => (h4 ⟨e, he⟩).elim⟩
      have h₁ : a' = a := j1i (ha'.trans ha.symm)
      subst h₁
      exact hGp
    exact ⟨0, fun a ha => (h1 ⟨a, ha⟩).elim, fun w hw => (h2 ⟨w, hw⟩).elim,
      fun d hd => (h3 ⟨d, hd⟩).elim, fun e he => (h4 ⟨e, he⟩).elim⟩
  choose G r1 r2 r3 r4 using key
  have R1 : ∀ a, Represents I1 I1 j1 a (G (j1 a)) (G1 a) := fun a => r1 _ a rfl
  have R2 : ∀ w, Represents ((tubeModel q m).prod (𝓡∂ 1)) I1 j2 w (G (j2 w)) (G2 w) :=
    fun w => r2 _ w rfl
  have R3 : ∀ d, Represents ((𝓡 q).prod (𝓡 (m + 1))) I1 τ.handle.disc d
      (G (τ.handle.disc d)) (G3 d) := fun d => r3 _ d rfl
  have R4 : ∀ e, Represents ((𝓡 q).prod ((𝓡 (m + 1 - 1)).prod (𝓡∂ 1))) I1 τ.handle.rim e
      (G (τ.handle.rim e)) (G4 e) := fun e => r4 _ e rfl
  have hcover : ∀ p : c.total, p ∈ range j1 ∨ p ∈ range j2 ∨ p ∈ range τ.handle.disc ∨
      p ∈ range τ.handle.rim := by
    intro p
    have hp : p ∈ range τ.handle.old ∪ range τ.handle.disc ∪ range τ.handle.rim :=
      τ.handle.covers ▸ mem_univ p
    rcases hp with (⟨a, rfl⟩ | ⟨d, rfl⟩) | ⟨e, rfl⟩
    swap
    · exact Or.inr (Or.inr (Or.inl ⟨d, rfl⟩))
    swap
    · exact Or.inr (Or.inr (Or.inr ⟨e, rfl⟩))
    set y : P.manifold.carrier × unitInterval := a.1 with hy
    by_cases hK : y.1 ∈ K3
    swap
    · exact Or.inl ⟨⟨y, hK⟩, congrArg τ.handle.old (Subtype.ext rfl)⟩
    obtain ⟨⟨s, v⟩, ⟨_, _⟩, hsv⟩ := hK
    by_cases hr : 1 / 2 < modelRadius (clampBack y.2) v
    · refine Or.inr (Or.inl ⟨⟨((s, v), y.2), hr⟩, ?_⟩)
      exact congrArg τ.handle.old (Subtype.ext (Prod.ext hsv rfl))
    rw [not_lt] at hr
    have hτ : (2 : ℝ) / 3 ≤ y.2 := by
      by_contra hτ
      rw [clampBack_of_le _ (not_le.1 hτ).le] at hr
      have := (abs_le_modelRadius 2 v).1
      linarith
    have hb : clampBack y.2 = collarBack y.2 := by
      rw [clampBack, max_eq_left hτ]
    have hv0 : 0 ≤ clampBack y.2 := clampBack_nonneg _
    set z₀ : ManifoldHalfSpace (m + 2) := ⟨Fin.cons (clampBack y.2) v.ofLp, fun i hi => by
      obtain rfl : i = 0 := Fin.ext hi
      exact hv0⟩ with hz₀
    have htube : (show P.manifold.carrier × unitInterval from τ.tube.toFun (s, z₀)) = y := by
      rw [τ.tube_apply]
      refine Prod.ext ?_ ?_
      · exact (congrArg T.toFun (Prod.ext rfl (by rfl))).trans hsv
      · change collarTime (clampBack y.2) hv0 = y.2
        have h₁ : (1 : ℝ) / 2 < y.2 := by linarith
        have h₂ : collarTime (clampBack y.2) hv0 =
            collarTime (collarBack y.2) (collarBack_nonneg _ h₁) := by
          congr 1
        exact h₂.trans (collarTime_collarBack y.2 h₁ _)
    have hrad : radius z₀ = modelRadius (clampBack y.2) v := by
      have h₁ := radius_sq z₀
      rw [modelRadius, ← Real.sqrt_sq (radius_nonneg z₀), h₁]
      rfl
    have hr0 : radius z₀ ≠ 0 := by
      intro h0
      have hzero : ∀ i, z₀.1 i = 0 := fun i => by
        have h₃ : WithLp.toLp 2 z₀.1 = 0 := norm_eq_zero.1 h0
        exact congrFun (congrArg WithLp.ofLp h₃) i
      refine a.2 ((hcore y).2 ⟨s, ?_⟩)
      refine htube.symm.trans ?_
      rw [τ.tube_apply]
      exact Prod.ext (congrArg T.toFun (Prod.ext rfl (PiLp.ext fun i => hzero i.succ)))
        (collarTime_of_eq_zero _ (z₀.2 0 rfl) (hzero 0))
    have hrpos : 0 < radius z₀ := lt_of_le_of_ne (radius_nonneg _) hr0.symm
    have hxn : ‖radius z₀ • (s : EuclideanSpace ℝ (Fin q))‖ = radius z₀ := by
      rw [norm_smul, norm_coe_handleSphere, mul_one, Real.norm_of_nonneg hrpos.le]
    set x : openUnitBall q := ⟨radius z₀ • (s : EuclideanSpace ℝ (Fin q)),
      mem_ball_zero_iff.2 (by rw [hxn, hrad]; linarith)⟩ with hx
    have hx0 : (x : EuclideanSpace ℝ (Fin q)) ≠ 0 :=
      norm_ne_zero_iff.1 (show ‖radius z₀ • (s : EuclideanSpace ℝ (Fin q))‖ ≠ 0 by
        rw [hxn]
        exact hr0)
    have hxs : (x : EuclideanSpace ℝ (Fin q)) = ‖(x : EuclideanSpace ℝ (Fin q))‖ •
        (s : EuclideanSpace ℝ (Fin q)) := by
      change radius z₀ • _ = ‖radius z₀ • (s : EuclideanSpace ℝ (Fin q))‖ • _
      rw [hxn]
    have hzn : ‖stereo z₀‖ ≤ 1 := norm_stereo_le z₀
    have ha : (show P.manifold.carrier × unitInterval from a.1) =
        τ.tube.toFun (s, handlePoint ‖(x : EuclideanSpace ℝ (Fin q))‖ (norm_nonneg _)
          (stereo z₀) hzn) := by
      refine htube.symm.trans (congrArg (fun w => (show P.manifold.carrier × unitInterval from
        τ.tube.toFun (s, w))) ?_)
      refine (handlePoint_radius_stereo z₀ hr0 (radius_nonneg _) hzn).symm.trans ?_
      have e₁ : radius z₀ = ‖(x : EuclideanSpace ℝ (Fin q))‖ := hxn.symm
      simp only [e₁]
    by_cases hz1 : ‖stereo z₀‖ < 1
    · refine Or.inr (Or.inr (Or.inl ⟨(x, ⟨stereo z₀, mem_ball_zero_iff.2 hz1⟩), ?_⟩))
      exact ((τ.handle.old_eq_disc a x ⟨stereo z₀, mem_ball_zero_iff.2 hz1⟩).2
        ⟨hx0, s, hxs, ha⟩).symm
    have hz2 : ‖stereo z₀‖ = 1 := le_antisymm hzn (not_lt.1 hz1)
    have hsph : stereo z₀ ∈ sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 :=
      mem_sphere_zero_iff_norm.2 hz2
    set e₀ : handleCollar (m + 1) := ⟨(⟨stereo z₀, hsph⟩, 0),
      show (0 : ℝ) < 1 / 2 by norm_num⟩ with he₀
    have hrp : rimPoint e₀ = stereo z₀ := by
      change (1 - (0 : ℝ)) • stereo z₀ = stereo z₀
      rw [sub_zero, one_smul]
    refine Or.inr (Or.inr (Or.inr ⟨(x, e₀), ?_⟩))
    refine ((τ.handle.old_eq_rim a x e₀).2 ⟨hx0, s, hxs, ?_⟩).symm
    refine ha.trans ?_
    have e₁ : stereo z₀ = rimPoint e₀ := hrp.symm
    simp only [e₁]
    rfl
  have hGc : Continuous fun z : TangentBundle I1 c.total × (Fin ξ.amb → ℝ) × (Fin t → ℝ) =>
      G z.1.proj (show (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from z.1.2, z.2.1, z.2.2) := by
    refine continuous_iff_continuousAt.2 fun z => ?_
    rcases hcover z.1.proj with ⟨a, ha⟩ | ⟨w, hw⟩ | ⟨d, hd⟩ | ⟨e, he⟩
    · exact continuousAt_of_represents l1 c1 R1 a z ha.symm
    · exact continuousAt_of_represents l2 c2 R2 w z hw.symm
    · exact continuousAt_of_represents hdisc.isLocalDiffeomorph c3 R3 d z hd.symm
    · exact continuousAt_of_represents hrim.isLocalDiffeomorph c4 R4 e z he.symm
  have transport : ∀ {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
      {I : ModelWithCorners ℝ E H} {Y : Type u} [TopologicalSpace Y] [ChartedSpace H Y]
      {jj : Y → c.total} {y : Y}
      (_ : IsLocalDiffeomorphAt I I1 ∞ jj y)
      (Gy : (E × (Fin ξ.amb → ℝ) × (Fin t → ℝ)) →L[ℝ]
        ((Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) × (Fin ξ.rank → ℝ) × (Fin t → ℝ))
      (_ : Represents I I1 jj y (G (jj y)) Gy)
      (_ : ∀ ζ wa cc, Gy (ζ, ξ.proj (ψ (jj y)) wa, cc) = Gy (ζ, wa, cc))
      (_ : BijOn Gy {p | ξ.proj (ψ (jj y)) p.2.1 = p.2.1} univ),
      (∀ v wa cc, G (jj y) (v, ξ.proj (ψ (jj y)) wa, cc) = G (jj y) (v, wa, cc)) ∧
        BijOn (G (jj y)) {p | ξ.proj (ψ (jj y)) p.2.1 = p.2.1} univ := by
    intro E H _ _ _ I Y _ _ jj y hjj Gy hR hp hb
    obtain ⟨Gp, hGp, L, hL, e⟩ := represents_push hjj Gy
    have h₁ : G (jj y) = Gp := Represents.unique hjj hR hGp
    refine ⟨fun v wa cc => ?_, ?_⟩
    · rw [h₁, e]
      exact hp _ _ _
    · rw [h₁, e]
      exact bijOn_comp_prodMap hL _ hb
  have transport0 : ∀ {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
      {I : ModelWithCorners ℝ E H} {Y : Type} [TopologicalSpace Y] [ChartedSpace H Y]
      {jj : Y → c.total} {y : Y}
      (_ : IsLocalDiffeomorphAt I I1 ∞ jj y)
      (Gy : (E × (Fin ξ.amb → ℝ) × (Fin t → ℝ)) →L[ℝ]
        ((Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) × (Fin ξ.rank → ℝ) × (Fin t → ℝ))
      (_ : Represents I I1 jj y (G (jj y)) Gy)
      (_ : ∀ ζ wa cc, Gy (ζ, ξ.proj (ψ (jj y)) wa, cc) = Gy (ζ, wa, cc))
      (_ : BijOn Gy {p | ξ.proj (ψ (jj y)) p.2.1 = p.2.1} univ),
      (∀ v wa cc, G (jj y) (v, ξ.proj (ψ (jj y)) wa, cc) = G (jj y) (v, wa, cc)) ∧
        BijOn (G (jj y)) {p | ξ.proj (ψ (jj y)) p.2.1 = p.2.1} univ := by
    intro E H _ _ _ I Y _ _ jj y hjj Gy hR hp hb
    obtain ⟨Gp, hGp, L, hL, e⟩ := represents_push hjj Gy
    have h₁ : G (jj y) = Gp := Represents.unique hjj hR hGp
    refine ⟨fun v wa cc => ?_, ?_⟩
    · rw [h₁, e]
      exact hp _ _ _
    · rw [h₁, e]
      exact bijOn_comp_prodMap hL _ hb
  have hgood : ∀ p : c.total,
      (∀ v wa cc, G p (v, ξ.proj (ψ p) wa, cc) = G p (v, wa, cc)) ∧
        BijOn (G p) {z | ξ.proj (ψ p) z.2.1 = z.2.1} univ := by
    intro p
    rcases hcover p with ⟨a, rfl⟩ | ⟨w, rfl⟩ | ⟨d, rfl⟩ | ⟨e, rfl⟩
    · exact transport (l1 a) (G1 a) (R1 a) (p1 a) (b1 a)
    · exact transport0 (l2 w) (G2 w) (R2 w) (p2 w) (b2 w)
    · exact transport0 (hdisc.isLocalDiffeomorph d) (G3 d) (R3 d) (p3 d) (b3 d)
    · exact transport0 (hrim.isLocalDiffeomorph e) (G4 e) (R4 e) (p4 e) (b4 e)
  let GF : StableFraming (cobordismModel (k + 1)) (ξ.pullback ψ) t :=
    { toFun := G
      continuous := hGc
      apply_proj := fun p v wa cc => (hgood p).1 v wa cc
      bijOn := fun p => (hgood p).2 }
  refine ⟨ψ, GF, hψo, hψd, fun e0 he0 he0s => ?_⟩
  set I1 := cobordismModel (k + 1) with hI1
  set O : Set (P.manifold.carrier × unitInterval) :=
    {a | (show (cylinder P.manifold).carrier from a) ∈ τ.tube.complement} with hO
  change ∀ a ∈ O, (∀ s v, a.1 = T.toFun (s, v) → 2 ≤ modelRadius (clampBack a.2) v) →
    Represents I1 I1 e0 a (G (e0 a)) (cylinderFrame (η := ξ.pullback P.map) F a)
  have he0s : ∀ a ∈ O, ContMDiffAt I1 I1 ∞ e0 a := he0s
  intro a ha hr
  by_cases hK : a.1 ∈ K3
  swap
  · set b : P1 := ⟨a, hK⟩ with hb
    have hj : j1 b = e0 a := (he0 ⟨a, hm1 b⟩).symm
    intro ζ wa cc
    have hvd := bijective_mfderiv_val (I := I1) P1 b
    obtain ⟨ζ', hζ'⟩ := hvd.surjective ζ
    have h₁ := mfderiv_comp (I := I1) (I' := I1) (I'' := I1) b (g := e0)
      (f := (Subtype.val : P1 → P.manifold.carrier × unitInterval))
      ((he0s a ha).mdifferentiableAt (by simp))
      ((contMDiff_subtype_val (n := ∞)).contMDiffAt.mdifferentiableAt (by simp))
    have e : (e0 ∘ (Subtype.val : P1 → P.manifold.carrier × unitInterval)) = j1 :=
      funext fun y => he0 ⟨y.1, hm1 y⟩
    rw [e] at h₁
    have h₂ := R1 b ζ' wa cc
    rw [hj] at h₂
    have h₃ : (show (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from
        mfderiv I1 I1 j1 b ζ') = mfderiv I1 I1 e0 a ζ :=
      (DFunLike.congr_fun h₁ ζ').trans (congrArg (mfderiv I1 I1 e0 a) hζ')
    refine Eq.trans ?_ (h₂.trans ?_)
    · exact congrArg (fun z => G (e0 a) (z, wa, cc)) h₃.symm
    · exact congrArg (fun z => cylinderFrame (η := ξ.pullback P.map) F a (z, wa, cc)) hζ'
  · obtain ⟨⟨s, v⟩, ⟨_, _⟩, hsv⟩ := hK
    have hr2 : 2 ≤ modelRadius (clampBack a.2) v := hr s v hsv.symm
    have hw : 1 / 2 < tubeRadius ((s, v), a.2) := lt_of_lt_of_le (by norm_num) hr2
    set w : P2 := ⟨((s, v), a.2), hw⟩ with hwd
    have hΦa : (Prod.map T.toFun id ((s, v), a.2) : P.manifold.carrier × unitInterval) = a :=
      Prod.ext hsv rfl
    have hj : j2 w = e0 a := by
      rw [show e0 a = τ.handle.old ⟨a, ha⟩ from he0 ⟨a, ha⟩]
      exact congrArg τ.handle.old (Subtype.ext hΦa)
    intro ζ wa cc
    have hdT : Surjective (show ((EuclideanSpace ℝ (Fin (q - 1)) ×
        EuclideanSpace ℝ (Fin (m + 1))) × EuclideanSpace ℝ (Fin 1)) →
        (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from
        fun z => (tubeDerivative T (s, v) z.1, z.2)) := fun y => by
      obtain ⟨u, hu⟩ := (bijective_tubeDerivative T (s, v)).surjective y.1
      exact ⟨(u, y.2), Prod.ext hu rfl⟩
    obtain ⟨ζ₂, hζ₂⟩ := hdT ζ
    obtain ⟨ζ', hζ'⟩ := (bijective_mfderiv_val (I := (tubeModel q m).prod (𝓡∂ 1)) P2 w).surjective
      ζ₂
    have hΦs : ContMDiff ((tubeModel q m).prod (𝓡∂ 1)) I1 ∞
        (Prod.map T.toFun (id : unitInterval → unitInterval)) :=
      T.isSmoothOpenEmbedding.isLocalDiffeomorph.contMDiff.prodMap contMDiff_id
    have hvs : ContMDiff ((tubeModel q m).prod (𝓡∂ 1)) ((tubeModel q m).prod (𝓡∂ 1)) ∞
        (Subtype.val : P2 → _) := contMDiff_subtype_val
    have h₁ := mfderiv_comp (I := (tubeModel q m).prod (𝓡∂ 1))
      (I' := (tubeModel q m).prod (𝓡∂ 1)) (I'' := I1) w
      (g := Prod.map T.toFun (id : unitInterval → unitInterval)) (f := (Subtype.val : P2 → _))
      (hΦs.contMDiffAt.mdifferentiableAt (by simp)) (hvs.contMDiffAt.mdifferentiableAt (by simp))
    have h₂ := mfderiv_comp (I := (tubeModel q m).prod (𝓡∂ 1)) (I' := I1) (I'' := I1) w
      (g := e0) (f := Prod.map T.toFun (id : unitInterval → unitInterval) ∘
        (Subtype.val : P2 → _))
      (show MDifferentiableAt I1 I1 e0 (Prod.map T.toFun id w.1) by
        rw [show Prod.map T.toFun id w.1 = a from hΦa]
        exact (he0s a ha).mdifferentiableAt (by simp))
      ((hΦs.comp hvs).contMDiffAt.mdifferentiableAt (by simp))
    have e : (e0 ∘ (Prod.map T.toFun (id : unitInterval → unitInterval) ∘
        (Subtype.val : P2 → _))) = j2 := funext fun y => he0 ⟨_, hm2 y⟩
    rw [e] at h₂
    have h₃ : (show (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from
        mfderiv ((tubeModel q m).prod (𝓡∂ 1)) I1
          (Prod.map T.toFun (id : unitInterval → unitInterval) ∘ (Subtype.val : P2 → _)) w ζ') =
        ζ := by
      refine (DFunLike.congr_fun h₁ ζ').trans (Eq.trans ?_ hζ₂)
      refine (congrArg (mfderiv ((tubeModel q m).prod (𝓡∂ 1)) I1
        (Prod.map T.toFun (id : unitInterval → unitInterval)) w.1) hζ').trans ?_
      rw [show mfderiv ((tubeModel q m).prod (𝓡∂ 1)) I1
            (Prod.map T.toFun (id : unitInterval → unitInterval)) w.1 = _ from
          mfderiv_prodMap (T.isSmoothOpenEmbedding.isLocalDiffeomorph.contMDiff.contMDiffAt
            |>.mdifferentiableAt (by simp)) mdifferentiableAt_id, mfderiv_id]
      rfl
    have h₄ : (show (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from
        mfderiv ((tubeModel q m).prod (𝓡∂ 1)) I1 j2 w ζ') = mfderiv I1 I1 e0 a ζ := by
      refine (DFunLike.congr_fun h₂ ζ').trans ?_
      refine (congrArg (mfderiv I1 I1 e0 (Prod.map T.toFun id w.1)) h₃).trans ?_
      have e' : ∀ z : P.manifold.carrier × unitInterval, z = a →
          ∀ u : (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1),
            (show (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from mfderiv I1 I1 e0 z u) =
              mfderiv I1 I1 e0 a u := fun z hz u => by
        subst hz
        rfl
      exact e' _ hΦa _
    have h₅ := R2 w ζ' wa cc
    rw [hj] at h₅
    have h₆ := cylinderFrame_eq_tubeFrame (η := ξ.pullback P.map) F T Φ' w.1 hr2 ζ₂ wa cc
    refine Eq.trans ?_ (h₅.trans ?_)
    · exact congrArg (fun z => G (e0 a) (z, wa, cc)) h₄.symm
    · refine (congrArg (fun z => tubeFrame (η := ξ.pullback P.map) F T Φ' w.1 (z, wa, cc))
        hζ').trans (h₆.symm.trans ?_)
      have e₁ : ((tubeDerivative T w.1.1 ζ₂.1, ζ₂.2) :
          (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) = ζ := hζ₂
      have e₂ : (T.toFun w.1.1, w.1.2) = a := hΦa
      rw [e₁, e₂]
      rfl

theorem exists_surgery_of_inImmersionClass_product (P : NormalMap.{u} ξ (k + 1))
    (α : SphereDatum P.map q) (T : SurgeryTube P.manifold q m)
    (hT : InImmersionClass P.framing α T.toFun) :
    ∃ (j : ℕ) (V' : CompactManifold.{u} (manifoldModel (k + 1))) (φ' : C(V', X))
      (F' : StableFraming (manifoldModel (k + 1)) (ξ.pullback φ') (P.stab + j))
      (B : CompactManifold.{u} (closedModel k)) (s : Surgery T V')
      (c : RelativeCobordism P.manifold V' B) (τ : SurgeryTrace T s c)
      (G : NormalBordism P ⟨V', φ', P.stab + j, F'⟩ c) (β : SphereDatum P.map q)
      (L : (Fin j → ℝ) ≃L[ℝ] (Fin j → ℝ)),
      0 < LinearMap.det (L.toLinearEquiv : (Fin j → ℝ) →ₗ[ℝ] Fin j → ℝ) ∧
      α.Homotopic β ∧ (∀ z, β.sphere z = T.toFun (z, 0)) ∧
        (∀ x, β.disc x = G.map (τ.coreDisc x)) ∧
        (∀ a : T.complement, a.1 ∉ range T.toFun → φ' (s.old a) = P.map a.1 ∧
          ∀ (v : Fin (k + 1) → ℝ) (w : Fin ξ.amb → ℝ) (c₁ : Fin P.stab → ℝ) (c₂ : Fin j → ℝ),
            F'.toFun (s.old a)
                (mfderiv (manifoldModel (k + 1)) (manifoldModel (k + 1)) s.old a v, w,
                  appendStab P.stab j (c₁, c₂)) =
              ((P.framing.toFun a.1 (v, w, c₁)).1, (P.framing.toFun a.1 (v, w, c₁)).2.1,
                appendStab P.stab j ((P.framing.toFun a.1 (v, w, c₁)).2.2, L c₂))) ∧
        (∃ (j₀ : ℕ) (e : P.stab + j₀ = G.stab), ∀ a : τ.tube.complement,
          (∀ s v, a.1.1 = T.toFun (s, v) → 2 ≤ modelRadius (clampBack a.1.2) v) →
            G.map (τ.handle.old a) = P.map a.1.1 ∧
              Represents (cobordismModel (k + 1)) (cobordismModel (k + 1)) τ.handle.old a
                (show (((Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) × (Fin ξ.amb → ℝ) ×
                    (Fin G.stab → ℝ)) →L[ℝ] ((Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) ×
                    (Fin ξ.rank → ℝ) × (Fin G.stab → ℝ) from
                  G.framing.toFun (τ.handle.old a))
                (cylinderFrame (η := ξ.pullback P.map) (e ▸ P.framing.stabilize j₀) a.1)) ∧
        (∀ (x : P.manifold)
          (hx : (show (cylinder P.manifold).carrier from (x, 0)) ∈ τ.tube.complement),
          (show (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from G.inward x) =
            mfderiv (cobordismModel (k + 1)) (cobordismModel (k + 1)) τ.handle.old ⟨_, hx⟩
              (show (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from (0, unitTau 0))) ∧
        ∀ a : T.complement, a.1 ∉ range T.toFun →
          ∀ hx : (show (cylinder P.manifold).carrier from (a.1, 1)) ∈ τ.tube.complement,
          (show (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from G.inward' (s.old a)) =
            (-(1 / 2) : ℝ) • (show (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from
              mfderiv (cobordismModel (k + 1)) (cobordismModel (k + 1)) τ.handle.old ⟨_, hx⟩
                (show (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from (0, unitTau 1))) := by
  obtain ⟨_, β, hαβ, hβs, j, Φ, hΦc, hΦp, hΦb, hΦd⟩ := hT
  have h : q + m = k + 1 := T.dim_eq
  let g := β.disc
  have hg : ∀ z : HandleSphere q, g (sphereToBall z) = P.map (T.toFun (z, 0)) := fun z => by
    rw [← hβs]
    exact β.disc_sphere z
  let t := P.stab + j
  let F : StableFraming (manifoldModel (k + 1)) (ξ.pullback P.map) t := P.framing.stabilize j
  let conv : ((Fin (k + 1) → ℝ) × (Fin ξ.rank → ℝ) × (Fin (P.stab + 1 + j) → ℝ)) ≃ₗ[ℝ]
      ((Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) × (Fin ξ.rank → ℝ) × (Fin t → ℝ) :=
    { toFun := fun p => ((p.1, tcoordL (-((appendStab (P.stab + 1) j).symm p.2.2).1
          (Fin.last P.stab))), p.2.1,
        appendStab P.stab j (Fin.init ((appendStab (P.stab + 1) j).symm p.2.2).1,
          ((appendStab (P.stab + 1) j).symm p.2.2).2))
      invFun := fun p => (p.1.1, p.2.1, appendStab (P.stab + 1) j
        (Fin.snoc (α := fun _ => ℝ) ((appendStab P.stab j).symm p.2.2).1 (-p.1.2 0),
          ((appendStab P.stab j).symm p.2.2).2))
      map_add' := fun a b => by
        refine Prod.ext (Prod.ext rfl ?_) (Prod.ext rfl ?_)
        · change tcoordL (-(((appendStab (P.stab + 1) j).symm (a.2.2 + b.2.2)).1
            (Fin.last P.stab))) = tcoordL _ + tcoordL _
          rw [← map_add, map_add, Prod.fst_add, Pi.add_apply, neg_add]
        · change appendStab P.stab j _ = appendStab P.stab j _ + appendStab P.stab j _
          rw [← map_add]
          refine congrArg _ (Prod.ext ?_ ?_)
          · change Fin.init ((appendStab (P.stab + 1) j).symm (a.2.2 + b.2.2)).1 = _
            rw [map_add]
            rfl
          · change ((appendStab (P.stab + 1) j).symm (a.2.2 + b.2.2)).2 = _
            rw [map_add]
            rfl
      map_smul' := fun c a => by
        refine Prod.ext (Prod.ext rfl ?_) (Prod.ext rfl ?_)
        · change tcoordL (-(((appendStab (P.stab + 1) j).symm (c • a.2.2)).1
            (Fin.last P.stab))) = c • tcoordL _
          rw [← map_smul, map_smul, Prod.smul_fst, Pi.smul_apply, smul_neg]
        · change appendStab P.stab j _ = c • appendStab P.stab j _
          rw [← map_smul]
          refine congrArg _ (Prod.ext ?_ ?_)
          · change Fin.init ((appendStab (P.stab + 1) j).symm (c • a.2.2)).1 = _
            rw [map_smul]
            rfl
          · change ((appendStab (P.stab + 1) j).symm (c • a.2.2)).2 = _
            rw [map_smul]
            rfl
      left_inv := fun p => by
        refine Prod.ext rfl (Prod.ext rfl ?_)
        change appendStab (P.stab + 1) j (Fin.snoc (α := fun _ => ℝ)
          ((appendStab P.stab j).symm (appendStab P.stab j
            (Fin.init ((appendStab (P.stab + 1) j).symm p.2.2).1,
              ((appendStab (P.stab + 1) j).symm p.2.2).2))).1
          (-(tcoordL (-((appendStab (P.stab + 1) j).symm p.2.2).1 (Fin.last P.stab)) 0)),
          ((appendStab P.stab j).symm (appendStab P.stab j
            (Fin.init ((appendStab (P.stab + 1) j).symm p.2.2).1,
              ((appendStab (P.stab + 1) j).symm p.2.2).2))).2) = p.2.2
        rw [ContinuousLinearEquiv.symm_apply_apply, tcoordL_apply, neg_neg, Fin.snoc_init_self,
          Prod.mk.eta, ContinuousLinearEquiv.apply_symm_apply]
      right_inv := fun p => by
        refine Prod.ext (Prod.ext rfl ?_) (Prod.ext rfl ?_)
        · change tcoordL (-((appendStab (P.stab + 1) j).symm (appendStab (P.stab + 1) j
            (Fin.snoc (α := fun _ => ℝ) ((appendStab P.stab j).symm p.2.2).1 (-p.1.2 0),
              ((appendStab P.stab j).symm p.2.2).2))).1 (Fin.last P.stab)) = p.1.2
          rw [ContinuousLinearEquiv.symm_apply_apply]
          dsimp only
          rw [Fin.snoc_last, neg_neg]
          exact HomotopySphere.timeCoordinate_apply_zero _
        · change appendStab P.stab j (Fin.init ((appendStab (P.stab + 1) j).symm
              (appendStab (P.stab + 1) j (Fin.snoc (α := fun _ => ℝ)
                ((appendStab P.stab j).symm p.2.2).1 (-p.1.2 0),
                ((appendStab P.stab j).symm p.2.2).2))).1,
            ((appendStab (P.stab + 1) j).symm (appendStab (P.stab + 1) j (Fin.snoc (α := fun _ => ℝ)
              ((appendStab P.stab j).symm p.2.2).1 (-p.1.2 0),
              ((appendStab P.stab j).symm p.2.2).2))).2) = p.2.2
          rw [ContinuousLinearEquiv.symm_apply_apply, Fin.init_snoc, Prod.mk.eta,
            ContinuousLinearEquiv.apply_symm_apply] }
  let C := conv.toContinuousLinearEquiv
  let Φ' : closedBall (0 : EuclideanSpace ℝ (Fin q)) 1 →
      (((EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin (m + 1))) × (Fin ξ.amb → ℝ) ×
        (Fin t → ℝ)) →L[ℝ]
        ((Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) × (Fin ξ.rank → ℝ) × (Fin t → ℝ)) :=
    fun x => C.toContinuousLinearMap.comp (Φ x)
  have hΦc' : Continuous Φ' := continuous_const.clm_comp hΦc
  have hΦp' : ∀ x a w c, Φ' x (a, ξ.proj (g x) w, c) = Φ' x (a, w, c) := fun x a w c =>
    congrArg C (hΦp x a w c)
  have hΦb' : ∀ x, BijOn (Φ' x) {p | ξ.proj (g x) p.2.1 = p.2.1} univ := fun x => by
    refine ⟨fun _ _ => mem_univ _, fun a ha b hb e => (hΦb x).injOn ha hb (C.injective e),
      fun y _ => ?_⟩
    obtain ⟨a, ha, e⟩ := (hΦb x).surjOn (mem_univ (C.symm y))
    refine ⟨a, ha, ?_⟩
    change C (Φ x a) = y
    rw [e, C.apply_symm_apply]
  have hΦd' : ∀ (z : HandleSphere q) (v : EuclideanSpace ℝ (Fin (q - 1))) (a : ℝ)
      (e : EuclideanSpace ℝ (Fin (m + 1))) (w : Fin ξ.amb → ℝ) (c : Fin t → ℝ),
      Φ' (sphereToBall z) (((show EuclideanSpace ℝ (Fin q) from
          mfderiv (𝓡 (q - 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin q))
            ((↑) : HandleSphere q → EuclideanSpace ℝ (Fin q)) z v) + a • z.1, e), w, c) =
        (((F.toFun (T.toFun (z, 0))
            (mfderiv (tubeModel q m) (manifoldModel (k + 1)) T.toFun (z, 0) (v, e), w, c)).1,
          tcoordL (-a)),
          (F.toFun (T.toFun (z, 0))
            (mfderiv (tubeModel q m) (manifoldModel (k + 1)) T.toFun (z, 0) (v, e), w, c)).2) := by
    intro z v a e w c
    change C (Φ (sphereToBall z) _) = _
    rw [hΦd z v a e w c]
    have hs := stabilize_apply P.framing j (T.toFun (z, 0))
      (mfderiv (tubeModel q m) (manifoldModel (k + 1)) T.toFun (z, 0) (v, e)) w c
    change _ = (((F.toFun _ _).1, tcoordL (-a)), (F.toFun _ _).2)
    rw [show F.toFun (T.toFun (z, 0))
        (mfderiv (tubeModel q m) (manifoldModel (k + 1)) T.toFun (z, 0) (v, e), w, c) = _ from hs]
    set y := P.framing.toFun (T.toFun (z, 0))
      (mfderiv (tubeModel q m) (manifoldModel (k + 1)) T.toFun (z, 0) (v, e), w,
        c ∘ Fin.castAdd j) with hy
    change conv (y.1, y.2.1, appendStab (P.stab + 1) j
      (Fin.snoc (α := fun _ => ℝ) y.2.2 a, fun i => c (Fin.natAdd P.stab i))) = _
    change ((y.1, tcoordL (-((appendStab (P.stab + 1) j).symm (appendStab (P.stab + 1) j
        (Fin.snoc (α := fun _ => ℝ) y.2.2 a, fun i => c (Fin.natAdd P.stab i)))).1
          (Fin.last P.stab))), y.2.1,
      appendStab P.stab j (Fin.init ((appendStab (P.stab + 1) j).symm (appendStab (P.stab + 1) j
        (Fin.snoc (α := fun _ => ℝ) y.2.2 a, fun i => c (Fin.natAdd P.stab i)))).1,
        ((appendStab (P.stab + 1) j).symm (appendStab (P.stab + 1) j
        (Fin.snoc (α := fun _ => ℝ) y.2.2 a, fun i => c (Fin.natAdd P.stab i)))).2)) = _
    rw [ContinuousLinearEquiv.symm_apply_apply]
    dsimp only
    rw [Fin.snoc_last, Fin.init_snoc, appendStab_apply]
    rfl
  obtain ⟨B, ⟨βB⟩⟩ := exists_boundaryManifold P.manifold
  obtain ⟨V', ⟨S⟩⟩ := exists_surgery T
  obtain ⟨c, hcβ, ⟨τ⟩⟩ := exists_surgeryTrace βB S
  obtain ⟨Ψ, hΨ₁, hΨ₂⟩ := exists_cylinderMap (φ := P.map) (T := T) (g := g) hg
  obtain ⟨ψ, GF, hψo, hψd, hGF⟩ := exists_traceFraming P F T Φ' hΦc' g hΦp' hΦb' hΦd'
    S c τ Ψ hΨ₁ hΨ₂
  have hcore : ∀ z : P.manifold.carrier × unitInterval, z ∈ τ.tube.core ↔ ∃ s, z = (T.toFun (s, 0), 1) := by
    intro z
    have e : ∀ s : HandleSphere q, τ.tube.toFun (s, SmoothCobordism.halfSpaceOrigin (m + 1 + 1)) =
        (T.toFun (s, 0), 1) := fun s => by
      rw [τ.tube_apply]
      exact Prod.ext (by rfl) (collarTime_of_eq_zero _ le_rfl rfl)
    constructor
    · rintro ⟨s, rfl⟩
      exact ⟨s, e s⟩
    · rintro ⟨s, rfl⟩
      exact ⟨s, e s⟩
  have hfar : ∀ (y : P.manifold) (τ' : unitInterval),
      (∀ s v, y = T.toFun (s, v) → 2 ≤ modelRadius (clampBack τ') v) → Ψ (y, τ') = P.map y := by
    intro y τ' hy
    by_cases hr : y ∈ range T.toFun
    · obtain ⟨⟨s, v⟩, e⟩ := hr
      rw [← e, hΨ₁, tubeMap_of_two_le _ _ _ (hy s v e.symm)]
    · exact hΨ₂ _ _ hr
  set I1 := cobordismModel (k + 1) with hI1
  let G : (p : c.total) → (((Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) × (Fin ξ.amb → ℝ) ×
      (Fin t → ℝ)) →L[ℝ]
        ((Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) × (Fin ξ.rank → ℝ) × (Fin t → ℝ) :=
    GF.toFun
  obtain ⟨e0, he0, he0s', de0i, hcurve⟩ := exists_traceCollar τ
  classical
  set O : Set (P.manifold.carrier × unitInterval) :=
    {a | (show (cylinder P.manifold).carrier from a) ∈ τ.tube.complement} with hO
  have hOo : IsOpen O := τ.tube.complement.isOpen
  have he0s : ∀ a ∈ O, ContMDiffAt I1 I1 ∞ e0 a := he0s'
  have de0i' := de0i
  have hcurve : ∀ (x : P.manifold.carrier) (t₀ : unitInterval), (x, t₀) ∈ O → ∀ σ : ℝ,
      (∀ᶠ h : ℝ in 𝓝[>] 0, (t₀ : ℝ) + h * σ ∈ Icc (0 : ℝ) 1) →
      (show (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from
        mfderiv I1 I1 e0 (x, t₀) (0, σ • unitTau t₀)) ∈
          posTangentConeAt (range I1) (extChartAt I1 (e0 (x, t₀)) (e0 (x, t₀))) := hcurve
  have de0i : ∀ a ∈ O, Injective (show ((Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) →L[ℝ]
      (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from mfderiv I1 I1 e0 a) := de0i'
  have hm0 : ∀ x : P.manifold.carrier, (x, (0 : unitInterval)) ∈ O := fun x => by
    change _ ∈ τ.tube.complement
    intro hm
    obtain ⟨s, e⟩ := (hcore _).1 hm
    exact zero_ne_one (congrArg Prod.snd e)
  have hlow : ∀ x, c.lower x = e0 (x, 0) := fun x => by
    rw [show e0 (x, 0) = τ.handle.old ⟨(x, 0), hm0 x⟩ from he0 ⟨(x, 0), hm0 x⟩]
    exact τ.lower_eq x (hm0 x)
  set n0 : (x : P.manifold) → TangentSpace I1 (c.lower x) := fun x =>
    (show (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from
      mfderiv I1 I1 e0 (x, 0) (0, unitTau 0)) with hn0
  have htm : ContinuousOn (tangentMapWithin I1 I1 e0 O) (Bundle.TotalSpace.proj ⁻¹' O) :=
    (show ContMDiffOn I1 I1 ∞ e0 O from
      fun a ha => (he0s a ha).contMDiffWithinAt).continuousOn_tangentMapWithin (by simp)
        hOo.uniqueMDiffOn
  have htm' : ∀ z : TangentBundle I1 (P.manifold.carrier × unitInterval), z.proj ∈ O →
      tangentMapWithin I1 I1 e0 O z = tangentMap I1 I1 e0 z := fun z hz => by
    change (⟨e0 z.proj, mfderivWithin I1 I1 e0 O z.proj z.2⟩ : TangentBundle I1 c.total) =
      ⟨e0 z.proj, mfderiv I1 I1 e0 z.proj z.2⟩
    rw [mfderivWithin_of_isOpen hOo hz]
  have hsec : ∀ (t₀ : unitInterval) {Y : Type u} [TopologicalSpace Y] (f : Y → P.manifold.carrier),
      Continuous f → (∀ y, (f y, t₀) ∈ O) → Continuous fun y =>
        (⟨e0 (f y, t₀), mfderiv I1 I1 e0 (f y, t₀) (0, unitTau t₀)⟩ :
          TangentBundle I1 c.total) := by
    intro t₀ Y _ f hf hm
    have h₀ : Continuous fun y => (equivTangentBundleProd (manifoldModel (k + 1))
        P.manifold.carrier (𝓡∂ 1) unitInterval).symm
          (⟨f y, 0⟩, (⟨t₀, unitTau t₀⟩ : TangentBundle (𝓡∂ 1) unitInterval)) := by
      refine (contMDiff_equivTangentBundleProd_symm (I := manifoldModel (k + 1))
        (M := P.manifold.carrier) (I' := 𝓡∂ 1) (M' := unitInterval) (n := ∞)).continuous.comp ?_
      exact ((Bundle.contMDiff_zeroSection ℝ
        (TangentSpace (manifoldModel (k + 1)) : P.manifold.carrier → Type)
        (IB := manifoldModel (k + 1)) (F := Fin (k + 1) → ℝ) (n := ∞)).continuous.comp hf).prodMk
          continuous_const
    refine (htm.comp_continuous h₀ fun y => hm y).congr fun y => ?_
    exact htm' _ (hm y)
  have hn0c : IsInwardNormal (manifoldModel (k + 1)) I1 c.lower n0 := by
    refine ⟨?_, fun x => ?_, fun x => ?_⟩
    · refine (hsec 0 (Y := P.manifold.carrier) id continuous_id hm0).congr fun x => ?_
      change (⟨e0 (x, 0), _⟩ : TangentBundle I1 c.total) = ⟨c.lower x, n0 x⟩
      rw [hlow]
      rfl
    · have h := hcurve x 0 (hm0 x) 1 (by
        filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with h hh
        change (0 : ℝ) + h * 1 ∈ Icc (0 : ℝ) 1
        rw [zero_add, mul_one]
        exact ⟨hh.1.le, hh.2.le⟩)
      rw [one_smul] at h
      rw [hlow]
      exact h
    · rintro ⟨v, hv⟩
      have h₁ := mfderiv_comp (I := manifoldModel (k + 1)) (I' := I1) (I'' := I1) x (g := e0)
        (f := fun x : P.manifold.carrier => (x, (0 : unitInterval)))
        ((he0s _ (hm0 x)).mdifferentiableAt (by simp))
        ((contMDiff_id.prodMk contMDiff_const :
          ContMDiff (manifoldModel (k + 1)) I1 ∞
            fun x : P.manifold.carrier => (x, (0 : unitInterval))).contMDiffAt.mdifferentiableAt
              (by simp))
      have h₂ : c.lower = e0 ∘ fun x : P.manifold.carrier => (x, (0 : unitInterval)) :=
        funext hlow
      have h₃ : (show (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from
          mfderiv (manifoldModel (k + 1)) I1 c.lower x v) =
            mfderiv I1 I1 e0 (x, 0) (show (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from
              ((show Fin (k + 1) → ℝ from v), 0)) := by
        rw [h₂]
        refine (DFunLike.congr_fun h₁ v).trans ?_
        change mfderiv I1 I1 e0 (x, 0) (mfderiv (manifoldModel (k + 1)) I1
          (fun x : P.manifold.carrier => (x, (0 : unitInterval))) x v) = _
        rw [mfderiv_prod_left]
        rfl
      have h₄ := de0i _ (hm0 x) (h₃.symm.trans hv)
      have h₅ := congrArg (fun z : (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) => z.2) h₄
      have h₆ := dtau_unitTau 0
      rw [show unitTau 0 = 0 from h₅.symm] at h₆
      exact zero_ne_one ((map_zero (dtau 0)).symm.trans h₆)
  have restrict : ∀ x (v : TangentSpace (manifoldModel (k + 1)) x) (w : Fin ξ.amb → ℝ)
      (c0 : Fin (t + 1) → ℝ),
      (show (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from
          mfderiv (manifoldModel (k + 1)) I1 c.lower x v) +
        c0 (Fin.last t) • (show (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from n0 x) =
      mfderiv I1 I1 e0 (x, 0) (show (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from
        ((show Fin (k + 1) → ℝ from v), c0 (Fin.last t) • unitTau 0)) := by
    intro x v w c0
    have h₁ := mfderiv_comp (I := manifoldModel (k + 1)) (I' := I1) (I'' := I1) x (g := e0)
      (f := fun x : P.manifold.carrier => (x, (0 : unitInterval)))
      ((he0s _ (hm0 x)).mdifferentiableAt (by simp))
      ((contMDiff_id.prodMk contMDiff_const :
        ContMDiff (manifoldModel (k + 1)) I1 ∞
          fun x : P.manifold.carrier => (x, (0 : unitInterval))).contMDiffAt.mdifferentiableAt
            (by simp))
    have h₂ : c.lower = e0 ∘ fun x : P.manifold.carrier => (x, (0 : unitInterval)) := funext hlow
    have h₃ : (show (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from
        mfderiv (manifoldModel (k + 1)) I1 c.lower x v) =
          mfderiv I1 I1 e0 (x, 0) (show (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from
            ((show Fin (k + 1) → ℝ from v), 0)) := by
      rw [h₂]
      refine (DFunLike.congr_fun h₁ v).trans ?_
      change mfderiv I1 I1 e0 (x, 0) (mfderiv (manifoldModel (k + 1)) I1
        (fun x : P.manifold.carrier => (x, (0 : unitInterval))) x v) = _
      rw [mfderiv_prod_left]
      rfl
    rw [h₃]
    set L : ((Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) →L[ℝ]
      (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) := mfderiv I1 I1 e0 (x, 0) with hL
    change L ((show Fin (k + 1) → ℝ from v), 0) + c0 (Fin.last t) • L (0, unitTau 0) =
      L ((show Fin (k + 1) → ℝ from v), c0 (Fin.last t) • unitTau 0)
    rw [← map_smul, ← map_add]
    refine congrArg L (Prod.ext ?_ ?_)
    · change (show Fin (k + 1) → ℝ from v) + c0 (Fin.last t) • (0 : Fin (k + 1) → ℝ) =
        (show Fin (k + 1) → ℝ from v)
      rw [smul_zero, add_zero]
    · change (0 : EuclideanSpace ℝ (Fin 1)) + c0 (Fin.last t) • unitTau 0 =
        c0 (Fin.last t) • unitTau 0
      exact zero_add _
  have hGe0 : ∀ a ∈ O, (∀ s v, a.1 = T.toFun (s, v) → 2 ≤ modelRadius (clampBack a.2) v) →
      Represents I1 I1 e0 a (G (e0 a)) (cylinderFrame (η := ξ.pullback P.map) F a) :=
    hGF e0 he0 he0s'
  obtain ⟨N, hNc, hNcone, hNr, hNfar⟩ := exists_traceUpperNormal τ he0 he0s' de0i'
  have hus : ContMDiff (manifoldModel (k + 1)) I1 ∞ c.upper :=
    c.upper_isSmoothEmbedding.contMDiff
  have huinj : ∀ y, Injective (mfderiv (manifoldModel (k + 1)) I1 c.upper y) := fun y =>
    c.upper_isSmoothEmbedding.isImmersion.mfderiv_injective (by simp) y
  have hr0' : ∀ v : EuclideanSpace ℝ (Fin (m + 1)), 2 ≤ modelRadius (clampBack 0) v :=
    fun v => by
      rw [clampBack_of_le 0 (show (0 : ℝ) ≤ 2 / 3 by norm_num)]
      exact (abs_le_modelRadius 2 v).1
  have hψlow : ∀ x, ψ (c.lower x) = P.map x := fun x => by
    rw [hlow, show e0 (x, 0) = τ.handle.old ⟨(x, 0), hm0 x⟩ from he0 ⟨(x, 0), hm0 x⟩, hψo]
    exact hfar x 0 fun _ v _ => hr0' v
  have hψside : ∀ b t', ψ (c.side (b, t')) = P.map (c.boundary₀ b) := fun b t' => by
    have hnT : c.boundary₀ b ∉ range T.toFun := fun ⟨p, e⟩ =>
      boundary_ne_tube c.boundary₀ b p e.symm
    have hm : (show (cylinder P.manifold).carrier from
        ((c.boundary₀ b : P.manifold.carrier), t')) ∈ τ.tube.complement := fun hm => by
      obtain ⟨s, e⟩ := (hcore _).1 hm
      exact hnT ⟨(s, 0), (congrArg Prod.fst e).symm⟩
    rw [τ.side_eq b t' hm, hψo]
    exact hΨ₂ _ _ hnT
  have hlres : IsBoundaryRestriction (M := P.manifold) (φ := P.map) GF c.lower n0
      (P.framing.stabilize (j + 1)) := by
    intro x v w c0
    set vv : Fin (k + 1) → ℝ := v with hvv
    set c' : Fin t → ℝ := fun i => c0 i.castSucc with hc'
    set ζ : (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) :=
      (vv, c0 (Fin.last t) • unitTau 0) with hζ
    have h₁ := restrict x v w c0
    have h₂ := hGe0 (x, 0) (hm0 x) (fun _ v _ => hr0' v) ζ w c'
    have e : ∀ p : c.total, p = e0 (x, 0) → ∀ u, G p u = G (e0 (x, 0)) u := fun p hp u => by
      rw [hp]
    have h₃ : G (c.lower x) ((show (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from
          mfderiv (manifoldModel (k + 1)) I1 c.lower x v) +
        c0 (Fin.last t) • (show (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from n0 x), w, c') =
        cylinderFrame (η := ξ.pullback P.map) F (x, 0) (ζ, w, c') := by
      refine (e _ (hlow x) _).trans (Eq.trans ?_ h₂)
      exact congrArg (fun z : (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) =>
        G (e0 (x, 0)) (z, w, c')) h₁
    dsimp only
    change _ = (fun y : ((Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) × (Fin ξ.rank → ℝ) ×
      (Fin t → ℝ) => (y.1.1, y.2.1, Fin.snoc (α := fun _ => ℝ) y.2.2 (y.1.2 0)))
        (G (c.lower x) ((show (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from
          mfderiv (manifoldModel (k + 1)) I1 c.lower x v) +
          c0 (Fin.last t) • (show (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from n0 x), w, c'))
    rw [h₃]
    have hτc : (tcoordL (dtau 0 (c0 (Fin.last t) • unitTau 0))) 0 = c0 (Fin.last t) := by
      rw [map_smul, dtau_unitTau, smul_eq_mul, mul_one, tcoordL_apply]
    have h₄ := stabilize_apply P.framing (j + 1) x v w c0
    have h₅ := stabilize_apply P.framing j x v w c'
    refine h₄.trans ?_
    change _ = (((F.toFun x (v, w, c')).1), ((F.toFun x (v, w, c')).2.1),
      Fin.snoc (α := fun _ => ℝ) (F.toFun x (v, w, c')).2.2
        ((tcoordL (dtau 0 (c0 (Fin.last t) • unitTau 0))) 0))
    rw [hτc]
    have h₆ : F.toFun x (v, w, c') = _ := h₅
    rw [h₆]
    refine Prod.ext rfl (Prod.ext rfl ?_)
    change Fin.append (P.framing.toFun x (v, w, c0 ∘ Fin.castAdd (j + 1))).2.2
        (c0 ∘ Fin.natAdd P.stab : Fin (j + 1) → ℝ) =
      Fin.snoc (α := fun _ => ℝ)
        (Fin.append (P.framing.toFun x (v, w, c' ∘ Fin.castAdd j)).2.2 (c' ∘ Fin.natAdd P.stab))
        (c0 (Fin.last t))
    have h₇ : (c0 ∘ Fin.natAdd P.stab : Fin (j + 1) → ℝ) =
        Fin.snoc (α := fun _ => ℝ) (c' ∘ Fin.natAdd P.stab) (c0 (Fin.last t)) := by
      refine funext fun i => ?_
      induction i using Fin.lastCases with
      | last =>
        rw [Fin.snoc_last]
        rfl
      | cast i =>
        rw [Fin.snoc_castSucc]
        rfl
    exact (congrArg (Fin.append _) h₇).trans (Fin.append_snoc _ _ _)
  obtain ⟨F'', hF''⟩ := exists_boundaryRestriction (X := X) (ξ := ξ) (M := V') (W := c.total)
    (φ := ⟨fun y => ψ (c.upper y), ψ.continuous.comp hus.continuous⟩) (ψ := ψ) GF c.upper hus
    (fun _ => rfl) (fun y => -(N y))
    (by
      have h := continuous_smul_tangent (J := I1) hNc (c := fun _ => (-1 : ℝ)) continuous_const
      refine h.congr fun y => ?_
      exact congrArg (TotalSpace.mk (c.upper y)) (neg_one_smul ℝ
        (show (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from N y)))
    (fun y ⟨v, hv⟩ => hNr y (-v) (by
      rw [map_neg, hv]
      exact neg_neg (show (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from N y)))
    huinj
  set L : (Fin (j + 1) → ℝ) ≃L[ℝ] (Fin (j + 1) → ℝ) :=
    (LinearEquiv.piCongrRight fun i : Fin (j + 1) => LinearEquiv.smulOfNeZero ℝ ℝ
      (Fin.lastCases (motive := fun _ => ℝ) (1 / 2) (fun _ => 1) i)
      (by
        induction i using Fin.lastCases with
        | last => simp
        | cast i => simp)).toContinuousLinearEquiv with hL
  have hLdet : 0 < LinearMap.det
      (L.toLinearEquiv : (Fin (j + 1) → ℝ) →ₗ[ℝ] Fin (j + 1) → ℝ) := by
    have e : (L.toLinearEquiv : (Fin (j + 1) → ℝ) →ₗ[ℝ] Fin (j + 1) → ℝ) =
        Matrix.toLin' (Matrix.diagonal fun i : Fin (j + 1) =>
          Fin.lastCases (motive := fun _ => ℝ) (1 / 2) (fun _ => 1) i) := by
      refine LinearMap.ext fun x => funext fun i => ?_
      rw [Matrix.toLin'_apply, Matrix.mulVec_diagonal]
      rfl
    rw [e, LinearMap.det_toLin', Matrix.det_diagonal]
    refine Finset.prod_pos fun i _ => ?_
    induction i using Fin.lastCases with
    | last =>
      rw [Fin.lastCases_last]
      norm_num
    | cast i =>
      rw [Fin.lastCases_castSucc]
      exact one_pos
  have hfarS : ∀ a : T.complement, a.1 ∉ range T.toFun → ψ (c.upper (S.old a)) = P.map a.1 ∧
      ∀ (v : Fin (k + 1) → ℝ) (w : Fin ξ.amb → ℝ) (c₁ : Fin P.stab → ℝ)
        (c₂ : Fin (j + 1) → ℝ),
        F''.toFun (S.old a)
            (mfderiv (manifoldModel (k + 1)) (manifoldModel (k + 1)) S.old a v, w,
              appendStab P.stab (j + 1) (c₁, c₂)) =
          ((P.framing.toFun a.1 (v, w, c₁)).1, (P.framing.toFun a.1 (v, w, c₁)).2.1,
            appendStab P.stab (j + 1) ((P.framing.toFun a.1 (v, w, c₁)).2.2, L c₂)) := by
    intro a ha
    have hm1 : ∀ a' : T.complement, (show (cylinder P.manifold).carrier from
        ((a'.1 : P.manifold.carrier), (1 : unitInterval))) ∈ τ.tube.complement := fun a' hm => by
      obtain ⟨s, e⟩ := (hcore _).1 hm
      exact a'.2 ⟨s, (congrArg Prod.fst e).symm⟩
    have hup : ∀ a' : T.complement, c.upper (S.old a') = e0 (a'.1, 1) := fun a' => by
      rw [τ.upper_old a' (hm1 a')]
      exact (he0 ⟨_, hm1 a'⟩).symm
    have hfa : ∀ (s : HandleSphere q) (v : EuclideanSpace ℝ (Fin (m + 1))),
        (a.1 : P.manifold.carrier) ≠ T.toFun (s, v) := fun s v e => ha ⟨(s, v), e.symm⟩
    refine ⟨?_, fun v w c₁ c₂ => ?_⟩
    · rw [τ.upper_old a (hm1 a), hψo]
      exact hfar _ _ fun s v e => absurd e (hfa s v)
    have hval : ContMDiff (manifoldModel (k + 1)) (manifoldModel (k + 1)) ∞
        (Subtype.val : T.complement → P.manifold.carrier) := contMDiff_subtype_val
    have h₃ := mfderiv_comp (I := manifoldModel (k + 1)) (I' := manifoldModel (k + 1))
      (I'' := I1) a (g := c.upper) (f := S.old) (hus.contMDiffAt.mdifferentiableAt (by simp))
      ((S.old_isSmoothOpenEmbedding.isLocalDiffeomorph
        a).contMDiffAt.mdifferentiableAt (by simp))
    have e : c.upper ∘ S.old = fun a : T.complement => e0 (a.1, 1) := funext hup
    rw [e] at h₃
    have h₄ := mfderiv_comp (I := manifoldModel (k + 1)) (I' := I1) (I'' := I1) a (g := e0)
      (f := fun a : T.complement => ((a.1 : P.manifold.carrier), (1 : unitInterval)))
      ((he0s _ (hm1 a)).mdifferentiableAt (by simp))
      ((hval.prodMk contMDiff_const).contMDiffAt.mdifferentiableAt (by simp))
    have h₅ := mfderiv_prodMk (I := manifoldModel (k + 1)) (I' := manifoldModel (k + 1))
      (I'' := 𝓡∂ 1) (f := fun a : T.complement => (a.1 : P.manifold.carrier))
      (g := fun _ : T.complement => (1 : unitInterval)) (x := a)
      (hval.contMDiffAt.mdifferentiableAt (by simp)) mdifferentiableAt_const
    have h₆ : (show (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from
        mfderiv (manifoldModel (k + 1)) I1
          (fun a : T.complement => ((a.1 : P.manifold.carrier), (1 : unitInterval))) a v) =
        (v, 0) := by
      refine (DFunLike.congr_fun h₅ v).trans (Prod.ext ?_ ?_)
      · change mfderiv (manifoldModel (k + 1)) (manifoldModel (k + 1))
          (Subtype.val : T.complement → P.manifold.carrier) a v = v
        rw [mfderiv_opens_val]
        rfl
      · change mfderiv (manifoldModel (k + 1)) (𝓡∂ 1)
          (fun _ : T.complement => (1 : unitInterval)) a v = 0
        rw [mfderiv_const]
        rfl
    have h₇ : (show (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from
        mfderiv (manifoldModel (k + 1)) I1 c.upper (S.old a)
          (mfderiv (manifoldModel (k + 1)) (manifoldModel (k + 1)) S.old a v)) =
        mfderiv I1 I1 e0 (a.1, 1) (v, 0) := by
      refine (DFunLike.congr_fun h₃ v).symm.trans ?_
      refine (DFunLike.congr_fun h₄ v).trans ?_
      exact congrArg (mfderiv I1 I1 e0 (a.1, 1)) h₆
    set c' : Fin t → ℝ := appendStab P.stab j (c₁, Fin.init c₂) with hc'
    set cl : ℝ := c₂ (Fin.last j) with hcl
    set ζ : (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) := (v, (cl / 2) • unitTau 1) with hζ
    have hsnoc : (appendStab P.stab (j + 1) (c₁, c₂) : Fin (t + 1) → ℝ) =
        Fin.snoc (α := fun _ => ℝ) c' cl := by
      rw [hc', appendStab_apply, appendStab_apply]
      conv_lhs => rw [← Fin.snoc_init_self c₂]
      exact Fin.append_snoc _ _ _
    have h₈ : (show (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from
        mfderiv (manifoldModel (k + 1)) I1 c.upper (S.old a)
          (mfderiv (manifoldModel (k + 1)) (manifoldModel (k + 1)) S.old a v)) +
        cl • (show (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from -(N (S.old a))) =
        mfderiv I1 I1 e0 (a.1, 1) ζ := by
      rw [h₇, hNfar a ha]
      set D : ((Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) →L[ℝ]
        (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) := mfderiv I1 I1 e0 (a.1, 1) with hD
      change D (v, 0) + cl • -((-(1 / 2) : ℝ) • D (0, unitTau 1)) =
        D (v, (cl / 2) • unitTau 1)
      rw [neg_smul, neg_neg, smul_smul, ← map_smul, ← map_add]
      refine congrArg D (Prod.ext ?_ ?_)
      · change v + (cl * (1 / 2)) • (0 : Fin (k + 1) → ℝ) = v
        rw [smul_zero, add_zero]
      · change (0 : EuclideanSpace ℝ (Fin 1)) + (cl * (1 / 2)) • unitTau 1 = (cl / 2) • unitTau 1
        rw [zero_add, mul_one_div]
    have h₉ := hGe0 (a.1, 1) (hm1 a) (fun s v e => absurd e (hfa s v)) ζ w c'
    have e' : ∀ p : c.total, p = e0 (a.1, 1) → ∀ u, G p u = G (e0 (a.1, 1)) u := fun p hp u => by
      rw [hp]
    have h₁₀ : G (c.upper (S.old a)) ((show (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from
          mfderiv (manifoldModel (k + 1)) I1 c.upper (S.old a)
            (mfderiv (manifoldModel (k + 1)) (manifoldModel (k + 1)) S.old a v)) +
        cl • (show (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from -(N (S.old a))), w, c') =
        cylinderFrame (η := ξ.pullback P.map) F (a.1, 1) (ζ, w, c') := by
      refine (e' _ (hup a) _).trans (Eq.trans ?_ h₉)
      exact congrArg (fun z : (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) =>
        G (e0 (a.1, 1)) (z, w, c')) h₈
    have h₁₁ := hF'' (S.old a)
      (mfderiv (manifoldModel (k + 1)) (manifoldModel (k + 1)) S.old a v) w
      (Fin.snoc (α := fun _ => ℝ) c' cl)
    have hinit : (fun i : Fin t => (Fin.snoc (α := fun _ => ℝ) c' cl : Fin (t + 1) → ℝ)
        i.castSucc) = c' := funext fun i => Fin.snoc_castSucc (α := fun _ => ℝ) _ _ i
    dsimp only at h₁₁
    rw [Fin.snoc_last, hinit] at h₁₁
    rw [hsnoc]
    refine h₁₁.trans ?_
    change (fun y : ((Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) × (Fin ξ.rank → ℝ) ×
      (Fin t → ℝ) => (y.1.1, y.2.1, Fin.snoc (α := fun _ => ℝ) y.2.2 (y.1.2 0)))
        (G (c.upper (S.old a)) ((show (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from
          mfderiv (manifoldModel (k + 1)) I1 c.upper (S.old a)
            (mfderiv (manifoldModel (k + 1)) (manifoldModel (k + 1)) S.old a v)) +
          cl • (show (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from -(N (S.old a))), w, c')) = _
    rw [h₁₀]
    have hτc : (tcoordL (dtau 1 ((cl / 2) • unitTau 1))) 0 = cl / 2 := by
      rw [map_smul, dtau_unitTau, smul_eq_mul, mul_one, tcoordL_apply]
    have h₅' := stabilize_apply P.framing j a.1 v w c'
    have hc₁ : c' ∘ Fin.castAdd j = c₁ := funext fun i => by
      rw [hc', comp_apply, appendStab_apply, Fin.append_left]
    have hc₂ : c' ∘ Fin.natAdd P.stab = Fin.init c₂ := funext fun i => by
      rw [hc', comp_apply, appendStab_apply, Fin.append_right]
    rw [hc₁, hc₂] at h₅'
    change (((F.toFun a.1 (v, w, c')).1), ((F.toFun a.1 (v, w, c')).2.1),
      Fin.snoc (α := fun _ => ℝ) (F.toFun a.1 (v, w, c')).2.2
        ((tcoordL (dtau 1 ((cl / 2) • unitTau 1))) 0)) = _
    rw [hτc]
    have h₆' : F.toFun a.1 (v, w, c') = _ := h₅'
    rw [h₆']
    refine Prod.ext rfl (Prod.ext rfl ?_)
    have hLc : L c₂ = Fin.snoc (α := fun _ => ℝ) (Fin.init c₂) (cl / 2) := by
      funext i
      induction i using Fin.lastCases with
      | last =>
        rw [Fin.snoc_last]
        change (Fin.lastCases (motive := fun _ => ℝ) (1 / 2) (fun _ => 1) (Fin.last j)) * cl =
          cl / 2
        rw [Fin.lastCases_last, one_div_mul_eq_div]
      | cast i =>
        rw [Fin.snoc_castSucc]
        change (Fin.lastCases (motive := fun _ => ℝ) (1 / 2) (fun _ => 1) i.castSucc) *
          c₂ i.castSucc = c₂ i.castSucc
        rw [Fin.lastCases_castSucc, one_mul]
    change _ = appendStab P.stab (j + 1) ((P.framing.toFun a.1 (v, w, c₁)).2.2, L c₂)
    rw [hLc, appendStab_apply]
    exact (Fin.append_snoc _ _ _).symm
  refine ⟨j + 1, V', ⟨fun y => ψ (c.upper y), ψ.continuous.comp hus.continuous⟩, F'', B, S, c, τ,
    { map := ψ
      map_lower := hψlow
      map_upper := fun _ => rfl
      map_side := hψside
      stab := t
      framing := GF
      inward := n0
      isInwardNormal_inward := hn0c
      restrict_lower := ⟨P.framing.stabilize (j + 1), hlres,
        P.framing.stablyHomotopic_self_stabilize (j + 1)⟩
      inward' := fun y => N y
      isInwardNormal_inward' := ⟨hNc, hNcone, fun y ⟨v, hv⟩ => hNr y v hv⟩
      restrict_upper := ⟨F'', hF'', by
        have h := F''.stablyHomotopic_self_stabilize 0
        rwa [stabilize_zero] at h⟩ },
    β.moved, L, hLdet, hαβ.trans (SphereDatum.homotopic_moved β), hβs, fun x => ?_, hfarS,
    ⟨j, rfl, fun a ha => ⟨(hψo a).trans (hfar a.1.1 a.1.2 ha), fun ζ w c' => ?_⟩⟩,
    fun x hx => ?_, fun a ha hx => ?_⟩
  rotate_left
  · have h := hGe0 a.1 a.2 ha ζ w c'
    have e' : ∀ p : c.total, p = e0 a.1 → ∀ u, G p u = G (e0 a.1) u := fun p hp u => by
      rw [hp]
    refine (e' _ (he0 a).symm _).trans (Eq.trans ?_ h)
    have d : (show (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from
        mfderiv I1 I1 τ.handle.old a ζ) = mfderiv I1 I1 e0 a.1 ζ := by
      have e : τ.handle.old = e0 ∘ (Subtype.val : τ.tube.complement → (cylinder P.manifold).carrier) :=
        funext fun b => (he0 b).symm
      have c₁ := mfderiv_comp (I := I1) (I' := I1) (I'' := I1) a (g := e0)
        (f := (Subtype.val : τ.tube.complement → (cylinder P.manifold).carrier))
        ((he0s a.1 a.2).mdifferentiableAt (by simp))
        (contMDiff_subtype_val.contMDiffAt.mdifferentiableAt (n := ∞) (by simp))
      rw [e]
      refine (DFunLike.congr_fun c₁ ζ).trans ?_
      rw [mfderiv_opens_val]
      rfl
    exact congrArg (fun z : (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) => G (e0 a.1) (z, w, c')) d
  · have e : τ.handle.old = e0 ∘ (Subtype.val : τ.tube.complement → (cylinder P.manifold).carrier) :=
      funext fun b => (he0 b).symm
    have c₁ := mfderiv_comp (I := I1) (I' := I1) (I'' := I1) (⟨_, hx⟩ : τ.tube.complement)
      (g := e0) (f := (Subtype.val : τ.tube.complement → (cylinder P.manifold).carrier))
      ((he0s _ hx).mdifferentiableAt (by simp))
      (contMDiff_subtype_val.contMDiffAt.mdifferentiableAt (n := ∞) (by simp))
    rw [e]
    refine Eq.symm ((DFunLike.congr_fun c₁ _).trans ?_)
    rw [mfderiv_opens_val]
    rfl
  · have e : τ.handle.old = e0 ∘ (Subtype.val : τ.tube.complement → (cylinder P.manifold).carrier) :=
      funext fun b => (he0 b).symm
    have c₁ := mfderiv_comp (I := I1) (I' := I1) (I'' := I1) (⟨_, hx⟩ : τ.tube.complement)
      (g := e0) (f := (Subtype.val : τ.tube.complement → (cylinder P.manifold).carrier))
      ((he0s _ hx).mdifferentiableAt (by simp))
      (contMDiff_subtype_val.contMDiffAt.mdifferentiableAt (n := ∞) (by simp))
    refine (hNfar a ha).trans (congrArg (fun z : (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) =>
      (-(1 / 2) : ℝ) • z) ?_)
    rw [e]
    refine Eq.symm ((DFunLike.congr_fun c₁ _).trans ?_)
    rw [mfderiv_opens_val]
    rfl
  change g (coreMove 1 x) = ψ (τ.coreDisc x)
  unfold SurgeryTrace.coreDisc
  have h1 : (((1 : unitInterval)) : ℝ) = 1 := rfl
  split_ifs with hx
  · rw [hψd]
    refine congrArg g (Subtype.ext ?_)
    change ((1 : ℝ) - ((1 : unitInterval) : ℝ) + ((1 : unitInterval) : ℝ) * coreFactor ‖x.1‖) •
      x.1 = _
    rw [ballRetract_of_norm_le (le_trans hx (by norm_num)), h1, sub_self, zero_add, one_mul,
      coreFactor, ite_eq_left hx, one_smul]
  · rw [hψo, hΨ₁]
    have hx' := not_le.1 hx
    have hx0 : (0 : ℝ) < ‖x.1‖ := by linarith
    set z : HandleSphere q := ⟨‖x.1‖⁻¹ • x.1, by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hx0.ne']⟩
      with hz
    set tt : unitInterval := ⟨5 / 6 * (2 - 2 * ‖x.1‖), by
      have h₁ : ‖x.1‖ ≤ 1 := mem_closedBall_zero_iff.1 x.2
      constructor <;> linarith⟩ with htt
    change g (coreMove 1 x) = tubeMap P.map T g z 0 (clampBack tt)
    set r := clampBack tt with hr
    have hr0 : 0 ≤ r := clampBack_nonneg tt
    have hmr : modelRadius r (0 : EuclideanSpace ℝ (Fin (m + 1))) = r := by
      rw [modelRadius, norm_zero, zero_pow two_ne_zero, add_zero, Real.sqrt_sq hr0]
    have hcm : (coreMove 1 x : EuclideanSpace ℝ (Fin q)) =
        min r 1 • (z : EuclideanSpace ℝ (Fin q)) := by
      change ((1 : ℝ) - ((1 : unitInterval) : ℝ) + ((1 : unitInterval) : ℝ) * coreFactor ‖x.1‖) •
        x.1 = min r 1 • (‖x.1‖⁻¹ • x.1)
      rw [h1, sub_self, zero_add, one_mul, coreFactor, ite_eq_right hx, smul_smul,
        div_eq_mul_inv]
      rfl
    rw [tubeMap, hmr]
    split_ifs with h₁
    · refine congrArg g (Subtype.ext ?_)
      have h₂ : ‖r • (z : EuclideanSpace ℝ (Fin q))‖ ≤ 1 := by
        rw [norm_smul, norm_coe_handleSphere, mul_one, Real.norm_of_nonneg hr0]
        exact h₁
      rw [hcm, ballRetract_of_norm_le h₂, min_eq_left h₁]
    · have h₂ : coreMove 1 x = sphereToBall z := Subtype.ext (by
        rw [hcm, min_eq_right (not_le.1 h₁).le, one_smul]
        rfl)
      rw [h₂, hg z, smul_zero]

theorem exists_surgery_of_inImmersionClass (P : NormalMap.{u} ξ (k + 1))
    (α : SphereDatum P.map q) (T : SurgeryTube P.manifold q m)
    (hT : InImmersionClass P.framing α T.toFun) :
    ∃ (j : ℕ) (V' : CompactManifold.{u} (manifoldModel (k + 1))) (φ' : C(V', X))
      (F' : StableFraming (manifoldModel (k + 1)) (ξ.pullback φ') (P.stab + j))
      (B : CompactManifold.{u} (closedModel k)) (s : Surgery T V')
      (c : RelativeCobordism P.manifold V' B) (τ : SurgeryTrace T s c)
      (G : NormalBordism P ⟨V', φ', P.stab + j, F'⟩ c) (β : SphereDatum P.map q)
      (L : (Fin j → ℝ) ≃L[ℝ] (Fin j → ℝ)),
      α.Homotopic β ∧ (∀ z, β.sphere z = T.toFun (z, 0)) ∧
        (∀ x, β.disc x = G.map (τ.coreDisc x)) ∧
        ∀ a : T.complement, a.1 ∉ range T.toFun → φ' (s.old a) = P.map a.1 ∧
          ∀ (v : Fin (k + 1) → ℝ) (w : Fin ξ.amb → ℝ) (c₁ : Fin P.stab → ℝ) (c₂ : Fin j → ℝ),
            F'.toFun (s.old a)
                (mfderiv (manifoldModel (k + 1)) (manifoldModel (k + 1)) s.old a v, w,
                  appendStab P.stab j (c₁, c₂)) =
              ((P.framing.toFun a.1 (v, w, c₁)).1, (P.framing.toFun a.1 (v, w, c₁)).2.1,
                appendStab P.stab j ((P.framing.toFun a.1 (v, w, c₁)).2.2, L c₂)) := by
  obtain ⟨j, V', φ', F', B, s, c, τ, G, β, L, -, h₁, h₂, h₃, h₄, -⟩ :=
    exists_surgery_of_inImmersionClass_product P α T hT
  exact ⟨j, V', φ', F', B, s, c, τ, G, β, L, h₁, h₂, h₃, h₄⟩

theorem canSurger_of_inImmersionClass (P : NormalMap.{u} ξ (k + 1)) (α : SphereDatum P.map q)
    (T : SurgeryTube P.manifold q m) (hT : InImmersionClass P.framing α T.toFun) :
    CanSurger P α T := by
  obtain ⟨j, V', φ', F', B, s, c, τ, G, β, -, h₁, h₂, h₃, -⟩ :=
    exists_surgery_of_inImmersionClass P α T hT
  exact ⟨⟨V', φ', P.stab + j, F'⟩, B, s, c, τ, G, β, h₁, h₂, h₃⟩

end Main

end Novikov.WallSurgery.Normal
