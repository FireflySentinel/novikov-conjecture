module

public import Novikov.SmoothCobordism.HandleSlide.Parallel
public import Novikov.SmoothCobordism.HandleSlide.Charts
public import Novikov.SmoothCobordism.Slide.Interior
public import Novikov.SmoothCobordism.Flow
public import Novikov.SmoothCobordism.LevelGroup.Basic

@[expose] public section

noncomputable section

open Set Function Filter Topology Metric Module
open scoped Manifold ContDiff RealInnerProductSpace

namespace Novikov.SmoothCobordism.HandleSlide

open RelativeCobordism RelativeCobordism.MorseFunction
  RelativeCobordism.MorseFunction.GradientLikeField Rearrange Level Slide

universe u

variable {p : ℕ}

def bdryDir (y : EuclideanSpace ℝ (Fin p)) : EuclideanSpace ℝ (Fin (p + 1)) :=
  cons ((1 - ‖y‖ ^ 2) / (1 + ‖y‖ ^ 2)) ((2 / (1 + ‖y‖ ^ 2)) • y)

theorem norm_bdryDir (y : EuclideanSpace ℝ (Fin p)) : ‖bdryDir y‖ = 1 := by
  have h : (1 : ℝ) + ‖y‖ ^ 2 ≠ 0 := by positivity
  have e : ‖bdryDir y‖ ^ 2 = 1 := by
    rw [bdryDir, norm_sq_cons, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    field_simp
    ring
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 (by rw [e, one_pow])

theorem contDiff_bdryDir : ContDiff ℝ ∞ (bdryDir (p := p)) := by
  have h : ∀ y : EuclideanSpace ℝ (Fin p), (1 : ℝ) + ‖y‖ ^ 2 ≠ 0 := fun y => by positivity
  have hd : ContDiff ℝ ∞ fun y : EuclideanSpace ℝ (Fin p) => (1 : ℝ) + ‖y‖ ^ 2 :=
    contDiff_const.add (contDiff_norm_sq ℝ)
  have h₁ : ContDiff ℝ ∞ fun y : EuclideanSpace ℝ (Fin p) =>
      (1 - ‖y‖ ^ 2) / (1 + ‖y‖ ^ 2) :=
    (contDiff_const.sub (contDiff_norm_sq ℝ)).div hd h
  have h₂ : ContDiff ℝ ∞ fun y : EuclideanSpace ℝ (Fin p) => (2 / (1 + ‖y‖ ^ 2)) • y :=
    (contDiff_const.div hd h).smul contDiff_id
  exact contDiff_cons.comp (h₁.prodMk h₂)

def stereoInv (u : EuclideanSpace ℝ (Fin (p + 1))) : EuclideanSpace ℝ (Fin p) :=
  (1 + u 0)⁻¹ • tail u

theorem stereoInv_bdryDir (y : EuclideanSpace ℝ (Fin p)) : stereoInv (bdryDir y) = y := by
  have h : (1 : ℝ) + ‖y‖ ^ 2 ≠ 0 := by positivity
  have e : 1 + (1 - ‖y‖ ^ 2) / (1 + ‖y‖ ^ 2) = 2 / (1 + ‖y‖ ^ 2) := by
    field_simp
    ring
  rw [stereoInv, bdryDir, cons_zero, tail_cons, e, smul_smul, inv_mul_cancel₀ (by positivity),
    one_smul]

theorem bdryDir_stereoInv {u : EuclideanSpace ℝ (Fin (p + 1))} (hu : ‖u‖ = 1) (h0 : 1 + u 0 ≠ 0) :
    bdryDir (stereoInv u) = u := by
  have hs : u 0 ^ 2 + ‖tail u‖ ^ 2 = 1 := by
    rw [← norm_sq_split, hu, one_pow]
  have ht : ‖tail u‖ ^ 2 = (1 - u 0) * (1 + u 0) := by linear_combination hs
  have hy : ‖stereoInv u‖ ^ 2 = (1 - u 0) / (1 + u 0) := by
    rw [stereoInv, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, ht]
    field_simp
  have h₁ : 1 + ‖stereoInv u‖ ^ 2 = 2 / (1 + u 0) := by
    rw [hy]
    field_simp
    ring
  have h₂ : (1 - ‖stereoInv u‖ ^ 2) / (1 + ‖stereoInv u‖ ^ 2) = u 0 := by
    rw [h₁, hy]
    field_simp
    ring
  have h₃ : (2 / (1 + ‖stereoInv u‖ ^ 2)) • stereoInv u = tail u := by
    have e : 2 / (1 + ‖stereoInv u‖ ^ 2) = 1 + u 0 := by
      rw [h₁]
      field_simp
    rw [e, stereoInv, smul_smul, mul_inv_cancel₀ h0, one_smul]
  rw [bdryDir, h₂, h₃, cons_tail]

theorem one_add_head_ne_zero {u : EuclideanSpace ℝ (Fin (p + 1))} (hu : ‖u‖ = 1)
    (h : u ≠ cons (-1) 0) : 1 + u 0 ≠ 0 := by
  intro h0
  have e : u 0 = -1 := by linear_combination h0
  have hs : u 0 ^ 2 + ‖tail u‖ ^ 2 = 1 := by
    rw [← norm_sq_split, hu, one_pow]
  have ht : ‖tail u‖ ^ 2 = 0 := by
    rw [e] at hs
    linear_combination hs
  have ht' : tail u = 0 := norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 ht)
  exact h (by rw [← cons_tail u, e, ht'])

theorem tendsto_bdryDir :
    Tendsto (bdryDir (p := p)) (comap (fun y => ‖y‖) atTop) (𝓝 (cons (-1) 0)) := by
  set l : Filter (EuclideanSpace ℝ (Fin p)) := comap (fun y => ‖y‖) atTop
  have hn : Tendsto (fun y : EuclideanSpace ℝ (Fin p) => ‖y‖) l atTop := tendsto_comap
  have hd : Tendsto (fun y : EuclideanSpace ℝ (Fin p) => 1 + ‖y‖ ^ 2) l atTop :=
    tendsto_atTop_add_const_left _ _ ((tendsto_pow_atTop two_ne_zero).comp hn)
  have h₁ : Tendsto (fun y : EuclideanSpace ℝ (Fin p) => 2 / (1 + ‖y‖ ^ 2)) l (𝓝 0) :=
    tendsto_const_nhds.div_atTop hd
  have h₂ : Tendsto (fun y : EuclideanSpace ℝ (Fin p) => (1 - ‖y‖ ^ 2) / (1 + ‖y‖ ^ 2)) l
      (𝓝 (-1)) := by
    have e : (fun y : EuclideanSpace ℝ (Fin p) => (1 - ‖y‖ ^ 2) / (1 + ‖y‖ ^ 2)) =
        fun y => 2 / (1 + ‖y‖ ^ 2) - 1 := by
      funext y
      have : (1 : ℝ) + ‖y‖ ^ 2 ≠ 0 := by positivity
      field_simp
      ring
    rw [e]
    simpa using h₁.sub_const 1
  have h₃ : Tendsto (fun y : EuclideanSpace ℝ (Fin p) => (2 / (1 + ‖y‖ ^ 2)) • y) l (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (tendsto_const_nhds.div_atTop hn : Tendsto
      (fun y : EuclideanSpace ℝ (Fin p) => (2 : ℝ) / ‖y‖) l (𝓝 0))
    filter_upwards [hn.eventually_gt_atTop 0] with y hy
    rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div,
      div_le_div_iff₀ (by positivity) hy]
    nlinarith
  exact (contDiff_cons.continuous.tendsto (-1, 0)).comp (h₂.prodMk_nhds h₃)

variable {k : ℕ} {V V' : CompactManifold.{u} (manifoldModel (k + 1))}
  {B : CompactManifold.{u} (closedModel k)} {c : RelativeCobordism V V' B} {f : c.MorseFunction}
  {ξ : f.GradientLikeField} {z₀ : c.total} {l n : ℕ} (D : ModelDisc ξ z₀ l)

def fibreDir (e : EuclideanSpace ℝ (Fin (k + 2 - l)))
    (Lb : EuclideanSpace ℝ (Fin n) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (k + 2 - l)))
    (b : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin (k + 2 - l)) :=
  ‖e + Lb b‖⁻¹ • (e + Lb b)

theorem isInteriorPoint_disc {z : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin (k + 2 - l))}
    (hz : z ∈ D.domain) : D.toFun z ∉ range c.side := by
  let Φ : PartialDiffeomorph
      𝓘(ℝ, EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin (k + 2 - l)))
      (cobordismModel (k + 1))
      (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin (k + 2 - l))) c.total ∞ :=
    { toFun := D.toFun
      invFun := D.inv
      source := D.domain
      target := D.toFun '' D.domain
      map_source' := fun w hw => mem_image_of_mem _ hw
      map_target' := fun y hy => (D.apply_inv y hy).1
      left_inv' := fun w hw => D.inv_apply w hw
      right_inv' := fun y hy => (D.apply_inv y hy).2
      open_source := D.isOpen_domain
      open_target := D.isOpen_image
      contMDiffOn_toFun := D.contMDiffOn
      contMDiffOn_invFun := D.contMDiffOn_inv }
  have hi : (cobordismModel (k + 1)).IsInteriorPoint (D.toFun z) :=
    ((PartialDiffeomorph.isLocalDiffeomorphAt _ _ _ Φ hz).isInteriorPoint_iff (by simp)).1
      BoundarylessManifold.isInteriorPoint
  intro h
  refine (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1 hi ?_
  change D.toFun z ∈ (cobordismModel (k + 1)).boundary c.total
  rw [c.boundary_total]
  exact Or.inl (Or.inr h)

theorem exists_discChart {e : EuclideanSpace ℝ (Fin (k + 2 - l))} (he : ‖e‖ = 1)
    (Lb : EuclideanSpace ℝ (Fin n) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (k + 2 - l)))
    (horth : ∀ b, ⟪e, Lb b⟫ = 0) (hdim : n + 1 = k + 2 - l)
    (L : f.Level (f z₀ + D.radius ^ 2)) (hw : f z₀ + D.radius ^ 2 ∈ Ioo (0 : ℝ) 1)
    (hreg : ∀ q ∈ f.criticalPoints, f q ≠ f z₀ + D.radius ^ 2) :
    ∃ Ψ : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin n))
        𝓘(ℝ, Fin (k + 1) → ℝ) (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin n))
        (ManifoldInterior (manifoldModel (k + 1)) L.manifold) ∞,
      Ψ.source = {z | ‖z.1‖ < D.radius} ∧
      ∀ z ∈ Ψ.source, L.incl (Ψ z).val = coreDiskPoint D (fibreDir e Lb z.2) z.1 := by
  classical
  let r : ℝ := D.radius
  have hr : r = D.radius := rfl
  have hr0 : 0 < r := D.radius_pos
  have hpos : ∀ b, 0 < ‖e + Lb b‖ := by
    intro b
    refine norm_pos_iff.2 fun h => ?_
    have h₁ : ⟪e, e + Lb b⟫ = 1 := by
      rw [inner_add_right, horth, add_zero, real_inner_self_eq_norm_sq, he, one_pow]
    rw [h, inner_zero_right] at h₁
    exact zero_ne_one h₁
  have hE : ∀ b, ‖fibreDir e Lb b‖ = 1 := fun b => by
    rw [fibreDir, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hpos b).ne']
  have hEs : ContDiff ℝ ∞ (fibreDir e Lb) := by
    have h : ContDiff ℝ ∞ fun b => e + Lb b :=
      contDiff_const.add Lb.toContinuousLinearMap.contDiff
    exact ((h.norm ℝ fun b => norm_pos_iff.1 (hpos b)).inv fun b => (hpos b).ne').smul h
  set S : Set (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin n)) := {z | ‖z.1‖ < r} with hS
  have hSo : IsOpen S := isOpen_lt (continuous_norm.comp continuous_fst) continuous_const
  set Ψ₀ : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin n) → c.total :=
    fun z => coreDiskPoint D (fibreDir e Lb z.2) z.1 with hΨ₀
  have hdom : ∀ z ∈ S, (z.1, √(r ^ 2 + ‖z.1‖ ^ 2) • fibreDir e Lb z.2) ∈ D.domain :=
    fun z hz => coreDisk_mem_domain D (hE _) (le_of_lt hz)
  have hval : ∀ z ∈ S, f (Ψ₀ z) = f z₀ + r ^ 2 := fun z hz =>
    value_coreDiskPoint D (hE _) (le_of_lt hz)
  have : Nonempty L.manifold := by
    have h : coreDiskPoint D e 0 ∈ range L.incl := by
      rw [L.range_eq]
      exact value_coreDiskPoint D he (by rw [norm_zero]; exact hr0.le)
    exact ⟨h.choose⟩
  have hrange : ∀ z ∈ S, L.incl (invFun L.incl (Ψ₀ z)) = Ψ₀ z := fun z hz =>
    invFun_eq (show Ψ₀ z ∈ range L.incl by rw [L.range_eq]; exact hval z hz)
  have hint : ∀ z ∈ S, (manifoldModel (k + 1)).IsInteriorPoint (invFun L.incl (Ψ₀ z)) := by
    intro z hz
    refine (LevelGroup.isInteriorPoint_level_iff hw hreg ξ L _).2 ?_
    rw [hrange z hz]
    exact isInteriorPoint_disc D (hdom z hz)
  have h0 : (0 : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin n)) ∈ S := by
    change ‖(0 : EuclideanSpace ℝ (Fin l))‖ < r
    rwa [norm_zero]
  set y₀ : ManifoldInterior (manifoldModel (k + 1)) L.manifold :=
    ManifoldInterior.mk _ (hint 0 h0) with hy₀
  set N : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin n) →
      ManifoldInterior (manifoldModel (k + 1)) L.manifold :=
    fun z => if h : z ∈ S then ManifoldInterior.mk _ (hint z h) else y₀ with hN
  have hNv : ∀ z ∈ S, L.incl (N z).val = Ψ₀ z := by
    intro z hz
    rw [hN]
    simp only [dite_eq_left hz]
    exact hrange z hz
  set I : ManifoldInterior (manifoldModel (k + 1)) L.manifold → c.total :=
    fun y => L.incl y.val with hI
  have hIs : ContMDiff 𝓘(ℝ, Fin (k + 1) → ℝ) (cobordismModel (k + 1)) ∞ I :=
    L.isSmoothEmbedding.isImmersion.contMDiff.comp ManifoldInterior.contMDiff_val
  set T : Set (ManifoldInterior (manifoldModel (k + 1)) L.manifold) :=
    {y | I y ∈ D.toFun '' D.domain ∧ ‖(D.inv (I y)).1‖ < r ∧ 0 < ⟪e, (D.inv (I y)).2⟫} with hT
  have hTo : IsOpen T := by
    have h₁ : IsOpen (I ⁻¹' (D.toFun '' D.domain)) := D.isOpen_image.preimage hIs.continuous
    have h₂ : ContinuousOn (fun y => D.inv (I y)) (I ⁻¹' (D.toFun '' D.domain)) :=
      D.contMDiffOn_inv.continuousOn.comp hIs.continuous.continuousOn fun _ h => h
    have h₃ : IsOpen {z : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin (k + 2 - l)) |
        ‖z.1‖ < r ∧ 0 < ⟪e, z.2⟫} :=
      (isOpen_lt (by fun_prop : Continuous fun z : EuclideanSpace ℝ (Fin l) ×
          EuclideanSpace ℝ (Fin (k + 2 - l)) => ‖z.1‖) continuous_const).inter
        (isOpen_lt continuous_const (by fun_prop : Continuous fun z : EuclideanSpace ℝ (Fin l) ×
          EuclideanSpace ℝ (Fin (k + 2 - l)) => ⟪e, z.2⟫))
    exact h₂.isOpen_inter_preimage h₁ h₃
  set M : ManifoldInterior (manifoldModel (k + 1)) L.manifold →
      EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin n) :=
    fun y => ((D.inv (I y)).1,
      ⟪e, (D.inv (I y)).2⟫⁻¹ • Lb.toContinuousLinearMap.adjoint (D.inv (I y)).2) with hM
  have hadj : ∀ b, Lb.toContinuousLinearMap.adjoint (Lb b) = b := fun b =>
    DFunLike.congr_fun Lb.adjoint_comp_self b
  have hadje : Lb.toContinuousLinearMap.adjoint e = 0 := by
    refine ext_inner_right ℝ fun v => ?_
    rw [ContinuousLinearMap.adjoint_inner_left, inner_zero_left]
    exact horth v
  have hdecomp : ∀ z : EuclideanSpace ℝ (Fin (k + 2 - l)),
      z = ⟪e, z⟫ • e + Lb (Lb.toContinuousLinearMap.adjoint z) := by
    intro z
    set Q : EuclideanSpace ℝ (Fin n) × ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin (k + 2 - l)) :=
      Lb.toLinearMap.coprod (LinearMap.toSpanSingleton ℝ _ e) with hQ
    have hQa : ∀ v t, Q (v, t) = Lb v + t • e := fun v t => rfl
    have hee : ⟪e, e⟫ = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, he, one_pow]
    have hQi : Injective Q := by
      refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
      rw [show Q w = Lb w.1 + w.2 • e from rfl] at hw
      have h₁ := congrArg (fun z => ⟪e, z⟫) hw
      simp only [inner_add_right, horth, zero_add, real_inner_smul_right, hee, mul_one,
        inner_zero_right] at h₁
      rw [h₁, zero_smul, add_zero] at hw
      exact Prod.ext (Lb.injective (by rw [hw, Prod.fst_zero, map_zero])) h₁
    have hQs : Surjective Q := by
      refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).1 hQi
      rw [finrank_prod, finrank_self, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin, hdim]
    obtain ⟨⟨v, t⟩, rfl⟩ := hQs z
    rw [hQa]
    have h₁ : ⟪e, Lb v + t • e⟫ = t := by
      rw [inner_add_right, horth, zero_add, real_inner_smul_right, hee, mul_one]
    rw [h₁, map_add, map_smul, hadj, hadje, smul_zero, add_zero]
    exact add_comm _ _
  have hMN : ∀ z ∈ S, N z ∈ T ∧ M (N z) = z := by
    intro z hz
    have h₁ : I (N z) = D.toFun (z.1, √(r ^ 2 + ‖z.1‖ ^ 2) • fibreDir e Lb z.2) := hNv z hz
    have h₂ : D.inv (I (N z)) = (z.1, √(r ^ 2 + ‖z.1‖ ^ 2) • fibreDir e Lb z.2) := by
      rw [h₁, D.inv_apply _ (hdom z hz)]
    have hs : 0 < √(r ^ 2 + ‖z.1‖ ^ 2) := Real.sqrt_pos.2 (by positivity)
    have h₃ : ⟪e, √(r ^ 2 + ‖z.1‖ ^ 2) • fibreDir e Lb z.2⟫ =
        √(r ^ 2 + ‖z.1‖ ^ 2) * ‖e + Lb z.2‖⁻¹ := by
      rw [fibreDir, real_inner_smul_right, real_inner_smul_right, inner_add_right, horth,
        add_zero, real_inner_self_eq_norm_sq, he, one_pow, mul_one]
    have h₄ : Lb.toContinuousLinearMap.adjoint (√(r ^ 2 + ‖z.1‖ ^ 2) • fibreDir e Lb z.2) =
        (√(r ^ 2 + ‖z.1‖ ^ 2) * ‖e + Lb z.2‖⁻¹) • z.2 := by
      rw [fibreDir, smul_smul, map_smul, map_add, hadje, hadj, zero_add]
    have h₅ : 0 < √(r ^ 2 + ‖z.1‖ ^ 2) * ‖e + Lb z.2‖⁻¹ := mul_pos hs (inv_pos.2 (hpos _))
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · rw [h₁]
      exact mem_image_of_mem _ (hdom z hz)
    · rw [h₂]
      exact hz
    · rw [h₂]
      change 0 < ⟪e, √(r ^ 2 + ‖z.1‖ ^ 2) • fibreDir e Lb z.2⟫
      rw [h₃]
      exact h₅
    · rw [hM]
      simp only [h₂, h₃, h₄, smul_smul, inv_mul_cancel₀ h₅.ne', one_smul]
  have hNM : ∀ y ∈ T, M y ∈ S ∧ N (M y) = y := by
    intro y hy
    have h₁ : M y ∈ S := hy.2.1
    refine ⟨h₁, ?_⟩
    set z := D.inv (I y) with hz
    have hzD : z ∈ D.domain := (D.apply_inv _ hy.1).1
    have hDz : D.toFun z = I y := (D.apply_inv _ hy.1).2
    have hIy : f (I y) = f z₀ + r ^ 2 := by
      have h : I y ∈ range L.incl := mem_range_self _
      rwa [L.range_eq] at h
    have hz2 : ‖z.2‖ ^ 2 = r ^ 2 + ‖z.1‖ ^ 2 := by
      have h := D.value _ hzD
      rw [hDz, hIy] at h
      linear_combination -h
    have hc : 0 < ⟪e, z.2⟫ := hy.2.2
    have h₂ : e + Lb (⟪e, z.2⟫⁻¹ • Lb.toContinuousLinearMap.adjoint z.2) =
        ⟪e, z.2⟫⁻¹ • z.2 := by
      conv_rhs => arg 2; rw [hdecomp z.2]
      rw [smul_add, inv_smul_smul₀ hc.ne', map_smul]
    have h₃ : √(r ^ 2 + ‖z.1‖ ^ 2) = ‖z.2‖ := by rw [← hz2, Real.sqrt_sq (norm_nonneg _)]
    have hn : z.2 ≠ 0 := fun h => by
      rw [h, inner_zero_right] at hc
      exact lt_irrefl _ hc
    have h₄ : √(r ^ 2 + ‖z.1‖ ^ 2) • fibreDir e Lb (M y).2 = z.2 := by
      change √(r ^ 2 + ‖z.1‖ ^ 2) • fibreDir e Lb
        (⟪e, z.2⟫⁻¹ • Lb.toContinuousLinearMap.adjoint z.2) = z.2
      rw [fibreDir, h₂, h₃, norm_smul, norm_inv, Real.norm_of_nonneg hc.le, mul_inv, inv_inv,
        smul_smul, smul_smul]
      have : ‖z.2‖ * (⟪e, z.2⟫ * ‖z.2‖⁻¹) * ⟪e, z.2⟫⁻¹ = 1 := by
        have := norm_ne_zero_iff.2 hn
        have := hc.ne'
        field_simp
      rw [this, one_smul]
    have h₅ : L.incl (N (M y)).val = I y := by
      rw [hNv _ h₁, ← hDz]
      change D.toFun (z.1, √(r ^ 2 + ‖z.1‖ ^ 2) • fibreDir e Lb (M y).2) = D.toFun z
      rw [h₄]
    exact ManifoldInterior.val_injective (L.isSmoothEmbedding.isEmbedding.injective h₅)
  have hΨs : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin n))
      (cobordismModel (k + 1)) ∞ Ψ₀ S := by
    have hg : ContDiff ℝ ∞ fun z : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin n) =>
        (z.1, √(r ^ 2 + ‖z.1‖ ^ 2) • fibreDir e Lb z.2) := by
      have h₁ : ContDiff ℝ ∞ fun z : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin n) =>
          √(r ^ 2 + ‖z.1‖ ^ 2) :=
        (contDiff_const.add ((contDiff_norm_sq ℝ).comp contDiff_fst)).sqrt fun z =>
          (add_pos_of_pos_of_nonneg (pow_pos hr0 2) (sq_nonneg _)).ne'
      have h₂ : ContDiff ℝ ∞ fun z : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin n) =>
          fibreDir e Lb z.2 := hEs.comp contDiff_snd
      exact contDiff_fst.prodMk (h₁.smul h₂)
    exact D.contMDiffOn.comp hg.contMDiff.contMDiffOn fun z hz => hdom z hz
  have hNs : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin n))
      𝓘(ℝ, Fin (k + 1) → ℝ) ∞ N S := by
    set U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin n)) :=
      ⟨S, hSo⟩ with hU
    have h₁ : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin n))
        (manifoldModel (k + 1)) ∞ fun z : U => (N z).val := by
      refine UnitField.contMDiff_of_comp_isSmoothEmbedding L.isSmoothEmbedding ?_
      have e : L.incl ∘ (fun z : U => (N z).val) = fun z : U => Ψ₀ z :=
        funext fun z => hNv z z.2
      rw [e]
      intro z
      exact (hΨs.contMDiffAt (hSo.mem_nhds z.2)).comp z contMDiff_subtype_val.contMDiffAt
    intro z hz
    have h₂ : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin n))
        (manifoldModel (k + 1)) ∞ (fun z => (N z).val) z :=
      (contMDiffAt_subtype_iff (U := U) (f := fun y => (N y).val) (x := ⟨z, hz⟩)).1
        (h₁ ⟨z, hz⟩)
    exact (ManifoldInterior.contMDiffAt_iff_val.2 h₂).contMDiffWithinAt
  have hMs : ContMDiffOn 𝓘(ℝ, Fin (k + 1) → ℝ)
      𝓘(ℝ, EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin n)) ∞ M T := by
    have h₁ : ContMDiffOn 𝓘(ℝ, Fin (k + 1) → ℝ)
        𝓘(ℝ, EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin (k + 2 - l))) ∞
        (fun y => D.inv (I y)) T :=
      D.contMDiffOn_inv.comp hIs.contMDiffOn fun y hy => hy.1
    have h₂ : ContDiffOn ℝ ∞ (fun z : EuclideanSpace ℝ (Fin l) ×
        EuclideanSpace ℝ (Fin (k + 2 - l)) =>
          (z.1, ⟪e, z.2⟫⁻¹ • Lb.toContinuousLinearMap.adjoint z.2))
        {z | 0 < ⟪e, z.2⟫} :=
      contDiff_fst.contDiffOn.prodMk
        (((contDiff_const.inner ℝ contDiff_snd).contDiffOn.inv fun z hz => ne_of_gt hz).smul
          (Lb.toContinuousLinearMap.adjoint.contDiff.comp contDiff_snd).contDiffOn)
    exact h₂.contMDiffOn.comp h₁ fun y hy => hy.2.2
  exact ⟨{ toFun := N
           invFun := M
           source := S
           target := T
           map_source' := fun z hz => (hMN z hz).1
           map_target' := fun y hy => (hNM y hy).1
           left_inv' := fun z hz => (hMN z hz).2
           right_inv' := fun y hy => (hNM y hy).2
           open_source := hSo
           open_target := hTo
           contMDiffOn_toFun := hNs
           contMDiffOn_invFun := hMs }, rfl, fun z hz => hNv z hz⟩

end Novikov.SmoothCobordism.HandleSlide
