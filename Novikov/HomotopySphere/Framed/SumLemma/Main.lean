module

public import Novikov.HomotopySphere.Framed.SumLemma.Neck
public import Novikov.HomotopySphere.Framed.SumLemma.Transport
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Geometry.Manifold.ContMDiff.Atlas

@[expose] public section

noncomputable section

open Set Function Metric Topology Filter TopologicalSpace
open scoped Manifold ContDiff unitInterval

namespace Novikov.HomotopySphere.Framed.SumLemma

open SmoothCobordism (closedModel IsSmoothOpenEmbedding openUnitBall)

theorem exists_smoothPair_of_opens {E H E' H' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    {IX : ModelWithCorners ℝ E H} {IY : ModelWithCorners ℝ E' H'} {X Y : Type*}
    [TopologicalSpace X] [ChartedSpace H X] [TopologicalSpace Y] [ChartedSpace H' Y]
    (U : Opens X) (f : U → Y) (hf : IsSmoothOpenEmbedding IX IY f) [Nonempty U] :
    ∃ e : OpenPartialHomeomorph X Y, SmoothPair IX IY e ∧ e.source = U ∧
      ∀ x (hx : x ∈ U), e x = f ⟨x, hx⟩ := by
  set s := U.openPartialHomeomorphSubtypeCoe ‹Nonempty U› with hs
  set g := hf.isOpenEmbedding.toOpenPartialHomeomorph f with hg
  set e := s.symm.trans g with he
  have hsource : e.source = U := by
    ext x
    constructor
    · intro hx
      have h : x ∈ s.target := hx.1
      rwa [hs, Opens.openPartialHomeomorphSubtypeCoe_target] at h
    · intro hx
      refine ⟨?_, mem_univ _⟩
      change x ∈ s.target
      rwa [hs, Opens.openPartialHomeomorphSubtypeCoe_target]
  have hval : ∀ x (hx : x ∈ U), e x = f ⟨x, hx⟩ := by
    intro x hx
    have h1 : s.symm x = ⟨x, hx⟩ := by
      have h2 : s ⟨x, hx⟩ = x := rfl
      conv_lhs => rw [← h2]
      exact s.left_inv (mem_univ _)
    change f (s.symm x) = _
    rw [h1]
  have hsm := smoothPair_of_isSmoothOpenEmbedding hf
  refine ⟨e, ⟨?_, ?_⟩, hsource, hval⟩
  · rw [hsource]
    intro x hx
    refine ContMDiffAt.contMDiffWithinAt ?_
    have h : ContMDiffAt IX IY ∞ (fun y : U => e y.1) ⟨x, hx⟩ := by
      rw [show (fun y : U => e y.1) = f from funext fun y => hval y.1 y.2]
      exact hf.isLocalDiffeomorph.contMDiff.contMDiffAt
    exact contMDiffAt_subtype_iff.mp h
  · have h : ContMDiffOn IY IX ∞ (Subtype.val ∘ g.symm) g.target :=
      contMDiff_subtype_val.comp_contMDiffOn hsm.invFun
    refine (h.mono fun y hy => hy.1).congr fun y _ => ?_
    rfl

theorem dense_compl_cone {n m : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]
    [IsManifold (closedModel n) ∞ M] [CompactSpace M] (g : M → (Fin m → ℝ))
    (hg : ContMDiff (closedModel n) 𝓘(ℝ, Fin m → ℝ) ∞ g) (hm : n + 1 < m) :
    Dense (range fun p : M × ℝ => p.2 • g p.1)ᶜ := by
  have hcover : ∀ x : M, ∃ U ∈ 𝓝 x,
      dimH ((fun p : M × ℝ => p.2 • g p.1) '' (U ×ˢ univ)) ≤ (n + 1 : ℕ) := by
    intro x
    set e := chartAt (Fin n → ℝ) x with he
    have hex : x ∈ e.source := mem_chart_source _ x
    obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
      (e.open_target.mem_nhds (e.map_source hex))
    refine ⟨e.source ∩ e ⁻¹' closedBall (e x) r, ?_, ?_⟩
    · exact inter_mem (e.open_source.mem_nhds hex)
        ((e.continuousAt hex).preimage_mem_nhds (closedBall_mem_nhds _ hr))
    · set G : (Fin n → ℝ) × ℝ → (Fin m → ℝ) := fun q => q.2 • g (e.symm q.1) with hG
      have hfe : ContDiffOn ℝ ∞ (g ∘ e.symm) e.target :=
        contMDiffOn_iff_contDiffOn.mp (hg.comp_contMDiffOn (contMDiffOn_chart_symm (x := x)))
      have hGc : ContDiffOn ℝ 1 G (e.target ×ˢ univ) := by
        refine (contDiff_snd.contDiffOn).smul ?_
        exact (hfe.of_le (mod_cast le_top)).comp contDiff_fst.contDiffOn fun q hq => hq.1
      have himg : (fun p : M × ℝ => p.2 • g p.1) ''
          ((e.source ∩ e ⁻¹' closedBall (e x) r) ×ˢ univ) ⊆ G '' (closedBall (e x) r ×ˢ univ) := by
        rintro _ ⟨⟨y, s⟩, ⟨⟨hy, hyb⟩, -⟩, rfl⟩
        refine ⟨(e y, s), ⟨hyb, mem_univ _⟩, ?_⟩
        simp [hG, e.left_inv hy]
      refine (dimH_mono himg).trans ?_
      refine (DifferentiableOn.dimH_image_le
        ((hGc.mono (prod_mono hball Subset.rfl)).differentiableOn one_ne_zero)).trans ?_
      refine (dimH_mono (subset_univ _)).trans ?_
      rw [Real.dimH_univ_eq_finrank]
      simp
  have hdim : dimH (range fun p : M × ℝ => p.2 • g p.1) ≤ (n + 1 : ℕ) := by
    choose U hU hd using hcover
    obtain ⟨s, hs⟩ := finite_cover_nhds hU
    have e : (range fun p : M × ℝ => p.2 • g p.1) =
        ⋃ x ∈ (s : Set M), (fun p : M × ℝ => p.2 • g p.1) '' (U x ×ˢ univ) := by
      apply Subset.antisymm
      · rintro _ ⟨⟨y, t⟩, rfl⟩
        have : y ∈ ⋃ x ∈ s, U x := hs ▸ mem_univ y
        simp only [mem_iUnion] at this ⊢
        obtain ⟨x, hx, hy⟩ := this
        exact ⟨x, hx, (y, t), ⟨hy, mem_univ _⟩, rfl⟩
      · exact iUnion₂_subset fun _ _ => image_subset_range _ _
    rw [e, dimH_bUnion s.countable_toSet]
    exact iSup₂_le fun x _ => hd x
  refine dense_compl_of_dimH_lt_finrank (lt_of_le_of_lt hdim ?_)
  rw [Module.finrank_fin_fun]
  exact_mod_cast hm

def negFirst (m : ℕ) [NeZero m] : (Fin m → ℝ) ≃L[ℝ] (Fin m → ℝ) :=
  (LinearEquiv.ofInvolutive
    ({ toFun := fun v => update v 0 (-v 0)
       map_add' := fun u v => by
         funext i
         by_cases h : i = 0
         · subst h
           simp [add_comm]
         · simp [h]
       map_smul' := fun c v => by
         funext i
         by_cases h : i = 0
         · subst h
           simp
         · simp [h] } : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ))
    fun v => by
      change update (update v 0 (-v 0)) 0 (-update v 0 (-v 0) 0) = v
      rw [update_self, neg_neg, update_idem, update_eq_self]).toContinuousLinearEquiv

theorem negFirst_apply {m : ℕ} [NeZero m] (v : Fin m → ℝ) : negFirst m v = update v 0 (-v 0) := rfl

theorem negFirst_negFirst {m : ℕ} [NeZero m] (v : Fin m → ℝ) : negFirst m (negFirst m v) = v := by
  rw [negFirst_apply, negFirst_apply, update_self, neg_neg, update_idem, update_eq_self]

theorem det_diagonal_map {m : ℕ} (d : Fin m → ℝ) (L : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ))
    (h : ∀ v i, L v i = d i * v i) : L.det = ∏ i, d i := by
  have e : LinearMap.toMatrix' L.toLinearMap = Matrix.diagonal d := by
    ext i j
    rw [LinearMap.toMatrix'_apply, Matrix.diagonal_apply]
    change L (Pi.single j 1) i = _
    rw [h]
    by_cases c : i = j
    · subst c
      simp
    · simp [c]
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix', e, Matrix.det_diagonal]

theorem det_negFirst (m : ℕ) [NeZero m] :
    (negFirst m : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ)).det = -1 := by
  rw [det_diagonal_map (update (1 : Fin m → ℝ) 0 (-1))]
  · rw [Finset.prod_update_of_mem (Finset.mem_univ _)]
    simp
  · intro v i
    change update v 0 (-v 0) i = _
    by_cases h : i = 0
    · subst h
      simp
    · simp [h]

theorem exists_positive_map {k : ℕ} [NeZero k] (hk : 1 < k) (d : Fin k → ℝ) (hd : d ≠ 0) :
    ∃ A : (Fin k → ℝ) ≃L[ℝ] (Fin k → ℝ), 0 < (A : (Fin k → ℝ) →L[ℝ] (Fin k → ℝ)).det ∧
      A d = Pi.single 0 1 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hd
  set sw := LinearEquiv.funCongrLeft ℝ ℝ (Equiv.swap (0 : Fin k) i) with hsw
  set d' := sw d with hd'
  have hd0 : d' 0 ≠ 0 := by
    change d (Equiv.swap 0 i 0) ≠ 0
    rwa [Equiv.swap_apply_left]
  set C : (Fin k → ℝ) →ₗ[ℝ] (Fin k → ℝ) :=
    LinearMap.id + ((d' 0)⁻¹ • LinearMap.proj 0).smulRight (Pi.single 0 1 - d') with hC
  have hCap : ∀ v, C v = v + (v 0 / d' 0) • (Pi.single 0 1 - d') := fun v => by
    rw [div_eq_inv_mul]
    rfl
  have hCinj : Injective C := by
    refine (injective_iff_map_eq_zero C).mpr fun v hv => ?_
    rw [hCap] at hv
    have h0 := congrFun hv 0
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.single_eq_same, smul_eq_mul,
      Pi.zero_apply] at h0
    have e : v 0 + v 0 / d' 0 * (1 - d' 0) = v 0 / d' 0 := by
      field_simp
      ring
    rw [e] at h0
    rwa [h0, zero_smul, add_zero] at hv
  have hCd : C d' = Pi.single 0 1 := by
    rw [hCap, div_self hd0, one_smul, add_sub_cancel]
  set A₀ := (sw.trans (LinearEquiv.ofInjectiveEndo C hCinj)).toContinuousLinearEquiv with hA₀
  have hA₀d : A₀ d = Pi.single 0 1 := hCd
  have hdet : (A₀ : (Fin k → ℝ) →L[ℝ] (Fin k → ℝ)).det ≠ 0 :=
    (LinearEquiv.isUnit_det' A₀.toLinearEquiv).ne_zero
  rcases lt_or_gt_of_ne hdet with hneg | hpos
  swap
  · exact ⟨A₀, hpos, hA₀d⟩
  set j : Fin k := ⟨1, hk⟩ with hj
  have hj0 : j ≠ 0 := fun h => by
    have := congrArg Fin.val h
    simp [hj] at this
  set ρ : (Fin k → ℝ) →ₗ[ℝ] (Fin k → ℝ) :=
    LinearMap.pi fun a => (update (1 : Fin k → ℝ) j (-1) a) • LinearMap.proj a with hρ
  have hρap : ∀ v a, ρ v a = update (1 : Fin k → ℝ) j (-1) a * v a := fun _ _ => rfl
  have hρinv : Involutive ρ := fun v => by
    funext a
    rw [hρap, hρap]
    by_cases h : a = j
    · subst h
      simp
    · simp [h]
  set ρe := (LinearEquiv.ofInvolutive ρ hρinv).toContinuousLinearEquiv with hρe
  refine ⟨A₀.trans ρe, ?_, ?_⟩
  · have hρd : (ρe : (Fin k → ℝ) →L[ℝ] (Fin k → ℝ)).det = -1 := by
      rw [det_diagonal_map (update (1 : Fin k → ℝ) j (-1)) _ hρap,
        Finset.prod_update_of_mem (Finset.mem_univ _)]
      simp
    have e : ((A₀.trans ρe : (Fin k → ℝ) ≃L[ℝ] (Fin k → ℝ)) : (Fin k → ℝ) →L[ℝ] (Fin k → ℝ)) =
        (ρe : (Fin k → ℝ) →L[ℝ] (Fin k → ℝ)).comp
          (A₀ : (Fin k → ℝ) →L[ℝ] (Fin k → ℝ)) := rfl
    rw [e]
    change 0 < LinearMap.det ((ρe : (Fin k → ℝ) →L[ℝ] (Fin k → ℝ)).toLinearMap.comp
      (A₀ : (Fin k → ℝ) →L[ℝ] (Fin k → ℝ)).toLinearMap)
    rw [LinearMap.det_comp]
    change 0 < (ρe : (Fin k → ℝ) →L[ℝ] (Fin k → ℝ)).det *
      (A₀ : (Fin k → ℝ) →L[ℝ] (Fin k → ℝ)).det
    rw [hρd]
    linarith
  · change ρ (A₀ d) = _
    rw [hA₀d]
    funext a
    rw [hρap]
    by_cases h : a = j
    · subst h
      rw [Pi.single_eq_of_ne hj0, mul_zero]
    · simp [h]

section Ball

variable {n : ℕ}

def stretchFactor (ν s : ℝ) : ℝ := ν + (1 - ν) * Real.smoothTransition ((s - 9 / 16) / (13 / 64))

theorem stretchFactor_of_le {ν s : ℝ} (h : s ≤ 9 / 16) : stretchFactor ν s = ν := by
  rw [stretchFactor, Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num)), mul_zero, add_zero]

theorem stretchFactor_of_ge {ν s : ℝ} (h : 49 / 64 ≤ s) : stretchFactor ν s = 1 := by
  rw [stretchFactor, Real.smoothTransition.one_of_one_le
    (by rw [le_div_iff₀ (by norm_num)]; linarith), mul_one]
  ring

theorem stretchFactor_monotone {ν : ℝ} (h : ν ≤ 1) : Monotone (stretchFactor ν) := fun a b hab => by
  have h1 : Real.smoothTransition ((a - 9 / 16) / (13 / 64)) ≤
      Real.smoothTransition ((b - 9 / 16) / (13 / 64)) :=
    Real.smoothTransition.monotone (div_le_div_of_nonneg_right (by linarith) (by norm_num))
  have h2 := mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr h)
  unfold stretchFactor
  linarith

theorem le_stretchFactor {ν : ℝ} (h : ν ≤ 1) (s : ℝ) : ν ≤ stretchFactor ν s :=
  le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr h) (Real.smoothTransition.nonneg _))

theorem contDiff_stretchFactor (ν : ℝ) : ContDiff ℝ ∞ (stretchFactor ν) :=
  contDiff_const.add (contDiff_const.mul (Real.smoothTransition.contDiff.comp
    ((contDiff_id.sub contDiff_const).div_const _)))

theorem exists_stretch (n : ℕ) {ν : ℝ} (hν : 0 < ν) (hν1 : ν ≤ 1) :
    ∃ m : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n),
      ContDiff ℝ ∞ m ∧ ContDiff ℝ ∞ m.symm ∧ (∀ z, ‖z‖ ≤ 3 / 4 → m z = ν • z) ∧
        ∀ z, 7 / 8 ≤ ‖z‖ → m z = z := by
  set f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun z => stretchFactor ν (‖z‖ ^ 2) • z with hf
  have hpos : ∀ s, 0 < stretchFactor ν s := fun s => hν.trans_le (le_stretchFactor hν1 s)
  have hfs : ContDiff ℝ ∞ f :=
    ((contDiff_stretchFactor ν).comp (contDiff_norm_sq ℝ)).smul contDiff_id
  have hnorm : ∀ z, ‖f z‖ = stretchFactor ν (‖z‖ ^ 2) * ‖z‖ := fun z => by
    rw [hf]
    change ‖stretchFactor ν (‖z‖ ^ 2) • z‖ = _
    rw [norm_smul, Real.norm_of_nonneg (hpos _).le]
  set g : ℝ → ℝ := fun r => stretchFactor ν (r ^ 2) * r with hg
  have hgm : StrictMonoOn g (Ici 0) := fun a ha b hb hab => by
    have h1 : stretchFactor ν (a ^ 2) ≤ stretchFactor ν (b ^ 2) :=
      stretchFactor_monotone hν1 (pow_le_pow_left₀ ha hab.le 2)
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right h1 ha)
      (mul_lt_mul_of_pos_left hab (hpos _))
  have hinj : Injective f := by
    intro a b hab
    have h1 : g ‖a‖ = g ‖b‖ := by
      simp only [hg, ← hnorm, hab]
    have h2 : ‖a‖ = ‖b‖ := hgm.injOn (norm_nonneg a) (norm_nonneg b) h1
    change stretchFactor ν (‖a‖ ^ 2) • a = stretchFactor ν (‖b‖ ^ 2) • b at hab
    rw [h2] at hab
    exact smul_right_injective _ (hpos _).ne' hab
  have hsurj : Surjective f := by
    intro w
    by_cases hw : w = 0
    · exact ⟨0, by simp [hf, hw]⟩
    have hw0 : 0 < ‖w‖ := norm_pos_iff.mpr hw
    have hgc : Continuous g := ((contDiff_stretchFactor ν).continuous.comp
      (continuous_pow 2)).mul continuous_id
    have hR : ‖w‖ ≤ g (‖w‖ / ν) := by
      have h1 := mul_le_mul_of_nonneg_right (le_stretchFactor hν1 ((‖w‖ / ν) ^ 2))
        (div_nonneg hw0.le hν.le)
      rwa [mul_div_cancel₀ _ hν.ne'] at h1
    have h0 : g 0 = 0 := by simp [hg]
    obtain ⟨r, hr, e⟩ := intermediate_value_Icc (div_nonneg hw0.le hν.le) hgc.continuousOn
      (show ‖w‖ ∈ Icc (g 0) (g (‖w‖ / ν)) from ⟨by rw [h0]; exact hw0.le, hR⟩)
    refine ⟨(r / ‖w‖) • w, ?_⟩
    have hn : ‖(r / ‖w‖) • w‖ = r := by
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg hr.1 hw0.le), div_mul_cancel₀ _ hw0.ne']
    change stretchFactor ν (‖(r / ‖w‖) • w‖ ^ 2) • (r / ‖w‖) • w = w
    rw [hn, smul_smul, ← mul_div_assoc]
    change (g r / ‖w‖) • w = w
    rw [e, div_self hw0.ne', one_smul]
  have hder : ∀ z, ∃ L : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n),
      HasFDerivAt f (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) z := by
    intro z
    set μ' := deriv (stretchFactor ν) (‖z‖ ^ 2) with hμ'
    have hμ'0 : 0 ≤ μ' := (stretchFactor_monotone hν1).deriv_nonneg
    have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) => ‖y‖ ^ 2) (2 • innerSL ℝ z) z :=
      (hasStrictFDerivAt_norm_sq z).hasFDerivAt
    have h2 : HasFDerivAt (fun y => stretchFactor ν (‖y‖ ^ 2)) (μ' • (2 • innerSL ℝ z)) z :=
      HasDerivAt.comp_hasFDerivAt (f := fun y : EuclideanSpace ℝ (Fin n) => ‖y‖ ^ 2) z
        (((contDiff_stretchFactor ν).differentiable (by simp) _).hasDerivAt) h1
    have h3 := h2.smul (hasFDerivAt_id z)
    set D := stretchFactor ν (‖z‖ ^ 2) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) +
      (μ' • (2 • innerSL ℝ z)).smulRight z with hD
    have hDi : Injective D := by
      refine (injective_iff_map_eq_zero D).mpr fun v hv => ?_
      have h4 : inner ℝ v (D v) = 0 := by rw [hv, inner_zero_right]
      have h5 : D v = stretchFactor ν (‖z‖ ^ 2) • v + (μ' * (2 * inner ℝ z v)) • z := by
        simp [hD, two_smul, two_mul, mul_add]
      rw [h5, inner_add_right, real_inner_smul_right, real_inner_smul_right,
        real_inner_comm v z, real_inner_self_eq_norm_sq] at h4
      have h6 : 0 ≤ μ' * (2 * inner ℝ v z) * inner ℝ v z := by
        have := mul_nonneg hμ'0 (mul_self_nonneg (inner ℝ v z))
        linarith
      have h7 : stretchFactor ν (‖z‖ ^ 2) * ‖v‖ ^ 2 ≤ 0 := by linarith
      have h8 : ‖v‖ ^ 2 = 0 := le_antisymm
        (le_of_not_gt fun c => (mul_pos (hpos _) c).not_ge h7) (sq_nonneg _)
      exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h8)
    refine ⟨(LinearEquiv.ofInjectiveEndo D.toLinearMap hDi).toContinuousLinearEquiv, ?_⟩
    have e : ((LinearEquiv.ofInjectiveEndo D.toLinearMap hDi).toContinuousLinearEquiv :
        EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) = D :=
      ContinuousLinearMap.ext fun _ => rfl
    rw [e]
    exact h3
  have hopen : IsOpenMap f := by
    refine isOpenMap_iff_nhds_le.mpr fun z => ?_
    obtain ⟨L, hL⟩ := hder z
    have h := (hfs.contDiffAt (x := z)).hasStrictFDerivAt' hL (by simp)
    exact h.map_nhds_eq_of_equiv.ge
  set m := (Equiv.ofBijective f ⟨hinj, hsurj⟩).toHomeomorphOfContinuousOpen hfs.continuous hopen
    with hm
  refine ⟨m, hfs, ?_, fun z hz => ?_, fun z hz => ?_⟩
  · choose L hL using hder
    exact m.contDiff_symm (f₀' := L) hL hfs
  · change stretchFactor ν (‖z‖ ^ 2) • z = ν • z
    rw [stretchFactor_of_le]
    have := pow_le_pow_left₀ (norm_nonneg z) hz 2
    linarith
  · change stretchFactor ν (‖z‖ ^ 2) • z = z
    rw [stretchFactor_of_ge, one_smul]
    have := pow_le_pow_left₀ (by norm_num) hz 2
    linarith

theorem exists_reparam {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]
    [T2Space M] [CompactSpace M] (d : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) M)
    (hd : d.source = ball 0 1)
    (hds : SmoothPair 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, Fin n → ℝ) d) {ν : ℝ} (hν : 0 < ν)
    (hν1 : ν ≤ 1) :
    ∃ κ : M ≃ₜ M, ContMDiff (closedModel n) (closedModel n) ∞ κ ∧
      ContMDiff (closedModel n) (closedModel n) ∞ κ.symm ∧
        ∀ z, ‖z‖ ≤ 3 / 4 → κ (d z) = d (ν • z) := by
  obtain ⟨m, hm, hm', hmin, hmout⟩ := exists_stretch n hν hν1
  set K := d '' closedBall 0 (7 / 8) with hK
  have hKc : IsCompact K := (isCompact_closedBall _ _).image_of_continuousOn
    (d.continuousOn.mono (hd ▸ closedBall_subset_ball (by norm_num)))
  have key : ∀ g : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n), ContDiff ℝ ∞ g →
      (∀ z, 7 / 8 ≤ ‖z‖ → g z = z) → (∀ z, ‖z‖ < 1 → ‖g z‖ < 1) ∧
      ∃ G : M → M, ContMDiff (closedModel n) (closedModel n) ∞ G ∧
        (∀ x ∈ d.target, G x = d (g (d.symm x))) ∧ ∀ x ∉ d.target, G x = x := by
    intro g hg hgout
    have hball : ∀ z, ‖z‖ < 1 → ‖g z‖ < 1 := by
      intro z hz
      by_contra c
      have h1 : g (g z) = g z := hgout _ (le_trans (by norm_num) (not_lt.mp c))
      rw [g.injective h1] at c
      exact c hz
    classical
    set G : M → M := fun x => if x ∈ d.target then d (g (d.symm x)) else x with hG
    have h1 : ∀ x ∈ d.target, G x = d (g (d.symm x)) := fun x hx => ite_eq_left hx
    have h2 : ∀ x ∉ d.target, G x = x := fun x hx => ite_eq_right hx
    have hsrc : ∀ x ∈ d.target, g (d.symm x) ∈ d.source := fun x hx => by
      have h := d.map_target hx
      rw [hd, mem_ball_zero_iff] at h ⊢
      exact hball _ h
    refine ⟨hball, G, fun x => ?_, h1, h2⟩
    by_cases hx : x ∈ d.target
    · have h : ContMDiffOn (closedModel n) (closedModel n) ∞ (fun y => d (g (d.symm y)))
          d.target :=
        hds.toFun.comp (hg.contMDiff.comp_contMDiffOn hds.invFun) hsrc
      exact (h.contMDiffAt (d.open_target.mem_nhds hx)).congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (d.open_target.mem_nhds hx) h1)
    · have hxK : x ∈ Kᶜ := fun ⟨z, hz, e⟩ => by
        rw [mem_closedBall_zero_iff] at hz
        exact hx (e ▸ d.map_source (by rw [hd, mem_ball_zero_iff]; linarith))
      have hid : EqOn G id Kᶜ := by
        intro y hy
        by_cases c : y ∈ d.target
        · rw [h1 y c]
          have h3 : 7 / 8 ≤ ‖d.symm y‖ := by
            refine le_of_lt (lt_of_not_ge fun h => hy ?_)
            exact ⟨d.symm y, mem_closedBall_zero_iff.mpr h, d.right_inv c⟩
          rw [hgout _ h3, d.right_inv c]
          rfl
        · exact h2 y c
      exact contMDiffAt_id.congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (hKc.isClosed.isOpen_compl.mem_nhds hxK) hid)
  obtain ⟨hb, G, hG, hG1, hG2⟩ := key m hm hmout
  have hmout' : ∀ z, 7 / 8 ≤ ‖z‖ → m.symm z = z := fun z hz => by
    conv_lhs => rw [← hmout z hz]
    exact m.symm_apply_apply z
  obtain ⟨hb', G', hG', hG'1, hG'2⟩ := key m.symm hm' hmout'
  have inv : ∀ (g g' : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n)) (A A' : M → M),
      (∀ z, ‖z‖ < 1 → ‖g z‖ < 1) → (∀ z, g' (g z) = z) →
      (∀ x ∈ d.target, A x = d (g (d.symm x))) → (∀ x ∉ d.target, A x = x) →
      (∀ x ∈ d.target, A' x = d (g' (d.symm x))) → (∀ x ∉ d.target, A' x = x) →
      LeftInverse A' A := by
    intro g g' A A' hg hgg hA1 hA2 hA'1 hA'2 x
    by_cases c : x ∈ d.target
    · have h3 : g (d.symm x) ∈ d.source := by
        have h := d.map_target c
        rw [hd, mem_ball_zero_iff] at h ⊢
        exact hg _ h
      rw [hA1 x c, hA'1 _ (d.map_source h3), d.left_inv h3, hgg, d.right_inv c]
    · rw [hA2 x c, hA'2 x c]
  let κ : M ≃ₜ M :=
    { toFun := G
      invFun := G'
      left_inv := inv m m.symm G G' hb m.symm_apply_apply hG1 hG2 hG'1 hG'2
      right_inv := inv m.symm m G' G hb' m.apply_symm_apply hG'1 hG'2 hG1 hG2
      continuous_toFun := hG.continuous
      continuous_invFun := hG'.continuous }
  refine ⟨κ, hG, hG', fun z hz => ?_⟩
  have hzs : z ∈ d.source := by
    rw [hd, mem_ball_zero_iff]
    linarith
  change G (d z) = _
  rw [hG1 _ (d.map_source hzs), d.left_inv hzs, hmin z hz]

end Ball

section Tubes

variable {n k : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]
  [CompactSpace M]

abbrev TubeEmbedding (n k : ℕ) {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]
    (T : M × (Fin k → ℝ) → (Fin (n + k) → ℝ)) : Prop :=
  IsSmoothOpenEmbedding ((closedModel n).prod 𝓘(ℝ, Fin k → ℝ)) 𝓘(ℝ, Fin (n + k) → ℝ) T

def tubeCls [NeZero (n + k)] {T : M × (Fin k → ℝ) → (Fin (n + k) → ℝ)}
    (hT : TubeEmbedding n k T) : StableGroup (n + k) k :=
  (Data.ofTube T hT.isOpenEmbedding).cls

omit [CompactSpace M] in
theorem tubeEmbedding_comp {T : M × (Fin k → ℝ) → (Fin (n + k) → ℝ)} (hT : TubeEmbedding n k T)
    (Θ : Ambient (n + k)) (κ : M ≃ₜ M) (hκ : ContMDiff (closedModel n) (closedModel n) ∞ κ)
    (hκ' : ContMDiff (closedModel n) (closedModel n) ∞ κ.symm)
    (A : (Fin k → ℝ) ≃L[ℝ] (Fin k → ℝ)) :
    TubeEmbedding n k fun p => Θ (T (κ p.1, A p.2)) := by
  let K : M ≃ₘ^∞⟮closedModel n, closedModel n⟯ M := ⟨κ.toEquiv, hκ, hκ'⟩
  let P := K.prodCongr A.toDiffeomorph
  refine ⟨Θ.toHomeomorph.isOpenEmbedding.comp
    (hT.isOpenEmbedding.comp P.toHomeomorph.isOpenEmbedding), fun p => ?_⟩
  have h1 := P.isLocalDiffeomorph p
  have h2 := hT.isLocalDiffeomorph (P p)
  have h3 := Θ.isLocalDiffeomorph (T (P p))
  exact IsLocalDiffeomorphAt.comp (hf := h1) (hg := IsLocalDiffeomorphAt.comp (hf := h2) (hg := h3))

theorem tubeCls_comp [NeZero (n + k)] {T : M × (Fin k → ℝ) → (Fin (n + k) → ℝ)}
    (hT : TubeEmbedding n k T) (Θ : Ambient (n + k)) (hΘ : Isotopic Θ) (κ : M ≃ₜ M)
    (A : (Fin k → ℝ) ≃L[ℝ] (Fin k → ℝ))
    (hA : 0 < (A : (Fin k → ℝ) →L[ℝ] (Fin k → ℝ)).det)
    (h : TubeEmbedding n k fun p => Θ (T (κ p.1, A p.2))) : tubeCls h = tubeCls hT := by
  have hA' : IsOpenEmbedding fun p : M × (Fin k → ℝ) => T (p.1, A p.2) :=
    hT.isOpenEmbedding.comp
      ((Homeomorph.refl M).prodCongr A.toHomeomorph).isOpenEmbedding
  have h1 : (Data.ofTube _ h.isOpenEmbedding).cls =
      (Data.ofTube _ (Θ.toHomeomorph.isOpenEmbedding.comp hA')).cls :=
    Data.cls_ofTube_congr _ _ κ.toEquiv fun _ _ => rfl
  have h2 : (Data.ofTube _ (Θ.toHomeomorph.isOpenEmbedding.comp hA')).cls =
      (Data.ofTube _ hA').cls := by
    obtain ⟨Φ, h0, h1⟩ := hΘ
    rw [← (Data.ofTube _ hA').cls_move Φ h0]
    have e : Φ.at 1 = Θ.toHomeomorph := Homeomorph.ext h1
    rw [e]
    refine Data.cls_congr ?_ ?_
    · rw [Data.ofTube_zeros, Data.move_zeros, Data.ofTube_zeros]
      ext y
      constructor
      · rintro ⟨x, rfl⟩
        exact ⟨x, (Θ.toHomeomorph.symm_apply_apply _).symm⟩
      · rintro ⟨x, hx⟩
        refine ⟨x, ?_⟩
        change Θ.toHomeomorph (T (x, A 0)) = y
        change T (x, A 0) = Θ.toHomeomorph.symm y at hx
        rw [hx, Θ.toHomeomorph.apply_symm_apply]
    · rintro _ ⟨⟨p, rfl⟩, -⟩
      refine (Data.ofTube_map _ _ p).trans ?_
      change p.2 = (Data.ofTube _ hA').map (Θ.toHomeomorph.symm (Θ.toHomeomorph (T (p.1, A p.2))))
      rw [Θ.toHomeomorph.symm_apply_apply]
      exact (Data.ofTube_map _ hA' p).symm
  have h3 : (Data.ofTube _ hT.isOpenEmbedding).cls = (Data.ofTube _ hA').cls := by
    obtain ⟨γ, hγ, h0, h1, hd⟩ := exists_linearPath _ hA
    set e := (Data.ofTube _ hA') with he
    have hdom : e.dom = (Data.ofTube T hT.isOpenEmbedding).dom := by
      change range (fun p : M × (Fin k → ℝ) => T (p.1, A p.2)) = range T
      exact ((Homeomorph.refl M).prodCongr A.toHomeomorph).surjective.range_comp T
    symm
    refine Data.cls_linear γ hγ (fun t _ => ?_) (fun v => by rw [h0]; rfl) hdom.symm
      fun y hy => ?_
    · have h : IsUnit (LinearMap.det (γ t : (Fin k → ℝ) →ₗ[ℝ] (Fin k → ℝ))) :=
        isUnit_iff_ne_zero.mpr (hd t)
      have hu := (LinearMap.isUnit_iff_isUnit_det _).mpr h
      exact ((Module.End.isUnit_iff _).mp hu).injective
    · change y ∈ range (fun p : M × (Fin k → ℝ) => T (p.1, A p.2)) at hy
      obtain ⟨p, rfl⟩ := hy
      rw [h1]
      change (Data.ofTube T hT.isOpenEmbedding).map (T (p.1, A p.2)) = A (e.map (T (p.1, A p.2)))
      rw [Data.ofTube_map, he]
      exact (congrArg A (Data.ofTube_map _ hA' p)).symm
  exact h1.trans (h2.trans h3.symm)

def scaling (N : ℕ) (c : ℝ) (hc : c ≠ 0) : (Fin N → ℝ) ≃L[ℝ] (Fin N → ℝ) :=
  ContinuousLinearEquiv.smulLeft (Units.mk0 c hc)

theorem det_scaling_pos {N : ℕ} {c : ℝ} (hc : 0 < c) :
    0 < (scaling N c hc.ne' : (Fin N → ℝ) →L[ℝ] (Fin N → ℝ)).det := by
  rw [det_diagonal_map (fun _ => c) _ fun _ _ => rfl]
  exact Finset.prod_pos fun _ _ => hc

theorem exists_rescale [NeZero (n + k)] [T2Space M] {T : M × (Fin k → ℝ) → (Fin (n + k) → ℝ)}
    (hT : TubeEmbedding n k T) (d : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) M)
    (hd : d.source = ball 0 1)
    (hds : SmoothPair 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, Fin n → ℝ) d) {ν : ℝ} (hν : 0 < ν)
    (hν1 : ν ≤ 1) :
    ∃ κ : M ≃ₜ M, (∀ z, ‖z‖ ≤ 3 / 4 → κ (d z) = d (ν • z)) ∧
      ∃ h : TubeEmbedding n k fun p => ν⁻¹ • T (κ p.1, ν • p.2), tubeCls h = tubeCls hT := by
  obtain ⟨κ, hκ, hκ', hκd⟩ := exists_reparam d hd hds hν hν1
  set Θ := linearAmbient (scaling (n + k) ν⁻¹ (inv_ne_zero hν.ne')) with hΘ
  refine ⟨κ, hκd, tubeEmbedding_comp hT Θ κ hκ hκ' (scaling k ν hν.ne'), ?_⟩
  exact tubeCls_comp hT Θ (isotopic_linearAmbient _ (det_scaling_pos (inv_pos.mpr hν))) κ
    (scaling k ν hν.ne') (det_scaling_pos hν) _

theorem exists_flatten [NeZero (n + k)] [T2Space M] {T : M × (Fin k → ℝ) → (Fin (n + k) → ℝ)}
    (hT : TubeEmbedding n k T) (d : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) M)
    (hd : d.source = ball 0 1)
    (hds : SmoothPair 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, Fin n → ℝ) d)
    (P : (Fin k → ℝ) ≃L[ℝ] (Fin k → ℝ))
    (hdet : 0 < (fderiv ℝ (fun y => T (d ((coords n k).symm y).1, P ((coords n k).symm y).2))
      0).det) :
    ∃ T' : M × (Fin k → ℝ) → (Fin (n + k) → ℝ), ∃ h : TubeEmbedding n k T',
      tubeCls h = tubeCls hT ∧
        ∀ z u, ‖z‖ < 3 / 4 → ‖u‖ < 1 → T' (d z, P u) = coords n k (z, u) := by
  set f : (Fin (n + k) → ℝ) → (Fin (n + k) → ℝ) :=
    fun y => T (d ((coords n k).symm y).1, P ((coords n k).symm y).2) with hf
  set U : Set (Fin (n + k) → ℝ) := {y | ((coords n k).symm y).1 ∈ ball 0 1} with hU
  have hUo : IsOpen U := isOpen_ball.preimage (continuous_fst.comp (coords n k).symm.continuous)
  have h0U : (0 : Fin (n + k) → ℝ) ∈ U := by
    change ((coords n k).symm 0).1 ∈ ball 0 1
    rw [map_zero]
    exact mem_ball_self one_pos
  have hfs : ContDiffOn ℝ ∞ f U := by
    refine contMDiffOn_iff_contDiffOn.mp ?_
    have h1 : ContMDiffOn 𝓘(ℝ, Fin (n + k) → ℝ) (closedModel n) ∞
        (fun y => d ((coords n k).symm y).1) U :=
      hds.toFun.comp ((contDiff_fst.comp (coords n k).symm.contDiff).contMDiff.contMDiffOn)
        fun y hy => by rw [hd]; exact hy
    have h2 : ContMDiffOn 𝓘(ℝ, Fin (n + k) → ℝ) 𝓘(ℝ, Fin k → ℝ) ∞
        (fun y => P ((coords n k).symm y).2) U :=
      (P.contDiff.comp (contDiff_snd.comp (coords n k).symm.contDiff)).contMDiff.contMDiffOn
    exact hT.isLocalDiffeomorph.contMDiff.comp_contMDiffOn (h1.prodMk h2)
  set L := fderiv ℝ f 0 with hL
  have hLd : HasFDerivAt f L 0 :=
    ((hfs.contDiffAt (hUo.mem_nhds h0U)).differentiableAt (by simp)).hasFDerivAt
  set Le := L.toContinuousLinearEquivOfDetNeZero hdet.ne' with hLe
  set g : (Fin (n + k) → ℝ) → (Fin (n + k) → ℝ) := fun y => Le.symm (f y - f 0) with hg
  have hgs : ContDiffOn ℝ ∞ g U := Le.symm.contDiff.comp_contDiffOn (hfs.sub contDiffOn_const)
  have hg0 : g 0 = 0 := by simp [hg]
  have hgd : HasFDerivAt g (ContinuousLinearMap.id ℝ (Fin (n + k) → ℝ)) 0 := by
    have h := (Le.symm : (Fin (n + k) → ℝ) →L[ℝ] (Fin (n + k) → ℝ)).hasFDerivAt.comp 0
      (hLd.sub_const (f 0))
    have e : (Le.symm : (Fin (n + k) → ℝ) →L[ℝ] (Fin (n + k) → ℝ)).comp L =
        ContinuousLinearMap.id ℝ (Fin (n + k) → ℝ) :=
      ContinuousLinearMap.ext fun v => Le.symm_apply_apply v
    rw [e] at h
    exact h
  obtain ⟨Ψ, hΨ, r, hr, hΨg⟩ := exists_isotopic_linearize g U hUo h0U hgs hg0 hgd
  have hLinv : 0 < (Le.symm : (Fin (n + k) → ℝ) →L[ℝ] (Fin (n + k) → ℝ)).det := by
    have e : (Le.symm : (Fin (n + k) → ℝ) →L[ℝ] (Fin (n + k) → ℝ)).comp L =
        ContinuousLinearMap.id ℝ (Fin (n + k) → ℝ) :=
      ContinuousLinearMap.ext fun v => Le.symm_apply_apply v
    have h := congrArg ContinuousLinearMap.det e
    change LinearMap.det ((Le.symm : (Fin (n + k) → ℝ) →L[ℝ] (Fin (n + k) → ℝ)).toLinearMap.comp
      L.toLinearMap) = LinearMap.det LinearMap.id at h
    rw [LinearMap.det_comp, LinearMap.det_id] at h
    change (Le.symm : (Fin (n + k) → ℝ) →L[ℝ] (Fin (n + k) → ℝ)).det * L.det = 1 at h
    exact pos_of_mul_pos_left (h ▸ one_pos) hdet.le
  set Θ : Ambient (n + k) := ((translation (-f 0)).trans (linearAmbient Le.symm)).trans Ψ with hΘ
  have hΘi : Isotopic Θ :=
    ((isotopic_translation _).trans (isotopic_linearAmbient _ hLinv)).trans hΨ
  have hΘf : ∀ y, ‖y‖ < r → Θ (f y) = y := fun y hy => by
    change Ψ (Le.symm (f y + -f 0)) = y
    rw [← sub_eq_add_neg]
    exact hΨg y hy
  have h1 : TubeEmbedding n k fun p => Θ (T p) :=
    tubeEmbedding_comp hT Θ (Homeomorph.refl M) contMDiff_id contMDiff_id
      (ContinuousLinearEquiv.refl ℝ _)
  have hc1 : tubeCls h1 = tubeCls hT :=
    tubeCls_comp hT Θ hΘi (Homeomorph.refl M) (ContinuousLinearEquiv.refl ℝ _) (by
      rw [det_diagonal_map (fun _ => 1) _ fun _ _ => (one_mul _).symm]
      simp) h1
  set J := (coords n k : (EuclideanSpace ℝ (Fin n) × (Fin k → ℝ)) →L[ℝ] (Fin (n + k) → ℝ))
    with hJ
  set C : ℝ := ‖J‖ * (1 + 1) + 1 with hC
  have hC0 : 0 < C := by positivity
  set ν : ℝ := min 1 (r / C) with hν
  have hν0 : 0 < ν := lt_min one_pos (div_pos hr hC0)
  obtain ⟨κ, hκd, h2, hc2⟩ := exists_rescale h1 d hd hds hν0 (min_le_left _ _)
  refine ⟨_, h2, hc2.trans hc1, fun z u hz hu => ?_⟩
  have hsmall : ‖coords n k (ν • z, ν • u)‖ < r := by
    have e : ((ν • z, ν • u) : EuclideanSpace ℝ (Fin n) × (Fin k → ℝ)) = ν • (z, u) := rfl
    rw [e, map_smul, norm_smul, Real.norm_of_nonneg hν0.le]
    have h3 : ‖coords n k (z, u)‖ ≤ ‖J‖ * (1 + 1) := by
      refine (J.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      rw [Prod.norm_def]
      exact max_le (by linarith) (by linarith)
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left h3 hν0.le) ?_
    calc ν * (‖J‖ * (1 + 1)) < ν * C := mul_lt_mul_of_pos_left (lt_add_one _) hν0
      _ ≤ r / C * C := mul_le_mul_of_nonneg_right (min_le_right _ _) hC0.le
      _ = r := div_mul_cancel₀ _ hC0.ne'
  change ν⁻¹ • Θ (T (κ (d z), ν • P u)) = _
  have e : T (d (ν • z), P (ν • u)) = f (coords n k (ν • z, ν • u)) := by
    simp only [hf, (coords n k).symm_apply_apply]
  rw [hκd z hz.le, ← map_smul P, e, hΘf _ hsmall,
    show ((ν • z, ν • u) : EuclideanSpace ℝ (Fin n) × (Fin k → ℝ)) = ν • (z, u) from rfl,
    map_smul, inv_smul_smul₀ hν0.ne']

end Tubes

section Charts

variable {n : ℕ}

def euclid (n : ℕ) : EuclideanSpace ℝ (Fin n) ≃L[ℝ] (Fin n → ℝ) :=
  PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin n => ℝ

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]

def discChart (d : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) M) :
    OpenPartialHomeomorph M (Fin n → ℝ) :=
  d.symm.transHomeomorph (euclid n).toHomeomorph

theorem smoothPair_discChart {d : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) M}
    (h : SmoothPair 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, Fin n → ℝ) d) :
    SmoothPair 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, Fin n → ℝ) (discChart d) := by
  refine ⟨?_, ?_⟩
  · exact (euclid n).contDiff.contMDiff.comp_contMDiffOn h.invFun
  · exact h.toFun.comp ((euclid n).symm.contDiff.contMDiff.contMDiffOn) fun _ hy => hy

theorem contDiffOn_transition {e e' : OpenPartialHomeomorph M (Fin n → ℝ)}
    (h : SmoothPair 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, Fin n → ℝ) e)
    (h' : SmoothPair 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, Fin n → ℝ) e') :
    ContDiffOn ℝ ∞ (e.symm.trans e') (e.symm.trans e').source :=
  contMDiffOn_iff_contDiffOn.mp (h.symm.trans h').toFun

theorem det_transition_ne_zero {e e' : OpenPartialHomeomorph M (Fin n → ℝ)}
    (h : SmoothPair 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, Fin n → ℝ) e)
    (h' : SmoothPair 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, Fin n → ℝ) e') {x : M} (hx : x ∈ e.source)
    (hx' : x ∈ e'.source) : (fderiv ℝ (e.symm.trans e') (e x)).det ≠ 0 := by
  set T := e.symm.trans e' with hT
  have hp : e x ∈ T.source := ⟨e.map_source hx, by
    change e.symm (e x) ∈ e'.source
    rwa [e.left_inv hx]⟩
  have h1 : DifferentiableAt ℝ T (e x) :=
    ((contDiffOn_transition h h').contDiffAt (T.open_source.mem_nhds hp)).differentiableAt (by simp)
  have h2 : DifferentiableAt ℝ T.symm (T (e x)) := by
    have h3 : ContDiffOn ℝ ∞ T.symm T.target :=
      contMDiffOn_iff_contDiffOn.mp (h.symm.trans h').invFun
    exact (h3.contDiffAt (T.open_target.mem_nhds (T.map_source hp))).differentiableAt (by simp)
  have hid : (fderiv ℝ T.symm (T (e x))).comp (fderiv ℝ T (e x)) =
      ContinuousLinearMap.id ℝ (Fin n → ℝ) := by
    rw [← fderiv_comp (e x) h2 h1]
    have h3 : T.symm ∘ T =ᶠ[nhds (e x)] id := T.eventually_left_inverse hp
    rw [h3.fderiv_eq, fderiv_id]
  intro h0
  have h3 := congrArg ContinuousLinearMap.det hid
  change LinearMap.det ((fderiv ℝ T.symm (T (e x))).toLinearMap.comp
    (fderiv ℝ T (e x)).toLinearMap) = LinearMap.det LinearMap.id at h3
  rw [LinearMap.det_comp, LinearMap.det_id] at h3
  change _ * (fderiv ℝ T (e x)).det = 1 at h3
  rw [h0, mul_zero] at h3
  exact zero_ne_one h3

end Charts

end Novikov.HomotopySphere.Framed.SumLemma

namespace Novikov.HomotopySphere

open SmoothCobordism (closedModel IsSmoothOpenEmbedding openUnitBall)
open Framed Framed.SumLemma

universe u

variable {n : ℕ} {M : OrientedHomotopySphere.{u} n}

theorem isPositiveChart_of_eventually_eq
    {φ ψ : OpenPartialHomeomorph M.space (Fin n → ℝ)} (hφ : IsPositiveChart M φ)
    (hsub : ψ.source ⊆ φ.source) (h : ∀ x, ψ x = φ x) : IsPositiveChart M ψ := by
  rw [isPositiveChart_iff] at hφ ⊢
  intro x hx
  have hx' := hsub hx
  have he : (φ.symm.trans ψ : (Fin n → ℝ) → (Fin n → ℝ)) =ᶠ[𝓝 (φ x)] id := by
    have h1 : φ.target ∈ 𝓝 (φ x) := φ.open_target.mem_nhds (φ.map_source hx')
    filter_upwards [h1] with w hw
    change ψ (φ.symm w) = w
    rw [h, φ.right_inv hw]
  have hd : (fderiv ℝ (φ.symm.trans ψ) (φ x)).det = 1 := by
    rw [he.fderiv_eq, fderiv_id]
    exact LinearMap.det_id
  rw [chartSign_eq_mul_sign M φ ψ x hx' hx (by rw [hd]; exact one_ne_zero), hd, sign_one,
    SignType.coe_one, one_mul]
  exact hφ x hx'

theorem isPositiveChart_or_negFirst [NeZero n] (φ : OpenPartialHomeomorph M.space (Fin n → ℝ))
    (hc : IsPreconnected φ.source) (x : M.space) (hx : x ∈ φ.source) :
    IsPositiveChart M φ ∨ IsPositiveChart M (φ.transHomeomorph (negFirst n).toHomeomorph) := by
  set ψ := φ.transHomeomorph (negFirst n).toHomeomorph with hψ
  have hx' : x ∈ ψ.source := hx
  have he : (φ.symm.trans ψ : (Fin n → ℝ) → (Fin n → ℝ)) =ᶠ[𝓝 (φ x)] negFirst n := by
    have h1 : φ.target ∈ 𝓝 (φ x) := φ.open_target.mem_nhds (φ.map_source hx)
    filter_upwards [h1] with w hw
    change negFirst n (φ (φ.symm w)) = negFirst n w
    rw [φ.right_inv hw]
  have hd : (fderiv ℝ (φ.symm.trans ψ) (φ x)).det = -1 := by
    rw [he.fderiv_eq, (negFirst n).fderiv]
    exact det_negFirst n
  have h := chartSign_eq_mul_sign M φ ψ x hx hx' (by rw [hd]; norm_num)
  rw [hd, sign_neg (by norm_num : (-1 : ℝ) < 0), SignType.coe_neg_one, neg_one_mul] at h
  rcases Int.isUnit_iff.mp (isUnit_chartSign M φ x hx) with a | a <;>
    rcases Int.isUnit_iff.mp (isUnit_generatorSign.{u} n) with b | b
  · exact Or.inl (isPositiveChart_of_isPreconnected M φ hc x hx (a.trans b.symm))
  · exact Or.inr (isPositiveChart_of_isPreconnected M ψ hc x hx' (by rw [h, a, b]))
  · exact Or.inr (isPositiveChart_of_isPreconnected M ψ hc x hx' (by rw [h, a, b, neg_neg]))
  · exact Or.inl (isPositiveChart_of_isPreconnected M φ hc x hx (a.trans b.symm))

theorem connectedSpace_space (hn : 1 ≤ n) : ConnectedSpace M.space := by
  obtain ⟨e⟩ := M.homotopyEquivSphere
  have hr : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin (n + 1))) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    exact_mod_cast Nat.lt_succ_of_le hn
  have hs : PathConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
    isPathConnected_iff_pathConnectedSpace.mp (isPathConnected_sphere hr 0 zero_le_one)
  obtain ⟨H⟩ := e.left_inv
  have h1 : ∀ x : M.space, Joined (e.invFun (e.toFun x)) x := fun x =>
    ⟨{ toFun := fun t => H (t, x)
       continuous_toFun := H.continuous.comp (continuous_id.prodMk continuous_const)
       source' := H.apply_zero x
       target' := H.apply_one x }⟩
  have h2 : ∀ x y : M.space, Joined x y := fun x y =>
    (h1 x).symm.trans (((PathConnectedSpace.joined (e.toFun x) (e.toFun y)).map
      e.invFun.continuous).trans (h1 y))
  have : PathConnectedSpace M.space := ⟨inferInstance, h2⟩
  infer_instance

theorem positive_of_positive_at [NeZero n] {k : ℕ} (hn : 1 ≤ n)
    (T : M.space × (Fin k → ℝ) → (Fin (n + k) → ℝ)) (hT : TubeEmbedding n k T)
    (x₀ : M.space) (φ₀ : OpenPartialHomeomorph M.space (Fin n → ℝ))
    (hφ₀ : SmoothPair 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, Fin n → ℝ) φ₀) (hx₀ : x₀ ∈ φ₀.source)
    (hp₀ : IsPositiveChart M φ₀)
    (h₀ : 0 < (fderiv ℝ (tubeInChart T φ₀) (Fin.append (φ₀ x₀) 0)).det) (x : M.space) :
    ∃ φ ∈ IsManifold.maximalAtlas (closedModel n) ∞ M.space, x ∈ φ.source ∧ IsPositiveChart M φ ∧
      0 < (fderiv ℝ (tubeInChart T φ) (Fin.append (φ x) 0)).det := by
  set D : OpenPartialHomeomorph M.space (Fin n → ℝ) → M.space → ℝ := fun φ y =>
    (fderiv ℝ (tubeInChart T φ) (Fin.append (φ y) 0)).det with hD
  set p : (Fin (n + k) → ℝ) → (Fin n → ℝ) := fun w i => w (Fin.castAdd k i) with hp
  set q : (Fin (n + k) → ℝ) → (Fin k → ℝ) := fun w j => w (Fin.natAdd n j) with hq
  have hpc : ContDiff ℝ ∞ p := contDiff_pi.mpr fun i => contDiff_pi.mp contDiff_id _
  have hqc : ContDiff ℝ ∞ q := contDiff_pi.mpr fun j => contDiff_pi.mp contDiff_id _
  have hpa : ∀ (a : Fin n → ℝ) (b : Fin k → ℝ), p (Fin.append a b) = a := fun a b =>
    funext fun i => Fin.append_left a b i
  have hqa : ∀ (a : Fin n → ℝ) (b : Fin k → ℝ), q (Fin.append a b) = b := fun a b =>
    funext fun j => Fin.append_right a b j
  have happ : ∀ w, Fin.append (p w) (q w) = w := fun w => by
    funext i
    induction i using Fin.addCases with
    | left i => rw [Fin.append_left]
    | right j => rw [Fin.append_right]
  have htube : ∀ φ : OpenPartialHomeomorph M.space (Fin n → ℝ),
      SmoothPair 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, Fin n → ℝ) φ →
      ContDiffOn ℝ ∞ (tubeInChart T φ) (p ⁻¹' φ.target) := by
    intro φ hφ
    refine contMDiffOn_iff_contDiffOn.mp ?_
    have h1 : ContMDiffOn 𝓘(ℝ, Fin (n + k) → ℝ) (closedModel n) ∞ (fun w => φ.symm (p w))
        (p ⁻¹' φ.target) :=
      hφ.invFun.comp hpc.contMDiff.contMDiffOn fun w hw => hw
    exact hT.isLocalDiffeomorph.contMDiff.comp_contMDiffOn
      (h1.prodMk hqc.contMDiff.contMDiffOn)
  have hcont : ∀ φ : OpenPartialHomeomorph M.space (Fin n → ℝ),
      SmoothPair 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, Fin n → ℝ) φ → ContinuousOn (D φ) φ.source := by
    intro φ hφ
    have ho : IsOpen (p ⁻¹' φ.target) := φ.open_target.preimage hpc.continuous
    have h1 := (htube φ hφ).continuousOn_fderiv_of_isOpen ho (mod_cast le_top)
    have h2 : ContinuousOn (fun y => Fin.append (φ y) (0 : Fin k → ℝ)) φ.source := by
      have h3 : Continuous fun a : Fin n → ℝ => Fin.append a (0 : Fin k → ℝ) := by
        refine continuous_pi fun i => ?_
        induction i using Fin.addCases with
        | left i => simpa only [Fin.append_left] using continuous_apply i
        | right j => simpa only [Fin.append_right] using continuous_const
      exact h3.comp_continuousOn φ.continuousOn
    exact ContinuousLinearMap.continuous_det.comp_continuousOn
      (h1.comp h2 fun y hy => by
        change p (Fin.append (φ y) 0) ∈ φ.target
        rw [hpa]
        exact φ.map_source hy)
  have hchange : ∀ φ ψ : OpenPartialHomeomorph M.space (Fin n → ℝ),
      SmoothPair 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, Fin n → ℝ) φ →
      SmoothPair 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, Fin n → ℝ) ψ → IsPositiveChart M φ → IsPositiveChart M ψ →
      ∀ y ∈ φ.source, y ∈ ψ.source → ∃ c > 0, D φ y = D ψ y * c := by
    intro φ ψ hφ hψ pφ pψ y hy hy'
    set τ := φ.symm.trans ψ with hτ
    have hτp : φ y ∈ τ.source := ⟨φ.map_source hy, by
      change φ.symm (φ y) ∈ ψ.source
      rwa [φ.left_inv hy]⟩
    set G : (Fin (n + k) → ℝ) → (Fin (n + k) → ℝ) := fun w => Fin.append (τ (p w)) (q w) with hG
    set w₀ := Fin.append (φ y) (0 : Fin k → ℝ) with hw₀
    have hpw : p w₀ = φ y := hpa _ _
    have hτd : DifferentiableAt ℝ τ (p w₀) := by
      rw [hpw]
      exact ((contDiffOn_transition hφ hψ).contDiffAt
        (τ.open_source.mem_nhds hτp)).differentiableAt (by simp)
    set A := fderiv ℝ τ (φ y) with hA
    have hAd : HasFDerivAt τ A (p w₀) := by
      rw [hA, ← hpw]
      exact hτd.hasFDerivAt
    set P : (Fin (n + k) → ℝ) →L[ℝ] (Fin n → ℝ) :=
      ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (Fin.castAdd k i) with hP
    set Q : (Fin (n + k) → ℝ) →L[ℝ] (Fin k → ℝ) :=
      ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj (Fin.natAdd n j) with hQ
    set E : ((Fin n → ℝ) × (Fin k → ℝ)) ≃L[ℝ] (Fin (n + k) → ℝ) :=
      ((euclid n).symm.prodCongr (ContinuousLinearEquiv.refl ℝ _)).trans (coords n k) with hE
    have hEa : ∀ a b, E (a, b) = Fin.append a b := fun a b => rfl
    have hEs : ∀ w, E.symm w = (p w, q w) := fun w => by
      rw [ContinuousLinearEquiv.symm_apply_eq, hEa, happ]
    set DG : (Fin (n + k) → ℝ) →L[ℝ] (Fin (n + k) → ℝ) :=
      (E : ((Fin n → ℝ) × (Fin k → ℝ)) →L[ℝ] (Fin (n + k) → ℝ)).comp
        ((A.prodMap (ContinuousLinearMap.id ℝ (Fin k → ℝ))).comp
          (E.symm : (Fin (n + k) → ℝ) →L[ℝ] ((Fin n → ℝ) × (Fin k → ℝ)))) with hDG
    have hGd : HasFDerivAt G DG w₀ := by
      have e : G = fun w => E (Prod.map τ id (E.symm w)) := funext fun w => by
        rw [hEs]
        rfl
      rw [e]
      have h1 : HasFDerivAt (Prod.map τ (id : (Fin k → ℝ) → (Fin k → ℝ)))
          (A.prodMap (ContinuousLinearMap.id ℝ (Fin k → ℝ))) (E.symm w₀) := by
        rw [hEs]
        exact HasFDerivAt.prodMap (p w₀, q w₀) hAd (hasFDerivAt_id _)
      exact E.hasFDerivAt.comp w₀ (h1.comp w₀ E.symm.hasFDerivAt)
    have hDGdet : DG.det = A.det := by
      have e : DG.toLinearMap = E.toLinearEquiv.toLinearMap ∘ₗ
          (A.toLinearMap.prodMap LinearMap.id) ∘ₗ E.toLinearEquiv.symm.toLinearMap := rfl
      change LinearMap.det DG.toLinearMap = _
      rw [e, LinearMap.det_conj, LinearMap.det_prodMap, LinearMap.det_id, mul_one]
    have hApos : 0 < A.det :=
      det_pos_of_isPositiveChart pφ pψ y hy hy' (det_transition_ne_zero hφ hψ hy hy')
    have hτy : τ (φ y) = ψ y := by
      change ψ (φ.symm (φ y)) = ψ y
      rw [φ.left_inv hy]
    have hGw : G w₀ = Fin.append (ψ y) 0 := by
      simp only [hG, hw₀, hpa, hqa, hτy]
    have heq : tubeInChart T φ =ᶠ[𝓝 w₀] tubeInChart T ψ ∘ G := by
      have h1 : ∀ᶠ w in 𝓝 w₀, p w ∈ τ.source := by
        refine hpc.continuous.continuousAt.preimage_mem_nhds (τ.open_source.mem_nhds ?_)
        rw [hpw]
        exact hτp
      filter_upwards [h1] with w hw
      change T (φ.symm (p w), q w) = T (ψ.symm (p (G w)), q (G w))
      have e1 : p (G w) = τ (p w) := hpa _ _
      have e2 : q (G w) = q w := hqa _ _
      have e3 : τ (p w) = ψ (φ.symm (p w)) := rfl
      rw [e1, e2, e3]
      exact (congrArg (fun a => T (a, q w)) (ψ.left_inv hw.2)).symm
    have hψd : DifferentiableAt ℝ (tubeInChart T ψ) (G w₀) := by
      rw [hGw]
      refine ((htube ψ hψ).contDiffAt ((ψ.open_target.preimage hpc.continuous).mem_nhds ?_)
        ).differentiableAt (by simp)
      change p (Fin.append (ψ y) 0) ∈ ψ.target
      rw [hpa]
      exact ψ.map_source hy'
    have hder : fderiv ℝ (tubeInChart T φ) w₀ =
        (fderiv ℝ (tubeInChart T ψ) (Fin.append (ψ y) 0)).comp DG := by
      rw [heq.fderiv_eq, fderiv_comp w₀ hψd hGd.differentiableAt, hGd.fderiv, hGw]
    refine ⟨A.det, hApos, ?_⟩
    change (fderiv ℝ (tubeInChart T φ) w₀).det = _
    rw [hder, ← hDGdet]
    exact LinearMap.det_comp _ _
  have hne : ∀ φ : OpenPartialHomeomorph M.space (Fin n → ℝ),
      SmoothPair 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, Fin n → ℝ) φ → ∀ y ∈ φ.source, D φ y ≠ 0 := by
    intro φ hφ y hy
    set w₀ := Fin.append (φ y) (0 : Fin k → ℝ) with hw₀
    have hpw : p w₀ = φ y := hpa _ _
    set W := p ⁻¹' φ.target with hW
    have hWo : IsOpen W := φ.open_target.preimage hpc.continuous
    have hw₀W : w₀ ∈ W := by
      change p w₀ ∈ φ.target
      rw [hpw]
      exact φ.map_source hy
    have htd : DifferentiableAt ℝ (tubeInChart T φ) w₀ :=
      ((htube φ hφ).contDiffAt (hWo.mem_nhds hw₀W)).differentiableAt (by simp)
    set z₀ := tubeInChart T φ w₀ with hz₀
    have hz₀T : z₀ = T (y, 0) := by
      change T (φ.symm (p w₀), q w₀) = _
      rw [hpw, φ.left_inv hy, hw₀, hqa]
    have h := hT.isLocalDiffeomorph (y, 0)
    set inv := h.localInverse with hinv
    have hzs : z₀ ∈ inv.source := hz₀T ▸ h.localInverse_mem_source
    have hinvy : inv z₀ = (y, 0) := by
      rw [hz₀T]
      exact h.localInverse_left_inv h.localInverse_mem_target
    set g : (Fin (n + k) → ℝ) → (Fin (n + k) → ℝ) :=
      fun z => Fin.append (φ (inv z).1) (inv z).2 with hg
    have hgd : DifferentiableAt ℝ g z₀ := by
      have h1 : ContMDiffAt 𝓘(ℝ, Fin (n + k) → ℝ) ((closedModel n).prod 𝓘(ℝ, Fin k → ℝ)) ∞
          inv z₀ := by
        rw [hz₀T]
        exact h.contMDiffAt_localInverse
      have h2 : ContMDiffAt 𝓘(ℝ, Fin (n + k) → ℝ) 𝓘(ℝ, Fin n → ℝ) ∞ (fun z => φ (inv z).1) z₀ := by
        have h3 : ContMDiffAt (closedModel n) 𝓘(ℝ, Fin n → ℝ) ∞ φ (inv z₀).1 := by
          rw [hinvy]
          exact hφ.toFun.contMDiffAt (φ.open_source.mem_nhds hy)
        exact h3.comp z₀ h1.fst
      have h4 : DifferentiableAt ℝ (fun z => φ (inv z).1) z₀ :=
        (h2.contDiffAt).differentiableAt (by simp)
      have h5 : DifferentiableAt ℝ (fun z => (inv z).2) z₀ :=
        (h1.snd.contDiffAt).differentiableAt (by simp)
      refine differentiableAt_pi.mpr fun i => ?_
      induction i using Fin.addCases with
      | left i =>
        simpa only [hg, Fin.append_left] using differentiableAt_pi.mp h4 i
      | right j =>
        simpa only [hg, Fin.append_right] using differentiableAt_pi.mp h5 j
    have hleft : g ∘ tubeInChart T φ =ᶠ[𝓝 w₀] id := by
      have h1 : ∀ᶠ w in 𝓝 w₀, (φ.symm (p w), q w) ∈ inv.target := by
        have h2 : ContinuousAt (fun w => (φ.symm (p w), q w)) w₀ :=
          ((φ.continuousOn_symm.continuousAt (φ.open_target.mem_nhds (hpw ▸ φ.map_source hy))).comp
            hpc.continuous.continuousAt).prodMk hqc.continuous.continuousAt
        refine h2.preimage_mem_nhds (inv.open_target.mem_nhds ?_)
        have e : (φ.symm (p w₀), q w₀) = (y, 0) := by
          rw [hpw, φ.left_inv hy, hw₀, hqa]
        rw [e]
        exact h.localInverse_mem_target
      filter_upwards [h1, hWo.mem_nhds hw₀W] with w hw hwW
      have e : inv (T (φ.symm (p w), q w)) = (φ.symm (p w), q w) := h.localInverse_left_inv hw
      change g (T (φ.symm (p w), q w)) = w
      simp only [hg, e, φ.right_inv hwW, happ]
    have hcomp : (fderiv ℝ g z₀).comp (fderiv ℝ (tubeInChart T φ) w₀) =
        ContinuousLinearMap.id ℝ _ := by
      rw [← fderiv_comp w₀ hgd htd, hleft.fderiv_eq, fderiv_id]
    intro h0
    have h1 := congrArg ContinuousLinearMap.det hcomp
    change LinearMap.det ((fderiv ℝ g z₀).toLinearMap.comp
      (fderiv ℝ (tubeInChart T φ) w₀).toLinearMap) = LinearMap.det LinearMap.id at h1
    rw [LinearMap.det_comp, LinearMap.det_id] at h1
    change (fderiv ℝ g z₀).det * D φ y = 1 at h1
    rw [h0, mul_zero] at h1
    exact zero_ne_one h1
  have hatlas : ∀ φ : OpenPartialHomeomorph M.space (Fin n → ℝ),
      SmoothPair 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, Fin n → ℝ) φ →
      φ ∈ IsManifold.maximalAtlas (closedModel n) ∞ M.space := fun φ hφ =>
    φ.mem_maximalAtlas_of_contMDiffOn hφ.toFun hφ.invFun
  set Good : Set M.space := {y | ∃ φ : OpenPartialHomeomorph M.space (Fin n → ℝ),
    SmoothPair 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, Fin n → ℝ) φ ∧ y ∈ φ.source ∧ IsPositiveChart M φ ∧
      0 < D φ y} with hGood
  have hGoodo : IsOpen Good := by
    refine isOpen_iff_mem_nhds.mpr fun y ⟨φ, hφ, hy, pφ, hd⟩ => ?_
    have h1 : ∀ᶠ z in 𝓝 y, 0 < D φ z :=
      ((hcont φ hφ).continuousAt (φ.open_source.mem_nhds hy)).eventually (isOpen_Ioi.mem_nhds hd)
    filter_upwards [h1, φ.open_source.mem_nhds hy] with z hz hzs
    exact ⟨φ, hφ, hzs, pφ, hz⟩
  have hGoodc : IsClosed Good := by
    refine isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr fun y hy => ?_)
    obtain ⟨φ, hφa, hys, -, pφ⟩ := exists_isPositiveChart hn M y
    have hφ : SmoothPair 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, Fin n → ℝ) φ :=
      ⟨contMDiffOn_of_mem_maximalAtlas hφa, contMDiffOn_symm_of_mem_maximalAtlas hφa⟩
    have hd : D φ y < 0 :=
      lt_of_le_of_ne (le_of_not_gt fun c => hy ⟨φ, hφ, hys, pφ, c⟩) (hne φ hφ y hys)
    have h1 : ∀ᶠ z in 𝓝 y, D φ z < 0 :=
      ((hcont φ hφ).continuousAt (φ.open_source.mem_nhds hys)).eventually (isOpen_Iio.mem_nhds hd)
    filter_upwards [h1, φ.open_source.mem_nhds hys] with z hz hzs
    rintro ⟨ψ, hψ, hzψ, pψ, hdψ⟩
    obtain ⟨c, hc, e⟩ := hchange φ ψ hφ hψ pφ pψ z hzs hzψ
    exact (mul_pos hdψ hc).not_gt (e ▸ hz)
  have := connectedSpace_space (M := M) hn
  have hall : Good = univ :=
    IsClopen.eq_univ ⟨hGoodc, hGoodo⟩ ⟨x₀, φ₀, hφ₀, hx₀, hp₀, h₀⟩
  obtain ⟨φ, hφ, hxs, pφ, hd⟩ : x ∈ Good := hall ▸ mem_univ x
  exact ⟨φ, hatlas φ hφ, hxs, pφ, hd⟩

end Novikov.HomotopySphere

namespace Novikov.HomotopySphere.Framed.Data

variable {N k : ℕ} [NeZero N]

theorem cls_union_eq_mul (E₁ E₂ : Data N k) (h : Disjoint E₁.dom E₂.dom) (v : Fin N → ℝ)
    (hv : 0 < v 0) (hsep : ∀ τ : ℝ, 0 ≤ τ → ∀ y ∈ E₂.zeros, y + τ • v ∉ E₁.zeros) :
    (E₁.union E₂ h).cls = E₂.cls * E₁.cls := by
  classical
  have h1c : IsCompact E₁.zeros := E₁.isCompact_zeros
  have h2c : IsCompact E₂.zeros := E₂.isCompact_zeros
  obtain ⟨c, hc⟩ : ∃ c, ∀ y ∈ E₁.zeros, y 0 < c := by
    obtain ⟨c, hc⟩ := (h1c.image (continuous_apply (0 : Fin N))).bddAbove
    exact ⟨c + 1, fun y hy => (hc (mem_image_of_mem _ hy)).trans_lt (lt_add_one c)⟩
  obtain ⟨b, hb⟩ : ∃ b, ∀ y ∈ E₂.zeros, b ≤ y 0 := by
    obtain ⟨b, hb⟩ := (h2c.image (continuous_apply (0 : Fin N))).bddBelow
    exact ⟨b, fun y hy => hb (mem_image_of_mem _ hy)⟩
  set τ₀ := max 0 ((c + 1 - b) / v 0) with hτ₀
  have hτ₀0 : 0 ≤ τ₀ := le_max_left _ _
  have hfar : ∀ y ∈ E₂.zeros, c < (y + τ₀ • v) 0 := fun y hy => by
    have h1 : c + 1 - b ≤ τ₀ * v 0 := (div_le_iff₀ hv).mp (le_max_right _ _)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith [hb y hy]
  set S := (fun p : (Fin N → ℝ) × ℝ => p.1 + p.2 • v) '' (E₂.zeros ×ˢ Icc 0 τ₀) with hS
  have hSc : IsCompact S := (h2c.prod isCompact_Icc).image
    (continuous_fst.add (continuous_snd.smul continuous_const))
  have hd : Disjoint E₁.zeros S := by
    refine disjoint_left.mpr ?_
    rintro y hy ⟨⟨z, τ⟩, ⟨hz, hτ⟩, rfl⟩
    exact hsep τ hτ.1 z hz hy
  obtain ⟨δ, hδ, hdisj⟩ := hd.exists_thickenings h1c hSc.isClosed
  set N₁ := E₁.dom ∩ thickening δ E₁.zeros ∩ {y | y 0 < c} with hN₁
  set N₂ := E₂.dom ∩ thickening δ E₂.zeros ∩ {y | c < (y + τ₀ • v) 0} with hN₂
  have hN₁o : IsOpen N₁ := (E₁.isOpen_dom.inter isOpen_thickening).inter
    (isOpen_lt (continuous_apply 0) continuous_const)
  have hN₂o : IsOpen N₂ := (E₂.isOpen_dom.inter isOpen_thickening).inter
    (isOpen_lt continuous_const ((continuous_apply 0).comp (continuous_id.add continuous_const)))
  have hZ₁ : E₁.zeros ⊆ N₁ := fun y hy => ⟨⟨hy.1, self_subset_thickening hδ _ hy⟩, hc y hy⟩
  have hZ₂ : E₂.zeros ⊆ N₂ := fun y hy => ⟨⟨hy.1, self_subset_thickening hδ _ hy⟩, hfar y hy⟩
  have hsh : ∀ y ∈ N₂, ∀ τ ∈ Icc 0 τ₀, y + τ • v ∉ N₁ := by
    rintro y ⟨⟨-, hy⟩, -⟩ τ hτ ⟨⟨-, h1⟩, -⟩
    obtain ⟨z, hz, hdz⟩ := mem_thickening_iff.mp hy
    refine disjoint_left.mp hdisj h1 (mem_thickening_iff.mpr
      ⟨z + τ • v, ⟨(z, τ), ⟨hz, hτ⟩, rfl⟩, ?_⟩)
    rwa [dist_add_right]
  set E₁' := E₁.restrict N₁ hN₁o hZ₁ with hE₁'
  set E₂' := E₂.restrict N₂ hN₂o hZ₂ with hE₂'
  have hdom₁ : E₁'.dom = N₁ := inter_eq_self_of_subset_right fun y hy => hy.1.1
  have hdom₂ : E₂'.dom = N₂ := inter_eq_self_of_subset_right fun y hy => hy.1.1
  have hd12 : Disjoint E₁'.dom E₂'.dom :=
    h.mono inter_subset_left inter_subset_left
  set T : Ambient N := translation (τ₀ • v) with hT
  set E₂m := E₂'.move T.toHomeomorph with hE₂m
  have hTs : ∀ y, T.toHomeomorph.symm y = y - τ₀ • v := fun _ => rfl
  have hdomm : ∀ y, y ∈ E₂m.dom ↔ y - τ₀ • v ∈ N₂ := fun y => by
    change T.toHomeomorph.symm y ∈ E₂'.dom ↔ _
    rw [hTs, hdom₂]
  have hdm : Disjoint E₁'.dom E₂m.dom := by
    refine disjoint_left.mpr fun y h1 h2 => ?_
    rw [hdom₁] at h1
    rw [hdomm] at h2
    exact hsh _ h2 τ₀ ⟨hτ₀0, le_rfl⟩ (by rwa [sub_add_cancel])
  have e0 : (E₁.union E₂ h).cls = (E₁'.union E₂' hd12).cls := by
    refine cls_congr ?_ fun y hy => ?_
    · rw [union_zeros, union_zeros, hE₁', hE₂', restrict_zeros, restrict_zeros]
    · rcases hy.2 with h' | h'
      · rw [union_map_left h h'.1, union_map_left hd12 h']
        rfl
      · rw [union_map_right h h'.1, union_map_right hd12 h']
        rfl
  set s : ℝ → ℝ := fun t => clampUnit t * τ₀ with hs
  have hsm : ∀ t, s t ∈ Icc 0 τ₀ := fun t =>
    ⟨mul_nonneg (clampUnit_mem t).1 hτ₀0, mul_le_of_le_one_left hτ₀0 (clampUnit_mem t).2⟩
  have hsc : Continuous s := continuous_clampUnit.mul continuous_const
  have hs0 : s 0 = 0 := by simp [hs, clampUnit_zero]
  have hs1 : s 1 = τ₀ := by simp [hs, clampUnit_one]
  set W₁ : Set ((Fin N → ℝ) × ℝ) := N₁ ×ˢ univ with hW₁
  set W₂ : Set ((Fin N → ℝ) × ℝ) := (fun p => p.1 - s p.2 • v) ⁻¹' N₂ with hW₂
  have hc2 : Continuous fun p : (Fin N → ℝ) × ℝ => p.1 - s p.2 • v :=
    continuous_fst.sub ((hsc.comp continuous_snd).smul continuous_const)
  have hW₂o : IsOpen W₂ := hN₂o.preimage hc2
  have hW₁o : IsOpen W₁ := hN₁o.prod isOpen_univ
  have hW12 : ∀ p ∈ W₂, p ∉ W₁ := fun p h2 h1 =>
    hsh _ h2 (s p.2) (hsm _) (by rw [sub_add_cancel]; exact h1.1)
  set G : (Fin N → ℝ) × ℝ → (Fin k → ℝ) :=
    fun p => if p ∈ W₁ then E₁.map p.1 else E₂.map (p.1 - s p.2 • v) with hG
  have hG1 : ∀ p ∈ W₁, G p = E₁.map p.1 := fun p hp => ite_eq_left hp
  have hG2 : ∀ p ∈ W₂, G p = E₂.map (p.1 - s p.2 • v) := fun p hp => ite_eq_right (hW12 p hp)
  have hGc : ContinuousOn G (W₁ ∪ W₂) := by
    refine ContinuousOn.union_of_isOpen ?_ ?_ hW₁o hW₂o
    · exact (E₁.continuousOn_map.comp continuousOn_fst fun p hp => hp.1.1.1).congr hG1
    · exact (E₂.continuousOn_map.comp hc2.continuousOn fun p hp => hp.1.1).congr hG2
  have hZ : IsCompact {p | p ∈ W₁ ∪ W₂ ∧ p.2 ∈ Icc (0 : ℝ) 1 ∧ G p = 0} := by
    have e : {p | p ∈ W₁ ∪ W₂ ∧ p.2 ∈ Icc (0 : ℝ) 1 ∧ G p = 0} =
        E₁.zeros ×ˢ Icc (0 : ℝ) 1 ∪
          (fun p : (Fin N → ℝ) × ℝ => (p.1 + s p.2 • v, p.2)) '' (E₂.zeros ×ˢ Icc (0 : ℝ) 1) := by
      ext ⟨y, t⟩
      constructor
      · rintro ⟨hw | hw, ht, h0⟩
        · rw [hG1 _ hw] at h0
          exact Or.inl ⟨⟨hw.1.1.1, h0⟩, ht⟩
        · rw [hG2 _ hw] at h0
          exact Or.inr ⟨(y - s t • v, t), ⟨⟨hw.1.1, h0⟩, ht⟩, by simp⟩
      · rintro (⟨hy, ht⟩ | ⟨⟨z, t'⟩, ⟨hz, ht⟩, e⟩)
        · have hw : (y, t) ∈ W₁ := ⟨hZ₁ hy, mem_univ _⟩
          exact ⟨Or.inl hw, ht, (hG1 _ hw).trans hy.2⟩
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
          have hw : (z + s t' • v, t') ∈ W₂ := by
            change z + s t' • v - s t' • v ∈ N₂
            rw [add_sub_cancel_right]
            exact hZ₂ hz
          refine ⟨Or.inr hw, ht, (hG2 _ hw).trans ?_⟩
          change E₂.map (z + s t' • v - s t' • v) = 0
          rw [add_sub_cancel_right]
          exact hz.2
    rw [e]
    exact (h1c.prod isCompact_Icc).union ((h2c.prod isCompact_Icc).image
      ((continuous_fst.add ((hsc.comp continuous_snd).smul continuous_const)).prodMk
        continuous_snd))
  have hW0 : ∀ y, (y, (0 : ℝ)) ∈ W₂ ↔ y ∈ E₂'.dom := fun y => by
    change y - s 0 • v ∈ N₂ ↔ _
    rw [hs0, zero_smul, sub_zero, hdom₂]
  have hW1 : ∀ y, (y, (1 : ℝ)) ∈ W₂ ↔ y ∈ E₂m.dom := fun y => by
    change y - s 1 • v ∈ N₂ ↔ _
    rw [hs1, hdomm]
  have hWN : ∀ y t, (y, t) ∈ W₁ ↔ y ∈ E₁'.dom := fun y t => by
    rw [hdom₁]
    exact ⟨fun h => h.1, fun h => ⟨h, mem_univ _⟩⟩
  have slice : ∀ (t : ℝ) (B : Data N k) (hB : Disjoint E₁'.dom B.dom),
      (∀ y, (y, t) ∈ W₂ ↔ y ∈ B.dom) → (∀ y ∈ B.dom, B.map y = E₂.map (y - s t • v)) →
      (∀ y, (y, t) ∈ W₁ ∪ W₂ ∧ G (y, t) = 0 ↔ y ∈ (E₁'.union B hB).zeros) ∧
        ∀ y ∈ (E₁'.union B hB).dom, (y, t) ∈ W₁ ∪ W₂ → G (y, t) = (E₁'.union B hB).map y := by
    intro t B hB hBW hBm
    have key : ∀ y ∈ (E₁'.union B hB).dom, G (y, t) = (E₁'.union B hB).map y := by
      rintro y (hy | hy)
      · rw [union_map_left hB hy, hG1 _ ((hWN y t).2 hy)]
        rfl
      · rw [union_map_right hB hy, hG2 _ ((hBW y).2 hy), hBm y hy]
    have hmem : ∀ y, (y, t) ∈ W₁ ∪ W₂ ↔ y ∈ (E₁'.union B hB).dom := fun y =>
      or_congr (hWN y t) (hBW y)
    refine ⟨fun y => ?_, fun y hy _ => key y hy⟩
    constructor
    · rintro ⟨hw, h0⟩
      have hy := (hmem y).1 hw
      exact ⟨hy, (key y hy).symm.trans h0⟩
    · rintro ⟨hy, h0⟩
      exact ⟨(hmem y).2 hy, (key y hy).trans h0⟩
  have h₀ := slice 0 E₂' hd12 hW0 fun y _ => by
    rw [hs0, zero_smul, sub_zero]
    rfl
  have h₁ := slice 1 E₂m hdm hW1 fun y _ => by
    rw [hs1]
    rfl
  have e1 : (E₁'.union E₂' hd12).cls = (E₁'.union E₂m hdm).cls :=
    cls_eq_of_family _ _ (W₁ ∪ W₂) (hW₁o.union hW₂o) G hGc hZ h₀.1 h₁.1 h₀.2 h₁.2
  have e2 : (E₁'.union E₂m hdm).cls = E₂m.cls * E₁'.cls := by
    refine cls_union _ _ hdm c (fun y hy => ?_) fun y hy => ?_
    · rw [hdom₁] at hy
      exact hy.2
    · rw [hdomm] at hy
      have := hy.2
      rwa [mem_ofPred_eq, sub_add_cancel] at this
  have e3 : E₂m.cls = E₂'.cls := by
    obtain ⟨Φ, h0, h1⟩ := isotopic_translation (τ₀ • v)
    have e : Φ.at 1 = T.toHomeomorph := Homeomorph.ext h1
    rw [hE₂m, ← e]
    exact E₂'.cls_move Φ h0
  rw [e0, e1, e2, e3, hE₁', hE₂', cls_restrict, cls_restrict]

end Novikov.HomotopySphere.Framed.Data

namespace Novikov.HomotopySphere

open SmoothCobordism (closedModel IsSmoothOpenEmbedding openUnitBall)
open Framed Framed.SumLemma

universe u

variable {n : ℕ} {M : OrientedHomotopySphere.{u} n}

theorem exists_reflected_disc [NeZero n] (d : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n))
    M.space) (hd : d.source = ball 0 1) :
    ∃ ρ : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n), (∀ z, ‖ρ z‖ = ‖z‖) ∧
      IsPositiveChart M (discChart (ρ.toHomeomorph.transOpenPartialHomeomorph d)) := by
  have hc : IsPreconnected (discChart d).source := by
    have e : (discChart d).source = d '' ball 0 1 := by
      change d.target = _
      rw [← hd]
      exact d.image_source_eq_target.symm
    rw [e]
    exact (convex_ball _ _).isPreconnected.image _ (d.continuousOn.mono hd.ge)
  have hx : d 0 ∈ (discChart d).source :=
    d.map_source (by rw [hd]; exact mem_ball_self one_pos)
  rcases isPositiveChart_or_negFirst (discChart d) hc (d 0) hx with h | h
  · refine ⟨ContinuousLinearEquiv.refl ℝ _, fun _ => rfl, ?_⟩
    exact isPositiveChart_of_eventually_eq h (fun _ hy => hy) fun _ => rfl
  set ρ : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    ((euclid n).trans (negFirst n)).trans (euclid n).symm with hρ
  have hρe : ∀ z, euclid n (ρ z) = negFirst n (euclid n z) := fun z =>
    (euclid n).apply_symm_apply _
  have hρs : ∀ z, ρ.symm z = ρ z := fun z => by
    rw [ContinuousLinearEquiv.symm_apply_eq]
    apply (euclid n).injective
    rw [hρe, hρe, negFirst_negFirst]
  have hρn : ∀ z, ‖ρ z‖ = ‖z‖ := fun z => by
    have h1 : ∀ i, (ρ z) i = if i = 0 then -z 0 else z i := fun i => by
      have := congrFun (hρe z) i
      change (ρ z) i = update (euclid n z) 0 (-euclid n z 0) i at this
      rw [this, update_apply]
      rfl
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
    rw [h1]
    split_ifs with c
    · rw [c, norm_neg]
    · rfl
  refine ⟨ρ, hρn, isPositiveChart_of_eventually_eq h (fun _ hy => hy) fun y => ?_⟩
  change euclid n (ρ.symm (d.symm y)) = negFirst n (euclid n (d.symm y))
  rw [hρs, hρe]

theorem isPositiveChart_push (M₁ : OrientedHomotopySphere.{u} n)
    (old : OpenPartialHomeomorph M₁.space M.space) (U : Opens M₁.space)
    (hU : (U : Set M₁.space) = old.source) (f : U → M.space) (hf : ∀ z, f z = old z.1)
    (hfe : IsOpenEmbedding f) (hor : ∀ z : U, PreservesOrientationAt M₁ M U f hfe z)
    (χ : OpenPartialHomeomorph M₁.space (Fin n → ℝ)) (hχ : IsPositiveChart M₁ χ) :
    IsPositiveChart M (old.symm.trans (χ.restrOpen old.source old.open_source)) := by
  refine isPositiveChart_of_preservesOrientation M₁ M old U hU f hf hfe hor _
    (fun _ hy => hy.2) ?_
  exact isPositiveChart_of_eventually_eq hχ (fun y hy => hy.1) fun _ => rfl

theorem contDiffOn_tubeInChart {k : ℕ} {T : M.space × (Fin k → ℝ) → (Fin (n + k) → ℝ)}
    (hT : TubeEmbedding n k T) (φ : OpenPartialHomeomorph M.space (Fin n → ℝ))
    (hφ : SmoothPair 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, Fin n → ℝ) φ) :
    ContDiffOn ℝ ∞ (tubeInChart T φ) ((fun w i => w (Fin.castAdd k i)) ⁻¹' φ.target) := by
  have hpc : ContDiff ℝ ∞ fun (w : Fin (n + k) → ℝ) (i : Fin n) => w (Fin.castAdd k i) :=
    contDiff_pi.mpr fun i => contDiff_pi.mp contDiff_id _
  have hqc : ContDiff ℝ ∞ fun (w : Fin (n + k) → ℝ) (j : Fin k) => w (Fin.natAdd n j) :=
    contDiff_pi.mpr fun j => contDiff_pi.mp contDiff_id _
  refine contMDiffOn_iff_contDiffOn.mp ?_
  have h1 : ContMDiffOn 𝓘(ℝ, Fin (n + k) → ℝ) (closedModel n) ∞
      (fun w : Fin (n + k) → ℝ => φ.symm fun i => w (Fin.castAdd k i))
      ((fun (w : Fin (n + k) → ℝ) i => w (Fin.castAdd k i)) ⁻¹' φ.target) :=
    hφ.invFun.comp hpc.contMDiff.contMDiffOn fun w hw => hw
  exact hT.isLocalDiffeomorph.contMDiff.comp_contMDiffOn (h1.prodMk hqc.contMDiff.contMDiffOn)

theorem det_fderiv_flat {k : ℕ} {T : M.space × (Fin k → ℝ) → (Fin (n + k) → ℝ)}
    (hT : TubeEmbedding n k T) (d : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) M.space)
    (hd : d.source = ball 0 1) (P : (Fin k → ℝ) ≃L[ℝ] (Fin k → ℝ))
    (φ : OpenPartialHomeomorph M.space (Fin n → ℝ))
    (hφ : SmoothPair 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, Fin n → ℝ) φ) (h0 : d 0 ∈ φ.source)
    (τ : (Fin n → ℝ) → (Fin n → ℝ)) (hτ : ∀ z, τ (euclid n z) = φ (d z))
    (hτd : DifferentiableAt ℝ τ 0) :
    (fderiv ℝ (fun y => T (d ((coords n k).symm y).1, P ((coords n k).symm y).2)) 0).det =
      (fderiv ℝ (tubeInChart T φ) (Fin.append (φ (d 0)) 0)).det *
        ((fderiv ℝ τ 0).det * (P : (Fin k → ℝ) →L[ℝ] (Fin k → ℝ)).det) := by
  set E : ((Fin n → ℝ) × (Fin k → ℝ)) ≃L[ℝ] (Fin (n + k) → ℝ) :=
    ((euclid n).symm.prodCongr (ContinuousLinearEquiv.refl ℝ _)).trans (coords n k) with hE
  have hEa : ∀ a b, E (a, b) = Fin.append a b := fun a b => rfl
  have hEs : ∀ y, (coords n k).symm y = ((euclid n).symm (E.symm y).1, (E.symm y).2) := fun y => by
    rw [ContinuousLinearEquiv.symm_apply_eq]
    change y = E (E.symm y)
    rw [E.apply_symm_apply]
  set G : (Fin (n + k) → ℝ) → (Fin (n + k) → ℝ) := fun y => E (Prod.map τ P (E.symm y)) with hG
  set A := fderiv ℝ τ 0 with hA
  set DG : (Fin (n + k) → ℝ) →L[ℝ] (Fin (n + k) → ℝ) :=
    (E : ((Fin n → ℝ) × (Fin k → ℝ)) →L[ℝ] (Fin (n + k) → ℝ)).comp
      ((A.prodMap (P : (Fin k → ℝ) →L[ℝ] (Fin k → ℝ))).comp
        (E.symm : (Fin (n + k) → ℝ) →L[ℝ] ((Fin n → ℝ) × (Fin k → ℝ)))) with hDG
  have hGd : HasFDerivAt G DG 0 := by
    have h1 : HasFDerivAt (Prod.map τ (P : (Fin k → ℝ) → (Fin k → ℝ)))
        (A.prodMap (P : (Fin k → ℝ) →L[ℝ] (Fin k → ℝ))) (E.symm 0) := by
      rw [map_zero]
      exact HasFDerivAt.prodMap ((0 : Fin n → ℝ), (0 : Fin k → ℝ)) hτd.hasFDerivAt
        (P : (Fin k → ℝ) →L[ℝ] (Fin k → ℝ)).hasFDerivAt
    exact E.hasFDerivAt.comp 0 (h1.comp 0 E.symm.hasFDerivAt)
  have hDGdet : DG.det = A.det * (P : (Fin k → ℝ) →L[ℝ] (Fin k → ℝ)).det := by
    have e : DG.toLinearMap = E.toLinearEquiv.toLinearMap ∘ₗ
        (A.toLinearMap.prodMap (P : (Fin k → ℝ) →L[ℝ] (Fin k → ℝ)).toLinearMap) ∘ₗ
          E.toLinearEquiv.symm.toLinearMap := rfl
    change LinearMap.det DG.toLinearMap = _
    rw [e, LinearMap.det_conj, LinearMap.det_prodMap]
  have hτ0 : τ 0 = φ (d 0) := by
    have h := hτ 0
    rwa [map_zero] at h
  have hG0 : G 0 = Fin.append (φ (d 0)) 0 := by
    change E (τ (E.symm 0).1, P (E.symm 0).2) = _
    rw [map_zero]
    change E (τ 0, P 0) = _
    rw [map_zero, hτ0, hEa]
  have heq : (fun y => T (d ((coords n k).symm y).1, P ((coords n k).symm y).2)) =ᶠ[𝓝 0]
      tubeInChart T φ ∘ G := by
    have h1 : ∀ᶠ y in 𝓝 (0 : Fin (n + k) → ℝ), d ((coords n k).symm y).1 ∈ φ.source := by
      have h2 : ContinuousAt (fun y => d ((coords n k).symm y).1) 0 := by
        refine ContinuousAt.comp (g := d) ?_
          (continuous_fst.comp (coords n k).symm.continuous).continuousAt
        rw [map_zero]
        exact d.continuousAt (by rw [hd]; exact mem_ball_self one_pos)
      refine h2.preimage_mem_nhds (φ.open_source.mem_nhds ?_)
      rw [map_zero]
      exact h0
    filter_upwards [h1] with y hy
    have e1 : τ (E.symm y).1 = φ (d ((coords n k).symm y).1) := by
      rw [hEs, ← hτ, (euclid n).apply_symm_apply]
    change _ = T (φ.symm (fun i => G y (Fin.castAdd k i)), fun j => G y (Fin.natAdd n j))
    have ea : (fun i => G y (Fin.castAdd k i)) = τ (E.symm y).1 :=
      funext fun i => Fin.append_left (τ (E.symm y).1) (P (E.symm y).2) i
    have eb : (fun j => G y (Fin.natAdd n j)) = P (E.symm y).2 :=
      funext fun j => Fin.append_right (τ (E.symm y).1) (P (E.symm y).2) j
    rw [ea, eb, e1, φ.left_inv hy, hEs]
  have htd : DifferentiableAt ℝ (tubeInChart T φ) (G 0) := by
    have ho : IsOpen ((fun (w : Fin (n + k) → ℝ) (i : Fin n) => w (Fin.castAdd k i)) ⁻¹'
        φ.target) := φ.open_target.preimage (by fun_prop)
    refine ((contDiffOn_tubeInChart hT φ hφ).contDiffAt (ho.mem_nhds ?_)).differentiableAt
      (by simp)
    change (fun i => G 0 (Fin.castAdd k i)) ∈ φ.target
    have e : (fun i => G 0 (Fin.castAdd k i)) = φ (d 0) := by
      rw [hG0]
      exact funext fun i => Fin.append_left (φ (d 0)) (0 : Fin k → ℝ) i
    rw [e]
    exact φ.map_source h0
  rw [heq.fderiv_eq, fderiv_comp 0 htd hGd.differentiableAt, hGd.fderiv, hG0, ← hDGdet]
  exact LinearMap.det_comp _ _

theorem hasFDerivAt_inversion_half [NeZero n] :
    HasFDerivAt (inversion (n := n))
      (((euclid n).trans (negFirst n)).trans (euclid n).symm :
        EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
      (EuclideanSpace.single 0 (1 / 2)) := by
  set z₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single 0 (1 / 2) with hz₀
  have hn : ‖z₀‖ = 1 / 2 := by
    rw [hz₀, PiLp.norm_single]
    norm_num
  have h1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) => ‖z‖ ^ 2) (2 • innerSL ℝ z₀) z₀ :=
    (hasStrictFDerivAt_norm_sq z₀).hasFDerivAt
  have hsq : ‖z₀‖ ^ 2 ≠ 0 := by
    rw [hn]
    norm_num
  have h2 := h1.sqrt hsq
  have h3 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) => (√(‖z‖ ^ 2))⁻¹ - 1)
      ((-(√(‖z₀‖ ^ 2) ^ 2)⁻¹) • ((1 / (2 * √(‖z₀‖ ^ 2))) • (2 • innerSL ℝ z₀))) z₀ := by
    have hne : √(‖z₀‖ ^ 2) ≠ 0 := by
      rw [Real.sqrt_sq (norm_nonneg _), hn]
      norm_num
    exact ((hasDerivAt_inv hne).comp_hasFDerivAt
      (f := fun z : EuclideanSpace ℝ (Fin n) => √(‖z‖ ^ 2)) z₀ h2).sub_const 1
  have h4 := h3.smul (hasFDerivAt_id z₀)
  have he : inversion (n := n) =ᶠ[𝓝 z₀]
      fun z => ((√(‖z‖ ^ 2))⁻¹ - 1) • z := by
    have h : ∀ᶠ z in 𝓝 z₀, z ≠ 0 := isOpen_ne.mem_nhds (by
      intro c
      rw [c, norm_zero] at hn
      norm_num at hn)
    filter_upwards [h] with z hz
    rw [Real.sqrt_sq (norm_nonneg _), inversion, sub_div,
      div_self (norm_ne_zero_iff.mpr hz), one_div]
  refine (h4.congr_of_eventuallyEq he).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun w => ?_
  have hs : √(‖z₀‖ ^ 2) = 1 / 2 := by rw [Real.sqrt_sq (norm_nonneg _), hn]
  have hi : inner ℝ z₀ w = 1 / 2 * w 0 := by
    rw [hz₀, EuclideanSpace.inner_single_left]
    simp
  change ((√(‖z₀‖ ^ 2))⁻¹ - 1) • w +
      ((-(√(‖z₀‖ ^ 2) ^ 2)⁻¹) * ((1 / (2 * √(‖z₀‖ ^ 2))) * (2 • inner ℝ z₀ w))) • z₀ =
    (euclid n).symm (negFirst n (euclid n w))
  rw [hs, hi]
  refine (euclid n).injective ?_
  rw [(euclid n).apply_symm_apply]
  funext i
  change (((1 : ℝ) / 2)⁻¹ - 1) * w i +
    ((-(((1 : ℝ) / 2) ^ 2)⁻¹) * ((1 / (2 * (1 / 2))) * (2 • (1 / 2 * w 0)))) * z₀ i =
    update (euclid n w) 0 (-euclid n w 0) i
  rw [update_apply, hz₀, PiLp.single_apply]
  change _ = if i = 0 then -w 0 else w i
  split_ifs with c
  · subst c
    rw [nsmul_eq_mul]
    push_cast
    ring
  · rw [nsmul_eq_mul]
    push_cast
    ring

set_option maxHeartbeats 1000000 in
theorem mul_mem_pontryaginThomSet (hn : 1 ≤ n) {M₁ M₂ M : OrientedHomotopySphere.{u} n}
    (h : Nonempty (ConnectedSum M₁ M₂ M)) {a b : StableStem n} (ha : a ∈ pontryaginThomSet M₁)
    (hb : b ∈ pontryaginThomSet M₂) : a * b ∈ pontryaginThomSet M := by
  obtain ⟨C⟩ := h
  obtain ⟨F₁, rfl⟩ := ha
  obtain ⟨F₂, rfl⟩ := hb
  have : NeZero n := ⟨by omega⟩
  have : NeZero (n + (n + 2)) := ⟨by omega⟩
  have : Nontrivial (Fin (n + (n + 2))) := Fin.nontrivial_iff_two_le.2 (by omega)
  set z₁ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single 0 (1 / 2) with hz₁
  have hz₁n : ‖z₁‖ = 1 / 2 := by
    rw [hz₁, PiLp.norm_single]
    norm_num
  have hz₁0 : z₁ ≠ 0 := fun c => by
    rw [c, norm_zero] at hz₁n
    norm_num at hz₁n
  set w₁ : openUnitBall n := ⟨z₁, mem_ball_zero_iff.mpr (by rw [hz₁n]; norm_num)⟩ with hw₁
  have hw₁c : w₁ ≠ ballCenter n := fun c => hz₁0 (congrArg Subtype.val c)
  have hne₁ : Nonempty (puncture M₁ (C.disc₁ (ballCenter n))) :=
    ⟨⟨C.disc₁ w₁, fun c => hw₁c (C.disc₁_isSmoothOpenEmbedding.isOpenEmbedding.injective c)⟩⟩
  have hne₂ : Nonempty (puncture M₂ (C.disc₂ (ballCenter n))) :=
    ⟨⟨C.disc₂ w₁, fun c => hw₁c (C.disc₂_isSmoothOpenEmbedding.isOpenEmbedding.injective c)⟩⟩
  have : Nonempty (openUnitBall n) := ⟨ballCenter n⟩
  obtain ⟨e₁, he₁s, he₁src, he₁v⟩ := exists_smoothPair_of_opens (openUnitBall n) C.disc₁
    C.disc₁_isSmoothOpenEmbedding
  obtain ⟨e₂, he₂s, he₂src, he₂v⟩ := exists_smoothPair_of_opens (openUnitBall n) C.disc₂
    C.disc₂_isSmoothOpenEmbedding
  obtain ⟨old₁, ho₁s, ho₁src, ho₁v⟩ := exists_smoothPair_of_opens
    (puncture M₁ (C.disc₁ (ballCenter n))) C.old₁ C.old₁_isSmoothOpenEmbedding
  obtain ⟨old₂, ho₂s, ho₂src, ho₂v⟩ := exists_smoothPair_of_opens
    (puncture M₂ (C.disc₂ (ballCenter n))) C.old₂ C.old₂_isSmoothOpenEmbedding
  have he₁b : e₁.source = ball 0 1 := he₁src
  have he₂b : e₂.source = ball 0 1 := he₂src
  obtain ⟨ρ, hρn, hpos₁⟩ := exists_reflected_disc e₁ he₁b
  set d₁ := ρ.toHomeomorph.transOpenPartialHomeomorph e₁ with hd₁
  set d₂ := ρ.toHomeomorph.transOpenPartialHomeomorph e₂ with hd₂
  have hρball : ρ ⁻¹' ball 0 1 = ball 0 1 := by
    ext z
    rw [mem_preimage, mem_ball_zero_iff, mem_ball_zero_iff, hρn]
  have hd₁b : d₁.source = ball 0 1 := by
    change ρ ⁻¹' e₁.source = _
    rw [he₁b, hρball]
  have hd₂b : d₂.source = ball 0 1 := by
    change ρ ⁻¹' e₂.source = _
    rw [he₂b, hρball]
  have hsm : ∀ {X : Type u} [TopologicalSpace X] [ChartedSpace (Fin n → ℝ) X]
      (e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) X),
      SmoothPair 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, Fin n → ℝ) e →
      SmoothPair 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, Fin n → ℝ)
        (ρ.toHomeomorph.transOpenPartialHomeomorph e) := fun e he =>
    ⟨he.toFun.comp ρ.contDiff.contMDiff.contMDiffOn fun _ hz => hz,
      ρ.symm.contDiff.contMDiff.comp_contMDiffOn he.invFun⟩
  have hd₁s := hsm e₁ he₁s
  have hd₂s := hsm e₂ he₂s
  have hd₁0 : d₁ 0 = C.disc₁ (ballCenter n) := by
    change e₁ (ρ 0) = _
    rw [map_zero]
    exact he₁v 0 (mem_ball_self one_pos)
  have hd₂0 : d₂ 0 = C.disc₂ (ballCenter n) := by
    change e₂ (ρ 0) = _
    rw [map_zero]
    exact he₂v 0 (mem_ball_self one_pos)
  have ho₁src' : old₁.source = {d₁ 0}ᶜ := by
    rw [ho₁src, hd₁0]
    rfl
  have ho₂src' : old₂.source = {d₂ 0}ᶜ := by
    rw [ho₂src, hd₂0]
    rfl
  have hcover : old₁.target ∪ old₂.target = univ := by
    refine eq_univ_of_forall fun m => ?_
    have hm : m ∈ range C.old₁ ∪ range C.old₂ := C.covers ▸ mem_univ m
    rcases hm with ⟨⟨x, hx⟩, rfl⟩ | ⟨⟨x, hx⟩, rfl⟩
    · rw [← ho₁v x hx]
      exact Or.inl (old₁.map_source (ho₁src ▸ hx))
    · rw [← ho₂v x hx]
      exact Or.inr (old₂.map_source (ho₂src ▸ hx))
  have hglue₀ : ∀ a ∈ old₁.source, ∀ b ∈ old₂.source, (old₁ a = old₂ b ↔
      ∃ z : EuclideanSpace ℝ (Fin n), z ≠ 0 ∧ ‖z‖ < 1 ∧ e₁ z = a ∧ e₂ (inversion z) = b) := by
    intro a ha b hb
    rw [ho₁src] at ha
    rw [ho₂src] at hb
    rw [ho₁v a ha, ho₂v b hb, C.old_eq_old]
    constructor
    · rintro ⟨s, t, z, w, ht, hz, hw, h1, h2⟩
      have hs : ‖(s : EuclideanSpace ℝ (Fin n))‖ = 1 := mem_sphere_zero_iff_norm.mp s.2
      have hzn : ‖(z : EuclideanSpace ℝ (Fin n))‖ = t := by
        rw [hz, norm_smul, Real.norm_of_nonneg ht.1.le, hs, mul_one]
      have hinv : inversion (z : EuclideanSpace ℝ (Fin n)) = w := by
        rw [inversion, hzn, hw, hz, smul_smul, div_mul_cancel₀ _ ht.1.ne']
      refine ⟨z, norm_pos_iff.mp (hzn ▸ ht.1), hzn ▸ ht.2, ?_, ?_⟩
      · exact (he₁v _ z.2).trans h1
      · rw [hinv]
        exact (he₂v _ w.2).trans h2
    · rintro ⟨z, h0, h1, ha', hb'⟩
      have ht0 : 0 < ‖z‖ := norm_pos_iff.mpr h0
      have hs : (‖z‖⁻¹ • z) ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
        mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm h0)
      have hz : z ∈ openUnitBall n := mem_ball_zero_iff.mpr h1
      have hw : inversion z ∈ openUnitBall n := mem_ball_zero_iff.mpr (by
        rw [norm_inversion h0 h1.le]
        linarith)
      refine ⟨⟨_, hs⟩, ‖z‖, ⟨z, hz⟩, ⟨_, hw⟩, ⟨ht0, h1⟩, (smul_inv_smul₀ ht0.ne' z).symm, ?_,
        (he₁v z hz).symm.trans ha', (he₂v _ hw).symm.trans hb'⟩
      change inversion z = (1 - ‖z‖) • ‖z‖⁻¹ • z
      rw [inversion, smul_smul, div_eq_mul_inv]
  have hρinv : ∀ z, inversion (ρ z) = ρ (inversion z) := fun z => by
    rw [inversion, inversion, hρn, map_smul]
  have hglue : ∀ a ∈ old₁.source, ∀ b ∈ old₂.source, (old₁ a = old₂ b ↔
      ∃ z : EuclideanSpace ℝ (Fin n), z ≠ 0 ∧ ‖z‖ < 1 ∧ d₁ z = a ∧ d₂ (inversion z) = b) := by
    intro a ha b hb
    rw [hglue₀ a ha b hb]
    constructor
    · rintro ⟨z, h0, h1, ha', hb'⟩
      refine ⟨ρ.symm z, ?_, ?_, ?_, ?_⟩
      · exact fun c => h0 (by rw [← ρ.apply_symm_apply z, c, map_zero])
      · rwa [← hρn, ρ.apply_symm_apply]
      · change e₁ (ρ (ρ.symm z)) = a
        rwa [ρ.apply_symm_apply]
      · change e₂ (ρ (inversion (ρ.symm z))) = b
        rwa [← hρinv, ρ.apply_symm_apply]
    · rintro ⟨z, h0, h1, ha', hb'⟩
      refine ⟨ρ z, fun c => h0 (ρ.injective (c.trans (map_zero ρ).symm)), by rwa [hρn], ha', ?_⟩
      rw [hρinv]
      exact hb'
  have hU₁ : (puncture M₁ (C.disc₁ (ballCenter n)) : Set M₁.space) = old₁.source := ho₁src.symm
  have hU₂ : (puncture M₂ (C.disc₂ (ballCenter n)) : Set M₂.space) = old₂.source := ho₂src.symm
  have hf₁ : ∀ z : puncture M₁ (C.disc₁ (ballCenter n)), C.old₁ z = old₁ z.1 := fun z =>
    (ho₁v z.1 z.2).symm
  have hf₂ : ∀ z : puncture M₂ (C.disc₂ (ballCenter n)), C.old₂ z = old₂ z.1 := fun z =>
    (ho₂v z.1 z.2).symm
  set χ₁ := discChart d₁ with hχ₁
  set χ₂ := discChart d₂ with hχ₂
  have hχ₁s := smoothPair_discChart hd₁s
  have hχ₂s := smoothPair_discChart hd₂s
  set ψ₁ := old₁.symm.trans (χ₁.restrOpen old₁.source old₁.open_source) with hψ₁
  have hψ₁p : IsPositiveChart M ψ₁ :=
    isPositiveChart_push M₁ old₁ _ hU₁ C.old₁ hf₁
      C.old₁_isSmoothOpenEmbedding.isOpenEmbedding C.old₁_preservesOrientation χ₁ hpos₁
  have hψ₁s : SmoothPair 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, Fin n → ℝ) ψ₁ :=
    ho₁s.symm.trans (hχ₁s.restr old₁.open_source)
  have hz₁1 : ‖z₁‖ < 1 := by
    rw [hz₁n]
    norm_num
  have hinvz : inversion z₁ = z₁ := by
    rw [inversion, hz₁n]
    norm_num
  have hdz₁ : ∀ z : EuclideanSpace ℝ (Fin n), ‖z‖ < 1 → z ∈ d₁.source := fun z hz => by
    rwa [hd₁b, mem_ball_zero_iff]
  have hdz₂ : ∀ z : EuclideanSpace ℝ (Fin n), ‖z‖ < 1 → z ∈ d₂.source := fun z hz => by
    rwa [hd₂b, mem_ball_zero_iff]
  have hd₁o : ∀ z : EuclideanSpace ℝ (Fin n), z ≠ 0 → ‖z‖ < 1 → d₁ z ∈ old₁.source := by
    intro z h0 h1
    rw [ho₁src']
    exact fun c => h0 (d₁.injOn (hdz₁ z h1) (hdz₁ 0 (by simp)) c)
  have hd₂o : ∀ z : EuclideanSpace ℝ (Fin n), z ≠ 0 → ‖z‖ < 1 → d₂ z ∈ old₂.source := by
    intro z h0 h1
    rw [ho₂src']
    exact fun c => h0 (d₂.injOn (hdz₂ z h1) (hdz₂ 0 (by simp)) c)
  have hψ₁v : ∀ z : EuclideanSpace ℝ (Fin n), z ≠ 0 → ‖z‖ < 1 →
      old₁ (d₁ z) ∈ ψ₁.source ∧ ψ₁ (old₁ (d₁ z)) = euclid n z ∧
        ψ₁.symm (euclid n z) = old₁ (d₁ z) := by
    intro z h0 h1
    have hx := hd₁o z h0 h1
    have h2 : old₁.symm (old₁ (d₁ z)) = d₁ z := old₁.left_inv hx
    refine ⟨⟨old₁.map_source hx, ?_⟩, ?_, ?_⟩
    · change old₁.symm (old₁ (d₁ z)) ∈ χ₁.source ∩ old₁.source
      rw [h2]
      exact ⟨d₁.map_source (hdz₁ z h1), hx⟩
    · change euclid n (d₁.symm (old₁.symm (old₁ (d₁ z)))) = _
      rw [h2, d₁.left_inv (hdz₁ z h1)]
    · change old₁ (d₁ ((euclid n).symm (euclid n z))) = _
      rw [(euclid n).symm_apply_apply]
  have hneg₂ : ¬ IsPositiveChart M₂ χ₂ := by
    intro hpos
    set ψ₂ := old₂.symm.trans (χ₂.restrOpen old₂.source old₂.open_source) with hψ₂
    have hψ₂p : IsPositiveChart M ψ₂ :=
      isPositiveChart_push M₂ old₂ _ hU₂ C.old₂ hf₂
        C.old₂_isSmoothOpenEmbedding.isOpenEmbedding C.old₂_preservesOrientation χ₂ hpos
    have hψ₂s : SmoothPair 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, Fin n → ℝ) ψ₂ :=
      ho₂s.symm.trans (hχ₂s.restr old₂.open_source)
    have hglz : ∀ z : EuclideanSpace ℝ (Fin n), z ≠ 0 → ‖z‖ < 1 →
        old₁ (d₁ z) = old₂ (d₂ (inversion z)) := by
      intro z h0 h1
      have hi1 : ‖inversion z‖ < 1 := by
        rw [norm_inversion h0 h1.le]
        linarith [norm_pos_iff.mpr h0]
      exact (hglue _ (hd₁o z h0 h1) _ (hd₂o _ (inversion_ne_zero h0 h1) hi1)).mpr
        ⟨z, h0, h1, rfl, rfl⟩
    have hψ₂v : ∀ z : EuclideanSpace ℝ (Fin n), z ≠ 0 → ‖z‖ < 1 →
        old₁ (d₁ z) ∈ ψ₂.source ∧ ψ₂ (old₁ (d₁ z)) = euclid n (inversion z) := by
      intro z h0 h1
      have hi := inversion_ne_zero h0 h1
      have hi1 : ‖inversion z‖ < 1 := by
        rw [norm_inversion h0 h1.le]
        linarith [norm_pos_iff.mpr h0]
      have hx := hd₂o _ hi hi1
      have h2 : old₂.symm (old₂ (d₂ (inversion z))) = d₂ (inversion z) := old₂.left_inv hx
      rw [hglz z h0 h1]
      refine ⟨⟨old₂.map_source hx, ?_⟩, ?_⟩
      · change old₂.symm (old₂ (d₂ (inversion z))) ∈ χ₂.source ∩ old₂.source
        rw [h2]
        exact ⟨d₂.map_source (hdz₂ _ hi1), hx⟩
      · change euclid n (d₂.symm (old₂.symm (old₂ (d₂ (inversion z))))) = _
        rw [h2, d₂.left_inv (hdz₂ _ hi1)]
    have h1 := (hψ₁v z₁ hz₁0 hz₁1)
    have h2 := (hψ₂v z₁ hz₁0 hz₁1)
    have hdp := det_pos_of_isPositiveChart hψ₁p hψ₂p _ h1.1 h2.1
      (det_transition_ne_zero hψ₁s hψ₂s h1.1 h2.1)
    rw [h1.2.1] at hdp
    have he : (ψ₁.symm.trans ψ₂ : (Fin n → ℝ) → (Fin n → ℝ)) =ᶠ[𝓝 (euclid n z₁)]
        fun w => euclid n (inversion ((euclid n).symm w)) := by
      have hc : Continuous fun w : Fin n → ℝ => ‖(euclid n).symm w‖ :=
        (euclid n).symm.continuous.norm
      have h3 : ∀ᶠ w in 𝓝 (euclid n z₁), 0 < ‖(euclid n).symm w‖ ∧ ‖(euclid n).symm w‖ < 1 := by
        refine hc.continuousAt.preimage_mem_nhds (Ioo_mem_nhds ?_ ?_) <;>
          rw [(euclid n).symm_apply_apply, hz₁n] <;> norm_num
      filter_upwards [h3] with w hw
      set z := (euclid n).symm w with hz
      have hz0 : z ≠ 0 := norm_pos_iff.mp hw.1
      have ew : w = euclid n z := ((euclid n).apply_symm_apply w).symm
      change ψ₂ (ψ₁.symm w) = _
      rw [ew, (hψ₁v z hz0 hw.2).2.2]
      exact (hψ₂v z hz0 hw.2).2
    have hder : HasFDerivAt (fun w => euclid n (inversion ((euclid n).symm w)))
        (negFirst n : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) (euclid n z₁) := by
      have h3 : HasFDerivAt (inversion (n := n))
          (((euclid n).trans (negFirst n)).trans (euclid n).symm :
            EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
          ((euclid n).symm (euclid n z₁)) := by
        rw [(euclid n).symm_apply_apply]
        exact hasFDerivAt_inversion_half
      have h4 := (euclid n).hasFDerivAt.comp (euclid n z₁)
        (h3.comp (euclid n z₁) (euclid n).symm.hasFDerivAt)
      refine h4.congr_fderiv (ContinuousLinearMap.ext fun w => ?_)
      change euclid n ((euclid n).symm (negFirst n (euclid n ((euclid n).symm w)))) = _
      rw [(euclid n).apply_symm_apply, (euclid n).apply_symm_apply]
      rfl
    rw [he.fderiv_eq, hder.fderiv, det_negFirst] at hdp
    linarith
  set χ₂' := χ₂.transHomeomorph (negFirst n).toHomeomorph with hχ₂'
  have hpos₂ : IsPositiveChart M₂ χ₂' := by
    have hc : IsPreconnected χ₂.source := by
      have e : χ₂.source = d₂ '' ball 0 1 := by
        change d₂.target = _
        rw [← hd₂b]
        exact d₂.image_source_eq_target.symm
      rw [e]
      exact (convex_ball _ _).isPreconnected.image _ (d₂.continuousOn.mono hd₂b.ge)
    exact (isPositiveChart_or_negFirst χ₂ hc (d₂ 0)
      (d₂.map_source (hdz₂ 0 (by simp)))).resolve_left hneg₂
  have hχ₂'s : SmoothPair 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, Fin n → ℝ) χ₂' :=
    ⟨(negFirst n).contDiff.contMDiff.comp_contMDiffOn hχ₂s.toFun,
      hχ₂s.invFun.comp ((negFirst n).symm.contDiff.contMDiff.contMDiffOn) fun _ hy => hy⟩
  have htr : ∀ {M' : OrientedHomotopySphere.{u} n}
      (d : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) M'.space), d.source = ball 0 1 →
      ∀ (χ φ : OpenPartialHomeomorph M'.space (Fin n → ℝ)),
      SmoothPair 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, Fin n → ℝ) χ →
      SmoothPair 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, Fin n → ℝ) φ → d 0 ∈ χ.source → d 0 ∈ φ.source →
      IsPositiveChart M' χ → IsPositiveChart M' φ → 0 < (fderiv ℝ (χ.symm.trans φ) (χ (d 0))).det ∧
        DifferentiableAt ℝ (χ.symm.trans φ) (χ (d 0)) := by
    intro M' d _ χ φ hχ hφ h0 h0' pχ pφ
    have hp : χ (d 0) ∈ (χ.symm.trans φ).source := ⟨χ.map_source h0, by
      change χ.symm (χ (d 0)) ∈ φ.source
      rwa [χ.left_inv h0]⟩
    exact ⟨det_pos_of_isPositiveChart pχ pφ _ h0 h0' (det_transition_ne_zero hχ hφ h0 h0'),
      ((contDiffOn_transition hχ hφ).contDiffAt
        ((χ.symm.trans φ).open_source.mem_nhds hp)).differentiableAt (by simp)⟩
  have hatlas : ∀ {M' : OrientedHomotopySphere.{u} n}
      (φ : OpenPartialHomeomorph M'.space (Fin n → ℝ)),
      φ ∈ IsManifold.maximalAtlas (closedModel n) ∞ M'.space →
      SmoothPair 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, Fin n → ℝ) φ := fun φ hφ =>
    ⟨contMDiffOn_of_mem_maximalAtlas hφ, contMDiffOn_symm_of_mem_maximalAtlas hφ⟩
  have hχ₁0 : χ₁ (d₁ 0) = 0 := by
    change euclid n (d₁.symm (d₁ 0)) = 0
    rw [d₁.left_inv (hdz₁ 0 (by simp)), map_zero]
  have hχ₂0 : χ₂ (d₂ 0) = 0 := by
    change euclid n (d₂.symm (d₂ 0)) = 0
    rw [d₂.left_inv (hdz₂ 0 (by simp)), map_zero]
  have hdet₁ : 0 < (fderiv ℝ (fun y => F₁.tube (d₁ ((coords n (n + 2)).symm y).1,
      (ContinuousLinearEquiv.refl ℝ (Fin (n + 2) → ℝ)) ((coords n (n + 2)).symm y).2)) 0).det := by
    obtain ⟨φ, hφa, hφx, hφp, hφd⟩ := F₁.positive (d₁ 0)
    have hφ := hatlas φ hφa
    have h0 : d₁ 0 ∈ χ₁.source := d₁.map_source (hdz₁ 0 (by simp))
    obtain ⟨t1, t2⟩ := htr d₁ hd₁b χ₁ φ hχ₁s hφ h0 hφx hpos₁ hφp
    rw [hχ₁0] at t1 t2
    have hτv : ∀ z, (χ₁.symm.trans φ) (euclid n z) = φ (d₁ z) := fun z => by
      change φ (d₁ ((euclid n).symm (euclid n z))) = _
      rw [(euclid n).symm_apply_apply]
    rw [det_fderiv_flat F₁.isSmoothOpenEmbedding d₁ hd₁b _ φ hφ hφx _ hτv t2]
    refine mul_pos hφd (mul_pos t1 ?_)
    rw [det_diagonal_map (fun _ => 1) _ fun _ _ => (one_mul _).symm]
    simp
  have hdet₂ : 0 < (fderiv ℝ (fun y => F₂.tube (d₂ ((coords n (n + 2)).symm y).1,
      (negFirst (n + 2)) ((coords n (n + 2)).symm y).2)) 0).det := by
    obtain ⟨φ, hφa, hφx, hφp, hφd⟩ := F₂.positive (d₂ 0)
    have hφ := hatlas φ hφa
    have h0 : d₂ 0 ∈ χ₂'.source := d₂.map_source (hdz₂ 0 (by simp))
    have hχ₂'0 : χ₂' (d₂ 0) = 0 := by
      change negFirst n (χ₂ (d₂ 0)) = 0
      rw [hχ₂0, map_zero]
    obtain ⟨t1, t2⟩ := htr d₂ hd₂b χ₂' φ hχ₂'s hφ h0 hφx hpos₂ hφp
    rw [hχ₂'0] at t1 t2
    have hτv : ∀ z, (χ₂.symm.trans φ) (euclid n z) = φ (d₂ z) := fun z => by
      change φ (d₂ ((euclid n).symm (euclid n z))) = _
      rw [(euclid n).symm_apply_apply]
    have hcomp : (χ₂.symm.trans φ : (Fin n → ℝ) → (Fin n → ℝ)) =
        (χ₂'.symm.trans φ) ∘ negFirst n := by
      funext w
      change φ (χ₂.symm w) = φ (χ₂.symm ((negFirst n).symm (negFirst n w)))
      rw [(negFirst n).symm_apply_apply]
    have hder : HasFDerivAt (χ₂.symm.trans φ)
        ((fderiv ℝ (χ₂'.symm.trans φ) 0).comp (negFirst n : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)))
        0 := by
      rw [hcomp]
      have h1 : HasFDerivAt (χ₂'.symm.trans φ) (fderiv ℝ (χ₂'.symm.trans φ) 0)
          (negFirst n 0) := by
        rw [map_zero]
        exact t2.hasFDerivAt
      exact h1.comp 0 (negFirst n).hasFDerivAt
    rw [det_fderiv_flat F₂.isSmoothOpenEmbedding d₂ hd₂b _ φ hφ hφx _ hτv hder.differentiableAt,
      hder.fderiv]
    refine mul_pos hφd (mul_pos_of_neg_of_neg ?_ (by rw [det_negFirst]; norm_num))
    change LinearMap.det ((fderiv ℝ (χ₂'.symm.trans φ) 0).toLinearMap.comp
      (negFirst n : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)).toLinearMap) < 0
    rw [LinearMap.det_comp]
    change (fderiv ℝ (χ₂'.symm.trans φ) 0).det *
      (negFirst n : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)).det < 0
    rw [det_negFirst]
    linarith
  obtain ⟨T₁, hT₁, hc₁, hfl₁⟩ := exists_flatten F₁.isSmoothOpenEmbedding d₁ hd₁b hd₁s
    (ContinuousLinearEquiv.refl ℝ _) hdet₁
  obtain ⟨T₂, hT₂, hc₂, hfl₂⟩ := exists_flatten F₂.isSmoothOpenEmbedding d₂ hd₂b hd₂s
    (negFirst (n + 2)) hdet₂
  have hRn : ∀ u : Fin (n + 2) → ℝ, ‖negFirst (n + 2) u‖ = ‖u‖ := fun u => by
    have h1 : ∀ i, ‖negFirst (n + 2) u i‖ = ‖u i‖ := fun i => by
      change ‖update u 0 (-u 0) i‖ = _
      rw [update_apply]
      split_ifs with c
      · rw [c, norm_neg]
      · rfl
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_)
      ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_)
    · rw [h1]
      exact norm_le_pi_norm u i
    · rw [← h1]
      exact norm_le_pi_norm (negFirst (n + 2) u) i
  have hf₂' : ∀ z u, ‖z‖ < 3 / 4 → ‖u‖ < 1 →
      T₂ (d₂ z, u) = coords n (n + 2) (z, negFirst (n + 2) u) := fun z u hz hu => by
    have h := hfl₂ z (negFirst (n + 2) u) hz (by rwa [hRn])
    rwa [negFirst_negFirst] at h
  set J := coords n (n + 2) with hJ
  set e0 : Fin (n + 2) → ℝ := Pi.single 0 1 with he0
  set g : M₂.space → (Fin (n + 2) → ℝ) := fun x => (J.symm (T₂ (x, 0))).2 with hg
  have hgs : ContMDiff (closedModel n) 𝓘(ℝ, Fin (n + 2) → ℝ) ∞ g :=
    (contDiff_snd.comp J.symm.contDiff).contMDiff.comp
      (hT₂.isLocalDiffeomorph.contMDiff.comp (contMDiff_id.prodMk contMDiff_const))
  obtain ⟨dir, hdir⟩ := (dense_compl_cone g hgs (by omega)).nonempty
  have hdir0 : dir ≠ 0 := fun c => by
    obtain ⟨x⟩ := (inferInstance : Nonempty M₂.space)
    exact hdir ⟨(x, 0), (zero_smul ℝ (g x)).trans c.symm⟩
  obtain ⟨Q, hQ, hQd⟩ := exists_positive_map (by omega) dir hdir0
  set R := negFirst (n + 2) with hR
  set Qt : (Fin (n + (n + 2)) → ℝ) ≃L[ℝ] (Fin (n + (n + 2)) → ℝ) :=
    (J.symm.trans ((ContinuousLinearEquiv.refl ℝ _).prodCongr Q)).trans J with hQt
  have hQtJ : ∀ z u, Qt (J (z, u)) = J (z, Q u) := fun z u => by
    change J (Prod.map id Q (J.symm (J (z, u)))) = _
    rw [J.symm_apply_apply]
    rfl
  have hQtdet : 0 < (Qt : (Fin (n + (n + 2)) → ℝ) →L[ℝ] (Fin (n + (n + 2)) → ℝ)).det := by
    have e : (Qt : (Fin (n + (n + 2)) → ℝ) →L[ℝ] (Fin (n + (n + 2)) → ℝ)).toLinearMap =
        J.toLinearEquiv.toLinearMap ∘ₗ
          (LinearMap.id.prodMap (Q : (Fin (n + 2) → ℝ) →L[ℝ] (Fin (n + 2) → ℝ)).toLinearMap) ∘ₗ
            J.toLinearEquiv.symm.toLinearMap := rfl
    change 0 < LinearMap.det (Qt : (Fin (n + (n + 2)) → ℝ) →L[ℝ]
      (Fin (n + (n + 2)) → ℝ)).toLinearMap
    rw [e, LinearMap.det_conj, LinearMap.det_prodMap, LinearMap.det_id, one_mul]
    exact hQ
  set P : (Fin (n + 2) → ℝ) ≃L[ℝ] (Fin (n + 2) → ℝ) := (R.trans Q.symm).trans R with hP
  have hPap : ∀ u, P u = R (Q.symm (R u)) := fun _ => rfl
  have hPdet : 0 < (P : (Fin (n + 2) → ℝ) →L[ℝ] (Fin (n + 2) → ℝ)).det := by
    have e : (P : (Fin (n + 2) → ℝ) →L[ℝ] (Fin (n + 2) → ℝ)).toLinearMap =
        (R : (Fin (n + 2) → ℝ) →L[ℝ] (Fin (n + 2) → ℝ)).toLinearMap ∘ₗ
          (Q.symm : (Fin (n + 2) → ℝ) →L[ℝ] (Fin (n + 2) → ℝ)).toLinearMap ∘ₗ
            (R : (Fin (n + 2) → ℝ) →L[ℝ] (Fin (n + 2) → ℝ)).toLinearMap := rfl
    have hRd : LinearMap.det (R : (Fin (n + 2) → ℝ) →L[ℝ] (Fin (n + 2) → ℝ)).toLinearMap = -1 :=
      det_negFirst (n + 2)
    have hQs : LinearMap.det (Q.symm : (Fin (n + 2) → ℝ) →L[ℝ] (Fin (n + 2) → ℝ)).toLinearMap *
        LinearMap.det (Q : (Fin (n + 2) → ℝ) →L[ℝ] (Fin (n + 2) → ℝ)).toLinearMap = 1 :=
      LinearEquiv.det_symm_mul_det Q.toLinearEquiv
    change 0 < LinearMap.det (P : (Fin (n + 2) → ℝ) →L[ℝ] (Fin (n + 2) → ℝ)).toLinearMap
    rw [e, LinearMap.det_comp, LinearMap.det_comp, hRd]
    have h := pos_of_mul_pos_left (hQs ▸ one_pos) (le_of_lt hQ)
    linarith
  set Θ := linearAmbient Qt with hΘ
  have hT₃ : TubeEmbedding n (n + 2) fun p => Θ (T₂ (p.1, P p.2)) :=
    tubeEmbedding_comp hT₂ Θ (Homeomorph.refl _) contMDiff_id contMDiff_id P
  have hc₃ : tubeCls hT₃ = tubeCls hT₂ :=
    tubeCls_comp hT₂ Θ (isotopic_linearAmbient _ hQtdet) (Homeomorph.refl _) P hPdet hT₃
  set T₃ : M₂.space × (Fin (n + 2) → ℝ) → (Fin (n + (n + 2)) → ℝ) :=
    fun p => Θ (T₂ (p.1, P p.2)) with hT₃def
  set η₃ : ℝ := (‖(P : (Fin (n + 2) → ℝ) →L[ℝ] (Fin (n + 2) → ℝ))‖ + 1)⁻¹ with hη₃
  have hη₃0 : 0 < η₃ := by positivity
  have hη₃1 : η₃ ≤ 1 := inv_le_one_of_one_le₀ (le_add_of_nonneg_left (norm_nonneg _))
  have hfl₃ : ∀ z u, ‖z‖ < 3 / 4 → ‖u‖ < η₃ → T₃ (d₂ z, u) = J (z, R u) := by
    intro z u hz hu
    have hPu : ‖P u‖ < 1 := by
      refine lt_of_le_of_lt ((P : (Fin (n + 2) → ℝ) →L[ℝ] (Fin (n + 2) → ℝ)).le_opNorm u) ?_
      set c := ‖(P : (Fin (n + 2) → ℝ) →L[ℝ] (Fin (n + 2) → ℝ))‖ with hc
      have hc0 : 0 ≤ c := norm_nonneg _
      calc c * ‖u‖ ≤ (c + 1) * ‖u‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
        _ < (c + 1) * η₃ := mul_lt_mul_of_pos_left hu (by linarith)
        _ = 1 := mul_inv_cancel₀ (by linarith)
    change Qt (T₂ (d₂ z, P u)) = _
    rw [hf₂' z (P u) hz hPu, hQtJ, hPap, negFirst_negFirst, Q.apply_symm_apply]
  have hray : ∀ x (s : ℝ), 0 < s → T₃ (x, 0) ≠ J (0, s • e0) := by
    intro x s hs e
    change Qt (T₂ (x, P 0)) = _ at e
    rw [map_zero] at e
    have h1 : Qt (J (0, s • dir)) = J (0, s • e0) := by
      rw [hQtJ, map_smul, hQd]
    have h2 := Qt.injective (e.trans h1.symm)
    have h3 : g x = s • dir := by
      change (J.symm (T₂ (x, 0))).2 = _
      rw [h2, J.symm_apply_apply]
    exact hdir ⟨(x, s⁻¹), by change s⁻¹ • g x = dir; rw [h3, inv_smul_smul₀ hs.ne']⟩
  have hc₃0 : Continuous fun x => T₃ (x, 0) :=
    hT₃.isOpenEmbedding.continuous.comp (continuous_id.prodMk continuous_const)
  have hfar : ∀ {X : Type u} [TopologicalSpace X] [T2Space X]
      (d : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) X), d.source = ball 0 1 →
      IsClosed (d '' ball 0 (3 / 4))ᶜ := fun d hd =>
    (d.isOpen_image_of_subset_source isOpen_ball
      (by rw [hd]; exact ball_subset_ball (by norm_num))).isClosed_compl
  have hcyl : ∃ c > 0, c ≤ 1 ∧ ∀ x z (s : ℝ), ‖z‖ ≤ c → 0 ≤ s → T₃ (x, 0) = J (z, s • e0) →
      x ∈ d₂ '' ball 0 (3 / 4) := by
    set Z := (fun x => T₃ (x, 0)) '' (d₂ '' ball 0 (3 / 4))ᶜ with hZ
    set H := (fun s : ℝ => J (0, s • e0)) '' Ici 0 with hH
    have hZc : IsCompact Z := (hfar d₂ hd₂b).isCompact.image hc₃0
    have hHc : IsClosed H := by
      have he : e0 ≠ 0 := fun c => by
        have := congrFun c 0
        simp [he0] at this
      set L : ℝ →ₗ[ℝ] (Fin (n + (n + 2)) → ℝ) :=
        J.toLinearEquiv.toLinearMap ∘ₗ
          (LinearMap.inr ℝ (EuclideanSpace ℝ (Fin n)) (Fin (n + 2) → ℝ)) ∘ₗ
            LinearMap.toSpanSingleton ℝ (Fin (n + 2) → ℝ) e0 with hL
      have hLi : Injective L := fun a b h =>
        smul_left_injective ℝ he (Prod.mk.inj (J.injective h)).2
      exact (LinearMap.isClosedEmbedding_of_injective
        (LinearMap.ker_eq_bot.mpr hLi)).isClosedMap _ isClosed_Ici
    have hZH : Disjoint Z H := by
      refine disjoint_left.mpr ?_
      rintro _ ⟨x, hx, rfl⟩ ⟨s, hs, e⟩
      rcases (mem_Ici.mp hs).eq_or_lt with c | c
      · have h1 : T₃ (d₂ 0, 0) = J (0, s • e0) := by
          rw [hfl₃ 0 0 (by simp) (by simpa using hη₃0), ← c, zero_smul, map_zero]
        have h2 := (Prod.mk.inj (hT₃.isOpenEmbedding.injective (h1.trans e))).1
        exact hx ⟨0, mem_ball_self (by norm_num), h2⟩
      · exact hray x s c e.symm
    obtain ⟨δ, hδ, hdisj⟩ := hZH.exists_thickenings hZc hHc
    set Jc := (J : (EuclideanSpace ℝ (Fin n) × (Fin (n + 2) → ℝ)) →L[ℝ]
      (Fin (n + (n + 2)) → ℝ)) with hJc
    refine ⟨min 1 (δ / (‖Jc‖ + 1)), lt_min one_pos (div_pos hδ (by positivity)),
      min_le_left _ _, fun x z s hz hs e => ?_⟩
    by_contra hx
    refine disjoint_left.mp hdisj (self_subset_thickening hδ _ ⟨x, hx, rfl⟩)
      (mem_thickening_iff.mpr ⟨J (0, s • e0), ⟨s, hs, rfl⟩, ?_⟩)
    change dist (T₃ (x, 0)) (J (0, s • e0)) < δ
    rw [e, dist_eq_norm, ← map_sub, Prod.mk_sub_mk, sub_zero, sub_self]
    have h1 : ‖J (z, (0 : Fin (n + 2) → ℝ))‖ ≤ ‖Jc‖ * ‖z‖ := by
      refine (Jc.le_opNorm _).trans_eq ?_
      rw [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _)]
    refine lt_of_le_of_lt h1 ?_
    have h2 : ‖z‖ ≤ δ / (‖Jc‖ + 1) := hz.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h2
    have h3 : 0 ≤ ‖z‖ := norm_nonneg _
    rcases h3.eq_or_lt with c | c
    · rw [← c, mul_zero]
      exact hδ
    · linarith
  obtain ⟨c, hc0, hc1, hcy⟩ := hcyl
  obtain ⟨κ, hκ, hT₄, hc₄⟩ := exists_rescale hT₃ d₂ hd₂b hd₂s hc0 hc1
  set T₄ : M₂.space × (Fin (n + 2) → ℝ) → (Fin (n + (n + 2)) → ℝ) :=
    fun p => c⁻¹ • T₃ (κ p.1, c • p.2) with hT₄def
  have hcz : ∀ z : EuclideanSpace ℝ (Fin n), ‖c • z‖ = c * ‖z‖ := fun z => by
    rw [norm_smul, Real.norm_of_nonneg hc0.le]
  have hfl₄ : ∀ z u, ‖z‖ < 3 / 4 → ‖u‖ < η₃ → T₄ (d₂ z, u) = J (z, R u) := by
    intro z u hz hu
    have h1 : ‖c • z‖ < 3 / 4 := by
      rw [hcz]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) hc1) hz
    have h2 : ‖c • u‖ < η₃ := by
      rw [norm_smul, Real.norm_of_nonneg hc0.le]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) hc1) hu
    change c⁻¹ • T₃ (κ (d₂ z), c • u) = _
    rw [hκ z hz.le, hfl₃ _ _ h1 h2, map_smul R,
      show ((c • z, c • R u) : EuclideanSpace ℝ (Fin n) × (Fin (n + 2) → ℝ)) = c • (z, R u)
        from rfl, map_smul, inv_smul_smul₀ hc0.ne']
  have hcy₄ : ∀ x z (s : ℝ), ‖z‖ ≤ 7 / 10 → 0 ≤ s → T₄ (x, 0) = J (z, s • e0) →
      x ∈ d₂ '' ball 0 (3 / 4) := by
    intro x z s hz hs e
    change c⁻¹ • T₃ (κ x, c • 0) = _ at e
    rw [smul_zero] at e
    have e' : T₃ (κ x, 0) = J (c • z, (c * s) • e0) := by
      have h := congrArg (c • ·) e
      simp only [smul_inv_smul₀ hc0.ne'] at h
      rw [h, ← map_smul, Prod.smul_mk, smul_smul]
    have hcz1 : ‖c • z‖ ≤ c := by
      rw [hcz]
      exact mul_le_of_le_one_right hc0.le (hz.trans (by norm_num))
    obtain ⟨w, hw, hwx⟩ := hcy (κ x) _ _ hcz1 (mul_nonneg hc0.le hs) e'
    rw [mem_ball_zero_iff] at hw
    have h1 := hfl₃ w 0 hw (by simpa using hη₃0)
    rw [hwx, e', map_zero] at h1
    have h2 := (Prod.mk.inj (J.injective h1)).1
    have h3 : κ (d₂ z) = κ x := by
      rw [hκ z (hz.trans (by norm_num)), h2, hwx]
    exact ⟨z, mem_ball_zero_iff.mpr (lt_of_le_of_lt hz (by norm_num)), κ.injective h3⟩
  have hc₁0 : Continuous fun x => T₁ (x, 0) :=
    hT₁.isOpenEmbedding.continuous.comp (continuous_id.prodMk continuous_const)
  have hfl₁' : ∀ z u, ‖z‖ < 3 / 4 → ‖u‖ < 1 → T₁ (d₁ z, u) = J (z, u) := fun z u hz hu =>
    hfl₁ z u hz hu
  have hsep : ∃ h > 0, h ≤ 1 / 100 ∧ ∀ x z (s : ℝ), ‖z‖ ≤ 13 / 20 → s ∈ Icc (-h) 0 →
      T₁ (x, 0) = J (z, s • e0) → x ∈ d₁ '' ball 0 (3 / 4) := by
    set Z := (fun x => T₁ (x, 0)) '' (d₁ '' ball 0 (3 / 4))ᶜ with hZ
    set D := (fun z => J (z, 0)) '' closedBall (0 : EuclideanSpace ℝ (Fin n)) (13 / 20) with hD
    have hZc : IsCompact Z := (hfar d₁ hd₁b).isCompact.image hc₁0
    have hDc : IsCompact D := (isCompact_closedBall _ _).image
      (J.continuous.comp (continuous_id.prodMk continuous_const))
    have hZD : Disjoint Z D := by
      refine disjoint_left.mpr ?_
      rintro _ ⟨x, hx, rfl⟩ ⟨z, hz, e⟩
      rw [mem_closedBall_zero_iff] at hz
      have h1 := hfl₁' z 0 (lt_of_le_of_lt hz (by norm_num)) (by simp)
      have h2 := (Prod.mk.inj (hT₁.isOpenEmbedding.injective (h1.trans e))).1
      exact hx ⟨z, mem_ball_zero_iff.mpr (lt_of_le_of_lt hz (by norm_num)), h2⟩
    obtain ⟨δ, hδ, hdisj⟩ := hZD.exists_thickenings hZc hDc.isClosed
    set m := ‖J (0, e0)‖ + 1 with hm
    have hm0 : 0 < m := by positivity
    refine ⟨min (1 / 100) (δ / (2 * m)), lt_min (by norm_num) (div_pos hδ (by positivity)),
      min_le_left _ _, fun x z s hz hs e => ?_⟩
    by_contra hx
    refine disjoint_left.mp hdisj (self_subset_thickening hδ _ ⟨x, hx, rfl⟩)
      (mem_thickening_iff.mpr ⟨J (z, 0), ⟨z, mem_closedBall_zero_iff.mpr hz, rfl⟩, ?_⟩)
    change dist (T₁ (x, 0)) (J (z, 0)) < δ
    rw [e, dist_eq_norm, ← map_sub, Prod.mk_sub_mk, sub_self, sub_zero,
      show ((0 : EuclideanSpace ℝ (Fin n)), s • e0) = s • ((0 : EuclideanSpace ℝ (Fin n)), e0)
        by rw [Prod.smul_mk, smul_zero], map_smul, norm_smul, Real.norm_eq_abs]
    have h1 : |s| ≤ δ / (2 * m) := by
      rw [abs_of_nonpos hs.2]
      linarith [hs.1, min_le_right (1 / 100 : ℝ) (δ / (2 * m))]
    have h2 : ‖J (0, e0)‖ ≤ m := le_add_of_nonneg_right zero_le_one
    refine lt_of_le_of_lt (mul_le_mul h1 h2 (norm_nonneg _) (by positivity)) ?_
    have e2 : δ / (2 * m) * m = δ / 2 := by
      field_simp
    rw [e2]
    linarith
  obtain ⟨hh, hh0, hh1, hsp⟩ := hsep
  set q₀ : Fin (n + (n + 2)) → ℝ := J (0, (-hh) • e0) with hq₀
  have hq₀Z : ∀ x, T₁ (x, 0) ≠ q₀ := by
    intro x e
    obtain ⟨w, hw, rfl⟩ := hsp x 0 (-hh) (by simp; norm_num) ⟨le_rfl, by linarith⟩ e
    rw [mem_ball_zero_iff] at hw
    rw [hfl₁' w 0 hw (by simp)] at e
    have h1 := congrFun (Prod.mk.inj (J.injective e)).2 0
    simp only [he0, Pi.zero_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one] at h1
    linarith
  set g₁ : M₁.space → (Fin (n + (n + 2)) → ℝ) := fun x => T₁ (x, 0) - q₀ with hg₁
  have hg₁s : ContMDiff (closedModel n) 𝓘(ℝ, Fin (n + (n + 2)) → ℝ) ∞ g₁ :=
    (contDiff_id.sub contDiff_const).contMDiff.comp
      (hT₁.isLocalDiffeomorph.contMDiff.comp (contMDiff_id.prodMk contMDiff_const))
  obtain ⟨v, hv0, hvr⟩ : ∃ v : Fin (n + (n + 2)) → ℝ, 0 < v 0 ∧
      v ∈ (range fun p : M₁.space × ℝ => p.2 • g₁ p.1)ᶜ := by
    have hd := dense_compl_cone g₁ hg₁s (by omega)
    obtain ⟨v, h1, h2⟩ := hd.inter_open_nonempty {v : Fin (n + (n + 2)) → ℝ | 0 < v 0}
      (isOpen_lt continuous_const (continuous_apply 0))
      ⟨fun _ => 1, show (0 : ℝ) < 1 by norm_num⟩
    exact ⟨v, h1, h2⟩
  have hv : v ≠ 0 := fun c => by
    rw [c] at hv0
    exact lt_irrefl _ hv0
  set Ry := (fun τ : ℝ => q₀ + τ • v) '' Ici 0 with hRy
  have hRyc : IsClosed Ry := by
    have h : IsClosedEmbedding fun τ : ℝ => q₀ + τ • v :=
      (Homeomorph.addLeft q₀).isClosedEmbedding.comp (isClosedEmbedding_smul_left hv)
    exact h.isClosedMap _ isClosed_Ici
  set Z₁ := range fun x => T₁ (x, 0) with hZ₁
  have hZ₁c : IsCompact Z₁ := isCompact_range hc₁0
  have hZR : Disjoint Z₁ Ry := by
    refine disjoint_left.mpr ?_
    rintro _ ⟨x, rfl⟩ ⟨τ, hτ, e⟩
    rcases (mem_Ici.mp hτ).eq_or_lt with c | c
    · change q₀ + τ • v = T₁ (x, 0) at e
      rw [← c, zero_smul, add_zero] at e
      exact hq₀Z x e.symm
    · refine hvr ⟨(x, τ⁻¹), ?_⟩
      change τ⁻¹ • (T₁ (x, 0) - q₀) = v
      change q₀ + τ • v = T₁ (x, 0) at e
      rw [← e, add_sub_cancel_left, inv_smul_smul₀ c.ne']
  obtain ⟨δ, hδ, hdisj⟩ := hZR.exists_thickenings hZ₁c hRyc
  have hc₄0 : Continuous fun x => T₄ (x, 0) :=
    hT₄.isOpenEmbedding.continuous.comp (continuous_id.prodMk continuous_const)
  obtain ⟨B, hB0, hB1, hB2⟩ : ∃ B > 0, (∀ x, ‖T₄ (x, 0)‖ ≤ B) ∧
      ∀ x, ‖(J.symm (T₄ (x, 0))).2‖ ≤ B := by
    obtain ⟨b1, hb1⟩ := (isCompact_range hc₄0).isBounded.exists_norm_le
    obtain ⟨b2, hb2⟩ := (isCompact_range
      (continuous_snd.comp (J.symm.continuous.comp hc₄0))).isBounded.exists_norm_le
    refine ⟨max (max b1 b2) 1, lt_of_lt_of_le one_pos (le_max_right _ _), fun x => ?_, fun x => ?_⟩
    · exact (hb1 _ ⟨x, rfl⟩).trans ((le_max_left _ _).trans (le_max_left _ _))
    · exact (hb2 _ ⟨x, rfl⟩).trans ((le_max_right _ _).trans (le_max_left _ _))
  set l : ℝ := min (1 / 2) (min (δ / (2 * B)) (hh / (10 * B))) with hl
  have hl0 : 0 < l := lt_min (by norm_num)
    (lt_min (div_pos hδ (by positivity)) (div_pos hh0 (by positivity)))
  have hl2 : l ≤ 1 / 2 := min_le_left _ _
  have hlBδ : l * B < δ := by
    have h1 : l ≤ δ / (2 * B) := (min_le_right _ _).trans (min_le_left _ _)
    have h2 : δ / (2 * B) * B = δ / 2 := by field_simp
    have := mul_le_mul_of_nonneg_right h1 hB0.le
    linarith
  have hlBh : l * B ≤ hh / 10 := by
    have h1 : l ≤ hh / (10 * B) := (min_le_right _ _).trans (min_le_right _ _)
    have h2 : hh / (10 * B) * B = hh / 10 := by field_simp
    exact (mul_le_mul_of_nonneg_right h1 hB0.le).trans h2.le
  set Θ₂ : Ambient (n + (n + 2)) :=
    (linearAmbient (scaling (n + (n + 2)) l hl0.ne')).trans (translation q₀) with hΘ₂
  have hΘ₂i : Isotopic Θ₂ :=
    (isotopic_linearAmbient _ (det_scaling_pos hl0)).trans (isotopic_translation _)
  have hT₅ : TubeEmbedding n (n + 2)
      fun p => Θ₂ (T₄ (p.1, scaling (n + 2) l⁻¹ (inv_ne_zero hl0.ne') p.2)) :=
    tubeEmbedding_comp hT₄ Θ₂ (Homeomorph.refl _) contMDiff_id contMDiff_id _
  have hc₅ : tubeCls hT₅ = tubeCls hT₄ :=
    tubeCls_comp hT₄ Θ₂ hΘ₂i (Homeomorph.refl _) _ (det_scaling_pos (inv_pos.mpr hl0)) hT₅
  set T₅ : M₂.space × (Fin (n + 2) → ℝ) → (Fin (n + (n + 2)) → ℝ) :=
    fun p => Θ₂ (T₄ (p.1, scaling (n + 2) l⁻¹ (inv_ne_zero hl0.ne') p.2)) with hT₅def
  have hT₅v : ∀ x u, T₅ (x, u) = l • T₄ (x, l⁻¹ • u) + q₀ := fun _ _ => rfl
  have hT₅0 : ∀ x, T₅ (x, 0) = l • T₄ (x, 0) + q₀ := fun x => by rw [hT₅v, smul_zero]
  have hnear : ∀ x (τ : ℝ), 0 ≤ τ → T₅ (x, 0) + τ • v ∈ thickening δ Ry := by
    intro x τ hτ
    refine mem_thickening_iff.mpr ⟨q₀ + τ • v, ⟨τ, hτ, rfl⟩, ?_⟩
    rw [hT₅0, dist_eq_norm,
      show l • T₄ (x, 0) + q₀ + τ • v - (q₀ + τ • v) = l • T₄ (x, 0) by abel,
      norm_smul, Real.norm_of_nonneg hl0.le]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hB1 x) hl0.le) hlBδ
  have hsepv : ∀ x y (τ : ℝ), 0 ≤ τ → T₅ (y, 0) + τ • v ≠ T₁ (x, 0) := by
    intro x y τ hτ e
    have h := hnear y τ hτ
    rw [e] at h
    exact disjoint_left.mp hdisj (self_subset_thickening hδ _ ⟨x, rfl⟩) h
  set η : ℝ := min 1 (l * η₃) with hη
  have hη0 : 0 < η := lt_min one_pos (mul_pos hl0 hη₃0)
  have hupd : ∀ u : Fin (n + 2) → ℝ, (-hh) • e0 + R u = update u 0 (-hh - u 0) := fun u => by
    funext i
    change (-hh) * (Pi.single 0 1 : Fin (n + 2) → ℝ) i + update u 0 (-u 0) i = _
    by_cases hi : i = 0
    · subst hi
      rw [Pi.single_eq_same, update_self, update_self]
      ring
    · rw [Pi.single_eq_of_ne hi, update_of_ne hi, update_of_ne hi]
      ring
  set S : Setting n (n + 2) M₁.space M₂.space M.space :=
    { d₁ := d₁
      d₂ := d₂
      old₁ := old₁
      old₂ := old₂
      d₁_source := hd₁b
      d₂_source := hd₂b
      old₁_source := ho₁src'
      old₂_source := ho₂src'
      d₁_smooth := hd₁s
      d₂_smooth := hd₂s
      old₁_smooth := ho₁s
      old₂_smooth := ho₂s
      cover := hcover
      glue := hglue
      T₁ := T₁
      T₂ := T₅
      T₁_emb := hT₁
      T₂_emb := hT₅
      l := l
      h := hh
      η := η
      l_pos := hl0
      l_le := hl2
      h_pos := hh0
      h_le := hh1
      η_pos := hη0
      flat₁ := fun z u hz hu => hfl₁' z u hz (lt_of_lt_of_le hu (min_le_left _ _))
      flat₂ := fun z u hz hu => by
        have h1 : ‖l⁻¹ • u‖ < η₃ := by
          rw [norm_smul, norm_inv, Real.norm_of_nonneg hl0.le, inv_mul_lt_iff₀ hl0]
          exact lt_of_lt_of_le hu (min_le_right _ _)
        rw [hT₅v, hfl₄ z _ hz h1, ← map_smul, ← map_add, ← hupd, map_smul R]
        congr 1
        refine Prod.ext ?_ ?_
        · exact add_zero _
        · change l • l⁻¹ • R u + (-hh) • e0 = (-hh) • e0 + R u
          exact (congrArg (· + (-hh) • e0) (smul_inv_smul₀ hl0.ne' (R u))).trans (add_comm _ _)
      sep₁ := fun x z s hz hs e => by
        refine hsp x z s hz hs (e.trans ?_)
        rw [he0, ← Pi.single_smul, smul_eq_mul, mul_one]
      sep₂ := fun x z s hz hs e => by
        have h1 : ‖l⁻¹ • z‖ ≤ 7 / 10 := by
          rw [norm_smul, norm_inv, Real.norm_of_nonneg hl0.le, inv_mul_le_iff₀ hl0]
          linarith
        have h2 : 0 ≤ l⁻¹ * (s + hh) := mul_nonneg (inv_nonneg.mpr hl0.le) (by linarith [hs.1])
        refine hcy₄ x (l⁻¹ • z) _ h1 h2 ?_
        have e' : l • T₄ (x, 0) = J (z, (s + hh) • e0) := by
          rw [hT₅0] at e
          rw [eq_sub_of_add_eq e, hq₀, ← map_sub, Prod.mk_sub_mk, sub_zero]
          refine congrArg J (Prod.ext rfl ?_)
          change Pi.single 0 s - (-hh) • e0 = (s + hh) • e0
          rw [he0, ← Pi.single_smul, ← Pi.single_smul, ← Pi.single_sub]
          congr 1
          simp
        have h3 := congrArg (l⁻¹ • ·) e'
        simp only [inv_smul_smul₀ hl0.ne'] at h3
        rw [h3, ← map_smul, Prod.smul_mk, smul_smul]
      low₂ := fun x => by
        have h1 : J.symm (T₅ (x, 0)) = l • J.symm (T₄ (x, 0)) + (0, (-hh) • e0) := by
          rw [hT₅0, map_add, map_smul, hq₀, J.symm_apply_apply]
        rw [h1]
        change l * (J.symm (T₄ (x, 0))).2 0 + (-hh) * (Pi.single 0 1 : Fin (n + 2) → ℝ) 0 < _
        rw [Pi.single_eq_same, mul_one]
        have h2 : (J.symm (T₄ (x, 0))).2 0 ≤ B :=
          (le_abs_self _).trans (((Real.norm_eq_abs _).symm.le.trans
            (norm_le_pi_norm _ 0)).trans (hB2 x))
        have h3 := mul_le_mul_of_nonneg_left h2 hl0.le
        linarith
      disj := fun x y e => hsepv x y 0 le_rfl (by rw [zero_smul, add_zero]; exact e.symm) }
    with hS
  obtain ⟨F, hF, r, hr, hrη, hfar₁, U₁, U₂, hU₁o, hU₂o, hZU₁, hZU₂, hUd, hcls⟩ :=
    S.exists_neck (Data.ofTube T₁ hT₁.isOpenEmbedding) (Data.ofTube T₅ hT₅.isOpenEmbedding)
      rfl rfl
  have hclsF : tubeCls hF = tubeCls hT₁ * tubeCls hT₅ := by
    have h1 : tubeCls hF = (((Data.ofTube T₁ hT₁.isOpenEmbedding).restrict U₁ hU₁o hZU₁).union
        ((Data.ofTube T₅ hT₅.isOpenEmbedding).restrict U₂ hU₂o hZU₂) hUd).cls := hcls
    rw [h1, Data.cls_union_eq_mul _ _ _ v hv0, Data.cls_restrict, Data.cls_restrict]
    · exact mul_comm _ _
    intro τ hτ y hy hy'
    rw [Data.restrict_zeros, Data.ofTube_zeros] at hy hy'
    obtain ⟨b, rfl⟩ := hy
    obtain ⟨a, ha⟩ := hy'
    exact hsepv a b τ hτ ha.symm
  obtain ⟨α, hα⟩ : ∃ α : StableStem n, α = Quotient.mk _ (pontryaginThomLoop F₁) := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β : StableStem n, β = Quotient.mk _ (pontryaginThomLoop F₂) := ⟨_, rfl⟩
  suffices α * β ∈ pontryaginThomSet M by
    rw [hα, hβ] at this
    exact this
  have hfinal : tubeCls hF = α * β := by
    have h1 : tubeCls hT₁ = α := by
      rw [hc₁, hα]
      exact (F₁.cls_datum_eq_cls_ofTube.symm.trans F₁.cls_datum)
    have h2 : tubeCls hT₅ = β := by
      rw [hc₅, hc₄, hc₃, hc₂, hβ]
      exact (F₂.cls_datum_eq_cls_ofTube.symm.trans F₂.cls_datum)
    rw [hclsF, h1, h2]
  set z₂ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single 0 (13 / 20) with hz₂
  have hz₂n : ‖z₂‖ = 13 / 20 := by
    rw [hz₂, PiLp.norm_single]
    norm_num
  have hz₂0 : z₂ ≠ 0 := fun c => by
    rw [c, norm_zero] at hz₂n
    norm_num at hz₂n
  have hz₂1 : ‖z₂‖ < 1 := by
    rw [hz₂n]
    norm_num
  have hx₀ := hψ₁v z₂ hz₂0 hz₂1
  have hpos : 0 < (fderiv ℝ (tubeInChart F ψ₁) (Fin.append (ψ₁ (old₁ (d₁ z₂))) 0)).det := by
    rw [hx₀.2.1]
    set p : (Fin (n + (n + 2)) → ℝ) → (Fin n → ℝ) := fun w i => w (Fin.castAdd (n + 2) i) with hp
    set qf : (Fin (n + (n + 2)) → ℝ) → (Fin (n + 2) → ℝ) := fun w j => w (Fin.natAdd n j)
      with hqf
    set w₀ := Fin.append (euclid n z₂) (0 : Fin (n + 2) → ℝ) with hw₀
    have hpw : p w₀ = euclid n z₂ := funext fun i => Fin.append_left _ _ i
    have hqw : qf w₀ = 0 := funext fun j => Fin.append_right _ _ j
    have hpc : Continuous p := by fun_prop
    set H : (Fin (n + (n + 2)) → ℝ) → (Fin (n + (n + 2)) → ℝ) :=
      fun w => Fin.append (p w) (compress r (qf w)) with hH
    have heq : tubeInChart F ψ₁ =ᶠ[𝓝 w₀] H := by
      have h1 : ∀ᶠ w in 𝓝 w₀,
          3 / 5 < ‖(euclid n).symm (p w)‖ ∧ ‖(euclid n).symm (p w)‖ < 3 / 4 := by
        have hc : Continuous fun w => ‖(euclid n).symm (p w)‖ :=
          ((euclid n).symm.continuous.comp hpc).norm
        refine hc.continuousAt.preimage_mem_nhds (Ioo_mem_nhds ?_ ?_) <;>
          rw [hpw, (euclid n).symm_apply_apply, hz₂n] <;> norm_num
      filter_upwards [h1] with w hw
      set z := (euclid n).symm (p w) with hz
      have hz0 : z ≠ 0 := norm_pos_iff.mp (lt_trans (by norm_num) hw.1)
      have hz1 : ‖z‖ < 1 := hw.2.trans (by norm_num)
      have ew : p w = euclid n z := ((euclid n).apply_symm_apply _).symm
      have hnd : d₁ z ∉ S.disc₁ (3 / 5) := by
        change d₁ z ∉ S.d₁ '' closedBall 0 (3 / 5)
        rintro ⟨a, ha, e⟩
        rw [mem_closedBall_zero_iff] at ha
        have := d₁.injOn (hdz₁ a (ha.trans_lt (by norm_num))) (hdz₁ z hz1) e
        rw [this] at ha
        exact absurd hw.1 (not_lt.mpr ha)
      have hcn : ‖compress r (qf w)‖ < r := norm_compress_lt hr _
      change F (ψ₁.symm (p w), qf w) = _
      rw [ew, (hψ₁v z hz0 hz1).2.2, show F (old₁ (d₁ z), qf w) = T₁ (d₁ z, compress r (qf w)) from
        hfar₁ _ hnd _, hfl₁' z _ hw.2
        (lt_of_lt_of_le hcn (hrη.trans (min_le_left _ _)))]
      change Fin.append (fun i => z i) (compress r (qf w)) = H w
      rw [hH]
      change _ = Fin.append (p w) (compress r (qf w))
      rw [ew]
      rfl
    set d : Fin (n + (n + 2)) → ℝ := Fin.append (fun _ => 1) fun _ => r with hdd
    set L : (Fin (n + (n + 2)) → ℝ) →L[ℝ] (Fin (n + (n + 2)) → ℝ) :=
      ContinuousLinearMap.pi fun i => d i • ContinuousLinearMap.proj i with hL
    have hcd : HasFDerivAt (compress (k := n + 2) r)
        (r • ContinuousLinearMap.id ℝ (Fin (n + 2) → ℝ)) 0 := by
      have hw : ContDiff ℝ ∞ fun u : Fin (n + 2) → ℝ => r / √(1 + radialWeight u) := by
        refine contDiff_const.div ((contDiff_const.add contDiff_radialWeight').sqrt fun u => ?_)
          fun u => (Real.sqrt_pos.mpr (by linarith [radialWeight_nonneg' u])).ne'
        exact (by linarith [radialWeight_nonneg' u] : (0 : ℝ) < 1 + radialWeight u).ne'
      have h1 := ((hw.differentiable (by simp)) 0).hasFDerivAt
      have h2 := h1.smul (hasFDerivAt_id (0 : Fin (n + 2) → ℝ))
      refine h2.congr_fderiv (ContinuousLinearMap.ext fun u => ?_)
      have h0 : radialWeight (0 : Fin (n + 2) → ℝ) = 0 := by simp [radialWeight]
      simp [h0]
    have hHd : HasFDerivAt H L w₀ := by
      refine hasFDerivAt_pi'.mpr fun i => ?_
      induction i using Fin.addCases with
      | left i =>
        have e : (fun w => H w (Fin.castAdd (n + 2) i)) = fun w => w (Fin.castAdd (n + 2) i) :=
          funext fun w => Fin.append_left (p w) _ i
        rw [e]
        refine (hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin (n + (n + 2)) => ℝ)
          (Fin.castAdd (n + 2) i) w₀).congr_fderiv (ContinuousLinearMap.ext fun w => ?_)
        change w (Fin.castAdd (n + 2) i) = d (Fin.castAdd (n + 2) i) * w (Fin.castAdd (n + 2) i)
        rw [hdd, Fin.append_left, one_mul]
      | right j =>
        have e : (fun w => H w (Fin.natAdd n j)) = fun w => compress r (qf w) j :=
          funext fun w => Fin.append_right (p w) _ j
        rw [e]
        set Qc : (Fin (n + (n + 2)) → ℝ) →L[ℝ] (Fin (n + 2) → ℝ) :=
          ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj (Fin.natAdd n j) with hQc
        have h1 : HasFDerivAt (compress (k := n + 2) r)
            (r • ContinuousLinearMap.id ℝ (Fin (n + 2) → ℝ)) (Qc w₀) := by
          have : Qc w₀ = 0 := hqw
          rw [this]
          exact hcd
        have h2 := (hasFDerivAt_pi'.mp (h1.comp w₀ Qc.hasFDerivAt)) j
        refine h2.congr_fderiv (ContinuousLinearMap.ext fun w => ?_)
        change r * w (Fin.natAdd n j) = d (Fin.natAdd n j) * w (Fin.natAdd n j)
        rw [hdd, Fin.append_right]
    rw [heq.fderiv_eq, hHd.fderiv, det_diagonal_map d L fun _ _ => rfl]
    refine Finset.prod_pos fun i _ => ?_
    induction i using Fin.addCases with
    | left i => rw [hdd, Fin.append_left]; exact one_pos
    | right j => rw [hdd, Fin.append_right]; exact hr
  refine ⟨⟨F, hF, fun x => positive_of_positive_at hn F hF _ ψ₁ hψ₁s hx₀.1 hψ₁p hpos x⟩, ?_⟩
  set Fe : FramedEmbedding M (n + 2) :=
    ⟨F, hF, fun x => positive_of_positive_at hn F hF _ ψ₁ hψ₁s hx₀.1 hψ₁p hpos x⟩ with hFe
  change (Quotient.mk _ (pontryaginThomLoop Fe) : StableStem n) = _
  rw [← hfinal]
  exact Fe.cls_datum.symm.trans Fe.cls_datum_eq_cls_ofTube

end Novikov.HomotopySphere
