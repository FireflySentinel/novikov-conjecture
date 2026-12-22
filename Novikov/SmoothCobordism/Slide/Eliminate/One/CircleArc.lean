module

public import Novikov.SmoothCobordism.Slide.Eliminate.One.Cover
public import Novikov.SmoothCobordism.Slide.Eliminate.One.Angle
public import Novikov.SmoothCobordism.Slide.Eliminate.One.Arc
public import Novikov.SmoothCobordism.Level.Sphere

@[expose] public section

noncomputable section

open Set Function Filter Metric Topology TopologicalSpace Module Real
open scoped Manifold ContDiff unitInterval

namespace Novikov.SmoothCobordism.Slide

open RelativeCobordism RelativeCobordism.MorseFunction
  RelativeCobordism.MorseFunction.GradientLikeField Rearrange Level LevelGroup Whitney

universe u

variable {k : ℕ} {V V' : CompactManifold.{u} (manifoldModel (k + 1))}
  {B : CompactManifold.{u} (closedModel k)} {c : RelativeCobordism V V' B} {f : c.MorseFunction}
  {ξ : f.GradientLikeField} {b₀ b₁ b₂ : ℝ} {L : f.Level b₁} {z : c.total}

def circleDomain (ξ : f.GradientLikeField) (L : f.Level b₁) (b₀ b₂ : ℝ) : Opens (LevelInt L) :=
  ⟨{y | L.incl y.val ∈ hitSet ξ b₀ ∧ L.incl y.val ∈ hitSet ξ b₂},
    ((isOpen_hitSet ξ b₀).preimage
      (L.isSmoothEmbedding.isEmbedding.continuous.comp ManifoldInterior.continuous_val)).inter
    ((isOpen_hitSet ξ b₂).preimage
      (L.isSmoothEmbedding.isEmbedding.continuous.comp ManifoldInterior.continuous_val))⟩

theorem notMem_rightHandSet_of_mem_circleDomain (hI1 : b₁ ∈ Ioo (0 : ℝ) 1)
    (hreg₁ : ∀ p ∈ f.criticalPoints, f p ≠ b₁) (hb₀ : ∀ p ∈ f.criticalPoints, b₀ < f p)
    {y : LevelInt L} (hy : y ∈ circleDomain ξ L b₀ b₂) {r : c.total} (hr : r ∈ f.criticalPoints) :
    L.incl y.val ∉ ξ.rightHandSet r := by
  intro hm
  have hlv : f (L.incl y.val) = b₁ := (incl_mem_levelSet ξ L hI1 hreg₁ y).1
  have hlI : f (L.incl y.val) ∈ Ioo (0 : ℝ) 1 := by
    rw [hlv]
    exact hI1
  obtain ⟨-, -, t, ht⟩ := hy.1
  have h1 := le_value_of_tendsto_atBot ((mem_rightHandSet_iff ξ hlI hr).1 hm) t
  rw [ht] at h1
  exact absurd h1 (not_le.2 (hb₀ r hr))

structure CircleArc (ξ : f.GradientLikeField) (L : f.Level b₁) (b₀ b₂ : ℝ) (z : c.total)
    (S' : HandleSphere (k + 1) → LevelInt L) where
  s₀ : HandleSphere (k + 1)
  v : Fin (k + 1) → ℝ
  ε : ℝ
  arc : ℝ → LevelInt L
  v_ne : v ≠ 0
  ε_pos : 0 < ε
  arc_zero : arc 0 = S' s₀
  base_hit : L.incl (S' s₀).val ∈ hitSet ξ b₂
  base_right : L.incl (S' s₀).val ∈ ξ.rightHandSet z
  chart : ∀ t : ℝ, |t| < ε → arc t ∈ (chartAt (Fin (k + 1) → ℝ) (S' s₀)).source ∧
    chartAt (Fin (k + 1) → ℝ) (S' s₀) (arc t) =
      chartAt (Fin (k + 1) → ℝ) (S' s₀) (S' s₀) + t • v
  smooth : ∀ t : ℝ, |t| < ε → ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin (k + 1) → ℝ) ∞ arc t
  mem : ∀ t : ℝ, |t| < ε → t ≠ 0 → arc t ∈ circleDomain ξ L b₀ b₂
  transverse : ∀ (γ : HandleSphere 2 → LevelInt L) (θ : HandleSphere 2)
    (w : EuclideanSpace ℝ (Fin 1)) (a : ℝ), a ≠ 0 →
    MDifferentiableAt (𝓡 1) 𝓘(ℝ, Fin (k + 1) → ℝ) γ θ → γ θ = S' s₀ →
    mfderiv (𝓡 1) 𝓘(ℝ, Fin (k + 1) → ℝ)
      (fun q => chartAt (Fin (k + 1) → ℝ) (S' s₀) (γ q)) θ w = a • v →
    LinearMap.range (show EuclideanSpace ℝ (Fin k) →L[ℝ] (Fin (k + 1) → ℝ) from
        mfderiv (𝓡 k) 𝓘(ℝ, Fin (k + 1) → ℝ) S' s₀).toLinearMap ⊔
      LinearMap.range (show EuclideanSpace ℝ (Fin 1) →L[ℝ] (Fin (k + 1) → ℝ) from
        mfderiv (𝓡 1) 𝓘(ℝ, Fin (k + 1) → ℝ) γ θ).toLinearMap = ⊤

theorem three_fifths_le_sin_pi_div_four : (3 : ℝ) / 5 ≤ Real.sin (π / 4) := by
  have h : (6 / 5 : ℝ) ≤ √2 := Real.le_sqrt_of_sq_le (by norm_num)
  rw [Real.sin_pi_div_four]
  linarith

theorem sin_pi_div_four_lt_seven_eighths : Real.sin (π / 4) < 7 / 8 := by
  have : √2 < 7 / 4 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  rw [Real.sin_pi_div_four]
  linarith

theorem sin_pi_div_twelve_lt_half : Real.sin (π / 12) < 1 / 2 := by
  rw [← Real.sin_pi_div_six]
  exact Real.strictMonoOn_sin ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ (by linarith [Real.pi_pos])

theorem sin_pi_div_twelve_pos : 0 < Real.sin (π / 12) :=
  Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])

theorem exists_circleArc (hξ : ξ.IsOrdered) (h0 : 0 < b₀) (h01 : b₀ < b₁) (h12 : b₁ < b₂)
    (h2 : b₂ < 1) (hk : 4 ≤ k) (hb₀ : ∀ p ∈ f.criticalPoints, b₀ < f p)
    (hlow : ∀ p (hp : p ∈ f.criticalPoints), f p < b₁ → ξ.index p hp = 1)
    (hmid : ∀ p (hp : p ∈ f.criticalPoints), f p < b₂ → ξ.index p hp ≤ 2)
    (hreg₁ : ∀ p ∈ f.criticalPoints, f p ≠ b₁) (hreg₂ : ∀ p ∈ f.criticalPoints, f p ≠ b₂)
    (hz : z ∈ ξ.criticalOfIndex 1)
    (S : HandleSphere (k + 1) → L.manifold)
    (hS : Manifold.IsSmoothEmbedding (𝓡 k) (manifoldModel (k + 1)) ∞ S)
    (hSr : range S = L.incl ⁻¹' ξ.rightHandSet z)
    (hSi : range S ⊆ (manifoldModel (k + 1)).interior L.manifold) :
    Nonempty (CircleArc ξ L b₀ b₂ z
      fun s => ManifoldInterior.mk (S s) (hSi (mem_range_self s))) := by
  classical
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (k + 1))) = k + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hI0 : b₀ ∈ Ioo (0 : ℝ) 1 := ⟨h0, h01.trans (h12.trans h2)⟩
  have hI1 : b₁ ∈ Ioo (0 : ℝ) 1 := ⟨h0.trans h01, h12.trans h2⟩
  have hI2 : b₂ ∈ Ioo (0 : ℝ) 1 := ⟨h0.trans (h01.trans h12), h2⟩
  have hreg₀ : ∀ p ∈ f.criticalPoints, f p ≠ b₀ := fun p hp => (hb₀ p hp).ne'
  obtain ⟨hzc, hzi⟩ := hz
  set S' : HandleSphere (k + 1) → LevelInt L := fun s =>
    ManifoldInterior.mk (S s) (hSi (mem_range_self s)) with hS'
  have hS's : ContMDiff (𝓡 k) 𝓘(ℝ, Fin (k + 1) → ℝ) ∞ S' := fun s =>
    ManifoldInterior.contMDiffAt_iff_val.2 (hS.contMDiff s)
  have hS'i : Injective S' := fun s t e =>
    hS.isEmbedding.injective (congrArg ManifoldInterior.val e)
  have hS'd : ∀ s, Injective (mfderiv (𝓡 k) 𝓘(ℝ, Fin (k + 1) → ℝ) S' s) := by
    intro s
    have h1 := mfderiv_comp (I' := 𝓘(ℝ, Fin (k + 1) → ℝ))
      (I'' := manifoldModel (k + 1)) s (g := ManifoldInterior.val) (f := S')
      (ManifoldInterior.contMDiff_val.mdifferentiableAt (by simp))
      (hS's.mdifferentiableAt (by simp))
    have h3 : Injective (mfderiv (𝓡 k) (manifoldModel (k + 1)) S s) :=
      (hS.isImmersion.isImmersionOfComplement_complement s).mfderiv_injective (by simp)
    intro v w e
    refine h3 ?_
    exact (DFunLike.congr_fun h1 v).trans ((congrArg (mfderiv 𝓘(ℝ, Fin (k + 1) → ℝ)
      (manifoldModel (k + 1)) ManifoldInterior.val (S' s)) e).trans (DFunLike.congr_fun h1 w).symm)
  have hright : ∀ r (hr : r ∈ f.criticalPoints), f r < b₁ →
      IsClosed (L.incl ⁻¹' ξ.rightHandSet r) := by
    intro r hr hrb
    obtain ⟨Sr, hSr', hrange, -⟩ := exists_rightHandSphere ξ (p := r) (l := 1)
      ⟨hr, hlow r hr hrb⟩ (by omega) L hI1.2 hrb fun r' hr' hne hle => by
      have hr'i := hlow r' hr' (lt_of_le_of_ne hle (hreg₁ r' hr'))
      rintro ⟨x, h1, h2'⟩
      have := hξ 1 1 r r' ⟨hr, hlow r hr hrb⟩ ⟨hr', hr'i⟩ hne.symm ⟨x, h1, h2'⟩
      omega
    have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (k + 2 - 1))) = k + 2 - 1 - 1 + 1) :=
      ⟨by rw [finrank_euclideanSpace_fin]; omega⟩
    rw [← hrange]
    exact (isCompact_range hSr'.contMDiff.continuous).isClosed
  set O : Set (LevelInt L) :=
    {y | L.incl y.val ∈ hitSet ξ b₀ ∧ L.incl y.val ∈ hitSet ξ b₂} with hO
  have hinclc : Continuous fun y : LevelInt L => L.incl y.val :=
    L.isSmoothEmbedding.isEmbedding.continuous.comp ManifoldInterior.continuous_val
  have hlev : ∀ y : LevelInt L, L.incl y.val ∈ levelSet f b₁ := fun y =>
    incl_mem_levelSet ξ L hI1 hreg₁ y
  have hlv : ∀ y : LevelInt L, f (L.incl y.val) = b₁ := fun y => (hlev y).1
  have hlI : ∀ y : LevelInt L, f (L.incl y.val) ∈ Ioo (0 : ℝ) 1 := fun y => by
    rw [hlv y]
    exact hI1
  have hlnc : ∀ y : LevelInt L, L.incl y.val ∉ f.criticalPoints := fun y h =>
    hreg₁ _ h (hlv y)
  have hO2 : ∀ y : LevelInt L, (∀ r ∈ f.criticalPoints, f r < b₁ →
      L.incl y.val ∉ ξ.rightHandSet r) → L.incl y.val ∈ hitSet ξ b₂ → y ∈ O := by
    intro y hr h
    refine ⟨mem_hitSet_of_regular (η := ξ) hI0 hreg₀ (hlI y) (hlnc y)
      (fun p hp hpb _ => absurd hpb (not_lt.2 (hb₀ p hp).le)) (fun p hp _ hm => ?_), h⟩
    rcases lt_or_gt_of_ne (hreg₁ p hp) with hpb | hpb
    · exact hr p hp hpb hm
    · have h1 := le_value_of_tendsto_atBot ((mem_rightHandSet_iff ξ (hlI y) hp).1 hm) 0
      rw [flow_zero, hlv y] at h1
      exact absurd h1 (not_le.2 hpb)
  have hx0 : ∃ s₀, L.incl (S' s₀).val ∈ hitSet ξ b₂ := by
    have hθ : Nonempty (HandleSphere (k + 1)) :=
      ⟨⟨EuclideanSpace.single 0 1, by simp⟩⟩
    obtain ⟨n, d, r, W, hd, hW, hr, hcov⟩ := exists_left_cover ξ L hI1 hreg₁ 2
      (fun p => b₁ < f p ∧ f p < b₂) (fun p hp h => ⟨hmid p hp h.2, h.1⟩)
      (S' (Classical.arbitrary _))
    obtain ⟨s₀, hs₀⟩ := exists_notMem_of_immersion hS's hS'd (d := d)
      (fun i => lt_of_le_of_lt (hd i) (by omega)) r W hW hr
    refine ⟨s₀, mem_hitSet_of_regular (η := ξ) hI2 hreg₂ (hlI _) (hlnc _) (fun p hp hpb hm => ?_)
      (fun p hp hpb hm => ?_)⟩
    · have h1 := value_le_of_tendsto_atTop ((mem_leftHandSet_iff ξ (hlI _) hp).1 hm) 0
      rw [flow_zero, hlv] at h1
      have h3 : b₁ < f p := lt_of_le_of_ne h1 (hreg₁ p hp).symm
      obtain ⟨i, hi⟩ := hcov (S' s₀) p hp ⟨h3, hpb⟩ hm
      exact hs₀ i hi
    · have h1 := le_value_of_tendsto_atBot ((mem_rightHandSet_iff ξ (hlI _) hp).1 hm) 0
      rw [flow_zero, hlv] at h1
      exact absurd (lt_of_le_of_lt h1 h12) (not_lt.2 hpb.le)
  obtain ⟨s₀, hs₀⟩ := hx0
  set x₀ : LevelInt L := S' s₀ with hx₀
  have : CompactSpace (HandleSphere (k + 1)) := inferInstance
  obtain ⟨v, hv0, harcS, htrans⟩ :=
    exists_transverse_arc (n := k + 1) rfl hS's hS'i s₀ (hS'd s₀)
  set φ := chartAt (Fin (k + 1) → ℝ) x₀ with hφ
  set arc : ℝ → LevelInt L := fun t => φ.symm (φ x₀ + t • v) with harc
  have hx₀s : x₀ ∈ φ.source := mem_chart_source _ x₀
  have hφx : φ x₀ ∈ φ.target := mem_chart_target _ x₀
  have harc0 : arc 0 = x₀ := by
    simp only [harc, zero_smul, add_zero]
    exact φ.left_inv hx₀s
  have hline : Continuous fun t : ℝ => φ x₀ + t • v :=
    continuous_const.add (continuous_id.smul continuous_const)
  have harcc : ContinuousAt arc 0 := by
    refine ContinuousAt.comp (g := φ.symm) ?_ hline.continuousAt
    simp only [zero_smul, add_zero]
    exact φ.continuousAt_symm hφx
  have hxr : L.incl x₀.val ∈ ξ.rightHandSet z := by
    have h : S s₀ ∈ L.incl ⁻¹' ξ.rightHandSet z := hSr ▸ mem_range_self s₀
    exact h
  have hev : ∀ᶠ t : ℝ in 𝓝 0, φ x₀ + t • v ∈ φ.target ∧ L.incl (arc t).val ∈ hitSet ξ b₂ ∧
      (∀ r ∈ f.criticalPoints, f r < b₁ → r ≠ z → L.incl (arc t).val ∉ ξ.rightHandSet r) ∧
      (t ≠ 0 → arc t ∉ range S') := by
    have h1 : ∀ᶠ t : ℝ in 𝓝 0, φ x₀ + t • v ∈ φ.target :=
      hline.continuousAt.eventually (φ.open_target.mem_nhds (by simpa using hφx))
    have h2' : ∀ᶠ t : ℝ in 𝓝 0, L.incl (arc t).val ∈ hitSet ξ b₂ :=
      (hinclc.continuousAt.comp harcc).eventually ((isOpen_hitSet ξ b₂).mem_nhds (by
        change L.incl (arc 0).val ∈ hitSet ξ b₂
        rw [harc0]
        exact hs₀))
    have h3 : ∀ᶠ t : ℝ in 𝓝 0, ∀ r ∈ {r ∈ f.criticalPoints | f r < b₁ ∧ r ≠ z},
        L.incl (arc t).val ∉ ξ.rightHandSet r := by
      refine (eventually_all_finite (ξ.finite_criticalPoints.subset fun r hr => hr.1)).2
        fun r hr => ?_
      have hc : ContinuousAt (fun t => (arc t).val) 0 :=
        ManifoldInterior.continuous_val.continuousAt.comp harcc
      refine hc.eventually ((hright r hr.1 hr.2.1).isOpen_compl.mem_nhds fun hm => ?_)
      change L.incl (arc 0).val ∈ ξ.rightHandSet r at hm
      rw [harc0] at hm
      exact disjoint_left.1 (disjoint_rightHandSet ξ hr.2.2) hm hxr
    filter_upwards [h1, h2', h3, harcS] with t t1 t2 t3 t4
    exact ⟨t1, t2, fun r hr hrb hne => t3 r ⟨hr, hrb, hne⟩, t4⟩
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  have hb : ∀ t : ℝ, |t| < ε → t ∈ ball (0 : ℝ) ε := fun t ht => by
    rwa [mem_ball_zero_iff, Real.norm_eq_abs]
  have harcO : ∀ t : ℝ, |t| < ε → t ≠ 0 → arc t ∈ O := by
    intro t ht ht0
    obtain ⟨-, t2, t3, t4⟩ := hball t (hb t ht)
    refine hO2 _ (fun r hr hrb hm => ?_) t2
    rcases eq_or_ne r z with rfl | hne
    · have h : (arc t).val ∈ range S := by
        rw [hSr]
        exact hm
      obtain ⟨s, hs⟩ := h
      exact t4 ht0 ⟨s, ManifoldInterior.val_injective hs⟩
    · exact t3 r hr hrb hne hm
  have harct : ∀ t : ℝ, |t| < ε → arc t ∈ φ.source ∧ φ (arc t) = φ x₀ + t • v := by
    intro t ht
    have h := (hball t (hb t ht)).1
    exact ⟨φ.map_target h, φ.right_inv h⟩
  have harcsm : ∀ t : ℝ, |t| < ε → ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin (k + 1) → ℝ) ∞ arc t := by
    intro t ht
    have h := (hball t (hb t ht)).1
    have h1 : ContMDiffAt 𝓘(ℝ, Fin (k + 1) → ℝ) 𝓘(ℝ, Fin (k + 1) → ℝ) ∞ φ.symm
        (φ x₀ + t • v) :=
      (contMDiffOn_chart_symm).contMDiffAt
        (φ.open_target.mem_nhds h)
    have h3 : ContDiff ℝ ∞ fun s : ℝ => φ x₀ + s • v :=
      contDiff_const.add (contDiff_id.smul contDiff_const)
    exact h1.comp t h3.contMDiff.contMDiffAt
  exact ⟨{ s₀ := s₀, v := v, ε := ε, arc := arc, v_ne := hv0, ε_pos := hε, arc_zero := harc0,
           base_hit := hs₀, base_right := hxr, chart := harct, smooth := harcsm, mem := harcO,
           transverse := fun γ θ w a ha hγ e1 e2 => htrans γ θ w a ha hγ e1 e2 }⟩

end Novikov.SmoothCobordism.Slide
