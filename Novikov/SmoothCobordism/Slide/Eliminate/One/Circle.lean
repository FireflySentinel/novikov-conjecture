module

public import Novikov.SmoothCobordism.Slide.Eliminate.One.CircleMap

@[expose] public section

noncomputable section

open Set Function Filter Metric Topology TopologicalSpace Module Real
open scoped Manifold ContDiff unitInterval

namespace Novikov.SmoothCobordism.Slide

open RelativeCobordism RelativeCobordism.MorseFunction
  RelativeCobordism.MorseFunction.GradientLikeField Rearrange Level LevelGroup Whitney

universe u

theorem exists_dual_circle {k : ℕ} {V V' : CompactManifold.{u} (manifoldModel (k + 1))}
    {B : CompactManifold.{u} (closedModel k)} {c : RelativeCobordism V V' B} {f : c.MorseFunction}
    [ConnectedSpace c.total] [PathConnectedSpace V] (hk : 4 ≤ k)
    (hlr : Reflects ⟨c.lower, c.lower_isSmoothEmbedding.isEmbedding.continuous⟩)
    (hls : ∀ v : V, Surjective (FundamentalGroup.map
      ⟨c.lower, c.lower_isSmoothEmbedding.isEmbedding.continuous⟩ v))
    (ξ : f.GradientLikeField) (hξ : ξ.IsOrdered) {b₀ b₁ b₂ : ℝ} (h0 : 0 < b₀) (h01 : b₀ < b₁)
    (h12 : b₁ < b₂) (h2 : b₂ < 1) (hb₀ : ∀ p ∈ f.criticalPoints, b₀ < f p)
    (hlow : ∀ p (hp : p ∈ f.criticalPoints), f p < b₁ → ξ.index p hp = 1)
    (hmid : ∀ p (hp : p ∈ f.criticalPoints), f p < b₂ → ξ.index p hp ≤ 2)
    (hreg₁ : ∀ p ∈ f.criticalPoints, f p ≠ b₁) (hreg₂ : ∀ p ∈ f.criticalPoints, f p ≠ b₂)
    {z : c.total} (hz : z ∈ ξ.criticalOfIndex 1) (hzb : f z < b₁) (L : f.Level b₁)
    (S : HandleSphere (k + 1) → L.manifold)
    (hS : Manifold.IsSmoothEmbedding (𝓡 k) (manifoldModel (k + 1)) ∞ S)
    (hSr : range S = L.incl ⁻¹' ξ.rightHandSet z)
    (hSi : range S ⊆ (manifoldModel (k + 1)).interior L.manifold) :
    ∃ (γ : HandleSphere 2 → L.manifold) (s₀ : HandleSphere (k + 1)) (θ₀ : HandleSphere 2),
      ContMDiff (𝓡 1) (manifoldModel (k + 1)) ∞ γ ∧ Injective γ ∧
      (∀ θ, Injective (mfderiv (𝓡 1) (manifoldModel (k + 1)) γ θ)) ∧
      (∀ θ, γ θ ∈ (manifoldModel (k + 1)).interior L.manifold) ∧ γ θ₀ = S s₀ ∧
      (∀ θ, L.incl (γ θ) ∈ hitSet ξ b₂) ∧
      (∀ θ r, r ∈ f.criticalPoints → f r < b₁ → L.incl (γ θ) ∈ ξ.rightHandSet r →
        r = z ∧ θ = θ₀) ∧
      LinearMap.range (show EuclideanSpace ℝ (Fin k) →L[ℝ] (Fin (k + 1) → ℝ) from
          mfderiv (𝓡 k) (manifoldModel (k + 1)) S s₀).toLinearMap ⊔
        LinearMap.range (show EuclideanSpace ℝ (Fin 1) →L[ℝ] (Fin (k + 1) → ℝ) from
          mfderiv (𝓡 1) (manifoldModel (k + 1)) γ θ₀).toLinearMap = ⊤ ∧
      ∀ hc : Continuous (L.incl ∘ γ), (pathOfCircle hc).Homotopic (Path.refl _) := by
  classical
  have hI1 : b₁ ∈ Ioo (0 : ℝ) 1 := ⟨h0.trans h01, h12.trans h2⟩
  set S' : HandleSphere (k + 1) → LevelInt L := fun s =>
    ManifoldInterior.mk (S s) (hSi (mem_range_self s)) with hS'
  obtain ⟨Ar⟩ : Nonempty (CircleArc ξ L b₀ b₂ z S') :=
    exists_circleArc hξ h0 h01 h12 h2 hk hb₀ hlow hmid hreg₁ hreg₂ hz S hS hSr hSi
  obtain ⟨Lp⟩ := exists_circleLoop hk hlr hls h0 h01 h12 h2 hb₀ hmid hreg₁ hreg₂ Ar
  obtain ⟨Pt⟩ := exists_circlePerturbation hk Lp
  have hS's : ContMDiff (𝓡 k) 𝓘(ℝ, Fin (k + 1) → ℝ) ∞ S' := fun s =>
    ManifoldInterior.contMDiffAt_iff_val.2 (hS.contMDiff s)
  set s₀ := Ar.s₀ with hs₀d
  set x₀ : LevelInt L := S' s₀ with hx₀
  set ε : ℝ := Ar.ε with hεA
  have hε : 0 < ε := Ar.ε_pos
  set v := Ar.v with hvA
  set φ := chartAt (Fin (k + 1) → ℝ) x₀ with hφ
  set arc : ℝ → LevelInt L := Ar.arc with harcA
  have hxr : L.incl x₀.val ∈ ξ.rightHandSet z := Ar.base_right
  have hs₀ : L.incl x₀.val ∈ hitSet ξ b₂ := Ar.base_hit
  set O : Set (LevelInt L) := (circleDomain ξ L b₀ b₂ : Set (LevelInt L)) with hO
  have harcO : ∀ t : ℝ, |t| < ε → t ≠ 0 → arc t ∈ O := Ar.mem
  have hinclc : Continuous fun y : LevelInt L => L.incl y.val :=
    L.isSmoothEmbedding.isEmbedding.continuous.comp ManifoldInterior.continuous_val
  have hO1 : ∀ y ∈ O, ∀ r ∈ f.criticalPoints, f r < b₁ → L.incl y.val ∉ ξ.rightHandSet r :=
    fun y hy r hr _ => notMem_rightHandSet_of_mem_circleDomain hI1 hreg₁ hb₀ hy hr
  set sg : ℝ := Real.sin (π / 4) with hsg
  have hsg35 : 3 / 5 ≤ sg := three_fifths_le_sin_pi_div_four
  have hsg0 : 0 < sg := by linarith
  have hs12 := sin_pi_div_twelve_lt_half
  set inc : LevelInt L → c.total := fun y => L.incl y.val with hinc
  have he78 : Real.sin (2 * π * (7 / 8)) = -sg := by
    rw [show 2 * π * (7 / 8) = 2 * π - π / 4 by ring, Real.sin_two_pi_sub]
  have he18 : Real.sin (2 * π * (1 / 8)) = sg := by
    rw [show 2 * π * (1 / 8) = π / 4 by ring]
  set γ' : HandleSphere 2 → LevelInt L := circleCurve Pt with hγ'
  have hγarc : ∀ θ : HandleSphere 2, 0 < (θ : EuclideanSpace ℝ (Fin 2)) 0 →
      |(θ : EuclideanSpace ℝ (Fin 2)) 1| ≤ sg →
      γ' θ = arc (ε * (θ : EuclideanSpace ℝ (Fin 2)) 1) := circleCurve_eq_arc Pt
  have hγ's : ContMDiff (𝓡 1) 𝓘(ℝ, Fin (k + 1) → ℝ) ∞ γ' := contMDiff_circleCurve Pt
  have hγ'd : ∀ θ, Injective (mfderiv (𝓡 1) 𝓘(ℝ, Fin (k + 1) → ℝ) γ' θ) :=
    injective_mfderiv_circleCurve Pt
  have hzc : z ∈ f.criticalPoints := hz.1
  have hx₀O : x₀ ∉ O := fun h => hO1 x₀ h z hzc hzb hxr
  have hγ'i : Injective γ' := injective_circleCurve Pt hx₀O
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 1 + 1) := ⟨finrank_euclideanSpace_fin⟩
  set γ : HandleSphere 2 → L.manifold := fun θ => (γ' θ).val with hγ
  set θ₀ : HandleSphere 2 := circleLoop 0 with hθ₀
  have hθ00 : (θ₀ : EuclideanSpace ℝ (Fin 2)) 0 = 1 := by
    rw [hθ₀, coe_circleLoop_zero, mul_zero, Real.cos_zero]
  have hθ01 : (θ₀ : EuclideanSpace ℝ (Fin 2)) 1 = 0 := by
    rw [hθ₀, coe_circleLoop_one, mul_zero, Real.sin_zero]
  have hγθ₀ : γ' θ₀ = x₀ := by
    rw [hγarc θ₀ (by rw [hθ00]; exact one_pos) (by rw [hθ01, abs_zero]; exact hsg0.le), hθ01,
      mul_zero]
    exact Ar.arc_zero
  have hγ'O : ∀ θ, γ' θ ∈ O ∨ γ' θ = x₀ := by
    intro θ
    rcases circle_front_or_back θ with ⟨h0', h1'⟩ | h'
    · by_cases hx1 : (θ : EuclideanSpace ℝ (Fin 2)) 1 = 0
      · refine Or.inr ?_
        rw [hγarc θ h0' (h1'.le.trans hsg35), hx1, mul_zero]
        exact Ar.arc_zero
      refine Or.inl ?_
      rw [hγarc θ h0' (h1'.le.trans hsg35)]
      exact harcO _ (Ar.abs_mul_lt (h1'.le.trans hsg35)) (mul_ne_zero hε.ne' hx1)
    · change circleCurve Pt θ ∈ O ∨ _
      rw [(circleCurve_eq_h Pt θ h').1]
      exact Or.inl (Pt.h θ).2
  refine ⟨γ, s₀, θ₀, ?_, ?_, ?_, fun θ => ManifoldInterior.val_mem _, ?_, ?_, ?_, ?_, ?_⟩
  · exact ManifoldInterior.contMDiff_val.comp hγ's
  · exact ManifoldInterior.val_injective.comp hγ'i
  · intro θ
    have h1 := mfderiv_comp (I' := 𝓘(ℝ, Fin (k + 1) → ℝ))
      (I'' := manifoldModel (k + 1)) θ (g := ManifoldInterior.val) (f := γ')
      (ManifoldInterior.contMDiff_val.mdifferentiableAt (by simp))
      (hγ's.mdifferentiableAt (by simp))
    refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
    refine (injective_iff_map_eq_zero _).1 (hγ'd θ) w ?_
    have h3 := (DFunLike.congr_fun h1 w).symm.trans hw
    exact (ManifoldInterior.isLocalDiffeomorphAt_val (γ' θ)).mfderivToContinuousLinearEquiv
      (by simp) |>.injective (h3.trans (map_zero _).symm)
  · change (γ' θ₀).val = S s₀
    rw [hγθ₀]
    rfl
  · intro θ
    rcases hγ'O θ with h | h
    · exact h.2
    · change L.incl (γ' θ).val ∈ hitSet ξ b₂
      rw [h]
      exact hs₀
  · intro θ r hr hrb hm
    rcases hγ'O θ with h | h
    · exact absurd hm (hO1 _ h r hr hrb)
    have hθ : θ = θ₀ := hγ'i (h.trans hγθ₀.symm)
    refine ⟨?_, hθ⟩
    change L.incl (γ' θ).val ∈ ξ.rightHandSet r at hm
    rw [h] at hm
    by_contra hne
    exact disjoint_left.1 (disjoint_rightHandSet ξ hne) hm hxr
  · have h0θ : 0 < (θ₀ : EuclideanSpace ℝ (Fin 2)) 0 := by
      rw [hθ00]
      exact one_pos
    have h1θ : |(θ₀ : EuclideanSpace ℝ (Fin 2)) 1| < 3 / 5 := by
      rw [hθ01, abs_zero]
      norm_num
    have hne : ∃ w : EuclideanSpace ℝ (Fin 1), (show EuclideanSpace ℝ (Fin 2) from
        mfderiv (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
          (Subtype.val : HandleSphere 2 → EuclideanSpace ℝ (Fin 2)) θ₀ w) 1 ≠ 0 := by
      refine ⟨EuclideanSpace.single 0 1, fun h => ?_⟩
      have h' := congrArg (fun u : EuclideanSpace ℝ (Fin 1) => u 0)
        (eq_zero_of_mfderiv_circle_val_apply_one θ₀ h0θ _ h)
      simp at h'
    obtain ⟨w, hw⟩ := hne
    have hmf : mfderiv (𝓡 1) 𝓘(ℝ, Fin (k + 1) → ℝ) (fun q => φ (γ' q)) θ₀ w =
        (ε * (show EuclideanSpace ℝ (Fin 2) from
          mfderiv (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
            (Subtype.val : HandleSphere 2 → EuclideanSpace ℝ (Fin 2)) θ₀ w) 1) • v := by
      have e1 : (fun q => φ (γ' q)) =ᶠ[𝓝 θ₀]
          fun q : HandleSphere 2 => φ (arc (ε * (q : EuclideanSpace ℝ (Fin 2)) 1)) := by
        filter_upwards [circleCurve_eventuallyEq_arc Pt θ₀ h0θ h1θ] with q hq
        exact congrArg φ hq
      rw [e1.mfderiv_eq]
      exact Ar.mfderiv_chart_circle θ₀ (h1θ.le.trans hsg35) w
    have htop := Ar.transverse γ' θ₀ w _ (mul_ne_zero hε.ne' hw) (hγ's.mdifferentiableAt (by simp))
      hγθ₀ hmf
    set Dv : (Fin (k + 1) → ℝ) →L[ℝ] (Fin (k + 1) → ℝ) :=
      mfderiv 𝓘(ℝ, Fin (k + 1) → ℝ) (manifoldModel (k + 1))
        (ManifoldInterior.val : LevelInt L → L.manifold) x₀ with hDv
    have hDs : Surjective Dv :=
      ((ManifoldInterior.isLocalDiffeomorphAt_val x₀).mfderivToContinuousLinearEquiv
        (by simp)).surjective
    have h1 := mfderiv_comp (I' := 𝓘(ℝ, Fin (k + 1) → ℝ))
      (I'' := manifoldModel (k + 1)) s₀ (g := ManifoldInterior.val) (f := S')
      (ManifoldInterior.contMDiff_val.mdifferentiableAt (by simp))
      (hS's.mdifferentiableAt (by simp))
    have h3 := mfderiv_comp (I' := 𝓘(ℝ, Fin (k + 1) → ℝ))
      (I'' := manifoldModel (k + 1)) θ₀ (g := ManifoldInterior.val) (f := γ')
      (ManifoldInterior.contMDiff_val.mdifferentiableAt (by simp))
      (hγ's.mdifferentiableAt (by simp))
    rw [hγθ₀] at h3
    rw [Submodule.eq_top_iff']
    intro u
    obtain ⟨u', rfl⟩ := hDs u
    have hu' : u' ∈ (⊤ : Submodule ℝ (Fin (k + 1) → ℝ)) := trivial
    rw [← htop] at hu'
    obtain ⟨a, ⟨a', ha⟩, b, ⟨b', hb'⟩, e1⟩ := Submodule.mem_sup.1 hu'
    rw [← e1, map_add]
    refine Submodule.add_mem_sup ⟨a', ?_⟩ ⟨b', ?_⟩
    · exact (DFunLike.congr_fun h1 a').trans (congrArg Dv ha)
    · exact (DFunLike.congr_fun h3 b').trans (congrArg Dv hb')
  · intro hc
    have harcl : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → (t ≤ 1 / 8 ∨ 7 / 8 ≤ t) →
        inc (γ' (circleLoop t)) = inc (arc (ε * Real.sin (2 * π * t))) := by
      intro t t0 t1 ht
      have hπ := Real.pi_pos
      have e1 : (circleLoop t : EuclideanSpace ℝ (Fin 2)) 1 = Real.sin (2 * π * t) :=
        coe_circleLoop_one t
      have h01' : 0 < (circleLoop t : EuclideanSpace ℝ (Fin 2)) 0 ∧
          |(circleLoop t : EuclideanSpace ℝ (Fin 2)) 1| ≤ sg := by
        rw [coe_circleLoop_zero, e1]
        have key : ∀ u : ℝ, 0 ≤ u → u ≤ 1 / 8 → 0 < Real.cos (2 * π * u) ∧
            |Real.sin (2 * π * u)| ≤ sg := by
          intro u u0 u1
          refine ⟨Real.cos_pos_of_mem_Ioo ⟨by nlinarith, by nlinarith⟩, ?_⟩
          rw [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith))]
          exact Real.sin_le_sin_of_le_of_le_pi_div_two (by nlinarith) (by linarith) (by nlinarith)
        rcases ht with ht | ht
        · exact key t t0 ht
        · have h := key (1 - t) (by linarith) (by linarith)
          rw [show 2 * π * (1 - t) = 2 * π - 2 * π * t by ring, Real.cos_two_pi_sub,
            Real.sin_two_pi_sub, abs_neg] at h
          exact h
      rw [hγarc _ h01'.1 h01'.2, e1]
    have hmidγ : ∀ t : ℝ, 1 / 8 ≤ t → t ≤ 7 / 8 →
        γ' (circleLoop t) = (Pt.h (circleLoop t)).1 ∧
          (circleLoop t : EuclideanSpace ℝ (Fin 2)) ∈ circleOuter := by
      intro t t0 t1
      refine circleCurve_eq_h Pt _ ?_
      by_contra hcon
      rw [not_or, not_lt, not_lt] at hcon
      have h01' := le_or_ge_of_sin_le (t := t) (a := 1 / 8) (by linarith) (by linarith)
        (by norm_num) (by norm_num) (by rw [← coe_circleLoop_zero]; exact hcon.1)
        (by
          rw [← coe_circleLoop_one, he18]
          exact hcon.2.trans (le_trans (by norm_num) hsg35))
      have hend : t = 1 / 8 ∨ t = 7 / 8 := by
        rcases h01' with h | h
        · exact Or.inl (le_antisymm h t0)
        · exact Or.inr (le_antisymm t1 (by linarith))
      have h3 : |(circleLoop t : EuclideanSpace ℝ (Fin 2)) 1| = sg := by
        rw [coe_circleLoop_one]
        rcases hend with rfl | rfl
        · rw [he18, abs_of_pos hsg0]
        · rw [he78, abs_neg, abs_of_pos hsg0]
      rw [h3] at hcon
      linarith [hcon.2]
    set cl : ℝ → ℝ := fun t => max (1 / 8) (min t (7 / 8)) with hcl
    have hcl0 : ∀ t : ℝ, 1 / 8 ≤ cl t ∧ cl t ≤ 7 / 8 := fun t =>
      ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩
    have hclc : Continuous cl := continuous_const.max (continuous_id.min continuous_const)
    have hclv : ∀ t : ℝ, 1 / 8 ≤ t → t ≤ 7 / 8 → cl t = t := fun t t0 t1 => by
      simp only [hcl, min_eq_left t1, max_eq_right t0]
    have hclK : ∀ t : ℝ, (circleLoop (cl t) : EuclideanSpace ℝ (Fin 2)) ∈ circleOuter := fun t =>
      (hmidγ _ (hcl0 t).1 (hcl0 t).2).2
    set HH : I × I → c.total := fun z => inc (Pt.H ((z.1 : ℝ), (circleLoop (cl z.2) :
      EuclideanSpace ℝ (Fin 2)))).1 with hHH
    have hHHc : Continuous HH := by
      refine hinclc.comp (continuous_subtype_val.comp ?_)
      refine Pt.continuousOn.comp_continuous (f := fun z : I × I => ((z.1 : ℝ),
        (circleLoop (cl z.2) : EuclideanSpace ℝ (Fin 2))))
        ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp
          (continuous_circleLoop.comp (hclc.comp (continuous_subtype_val.comp continuous_snd)))))
        fun z => ⟨z.1.2, hclK _⟩
    have hend : ∀ (s : I) (t : ℝ), t = 1 / 8 ∨ t = 7 / 8 →
        inc (Pt.H ((s : ℝ), (circleLoop (cl t) : EuclideanSpace ℝ (Fin 2)))).1 = inc (Lp.F t).1 := by
      intro s t ht
      have ht0 : 1 / 8 ≤ t := by rcases ht with rfl | rfl <;> norm_num
      have ht1 : t ≤ 7 / 8 := by rcases ht with rfl | rfl <;> norm_num
      have hxK := (hmidγ t ht0 ht1).2
      have hxL : (circleLoop t : EuclideanSpace ℝ (Fin 2)) ∈ circleCore := by
        have e1 : |(circleLoop t : EuclideanSpace ℝ (Fin 2)) 1| = sg := by
          rw [coe_circleLoop_one]
          rcases ht with rfl | rfl
          · rw [he18, abs_of_pos hsg0]
          · rw [he78, abs_neg, abs_of_pos hsg0]
        refine ⟨norm_eq_of_mem_sphere _, ?_, ?_, e1.le⟩
        · rw [coe_circleLoop_zero]
          rcases ht with rfl | rfl
          · rw [show 2 * π * (1 / 8) = π / 4 by ring, Real.cos_pi_div_four]
            positivity
          · rw [show 2 * π * (7 / 8) = 2 * π - π / 4 by ring, Real.cos_two_pi_sub,
              Real.cos_pi_div_four]
            positivity
        · rw [e1]
          linarith
      rw [hclv t ht0 ht1, Pt.rel s s.2 _ ⟨hxL, hxK⟩]
      change inc (Lp.F (circleAngle (circleLoop t))).1 = inc (Lp.F t).1
      rw [circleAngle_circleLoop (by linarith) (by linarith)]
    refine Lp.null (inc ∘ γ') hc (congrArg inc hγθ₀) (fun t ht => harcl t t.2.1 t.2.2 ht) HH hHHc
      ?_ ?_ (fun s t ht => hend s t ht)
    · rintro s t t0 t1 rfl
      have hxK := (hmidγ t t0 t1).2
      change inc (Pt.H (((0 : I) : ℝ), (circleLoop (cl (t : ℝ)) :
        EuclideanSpace ℝ (Fin 2)))).1 = _
      rw [Set.Icc.coe_zero, hclv _ t0 t1, (Pt.ends _ hxK).1]
      rw [circleAngle_circleLoop (by linarith) (by linarith)]
    · intro t t0 t1
      obtain ⟨e1, e2⟩ := hmidγ t t0 t1
      change inc (Pt.H (((1 : I) : ℝ), (circleLoop (cl (t : ℝ)) :
        EuclideanSpace ℝ (Fin 2)))).1 = inc (γ' (circleLoop t))
      rw [Set.Icc.coe_one, hclv _ t0 t1, (Pt.ends _ e2).2, e1]

end Novikov.SmoothCobordism.Slide
