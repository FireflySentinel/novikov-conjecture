module

public import Novikov.WallSurgery.Tori.CobordismAtlas
public import Novikov.WallSurgery.Tori.CobordismHalving
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Novikov.WallSurgery.Realization.ComposeCobordism
public import Novikov.StableHomeomorphism.Cap.Diffeomorphism
public import Novikov.HomotopySphere.Collar

@[expose] public section

noncomputable section

open Set Function Filter Topology TopologicalSpace Metric Complex
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Tori

open _root_.Novikov.SmoothCobordism (closedModel cobordismModel CompactManifold
  BoundaryParametrization RelativeCobordism IsCorner IsSmoothOpenEmbedding)
open _root_.Novikov.HomotopySphere (exists_collar)
open _root_.Novikov.Cap (standardCorner unroll halfPoint timeVec frontEquiv roll
  interior_range_manifoldModel interior_range_halfLine)

theorem isLocalDiffeomorphAt_of_germ {E H E' H' M N : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
    [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace H' N] {f : M → N}
    {g : N → M} {x : M} (hf : ∀ᶠ y in 𝓝 x, ContMDiffAt I J ∞ f y)
    (hg : ∀ᶠ z in 𝓝 (f x), ContMDiffAt J I ∞ g z) (gf : ∀ᶠ y in 𝓝 x, g (f y) = y)
    (fg : ∀ᶠ z in 𝓝 (f x), f (g z) = z) : IsLocalDiffeomorphAt I J ∞ f x := by
  obtain ⟨U, hU, Uo, xU⟩ := eventually_nhds_iff.1 (hf.and gf)
  obtain ⟨V, hV, Vo, xV⟩ := eventually_nhds_iff.1 (hg.and fg)
  have fc : ContinuousOn f U := fun y hy => (hU y hy).1.continuousAt.continuousWithinAt
  have gc : ContinuousOn g V := fun z hz => (hV z hz).1.continuousAt.continuousWithinAt
  let Φ : PartialDiffeomorph I J M N ∞ :=
    { toFun := f
      invFun := g
      source := U ∩ f ⁻¹' V
      target := V ∩ g ⁻¹' U
      map_source' := fun y hy => ⟨hy.2, by
        change g (f y) ∈ U
        rw [(hU y hy.1).2]
        exact hy.1⟩
      map_target' := fun z hz => ⟨hz.2, by
        change f (g z) ∈ V
        rw [(hV z hz.1).2]
        exact hz.1⟩
      left_inv' := fun y hy => (hU y hy.1).2
      right_inv' := fun z hz => (hV z hz.1).2
      open_source := fc.isOpen_inter_preimage Uo Vo
      open_target := gc.isOpen_inter_preimage Vo Uo
      contMDiffOn_toFun := fun y hy => (hU y hy.1).1.contMDiffWithinAt
      contMDiffOn_invFun := fun z hz => (hV z hz.1).1.contMDiffWithinAt }
  exact Φ.isLocalDiffeomorphAt I J ∞ ⟨xU, xV⟩

theorem isImmersionAt_of_parametrization {E H E' H' F M N : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [TopologicalSpace N] [ChartedSpace H' N]
    [IsManifold J ∞ N] {f : M → N} {μ : H → M} {h₀ : H} {Λ : H' → N} {g : H → H'}
    (e : (E × F) ≃L[ℝ] E') (hf : ContinuousAt f (μ h₀))
    (hμ : IsLocalDiffeomorphAt I I ∞ μ h₀) (hΛ : IsLocalDiffeomorphAt J J ∞ Λ (g h₀))
    (hg : Continuous g)
    (hr : ∀ᶠ h in 𝓝 h₀, J (g h) = e (I h, 0) ∧ f (μ h) = Λ (g h)) :
    Manifold.IsImmersionAtOfComplement F I J ∞ f (μ h₀) := by
  obtain ⟨Φ, hΦ, hΦe⟩ := Normal.exists_partialDiffeomorph hμ
  obtain ⟨Ψ, hΨ, hΨe⟩ := Normal.exists_partialDiffeomorph hΛ
  obtain ⟨O, hO, Oo, h₀O⟩ := eventually_nhds_iff.1
    (hr.and ((hg.continuousAt.preimage_mem_nhds (Ψ.open_source.mem_nhds hΨ) :
      ∀ᶠ h in 𝓝 h₀, g h ∈ Ψ.source)))
  set φ := Φ.toOpenPartialHomeomorph.symm with hφ
  set d := φ.restrOpen (φ.source ∩ φ ⁻¹' O) (φ.isOpen_inter_preimage Oo) with hd
  set c := Ψ.toOpenPartialHomeomorph.symm with hc
  have hμx : μ h₀ = Φ.toOpenPartialHomeomorph h₀ := hΦe hΦ
  have φx : φ (μ h₀) = h₀ := by
    rw [hμx]
    exact Φ.toOpenPartialHomeomorph.left_inv hΦ
  have xs : μ h₀ ∈ φ.source := by
    rw [hμx]
    exact Φ.toOpenPartialHomeomorph.map_source hΦ
  have xd : μ h₀ ∈ d.source := ⟨xs, xs, by
    change φ (μ h₀) ∈ O
    rwa [φx]⟩
  have zx : f (μ h₀) = Ψ.toOpenPartialHomeomorph (g h₀) :=
    ((hO h₀ h₀O).1.2).trans (hΨe hΨ)
  have fc : f (μ h₀) ∈ c.source := by
    rw [zx]
    exact Ψ.toOpenPartialHomeomorph.map_source hΨ
  have dm : d ∈ IsManifold.maximalAtlas I ∞ M := by
    refine Normal.mem_maximalAtlas_of_contMDiffOn d ?_ ?_
    · exact Φ.contMDiffOn_invFun.mono fun w hw => hw.1
    · exact Φ.contMDiffOn_toFun.mono fun w hw => hw.1
  have cm : c ∈ IsManifold.maximalAtlas J ∞ N :=
    Normal.mem_maximalAtlas_of_contMDiffOn c Ψ.contMDiffOn_invFun Ψ.contMDiffOn_toFun
  refine Manifold.IsImmersionAtOfComplement.mk_of_continuousAt hf e d c xd fc dm cm
    fun u hu => ?_
  have hu' : u ∈ I.symm ⁻¹' d.target ∩ range I := by
    rwa [OpenPartialHomeomorph.extend_target] at hu
  have ht : I.symm u ∈ φ.target ∧ φ.symm (I.symm u) ∈ φ.source ∩ φ ⁻¹' O := hu'.1
  have hO' : I.symm u ∈ O := by
    have h := ht.2.2
    change φ (φ.symm (I.symm u)) ∈ O at h
    rwa [φ.right_inv ht.1] at h
  have Iu : I (I.symm u) = u := I.right_inv hu'.2
  have μu : φ.symm (I.symm u) = μ (I.symm u) := (hΦe ht.1).symm
  change J (c (f (φ.symm (I.symm u)))) = e (u, 0)
  have h₁ := (hO _ hO').1
  have h₂ : g (I.symm u) ∈ Ψ.source := (hO _ hO').2
  have h₃ : Λ (g (I.symm u)) = Ψ.toOpenPartialHomeomorph (g (I.symm u)) := hΨe h₂
  have h₄ : c (Ψ.toOpenPartialHomeomorph (g (I.symm u))) = g (I.symm u) :=
    Ψ.toOpenPartialHomeomorph.left_inv h₂
  rw [μu, h₁.2, h₃, h₄, h₁.1, Iu]

theorem contMDiffAt_halfSpace {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    {m : ℕ} {g : M → ManifoldHalfSpace (m + 1)} {x : M}
    (h : ContMDiffAt I 𝓘(ℝ, Fin (m + 1) → ℝ) ∞ (fun y => (g y).1) x) :
    ContMDiffAt I (manifoldModel (m + 1)) ∞ g x := by
  refine contMDiffAt_iff_target.2 ⟨?_, ?_⟩
  · exact IsInducing.subtypeVal.continuousAt_iff.2 h.continuousAt
  · exact h

theorem contMDiffAt_halfLine' {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    {g : M → EuclideanHalfSpace 1} {x : M}
    (h : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun y => (g y).1 0) x) : ContMDiffAt I (𝓡∂ 1) ∞ g x := by
  have h₁ : ContMDiffAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) ∞ (fun y => (g y).1) x := by
    have e : (fun y => (g y).1) = fun y => timeVec ((g y).1 0) :=
      funext fun y => (Cap.timeVec_apply _).symm
    rw [e]
    exact Cap.contDiff_timeVec.contMDiff.contMDiffAt.comp x h
  refine contMDiffAt_iff_target.2 ⟨?_, ?_⟩
  · exact IsInducing.subtypeVal.continuousAt_iff.2 h₁.continuousAt
  · exact h₁

abbrev CornerModel (p : ℕ) := ModelProd (ManifoldHalfSpace (p + 1)) (EuclideanHalfSpace 1)

theorem isInteriorPoint_cornerModel {p : ℕ} (h : CornerModel p) :
    (cobordismModel (p + 1)).IsInteriorPoint (M := CornerModel p) h ↔
      0 < h.1.1 0 ∧ 0 < h.2.1 0 := by
  have e : (cobordismModel (p + 1)).IsInteriorPoint (M := CornerModel p) h ↔
      cobordismModel (p + 1) h ∈ interior (range (cobordismModel (p + 1))) := by
    have c : extChartAt (cobordismModel (p + 1)) h h = cobordismModel (p + 1) h := rfl
    change extChartAt (cobordismModel (p + 1)) h h ∈ interior (range (cobordismModel (p + 1))) ↔ _
    rw [c]
  have hr : range (cobordismModel (p + 1)) =
      range (manifoldModel (p + 1)) ×ˢ range (𝓡∂ 1) := ModelWithCorners.range_prod
  rw [e, hr, interior_prod_eq, interior_range_manifoldModel, interior_range_halfLine]
  rfl

theorem contMDiffAt_cornerFst {p : ℕ} (y : CornerModel p) :
    ContMDiffAt (cobordismModel (p + 1)) (manifoldModel (p + 1)) ∞
      (fun u : CornerModel p => u.1) y := by
  have h : ContMDiffAt ((manifoldModel (p + 1)).prod (𝓡∂ 1)) (manifoldModel (p + 1)) ∞
      (Prod.fst : ManifoldHalfSpace (p + 1) × EuclideanHalfSpace 1 → _) y := contMDiffAt_fst
  rw [chartedSpaceSelf_prod] at h
  exact h

theorem contMDiffAt_cornerSnd {p : ℕ} (y : CornerModel p) :
    ContMDiffAt (cobordismModel (p + 1)) (𝓡∂ 1) ∞ (fun u : CornerModel p => u.2) y := by
  have h : ContMDiffAt ((manifoldModel (p + 1)).prod (𝓡∂ 1)) (𝓡∂ 1) ∞
      (Prod.snd : ManifoldHalfSpace (p + 1) × EuclideanHalfSpace 1 → _) y := contMDiffAt_snd
  rw [chartedSpaceSelf_prod] at h
  exact h

theorem contMDiffAt_cornerCoords {p : ℕ} (y : CornerModel p) :
    ContMDiffAt (cobordismModel (p + 1)) 𝓘(ℝ, Fin (p + 1) → ℝ) ∞
      (fun u : CornerModel p => u.1.1) y :=
  (manifoldModel (p + 1)).contMDiff.contMDiffAt.comp y (contMDiffAt_cornerFst y)

theorem contMDiffAt_cornerDepth {p : ℕ} (y : CornerModel p) :
    ContMDiffAt (cobordismModel (p + 1)) 𝓘(ℝ, ℝ) ∞ (fun u : CornerModel p => u.2.1 0) y :=
  (contDiff_piLp_apply (𝕜 := ℝ) (p := 2) (i := (0 : Fin 1))).contMDiff.contMDiffAt.comp y
    ((𝓡∂ 1).contMDiff.contMDiffAt.comp y (contMDiffAt_cornerSnd y))

theorem isLocalDiffeomorphAt_standardCorner (p : ℕ) (v : ManifoldHalfSpace (p + 2)) :
    IsLocalDiffeomorphAt (manifoldModel (p + 2)) (cobordismModel (p + 1)) ∞ (standardCorner p)
      v := by
  have fs : ∀ w, ContMDiffAt (manifoldModel (p + 2)) (cobordismModel (p + 1)) ∞
      (standardCorner p) w := fun w => by
    have vs : ContMDiffAt (manifoldModel (p + 2)) 𝓘(ℝ, Fin (p + 2) → ℝ) ∞
        (fun u : ManifoldHalfSpace (p + 2) => u.1) w :=
      (manifoldModel (p + 2)).contMDiff.contMDiffAt
    have h₁ : ContMDiffAt (manifoldModel (p + 2)) (manifoldModel (p + 1)) ∞
        (fun u => (standardCorner p u).1) w :=
      contMDiffAt_halfSpace (((Cap.contDiff_unroll p).comp
        (contDiff_fst.comp (frontEquiv p).symm.contDiff)).contMDiff.contMDiffAt.comp w vs)
    have h₂ : ContMDiffAt (manifoldModel (p + 2)) (𝓡∂ 1) ∞ (fun u => (standardCorner p u).2) w :=
      contMDiffAt_halfLine' (by
        change ContMDiffAt (manifoldModel (p + 2)) 𝓘(ℝ, ℝ) ∞
          (fun u : ManifoldHalfSpace (p + 2) => u.1 0) w
        exact (contDiff_pi.1 contDiff_id (0 : Fin (p + 2))).contMDiff.contMDiffAt.comp w vs)
    have h := h₁.prodMk h₂
    rw [chartedSpaceSelf_prod] at h
    exact h
  have gs : ∀ y ∈ (standardCorner p).target,
      ContMDiffAt (cobordismModel (p + 1)) (manifoldModel (p + 2)) ∞ (standardCorner p).symm
        y := fun y hy => by
    have v₁ := contMDiffAt_cornerCoords (p := p) y
    have v₂ := contMDiffAt_cornerDepth (p := p) y
    have r : ContMDiffAt (cobordismModel (p + 1)) 𝓘(ℝ, Fin (p + 1) → ℝ) ∞
        (fun u : CornerModel p => roll p u.1.1) y :=
      (((Cap.contDiffOn_roll p).contDiffAt
        ((isOpen_lt continuous_const (continuous_apply 0)).mem_nhds hy)).contMDiffAt).comp y v₁
    refine contMDiffAt_halfSpace ?_
    exact (frontEquiv p).contDiff.contMDiff.contMDiffAt.comp y (r.prodMk_space v₂)
  refine isLocalDiffeomorphAt_of_germ (g := (standardCorner p).symm)
    (Eventually.of_forall fs) ?_ (Eventually.of_forall fun w => ?_) ?_
  · have m : standardCorner p v ∈ (standardCorner p).target :=
      (standardCorner p).map_source (mem_univ v)
    filter_upwards [(standardCorner p).open_target.mem_nhds m] with y hy
    exact gs y hy
  · exact (standardCorner p).left_inv (mem_univ w)
  · have m : standardCorner p v ∈ (standardCorner p).target :=
      (standardCorner p).map_source (mem_univ v)
    filter_upwards [(standardCorner p).open_target.mem_nhds m] with y hy
    exact (standardCorner p).right_inv hy

def cornerRoot (σ r : ℝ) : ℂ := Complex.exp (Real.pi / 4 * I) * ((r : ℂ) - σ * I) ^ (1 / 2 : ℂ)

theorem cornerRoot_sq (σ r : ℝ) : cornerRoot σ r ^ 2 = σ + r * I := by
  rw [cornerRoot, mul_pow, exp_quarter_sq, sqrtCpow_sq]
  linear_combination (-(σ : ℂ)) * I_sq

theorem cornerRoot_re_sq_sub (σ r : ℝ) :
    (cornerRoot σ r).re ^ 2 - (cornerRoot σ r).im ^ 2 = σ ∧
      2 * (cornerRoot σ r).re * (cornerRoot σ r).im = r := by
  have h := cornerRoot_sq σ r
  constructor
  · have h₁ := congrArg Complex.re h
    simp [sq] at h₁ ⊢
    linear_combination h₁
  · have h₂ := congrArg Complex.im h
    simp [sq] at h₂ ⊢
    linear_combination h₂

theorem cornerRoot_nonneg (σ : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ (cornerRoot σ r).re ∧ 0 ≤ (cornerRoot σ r).im := by
  rcases eq_or_ne (σ ^ 2 + r ^ 2) 0 with h | h
  · have hσ : σ = 0 := by nlinarith [sq_nonneg σ, sq_nonneg r]
    have hr0 : r = 0 := by nlinarith [sq_nonneg σ, sq_nonneg r]
    have e : cornerRoot σ r = 0 := by
      have e2 := cornerRoot_sq σ r
      rw [hσ, hr0] at e2 ⊢
      simpa using e2
    simp [e]
  have t : 0 < Real.sqrt (Real.sqrt (σ ^ 2 + r ^ 2)) :=
    Real.sqrt_pos.2 (Real.sqrt_pos.2 (lt_of_le_of_ne (by positivity) h.symm))
  have e : halfRoot σ r = (Real.sqrt (Real.sqrt (σ ^ 2 + r ^ 2)) : ℂ) * cornerRoot σ r := by
    rw [halfRoot, cornerRoot]
    ring
  have h' := halfRoot_re_nonneg_and_im (σ := σ) hr
  rw [e, Complex.re_ofReal_mul, Complex.im_ofReal_mul] at h'
  exact ⟨nonneg_of_mul_nonneg_right h'.1 t, nonneg_of_mul_nonneg_right h'.2 t⟩

theorem cornerRoot_of_sq {x y σ r : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hr : 0 ≤ r)
    (hσ : x ^ 2 - y ^ 2 = σ) (h : 2 * x * y = r) : cornerRoot σ r = x + y * I := by
  have e : (x + y * I) ^ 2 = cornerRoot σ r ^ 2 := by
    rw [cornerRoot_sq, ← hσ, ← h]
    push_cast
    linear_combination (y : ℂ) ^ 2 * I_sq
  obtain ⟨a, b⟩ := cornerRoot_nonneg σ hr
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 e with e | e
  · exact e.symm
  have h₁ := congrArg Complex.re e
  have h₂ := congrArg Complex.im e
  simp at h₁ h₂
  have x0 : x = 0 := by linarith
  have y0 : y = 0 := by linarith
  have c0 : cornerRoot σ r = 0 := by
    refine Complex.ext ?_ ?_
    · change (cornerRoot σ r).re = 0
      linarith
    · change (cornerRoot σ r).im = 0
      linarith
  rw [c0, x0, y0]
  simp

theorem continuousOn_cornerRoot :
    ContinuousOn (fun q : ℝ × ℝ => cornerRoot q.1 q.2) {q | 0 ≤ q.2} := by
  intro q hq
  refine (continuousAt_const.mul ?_).continuousWithinAt
  have h : ContinuousAt (fun z : ℂ => z ^ (1 / 2 : ℂ)) ((q.2 : ℂ) - q.1 * I) := by
    rcases eq_or_ne ((q.2 : ℂ) - q.1 * I) 0 with h0 | h0
    · rw [h0]
      exact continuousAt_cpow_const_of_re_pos (Or.inl le_rfl) (by norm_num)
    · refine continuousAt_cpow_const_of_re_pos (Or.inl ?_) (by norm_num)
      simpa using hq
  exact h.comp (f := fun q : ℝ × ℝ => (q.2 : ℂ) - q.1 * I) (by fun_prop)

theorem contDiffAt_cornerRoot {q : ℝ × ℝ} (hq : 0 < q.2 ∨ q.1 ≠ 0) :
    ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => cornerRoot q.1 q.2) q := by
  have m : (q.2 : ℂ) - q.1 * I ∈ Complex.slitPlane := by
    rcases hq with h | h
    · exact Or.inl (by simpa using h)
    · exact Or.inr (by simpa using h)
  have h : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => ((q.2 : ℂ) - q.1 * I) ^ (1 / 2 : ℂ)) q := by
    have b : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => (q.2 : ℂ) - q.1 * I) q :=
      (Complex.ofRealCLM.contDiff.comp contDiff_snd).contDiffAt.sub
        ((Complex.ofRealCLM.contDiff.comp contDiff_fst).mul contDiff_const).contDiffAt
    have c : ContDiffAt ℝ ∞ (fun z : ℂ => z ^ (1 / 2 : ℂ)) ((q.2 : ℂ) - q.1 * I) :=
      ((analyticAt_id.cpow analyticAt_const m).contDiffAt).restrict_scalars ℝ
    exact c.comp q b
  exact contDiffAt_const.mul h

def shrinkProfile (s : ℝ) : ℝ :=
  (1 - Real.smoothTransition (16 * s - 2)) * (1 / 32 + s ^ 2) +
    Real.smoothTransition (16 * s - 2) * s

def sideProfile (t : ℝ) : ℝ :=
  (1 - Real.smoothTransition (4 * t - 3 / 2)) * (-(1 / 32) + t ^ 2 / 32) +
    Real.smoothTransition (4 * t - 3 / 2) * (1 / 32 - (1 - t) ^ 2 / 32)

theorem shrinkProfile_of_le {s : ℝ} (h : s ≤ 1 / 8) : shrinkProfile s = 1 / 32 + s ^ 2 := by
  rw [shrinkProfile, Real.smoothTransition.zero_of_nonpos (by linarith), sub_zero, one_mul,
    zero_mul, add_zero]

theorem shrinkProfile_of_ge {s : ℝ} (h : 3 / 16 ≤ s) : shrinkProfile s = s := by
  rw [shrinkProfile, Real.smoothTransition.one_of_one_le (by linarith), sub_self, zero_mul,
    one_mul, zero_add]

theorem contDiff_shrinkProfile : ContDiff ℝ ∞ shrinkProfile := by
  have h : ContDiff ℝ ∞ fun s : ℝ => Real.smoothTransition (16 * s - 2) :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  exact ((contDiff_const.sub h).mul (contDiff_const.add (contDiff_id.pow 2))).add
    (h.mul contDiff_id)

theorem deriv_shrinkProfile_pos {s : ℝ} (hs : 0 < s) : 0 < deriv shrinkProfile s := by
  set η : ℝ → ℝ := fun s => Real.smoothTransition (16 * s - 2) with hη
  have ηd : Differentiable ℝ η := (Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul contDiff_id).sub contDiff_const)).differentiable (n := 1) one_ne_zero
  have ηm : Monotone η := fun a b h => Real.smoothTransition.monotone (by linarith)
  have d : HasDerivAt shrinkProfile
      (-deriv η s * (1 / 32 + s ^ 2) + (1 - η s) * (2 * s) + (deriv η s * s + η s * 1)) s := by
    have h₁ := ((ηd s).hasDerivAt.const_sub 1).mul
      (((hasDerivAt_pow 2 s).const_add (1 / 32)))
    have h₂ := (ηd s).hasDerivAt.mul (hasDerivAt_id s)
    have h := h₁.add h₂
    refine h.congr_deriv ?_
    simp
  rw [d.deriv]
  have η0 : 0 ≤ η s := Real.smoothTransition.nonneg _
  have η1 : η s ≤ 1 := Real.smoothTransition.le_one _
  have main : 0 < (1 - η s) * (2 * s) + η s := by
    rcases eq_or_lt_of_le η1 with h | h
    · rw [h]
      norm_num
    · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.2 h) (by linarith)) η0
  have cross : 0 ≤ deriv η s * (s - 1 / 32 - s ^ 2) := by
    by_cases h : s ∈ Icc (1 / 8 : ℝ) (3 / 16)
    · refine mul_nonneg ηm.deriv_nonneg ?_
      nlinarith [h.1, h.2]
    have z : deriv η s = 0 := by
      rcases not_and_or.1 h with h | h
      · have e : η =ᶠ[𝓝 s] fun _ => 0 := by
          filter_upwards [Iio_mem_nhds (not_le.1 h)] with t (ht : t < 1 / 8)
          exact Real.smoothTransition.zero_of_nonpos (by linarith)
        rw [e.deriv_eq, deriv_const]
      · have e : η =ᶠ[𝓝 s] fun _ => 1 := by
          filter_upwards [Ioi_mem_nhds (not_le.1 h)] with t (ht : 3 / 16 < t)
          exact Real.smoothTransition.one_of_one_le (by linarith)
        rw [e.deriv_eq, deriv_const]
    rw [z, zero_mul]
  nlinarith

theorem strictMonoOn_shrinkProfile : StrictMonoOn shrinkProfile (Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0) contDiff_shrinkProfile.continuous.continuousOn
    fun s hs => ?_
  rw [interior_Ici] at hs
  exact deriv_shrinkProfile_pos hs

theorem shrinkProfile_zero : shrinkProfile 0 = 1 / 32 := by
  rw [shrinkProfile_of_le (by norm_num)]
  norm_num

theorem le_shrinkProfile {s : ℝ} (hs : 0 ≤ s) : 1 / 32 ≤ shrinkProfile s :=
  shrinkProfile_zero ▸ strictMonoOn_shrinkProfile.monotoneOn self_mem_Ici hs hs

theorem shrinkProfile_lt {s c : ℝ} (hs : 0 ≤ s) (h : s < c) (hc : 3 / 16 ≤ c) :
    shrinkProfile s < c :=
  (strictMonoOn_shrinkProfile hs (hs.trans h.le) h).trans_eq (shrinkProfile_of_ge hc)

theorem contDiff_sideProfile : ContDiff ℝ ∞ sideProfile := by
  have h : ContDiff ℝ ∞ fun t : ℝ => Real.smoothTransition (4 * t - 3 / 2) :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  exact ((contDiff_const.sub h).mul (contDiff_const.add ((contDiff_id.pow 2).div_const 32))).add
    (h.mul (contDiff_const.sub (((contDiff_const.sub contDiff_id).pow 2).div_const 32)))

theorem sideProfile_of_le {t : ℝ} (h : t ≤ 3 / 8) : sideProfile t = -(1 / 32) + t ^ 2 / 32 := by
  rw [sideProfile, Real.smoothTransition.zero_of_nonpos (by linarith), sub_zero, one_mul,
    zero_mul, add_zero]

theorem sideProfile_of_ge {t : ℝ} (h : 5 / 8 ≤ t) :
    sideProfile t = 1 / 32 - (1 - t) ^ 2 / 32 := by
  rw [sideProfile, Real.smoothTransition.one_of_one_le (by linarith), sub_self, zero_mul,
    one_mul, zero_add]

theorem deriv_sideProfile_pos {t : ℝ} (h₀ : 0 < t) (h₁ : t < 1) : 0 < deriv sideProfile t := by
  set η : ℝ → ℝ := fun t => Real.smoothTransition (4 * t - 3 / 2) with hη
  have ηd : Differentiable ℝ η := (Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul contDiff_id).sub contDiff_const)).differentiable (n := 1) one_ne_zero
  have ηm : Monotone η := fun a b h => Real.smoothTransition.monotone (by linarith)
  have d : HasDerivAt sideProfile
      (-deriv η t * (-(1 / 32) + t ^ 2 / 32) + (1 - η t) * (t / 16) +
        (deriv η t * (1 / 32 - (1 - t) ^ 2 / 32) + η t * ((1 - t) / 16))) t := by
    have a : HasDerivAt (fun t : ℝ => -(1 / 32 : ℝ) + t ^ 2 / 32) (t / 16) t := by
      have h := ((hasDerivAt_pow 2 t).div_const 32).const_add (-(1 / 32 : ℝ))
      refine h.congr_deriv ?_
      norm_num
      ring
    have b : HasDerivAt (fun t : ℝ => (1 / 32 : ℝ) - (1 - t) ^ 2 / 32) ((1 - t) / 16) t := by
      have h := ((((hasDerivAt_id t).const_sub 1).pow 2).div_const 32).const_sub (1 / 32 : ℝ)
      refine h.congr_deriv ?_
      norm_num
      ring
    exact (((ηd t).hasDerivAt.const_sub 1).mul a).add ((ηd t).hasDerivAt.mul b)
  rw [d.deriv]
  have η0 : 0 ≤ η t := Real.smoothTransition.nonneg _
  have η1 : η t ≤ 1 := Real.smoothTransition.le_one _
  have main : 0 < (1 - η t) * (t / 16) + η t * ((1 - t) / 16) := by
    rcases eq_or_lt_of_le η1 with h | h
    · rw [h, sub_self, zero_mul, zero_add, one_mul]
      linarith
    · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.2 h) (by linarith))
        (mul_nonneg η0 (by linarith))
  have cross : 0 ≤ deriv η t * ((1 / 32 - (1 - t) ^ 2 / 32) - (-(1 / 32) + t ^ 2 / 32)) :=
    mul_nonneg ηm.deriv_nonneg (by nlinarith)
  nlinarith

theorem strictMonoOn_sideProfile : StrictMonoOn sideProfile (Icc 0 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 1) contDiff_sideProfile.continuous.continuousOn
    fun t ht => ?_
  rw [interior_Icc] at ht
  exact deriv_sideProfile_pos ht.1 ht.2

theorem sideProfile_zero : sideProfile 0 = -(1 / 32) := by
  rw [sideProfile_of_le (by norm_num)]
  norm_num

theorem sideProfile_one : sideProfile 1 = 1 / 32 := by
  rw [sideProfile_of_ge (by norm_num)]
  norm_num

theorem sideProfile_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    sideProfile t ∈ Icc (-(1 / 32) : ℝ) (1 / 32) := by
  have z : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have o : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  exact ⟨sideProfile_zero ▸ strictMonoOn_sideProfile.monotoneOn z ht ht.1,
    sideProfile_one ▸ strictMonoOn_sideProfile.monotoneOn ht o ht.2⟩

structure CornerData (p : ℕ) where
  B : CompactManifold.{0} (closedModel p)
  B₁ : CompactManifold.{0} (closedModel (p + 1))
  Q : CompactManifold.{0} (manifoldModel (p + 2))
  β : BoundaryParametrization B₁ Q
  V : CompactManifold.{0} (manifoldModel (p + 1))
  V' : CompactManifold.{0} (manifoldModel (p + 1))
  κ : B × EuclideanHalfSpace 1 → V
  κ' : B × EuclideanHalfSpace 1 → V'
  κ_local : ∀ x : B × EuclideanHalfSpace 1, x.2.1 0 < 1 / 2 →
    IsLocalDiffeomorphAt ((closedModel p).prod (𝓡∂ 1)) (manifoldModel (p + 1)) ∞ κ x
  κ'_local : ∀ x : B × EuclideanHalfSpace 1, x.2.1 0 < 1 / 2 →
    IsLocalDiffeomorphAt ((closedModel p).prod (𝓡∂ 1)) (manifoldModel (p + 1)) ∞ κ' x
  κ_inj : InjOn κ {x | x.2.1 0 < 1 / 2}
  κ'_inj : InjOn κ' {x | x.2.1 0 < 1 / 2}
  κ_boundary : range (fun b => κ (b, HomotopySphere.halfLine 0 le_rfl)) = (manifoldModel (p + 1)).boundary V
  κ'_boundary : range (fun b => κ' (b, HomotopySphere.halfLine 0 le_rfl)) = (manifoldModel (p + 1)).boundary V'
  κ_embedding : Manifold.IsSmoothEmbedding (closedModel p) (manifoldModel (p + 1)) ∞
    (fun b => κ (b, HomotopySphere.halfLine 0 le_rfl))
  κ'_embedding : Manifold.IsSmoothEmbedding (closedModel p) (manifoldModel (p + 1)) ∞
    (fun b => κ' (b, HomotopySphere.halfLine 0 le_rfl))
  Φ : B × ℝ → B₁
  Φ_local : ∀ x : B × ℝ, |x.2| < 1 / 2 →
    IsLocalDiffeomorphAt ((closedModel p).prod 𝓘(ℝ, ℝ)) (closedModel (p + 1)) ∞ Φ x
  Φ_inj : InjOn Φ {x | |x.2| < 1 / 2}
  jl : V → B₁
  ju : V' → B₁
  jl_continuous : Continuous jl
  ju_continuous : Continuous ju
  jl_inj : Injective jl
  ju_inj : Injective ju
  jl_local : ∀ v ∉ (manifoldModel (p + 1)).boundary V,
    IsLocalDiffeomorphAt (manifoldModel (p + 1)) (closedModel (p + 1)) ∞ jl v
  ju_local : ∀ v ∉ (manifoldModel (p + 1)).boundary V',
    IsLocalDiffeomorphAt (manifoldModel (p + 1)) (closedModel (p + 1)) ∞ ju v
  jl_κ : ∀ b h, h.1 0 < 1 / 4 → jl (κ (b, h)) = Φ (b, -(h.1 0))
  ju_κ : ∀ b h, h.1 0 < 1 / 4 → ju (κ' (b, h)) = Φ (b, h.1 0)
  cover : ∀ z, z ∈ range jl ∨ z ∈ range ju
  meet : ∀ v v', jl v = ju v' →
    ∃ b, v = κ (b, HomotopySphere.halfLine 0 le_rfl) ∧ v' = κ' (b, HomotopySphere.halfLine 0 le_rfl)

def halfValue (h : EuclideanHalfSpace 1) : ℝ := h.1 0

theorem halfValue_nonneg (h : EuclideanHalfSpace 1) : 0 ≤ halfValue h := h.2

theorem halfValue_halfLine (t : ℝ) (ht : 0 ≤ t) : halfValue (HomotopySphere.halfLine t ht) = t :=
  rfl

theorem halfLine_halfValue (h : EuclideanHalfSpace 1) :
    HomotopySphere.halfLine (halfValue h) h.2 = h := HomotopySphere.halfLine_coordinate h

theorem continuous_halfValue : Continuous halfValue :=
  (PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val

theorem contMDiff_halfValue : ContMDiff (𝓡∂ 1) 𝓘(ℝ, ℝ) ∞ halfValue :=
  (contDiff_piLp_apply (𝕜 := ℝ) (p := 2) (i := (0 : Fin 1))).contMDiff.comp (𝓡∂ 1).contMDiff

theorem contMDiffAt_halfLine_comp {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    {g : M → ℝ} {x : M} (hg : ∀ y, 0 ≤ g y) (h : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ g x) :
    ContMDiffAt I (𝓡∂ 1) ∞ (fun y => HomotopySphere.halfLine (g y) (hg y)) x :=
  contMDiffAt_halfLine' h

def tailCLM (p : ℕ) : (Fin (p + 1) → ℝ) →L[ℝ] (Fin p → ℝ) :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj i.succ

def halfPointCons {p : ℕ} (x : ℝ) (hx : 0 ≤ x) (v : Fin p → ℝ) : ManifoldHalfSpace (p + 1) :=
  ⟨Fin.cons x v, fun i hi => by
    obtain rfl : i = 0 := Fin.ext hi
    exact hx⟩

theorem tail_halfPointCons {p : ℕ} (x : ℝ) (hx : 0 ≤ x) (v : Fin p → ℝ) :
    Fin.tail (halfPointCons x hx v).1 = v := Fin.tail_cons (α := fun _ => ℝ) x v

theorem halfSpace_nonneg {p : ℕ} (w : ManifoldHalfSpace (p + 1)) : 0 ≤ w.1 0 := w.2 0 rfl

theorem contMDiffAt_halfPointCons {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    {p : ℕ} {a : M → ℝ} {b : M → Fin p → ℝ} {x : M} (ha : ∀ y, 0 ≤ a y)
    (h₁ : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ a x) (h₂ : ContMDiffAt I 𝓘(ℝ, Fin p → ℝ) ∞ b x) :
    ContMDiffAt I (manifoldModel (p + 1)) ∞ (fun y => halfPointCons (a y) (ha y) (b y)) x := by
  refine contMDiffAt_halfSpace ?_
  have c : ContDiff ℝ ∞ fun q : ℝ × (Fin p → ℝ) => (Fin.cons q.1 q.2 : Fin (p + 1) → ℝ) := by
    refine contDiff_pi.2 fun i => ?_
    refine Fin.cases ?_ (fun j => ?_) i
    · exact contDiff_fst
    · exact (contDiff_pi.1 contDiff_id j).comp contDiff_snd
  exact c.contMDiff.contMDiffAt.comp x (h₁.prodMk_space h₂)

def cornerPt {p : ℕ} (a : ManifoldHalfSpace (p + 1)) (b : EuclideanHalfSpace 1) : CornerModel p :=
  (a, b)

theorem contMDiffAt_cornerMk {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    {p : ℕ} {a : M → ManifoldHalfSpace (p + 1)} {b : M → EuclideanHalfSpace 1} {x : M}
    (h₁ : ContMDiffAt I (manifoldModel (p + 1)) ∞ a x) (h₂ : ContMDiffAt I (𝓡∂ 1) ∞ b x) :
    ContMDiffAt I (cobordismModel (p + 1)) ∞ (fun y => cornerPt (a y) (b y)) x := by
  have h := h₁.prodMk h₂
  rw [chartedSpaceSelf_prod] at h
  exact h

theorem contMDiffAt_cornerTail {p : ℕ} (y : CornerModel p) :
    ContMDiffAt (cobordismModel (p + 1)) 𝓘(ℝ, Fin p → ℝ) ∞
      (fun u : CornerModel p => Fin.tail u.1.1) y :=
  (tailCLM p).contMDiff.contMDiffAt.comp y (contMDiffAt_cornerCoords y)

theorem contMDiffAt_cornerFirst {p : ℕ} (y : CornerModel p) :
    ContMDiffAt (cobordismModel (p + 1)) 𝓘(ℝ, ℝ) ∞ (fun u : CornerModel p => u.1.1 0) y :=
  (contDiff_pi.1 contDiff_id (0 : Fin (p + 1))).contMDiff.contMDiffAt.comp y (contMDiffAt_cornerCoords y)

theorem isCorner_cornerModel {p : ℕ} (g : CornerModel p) (h₁ : g.1.1 0 = 0)
    (h₂ : halfValue g.2 = 0) : IsCorner (n := p + 1) g := by
  refine ⟨?_, ?_⟩
  · change (manifoldModel (p + 1)) g.1 ∈ frontier (range (manifoldModel (p + 1)))
    rw [Normal.frontier_range_manifoldModel_succ]
    exact h₁
  · change (𝓡∂ 1) g.2 ∈ frontier (range (𝓡∂ 1))
    rw [frontier_range_modelWithCornersEuclideanHalfSpace]
    exact h₂.symm

theorem contMDiffAt_intoOpens {E H E' H' M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    {I : ModelWithCorners ℝ E H} {K : ModelWithCorners ℝ E' H'} [TopologicalSpace M]
    [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace H' N] (U : Opens M) {f : N → U} {x : N}
    (h : ContMDiffAt K I ∞ (fun y => (f y : M)) x) : ContMDiffAt K I ∞ f x := by
  have hv := isLocalDiffeomorphAt_opensVal (I := I) U (f x)
  refine (hv.contMDiffAt_localInverse.comp x h).congr_of_eventuallyEq ?_
  have hc : ContinuousAt f x := IsInducing.subtypeVal.continuousAt_iff.2 h.continuousAt
  filter_upwards [hc.eventually hv.localInverse_eventuallyEq_left] with y hy
  exact hy.symm

theorem isLocalDiffeomorphAt_halfInterval {t : unitInterval} (ht : (t : ℝ) < 1) :
    IsLocalDiffeomorphAt (𝓡∂ 1) (𝓡∂ 1) ∞
      (fun h => projIcc (0 : ℝ) 1 zero_le_one (halfValue h))
      (HomotopySphere.halfLine t t.2.1) := by
  have pt : projIcc (0 : ℝ) 1 zero_le_one (t : ℝ) = t := projIcc_val zero_le_one t
  have o : IsOpen {h : EuclideanHalfSpace 1 | halfValue h < 1} :=
    isOpen_lt continuous_halfValue continuous_const
  refine isLocalDiffeomorphAt_of_germ
    (g := fun s : unitInterval => HomotopySphere.halfLine (s : ℝ) s.2.1) ?_ ?_ ?_ ?_
  · filter_upwards [o.mem_nhds (show halfValue (HomotopySphere.halfLine t t.2.1) < 1 from ht)]
      with h hh
    have c : ContMDiffOn (𝓡∂ 1) (𝓡∂ 1) ∞
        (fun h => projIcc (0 : ℝ) 1 zero_le_one (halfValue h)) {h | halfValue h < 1} :=
      contMDiffOn_projIcc.comp contMDiff_halfValue.contMDiffOn fun h hh =>
        ⟨halfValue_nonneg h, le_of_lt hh⟩
    exact c.contMDiffAt (o.mem_nhds hh)
  · exact Eventually.of_forall fun s =>
      contMDiffAt_halfLine_comp (fun s : unitInterval => s.2.1)
        contMDiff_subtypeVal_Icc.contMDiffAt
  · filter_upwards [o.mem_nhds (show halfValue (HomotopySphere.halfLine t t.2.1) < 1 from ht)]
      with h hh
    have e : (projIcc (0 : ℝ) 1 zero_le_one (halfValue h) : ℝ) = halfValue h :=
      congrArg Subtype.val (projIcc_of_mem zero_le_one ⟨halfValue_nonneg h, hh.le⟩)
    refine Eq.trans ?_ (halfLine_halfValue h)
    congr 1
  · exact Eventually.of_forall fun s => projIcc_val zero_le_one s

end Novikov.WallSurgery.Tori
