module

public import Novikov.SmoothStructure.Product.Calculus
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Inv

@[expose] public section

noncomputable section

open Set Function Topology TopologicalSpace Filter
open scoped Manifold ContDiff

namespace Novikov.DiffStructure

variable {E H E' H' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
  {M N P : Type*} [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace P]

theorem smoothOn_iff_restrict (σ : DiffStructure I M) (τ : DiffStructure J N) (f : M → N)
    (U : Opens M) : σ.SmoothOn τ f U ↔ (σ.restrict U).Smooth τ (f ∘ Subtype.val) := by
  have hv : IsOpenEmbedding (Subtype.val : U → M) := U.isOpen.isOpenEmbedding_subtypeVal
  have sv : (σ.restrict U).Smooth σ Subtype.val := σ.smooth_comap hv
  constructor
  · intro h
    exact Smooth.compOn h U.isOpen sv fun x => x.2
  · intro h
    cases isEmpty_or_nonempty U with
    | inl e =>
      let _ := σ.chartedSpace
      let _ := τ.chartedSpace
      intro x hx
      exact (e.false ⟨x, hx⟩).elim
    | inr ne =>
      have : Nonempty M := ne.map Subtype.val
      have si : σ.SmoothOn (σ.restrict U) (invFun (Subtype.val : U → M))
          (range (Subtype.val : U → M)) := σ.smoothOn_invFun_comap hv
      have hr : range (Subtype.val : U → M) = U := Subtype.range_coe
      rw [hr] at si
      let _ := σ.chartedSpace
      let _ := τ.chartedSpace
      let _ := (σ.restrict U).chartedSpace
      have si' : ContMDiffOn I I ∞ (invFun (Subtype.val : U → M)) U := si
      have h' : ContMDiff I J ∞ (f ∘ (Subtype.val : U → M)) := h
      have c : ContMDiffOn I J ∞ ((f ∘ Subtype.val) ∘ invFun (Subtype.val : U → M)) U :=
        h'.comp_contMDiffOn si'
      refine c.congr fun x hx => ?_
      have : Subtype.val (invFun (Subtype.val : U → M) x) = x :=
        invFun_eq (f := (Subtype.val : U → M)) ⟨⟨x, hx⟩, rfl⟩
      rw [comp_apply, comp_apply, this]

theorem comap_eq_of_eq_restrict {σ τ : DiffStructure I M} {S : Opens M}
    (h : σ.restrict S = τ.restrict S) {f : N → M} (hf : IsOpenEmbedding f)
    (hm : ∀ x, f x ∈ S) : σ.comap f hf = τ.comap f hf := by
  set k : N → S := fun x => ⟨f x, hm x⟩ with hk
  have ko : IsOpenEmbedding k :=
    IsOpenEmbedding.of_comp k S.isOpen.isOpenEmbedding_subtypeVal hf
  have := congrArg (fun ρ : DiffStructure I S => ρ.comap k ko) h
  simp only [DiffStructure.restrict, comap_comp] at this
  exact this

theorem exists_chart_of_restrict_eq {σ τ : DiffStructure I M} {S : Opens M}
    (h : σ.restrict S = τ.restrict S) {c : OpenPartialHomeomorph M H} (hc : c ∈ σ.atlas)
    {z : M} (hz : z ∈ c.source) (hS : z ∈ S) :
    ∃ d ∈ τ.atlas, z ∈ d.source ∧ d z = c z := by
  have hv : IsOpenEmbedding (Subtype.val : S → M) := S.isOpen.isOpenEmbedding_subtypeVal
  have : Nonempty S := ⟨⟨z, hS⟩⟩
  set g := hv.toOpenPartialHomeomorph (Subtype.val : S → M) with hg
  have m : g.trans c ∈ (τ.restrict S).atlas := h ▸ σ.mem_atlas_comap hv hc
  rw [DiffStructure.restrict, mem_atlas_comap_iff, ← hg] at m
  have gz : g.symm z = ⟨z, hS⟩ := g.left_inv (x := ⟨z, hS⟩) (by simp [hg])
  have gz' : g (g.symm z) = z := by rw [gz]; rfl
  refine ⟨g.symm.trans (g.trans c), m, ?_, ?_⟩
  · refine ⟨by simpa [hg] using hS, ?_⟩
    change g.symm z ∈ (g.trans c).source
    refine ⟨by simp [hg], ?_⟩
    change g (g.symm z) ∈ c.source
    rwa [gz']
  · change c (g (g.symm z)) = c z
    rw [gz']

theorem IsSliceOf.of_restrict_eq {σ : DiffStructure I M} {Θ Θ' : DiffStructure (I.prod J) (M × P)}
    {p : P} (h : σ.IsSliceOf Θ p) {O : Opens (M × P)} (e : Θ.restrict O = Θ'.restrict O)
    (hO : ∀ x, (x, p) ∈ O) : σ.IsSliceOf Θ' p := by
  have hv : IsOpenEmbedding (Subtype.val : O → M × P) := O.isOpen.isOpenEmbedding_subtypeVal
  set g' : M → O := fun x => ⟨(x, p), hO x⟩ with hg'
  have h1 := isSmoothImmersion_comap σ Θ (f := id) (F := Subtype.val) IsOpenEmbedding.id hv
    (g := fun x => (x, p)) (g' := g') rfl h
  have e' : Θ.comap Subtype.val hv = Θ'.comap Subtype.val hv := e
  rw [e'] at h1
  have loc := isSmoothImmersionAt_of_comap σ Θ' (f := id) (F := Subtype.val) IsOpenEmbedding.id
    hv (g := fun x => (x, p)) (g' := g') rfl h1
  exact ⟨fun x => (loc x).1, fun x => (loc x).2⟩

theorem prod_right_cancel {σ σ' : DiffStructure I M} {τ : DiffStructure J N} [Nonempty N]
    (h : σ.prod τ = σ'.prod τ) : σ = σ' := by
  obtain ⟨p⟩ := ‹Nonempty N›
  have key : ∀ α β : DiffStructure I M, α.prod τ = β.prod τ → α.Smooth β id := by
    intro α β h
    have c : α.Smooth τ fun _ => p := by
      let _ := α.chartedSpace
      let _ := τ.chartedSpace
      exact contMDiff_const
    have i : α.Smooth α id := by
      let _ := α.chartedSpace
      exact contMDiff_id
    have m := i.prodMk c
    rw [h] at m
    exact (smooth_fst β τ).comp m
  exact eq_of_smooth_id (key σ σ' h) (key σ' σ h.symm)

end Novikov.DiffStructure

namespace Novikov.Windowblind

open DiffStructure

def phase (t : ℝ) : ℝ :=
  Real.smoothTransition (8 * t - 1) * Real.smoothTransition (7 - 8 * t)

theorem contDiff_phase : ContDiff ℝ ∞ phase :=
  (Real.smoothTransition.contDiff.comp (by fun_prop)).mul
    (Real.smoothTransition.contDiff.comp (by fun_prop))

theorem phase_nonneg (t : ℝ) : 0 ≤ phase t :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

theorem phase_le_one (t : ℝ) : phase t ≤ 1 :=
  (mul_le_mul (Real.smoothTransition.le_one _) (Real.smoothTransition.le_one _)
    (Real.smoothTransition.nonneg _) zero_le_one).trans (mul_one 1).le

theorem phase_eq_zero {t : ℝ} (h : t ≤ 1 / 8 ∨ 7 / 8 ≤ t) : phase t = 0 := by
  rcases h with h | h
  · rw [phase, Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]
  · rw [phase, Real.smoothTransition.zero_of_nonpos (x := 7 - 8 * t) (by linarith), mul_zero]

theorem phase_eq_one {t : ℝ} (h1 : 1 / 4 ≤ t) (h2 : t ≤ 3 / 4) : phase t = 1 := by
  rw [phase, Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.one_of_one_le (by linarith), mul_one]

def squeeze (a b r : ℝ) : ℝ :=
  (a + b) / 2 + (b - a) / 2 * (r / Real.sqrt (1 + r ^ 2))

theorem squeeze_mem {a b : ℝ} (hab : a < b) (r : ℝ) : squeeze a b r ∈ Ioo a b := by
  have s0 : 0 < Real.sqrt (1 + r ^ 2) := Real.sqrt_pos.2 (by positivity)
  have h : |r / Real.sqrt (1 + r ^ 2)| < 1 := by
    rw [abs_div, abs_of_pos s0, div_lt_one s0, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
  obtain ⟨h1, h2⟩ := abs_lt.1 h
  have d : 0 < (b - a) / 2 := by linarith
  have l := mul_lt_mul_of_pos_left h1 d
  have u := mul_lt_mul_of_pos_left h2 d
  constructor <;> unfold squeeze <;> linarith

theorem contDiff_squeeze (a b : ℝ) : ContDiff ℝ ∞ (squeeze a b) := by
  have h : ContDiff ℝ ∞ fun r : ℝ => Real.sqrt (1 + r ^ 2) :=
    ContDiff.sqrt (by fun_prop) fun r => (by positivity : (0 : ℝ) < 1 + r ^ 2).ne'
  exact contDiff_const.add (contDiff_const.mul
    (contDiff_id.div h fun r => (Real.sqrt_pos.2 (by positivity)).ne'))

theorem deriv_squeeze_pos {a b : ℝ} (hab : a < b) (r : ℝ) :
    ∃ d, 0 < d ∧ HasDerivAt (squeeze a b) d r := by
  have p : (0 : ℝ) < 1 + r ^ 2 := by positivity
  have s0 : 0 < Real.sqrt (1 + r ^ 2) := Real.sqrt_pos.2 p
  have h1 : HasDerivAt (fun r : ℝ => 1 + r ^ 2) (2 * r) r := by
    simpa using (hasDerivAt_pow 2 r).const_add 1
  have h2 := h1.sqrt p.ne'
  have h0 : HasDerivAt (fun r : ℝ => r) 1 r := hasDerivAt_id r
  have h3 := HasDerivAt.div h0 h2 s0.ne'
  have h4 := (h3.const_mul ((b - a) / 2)).const_add ((a + b) / 2)
  refine ⟨_, ?_, h4⟩
  have sq : Real.sqrt (1 + r ^ 2) ^ 2 = 1 + r ^ 2 := Real.sq_sqrt p.le
  have e : 1 * Real.sqrt (1 + r ^ 2) - r * (2 * r / (2 * Real.sqrt (1 + r ^ 2)))
      = 1 / Real.sqrt (1 + r ^ 2) := by
    field_simp
    rw [sq]
    ring
  rw [e]
  exact mul_pos (by linarith) (div_pos (div_pos one_pos s0) (pow_pos s0 2))

def wind (a b : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  ((1 - phase p.2) * p.1 + phase p.2 * squeeze a b p.1, p.2)

theorem contDiff_wind (a b : ℝ) : ContDiff ℝ ∞ (wind a b) := by
  have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ => phase p.2 := contDiff_phase.comp contDiff_snd
  have h2 : ContDiff ℝ ∞ fun p : ℝ × ℝ => squeeze a b p.1 :=
    (contDiff_squeeze a b).comp contDiff_fst
  exact (((contDiff_const.sub h1).mul contDiff_fst).add (h1.mul h2)).prodMk contDiff_snd

theorem deriv_wind_pos {a b : ℝ} (hab : a < b) (t r : ℝ) :
    ∃ d, 0 < d ∧ HasDerivAt (fun r => (wind a b (r, t)).1) d r := by
  obtain ⟨d, d0, hd⟩ := deriv_squeeze_pos hab r
  have h := ((hasDerivAt_id r).const_mul (1 - phase t)).add (hd.const_mul (phase t))
  refine ⟨_, ?_, h⟩
  have l0 := phase_nonneg t
  have l1 := phase_le_one t
  rcases eq_or_lt_of_le l0 with h | h
  · rw [← h]
    norm_num
  · have := mul_pos h d0
    nlinarith

theorem injective_wind {a b : ℝ} (hab : a < b) : Injective (wind a b) := by
  rintro ⟨r, t⟩ ⟨r', t'⟩ h
  obtain rfl : t = t' := congrArg Prod.snd h
  have m : StrictMono fun r => (wind a b (r, t)).1 := by
    choose d d0 hd using deriv_wind_pos hab t
    exact strictMono_of_hasDerivAt_pos hd d0
  rw [m.injective (congrArg Prod.fst h)]

theorem isOpenMap_wind {a b : ℝ} (hab : a < b) : IsOpenMap (wind a b) := fun _ hO =>
  OAI.GeometricTopology.InvarianceOfDomain.open_eqdim rfl (contDiff_wind a b).continuous.continuousOn
    (injective_wind hab).injOn hO

def windChart {a b : ℝ} (hab : a < b) : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ) :=
  OpenPartialHomeomorph.ofContinuousOpen
    ((injective_wind hab).injOn.toPartialEquiv (wind a b) univ)
    (contDiff_wind a b).continuous.continuousOn (isOpenMap_wind hab) isOpen_univ

theorem contDiffOn_windChart_symm {a b : ℝ} (hab : a < b) :
    ContDiffOn ℝ ∞ (windChart hab).symm (range (wind a b)) := by
  rintro _ ⟨p, rfl⟩
  refine ContDiffAt.contDiffWithinAt ?_
  have back : (windChart hab).symm (wind a b p) = p := (windChart hab).left_inv (mem_univ p)
  have tgt : wind a b p ∈ (windChart hab).target := (windChart hab).map_source (mem_univ p)
  have hd : HasFDerivAt (wind a b) (fderiv ℝ (wind a b) p) p :=
    ((contDiff_wind a b).contDiffAt.differentiableAt (n := ∞) (by simp)).hasFDerivAt
  set L := fderiv ℝ (wind a b) p with hL
  have snd : ∀ v, (L v).2 = v.2 := by
    intro v
    have h1 := (hasFDerivAt_snd (𝕜 := ℝ) (p := wind a b p)).comp p hd
    have h2 : (Prod.snd ∘ wind a b : ℝ × ℝ → ℝ) = Prod.snd := rfl
    rw [h2] at h1
    exact DFunLike.congr_fun (h1.unique hasFDerivAt_snd) v
  have inj : Injective L := by
    refine (injective_iff_map_eq_zero L).2 fun v hv => ?_
    have v2 : v.2 = 0 := by rw [← snd v, hv]; rfl
    obtain ⟨d, d0, hdd⟩ := deriv_wind_pos hab p.2 p.1
    have line : HasDerivAt (fun r : ℝ => (r, p.2)) ((1 : ℝ), (0 : ℝ)) p.1 :=
      (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
    have c := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt p.1
      (hd.comp_hasDerivAt p.1 line)
    have e : d = (L (1, 0)).1 := hdd.unique c
    have vs : v = v.1 • ((1 : ℝ), (0 : ℝ)) := Prod.ext (by simp) (by simp [v2])
    have h0 : (L v).1 = 0 := by rw [hv]; rfl
    rw [vs, map_smul, Prod.smul_fst, ← e, smul_eq_mul] at h0
    have v1 : v.1 = 0 := (mul_eq_zero.1 h0).resolve_right d0.ne'
    exact Prod.ext v1 v2
  let e : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
    (LinearEquiv.ofInjectiveEndo L.toLinearMap inj).toContinuousLinearEquiv
  have ee : (e : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) = L := by
    ext <;> rfl
  refine (windChart hab).contDiffAt_symm (f₀' := e) tgt ?_ ?_
  · rw [back, ee]
    exact hd
  · rw [back]
    exact (contDiff_wind a b).contDiffAt

def lineStructure : DiffStructure 𝓘(ℝ, ℝ) ℝ :=
  ofChartedSpace _ _

def slat (a b : ℝ) (q : ℝ × unitInterval) : ℝ × unitInterval :=
  ((wind a b (q.1, (q.2 : ℝ))).1, q.2)

def slatInv {a b : ℝ} (hab : a < b) (q : ℝ × unitInterval) : ℝ × unitInterval :=
  (((windChart hab).symm (q.1, (q.2 : ℝ))).1, q.2)

theorem slatInv_slat {a b : ℝ} (hab : a < b) : LeftInverse (slatInv hab) (slat a b) := by
  intro q
  have h : (windChart hab).symm (wind a b (q.1, (q.2 : ℝ))) = (q.1, (q.2 : ℝ)) :=
    (windChart hab).left_inv (mem_univ _)
  change (((windChart hab).symm (wind a b (q.1, (q.2 : ℝ)))).1, q.2) = q
  rw [h]

theorem isOpenEmbedding_slat {a b : ℝ} (hab : a < b) : IsOpenEmbedding (slat a b) := by
  have c : Continuous (slat a b) :=
    (continuous_fst.comp ((contDiff_wind a b).continuous.comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))).prodMk continuous_snd
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap c (slatInv_slat hab).injective
    fun O hO => ?_
  let j : ℝ × unitInterval → ℝ × ℝ := Prod.map id Subtype.val
  have ji : IsInducing j := IsInducing.id.prodMap IsInducing.subtypeVal
  obtain ⟨O', hO', rfl⟩ := ji.isOpen_iff.1 hO
  refine ji.isOpen_iff.2 ⟨wind a b '' O', isOpenMap_wind hab _ hO', ?_⟩
  ext y
  constructor
  · rintro ⟨p, hp, e⟩
    have p2 : p.2 = (y.2 : ℝ) := congrArg Prod.snd e
    refine ⟨(p.1, y.2), ?_, Prod.ext (by
      change (wind a b (p.1, (y.2 : ℝ))).1 = y.1
      rw [← p2]
      exact congrArg Prod.fst e) rfl⟩
    change (p.1, (y.2 : ℝ)) ∈ O'
    rwa [← p2]
  · rintro ⟨q, hq, rfl⟩
    exact ⟨j q, hq, rfl⟩

theorem smooth_val : interval.Smooth lineStructure (Subtype.val : unitInterval → ℝ) :=
  smooth_ofChartedSpace contMDiff_subtypeVal_Icc

theorem smoothOn_plane {f : ℝ × ℝ → ℝ} {s : Set (ℝ × ℝ)} (hs : IsOpen s)
    (hf : ContDiffOn ℝ ∞ f s) :
    (lineStructure.prod lineStructure).SmoothOn lineStructure f s := by
  rw [show s = ((⟨s, hs⟩ : Opens (ℝ × ℝ)) : Set (ℝ × ℝ)) from rfl, smoothOn_iff_restrict]
  have hv : IsOpenEmbedding (Subtype.val : s → ℝ × ℝ) := hs.isOpenEmbedding_subtypeVal
  have r : (OpenPartialHomeomorph.refl ℝ) ∈ lineStructure.atlas := by
    change _ ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℝ) ∞ ℝ
    exact IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, ℝ)) (n := ∞) (0 : ℝ)
  refine smooth_of_charts fun x => ?_
  have : Nonempty s := ⟨x⟩
  set g := hv.toOpenPartialHomeomorph (Subtype.val : s → ℝ × ℝ) with hg
  refine ⟨_, (lineStructure.prod lineStructure).mem_atlas_comap hv
    (prod_mem_atlas _ _ r r), _, r, f, ⟨by simp, mem_univ _, mem_univ _⟩, ?_, mem_univ _,
    Eventually.of_forall fun y => rfl⟩
  have h := contMDiffAt_iff_contDiffAt.2 (hf.contDiffAt (hs.mem_nhds x.2))
  rw [modelWithCornersSelf_prod] at h
  exact h

theorem smooth_plane_pair :
    (lineStructure.prod interval).Smooth (lineStructure.prod lineStructure)
      fun q => (q.1, (q.2 : ℝ)) :=
  (smooth_fst lineStructure interval).prodMk (smooth_val.comp (smooth_snd lineStructure interval))

theorem smooth_slat (a b : ℝ) :
    (lineStructure.prod interval).Smooth (lineStructure.prod interval) (slat a b) := by
  have w : (lineStructure.prod lineStructure).Smooth lineStructure fun p => (wind a b p).1 := by
    have h := smoothOn_plane (f := fun p => (wind a b p).1) isOpen_univ
      (contDiff_wind a b).fst.contDiffOn
    let _ := (lineStructure.prod lineStructure).chartedSpace
    let _ := lineStructure.chartedSpace
    exact contMDiffOn_univ.1 h
  exact (w.comp smooth_plane_pair).prodMk (smooth_snd lineStructure interval)

theorem smoothOn_slatInv {a b : ℝ} (hab : a < b) :
    (lineStructure.prod interval).SmoothOn (lineStructure.prod interval) (slatInv hab)
      (range (slat a b)) := by
  have so := (isOpenEmbedding_slat hab).isOpen_range
  rw [show range (slat a b) = ((⟨range (slat a b), so⟩ : Opens (ℝ × unitInterval)) :
    Set (ℝ × unitInterval)) from rfl, smoothOn_iff_restrict]
  set ρ := (lineStructure.prod interval).restrict ⟨range (slat a b), so⟩ with hρ
  have v : ρ.Smooth (lineStructure.prod interval) Subtype.val :=
    (lineStructure.prod interval).smooth_comap so.isOpenEmbedding_subtypeVal
  have w : (lineStructure.prod lineStructure).SmoothOn lineStructure
      (fun p => ((windChart hab).symm p).1) (range (wind a b)) :=
    smoothOn_plane (isOpenMap_wind hab).isOpen_range (contDiffOn_windChart_symm hab).fst
  have c := Smooth.compOn w (isOpenMap_wind hab).isOpen_range (smooth_plane_pair.comp v)
    fun y => by
      obtain ⟨q, hq⟩ := y.2
      refine ⟨(q.1, (q.2 : ℝ)), ?_⟩
      change wind a b (q.1, (q.2 : ℝ)) = (y.1.1, (y.1.2 : ℝ))
      rw [← hq]
      rfl
  exact c.prodMk ((smooth_snd lineStructure interval).comp v)

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]

def shutter (X : Type*) (a b : ℝ) (z : (X × ℝ) × unitInterval) : (X × ℝ) × unitInterval :=
  ((z.1.1, (slat a b (z.1.2, z.2)).1), z.2)

theorem isOpenEmbedding_shutter {a b : ℝ} (hab : a < b) :
    IsOpenEmbedding (shutter X a b) :=
  (Homeomorph.prodAssoc X ℝ unitInterval).symm.isOpenEmbedding.comp
    ((IsOpenEmbedding.id.prodMap (isOpenEmbedding_slat hab)).comp
      (Homeomorph.prodAssoc X ℝ unitInterval).isOpenEmbedding)

theorem comap_shutter (ρ : DiffStructure I X) {a b : ℝ} (hab : a < b) :
    ((ρ.prod lineStructure).prod interval).comap (shutter X a b) (isOpenEmbedding_shutter hab)
      = (ρ.prod lineStructure).prod interval := by
  set Θ := (ρ.prod lineStructure).prod interval with hΘ
  have x : Θ.Smooth ρ fun z => z.1.1 :=
    (smooth_fst ρ lineStructure).comp (smooth_fst (ρ.prod lineStructure) interval)
  have r : Θ.Smooth lineStructure fun z => z.1.2 :=
    (smooth_snd ρ lineStructure).comp (smooth_fst (ρ.prod lineStructure) interval)
  have t : Θ.Smooth interval fun z => z.2 := smooth_snd (ρ.prod lineStructure) interval
  have rt : Θ.Smooth (lineStructure.prod interval) fun z => (z.1.2, z.2) := r.prodMk t
  have sm : Θ.Smooth Θ (shutter X a b) :=
    (x.prodMk ((smooth_fst lineStructure interval).comp ((smooth_slat a b).comp rt))).prodMk t
  set g : (X × ℝ) × unitInterval → (X × ℝ) × unitInterval :=
    fun z => ((z.1.1, (slatInv hab (z.1.2, z.2)).1), z.2) with hg
  have left : LeftInverse g (shutter X a b) := by
    intro z
    have h := slatInv_slat hab (z.1.2, z.2)
    change ((z.1.1, (slatInv hab (slat a b (z.1.2, z.2))).1), z.2) = z
    rw [h]
  refine comap_eq_of_smooth _ sm left ?_
  have so := (isOpenEmbedding_shutter (X := X) hab).isOpen_range
  rw [show range (shutter X a b) = ((⟨range (shutter X a b), so⟩ :
    Opens ((X × ℝ) × unitInterval)) : Set ((X × ℝ) × unitInterval)) from rfl,
    smoothOn_iff_restrict]
  set τ := Θ.restrict ⟨range (shutter X a b), so⟩ with hτ
  have v : τ.Smooth Θ Subtype.val := Θ.smooth_comap so.isOpenEmbedding_subtypeVal
  have inr : ∀ y : range (shutter X a b), (y.1.1.2, y.1.2) ∈ range (slat a b) := by
    intro y
    obtain ⟨z, hz⟩ := y.2
    refine ⟨(z.1.2, z.2), ?_⟩
    rw [← hz]
    rfl
  have c := Smooth.compOn (smoothOn_slatInv hab) (isOpenEmbedding_slat hab).isOpen_range
    (rt.comp v) inr
  exact ((x.comp v).prodMk ((smooth_fst lineStructure interval).comp c)).prodMk (t.comp v)

end Novikov.Windowblind

namespace Novikov.DiffStructure

section Corners

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {k : ℕ} {L : E ≃L[ℝ] (Fin (k + 1) → ℝ)}
  {φ : H ≃ₜ ManifoldHalfSpace (k + 1)}

theorem mem_frontier_range_iff_of_model (hφ : ∀ h, manifoldModel (k + 1) (φ h) = L (I h)) (h : H) :
    manifoldModel (k + 1) (φ h) ∈ frontier (range (manifoldModel (k + 1))) ↔
      I h ∈ frontier (range I) := by
  have r : range (manifoldModel (k + 1)) = L '' range I := by
    rw [← range_comp]
    have e : (manifoldModel (k + 1)) ∘ φ = L ∘ I := funext hφ
    rw [← e, φ.surjective.range_comp]
  have f : frontier (L '' range I) = L '' frontier (range I) :=
    (L.toHomeomorph.image_frontier (range I)).symm
  rw [hφ, r, f, L.injective.mem_set_image]

theorem mem_contDiffGroupoid_of_model (hφ : ∀ h, manifoldModel (k + 1) (φ h) = L (I h))
    {t : OpenPartialHomeomorph (ModelProd H (EuclideanHalfSpace 1))
      (ModelProd H (EuclideanHalfSpace 1))} (ht : t ∈ contDiffGroupoid ∞ (I.prod (𝓡∂ 1))) :
    ((φ.prodCongr (Homeomorph.refl (EuclideanHalfSpace 1))).symm.toOpenPartialHomeomorph.trans
        (t.trans (φ.prodCongr (Homeomorph.refl
          (EuclideanHalfSpace 1))).toOpenPartialHomeomorph) :
      OpenPartialHomeomorph (ModelProd (ManifoldHalfSpace (k + 1)) (EuclideanHalfSpace 1))
        (ModelProd (ManifoldHalfSpace (k + 1)) (EuclideanHalfSpace 1)))
      ∈ contDiffGroupoid ∞ ((manifoldModel (k + 1)).prod (𝓡∂ 1)) := by
  set ψ := φ.prodCongr (Homeomorph.refl (EuclideanHalfSpace 1)) with hψ
  set J := I.prod (𝓡∂ 1) with hJ
  set J' := (manifoldModel (k + 1)).prod (𝓡∂ 1) with hJ'
  set A := L.prodCongr (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 1))) with hA
  have model : ∀ h, J' (ψ h) = A (J h) := fun h => Prod.ext (hφ h.1) rfl
  have back : ∀ w ∈ range J', J.symm (A.symm w) = ψ.symm (J'.symm w) ∧ A.symm w ∈ range J := by
    rintro _ ⟨y, rfl⟩
    obtain ⟨h, rfl⟩ := ψ.surjective y
    rw [model, A.symm_apply_apply]
    refine ⟨?_, mem_range_self h⟩
    rw [J.left_inv, ← model, J'.left_inv, ψ.symm_apply_apply]
  have key : ∀ (f : ModelProd H (EuclideanHalfSpace 1) → ModelProd H (EuclideanHalfSpace 1))
      (s : Set (ModelProd H (EuclideanHalfSpace 1))),
      ContDiffOn ℝ ∞ (J ∘ f ∘ J.symm) (J.symm ⁻¹' s ∩ range J) →
      ContDiffOn ℝ ∞ (J' ∘ (ψ ∘ f ∘ ψ.symm) ∘ J'.symm)
        (J'.symm ⁻¹' (ψ.symm ⁻¹' s) ∩ range J') := by
    intro f s hf
    have maps : MapsTo A.symm (J'.symm ⁻¹' (ψ.symm ⁻¹' s) ∩ range J')
        (J.symm ⁻¹' s ∩ range J) := by
      intro w hw
      obtain ⟨e, m⟩ := back w hw.2
      refine ⟨?_, m⟩
      rw [mem_preimage, e]
      exact hw.1
    refine (A.contDiff.comp_contDiffOn (hf.comp A.symm.contDiff.contDiffOn maps)).congr
      fun w hw => ?_
    obtain ⟨e, -⟩ := back w hw.2
    change J' (ψ (f (ψ.symm (J'.symm w)))) = A (J (f (J.symm (A.symm w))))
    rw [e, model]
  refine ⟨?_, ?_⟩
  · refine (key t t.source ht.1).mono (inter_subset_inter_left _ (preimage_mono fun y hy => ?_))
    exact hy.2.1
  · refine (key t.symm t.target ht.2).mono
      (inter_subset_inter_left _ (preimage_mono fun y hy => ?_))
    exact hy.1.2

theorem corner_of_atlas (hφ : ∀ h, manifoldModel (k + 1) (φ h) = L (I h)) {W : Type*}
    [TopologicalSpace W] (Θ : DiffStructure (I.prod (𝓡∂ 1)) W)
    {e e' : OpenPartialHomeomorph W (ModelProd H (EuclideanHalfSpace 1))} (he : e ∈ Θ.atlas)
    (he' : e' ∈ Θ.atlas) {x : W} (hx : x ∈ e.source) (hx' : x ∈ e'.source)
    (hc : I (e x).1 ∈ frontier (range I) ∧ (𝓡∂ 1) (e x).2 ∈ frontier (range (𝓡∂ 1))) :
    I (e' x).1 ∈ frontier (range I) ∧ (𝓡∂ 1) (e' x).2 ∈ frontier (range (𝓡∂ 1)) := by
  set ψ := φ.prodCongr (Homeomorph.refl (EuclideanHalfSpace 1)) with hψ
  let tr : OpenPartialHomeomorph W (ModelProd H (EuclideanHalfSpace 1)) →
      OpenPartialHomeomorph W (ModelProd (ManifoldHalfSpace (k + 1)) (EuclideanHalfSpace 1)) :=
    fun c => c.transHomeomorph ψ
  let _ : ChartedSpace (ModelProd (ManifoldHalfSpace (k + 1)) (EuclideanHalfSpace 1)) W :=
    { atlas := tr '' Θ.atlas
      chartAt := fun y => tr (Θ.cover y).choose
      mem_chart_source := fun y => (Θ.cover y).choose_spec.2
      chart_mem_atlas := fun y => ⟨_, (Θ.cover y).choose_spec.1, rfl⟩ }
  have : HasGroupoid W (contDiffGroupoid ∞ ((manifoldModel (k + 1)).prod (𝓡∂ 1))) := by
    refine ⟨?_⟩
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    have m := mem_contDiffGroupoid_of_model hφ (Θ.compatible a ha b hb)
    refine (contDiffGroupoid ∞ _).mem_of_eqOnSource m ⟨?_, fun y _ => rfl⟩
    ext y
    change (ψ.symm y ∈ a.target ∧ a.symm (ψ.symm y) ∈ b.source) ↔
      y ∈ univ ∧ ((ψ.symm y ∈ a.target ∧ a.symm (ψ.symm y) ∈ b.source) ∧ b (a.symm (ψ.symm y)) ∈ univ)
    simp
  have : IsManifold ((manifoldModel (k + 1)).prod (𝓡∂ 1)) ∞ W := IsManifold.mk' _ _ _
  have mem : ∀ c ∈ Θ.atlas,
      tr c ∈ (ofChartedSpace ((manifoldModel (k + 1)).prod (𝓡∂ 1)) W).atlas := fun c hc =>
    IsManifold.subset_maximalAtlas (I := (manifoldModel (k + 1)).prod (𝓡∂ 1)) (n := ∞)
      (show tr c ∈ ChartedSpace.atlas
          (H := ModelProd (ManifoldHalfSpace (k + 1)) (EuclideanHalfSpace 1)) (M := W) from
        ⟨c, hc, rfl⟩)
  have c : CornerAt (tr e) x :=
    ⟨(mem_frontier_range_iff_of_model hφ (e x).1).2 hc.1, hc.2⟩
  have c' := CornerAt.of_atlas (ofChartedSpace _ W) (mem e he) (mem e' he') (x := x) hx hx' c
  exact ⟨(mem_frontier_range_iff_of_model hφ (e' x).1).1 c'.1, c'.2⟩

theorem hasProductCorners_of_model (hφ : ∀ h, manifoldModel (k + 1) (φ h) = L (I h)) {M : Type*}
    [TopologicalSpace M] {Θ : DiffStructure (I.prod (𝓡∂ 1)) (M × unitInterval)} {A : Set M}
    {B : Set unitInterval}
    (h : ∀ z : M × unitInterval, ∃ e ∈ Θ.atlas, z ∈ e.source ∧
      (I (e z).1 ∈ frontier (range I) ∧ (𝓡∂ 1) (e z).2 ∈ frontier (range (𝓡∂ 1)) ↔
        z.1 ∈ A ∧ z.2 ∈ B)) :
    Θ.HasProductCorners A B := by
  intro e he z hz
  obtain ⟨e', he', hz', iff⟩ := h z
  rw [← iff]
  exact ⟨corner_of_atlas hφ Θ he he' hz hz', corner_of_atlas hφ Θ he' he hz' hz⟩

end Corners

def snocModel (n : ℕ) : ((Fin (n + 1) → ℝ) × ℝ) ≃L[ℝ] (Fin (n + 2) → ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p => Fin.snoc (α := fun _ => ℝ) p.1 p.2
      invFun := fun w => (Fin.init (α := fun _ => ℝ) w, w (Fin.last _))
      left_inv := fun p => Prod.ext (Fin.init_snoc (α := fun _ => ℝ) p.2 p.1)
        (Fin.snoc_last (α := fun _ => ℝ) p.2 p.1)
      right_inv := fun w => Fin.snoc_init_self (α := fun _ => ℝ) w
      map_add' := fun p q => by
        funext i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simp
        · simp
      map_smul' := fun c p => by
        funext i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simp
        · simp }

def snocHalf (n : ℕ) : ModelProd (ManifoldHalfSpace (n + 1)) ℝ ≃ₜ ManifoldHalfSpace (n + 2) where
  toFun p := ⟨Fin.snoc (α := fun _ => ℝ) p.1.1 p.2, fun i => by
    refine Fin.lastCases (fun h => ?_) (fun j h => ?_) i
    · simp at h
    · rw [Fin.snoc_castSucc]
      exact p.1.2 j h⟩
  invFun w := (⟨Fin.init (α := fun _ => ℝ) w.1, fun i h => w.2 i.castSucc h⟩, w.1 (Fin.last _))
  left_inv p := Prod.ext (Subtype.ext (Fin.init_snoc (α := fun _ => ℝ) p.2 p.1.1))
    (Fin.snoc_last (α := fun _ => ℝ) p.2 p.1.1)
  right_inv w := Subtype.ext (Fin.snoc_init_self (α := fun _ => ℝ) w.1)
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [Fin.snoc_last]
      exact continuous_snd
    · simp only [Fin.snoc_castSucc]
      exact (continuous_apply (A := fun _ : Fin (n + 1) => ℝ) j).comp
        (continuous_subtype_val.comp continuous_fst)
  continuous_invFun := by
    refine Continuous.prodMk (Continuous.subtype_mk (continuous_pi fun i => ?_) _)
      ((continuous_apply (A := fun _ : Fin (n + 2) => ℝ) (Fin.last (n + 1))).comp
        continuous_subtype_val)
    exact (continuous_apply (A := fun _ : Fin (n + 2) => ℝ) i.castSucc).comp
      continuous_subtype_val

theorem snoc_model (n : ℕ) (h : ModelProd (ManifoldHalfSpace (n + 1)) ℝ) :
    manifoldModel (n + 2) (snocHalf n h)
      = snocModel n ((manifoldModel (n + 1)).prod 𝓘(ℝ, ℝ) h) := rfl

end Novikov.DiffStructure

namespace Novikov

open DiffStructure Windowblind

theorem windowblind {m : ℕ} (hm : 1 ≤ m) {M : Type*} [TopologicalSpace M]
    [ChartedSpace (ManifoldHalfSpace m) M]
    (σ₁ σ₂ : DiffStructure ((manifoldModel m).prod 𝓘(ℝ, ℝ)) (M × ℝ)) {a b : ℝ} (hab : a < b)
    (heq : σ₁.restrict ⟨univ ×ˢ Ioo a b, isOpen_univ.prod isOpen_Ioo⟩
      = σ₂.restrict ⟨univ ×ˢ Ioo a b, isOpen_univ.prod isOpen_Ioo⟩)
    (U : Opens M) (ρ₁ ρ₂ : DiffStructure (manifoldModel m) U)
    (h₁ : σ₁.comap (Prod.map Subtype.val id)
      (U.isOpen.isOpenEmbedding_subtypeVal.prodMap IsOpenEmbedding.id) = ρ₁.prod lineStructure)
    (h₂ : σ₂.comap (Prod.map Subtype.val id)
      (U.isOpen.isOpenEmbedding_subtypeVal.prodMap IsOpenEmbedding.id) = ρ₂.prod lineStructure) :
    ∃ Γ : σ₁.Concordance σ₂, Γ.IsConditioned ∧ Γ.IsRel (U ×ˢ univ) := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  have hv : IsOpenEmbedding (Subtype.val : U → M) := U.isOpen.isOpenEmbedding_subtypeVal
  set K := shutter M a b with hK
  have Ko : IsOpenEmbedding K := isOpenEmbedding_shutter hab
  set A := (σ₁.prod interval).comap K Ko with hA
  set B := (σ₂.prod interval).comap K Ko with hB
  have tval : Continuous fun z : (M × ℝ) × unitInterval => (z.2 : ℝ) :=
    continuous_subtype_val.comp continuous_snd
  let W₁ : Opens ((M × ℝ) × unitInterval) :=
    ⟨{z | (z.2 : ℝ) < 3 / 4}, isOpen_Iio.preimage tval⟩
  let W₂ : Opens ((M × ℝ) × unitInterval) :=
    ⟨{z | 1 / 4 < (z.2 : ℝ)}, isOpen_Ioi.preimage tval⟩
  let O : Opens ((M × ℝ) × unitInterval) := W₁ ⊓ W₂
  let S : Opens ((M × ℝ) × unitInterval) :=
    ⟨(univ ×ˢ Ioo a b) ×ˢ univ, (isOpen_univ.prod isOpen_Ioo).prod isOpen_univ⟩
  have inS : ∀ z ∈ O, K z ∈ S := by
    intro z hz
    refine ⟨⟨mem_univ _, ?_⟩, mem_univ _⟩
    have p : phase (z.2 : ℝ) = 1 := phase_eq_one (le_of_lt hz.2) (le_of_lt hz.1)
    change (1 - phase (z.2 : ℝ)) * z.1.2 + phase (z.2 : ℝ) * squeeze a b z.1.2 ∈ Ioo a b
    rw [p, sub_self, zero_mul, zero_add, one_mul]
    exact squeeze_mem hab _
  have AB : A.restrict O = B.restrict O := by
    have SS : (σ₁.prod interval).restrict S = (σ₂.prod interval).restrict S := by
      let Sℓ : Opens (M × ℝ) := ⟨univ ×ˢ Ioo a b, isOpen_univ.prod isOpen_Ioo⟩
      have sv : IsOpenEmbedding (Prod.map (Subtype.val : Sℓ → M × ℝ) (id : unitInterval → _)) :=
        Sℓ.isOpen.isOpenEmbedding_subtypeVal.prodMap IsOpenEmbedding.id
      have e : (σ₁.prod interval).comap _ sv = (σ₂.prod interval).comap _ sv := by
        refine (comap_prod σ₁ interval Sℓ.isOpen.isOpenEmbedding_subtypeVal
          IsOpenEmbedding.id).trans (Eq.trans ?_ (comap_prod σ₂ interval
            Sℓ.isOpen.isOpenEmbedding_subtypeVal IsOpenEmbedding.id).symm)
        exact congrArg (fun τ : DiffStructure _ Sℓ =>
          τ.prod (interval.comap id IsOpenEmbedding.id)) heq
      let l : S → Sℓ × unitInterval := fun z => (⟨z.1.1, z.2.1⟩, z.1.2)
      have lo : IsOpenEmbedding l := by
        refine IsOpenEmbedding.of_comp l sv ?_
        exact S.isOpen.isOpenEmbedding_subtypeVal
      have := congrArg (fun τ : DiffStructure _ (Sℓ × unitInterval) => τ.comap l lo) e
      simp only [comap_comp] at this
      exact this
    have ov : IsOpenEmbedding (Subtype.val : O → (M × ℝ) × unitInterval) :=
      O.isOpen.isOpenEmbedding_subtypeVal
    change A.comap _ ov = B.comap _ ov
    rw [hA, hB, comap_comp, comap_comp]
    exact comap_eq_of_eq_restrict SS _ fun z => inS z z.2
  have glue : ∃ G : DiffStructure (((manifoldModel (n + 1)).prod 𝓘(ℝ, ℝ)).prod (𝓡∂ 1))
      ((M × ℝ) × unitInterval), G.restrict W₁ = A.restrict W₁ ∧ G.restrict W₂ = B.restrict W₂ := by
    let W : Fin 2 → Opens ((M × ℝ) × unitInterval) := ![W₁, W₂]
    let ρ : ∀ i, DiffStructure (((manifoldModel (n + 1)).prod 𝓘(ℝ, ℝ)).prod (𝓡∂ 1)) (W i) :=
      Fin.cons (A.restrict W₁) (Fin.cons (B.restrict W₂) finZeroElim)
    have c01 : (A.restrict W₁).comap (Opens.inclusion (inf_le_left : W₁ ⊓ W₂ ≤ W₁))
          (Opens.isOpenEmbedding_of_le inf_le_left)
        = (B.restrict W₂).comap (Opens.inclusion (inf_le_right : W₁ ⊓ W₂ ≤ W₂))
          (Opens.isOpenEmbedding_of_le inf_le_right) := by
      simp only [DiffStructure.restrict, comap_comp]
      exact AB
    have c10 : (B.restrict W₂).comap (Opens.inclusion (inf_le_left : W₂ ⊓ W₁ ≤ W₂))
          (Opens.isOpenEmbedding_of_le inf_le_left)
        = (A.restrict W₁).comap (Opens.inclusion (inf_le_right : W₂ ⊓ W₁ ≤ W₁))
          (Opens.isOpenEmbedding_of_le inf_le_right) := by
      simp only [DiffStructure.restrict, comap_comp]
      have v : IsOpenEmbedding (Subtype.val : (W₂ ⊓ W₁ : Opens _) → (M × ℝ) × unitInterval) :=
        (W₂ ⊓ W₁).isOpen.isOpenEmbedding_subtypeVal
      exact (comap_eq_of_eq_restrict AB (f := Subtype.val) v fun z => ⟨z.2.2, z.2.1⟩).symm
    have compat : ∀ i j,
        (ρ i).comap (Opens.inclusion (inf_le_left : W i ⊓ W j ≤ W i))
            (Opens.isOpenEmbedding_of_le inf_le_left)
          = (ρ j).comap (Opens.inclusion (inf_le_right : W i ⊓ W j ≤ W j))
            (Opens.isOpenEmbedding_of_le inf_le_right) :=
      Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨rfl, c01⟩, Fin.forall_fin_two.2 ⟨c10, rfl⟩⟩
    have cov : ∀ z : (M × ℝ) × unitInterval, ∃ i, z ∈ W i := by
      intro z
      by_cases h : (z.2 : ℝ) < 3 / 4
      · exact ⟨0, h⟩
      · exact ⟨1, show (1 : ℝ) / 4 < z.2 by linarith⟩
    obtain ⟨G, hG⟩ := exists_glue W cov ρ compat
    exact ⟨G, hG 0, hG 1⟩
  obtain ⟨G, G₁, G₂⟩ := glue
  have bd : σ₁.boundary = (manifoldModel (n + 1)).boundary M ×ˢ univ := by
    rw [boundary_eq, ModelWithCorners.boundary_of_boundaryless_right]
    rfl
  have corner : ∀ (σ : DiffStructure ((manifoldModel (n + 1)).prod 𝓘(ℝ, ℝ)) (M × ℝ))
      (z : (M × ℝ) × unitInterval), ∃ c ∈ ((σ.prod interval).comap K Ko).atlas, z ∈ c.source ∧
      (((manifoldModel (n + 1)).prod 𝓘(ℝ, ℝ)) (c z).1
          ∈ frontier (range ((manifoldModel (n + 1)).prod 𝓘(ℝ, ℝ))) ∧
        (𝓡∂ 1) (c z).2 ∈ frontier (range (𝓡∂ 1)) ↔ z.1 ∈ σ₁.boundary ∧ z.2 ∈ interval.boundary) := by
    intro σ z
    obtain ⟨c, hc, hx⟩ := σ.cover (K z).1
    obtain ⟨d, hd, ht⟩ := interval.cover (K z).2
    have : Nonempty ((M × ℝ) × unitInterval) := ⟨z⟩
    set g := Ko.toOpenPartialHomeomorph K with hg
    refine ⟨g.trans (c.prod d), (σ.prod interval).mem_atlas_comap Ko (prod_mem_atlas _ _ hc hd),
      ⟨by simp [hg], hx, ht⟩, ?_⟩
    have b1 : (K z).1 ∈ σ₁.boundary ↔ ((manifoldModel (n + 1)).prod 𝓘(ℝ, ℝ)) (c (K z).1)
        ∈ frontier (range ((manifoldModel (n + 1)).prod 𝓘(ℝ, ℝ))) := by
      rw [boundary_eq]
      exact mem_boundary_iff_of_chart hx
    have b2 : (K z).2 ∈ interval.boundary ↔ (𝓡∂ 1) (d (K z).2) ∈ frontier (range (𝓡∂ 1)) := by
      let _ := interval.chartedSpace
      exact mem_boundary_iff_of_chart ht
    have b3 : (K z).1 ∈ σ₁.boundary ↔ z.1 ∈ σ₁.boundary := by
      rw [bd]
      exact Iff.rfl
    exact (and_congr b1.symm b2.symm).trans (and_congr b3 Iff.rfl)
  have corners : G.HasProductCorners σ₁.boundary interval.boundary := by
    refine hasProductCorners_of_model (snoc_model n) fun z => ?_
    by_cases h : (z.2 : ℝ) < 3 / 4
    · obtain ⟨c, hc, hz, iff⟩ := corner σ₁ z
      obtain ⟨d, hd, hzd, e⟩ := exists_chart_of_restrict_eq G₁.symm hc hz h
      exact ⟨d, hd, hzd, by rw [e]; exact iff⟩
    · obtain ⟨c, hc, hz, iff⟩ := corner σ₂ z
      obtain ⟨d, hd, hzd, e⟩ := exists_chart_of_restrict_eq G₂.symm hc hz
        (show (1 : ℝ) / 4 < z.2 by linarith)
      exact ⟨d, hd, hzd, by rw [e]; exact iff⟩
  have Kid : ∀ z : (M × ℝ) × unitInterval, phase (z.2 : ℝ) = 0 → K z = z := by
    intro z p
    refine Prod.ext (Prod.ext rfl ?_) rfl
    change (1 - phase (z.2 : ℝ)) * z.1.2 + phase (z.2 : ℝ) * squeeze a b z.1.2 = z.1.2
    rw [p, sub_zero, one_mul, zero_mul, add_zero]
  let V₀ : Opens unitInterval := ⟨{t | (t : ℝ) < 1 / 8}, isOpen_Iio.preimage continuous_subtype_val⟩
  let V₁ : Opens unitInterval := ⟨{t | 7 / 8 < (t : ℝ)}, isOpen_Ioi.preimage continuous_subtype_val⟩
  have ends : ∀ (σ : DiffStructure ((manifoldModel (n + 1)).prod 𝓘(ℝ, ℝ)) (M × ℝ))
      (Wi : Opens ((M × ℝ) × unitInterval))
      (_ : G.restrict Wi = ((σ.prod interval).comap K Ko).restrict Wi)
      (V : Opens unitInterval) (_ : ∀ z : (M × ℝ) × unitInterval, z.2 ∈ V → z ∈ Wi)
      (_ : ∀ t ∈ V, phase (t : ℝ) = 0),
      G.restrict ⟨univ ×ˢ (V : Set unitInterval), isOpen_univ.prod V.isOpen⟩
        = (σ.prod interval).restrict
          ⟨univ ×ˢ (V : Set unitInterval), isOpen_univ.prod V.isOpen⟩ := by
    intro σ Wi e V hW hp
    set P : Opens ((M × ℝ) × unitInterval) :=
      ⟨univ ×ˢ (V : Set unitInterval), isOpen_univ.prod V.isOpen⟩ with hP
    have pv : IsOpenEmbedding (Subtype.val : P → (M × ℝ) × unitInterval) :=
      P.isOpen.isOpenEmbedding_subtypeVal
    change G.comap _ pv = (σ.prod interval).comap _ pv
    rw [comap_eq_of_eq_restrict e pv fun z => hW z z.2.2, comap_comp]
    congr 1
    funext z
    exact Kid z (hp _ z.2.2)
  have e₀ : G.restrict ⟨univ ×ˢ (V₀ : Set unitInterval), isOpen_univ.prod V₀.isOpen⟩
      = (σ₁.prod interval).restrict
        ⟨univ ×ˢ (V₀ : Set unitInterval), isOpen_univ.prod V₀.isOpen⟩ :=
    ends σ₁ W₁ G₁ V₀ (fun z (h : (z.2 : ℝ) < 1 / 8) => show (z.2 : ℝ) < 3 / 4 by linarith)
      fun t (h : (t : ℝ) < 1 / 8) => phase_eq_zero (Or.inl h.le)
  have e₁ : G.restrict ⟨univ ×ˢ (V₁ : Set unitInterval), isOpen_univ.prod V₁.isOpen⟩
      = (σ₂.prod interval).restrict
        ⟨univ ×ˢ (V₁ : Set unitInterval), isOpen_univ.prod V₁.isOpen⟩ :=
    ends σ₂ W₂ G₂ V₁ (fun z (h : 7 / 8 < (z.2 : ℝ)) => show (1 : ℝ) / 4 < z.2 by linarith)
      fun t (h : 7 / 8 < (t : ℝ)) => phase_eq_zero (Or.inr h.le)
  have z0 : (0 : unitInterval) ∈ V₀ := show ((0 : unitInterval) : ℝ) < 1 / 8 by norm_num
  have z1 : (1 : unitInterval) ∈ V₁ := show 7 / 8 < ((1 : unitInterval) : ℝ) by norm_num
  have s0 : σ₁.IsSliceOf G 0 :=
    (isSliceOf_prod σ₁ interval 0).of_restrict_eq e₀.symm fun x => ⟨mem_univ _, z0⟩
  have s1 : σ₂.IsSliceOf G 1 :=
    (isSliceOf_prod σ₂ interval 1).of_restrict_eq e₁.symm fun x => ⟨mem_univ _, z1⟩
  refine ⟨⟨G, corners, s0, s1⟩, ?_, ?_⟩
  · have prodNear : ∀ (σ : DiffStructure ((manifoldModel (n + 1)).prod 𝓘(ℝ, ℝ)) (M × ℝ))
        (V : Opens unitInterval),
        G.restrict ⟨univ ×ˢ (V : Set unitInterval), isOpen_univ.prod V.isOpen⟩
          = (σ.prod interval).restrict
            ⟨univ ×ˢ (V : Set unitInterval), isOpen_univ.prod V.isOpen⟩ →
        G.comap (Prod.map Subtype.val Subtype.val)
          ((⊤ : Opens (M × ℝ)).isOpen.isOpenEmbedding_subtypeVal.prodMap
            V.isOpen.isOpenEmbedding_subtypeVal)
          = (σ.restrict ⊤).prod (interval.restrict V) := by
      intro σ V e
      have r : (σ.restrict ⊤).prod (interval.restrict V)
          = (σ.prod interval).comap (Prod.map Subtype.val Subtype.val)
            ((⊤ : Opens (M × ℝ)).isOpen.isOpenEmbedding_subtypeVal.prodMap
              V.isOpen.isOpenEmbedding_subtypeVal) :=
        (comap_prod σ interval _ _).symm
      rw [r]
      exact comap_eq_of_eq_restrict e _ fun z => ⟨mem_univ _, z.2.2⟩
    intro z hz
    rcases hz.2 with h | h
    · refine ⟨⊤, V₀, σ₁.restrict ⊤, mem_univ _, ?_, prodNear σ₁ V₀ e₀⟩
      rw [h]
      exact z0
    · rw [mem_singleton_iff] at h
      refine ⟨⊤, V₁, σ₂.restrict ⊤, mem_univ _, ?_, prodNear σ₂ V₁ e₁⟩
      rw [h]
      exact z1
  · let P : Opens ((M × ℝ) × unitInterval) :=
      ⟨((U : Set M) ×ˢ univ) ×ˢ univ, (U.isOpen.prod isOpen_univ).prod isOpen_univ⟩
    refine ⟨P, subset_rfl, ?_⟩
    have rr : ρ₁ = ρ₂ := by
      let T : Opens ℝ := ⟨Ioo a b, isOpen_Ioo⟩
      have tv : IsOpenEmbedding (Subtype.val : T → ℝ) := T.isOpen.isOpenEmbedding_subtypeVal
      have ne : Nonempty T := ⟨⟨(a + b) / 2, by constructor <;> linarith⟩⟩
      have key : (ρ₁.prod lineStructure).comap (Prod.map id Subtype.val)
            (IsOpenEmbedding.id.prodMap tv)
          = (ρ₂.prod lineStructure).comap (Prod.map id Subtype.val)
            (IsOpenEmbedding.id.prodMap tv) := by
        rw [← h₁, ← h₂, comap_comp, comap_comp]
        exact comap_eq_of_eq_restrict heq _ fun w => ⟨mem_univ _, w.2.2⟩
      rw [comap_prod ρ₁ lineStructure IsOpenEmbedding.id tv,
        comap_prod ρ₂ lineStructure IsOpenEmbedding.id tv, DiffStructure.comap_id,
        DiffStructure.comap_id] at key
      exact prod_right_cancel key
    set j : (U × ℝ) × unitInterval → (M × ℝ) × unitInterval :=
      fun w => (((w.1.1 : M), w.1.2), w.2) with hj
    have jo : IsOpenEmbedding j :=
      (hv.prodMap IsOpenEmbedding.id).prodMap IsOpenEmbedding.id
    have base : ∀ (σ : DiffStructure ((manifoldModel (n + 1)).prod 𝓘(ℝ, ℝ)) (M × ℝ))
        (ρ : DiffStructure (manifoldModel (n + 1)) U),
        σ.comap (Prod.map Subtype.val id) (hv.prodMap IsOpenEmbedding.id) = ρ.prod lineStructure →
        (σ.prod interval).comap j jo = (ρ.prod lineStructure).prod interval := by
      intro σ ρ h
      have := comap_prod σ interval (hv.prodMap IsOpenEmbedding.id)
        (IsOpenEmbedding.id (X := unitInterval))
      rw [h, DiffStructure.comap_id] at this
      exact this
    have pieces : ∀ (σ : DiffStructure ((manifoldModel (n + 1)).prod 𝓘(ℝ, ℝ)) (M × ℝ))
        (ρ : DiffStructure (manifoldModel (n + 1)) U),
        σ.comap (Prod.map Subtype.val id) (hv.prodMap IsOpenEmbedding.id) = ρ.prod lineStructure →
        ((σ.prod interval).comap K Ko).comap j jo = (ρ.prod lineStructure).prod interval := by
      intro σ ρ h
      have c : K ∘ j = j ∘ shutter U a b := rfl
      rw [comap_comp]
      calc (σ.prod interval).comap (K ∘ j) (Ko.comp jo)
          = ((σ.prod interval).comap j jo).comap (shutter U a b)
              (isOpenEmbedding_shutter hab) := by
            rw [comap_comp]
            congr 1
        _ = (ρ.prod lineStructure).prod interval := by
            rw [base σ ρ h, comap_shutter ρ hab]
    have GU : G.comap j jo = (ρ₁.prod lineStructure).prod interval := by
      let Q : Fin 2 → Opens ((U × ℝ) × unitInterval) :=
        ![⟨j ⁻¹' W₁, W₁.isOpen.preimage jo.continuous⟩,
          ⟨j ⁻¹' W₂, W₂.isOpen.preimage jo.continuous⟩]
      have loc : ∀ (σ : DiffStructure ((manifoldModel (n + 1)).prod 𝓘(ℝ, ℝ)) (M × ℝ))
          (ρ : DiffStructure (manifoldModel (n + 1)) U)
          (_ : σ.comap (Prod.map Subtype.val id) (hv.prodMap IsOpenEmbedding.id)
            = ρ.prod lineStructure)
          (Wi : Opens ((M × ℝ) × unitInterval))
          (_ : G.restrict Wi = ((σ.prod interval).comap K Ko).restrict Wi)
          (Qi : Opens ((U × ℝ) × unitInterval)) (_ : ∀ w ∈ Qi, j w ∈ Wi),
          (G.comap j jo).restrict Qi = ((ρ.prod lineStructure).prod interval).restrict Qi := by
        intro σ ρ h Wi e Qi hQ
        have qv : IsOpenEmbedding (Subtype.val : Qi → (U × ℝ) × unitInterval) :=
          Qi.isOpen.isOpenEmbedding_subtypeVal
        change (G.comap j jo).comap _ qv = ((ρ.prod lineStructure).prod interval).comap _ qv
        rw [← pieces σ ρ h, comap_comp, comap_comp]
        exact comap_eq_of_eq_restrict e _ fun w => hQ _ w.2
      have h0 := loc σ₁ ρ₁ h₁ W₁ G₁ (Q 0) fun _ h => h
      have h1 := loc σ₂ ρ₂ h₂ W₂ G₂ (Q 1) fun _ h => h
      rw [← rr] at h1
      have cov : ∀ w : (U × ℝ) × unitInterval, ∃ i, w ∈ Q i := by
        intro w
        by_cases h : (w.2 : ℝ) < 3 / 4
        · exact ⟨0, h⟩
        · exact ⟨1, show (1 : ℝ) / 4 < w.2 by linarith⟩
      exact eq_of_restrict_cover Q cov (Fin.forall_fin_two.2 ⟨h0, h1⟩)
    have pv : IsOpenEmbedding (Subtype.val : P → (M × ℝ) × unitInterval) :=
      P.isOpen.isOpenEmbedding_subtypeVal
    let l : P → (U × ℝ) × unitInterval := fun z => ((⟨z.1.1.1, z.2.1.1⟩, z.1.1.2), z.1.2)
    have lo : IsOpenEmbedding l := by
      refine IsOpenEmbedding.of_comp l jo ?_
      exact pv
    change G.comap _ pv = (σ₁.prod interval).comap _ pv
    have e : G.comap j jo = (σ₁.prod interval).comap j jo := by
      rw [GU, base σ₁ ρ₁ h₁]
    have := congrArg (fun τ : DiffStructure _ ((U × ℝ) × unitInterval) => τ.comap l lo) e
    simp only [comap_comp] at this
    exact this

end Novikov
