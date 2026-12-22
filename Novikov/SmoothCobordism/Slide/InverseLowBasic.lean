module

public import Novikov.SmoothCobordism.Slide.InverseChain
public import Novikov.SmoothCobordism.Slide.InverseBasic
public import Novikov.SmoothCobordism.Slide.InverseBall
public import Novikov.SmoothCobordism.Slide.LocalDegree
public import Novikov.SmoothCobordism.Slide.Orbit
public import Novikov.SmoothCobordism.HandleSlide.Crossings

@[expose] public section

noncomputable section

open Set Function Filter Topology TopologicalSpace Matrix
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open scoped Manifold ContDiff

namespace Novikov.SmoothCobordism.Slide.Inverse

open Whitney HandleHomology RelativeCobordism RelativeCobordism.MorseFunction
  RelativeCobordism.MorseFunction.GradientLikeField Rearrange Novikov.Fibering

universe u

variable {k : ℕ} {V V' : CompactManifold.{u} (manifoldModel (k + 1))}
  {B : CompactManifold.{u} (closedModel k)} {c : RelativeCobordism V V' B} {q s α β : ℕ}
  {x : c.total} {f : c.MorseFunction} {ξ : f.GradientLikeField}

theorem lowered_flow_monotone {g : c.MorseFunction} (η : g.GradientLikeField) {level : ℝ}
    {ι : Type u} [Fintype ι] (L : LevelCharts η level ι) (y : c.total) :
    Monotone fun t => L.lowered (flow η t y) := by
  set S := η.speedFlow with hS
  change Monotone fun t => L.lowered (S.Φ t y)
  by_cases hy : y ∈ g.criticalPoints
  · intro a b _
    simp only [S.apply_critical hy, le_refl]
  exact monotone_of_hasDerivAt_nonneg (fun t => S.hasDerivAt_comp (G := L.lowered) (x := y)
      (t := t) ((L.contMDiff_lowered _).mdifferentiableAt (by simp))) fun t =>
    mul_nonneg (SpeedFlow.speed_nonneg _)
      (L.mfderiv_lowered_pos (S.notMem_criticalPoints hy t)).le

theorem subsingleton_of_flow_back {g : c.MorseFunction} (η : g.GradientLikeField) {E : Type u}
    [TopologicalSpace E] (p : C(E, c.total)) (hcov : IsCoveringMap p) {A Y O : Set c.total}
    (hO : IsOpen O) (hOA : O ⊆ A) (hOback : ∀ y ∈ O, ∀ t, 0 ≤ t → flow η (-t) y ∈ O)
    (hAback : ∀ y ∈ A, ∀ t, 0 ≤ t → flow η (-t) y ∈ A)
    (hYback : ∀ y ∈ Y, ∀ t, 0 ≤ t → flow η (-t) y ∈ Y)
    (hreach : ∀ y ∈ Y, ∃ t, 0 ≤ t ∧ flow η (-t) y ∈ O) (n : ℕ) :
    Subsingleton (Relative.Homology ℤ (sublevelPair p A Y) n) := by
  have : MetrizableSpace c.total := Manifold.metrizableSpace (cobordismModel (k + 1)) c.total
  let := metrizableSpaceMetric c.total
  have hflowc : Continuous fun z : ℝ × Y => flow η (-z.1) z.2.1 :=
    (continuous_flow η).comp
      (continuous_fst.neg.prodMk (continuous_subtype_val.comp continuous_snd))
  obtain ⟨τ, hτ⟩ := exists_continuous_forall_mem_convex_of_local_const
    (t := fun y : Y => {t : ℝ | 0 ≤ t ∧ flow η (-t) y.1 ∈ O})
    (fun y => by
      refine Set.OrdConnected.convex ⟨fun a ha b hb z hz => ⟨ha.1.trans hz.1, ?_⟩⟩
      have h := hOback _ ha.2 (z - a) (sub_nonneg.mpr hz.1)
      rwa [flow_flow, show -(z - a) + -a = -z by ring] at h)
    fun y => by
      obtain ⟨t, ht, ht'⟩ := hreach y.1 y.2
      have hc : Continuous fun z : Y => flow η (-t) z.1 :=
        hflowc.comp (continuous_const.prodMk continuous_id : Continuous fun z : Y => (t, z))
      exact ⟨t, (hc.continuousAt.eventually_mem (hO.mem_nhds ht')).mono fun z hz => ⟨ht, hz⟩⟩
  let H : C(unitInterval × Y, c.total) :=
    ⟨fun z => flow η (-((z.1 : ℝ) * τ z.2)) z.2.1,
      (continuous_flow η).comp ((((continuous_subtype_val.comp continuous_fst).mul
        (τ.continuous.comp continuous_snd)).neg).prodMk
          (continuous_subtype_val.comp continuous_snd))⟩
  have h0 : ∀ z : unitInterval × Y, 0 ≤ (z.1 : ℝ) * τ z.2 := fun z =>
    mul_nonneg z.1.2.1 (hτ z.2).1
  refine subsingleton_relative_of_deformation p hcov (A := A) (Y := Y) H (fun y => ?_)
    (fun z => hYback _ z.2.2 _ (h0 z)) (fun t y hy => hAback _ hy _ (h0 (t, y)))
    (fun y => hOA ?_) n
  · change flow η (-(((0 : unitInterval) : ℝ) * τ y)) y.1 = y.1
    rw [Set.Icc.coe_zero, zero_mul, neg_zero, flow_zero]
  · change flow η (-(((1 : unitInterval) : ℝ) * τ y)) y.1 ∈ O
    rw [Set.Icc.coe_one, one_mul]
    exact (hτ y).2

theorem contMDiffAt_invFunOn_chart {l : ℕ} {χ : Model k l → c.total} {D : Set (Model k l)}
    (hD : IsOpen D) (hopen : ∀ N ⊆ D, IsOpen N → IsOpen (χ '' N)) (hinj : InjOn χ D)
    (hinv : ∀ z ∈ D, ∃ ζ : c.total → Model k l,
      ContMDiffAt (cobordismModel (k + 1)) 𝓘(ℝ, Model k l) ∞ ζ (χ z) ∧
        ∀ᶠ z' in 𝓝 z, ζ (χ z') = z') {z : Model k l} (hz : z ∈ D) :
    ContMDiffAt (cobordismModel (k + 1)) 𝓘(ℝ, Model k l) ∞ (invFunOn χ D) (χ z) := by
  obtain ⟨ζ, hζ, hl⟩ := hinv z hz
  obtain ⟨N, hN, hNo, hzN⟩ := mem_nhds_iff.1 (inter_mem (hD.mem_nhds hz) hl)
  refine hζ.congr_of_eventuallyEq ?_
  filter_upwards [(hopen N (fun w hw => (hN hw).1) hNo).mem_nhds (mem_image_of_mem χ hzN)]
    with w hw
  obtain ⟨z', hz', rfl⟩ := hw
  rw [hinj.leftInvOn_invFunOn (hN hz').1]
  exact (hN hz').2.symm

theorem surjective_mfderiv_of_field_coordinate {l : ℕ} {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1)
    {g f : c.MorseFunction} (η : g.GradientLikeField) {ξ : f.GradientLikeField}
    (hηξ : η.toFun = ξ.toFun) (L : f.Level a) (T : ℝ) (y : L.manifold) (hyc : L.incl y ∉ f.criticalPoints) {χ : Model k l → c.total} {D : Set (Model k l)}
    (hD : IsOpen D) (hopen : ∀ N ⊆ D, IsOpen N → IsOpen (χ '' N)) (hinj : InjOn χ D)
    (hsm : ∀ z ∈ D, ContMDiffAt 𝓘(ℝ, Model k l) (cobordismModel (k + 1)) ∞ χ z)
    (hinv : ∀ z ∈ D, ∃ ζ : c.total → Model k l,
      ContMDiffAt (cobordismModel (k + 1)) 𝓘(ℝ, Model k l) ∞ ζ (χ z) ∧
        ∀ᶠ z' in 𝓝 z, ζ (χ z') = z')
    (hfield : ∀ z ∈ D, (show (cobordismSpace (k + 1)) from
        mfderiv 𝓘(ℝ, Model k l) (cobordismModel (k + 1)) χ z ((-z.1, z.2) : Model k l)) =
      η.toFun (χ z))
    {w : EuclideanSpace ℝ (Fin (k + 2 - l))} (hw : ((0, w) : Model k l) ∈ D)
    (hy : flow η (-T) (L.incl y) = χ (0, w)) :
    ContMDiffAt (manifoldModel (k + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin l)) ∞
        (fun y' => (invFunOn χ D (flow η (-T) (L.incl y'))).1) y ∧
      Surjective (mfderiv (manifoldModel (k + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin l))
        (fun y' => (invFunOn χ D (flow η (-T) (L.incl y'))).1) y) := by
  have hincl : ContMDiff (manifoldModel (k + 1)) (cobordismModel (k + 1)) ∞ L.incl :=
    L.isSmoothEmbedding.isImmersion.contMDiff
  have hflow : ∀ t : ℝ, ContMDiff (cobordismModel (k + 1)) (cobordismModel (k + 1)) ∞
      (flow η t) := fun t => (contMDiff_flow η).comp (contMDiff_const.prodMk contMDiff_id)
  set κ := invFunOn χ D with hκ
  have hκs : ContMDiffAt (cobordismModel (k + 1)) 𝓘(ℝ, Model k l) ∞ κ (χ (0, w)) :=
    contMDiffAt_invFunOn_chart hD hopen hinj hinv hw
  set π₁ : Model k l →L[ℝ] EuclideanSpace ℝ (Fin l) := ContinuousLinearMap.fst ℝ _ _ with hπ₁
  have hπs : ContMDiff 𝓘(ℝ, Model k l) 𝓘(ℝ, EuclideanSpace ℝ (Fin l)) ∞ π₁ := π₁.contMDiff
  have hcomp : ContMDiffAt (cobordismModel (k + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin l)) ∞
      (fun u => (κ u).1) (flow η (-T) (L.incl y)) := by
    rw [hy]
    exact hπs.contMDiffAt.comp _ hκs
  have hΘ : ContMDiffAt (manifoldModel (k + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin l)) ∞
      (fun y' => (κ (flow η (-T) (L.incl y'))).1) y :=
    ContMDiffAt.comp (g := fun u => (κ u).1) (f := flow η (-T) ∘ L.incl) y hcomp
      ((hflow (-T)).comp hincl).contMDiffAt
  refine ⟨hΘ, fun (u : EuclideanSpace ℝ (Fin l)) => ?_⟩
  let y₀ := L.incl y
  have hfy : f y₀ = a := by
    have h : y₀ ∈ range L.incl := mem_range_self y
    rwa [L.range_eq] at h
  have hfI : f y₀ ∈ Ioo (0 : ℝ) 1 := hfy ▸ ha
  have hgI : g y₀ ∈ Ioo (0 : ℝ) 1 := (apply_mem_Ioo_iff f g _).mp hfI
  set di : (Fin (k + 1) → ℝ) →L[ℝ] cobordismSpace (k + 1) :=
    mfderiv (manifoldModel (k + 1)) (cobordismModel (k + 1)) L.incl y with hdi
  set F₀ : cobordismSpace (k + 1) := field η y₀ with hF₀
  set df : cobordismSpace (k + 1) →L[ℝ] ℝ :=
    mfderiv (cobordismModel (k + 1)) 𝓘(ℝ) f y₀ with hdf
  have hdfi : ∀ v, df (di v) = 0 := by
    intro v
    have h := mfderiv_comp y (f.contMDiff.mdifferentiableAt (by simp) :
      MDifferentiableAt (cobordismModel (k + 1)) 𝓘(ℝ) f y₀)
      (hincl.mdifferentiableAt (by simp))
    have e : (f : c.total → ℝ) ∘ L.incl = fun _ => a := by
      funext z
      have hz : L.incl z ∈ range L.incl := mem_range_self z
      rw [L.range_eq] at hz
      exact hz
    rw [e, mfderiv_const] at h
    exact (DFunLike.congr_fun h v).symm
  have hdfF : 0 < df F₀ := by
    have e : F₀ = speed (g y₀) • (show cobordismSpace (k + 1) from ξ.toFun y₀) := by
      rw [hF₀, ← hηξ]
      rfl
    rw [e, map_smul, smul_eq_mul]
    exact mul_pos (speed_pos hgI) (ξ.pos y₀ hyc)
  have hdiinj : Injective di := L.isSmoothEmbedding.isImmersion.mfderiv_injective (by simp) y
  let B : (Fin (k + 1) → ℝ) × ℝ →ₗ[ℝ] cobordismSpace (k + 1) :=
    (di : (Fin (k + 1) → ℝ) →ₗ[ℝ] cobordismSpace (k + 1)).coprod
      (LinearMap.toSpanSingleton ℝ _ F₀)
  have hBinj : Injective B := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have h : di v.1 + v.2 • F₀ = 0 := hv
    have h' := congrArg df h
    rw [map_add, hdfi, zero_add, map_smul, map_zero, smul_eq_mul] at h'
    have h2 : v.2 = 0 := (mul_eq_zero.1 h').resolve_right hdfF.ne'
    rw [h2, zero_smul, add_zero] at h
    exact Prod.ext (hdiinj (h.trans (map_zero di).symm)) h2
  have hBsurj : Surjective B := by
    refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).1 hBinj
    rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_self,
      finrank_euclideanSpace_fin]
  set z₁ := χ (0, w) with hz₁
  set dc : Model k l →L[ℝ] cobordismSpace (k + 1) :=
    mfderiv 𝓘(ℝ, Model k l) (cobordismModel (k + 1)) χ (0, w) with hdc
  set dΦ : cobordismSpace (k + 1) →L[ℝ] cobordismSpace (k + 1) :=
    mfderiv (cobordismModel (k + 1)) (cobordismModel (k + 1)) (flow η (-T)) y₀ with hdΦ
  set dΨ : cobordismSpace (k + 1) →L[ℝ] cobordismSpace (k + 1) :=
    mfderiv (cobordismModel (k + 1)) (cobordismModel (k + 1)) (flow η T) z₁ with hdΨ
  set dκ : cobordismSpace (k + 1) →L[ℝ] Model k l :=
    mfderiv (cobordismModel (k + 1)) 𝓘(ℝ, Model k l) κ z₁ with hdκ
  have hback : flow η T z₁ = y₀ := by
    rw [← hy, flow_flow, add_neg_cancel, flow_zero]
  have hΦΨ : ∀ v, dΦ (dΨ v) = v := by
    intro v
    have h₁ : MDifferentiableAt (cobordismModel (k + 1)) (cobordismModel (k + 1)) (flow η (-T))
        y₀ := (hflow (-T)).mdifferentiableAt (by simp)
    have h := mfderiv_comp_of_eq (x := z₁) h₁
      ((hflow T).mdifferentiableAt (by simp)) hback
    have e : flow η (-T) ∘ flow η T = id := funext fun z => by
      change flow η (-T) (flow η T z) = z
      rw [flow_neg_flow]
    rw [e, mfderiv_id] at h
    change mfderiv (cobordismModel (k + 1)) (cobordismModel (k + 1)) (flow η (-T)) y₀ (dΨ v) = v
    rw [← hback]
    exact (DFunLike.congr_fun h v).symm
  have hκχ : ∀ v, dκ (dc v) = v := by
    intro v
    have h := mfderiv_comp (0, w) (hκs.mdifferentiableAt (by simp))
      ((hsm _ hw).mdifferentiableAt (by simp))
    have e : κ ∘ χ =ᶠ[𝓝 ((0, w) : Model k l)] id := by
      filter_upwards [hD.mem_nhds hw] with z hz
      exact hinj.leftInvOn_invFunOn hz
    rw [e.mfderiv_eq, mfderiv_id] at h
    exact (DFunLike.congr_fun h v).symm
  set F₁ : cobordismSpace (k + 1) := field η z₁ with hF₁
  have hfieldflow : dΦ F₀ = F₁ := by
    have h := mfderiv_flow_field η (-T) y₀
    rw [hy] at h
    exact h
  have hκfield : (dκ F₁).1 = 0 := by
    have h₁ : F₁ = speed (g z₁) • dc ((0, w) : Model k l) := by
      have h := hfield _ hw
      rw [show ((-((0, w) : Model k l).1, ((0, w) : Model k l).2) : Model k l) = (0, w) from
        Prod.ext neg_zero rfl] at h
      change speed (g z₁) • (show cobordismSpace (k + 1) from η.toFun z₁) = _
      rw [hz₁]
      exact congrArg (speed (g (χ (0, w))) • ·) h.symm
    rw [h₁, map_smul, hκχ]
    exact smul_zero _
  obtain ⟨v, hv⟩ := hBsurj (dΨ (dc ((u, 0) : Model k l)))
  refine ⟨v.1, ?_⟩
  have hκd : MDifferentiableAt (cobordismModel (k + 1)) 𝓘(ℝ, Model k l) κ
      ((flow η (-T) ∘ L.incl) y) := by
    change MDifferentiableAt _ _ κ (flow η (-T) (L.incl y))
    rw [hy]
    exact hκs.mdifferentiableAt (by simp)
  have h₁ := mfderiv_comp (g := π₁ ∘ κ) y
    (π₁.differentiableAt.mdifferentiableAt.comp _ hκd)
    (((hflow (-T)).comp hincl).mdifferentiableAt (by simp))
  have h₂ := mfderiv_comp y ((hflow (-T)).mdifferentiableAt (by simp) :
    MDifferentiableAt (cobordismModel (k + 1)) (cobordismModel (k + 1)) (flow η (-T)) y₀)
    (hincl.mdifferentiableAt (by simp))
  have h₃ := mfderiv_comp ((flow η (-T) ∘ L.incl) y)
    (π₁.differentiableAt.mdifferentiableAt :
      MDifferentiableAt 𝓘(ℝ, Model k l) 𝓘(ℝ, EuclideanSpace ℝ (Fin l)) π₁
        (κ ((flow η (-T) ∘ L.incl) y))) hκd
  have hchain : (show EuclideanSpace ℝ (Fin l) from
      mfderiv (manifoldModel (k + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin l))
        ((π₁ ∘ κ) ∘ (flow η (-T) ∘ L.incl)) y v.1) = (dκ (dΦ (di v.1))).1 := by
    refine (DFunLike.congr_fun h₁ v.1).trans ?_
    refine (DFunLike.congr_fun h₃ _).trans ?_
    rw [π₁.mfderiv_eq]
    refine congrArg π₁ ?_
    have e : (flow η (-T) ∘ L.incl) y = z₁ := hy
    rw [hdκ, ← e]
    exact congrArg _ (DFunLike.congr_fun h₂ v.1)
  refine hchain.trans ?_
  have h : di v.1 = dΨ (dc ((u, 0) : Model k l)) - v.2 • F₀ := eq_sub_of_add_eq hv
  rw [h, map_sub, map_smul, hΦΨ, hfieldflow, map_sub, map_smul, hκχ]
  change u - v.2 • (dκ F₁).1 = u
  rw [hκfield, smul_zero, sub_zero]

theorem tendsto_level_sphere (m : Marking ξ q s α β x) {g : c.MorseFunction}
    (η : g.GradientLikeField) (hηξ : η.toFun = ξ.toFun)
    (hgc : g.criticalPoints = f.criticalPoints) (ghigh : ∀ i, g (m.high i) = 3 / 4)
    (hcritv : ∀ y ∈ g.criticalPoints, (y ∈ range m.low ∧ g y = 1 / 4) ∨
      (y ∈ range m.high ∧ g y = 3 / 4) ∨
      ∃ l, q + 4 ≤ l ∧ l ≤ k + 2 ∧ y ∈ η.criticalOfIndex l ∧ g y = 1 - 1 / ((l : ℝ) + 8))
    (i : Fin α) (a : HandleSphere (q + 3)) :
    (∃ j, Tendsto (fun t => flow η (-t) (m.level.incl (m.sphere i a))) atTop (𝓝 (m.low j))) ∨
      Tendsto (fun t => g (flow η (-t) (m.level.incl (m.sphere i a)))) atTop (𝓝 0) := by
  set y := m.level.incl (m.sphere i a) with hy
  have hfy : f y = m.value := m.value_incl _
  have hfI : f y ∈ Ioo (0 : ℝ) 1 := by
    rw [hfy]
    exact ⟨m.value_pos, m.value_lt_one⟩
  have hgI : g y ∈ Ioo (0 : ℝ) 1 := (apply_mem_Ioo_iff f g y).mp hfI
  have hhigh : m.high i ∈ f.criticalPoints :=
    (show m.high i ∈ ξ.criticalOfIndex (q + 3) from m.range_high ▸ mem_range_self i).1
  have hhighg : m.high i ∈ g.criticalPoints := hgc ▸ hhigh
  have hleft : y ∈ η.leftHandSet (m.high i) := by
    rw [leftHandSet_congr hηξ]
    have h : m.sphere i a ∈ range (m.sphere i) := mem_range_self a
    rwa [m.range_sphere] at h
  have hfwd := (mem_leftHandSet_iff η hgI hhighg).mp hleft
  have hyc : y ∉ g.criticalPoints := by
    intro h
    have e : (fun t => flow η t y) = fun _ => y :=
      funext fun t => η.speedFlow.apply_critical h t
    rw [e] at hfwd
    have e' : y = m.high i := tendsto_nhds_unique tendsto_const_nhds hfwd
    have h' := m.lt_apply_high i
    rw [← e', hfy] at h'
    exact h'.false
  have hg34 : g y < 3 / 4 := by
    have h₁ : g (flow η 1 y) ≤ g (m.high i) :=
      ge_of_tendsto ((g.contMDiff.continuous.tendsto _).comp hfwd)
        ((eventually_ge_atTop (1 : ℝ)).mono fun t ht => monotone_value_flow η y ht)
    have h₂ : g y < g (flow η 1 y) := by
      have h := strictMono_value_flow η hgI hyc (show (0 : ℝ) < 1 from one_pos)
      simpa using h
    rw [ghigh] at h₁
    linarith
  rcases tendsto_criticalPoint_or_tendsto_zero η hgI with ⟨w, hw, ht⟩ | ht
  · have h₁ : g w ≤ g y := by
      refine le_of_tendsto ((g.contMDiff.continuous.tendsto w).comp ht)
        ((eventually_le_atBot (0 : ℝ)).mono fun t ht' => ?_)
      simpa using monotone_value_flow η y ht'
    rcases hcritv w hw with ⟨⟨j, rfl⟩, -⟩ | ⟨-, h⟩ | ⟨l, hl, -, -, h⟩
    · exact Or.inl ⟨j, ht.comp tendsto_neg_atTop_atBot⟩
    · linarith
    · have h₂ : (12 : ℝ) ≤ (l : ℝ) + 8 := by
        have : (4 : ℝ) ≤ l := by exact_mod_cast (show 4 ≤ l by omega)
        linarith
      have h₃ := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 12) h₂
      linarith
  · exact Or.inr (ht.comp tendsto_neg_atTop_atBot)

theorem exists_low_time (m : Marking ξ q s α β x) {g : c.MorseFunction} (η : g.GradientLikeField)
    (hηξ : η.toFun = ξ.toFun) (hgc : g.criticalPoints = f.criticalPoints)
    (ghigh : ∀ i, g (m.high i) = 3 / 4)
    (hcritv : ∀ y ∈ g.criticalPoints, (y ∈ range m.low ∧ g y = 1 / 4) ∨
      (y ∈ range m.high ∧ g y = 3 / 4) ∨
      ∃ l, q + 4 ≤ l ∧ l ≤ k + 2 ∧ y ∈ η.criticalOfIndex l ∧ g y = 1 - 1 / ((l : ℝ) + 8))
    (L : LevelCharts η (1 / 4) (ULift.{u} (Fin β))) (hL : ∀ j, L.point j = m.low j.down)
    (hε : L.ε < 1 / 32) :
    ∃ T₀ : ℝ, ∀ T ≥ T₀, ∀ (i : Fin α) (a : HandleSphere (q + 3)),
      L.lowered (flow η (-T) (m.level.incl (m.sphere i a))) < 1 / 4 - L.ε := by
  have hpos := L.pos
  have key : ∀ i : Fin α, ∀ᶠ t in atTop, ∀ a : HandleSphere (q + 3),
      L.lowered (flow η (-t) (m.level.incl (m.sphere i a))) < 1 / 4 - L.ε := by
    intro i
    refine eventually_forall_of_monotone
      (fun t => {a : HandleSphere (q + 3) |
        L.lowered (flow η (-t) (m.level.incl (m.sphere i a))) < 1 / 4 - L.ε})
      (fun t => ?_) (fun s t _ hst a ha => ?_) fun a => ?_
    · exact isOpen_lt (L.contMDiff_lowered.continuous.comp
        ((continuous_flow_point η (-t)).comp (m.continuous_incl_sphere i))) continuous_const
    · exact (lowered_flow_monotone η L _ (neg_le_neg hst)).trans_lt ha
    rcases tendsto_level_sphere m η hηξ hgc ghigh hcritv i a with ⟨j, ht⟩ | ht
    · have h := (L.contMDiff_lowered.continuous.tendsto _).comp ht
      have h' := L.lowered_point ⟨j⟩
      rw [hL] at h'
      exact h.eventually_lt_const h'
    · exact (ht.eventually_lt_const (show (0 : ℝ) < 1 / 4 - L.ε by linarith)).mono
        fun t ht' => (L.lowered_le _).trans_lt ht'
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.1 (eventually_all.2 key)
  exact ⟨T₀, hT₀⟩

theorem tendsto_belt (m : Marking ξ q s α β x) {g : c.MorseFunction} (η : g.GradientLikeField)
    (hηξ : η.toFun = ξ.toFun) (hlowg : ∀ j, m.low j ∈ g.criticalPoints) (j : Fin β)
    (p' : HandleSphere (s + 4)) :
    Tendsto (fun t => flow η (-t) (m.level.incl (m.belt j p'))) atTop (𝓝 (m.low j)) := by
  have hfI : f (m.level.incl (m.belt j p')) ∈ Ioo (0 : ℝ) 1 := by
    rw [m.value_incl]
    exact ⟨m.value_pos, m.value_lt_one⟩
  have hbelt : m.level.incl (m.belt j p') ∈ η.rightHandSet (m.low j) := by
    rw [rightHandSet_congr hηξ]
    have h : m.belt j p' ∈ range (m.belt j) := mem_range_self p'
    rwa [m.range_belt] at h
  exact ((mem_rightHandSet_iff η ((apply_mem_Ioo_iff f g _).mp hfI) (hlowg j)).mp hbelt).comp
    tendsto_neg_atTop_atBot

theorem exists_belt_deck (m : Marking ξ q s α β x) [ConnectedSpace c.total] {g : c.MorseFunction}
    (η : g.GradientLikeField) (hηξ : η.toFun = ξ.toFun)
    (hlowg : ∀ j, m.low j ∈ g.criticalPoints) (hP : ∀ y ∈ range m.low, g y = 1 / 4)
    (hp : IsQuotientCoveringMap (coverProj c x) (FundamentalGroup c.total x))
    (Φ : C(ℝ × PathCover x, PathCover x))
    (hΦp : ∀ t e, coverProj c x (Φ (t, e)) = flow η t (coverProj c x e)) (j : Fin β)
    {ε : ℝ} {χ : Model k (q + 2) → c.total} (hM : IsModel η χ (1 / 4) ε) (hχ0 : χ 0 = m.low j)
    (hopenχ : ∀ N ⊆ modelBall k (q + 2) ε, IsOpen N → IsOpen (χ '' N))
    (hinj : InjOn χ (modelBall k (q + 2) ε))
    (e : C(modelBall k (q + 2) ε, c.total)) (hopen : IsOpenEmbedding e)
    (hag : ∀ z : modelBall k (q + 2) ε, χ z.1 = e z)
    (t : C(modelBall k (q + 2) ε, PathCover x)) (ht : ∀ z, coverProj c x (t z) = e z)
    (Bl : C(HandleSphere (s + 4), PathCover x))
    (hBlp : ∀ a, coverProj c x (Bl a) = m.level.incl (m.belt j a)) :
    ∃ (d : FundamentalGroup c.total x) (t₁ : ℝ), ∀ t' ≥ t₁, ∀ p' : HandleSphere (s + 4),
      ∃ w : EuclideanSpace ℝ (Fin (k + 2 - (q + 2))),
        ∃ hw : ((0, w) : Model k (q + 2)) ∈ modelBall k (q + 2) ε, ‖w‖ ^ 2 < ε / 2 ∧
          χ (0, w) = flow η (-t') (m.level.incl (m.belt j p')) ∧
          Φ (-t', Bl p') = d • t ⟨(0, w), hw⟩ := by
  have := stronglyLocallyContractibleSpace_total c
  have hcov := hp.isCoveringMap
  have hpos := hM.pos
  have hbeltlim := tendsto_belt m η hηξ hlowg j
  have hbeltatt : ∀ p', m.level.incl (m.belt j p') ∈ attracted η (range m.low) := fun p' =>
    ⟨m.low j, mem_range_self j, hbeltlim p'⟩
  have hnear : ∀ᶠ t in atTop, ∀ p' : HandleSphere (s + 4),
      flow η (-t) (m.level.incl (m.belt j p')) ∈ χ '' nearSet k (q + 2) ε := by
    have ho : IsOpen (χ '' nearSet k (q + 2) ε) := hopenχ _ nearSet_subset isOpen_nearSet
    have h0 : m.low j ∈ χ '' nearSet k (q + 2) ε := ⟨0, zero_mem_nearSet hpos, hχ0⟩
    refine eventually_forall_of_monotone
      (fun t => {p' | flow η (-t) (m.level.incl (m.belt j p')) ∈ χ '' nearSet k (q + 2) ε})
      (fun t => ho.preimage ((continuous_flow_point η (-t)).comp (m.continuous_incl_belt j)))
      (fun s₀ t _ hst p' hp' => ?_) fun p' => (hbeltlim p').eventually_mem (ho.mem_nhds h0)
    obtain ⟨z, hz, hzy⟩ := hp'
    have hzatt : χ z ∈ attracted η (range m.low) := by
      rw [hzy, mem_attracted_flow]
      exact hbeltatt p'
    have hz1 : z.1 = 0 := hM.eq_zero_of_mem hP hz hzatt
    have h := hM.stays hopenχ hP hzatt (w := z.2) hz.2
      (by rw [show ((0, z.2) : Model k (q + 2)) = z from Prod.ext hz1.symm rfl])
      (sub_nonneg.2 hst)
    rw [hzy, flow_flow, show -(t - s₀) + -s₀ = -t by ring] at h
    exact h
  obtain ⟨t₁, ht₁⟩ := eventually_atTop.1 hnear
  let h : C(Ici t₁ × HandleSphere (s + 4), c.total) :=
    ⟨fun z => flow η (-(z.1 : ℝ)) (m.level.incl (m.belt j z.2)),
      (continuous_flow η).comp ((continuous_subtype_val.comp continuous_fst).neg.prodMk
        ((m.continuous_incl_belt j).comp continuous_snd))⟩
  have hr : ∀ z, h z ∈ range e := fun z => by
    obtain ⟨z', hz', he⟩ := ht₁ z.1 z.1.2 z.2
    exact ⟨⟨z', nearSet_subset hz'⟩, (hag ⟨z', nearSet_subset hz'⟩).symm.trans he⟩
  let E := hopen.isEmbedding.toHomeomorph
  let κ : C(Ici t₁ × HandleSphere (s + 4), modelBall k (q + 2) ε) :=
    ⟨fun z => E.symm ⟨h z, hr z⟩, E.symm.continuous.comp (h.continuous.subtype_mk hr)⟩
  have he : ∀ z, e (κ z) = h z := fun z => congrArg Subtype.val (E.apply_symm_apply ⟨h z, hr z⟩)
  have hκ : ∀ z, (κ z).1.1 = 0 ∧ ‖(κ z).1.2‖ ^ 2 < ε / 2 := by
    intro z
    obtain ⟨z', hz', hz⟩ := ht₁ z.1 z.1.2 z.2
    have e' : z' = (κ z).1 :=
      hinj (nearSet_subset hz') (κ z).2 (hz.trans ((he z).symm.trans (hag (κ z)).symm))
    have hatt : χ z' ∈ attracted η (range m.low) := by
      rw [hz, mem_attracted_flow]
      exact hbeltatt z.2
    rw [← e']
    exact ⟨hM.eq_zero_of_mem hP hz' hatt, hz'.2⟩
  let F₁ : C(Ici t₁ × HandleSphere (s + 4), PathCover x) :=
    ⟨fun z => Φ (-(z.1 : ℝ), Bl z.2),
      Φ.continuous.comp ((continuous_subtype_val.comp continuous_fst).neg.prodMk
        (Bl.continuous.comp continuous_snd))⟩
  let G₁ : C(Ici t₁ × HandleSphere (s + 4), PathCover x) := t.comp κ
  have hproj : ∀ z, coverProj c x (F₁ z) = coverProj c x (G₁ z) := fun z => by
    change coverProj c x (Φ (-(z.1 : ℝ), Bl z.2)) = coverProj c x (t (κ z))
    rw [hΦp, hBlp, ht, he]
    rfl
  have : PreconnectedSpace (Ici t₁) := Subtype.preconnectedSpace isPreconnected_Ici
  let z₀ : Ici t₁ × HandleSphere (s + 4) := (⟨t₁, le_rfl⟩, m.beltPoint)
  obtain ⟨d, hd⟩ := MulAction.mem_orbit_iff.mp (hp.apply_eq_iff_mem_orbit.mp (hproj z₀))
  have hall : (F₁ : Ici t₁ × HandleSphere (s + 4) → PathCover x) = fun z => d • G₁ z :=
    hcov.eq_of_comp_eq F₁.continuous (G₁.continuous.const_smul d) (funext fun z => by
      change coverProj c x (F₁ z) = coverProj c x (d • G₁ z)
      rw [coverProj_smul]
      exact hproj z) z₀ hd.symm
  refine ⟨d, t₁, fun t' ht' p' => ?_⟩
  let z : Ici t₁ × HandleSphere (s + 4) := (⟨t', ht'⟩, p')
  have e0 : ((0, (κ z).1.2) : Model k (q + 2)) = (κ z).1 := Prod.ext (hκ z).1.symm rfl
  have hw : ((0, (κ z).1.2) : Model k (q + 2)) ∈ modelBall k (q + 2) ε := e0 ▸ (κ z).2
  have e1 : (⟨(0, (κ z).1.2), hw⟩ : modelBall k (q + 2) ε) = κ z := Subtype.ext e0
  refine ⟨(κ z).1.2, hw, (hκ z).2, ?_, ?_⟩
  · rw [e0, hag]
    exact he z
  · rw [e1]
    exact congrFun hall z

end Novikov.SmoothCobordism.Slide.Inverse
