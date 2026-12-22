module

public import Novikov.SmoothCobordism.Slide.Eliminate.One.Cover
public import Novikov.SmoothCobordism.Slide.Eliminate.One.Orbits
public import Novikov.SmoothCobordism.Slide.Eliminate.One.Perturb
public import Novikov.SmoothCobordism.Slide.Interior
public import Novikov.SmoothCobordism.Slide.Ordered
public import Novikov.SmoothCobordism.Rearrange.Values

@[expose] public section

noncomputable section

open Set Function Filter Metric Topology TopologicalSpace Module
open scoped Manifold ContDiff unitInterval

namespace Novikov.SmoothCobordism.Slide

open RelativeCobordism RelativeCobordism.MorseFunction
  RelativeCobordism.MorseFunction.GradientLikeField Rearrange Level LevelGroup

universe u

variable {k : ℕ} {V V' : CompactManifold.{u} (manifoldModel (k + 1))}
  {B : CompactManifold.{u} (closedModel k)} {c : RelativeCobordism V V' B} {g : c.MorseFunction}

theorem exists_levelLift (η : g.GradientLikeField) {a : ℝ} (L : g.Level a)
    (ha : a ∈ Ioo (0 : ℝ) 1) (hreg : ∀ r ∈ g.criticalPoints, g r ≠ a)
    {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {J : ModelWithCorners ℝ E H} [TopologicalSpace N] [ChartedSpace H N] {F : N → c.total}
    (hF : ContMDiff J (cobordismModel (k + 1)) ∞ F) (hm : ∀ x, F x ∈ levelSet g a) :
    ∃ F' : N → L.manifold, ContMDiff J (manifoldModel (k + 1)) ∞ F' ∧
      (∀ x, L.incl (F' x) = F x) ∧
      ∀ x, F' x ∈ (manifoldModel (k + 1)).interior L.manifold := by
  set e := levelHomeo η L ha hreg with he
  refine ⟨fun x => (e.symm ⟨F x, hm x⟩).val, ?_,
    fun x => incl_levelHomeo_symm η L ha hreg _, fun x => ManifoldInterior.val_mem _⟩
  refine UnitField.contMDiff_of_comp_isSmoothEmbedding L.isSmoothEmbedding ?_
  have h : (L.incl ∘ fun x => (e.symm ⟨F x, hm x⟩).val) = F :=
    funext fun x => incl_levelHomeo_symm η L ha hreg _
  rw [h]
  exact hF

theorem flow_eq_of_eqOn_band (η η' : g.GradientLikeField) {a b : ℝ}
    (heq : EqOn (fun x => (η'.toFun x : (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)))
      (fun x => η.toFun x) (g ⁻¹' Ioo a b)ᶜ) {u : c.total} (t : ℝ)
    (hu : ∀ τ ∈ uIcc 0 t, g (flow η τ u) ∉ Ioo a b) : flow η' t u = flow η t u := by
  refine flow_eq_of_field_eq η η' (C := g ⁻¹' Ioo a b) (fun y hy => ?_) t hu
  change speed (g y) • η'.toFun y = speed (g y) • η.toFun y
  exact congrArg (fun v => speed (g y) • v) (heq hy)

theorem exists_value_flow {ζ : g.GradientLikeField} {x : c.total} {a : ℝ} {s t : ℝ}
    (hs : g (flow ζ s x) ≤ a) (ht : a ≤ g (flow ζ t x)) : ∃ r, g (flow ζ r x) = a := by
  have hc : Continuous fun r => g (flow ζ r x) :=
    g.contMDiff.continuous.comp (continuous_iff_continuousAt.2 fun r =>
      ContinuousAt.comp (g := fun z : ℝ × c.total => flow ζ z.1 z.2) (f := fun r => (r, x))
        (continuous_flow ζ).continuousAt (continuousAt_id.prodMk continuousAt_const))
  exact intermediate_value_univ s t hc ⟨hs, ht⟩

theorem exists_move_circle [ConnectedSpace c.total] (hk : 4 ≤ k) (η : g.GradientLikeField)
    (hη : η.IsOrdered) {Q : c.total} (hQ : Q ∈ η.criticalOfIndex 2) (hgQ : 11 / 16 < g Q)
    (hband : ∀ r ∈ g.criticalPoints, g r ∉ Icc (5 / 8 : ℝ) (11 / 16))
    (hlow : ∀ r (hr : r ∈ g.criticalPoints), g r < 5 / 8 → η.index r hr ≤ 2)
    (hhigh : ∀ r (hr : r ∈ g.criticalPoints), 5 / 8 < g r → 2 ≤ η.index r hr)
    (honly : ∀ r ∈ η.criticalOfIndex 2, 5 / 8 < g r → r = Q)
    (L : g.Level (5 / 8)) (T : HandleSphere 2 → L.manifold)
    (hT : Manifold.IsSmoothEmbedding (𝓡 1) (manifoldModel (k + 1)) ∞ T)
    (hTr : range T = L.incl ⁻¹' η.leftHandSet Q)
    (hTi : range T ⊆ (manifoldModel (k + 1)).interior L.manifold)
    {γ : HandleSphere 2 → c.total} (hγs : ContMDiff (𝓡 1) (cobordismModel (k + 1)) ∞ γ)
    (hγi : Injective γ)
    (hγd : ∀ θ, Injective (mfderiv (𝓡 1) (cobordismModel (k + 1)) γ θ))
    (hγl : ∀ θ, γ θ ∈ levelSet g (5 / 8))
    (hTl : ∀ θ, L.incl (T θ) ∈ levelSet g (5 / 8))
    (hom : (⟨fun θ => (⟨L.incl (T θ), hTl θ⟩ : levelSet g (5 / 8)),
        (L.isSmoothEmbedding.isEmbedding.continuous.comp
          hT.isEmbedding.continuous).subtype_mk _⟩ : C(HandleSphere 2, levelSet g (5 / 8))).Homotopic
      ⟨fun θ => ⟨γ θ, hγl θ⟩, hγs.continuous.subtype_mk _⟩)
    (hmiss : ∀ θ, ∀ p ∈ η.criticalOfIndex 2, g p < 5 / 8 → γ θ ∉ η.rightHandSet p) :
    ∃ η' : g.GradientLikeField, η'.IsOrdered ∧
      (∀ l, η'.criticalOfIndex l = η.criticalOfIndex l) ∧
      EqOn (fun x => (η'.toFun x : (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)))
        (fun x => η.toFun x) (g ⁻¹' Ioo (5 / 8) (11 / 16))ᶜ ∧
      (∀ θ, γ θ ∈ η'.leftHandSet Q) ∧
      ∀ u ∈ levelSet g (5 / 8), u ∈ η'.leftHandSet Q → ∃ θ, u = γ θ := by
  classical
  have hI : (5 / 8 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  have hreg : ∀ r ∈ g.criticalPoints, g r ≠ 5 / 8 := fun r hr e =>
    hband r hr ⟨e.ge, e.le.trans (by norm_num)⟩
  set e := levelHomeo η L hI hreg with he
  obtain ⟨Gm, hGms, hGmv, hGmi⟩ := exists_levelLift η L hI hreg hγs hγl
  set G : HandleSphere 2 → LevelInt L := fun θ => ManifoldInterior.mk (Gm θ) (hGmi θ) with hG
  set T' : HandleSphere 2 → LevelInt L := fun θ =>
    ManifoldInterior.mk (T θ) (hTi (mem_range_self θ)) with hT'
  have hGs : ContMDiff (𝓡 1) 𝓘(ℝ, Fin (k + 1) → ℝ) ∞ G := fun θ =>
    ManifoldInterior.contMDiffAt_iff_val.2 (hGms θ)
  have hT's : ContMDiff (𝓡 1) 𝓘(ℝ, Fin (k + 1) → ℝ) ∞ T' := fun θ =>
    ManifoldInterior.contMDiffAt_iff_val.2 (hT.contMDiff θ)
  have hT'i : Injective T' := fun s t h =>
    hT.isEmbedding.injective (congrArg ManifoldInterior.val h)
  have hGi : Injective G := fun s t h => by
    have h1 : Gm s = Gm t := congrArg ManifoldInterior.val h
    exact hγi (by rw [← hGmv s, ← hGmv t, h1])
  have hval : ∀ (F : HandleSphere 2 → LevelInt L),
      ContMDiff (𝓡 1) 𝓘(ℝ, Fin (k + 1) → ℝ) ∞ F → ∀ θ,
      Injective (mfderiv (𝓡 1) (manifoldModel (k + 1)) (ManifoldInterior.val ∘ F) θ) →
      Injective (mfderiv (𝓡 1) 𝓘(ℝ, Fin (k + 1) → ℝ) F θ) := by
    intro F hF θ h v w hvw
    have h1 := mfderiv_comp (I' := 𝓘(ℝ, Fin (k + 1) → ℝ))
      (I'' := manifoldModel (k + 1)) θ (g := ManifoldInterior.val) (f := F)
      (ManifoldInterior.contMDiff_val.mdifferentiableAt (by simp))
      (hF.mdifferentiableAt (by simp))
    refine h ?_
    exact (DFunLike.congr_fun h1 v).trans ((congrArg (mfderiv 𝓘(ℝ, Fin (k + 1) → ℝ)
      (manifoldModel (k + 1)) ManifoldInterior.val (F θ)) hvw).trans (DFunLike.congr_fun h1 w).symm)
  have hT'd : ∀ θ, Injective (mfderiv (𝓡 1) 𝓘(ℝ, Fin (k + 1) → ℝ) T' θ) := fun θ =>
    hval T' hT's θ ((hT.isImmersion.isImmersionOfComplement_complement θ).mfderiv_injective
      (by simp))
  have hGd : ∀ θ, Injective (mfderiv (𝓡 1) 𝓘(ℝ, Fin (k + 1) → ℝ) G θ) := by
    intro θ
    refine hval G hGs θ fun v w hvw => ?_
    have h1 := mfderiv_comp (I' := manifoldModel (k + 1)) (I'' := cobordismModel (k + 1)) θ
      (g := L.incl) (f := Gm) (L.isSmoothEmbedding.contMDiff.mdifferentiableAt (by simp))
      (hGms.mdifferentiableAt (by simp))
    have h2 : L.incl ∘ Gm = γ := funext hGmv
    rw [h2] at h1
    refine hγd θ ?_
    exact (DFunLike.congr_fun h1 v).trans ((congrArg (mfderiv (manifoldModel (k + 1))
      (cobordismModel (k + 1)) L.incl (Gm θ)) hvw).trans (DFunLike.congr_fun h1 w).symm)
  have hTG : (⟨T', hT's.continuous⟩ : C(HandleSphere 2, LevelInt L)).Homotopic
      ⟨G, hGs.continuous⟩ := by
    have h := (ContinuousMap.Homotopic.refl (⟨e.symm, e.symm.continuous⟩ :
      C(levelSet g (5 / 8), LevelInt L))).comp hom
    have hinj : ∀ y y' : LevelInt L, L.incl y.val = L.incl y'.val → y = y' := fun y y' h =>
      ManifoldInterior.val_injective (L.isSmoothEmbedding.isEmbedding.injective h)
    convert h using 1
    · ext θ : 1
      exact hinj _ _ (incl_levelHomeo_symm η L hI hreg ⟨L.incl (T θ), hTl θ⟩).symm
    · ext θ : 1
      exact hinj _ _ ((hGmv θ).trans (incl_levelHomeo_symm η L hI hreg ⟨γ θ, hγl θ⟩).symm)
  have hdim : 4 < finrank ℝ (Fin (k + 1) → ℝ) := by
    rw [finrank_fin_fun]
    omega
  obtain ⟨F, hF, hF0, hFc, hF1⟩ := exists_isotopy_circle hdim hT's hGs hT'i hGi hT'd hGd hTG
  obtain ⟨Ψ, hΨ, hΨ0, hΨs, hΨv⟩ := exists_isotopy_extend F hF hF0 hFc
  obtain ⟨η', h1, h2, h3, h4⟩ := η.exists_field_of_isotopy (b := 11 / 16) L hI.1
    (by norm_num) (by norm_num) hband Ψ hΨ hΨ0 hΨs
  have hleft : L.incl ⁻¹' η'.leftHandSet Q = range Gm := by
    rw [h3 Q hQ.1 (by linarith), ← hTr, ← range_comp]
    refine congrArg range (funext fun θ => ?_)
    exact (hΨv 1 (T' θ)).trans (congrArg ManifoldInterior.val (hF1 θ))
  have hγQ : ∀ θ, γ θ ∈ η'.leftHandSet Q := fun θ => by
    have h : Gm θ ∈ L.incl ⁻¹' η'.leftHandSet Q := hleft ▸ mem_range_self θ
    rwa [mem_preimage, hGmv] at h
  have hsur : ∀ u ∈ levelSet g (5 / 8), ∃ y : L.manifold, L.incl y = u := fun u hu => by
    have h : u ∈ range L.incl := by
      rw [L.range_eq]
      exact hu.1
    exact h
  refine ⟨η', ?_, h2, h1, hγQ, fun u hu huQ => ?_⟩
  swap
  · obtain ⟨y, rfl⟩ := hsur u hu
    have h : y ∈ range Gm := hleft ▸ huQ
    obtain ⟨θ, rfl⟩ := h
    exact ⟨θ, hGmv θ⟩
  have hc' : ∀ r ∈ g.criticalPoints, ∀ i, r ∈ η.criticalOfIndex i → ∀ hr, η.index r hr = i := by
    rintro r - i ⟨_, h⟩ _
    exact h
  intro l m p q hp hq hne ⟨x, hxp, hxq⟩
  rw [h2] at hp hq
  have hpx : g p ≤ g x := η'.le_value_of_mem_rightHandSet hxp
  have hxq' : g x ≤ g q := η'.value_le_of_mem_leftHandSet hxq
  have hpI := mem_Ioo_of_mem_criticalPoints hp.1
  have hqI := mem_Ioo_of_mem_criticalPoints hq.1
  have hxI : g x ∈ Ioo (0 : ℝ) 1 := ⟨hpI.1.trans_le hpx, hxq'.trans_lt hqI.2⟩
  have hxp' := (mem_rightHandSet_iff η' hxI hp.1).1 hxp
  have hxq'' := (mem_leftHandSet_iff η' hxI hq.1).1 hxq
  have hplim : Tendsto (fun t => g (flow η' t x)) atBot (𝓝 (g p)) :=
    (g.contMDiff.continuous.tendsto p).comp hxp'
  have hqlim : Tendsto (fun t => g (flow η' t x)) atTop (𝓝 (g q)) :=
    (g.contMDiff.continuous.tendsto q).comp hxq''
  have hmono := monotone_value_flow η' x
  have hsame : (∀ t, g (flow η' t x) ∉ Ioo (5 / 8 : ℝ) (11 / 16)) → l < m := by
    intro hfree
    have hfl : ∀ t, flow η t x = flow η' t x := fun t =>
      flow_eq_of_eqOn_band η' η (fun y hy => (h1 hy).symm) t fun τ _ => hfree τ
    refine hη l m p q hp hq hne ⟨x, ?_, ?_⟩
    · exact (mem_rightHandSet_iff η hxI hp.1).2
        (hxp'.congr fun t => (hfl t).symm)
    · exact (mem_leftHandSet_iff η hxI hq.1).2
        (hxq''.congr fun t => (hfl t).symm)
  rcases lt_or_gt_of_ne (hreg q hq.1) with hq5 | hq5
  · refine hsame fun t ht => ?_
    have h5 := hmono.ge_of_tendsto hqlim t
    linarith [ht.1]
  rcases lt_or_gt_of_ne (hreg p hp.1) with hp5 | hp5
  swap
  · refine hsame fun t ht => ?_
    have h5 := hmono.le_of_tendsto hplim t
    have h6 : 11 / 16 < g p := by
      by_contra h
      exact hband p hp.1 ⟨hp5.le, not_lt.1 h⟩
    linarith [ht.2]
  by_contra hlm
  have hl2 : l ≤ 2 := by
    have := hlow p hp.1 hp5
    rw [hc' p hp.1 l hp] at this
    exact this
  have hm2 : 2 ≤ m := by
    have := hhigh q hq.1 hq5
    rw [hc' q hq.1 m hq] at this
    exact this
  have hl : l = 2 := by omega
  have hm : m = 2 := by omega
  subst hl hm
  obtain rfl : q = Q := honly q hq hq5
  obtain ⟨s, hs⟩ := (hplim.eventually (eventually_lt_nhds hp5)).exists
  obtain ⟨t, ht⟩ := (hqlim.eventually (eventually_gt_nhds hq5)).exists
  obtain ⟨r, hr⟩ := exists_value_flow hs.le ht.le
  have hup : flow η' r x ∈ η'.rightHandSet p :=
    (flow_mem_rightHandSet_iff (ξ := η') hxI hp.1 r).2 hxp
  have huq : flow η' r x ∈ η'.leftHandSet q :=
    (flow_mem_leftHandSet_iff (ξ := η') hxI hq.1 r).2 hxq
  have hul : flow η' r x ∈ levelSet g (5 / 8) :=
    ⟨hr, notMem_side_of_mem_trajectory η' hp.1 hq.1 (Or.inr (Or.inr ⟨hup, huq⟩))⟩
  obtain ⟨y, hy⟩ := hsur _ hul
  have hyG : y ∈ range Gm := hleft ▸ (show L.incl y ∈ η'.leftHandSet q from hy ▸ huq)
  obtain ⟨θ, rfl⟩ := hyG
  refine hmiss θ p hp hp5 ?_
  rw [← hGmv θ]
  have h : Gm θ ∈ L.incl ⁻¹' η'.rightHandSet p := by
    rw [mem_preimage, hy]
    exact hup
  rw [h4 p hp.1 hp5] at h
  exact h

end Novikov.SmoothCobordism.Slide
