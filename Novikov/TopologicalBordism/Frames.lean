module

public import Novikov.TopologicalBordism.Orientation
public import Novikov.Microbundle.Basic

@[expose] public section

noncomputable section

open Set Topology Filter

namespace Novikov

variable {m k : ℕ} {L : Set (Fin (m + k) → ℝ)}

def FiberedFrame (ν : NormalMicrobundle L k)
    (p : ProductFrame (Subtype.val : L → Fin (m + k) → ℝ)) : Prop :=
  ∀ z, ∃ h : p.total z ∈ ν.total, ν.bundle.projection ⟨p.total z, h⟩ = p.base z.1

theorem exists_ball_embedding {d : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Fin d → ℝ) M] (x : M) {V : Set M} (hV : IsOpen V) (hx : x ∈ V) :
    ∃ g : (Fin d → ℝ) → M, IsOpenEmbedding g ∧ g 0 = x ∧ range g ⊆ V := by
  let c := chartAt (Fin d → ℝ) x
  have hxc : x ∈ c.source := mem_chart_source _ x
  have ho : IsOpen (c.target ∩ c.symm ⁻¹' V) := c.isOpen_inter_preimage_symm hV
  have h0 : c x ∈ c.target ∩ c.symm ⁻¹' V := by
    refine ⟨c.map_source hxc, ?_⟩
    rw [mem_preimage, c.left_inv hxc]
    exact hx
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp ho _ h0
  let b := OpenPartialHomeomorph.univBall (c x) r
  have hbs : b.source = univ := OpenPartialHomeomorph.univBall_source (c x) r
  have hbt : b.target = Metric.ball (c x) r := OpenPartialHomeomorph.univBall_target (c x) hr
  have hb0 : b 0 = c x := OpenPartialHomeomorph.univBall_apply_zero (c x) r
  have hbm (v : Fin d → ℝ) : b v ∈ c.target ∩ c.symm ⁻¹' V := by
    refine hsub ?_
    rw [← hbt]
    exact b.map_source (hbs ▸ mem_univ v)
  have hbe : IsOpenEmbedding b := b.isOpenEmbedding hbs
  have hg : IsOpenEmbedding fun v => c.symm (b v) := by
    refine .of_continuous_injective_isOpenMap
      (c.continuousOn_symm.comp_continuous hbe.continuous fun v => (hbm v).1)
      (fun v w h => hbe.injective (c.symm.injOn (hbm v).1 (hbm w).1 h)) fun W hW => ?_
    have e : (fun v => c.symm (b v)) '' W = c.symm '' (b '' W) := by
      rw [image_image]
    rw [e]
    refine c.symm.isOpen_image_of_subset_source (hbe.isOpenMap W hW) ?_
    rintro _ ⟨v, -, rfl⟩
    exact (hbm v).1
  refine ⟨_, hg, ?_, ?_⟩
  · rw [hb0, c.left_inv hxc]
  · rintro _ ⟨v, rfl⟩
    exact (hbm v).2

theorem exists_fiberedFrame [ChartedSpace (Fin m → ℝ) L] (ν : NormalMicrobundle L k)
    {W : Set L} (hW : IsOpen W) (x : L) (hxW : x ∈ W) :
    ∃ p : ProductFrame (Subtype.val : L → Fin (m + k) → ℝ),
      p.base 0 = x ∧ range p.base ⊆ W ∧ FiberedFrame ν p := by
  obtain ⟨e, hx, hp, hs⟩ := ν.bundle.localCoordinates x
  have hex : e (ν.bundle.sectionMap x) = (x, 0) := hs x hx
  have h0t : (x, (0 : Fin k → ℝ)) ∈ e.target := hex ▸ e.map_source hx
  have hsn : {y : L | ν.bundle.sectionMap y ∈ e.source} ∈ 𝓝 x :=
    (e.open_source.preimage ν.bundle.sectionMap.continuous).mem_nhds hx
  have hn : e.target ∩ ({y : L | ν.bundle.sectionMap y ∈ e.source} ×ˢ univ) ∈
      𝓝 (x, (0 : Fin k → ℝ)) :=
    Filter.inter_mem (e.open_target.mem_nhds h0t) (prod_mem_nhds hsn Filter.univ_mem)
  obtain ⟨V₁, hV₁, B₁, hB₁, hsub⟩ := mem_nhds_prod_iff.mp hn
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hB₁
  obtain ⟨V, hVsub, hVo, hxV⟩ := mem_nhds_iff.mp hV₁
  obtain ⟨g, hg, hg0, hgV⟩ := exists_ball_embedding (d := m) x (hVo.inter hW) ⟨hxV, hxW⟩
  have hgm (u : Fin m → ℝ) : g u ∈ V ∩ W := hgV (mem_range_self u)
  let β := OpenPartialHomeomorph.univBall (0 : Fin k → ℝ) r
  have hβs : β.source = univ := OpenPartialHomeomorph.univBall_source 0 r
  have hβ : IsOpenEmbedding β := β.isOpenEmbedding hβs
  have hβm (w : Fin k → ℝ) : β w ∈ B₁ := by
    refine hball ?_
    have h := β.map_source (hβs ▸ mem_univ w)
    rwa [OpenPartialHomeomorph.univBall_target 0 hr] at h
  have hβ0 : β 0 = 0 := OpenPartialHomeomorph.univBall_apply_zero 0 r
  have hmem (z : (Fin m → ℝ) × (Fin k → ℝ)) :
      (g z.1, β z.2) ∈ e.target ∧ ν.bundle.sectionMap (g z.1) ∈ e.source := by
    have h := hsub (show (g z.1, β z.2) ∈ V₁ ×ˢ B₁ from ⟨hVsub (hgm z.1).1, hβm z.2⟩)
    exact ⟨h.1, h.2.1⟩
  let t : (Fin m → ℝ) × (Fin k → ℝ) → Fin (m + k) → ℝ := fun z => (e.symm (g z.1, β z.2)).val
  have htc : Continuous t := continuous_subtype_val.comp
    (e.continuousOn_symm.comp_continuous
      ((hg.continuous.comp continuous_fst).prodMk (hβ.continuous.comp continuous_snd))
      fun z => (hmem z).1)
  have hti : Function.Injective t := by
    intro a b h
    have h' := e.symm.injOn (hmem a).1 (hmem b).1 (Subtype.ext h)
    exact Prod.ext (hg.injective (congrArg Prod.fst h' :)) (hβ.injective (congrArg Prod.snd h' :))
  have hto : IsOpenMap t := by
    intro O hO
    have h := OAI.GeometricTopology.InvarianceOfDomain.open_eqdim
      (show Module.finrank ℝ ((Fin m → ℝ) × (Fin k → ℝ)) = Module.finrank ℝ (Fin (m + k) → ℝ) by
        rw [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_fin_fun,
          Module.finrank_fin_fun]) htc.continuousOn hti.injOn hO
    exact h
  have h0 (u : Fin m → ℝ) : t (u, 0) = (g u).val := by
    have hu := (hmem (u, 0)).2
    have e₁ : e.symm (g u, β 0) = ν.bundle.sectionMap (g u) := by
      rw [hβ0, ← hs _ hu, e.left_inv hu]
    change (e.symm (g u, β 0)).val = _
    rw [e₁]
    exact ν.section_eq _
  refine ⟨⟨g, hg, t, .of_continuous_injective_isOpenMap htc hti hto, h0⟩, hg0,
    fun y hy => ?_, fun z => ?_⟩
  · obtain ⟨u, rfl⟩ := hy
    exact (hgm u).2
  · refine ⟨(e.symm (g z.1, β z.2)).property, ?_⟩
    change ν.bundle.projection (e.symm (g z.1, β z.2)) = g z.1
    rw [← hp _ (e.map_target (hmem z).1), e.right_inv (hmem z).1]

def ProductFrame.reparametrize {L : Type} [TopologicalSpace L] {ι : L → Fin (m + k) → ℝ}
    (p : ProductFrame ι) (a : (Fin m → ℝ) → (Fin m → ℝ)) (ha : IsOpenEmbedding a)
    (b : (Fin k → ℝ) → (Fin k → ℝ)) (hb : IsOpenEmbedding b) (hb0 : b 0 = 0) :
    ProductFrame ι where
  base u := p.base (a u)
  isOpenEmbedding_base := p.isOpenEmbedding_base.comp ha
  total z := p.total (a z.1, b z.2)
  isOpenEmbedding_total := p.isOpenEmbedding_total.comp (ha.prodMap hb)
  total_zero u := by
    change p.total (a u, b 0) = _
    rw [hb0]
    exact p.total_zero _

theorem exists_transition (ν : NormalMicrobundle L k)
    {p q : ProductFrame (Subtype.val : L → Fin (m + k) → ℝ)} (hp : FiberedFrame ν p)
    (hq : FiberedFrame ν q) {u u' : Fin m → ℝ} (h : p.base u = q.base u') :
    ∃ (τ : C(Fin m → ℝ, Fin m → ℝ)) (γ : C((Fin m → ℝ) × (Fin k → ℝ), Fin k → ℝ)),
      τ 0 = 0 ∧ PunctureMap τ ∧ PunctureMap (fiberSlice γ 0) ∧
      (∀ᶠ v in 𝓝 0, p.base (u + v) = q.base (u' + τ v)) ∧
      ∀ᶠ z in 𝓝 0, p.total (u + z.1, z.2) = q.total (u' + τ z.1, γ z) := by
  let T := p.isOpenEmbedding_total.toOpenPartialHomeomorph p.total
  let S := q.isOpenEmbedding_total.toOpenPartialHomeomorph q.total
  have hpt : p.total (u, 0) = q.total (u', 0) := by
    rw [p.total_zero, q.total_zero, h]
  have ho : IsOpen (p.total ⁻¹' range q.total) :=
    q.isOpenEmbedding_total.isOpen_range.preimage p.isOpenEmbedding_total.continuous
  have h0 : (u, (0 : Fin k → ℝ)) ∈ p.total ⁻¹' range q.total := ⟨(u', 0), hpt.symm⟩
  obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds h0)
  let ρm := ballRetraction m r hr
  let ρk := ballRetraction k r hr
  have hmem (v : Fin m → ℝ) (w : Fin k → ℝ) :
      (u + ρm v, ρk w) ∈ p.total ⁻¹' range q.total := by
    refine hsub ?_
    rw [Metric.mem_closedBall, Prod.dist_eq]
    refine max_le ?_ ?_
    · rw [dist_eq_norm, add_sub_cancel_left]
      exact norm_ballRetraction_le hr v
    · rw [dist_zero_right]
      exact norm_ballRetraction_le hr w
  let inv : (Fin (m + k) → ℝ) → (Fin m → ℝ) × (Fin k → ℝ) :=
    (q.isOpenEmbedding_total.toOpenPartialHomeomorph q.total).symm
  have hinv (z : (Fin m → ℝ) × (Fin k → ℝ)) : inv (q.total z) = z :=
    q.isOpenEmbedding_total.toOpenPartialHomeomorph_left_inv q.total
  have hright (y : Fin (m + k) → ℝ) (hy : y ∈ range q.total) : q.total (inv y) = y := by
    obtain ⟨z, rfl⟩ := hy
    rw [hinv]
  have hinvc : ContinuousOn inv (range q.total) := by
    have h := (q.isOpenEmbedding_total.toOpenPartialHomeomorph q.total).continuousOn_symm
    rwa [q.isOpenEmbedding_total.toOpenPartialHomeomorph_target] at h
  let A : (Fin m → ℝ) × (Fin k → ℝ) → (Fin m → ℝ) × (Fin k → ℝ) :=
    fun z => inv (p.total (u + ρm z.1, ρk z.2))
  have hAc : Continuous A :=
    hinvc.comp_continuous (p.isOpenEmbedding_total.continuous.comp
      ((continuous_const.add (ρm.continuous.comp continuous_fst)).prodMk
        (ρk.continuous.comp continuous_snd))) fun z => hmem z.1 z.2
  have hA (z : (Fin m → ℝ) × (Fin k → ℝ)) :
      q.total (A z) = p.total (u + ρm z.1, ρk z.2) := hright _ (hmem z.1 z.2)
  have hbase (z : (Fin m → ℝ) × (Fin k → ℝ)) : q.base (A z).1 = p.base (u + ρm z.1) := by
    obtain ⟨h₁, e₁⟩ := hq (A z)
    obtain ⟨h₂, e₂⟩ := hp (u + ρm z.1, ρk z.2)
    have e : (⟨q.total (A z), h₁⟩ : ν.total) = ⟨p.total (u + ρm z.1, ρk z.2), h₂⟩ :=
      Subtype.ext (hA z)
    rw [← e₁, e, e₂]
  have hρ0 (n : ℕ) : ballRetraction n r hr 0 = 0 :=
    ballRetraction_of_norm_le hr (by rw [norm_zero]; exact hr.le)
  let τ : C(Fin m → ℝ, Fin m → ℝ) :=
    ⟨fun v => (A (v, 0)).1 - u', (continuous_fst.comp (hAc.comp
      (continuous_id.prodMk continuous_const))).sub continuous_const⟩
  let γ : C((Fin m → ℝ) × (Fin k → ℝ), Fin k → ℝ) :=
    ⟨fun z => (A z).2, continuous_snd.comp hAc⟩
  have hfirst (v : Fin m → ℝ) (w : Fin k → ℝ) : (A (v, w)).1 = u' + τ v := by
    have e : (A (v, w)).1 = (A (v, 0)).1 :=
      q.isOpenEmbedding_base.injective ((hbase (v, w)).trans (hbase (v, 0)).symm)
    change (A (v, w)).1 = u' + ((A (v, 0)).1 - u')
    rw [e, add_sub_cancel]
  have hA0 : A (0, 0) = (u', 0) := by
    refine q.isOpenEmbedding_total.injective ((hA (0, 0)).trans ?_)
    change p.total (u + ρm 0, ρk 0) = _
    rw [show ρm 0 = 0 from hρ0 m, show ρk 0 = 0 from hρ0 k, add_zero]
    exact hpt
  have hτ0 : τ 0 = 0 := by
    change (A (0, 0)).1 - u' = 0
    rw [hA0, sub_self]
  refine ⟨τ, γ, hτ0, fun v hv e => hv ?_, fun w hw e => hw ?_, ?_, ?_⟩
  · have e1 : (A (v, 0)).1 = u' := sub_eq_zero.mp e
    have e2 : p.base (u + ρm v) = p.base u := by
      rw [← hbase (v, 0), e1, h]
    have e3 := p.isOpenEmbedding_base.injective e2
    by_contra hv'
    exact punctureMap_ballRetraction m r hr hv' (add_eq_left.mp e3)
  · change γ (0, w) = 0 at e
    have e1 : (A (0, w)).1 = u' := by
      rw [hfirst, hτ0, add_zero]
    have e2 : A (0, w) = (u', 0) := Prod.ext e1 e
    have e3 := (hA (0, w)).symm.trans (congrArg q.total e2)
    rw [← hpt] at e3
    have e4 : ρk w = 0 := congrArg Prod.snd (p.isOpenEmbedding_total.injective e3)
    by_contra hw'
    exact punctureMap_ballRetraction k r hr hw' e4
  · refine Metric.nhds_basis_closedBall.eventually_iff.mpr ⟨r, hr, fun v hv => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hv
    have e : ρm v = v := ballRetraction_of_norm_le hr hv
    rw [← hfirst v 0, hbase (v, 0), e]
  · refine Metric.nhds_basis_closedBall.eventually_iff.mpr ⟨r, hr, fun z hz => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff] at hz
    have e1 : ρm z.1 = z.1 := ballRetraction_of_norm_le hr hz.1
    have e2 : ρk z.2 = z.2 := ballRetraction_of_norm_le hr hz.2
    have e := hA z
    rw [e1, e2] at e
    rw [← e]
    exact congrArg q.total (Prod.ext (hfirst z.1 z.2) rfl)

end Novikov
