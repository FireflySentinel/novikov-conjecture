module

public import Novikov.WallSurgery.Tori.CornerDataAux

@[expose] public section

noncomputable section

open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Tori

open _root_.Novikov.SmoothCobordism (closedModel CompactManifold BoundaryParametrization
  HandleSphere)
open _root_.Novikov.WallSurgery.Normal (exists_boundaryManifold)

variable {k n p : ℕ}

theorem exists_cornerData {k n : ℕ} {y y' : StructureRep k n} (c : Cobordism y y') (m : c.Marking)
    {p : ℕ}
    (B₁ : CompactManifold.{0} (closedModel (p + 1)))
    (P : CompactManifold.{0} (manifoldModel (p + 2)))
    (φ : c.data.2.manifold ≃ₘ⟮manifoldModel (k + 1 + n), manifoldModel (p + 2)⟯ P)
    (hφ : ∀ x, φ x ∈ (manifoldModel (p + 2)).boundary P ↔
      x ∈ (manifoldModel (k + 1 + n)).boundary c.data.2.manifold)
    (β₀ : BoundaryParametrization B₁ P) (V V' : CompactManifold.{0} (manifoldModel (p + 1)))
    (d : y.manifold ≃ₘ⟮manifoldModel (k + n), manifoldModel (p + 1)⟯ V)
    (d' : y'.manifold ≃ₘ⟮manifoldModel (k + n), manifoldModel (p + 1)⟯ V')
    (hd : ∀ q, d q ∈ (manifoldModel (p + 1)).boundary V ↔
      q ∈ (manifoldModel (k + n)).boundary y.manifold)
    (hd' : ∀ q, d' q ∈ (manifoldModel (p + 1)).boundary V' ↔
      q ∈ (manifoldModel (k + n)).boundary y'.manifold) :
    ∃ (B : CompactManifold.{0} (closedModel p)) (κ : B × EuclideanHalfSpace 1 → V)
      (κ' : B × EuclideanHalfSpace 1 → V') (Φ : B × ℝ → B₁) (jl : V → B₁) (ju : V' → B₁),
      (∀ x : B × EuclideanHalfSpace 1, x.2.1 0 < 1 / 2 →
        IsLocalDiffeomorphAt ((closedModel p).prod (𝓡∂ 1)) (manifoldModel (p + 1)) ∞ κ x) ∧
      (∀ x : B × EuclideanHalfSpace 1, x.2.1 0 < 1 / 2 →
        IsLocalDiffeomorphAt ((closedModel p).prod (𝓡∂ 1)) (manifoldModel (p + 1)) ∞ κ' x) ∧
      InjOn κ {x | x.2.1 0 < 1 / 2} ∧
      InjOn κ' {x | x.2.1 0 < 1 / 2} ∧
      range (fun b => κ (b, HomotopySphere.halfLine 0 le_rfl)) =
        (manifoldModel (p + 1)).boundary V ∧
      range (fun b => κ' (b, HomotopySphere.halfLine 0 le_rfl)) =
        (manifoldModel (p + 1)).boundary V' ∧
      Manifold.IsSmoothEmbedding (closedModel p) (manifoldModel (p + 1)) ∞
        (fun b => κ (b, HomotopySphere.halfLine 0 le_rfl)) ∧
      Manifold.IsSmoothEmbedding (closedModel p) (manifoldModel (p + 1)) ∞
        (fun b => κ' (b, HomotopySphere.halfLine 0 le_rfl)) ∧
      (∀ x : B × ℝ, |x.2| < 1 / 2 →
        IsLocalDiffeomorphAt ((closedModel p).prod 𝓘(ℝ, ℝ)) (closedModel (p + 1)) ∞ Φ x) ∧
      InjOn Φ {x | |x.2| < 1 / 2} ∧
      Continuous jl ∧
      Continuous ju ∧
      Injective jl ∧
      Injective ju ∧
      (∀ v ∉ (manifoldModel (p + 1)).boundary V,
        IsLocalDiffeomorphAt (manifoldModel (p + 1)) (closedModel (p + 1)) ∞ jl v) ∧
      (∀ v ∉ (manifoldModel (p + 1)).boundary V',
        IsLocalDiffeomorphAt (manifoldModel (p + 1)) (closedModel (p + 1)) ∞ ju v) ∧
      (∀ b h, h.1 0 < 1 / 4 → jl (κ (b, h)) = Φ (b, -(h.1 0))) ∧
      (∀ b h, h.1 0 < 1 / 4 → ju (κ' (b, h)) = Φ (b, h.1 0)) ∧
      (∀ z, z ∈ range jl ∨ z ∈ range ju) ∧
      (∀ v v', jl v = ju v' →
        ∃ b, v = κ (b, HomotopySphere.halfLine 0 le_rfl) ∧
          v' = κ' (b, HomotopySphere.halfLine 0 le_rfl)) ∧
      (∀ v, β₀ (jl v) = φ (m.lower (d.symm v))) ∧
      (∀ v, β₀ (ju v) = φ (m.upper (d'.symm v))) ∧
      (∀ b : B, ∃ a₀ : collarDomain k n ⊤,
        (∀ (a : collarDomain k n ⊤), a.1.1 = a₀.1.1 → a.1.2.1 = a₀.1.2.1 →
          (a.1.2.2 : ℝ) < 1 / 2 → ∀ h : EuclideanHalfSpace 1, h.1 0 = (a.1.2.2 : ℝ) →
            κ (b, h) = d (y.collar.toFun a) ∧ κ' (b, h) = d' (y'.collar.toFun a)) ∧
        ∀ (σ : ℝ) (hσ : |σ| < 1 / 2), β₀ (Φ (b, σ)) =
          φ (c.data.2.collar.toFun (bandPoint a₀.1.1 a₀.1.2.1 σ 0 hσ le_rfl zero_lt_one))) ∧
      (∀ a : collarDomain k n ⊤, (a.1.2.2 : ℝ) = 0 →
        ∃ b : B, κ (b, HomotopySphere.halfLine 0 le_rfl) = d (y.collar.toFun a) ∧
          κ' (b, HomotopySphere.halfLine 0 le_rfl) = d' (y'.collar.toFun a)) := by
  obtain ⟨B, ⟨C⟩⟩ := exists_cornerCoords y V d hd
  have hbd : ∀ z ∈ range β₀, φ.symm z ∈
      (manifoldModel (k + 1 + n)).boundary c.data.2.manifold := by
    intro z hz
    rw [← hφ, φ.apply_symm_apply, ← β₀.range_eq]
    exact hz
  have hbr : ∀ x ∈ (manifoldModel (k + 1 + n)).boundary c.data.2.manifold, φ x ∈ range β₀ := by
    intro x hx
    rw [β₀.range_eq]
    exact (hφ x).2 hx
  have hβi : Injective β₀ := β₀.isSmoothEmbedding.isEmbedding.injective
  have hΦ0 : ∀ (b : B) (σ : ℝ) (hσ : |σ| < 1 / 2), φ (cornerCollarPoint c C b σ hσ) ∈ range β₀ :=
    fun b σ hσ => hbr _ (cornerPoint_boundary c C b σ hσ)
  choose Φ0 hΦ0 using hΦ0
  have h0 : |(0 : ℝ)| < 1 / 2 := by norm_num
  set Φ : B × ℝ → B₁ := fun x => if h : |x.2| < 1 / 2 then Φ0 x.1 x.2 h else Φ0 x.1 0 h0 with hΦd
  have hΦ : ∀ (b : B) (σ : ℝ) (hσ : |σ| < 1 / 2),
      β₀ (Φ (b, σ)) = φ (cornerCollarPoint c C b σ hσ) := fun b σ hσ => by
    have e : Φ (b, σ) = Φ0 b σ hσ := dite_eq_left hσ
    rw [e, hΦ0]
  have hlm : ∀ v : V, φ (m.lower (d.symm v)) ∈ range β₀ := fun v => by
    have h : m.lower (d.symm v) ∈ lowerFace c.data.2 := m.range_lower ▸ mem_range_self _
    exact hbr _ h.1
  have hum : ∀ v : V', φ (m.upper (d'.symm v)) ∈ range β₀ := fun v => by
    have h : m.upper (d'.symm v) ∈ upperFace c.data.2 := m.range_upper ▸ mem_range_self _
    exact hbr _ h.1
  choose jl hjl using hlm
  choose ju hju using hum
  have hΦs : ∀ x₀ : B × ℝ, |x₀.2| < 1 / 2 →
      ContMDiffAt ((closedModel p).prod 𝓘(ℝ, ℝ)) (closedModel (p + 1)) ∞ Φ x₀ := by
    intro x₀ hx
    have hg : ContMDiffAt ((closedModel p).prod 𝓘(ℝ, ℝ)) (manifoldModel (k + 1 + n)) ∞
        (fun x => φ.symm (β₀ (Φ x))) x₀ := by
      refine contMDiffAt_cornerPoint c C hx _ ?_
      have h : ∀ᶠ x : B × ℝ in 𝓝 x₀, |x.2| < 1 / 2 :=
        continuous_snd.abs.continuousAt.eventually_lt_const hx
      refine h.mono fun x hx => ⟨hx, ?_⟩
      rw [hΦ x.1 x.2 hx, φ.symm_apply_apply]
    refine contMDiffAt_of_comp_isSmoothEmbedding β₀.isSmoothEmbedding
      (h := fun x => φ (φ.symm (β₀ (Φ x))))
      (Eventually.of_forall fun x => (φ.apply_symm_apply _).symm) ?_
    exact φ.contMDiff.contMDiffAt.comp x₀ hg
  have hjs : ContMDiff (manifoldModel (p + 1)) (closedModel (p + 1)) ∞ jl := fun v => by
    refine contMDiffAt_of_comp_isSmoothEmbedding β₀.isSmoothEmbedding
      (h := fun v => φ (m.lower (d.symm v))) (Eventually.of_forall hjl) ?_
    exact φ.contMDiff.contMDiffAt.comp v
      (m.isSmoothEmbedding_lower.contMDiff.contMDiffAt.comp v d.symm.contMDiff.contMDiffAt)
  have hus : ContMDiff (manifoldModel (p + 1)) (closedModel (p + 1)) ∞ ju := fun v => by
    refine contMDiffAt_of_comp_isSmoothEmbedding β₀.isSmoothEmbedding
      (h := fun v => φ (m.upper (d'.symm v))) (Eventually.of_forall hju) ?_
    exact φ.contMDiff.contMDiffAt.comp v
      (m.isSmoothEmbedding_upper.contMDiff.contMDiffAt.comp v d'.symm.contMDiff.contMDiffAt)
  have hmli : Injective m.lower := m.isSmoothEmbedding_lower.isEmbedding.injective
  have hmui : Injective m.upper := m.isSmoothEmbedding_upper.isEmbedding.injective
  set last : c.data.2.manifold → ℝ := fun x =>
    ((c.data.2.map x).1 : EuclideanSpace ℝ (Fin (k + 1))) (Fin.last k) with hlast
  have hlastc : Continuous last := (PiLp.continuous_apply 2 _ (Fin.last k)).comp
    (continuous_subtype_val.comp (continuous_fst.comp c.data.2.map.continuous))
  have hlow : ∀ x ∈ (manifoldModel (k + 1 + n)).boundary c.data.2.manifold, last x ≤ 0 →
      x ∈ range m.lower := by
    intro x hx h
    rw [m.range_lower]
    exact ⟨hx, c.data.2.norm_map x hx, h⟩
  have hupp : ∀ x ∈ (manifoldModel (k + 1 + n)).boundary c.data.2.manifold, 0 ≤ last x →
      x ∈ range m.upper := by
    intro x hx h
    rw [m.range_upper]
    exact ⟨hx, c.data.2.norm_map x hx, h⟩
  have hll : ∀ q : y.manifold, last (m.lower q) =
      -Real.cos (Real.pi / 2 * ‖((y.map q).1 : EuclideanSpace ℝ (Fin k))‖) := fun q => by
    change ((c.data.2.map (m.lower q)).1 : EuclideanSpace ℝ (Fin (k + 1))) (Fin.last k) = _
    rw [(m.map_lower q).1]
    simp [reflectedHemisphere]
  have hlu : ∀ q : y'.manifold, last (m.upper q) =
      Real.cos (Real.pi / 2 * ‖((y'.map q).1 : EuclideanSpace ℝ (Fin k))‖) := fun q => by
    change ((c.data.2.map (m.upper q)).1 : EuclideanSpace ℝ (Fin (k + 1))) (Fin.last k) = _
    rw [(m.map_upper q).1]
    simp [hemisphere]
  have hcos : ∀ r : ℝ, 0 ≤ r → r < 1 → 0 < Real.cos (Real.pi / 2 * r) := by
    intro r h0 h1
    have hp := Real.pi_pos
    refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩
    · have h₁ : 0 ≤ Real.pi / 2 * r := mul_nonneg (by linarith) h0
      linarith
    · have h₁ : Real.pi / 2 * r < Real.pi / 2 * 1 := mul_lt_mul_of_pos_left h1 (by linarith)
      linarith
  have hint : ∀ (z : StructureRep k n) (q : z.manifold),
      q ∉ (manifoldModel (k + n)).boundary z.manifold →
      ‖((z.map q).1 : EuclideanSpace ℝ (Fin k))‖ < 1 := by
    intro z q hq
    refine lt_of_le_of_ne (norm_coe_disc_le _) fun h => hq ?_
    obtain ⟨a, ha, haq⟩ := exists_collar_zero z h
    exact haq ▸ collar_boundary_of_eq_zero z.collar a ha
  have hjloc : ∀ v ∉ (manifoldModel (p + 1)).boundary V,
      IsLocalDiffeomorphAt (manifoldModel (p + 1)) (closedModel (p + 1)) ∞ jl v := by
    intro v hv
    set q₀ := d.symm v with hq₀
    have hq : q₀ ∉ (manifoldModel (k + n)).boundary y.manifold := fun h => hv (by
      have h' := (hd q₀).2 h
      rwa [hq₀, d.apply_symm_apply] at h')
    classical
    set ml : c.data.2.manifold → y.manifold := fun x =>
      if h : x ∈ range m.lower then h.choose else q₀ with hml
    have hml₁ : ∀ x ∈ range m.lower, m.lower (ml x) = x := fun x h => by
      have e : ml x = h.choose := dite_eq_left h
      rw [e]
      exact h.choose_spec
    set W : Set B₁ := {z | last (φ.symm (β₀ z)) < 0} with hW
    have hβc : Continuous fun z => φ.symm (β₀ z) :=
      φ.symm.continuous.comp β₀.isSmoothEmbedding.isEmbedding.continuous
    have hWo : IsOpen W := isOpen_lt (hlastc.comp hβc) continuous_const
    have hWr : ∀ z ∈ W, φ.symm (β₀ z) ∈ range m.lower := fun z hz =>
      hlow _ (hbd _ (mem_range_self z)) (le_of_lt hz)
    have hvW : jl v ∈ W := by
      change last (φ.symm (β₀ (jl v))) < 0
      rw [hjl, φ.symm_apply_apply, hll, neg_lt_zero]
      exact hcos _ (norm_nonneg _) (hint y q₀ hq)
    refine isLocalDiffeomorphAt_of_germ (g := fun z => d (ml (φ.symm (β₀ z))))
      (Eventually.of_forall fun w => hjs w) ?_ (Eventually.of_forall fun w => ?_) ?_
    · filter_upwards [hWo.mem_nhds hvW] with z hz
      have h : ContMDiffAt (closedModel (p + 1)) (manifoldModel (k + n)) ∞
          (fun z => ml (φ.symm (β₀ z))) z := by
        refine contMDiffAt_of_comp_isSmoothEmbedding m.isSmoothEmbedding_lower
          (h := fun z => φ.symm (β₀ z)) ?_ ?_
        · filter_upwards [hWo.mem_nhds hz] with w hw
          exact hml₁ _ (hWr w hw)
        · exact φ.symm.contMDiff.contMDiffAt.comp z β₀.isSmoothEmbedding.contMDiff.contMDiffAt
      exact d.contMDiff.contMDiffAt.comp z h
    · have e : φ.symm (β₀ (jl w)) = m.lower (d.symm w) := by rw [hjl, φ.symm_apply_apply]
      change d (ml (φ.symm (β₀ (jl w)))) = w
      have h : ml (m.lower (d.symm w)) = d.symm w := hmli (hml₁ _ (mem_range_self _))
      rw [e, h, d.apply_symm_apply]
    · filter_upwards [hWo.mem_nhds hvW] with z hz
      refine hβi ?_
      rw [hjl, d.symm_apply_apply, hml₁ _ (hWr z hz), φ.apply_symm_apply]
  have huloc : ∀ v ∉ (manifoldModel (p + 1)).boundary V',
      IsLocalDiffeomorphAt (manifoldModel (p + 1)) (closedModel (p + 1)) ∞ ju v := by
    intro v hv
    set q₀ := d'.symm v with hq₀
    have hq : q₀ ∉ (manifoldModel (k + n)).boundary y'.manifold := fun h => hv (by
      have h' := (hd' q₀).2 h
      rwa [hq₀, d'.apply_symm_apply] at h')
    classical
    set ml : c.data.2.manifold → y'.manifold := fun x =>
      if h : x ∈ range m.upper then h.choose else q₀ with hml
    have hml₁ : ∀ x ∈ range m.upper, m.upper (ml x) = x := fun x h => by
      have e : ml x = h.choose := dite_eq_left h
      rw [e]
      exact h.choose_spec
    set W : Set B₁ := {z | 0 < last (φ.symm (β₀ z))} with hW
    have hβc : Continuous fun z => φ.symm (β₀ z) :=
      φ.symm.continuous.comp β₀.isSmoothEmbedding.isEmbedding.continuous
    have hWo : IsOpen W := isOpen_lt continuous_const (hlastc.comp hβc)
    have hWr : ∀ z ∈ W, φ.symm (β₀ z) ∈ range m.upper := fun z hz =>
      hupp _ (hbd _ (mem_range_self z)) (le_of_lt hz)
    have hvW : ju v ∈ W := by
      change 0 < last (φ.symm (β₀ (ju v)))
      rw [hju, φ.symm_apply_apply, hlu]
      exact hcos _ (norm_nonneg _) (hint y' q₀ hq)
    refine isLocalDiffeomorphAt_of_germ (g := fun z => d' (ml (φ.symm (β₀ z))))
      (Eventually.of_forall fun w => hus w) ?_ (Eventually.of_forall fun w => ?_) ?_
    · filter_upwards [hWo.mem_nhds hvW] with z hz
      have h : ContMDiffAt (closedModel (p + 1)) (manifoldModel (k + n)) ∞
          (fun z => ml (φ.symm (β₀ z))) z := by
        refine contMDiffAt_of_comp_isSmoothEmbedding m.isSmoothEmbedding_upper
          (h := fun z => φ.symm (β₀ z)) ?_ ?_
        · filter_upwards [hWo.mem_nhds hz] with w hw
          exact hml₁ _ (hWr w hw)
        · exact φ.symm.contMDiff.contMDiffAt.comp z β₀.isSmoothEmbedding.contMDiff.contMDiffAt
      exact d'.contMDiff.contMDiffAt.comp z h
    · have e : φ.symm (β₀ (ju w)) = m.upper (d'.symm w) := by rw [hju, φ.symm_apply_apply]
      change d' (ml (φ.symm (β₀ (ju w)))) = w
      have h : ml (m.upper (d'.symm w)) = d'.symm w := hmui (hml₁ _ (mem_range_self _))
      rw [e, h, d'.apply_symm_apply]
    · filter_upwards [hWo.mem_nhds hvW] with z hz
      refine hβi ?_
      rw [hju, d'.symm_apply_apply, hml₁ _ (hWr z hz), φ.apply_symm_apply]
  have hΦloc : ∀ x₀ : B × ℝ, |x₀.2| < 1 / 2 → IsLocalDiffeomorphAt
      ((closedModel p).prod 𝓘(ℝ, ℝ)) (closedModel (p + 1)) ∞ Φ x₀ := by
    intro x₀ hx
    set F₀ := bandPoint (C.pt x₀.1).1.1 (C.pt x₀.1).1.2.1 x₀.2 0 hx le_rfl zero_lt_one with hF₀
    have hcol := c.data.2.collar.isLocalDiffeomorph F₀
    set L := hcol.localInverse with hL
    set w : B₁ → c.data.2.manifold := fun z => φ.symm (β₀ z) with hw
    have hws : ContMDiff (closedModel (p + 1)) (manifoldModel (k + 1 + n)) ∞ w :=
      φ.symm.contMDiff.comp β₀.isSmoothEmbedding.contMDiff
    have hw₀ : w (Φ x₀) = c.data.2.collar.toFun F₀ := by
      change φ.symm (β₀ (Φ (x₀.1, x₀.2))) = _
      rw [hΦ x₀.1 x₀.2 hx, φ.symm_apply_apply]
      rfl
    have ht : Tendsto w (𝓝 (Φ x₀)) (𝓝 (c.data.2.collar.toFun F₀)) :=
      hw₀ ▸ hws.continuous.continuousAt
    have hsrc : ∀ᶠ u in 𝓝 (c.data.2.collar.toFun F₀), u ∈ L.source :=
      L.open_source.mem_nhds hcol.localInverse_mem_source
    have hL₁ : ∀ᶠ z in 𝓝 (Φ x₀), ContMDiffAt (closedModel (p + 1)) (collarModel (k + 1) n) ∞
        (fun z => L (w z)) z ∧ c.data.2.collar.toFun (L (w z)) = w z := by
      filter_upwards [ht.eventually hsrc, ht.eventually hcol.localInverse_eventuallyEq_right]
        with z hz hz'
      exact ⟨(L.contMDiffOn_toFun.contMDiffAt (L.open_source.mem_nhds hz)).comp z
        hws.contMDiffAt, hz'⟩
    have hLF : ∀ a : BandDomain k n, c.data.2.collar.toFun a = c.data.2.collar.toFun F₀ →
        sig a = x₀.2 := fun a ha => by
      obtain ⟨h₁, -, -⟩ := (c.data.2.collar.eq_iff _ _).1 ha
      change merSig (a.1.1 : EuclideanSpace ℝ (Fin (k + 1))) = x₀.2
      rw [h₁]
      exact merSig_faceSphere _ (hx.trans (by norm_num))
    have hsig : ∀ᶠ z in 𝓝 (Φ x₀), |sig (L (w z))| < 1 / 2 := by
      have h₁ := hL₁.self_of_nhds
      have hc : ContinuousAt (fun z => sig (L (w z))) (Φ x₀) :=
        ContinuousAt.comp (f := fun z => L (w z)) (contMDiffAt_sig _).continuousAt
          h₁.1.continuousAt
      refine hc.abs.eventually_lt_const ?_
      change |sig (L (w (Φ x₀)))| < 1 / 2
      rw [hLF _ (h₁.2.trans hw₀)]
      exact hx
    refine isLocalDiffeomorphAt_of_germ
      (g := fun z => (C.R (bandFoot (L (w z))), sig (L (w z)))) ?_ ?_ ?_ ?_
    · have h : ∀ᶠ x : B × ℝ in 𝓝 x₀, |x.2| < 1 / 2 :=
        continuous_snd.abs.continuousAt.eventually_lt_const hx
      exact h.mono fun x hx => hΦs x hx
    · filter_upwards [eventually_eventually_nhds.2 hL₁] with z hz
      have h₁ := hz.self_of_nhds.1
      refine ContMDiffAt.prodMk ?_ ((contMDiffAt_sig _).comp z h₁)
      exact C.smooth_R.contMDiffAt.comp z ((contMDiffAt_bandFoot _).comp z h₁)
    · have hc : ContinuousAt Φ x₀ := (hΦs x₀ hx).continuousAt
      have h : ∀ᶠ x : B × ℝ in 𝓝 x₀, |x.2| < 1 / 2 :=
        continuous_snd.abs.continuousAt.eventually_lt_const hx
      filter_upwards [hc.eventually hL₁, h] with x hx₁ hx₂
      set a := L (w (Φ x)) with ha
      have h₁ : c.data.2.collar.toFun a = c.data.2.collar.toFun
          (bandPoint (C.pt x.1).1.1 (C.pt x.1).1.2.1 x.2 0 hx₂ le_rfl zero_lt_one) := by
        rw [hx₁.2]
        change φ.symm (β₀ (Φ (x.1, x.2))) = _
        rw [hΦ x.1 x.2 hx₂, φ.symm_apply_apply]
        rfl
      obtain ⟨e₁, e₂, -⟩ := (c.data.2.collar.eq_iff _ _).1 h₁
      change (a.1.1 : HandleSphere (k + 1)) = faceSphere (C.pt x.1).1.1 x.2 at e₁
      have h2 : |x.2| < 2 := hx₂.trans (by norm_num)
      have hsa : sig a = x.2 := by
        change merSig (a.1.1 : EuclideanSpace ℝ (Fin (k + 1))) = x.2
        rw [e₁]
        exact merSig_faceSphere _ h2
      have hda : dirn a = (C.pt x.1).1.1 := by
        refine Subtype.ext ?_
        change merDir (a.1.1 : EuclideanSpace ℝ (Fin (k + 1))) = _
        rw [e₁]
        exact merDir_faceSphere _ h2
      have hR : C.R (bandFoot a) = x.1 := by
        have h₂ : CollarEquiv (bandFoot a) (C.pt x.1) :=
          ⟨hda, e₂, Subtype.ext (C.zero x.1).symm⟩
        rw [C.R_equiv _ _ h₂, C.R_pt]
      exact Prod.ext hR hsa
    · filter_upwards [hL₁, hsig] with z hz hz'
      set a := L (w z) with ha
      have hwb : w z ∈ (manifoldModel (k + 1 + n)).boundary c.data.2.manifold :=
        hbd _ (mem_range_self z)
      have htime : (a.1.2.2 : ℝ) = 0 := by
        have h₁ := c.data.2.norm_map _ hwb
        rw [← hz.2, c.data.2.collar.map_toFun, norm_collarPoint] at h₁
        linarith
      set b := C.R (bandFoot a) with hb
      have h₂ : CollarEquiv (C.pt b) (bandFoot a) := by
        have h := C.pt_R (bandFoot a)
        rwa [cornerAtTime_self (bandFoot a) (s := 0) rfl (by norm_num)] at h
      refine hβi ?_
      rw [hΦ b (sig a) hz']
      have h₃ : cornerCollarPoint c C b (sig a) hz' = c.data.2.collar.toFun a := by
        refine (c.data.2.collar.eq_iff _ _).2 ⟨?_, h₂.2.1, Subtype.ext htime.symm⟩
        change faceSphere (C.pt b).1.1 (sig a) = a.1.1
        rw [h₂.1]
        refine Subtype.ext ?_
        rw [coe_faceSphere]
        exact merPt_band a.2.1
      rw [h₃, hz.2]
      exact φ.apply_symm_apply _
  refine ⟨B, C.kappa y V d, C.kappa y' V' d', Φ, jl, ju,
    fun x hx => C.isLocalDiffeomorphAt_kappa y V d hx,
    fun x hx => C.isLocalDiffeomorphAt_kappa y' V' d' hx,
    C.injOn_kappa y V d, C.injOn_kappa y' V' d', C.range_kappa_zero y V d hd,
    C.range_kappa_zero y' V' d' hd', C.isSmoothEmbedding_kappa_zero y V d,
    C.isSmoothEmbedding_kappa_zero y' V' d', hΦloc, ?_, hjs.continuous, hus.continuous, ?_, ?_,
    hjloc, huloc, ?_, ?_, ?_, ?_, hjl, hju, ?_, ?_⟩
  · intro x hx x' hx' h
    have h₁ := congrArg β₀ h
    change β₀ (Φ (x.1, x.2)) = β₀ (Φ (x'.1, x'.2)) at h₁
    rw [hΦ x.1 x.2 hx, hΦ x'.1 x'.2 hx'] at h₁
    obtain ⟨e₁, e₂, e₃⟩ := bandPoint_injective_of_collar c hx hx' (φ.injective h₁)
    have h₂ : CollarEquiv (C.pt x.1) (C.pt x'.1) :=
      ⟨e₁, e₂, Subtype.ext ((C.zero x.1).trans (C.zero x'.1).symm)⟩
    have h₃ := C.R_equiv _ _ h₂
    rw [C.R_pt, C.R_pt] at h₃
    exact Prod.ext h₃ e₃
  · intro a b h
    have h₁ : φ (m.lower (d.symm a)) = φ (m.lower (d.symm b)) := by rw [← hjl, ← hjl, h]
    exact d.symm.injective (hmli (φ.injective h₁))
  · intro a b h
    have h₁ : φ (m.upper (d'.symm a)) = φ (m.upper (d'.symm b)) := by rw [← hju, ← hju, h]
    exact d'.symm.injective (hmui (φ.injective h₁))
  · intro b h hh
    have h₀ : 0 ≤ h.1 0 := h.2
    have hσ : |-(h.1 0)| < 1 / 2 := by
      rw [abs_neg, abs_of_nonneg h₀]
      linarith
    refine hβi ?_
    rw [hjl, hΦ b _ hσ]
    have e : d.symm (C.kappa y V d (b, h)) =
        y.collar.toFun (cornerAtTime (C.pt b) (halfValue h)) := d.symm_apply_apply _
    rw [e, m.lower_collar _ (C.time_atTime b (halfValue_nonneg h)
      (le_of_lt (hh.trans (by norm_num)))) hσ]
    rfl
  · intro b h hh
    have h₀ : 0 ≤ h.1 0 := h.2
    have hσ : |h.1 0| < 1 / 2 := by
      rw [abs_of_nonneg h₀]
      linarith
    refine hβi ?_
    rw [hju, hΦ b _ hσ]
    have e : d'.symm (C.kappa y' V' d' (b, h)) =
        y'.collar.toFun (cornerAtTime (C.pt b) (halfValue h)) := d'.symm_apply_apply _
    rw [e, m.upper_collar _ (C.time_atTime b (halfValue_nonneg h)
      (le_of_lt (hh.trans (by norm_num)))) hσ]
    rfl
  · intro z
    have hx := hbd _ (mem_range_self z)
    rcases le_total (last (φ.symm (β₀ z))) 0 with h | h
    · obtain ⟨q, hq⟩ := hlow _ hx h
      refine Or.inl ⟨d q, hβi ?_⟩
      rw [hjl, d.symm_apply_apply, hq, φ.apply_symm_apply]
    · obtain ⟨q, hq⟩ := hupp _ hx h
      refine Or.inr ⟨d' q, hβi ?_⟩
      rw [hju, d'.symm_apply_apply, hq, φ.apply_symm_apply]
  · intro v v' h
    have h₁ : m.lower (d.symm v) = m.upper (d'.symm v') := by
      refine φ.injective ?_
      change φ (m.lower (d.symm v)) = φ (m.upper (d'.symm v'))
      rw [← hjl, ← hju, h]
    set r := ‖((y.map (d.symm v)).1 : EuclideanSpace ℝ (Fin k))‖ with hr
    set r' := ‖((y'.map (d'.symm v')).1 : EuclideanSpace ℝ (Fin k))‖ with hr'
    have h₂ := congrArg last h₁
    rw [hll, hlu, ← hr, ← hr'] at h₂
    have hr1 : r ≤ 1 := norm_coe_disc_le _
    have hr1' : r' ≤ 1 := norm_coe_disc_le _
    have hnn : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → 0 ≤ Real.cos (Real.pi / 2 * s) := by
      intro s h0 h1
      rcases h1.lt_or_eq with h | h
      · exact (hcos s h0 h).le
      · rw [h, mul_one, Real.cos_pi_div_two]
    have hA := hnn r (norm_nonneg _) hr1
    have hA' := hnn r' (norm_nonneg _) hr1'
    have e1 : r = 1 := by
      refine hr1.eq_of_not_lt fun h => ?_
      have := hcos r (norm_nonneg _) h
      linarith
    have e1' : r' = 1 := by
      refine hr1'.eq_of_not_lt fun h => ?_
      have := hcos r' (norm_nonneg _) h
      linarith
    obtain ⟨a, ha, haq⟩ := exists_collar_zero y (q := d.symm v) e1
    obtain ⟨a', ha', haq'⟩ := exists_collar_zero y' (q := d'.symm v') e1'
    have hz : |-(0 : ℝ)| < 1 / 2 := by norm_num
    have h₃ := h₁
    rw [← haq, ← haq', m.lower_collar a ha hz, m.upper_collar a' ha' h0] at h₃
    obtain ⟨u₁, u₂, -⟩ := bandPoint_injective_of_collar c hz h0 h₃
    have haa : CollarEquiv a a' := ⟨u₁, u₂, Subtype.ext (ha.trans ha'.symm)⟩
    have hpa : CollarEquiv (C.pt (C.R a)) a := by
      have h := C.pt_R a
      rwa [cornerAtTime_self a ha (by norm_num)] at h
    have hpa' : CollarEquiv (C.pt (C.R a)) a' :=
      ⟨hpa.1.trans haa.1, hpa.2.1.trans haa.2.1, hpa.2.2.trans haa.2.2⟩
    refine ⟨C.R a, ?_, ?_⟩
    · rw [C.kappa_zero, (collar_eq_iff_equiv y _ _).2 hpa, haq, d.apply_symm_apply]
    · rw [C.kappa_zero, (collar_eq_iff_equiv y' _ _).2 hpa', haq', d'.apply_symm_apply]
  · intro b
    refine ⟨C.pt b, fun a ha₁ ha₂ ha₃ h hh => ?_, fun σ hσ => hΦ b σ hσ⟩
    have e : cornerAtTime (C.pt b) (halfValue h) = a := by
      refine Subtype.ext (Prod.ext ha₁.symm (Prod.ext ha₂.symm (Subtype.ext ?_)))
      exact (C.time_atTime b (halfValue_nonneg h)
        (show h.1 0 ≤ 3 / 4 by rw [hh]; linarith)).trans hh
    exact ⟨congrArg (fun a => d (y.collar.toFun a)) e,
      congrArg (fun a => d' (y'.collar.toFun a)) e⟩
  · intro a ha
    have hpa : CollarEquiv (C.pt (C.R a)) a := by
      have h := C.pt_R a
      rwa [cornerAtTime_self a ha (by norm_num)] at h
    refine ⟨C.R a, ?_, ?_⟩
    · rw [C.kappa_zero, (collar_eq_iff_equiv y _ _).2 hpa]
    · rw [C.kappa_zero, (collar_eq_iff_equiv y' _ _).2 hpa]

end Novikov.WallSurgery.Tori
