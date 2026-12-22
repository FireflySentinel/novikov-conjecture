module

public import Novikov.SmoothCobordism.MorseExistence.Function
public import Novikov.SmoothStructure.Concordance.Corner
public import Novikov.WallSurgery.Normal.Glue
public import Mathlib.Geometry.Manifold.PartitionOfUnity

@[expose] public section

noncomputable section

open Set Function Metric Filter Topology TopologicalSpace Module
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Realization

open Novikov.SmoothCobordism (CompactManifold closedModel cobordismModel RelativeCobordism
  IsSmoothOpenEmbedding)
open Novikov.SmoothCobordism.MorseExistence

universe u

section FaceCollar

variable {k : ℕ} {V V' : CompactManifold.{u} (manifoldModel (k + 1))}
  {B : CompactManifold.{u} (closedModel k)} (c : RelativeCobordism V V' B)

local notation "IW" => cobordismModel (k + 1)
local notation "IV" => manifoldModel (k + 1)

theorem mem_boundary_iff_extend_zero
    {χ : OpenPartialHomeomorph V (ManifoldHalfSpace (k + 1))}
    (hχ : χ ∈ IsManifold.maximalAtlas (manifoldModel (k + 1)) ∞ V) {y : V} (hy : y ∈ χ.source) :
    y ∈ (manifoldModel (k + 1)).boundary V ↔ χ.extend (manifoldModel (k + 1)) y 0 = 0 := by
  have h : y ∈ (manifoldModel (k + 1)).boundary V ↔
      ¬(manifoldModel (k + 1)).IsInteriorPoint y := by
    rw [← (manifoldModel (k + 1)).compl_interior]
    rfl
  have hint : interior (range (manifoldModel (k + 1))) = {v : Fin (k + 1) → ℝ | 0 < v 0} := by
    have := (isOpenMap_eval (X := fun _ : Fin (k + 1) => ℝ) 0).preimage_interior_eq_interior_preimage
      (continuous_apply (A := fun _ : Fin (k + 1) => ℝ) 0) (Ici (0 : ℝ))
    rw [interior_Ici] at this
    rw [range_manifoldModel]
    exact this.symm
  have hmem : χ.extend (manifoldModel (k + 1)) y ∈ range (manifoldModel (k + 1)) := ⟨χ y, rfl⟩
  rw [range_manifoldModel] at hmem
  rw [h, isInteriorPoint_iff_of_maximalAtlas hχ hy, hint]
  exact ⟨fun h0 => le_antisymm (not_lt.1 h0) hmem, fun h0 => not_lt.2 h0.le⟩

theorem eq_zero_of_eqOn_open {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set E}
    (hS : IsOpen S) (hne : S.Nonempty) (ℓ : E →L[ℝ] ℝ) (h : ∀ u ∈ S, ℓ u = 0) (u : E) :
    ℓ u = 0 := by
  obtain ⟨a, ha⟩ := hne
  have hc : Continuous fun t : ℝ => a + t • u := by fun_prop
  have h1 : ∀ᶠ t in 𝓝[≠] (0 : ℝ), a + t • u ∈ S :=
    ((hc.tendsto' 0 a (by simp)).eventually (hS.mem_nhds ha)).filter_mono nhdsWithin_le_nhds
  obtain ⟨t, ht, ht0⟩ := (h1.and self_mem_nhdsWithin).exists
  have := h _ ht
  rw [map_add, map_smul, h a ha, zero_add, smul_eq_mul] at this
  exact (mul_eq_zero.1 this).resolve_left ht0

theorem exists_faceChart (v₀ : V) :
    ∃ (χ : OpenPartialHomeomorph V (ManifoldHalfSpace (k + 1)))
      (ψ : OpenPartialHomeomorph c.total
        (ModelProd (ManifoldHalfSpace (k + 1)) (EuclideanHalfSpace 1)))
      (L : (Fin (k + 1) → ℝ) →L[ℝ] Model k) (P : Model k →L[ℝ] (Fin (k + 1) → ℝ)) (j : Fin 2),
      χ ∈ IsManifold.maximalAtlas (manifoldModel (k + 1)) ∞ V ∧
      ψ ∈ IsManifold.maximalAtlas (cobordismModel (k + 1)) ∞ c.total ∧
      v₀ ∈ χ.source ∧ χ.source ⊆ c.lower ⁻¹' ψ.source ∧
      (∀ u ∈ (χ.extend (manifoldModel (k + 1))).target,
        ψ.extend (cobordismModel (k + 1))
          (c.lower ((χ.extend (manifoldModel (k + 1))).symm u)) = L u) ∧
      (∀ u, coord k j (L u) = 0) ∧ (∀ u, P (L u) = u) ∧ (∀ z, coord k j z = 0 → L (P z) = z) ∧
      (χ.extend (manifoldModel (k + 1)) v₀ 0 = 0 →
        ∃ a > (0 : ℝ), ∀ u, coord k j.rev (L u) = a * u 0) := by
  have himm := c.lower_isSmoothEmbedding.isImmersion.isImmersionAt v₀
  set χ := himm.domChart with hχdef
  set ψ := himm.codChart with hψdef
  have hχ : χ ∈ IsManifold.maximalAtlas IV ∞ V := himm.domChart_mem_maximalAtlas
  have hψ : ψ ∈ IsManifold.maximalAtlas IW ∞ c.total := himm.codChart_mem_maximalAtlas
  have hv₀ : v₀ ∈ χ.source := himm.mem_domChart_source
  have hsrc : χ.source ⊆ c.lower ⁻¹' ψ.source := himm.source_subset_preimage_source
  set L : (Fin (k + 1) → ℝ) →L[ℝ] Model k :=
    himm.equiv.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ _ _) with hLdef
  set P : Model k →L[ℝ] (Fin (k + 1) → ℝ) :=
    (ContinuousLinearMap.fst ℝ _ _).comp himm.equiv.symm.toContinuousLinearMap with hPdef
  have hPL : ∀ u, P (L u) = u := fun u => by simp [hLdef, hPdef]
  have hLinj : Injective L := LeftInverse.injective (g := P) hPL
  have hchart : ∀ u ∈ (χ.extend IV).target, ψ.extend IW (c.lower ((χ.extend IV).symm u)) = L u :=
    fun u hu => himm.writtenInCharts hu
  set w0 := χ.extend IV v₀ with hw0
  have hw0T : w0 ∈ (χ.extend IV).target := (χ.extend IV).map_source (by rwa [χ.extend_source])
  obtain ⟨W, hWo, hw0W, hWT⟩ := mem_nhdsWithin.1 (χ.extend_target_mem_nhdsWithin (I := IV) hv₀)
  have hw00 : 0 ≤ w0 0 := by
    have h : w0 ∈ range IV := ⟨χ v₀, rfl⟩
    rw [range_manifoldModel] at h
    exact h
  have hstep : ∀ d : Fin (k + 1) → ℝ, ∀ᶠ t in 𝓝[>] (0 : ℝ), w0 + t • d ∈ W ∧ 0 < t := by
    intro d
    have hc : Continuous fun t : ℝ => w0 + t • d := by fun_prop
    exact (((hc.tendsto' 0 w0 (by simp)).eventually (hWo.mem_nhds hw0W)).filter_mono
      nhdsWithin_le_nhds).and self_mem_nhdsWithin
  set S : Set (Fin (k + 1) → ℝ) := W ∩ {u | 0 < u 0} with hSdef
  have hSo : IsOpen S := hWo.inter (isOpen_lt continuous_const (continuous_apply 0))
  have hSne : S.Nonempty := by
    obtain ⟨t, ht, ht0⟩ := (hstep (Pi.single 0 1)).exists
    refine ⟨_, ht, ?_⟩
    change 0 < w0 0 + t * (Pi.single (M := fun _ : Fin (k + 1) => ℝ) 0 1) 0
    rw [Pi.single_eq_same, mul_one]
    linarith
  have hST : S ⊆ (χ.extend IV).target := fun u hu => hWT ⟨hu.1, by
    rw [range_manifoldModel]
    exact le_of_lt (show 0 < u 0 from hu.2)⟩
  have hbd : ∀ u ∈ (χ.extend IV).target, ∃ j, coord k j (L u) = 0 := by
    intro u hu
    have hy : (χ.extend IV).symm u ∈ χ.source := by
      rw [← χ.extend_source (I := IV)]
      exact (χ.extend IV).map_target hu
    rw [← hchart u hu]
    exact (mem_boundary_iff hψ (hsrc hy)).1
      ((mem_boundary_total_iff c _).2 (Or.inr ⟨0, mem_range_self _⟩))
  have hj : ∃ j, ∀ u, coord k j (L u) = 0 := by
    by_cases h : ∀ u ∈ S, coord k 0 (L u) = 0
    · exact ⟨0, fun u => eq_zero_of_eqOn_open hSo hSne ((coord k 0).comp L) h u⟩
    · push Not at h
      obtain ⟨a, ha, ha0⟩ := h
      refine ⟨1, fun u => eq_zero_of_eqOn_open (S := S ∩ {u | coord k 0 (L u) ≠ 0})
        (hSo.inter (isOpen_ne_fun ((coord k 0).continuous.comp L.continuous) continuous_const))
        ⟨a, ha, ha0⟩ ((coord k 1).comp L) (fun u hu => ?_) u⟩
      obtain ⟨j, hj⟩ := hbd u (hST hu.1)
      obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
      · exact absurd hj hu.2
      · exact hj
  obtain ⟨j, hj⟩ := hj
  have hz : ∀ z, coord k j z = 0 → L (P z) = z := by
    intro z hz
    have hrange : LinearMap.range L.toLinearMap = LinearMap.ker (coord k j).toLinearMap := by
      refine Submodule.eq_of_le_of_finrank_le (fun y ⟨u, hu⟩ => ?_) ?_
      · rw [LinearMap.mem_ker, ← hu]
        exact hj u
      · rw [finrank_ker_coord, LinearMap.finrank_range_of_inj (f := L.toLinearMap) hLinj,
          finrank_fin_fun]
    obtain ⟨u, hu⟩ : z ∈ LinearMap.range L.toLinearMap := by
      rw [hrange]
      exact hz
    rw [← hu]
    change L (P (L u)) = L u
    rw [hPL]
  refine ⟨χ, ψ, L, P, j, hχ, hψ, hv₀, hsrc, hchart, hj, hPL, hz, fun h0 => ?_⟩
  have hv : v₀ ∈ (IV).boundary V := (mem_boundary_iff_extend_zero hχ hv₀).2 h0
  obtain ⟨b, hb⟩ : v₀ ∈ range c.boundary₀ := by
    rw [c.boundary₀.range_eq]
    exact hv
  have hcorner : coord k j.rev (L w0) = 0 := by
    have hside : c.side (b, 0) = c.lower v₀ := by rw [c.side_zero, hb]
    rw [← hchart w0 hw0T, (χ.extend IV).left_inv (by rwa [χ.extend_source]), ← hside]
    exact coord_extend_eq_zero_of_isCorner hψ (hside ▸ hsrc hv₀) (c.isCorner_side_zero b) _
  have hnonneg : ∀ u ∈ (χ.extend IV).target, 0 ≤ coord k j.rev (L u) := fun u hu => by
    rw [← hchart u hu]
    exact coord_extend_nonneg _ _
  have hdir : ∀ d : Fin (k + 1) → ℝ, 0 ≤ d 0 → 0 ≤ coord k j.rev (L d) := by
    intro d hd
    obtain ⟨t, htW, ht0⟩ := (hstep d).exists
    have hT : w0 + t • d ∈ (χ.extend IV).target := hWT ⟨htW, by
      rw [range_manifoldModel]
      change 0 ≤ w0 0 + t * d 0
      rw [show w0 0 = 0 from h0, zero_add]
      exact mul_nonneg ht0.le hd⟩
    have := hnonneg _ hT
    rw [map_add, map_smul, map_add, map_smul, hcorner, zero_add, smul_eq_mul] at this
    exact nonneg_of_mul_nonneg_right this ht0
  have hker : ∀ d : Fin (k + 1) → ℝ, d 0 = 0 → coord k j.rev (L d) = 0 := by
    intro d hd
    have h1 := hdir (-d) (by simp [hd])
    rw [map_neg, map_neg] at h1
    exact le_antisymm (by linarith) (hdir d hd.ge)
  have hform : ∀ u : Fin (k + 1) → ℝ,
      coord k j.rev (L u) = coord k j.rev (L (Pi.single 0 1)) * u 0 := by
    intro u
    have := hker (u - u 0 • Pi.single 0 1) (by simp)
    rw [map_sub, map_smul, map_sub, map_smul, sub_eq_zero] at this
    rw [this, smul_eq_mul, mul_comm]
  refine ⟨coord k j.rev (L (Pi.single 0 1)), lt_of_le_of_ne (hdir _ (by simp)) (fun h => ?_),
    hform⟩
  refine not_forall_coord_eq_zero (k := k) (V := Fin (k + 1) → ℝ) (by simp) L.toLinearMap hLinj
    fun u i => ?_
  obtain rfl | rfl : i = j ∨ i = j.rev := by fin_cases i <;> fin_cases j <;> decide
  · exact hj u
  · change coord k j.rev (L u) = 0
    rw [hform, ← h, zero_mul]

def IsRetractionAt (ρ : c.total → V) (w : c.total) : Prop :=
  ContMDiffAt (cobordismModel (k + 1)) (manifoldModel (k + 1)) ∞ ρ w ∧
    (∀ v, c.lower v = w → ρ w = v) ∧ ∀ b t, c.side (b, t) = w → ρ w = c.boundary₀ b

theorem contMDiffAt_extend_symm_comp
    {χ : OpenPartialHomeomorph V (ManifoldHalfSpace (k + 1))}
    (hχ : χ ∈ IsManifold.maximalAtlas (manifoldModel (k + 1)) ∞ V)
    {m : c.total → (Fin (k + 1) → ℝ)} {w : c.total}
    (hm : ContMDiffAt (cobordismModel (k + 1)) 𝓘(ℝ, Fin (k + 1) → ℝ) ∞ m w)
    (hmem : ∀ᶠ w' in 𝓝 w, m w' ∈ (χ.extend (manifoldModel (k + 1))).target) :
    ContMDiffAt (cobordismModel (k + 1)) (manifoldModel (k + 1)) ∞
      (fun w' => (χ.extend (manifoldModel (k + 1))).symm (m w')) w := by
  rw [χ.extend_target'] at hmem
  have h1 := contMDiffOn_extend_symm (I := manifoldModel (k + 1)) hχ (m w) hmem.self_of_nhds
  exact (h1.comp w (hm.contMDiffWithinAt
    (s := {w' | m w' ∈ manifoldModel (k + 1) '' χ.target})) fun x hx => hx).contMDiffAt hmem

theorem exists_localRetraction (v₀ : V) :
    ∃ ρ : c.total → V, ∀ᶠ w in 𝓝 (c.lower v₀), IsRetractionAt c ρ w := by
  obtain ⟨χ, ψ, L, P, j, hχ, hψ, hv₀, hsrc, hchart, hj, hPL, hLP, hcorner⟩ :=
    exists_faceChart c v₀
  set q := c.lower v₀ with hq
  set Q : Model k →L[ℝ] (Fin (k + 1) → ℝ) :=
    P.comp (ContinuousLinearMap.id ℝ (Model k) - (coord k j).smulRight (axis k j)) with hQ
  set μ : c.total → (Fin (k + 1) → ℝ) := fun w => Q (ψ.extend IW w) with hμ
  set ρ₁ : c.total → V := fun w => (χ.extend IV).symm (μ w) with hρ₁
  set w0 := χ.extend IV v₀ with hw0
  have hrev : j.rev ≠ j := by fin_cases j <;> decide
  have hqψ : q ∈ ψ.source := hsrc hv₀
  have hw0T : w0 ∈ (χ.extend IV).target := (χ.extend IV).map_source (by rwa [χ.extend_source])
  have hlower : ∀ v ∈ χ.source, ψ.extend IW (c.lower v) = L (χ.extend IV v) := by
    intro v hv
    rw [← hchart _ ((χ.extend IV).map_source (by rwa [χ.extend_source])),
      (χ.extend IV).left_inv (by rwa [χ.extend_source])]
  have hQL : ∀ u, Q (L u) = u := fun u => by
    change P (L u - coord k j (L u) • axis k j) = u
    rw [hj, zero_smul, sub_zero, hPL]
  have hμq : μ q = w0 := by
    change Q (ψ.extend IW q) = w0
    rw [hq, hlower v₀ hv₀, hQL]
  have hproj : ∀ w, L (μ w) = ψ.extend IW w - coord k j (ψ.extend IW w) • axis k j := fun w => by
    change L (P (ψ.extend IW w - coord k j (ψ.extend IW w) • axis k j)) = _
    refine hLP _ ?_
    rw [map_sub, map_smul, coord_axis_self, smul_eq_mul, mul_one, sub_self]
  have hprojrev : ∀ w, coord k j.rev (L (μ w)) = coord k j.rev (ψ.extend IW w) := fun w => by
    rw [hproj, map_sub, map_smul, coord_axis, ite_eq_right hrev, smul_zero, sub_zero]
  have hμc : ContinuousAt μ q := Q.continuous.continuousAt.comp (ψ.continuousAt_extend hqψ)
  have hrange : ∀ᶠ w in 𝓝 q, 0 ≤ μ w 0 := by
    by_cases h0 : w0 0 = 0
    · obtain ⟨a, ha, hform⟩ := hcorner h0
      refine Eventually.of_forall fun w => ?_
      have h1 : a * μ w 0 = coord k j.rev (ψ.extend IW w) := by rw [← hform, hprojrev]
      have h2 := coord_extend_nonneg (e := ψ) j.rev w
      rw [← h1] at h2
      exact nonneg_of_mul_nonneg_right h2 ha
    · have h : w0 ∈ range IV := ⟨χ v₀, rfl⟩
      rw [range_manifoldModel] at h
      have hpos : 0 < w0 0 := lt_of_le_of_ne h (Ne.symm h0)
      have hc : ContinuousAt (fun w => μ w 0) q := (continuous_apply 0).continuousAt.comp hμc
      have : ∀ᶠ w in 𝓝 q, 0 < μ w 0 :=
        hc.tendsto.eventually (lt_mem_nhds (show 0 < μ q 0 by rw [hμq]; exact hpos))
      exact this.mono fun w hw => hw.le
  have htarget : ∀ m : c.total → (Fin (k + 1) → ℝ), Tendsto m (𝓝 q) (𝓝 w0) →
      (∀ᶠ w in 𝓝 q, 0 ≤ m w 0) → ∀ᶠ w in 𝓝 q, m w ∈ (χ.extend IV).target := by
    intro m hm hm0
    have h1 : Tendsto m (𝓝 q) (𝓝[range IV] w0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨hm, hm0.mono fun w hw => ?_⟩
      rw [range_manifoldModel]
      exact hw
    exact h1.eventually (χ.extend_target_mem_nhdsWithin hv₀)
  have hT : ∀ᶠ w in 𝓝 q, μ w ∈ (χ.extend IV).target := htarget μ (hμq ▸ hμc.tendsto) hrange
  have hfar : ∀ᶠ w in 𝓝 q, w ∉ c.lower '' χ.sourceᶜ := by
    refine (isOpen_compl_iff.2 ?_).mem_nhds ?_
    · exact (χ.open_source.isClosed_compl.isCompact.image
        c.lower_isSmoothEmbedding.isEmbedding.continuous).isClosed
    · rintro ⟨v, hv, h⟩
      exact hv (c.lower_isSmoothEmbedding.isEmbedding.injective h ▸ hv₀)
  have hμs : ∀ w ∈ ψ.source, ContMDiffAt IW 𝓘(ℝ, Fin (k + 1) → ℝ) ∞ μ w := fun w hw =>
    Q.contMDiff.contMDiffAt.comp w
      ((ψ.contMDiffOn_extend hψ).contMDiffAt (ψ.open_source.mem_nhds hw))
  have hone : ∀ w, ∀ v, c.lower v = w → w ∉ c.lower '' χ.sourceᶜ →
      v ∈ χ.source ∧ μ w = χ.extend IV v ∧ ρ₁ w = v := by
    intro w v hv hw
    have hvχ : v ∈ χ.source := by_contra fun h => hw ⟨v, h, hv⟩
    have hm : μ w = χ.extend IV v := by
      change Q (ψ.extend IW w) = _
      rw [← hv, hlower v hvχ, hQL]
    refine ⟨hvχ, hm, ?_⟩
    change (χ.extend IV).symm (μ w) = v
    rw [hm, (χ.extend IV).left_inv (by rwa [χ.extend_source])]
  by_cases hb : v₀ ∈ (IV).boundary V
  swap
  · refine ⟨ρ₁, ?_⟩
    have hside : ∀ᶠ w in 𝓝 q, w ∉ range c.side := by
      refine (isClosed_range_side c).isOpen_compl.mem_nhds ?_
      rintro ⟨⟨b, t⟩, h⟩
      have ht : t = 0 := c.eq_zero_of_side_mem_lower (b, t) ⟨v₀, h.symm⟩
      subst ht
      rw [c.side_zero] at h
      refine hb ?_
      rw [← c.boundary₀.range_eq]
      exact ⟨b, c.lower_isSmoothEmbedding.isEmbedding.injective h⟩
    obtain ⟨O, hO, hOo, hqO⟩ := eventually_nhds_iff.1
      ((ψ.open_source.eventually_mem hqψ).and (hT.and (hfar.and hside)))
    filter_upwards [hOo.mem_nhds hqO] with w hw
    obtain ⟨hwψ, -, hwfar, hwside⟩ := hO w hw
    refine ⟨contMDiffAt_extend_symm_comp c hχ (hμs w hwψ) ?_, fun v hv => (hone w v hv hwfar).2.2,
      fun b t h => (hwside ⟨_, h⟩).elim⟩
    filter_upwards [hOo.mem_nhds hw] with w' hw'
    exact (hO w' hw').2.1
  · obtain ⟨b₀, hb₀⟩ : v₀ ∈ range c.boundary₀ := by
      rw [c.boundary₀.range_eq]
      exact hb
    have hqs : c.side (b₀, 0) = q := by rw [c.side_zero, hb₀]
    obtain ⟨U, hUo, hqU, r, X, hr, -, hrside, -⟩ := exists_sideCollar c (b₀, 0)
    rw [hqs] at hqU
    set β : c.total → B := fun w => (r w).1 with hβ
    set m : c.total → (Fin (k + 1) → ℝ) := fun w =>
      μ w + χ.extend IV (c.boundary₀ (β w)) - χ.extend IV (c.boundary₀ (β (c.lower (ρ₁ w)))) with hm
    refine ⟨fun w => (χ.extend IV).symm (m w), ?_⟩
    have hrq : r q = (b₀, 0) := by
      rw [← hqs]
      exact hrside _ (hqs ▸ hqU)
    have hβq : β q = b₀ := by
      change (r q).1 = b₀
      rw [hrq]
    have hρ₁q : ρ₁ q = v₀ := by
      change (χ.extend IV).symm (μ q) = v₀
      rw [hμq]
      exact (χ.extend IV).left_inv (by rwa [χ.extend_source])
    have hρ₁c : ContinuousAt ρ₁ q :=
      (contMDiffAt_extend_symm_comp c hχ (hμs q hqψ) hT).continuousAt
    have hlρ : Tendsto (fun w => c.lower (ρ₁ w)) (𝓝 q) (𝓝 q) := by
      have := c.lower_isSmoothEmbedding.isEmbedding.continuous.continuousAt.comp hρ₁c
      have h := this.tendsto
      rwa [comp_apply, hρ₁q] at h
    have hUmem : ∀ᶠ w in 𝓝 q, w ∈ U := hUo.mem_nhds hqU
    have hlU : ∀ᶠ w in 𝓝 q, c.lower (ρ₁ w) ∈ U := hlρ.eventually hUmem
    have hβc : ContinuousAt β q :=
      continuous_fst.continuousAt.comp (hr.continuousOn.continuousAt hUmem)
    have hbc : Continuous fun b => c.boundary₀ b :=
      c.boundary₀.isSmoothEmbedding.isEmbedding.continuous
    have hbβ : Tendsto (fun w => c.boundary₀ (β w)) (𝓝 q) (𝓝 v₀) := by
      have h := (hbc.continuousAt.comp hβc).tendsto
      rwa [comp_apply, hβq, hb₀] at h
    have hbβ' : Tendsto (fun w => c.boundary₀ (β (c.lower (ρ₁ w)))) (𝓝 q) (𝓝 v₀) :=
      hbβ.comp hlρ
    have hs1 : ∀ᶠ w in 𝓝 q, c.boundary₀ (β w) ∈ χ.source :=
      hbβ.eventually (χ.open_source.mem_nhds hv₀)
    have hs2 : ∀ᶠ w in 𝓝 q, c.boundary₀ (β (c.lower (ρ₁ w))) ∈ χ.source :=
      hbβ'.eventually (χ.open_source.mem_nhds hv₀)
    have hχc : ContinuousAt (χ.extend IV) v₀ := χ.continuousAt_extend hv₀
    have hmq : Tendsto m (𝓝 q) (𝓝 w0) := by
      have h1 := ((hμc.tendsto).add (hχc.tendsto.comp hbβ)).sub (hχc.tendsto.comp hbβ')
      rw [hμq, add_sub_cancel_right] at h1
      exact h1
    have h0 : ∀ b, c.boundary₀ b ∈ χ.source → χ.extend IV (c.boundary₀ b) 0 = 0 := by
      intro b hbs
      refine (mem_boundary_iff_extend_zero hχ hbs).1 ?_
      rw [← c.boundary₀.range_eq]
      exact mem_range_self b
    have hm0 : ∀ᶠ w in 𝓝 q, 0 ≤ m w 0 := by
      filter_upwards [hrange, hs1, hs2] with w h h₁ h₂
      change 0 ≤ μ w 0 + χ.extend IV (c.boundary₀ (β w)) 0 -
        χ.extend IV (c.boundary₀ (β (c.lower (ρ₁ w)))) 0
      rw [h0 _ h₁, h0 _ h₂, add_zero, sub_zero]
      exact h
    have hmT : ∀ᶠ w in 𝓝 q, m w ∈ (χ.extend IV).target := htarget m hmq hm0
    have hbs : ContMDiff (closedModel k) IV ∞ fun b => c.boundary₀ b :=
      c.boundary₀.isSmoothEmbedding.isImmersion.contMDiff
    have hχs : ∀ y ∈ χ.source, ContMDiffAt IV 𝓘(ℝ, Fin (k + 1) → ℝ) ∞ (χ.extend IV) y := fun y hy =>
      (χ.contMDiffOn_extend hχ).contMDiffAt (χ.open_source.mem_nhds hy)
    have hβs : ∀ w ∈ U, ContMDiffAt IW (closedModel k) ∞ β w := fun w hw =>
      contMDiffAt_fst.comp w (hr.contMDiffAt (hUo.mem_nhds hw))
    have hls : ContMDiff IV IW ∞ c.lower := c.lower_isSmoothEmbedding.isImmersion.contMDiff
    obtain ⟨O, hO, hOo, hqO⟩ := eventually_nhds_iff.1
      ((ψ.open_source.eventually_mem hqψ).and (hUmem.and (hlU.and (hs1.and (hs2.and
        (hmT.and (hT.and hfar)))))))
    filter_upwards [hOo.mem_nhds hqO] with w hw
    obtain ⟨hwψ, hwU, hwlU, hws1, -, hwm, hwT, hwfar⟩ := hO w hw
    have hρs : ContMDiffAt IW IV ∞ ρ₁ w := by
      refine contMDiffAt_extend_symm_comp c hχ (hμs w hwψ) ?_
      filter_upwards [hOo.mem_nhds hw] with w' hw'
      exact (hO w' hw').2.2.2.2.2.2.1
    have hmsm : ContMDiffAt IW 𝓘(ℝ, Fin (k + 1) → ℝ) ∞ m w := by
      obtain ⟨-, -, -, -, hws2, -⟩ := hO w hw
      have a : ContMDiffAt IW 𝓘(ℝ, Fin (k + 1) → ℝ) ∞
          (fun w => χ.extend IV (c.boundary₀ (β w))) w :=
        (hχs _ hws1).comp w (hbs.contMDiffAt.comp w (hβs w hwU))
      have b : ContMDiffAt IW 𝓘(ℝ, Fin (k + 1) → ℝ) ∞
          (fun w => χ.extend IV (c.boundary₀ (β (c.lower (ρ₁ w))))) w := by
        have hl : ContMDiffAt IW IW ∞ (fun w => c.lower (ρ₁ w)) w := hls.contMDiffAt.comp w hρs
        have hβl : ContMDiffAt IW (closedModel k) ∞ (fun w => β (c.lower (ρ₁ w))) w :=
          ContMDiffAt.comp (g := β) w (hβs _ hwlU) hl
        exact (hχs _ hws2).comp w (hbs.contMDiffAt.comp w hβl)
      exact ((hμs w hwψ).add a).sub b
    refine ⟨contMDiffAt_extend_symm_comp c hχ hmsm ?_, fun v hv => ?_, fun b t h => ?_⟩
    · filter_upwards [hOo.mem_nhds hw] with w' hw'
      exact (hO w' hw').2.2.2.2.2.1
    · obtain ⟨hvχ, hμv, hρv⟩ := hone w v hv hwfar
      have e1 : c.lower (ρ₁ w) = w := by rw [hρv, hv]
      have hmv : m w = χ.extend IV v := by
        change μ w + χ.extend IV (c.boundary₀ (β w)) -
          χ.extend IV (c.boundary₀ (β (c.lower (ρ₁ w)))) = _
        rw [e1, add_sub_cancel_right, hμv]
      change (χ.extend IV).symm (m w) = v
      rw [hmv, (χ.extend IV).left_inv (by rwa [χ.extend_source])]
    · have hrw : r w = (b, t) := by
        rw [← h]
        exact hrside _ (h ▸ hwU)
      have hβw : β w = b := by
        change (r w).1 = b
        rw [hrw]
      have hρ : ρ₁ w ∈ χ.source := by
        rw [← χ.extend_source (I := IV)]
        exact (χ.extend IV).map_target hwT
      have hz : coord k j.rev (ψ.extend IW w) = 0 := by
        have hbdw : w ∈ (IW).boundary c.total := (mem_boundary_total_iff c w).2 (Or.inl ⟨_, h⟩)
        obtain ⟨i, hi⟩ := (mem_boundary_iff hψ hwψ).1 hbdw
        obtain rfl | rfl : i = j.rev ∨ i = j := by fin_cases i <;> fin_cases j <;> decide
        · exact hi
        have e : c.lower (ρ₁ w) = w := by
          refine (ψ.extend IW).injOn (by rw [ψ.extend_source]; exact hsrc hρ)
            (by rwa [ψ.extend_source]) ?_
          change ψ.extend IW (c.lower ((χ.extend IV).symm (μ w))) = ψ.extend IW w
          rw [hchart (μ w) hwT, hproj, hi, zero_smul, sub_zero]
        have ht : t = 0 := c.eq_zero_of_side_mem_lower (b, t) ⟨ρ₁ w, by rw [e, h]⟩
        subst ht
        rw [← h]
        exact coord_extend_eq_zero_of_isCorner hψ (h ▸ hwψ) (c.isCorner_side_zero b) _
      have hμ0 : μ w 0 = 0 := by
        have h0' : w0 0 = 0 := (mem_boundary_iff_extend_zero hχ hv₀).1 hb
        obtain ⟨a, ha, hform⟩ := hcorner h0'
        have h1 : a * μ w 0 = 0 := by rw [← hform, hprojrev, hz]
        exact (mul_eq_zero.1 h1).resolve_left ha.ne'
      have hright : χ.extend IV (ρ₁ w) = μ w := (χ.extend IV).right_inv hwT
      have hρb : ρ₁ w ∈ (IV).boundary V :=
        (mem_boundary_iff_extend_zero hχ hρ).2 (by rw [hright]; exact hμ0)
      obtain ⟨b', hb'⟩ : ρ₁ w ∈ range c.boundary₀ := by
        rw [c.boundary₀.range_eq]
        exact hρb
      have el : c.side (b', 0) = c.lower (ρ₁ w) := by rw [c.side_zero, hb']
      have hβ' : β (c.lower (ρ₁ w)) = b' := by
        have h2 : r (c.side (b', 0)) = (b', 0) := hrside _ (el ▸ hwlU)
        change (r (c.lower (ρ₁ w))).1 = b'
        rw [← el, h2]
      have hmb : m w = χ.extend IV (c.boundary₀ b) := by
        change μ w + χ.extend IV (c.boundary₀ (β w)) -
          χ.extend IV (c.boundary₀ (β (c.lower (ρ₁ w)))) = _
        rw [hβw, hβ', hb', hright, add_sub_cancel_left]
      change (χ.extend IV).symm (m w) = c.boundary₀ b
      rw [hmb]
      exact (χ.extend IV).left_inv (by rw [χ.extend_source, ← hβw]; exact hws1)

theorem exists_retraction_union (ρ₁ ρ₂ : c.total → V) {C₁ C₂ : Set c.total} (h₁ : IsClosed C₁)
    (h₂ : IsClosed C₂) (hl₁ : C₁ ⊆ range c.lower) (hl₂ : C₂ ⊆ range c.lower) (v₀ : V) {r : ℝ}
    (hr : ball (extChartAt IV v₀ v₀) r ∩ range IV ⊆ (extChartAt IV v₀).target)
    (g₁ : ∀ᶠ w in 𝓝ˢ C₁, IsRetractionAt c ρ₁ w)
    (g₂ : ∀ᶠ w in 𝓝ˢ C₂, IsRetractionAt c ρ₂ w ∧
      ρ₂ w ∈ (chartAt (ManifoldHalfSpace (k + 1)) v₀).source ∧
      extChartAt IV v₀ (ρ₂ w) ∈ ball (extChartAt IV v₀ v₀) r) :
    ∃ ρ : c.total → V, ∀ᶠ w in 𝓝ˢ (C₁ ∪ C₂), IsRetractionAt c ρ w := by
  classical
  obtain ⟨U₁, hU₁o, hC₁U, hU₁⟩ := eventually_nhdsSet_iff_exists.1 g₁
  obtain ⟨U₂, hU₂o, hC₂U, hU₂⟩ := eventually_nhdsSet_iff_exists.1 g₂
  obtain ⟨m, hm0, hm1, hm01⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed IW (n := ⊤)
    hU₁o.isClosed_compl h₁ (disjoint_compl_left_iff_subset.2 hC₁U)
  obtain ⟨l, hl0, hl1, hl01⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed IW (n := ⊤)
    hU₂o.isClosed_compl h₂ (disjoint_compl_left_iff_subset.2 hC₂U)
  have hsupp : ∀ (f : c.total → ℝ) (U : Set c.total), (∀ᶠ x in 𝓝ˢ Uᶜ, f x = 0) →
      tsupport f ⊆ U := by
    intro f U hf x hx
    by_contra hxU
    exact notMem_tsupport_iff_eventuallyEq.2 (hf.filter_mono (nhds_le_nhdsSet hxU)) hx
  have hmU := hsupp m U₁ hm0
  have hlU := hsupp l U₂ hl0
  obtain ⟨W₁, hW₁o, hC₁W, hW₁⟩ := eventually_nhdsSet_iff_exists.1 hm1
  obtain ⟨W₂, hW₂o, hC₂W, hW₂⟩ := eventually_nhdsSet_iff_exists.1 hl1
  set χ := extChartAt IV v₀ with hχ
  set N : Set V := (chartAt (ManifoldHalfSpace (k + 1)) v₀).source ∩ χ ⁻¹' ball (χ v₀) r with hN
  have hNo : IsOpen N := by
    have h := (continuousOn_extChartAt (I := IV) v₀).isOpen_inter_preimage
      (isOpen_extChartAt_source v₀) (Metric.isOpen_ball (x := χ v₀) (ε := r))
    rwa [extChartAt_source] at h
  have hsource : ∀ y ∈ N, y ∈ χ.source := fun y hy => by
    rw [hχ, extChartAt_source]
    exact hy.1
  set bad : Set c.total := (tsupport m ∩ tsupport l) ∩ ρ₁ ⁻¹' Nᶜ with hbad
  have hbadc : IsClosed bad := by
    have hc : ContinuousOn ρ₁ (tsupport m ∩ tsupport l) := fun w hw =>
      (hU₁ w (hmU hw.1)).1.continuousAt.continuousWithinAt
    exact hc.preimage_isClosed_of_isClosed ((isClosed_tsupport _).inter (isClosed_tsupport _))
      hNo.isClosed_compl
  set α : c.total → ℝ := fun w => l w / (l w + m w) with hα
  set blend : c.total → V := fun w => χ.symm ((1 - α w) • χ (ρ₁ w) + α w • χ (ρ₂ w)) with hblend
  set ρ : c.total → V := fun w =>
    if l w = 0 then ρ₁ w else if m w = 0 then ρ₂ w else blend w with hρ
  set Ω : Set c.total := (W₁ ∪ W₂) ∩ badᶜ with hΩ
  have hΩo : IsOpen Ω := (hW₁o.union hW₂o).inter hbadc.isOpen_compl
  have hpos : ∀ w ∈ W₁ ∪ W₂, 0 < l w + m w := by
    rintro w (hw | hw)
    · have h : m w = 1 := hW₁ w hw
      linarith [(hl01 w).1]
    · have h : l w = 1 := hW₂ w hw
      linarith [(hm01 w).1]
  have hU₁w : ∀ w ∈ Ω, l w = 0 → w ∈ U₁ := by
    rintro w ⟨hw | hw, -⟩ h
    · refine hmU (subset_tsupport _ ?_)
      rw [mem_support, show m w = 1 from hW₁ w hw]
      exact one_ne_zero
    · exact absurd (h.symm.trans (hW₂ w hw)) zero_ne_one
  have hU₂w : ∀ w ∈ Ω, m w = 0 → w ∈ U₂ := by
    rintro w ⟨hw | hw, -⟩ h
    · exact absurd (h.symm.trans (hW₁ w hw)) zero_ne_one
    · refine hlU (subset_tsupport _ ?_)
      rw [mem_support, show l w = 1 from hW₂ w hw]
      exact one_ne_zero
  have hboth : ∀ w ∈ Ω, w ∈ tsupport m → w ∈ tsupport l →
      w ∈ U₁ ∧ w ∈ U₂ ∧ ρ₁ w ∈ N ∧ ρ₂ w ∈ N := by
    intro w hw a b
    refine ⟨hmU a, hlU b, ?_, ⟨(hU₂ w (hlU b)).2.1, (hU₂ w (hlU b)).2.2⟩⟩
    by_contra h
    exact hw.2 ⟨⟨a, b⟩, h⟩
  have hαI : ∀ w, α w ∈ Icc (0 : ℝ) 1 := fun w => by
    have h1 := (hl01 w).1
    have h2 := (hm01 w).1
    exact ⟨div_nonneg h1 (add_nonneg h1 h2), div_le_one_of_le₀ (by linarith) (add_nonneg h1 h2)⟩
  have hconv : ∀ w, ρ₁ w ∈ N → ρ₂ w ∈ N →
      (1 - α w) • χ (ρ₁ w) + α w • χ (ρ₂ w) ∈ χ.target := by
    intro w n1 n2
    refine hr ?_
    have hc : Convex ℝ (ball (χ v₀) r ∩ range IV) := (convex_ball _ _).inter (ModelWithCorners.convex_range IV)
    have hm1' : ∀ y ∈ N, χ y ∈ ball (χ v₀) r ∩ range IV := fun y hy =>
      ⟨hy.2, mem_range_self _⟩
    exact hc (hm1' _ n1) (hm1' _ n2) (sub_nonneg.2 (hαI w).2) (hαI w).1 (sub_add_cancel 1 (α w))
  have hprop : ∀ w ∈ Ω, ∀ v : V, (w ∈ U₁ → ρ₁ w = v) → (w ∈ U₂ → ρ₂ w = v) → ρ w = v := by
    intro w hw v a b
    simp only [hρ]
    split_ifs with e1 e2
    · exact a (hU₁w w hw e1)
    · exact b (hU₂w w hw e2)
    · obtain ⟨u1, u2, n1, -⟩ := hboth w hw (subset_tsupport _ e2) (subset_tsupport _ e1)
      change χ.symm ((1 - α w) • χ (ρ₁ w) + α w • χ (ρ₂ w)) = v
      rw [a u1, b u2, ← add_smul, sub_add_cancel, one_smul]
      exact χ.left_inv (hsource _ (a u1 ▸ n1))
  have hsmooth : ∀ w ∈ Ω, ContMDiffAt IW IV ∞ ρ w := by
    intro w hw
    have hΩn : ∀ᶠ w' in 𝓝 w, w' ∈ Ω := hΩo.mem_nhds hw
    by_cases hl : w ∈ tsupport l
    swap
    · have hl' : ∀ᶠ w' in 𝓝 w, l w' = 0 := notMem_tsupport_iff_eventuallyEq.1 hl
      have e : ρ =ᶠ[𝓝 w] ρ₁ := hl'.mono fun w' h => by
        simp only [hρ]
        exact ite_eq_left h
      exact (hU₁ w (hU₁w w hw hl'.self_of_nhds)).1.congr_of_eventuallyEq e
    by_cases hm : w ∈ tsupport m
    swap
    · have hm' : ∀ᶠ w' in 𝓝 w, m w' = 0 := notMem_tsupport_iff_eventuallyEq.1 hm
      have e : ρ =ᶠ[𝓝 w] ρ₂ := by
        filter_upwards [hm', hΩn] with w' h h'
        have hl0' : l w' ≠ 0 := fun h0 => by
          have := hpos w' h'.1
          rw [h0, h, add_zero] at this
          exact lt_irrefl _ this
        simp only [hρ]
        rw [ite_eq_right hl0', ite_eq_left h]
      exact (hU₂ w (hU₂w w hw hm'.self_of_nhds)).1.1.congr_of_eventuallyEq e
    obtain ⟨u1, u2, n1, n2⟩ := hboth w hw hm hl
    have s1 := (hU₁ w u1).1
    have s2 := (hU₂ w u2).1.1
    have near : ∀ᶠ w' in 𝓝 w, ρ₁ w' ∈ N ∧ ρ₂ w' ∈ N :=
      (s1.continuousAt.tendsto.eventually (hNo.mem_nhds n1)).and
        (s2.continuousAt.tendsto.eventually (hNo.mem_nhds n2))
    have e : ρ =ᶠ[𝓝 w] blend := by
      filter_upwards [near, hΩn] with w' h h'
      simp only [hρ]
      split_ifs with e1 e2
      · have a0 : α w' = 0 := by simp only [hα, e1, zero_div]
        change ρ₁ w' = χ.symm ((1 - α w') • χ (ρ₁ w') + α w' • χ (ρ₂ w'))
        rw [a0, sub_zero, one_smul, zero_smul, add_zero, χ.left_inv (hsource _ h.1)]
      · have a1 : α w' = 1 := by
          simp only [hα, e2, add_zero]
          exact div_self e1
        change ρ₂ w' = χ.symm ((1 - α w') • χ (ρ₁ w') + α w' • χ (ρ₂ w'))
        rw [a1, sub_self, zero_smul, one_smul, zero_add, χ.left_inv (hsource _ h.2)]
      · rfl
    refine ContMDiffAt.congr_of_eventuallyEq ?_ e
    have sα : ContMDiffAt IW 𝓘(ℝ) ∞ α w :=
      l.contMDiff.contMDiffAt.div₀ (l.contMDiff.contMDiffAt.add m.contMDiff.contMDiffAt)
        (hpos w hw.1).ne'
    have sχ : ∀ ρ' : c.total → V, ContMDiffAt IW IV ∞ ρ' w → ρ' w ∈ N →
        ContMDiffAt IW 𝓘(ℝ, Fin (k + 1) → ℝ) ∞ (fun w => χ (ρ' w)) w := fun ρ' h hn =>
      (contMDiffAt_extChartAt' (I := IV) (x := v₀) hn.1).comp w h
    have scomb : ContMDiffAt IW 𝓘(ℝ, Fin (k + 1) → ℝ) ∞
        (fun w => (1 - α w) • χ (ρ₁ w) + α w • χ (ρ₂ w)) w :=
      ((contMDiffAt_const.sub sα).smul (sχ ρ₁ s1 n1)).add (sα.smul (sχ ρ₂ s2 n2))
    have hmem : ∀ᶠ w' in 𝓝 w, (1 - α w') • χ (ρ₁ w') + α w' • χ (ρ₂ w') ∈ χ.target :=
      near.mono fun w' h => hconv w' h.1 h.2
    have hsymm := (contMDiffOn_extChartAt_symm (I := IV) (n := ∞) v₀) _ hmem.self_of_nhds
    exact (hsymm.comp w (scomb.contMDiffWithinAt
      (s := {w' | (1 - α w') • χ (ρ₁ w') + α w' • χ (ρ₂ w') ∈ χ.target})) fun x hx =>
        hx).contMDiffAt hmem
  refine ⟨ρ, eventually_nhdsSet_iff_exists.2 ⟨Ω, hΩo, union_subset ?_ ?_, fun w hw =>
    ⟨hsmooth w hw, fun v hv => hprop w hw v (fun u => (hU₁ w u).2.1 v hv)
      (fun u => (hU₂ w u).1.2.1 v hv), fun b t h => hprop w hw _ (fun u => (hU₁ w u).2.2 b t h)
      (fun u => (hU₂ w u).1.2.2 b t h)⟩⟩⟩
  · intro w hw
    refine ⟨Or.inl (hC₁W hw), fun h => ?_⟩
    obtain ⟨v, rfl⟩ := hl₁ hw
    have u1 := hmU h.1.1
    have u2 := hlU h.1.2
    refine h.2 ?_
    have e : ρ₁ (c.lower v) = ρ₂ (c.lower v) :=
      ((hU₁ _ u1).2.1 v rfl).trans ((hU₂ _ u2).1.2.1 v rfl).symm
    rw [e]
    exact ⟨(hU₂ _ u2).2.1, (hU₂ _ u2).2.2⟩
  · intro w hw
    have u2 := hC₂U hw
    refine ⟨Or.inr (hC₂W hw), fun h => h.2 ?_⟩
    have u1 := hmU h.1.1
    obtain ⟨v, rfl⟩ := hl₂ hw
    have e : ρ₁ (c.lower v) = ρ₂ (c.lower v) :=
      ((hU₁ _ u1).2.1 v rfl).trans ((hU₂ _ u2).1.2.1 v rfl).symm
    rw [e]
    exact ⟨(hU₂ _ u2).2.1, (hU₂ _ u2).2.2⟩

theorem exists_retraction [Nonempty V] :
    ∃ ρ : c.total → V, ∀ᶠ w in 𝓝ˢ (range c.lower), IsRetractionAt c ρ w := by
  classical
  have key : ∀ v : V, ∃ (ρ : c.total → V) (r : ℝ) (K : Set V),
      ball (extChartAt IV v v) r ∩ range IV ⊆ (extChartAt IV v).target ∧ IsCompact K ∧
      K ∈ 𝓝 v ∧ ∀ᶠ w in 𝓝ˢ (c.lower '' K), IsRetractionAt c ρ w ∧
        ρ w ∈ (chartAt (ManifoldHalfSpace (k + 1)) v).source ∧
        extChartAt IV v (ρ w) ∈ ball (extChartAt IV v v) r := by
    intro v
    obtain ⟨ρ, hρ⟩ := exists_localRetraction c v
    obtain ⟨r, hr0, hr⟩ := Metric.mem_nhdsWithin_iff.1 (extChartAt_target_mem_nhdsWithin (I := IV) v)
    have hρv : ρ (c.lower v) = v := hρ.self_of_nhds.2.1 v rfl
    have hρc : Tendsto ρ (𝓝 (c.lower v)) (𝓝 v) := by
      have h := hρ.self_of_nhds.1.continuousAt.tendsto
      rwa [hρv] at h
    have hN : ∀ᶠ y in 𝓝 v, y ∈ (chartAt (ManifoldHalfSpace (k + 1)) v).source ∧
        extChartAt IV v y ∈ ball (extChartAt IV v v) r :=
      Filter.Eventually.and ((chartAt _ v).open_source.mem_nhds (mem_chart_source _ v))
        ((continuousAt_extChartAt (I := IV) v).preimage_mem_nhds (ball_mem_nhds _ hr0))
    obtain ⟨O, hO, hOo, hvO⟩ := eventually_nhds_iff.1 (hρ.and (hρc.eventually hN))
    have hpre : c.lower ⁻¹' O ∈ 𝓝 v :=
      (hOo.preimage c.lower_isSmoothEmbedding.isEmbedding.continuous).mem_nhds hvO
    obtain ⟨K, hK, hKO, hKc⟩ := local_compact_nhds hpre
    exact ⟨ρ, r, K, hr, hKc, hK, eventually_nhdsSet_iff_exists.2
      ⟨O, hOo, image_subset_iff.2 hKO, hO⟩⟩
  choose ρ r K hr hKc hK hg using key
  obtain ⟨t, -, ht⟩ := isCompact_univ.elim_nhds_subcover K (fun v _ => hK v)
  have hcl : ∀ s : Finset V, IsClosed (c.lower '' ⋃ v ∈ s, K v) := fun s =>
    ((s.finite_toSet.isCompact_biUnion fun v _ => hKc v).image
      c.lower_isSmoothEmbedding.isEmbedding.continuous).isClosed
  have hind : ∀ s : Finset V, ∃ σ : c.total → V,
      ∀ᶠ w in 𝓝ˢ (c.lower '' ⋃ v ∈ s, K v), IsRetractionAt c σ w := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨fun _ => Classical.arbitrary V, by simp⟩
    | insert a s _ ih =>
      obtain ⟨σ, hσ⟩ := ih
      obtain ⟨τ, hτ⟩ := exists_retraction_union c σ (ρ a) (hcl s)
        ((hKc a).image c.lower_isSmoothEmbedding.isEmbedding.continuous).isClosed
        (image_subset_range _ _) (image_subset_range _ _) a (hr a) hσ (hg a)
      refine ⟨τ, ?_⟩
      rw [Finset.set_biUnion_insert, image_union, union_comm]
      exact hτ
  obtain ⟨σ, hσ⟩ := hind t
  have huniv : (⋃ v ∈ t, K v) = univ := eq_univ_of_univ_subset ht
  rw [huniv, image_univ] at hσ
  exact ⟨σ, hσ⟩

theorem injective_mfderiv_extend {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
    [ChartedSpace H X] [IsManifold I ∞ X] {χ : OpenPartialHomeomorph X H}
    (hχ : χ ∈ IsManifold.maximalAtlas I ∞ X) {x : X} (hx : x ∈ χ.source) :
    Injective (mfderiv I 𝓘(ℝ, E) (χ.extend I) x) := by
  have h1 : MDifferentiableAt I 𝓘(ℝ, E) (χ.extend I) x :=
    ((χ.contMDiffOn_extend hχ).contMDiffAt (χ.open_source.mem_nhds hx)).mdifferentiableAt
      (by simp)
  have hmaps : χ.source ⊆ χ.extend I ⁻¹' (I '' χ.target) := fun y hy =>
    ⟨χ y, χ.map_source hy, rfl⟩
  have h2 : MDifferentiableWithinAt 𝓘(ℝ, E) I (χ.extend I).symm
      (I '' χ.target) (χ.extend I x) :=
    ((contMDiffOn_extend_symm (I := I) hχ) _ (hmaps hx)).mdifferentiableWithinAt (by simp)
  have h3 := h2.hasMFDerivWithinAt.comp x h1.hasMFDerivAt.hasMFDerivWithinAt hmaps
  have h4 : HasMFDerivWithinAt I I ((χ.extend I).symm ∘ χ.extend I) χ.source x
      (ContinuousLinearMap.id ℝ (TangentSpace I x)) := by
    refine (hasMFDerivWithinAt_id (I := I) (s := χ.source) (x := x)).congr_of_eventuallyEq
      (eventually_nhdsWithin_of_forall fun y hy => ?_) ?_
    · exact χ.extend_left_inv hy
    · exact χ.extend_left_inv hx
  have h5 := (χ.open_source.uniqueMDiffWithinAt hx).eq h3 h4
  intro a b h
  have ha : (mfderivWithin 𝓘(ℝ, E) I (χ.extend I).symm (I '' χ.target)
      (χ.extend I x)) (mfderiv I 𝓘(ℝ, E) (χ.extend I) x a) = a :=
    congrArg (fun L => L a) h5
  have hb : (mfderivWithin 𝓘(ℝ, E) I (χ.extend I).symm (I '' χ.target)
      (χ.extend I x)) (mfderiv I 𝓘(ℝ, E) (χ.extend I) x b) = b :=
    congrArg (fun L => L b) h5
  exact ha.symm.trans (by rw [h]; exact hb)

theorem injective_mfderiv_ofChartedSpace {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X N : Type*} [TopologicalSpace X]
    [ChartedSpace H X] [IsManifold I ∞ X] [TopologicalSpace N] [ChartedSpace H N]
    [IsManifold I ∞ N] {Φ : X → N} {z : X} {G : Set X} (hG : IsOpen G) (hz : z ∈ G)
    (hΦ : ContMDiffOn I I ∞ Φ G) (hinj : Injective (mfderiv I I Φ z)) :
    letI := (DiffStructure.ofChartedSpace I X).chartedSpace
    letI := (DiffStructure.ofChartedSpace I N).chartedSpace
    Injective (mfderiv I I Φ z) := by
  set σ := DiffStructure.ofChartedSpace I X with hσ
  set τ := DiffStructure.ofChartedSpace I N with hτ
  set e := (σ.cover z).choose with he
  set d := (τ.cover (Φ z)).choose with hd
  have hem : e ∈ IsManifold.maximalAtlas I ∞ X := (σ.cover z).choose_spec.1
  have hez : z ∈ e.source := (σ.cover z).choose_spec.2
  have hdm : d ∈ IsManifold.maximalAtlas I ∞ N := (τ.cover (Φ z)).choose_spec.1
  have hdz : Φ z ∈ d.source := (τ.cover (Φ z)).choose_spec.2
  have hsm : σ.SmoothOn τ Φ G := by
    refine (DiffStructure.smoothOn_iff _ _ _ _ hG).2 ⟨hΦ.continuousOn, fun a ha b hb => ?_⟩
    refine ((contMDiffOn_iff_of_mem_maximalAtlas' (I := I) (I' := I) (n := ∞) ha hb
      (s := a.source ∩ (G ∩ Φ ⁻¹' b.source)) inter_subset_left (fun x hx => hx.2.2)).1
      (hΦ.mono (inter_subset_right.trans inter_subset_left))).mono ?_
    rintro y ⟨hy, hyr⟩
    have h1 : I.symm y ∈ a.target := hy.1
    refine ⟨a.symm (I.symm y), ⟨a.map_target h1, hy.2⟩, ?_⟩
    rw [OpenPartialHomeomorph.extend_coe, comp_apply, a.right_inv h1, I.right_inv hyr]
  have hΦd : MDifferentiableAt I I Φ z :=
    (hΦ.contMDiffAt (hG.mem_nhds hz)).mdifferentiableAt (by simp)
  have hed : MDifferentiableAt I 𝓘(ℝ, E) (e.extend I) z :=
    ((e.contMDiffOn_extend hem).contMDiffAt (e.open_source.mem_nhds hez)).mdifferentiableAt
      (by simp)
  have hdd : MDifferentiableAt I 𝓘(ℝ, E) (d.extend I) (Φ z) :=
    ((d.contMDiffOn_extend hdm).contMDiffAt (d.open_source.mem_nhds hdz)).mdifferentiableAt
      (by simp)
  have hmaps : e.source ⊆ e.extend I ⁻¹' (I '' e.target) := fun y hy =>
    ⟨e y, e.map_source hy, rfl⟩
  have hes : MDifferentiableWithinAt 𝓘(ℝ, E) I (e.extend I).symm (range I) (e.extend I z) := by
    have h := ((contMDiffOn_extend_symm (I := I) hem) _ (hmaps hez)).mdifferentiableWithinAt
      (by simp : (∞ : WithTop ℕ∞) ≠ 0)
    refine h.mono_of_mem_nhdsWithin ?_
    have h' := e.extend_target_mem_nhdsWithin (I := I) hez
    rwa [e.extend_target'] at h'
  have hinve : ∀ y ∈ e.source, (e.extend I).symm (e.extend I y) = y := fun y hy =>
    e.extend_left_inv hy
  have hinjd : Injective (mfderiv I 𝓘(ℝ, E) (d.extend I) (Φ z)) := by
    have hmapd : d.source ⊆ d.extend I ⁻¹' (I '' d.target) := fun y hy =>
      ⟨d y, d.map_source hy, rfl⟩
    have h2 : MDifferentiableWithinAt 𝓘(ℝ, E) I (d.extend I).symm (I '' d.target)
        (d.extend I (Φ z)) :=
      ((contMDiffOn_extend_symm (I := I) hdm) _ (hmapd hdz)).mdifferentiableWithinAt (by simp)
    have h3 := h2.hasMFDerivWithinAt.comp (Φ z) hdd.hasMFDerivAt.hasMFDerivWithinAt hmapd
    have h4 : HasMFDerivWithinAt I I ((d.extend I).symm ∘ d.extend I) d.source (Φ z)
        (ContinuousLinearMap.id ℝ (TangentSpace I (Φ z))) := by
      refine (hasMFDerivWithinAt_id (I := I) (s := d.source) (x := Φ z)).congr_of_eventuallyEq
        (eventually_nhdsWithin_of_forall fun y hy => ?_) ?_
      · exact d.extend_left_inv hy
      · exact d.extend_left_inv hdz
    have h5 := (d.open_source.uniqueMDiffWithinAt hdz).eq h3 h4
    intro a b h
    have ha : (mfderivWithin 𝓘(ℝ, E) I (d.extend I).symm (I '' d.target) (d.extend I (Φ z)))
        (mfderiv I 𝓘(ℝ, E) (d.extend I) (Φ z) a) = a := congrArg (fun L => L a) h5
    have hb : (mfderivWithin 𝓘(ℝ, E) I (d.extend I).symm (I '' d.target) (d.extend I (Φ z)))
        (mfderiv I 𝓘(ℝ, E) (d.extend I) (Φ z) b) = b := congrArg (fun L => L b) h5
    exact ha.symm.trans (by rw [h]; exact hb)
  have hinje : Injective (mfderivWithin 𝓘(ℝ, E) I (e.extend I).symm (range I) (e.extend I z)) := by
    have hu : UniqueMDiffWithinAt 𝓘(ℝ, E) (range I) (e.extend I z) :=
      I.uniqueDiffOn.uniqueMDiffOn _ (mem_range_self _)
    have hback : (e.extend I).symm (e.extend I z) = z := hinve z hez
    have h1 : HasMFDerivWithinAt 𝓘(ℝ, E) I (e.extend I).symm (range I) (e.extend I z)
        (mfderivWithin 𝓘(ℝ, E) I (e.extend I).symm (range I) (e.extend I z)) :=
      hes.hasMFDerivWithinAt
    have hed' : HasMFDerivAt I 𝓘(ℝ, E) (e.extend I) ((e.extend I).symm (e.extend I z))
        (mfderiv I 𝓘(ℝ, E) (e.extend I) z) := by
      rw [hback]
      exact hed.hasMFDerivAt
    have h3 := hed'.comp_hasMFDerivWithinAt (e.extend I z) h1
    have h4 : HasMFDerivWithinAt 𝓘(ℝ, E) 𝓘(ℝ, E) (e.extend I ∘ (e.extend I).symm) (range I)
        (e.extend I z) (ContinuousLinearMap.id ℝ E) := by
      have htarget := e.extend_target_mem_nhdsWithin (I := I) hez
      refine (hasMFDerivWithinAt_id (I := 𝓘(ℝ, E)) (s := range I)
        (x := e.extend I z)).congr_of_eventuallyEq
        (Filter.mem_of_superset htarget fun y hy => (e.extend I).right_inv hy) ?_
      exact (e.extend I).right_inv ((e.extend I).map_source (by rwa [e.extend_source]))
    have h5 := hu.eq h3 h4
    intro a b h
    have ha := congrArg (fun L => L a) h5
    have hb := congrArg (fun L => L b) h5
    change mfderiv I 𝓘(ℝ, E) (e.extend I) z (mfderivWithin 𝓘(ℝ, E) I (e.extend I).symm (range I)
      (e.extend I z) a) = a at ha
    change mfderiv I 𝓘(ℝ, E) (e.extend I) z (mfderivWithin 𝓘(ℝ, E) I (e.extend I).symm (range I)
      (e.extend I z) b) = b at hb
    rw [← ha, ← hb, h]
  have hcomp : mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (d.extend I ∘ Φ ∘ (e.extend I).symm) (range I)
      (e.extend I z) = (mfderiv I 𝓘(ℝ, E) (d.extend I) (Φ z)).comp
        ((mfderiv I I Φ z).comp
          (mfderivWithin 𝓘(ℝ, E) I (e.extend I).symm (range I) (e.extend I z))) := by
    have hu : UniqueMDiffWithinAt 𝓘(ℝ, E) (range I) (e.extend I z) :=
      I.uniqueDiffOn.uniqueMDiffOn _ (mem_range_self _)
    have hback : (e.extend I).symm (e.extend I z) = z := hinve z hez
    have h1 : HasMFDerivAt I I Φ ((e.extend I).symm (e.extend I z)) (mfderiv I I Φ z) := by
      rw [hback]
      exact hΦd.hasMFDerivAt
    have h2 := h1.comp_hasMFDerivWithinAt (e.extend I z) hes.hasMFDerivWithinAt
    have h3 : HasMFDerivAt I 𝓘(ℝ, E) (d.extend I) ((Φ ∘ (e.extend I).symm) (e.extend I z))
        (mfderiv I 𝓘(ℝ, E) (d.extend I) (Φ z)) := by
      rw [comp_apply, hback]
      exact hdd.hasMFDerivAt
    exact (h3.comp_hasMFDerivWithinAt (e.extend I z) h2).mfderivWithin hu
  have h : let := σ.chartedSpace; let := τ.chartedSpace; ContMDiffOn I I ∞ Φ G := hsm
  have hmd : let := σ.chartedSpace; let := τ.chartedSpace; MDifferentiableAt I I Φ z := by
    let := σ.chartedSpace
    let := τ.chartedSpace
    exact (h.contMDiffAt (hG.mem_nhds hz)).mdifferentiableAt (by simp)
  have hval : (let := σ.chartedSpace; let := τ.chartedSpace; mfderiv I I Φ z) =
      mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (d.extend I ∘ Φ ∘ (e.extend I).symm) (range I)
        (e.extend I z) := by
    let := σ.chartedSpace
    let := τ.chartedSpace
    rw [hmd.mfderiv, mfderivWithin_eq_fderivWithin]
    rfl
  have hinj' : Injective (mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (d.extend I ∘ Φ ∘ (e.extend I).symm)
      (range I) (e.extend I z)) := by
    rw [hcomp]
    exact hinjd.comp (hinj.comp hinje)
  let := σ.chartedSpace
  let := τ.chartedSpace
  change Injective ⇑(mfderiv I I Φ z)
  exact (congrArg (fun L : E →L[ℝ] E => Injective ⇑L) hval).mpr hinj'

end FaceCollar

end Novikov.WallSurgery.Realization
