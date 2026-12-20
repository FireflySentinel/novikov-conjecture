module

public import Novikov.SimplexCoordinates
public import Novikov.ThomSpace
public import Novikov.TransverseZeroSet
public import Novikov.SmoothFilling
public import Novikov.ZeroSetOrientation

@[expose] public section

noncomputable section

open CategoryTheory Set Function Module Filter Matrix OAI.Topology.SingularHomology
  OAI.Topology.HomotopyGroup
open scoped ContDiff Topology unitInterval Manifold

namespace Novikov

section Pullback

variable {H V W : Type*} [TopologicalSpace H] [TopologicalSpace V] [TopologicalSpace W]
  [ChartedSpace H W]

@[implicit_reducible]
def chartedSpaceOfHomeomorph (ψ : V ≃ₜ W) : ChartedSpace H V where
  atlas := (fun c => ψ.toOpenPartialHomeomorph.trans c) '' atlas H W
  chartAt v := ψ.toOpenPartialHomeomorph.trans (chartAt H (ψ v))
  mem_chart_source v := by simp
  chart_mem_atlas v := mem_image_of_mem _ (chart_mem_atlas H (ψ v))

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (J : ModelWithCorners ℝ F H)
  (ψ : V ≃ₜ W)

theorem isManifold_chartedSpaceOfHomeomorph [IsManifold J ∞ W] :
    letI := chartedSpaceOfHomeomorph (H := H) ψ
    IsManifold J ∞ V := by
  let := chartedSpaceOfHomeomorph (H := H) ψ
  have : HasGroupoid V (contDiffGroupoid ∞ J) := by
    refine ⟨fun he he' => ?_⟩
    obtain ⟨c, hc, rfl⟩ := he
    obtain ⟨c', hc', rfl⟩ := he'
    refine (contDiffGroupoid ∞ J).mem_of_eqOnSource
      ((contDiffGroupoid ∞ J).compatible hc hc') ⟨?_, fun u _ => ?_⟩
    · ext u
      simp
    · change c' (ψ (ψ.symm (c.symm u))) = c' (c.symm u)
      rw [ψ.apply_symm_apply]
  exact IsManifold.mk' J ∞ V

theorem contMDiff_chartedSpaceOfHomeomorph :
    letI := chartedSpaceOfHomeomorph (H := H) ψ
    ContMDiff J J ∞ ψ := by
  let := chartedSpaceOfHomeomorph (H := H) ψ
  intro v
  rw [contMDiffAt_iff]
  refine ⟨ψ.continuous.continuousAt, ?_⟩
  refine contDiffWithinAt_id.congr_of_eventuallyEq ?_ ((extChartAt J v).right_inv
    ((extChartAt J v).map_source (mem_extChartAt_source v)))
  filter_upwards [extChartAt_target_mem_nhdsWithin v] with u hu
  exact (extChartAt J v).right_inv hu

theorem contMDiff_chartedSpaceOfHomeomorph_symm :
    letI := chartedSpaceOfHomeomorph (H := H) ψ
    ContMDiff J J ∞ ψ.symm := by
  let := chartedSpaceOfHomeomorph (H := H) ψ
  intro w
  rw [contMDiffAt_iff]
  refine ⟨ψ.symm.continuous.continuousAt, ?_⟩
  have h : extChartAt J (ψ.symm w) = (ψ.toEquiv.toPartialEquiv.trans (extChartAt J w)) := by
    have h₀ : chartAt H (ψ.symm w) = ψ.toOpenPartialHomeomorph.trans (chartAt H w) := by
      change ψ.toOpenPartialHomeomorph.trans (chartAt H (ψ (ψ.symm w))) = _
      rw [ψ.apply_symm_apply]
    simp only [extChartAt, OpenPartialHomeomorph.extend, h₀]
    exact PartialEquiv.trans_assoc _ _ _
  refine contDiffWithinAt_id.congr_of_eventuallyEq ?_ ?_
  · filter_upwards [extChartAt_target_mem_nhdsWithin w] with u hu
    rw [h]
    change extChartAt J w (ψ (ψ.symm ((extChartAt J w).symm u))) = u
    rw [ψ.apply_symm_apply, (extChartAt J w).right_inv hu]
  · rw [h]
    change extChartAt J w (ψ (ψ.symm ((extChartAt J w).symm (extChartAt J w w)))) = extChartAt J w w
    rw [ψ.apply_symm_apply, (extChartAt J w).left_inv (mem_extChartAt_source w)]

end Pullback

theorem exists_collar_det {n k N : ℕ} (hN : N = n + k) :
    ∃ (L : (Fin (n + 1 + k) → ℝ) ≃L[ℝ] (Fin N → ℝ) × ℝ) (ε : ℝ), ε ≠ 0 ∧
      ∀ (D : (Fin n → ℝ) →L[ℝ] (Fin N → ℝ)) (M : (Fin N → ℝ) →L[ℝ] (Fin k → ℝ))
        (DV : (Fin (n + 1) → ℝ) →L[ℝ] (Fin N → ℝ) × ℝ),
        (∀ w, DV w = (D (Fin.init w), w (Fin.last n) / 6)) →
        (normalMatrix rfl (L.symm.toContinuousLinearMap.comp DV)
            (LinearMap.toMatrix' ((M.comp (ContinuousLinearMap.fst ℝ (Fin N → ℝ) ℝ)).comp
              L.toContinuousLinearMap).toLinearMap).transpose).det =
          ε * (normalMatrix hN D (LinearMap.toMatrix' M.toLinearMap).transpose).det / 6 := by
  let ρ : Fin (n + 1 + k) ≃ Fin N ⊕ Fin 1 :=
    (finCongr (by omega)).trans (finSumFinEquiv (m := N) (n := 1)).symm
  let κ : Fin (n + 1 + k) ≃ Fin N ⊕ Fin 1 :=
    (splitIndex (n := n + 1) (k := k) rfl).trans
      (((finSumFinEquiv (m := n) (n := 1)).symm.sumCongr (Equiv.refl _)).trans
        ((Equiv.sumAssoc _ _ _).trans
          (((Equiv.refl _).sumCongr (Equiv.sumComm _ _)).trans
            ((Equiv.sumAssoc _ _ _).symm.trans
              ((splitIndex hN).symm.sumCongr (Equiv.refl _))))))
  let π : Equiv.Perm (Fin N ⊕ Fin 1) := ρ.symm.trans κ
  let l : (Fin (n + 1 + k) → ℝ) ≃ₗ[ℝ] (Fin N → ℝ) × ℝ :=
    (LinearEquiv.funCongrLeft ℝ ℝ ρ.symm).trans
      ((LinearEquiv.sumArrowLequivProdArrow _ _ ℝ ℝ).trans
        ((LinearEquiv.refl ℝ _).prodCongr (LinearEquiv.funUnique (Fin 1) ℝ ℝ)))
  have hl (u) : l u = (fun m => u (ρ.symm (.inl m)), u (ρ.symm (.inr 0))) := rfl
  have hls (p : (Fin N → ℝ) × ℝ) (i) : l.symm p i = Sum.elim p.1 (fun _ => p.2) (ρ i) := by
    have h : l (fun i => Sum.elim p.1 (fun _ => p.2) (ρ i)) = p := by
      rw [hl]
      refine Prod.ext (funext fun m => ?_) ?_
      · change Sum.elim p.1 (fun _ => p.2) (ρ (ρ.symm (.inl m))) = p.1 m
        rw [ρ.apply_symm_apply, Sum.elim_inl]
      · change Sum.elim p.1 (fun _ => p.2) (ρ (ρ.symm (.inr 0))) = p.2
        rw [ρ.apply_symm_apply, Sum.elim_inr]
    exact congrFun ((l.symm_apply_eq).mpr h.symm) i
  refine ⟨l.toContinuousLinearEquiv, (Equiv.Perm.sign π : ℤ), ?_, fun D M DV hDV => ?_⟩
  · exact_mod_cast (Equiv.Perm.sign π).ne_zero
  · set B := normalMatrix hN D (LinearMap.toMatrix' M.toLinearMap).transpose with hB
    let big : Matrix (Fin N ⊕ Fin 1) (Fin N ⊕ Fin 1) ℝ :=
      fromBlocks B 0 0 (of fun _ _ => 1 / 6)
    have he : normalMatrix rfl (l.toContinuousLinearEquiv.symm.toContinuousLinearMap.comp DV)
        (LinearMap.toMatrix' ((M.comp (ContinuousLinearMap.fst ℝ (Fin N → ℝ) ℝ)).comp
          l.toContinuousLinearEquiv.toContinuousLinearMap).toLinearMap).transpose =
        big.submatrix ρ κ := by
      ext i j
      have hκ : κ j = Sum.elim (fun a => Sum.elim (fun a' => .inl ((splitIndex hN).symm (.inl a')))
          (fun z => .inr z) ((finSumFinEquiv (m := n) (n := 1)).symm a))
          (fun b => .inl ((splitIndex hN).symm (.inr b))) (splitIndex (n := n + 1) (k := k) rfl j) := by
        simp only [κ, Equiv.trans_apply]
        rcases splitIndex (n := n + 1) (k := k) rfl j with a | b
        · rcases h : (finSumFinEquiv (m := n) (n := 1)).symm a with a' | z <;> simp [h]
        · simp
      change Sum.elim (fun a => l.symm (DV (Pi.single a 1)) i)
          (fun b => M (l (Pi.single i 1)).1 b) (splitIndex (n := n + 1) (k := k) rfl j) =
        big (ρ i) (κ j)
      rw [hκ]
      rcases splitIndex (n := n + 1) (k := k) rfl j with a | b
      · simp only [Sum.elim_inl]
        rw [hls, hDV]
        obtain ⟨a', rfl⟩ := (finSumFinEquiv (m := n) (n := 1)).surjective a
        rw [Equiv.symm_apply_apply]
        rcases a' with a' | z
        · have h₁ : Fin.init (α := fun _ => ℝ)
              (Pi.single (M := fun _ => ℝ) (finSumFinEquiv (.inl a') : Fin (n + 1)) 1) =
              Pi.single a' 1 := by
            funext m
            simp only [Fin.init, finSumFinEquiv_apply_left, Pi.single_apply]
            exact if_congr Fin.castSucc_inj rfl rfl
          have h₂ : (Pi.single (finSumFinEquiv (.inl a') : Fin (n + 1)) (1 : ℝ) :
              Fin (n + 1) → ℝ) (Fin.last n) = 0 := by
            refine Pi.single_eq_of_ne ?_ _
            exact (Fin.castSucc_lt_last a').ne'
          rw [h₁, h₂]
          rcases ρ i with m | z'
          · change D (Pi.single a' 1) m = B m ((splitIndex hN).symm (.inl a'))
            rw [hB, normalMatrix, submatrix_apply, Equiv.apply_symm_apply]
            rfl
          · exact zero_div _
        · have hz : (finSumFinEquiv (.inr z) : Fin (n + 1)) = Fin.last n := by
            rw [Subsingleton.elim z 0]
            rfl
          have h₁ : Fin.init (Pi.single (Fin.last n) (1 : ℝ) : Fin (n + 1) → ℝ) = 0 := by
            funext m
            exact Pi.single_eq_of_ne (Fin.castSucc_lt_last m).ne _
          rw [hz, h₁, map_zero, Pi.single_eq_same]
          rcases ρ i with m | z'
          · rfl
          · rfl
      · simp only [Sum.elim_inr]
        have h₁ : (l (Pi.single i 1)).1 = Sum.elim (fun m => Pi.single m 1) (fun _ => 0) (ρ i) := by
          rw [hl]
          funext m
          change (Pi.single i (1 : ℝ) : Fin (n + 1 + k) → ℝ) (ρ.symm (.inl m)) = _
          rcases h : ρ i with m' | z
          · rw [Sum.elim_inl, Pi.single_apply, Pi.single_apply]
            refine if_congr ?_ rfl rfl
            rw [ρ.symm_apply_eq, h, Sum.inl.injEq]
          · refine Pi.single_eq_of_ne (fun hc => ?_) _
            rw [ρ.symm_apply_eq, h] at hc
            exact Sum.inl_ne_inr hc
        rw [h₁]
        rcases ρ i with m | z
        · change M (Pi.single m 1) b = B m ((splitIndex hN).symm (.inr b))
          rw [hB, normalMatrix, submatrix_apply, Equiv.apply_symm_apply]
          rfl
        · change M 0 b = 0
          rw [map_zero]
          rfl
    have hsub : big.submatrix ρ κ = (big.submatrix id π).submatrix ρ ρ := by
      ext i j
      simp [π]
    rw [he, hsub, det_submatrix_equiv_self, det_permute', det_fromBlocks_zero₂₁, det_fin_one,
      of_apply]
    ring

attribute [local instance] ClosedOrientedManifold.charts

theorem exists_collarPoint_of_mem_source {X : TopCat} {A : Set X} (K : ManifoldCollar X A)
    {d : ℕ} (M : ClosedOrientedManifold.{0} d) (h : M.space ≅ TopCat.of A) [Nonempty M.space]
    (e : OpenPartialHomeomorph M.space (Fin d → ℝ)) {p : (Aᶜ : Set X)}
    (hp : p ∈ (PontryaginDef.collarChart K M h e).source) :
    ∃ x τ, PontryaginDef.collarPoint K M h (x, τ) = p ∧ x ∈ e.source := by
  obtain ⟨h₁, h₂⟩ := hp
  obtain ⟨⟨x, τ⟩, hq⟩ : p ∈ range (PontryaginDef.collarPoint K M h) := by
    simpa [PontryaginDef.collarCoordinates] using h₁
  refine ⟨x, τ, hq, ?_⟩
  have h₃ : PontryaginDef.collarCoordinates K M h p ∈ ((e.prod
      PontryaginDef.intervalCoordinate).transHomeomorph
        (PontryaginDef.snocCoordinates d).toHomeomorph).source := h₂
  rw [← hq, PontryaginDef.collarCoordinates_point] at h₃
  exact h₃.1

theorem exists_nullBordism {n k N q : ℕ} (hN : N = n + k) {Y : TopCat.{0}} [Nonempty Y]
    (M : ClosedOrientedManifold.{0} n) (hM : PontryaginDef.IsSmoothAtlas M) (f : M.space ⟶ Y)
    (S : RegularSection (Fin N → ℝ) (EuclideanSpace ℝ (Fin q)) n k)
    (hS : S.domain ⊆ openCoordinates N)
    (φ : M.space ≃ₘ⟮𝓘(ℝ, Fin n → ℝ), 𝓘(ℝ, Fin n → ℝ)⟯ S.ZeroSet)
    (h : C(Simplex N, ThomSpace q k Y))
    (hin : ∀ y : closedCoordinates N, y.1 ∈ S.domain →
      ThomSpace.height (h (coordinatePoint y)) < 1 ∧
      ThomSpace.projection (h (coordinatePoint y)) = S.projection y.1 ∧
      ThomSpace.vector (h (coordinatePoint y)) = S.vector y.1)
    (hout : ∀ y : closedCoordinates N, y.1 ∉ S.domain → h (coordinatePoint y) = ThomSpace.base)
    (hlab : ∀ (x : M.space) (y : closedCoordinates N), y.1 = (φ x).1 →
      ThomSpace.label (h (coordinatePoint y)) = f x)
    (c : M.space → OpenPartialHomeomorph M.space (Fin n → ℝ)) (hcs : ∀ x, x ∈ (c x).source)
    (hc : ∀ x, c x ∈ IsManifold.maximalAtlas 𝓘(ℝ, Fin n → ℝ) ∞ M.space) (s : M.space → ℝ)
    (hsign : ∀ (x : M.space) (y : closedCoordinates N), y.1 = (φ x).1 →
      ∀ (hh : ThomSpace.height (h (coordinatePoint y)) < 1) (A : Frame q k),
        ThomSpace.plane ⟨_, hh⟩ = Quotient.mk _ A →
          0 < s x * (normalMatrix hN (fderiv ℝ (fun u => (φ ((c x).symm u)).1) (c x x))
            (LinearMap.toMatrix' (frameCoordinates A.1
              (fderiv ℝ S.value (φ x).1)).toLinearMap).transpose).det)
    (H : C(I × Simplex N, ThomSpace q k Y)) (H₀ : ∀ s, H (0, s) = h s)
    (H₁ : ∀ s, H (1, s) = ThomSpace.base)
    (Hb : ∀ t, ∀ s ∈ SimplexBoundary.boundary N, H (t, s) = ThomSpace.base) :
    ∃ (B : SmoothBounding M f) (cs : ChartedSpace (Fin (n + 1) → ℝ) (↥(B.boundaryᶜ))),
      (∀ e ∈ cs.atlas, ∀ e' ∈ cs.atlas, ∀ u ∈ (e.symm.trans e').source,
        0 < (fderiv ℝ (e.symm.trans e') u).det) ∧
      ∀ (a : M.space) (τ : Ioo (0 : ℝ) 1), ∀ e ∈ cs.atlas,
        have : Nonempty M.space := ⟨a⟩
        PontryaginDef.collarPoint B.collar M B.boundaryIso (a, τ) ∈ e.source →
          0 < s a * (fderiv ℝ (PontryaginDef.collarChart B.collar M B.boundaryIso (c a) ∘ e.symm)
            (e (PontryaginDef.collarPoint B.collar M B.boundaryIso (a, τ)))).det := by
  have : IsManifold 𝓘(ℝ, Fin n → ℝ) ∞ M.space := hM
  have := M.compact
  have : CompactSpace S.ZeroSet := φ.toHomeomorph.compactSpace
  classical
  let E := (Fin N → ℝ) × ℝ
  have hclamp : Continuous fun t : ℝ => projIcc (0 : ℝ) 1 zero_le_one (3 * t - 1) :=
    continuous_projIcc.comp ((continuous_const.mul continuous_id).sub continuous_const)
  let G : E → ThomSpace q k Y := fun p =>
    if hp : p.1 ∈ closedCoordinates N then
      H (projIcc (0 : ℝ) 1 zero_le_one (3 * p.2 - 1), coordinatePoint ⟨p.1, hp⟩)
    else ThomSpace.base
  have hG (p : E) (hp : p.1 ∈ closedCoordinates N) :
      G p = H (projIcc (0 : ℝ) 1 zero_le_one (3 * p.2 - 1), coordinatePoint ⟨p.1, hp⟩) :=
    dite_eq_left hp
  have hGc : ContinuousOn G (Prod.fst ⁻¹' closedCoordinates N) := by
    refine continuousOn_iff_continuous_domRestrict.mpr ?_
    have hc : Continuous fun p : (Prod.fst ⁻¹' closedCoordinates N : Set E) =>
        H (projIcc (0 : ℝ) 1 zero_le_one (3 * p.1.2 - 1), coordinatePoint ⟨p.1.1, p.2⟩) :=
      H.continuous.comp ((hclamp.comp (continuous_snd.comp continuous_subtype_val)).prodMk
        (continuous_coordinatePoint.comp
          ((continuous_fst.comp continuous_subtype_val).subtype_mk _)))
    exact hc.congr fun p => (hG p.1 p.2).symm
  have hGlow (p : E) (hp : p.1 ∈ closedCoordinates N) (ht : p.2 ≤ 1 / 3) :
      G p = h (coordinatePoint ⟨p.1, hp⟩) := by
    rw [hG p hp, projIcc_of_le_left zero_le_one (by linarith)]
    exact H₀ _
  have hGhigh (p : E) (hp : p.1 ∈ closedCoordinates N) (ht : 2 / 3 ≤ p.2) :
      G p = ThomSpace.base := by
    rw [hG p hp, projIcc_of_right_le zero_le_one (by linarith)]
    exact H₁ _
  have hbase : ThomSpace.height (ThomSpace.base : ThomSpace q k Y) = 1 := rfl
  have hGbd (p : E) (hp : p.1 ∈ closedCoordinates N) (hi : p.1 ∉ openCoordinates N) :
      ThomSpace.height (G p) = 1 := by
    rw [hG p hp, Hb _ _ (coordinatePoint_mem_boundary (y := ⟨p.1, hp⟩) hi), hbase]
  let U : Set E := Prod.fst ⁻¹' openCoordinates N ∩ G ⁻¹' {t | ThomSpace.height t < 1}
  have hUc : ∀ p ∈ U, p.1 ∈ closedCoordinates N := fun p hp => openCoordinates_subset hp.1
  have hU : IsOpen U :=
    (hGc.mono fun p hp => openCoordinates_subset hp).isOpen_inter_preimage
      (isOpen_openCoordinates.preimage continuous_fst) ThomSpace.isOpen_height_lt
  have hGU : ContinuousOn G U := hGc.mono hUc
  have hm : MapsTo G U {t | ThomSpace.height t < 1} := fun p hp => hp.2
  let P : E → EuclideanSpace ℝ (Fin q) →L[ℝ] EuclideanSpace ℝ (Fin q) :=
    fun p => ThomSpace.projection (G p)
  let v : E → EuclideanSpace ℝ (Fin q) := fun p => ThomSpace.vector (G p)
  have hd (p) (hp : p ∈ U) := ThomSpace.data_of_height_lt (hm hp)
  have hlow (p : E) (hp : p ∈ U) (ht : p.2 ≤ 1 / 3) :
      p.1 ∈ S.domain ∧ P p = S.projection p.1 ∧ v p = S.vector p.1 := by
    have hc := hUc p hp
    have he := hGlow p hc ht
    have hmem : p.1 ∈ S.domain := by
      by_contra hn
      have h₁ : ThomSpace.height (G p) = 1 := by rw [he, hout ⟨p.1, hc⟩ hn, hbase]
      exact (hm hp).ne h₁
    have h₂ := hin ⟨p.1, hc⟩ hmem
    exact ⟨hmem, (congrArg ThomSpace.projection he).trans h₂.2.1,
      (congrArg ThomSpace.vector he).trans h₂.2.2⟩
  have hzeroS (y : Fin N → ℝ) (hy : y ∈ S.domain) (t : ℝ) (ht : t ≤ 1 / 3) :
      (y, t) ∈ U ∧ P (y, t) = S.projection y ∧ v (y, t) = S.vector y := by
    have hc := openCoordinates_subset (hS hy)
    have h₂ := hin ⟨y, hc⟩ hy
    have he := hGlow (y, t) hc ht
    have hU' : (y, t) ∈ U := ⟨hS hy, by
      change ThomSpace.height (G (y, t)) < 1
      rw [he]
      exact h₂.1⟩
    exact ⟨hU', (hlow _ hU' ht).2⟩
  let W : Set E := Prod.snd ⁻¹' Iio (1 / 3)
  let C₁ : Set E := Prod.snd ⁻¹' Iic (1 / 5)
  let C₂ : Set E := Prod.snd ⁻¹' Iic (1 / 4)
  have hfst : MapsTo Prod.fst (W ∩ U) S.domain := fun p hp => (hlow p hp.2 (le_of_lt hp.1)).1
  have hPW : ContDiffOn ℝ ∞ P (W ∩ U) :=
    (S.contDiffOn_projection.comp contDiff_fst.contDiffOn hfst).congr fun p hp =>
      (hlow p hp.2 (le_of_lt hp.1)).2.1
  have hvW : ContDiffOn ℝ ∞ v (W ∩ U) :=
    (S.contDiffOn_vector.comp contDiff_fst.contDiffOn hfst).congr fun p hp =>
      (hlow p hp.2 (le_of_lt hp.1)).2.2
  have hreg : ∀ p ∈ C₁ ∩ U, P p (v p) = 0 → ∀ w, P p w = w →
      ∃ u, fderiv ℝ (fun z => P z (v z)) p u = w := by
    intro p hp h0 w hw
    have ht : p.2 < 1 / 3 := lt_of_le_of_lt (show p.2 ≤ 1 / 5 from hp.1) (by norm_num)
    obtain ⟨hpS, hP, hv⟩ := hlow p hp.2 ht.le
    have h0' : S.projection p.1 (S.vector p.1) = 0 := by rwa [hP, hv] at h0
    obtain ⟨u, hu⟩ := S.regular p.1 hpS h0' w (by rwa [hP] at hw)
    have he : (fun z : E => P z (v z)) =ᶠ[𝓝 p] S.value ∘ Prod.fst := by
      have hWo : IsOpen W := isOpen_Iio.preimage continuous_snd
      filter_upwards [(hWo.inter hU).mem_nhds ⟨ht, hp.2⟩] with z hz
      have h := hlow z hz.2 (le_of_lt hz.1)
      change P z (v z) = S.projection z.1 (S.vector z.1)
      rw [h.2.1, h.2.2]
    have hD : HasFDerivAt (S.value ∘ Prod.fst)
        ((fderiv ℝ S.value p.1).comp (ContinuousLinearMap.fst ℝ (Fin N → ℝ) ℝ)) p :=
      (S.differentiableAt_value hpS).hasFDerivAt.comp p hasFDerivAt_fst
    refine ⟨(u, 0), ?_⟩
    rw [he.fderiv_eq, hD.fderiv]
    exact hu
  obtain ⟨R, hR, hsmall, hRP, hRv, hRc⟩ := exists_transverse_regularSection (n := n + 1) (k := k)
    (E := E) (V := EuclideanSpace ℝ (Fin q))
    (by rw [finrank_prod, finrank_fin_fun, finrank_self, hN]; omega) U hU P v
    (ThomSpace.continuousOn_projection.comp hGU hm) (ThomSpace.continuousOn_vector.comp hGU hm)
    (fun p hp => (hd p hp).1) (fun p hp => (hd p hp).2.1) (fun p hp => (hd p hp).2.2.1)
    (fun p hp => (hd p hp).2.2.2.1) (fun p hp => (hd p hp).2.2.2.2.trans_le (le_of_lt (hm hp)))
    C₁ C₂ W (isClosed_Iic.preimage continuous_snd) (isClosed_Iic.preimage continuous_snd)
    (isOpen_Iio.preimage continuous_snd)
    (fun p hp => mem_interior.mpr ⟨Prod.snd ⁻¹' Iio (1 / 4), fun q hq => le_of_lt (α := ℝ) hq,
      isOpen_Iio.preimage continuous_snd, lt_of_le_of_lt (show p.2 ≤ 1 / 5 from hp) (by norm_num)⟩)
    (fun p hp => lt_of_le_of_lt (show p.2 ≤ 1 / 4 from hp) (by norm_num)) hPW hvW hreg
  have hRU : ∀ z : R.ZeroSet, z.1 ∈ U := fun z => hR ▸ z.2.1
  have hbound (p : E) (hp : p ∈ U) : p.2 ≤ 1 := by
    by_contra ht
    have h₁ : ThomSpace.height (G p) = 1 := by
      rw [hGhigh p (hUc p hp) (by linarith [not_le.mp ht]), hbase]
    exact (hm hp).ne h₁
  have hRlow (p : E) (hp : p ∈ U) (ht : p.2 ≤ 1 / 5) : R.value p = S.value p.1 := by
    have h₂ := hlow p hp (ht.trans (by norm_num))
    have h₃ : R.projection p = P p := hRP ⟨show p.2 ≤ 1 / 4 from ht.trans (by norm_num), hp⟩
    have h₄ : R.vector p = v p := hRv ⟨ht, hp⟩
    change R.projection p (R.vector p) = S.projection p.1 (S.vector p.1)
    rw [h₃, h₄, h₂.2.1, h₂.2.2]
  let K : Set E := (closedCoordinates N ×ˢ Icc (0 : ℝ) 1) ∩
    (fun p => ThomSpace.height (G p)) ⁻¹' Iic (1 / 2)
  have hKc : IsCompact K := by
    refine (isCompact_closedCoordinates.prod isCompact_Icc).of_isClosed_subset ?_ inter_subset_left
    exact (ThomSpace.continuous_height.comp_continuousOn
      (hGc.mono fun p hp => hp.1)).preimage_isClosed_of_isClosed
        (isCompact_closedCoordinates.prod isCompact_Icc).isClosed isClosed_Iic
  have hKU : K ⊆ U := by
    rintro p ⟨hp, hh⟩
    have hlt : ThomSpace.height (G p) < 1 := lt_of_le_of_lt (show _ ≤ (1 / 2 : ℝ) from hh) (by norm_num)
    refine ⟨?_, hlt⟩
    by_contra hi
    exact hlt.ne (hGbd p hp.1 hi)
  let Z : Set E := {p | p ∈ U ∧ R.value p = 0 ∧ 0 ≤ p.2}
  have hZc : IsCompact Z := by
    have he : Z = K ∩ R.value ⁻¹' {0} := by
      ext p
      constructor
      · rintro ⟨hp, h0, ht⟩
        have hz := hsmall ⟨p, hR ▸ hp, h0⟩
        rw [(hd p hp).2.2.2.2] at hz
        exact ⟨⟨⟨hUc p hp, ht, hbound p hp⟩, hz.le⟩, h0⟩
      · rintro ⟨hp, h0⟩
        exact ⟨hKU hp, h0, hp.1.2.1⟩
    rw [he]
    exact hKc.of_isClosed_subset
      ((R.contDiffOn_value.continuousOn.mono fun p hp => hR ▸ hKU hp).preimage_isClosed_of_isClosed
        hKc.isClosed isClosed_singleton) inter_subset_left
  let X : TopCat.{0} := TopCat.of {z : R.ZeroSet // 0 ≤ z.1.2}
  have hXc : CompactSpace {z : R.ZeroSet // 0 ≤ z.1.2} := by
    refine isCompact_iff_compactSpace.mp (show IsCompact {z : R.ZeroSet | 0 ≤ z.1.2} from ?_)
    refine (Topology.IsInducing.subtypeVal.isCompact_iff).mpr ?_
    have he : Subtype.val '' {z : R.ZeroSet | 0 ≤ z.1.2} = Z := by
      ext p
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨hRU z, z.2.2, hz⟩
      · rintro ⟨hp, h0, ht⟩
        exact ⟨⟨p, hR ▸ hp, h0⟩, ht, rfl⟩
    exact he.symm ▸ hZc
  let A : Set X := {x : {z : R.ZeroSet // 0 ≤ z.1.2} | x.1.1.2 = 0}
  have htc : Continuous fun x : {z : R.ZeroSet // 0 ≤ z.1.2} => x.1.1.2 :=
    continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)
  have hyc : Continuous fun x : {z : R.ZeroSet // 0 ≤ z.1.2} => x.1.1.1 :=
    continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)
  have hA : IsClosed A := isClosed_eq htc continuous_const
  have hpoint (y : Fin N → ℝ) (hy : y ∈ S.domain) (h0 : S.value y = 0) (t : ℝ) (ht : t ≤ 1 / 5) :
      (y, t) ∈ R.domain ∧ R.value (y, t) = 0 := by
    have hU' := (hzeroS y hy t (ht.trans (by norm_num))).1
    exact ⟨hR.symm ▸ hU', (hRlow _ hU' ht).trans h0⟩
  have hbottom (x : {z : R.ZeroSet // 0 ≤ z.1.2}) (ht : x.1.1.2 ≤ 1 / 5) :
      x.1.1.1 ∈ S.domain ∧ S.value x.1.1.1 = 0 := by
    have hp := hRU x.1
    exact ⟨(hlow _ hp (ht.trans (by norm_num))).1, (hRlow _ hp ht).symm.trans x.1.2.2⟩
  let lift (z : S.ZeroSet) (t : ℝ) (ht₀ : 0 ≤ t) (ht : t ≤ 1 / 5) :
      {z : R.ZeroSet // 0 ≤ z.1.2} :=
    ⟨⟨(z.1, t), hpoint z.1 z.2.1 z.2.2 t ht⟩, ht₀⟩
  let bottom (z : S.ZeroSet) : A := ⟨lift z 0 le_rfl (by norm_num), rfl⟩
  have hbc : Continuous bottom :=
    (((continuous_subtype_val.prodMk continuous_const).subtype_mk _).subtype_mk _).subtype_mk _
  have hbb : Bijective bottom := by
    refine ⟨fun a b hab => ?_, fun a => ?_⟩
    · exact Subtype.ext (congrArg (fun x : A => x.1.1.1.1) hab)
    · have ha : a.1.1.1.2 = 0 := a.2
      have h := hbottom a.1 (by rw [ha]; norm_num)
      refine ⟨⟨a.1.1.1.1, h⟩, ?_⟩
      refine Subtype.ext (Subtype.ext (Subtype.ext ?_))
      exact Prod.ext rfl ha.symm
  have : T2Space A := inferInstanceAs (T2Space {x : {z : R.ZeroSet // 0 ≤ z.1.2} // x.1.1.2 = 0})
  let e : S.ZeroSet ≃ₜ A :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective bottom hbb) hbc
  have hsix (s : I) : (s : ℝ) / 6 ≤ 1 / 5 := by linarith [s.2.2]
  have hsix₀ (s : I) : 0 ≤ (s : ℝ) / 6 := div_nonneg s.2.1 (by norm_num)
  have hay (a : A) : a.1.1.1.1 ∈ S.domain ∧ S.value a.1.1.1.1 = 0 :=
    hbottom a.1 (by rw [show a.1.1.1.2 = 0 from a.2]; norm_num)
  let carrier : Set X := {x : {z : R.ZeroSet // 0 ≤ z.1.2} | x.1.1.2 ≤ 1 / 6}
  let up (p : A × I) : carrier :=
    ⟨lift ⟨p.1.1.1.1.1, hay p.1⟩ ((p.2 : ℝ) / 6) (hsix₀ p.2) (hsix p.2), by
      change (p.2 : ℝ) / 6 ≤ 1 / 6
      linarith [p.2.2.2]⟩
  have hcar (x : carrier) : x.1.1.1.2 ≤ 1 / 5 := le_trans x.2 (by norm_num)
  let down (x : carrier) : A × I :=
    (bottom ⟨x.1.1.1.1, hbottom x.1 (hcar x)⟩,
      ⟨6 * x.1.1.1.2, mul_nonneg (by norm_num) x.1.2, by
        have h : x.1.1.1.2 ≤ 1 / 6 := x.2
        linarith⟩)
  have hupc : Continuous up := by
    refine Continuous.subtype_mk (Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _) _
    refine Continuous.prodMk ?_ ?_
    · exact hyc.comp (continuous_subtype_val.comp continuous_fst)
    · exact (continuous_subtype_val.comp continuous_snd).div_const 6
  have hdownc : Continuous down := by
    refine Continuous.prodMk ?_ ?_
    · exact hbc.comp ((hyc.comp continuous_subtype_val).subtype_mk _)
    · exact (continuous_const.mul (htc.comp continuous_subtype_val)).subtype_mk _
  have hdu : LeftInverse down up := by
    intro p
    refine Prod.ext ?_ (Subtype.ext ?_)
    · refine Subtype.ext (Subtype.ext (Subtype.ext (Prod.ext rfl ?_)))
      exact (show p.1.1.1.1.2 = 0 from p.1.2).symm
    · change 6 * ((p.2 : ℝ) / 6) = p.2
      ring
  have hud : RightInverse down up := by
    intro x
    refine Subtype.ext (Subtype.ext (Subtype.ext (Prod.ext rfl ?_)))
    change 6 * x.1.1.1.2 / 6 = x.1.1.1.2
    ring
  let chart : (A × I) ≃ₜ carrier :=
    { toFun := up
      invFun := down
      left_inv := hdu
      right_inv := hud
      continuous_toFun := hupc
      continuous_invFun := hdownc }
  let hcollar : ManifoldCollar X A :=
    { carrier := carrier
      closed_carrier := isClosed_le htc continuous_const
      chart := chart
      zero_apply := fun a => by
        refine Subtype.ext (Subtype.ext (Prod.ext rfl ?_))
        change (0 : ℝ) / 6 = a.1.1.1.2
        rw [zero_div]
        exact (show a.1.1.1.2 = 0 from a.2).symm
      open_initial := by
        have h : (Subtype.val ∘ chart) '' {p : A × I | (p.2 : ℝ) < 1} =
            {x : {z : R.ZeroSet // 0 ≤ z.1.2} | x.1.1.2 < 1 / 6} := by
          ext x
          constructor
          · rintro ⟨p, hp, rfl⟩
            change (p.2 : ℝ) / 6 < 1 / 6
            linarith [show (p.2 : ℝ) < 1 from hp]
          · intro hx
            have hx' : x.1.1.2 < 1 / 6 := hx
            refine ⟨down ⟨x, hx'.le⟩, ?_, congrArg Subtype.val (hud ⟨x, hx'.le⟩)⟩
            change 6 * x.1.1.2 < 1
            linarith
        rw [h]
        exact isOpen_lt htc continuous_const }
  let R' : RegularSection E (EuclideanSpace ℝ (Fin q)) (n + 1) k :=
    { domain := R.domain ∩ Prod.snd ⁻¹' Ioi 0
      isOpen_domain := R.isOpen_domain.inter (isOpen_Ioi.preimage continuous_snd)
      projection := R.projection
      vector := R.vector
      contDiffOn_projection := R.contDiffOn_projection.mono inter_subset_left
      contDiffOn_vector := R.contDiffOn_vector.mono inter_subset_left
      projection_idem := fun p hp => R.projection_idem p hp.1
      finrank_range := fun p hp => R.finrank_range p hp.1
      finrank_domain := R.finrank_domain
      regular := fun p hp => R.regular p hp.1 }
  have hpos (x : (Aᶜ : Set X)) : 0 < x.1.1.1.2 :=
    lt_of_le_of_ne x.1.2 (Ne.symm x.2)
  let ψ : (Aᶜ : Set X) ≃ₜ R'.ZeroSet :=
    { toFun := fun x => ⟨x.1.1.1, ⟨x.1.1.2.1, hpos x⟩, x.1.1.2.2⟩
      invFun := fun p => ⟨⟨⟨p.1, p.2.1.1, p.2.2⟩, le_of_lt (α := ℝ) p.2.1.2⟩,
        (ne_of_gt (α := ℝ) p.2.1.2 :)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun :=
        (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _
      continuous_invFun :=
        ((continuous_subtype_val.subtype_mk _).subtype_mk _).subtype_mk _ }
  let : ChartedSpace (Fin (n + 1) → ℝ) (Aᶜ : Set X) := chartedSpaceOfHomeomorph ψ
  have hsmooth : IsManifold 𝓘(ℝ, Fin (n + 1) → ℝ) ∞ (Aᶜ : Set X) :=
    isManifold_chartedSpaceOfHomeomorph _ ψ
  let β : M.space ≃ₜ A := φ.toHomeomorph.trans e
  let b : M.space ≅ TopCat.of A := TopCat.isoOfHomeo β
  have hsc : PontryaginDef.IsSmoothCollar (W := X) (A := A) hcollar M b := by
    intro _ c hc
    let val : (Aᶜ : Set X) → E := fun p => (ψ p).1
    have hval : ContMDiff 𝓘(ℝ, Fin (n + 1) → ℝ) 𝓘(ℝ, E) ∞ val :=
      R'.contMDiff_val.comp (contMDiff_chartedSpaceOfHomeomorph _ ψ)
    have htime : ContMDiff 𝓘(ℝ, Fin (n + 1) → ℝ) 𝓘(ℝ, ℝ) ∞ fun p => (val p).2 :=
      (ContinuousLinearMap.snd ℝ (Fin N → ℝ) ℝ).contMDiff.comp hval
    have hcM : ContMDiffOn 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, Fin n → ℝ) ∞ c c.source :=
      contMDiffOn_of_mem_maximalAtlas hc
    have hcMs : ContMDiffOn 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, Fin n → ℝ) ∞ c.symm c.target :=
      contMDiffOn_symm_of_mem_maximalAtlas hc
    have hcp (x : M.space) (τ : Set.Ioo (0 : ℝ) 1) :
        val (PontryaginDef.collarPoint (W := X) (A := A) hcollar M b (x, τ)) =
          ((φ x).1, (τ : ℝ) / 6) := rfl
    have hsrc (p) (hp : p ∈ (PontryaginDef.collarChart (W := X) (A := A) hcollar M b c).source) :
        ∃ x τ, PontryaginDef.collarPoint (W := X) (A := A) hcollar M b (x, τ) = p ∧ x ∈ c.source :=
      exists_collarPoint_of_mem_source hcollar M b c hp
    have htgt (w) (hw : w ∈ (PontryaginDef.collarChart (W := X) (A := A) hcollar M b c).target) :
        Fin.init w ∈ c.target ∧ w (Fin.last n) ∈ Set.Ioo (0 : ℝ) 1 := by
      obtain ⟨x, τ, hq, hx⟩ :=
        hsrc _ ((PontryaginDef.collarChart (W := X) (A := A) hcollar M b c).map_target hw)
      have h₁ := (PontryaginDef.collarChart (W := X) (A := A) hcollar M b c).right_inv hw
      rw [← hq, PontryaginDef.collarChart_point] at h₁
      rw [← h₁, Fin.init_snoc, Fin.snoc_last]
      exact ⟨c.map_source hx, τ.2⟩
    refine (IsManifold.mem_maximalAtlas_iff_contMDiffOn _).mpr ⟨?_, ?_⟩
    · intro p hp
      refine ContMDiffAt.contMDiffWithinAt ?_
      obtain ⟨x, τ, hq, hx⟩ := hsrc p hp
      let g : (Aᶜ : Set X) → M.space := fun p' =>
        if h : (val p').2 ≤ 1 / 5 then
          φ.symm ⟨(val p').1, hbottom ((ψ.symm (ψ p')).1) h⟩
        else x
      have hg (p') (h : (val p').2 ≤ 1 / 5) : (φ (g p')).1 = (val p').1 := by
        rw [show g p' = φ.symm ⟨(val p').1, hbottom ((ψ.symm (ψ p')).1) h⟩ from dite_eq_left h,
          φ.apply_symm_apply]
      have hτ : (val p).2 = (τ : ℝ) / 6 := by rw [← hq, hcp]
      have h15 : (val p).2 < 1 / 5 := by
        rw [hτ]
        linarith [τ.2.2]
      have hnear : ∀ᶠ p' in 𝓝 p, (val p').2 < 1 / 5 :=
        htime.continuous.continuousAt.eventually (isOpen_Iio.mem_nhds h15)
      have hgx : g p = x := by
        refine φ.injective (Subtype.ext ?_)
        change (φ (g p)).1 = (φ x).1
        rw [hg p h15.le, ← hq, hcp]
      have hgs : ContMDiffAt 𝓘(ℝ, Fin (n + 1) → ℝ) 𝓘(ℝ, Fin n → ℝ) ∞ g p := by
        have hφg : ContMDiffAt 𝓘(ℝ, Fin (n + 1) → ℝ) 𝓘(ℝ, Fin n → ℝ) ∞ (fun p' => φ (g p')) p := by
          refine S.contMDiffAt_of_val ?_
          refine (((ContinuousLinearMap.fst ℝ (Fin N → ℝ) ℝ).contMDiff.comp
            hval).contMDiffAt).congr_of_eventuallyEq ?_
          filter_upwards [hnear] with p' hp'
          exact hg p' hp'.le
        exact (φ.symm.contMDiff.contMDiffAt.comp p hφg).congr_of_eventuallyEq
          (Eventually.of_forall fun p' => (φ.symm_apply_apply (g p')).symm)
      have h₁ : ContMDiffAt 𝓘(ℝ, Fin (n + 1) → ℝ) 𝓘(ℝ, Fin n → ℝ) ∞ (fun p' => c (g p')) p :=
        (hcM.contMDiffAt (c.open_source.mem_nhds (hgx ▸ hx))).comp p hgs
      have h₂ : ContMDiffAt 𝓘(ℝ, Fin (n + 1) → ℝ) 𝓘(ℝ, (Fin n → ℝ) × ℝ) ∞
          (fun p' => (c (g p'), 6 * (val p').2)) p :=
        h₁.prodMk_space ((contDiff_const.mul contDiff_id).contMDiff.contMDiffAt.comp p
          htime.contMDiffAt)
      have h₃ := (PontryaginDef.snocCoordinates n).toContinuousLinearMap.contMDiff.contMDiffAt.comp
        p h₂
      refine h₃.congr_of_eventuallyEq ?_
      filter_upwards [(PontryaginDef.collarChart (W := X) (A := A) hcollar M b c).open_source.mem_nhds
        hp] with p' hp'
      obtain ⟨x', τ', hq', hx'⟩ := hsrc p' hp'
      have hτ' : (val p').2 = (τ' : ℝ) / 6 := by rw [← hq', hcp]
      have h15' : (val p').2 ≤ 1 / 5 := by
        rw [hτ']
        linarith [τ'.2.2]
      have hgx' : g p' = x' := by
        refine φ.injective (Subtype.ext ?_)
        change (φ (g p')).1 = (φ x').1
        rw [hg p' h15', ← hq', hcp]
      change PontryaginDef.collarChart (W := X) (A := A) hcollar M b c p' =
        Fin.snoc (α := fun _ => ℝ) (c (g p')) (6 * (val p').2)
      rw [hgx', hτ', mul_div_cancel₀ (τ' : ℝ) (by norm_num : (6 : ℝ) ≠ 0), ← hq',
        PontryaginDef.collarChart_point]
    · intro w hw
      refine ContMDiffAt.contMDiffWithinAt ?_
      have hψs : ContMDiffAt 𝓘(ℝ, Fin (n + 1) → ℝ) 𝓘(ℝ, Fin (n + 1) → ℝ) ∞
          (fun w' => ψ ((PontryaginDef.collarChart (W := X) (A := A) hcollar M b c).symm w')) w := by
        refine R'.contMDiffAt_of_val ?_
        have hinit : ContDiff ℝ ∞ fun w' : Fin (n + 1) → ℝ => Fin.init (α := fun _ => ℝ) w' :=
          contDiff_pi.mpr fun i => by
            change ContDiff ℝ ∞ fun w' : Fin (n + 1) → ℝ => w' i.castSucc
            exact contDiff_apply ℝ (fun _ : Fin (n + 1) => ℝ) i.castSucc
        have h₁ : ContMDiffAt 𝓘(ℝ, Fin (n + 1) → ℝ) 𝓘(ℝ, Fin n → ℝ) ∞
            (fun w' => c.symm (Fin.init (α := fun _ => ℝ) w')) w :=
          (hcMs.contMDiffAt (c.open_target.mem_nhds (htgt w hw).1)).comp w
            hinit.contMDiff.contMDiffAt
        have h₂ : ContMDiffAt 𝓘(ℝ, Fin (n + 1) → ℝ) 𝓘(ℝ, Fin N → ℝ) ∞
            (fun w' => (φ (c.symm (Fin.init (α := fun _ => ℝ) w'))).1) w :=
          (S.contMDiff_val.comp φ.contMDiff).contMDiffAt.comp w h₁
        have h₃ := h₂.prodMk_space
          ((contDiff_apply ℝ (fun _ : Fin (n + 1) => ℝ) (Fin.last n)).div_const 6).contMDiff.contMDiffAt
        refine h₃.congr_of_eventuallyEq ?_
        filter_upwards [(PontryaginDef.collarChart (W := X) (A := A) hcollar M b c).open_target.mem_nhds
          hw] with w' hw'
        have h₄ := htgt w' hw'
        have h₅ : (PontryaginDef.collarChart (W := X) (A := A) hcollar M b c).symm w' =
            PontryaginDef.collarPoint (W := X) (A := A) hcollar M b
              (c.symm (Fin.init (α := fun _ => ℝ) w'), ⟨w' (Fin.last n), h₄.2⟩) := by
          conv_lhs => rw [← Fin.snoc_init_self w']
          exact PontryaginDef.collarChart_symm_snoc (W := X) (A := A) hcollar M b c _ h₄.1
            ⟨_, h₄.2⟩
        change val _ = _
        rw [h₅, hcp]
      exact ((contMDiff_chartedSpaceOfHomeomorph_symm _ ψ).contMDiffAt.comp w hψs).congr_of_eventuallyEq
        (Eventually.of_forall fun w' => (ψ.symm_apply_apply _).symm)
  have hFc : Continuous fun x : {z : R.ZeroSet // 0 ≤ z.1.2} => ThomSpace.label (G x.1.1) := by
    refine ThomSpace.continuousOn_label.comp_continuous ?_ fun x => hm (hRU x.1)
    exact hGU.comp_continuous (continuous_subtype_val.comp continuous_subtype_val) fun x => hRU x.1
  let B : SmoothBounding M f := {
    total := X
    hausdorff := inferInstanceAs (T2Space {z : R.ZeroSet // 0 ≤ z.1.2})
    compact := hXc
    secondCountable := inferInstanceAs (SecondCountableTopology {z : R.ZeroSet // 0 ≤ z.1.2})
    boundary := A
    charts := chartedSpaceOfHomeomorph ψ
    smooth := hsmooth
    collar := hcollar
    boundaryIso := b
    smoothCollar := hsc
    map := TopCat.ofHom ⟨_, hFc⟩
    map_boundary := by
      refine ConcreteCategory.hom_ext _ _ fun x => ?_
      change ThomSpace.label (G ((φ x).1, 0)) = f x
      have hxc : (φ x).1 ∈ closedCoordinates N := openCoordinates_subset (hS (φ x).2.1)
      rw [hGlow ((φ x).1, 0) hxc (by norm_num)]
      exact hlab x ⟨(φ x).1, hxc⟩ rfl }
  obtain ⟨L, ε, hε, hcollardet⟩ := exists_collar_det hN
  have hUR (z : R'.ZeroSet) : z.1 ∈ U := hR ▸ z.2.1.1
  have hGR : Continuous fun z : R'.ZeroSet => G z.1 :=
    hGU.comp_continuous continuous_subtype_val hUR
  let γ : C(R'.ZeroSet, OrientedPlane q k) :=
    ⟨fun z => ThomSpace.plane ⟨G z.1, hm (hUR z)⟩,
      ThomSpace.continuous_plane.comp (hGR.subtype_mk _)⟩
  have hγ (z : R'.ZeroSet) : ‖R'.projection z.1 - (γ z).projection‖ < 1 := by
    change ‖R.projection z.1 - (ThomSpace.plane ⟨G z.1, hm (hUR z)⟩).projection‖ < 1
    rw [ThomSpace.projection_plane]
    exact hRc z.1 (hUR z)
  have hcollarpos (e₀ : OpenPartialHomeomorph R'.ZeroSet (Fin (n + 1) → ℝ))
      (he₀ : R'.IsOrientedChart L γ ε e₀) (a : M.space) (τ : Set.Ioo (0 : ℝ) 1) :
      have : Nonempty M.space := ⟨a⟩
      ψ (PontryaginDef.collarPoint (W := X) (A := A) hcollar M b (a, τ)) ∈ e₀.source →
        0 < s a * (fderiv ℝ (PontryaginDef.collarChart (W := X) (A := A) hcollar M b (c a) ∘
            (ψ.toOpenPartialHomeomorph.trans e₀).symm)
          (e₀ (ψ (PontryaginDef.collarPoint (W := X) (A := A) hcollar M b (a, τ))))).det := by
    intro _ hz
    have : Nonempty M.space := ⟨a⟩
    have hpc : PontryaginDef.collarPoint (W := X) (A := A) hcollar M b (a, τ) ∈
        (PontryaginDef.collarChart (W := X) (A := A) hcollar M b (c a)).source :=
      PontryaginDef.collarPoint_mem_collarChart (W := X) (A := A) hcollar M b (c a) a (hcs a) τ
    have he : ψ.toOpenPartialHomeomorph.trans e₀ ∈
        IsManifold.maximalAtlas 𝓘(ℝ, Fin (n + 1) → ℝ) ∞ (Aᶜ : Set X) := by
      refine (IsManifold.mem_maximalAtlas_iff_contMDiffOn _).mpr ⟨?_, ?_⟩
      · exact (contMDiffOn_of_mem_maximalAtlas he₀.1).comp
          (contMDiff_chartedSpaceOfHomeomorph _ ψ).contMDiffOn fun w hw => hw.2
      · exact (contMDiff_chartedSpaceOfHomeomorph_symm _ ψ).comp_contMDiffOn
          ((contMDiffOn_symm_of_mem_maximalAtlas he₀.1).mono fun w hw => hw.1)
    have hpsrc : PontryaginDef.collarPoint (W := X) (A := A) hcollar M b (a, τ) ∈
        (ψ.toOpenPartialHomeomorph.trans e₀).source := ⟨mem_univ _, hz⟩
    have hu₀ := (ψ.toOpenPartialHomeomorph.trans e₀).map_source hpsrc
    have hinv := (ψ.toOpenPartialHomeomorph.trans e₀).left_inv hpsrc
    have hT : ContDiffAt ℝ ∞ (PontryaginDef.collarChart (W := X) (A := A) hcollar M b (c a) ∘
        (ψ.toOpenPartialHomeomorph.trans e₀).symm)
        (e₀ (ψ (PontryaginDef.collarPoint (W := X) (A := A) hcollar M b (a, τ)))) :=
      contMDiffAt_iff_contDiffAt.mp
        (((contMDiffOn_of_mem_maximalAtlas (hsc (c a) (hc a))).contMDiffAt
          ((PontryaginDef.collarChart (W := X) (A := A) hcollar M b (c a)).open_source.mem_nhds
            (hinv.symm ▸ hpc))).comp _
            ((contMDiffOn_symm_of_mem_maximalAtlas he).contMDiffAt
              ((ψ.toOpenPartialHomeomorph.trans e₀).open_target.mem_nhds hu₀)))
    have hyc' : (φ a).1 ∈ closedCoordinates N := openCoordinates_subset (hS (φ a).2.1)
    let y : closedCoordinates N := ⟨(φ a).1, hyc'⟩
    have hh := (hin y (φ a).2.1).1
    obtain ⟨F, hF⟩ := Quotient.exists_rep (ThomSpace.plane ⟨h (coordinatePoint y), hh⟩)
    have hX := hsign a y rfl hh F hF.symm
    set D := fderiv ℝ (fun u => (φ ((c a).symm u)).1) (c a a) with hD
    set Mc := frameCoordinates F.1 (fderiv ℝ S.value (φ a).1) with hMc
    let V : (Fin (n + 1) → ℝ) → E := fun w =>
      ((φ ((c a).symm (Fin.init (α := fun _ => ℝ) w))).1, w (Fin.last n) / 6)
    let ι : (Fin (n + 1) → ℝ) →L[ℝ] (Fin n → ℝ) :=
      ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj i.castSucc
    let DV : (Fin (n + 1) → ℝ) →L[ℝ] E :=
      (D.comp ι).prod ((6 : ℝ)⁻¹ • ContinuousLinearMap.proj (Fin.last n))
    have hDV (w : Fin (n + 1) → ℝ) : DV w = (D (Fin.init w), w (Fin.last n) / 6) :=
      Prod.ext rfl (inv_mul_eq_div _ _)
    have hcc₀ : PontryaginDef.collarChart (W := X) (A := A) hcollar M b (c a)
        ((ψ.toOpenPartialHomeomorph.trans e₀).symm
          (e₀ (ψ (PontryaginDef.collarPoint (W := X) (A := A) hcollar M b (a, τ))))) =
        Fin.snoc (α := fun _ => ℝ) (c a a) τ.1 :=
      (congrArg _ hinv).trans
        (PontryaginDef.collarChart_point (W := X) (A := A) hcollar M b (c a) a τ)
    have hV : HasFDerivAt V DV (Fin.snoc (α := fun _ => ℝ) (c a a) τ.1) := by
      have h₁ : ContDiffAt ℝ ∞ (fun u => (φ ((c a).symm u)).1) (c a a) :=
        contMDiffAt_iff_contDiffAt.mp
          ((S.contMDiff_val.comp φ.contMDiff).contMDiffAt.comp _
            ((contMDiffOn_symm_of_mem_maximalAtlas (hc a)).contMDiffAt
              ((c a).open_target.mem_nhds ((c a).map_source (hcs a)))))
      have h₂ := (h₁.differentiableAt (by simp)).hasFDerivAt
      have h₃ : ι (Fin.snoc (α := fun _ => ℝ) (c a a) τ.1) = c a a :=
        Fin.init_snoc (α := fun _ => ℝ) _ _
      rw [← h₃] at h₂
      have h₄ := h₂.comp (Fin.snoc (α := fun _ => ℝ) (c a a) τ.1) ι.hasFDerivAt
      rw [h₃] at h₄
      refine h₄.prodMk ?_
      refine ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) => ℝ)
        (Fin.last n)).hasFDerivAt.const_smul (6 : ℝ)⁻¹).congr_of_eventuallyEq
          (Eventually.of_forall fun w => ?_)
      exact (inv_mul_eq_div _ _).symm
    have heq : V ∘ (PontryaginDef.collarChart (W := X) (A := A) hcollar M b (c a) ∘
          (ψ.toOpenPartialHomeomorph.trans e₀).symm)
        =ᶠ[𝓝 (e₀ (ψ (PontryaginDef.collarPoint (W := X) (A := A) hcollar M b (a, τ))))]
        Subtype.val ∘ e₀.symm := by
      have hcont := (ψ.toOpenPartialHomeomorph.trans e₀).continuousAt_symm hu₀
      filter_upwards [hcont.preimage_mem_nhds
        ((PontryaginDef.collarChart (W := X) (A := A) hcollar M b (c a)).open_source.mem_nhds
          (hinv.symm ▸ hpc))] with u hu
      obtain ⟨x', τ', hq, hx'⟩ := exists_collarPoint_of_mem_source hcollar M b (c a) hu
      have h₁ : (ψ ((ψ.toOpenPartialHomeomorph.trans e₀).symm u)).1 = (e₀.symm u).1 :=
        congrArg Subtype.val (ψ.apply_symm_apply _)
      change V (PontryaginDef.collarChart (W := X) (A := A) hcollar M b (c a)
        ((ψ.toOpenPartialHomeomorph.trans e₀).symm u)) = (e₀.symm u).1
      rw [← h₁, ← hq, PontryaginDef.collarChart_point]
      change ((φ ((c a).symm (Fin.init (α := fun _ => ℝ)
        (Fin.snoc (α := fun _ => ℝ) (c a x') τ'.1)))).1,
        Fin.snoc (α := fun _ => ℝ) (c a x') τ'.1 (Fin.last n) / 6) = ((φ x').1, (τ' : ℝ) / 6)
      rw [Fin.init_snoc, Fin.snoc_last, (c a).left_inv hx']
    set DT := fderiv ℝ (PontryaginDef.collarChart (W := X) (A := A) hcollar M b (c a) ∘
        (ψ.toOpenPartialHomeomorph.trans e₀).symm)
      (e₀ (ψ (PontryaginDef.collarPoint (W := X) (A := A) hcollar M b (a, τ)))) with hDT
    have hV' : HasFDerivAt V DV ((PontryaginDef.collarChart (W := X) (A := A) hcollar M b (c a) ∘
        (ψ.toOpenPartialHomeomorph.trans e₀).symm)
          (e₀ (ψ (PontryaginDef.collarPoint (W := X) (A := A) hcollar M b (a, τ))))) := by
      rw [Function.comp_apply, hcc₀]
      exact hV
    have hchain := (hV'.comp _ (hT.differentiableAt (by simp)).hasFDerivAt).congr_of_eventuallyEq
      heq.symm
    set z := ψ (PontryaginDef.collarPoint (W := X) (A := A) hcollar M b (a, τ)) with hzdef
    have htangent : R'.chartTangent L e₀ z = (L.symm.toContinuousLinearMap.comp DV).comp DT := by
      unfold RegularSection.chartTangent
      rw [hchain.fderiv]
      rfl
    have hz₁ : z.1 = ((φ a).1, (τ : ℝ) / 6) := rfl
    have hzU : z.1 ∈ U := hUR z
    have h15 : z.1.2 < 1 / 5 := by
      rw [hz₁]
      change (τ : ℝ) / 6 < 1 / 5
      linarith [τ.2.2]
    have hframe : R'.frameDerivative L z F.1 =
        (Mc.comp (ContinuousLinearMap.fst ℝ (Fin N → ℝ) ℝ)).comp L.toContinuousLinearMap := by
      have hev : R.value =ᶠ[𝓝 z.1] S.value ∘ Prod.fst := by
        filter_upwards [hU.mem_nhds hzU,
          (isOpen_Iio.preimage continuous_snd).mem_nhds (show z.1 ∈ Prod.snd ⁻¹' Iio (1 / 5)
            from h15)] with w hw hw5
        exact hRlow w hw (le_of_lt hw5)
      have hd₁ : HasFDerivAt (S.value ∘ Prod.fst)
          ((fderiv ℝ S.value (φ a).1).comp (ContinuousLinearMap.fst ℝ (Fin N → ℝ) ℝ)) z.1 :=
        (S.differentiableAt_value (φ a).2.1).hasFDerivAt.comp z.1 hasFDerivAt_fst
      change frameCoordinates F.1 ((fderiv ℝ R.value z.1).comp L.toContinuousLinearMap) = _
      rw [hev.fderiv_eq, hd₁.fderiv]
      rfl
    have hγz : γ z = Quotient.mk _ F := by
      rw [hF]
      change ThomSpace.plane ⟨G z.1, hm (hUR z)⟩ = _
      refine congrArg ThomSpace.plane (Subtype.ext ?_)
      change G z.1 = h (coordinatePoint y)
      refine hGlow z.1 hyc' ?_
      linarith
    have h₁ := he₀.2 z hz F hγz
    have hb : (R'.orientationBlock L e₀ z F.1).det =
        ε * (normalMatrix hN D (LinearMap.toMatrix' Mc.toLinearMap).transpose).det / 6 * DT.det := by
      have h := det_normalMatrix_comp rfl (L.symm.toContinuousLinearMap.comp DV) DT
        (LinearMap.toMatrix' ((Mc.comp (ContinuousLinearMap.fst ℝ (Fin N → ℝ) ℝ)).comp
          L.toContinuousLinearMap).toLinearMap).transpose
      rw [hcollardet D Mc DV hDV, ← htangent, ← hframe] at h
      exact h
    set x := (normalMatrix hN D (LinearMap.toMatrix' Mc.toLinearMap).transpose).det with hx
    have h₃ : 0 < ε ^ 2 / 6 * (x * DT.det) := by
      rw [hb] at h₁
      linear_combination h₁
    have h₄ : 0 < x * DT.det :=
      pos_of_mul_pos_right h₃ (div_nonneg (sq_nonneg ε) (by norm_num))
    have hsa : s a ≠ 0 := left_ne_zero_of_mul hX.ne'
    have h₅ : 0 < (s a * x) * (s a * DT.det) := by
      rw [show (s a * x) * (s a * DT.det) = s a ^ 2 * (x * DT.det) by ring]
      exact mul_pos (sq_pos_of_ne_zero hsa) h₄
    exact pos_of_mul_pos_right h₅ hX.le
  obtain ⟨cs₀, hpos, hgood⟩ :=
    R'.exists_positive_chartedSpace L n.succ_pos γ hγ ε hε
  let cs : ChartedSpace (Fin (n + 1) → ℝ) (Aᶜ : Set X) :=
    @chartedSpaceOfHomeomorph (Fin (n + 1) → ℝ) (Aᶜ : Set X) R'.ZeroSet _ _ _ cs₀ ψ
  refine ⟨B, cs, ?_, ?_⟩
  · rintro e ⟨e₀, he₀, rfl⟩ e' ⟨e₀', he₀', rfl⟩ u hu
    have hfun : ⇑((ψ.toOpenPartialHomeomorph.trans e₀).symm.trans
        (ψ.toOpenPartialHomeomorph.trans e₀')) = ⇑(e₀.symm.trans e₀') := by
      funext w
      change e₀' (ψ (ψ.symm (e₀.symm w))) = e₀' (e₀.symm w)
      rw [ψ.apply_symm_apply]
    change 0 < (fderiv ℝ ⇑((ψ.toOpenPartialHomeomorph.trans e₀).symm.trans
      (ψ.toOpenPartialHomeomorph.trans e₀')) u).det
    rw [hfun]
    refine hpos e₀ he₀ e₀' he₀' u ?_
    have hsrc' : ((ψ.toOpenPartialHomeomorph.trans e₀).symm.trans
        (ψ.toOpenPartialHomeomorph.trans e₀')).source = (e₀.symm.trans e₀').source := by
      ext w
      simp
    exact hsrc' ▸ hu
  · rintro a τ e ⟨e₀, he₀, rfl⟩ _ hp
    exact hcollarpos e₀ (hgood e₀ he₀) a τ hp.2
theorem exists_smoothBounding_of_collapse {n : ℕ} (M : ClosedOrientedManifold.{0} n)
    (hM : PontryaginDef.IsSmoothAtlas M) [Nonempty M.space] {Y : TopCat.{0}} [Nonempty Y]
    (f : M.space ⟶ Y) :
    ∃ (N k : ℕ) (_ : N = n + k) (c : M.space → OpenPartialHomeomorph M.space (Fin n → ℝ))
      (s : M.space → ℤ) (h : C(Simplex N, ThomSpace N k Y)),
      (∀ x, x ∈ (c x).source) ∧
      (∀ x, c x ∈ IsManifold.maximalAtlas 𝓘(ℝ, Fin n → ℝ) ∞ M.space) ∧
      (∀ x z (hz : z ∈ (c x).source), chartSign M (c x) z hz = s x) ∧
      (∀ u ∈ SimplexBoundary.boundary N, h u = ThomSpace.base) ∧
      ∀ H : C(I × Simplex N, ThomSpace N k Y), (∀ u, H (0, u) = h u) →
        (∀ u, H (1, u) = ThomSpace.base) →
        (∀ t, ∀ u ∈ SimplexBoundary.boundary N, H (t, u) = ThomSpace.base) →
        ∃ (B : SmoothBounding M f) (cs : ChartedSpace (Fin (n + 1) → ℝ) (↥(B.boundaryᶜ))),
          (∀ e ∈ cs.atlas, ∀ e' ∈ cs.atlas, ∀ u ∈ (e.symm.trans e').source,
            0 < (fderiv ℝ (e.symm.trans e') u).det) ∧
          ∀ (a : M.space) (τ : Ioo (0 : ℝ) 1), ∀ e ∈ cs.atlas,
            PontryaginDef.collarPoint B.collar M B.boundaryIso (a, τ) ∈ e.source →
              0 < (s a : ℝ) * (fderiv ℝ
                (PontryaginDef.collarChart B.collar M B.boundaryIso (c a) ∘ e.symm)
                (e (PontryaginDef.collarPoint B.collar M B.boundaryIso (a, τ)))).det := by
  have := M.hausdorff
  have := M.compact
  have : IsManifold 𝓘(ℝ, Fin n → ℝ) ∞ M.space := hM
  obtain ⟨c, s, hcs, hc, hs, hsign, hcoh⟩ := exists_orientationSigns M hM
  obtain ⟨N, hN₀, ⟨T⟩⟩ := exists_tubularEmbedding M.space (n := n) (n + 1)
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (le_trans (Nat.le_succ n) hN₀)
  have hk0 : 0 < k := by omega
  obtain ⟨γ, hγ, hγc⟩ := T.exists_normalOrientation hk hk0 c s hcs hc hs hcoh
  obtain ⟨h, S, ε, φ, hε, hbd, hdom, -, hSP, hSv, hφ, hin, hout, hlab, hpt⟩ :=
    T.exists_collapse hk γ hγ f.hom
  refine ⟨N, k, hk, c, s, h, hcs, hc, hsign, hbd, fun H H₀ H₁ Hb => ?_⟩
  refine exists_nullBordism hk M hM f S (fun y hy => (hdom hy).1) φ h
    (fun y hy => ?_) hout (fun x y hy => hlab x y (hy.trans (hφ x))) c hcs hc
    (fun x => (s x : ℝ)) (fun x y hy hh A hA => ?_) H H₀ H₁ Hb
  · obtain ⟨h₁, h₂, h₃⟩ := hin y hy
    exact ⟨h₁, h₂.trans (hSP _).symm, h₃.trans (hSv _).symm⟩
  · have hyx : y.1 = T.embed x := hy.trans (hφ x)
    have hmem : y.1 ∈ S.domain := by
      rw [hy]
      exact (φ x).2.1
    have hpx : T.proj y.1 = x := by rw [hyx, T.proj_embed]
    have hv : ε⁻¹ • T.section' y.1 = 0 := by rw [hyx, T.section_embed, smul_zero]
    have he : h (coordinatePoint y) = ThomSpace.point (γ x) 0 (f.hom x) := by
      rw [hpt y hmem, hpx, hv]
    have hz : (γ x).projection (0 : EuclideanSpace ℝ (Fin N)) = 0 := map_zero _
    have hA' : γ x = Quotient.mk _ A := by
      refine Eq.trans ?_ hA
      have h0 : ThomSpace.height (ThomSpace.point (γ x) 0 (f.hom x)) < 1 := he ▸ hh
      rw [← ThomSpace.plane_point hz (f.hom x) h0]
      exact congrArg ThomSpace.plane (Subtype.ext he.symm)
    obtain ⟨hAP, hApos⟩ := (hγc x x (hcs x) A).mp hA'
    have hD : fderiv ℝ (fun u => (φ ((c x).symm u)).1) (c x x) = T.chartDerivative (c x) x :=
      congrArg (fun g => fderiv ℝ g (c x x)) (funext fun u => hφ ((c x).symm u))
    have hdv : fderiv ℝ S.value (φ x).1 = ε⁻¹ • ((T.normalProjection (T.embed x)).comp
        (TubularEmbedding.toVector (N := N)).toContinuousLinearMap) := by
      have hU : T.embed x ∈ T.neighbourhood := T.embed_mem_neighbourhood x
      have hev : S.value =ᶠ[𝓝 (T.embed x)] fun w => ε⁻¹ • T.section' w := by
        filter_upwards [T.isOpen_neighbourhood.mem_nhds hU] with w hw
        change S.projection w (S.vector w) = ε⁻¹ • T.section' w
        rw [hSP, hSv, map_smul]
        exact congrArg _ (DFunLike.congr_fun (T.normalProjection_data w).1 _)
      have hsec : DifferentiableAt ℝ T.section' (T.embed x) :=
        (T.contDiffOn_section.contDiffAt (T.isOpen_neighbourhood.mem_nhds hU)).differentiableAt
          (by simp)
      rw [hφ, hev.fderiv_eq]
      refine (hsec.hasFDerivAt.const_smul ε⁻¹).fderiv.trans (congrArg (ε⁻¹ • ·) ?_)
      exact ContinuousLinearMap.ext fun w => T.fderiv_section x w
    have hM' : (LinearMap.toMatrix' (frameCoordinates A.1
        (fderiv ℝ S.value (φ x).1)).toLinearMap).transpose =
        A.1 * (ε⁻¹ • (1 : Matrix (Fin k) (Fin k) ℝ)) := by
      rw [Matrix.mul_smul, Matrix.mul_one, hdv]
      ext i j
      have h₁ : (T.normalProjection (T.embed x)) (TubularEmbedding.toVector (Pi.single i 1)) =
          frameMap A.1 (frameMap A.1.transpose (EuclideanSpace.single i 1)) := by
        rw [← hAP]
        rfl
      change (frameMap A.1.transpose (ε⁻¹ • (T.normalProjection (T.embed x))
        (TubularEmbedding.toVector (Pi.single i 1)))).ofLp j = ε⁻¹ * A.1 i j
      have h₂ : (frameMap A.1.transpose).comp (frameMap A.1) =
          ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin k)) := by
        rw [← frameMap_mul, A.2, frameMap_one]
      have h₃ := DFunLike.congr_fun h₂ (frameMap A.1.transpose (EuclideanSpace.single i 1))
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h₃
      rw [map_smul, h₁, h₃]
      change ε⁻¹ * (A.1.transpose *ᵥ Pi.single i 1) j = ε⁻¹ * A.1 i j
      rw [mulVec_single_one]
      rfl
    have hdet : (ε⁻¹ • (1 : Matrix (Fin k) (Fin k) ℝ)).det = ε⁻¹ ^ k := by
      rw [det_smul, det_one, mul_one, Fintype.card_fin]
    rw [hD, hM', det_normalMatrix_mul, hdet, ← mul_assoc]
    exact mul_pos hApos (pow_pos (inv_pos.mpr hε) k)

end Novikov
