module

public import Novikov.TopologicalBordism.SmoothCollapse

@[expose] public section

noncomputable section

open Set Function Filter Topology OAI.Topology.SingularHomology OAI.Topology.HomotopyGroup
open scoped ContDiff Manifold unitInterval

namespace Novikov

open ThomSpace

theorem exists_transverse_thomMap (n k q : ℕ) (hm : 0 < n + k) {Y : Type} [TopologicalSpace Y]
    [Nonempty Y] (γ : C(Fin (n + k) → ℝ, ThomSpace q k Y))
    (hγ : ∀ y ∉ openCoordinates (n + k), γ y = base) :
    ∃ (Z : Set (Fin (n + k) → ℝ)) (_ : CompactSpace Z) (_ : ChartedSpace (Fin n → ℝ) Z)
      (_ : IsManifold 𝓘(ℝ, Fin n → ℝ) ∞ Z) (γ' : C(Fin (n + k) → ℝ, ThomSpace q k Y))
      (ν : NormalMicrobundle Z k) (w : (Fin (n + k) → ℝ) → EuclideanSpace ℝ (Fin q)),
      Nonempty (γ.HomotopyRel γ' (openCoordinates (n + k))ᶜ) ∧
      (∀ y, height (γ' y) = 0 ↔ y ∈ Z) ∧
      (∀ z : ν.total, ∃ h : height (γ' (ν.bundle.projection z).1) < 1,
        ‖w z‖ < 1 ∧ (plane ⟨_, h⟩).projection (w z) = w z ∧
          γ' z = point (plane ⟨_, h⟩) (w z) (label (γ' (ν.bundle.projection z).1))) ∧
      ∀ x : Z, ∃ e : {z : ν.total // ν.bundle.projection z = x} →
          {f : EuclideanSpace ℝ (Fin q) // projection (γ' x) f = f},
        IsOpenEmbedding e ∧ ∀ z, (e z).1 = w z.1.1 := by
  classical
  obtain ⟨m, hm'⟩ : ∃ m, n + k = m + 1 := ⟨n + k - 1, by omega⟩
  have key : ∀ (M : ℕ) (hM : M = n + k) (γ : C(Fin M → ℝ, ThomSpace q k Y)),
      (∀ y ∉ openCoordinates M, γ y = base) → 0 < M →
      ∃ (g : C(Fin M → ℝ, ThomSpace q k Y)) (r : ℝ), 0 < r ∧ r ≤ 1 ∧
        Nonempty (γ.HomotopyRel g (openCoordinates M)ᶜ) ∧
        (∀ y, height (g y) < r → y ∈ openCoordinates M) ∧
        ContDiffOn ℝ ∞ (fun y => projection (g y)) {y | height (g y) < r} ∧
        ContDiffOn ℝ ∞ (fun y => vector (g y)) {y | height (g y) < r} ∧
        ∀ y, height (g y) < r → projection (g y) (vector (g y)) = 0 →
          ∀ w, projection (g y) w = w →
            ∃ u, fderiv ℝ (fun z => projection (g z) (vector (g z))) y u = w := by
    intro M _ γ hγ hM0
    obtain ⟨m, rfl⟩ : ∃ m, M = m + 1 := ⟨M - 1, by omega⟩
    let τ : C(Simplex (m + 1), ThomSpace q k Y) :=
      ⟨fun x => γ (simplexTail x), γ.continuous.comp continuous_simplexTail⟩
    have hτb (x : Simplex (m + 1)) (hx : x ∈ SimplexBoundary.boundary (m + 1)) : τ x = base := by
      refine hγ _ fun h => ?_
      obtain ⟨i, hi⟩ := hx
      have h' := mem_openCoordinates_iff.mp h i
      rw [barycentric_simplexTail] at h'
      exact h'.ne' hi
    have hface (i : Fin (m + 2)) : IsGoodSimplex (τ.comp (facet i)) := by
      have e (z : Simplex m) : τ (facet i z) = base := hτb _ ⟨i, facet_apply_self i z⟩
      refine ⟨⟨1 / 2, by norm_num, by norm_num, fun _ x z _ _ _ => ?_⟩, 1, one_pos, le_rfl, ?_⟩
      · exact (e x).trans (e z).symm
      · have he : transverseDomain (τ.comp (facet i)) 1 = ∅ := by
          refine eq_empty_of_forall_notMem fun y hy => ?_
          have h1 := hy.2
          have e' : simplexCoordinateMap (τ.comp (facet i)) y = base := by
            rw [simplexCoordinateMap_of_mem _ (openCoordinates_subset hy.1)]
            exact e _
          rw [mem_preimage, e'] at h1
          exact lt_irrefl (1 : ℝ) h1
        rw [he]
        exact ⟨contDiffOn_empty, contDiffOn_empty, fun y hy => hy.elim⟩
    obtain ⟨g, ⟨-, r, hr0, hr1, ht⟩, ⟨G⟩⟩ := exists_isGoodSimplex_rel_boundary τ hface
    have hgb (x : Simplex (m + 1)) (hx : x ∈ SimplexBoundary.boundary (m + 1)) : g x = base := by
      rw [← G.apply_one x]
      exact (G.eq_fst 1 hx).trans (hτb x hx)
    have hclosed : IsClosed (closedCoordinates (m + 1)) := isCompact_closedCoordinates.isClosed
    have hcont {A : Type} [TopologicalSpace A] (F : A × Simplex (m + 1) → ThomSpace q k Y)
        (hF : Continuous F) (hFb : ∀ a, ∀ x ∈ SimplexBoundary.boundary (m + 1), F (a, x) = base) :
        Continuous fun p : A × (Fin (m + 1) → ℝ) =>
          if h : p.2 ∈ closedCoordinates (m + 1) then F (p.1, coordinatePoint ⟨p.2, h⟩)
          else base := by
      let f : A × (Fin (m + 1) → ℝ) → ThomSpace q k Y := fun p =>
        if h : p.2 ∈ closedCoordinates (m + 1) then F (p.1, coordinatePoint ⟨p.2, h⟩) else base
      have h1 : ContinuousOn f (Prod.snd ⁻¹' closedCoordinates (m + 1)) := by
        refine continuousOn_iff_continuous_domRestrict.mpr ?_
        have h2 : Continuous fun p : (Prod.snd ⁻¹' closedCoordinates (m + 1) :
            Set (A × (Fin (m + 1) → ℝ))) => F (p.1.1, coordinatePoint ⟨p.1.2, p.2⟩) :=
          hF.comp ((continuous_fst.comp continuous_subtype_val).prodMk
            (continuous_coordinatePoint.comp
              (Continuous.subtype_mk (continuous_snd.comp continuous_subtype_val) _)))
        exact h2.congr fun p => (show f p.1 = _ from dite_eq_left p.2).symm
      have h2 : ContinuousOn f (closure (Prod.snd ⁻¹' closedCoordinates (m + 1))ᶜ) := by
        refine (continuousOn_const (c := (base : ThomSpace q k Y))).congr fun p hp => ?_
        by_cases hc : p.2 ∈ closedCoordinates (m + 1)
        · have hno : p.2 ∉ openCoordinates (m + 1) := fun ho => by
            have hsub : (Prod.snd ⁻¹' closedCoordinates (m + 1))ᶜ ⊆
                (Prod.snd ⁻¹' openCoordinates (m + 1) : Set (A × (Fin (m + 1) → ℝ)))ᶜ :=
              compl_subset_compl.mpr (preimage_mono openCoordinates_subset)
            exact closure_minimal hsub
              (isOpen_openCoordinates.preimage continuous_snd).isClosed_compl hp ho
          rw [show f p = _ from dite_eq_left hc]
          exact hFb _ _ (coordinatePoint_mem_boundary hno)
        · exact dite_eq_right hc
      have h3 := h1.union_of_isClosed h2 (hclosed.preimage continuous_snd) isClosed_closure
      have e : (Prod.snd ⁻¹' closedCoordinates (m + 1) : Set (A × (Fin (m + 1) → ℝ))) ∪
          closure (Prod.snd ⁻¹' closedCoordinates (m + 1))ᶜ = univ :=
        eq_univ_of_univ_subset ((union_compl_self _).symm.subset.trans
          (union_subset_union_right _ subset_closure))
      rw [e] at h3
      exact continuousOn_univ.mp h3
    have hgc : Continuous (simplexCoordinateMap g) := by
      have h := hcont (A := Unit) (fun p => g p.2) (g.continuous.comp continuous_snd)
        fun _ x hx => hgb x hx
      exact h.comp (continuous_const.prodMk continuous_id : Continuous fun y :
        Fin (m + 1) → ℝ => (((), y) : Unit × (Fin (m + 1) → ℝ)))
    let g' : C(Fin (m + 1) → ℝ, ThomSpace q k Y) := ⟨simplexCoordinateMap g, hgc⟩
    have hg'out (y : Fin (m + 1) → ℝ) (hy : y ∉ openCoordinates (m + 1)) : g' y = base := by
      change simplexCoordinateMap g y = base
      by_cases hc : y ∈ closedCoordinates (m + 1)
      · rw [simplexCoordinateMap_of_mem _ hc]
        exact hgb _ (coordinatePoint_mem_boundary hy)
      · exact dite_eq_right hc
    have hopen (y : Fin (m + 1) → ℝ) (hy : height (g' y) < r) : y ∈ openCoordinates (m + 1) := by
      by_contra h
      rw [hg'out y h] at hy
      exact not_lt.mpr hr1 (show (1 : ℝ) < r from hy)
    have hdom : {y | height (g' y) < r} = transverseDomain g r :=
      Set.ext fun y => ⟨fun h => ⟨hopen y h, h⟩, fun h => h.2⟩
    have hGc := hcont (A := I) (fun p => G p) G.continuous fun s x hx =>
      (G.eq_fst s hx).trans (hτb x hx)
    have hstill (s : I) (y : Fin (m + 1) → ℝ) (hy : y ∉ openCoordinates (m + 1)) :
        (if h : y ∈ closedCoordinates (m + 1) then G (s, coordinatePoint ⟨y, h⟩) else base) =
          γ y := by
      rw [hγ y hy]
      by_cases hc : y ∈ closedCoordinates (m + 1)
      · rw [dite_eq_left hc]
        have hb := coordinatePoint_mem_boundary (y := ⟨y, hc⟩) hy
        exact (G.eq_fst s hb).trans (hτb _ hb)
      · exact dite_eq_right hc
    have H : γ.HomotopyRel g' (openCoordinates (m + 1))ᶜ :=
      { toFun := fun p =>
          if h : p.2 ∈ closedCoordinates (m + 1) then G (p.1, coordinatePoint ⟨p.2, h⟩) else base
        continuous_toFun := hGc
        map_zero_left := fun y => by
          change (if h : y ∈ closedCoordinates (m + 1) then
            G (0, coordinatePoint ⟨y, h⟩) else base) = γ y
          by_cases hc : y ∈ closedCoordinates (m + 1)
          · rw [dite_eq_left hc, G.apply_zero]
            change γ (simplexTail (coordinatePoint ⟨y, hc⟩)) = γ y
            exact congrArg γ (funext fun i => by
              change (coordinatePoint ⟨y, hc⟩).1 i.succ = y i
              rw [coordinatePoint_apply]
              rfl)
          · rw [dite_eq_right hc]
            exact (hγ y fun h => hc (openCoordinates_subset h)).symm
        map_one_left := fun y => by
          change (if h : y ∈ closedCoordinates (m + 1) then
            G (1, coordinatePoint ⟨y, h⟩) else base) = simplexCoordinateMap g y
          by_cases hc : y ∈ closedCoordinates (m + 1)
          · rw [dite_eq_left hc, G.apply_one, simplexCoordinateMap_of_mem _ hc]
          · rw [dite_eq_right hc]
            exact (show simplexCoordinateMap g y = base from dite_eq_right hc).symm
        prop' := fun s y hy => hstill s y hy }
    refine ⟨g', r, hr0, hr1, ⟨H⟩, hopen, ?_, ?_, fun y hy h0 w hw => ?_⟩
    · rw [hdom]
      exact ht.contDiffOn_projection
    · rw [hdom]
      exact ht.contDiffOn_vector
    · exact ht.regular y ⟨hopen y hy, hy⟩ h0 w hw
  obtain ⟨g, r, hr0, hr1, ⟨H₁⟩, hopen, hP, hv, hreg⟩ := key (n + k) rfl γ hγ hm
  obtain ⟨Z, hZ, C, hC, γ', ν, w, ⟨H₂⟩, hZh, hZg, hnormal, hfib⟩ :=
    exists_thomSpace_normalMicrobundle n k q g hr0 hr1 isCompact_closedCoordinates
      (fun y hy => openCoordinates_subset (hopen y hy)) hP hv hreg
  have hsub : (openCoordinates (n + k))ᶜ ⊆ {y | r ≤ height (g y)} := fun y hy =>
    le_of_not_gt fun h => hy (hopen y h)
  have hgγ (y : Fin (n + k) → ℝ) (hy : y ∈ (openCoordinates (n + k))ᶜ) : g y = γ y :=
    (H₁.apply_one y).symm.trans (H₁.eq_fst 1 hy)
  have H₂' : g.HomotopyRel γ' (openCoordinates (n + k))ᶜ :=
    { toHomotopy := H₂.toHomotopy
      prop' := fun s y hy => H₂.eq_fst s (hsub hy) }
  have hγ'Z (x : Z) : γ' x = g x := hZg x
  refine ⟨Z, hZ, C, hC, γ', ν, w, ⟨H₁.trans H₂'⟩, hZh, fun z => ?_, fun x => ?_⟩
  · obtain ⟨h, h1, h2, h3⟩ := hnormal z
    have e := hγ'Z (ν.bundle.projection z)
    have h' : height (γ' (ν.bundle.projection z).1) < 1 := by rwa [e]
    have ep : (⟨_, h'⟩ : {t : ThomSpace q k Y // height t < 1}) = ⟨_, h⟩ := Subtype.ext e
    refine ⟨h', h1, ?_, ?_⟩
    · rw [ep]
      exact h2
    · rw [ep, e]
      exact h3
  · rw [hγ'Z x]
    exact hfib x

end Novikov
