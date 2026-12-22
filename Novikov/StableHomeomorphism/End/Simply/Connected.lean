module

public import Novikov.StableHomeomorphism.End.Cut.Defs

@[expose] public section

noncomputable section

open Set Function Topology Filter TopologicalSpace Metric
open Novikov.SmoothCobordism
open scoped Manifold ContDiff

namespace Novikov.EndCollar

universe u

theorem isLocalDiffeomorph_prodMap_opensVal {S : Type*} {k : ℕ} [TopologicalSpace S]
    [ChartedSpace (Fin k → ℝ) S] (U : Opens S) :
    IsLocalDiffeomorph ((closedModel k).prod 𝓘(ℝ, ℝ)) ((closedModel k).prod 𝓘(ℝ, ℝ)) ∞
      (Prod.map (Subtype.val : U → S) (id : ℝ → ℝ)) := by
  classical
  intro p
  set g : S → U := fun y => if h : y ∈ U then ⟨y, h⟩ else p.1 with hg
  have hgv (y : S) (hy : y ∈ U) : (g y : S) = y := by simp only [hg, dite_eq_left hy]
  have hgs (y : S) (hy : y ∈ U) : ContMDiffAt (closedModel k) (closedModel k) ∞ g y := by
    refine (ContMDiffAt.subtypeVal_comp_iff _ _ _).1 (contMDiffAt_id.congr_of_eventuallyEq ?_)
    filter_upwards [U.isOpen.mem_nhds hy] with z hz
    exact hgv z hz
  let Φ : PartialDiffeomorph ((closedModel k).prod 𝓘(ℝ, ℝ)) ((closedModel k).prod 𝓘(ℝ, ℝ))
      (U × ℝ) (S × ℝ) ∞ :=
    { toFun := Prod.map Subtype.val id
      invFun := Prod.map g id
      source := univ
      target := (U : Set S) ×ˢ univ
      map_source' := fun z _ => ⟨z.1.2, trivial⟩
      map_target' := fun _ _ => mem_univ _
      left_inv' := fun z _ => Prod.ext (Subtype.ext (hgv _ z.1.2)) rfl
      right_inv' := fun w hw => Prod.ext (hgv _ hw.1) rfl
      open_source := isOpen_univ
      open_target := U.isOpen.prod isOpen_univ
      contMDiffOn_toFun := (contMDiff_subtype_val.prodMap contMDiff_id).contMDiffOn
      contMDiffOn_invFun := fun w hw =>
        ((hgs _ hw.1).prodMap contMDiffAt_id).contMDiffWithinAt }
  exact Φ.isLocalDiffeomorphAt _ _ _ (mem_univ p)

variable {m : ℕ} {W : Type u} [TopologicalSpace W] [ChartedSpace (Fin (m + 2) → ℝ) W]

namespace Cut

variable (c : Cut m W)

def restrict (T : Set c.S) (hT : IsClopen T) (A : Set W) (hA : IsClosed A)
    (hpre : ∀ s ∈ T, ∀ t : ℝ, c.map (s, t) ∈ A ↔ 0 ≤ t)
    (hfr : frontier A = (fun s => c.map (s, 0)) '' T) : Cut m W where
  S :=
    { carrier := (⟨T, hT.isOpen⟩ : Opens c.S)
      compact := isCompact_iff_compactSpace.1 hT.isClosed.isCompact }
  map p := c.map (p.1.1, p.2)
  smooth :=
    ⟨c.smooth.isOpenEmbedding.comp
        ((show IsOpen T from hT.isOpen).isOpenEmbedding_subtypeVal.prodMap IsOpenEmbedding.id),
      fun p => IsLocalDiffeomorphAt.comp (hf := isLocalDiffeomorph_prodMap_opensVal _ p)
        (hg := c.smooth.isLocalDiffeomorph _)⟩
  side := A
  isClosed := hA
  preimage_side := by
    ext ⟨s, t⟩
    exact (hpre s.1 s.2 t).trans ⟨fun h => ⟨trivial, h⟩, fun h => h.2⟩
  frontier_side := by
    rw [hfr]
    ext x
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact ⟨⟨s, hs⟩, rfl⟩
    · rintro ⟨s, rfl⟩
      exact ⟨s.1, s.2, rfl⟩

end Cut

theorem frontier_connectedComponentIn_subset {X : Type*} [TopologicalSpace X]
    [LocallyConnectedSpace X] {F : Set X} (hF : IsOpen F) (x : X) :
    frontier (connectedComponentIn F x) ⊆ frontier F := by
  intro y hy
  have hC : IsOpen (connectedComponentIn F x) := hF.connectedComponentIn
  rw [hC.frontier_eq] at hy
  rw [hF.frontier_eq]
  refine ⟨closure_mono (connectedComponentIn_subset F x) hy.1, fun hyF => hy.2 ?_⟩
  obtain ⟨z, hzy, hzx⟩ := mem_closure_iff.1 hy.1 _ (hF.connectedComponentIn (x := y))
    (mem_connectedComponentIn hyF)
  rw [connectedComponentIn_eq hzx, ← connectedComponentIn_eq hzy]
  exact mem_connectedComponentIn hyF

theorem isConnected_compl_interior_closure_component {X : Type*} [TopologicalSpace X]
    [LocallyConnectedSpace X] [PreconnectedSpace X] {O : Set X} (hO : IsOpen O)
    (hOc : IsConnected O) (y : X) :
    IsConnected (interior (closure (connectedComponentIn (closure O)ᶜ y)))ᶜ := by
  set A := connectedComponentIn (closure O)ᶜ y with hA
  set B := (interior (closure A))ᶜ with hB
  have hDo : IsOpen (closure O)ᶜ := isClosed_closure.isOpen_compl
  have hAo : IsOpen A := hDo.connectedComponentIn
  have hOA : Disjoint O (closure A) :=
    Disjoint.closure_right (disjoint_compl_right.mono_right
      ((connectedComponentIn_subset _ _).trans (compl_subset_compl.2 subset_closure))) hO
  have hOB : closure O ⊆ B :=
    closure_minimal (fun x hx h => disjoint_left.1 hOA hx (interior_subset h))
      isOpen_interior.isClosed_compl
  obtain ⟨o, ho⟩ := hOc.nonempty
  refine ⟨⟨o, hOB (subset_closure ho)⟩, isPreconnected_of_forall o fun z hz => ?_⟩
  by_cases hzO : z ∈ closure O
  · exact ⟨closure O, hOB, subset_closure ho, hzO, hOc.isPreconnected.closure⟩
  set C := connectedComponentIn (closure O)ᶜ z with hC
  have hzC : z ∈ C := mem_connectedComponentIn hzO
  have hCo : IsOpen C := hDo.connectedComponentIn
  by_cases hCA : (C ∩ A).Nonempty
  · have e : C = A := by
      obtain ⟨w, hwC, hwA⟩ := hCA
      rw [hC, hA, connectedComponentIn_eq hwC, ← connectedComponentIn_eq hwA]
    have hzA : z ∈ closure A := subset_closure (e ▸ hzC)
    exact (hz (interior_maximal subset_closure hAo (e ▸ hzC))).elim
  have hCA' : Disjoint C (closure A) :=
    Disjoint.closure_right (disjoint_iff_inter_eq_empty.2 (not_nonempty_iff_eq_empty.1 hCA)) hCo
  have hCB : closure C ⊆ B :=
    closure_minimal (fun x hx h => disjoint_left.1 hCA' hx (interior_subset h))
      isOpen_interior.isClosed_compl
  have hne : (frontier C).Nonempty := by
    refine nonempty_frontier_iff.2 ⟨⟨z, hzC⟩, fun h => ?_⟩
    have : o ∈ C := h ▸ mem_univ o
    exact connectedComponentIn_subset _ _ this (subset_closure ho)
  obtain ⟨w, hw⟩ := hne
  have hwO : w ∈ closure O := by
    have := frontier_connectedComponentIn_subset hDo z hw
    rw [frontier_compl] at this
    exact isClosed_closure.frontier_subset this
  refine ⟨closure O ∪ closure C, union_subset hOB hCB, Or.inl (subset_closure ho),
    Or.inr (subset_closure hzC), ?_⟩
  exact IsPreconnected.union w hwO (frontier_subset_closure hw) hOc.isPreconnected.closure
    isPreconnected_connectedComponentIn.closure

variable {m : ℕ} {W : Type u} [TopologicalSpace W] [ChartedSpace (Fin (m + 2) → ℝ) W]

theorem Cut.exists_connected_sides [PreconnectedSpace W] (c : Cut m W) (p : W → ℝ)
    (hp : Continuous p) (r b : ℝ) (hr : c.side ⊆ {x | r ≤ p x}) (hb : {x | b ≤ p x} ⊆ c.side)
    (hlow : IsConnected {x | p x < r}) (hhigh : IsConnected {x | b < p x})
    (hne : ∃ x, b + 1 ≤ p x) :
    ∃ c' : Cut m W, c'.side ⊆ {x | r ≤ p x} ∧ {x | b + 1 ≤ p x} ⊆ c'.side ∧
      IsConnected c'.side ∧ IsConnected c'.coside ∧ Nonempty c'.S := by
  have : LocallyConnectedSpace W := ChartedSpace.locallyConnectedSpace (Fin (m + 2) → ℝ) W
  obtain ⟨x₀, hx₀⟩ := hlow.nonempty
  obtain ⟨x₁, hx₁⟩ := hne
  set O := connectedComponentIn c.sideᶜ x₀ with hOd
  have hlowside : {x | p x < r} ⊆ c.sideᶜ := fun x (hx : p x < r) h => (hr h).not_gt hx
  have hlowO : {x | p x < r} ⊆ O := hlow.isPreconnected.subset_connectedComponentIn hx₀ hlowside
  have hOo : IsOpen O := c.isClosed.isOpen_compl.connectedComponentIn
  have hOside : O ⊆ c.sideᶜ := connectedComponentIn_subset _ _
  have hOc : IsConnected O :=
    ⟨⟨x₀, hlowO hx₀⟩, isPreconnected_connectedComponentIn⟩
  have hOb : closure O ⊆ {x | p x ≤ b} :=
    closure_minimal (fun x hx => show p x ≤ b from
        le_of_not_gt fun h => hOside hx (hb (show b ≤ p x from h.le)))
      (isClosed_le hp continuous_const)
  have hhighD : {x | b < p x} ⊆ (closure O)ᶜ := fun x (hx : b < p x) h => (hOb h).not_gt hx
  have hx₁' : b < p x₁ := by linarith
  set A := connectedComponentIn (closure O)ᶜ x₁ with hAd
  have hDo : IsOpen (closure O)ᶜ := isClosed_closure.isOpen_compl
  have hAo : IsOpen A := hDo.connectedComponentIn
  have hhighA : {x | b < p x} ⊆ A := hhigh.isPreconnected.subset_connectedComponentIn hx₁' hhighD
  have hfrOside : frontier O ⊆ frontier c.side :=
    (frontier_connectedComponentIn_subset c.isClosed.isOpen_compl x₀).trans (frontier_compl c.side).subset
  have hfrA : frontier (closure A) ⊆ frontier O := by
    refine frontier_closure_subset.trans ?_
    refine (frontier_connectedComponentIn_subset hDo x₁).trans ?_
    rw [frontier_compl]
    exact frontier_closure_subset
  have hfrAO : frontier (closure A) ⊆ closure O :=
    hfrA.trans frontier_subset_closure
  have hOA : Disjoint O (closure A) :=
    Disjoint.closure_right (disjoint_compl_right.mono_right
      ((connectedComponentIn_subset _ _).trans (compl_subset_compl.2 subset_closure))) hOo
  have hint : ∀ s : c.S, ∀ t : ℝ, 0 < t → c.map (s, t) ∉ closure O := by
    intro s t ht h
    have h1 : c.map (s, t) ∈ interior c.side := (c.mem_interior_side s t).2 ht
    have h2 : closure O ⊆ (interior c.side)ᶜ :=
      closure_minimal (fun x hx h => hOside hx (interior_subset h))
        isOpen_interior.isClosed_compl
    exact h2 h h1
  have hmapc : Continuous c.map := c.smooth.isOpenEmbedding.continuous
  have hray (s : c.S) (J : Set ℝ) (hJ : IsPreconnected J) :
      IsPreconnected ((fun t => c.map (s, t)) '' J) :=
    hJ.image _ (hmapc.comp (continuous_const.prodMk continuous_id)).continuousOn
  set T : Set c.S := {s | c.map (s, -1) ∈ O ∧ c.map (s, 1) ∈ A} with hTd
  have hneg (s : c.S) (hs : s ∈ T) (t : ℝ) (ht : t < 0) : c.map (s, t) ∈ O := by
    have h1 : (fun t => c.map (s, t)) '' Iio 0 ⊆ connectedComponentIn c.sideᶜ (c.map (s, -1)) := by
      refine (hray s _ isPreconnected_Iio).subset_connectedComponentIn
        ⟨-1, by norm_num, rfl⟩ ?_
      rintro _ ⟨t, ht, rfl⟩ h
      exact not_le.2 (show t < 0 from ht) ((c.mem_side s t).1 h)
    rw [hOd, connectedComponentIn_eq hs.1]
    exact h1 ⟨t, ht, rfl⟩
  have hpos (s : c.S) (hs : s ∈ T) (t : ℝ) (ht : 0 < t) : c.map (s, t) ∈ A := by
    have h1 : (fun t => c.map (s, t)) '' Ioi 0 ⊆
        connectedComponentIn (closure O)ᶜ (c.map (s, 1)) := by
      refine (hray s _ isPreconnected_Ioi).subset_connectedComponentIn
        ⟨1, by norm_num, rfl⟩ ?_
      rintro _ ⟨t, ht, rfl⟩
      exact hint s t ht
    rw [hAd, connectedComponentIn_eq hs.2]
    exact h1 ⟨t, ht, rfl⟩
  have hTo : IsOpen T :=
    (hOo.preimage (hmapc.comp (continuous_id.prodMk continuous_const))).inter
      (hAo.preimage (hmapc.comp (continuous_id.prodMk continuous_const)))
  have hzero (s : c.S) (hs : s ∈ closure T) : s ∈ T := by
    have h1 : c.map (s, -1) ∈ c.sideᶜ := fun h => by
      have := (c.mem_side s (-1)).1 h
      norm_num at this
    have h2 : c.map (s, 1) ∈ (closure O)ᶜ := hint s 1 one_pos
    have h3 : ∀ᶠ s' in 𝓝 s, c.map (s', -1) ∈ connectedComponentIn c.sideᶜ (c.map (s, -1)) :=
      (hmapc.comp (continuous_id.prodMk continuous_const)).continuousAt.preimage_mem_nhds
        (c.isClosed.isOpen_compl.connectedComponentIn.mem_nhds (mem_connectedComponentIn h1))
    have h4 : ∀ᶠ s' in 𝓝 s, c.map (s', 1) ∈ connectedComponentIn (closure O)ᶜ (c.map (s, 1)) :=
      (hmapc.comp (continuous_id.prodMk continuous_const)).continuousAt.preimage_mem_nhds
        (hDo.connectedComponentIn.mem_nhds (mem_connectedComponentIn h2))
    obtain ⟨s', ⟨h5, h6⟩, h7⟩ := mem_closure_iff_nhds.1 hs _ (h3.and h4)
    constructor
    · rw [hOd, connectedComponentIn_eq h7.1, ← connectedComponentIn_eq h5]
      exact mem_connectedComponentIn h1
    · rw [hAd, connectedComponentIn_eq h7.2, ← connectedComponentIn_eq h6]
      exact mem_connectedComponentIn h2
  have hT : IsClopen T := ⟨isClosed_of_closure_subset hzero, hTo⟩
  have hlim (s : c.S) (J : Set ℝ) (E : Set W) (h0 : (0 : ℝ) ∈ closure J)
      (h : ∀ t ∈ J, c.map (s, t) ∈ E) : c.map (s, 0) ∈ closure E :=
    map_mem_closure (f := fun t => c.map (s, t)) (hmapc.comp (Continuous.prodMk_right s)) h0 h
  have hpre : ∀ s ∈ T, ∀ t : ℝ, c.map (s, t) ∈ closure A ↔ 0 ≤ t := by
    intro s hs t
    constructor
    · intro h
      by_contra ht
      exact disjoint_left.1 hOA (hneg s hs t (not_le.1 ht)) h
    · intro ht
      rcases ht.lt_or_eq with ht | rfl
      · exact subset_closure (hpos s hs t ht)
      · exact hlim s (Ioi 0) A (by rw [closure_Ioi]; exact self_mem_Ici) (hpos s hs)
  have hfr : frontier (closure A) = (fun s => c.map (s, 0)) '' T := by
    refine Subset.antisymm (fun y hy => ?_) ?_
    · obtain ⟨s, rfl⟩ : y ∈ range fun s => c.map (s, 0) :=
        c.frontier_side.subset (hfrOside (hfrA hy))
      refine ⟨s, ?_, rfl⟩
      obtain ⟨U, hUsub, hUo, hsU, hUc⟩ :
          ∃ U : Set c.S, U ⊆ univ ∧ IsOpen U ∧ s ∈ U ∧ IsConnected U := by
        have : LocallyConnectedSpace c.S := ChartedSpace.locallyConnectedSpace (Fin (m + 1) → ℝ) c.S
        exact locallyConnectedSpace_iff_subsets_isOpen_isConnected.1 this s univ univ_mem
      have hN : IsOpen (c.map '' (U ×ˢ univ)) :=
        c.smooth.isOpenEmbedding.isOpenMap _ (hUo.prod isOpen_univ)
      have hyN : c.map (s, 0) ∈ c.map '' (U ×ˢ univ) := ⟨(s, 0), ⟨hsU, trivial⟩, rfl⟩
      have hsheet (J : Set ℝ) (hJ : IsConnected J) (E : Set W) (hE : c.map '' (U ×ˢ J) ⊆ E)
          (z : W) (hz : z ∈ c.map '' (U ×ˢ J)) :
          c.map '' (U ×ˢ J) ⊆ connectedComponentIn E z :=
        ((hUc.prod hJ).isPreconnected.image _ hmapc.continuousOn).subset_connectedComponentIn hz hE
      have hsheetneg : c.map '' (U ×ˢ Iio 0) ⊆ c.sideᶜ := by
        rintro _ ⟨⟨s', t⟩, ⟨-, ht⟩, rfl⟩ h
        exact not_le.2 (show t < 0 from ht) ((c.mem_side s' t).1 h)
      have hsheetpos : c.map '' (U ×ˢ Ioi 0) ⊆ (closure O)ᶜ := by
        rintro _ ⟨⟨s', t⟩, ⟨-, ht⟩, rfl⟩
        exact hint s' t ht
      have hIio : IsConnected (Iio (0 : ℝ)) := ⟨nonempty_Iio, isPreconnected_Iio⟩
      have hIoi : IsConnected (Ioi (0 : ℝ)) := ⟨nonempty_Ioi, isPreconnected_Ioi⟩
      have hnegO : c.map '' (U ×ˢ Iio 0) ⊆ O := by
        obtain ⟨z, ⟨⟨s', t⟩, ⟨hs', -⟩, rfl⟩, hzO⟩ := mem_closure_iff.1 (hfrAO hy) _ hN hyN
        have ht : t < 0 := not_le.1 fun h => hOside hzO ((c.mem_side s' t).2 h)
        rw [hOd, connectedComponentIn_eq hzO]
        exact hsheet _ hIio _ hsheetneg _ ⟨(s', t), ⟨hs', ht⟩, rfl⟩
      have hposA : c.map '' (U ×ˢ Ioi 0) ⊆ A := by
        have hyA : c.map (s, 0) ∈ closure A :=
          isClosed_closure.frontier_subset hy
        obtain ⟨z, ⟨⟨s', t⟩, ⟨hs', -⟩, rfl⟩, hzA⟩ := mem_closure_iff.1 hyA _ hN hyN
        have hzO : c.map (s', t) ∉ closure O := connectedComponentIn_subset _ _ hzA
        have ht : 0 < t := by
          rcases lt_trichotomy t 0 with h | rfl | h
          · exact (hzO (subset_closure (hnegO ⟨(s', t), ⟨hs', h⟩, rfl⟩))).elim
          · refine (hzO (hlim s' (Iio 0) O (by rw [closure_Iio]; exact self_mem_Iic) ?_)).elim
            exact fun t ht => hnegO ⟨(s', t), ⟨hs', ht⟩, rfl⟩
          · exact h
        rw [hAd, connectedComponentIn_eq hzA]
        exact hsheet _ hIoi _ hsheetpos _ ⟨(s', t), ⟨hs', ht⟩, rfl⟩
      exact ⟨hnegO ⟨(s, -1), ⟨hsU, by norm_num⟩, rfl⟩,
        hposA ⟨(s, 1), ⟨hsU, by norm_num⟩, rfl⟩⟩
    · rintro _ ⟨s, hs, rfl⟩
      rw [isClosed_closure.frontier_eq]
      refine ⟨(hpre s hs 0).2 le_rfl, fun h => ?_⟩
      have h1 : c.map (s, 0) ∈ closure (closure A)ᶜ :=
        hlim s (Iio 0) _ (by rw [closure_Iio]; exact self_mem_Iic) fun t ht h =>
          not_le.2 (show t < 0 from ht) ((hpre s hs t).1 h)
      rw [closure_compl] at h1
      exact h1 h
  set c' := c.restrict T hT (closure A) isClosed_closure hpre hfr with hc'
  have hAne : A.Nonempty := ⟨x₁, mem_connectedComponentIn (hhighD hx₁')⟩
  refine ⟨c', ?_, ?_, ?_, ?_, ?_⟩
  · have h1 : closure A ⊆ Oᶜ :=
      closure_minimal ((connectedComponentIn_subset _ _).trans (compl_subset_compl.2 subset_closure))
        hOo.isClosed_compl
    exact fun x hx => show r ≤ p x from le_of_not_gt fun h => h1 hx (hlowO h)
  · intro x (hx : b + 1 ≤ p x)
    exact subset_closure (hhighA (show b < p x by linarith))
  · exact IsConnected.closure ⟨hAne, isPreconnected_connectedComponentIn⟩
  · exact isConnected_compl_interior_closure_component hOo hOc x₁
  · have hne : (frontier (closure A)).Nonempty := by
      refine nonempty_frontier_iff.2 ⟨hAne.closure, fun h => ?_⟩
      have h1 : x₀ ∈ closure A := h ▸ mem_univ x₀
      exact disjoint_left.1 hOA (hlowO hx₀) h1
    rw [hfr] at hne
    obtain ⟨_, s, hs, -⟩ := hne
    exact ⟨⟨s, hs⟩⟩

end Novikov.EndCollar
