module

public import Novikov.TopologicalBordism.ThomSpace
public import Novikov.TopologicalBordism.Microbundle

@[expose] public section

noncomputable section

open Set Topology

namespace Novikov

open MicrobundleThomSpace

@[instance_reducible]
def cylinderCharts (m : ℕ) :
    ChartedSpace (ManifoldHalfSpace (m + 1)) ((Fin m → ℝ) × ℝ) :=
  boundarylessCharts (H := ModelProd (Fin m → ℝ) ℝ)
    ((show ModelProd (Fin m → ℝ) ℝ ≃ₜ (Fin m → ℝ) × ℝ from Homeomorph.refl _).trans
      (finSnocHomeomorph m))

structure IsTransversePiece {M Y : Type} [TopologicalSpace M] [TopologicalSpace Y] {k : ℕ}
    (f : C(M, Y)) {Z : Set Y} (ξ : NormalMicrobundle Z k) {L : Set M}
    (ν : NormalMicrobundle L k) : Prop where
  subset_preimage : L ⊆ f ⁻¹' Z
  mapsTo : MapsTo f ν.total ξ.total
  projection_comm : ∀ z : ν.total,
    (ξ.bundle.projection ⟨f z, mapsTo z.property⟩ : Y) = f (ν.bundle.projection z).val
  fiber_isOpenEmbedding : ∀ x : L, IsOpenEmbedding
    (fun z : {z : ν.total // ν.bundle.projection z = x} =>
      (⟨⟨f z.val.val, mapsTo z.val.property⟩, Subtype.ext ((projection_comm z.val).trans
        (congrArg (fun a : L => f a.val) z.property))⟩ :
        {w : ξ.total // ξ.bundle.projection w = ⟨f x.val, subset_preimage x.property⟩}))

theorem IsMicrobundleTransverse.piece {M Y : Type} [TopologicalSpace M] [TopologicalSpace Y]
    {m k : ℕ} {f : C(M, Y)} {Z : Set Y} {ξ : NormalMicrobundle Z k} {U : Set M}
    {ν : NormalMicrobundle (U ∩ f ⁻¹' Z) k} (h : IsMicrobundleTransverse m f ξ U ν) :
    IsTransversePiece f ξ ν where
  subset_preimage := inter_subset_right
  mapsTo := h.mapsTo
  projection_comm := h.projection_comm
  fiber_isOpenEmbedding := h.fiber_isOpenEmbedding

theorem IsTransversePiece.prodOpen {S Y : Type} [TopologicalSpace S] [TopologicalSpace Y] {k : ℕ}
    {g : C(S, Y)} {G : C(S × ℝ, Y)} {Z : Set Y} {ξ : NormalMicrobundle Z k} {L : Set S}
    {ν : NormalMicrobundle L k} (h : IsTransversePiece g ξ ν) {J : Set ℝ} (hJ : IsOpen J)
    (hG : ∀ x, ∀ t ∈ J, G (x, t) = g x) : IsTransversePiece G ξ (ν.prodOpen J hJ) := by
  have hm : MapsTo G (ν.prodOpen J hJ).total ξ.total := fun z hz => by
    rw [show G z = g z.1 from hG z.1 z.2 hz.2]
    exact h.mapsTo hz.1
  have hpc : ∀ z : (ν.prodOpen J hJ).total,
      (ξ.bundle.projection ⟨G z, hm z.property⟩ : Y) =
        G ((ν.prodOpen J hJ).bundle.projection z).val := by
    intro z
    have e₁ : (⟨G z, hm z.property⟩ : ξ.total) = ⟨g z.val.1, h.mapsTo z.property.1⟩ :=
      Subtype.ext (hG _ _ z.property.2)
    rw [e₁, h.projection_comm ⟨z.val.1, z.property.1⟩]
    exact (hG _ _ z.property.2).symm
  refine ⟨fun x hx => ?_, hm, hpc, fun x => ?_⟩
  · change G x ∈ Z
    rw [show G x = g x.1 from hG x.1 x.2 hx.2]
    exact h.subset_preimage hx.1
  · let a : L := ⟨x.val.1, x.property.1⟩
    let φ : {z : (ν.prodOpen J hJ).total // (ν.prodOpen J hJ).bundle.projection z = x} ≃ₜ
        {z : ν.total // ν.bundle.projection z = a} :=
      { toFun := fun z => ⟨⟨z.val.val.1, z.val.property.1⟩,
          Subtype.ext (congrArg (fun w : ↥(L ×ˢ J) => w.val.1) z.property)⟩
        invFun := fun z => ⟨⟨(z.val.val, x.val.2), ⟨z.val.property, x.property.2⟩⟩,
          Subtype.ext (Prod.ext (congrArg (fun w : L => w.val) z.property) rfl)⟩
        left_inv := fun z => Subtype.ext (Subtype.ext (Prod.ext rfl
          (congrArg (fun w : ↥(L ×ˢ J) => w.val.2) z.property).symm))
        right_inv := fun _ => rfl
        continuous_toFun := by
          refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
          exact continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)
        continuous_invFun := by
          refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
          exact (continuous_subtype_val.comp continuous_subtype_val).prodMk continuous_const }
    have hv : G x.val = g x.val.1 := hG _ _ x.property.2
    let ψ : {w : ξ.total // ξ.bundle.projection w = ⟨g x.val.1, h.subset_preimage a.property⟩} ≃ₜ
        {w : ξ.total // ξ.bundle.projection w = ⟨G x.val, by
          rw [hv]
          exact h.subset_preimage a.property⟩} :=
      { toFun := fun w => ⟨w.val, w.property.trans (Subtype.ext hv.symm)⟩
        invFun := fun w => ⟨w.val, w.property.trans (Subtype.ext hv)⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := Continuous.subtype_mk continuous_subtype_val _
        continuous_invFun := Continuous.subtype_mk continuous_subtype_val _ }
    have hc := (ψ.isOpenEmbedding.comp (h.fiber_isOpenEmbedding a)).comp φ.isOpenEmbedding
    convert hc using 1
    funext z
    exact Subtype.ext (Subtype.ext (hG _ _ z.val.property.2))

theorem IsTransversePiece.union {M Y : Type} [TopologicalSpace M] [TopologicalSpace Y] {k : ℕ}
    {f : C(M, Y)} {Z : Set Y} {ξ : NormalMicrobundle Z k} {X X' L : Set M}
    {ν : NormalMicrobundle X k} {ν' : NormalMicrobundle X' k} (h : IsTransversePiece f ξ ν)
    (h' : IsTransversePiece f ξ ν') (hd : Disjoint ν.total ν'.total) (hL : L = X ∪ X') :
    IsTransversePiece f ξ (ν.union ν' hd hL) := by
  have hsub : L ⊆ f ⁻¹' Z := hL.symm ▸ union_subset h.subset_preimage h'.subset_preimage
  have hm : MapsTo f (ν.union ν' hd hL).total ξ.total := fun z hz =>
    hz.elim (fun a => h.mapsTo a) fun a => h'.mapsTo a
  have hpc : ∀ z : (ν.union ν' hd hL).total,
      (ξ.bundle.projection ⟨f z, hm z.property⟩ : Y) =
        f ((ν.union ν' hd hL).bundle.projection z).val := by
    rintro ⟨z, hz | hz⟩
    · change _ = f (NormalMicrobundle.unionProjection ν ν' hL ⟨z, Or.inl hz⟩).val
      rw [NormalMicrobundle.unionProjection_left ν ν' hL ⟨z, hz⟩]
      exact h.projection_comm ⟨z, hz⟩
    · change _ = f (NormalMicrobundle.unionProjection ν ν' hL ⟨z, Or.inr hz⟩).val
      rw [NormalMicrobundle.unionProjection_right ν ν' hd hL ⟨z, hz⟩]
      exact h'.projection_comm ⟨z, hz⟩
  refine ⟨hsub, hm, hpc, fun x => ?_⟩
  by_cases hx : x.val ∈ X
  · let a : X := ⟨x.val, hx⟩
    have hmem (z : {z : (ν.union ν' hd hL).total //
        (ν.union ν' hd hL).bundle.projection z = x}) : z.val.val ∈ ν.total := by
      refine z.val.property.resolve_right fun hz => ?_
      have e : (ν'.bundle.projection ⟨z.val.val, hz⟩).val = x.val :=
        (NormalMicrobundle.unionProjection_right ν ν' hd hL ⟨z.val.val, hz⟩).symm.trans
          (congrArg Subtype.val z.property)
      exact disjoint_left.mp hd (ν.subset_total hx)
        (ν'.subset_total (e ▸ (ν'.bundle.projection ⟨z.val.val, hz⟩).property))
    let φ : {z : (ν.union ν' hd hL).total // (ν.union ν' hd hL).bundle.projection z = x} ≃ₜ
        {z : ν.total // ν.bundle.projection z = a} :=
      { toFun := fun z => ⟨⟨z.val.val, hmem z⟩, Subtype.ext
          ((NormalMicrobundle.unionProjection_left ν ν' hL ⟨z.val.val, hmem z⟩).symm.trans
            (congrArg Subtype.val z.property))⟩
        invFun := fun z => ⟨⟨z.val.val, Or.inl z.val.property⟩, Subtype.ext
          ((NormalMicrobundle.unionProjection_left ν ν' hL z.val).trans
            (congrArg (fun w : X => w.val) z.property))⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := by
          refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
          exact continuous_subtype_val.comp continuous_subtype_val
        continuous_invFun := by
          refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
          exact continuous_subtype_val.comp continuous_subtype_val }
    exact (h.fiber_isOpenEmbedding a).comp φ.isOpenEmbedding
  · have hx' : x.val ∈ X' := NormalMicrobundle.mem_right_of_notMem hL x.property hx
    let a : X' := ⟨x.val, hx'⟩
    have hmem (z : {z : (ν.union ν' hd hL).total //
        (ν.union ν' hd hL).bundle.projection z = x}) : z.val.val ∈ ν'.total := by
      refine z.val.property.resolve_left fun hz => ?_
      have e : (ν.bundle.projection ⟨z.val.val, hz⟩).val = x.val :=
        (NormalMicrobundle.unionProjection_left ν ν' hL ⟨z.val.val, hz⟩).symm.trans
          (congrArg Subtype.val z.property)
      exact hx (e ▸ (ν.bundle.projection ⟨z.val.val, hz⟩).property)
    let φ : {z : (ν.union ν' hd hL).total // (ν.union ν' hd hL).bundle.projection z = x} ≃ₜ
        {z : ν'.total // ν'.bundle.projection z = a} :=
      { toFun := fun z => ⟨⟨z.val.val, hmem z⟩, Subtype.ext
          ((NormalMicrobundle.unionProjection_right ν ν' hd hL ⟨z.val.val, hmem z⟩).symm.trans
            (congrArg Subtype.val z.property))⟩
        invFun := fun z => ⟨⟨z.val.val, Or.inr z.val.property⟩, Subtype.ext
          ((NormalMicrobundle.unionProjection_right ν ν' hd hL z.val).trans
            (congrArg (fun w : X' => w.val) z.property))⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := by
          refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
          exact continuous_subtype_val.comp continuous_subtype_val
        continuous_invFun := by
          refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
          exact continuous_subtype_val.comp continuous_subtype_val }
    exact (h'.fiber_isOpenEmbedding a).comp φ.isOpenEmbedding

theorem exists_chart_of_product_piece {S : Type*} [TopologicalSpace S] {L : Set S}
    {P : Set (S × ℝ)} {a : ℕ} (hc : Nonempty (ChartedSpace (ManifoldHalfSpace a) L)) {J : Set ℝ}
    (hJ : IsOpen J) (hsub : L ×ˢ J ⊆ P) (ho : IsOpen {y : P | y.val ∈ L ×ˢ J}) (y : P)
    (hy : y.val ∈ L ×ˢ J) :
    ∃ e : OpenPartialHomeomorph P (ManifoldHalfSpace (a + 1)), y ∈ e.source := by
  obtain ⟨c⟩ := hc
  have : Nonempty J := ⟨⟨y.val.2, hy.2⟩⟩
  have : Nonempty ↥(L ×ˢ J) := ⟨⟨y.val, hy⟩⟩
  let e₀ := chartAt (ManifoldHalfSpace a) (⟨y.val.1, hy.1⟩ : L)
  have hj : IsOpenEmbedding (Subtype.val : J → ℝ) := hJ.isOpenEmbedding_subtypeVal
  let e₁ := (e₀.prod (hj.toOpenPartialHomeomorph Subtype.val)).trans (halfSpaceProdChart a)
  let e₂ := (Homeomorph.Set.prod L J).transOpenPartialHomeomorph e₁
  have hi : IsOpenEmbedding (inclusion hsub) := ⟨IsEmbedding.inclusion _, by
    rw [range_inclusion]
    exact ho⟩
  let ι := hi.toOpenPartialHomeomorph (inclusion hsub)
  refine ⟨ι.symm.trans e₂, ?_⟩
  have h₁ : y ∈ ι.target := by
    rw [IsOpenEmbedding.toOpenPartialHomeomorph_target]
    exact ⟨⟨y.val, hy⟩, rfl⟩
  have h₂ : ι.symm y = ⟨y.val, hy⟩ :=
    hi.toOpenPartialHomeomorph_left_inv (inclusion hsub) (x := ⟨y.val, hy⟩)
  rw [OpenPartialHomeomorph.trans_source]
  refine ⟨h₁, ?_⟩
  rw [mem_preimage, h₂]
  refine ⟨⟨mem_chart_source _ _, ?_⟩, mem_univ _⟩
  rw [IsOpenEmbedding.toOpenPartialHomeomorph_source]
  exact mem_univ _

theorem microbundleThom_transverse_cobordism {d k : ℕ} (hd : 4 ≤ d)
    {B E : Type} [TopologicalSpace B] [TopologicalSpace E]
    (ξ : TopologicalMicrobundle B E (Fin k → ℝ)) (hr : IsClosed (range ξ.sectionMap))
    {K : Set (Fin (d + k) → ℝ)} (hK : IsClosed K)
    (g₀ g₁ : C(Fin (d + k) → ℝ, MicrobundleThomSpace ξ))
    (G : g₀.HomotopyRel g₁ K) (hg : ∀ x ∈ K, g₀ x = infinity ξ)
    (ν₀ : NormalMicrobundle (univ ∩ g₀ ⁻¹' zeroSection ξ) k)
    (ν₁ : NormalMicrobundle (univ ∩ g₁ ⁻¹' zeroSection ξ) k) :
    letI := boundarylessCharts (M := Fin (d + k) → ℝ) (Homeomorph.refl (Fin (d + k) → ℝ))
    IsMicrobundleTransverse (d + k) g₀ (thomNormalMicrobundle ξ) univ ν₀ →
    IsMicrobundleTransverse (d + k) g₁ (thomNormalMicrobundle ξ) univ ν₁ →
    letI := cylinderCharts (d + k)
    ∃ H : C((Fin (d + k) → ℝ) × ℝ, MicrobundleThomSpace ξ),
      (∀ x t, t ≤ 1 / 8 → H (x, t) = g₀ x) ∧ (∀ x t, 7 / 8 ≤ t → H (x, t) = g₁ x) ∧
      (∀ x ∈ K, ∀ t, H (x, t) = infinity ξ) ∧
      ∃ ν : NormalMicrobundle (univ ∩ H ⁻¹' zeroSection ξ) k,
        IsMicrobundleTransverse (d + k + 1) H (thomNormalMicrobundle ξ) univ ν ∧
        ∃ Γ : Set ((Fin (d + k) → ℝ) × ℝ), IsOpen Γ ∧
          (∀ x t, t ≤ 1 / 8 → g₀ x ∈ zeroSection ξ → (x, t) ∈ Γ) ∧
          (∀ x t, 7 / 8 ≤ t → g₁ x ∈ zeroSection ξ → (x, t) ∈ Γ) ∧
          (∀ x t, (x, t) ∈ Γ → t < 1 / 4 → ∀ hx : x ∈ ν₀.total,
            ∃ h : (x, t) ∈ ν.total, (ν.bundle.projection ⟨(x, t), h⟩).1 =
              ((ν₀.bundle.projection ⟨x, hx⟩).1, t)) ∧
          ∀ x t, (x, t) ∈ Γ → 3 / 4 < t → ∀ hx : x ∈ ν₁.total,
            ∃ h : (x, t) ∈ ν.total, (ν.bundle.projection ⟨(x, t), h⟩).1 =
              ((ν₁.bundle.projection ⟨x, hx⟩).1, t) := by
  let := boundarylessCharts (M := Fin (d + k) → ℝ) (Homeomorph.refl (Fin (d + k) → ℝ))
  intro t₀ t₁
  let := cylinderCharts (d + k)
  have hb : manifoldBoundary (d + k + 1) ((Fin (d + k) → ℝ) × ℝ) = ∅ :=
    manifoldBoundary_boundarylessCharts _
  have hZ : IsClosed (zeroSection ξ) := isClosed_zeroSection_of_isClosed_range ξ hr
  let G' : C((Fin (d + k) → ℝ) × ℝ, MicrobundleThomSpace ξ) :=
    ⟨fun p => G (projIcc 0 1 zero_le_one (3 * p.2 - 1), p.1),
      G.continuous.comp ((continuous_projIcc.comp
        ((continuous_const.mul continuous_snd).sub continuous_const)).prodMk continuous_fst)⟩
  have h₀ : ∀ x, ∀ t ∈ Iio (1 / 4 : ℝ), G' (x, t) = g₀ x := by
    intro x t ht
    have h : 3 * t - 1 ≤ 0 := by
      have : t < 1 / 4 := ht
      linarith
    change G (projIcc 0 1 zero_le_one (3 * t - 1), x) = g₀ x
    rw [projIcc_of_le_left zero_le_one h]
    exact G.map_zero_left x
  have h₁ : ∀ x, ∀ t ∈ Ioi (3 / 4 : ℝ), G' (x, t) = g₁ x := by
    intro x t ht
    have h : (1 : ℝ) ≤ 3 * t - 1 := by
      have : 3 / 4 < t := ht
      linarith
    change G (projIcc 0 1 zero_le_one (3 * t - 1), x) = g₁ x
    rw [projIcc_of_right_le zero_le_one h]
    exact G.map_one_left x
  have hrel : ∀ x ∈ K, ∀ t, G' (x, t) = infinity ξ := fun x hx t =>
    (G.eq_fst _ hx).trans (hg x hx)
  let U : Set ((Fin (d + k) → ℝ) × ℝ) :=
    univ ×ˢ Iio (1 / 4) ∪ univ ×ˢ Ioi (3 / 4) ∪ G' ⁻¹' (zeroSection ξ)ᶜ
  have hU : IsOpen U := ((isOpen_univ.prod isOpen_Iio).union (isOpen_univ.prod isOpen_Ioi)).union
    (hZ.isOpen_compl.preimage G'.continuous)
  let L₀ : Set ((Fin (d + k) → ℝ)) := univ ∩ g₀ ⁻¹' zeroSection ξ
  let L₁ : Set ((Fin (d + k) → ℝ)) := univ ∩ g₁ ⁻¹' zeroSection ξ
  have hL : U ∩ G' ⁻¹' zeroSection ξ = L₀ ×ˢ Iio (1 / 4) ∪ L₁ ×ˢ Ioi (3 / 4) := by
    ext ⟨x, t⟩
    constructor
    · rintro ⟨(h | h) | h, hz⟩
      · refine Or.inl ⟨⟨mem_univ _, ?_⟩, h.2⟩
        change g₀ x ∈ zeroSection ξ
        rw [← h₀ x t h.2]
        exact hz
      · refine Or.inr ⟨⟨mem_univ _, ?_⟩, h.2⟩
        change g₁ x ∈ zeroSection ξ
        rw [← h₁ x t h.2]
        exact hz
      · exact (h hz).elim
    · rintro (⟨⟨-, hz⟩, ht⟩ | ⟨⟨-, hz⟩, ht⟩)
      · refine ⟨Or.inl (Or.inl ⟨mem_univ _, ht⟩), ?_⟩
        change G' (x, t) ∈ zeroSection ξ
        rw [h₀ x t ht]
        exact hz
      · refine ⟨Or.inl (Or.inr ⟨mem_univ _, ht⟩), ?_⟩
        change G' (x, t) ∈ zeroSection ξ
        rw [h₁ x t ht]
        exact hz
  have hJ : Disjoint (Iio (1 / 4 : ℝ)) (Ioi (3 / 4)) :=
    disjoint_left.mpr fun t (h : t < 1 / 4) (h' : 3 / 4 < t) => by linarith
  have hd : Disjoint (ν₀.prodOpen (Iio (1 / 4)) isOpen_Iio).total
      (ν₁.prodOpen (Ioi (3 / 4)) isOpen_Ioi).total := Set.disjoint_prod.mpr (Or.inr hJ)
  let νU := (ν₀.prodOpen (Iio (1 / 4)) isOpen_Iio).union
    (ν₁.prodOpen (Ioi (3 / 4)) isOpen_Ioi) hd hL
  have hp : IsTransversePiece G' (thomNormalMicrobundle ξ) νU :=
    (t₀.piece.prodOpen isOpen_Iio h₀).union (t₁.piece.prodOpen isOpen_Ioi h₁) hd hL
  have htU : IsMicrobundleTransverse (d + k + 1) G' (thomNormalMicrobundle ξ) U νU := by
    refine ⟨hU, ?_, ?_, hp.mapsTo, hp.projection_comm, hp.fiber_isOpenEmbedding⟩
    · exact union_subset (fun z hz => Or.inl (Or.inl ⟨mem_univ _, hz.2⟩))
        (fun z hz => Or.inl (Or.inr ⟨mem_univ _, hz.2⟩))
    · rw [show d + k + 1 - k = (d + k - k) + 1 by omega]
      refine nonempty_chartedSpace_of_charts fun y => ?_
      have hy := (Set.ext_iff.mp hL y.val).mp y.property
      rcases hy with hy | hy
      · refine exists_chart_of_product_piece t₀.manifold isOpen_Iio
          (fun z hz => (Set.ext_iff.mp hL z).mpr (Or.inl hz)) ?_ y hy
        have e : {w : ↥(U ∩ G' ⁻¹' zeroSection ξ) | w.val ∈ L₀ ×ˢ Iio (1 / 4)} =
            {w | w.val.2 ∈ Iio (1 / 4)} := by
          ext w
          refine ⟨fun h => h.2, fun h => ?_⟩
          exact ((Set.ext_iff.mp hL w.val).mp w.property).resolve_right fun h' =>
            disjoint_left.mp hJ h h'.2
        rw [e]
        exact isOpen_Iio.preimage (continuous_snd.comp continuous_subtype_val)
      · refine exists_chart_of_product_piece t₁.manifold isOpen_Ioi
          (fun z hz => (Set.ext_iff.mp hL z).mpr (Or.inr hz)) ?_ y hy
        have e : {w : ↥(U ∩ G' ⁻¹' zeroSection ξ) | w.val ∈ L₁ ×ˢ Ioi (3 / 4)} =
            {w | w.val.2 ∈ Ioi (3 / 4)} := by
          ext w
          refine ⟨fun h => h.2, fun h => ?_⟩
          exact ((Set.ext_iff.mp hL w.val).mp w.property).resolve_left fun h' =>
            disjoint_left.mp hJ h'.2 h
        rw [e]
        exact isOpen_Ioi.preimage (continuous_snd.comp continuous_subtype_val)
  let C : Set ((Fin (d + k) → ℝ) × ℝ) :=
    univ ×ˢ (Iic (1 / 8) ∪ Ici (7 / 8)) ∪ K ×ˢ univ
  have hC : IsClosed C := (isClosed_univ.prod (isClosed_Iic.union isClosed_Ici)).union
    (hK.prod isClosed_univ)
  have hCU : C ⊆ U := by
    rintro ⟨x, t⟩ (⟨-, h | h⟩ | ⟨h, -⟩)
    · have ht : t ≤ 1 / 8 := h
      exact Or.inl (Or.inl ⟨mem_univ _, show t < 1 / 4 by linarith⟩)
    · have ht : 7 / 8 ≤ t := h
      exact Or.inl (Or.inr ⟨mem_univ _, show 3 / 4 < t by linarith⟩)
    · refine Or.inr ?_
      change G' (x, t) ∉ zeroSection ξ
      rw [hrel x h]
      exact infinity_notMem_zeroSection ξ
  obtain ⟨H, F, ⟨W, -, hsub, hfix⟩, W', hW', ν, htr, Γ, hΓo, hΓsub, hΓν, hΓU, hΓπ⟩ :=
    kirbySiebenmann_transversality (d + k + 1) k hZ (thomNormalMicrobundle ξ) G' hC
      isClosed_univ isOpen_univ hCU (subset_univ _) νU htU (by omega) (hb ▸ empty_subset _)
  have hWu : W' = univ := eq_univ_of_univ_subset (subset_union_right.trans hW')
  subst hWu
  have hfixC : ∀ y ∈ C, H y = G' y := fun y hy =>
    (F.map_one_left y).symm.trans (hfix 1 y (hsub (Or.inl hy)))
  have hHa (x t) (ht : t ≤ 1 / 8) : H (x, t) = g₀ x := by
    rw [hfixC (x, t) (Or.inl ⟨mem_univ _, Or.inl ht⟩)]
    exact h₀ x t (show t < 1 / 4 by linarith)
  have hHb (x t) (ht : 7 / 8 ≤ t) : H (x, t) = g₁ x := by
    rw [hfixC (x, t) (Or.inl ⟨mem_univ _, Or.inr ht⟩)]
    exact h₁ x t (show 3 / 4 < t by linarith)
  refine ⟨H, hHa, hHb, fun x hx t => ?_, ν, htr, Γ, hΓo, fun x t ht hz => ?_,
    fun x t ht hz => ?_, fun x t hz ht hx => ?_, fun x t hz ht hx => ?_⟩
  · rw [hfixC (x, t) (Or.inr ⟨hx, mem_univ _⟩)]
    exact hrel x hx t
  · refine hΓsub ⟨Or.inl ⟨mem_univ _, Or.inl ht⟩, ?_⟩
    change H (x, t) ∈ zeroSection ξ
    rw [hHa x t ht]
    exact hz
  · refine hΓsub ⟨Or.inl ⟨mem_univ _, Or.inr ht⟩, ?_⟩
    change H (x, t) ∈ zeroSection ξ
    rw [hHb x t ht]
    exact hz
  · have hU : (x, t) ∈ νU.total := Or.inl ⟨hx, ht⟩
    refine ⟨hΓν hz, (hΓπ ⟨(x, t), hz⟩).trans ?_⟩
    exact NormalMicrobundle.unionProjection_left (ν₀.prodOpen (Iio (1 / 4)) isOpen_Iio)
      (ν₁.prodOpen (Ioi (3 / 4)) isOpen_Ioi) hL ⟨(x, t), hx, ht⟩
  · have hU : (x, t) ∈ νU.total := Or.inr ⟨hx, ht⟩
    refine ⟨hΓν hz, (hΓπ ⟨(x, t), hz⟩).trans ?_⟩
    exact NormalMicrobundle.unionProjection_right (ν₀.prodOpen (Iio (1 / 4)) isOpen_Iio)
      (ν₁.prodOpen (Ioi (3 / 4)) isOpen_Ioi) hd hL ⟨(x, t), hx, ht⟩

end Novikov
