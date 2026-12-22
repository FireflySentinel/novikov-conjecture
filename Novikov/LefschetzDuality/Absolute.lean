module

public import Novikov.LefschetzDuality.Boundary
public import Mathlib.Topology.Homeomorph.Lemmas

@[expose] public section

noncomputable section

open Set Function Topology Metric unitInterval OAI.Topology.SingularHomology
open OAI.Topology.SingularHomology.Chains OAI.Topology.SingularHomology.BarycentricSubdivision

namespace Novikov.LefschetzDuality

universe u v w

set_option maxSynthPendingDepth 3

section Family

variable {X : Type u} [TopologicalSpace X] [T2Space X] {A : Set X} {n : ℕ}
  (μ : FundamentalFamily A n) (C : Collar A)

def Collar.box (K : Set A) : Set X := C.map '' (K ×ˢ {s : I | (s : ℝ) ≤ 1 / 2})

omit [T2Space X] in
lemma Collar.isCompact_box {K : Set A} (hK : IsCompact K) : IsCompact (C.box K) :=
  (hK.prod (isClosed_le continuous_subtype_val continuous_const).isCompact).image
    C.closedEmbedding.continuous

omit [T2Space X] in
lemma Collar.subset_box (K : Set A) : inclBase A '' K ⊆ C.box K := by
  rintro _ ⟨a, ha, rfl⟩
  refine ⟨(a, 0), ⟨ha, ?_⟩, C.zero a⟩
  change ((0 : I) : ℝ) ≤ 1 / 2
  rw [Set.Icc.coe_zero]
  norm_num

omit [T2Space X] in
lemma Collar.preimage_box (K : Set A) : inclBase A ⁻¹' C.box K = K := by
  refine Subset.antisymm (fun a ha => ?_) fun a ha => C.subset_box K (mem_image_of_mem _ ha)
  obtain ⟨p, hp, h⟩ := ha
  have h' : p = (a, 0) := C.closedEmbedding.injective (h.trans (C.zero a).symm)
  have h1 : p.1 ∈ K := hp.1
  rwa [h'] at h1

omit [T2Space X] in
lemma exists_boundaryPart (M : Set X) (hM : IsCompact M) :
    ∃ a : Chains ℤ A n, boundary ℤ n (μ.chain M hM) - push ℤ (inclBase A) n a ∈
      supportedIn ℤ Mᶜ n := by
  obtain ⟨α, hα, β, hβ, h⟩ := Submodule.mem_sup.mp (μ.boundary_mem M hM)
  have hα' : α ∈ (supportedIn ℤ (univ : Set A) n).map (push ℤ (inclBase A) n) := by
    rw [map_supportedIn ℤ (inclBase A) IsInducing.subtypeVal, image_univ,
      show range (inclBase A) = A from Subtype.range_val]
    exact hα
  obtain ⟨a, -, ha⟩ := hα'
  refine ⟨a, ?_⟩
  rw [ha, ← h, add_sub_cancel_left]
  exact hβ

def boundaryPart (M : Set X) (hM : IsCompact M) : Chains ℤ A n :=
  (exists_boundaryPart μ M hM).choose

omit [T2Space X] in
lemma boundaryPart_spec (M : Set X) (hM : IsCompact M) :
    boundary ℤ n (μ.chain M hM) - push ℤ (inclBase A) n (boundaryPart μ M hM) ∈
      supportedIn ℤ Mᶜ n :=
  (exists_boundaryPart μ M hM).choose_spec

omit [T2Space X] in
lemma boundaryPart_relative {K : Set A} {M : Set X} (hM : IsCompact M) (hKM : C.box K ⊆ M)
    {a : Chains ℤ A n}
    (ha : boundary ℤ n (μ.chain M hM) - push ℤ (inclBase A) n a ∈ supportedIn ℤ Mᶜ n) :
    (supportedComplex ℤ Kᶜ).projection.f n a ∈ (Relative.complex ℤ Kᶜ).cycles n := by
  cases n with
  | zero => exact Complex.mem_cycles_zero _ _
  | succ k =>
    refine (Subcomplex.projection_mem_cycles _).mpr ?_
    change boundary ℤ k a ∈ supportedIn ℤ Kᶜ k
    have hpre : inclBase A ⁻¹' (C.box K)ᶜ = Kᶜ := by rw [preimage_compl, C.preimage_box]
    rw [← hpre]
    refine supportedIn_preimage ℤ (inclBase A) IsEmbedding.subtypeVal _ ?_
    have e : push ℤ (inclBase A) k (boundary ℤ k a) =
        -(boundary ℤ k (boundary ℤ (k + 1) (μ.chain M hM) -
          push ℤ (inclBase A) (k + 1) a)) := by
      rw [map_sub, show boundary ℤ k (boundary ℤ (k + 1) (μ.chain M hM)) = 0 from
        (singularComplex ℤ X).d_sq k (μ.chain M hM), zero_sub, neg_neg, push_boundary]
    rw [e]
    exact neg_mem (supportedComplex_mono (compl_subset_compl.mpr hKM) k
      ((supportedComplex ℤ Mᶜ).d_mem ha))

omit [T2Space X] in
lemma boundaryPart_compare {K : Set A} (hK : IsCompact K) {M : Set X} (hM : IsCompact M)
    (hKM : C.box K ⊆ M) {a : Chains ℤ A n}
    (ha : boundary ℤ n (μ.chain M hM) - push ℤ (inclBase A) n a ∈ supportedIn ℤ Mᶜ n) :
    a - boundaryPart μ (C.box K) (C.isCompact_box hK) ∈
      LinearMap.range (boundary ℤ n) ⊔ supportedIn ℤ Kᶜ n := by
  have hbc := C.isCompact_box hK
  set b := boundaryPart μ (C.box K) hbc with hb
  have hbs := boundaryPart_spec μ (C.box K) hbc
  rw [← hb] at hbs
  obtain ⟨d, hd, s, hs, he⟩ := Submodule.mem_sup.mp (μ.sub_mem (C.box K) M hbc hM hKM)
  obtain ⟨c, ⟨y, rfl⟩, u, hu, hcu⟩ := Submodule.mem_sup.mp hd
  have hu' : u ∈ (supportedIn ℤ (univ : Set A) (n + 1)).map (push ℤ (inclBase A) (n + 1)) := by
    rw [map_supportedIn ℤ (inclBase A) IsInducing.subtypeVal, image_univ,
      show range (inclBase A) = A from Subtype.range_val]
    exact hu
  obtain ⟨u₀, -, hu₀⟩ := hu'
  have hpre : inclBase A ⁻¹' (C.box K)ᶜ = Kᶜ := by rw [preimage_compl, C.preimage_box]
  set r := a - b - boundary ℤ n u₀ with hr
  have hrm : r ∈ supportedIn ℤ Kᶜ n := by
    rw [← hpre]
    refine supportedIn_preimage ℤ (inclBase A) IsEmbedding.subtypeVal _ ?_
    have hd' : boundary ℤ n (μ.chain M hM) - boundary ℤ n (μ.chain (C.box K) hbc) =
        boundary ℤ n u + boundary ℤ n s := by
      have h0 : μ.chain M hM - μ.chain (C.box K) hbc = boundary ℤ (n + 1) y + u + s := by
        rw [← he, ← hcu]
      have h1 := congrArg (boundary ℤ n) h0
      rwa [map_sub, map_add, map_add, show boundary ℤ n (boundary ℤ (n + 1) y) = 0 from
        (singularComplex ℤ X).d_sq n y, zero_add] at h1
    have e : push ℤ (inclBase A) n r =
        (boundary ℤ n (μ.chain (C.box K) hbc) - push ℤ (inclBase A) n b) -
          (boundary ℤ n (μ.chain M hM) - push ℤ (inclBase A) n a) + boundary ℤ n s := by
      have h2 : boundary ℤ n (μ.chain M hM) =
          boundary ℤ n (μ.chain (C.box K) hbc) + (boundary ℤ n u + boundary ℤ n s) :=
        eq_add_of_sub_eq' hd'
      have h3 : push ℤ (inclBase A) n (boundary ℤ n u₀) = boundary ℤ n u := by
        rw [push_boundary, hu₀]
      rw [hr, map_sub, map_sub, h3, h2]
      abel
    rw [e]
    refine add_mem (sub_mem hbs (supportedComplex_mono (compl_subset_compl.mpr hKM) n ha)) ?_
    exact (supportedComplex ℤ (C.box K)ᶜ).d_mem hs
  have e : a - b = boundary ℤ n u₀ + r := by
    rw [hr]
    abel
  rw [e]
  exact add_mem (Submodule.mem_sup_left (LinearMap.mem_range_self _ _))
    (Submodule.mem_sup_right hrm)

lemma boundaryPart_generator [ChartedSpace (Fin n → ℝ) A] {K : Set A} (hK : IsCompact K)
    (a : A) (ha : a ∈ K) :
    IsLocalGenerator n a (boundaryPart μ (C.box K) (C.isCompact_box hK)) := by
  have hbc := C.isCompact_box hK
  set α := boundaryPart μ (C.box K) hbc with hα
  have hαs := boundaryPart_spec μ (C.box K) hbc
  rw [← hα] at hαs
  have hAc : IsClosed A := by
    have h0 : A = C.map '' (univ ×ˢ {0}) := by
      refine Subset.antisymm (fun x hx => ⟨(⟨x, hx⟩, 0), ⟨mem_univ _, rfl⟩, C.zero ⟨x, hx⟩⟩) ?_
      rintro _ ⟨p, ⟨-, hp⟩, rfl⟩
      exact (C.mem_iff p).mpr hp
    rw [h0]
    exact C.closedEmbedding.isClosedMap _ (isClosed_univ.prod isClosed_singleton)
  set e := chartAt (Fin n → ℝ) a with he
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp e.open_target (e a) (mem_chart_target _ a)
  set β := OpenPartialHomeomorph.univBall (e a) r with hβ
  have hβs : β.source = univ := OpenPartialHomeomorph.univBall_source _ _
  have hβt : β.target = ball (e a) r := OpenPartialHomeomorph.univBall_target _ hr
  have hβm : ∀ u, β u ∈ e.target := fun u => by
    refine hball ?_
    rw [← hβt]
    exact β.map_source (by rw [hβs]; exact mem_univ u)
  have hβc : Continuous β := by
    rw [← continuousOn_univ, ← hβs]
    exact β.continuousOn
  let κ : C(Fin n → ℝ, A) :=
    ⟨fun u => e.symm (β u), e.symm.continuousOn.comp_continuous hβc hβm⟩
  have hκ0 : κ 0 = a := by
    change e.symm (β 0) = a
    rw [hβ, OpenPartialHomeomorph.univBall_apply_zero]
    exact e.left_inv (mem_chart_source _ a)
  have hκ : IsOpenEmbedding κ := by
    refine IsOpenEmbedding.of_continuous_injective_isOpenMap κ.continuous (fun u u' h => ?_)
      (fun W hW => ?_)
    · have h1 := e.symm.injOn (hβm u) (hβm u') h
      exact β.injOn (by rw [hβs]; exact mem_univ u) (by rw [hβs]; exact mem_univ u') h1
    · have h1 : IsOpen (β '' W) := β.isOpen_image_of_subset_source hW (by rw [hβs]; simp)
      have e1 : κ '' W = e.symm '' (β '' W) := by
        rw [image_image]
        rfl
      rw [e1]
      exact e.isOpen_image_symm_of_subset_target h1 (image_subset_iff.mpr fun u _ => hβm u)
  let g : NNReal × (Fin n → ℝ) → A × I := fun p => (κ p.2, halfLineMap p.1)
  have hg : IsOpenEmbedding g :=
    (hκ.prodMap isOpenEmbedding_halfLineMap).comp (Homeomorph.prodComm _ _).isOpenEmbedding
  let h : C(NNReal × (Fin n → ℝ), X) := ⟨fun p => C.map (g p),
    C.closedEmbedding.continuous.comp hg.continuous⟩
  have hh : IsOpenEmbedding h := by
    refine IsOpenEmbedding.of_continuous_injective_isOpenMap h.continuous
      (C.closedEmbedding.injective.comp hg.injective) (fun W hW => ?_)
    have h1 : IsOpen (g '' W) := hg.isOpenMap W hW
    obtain ⟨V, hV, hVe⟩ := C.closedEmbedding.isInducing.isOpen_iff.mp h1
    have e1 : h '' W = C.map '' {p | (p.2 : ℝ) < 1} ∩ V := by
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨p, hp, rfl⟩
        refine ⟨⟨g p, halfLineMap_lt_one p.1, rfl⟩, ?_⟩
        change g p ∈ C.map ⁻¹' V
        rw [hVe]
        exact mem_image_of_mem g hp
      · rintro _ ⟨⟨q, -, rfl⟩, hq⟩
        have hq' : q ∈ C.map ⁻¹' V := hq
        rw [hVe] at hq'
        obtain ⟨p, hp, rfl⟩ := hq'
        exact ⟨p, hp, rfl⟩
    rw [e1]
    exact C.open_initial.inter hV
  have hhalf0 : ∀ t : NNReal, halfLineMap t = 0 ↔ t = 0 := by
    intro t
    refine ⟨fun h0 => ?_, fun h0 => ?_⟩
    · have h1 : (t : ℝ) / (1 + t) = 0 := by
        have := congrArg (fun s : I => (s : ℝ)) h0
        rwa [Set.Icc.coe_zero] at this
      have h2 : (1 : ℝ) + t ≠ 0 := by
        have := t.coe_nonneg
        linarith
      rw [div_eq_zero_iff] at h1
      exact NNReal.coe_eq_zero.mp (h1.resolve_right h2)
    · refine Subtype.ext ?_
      change (t : ℝ) / (1 + t) = 0
      rw [h0, NNReal.coe_zero, zero_div]
  have hhι : h.comp (modelBoundary n) = (inclBase A).comp κ := by
    refine ContinuousMap.ext fun u => ?_
    change C.map (κ u, halfLineMap 0) = (κ u).1
    rw [(hhalf0 0).mpr rfl, C.zero]
  have hhA : h ⁻¹' A = range (modelBoundary n) := by
    ext p
    change C.map (g p) ∈ A ↔ _
    rw [C.mem_iff]
    change halfLineMap p.1 = 0 ↔ _
    rw [hhalf0]
    refine ⟨fun h0 => ⟨p.2, Prod.ext h0.symm rfl⟩, ?_⟩
    rintro ⟨u, rfl⟩
    rfl
  set y : NNReal × (Fin n → ℝ) := (1 / 4, 0) with hy
  set S := h '' modelSegment n with hS
  have hSc : IsCompact S := by
    have h1 : modelSegment n = (fun t : NNReal => (t, (0 : Fin n → ℝ))) '' Icc 0 (1 / 4) := by
      ext p
      refine ⟨fun ⟨h2, h3⟩ => ⟨p.1, ⟨zero_le, h3⟩, Prod.ext rfl h2.symm⟩, ?_⟩
      rintro ⟨t, ⟨-, ht⟩, rfl⟩
      exact ⟨rfl, ht⟩
    rw [hS, h1]
    exact (isCompact_Icc.image (continuous_id.prodMk continuous_const)).image h.continuous
  have hyS : h y ∈ S := mem_image_of_mem h ⟨rfl, le_rfl⟩
  have hSK : S ⊆ C.box K := by
    rintro _ ⟨p, ⟨hp2, hp1⟩, rfl⟩
    refine ⟨g p, ⟨?_, ?_⟩, rfl⟩
    · change κ p.2 ∈ K
      rw [hp2, hκ0]
      exact ha
    · change (p.1 : ℝ) / (1 + p.1) ≤ 1 / 2
      have h0 := p.1.coe_nonneg
      have h1 : (p.1 : ℝ) ≤ 1 / 4 := by
        have := NNReal.coe_le_coe.mpr hp1
        rwa [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] at this
      rw [div_le_iff₀ (by linarith)]
      linarith
  have hyA : h y ∉ A := fun h0 => by
    have h1 : y ∈ h ⁻¹' A := h0
    rw [hhA] at h1
    obtain ⟨u, hu⟩ := h1
    have h2 := congrArg (fun p : NNReal × (Fin n → ℝ) => (p.1 : ℝ)) hu
    change ((0 : NNReal) : ℝ) = ((1 / 4 : NNReal) : ℝ) at h2
    rw [NNReal.coe_zero, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] at h2
    norm_num at h2
  have hyM : h y ∈ C.box K := hSK hyS
  set z := μ.chain (C.box K) hbc with hz
  have hzr : ∀ (m : ℕ) (em : n + 1 = m + 1), boundary ℤ m (em ▸ z) ∈
      supportedIn ℤ A m ⊔ supportedIn ℤ Sᶜ m := by
    intro m em
    obtain rfl : n = m := by omega
    exact (sup_le_sup_left (fun c hc => supportedComplex_mono (compl_subset_compl.mpr hSK) n hc :
      supportedIn ℤ (C.box K)ᶜ n ≤ supportedIn ℤ Sᶜ n) _ :
        supportedIn ℤ A n ⊔ supportedIn ℤ (C.box K)ᶜ n ≤ _) (μ.boundary_mem _ hbc)
  have hcov : range h ∪ Sᶜ = univ := by
    refine eq_univ_of_forall fun x => ?_
    by_cases hx : x ∈ S
    · exact Or.inl (image_subset_range _ _ hx)
    · exact Or.inr hx
  obtain ⟨k, hk⟩ := eventually_iterate_two ℤ (n := n + 1) (c := z) hh.isOpen_range
    hSc.isClosed.isOpen_compl (by rw [hcov]; exact mem_supportedIn_univ _)
  obtain ⟨w, hw, s, hs, hws⟩ := Submodule.mem_sup.mp hk
  have hw' : w ∈ (supportedIn ℤ (univ : Set (NNReal × (Fin n → ℝ))) (n + 1)).map
      (push ℤ h (n + 1)) := by
    rw [map_supportedIn ℤ h hh.isInducing, image_univ]
    exact hw
  obtain ⟨d, -, hd⟩ := hw'
  have h1 := iterate_homotopic_two ℤ k (n := n + 1) (P := A) (Q := Sᶜ) (c := z) hzr
  have hyc : ∀ (m : ℕ), supportedIn ℤ A m ⊔ supportedIn ℤ Sᶜ m ≤
      supportedIn ℤ ({h y}ᶜ : Set X) m := fun m =>
    sup_le (fun c hc => supportedComplex_mono (show A ⊆ ({h y}ᶜ : Set X) from fun x hx h0 => by
      have e : x = h y := h0
      rw [e] at hx
      exact hyA hx) m hc)
      (fun c hc => supportedComplex_mono
        (compl_subset_compl.mpr (singleton_subset_iff.mpr hyS)) m hc)
  have hdz : push ℤ h (n + 1) d - z ∈ LinearMap.range (boundary ℤ (n + 1)) ⊔
      supportedIn ℤ ({h y}ᶜ : Set X) (n + 1) := by
    have e : push ℤ h (n + 1) d - z = -(z - iterate ℤ k (n + 1) z) - s := by
      rw [hd, ← hws]
      abel
    rw [e]
    refine sub_mem (neg_mem ((sup_le_sup_left (hyc _) _ :
      _ ≤ LinearMap.range (boundary ℤ (n + 1)) ⊔ _) h1)) (Submodule.mem_sup_right ?_)
    exact (le_sup_right : _ ≤ supportedIn ℤ A (n + 1) ⊔ supportedIn ℤ Sᶜ (n + 1)).trans
      (hyc _) hs
  have hbd : push ℤ h n (boundary ℤ n d) =
      iterate ℤ k n (boundary ℤ n z) - boundary ℤ n s := by
    rw [push_boundary, hd, iterate_boundary, ← hws, map_add, add_sub_cancel_right]
  have hsS : boundary ℤ n s ∈ supportedIn ℤ Sᶜ n := (supportedComplex ℤ Sᶜ).d_mem hs
  have hbdm : push ℤ h n (boundary ℤ n d) ∈ supportedIn ℤ A n ⊔ supportedIn ℤ Sᶜ n := by
    rw [hbd]
    refine sub_mem ?_ (Submodule.mem_sup_right hsS)
    have h2 : boundary ℤ n z ∈ supportedIn ℤ A n ⊔ supportedIn ℤ Sᶜ n := hzr n rfl
    exact iterate_two_mono ℤ k h2
  have h3 := supportedIn_union_of_preimage ℤ hh.isEmbedding hbdm
  have hpS : h ⁻¹' Sᶜ = (modelSegment n)ᶜ := by
    rw [preimage_compl, hS, preimage_image_eq _ hh.injective]
  rw [hhA, hpS] at h3
  obtain ⟨αd, hαd, βd, hβd, hab⟩ := Submodule.mem_sup.mp h3
  have hαd' : αd ∈ (supportedIn ℤ (univ : Set (Fin n → ℝ)) n).map
      (push ℤ (modelBoundary n) n) := by
    have hι : IsInducing (modelBoundary n) :=
      (IsEmbedding.of_leftInverse (f := Prod.snd) (fun _ => rfl) continuous_snd
        (modelBoundary n).continuous).isInducing
    rw [map_supportedIn ℤ (modelBoundary n) hι, image_univ]
    exact hαd
  obtain ⟨m, -, hm⟩ := hαd'
  have hdg : IsLocalGenerator (n + 1) y d := by
    have hzg := μ.isLocalGenerator (C.box K) hbc (h y) hyM hyA
    rw [← hz] at hzg
    have h4 := localGenerator_congr hdz hzg
    have hdc : (supportedComplex ℤ ({y}ᶜ : Set (NNReal × (Fin n → ℝ)))).projection.f (n + 1) d ∈
        (Relative.complex ℤ ({y}ᶜ : Set (NNReal × (Fin n → ℝ)))).cycles (n + 1) := by
      refine (Subcomplex.projection_mem_cycles _).mpr ?_
      change boundary ℤ n d ∈ supportedIn ℤ ({y}ᶜ : Set (NNReal × (Fin n → ℝ))) n
      rw [← hab]
      refine add_mem (supportedComplex_mono
        (show range (modelBoundary n) ⊆ ({y}ᶜ : Set (NNReal × (Fin n → ℝ))) from
          fun p hp h0 => ?_) n hαd)
        (supportedComplex_mono (compl_subset_compl.mpr
          (singleton_subset_iff.mpr (show y ∈ modelSegment n from ⟨rfl, le_rfl⟩))) n hβd)
      rw [mem_singleton_iff] at h0
      rw [← hhA] at hp
      exact hyA (h0 ▸ hp)
    exact (localGenerator_push hh hdc).mpr h4
  have hmg : IsLocalGenerator n (0 : Fin n → ℝ) m := by
    refine model_boundary n d m ?_ hdg
    rw [hm, ← hab, add_sub_cancel_left]
    exact hβd
  have hmc := hmg.choose
  have h5 := (localGenerator_push hκ hmc).mp hmg
  rw [hκ0] at h5
  refine localGenerator_congr ?_ h5
  have h6 : push ℤ κ n m - iterate ℤ k n α ∈ supportedIn ℤ ({a}ᶜ : Set A) n := by
    have hpa : inclBase A ⁻¹' Sᶜ = ({a}ᶜ : Set A) := by
      rw [preimage_compl]
      refine congrArg _ (Subset.antisymm (fun b hb => ?_) ?_)
      · obtain ⟨p, ⟨hp2, -⟩, h7⟩ := hb
        have h8 : p ∈ h ⁻¹' A := by
          change h p ∈ A
          rw [h7]
          exact b.2
        rw [hhA] at h8
        obtain ⟨u, rfl⟩ := h8
        have hu : u = 0 := hp2
        subst hu
        have h9 : (κ 0).1 = b.1 :=
          (DFunLike.congr_fun hhι 0).symm.trans h7
        exact Subtype.ext (h9.symm.trans (congrArg Subtype.val hκ0))
      · rw [singleton_subset_iff]
        refine ⟨modelBoundary n 0, ⟨rfl, zero_le⟩, ?_⟩
        exact (DFunLike.congr_fun hhι 0).trans (congrArg Subtype.val hκ0)
    rw [← hpa]
    refine supportedIn_preimage ℤ (inclBase A) IsEmbedding.subtypeVal _ ?_
    set β' := boundary ℤ n z - push ℤ (inclBase A) n α with hβ'
    have h10 : push ℤ (inclBase A) n (push ℤ κ n m - iterate ℤ k n α) =
        iterate ℤ k n β' - boundary ℤ n s - push ℤ h n βd := by
      have h11 : push ℤ (inclBase A) n (push ℤ κ n m) = push ℤ h n αd := by
        rw [← hm, push_comp, push_comp, hhι]
      have h12 : push ℤ h n αd = iterate ℤ k n (boundary ℤ n z) - boundary ℤ n s -
          push ℤ h n βd := by
        rw [← hbd, ← hab, map_add, add_sub_cancel_right]
      rw [map_sub, h11, h12, hβ', map_sub, iterate_push]
      abel
    rw [h10]
    refine sub_mem (sub_mem (iterate_supported ℤ k
      (supportedComplex_mono (compl_subset_compl.mpr hSK) n hαs)) hsS) ?_
    exact push_supportedIn ℤ h (show MapsTo h (modelSegment n)ᶜ Sᶜ by
      rw [← hpS]
      exact fun p hp => hp) n hβd
  have h13 : α - iterate ℤ k n α ∈ LinearMap.range (boundary ℤ n) ⊔
      supportedIn ℤ ({a}ᶜ : Set A) n := by
    have h14 := iterate_homotopic ℤ k (boundaryPart_relative μ C (K := K) hbc Subset.rfl hαs)
    exact (sup_le_sup_left (fun c hc => supportedComplex_mono
      (compl_subset_compl.mpr (singleton_subset_iff.mpr ha)) n hc :
        supportedIn ℤ Kᶜ n ≤ supportedIn ℤ ({a}ᶜ : Set A) n) _ :
      _ ≤ LinearMap.range (boundary ℤ n) ⊔ supportedIn ℤ ({a}ᶜ : Set A) n) h14
  have e2 : α - push ℤ κ n m = (α - iterate ℤ k n α) - (push ℤ κ n m - iterate ℤ k n α) := by
    abel
  rw [e2]
  exact sub_mem h13 (Submodule.mem_sup_right h6)

def boundaryFamily [ChartedSpace (Fin n → ℝ) A] : OrientationFamily A n where
  chain K hK := boundaryPart μ (C.box K) (C.isCompact_box hK)
  relative _ hK := boundaryPart_relative μ C (C.isCompact_box hK) Subset.rfl
    (boundaryPart_spec μ _ _)
  sub_mem _ _ hK hL hKL := boundaryPart_compare μ C hK (C.isCompact_box hL)
    (image_mono (prod_mono hKL Subset.rfl)) (boundaryPart_spec μ _ _)
  isLocalGenerator _ hK a ha := boundaryPart_generator μ C hK a ha

lemma isRep_boundaryPart [ChartedSpace (Fin n → ℝ) A] {K : Set A} (hK : IsCompact K) {M : Set X}
    (hM : IsCompact M) (hKM : C.box K ⊆ M) :
    IsRep (boundaryFamily μ C) univ K hK (boundaryPart μ M hM) :=
  ⟨mem_supportedIn_univ _, boundaryPart_relative μ C hM hKM (boundaryPart_spec μ M hM),
    boundaryPart_compare μ C hK hM hKM (boundaryPart_spec μ M hM)⟩

end Family

section Absolute

variable {R : Type v} [CommRing R] {π : Type w} [Group π] {E X : Type u} [TopologicalSpace E]
  [TopologicalSpace X] [MulAction π E] [ContinuousConstSMul π E] {f : C(E, X)}
  (hf : IsQuotientCoveringMap f π) {A : Set X} {n p q : ℕ} (μ : FundamentalFamily A n)

variable (R f A) in
def absBoundaries (p : ℕ) : Submodule R (Chains R E p) :=
  LinearMap.range (boundary R p) ⊔ supportedIn R (f ⁻¹' A) p

def AbsSurj (p q : ℕ) (h : p + q = n + 1) : Prop :=
  ∀ c : Chains R E p, IsRelCycle R (f ⁻¹' A) p c →
    ∃ ψ : Chains R E q →ₗ[R] MonoidAlgebra R π, IsEquivariantCochain ψ ∧ IsCocycle ψ ∧
      ∃ (K : Set X) (hK : IsCompact K), Off f K ψ ∧
        c - cap R hf p q h ψ (μ.chain K hK) ∈ absBoundaries R f A p

def AbsInj (p q : ℕ) (h : p + q = n + 1) : Prop :=
  ∀ (ψ : Chains R E q →ₗ[R] MonoidAlgebra R π) (K : Set X) (hK : IsCompact K),
    IsEquivariantCochain ψ → IsCocycle ψ → Off f K ψ →
    cap R hf p q h ψ (μ.chain K hK) ∈ absBoundaries R f A p → Cobound f univ q ψ

omit [MulAction π E] [ContinuousConstSMul π E] in
lemma mem_absBoundaries_of_bounds {c : Chains R E p} (h : Bounds R f univ p c) :
    c ∈ absBoundaries R f A p := by
  obtain ⟨w, -, rfl⟩ := h
  exact Submodule.mem_sup_left (LinearMap.mem_range_self _ _)

lemma cap_abs_congr (h : p + q = n + 1) {ψ : Chains R E q →ₗ[R] MonoidAlgebra R π}
    (hψ : IsEquivariantCochain ψ) (hc : IsCocycle ψ) {K L : Set X} (ho : Off f K ψ)
    (hK : IsCompact K) (hL : IsCompact L) (hKL : K ⊆ L) :
    cap R hf p q h ψ (μ.chain L hL) - cap R hf p q h ψ (μ.chain K hK) ∈
      absBoundaries R f A p := by
  obtain ⟨b, hb, s, hs, he⟩ := Submodule.mem_sup.mp (μ.sub_mem K L hK hL hKL)
  obtain ⟨d, ⟨y, rfl⟩, a, ha, hda⟩ := Submodule.mem_sup.mp hb
  have e : μ.chain L hL = μ.chain K hK + boundary ℤ (n + 1) y + a + s := by
    rw [eq_add_of_sub_eq' he.symm, ← hda]
    abel
  have h1 : cap R hf p q h ψ s = 0 := cap_off hf h ho hs
  rw [e, cap_add_chain, cap_add_chain, cap_add_chain, h1, add_zero, add_assoc,
    add_sub_cancel_left]
  refine add_mem ?_ (Submodule.mem_sup_right (cap_supported hf h ψ ha))
  have h' : p + 1 + q = n + 1 + 1 := by omega
  have e' := baseCap_boundary_succ hf h hψ (intCast R (n + 1 + 1) y)
  rw [hc, baseCap_zero, smul_zero, add_zero, ← intCast_boundary] at e'
  exact Submodule.mem_sup_left ⟨_, e'⟩

variable [T2Space X] (C : Collar A)

omit [T2Space X] in
lemma cap_boundaryFormula (h : p + q = n) (h' : p + 1 + q = n + 1) (h'' : p + (q + 1) = n + 1)
    {θ : Chains R E q →ₗ[R] MonoidAlgebra R π} (hθ : IsEquivariantCochain θ) {M : Set X}
    (hM : IsCompact M) (ho : Off f M θ) {a : Chains ℤ A n}
    (ha : boundary ℤ n (μ.chain M hM) - push ℤ (inclBase A) n a ∈ supportedIn ℤ Mᶜ n) :
    boundary R p (cap R hf (p + 1) q h' θ (μ.chain M hM)) =
      push R (inclTop hf A) p (cap R (restrictCover_covering hf A) p q h
        (θ.comp (push R (inclTop hf A) q)) a) +
          (-1 : R) ^ (p + 1) • cap R hf p (q + 1) h'' (θ.comp (boundary R q)) (μ.chain M hM) := by
  unfold cap
  rw [baseCap_boundary_succ hf h hθ, baseCap_natural hf (restrictCover_covering hf A)
    (inclTop hf A) (inclBase A) (fun _ _ => rfl) (incl_square hf A) h hθ, ← intCast_push,
    ← intCast_boundary]
  congr 1
  have e : boundary ℤ n (μ.chain M hM) = push ℤ (inclBase A) n a +
      (boundary ℤ n (μ.chain M hM) - push ℤ (inclBase A) n a) := by
    rw [add_sub_cancel]
  conv_lhs => rw [e]
  rw [map_add, map_add, baseCap_eq_zero hf h ho (intCast_supported R ha), add_zero]

include C in
theorem absSurj [ChartedSpace (Fin (n + 1) → ℝ) (Aᶜ : Set X)] [ChartedSpace (Fin n → ℝ) A]
    (hA : IsClosed A) (p q : ℕ) (h : p + q = n + 1) : AbsSurj (R := R) hf μ p q h := by
  intro c hc
  cases p with
  | zero =>
    obtain ⟨ψ, hψ, hψc, -, K, hK, ho, hb⟩ := relSurj hf μ hA (C := C) 0 q h c
      (Complex.mem_cycles_zero _ _)
    exact ⟨ψ, hψ, hψc, K, hK, ho, mem_absBoundaries_of_bounds hb⟩
  | succ k =>
    have hkq : k + q = n := by omega
    set ν := boundaryFamily μ C with hν
    have hdA : Dual R (restrictCover_covering hf A) ν univ := dual_univ
    have hinj : ∀ m, Injective (push R (inclTop hf A) m) := fun m =>
      injective_push R _ Subtype.val_injective m
    obtain ⟨e, he⟩ := exists_push_incl hf A (c := boundary R k c) hc
    have hec : e ∈ (singularComplex R (invariantPart hf A)).cycles k := by
      cases k with
      | zero => exact Complex.mem_cycles_zero _ _
      | succ j =>
        change boundary R j e = 0
        refine hinj j ?_
        rw [map_zero, push_boundary, he]
        exact (singularComplex R E).d_sq j c
    obtain ⟨ψA, hψA, hψAc, KA, hKA, -, hoA, z, hz, ⟨w, -, hw⟩⟩ := hdA.surj k q hkq e
      (by rw [preimage_univ]; exact mem_supportedIn_univ _) hec
    set θ := extendCochain hf A ψA with hθ
    have hθe : IsEquivariantCochain θ := extendCochain_equivariant hf A hψA
    have hθA : θ.comp (push R (inclTop hf A) q) = ψA :=
      LinearMap.ext fun x => extendCochain_push hf A ψA x
    have hθo : Off f (inclBase A '' KA) θ := extendCochain_off hf A hoA
    set M := C.box KA with hM
    have hMc : IsCompact M := C.isCompact_box hKA
    have hθM : Off f M θ := hθo.mono (C.subset_box KA)
    have hδA : ∀ x ∈ supportedIn R (f ⁻¹' A) (q + 1), (θ.comp (boundary R q)) x = 0 := by
      intro x hx
      obtain ⟨x₀, rfl⟩ := exists_push_incl hf A hx
      rw [LinearMap.comp_apply, ← push_boundary, hθ, extendCochain_push]
      exact DFunLike.congr_fun hψAc x₀
    have capA : ∀ (M : Set X) (hM : IsCompact M), C.box KA ⊆ M →
        ∃ g, cap R (restrictCover_covering hf A) k q hkq ψA (boundaryPart μ M hM) =
          e + boundary R k g := by
      intro M' hM' hsub
      have hrep := isRep_boundaryPart μ C hKA hM' hsub
      obtain ⟨g, -, hg⟩ := cap_indep (hf := restrictCover_covering hf A) (μ := ν) isOpen_univ
        hkq hψA hψAc (subset_univ _) hoA hrep hz
      refine ⟨g - w, ?_⟩
      rw [map_sub, ← hg, ← hw]
      abel
    have hbk : k + 1 + q = n + 1 := by omega
    have hbk' : k + (q + 1) = n + 1 := by omega
    have hfm := cap_boundaryFormula hf μ hkq hbk hbk' hθe hMc hθM (boundaryPart_spec μ M hMc)
    rw [hθA] at hfm
    obtain ⟨g, hg⟩ := capA M hMc Subset.rfl
    rw [hg, map_add, he, push_boundary] at hfm
    have hδb : Bounds R f univ k
        (cap R hf k (q + 1) hbk' (θ.comp (boundary R q)) (μ.chain M hMc)) := by
      refine ⟨(-1 : R) ^ (k + 1) • (cap R hf (k + 1) q hbk θ (μ.chain M hMc) - c -
        push R (inclTop hf A) (k + 1) g), by rw [preimage_univ]; exact mem_supportedIn_univ _, ?_⟩
      rw [map_smul, map_sub, map_sub, hfm]
      have h0 : ∀ a b d : Chains R E k, a + b + d - a - b = d := fun a b d => by abel
      rw [h0, smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul]
    obtain ⟨χ, hχ, hχθ⟩ := relInj hf μ hA (C := C) k (q + 1) hbk' (θ.comp (boundary R q)) M hMc
      (eq_comp_boundary hθe) (cocycle_comp_boundary θ) hδA hθM.comp_boundary hδb
    set ψ₀ := θ - χ with hψ₀
    have hψ₀e : IsEquivariantCochain ψ₀ := eq_sub hθe hχ.equivariant
    have hψ₀c : IsCocycle ψ₀ := by
      unfold IsCocycle
      rw [hψ₀, LinearMap.sub_comp, ← hχθ, sub_self]
    have hψ₀A : ψ₀.comp (push R (inclTop hf A) q) = ψA := by
      refine LinearMap.ext fun x => ?_
      have h0 : χ (push R (inclTop hf A) q x) = 0 := hχ.vanishes _
        (push_supportedIn R (inclTop hf A) (A := univ) (fun y _ => y.2) q
          (mem_supportedIn_univ x))
      change θ (push R (inclTop hf A) q x) - χ (push R (inclTop hf A) q x) = ψA x
      rw [h0, sub_zero, hθ, extendCochain_push]
    obtain ⟨Kχ, hKχ, hχo⟩ := hχ.compact
    set M' := M ∪ Kχ with hM'
    have hM'c : IsCompact M' := hMc.union hKχ
    have hψ₀o : Off f M' ψ₀ :=
      (hθM.mono subset_union_left).sub (hχo.mono subset_union_right)
    have hfm' := cap_boundaryFormula hf μ hkq hbk hbk' hψ₀e hM'c hψ₀o
      (boundaryPart_spec μ M' hM'c)
    obtain ⟨g', hg'⟩ := capA M' hM'c subset_union_left
    rw [hψ₀A, hg', hψ₀c, baseCap_zero hf hbk' |> fun h0 => show
      cap R hf k (q + 1) hbk' (0 : Chains R E (q + 1) →ₗ[R] MonoidAlgebra R π) (μ.chain M' hM'c) = 0
      from h0 _, smul_zero, add_zero, map_add, he, push_boundary] at hfm'
    set c' := c - cap R hf (k + 1) q hbk ψ₀ (μ.chain M' hM'c) +
      push R (inclTop hf A) (k + 1) g' with hc'
    have hc'c : c' ∈ (singularComplex R E).cycles (k + 1) := by
      change boundary R k c' = 0
      rw [hc', map_add, map_sub, hfm']
      abel
    obtain ⟨ψ₁, hψ₁, hψ₁c, -, K₁, hK₁, hψ₁o, hb₁⟩ := relSurj hf μ hA (C := C) (k + 1) q hbk c' hc'c
    set K := M' ∪ K₁ with hK
    have hKc : IsCompact K := hM'c.union hK₁
    refine ⟨ψ₀ + ψ₁, eq_add hψ₀e hψ₁, cocycle_add hψ₀c hψ₁c, K, hKc,
      (hψ₀o.mono subset_union_left).add (hψ₁o.mono subset_union_right), ?_⟩
    have i0 := cap_abs_congr hf μ hbk hψ₀e hψ₀c hψ₀o hM'c hKc subset_union_left
    have i1 := cap_abs_congr hf μ hbk hψ₁ hψ₁c hψ₁o hK₁ hKc subset_union_right
    have hg'm : push R (inclTop hf A) (k + 1) g' ∈ absBoundaries R f A (k + 1) :=
      Submodule.mem_sup_right (push_supportedIn R (inclTop hf A) (A := univ) (fun y _ => y.2) _
        (mem_supportedIn_univ g'))
    have e1 : c - cap R hf (k + 1) q h (ψ₀ + ψ₁) (μ.chain K hKc) =
        (c' - cap R hf (k + 1) q hbk ψ₁ (μ.chain K₁ hK₁)) -
          (cap R hf (k + 1) q hbk ψ₁ (μ.chain K hKc) -
            cap R hf (k + 1) q hbk ψ₁ (μ.chain K₁ hK₁)) -
          (cap R hf (k + 1) q hbk ψ₀ (μ.chain K hKc) -
            cap R hf (k + 1) q hbk ψ₀ (μ.chain M' hM'c)) -
          push R (inclTop hf A) (k + 1) g' := by
      rw [cap_add, hc']
      abel
    rw [e1]
    exact sub_mem (sub_mem (sub_mem (mem_absBoundaries_of_bounds hb₁) i1) i0) hg'm

include C in
theorem absInj [ChartedSpace (Fin (n + 1) → ℝ) (Aᶜ : Set X)] [ChartedSpace (Fin n → ℝ) A]
    (hA : IsClosed A) (p q : ℕ) (h : p + q = n + 1) : AbsInj (R := R) hf μ p q h := by
  intro ψ K hK hψ hψc ho hb
  set ν := boundaryFamily μ C with hν
  have hdA : Dual R (restrictCover_covering hf A) ν univ := dual_univ
  have hinj : ∀ m, Injective (push R (inclTop hf A) m) := fun m =>
    injective_push R _ Subtype.val_injective m
  have hιA : ∀ (m : ℕ) (x : Chains R (invariantPart hf A) m),
      push R (inclTop hf A) m x ∈ supportedIn R (f ⁻¹' A) m := fun m x =>
    push_supportedIn R (inclTop hf A) (A := univ) (fun y _ => y.2) m (mem_supportedIn_univ x)
  set ψA := ψ.comp (push R (inclTop hf A) q) with hψAd
  have hψAe : IsEquivariantCochain ψA :=
    equivariant_comp_push (inclTop hf A) (fun _ _ => rfl) hψ
  have hψAc : IsCocycle ψA := by
    refine LinearMap.ext fun x => ?_
    change ψ (push R (inclTop hf A) q (boundary R q x)) = 0
    rw [push_boundary]
    exact DFunLike.congr_fun hψc _
  set KA := inclBase A ⁻¹' K with hKAd
  have hKA : IsCompact KA := hA.isClosedEmbedding_subtypeVal.isCompact_preimage hK
  have hψAo : Off (restrictCover hf A) KA ψA := fun x hx =>
    ho _ (push_supportedIn R (inclTop hf A) (A := restrictCover hf A ⁻¹' KAᶜ)
      (fun y hy => hy) q hx)
  set M := K ∪ C.box KA with hM
  have hMc : IsCompact M := hK.union (C.isCompact_box hKA)
  have hboxM : C.box KA ⊆ M := subset_union_right
  have hoM : Off f M ψ := ho.mono subset_union_left
  have hbM : cap R hf p q h ψ (μ.chain M hMc) ∈ absBoundaries R f A p := by
    have := add_mem (cap_abs_congr hf μ h hψ hψc ho hK hMc subset_union_left) hb
    rwa [sub_add_cancel] at this
  have hrep := isRep_boundaryPart μ C hKA hMc hboxM
  have step1 : Cobound (restrictCover hf A) univ q ψA := by
    cases p with
    | zero =>
      exact hdA.van q (by omega) ψA ⟨hψAe, KA, hKA, subset_univ _, hψAo⟩ hψAc
    | succ k =>
      have hkq : k + q = n := by omega
      have hfm := cap_boundaryFormula hf μ (p := k) hkq h (by omega) hψ hMc hoM
        (boundaryPart_spec μ M hMc)
      rw [hψc, show cap R hf k (q + 1) (by omega)
        (0 : Chains R E (q + 1) →ₗ[R] MonoidAlgebra R π) (μ.chain M hMc) = 0 from
          baseCap_zero hf _ _, smul_zero, add_zero] at hfm
      obtain ⟨u, ⟨w, rfl⟩, t, ht, hut⟩ := Submodule.mem_sup.mp hbM
      obtain ⟨d, hd⟩ := exists_push_incl hf A ht
      rw [← hut, map_add, show boundary R k (boundary R (k + 1) w) = 0 from
        (singularComplex R E).d_sq k w, zero_add, ← hd, ← push_boundary] at hfm
      have h0 := hinj k hfm
      exact hdA.inj k q hkq ψA KA hKA (subset_univ _) hψAe hψAc hψAo _ hrep
        ⟨d, by rw [preimage_univ]; exact mem_supportedIn_univ _, h0.symm⟩
  have step2 : ∃ (ψ' : Chains R E q →ₗ[R] MonoidAlgebra R π) (M' : Set X) (hM' : IsCompact M'),
      M ⊆ M' ∧ IsEquivariantCochain ψ' ∧ IsCocycle ψ' ∧
      (∀ x ∈ supportedIn R (f ⁻¹' A) q, ψ' x = 0) ∧ Off f M' ψ' ∧
      cap R hf p q h ψ' (μ.chain M' hM') ∈ absBoundaries R f A p ∧
      ∀ χ : Chains R E q →ₗ[R] MonoidAlgebra R π, Cobound f univ q χ → ψ' = χ →
        Cobound f univ q ψ := by
    cases q with
    | zero =>
      have h0 : ψA = 0 := step1
      refine ⟨ψ, M, hMc, Subset.rfl, hψ, hψc, fun x hx => ?_, hoM, hbM, fun χ hχ e => e ▸ hχ⟩
      obtain ⟨x₀, rfl⟩ := exists_push_incl hf A hx
      exact DFunLike.congr_fun h0 x₀
    | succ k =>
      obtain ⟨a, ⟨ha, Ka, hKa, -, hao⟩, hψa⟩ := step1
      set θ := extendCochain hf A a with hθ
      have hθe : IsEquivariantCochain θ := extendCochain_equivariant hf A ha
      have hθo : Off f (inclBase A '' Ka) θ := extendCochain_off hf A hao
      set M' := M ∪ inclBase A '' Ka with hM'
      have hM'c : IsCompact M' := hMc.union (hKa.image (inclBase A).continuous)
      have hθM : Off f M' θ := hθo.mono subset_union_right
      have hθA : θ.comp (push R (inclTop hf A) k) = a :=
        LinearMap.ext fun x => extendCochain_push hf A a x
      have hpk : p + k = n := by omega
      have hpk' : p + 1 + k = n + 1 := by omega
      have hfm := cap_boundaryFormula hf μ hpk hpk' h hθe hM'c hθM
        (boundaryPart_spec μ M' hM'c)
      rw [hθA] at hfm
      have hδθ : cap R hf p (k + 1) h (θ.comp (boundary R k)) (μ.chain M' hM'c) ∈
          absBoundaries R f A p := by
        have e1 : cap R hf p (k + 1) h (θ.comp (boundary R k)) (μ.chain M' hM'c) =
            (-1 : R) ^ (p + 1) • (boundary R p (cap R hf (p + 1) k hpk' θ (μ.chain M' hM'c)) -
              push R (inclTop hf A) p (cap R (restrictCover_covering hf A) p k hpk a
                (boundaryPart μ M' hM'c))) := by
          rw [hfm, add_sub_cancel_left, smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow,
            one_smul]
        rw [e1]
        exact Submodule.smul_mem _ _ (sub_mem
          (Submodule.mem_sup_left (LinearMap.mem_range_self _ _))
          (Submodule.mem_sup_right (hιA _ _)))
      refine ⟨ψ - θ.comp (boundary R k), M', hM'c, subset_union_left,
        eq_sub hψ (eq_comp_boundary hθe), cocycle_sub hψc (cocycle_comp_boundary θ),
        fun x hx => ?_, (hoM.mono subset_union_left).sub hθM.comp_boundary, ?_, fun χ hχ e => ?_⟩
      · obtain ⟨x₀, rfl⟩ := exists_push_incl hf A hx
        change ψ (push R (inclTop hf A) (k + 1) x₀) -
          θ (boundary R k (push R (inclTop hf A) (k + 1) x₀)) = 0
        rw [← push_boundary, hθ, extendCochain_push]
        exact sub_eq_zero.mpr (DFunLike.congr_fun hψa x₀)
      · rw [cap_sub]
        refine sub_mem ?_ hδθ
        have := add_mem (cap_abs_congr hf μ h hψ hψc hoM hMc hM'c subset_union_left) hbM
        rwa [sub_add_cancel] at this
      · obtain ⟨b, ⟨hb', Kb, hKb, -, hbo⟩, hχb⟩ := hχ
        refine ⟨b + θ, ⟨eq_add hb' hθe, Kb ∪ inclBase A '' Ka,
          hKb.union (hKa.image (inclBase A).continuous), subset_univ _,
          (hbo.mono subset_union_left).add (hθo.mono subset_union_right)⟩, ?_⟩
        rw [LinearMap.add_comp, ← hχb, ← e, sub_add_cancel]
  obtain ⟨ψ', M', hM', -, hψ'e, hψ'c, hψ'A, hψ'o, hψ'b, finish⟩ := step2
  have hcyc := cap_rel_cycle hf μ h hψ'e hψ'c hψ'A hM' hψ'o
  obtain ⟨u, ⟨w, rfl⟩, t, ht, hut⟩ := Submodule.mem_sup.mp hψ'b
  obtain ⟨d, hd⟩ := exists_push_incl hf A ht
  have hdc : d ∈ (singularComplex R (invariantPart hf A)).cycles p := by
    cases p with
    | zero => exact Complex.mem_cycles_zero _ _
    | succ j =>
      change boundary R j d = 0
      refine hinj j ?_
      have h0 : boundary R j (cap R hf (j + 1) q h ψ' (μ.chain M' hM')) = 0 := hcyc
      rw [← hut, map_add, show boundary R j (boundary R (j + 1) w) = 0 from
        (singularComplex R E).d_sq j w, zero_add, ← hd, ← push_boundary] at h0
      rw [map_zero]
      exact h0
  cases q with
  | zero =>
    obtain ⟨g, -, hg⟩ := hdA.vanHo p (by omega) d
      (by rw [preimage_univ]; exact mem_supportedIn_univ _) hdc
    have hbd : Bounds R f univ p (cap R hf p 0 h ψ' (μ.chain M' hM')) := by
      refine ⟨w + push R (inclTop hf A) (p + 1) g,
        by rw [preimage_univ]; exact mem_supportedIn_univ _, ?_⟩
      rw [← hut, map_add, ← hd, hg, push_boundary]
    have h0 : ψ' = 0 := relInj hf μ hA (C := C) p 0 h ψ' M' hM' hψ'e hψ'c hψ'A hψ'o hbd
    exact finish 0 rfl h0
  | succ k =>
    have hpk : p + k = n := by omega
    have hpk' : p + 1 + k = n + 1 := by omega
    obtain ⟨β, hβ, hβc, Kβ, hKβ, -, hβo, z, hz, ⟨g, -, hg⟩⟩ := hdA.surj p k hpk d
      (by rw [preimage_univ]; exact mem_supportedIn_univ _) hdc
    set θ := extendCochain hf A β with hθ
    have hθe : IsEquivariantCochain θ := extendCochain_equivariant hf A hβ
    have hθo : Off f (inclBase A '' Kβ) θ := extendCochain_off hf A hβo
    have hθA : θ.comp (push R (inclTop hf A) k) = β :=
      LinearMap.ext fun x => extendCochain_push hf A β x
    set M'' := M' ∪ C.box Kβ with hM''
    have hM''c : IsCompact M'' := hM'.union (C.isCompact_box hKβ)
    have hθM : Off f M'' θ := hθo.mono ((C.subset_box Kβ).trans subset_union_right)
    have hrep' := isRep_boundaryPart μ C hKβ hM''c subset_union_right
    obtain ⟨g', -, hg'⟩ := cap_indep (hf := restrictCover_covering hf A) (μ := ν) isOpen_univ
      hpk hβ hβc (subset_univ _) hβo hrep' hz
    have hfm := cap_boundaryFormula hf μ hpk hpk' h hθe hM''c hθM
      (boundaryPart_spec μ M'' hM''c)
    rw [hθA] at hfm
    have hcapA : cap R (restrictCover_covering hf A) p k hpk β (boundaryPart μ M'' hM''c) =
        d + boundary R p (g' - g) := by
      rw [map_sub, ← hg', ← hg]
      abel
    rw [hcapA, map_add, push_boundary] at hfm
    set ε : R := (-1) ^ p with hε
    have hε2 : ε * ε = 1 := by rw [hε, ← mul_pow, neg_one_mul, neg_neg, one_pow]
    set ψ'' := ψ' - ε • θ.comp (boundary R k) with hψ''
    have hψ''e : IsEquivariantCochain ψ'' := eq_sub hψ'e (eq_smul (eq_comp_boundary hθe) ε)
    have hψ''c : IsCocycle ψ'' :=
      cocycle_sub hψ'c (cocycle_smul (cocycle_comp_boundary θ) ε)
    have hδθA : ∀ x ∈ supportedIn R (f ⁻¹' A) (k + 1), (θ.comp (boundary R k)) x = 0 := by
      intro x hx
      obtain ⟨x₀, rfl⟩ := exists_push_incl hf A hx
      rw [LinearMap.comp_apply, ← push_boundary, hθ, extendCochain_push]
      exact DFunLike.congr_fun hβc x₀
    have hψ''A : ∀ x ∈ supportedIn R (f ⁻¹' A) (k + 1), ψ'' x = 0 := fun x hx => by
      rw [hψ'', LinearMap.sub_apply, LinearMap.smul_apply, hψ'A x hx, hδθA x hx, smul_zero,
        sub_zero]
    have hψ''o : Off f M'' ψ'' :=
      (hψ'o.mono subset_union_left).sub (hθM.comp_boundary.smul ε)
    have hbd : Bounds R f univ p (cap R hf p (k + 1) h ψ'' (μ.chain M'' hM''c)) := by
      have i1 := cap_congr hf h hψ'e hψ'c hψ'A hψ'o (μ.sub_mem M' M'' hM' hM''c subset_union_left)
      have i2 : Bounds R f univ p (cap R hf p (k + 1) h ψ' (μ.chain M' hM') -
          push R (inclTop hf A) p d) := by
        refine ⟨w, by rw [preimage_univ]; exact mem_supportedIn_univ _, ?_⟩
        rw [← hut, hd, add_sub_cancel_right]
      have i3 : Bounds R f univ p (push R (inclTop hf A) p d -
          ε • cap R hf p (k + 1) h (θ.comp (boundary R k)) (μ.chain M'' hM''c)) := by
        refine ⟨cap R hf (p + 1) k hpk' θ (μ.chain M'' hM''c) -
          push R (inclTop hf A) (p + 1) (g' - g),
          by rw [preimage_univ]; exact mem_supportedIn_univ _, ?_⟩
        rw [map_sub, hfm, pow_succ, mul_neg_one, ← hε, neg_smul]
        abel
      have := (i1.add i2).add i3
      have e1 : cap R hf p (k + 1) h ψ'' (μ.chain M'' hM''c) =
          (cap R hf p (k + 1) h ψ' (μ.chain M'' hM''c) -
              cap R hf p (k + 1) h ψ' (μ.chain M' hM')) +
            (cap R hf p (k + 1) h ψ' (μ.chain M' hM') - push R (inclTop hf A) p d) +
            (push R (inclTop hf A) p d -
              ε • cap R hf p (k + 1) h (θ.comp (boundary R k)) (μ.chain M'' hM''c)) := by
        rw [hψ'', cap_sub, cap_smul]
        abel
      rw [e1]
      exact this
    obtain ⟨χ, hχ, hχe⟩ := relInj hf μ hA (C := C) p (k + 1) h ψ'' M'' hM''c hψ''e hψ''c hψ''A hψ''o hbd
    refine finish (χ.comp (boundary R k) + ε • θ.comp (boundary R k)) ?_ ?_
    · obtain ⟨Kχ, hKχ, hχo⟩ := hχ.compact
      refine ⟨χ + ε • θ, ⟨eq_add hχ.equivariant (eq_smul hθe ε), Kχ ∪ inclBase A '' Kβ,
        hKχ.union (hKβ.image (inclBase A).continuous), subset_univ _,
        (hχo.mono subset_union_left).add ((hθo.mono subset_union_right).smul ε)⟩, ?_⟩
      rw [LinearMap.add_comp, LinearMap.smul_comp]
    · rw [← hχe, hψ'', sub_add_cancel]

end Absolute

end Novikov.LefschetzDuality
