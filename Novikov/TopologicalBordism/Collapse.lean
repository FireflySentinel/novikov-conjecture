module

public import Novikov.TopologicalBordism.Thom.Suspension
public import Novikov.TopologicalBordism.ThomTransversality
public import Novikov.Microbundle.Statements
public import Novikov.Microbundle.KisterMazur
public import Novikov.TopologicalBordism.LocalDegree
public import OAI.GeometricTopology.InvarianceOfDomain.Embeddings

@[expose] public section

noncomputable section

open Set Topology

namespace Novikov

open MicrobundleThomSpace TopologicalMicrobundle

section Collapse

variable {Y B E H : Type*} [TopologicalSpace Y] [TopologicalSpace B] [TopologicalSpace E]
  [TopologicalSpace H] [Zero H] (ξ : TopologicalMicrobundle B E H)

open Classical in
def collapseMap (U : Set Y) (q : U → E) (y : Y) : MicrobundleThomSpace ξ :=
  if h : y ∈ U then of ξ (q ⟨y, h⟩) else infinity ξ

omit [TopologicalSpace Y] in
theorem collapseMap_of_mem {U : Set Y} (q : U → E) (y : U) :
    collapseMap ξ U q y = of ξ (q y) := dite_eq_left y.property

omit [TopologicalSpace Y] in
theorem collapseMap_of_notMem {U : Set Y} (q : U → E) {y : Y} (hy : y ∉ U) :
    collapseMap ξ U q y = infinity ξ := dite_eq_right hy

theorem continuous_collapseMap [T2Space Y] {U : Set Y} (hU : IsOpen U) {q : U → E}
    (hq : Continuous q)
    (hproper : ∀ A : Set E, IsClosed A → ProperOver ξ A → IsCompact (Subtype.val '' (q ⁻¹' A))) :
    Continuous (collapseMap ξ U q) := by
  refine continuous_def.mpr fun W hW => ?_
  have e : collapseMap ξ U q ⁻¹' W ∩ U = Subtype.val '' (q ⁻¹' (of ξ ⁻¹' W)) := by
    ext y
    constructor
    · rintro ⟨h, hy⟩
      rw [mem_preimage, collapseMap_of_mem ξ q ⟨y, hy⟩] at h
      exact ⟨⟨y, hy⟩, h, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      refine ⟨?_, z.property⟩
      rw [mem_preimage, collapseMap_of_mem]
      exact hz
  have hopen : IsOpen (Subtype.val '' (q ⁻¹' (of ξ ⁻¹' W))) :=
    hU.isOpenMap_subtype_val _ (hW.1.preimage hq)
  by_cases hinf : infinity ξ ∈ W
  · have hc := hproper (of ξ ⁻¹' W)ᶜ hW.1.isClosed_compl (hW.2 hinf)
    have e' : (collapseMap ξ U q ⁻¹' W)ᶜ = Subtype.val '' (q ⁻¹' (of ξ ⁻¹' W)ᶜ) := by
      ext y
      by_cases hy : y ∈ U
      · constructor
        · intro h
          rw [mem_compl_iff, mem_preimage, collapseMap_of_mem ξ q ⟨y, hy⟩] at h
          exact ⟨⟨y, hy⟩, h, rfl⟩
        · rintro ⟨z, hz, rfl⟩
          rw [mem_compl_iff, mem_preimage, collapseMap_of_mem]
          exact hz
      · constructor
        · intro h
          refine (h ?_).elim
          rw [mem_preimage, collapseMap_of_notMem ξ q hy]
          exact hinf
        · rintro ⟨z, -, rfl⟩
          exact (hy z.property).elim
    rw [← isClosed_compl_iff, e']
    exact hc.isClosed
  · have e' : collapseMap ξ U q ⁻¹' W = Subtype.val '' (q ⁻¹' (of ξ ⁻¹' W)) := by
      rw [← e]
      refine (inter_eq_left.mpr fun y h => ?_).symm
      by_contra hy
      rw [mem_preimage, collapseMap_of_notMem ξ q hy] at h
      exact hinf h
    rw [e']
    exact hopen

end Collapse

section Pullback

variable {M B E H X : Type*} [TopologicalSpace M] [TopologicalSpace B] [TopologicalSpace E]
  [TopologicalSpace H] [Zero H] [TopologicalSpace X] (ξ : TopologicalMicrobundle B E H)

abbrev PullbackTotal (φ : C(M, B)) := {z : M × E // φ z.1 = ξ.projection z.2}

theorem isCompact_pullback_preimage [CompactSpace M] [T2Space M] {k : ℕ}
    (ξ : TopologicalMicrobundle B E (Fin k → ℝ)) (Uξ : ξ.EuclideanBundleNeighborhood)
    (hUξ : Uξ.total = univ) (φ : C(M, B)) (f : C(M, X)) {A : Set (E × X)} (hA : IsClosed A)
    (hp : ProperOver (ξ.prodSpace X) A) :
    IsCompact ((fun z : PullbackTotal ξ φ => (z.1.2, f z.1.1)) ⁻¹' A) := by
  set P := (fun z : PullbackTotal ξ φ => (z.1.2, f z.1.1)) ⁻¹' A with hP
  have hloc (m₀ : M) : ∃ K ∈ 𝓝 m₀, IsCompact K ∧
      IsCompact (P ∩ (fun z => z.1.1) ⁻¹' K) := by
    obtain ⟨V, ψ, hb, hV, hs, ht, hψp, -⟩ := Uξ.locallyTrivial (φ m₀)
    rw [hUξ, univ_inter] at ht
    obtain ⟨K, hK, hKV, hKc⟩ := local_compact_nhds
      ((hV.preimage φ.continuous).mem_nhds hb)
    refine ⟨K, hK, hKc, ?_⟩
    have hQ : IsCompact (Subtype.val '' (A.domRestrict (ξ.prodSpace X).projection ⁻¹'
        (φ '' K) ×ˢ (f '' K))) :=
      (hp.isCompact_preimage ((hKc.image φ.continuous).prod
        (hKc.image f.continuous))).image continuous_subtype_val
    set Q := Subtype.val '' (A.domRestrict (ξ.prodSpace X).projection ⁻¹'
      (φ '' K) ×ˢ (f '' K)) with hQdef
    have hQt : ∀ e ∈ Prod.fst '' Q, e ∈ ψ.target := by
      rintro _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩
      obtain ⟨m, hm, e⟩ := hq.1
      rw [ht]
      change ξ.projection q.1.1 ∈ V
      rw [show ξ.projection q.1.1 = φ m from e.symm]
      exact hKV hm
    have hC : IsCompact (ψ.symm '' (Prod.fst '' Q)) :=
      (hQ.image continuous_fst).image_of_continuousOn (ψ.continuousOn_symm.mono hQt)
    have hV' (m : K) : φ m.1 ∈ V := hKV m.2
    have hsrc (w : K × (Fin k → ℝ)) : (φ w.1.1, w.2) ∈ ψ.source := by
      rw [hs]
      exact ⟨hV' w.1, mem_univ _⟩
    let g : K × (Fin k → ℝ) → PullbackTotal ξ φ := fun w =>
      ⟨(w.1.1, ψ (φ w.1.1, w.2)), (hψp _ (hsrc w)).symm⟩
    have hgc : Continuous g :=
      ((continuous_subtype_val.comp continuous_fst).prodMk
        (ψ.continuousOn.comp_continuous ((φ.continuous.comp
          (continuous_subtype_val.comp continuous_fst)).prodMk continuous_snd) hsrc)).subtype_mk _
    have : CompactSpace K := isCompact_iff_compactSpace.mp hKc
    have hD : IsCompact (g ⁻¹' P ∩ univ ×ˢ (Prod.snd '' (ψ.symm '' (Prod.fst '' Q)))) :=
      (isCompact_univ.prod (hC.image continuous_snd)).inter_left
        (hA.preimage (((continuous_snd.comp continuous_subtype_val).prodMk
          (f.continuous.comp (continuous_fst.comp continuous_subtype_val))).comp hgc))
    have e : P ∩ (fun z => z.1.1) ⁻¹' K =
        g '' (g ⁻¹' P ∩ univ ×ˢ (Prod.snd '' (ψ.symm '' (Prod.fst '' Q)))) := by
      ext z
      constructor
      · rintro ⟨hz, hzK⟩
        have hzV : ξ.projection z.1.2 ∈ V := by
          rw [← z.2]
          exact hKV hzK
        have hzt : z.1.2 ∈ ψ.target := by
          rw [ht]
          exact hzV
        have h1 : (ψ.symm z.1.2).1 = φ z.1.1 := by
          rw [z.2, ← hψp _ (ψ.map_target hzt), ψ.right_inv hzt]
        have h2 : g (⟨z.1.1, hzK⟩, (ψ.symm z.1.2).2) = z := by
          refine Subtype.ext (Prod.ext rfl ?_)
          change ψ (φ z.1.1, (ψ.symm z.1.2).2) = z.1.2
          rw [← h1]
          exact ψ.right_inv hzt
        refine ⟨(⟨z.1.1, hzK⟩, (ψ.symm z.1.2).2), ⟨?_, mem_univ _, ?_⟩, h2⟩
        · change g _ ∈ P
          rw [h2]
          exact hz
        · refine ⟨ψ.symm z.1.2, ⟨z.1.2, ⟨(z.1.2, f z.1.1), ?_, rfl⟩, rfl⟩, rfl⟩
          refine ⟨⟨(z.1.2, f z.1.1), hz⟩, ?_, rfl⟩
          exact ⟨⟨z.1.1, hzK, z.2⟩, mem_image_of_mem _ hzK⟩
      · rintro ⟨w, ⟨hw, -⟩, rfl⟩
        exact ⟨hw, w.1.2⟩
    rw [e]
    exact hD.image hgc
  choose K hK hKc hcomp using hloc
  obtain ⟨t, -, ht⟩ := isCompact_univ.elim_nhds_subcover K (fun m _ => hK m)
  have e : P = ⋃ m ∈ t, P ∩ (fun z => z.1.1) ⁻¹' K m := by
    ext z
    constructor
    · intro hz
      obtain ⟨m, hm, h⟩ := mem_iUnion₂.mp (ht (mem_univ z.1.1))
      exact mem_iUnion₂.mpr ⟨m, hm, hz, h⟩
    · intro hz
      obtain ⟨m, -, h⟩ := mem_iUnion₂.mp hz
      exact h.1
  rw [e]
  exact t.isCompact_biUnion fun m _ => hcomp m

end Pullback

theorem isOpen_image_of_fibered_injective {M : Type*} [TopologicalSpace M]
    {d k : ℕ} [ChartedSpace (Fin d → ℝ) M]
    (g : M × (Fin k → ℝ) → M × (Fin k → ℝ)) {S : Set (M × (Fin k → ℝ))} (hS : IsOpen S)
    (hg : ContinuousOn g S) (hfst : ∀ z ∈ S, (g z).1 = z.1) (hinj : InjOn g S) :
    IsOpen (g '' S) := by
  refine isOpen_iff_mem_nhds.mpr ?_
  rintro _ ⟨z, hz, rfl⟩
  let c := chartAt (Fin d → ℝ) z.1
  let C : OpenPartialHomeomorph (M × (Fin k → ℝ)) ((Fin d → ℝ) × (Fin k → ℝ)) :=
    c.prod (OpenPartialHomeomorph.refl _)
  let W : Set ((Fin d → ℝ) × (Fin k → ℝ)) :=
    C.target ∩ C.symm ⁻¹' (S ∩ g ⁻¹' C.source)
  have hSg : IsOpen (S ∩ g ⁻¹' C.source) := hg.isOpen_inter_preimage hS C.open_source
  have hW : IsOpen W := C.isOpen_inter_preimage_symm hSg
  let G : (Fin d → ℝ) × (Fin k → ℝ) → (Fin d → ℝ) × (Fin k → ℝ) := fun w => C (g (C.symm w))
  have hGc : ContinuousOn G W := by
    refine C.continuousOn.comp (hg.comp (C.continuousOn_symm.mono inter_subset_left)
      fun w hw => hw.2.1) fun w hw => hw.2.2
  have hGi : InjOn G W := by
    intro a ha b hb h
    have h' := C.injOn ha.2.2 hb.2.2 h
    have h'' := hinj ha.2.1 hb.2.1 h'
    rw [← C.right_inv ha.1, ← C.right_inv hb.1, h'']
  have hGo := OAI.GeometricTopology.InvarianceOfDomain.open_eqdim rfl hGc hGi hW
  have hzC : z ∈ C.source := ⟨mem_chart_source _ _, mem_univ _⟩
  have hgzC : g z ∈ C.source := by
    refine ⟨?_, mem_univ _⟩
    rw [hfst z hz]
    exact mem_chart_source _ _
  have hzW : C z ∈ W := by
    refine ⟨C.map_source hzC, ?_⟩
    rw [mem_preimage, C.left_inv hzC]
    exact ⟨hz, hgzC⟩
  have hGz : G (C z) = C (g z) := by
    change C (g (C.symm (C z))) = C (g z)
    rw [C.left_inv hzC]
  have hmem : C.source ∩ C ⁻¹' (G '' W) ∈ 𝓝 (g z) :=
    (C.isOpen_inter_preimage hGo).mem_nhds ⟨hgzC, C z, hzW, hGz⟩
  refine Filter.mem_of_superset hmem ?_
  rintro y ⟨hy, w, hw, hwy⟩
  refine ⟨C.symm w, hw.2.1, ?_⟩
  exact C.injOn hw.2.2 hy hwy

section PullbackChart

variable {M B Eγ : Type*} [TopologicalSpace M] [TopologicalSpace B] [TopologicalSpace Eγ]
  {k : ℕ} (γ : TopologicalMicrobundle B Eγ (Fin k → ℝ)) (φ : C(M, B))

open Classical in
def pullbackChart {V : Set B} (hV : IsOpen V)
    (ψ : OpenPartialHomeomorph (B × (Fin k → ℝ)) Eγ) (hψs : ψ.source = V ×ˢ univ)
    (hψt : ψ.target = γ.projection ⁻¹' V) (hψp : ∀ z ∈ ψ.source, γ.projection (ψ z) = z.1) :
    OpenPartialHomeomorph (M × (Fin k → ℝ)) (PullbackTotal γ φ) where
  toFun w := if h : φ w.1 ∈ V then
      ⟨(w.1, ψ (φ w.1, w.2)), (hψp (φ w.1, w.2) (by rw [hψs]; exact ⟨h, mem_univ _⟩)).symm⟩
    else ⟨(w.1, γ.sectionMap (φ w.1)), (γ.projection_section _).symm⟩
  invFun z := (z.1.1, (ψ.symm z.1.2).2)
  source := (φ ⁻¹' V) ×ˢ univ
  target := {z | φ z.1.1 ∈ V}
  map_source' w hw := by
    have h : φ w.1 ∈ V := hw.1
    rw [dite_eq_left h]
    exact h
  map_target' z hz := ⟨hz, mem_univ _⟩
  left_inv' w hw := by
    have h : φ w.1 ∈ V := hw.1
    have hs : (φ w.1, w.2) ∈ ψ.source := hψs ▸ ⟨h, mem_univ _⟩
    rw [dite_eq_left h]
    change (w.1, (ψ.symm (ψ (φ w.1, w.2))).2) = w
    rw [ψ.left_inv hs]
  right_inv' z hz := by
    have h : φ z.1.1 ∈ V := hz
    have ht : z.1.2 ∈ ψ.target := by
      rw [hψt]
      change γ.projection z.1.2 ∈ V
      rw [← z.2]
      exact h
    have h1 : (ψ.symm z.1.2).1 = φ z.1.1 := by
      rw [z.2, ← hψp _ (ψ.map_target ht), ψ.right_inv ht]
    have h2 : ψ (φ z.1.1, (ψ.symm z.1.2).2) = z.1.2 := by
      rw [← h1]
      exact ψ.right_inv ht
    rw [dite_eq_left h]
    exact Subtype.ext (Prod.ext rfl h2)
  open_source := (hV.preimage φ.continuous).prod isOpen_univ
  open_target := hV.preimage (φ.continuous.comp (continuous_fst.comp continuous_subtype_val))
  continuousOn_toFun := by
    rw [continuousOn_iff_continuous_domRestrict]
    have e : domRestrict ((φ ⁻¹' V) ×ˢ (univ : Set (Fin k → ℝ)))
        (fun w : M × (Fin k → ℝ) => if h : φ w.1 ∈ V then
          (⟨(w.1, ψ (φ w.1, w.2)), (hψp (φ w.1, w.2) (by rw [hψs]; exact ⟨h, mem_univ _⟩)).symm⟩ : PullbackTotal γ φ)
        else ⟨(w.1, γ.sectionMap (φ w.1)), (γ.projection_section _).symm⟩) =
        fun w => ⟨(w.1.1, ψ (φ w.1.1, w.1.2)),
          (hψp (φ w.1.1, w.1.2) (by rw [hψs]; exact ⟨w.2.1, mem_univ _⟩)).symm⟩ := by
      funext w
      exact dite_eq_left w.2.1
    rw [e]
    refine Continuous.subtype_mk ((continuous_fst.comp continuous_subtype_val).prodMk ?_) _
    exact ψ.continuousOn.comp_continuous
      ((φ.continuous.comp (continuous_fst.comp continuous_subtype_val)).prodMk
        (continuous_snd.comp continuous_subtype_val))
      fun w => by
        rw [hψs]
        exact ⟨w.2.1, mem_univ _⟩
  continuousOn_invFun := by
    refine (continuous_fst.comp continuous_subtype_val).continuousOn.prodMk
      (continuous_snd.comp_continuousOn ?_)
    refine ψ.continuousOn_symm.comp
      (continuous_snd.comp continuous_subtype_val).continuousOn fun z hz => ?_
    rw [hψt]
    change γ.projection z.1.2 ∈ V
    rw [← z.2]
    exact hz

theorem pullbackChart_apply {V : Set B} (hV : IsOpen V)
    (ψ : OpenPartialHomeomorph (B × (Fin k → ℝ)) Eγ) (hψs : ψ.source = V ×ˢ univ)
    (hψt : ψ.target = γ.projection ⁻¹' V) (hψp : ∀ z ∈ ψ.source, γ.projection (ψ z) = z.1)
    {w : M × (Fin k → ℝ)} (h : φ w.1 ∈ V) :
    (pullbackChart γ φ hV ψ hψs hψt hψp w).1 = (w.1, ψ (φ w.1, w.2)) := by
  classical
  change (dite _ _ _ : PullbackTotal γ φ).1 = _
  rw [dite_eq_left h]

end PullbackChart

section Straighten

variable {M B E Eγ : Type*} [TopologicalSpace M] [TopologicalSpace B] [TopologicalSpace E]
  [TopologicalSpace Eγ] {k : ℕ}

theorem exists_straightening {d : ℕ} [ChartedSpace (Fin d → ℝ) M]
    (ν : TopologicalMicrobundle M E (Fin k → ℝ))
    (γ : TopologicalMicrobundle B Eγ (Fin k → ℝ)) (Uγ : γ.EuclideanBundleNeighborhood)
    (hUγ : Uγ.total = univ) (hM : IsEuclideanNeighborhoodRetract M) (φ : C(M, B))
    (F : MicrobundleMap ν γ φ) {D : Set E} (hD : IsOpen D) (hsD : ∀ x, ν.sectionMap x ∈ D) :
    ∃ U : ν.EuclideanBundleNeighborhood, U.total ⊆ D ∧ U.total ⊆ F.domain ∧
      ∃ h : U.total ≃ₜ PullbackTotal γ φ, (∀ z, (h z).1.1 = ν.projection z.1) ∧
        (∀ x, (h ⟨ν.sectionMap x, U.section_mem x⟩).1 = (x, γ.sectionMap (φ x))) ∧
        ∀ (x : M) (s : (Fin k → ℝ) → U.total), Continuous s → Function.Injective s →
          (∀ v, ν.projection (s v).1 = x) → (s 0).1 = ν.sectionMap x →
          ∀ (κ : Eγ → Fin k → ℝ) (W : Set Eγ), IsOpen W → γ.sectionMap (φ x) ∈ W →
            ContinuousOn κ W → InjOn κ (W ∩ γ.projection ⁻¹' {φ x}) →
            κ (γ.sectionMap (φ x)) = 0 →
            germDegree (fun v => κ (h (s v)).1.2) =
              germDegree (fun v => κ (F.toFun (s v).1)) := by
  obtain ⟨U, hU⟩ := exists_euclideanBundleNeighborhood_subset ν hM (hD.inter F.isOpen_domain)
    fun x => ⟨hsD x, F.section_mem x⟩
  have hUD : U.total ⊆ D := fun z hz => (hU hz).1
  have hUF : U.total ⊆ F.domain := fun z hz => (hU hz).2
  have hF (z : U.total) : φ (ν.projection z.1) = γ.projection (F.toFun z.1) :=
    (F.projection_eq z.1 (hUF z.2)).symm
  let Ft : U.total → PullbackTotal γ φ :=
    fun z => ⟨(ν.projection z.1, F.toFun z.1), hF z⟩
  have hFtc : Continuous Ft :=
    ((ν.projection.continuous.comp continuous_subtype_val).prodMk
      (F.continuousOn.comp_continuous continuous_subtype_val fun z => hUF z.2)).subtype_mk _
  have hFti : Function.Injective Ft := by
    intro a b h
    have h1 : ν.projection a.1 = ν.projection b.1 := congrArg (fun w => w.1.1) h
    have h2 : F.toFun a.1 = F.toFun b.1 := congrArg (fun w => w.1.2) h
    have hinj := (F.isOpenEmbedding_fiber (ν.projection b.1)).injective
    have := @hinj ⟨⟨a.1, hUF a.2⟩, h1⟩ ⟨⟨b.1, hUF b.2⟩, rfl⟩ (Subtype.ext h2)
    exact Subtype.ext (congrArg (fun w => w.1.1) this)
  have hγ (b : B) : ∃ (V : Set B) (_ : IsOpen V) (ψ : OpenPartialHomeomorph (B × (Fin k → ℝ)) Eγ)
      (_ : ψ.source = V ×ˢ univ) (_ : ψ.target = γ.projection ⁻¹' V)
      (_ : ∀ z ∈ ψ.source, γ.projection (ψ z) = z.1),
      b ∈ V ∧ ∀ y ∈ V, ψ (y, 0) = γ.sectionMap y := by
    obtain ⟨V, ψ, hb, hV, hs, ht, hp, h0⟩ := Uγ.locallyTrivial b
    exact ⟨V, hV, ψ, hs, by rw [ht, hUγ, univ_inter], hp, hb, h0⟩
  have hopen (S : Set U.total) (hS : IsOpen S) : IsOpen (Ft '' S) := by
    refine isOpen_iff_mem_nhds.mpr ?_
    rintro _ ⟨z, hz, rfl⟩
    set x₀ := ν.projection z.1 with hx₀
    obtain ⟨V₁, χ, hx₁, hV₁, hχs, hχt, hχp, hχ0⟩ := U.locallyTrivial x₀
    obtain ⟨V₂, hV₂, ψ, hψs, hψt, hψp, hx₂, hψ0⟩ := hγ (φ x₀)
    let Q := pullbackChart γ φ hV₂ ψ hψs hψt hψp
    let V := V₁ ∩ φ ⁻¹' V₂
    have hV : IsOpen V := hV₁.inter (hV₂.preimage φ.continuous)
    have hχmem (w : M × (Fin k → ℝ)) (hw : w.1 ∈ V) : w ∈ χ.source := by
      rw [hχs]
      exact ⟨hw.1, mem_univ _⟩
    have hχU (w : M × (Fin k → ℝ)) (hw : w.1 ∈ V) : χ w ∈ U.total := by
      have h := χ.map_source (hχmem w hw)
      rw [hχt] at h
      exact h.1
    have hFχ (w : M × (Fin k → ℝ)) (hw : w.1 ∈ V) : γ.projection (F.toFun (χ w)) = φ w.1 := by
      rw [F.projection_eq _ (hUF (hχU w hw)), hχp w (hχmem w hw)]
    have htarget (w : M × (Fin k → ℝ)) (hw : w.1 ∈ V) : F.toFun (χ w) ∈ ψ.target := by
      rw [hψt]
      change γ.projection (F.toFun (χ w)) ∈ V₂
      rw [hFχ w hw]
      exact hw.2
    let G : M × (Fin k → ℝ) → M × (Fin k → ℝ) := fun w => (w.1, (ψ.symm (F.toFun (χ w))).2)
    have hQG (w : M × (Fin k → ℝ)) (hw : w.1 ∈ V) :
        Q (G w) = Ft ⟨χ w, hχU w hw⟩ := by
      refine Subtype.ext ?_
      rw [pullbackChart_apply γ φ hV₂ ψ hψs hψt hψp (w := G w) hw.2]
      refine Prod.ext (hχp w (hχmem w hw)).symm ?_
      have h1 : (ψ.symm (F.toFun (χ w))).1 = φ w.1 := by
        rw [← hFχ w hw, ← hψp _ (ψ.map_target (htarget w hw)), ψ.right_inv (htarget w hw)]
      change ψ (φ w.1, (ψ.symm (F.toFun (χ w))).2) = F.toFun (χ w)
      rw [← h1]
      exact ψ.right_inv (htarget w hw)
    have hSU : IsOpen (Subtype.val '' S) := U.isOpen_total.isOpenMap_subtype_val _ hS
    let T : Set (M × (Fin k → ℝ)) := (V ×ˢ univ) ∩ χ ⁻¹' (Subtype.val '' S)
    have hT : IsOpen T := by
      have h : IsOpen (χ.source ∩ χ ⁻¹' (Subtype.val '' S)) := χ.isOpen_inter_preimage hSU
      have e : T = (V ×ˢ univ) ∩ (χ.source ∩ χ ⁻¹' (Subtype.val '' S)) := by
        ext w
        exact ⟨fun hw => ⟨hw.1, hχmem w hw.1.1, hw.2⟩, fun hw => ⟨hw.1, hw.2.2⟩⟩
      rw [e]
      exact (hV.prod isOpen_univ).inter h
    have hGc : ContinuousOn G T := by
      refine continuousOn_fst.prodMk (continuous_snd.comp_continuousOn ?_)
      exact ψ.continuousOn_symm.comp (F.continuousOn.comp (χ.continuousOn.mono
        fun w hw => hχmem w hw.1.1) fun w hw => hUF (hχU w hw.1.1))
        fun w hw => htarget w hw.1.1
    have hGi : InjOn G T := by
      intro a ha b hb h
      have h1 : a.1 = b.1 := (congrArg Prod.fst h :)
      have h2 : Q (G a) = Q (G b) := congrArg Q h
      rw [hQG a ha.1.1, hQG b hb.1.1] at h2
      exact χ.injOn (hχmem a ha.1.1) (hχmem b hb.1.1) (congrArg Subtype.val (hFti h2))
    have hGo := isOpen_image_of_fibered_injective (d := d) G hT hGc (fun _ _ => rfl) hGi
    have hGs : G '' T ⊆ Q.source := by
      rintro _ ⟨w, hw, rfl⟩
      exact ⟨hw.1.1.2, mem_univ _⟩
    have hzV : x₀ ∈ V := ⟨hx₁, hx₂⟩
    have hzt : z.1 ∈ χ.target := by
      rw [hχt]
      exact ⟨z.2, hx₁⟩
    let w := χ.symm z.1
    have hwx : w.1 = x₀ := by
      rw [hx₀, ← hχp w (χ.map_target hzt), χ.right_inv hzt]
    have hwT : w ∈ T := by
      refine ⟨⟨show w.1 ∈ V from hwx ▸ hzV, mem_univ _⟩, ?_⟩
      rw [mem_preimage, χ.right_inv hzt]
      exact mem_image_of_mem _ hz
    have hwz : (⟨χ w, hχU w hwT.1.1⟩ : U.total) = z := Subtype.ext (χ.right_inv hzt)
    have hmem : Ft z ∈ Q '' (G '' T) := by
      refine ⟨G w, mem_image_of_mem _ hwT, ?_⟩
      rw [hQG w hwT.1.1, hwz]
    refine Filter.mem_of_superset
      ((Q.isOpen_image_of_subset_source hGo hGs).mem_nhds hmem) ?_
    rintro _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    obtain ⟨s, hs, hsa⟩ := ha.2
    refine ⟨s, hs, ?_⟩
    rw [hQG a ha.1.1]
    exact congrArg Ft (Subtype.ext hsa)
  have hFto : IsOpenEmbedding Ft := .of_continuous_injective_isOpenMap hFtc hFti hopen
  let bφ := γ.comap φ
  have hsec (x : M) : bφ.sectionMap x ∈ range Ft := by
    refine ⟨⟨ν.sectionMap x, U.section_mem x⟩, Subtype.ext (Prod.ext
      (ν.projection_section x) (F.section_eq x))⟩
  have hFtz (z : U.total) (V₁ : Set M) : bφ.projection (Ft z) = ν.projection z.1 := rfl
  let U₁ : bφ.EuclideanBundleNeighborhood :=
    { total := range Ft
      isOpen_total := hFto.isOpen_range
      section_mem := hsec
      locallyTrivial := fun x₀ => by
        obtain ⟨V₁, χ, hx₁, hV₁, hχs, hχt, hχp, hχ0⟩ := U.locallyTrivial x₀
        have hχmem (w : M × (Fin k → ℝ)) (hw : w.1 ∈ V₁) : w ∈ χ.source := by
          rw [hχs]
          exact ⟨hw, mem_univ _⟩
        have hχU (w : M × (Fin k → ℝ)) (hw : w.1 ∈ V₁) : χ w ∈ U.total := by
          have h := χ.map_source (hχmem w hw)
          rw [hχt] at h
          exact h.1
        have : Nonempty (PullbackTotal γ φ) := ⟨bφ.sectionMap x₀⟩
        classical
        let Φ₀ : M × (Fin k → ℝ) → PullbackTotal γ φ := fun w =>
          if h : w.1 ∈ V₁ then Ft ⟨χ w, hχU w h⟩ else bφ.sectionMap x₀
        have hΦ₀ (w : M × (Fin k → ℝ)) (h : w.1 ∈ V₁) : Φ₀ w = Ft ⟨χ w, hχU w h⟩ :=
          dite_eq_left h
        let S : Set (M × (Fin k → ℝ)) := V₁ ×ˢ univ
        have hS : IsOpen S := hV₁.prod isOpen_univ
        have hΦc : ContinuousOn Φ₀ S := by
          rw [continuousOn_iff_continuous_domRestrict]
          have e : domRestrict S Φ₀ = fun w => Ft ⟨χ w.1, hχU w.1 w.2.1⟩ :=
            funext fun w => hΦ₀ w.1 w.2.1
          rw [e]
          exact hFtc.comp ((χ.continuousOn.comp_continuous continuous_subtype_val
            fun w => hχmem w.1 w.2.1).subtype_mk _)
        have hΦi : InjOn Φ₀ S := by
          intro a ha b hb h
          rw [hΦ₀ a ha.1, hΦ₀ b hb.1] at h
          exact χ.injOn (hχmem a ha.1) (hχmem b hb.1) (congrArg Subtype.val (hFti h))
        have hΦo : IsOpenMap (domRestrict S Φ₀) := by
          have e : domRestrict S Φ₀ = fun w => Ft ⟨χ w.1, hχU w.1 w.2.1⟩ :=
            funext fun w => hΦ₀ w.1 w.2.1
          rw [e]
          refine hFto.isOpenMap.comp fun W hW => ?_
          have hW' : IsOpen (Subtype.val '' W) := hS.isOpenMap_subtype_val _ hW
          have hsub : Subtype.val '' W ⊆ χ.source := by
            rintro _ ⟨w, -, rfl⟩
            exact hχmem w.1 w.2.1
          have himg := χ.isOpen_image_of_subset_source hW' hsub
          have e' : (fun w : S => (⟨χ w.1, hχU w.1 w.2.1⟩ : U.total)) '' W =
              Subtype.val ⁻¹' (χ '' (Subtype.val '' W)) := by
            ext y
            constructor
            · rintro ⟨w, hw, rfl⟩
              exact ⟨w.1, ⟨w, hw, rfl⟩, rfl⟩
            · rintro ⟨_, ⟨w, hw, rfl⟩, h⟩
              exact ⟨w, hw, Subtype.ext h⟩
          rw [e']
          exact himg.preimage continuous_subtype_val
        have : Nonempty (M × (Fin k → ℝ)) := ⟨(x₀, 0)⟩
        let e : PartialEquiv (M × (Fin k → ℝ)) (PullbackTotal γ φ) :=
          { toFun := Φ₀
            invFun := Function.invFunOn Φ₀ S
            source := S
            target := Φ₀ '' S
            map_source' := fun _ hw => mem_image_of_mem _ hw
            map_target' := fun _ hq => Function.invFunOn_mem hq
            left_inv' := fun _ hw => hΦi.leftInvOn_invFunOn hw
            right_inv' := fun _ hq => Function.invFunOn_eq hq }
        let Φ := OpenPartialHomeomorph.ofContinuousOpenRestrict e hΦc hΦo hS
        refine ⟨V₁, Φ, hx₁, hV₁, rfl, ?_, fun w hw => ?_, fun y hy => ?_⟩
        · change Φ₀ '' S = range Ft ∩ bφ.projection ⁻¹' V₁
          ext q
          constructor
          · rintro ⟨w, hw, rfl⟩
            rw [hΦ₀ w hw.1]
            refine ⟨mem_range_self _, ?_⟩
            change ν.projection (χ w) ∈ V₁
            rw [hχp w (hχmem w hw.1)]
            exact hw.1
          · rintro ⟨⟨z, rfl⟩, hz⟩
            have hz' : ν.projection z.1 ∈ V₁ := hz
            have hzt : z.1 ∈ χ.target := by
              rw [hχt]
              exact ⟨z.2, hz'⟩
            have hw1 : (χ.symm z.1).1 = ν.projection z.1 := by
              rw [← hχp _ (χ.map_target hzt), χ.right_inv hzt]
            have hw : (χ.symm z.1).1 ∈ V₁ := hw1 ▸ hz'
            refine ⟨χ.symm z.1, ⟨hw, mem_univ _⟩, ?_⟩
            rw [hΦ₀ _ hw]
            exact congrArg Ft (Subtype.ext (χ.right_inv hzt))
        · change (Φ₀ w).1.1 = w.1
          rw [hΦ₀ w hw.1]
          exact hχp w (hχmem w hw.1)
        · change Φ₀ (y, 0) = bφ.sectionMap y
          rw [hΦ₀ (y, 0) hy]
          refine Subtype.ext (Prod.ext ?_ ?_)
          · change ν.projection (χ (y, 0)) = y
            rw [hχ0 y hy, ν.projection_section]
          · change F.toFun (χ (y, 0)) = γ.sectionMap (φ y)
            rw [hχ0 y hy, F.section_eq] }
  let U₂ : bφ.EuclideanBundleNeighborhood :=
    { total := univ
      isOpen_total := isOpen_univ
      section_mem := fun _ => mem_univ _
      locallyTrivial := fun x₀ => by
        obtain ⟨V₂, hV₂, ψ, hψs, hψt, hψp, hx₂, hψ0⟩ := hγ (φ x₀)
        refine ⟨φ ⁻¹' V₂, pullbackChart γ φ hV₂ ψ hψs hψt hψp, hx₂,
          hV₂.preimage φ.continuous, rfl, ?_, fun w hw => ?_, fun y hy => ?_⟩
        · rw [univ_inter]
          rfl
        · change (pullbackChart γ φ hV₂ ψ hψs hψt hψp w).1.1 = w.1
          rw [pullbackChart_apply γ φ hV₂ ψ hψs hψt hψp hw.1]
        · refine Subtype.ext ?_
          rw [pullbackChart_apply γ φ hV₂ ψ hψs hψt hψp (w := (y, 0)) hy]
          exact Prod.ext rfl (hψ0 _ hy) }
  obtain ⟨h₂, hp₂, hs₂, hg₂⟩ := kisterMazur_unique_germ bφ hM U₁ U₂
  let h₁ : U.total ≃ₜ U₁.total := hFto.isEmbedding.toHomeomorph
  let h₃ : U₂.total ≃ₜ PullbackTotal γ φ := Homeomorph.Set.univ _
  refine ⟨U, hUD, hUF, (h₁.trans h₂).trans h₃, fun z => ?_, fun x => ?_,
    fun x s hsc hsi hsp hs0 κ W hW hxW hκc hκi hκ0 => ?_⟩
  · exact hp₂ (h₁ z)
  · have e : h₁ ⟨ν.sectionMap x, U.section_mem x⟩ = ⟨bφ.sectionMap x, U₁.section_mem x⟩ :=
      Subtype.ext (Subtype.ext (Prod.ext (ν.projection_section x) (F.section_eq x)))
    change (h₂ (h₁ ⟨ν.sectionMap x, U.section_mem x⟩)).1.1 = (x, γ.sectionMap (φ x))
    rw [e, hs₂ x]
    rfl
  · refine hg₂ x (fun v => h₁ (s v)) (h₁.continuous.comp hsc) (h₁.injective.comp hsi)
      (fun v => hsp v) ?_ (fun z => κ z.1.2) {z | z.1.2 ∈ W}
      (hW.preimage (continuous_snd.comp continuous_subtype_val)) hxW
      (hκc.comp (continuous_snd.comp continuous_subtype_val).continuousOn fun _ h => h)
      (fun z hz z' hz' e => ?_) hκ0
    · change Ft (s 0) = bφ.sectionMap x
      refine Subtype.ext (Prod.ext ?_ ?_)
      · change ν.projection (s 0).1 = x
        exact hsp 0
      · change F.toFun (s 0).1 = γ.sectionMap (φ x)
        rw [hs0, F.section_eq]
    · have hzx : z.1.1 = x := hz.2
      have hzx' : z'.1.1 = x := hz'.2
      have h2 : z.1.2 = z'.1.2 := hκi ⟨hz.1, by
        change γ.projection z.1.2 = φ x
        rw [← z.2, hzx]⟩ ⟨hz'.1, by
        change γ.projection z'.1.2 = φ x
        rw [← z'.2, hzx']⟩ e
      exact Subtype.ext (Prod.ext (hzx.trans hzx'.symm) h2)

end Straighten

def TopologicalMicrobundle.onNeighborhood {X E H : Type*} [TopologicalSpace X]
    [TopologicalSpace E] [TopologicalSpace H] [Zero H] (b : TopologicalMicrobundle X E H)
    (U : b.EuclideanBundleNeighborhood) : TopologicalMicrobundle X U.total H where
  sectionMap := ⟨fun x => ⟨b.sectionMap x, U.section_mem x⟩, b.sectionMap.continuous.subtype_mk _⟩
  projection := ⟨fun z => b.projection z.1, b.projection.continuous.comp continuous_subtype_val⟩
  projection_section x := b.projection_section x
  localCoordinates x := by
    obtain ⟨e, hx, hp, hs⟩ := b.localCoordinates x
    have : Nonempty U.total := ⟨⟨b.sectionMap x, U.section_mem x⟩⟩
    let j := U.isOpen_total.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph
      (Subtype.val : U.total → E)
    refine ⟨j.trans e, ⟨mem_univ _, hx⟩, fun z hz => hp _ hz.2, fun y hy => hs y hy.2⟩

def TopologicalMicrobundle.normalOfNeighborhood {Y : Type} [TopologicalSpace Y] {L : Set Y}
    {k : ℕ} (ν : NormalMicrobundle L k) (U : ν.bundle.EuclideanBundleNeighborhood) :
    NormalMicrobundle L k where
  total := Subtype.val '' U.total
  isOpen_total := ν.isOpen_total.isOpenMap_subtype_val _ U.isOpen_total
  bundle := (ν.bundle.onNeighborhood U).congr (Homeomorph.refl L)
    (IsEmbedding.subtypeVal.homeomorphImage U.total) (Homeomorph.refl _) rfl
  section_eq x := ν.section_eq x

theorem isTransversePiece_collapse {Y B Eγ X : Type} [TopologicalSpace Y] [TopologicalSpace B]
    [TopologicalSpace Eγ] [TopologicalSpace X] {L : Set Y} {k : ℕ} (ν : NormalMicrobundle L k)
    (γ : TopologicalMicrobundle B Eγ (Fin k → ℝ)) (φ : C(L, B)) (f : C(L, X))
    (U : ν.bundle.EuclideanBundleNeighborhood) (h : U.total ≃ₜ PullbackTotal γ φ)
    (hb : ∀ z, (h z).1.1 = ν.bundle.projection z.1)
    (hs : ∀ x, (h ⟨ν.bundle.sectionMap x, U.section_mem x⟩).1 = (x, γ.sectionMap (φ x)))
    (c : C(Y, MicrobundleThomSpace (γ.prodSpace X)))
    (hc : ∀ z : U.total, c z.1.1 = of (γ.prodSpace X) ((h z).1.2, f (ν.bundle.projection z.1))) :
    IsTransversePiece c (thomNormalMicrobundle (γ.prodSpace X))
      (TopologicalMicrobundle.normalOfNeighborhood ν U) := by
  set ν' := TopologicalMicrobundle.normalOfNeighborhood ν U with hν'
  let ι := IsEmbedding.subtypeVal.homeomorphImage (X := ν.total) (Y := Y) U.total
  have hcx (x : L) : c x.1 = of (γ.prodSpace X) (γ.sectionMap (φ x), f x) := by
    have h1 := hc ⟨ν.bundle.sectionMap x, U.section_mem x⟩
    rw [ν.section_eq, hs, ν.bundle.projection_section] at h1
    exact h1
  have hsub : L ⊆ c ⁻¹' zeroSection (γ.prodSpace X) := fun y hy => by
    refine ⟨(φ ⟨y, hy⟩, f ⟨y, hy⟩), ?_⟩
    exact (hcx ⟨y, hy⟩).symm
  have hm : MapsTo c ν'.total (thomNormalMicrobundle (γ.prodSpace X)).total := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨_, (hc ⟨z, hz⟩).symm⟩
  have hφ (z : U.total) : γ.projection (h z).1.2 = φ (ν.bundle.projection z.1) := by
    rw [← (h z).2, hb]
  have hpc : ∀ z : ν'.total,
      ((thomNormalMicrobundle (γ.prodSpace X)).bundle.projection ⟨c z.1, hm z.2⟩).1 =
        c (ν'.bundle.projection z).1 := by
    intro z
    obtain ⟨w, rfl⟩ := ι.surjective z
    have e : (⟨c (ι w).1, hm (ι w).2⟩ : (thomNormalMicrobundle (γ.prodSpace X)).total) =
        (isOpenEmbedding_of (γ.prodSpace X)).isEmbedding.toHomeomorph
          ((h w).1.2, f (ν.bundle.projection w.1)) := Subtype.ext (hc w)
    have e' : (ν'.bundle.projection (ι w)) = ν.bundle.projection w.1 := by
      change ν.bundle.projection (ι.symm (ι w)).1 = _
      rw [ι.symm_apply_apply]
    rw [e, e', hcx]
    change (((isOpenEmbedding_of (γ.prodSpace X)).isEmbedding.comp
      (γ.prodSpace X).sectionMap_isEmbedding).toHomeomorph
        ((γ.prodSpace X).projection
          (((isOpenEmbedding_of (γ.prodSpace X)).isEmbedding.toHomeomorph).symm
            ((isOpenEmbedding_of (γ.prodSpace X)).isEmbedding.toHomeomorph
              ((h w).1.2, f (ν.bundle.projection w.1)))))).1 = _
    rw [Homeomorph.symm_apply_apply]
    change of (γ.prodSpace X) (γ.sectionMap (γ.projection (h w).1.2),
      f (ν.bundle.projection w.1)) = _
    rw [hφ]
  refine ⟨hsub, hm, hpc, fun x => ?_⟩
  let β := (isOpenEmbedding_of (γ.prodSpace X)).isEmbedding.toHomeomorph
  have hQ (p : Eγ × X) : (thomNormalMicrobundle (γ.prodSpace X)).bundle.projection (β p) =
      ⟨c x.1, hsub x.2⟩ ↔ γ.projection p.1 = φ x ∧ p.2 = f x := by
    have e : ((thomNormalMicrobundle (γ.prodSpace X)).bundle.projection (β p)).1 =
        of (γ.prodSpace X) (γ.sectionMap (γ.projection p.1), p.2) := by
      change (((isOpenEmbedding_of (γ.prodSpace X)).isEmbedding.comp
        (γ.prodSpace X).sectionMap_isEmbedding).toHomeomorph
          ((γ.prodSpace X).projection (β.symm (β p)))).1 = _
      rw [β.symm_apply_apply]
      rfl
    rw [Subtype.ext_iff, e]
    change _ = c x.1 ↔ _
    rw [hcx]
    constructor
    · intro h'
      have h'' := (isOpenEmbedding_of (γ.prodSpace X)).injective h'
      refine ⟨?_, congrArg Prod.snd h''⟩
      exact γ.sectionMap_isEmbedding.injective (congrArg Prod.fst h'')
    · rintro ⟨h1, h2⟩
      rw [h1, h2]
  let toFiber : {z : ν'.total // ν'.bundle.projection z = x} →
      {w : (thomNormalMicrobundle (γ.prodSpace X)).total //
        (thomNormalMicrobundle (γ.prodSpace X)).bundle.projection w = ⟨c x.1, hsub x.2⟩} := fun z => ⟨⟨c z.1.1, hm z.1.2⟩, Subtype.ext ((hpc z.1).trans
    (congrArg (fun a : L => c a.1) z.2))⟩
  change IsOpenEmbedding toFiber
  have hcz (w : U.total) : (⟨c (ι w).1, hm (ι w).2⟩ :
      (thomNormalMicrobundle (γ.prodSpace X)).total) =
      β ((h w).1.2, f (ν.bundle.projection w.1)) := Subtype.ext (hc w)
  have hpι (w : U.total) : ν'.bundle.projection (ι w) = ν.bundle.projection w.1 := by
    change ν.bundle.projection (ι.symm (ι w)).1 = _
    rw [ι.symm_apply_apply]
  have hinv (q : {w : (thomNormalMicrobundle (γ.prodSpace X)).total //
      (thomNormalMicrobundle (γ.prodSpace X)).bundle.projection w = ⟨c x.1, hsub x.2⟩}) : γ.projection (β.symm q.1).1 = φ x ∧ (β.symm q.1).2 = f x :=
    (hQ _).mp ((congrArg (thomNormalMicrobundle (γ.prodSpace X)).bundle.projection
      (β.apply_symm_apply q.1)).trans q.2)
  let back : {w : (thomNormalMicrobundle (γ.prodSpace X)).total //
        (thomNormalMicrobundle (γ.prodSpace X)).bundle.projection w = ⟨c x.1, hsub x.2⟩} →
      {z : ν'.total // ν'.bundle.projection z = x} := fun q =>
    ⟨ι (h.symm ⟨(x, (β.symm q.1).1), (hinv q).1.symm⟩), by
      rw [hpι, ← hb, h.apply_symm_apply]⟩
  have hback : Continuous back := by
    refine Continuous.subtype_mk (ι.continuous.comp (h.symm.continuous.comp
      (Continuous.subtype_mk (continuous_const.prodMk (continuous_fst.comp
        (β.symm.continuous.comp (show Continuous fun q :
          {w : (thomNormalMicrobundle (γ.prodSpace X)).total //
            (thomNormalMicrobundle (γ.prodSpace X)).bundle.projection w = ⟨c x.1, hsub x.2⟩} =>
          (q.1 : range (of (γ.prodSpace X))) from continuous_subtype_val)))) _))) _
  have htc : Continuous toFiber := by
    refine Continuous.subtype_mk (Continuous.subtype_mk (c.continuous.comp
      (continuous_subtype_val.comp continuous_subtype_val)) _) _
  have hl : Function.LeftInverse back toFiber := by
    intro z
    obtain ⟨w, hw⟩ := ι.surjective z.1
    have hwx : ν.bundle.projection w.1 = x := by
      rw [← hpι, hw]
      exact z.2
    have e : β.symm (toFiber z).1 = ((h w).1.2, f x) := by
      refine β.symm_apply_eq.mpr ?_
      have h1 : (toFiber z).1 = β ((h w).1.2, f (ν.bundle.projection w.1)) :=
        (Subtype.ext (congrArg (fun a : ν'.total => c a.1) hw.symm) :
          (toFiber z).1 = ⟨c (ι w).1, hm (ι w).2⟩).trans (hcz w)
      rwa [hwx] at h1
    refine Subtype.ext ?_
    change ι (h.symm ⟨(x, (β.symm (toFiber z).1).1), _⟩) = z.1
    rw [← hw]
    refine congrArg ι (h.symm_apply_eq.mpr (Subtype.ext (Prod.ext ?_ ?_)))
    · change x = (h w).1.1
      rw [hb, hwx]
    · change (β.symm (toFiber z).1).1 = (h w).1.2
      rw [e]
  have hr : Function.RightInverse back toFiber := by
    intro q
    refine Subtype.ext ?_
    set w := h.symm ⟨(x, (β.symm q.1).1), (hinv q).1.symm⟩ with hw
    have hw1 : ν.bundle.projection w.1 = x := by rw [← hb, hw, h.apply_symm_apply]
    have hw2 : (h w).1.2 = (β.symm q.1).1 := by rw [hw, h.apply_symm_apply]
    change (⟨c (ι w).1, hm (ι w).2⟩ : (thomNormalMicrobundle (γ.prodSpace X)).total) = q.1
    rw [hcz, hw1, hw2, ← (hinv q).2]
    exact β.apply_symm_apply q.1
  exact (Homeomorph.mk ⟨toFiber, back, hl, hr⟩ htc hback).isOpenEmbedding

end Novikov
