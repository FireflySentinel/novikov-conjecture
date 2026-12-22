module

public import Novikov.WallSurgery.Tori.Signature.NullFillingCollar
public import Novikov.WallSurgery.Tori.Signature.ChainFilling

@[expose] public section

noncomputable section

open CategoryTheory Set Function Topology TopologicalSpace
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
  OAI.AlgebraicGeometry.CycleClass.Geometric Novikov.LefschetzDuality Novikov.CollarPinch
open scoped unitInterval NNReal

namespace Novikov.WallSurgery.Tori

theorem exists_nhds_generator_iff {m : ℕ} {W : TopCat.{0}} [T2Space W] {A : Set W}
    (hA : IsClosed A) [ChartedSpace (Fin (m + 2) → ℝ) (↥(Aᶜ))] (c : Chains ℤ W (m + 2))
    (hc : ∀ x ∉ A, boundary ℤ (m + 1) c ∈ supportedIn ℤ ({x}ᶜ : Set W) (m + 1))
    (hcA : boundary ℤ (m + 1) c ∈ supportedIn ℤ A (m + 1)) (x : W) (hx : x ∉ A) :
    ∃ N ∈ 𝓝 x, ∀ y ∈ N, ∃ hy : y ∉ A,
      ((∃ e : Relative.Homology ℤ ({y}ᶜ : Set W) (m + 2) ≃ₗ[ℤ] ℤ,
          e (ManifoldCollar.integralRelativeChainClass c ({y}ᶜ : Set W) (hc y hy)) = 1) ↔
        ∃ e : Relative.Homology ℤ ({x}ᶜ : Set W) (m + 2) ≃ₗ[ℤ] ℤ,
          e (ManifoldCollar.integralRelativeChainClass c ({x}ᶜ : Set W) (hc x hx)) = 1) := by
  obtain ⟨j₀, hj₀, hx₀⟩ := exists_openEmbedding_centered (E := Fin (m + 2) → ℝ)
    (Z := ↥(Aᶜ)) ⟨x, hx⟩
  let j : C(Fin (m + 2) → ℝ, W) := ⟨fun v => (j₀ v).1, continuous_subtype_val.comp j₀.continuous⟩
  have hj : IsOpenEmbedding j := hA.isOpen_compl.isOpenEmbedding_subtypeVal.comp hj₀
  have hj0 : j 0 = x := congrArg Subtype.val hx₀
  let B : Set W := (embeddedClosedBall j 1)ᶜ
  have hAB : A ⊆ B := by
    rintro a ha ⟨u, -, rfl⟩
    exact (j₀ u).2 ha
  have hcB : boundary ℤ (m + 1) c ∈ supportedIn ℤ B (m + 1) :=
    Finsupp.supported_mono (show simplicesIn A (m + 1) ⊆ simplicesIn B (m + 1) from
      fun _ hf t => hAB (hf t)) hcA
  have compare (u : Fin (m + 2) → ℝ) (hu : ‖u‖ < 1) (hu' : j u ∉ A) :
      ∃ ρ : Relative.Homology ℤ B (m + 2) ≃ₗ[ℤ] Relative.Homology ℤ ({j u}ᶜ : Set W) (m + 2),
        ρ (ManifoldCollar.integralRelativeChainClass c B hcB) =
          ManifoldCollar.integralRelativeChainClass c ({j u}ᶜ : Set W) (hc _ hu') := by
    refine ⟨(Relative.inducedMap ℤ B ({j u}ᶜ : Set W) (ContinuousMap.id W) _).homologyEquiv
      (embeddedClosedBall_specialize_quasiIso j hj ℤ 1 u hu) (m + 2), ?_⟩
    change (Relative.inducedMap ℤ B ({j u}ᶜ : Set W) (ContinuousMap.id W) _).homologyMap (m + 2)
      (ManifoldCollar.integralRelativeChainClass c B hcB) = _
    unfold ManifoldCollar.integralRelativeChainClass
    refine (ChainMap.homologyMap_cycleClass _ _).trans ?_
    refine congrArg ((Relative.complex ℤ ({j u}ᶜ : Set W)).quotientMap (m + 2)) (Subtype.ext ?_)
    change (supportedComplex ℤ ({j u}ᶜ : Set W)).projection.f (m + 2)
      (push ℤ (ContinuousMap.id W) (m + 2) c) = _
    rw [push_id]
  have transfer (u v : Fin (m + 2) → ℝ) (hu : ‖u‖ < 1) (hv : ‖v‖ < 1) (hu' : j u ∉ A)
      (hv' : j v ∉ A)
      (h : ∃ e : Relative.Homology ℤ ({j u}ᶜ : Set W) (m + 2) ≃ₗ[ℤ] ℤ,
        e (ManifoldCollar.integralRelativeChainClass c ({j u}ᶜ : Set W) (hc _ hu')) = 1) :
      ∃ e : Relative.Homology ℤ ({j v}ᶜ : Set W) (m + 2) ≃ₗ[ℤ] ℤ,
        e (ManifoldCollar.integralRelativeChainClass c ({j v}ᶜ : Set W) (hc _ hv')) = 1 := by
    obtain ⟨e, he⟩ := h
    obtain ⟨ρ, hρ⟩ := compare u hu hu'
    obtain ⟨σ', hσ'⟩ := compare v hv hv'
    refine ⟨σ'.symm.trans (ρ.trans e), ?_⟩
    rw [← hσ', LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply, LinearEquiv.trans_apply, hρ]
    exact he
  have h0 : ‖(0 : Fin (m + 2) → ℝ)‖ < 1 := by
    rw [norm_zero]
    exact one_pos
  refine ⟨j '' Metric.ball 0 1, ?_, ?_⟩
  · rw [← hj0]
    exact hj.isOpenMap.image_mem_nhds (Metric.ball_mem_nhds _ one_pos)
  rintro _ ⟨v, hv, rfl⟩
  have hv' : ‖v‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using hv
  have hvA : j v ∉ A := (j₀ v).2
  refine ⟨hvA, ?_⟩
  have key : ∀ z, j 0 = z → ∀ hz : z ∉ A,
      ((∃ e : Relative.Homology ℤ ({j v}ᶜ : Set W) (m + 2) ≃ₗ[ℤ] ℤ,
          e (ManifoldCollar.integralRelativeChainClass c ({j v}ᶜ : Set W) (hc _ hvA)) = 1) ↔
        ∃ e : Relative.Homology ℤ ({z}ᶜ : Set W) (m + 2) ≃ₗ[ℤ] ℤ,
          e (ManifoldCollar.integralRelativeChainClass c ({z}ᶜ : Set W) (hc z hz)) = 1) := by
    rintro z rfl hz
    exact ⟨transfer v 0 hv' h0 hvA hz, transfer 0 v h0 hv' hz hvA⟩
  exact key x hj0 hx

namespace FoldData

variable (D : FoldData) {m : ℕ}

theorem nonempty_chartedSpace_upper [ChartedSpace (Fin (m + 1) → ℝ) D.W]
    [ChartedSpace (Fin (m + 1) → ℝ) D.Higher] :
    Nonempty (ChartedSpace (Fin (m + 1) → ℝ) D.Upper) := by
  obtain ⟨ψ, hψ, -, hψn⟩ := D.exists_neckUpper
  have h : ∀ y ∈ (univ : Set D.Upper),
      ∃ φ : OpenPartialHomeomorph D.Upper (Fin (m + 1) → ℝ), y ∈ φ.source := by
    intro y _
    obtain ⟨v, rfl⟩ := D.isQuotientMap_mkUpper.surjective y
    by_cases hv : v ∈ range D.base'
    · obtain ⟨b, rfl⟩ := hv
      have e : ψ (D.neckPoint (b, 0)) = D.mkUpper (D.base' b) := by
        rw [hψn, D.end₁_zero]
      let U : Opens D.W := ⟨D.neck, D.isOpen_neck⟩
      let z : U := D.neckPoint (b, 0)
      obtain ⟨φ, hφ⟩ : ∃ φ : OpenPartialHomeomorph U (Fin (m + 1) → ℝ), z ∈ φ.source :=
        ⟨chartAt (Fin (m + 1) → ℝ) z, mem_chart_source _ z⟩
      obtain ⟨χ, hχ⟩ := exists_chart_of_isOpenEmbedding (ψ : U → D.Upper) hψ φ z hφ
      exact ⟨χ, e ▸ hχ⟩
    · let z : D.Higher := ⟨v, hv⟩
      exact exists_chart_of_isOpenEmbedding (fun w : D.Higher => D.mkUpper w.1)
        D.isOpenEmbedding_mkUpper_free (chartAt (Fin (m + 1) → ℝ) z) z (mem_chart_source _ z)
  obtain ⟨cs⟩ := nonempty_chartedSpace_of_isOpen (univ : Set D.Upper) isOpen_univ h
  let e : (univ : Set D.Upper) ≃ₜ D.Upper := Homeomorph.Set.univ D.Upper
  let : ChartedSpace (univ : Set D.Upper) D.Upper :=
    e.symm.toOpenPartialHomeomorph.singletonChartedSpace rfl
  exact ⟨ChartedSpace.comp (Fin (m + 1) → ℝ) (univ : Set D.Upper) D.Upper⟩

theorem isClosed_ends : IsClosed D.ends :=
  (isCompact_range D.lowerMap.continuous).isClosed.union
    (isCompact_range D.upperMap.continuous).isClosed

theorem nonempty_chartedSpace_interior [ChartedSpace (Fin (m + 1) → ℝ) D.W]
    [ChartedSpace (Fin (m + 2) → ℝ) {x : D.X // x ∉ D.bdry}] :
    Nonempty (ChartedSpace (Fin (m + 2) → ℝ) (D.endsᶜ : Set D.Glued)) := by
  refine nonempty_chartedSpace_of_isOpen _ D.isClosed_ends.isOpen_compl fun y hy => ?_
  obtain ⟨x, rfl⟩ := D.isQuotientMap_mk.surjective y
  by_cases hx : x.1 ∈ D.bdry
  · have hs : x.1 ∈ range D.side := by
      rcases hx with (⟨v, hv⟩ | h) | ⟨v, hv⟩
      · refine absurd (Or.inl ⟨D.glue v, ?_⟩) hy
        rw [D.lowerMap_glue]
        exact congrArg D.proj (Subtype.ext hv)
      · exact h
      · refine absurd (Or.inr ⟨D.mkUpper v, ?_⟩) hy
        rw [D.upperMap_mkUpper]
        exact congrArg D.proj (Subtype.ext hv)
    obtain ⟨⟨b, t⟩, h⟩ := hs
    let U : Opens D.W := ⟨D.neck, D.isOpen_neck⟩
    let z : U := D.neckPoint (b, 0)
    have e : D.tube (z, t) = D.proj x := by
      change D.tube (D.neckPoint (b, 0), t) = D.proj x
      rw [D.tube_apply]
      exact congrArg D.proj (Subtype.ext ((D.box_zero b t).trans h))
    have ht : (t : ℝ) ∈ Ioo (0 : ℝ) 1 := by
      have hn : ¬(t = 0 ∨ t = 1) := fun c => hy (e ▸ (D.tube_mem_ends_iff z t).2 c)
      rw [not_or] at hn
      exact ⟨lt_of_le_of_ne t.2.1 fun c => hn.1 (Subtype.ext c.symm),
        lt_of_le_of_ne t.2.2 fun c => hn.2 (Subtype.ext c)⟩
    let J : Opens ℝ := ⟨Ioo 0 1, isOpen_Ioo⟩
    let g : U × J → D.Glued := fun p => D.tube (p.1, ⟨p.2.1, p.2.2.1.le, p.2.2.2.le⟩)
    have hg : IsOpenEmbedding g := by
      have hi : IsOpenEmbedding fun s : J => (⟨s.1, s.2.1.le, s.2.2.le⟩ : I) := by
        refine .of_continuous_injective_isOpenMap (continuous_subtype_val.subtype_mk _)
          (fun a b h => Subtype.ext (congrArg (fun u : I => (u : ℝ)) h)) fun V hV => ?_
        have e : (fun s : J => (⟨s.1, s.2.1.le, s.2.2.le⟩ : I)) '' V =
            Subtype.val ⁻¹' (Subtype.val '' V) := by
          ext u
          constructor
          · rintro ⟨s, hs, rfl⟩
            exact ⟨s, hs, rfl⟩
          · rintro ⟨s, hs, h⟩
            exact ⟨s, hs, Subtype.ext h⟩
        rw [e]
        exact (J.isOpen.isOpenMap_subtype_val V hV).preimage continuous_subtype_val
      exact D.isOpenEmbedding_tube.comp (IsOpenEmbedding.id.prodMap hi)
    let q : J := ⟨t, ht⟩
    let e₂ : (Fin (m + 1) → ℝ) × ℝ ≃ₜ (Fin (m + 2) → ℝ) :=
      (Homeomorph.prodComm _ _).trans
        (Fin.consEquivL ℝ (fun _ : Fin (m + 2) => ℝ)).toHomeomorph
    let φ := ((chartAt (Fin (m + 1) → ℝ) z).prod (chartAt ℝ q)).transHomeomorph e₂
    obtain ⟨χ, hχ⟩ := exists_chart_of_isOpenEmbedding g hg φ (z, q)
      ⟨mem_chart_source _ z, mem_chart_source _ q⟩
    exact ⟨χ, e ▸ hχ⟩
  · let z : {x : D.X // x ∉ D.bdry} := ⟨x.1, hx⟩
    let U : Opens {x : D.X // x ∉ D.bdry} := ⟨Subtype.val ⁻¹' D.core,
      D.isOpen_core.preimage continuous_subtype_val⟩
    let g : U → D.Glued := fun w => D.proj ⟨w.1.1, w.2⟩
    have hg : IsOpenEmbedding g := by
      let h : U → {x : D.X // x ∈ D.core ∧ x ∉ range D.side} := fun w =>
        ⟨w.1.1, w.2, fun ⟨p, hp⟩ => w.1.2 (hp ▸ D.side_mem_bdry p)⟩
      have hb : IsClosed D.bdry :=
        ((isCompact_range D.lower.continuous).isClosed.union
          (isCompact_range D.side.continuous).isClosed).union
          (isCompact_range D.upper.continuous).isClosed
      have hh : IsOpenEmbedding h := by
        have ho : IsOpen {x : D.X | x ∈ D.core ∧ x ∉ range D.side} :=
          D.isOpen_core.inter (isCompact_range D.side.continuous).isClosed.isOpen_compl
        exact (ho.isOpenEmbedding_subtypeVal.of_comp_iff h).1
          (hb.isOpen_compl.isOpenEmbedding_subtypeVal.comp U.isOpen.isOpenEmbedding_subtypeVal)
      exact D.isOpenEmbedding_mk_free.comp hh
    let w : U := ⟨z, x.2⟩
    obtain ⟨χ, hχ⟩ := exists_chart_of_isOpenEmbedding g hg
      (chartAt (Fin (m + 2) → ℝ) w) w (mem_chart_source _ w)
    exact ⟨χ, hχ⟩

theorem nonempty_endsCollar : Nonempty (ManifoldCollar (TopCat.of D.Glued) D.ends) := by
  suffices h : ∃ C : LefschetzDuality.Collar D.ends, range C.map ⊆ univ by
    obtain ⟨C, -⟩ := h
    exact ⟨{ carrier := range C.map
             closed_carrier := C.closedEmbedding.isClosed_range
             chart := C.closedEmbedding.isEmbedding.toHomeomorph
             zero_apply := C.zero
             open_initial := C.open_initial }⟩
  refine exists_collar_of_locally D.isClosed_ends univ fun a => ?_
  obtain ⟨ψ, -, hψ, -⟩ := D.exists_neckUpper
  rcases a.2 with ⟨w, hw⟩ | ⟨z, hz⟩
  · obtain ⟨v, rfl⟩ := D.surjective_glue w
    by_cases hv : v ∈ range D.base
    · obtain ⟨b, rfl⟩ := hv
      refine exists_localCollar D.ends D.neckLow D.isOpenEmbedding_neckLow
        (fun p r => D.neckLow_mem_ends_iff p r) (D.neckPoint (b, 0)) a ?_
      rw [D.neckLow_zero, ← hw]
      change D.lowerMap (D.glue (D.base b)) = D.lowerMap (D.glue (D.end₀ (b, 0)))
      rw [D.end₀_zero]
    · refine exists_localCollar D.ends D.lowerTube D.isOpenEmbedding_lowerTube
        (fun p r => D.lowerTube_mem_ends_iff p r) ⟨v, hv⟩ a ?_
      rw [D.lowerTube_zero, ← hw]
  · obtain ⟨v, rfl⟩ := D.isQuotientMap_mkUpper.surjective z
    by_cases hv : v ∈ range D.base'
    · obtain ⟨b, rfl⟩ := hv
      refine exists_localCollar D.ends D.neckHigh D.isOpenEmbedding_neckHigh
        (fun p r => D.neckHigh_mem_ends_iff p r) (D.neckPoint (b, 0)) a ?_
      rw [D.neckHigh_zero hψ, ← hz]
      refine congrArg D.upperMap (D.injective_upperMap ?_).symm
      rw [hψ, D.tube_one, D.end₁_zero]
    · refine exists_localCollar D.ends D.higherTube D.isOpenEmbedding_higherTube
        (fun p r => D.higherTube_mem_ends_iff p r) ⟨v, hv⟩ a ?_
      rw [D.higherTube_zero, ← hz]

end FoldData

end Novikov.WallSurgery.Tori
