module

public import Novikov.HomotopySphere.EvenSurgery.SphereSumPaste

@[expose] public section

noncomputable section

open Set Function Metric Topology Filter Module
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open scoped Manifold ContDiff RealInnerProductSpace

namespace Novikov.HomotopySphere.EvenSurgery

open SmoothCobordism (HandleSphere SurgeryTube)
open SmoothCobordism.Slide (ManifoldInterior)
open SmoothCobordism.Whitney (Ambient)
open SmoothCobordism.SphereSum (disc discPoint)
open Framed (HasFrame)

universe u

local instance factFinrankGlue (m : ℕ) :
    Fact (finrank ℝ (EuclideanSpace ℝ (Fin (m + 3))) = m + 2 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

section Disc

variable {n m : ℕ} {V : Type u} [TopologicalSpace V] [ChartedSpace (Fin (n + 1) → ℝ) V]

def discMap (Θ : PartialDiffeomorph 𝓘(ℝ, SmoothCobordism.SphereSum.Model (m + 2) (m + 1))
      𝓘(ℝ, Fin (n + 1) → ℝ) (SmoothCobordism.SphereSum.Model (m + 2) (m + 1)) V ∞)
    (hΘ : disc (m + 2) (m + 1) ⊆ Θ.source) (κ : ℝ) (hκ : 0 < κ) :
    C(HandleSphere (m + 3), V) :=
  ⟨fun s => Θ (discSphere m (dilate κ hκ s).1),
    Θ.contMDiffOn_toFun.continuousOn.comp_continuous
      (contDiff_discSphere.continuous.comp
        (continuous_subtype_val.comp (contMDiff_dilate κ hκ).continuous))
      fun _ => hΘ (discSphere_mem _)⟩

variable (Θ : PartialDiffeomorph 𝓘(ℝ, SmoothCobordism.SphereSum.Model (m + 2) (m + 1))
      𝓘(ℝ, Fin (n + 1) → ℝ) (SmoothCobordism.SphereSum.Model (m + 2) (m + 1)) V ∞)
    (hΘ : disc (m + 2) (m + 1) ⊆ Θ.source) (κ : ℝ) (hκ : 0 < κ)

theorem discMap_southChart (z : EuclideanSpace ℝ (Fin (m + 2))) :
    discMap Θ hΘ κ hκ (southChart z) = Θ (discPoint (m + 1) (κ • z)) := by
  change Θ (discSphere m (dilate κ hκ (chartPointSphere (-1) neg_one_sq z)).1) = _
  rw [dilate_chartPointSphere, discSphere_chart]

theorem injective_discMap : Injective (discMap Θ hΘ κ hκ) := by
  intro s t hst
  have h1 := Θ.toPartialEquiv.injOn (hΘ (discSphere_mem _)) (hΘ (discSphere_mem _)) hst
  have h2 : (dilate κ hκ s).1 = (dilate κ hκ t).1 := by
    rw [discSphere_apply, discSphere_apply] at h1
    have h3 := (Prod.ext_iff.1 h1).1
    have h4 := add_right_cancel (Prod.ext_iff.1 (Prod.ext_iff.1 h1).2).1
    change tailProjection (m + 2) _ = tailProjection (m + 2) _ at h3
    rw [← tail_add_pole (m + 2) (dilate κ hκ s).1,
      ← tail_add_pole (m + 2) (dilate κ hκ t).1, h3, h4]
  exact (dilateDiffeomorph m κ hκ).injective (Subtype.ext h2)

theorem isSphereImmersion_discMap {f g : C(HandleSphere (m + 3), V)}
    (hf : IsSphereImmersion n f) (hg : IsSphereImmersion n g) {R a : ℝ} (ha : 0 ≤ a) (hR : a < R)
    (hfH : ∀ s : HandleSphere (m + 3), capHeight R < s.1 0 → f s = discMap Θ hΘ κ hκ s)
    (hgH : ∀ s : HandleSphere (m + 3), s.1 0 < capHeight a → g s = discMap Θ hΘ κ hκ s) :
    IsSphereImmersion n (discMap Θ hΘ κ hκ) := by
  have hlt : capHeight R < capHeight a := capHeight_lt ha hR
  have hloc (s : HandleSphere (m + 3)) :
      ∃ w : C(HandleSphere (m + 3), V), IsSphereImmersion n w ∧
        (discMap Θ hΘ κ hκ : HandleSphere (m + 3) → V) =ᶠ[𝓝 s] w := by
    rcases lt_or_ge (capHeight R) (s.1 0) with h1 | h1
    · refine ⟨f, hf, ?_⟩
      filter_upwards [(isOpen_lt continuous_const continuous_height).mem_nhds h1] with t ht
      exact (hfH t ht).symm
    · refine ⟨g, hg, ?_⟩
      filter_upwards [(isOpen_lt continuous_height continuous_const).mem_nhds
        (h1.trans_lt hlt)] with t ht
      exact (hgH t ht).symm
  refine ⟨fun s => ?_, injective_discMap Θ hΘ κ hκ, fun s => ?_⟩
  · obtain ⟨w, hw, h1⟩ := hloc s
    exact (hw.contMDiff s).congr_of_eventuallyEq h1
  · obtain ⟨w, hw, h1⟩ := hloc s
    rw [h1.mfderiv_eq]
    exact hw.injective_mfderiv s

theorem homology_comp_discMap {X : Type*} [TopologicalSpace X] (ι : C(V, X))
    (a : Homology ℤ (HandleSphere (m + 3)) (m + 2)) :
    Homology.map ℤ (ι.comp (discMap Θ hΘ κ hκ)) (m + 2) a = 0 := by
  have h03 : ((0, 3, 0) : SmoothCobordism.SphereSum.Model (m + 2) (m + 1)) ∈
      disc (m + 2) (m + 1) := by
    refine ⟨rfl, ?_⟩
    change ‖(0 : EuclideanSpace ℝ (Fin (m + 2)))‖ ^ 2 + ((3 : ℝ) - 3) ^ 2 ≤ 1
    norm_num
  obtain ⟨q, hq⟩ : ∃ q : unitInterval × HandleSphere (m + 3) →
      SmoothCobordism.SphereSum.Model (m + 2) (m + 1),
      q = fun p => (1 - (p.1 : ℝ)) • discSphere m (dilate κ hκ p.2).1 + (p.1 : ℝ) • (0, 3, 0) :=
    ⟨_, rfl⟩
  have hqd (p) : q p ∈ disc (m + 2) (m + 1) := by
    rw [hq]
    exact SmoothCobordism.HandleSlide.convex_disc _ _ (discSphere_mem _) h03 (sub_nonneg.2 p.1.2.2) p.1.2.1
      (sub_add_cancel _ _)
  have hqc : Continuous q := by
    have h1 : Continuous fun p : unitInterval × HandleSphere (m + 3) => (p.1 : ℝ) :=
      continuous_subtype_val.comp continuous_fst
    rw [hq]
    refine ((continuous_const.sub h1).smul ?_).add (h1.smul continuous_const)
    exact contDiff_discSphere.continuous.comp (continuous_subtype_val.comp
      ((contMDiff_dilate κ hκ).continuous.comp continuous_snd))
  have hhom : (ι.comp (discMap Θ hΘ κ hκ)).Homotopic
      (ContinuousMap.const _ (ι (Θ (0, 3, 0)))) := by
    refine ⟨⟨⟨fun p => ι (Θ (q p)), ι.continuous.comp
      (Θ.contMDiffOn_toFun.continuousOn.comp_continuous hqc fun p => hΘ (hqd p))⟩,
      fun s => ?_, fun s => ?_⟩⟩
    · change ι (Θ (q (0, s))) = ι (Θ (discSphere m (dilate κ hκ s).1))
      refine congrArg (fun z => ι (Θ z)) ?_
      rw [hq]
      change (1 - (0 : ℝ)) • discSphere m (dilate κ hκ s).1 + (0 : ℝ) • _ = _
      rw [sub_zero, one_smul, zero_smul, add_zero]
    · change ι (Θ (q (1, s))) = ι (Θ (0, 3, 0))
      refine congrArg (fun z => ι (Θ z)) ?_
      rw [hq]
      change (1 - (1 : ℝ)) • discSphere m (dilate κ hκ s).1 + (1 : ℝ) • _ = _
      rw [sub_self, zero_smul, zero_add, one_smul]
  rw [Homology.map_eq_of_homotopic ℤ hhom, homology_map_const_eq_zero _ (m + 1)]

theorem discMap_south (s : HandleSphere (m + 3)) (hs : s.1 0 = -1) :
    discMap Θ hΘ κ hκ s = Θ (0, 2, 0) ∧ (∀ c (hc : 0 < c), dilate c hc s = s) ∧
      s = chartPointSphere 1 (one_pow 2) 0 := by
  have htail : tailProjection (m + 2) s.1 = 0 := by
    have h2 := sphere_coords (m + 2) s
    rw [hs] at h2
    have h3 : ‖tailProjection (m + 2) s.1‖ ^ 2 = 0 := by linear_combination h2
    exact norm_eq_zero.1 (sq_eq_zero_iff.1 h3)
  have hs1 : s.1 = -poleAxis (m + 2) := by
    rw [← tail_add_pole (m + 2) s.1, htail, map_zero, zero_add, hs, neg_one_smul]
  have hsouth (c : ℝ) (hc : 0 < c) : dilate c hc s = s := by
    refine Subtype.ext ?_
    change dilateVector (m + 2) c s.1 = s.1
    have hc0 := hc.ne'
    rw [dilateVector, htail, hs, smul_zero, map_zero, zero_add, hs1, smul_smul,
      show (c ^ 2 * (1 - -1) + (1 + -1))⁻¹ * (1 + -1 - c ^ 2 * (1 - -1)) = -1 by
        field_simp
        ring, neg_one_smul]
  refine ⟨?_, hsouth, ?_⟩
  · change Θ (discSphere m (dilate κ hκ s).1) = _
    have hds : discSphere m s.1 = (0, 2, 0) := by
      rw [discSphere_apply, htail, hs]
      exact Prod.ext rfl (Prod.ext (by norm_num) rfl)
    rw [hsouth κ hκ, hds]
  · refine Subtype.ext ?_
    change s.1 = chartVector (m + 2) 1 0
    rw [chartVector_eq, smul_zero, map_zero, zero_add, norm_zero, hs1, ← neg_one_smul ℝ]
    congr 1
    norm_num

end Disc

namespace Filling

variable {n m : ℕ} {M : OrientedHomotopySphere.{u} n} (F : Filling (m + 2) M)

def interiorInclusion : C(ManifoldInterior (manifoldModel (n + 1)) F.total, F.total) :=
  ⟨ManifoldInterior.val, ManifoldInterior.continuous_val⟩

theorem isEmbeddedSphere_interiorInclusion
    {w : C(HandleSphere (m + 3), ManifoldInterior (manifoldModel (n + 1)) F.total)}
    (hw : IsSphereImmersion n w) : F.IsEmbeddedSphere (F.interiorInclusion.comp w) := by
  have hs : ContMDiff (𝓡 (m + 2)) (manifoldModel (n + 1)) ∞ (ManifoldInterior.val ∘ w) :=
    ManifoldInterior.contMDiff_val.comp hw.contMDiff
  refine ⟨?_, hs, fun s => ?_, fun s => (w s).val_mem⟩
  · exact (hs.continuous.isClosedEmbedding
      (ManifoldInterior.val_injective.comp hw.injective)).isEmbedding
  · have h := ManifoldInterior.mfderiv_eq_val (K := 𝓡 (m + 2)) (I := manifoldModel (n + 1))
      (M := F.total) w s
    change Injective (mfderiv (𝓡 (m + 2)) (manifoldModel (n + 1)) (ManifoldInterior.val ∘ w) s)
    intro a b hab
    exact hw.injective_mfderiv s
      ((DFunLike.congr_fun h a).trans (hab.trans (DFunLike.congr_fun h b).symm))

theorem extends_of_comp_diffeomorph {f : C(HandleSphere (m + 3), F.total)}
    (θ : Diffeomorph (𝓡 (m + 2)) (𝓡 (m + 2)) (HandleSphere (m + 3)) (HandleSphere (m + 3)) ∞)
    (h : F.Extends (f.comp ⟨θ, θ.continuous⟩)) : F.Extends f := by
  obtain ⟨T, hT⟩ := h
  obtain ⟨Φ, hΦ⟩ : ∃ Φ, Φ = Diffeomorph.prodCongr θ.symm
      (Diffeomorph.refl (𝓡 (m + 2 - 1 + 1)) (EuclideanSpace ℝ (Fin (m + 2 - 1 + 1))) ∞) :=
    ⟨_, rfl⟩
  refine ⟨⟨T.dim_eq, T.toFun ∘ Φ,
    ⟨T.isSmoothOpenEmbedding.isOpenEmbedding.comp Φ.toHomeomorph.isOpenEmbedding,
      fun p => (Φ.isLocalDiffeomorph p).comp (manifoldModel (n + 1)) _
        (T.isSmoothOpenEmbedding.isLocalDiffeomorph _)⟩⟩, fun s => ?_⟩
  rw [hΦ]
  change T.toFun (θ.symm s, 0) = f s
  rw [hT]
  exact congrArg f (θ.apply_symm_apply s)

theorem extends_of_comp_ambient {f : C(HandleSphere (m + 3), F.total)}
    (E : Diffeomorph (manifoldModel (n + 1)) (manifoldModel (n + 1)) F.total F.total ∞)
    (h : F.Extends ((⟨E, E.continuous⟩ : C(F.total, F.total)).comp f)) : F.Extends f := by
  obtain ⟨T, hT⟩ := h
  refine ⟨⟨T.dim_eq, E.symm ∘ T.toFun,
    ⟨E.symm.toHomeomorph.isOpenEmbedding.comp T.isSmoothOpenEmbedding.isOpenEmbedding,
      fun p => (T.isSmoothOpenEmbedding.isLocalDiffeomorph p).comp (manifoldModel (n + 1)) _
        (E.symm.isLocalDiffeomorph _)⟩⟩, fun s => ?_⟩
  change E.symm (T.toFun (s, 0)) = f s
  rw [hT]
  exact E.symm_apply_apply (f s)

theorem pathConnectedSpace_interior_total (hk : 3 ≤ m + 2) :
    PathConnectedSpace (ManifoldInterior (manifoldModel (n + 1)) F.total) := by
  have := F.isConnectedBelow.1
  have : SimplyConnectedSpace F.total :=
    simplyConnectedSpace_of_subsingleton_pi (F.isConnectedBelow.2 1 one_pos (by omega))
  obtain ⟨c, hc, h0, ho⟩ :=
    (LefschetzDuality.isCollaredManifold_range_boundaryParametrization F.boundary).1
  let C : LefschetzDuality.Collar (range F.boundary.toFun) := ⟨c, hc, h0, ho⟩
  let U : TopologicalSpace.Opens F.total := ⟨(range F.boundary)ᶜ,
    (isCompact_range F.boundaryMap.continuous).isClosed.isOpen_compl⟩
  have : SimplyConnectedSpace U := simplyConnectedSpace_compl_of_collar C
  have hU (x) : x ∈ U ↔ (manifoldModel (n + 1)).IsInteriorPoint x := by
    change x ∉ range F.boundary.toFun ↔ _
    rw [F.boundary.range_eq]
    exact (manifoldModel (n + 1)).isInteriorPoint_iff_not_isBoundaryPoint x |>.symm
  let e : U → ManifoldInterior (manifoldModel (n + 1)) F.total := fun x =>
    ManifoldInterior.mk x.1 ((hU x.1).1 x.2)
  have he : Continuous e :=
    ManifoldInterior.isOpenEmbedding_val.isEmbedding.continuous_iff.2 continuous_subtype_val
  have hes : Surjective e := fun y => ⟨⟨y.val, (hU _).2 y.val_mem⟩, rfl⟩
  exact hes.pathConnectedSpace he

theorem exists_extends_of_pasting (heven : Even (m + 3)) (hn : m + 1 + 1 + (m + 1 + 1) = n + 1)
    (A : Ambient (Fin (n + 1) → ℝ) (ManifoldInterior (manifoldModel (n + 1)) F.total))
    {f g H : C(HandleSphere (m + 3), ManifoldInterior (manifoldModel (n + 1)) F.total)}
    (hf : IsSphereImmersion n f) (hg : IsSphereImmersion n g) (hH : IsSphereImmersion n H)
    (P : Pasting n m f g H) (hfr : HasFrame (EuclideanSpace ℝ (Fin (m + 2)))
      (hH.normalData A).normal)
    (hfn : ¬F.Extends (F.interiorInclusion.comp f))
    (hgn : ¬F.Extends (F.interiorInclusion.comp g))
    (a : Homology ℤ (HandleSphere (m + 3)) (m + 2)) (ha : AddSubgroup.zmultiples a = ⊤)
    (x y : F.homology)
    (hfa : Homology.map ℤ (F.interiorInclusion.comp f) (m + 2) a = x)
    (hga : Homology.map ℤ (F.interiorInclusion.comp g) (m + 2) a = y)
    (hHa : Homology.map ℤ (F.interiorInclusion.comp H) (m + 2) a = 0) :
    ∃ e : C(HandleSphere (m + 3), F.total),
      F.IsEmbeddedSphere e ∧ F.Carries e (x + y) ∧ F.Extends e := by
  have he := P.isSphereImmersion
  have hcarries : Homology.map ℤ (F.interiorInclusion.comp P.map) (m + 2) a = x + y := by
    have hglue := homology_map_add_glue P.isOpen_inner P.isOpen_outer P.cover
      (a := F.interiorInclusion.comp f) (b := F.interiorInclusion.comp g)
      (e := F.interiorInclusion.comp P.map) (h := F.interiorInclusion.comp H)
      (fun s hs => congrArg ManifoldInterior.val (P.map_inner hs))
      (fun s hs => congrArg ManifoldInterior.val (P.map_outer hs))
      (fun s hs => congrArg ManifoldInterior.val (P.other_inner hs))
      (fun s hs => congrArg ManifoldInterior.val (P.other_outer hs)) (m + 2) a
    rw [hHa, add_zero, hfa, hga] at hglue
    exact hglue
  have hframe {w : C(HandleSphere (m + 3), ManifoldInterior (manifoldModel (n + 1)) F.total)}
      (hw : IsSphereImmersion n w) :
      HasFrame (EuclideanSpace ℝ (Fin (m + 3)))
        fun s => ((hw.normalData A).normal s).prodMap (ContinuousLinearMap.id ℝ ℝ) :=
    hasFrame_normal_prod_of_isParallelizable F.isParallelizable _ hn
  have hnot {w : C(HandleSphere (m + 3), ManifoldInterior (manifoldModel (n + 1)) F.total)}
      (hw : IsSphereImmersion n w) (h : ¬F.Extends (F.interiorInclusion.comp w)) :
      ¬HasFrame (EuclideanSpace ℝ (Fin (m + 2))) (hw.normalData A).normal := fun hfr' =>
    h (SphereData.extends_of_hasFrame_normal
      (⟨hw.normalData A, fun _ => rfl⟩ : F.SphereData (F.interiorInclusion.comp w)) hn hfr')
  have hfr' : HasFrame (EuclideanSpace ℝ (Fin (m + 2))) (he.normalData A).normal := by
    refine hasFrame_of_glued heven (hframe hf) (hframe hg) hfr (hnot hf hfn) (hnot hg hgn)
      P.isOpen_inner P.isOpen_outer P.cover
      (fun s hs => he.normal_congr hg A
        (P.map_inner.eventuallyEq_of_mem (P.isOpen_inner.mem_nhds hs)))
      (fun s hs => he.normal_congr hf A
        (P.map_outer.eventuallyEq_of_mem (P.isOpen_outer.mem_nhds hs)))
      P.retractInner P.retractOuter P.retractInner_eq P.retractOuter_eq
      (fun s => hf.normal_congr hH A (P.germ_inner s))
      (fun s => hg.normal_congr hH A (P.germ_outer s))
  exact ⟨F.interiorInclusion.comp P.map, F.isEmbeddedSphere_interiorInclusion he, ⟨a, ha, hcarries⟩,
    SphereData.extends_of_hasFrame_normal
      (⟨he.normalData A, fun _ => rfl⟩ : F.SphereData (F.interiorInclusion.comp P.map)) hn hfr'⟩

end Filling

end Novikov.HomotopySphere.EvenSurgery
