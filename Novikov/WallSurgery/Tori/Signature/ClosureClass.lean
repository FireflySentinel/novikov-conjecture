module

public import Novikov.WallSurgery.Tori.Signature.ClosureDef
public import Novikov.WallSurgery.Tori.Signature.Chain
public import Novikov.LefschetzDuality.Relative
public import Novikov.HomotopySphere.EvenSurgery.Orthogonality
public import Novikov.CollaredBoundaryClass
public import Novikov.OrientationSign

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace CategoryTheory Filter
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open OAI.AlgebraicGeometry.CycleClass.Geometric
open Novikov.LefschetzDuality (IsLocalGenerator localGenerator_congr localGenerator_push)
open Novikov.HomotopySphere.EvenSurgery (exists_relative_cycle_lift)
open scoped Manifold ContDiff unitInterval

namespace Novikov.WallSurgery.Tori

variable {k n : ℕ} {y : StructureRep k n}

attribute [local instance] ClosedOrientedManifold.charts

private theorem exists_nhds_localGenerator {d : ℕ} {Z : Type} [TopologicalSpace Z] [T2Space Z]
    [ChartedSpace (Fin d → ℝ) Z] (w : Chains ℤ Z d)
    (hw : w ∈ (singularComplex ℤ Z).cycles d) (x : Z) :
    ∀ᶠ z in 𝓝 x, (∃ e : Relative.Homology ℤ ({z}ᶜ : Set Z) d ≃ₗ[ℤ] ℤ,
      e (pointClass d w hw z) = 1) →
        ∃ e : Relative.Homology ℤ ({x}ᶜ : Set Z) d ≃ₗ[ℤ] ℤ, e (pointClass d w hw x) = 1 := by
  let T := TopCat.of Z
  let U : Set Z := (univ : Set Z)ᶜ
  let a : HomologyWithSupports.Cycles.singularHomologyWithSupport T univ d :=
    (relativeEquivChains T U d).symm
      ((Chains.supportedComplex ℤ U).projection.homologyMap d
        ((singularComplex ℤ Z).cycleClass w hw))
  have key (z : Z) :
      relativeEquivChains T ({z}ᶜ : Set Z) d
        (LocalHomologyPresheaf.Cycles.localHomologyToPoint T univ z (mem_univ z) d a) =
        pointClass d w hw z := by
    have hmaps : MapsTo (𝟙 T) U ({z}ᶜ : Set Z) := fun _ h _ => h (mem_univ _)
    refine (relativeEquivChains_natural (𝟙 T) hmaps d a).trans ?_
    rw [show relativeEquivChains T U d a = _ from LinearEquiv.apply_symm_apply _ _]
    unfold pointClass
    erw [ChainMap.homologyMap_cycleClass, ChainMap.homologyMap_cycleClass]
    refine congrArg ((Relative.complex ℤ ({z}ᶜ : Set Z)).quotientMap d) (Subtype.ext ?_)
    exact congrArg ((Chains.supportedComplex ℤ ({z}ᶜ : Set Z)).projection.f d) (push_id ℤ d w)
  let c := chartAt (Fin d → ℝ) x
  have hx : x ∈ c.source := mem_chart_source _ x
  have gen (z : Z) (hz : z ∈ c.source) :
      ∃ e : Relative.Homology ℤ ({z}ᶜ : Set Z) d ≃ₗ[ℤ] ℤ,
        e (relativeEquivChains T ({z}ᶜ : Set Z) d (chartLocalClass d c z hz)) = 1 := by
    refine ⟨(relativeEquivChains T ({z}ᶜ : Set Z) d).symm.trans (chartCoordinate d c z hz), ?_⟩
    rw [LinearEquiv.trans_apply]
    exact (congrArg (chartCoordinate d c z hz) (LinearEquiv.symm_apply_apply _ _)).trans
      (chartCoordinate_class d c z hz)
  obtain ⟨μ, hμ⟩ : ∃ μ : ℤ, LocalHomologyPresheaf.Cycles.localHomologyToPoint T univ x
      (mem_univ x) d a = μ • chartLocalClass d c x hx := by
    refine ⟨chartCoordinate d c x hx (LocalHomologyPresheaf.Cycles.localHomologyToPoint T univ x
      (mem_univ x) d a), (chartCoordinate d c x hx).injective ?_⟩
    rw [map_zsmul, chartCoordinate_class, smul_eq_mul, mul_one]
  filter_upwards [chartLocalClass_locallyConstant_multiple d c a x hx μ hμ,
    c.open_source.mem_nhds hx] with z hz hzc ⟨e, he⟩
  obtain ⟨e', he'⟩ := gen z hzc
  obtain ⟨e₀, he₀⟩ := gen x hx
  have h1 : μ * e (relativeEquivChains T ({z}ᶜ : Set Z) d (chartLocalClass d c z hzc)) = 1 := by
    rw [← he, ← key z, hz hzc, map_zsmul, map_zsmul, smul_eq_mul]
  have hμ1 : μ * μ = 1 := by
    rcases Int.eq_one_or_neg_one_of_mul_eq_one h1 with h | h <;> rw [h] <;> norm_num
  have h2 : pointClass d w hw x =
      μ • relativeEquivChains T ({x}ᶜ : Set Z) d (chartLocalClass d c x hx) := by
    rw [← key x, hμ, map_zsmul]
  rcases Int.eq_one_or_neg_one_of_mul_eq_one hμ1 with h | h
  · refine ⟨e₀, ?_⟩
    rw [h2, h, one_zsmul]
    exact he₀
  · refine ⟨e₀.trans (LinearEquiv.neg ℤ), ?_⟩
    change -e₀ (pointClass d w hw x) = 1
    rw [h2, h, neg_one_zsmul, map_neg, neg_neg]
    exact he₀

private theorem isLocalGenerator_glue {M Z : Type} [TopologicalSpace M] [T2Space M]
    [TopologicalSpace Z] [T2Space Z] (glue : C(M, Z)) (m : ℕ) (z : Chains ℤ M (m + 1)) {p : M}
    {U : Set M} (hU : IsOpen U) (hpU : p ∈ U)
    (hop : IsOpenEmbedding (glue.comp (⟨Subtype.val, continuous_subtype_val⟩ : C(U, M))))
    (hfib : ∀ q, glue q = glue p → q = p) (hz : IsLocalGenerator (m + 1) p z) :
    IsLocalGenerator (m + 1) (glue p) (push ℤ glue (m + 1) z) := by
  set j : C(U, M) := ⟨Subtype.val, continuous_subtype_val⟩ with hj
  have hjo : IsOpenEmbedding j := hU.isOpenEmbedding_subtypeVal
  have hcover : range j ∪ ({p}ᶜ : Set M) = univ := by
    refine eq_univ_of_forall fun q => ?_
    by_cases hq : q = p
    · exact Or.inl ⟨⟨p, hpU⟩, hq.symm⟩
    · exact Or.inr hq
  have hpre : j ⁻¹' {p}ᶜ = ({⟨p, hpU⟩}ᶜ : Set U) := by
    ext u
    exact not_congr ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
  obtain ⟨c, hc, v, hv⟩ := exists_relative_cycle_lift hjo {p}ᶜ isOpen_compl_singleton hcover m z
    hz.1
  rw [hpre] at hc
  have h1 : IsLocalGenerator (m + 1) p (push ℤ j (m + 1) c) := by
    refine localGenerator_congr (Submodule.mem_sup.2 ⟨_, ⟨v, rfl⟩, _, hv, ?_⟩) hz
    abel
  have h2 : IsLocalGenerator (m + 1) (⟨p, hpU⟩ : U) c := (localGenerator_push hjo hc).2 h1
  have h3 : IsLocalGenerator (m + 1) (glue p) (push ℤ (glue.comp j) (m + 1) c) :=
    (localGenerator_push hop hc).1 h2
  have hm : MapsTo glue ({p}ᶜ : Set M) ({glue p}ᶜ : Set Z) := fun q hq h => hq (hfib q h)
  refine localGenerator_congr (Submodule.mem_sup.2
    ⟨_, ⟨-push ℤ glue (m + 2) v, rfl⟩,
      _, neg_mem (push_supportedIn ℤ glue hm (m + 1) hv), ?_⟩) h3
  rw [map_neg, ← push_boundary, map_sub, map_sub, push_comp]
  abel

private theorem exists_boundary_lift {Y M Z T : Type} [TopologicalSpace Y] [TopologicalSpace M]
    [TopologicalSpace Z] [TopologicalSpace T] (g : C(Y, Z)) (hg : IsEmbedding g) (glue : C(M, Z))
    (torus : C(Z, T)) (s : C(T, Y)) (hs : (s.comp (torus.comp g)).Homotopic (ContinuousMap.id Y))
    (m : ℕ) (hm : m ≠ 0) (z : Chains ℤ M (m + 1))
    (hz : push ℤ glue m (boundary ℤ m z) ∈ supportedIn ℤ (range g) m) :
    ∃ β : Chains ℤ Y (m + 1), push ℤ g m (boundary ℤ m β) = push ℤ glue m (boundary ℤ m z) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
  rw [← image_univ, ← map_supportedIn ℤ g hg.isInducing] at hz
  obtain ⟨a, -, ha⟩ := hz
  have hac : a ∈ (singularComplex ℤ Y).cycles (d + 1) := by
    refine ((singularComplex ℤ Y).mem_cycles_succ ..).2 ?_
    change boundary ℤ d a = 0
    refine injective_push ℤ g hg.injective d ?_
    rw [map_zero, push_boundary, ha, ← push_boundary]
    have e : boundary ℤ d (boundary ℤ (d + 1) z) = 0 := (singularComplex ℤ M).d_sq d z
    rw [e, map_zero]
  set f : C(Y, T) := torus.comp g with hf
  have h0 : (inducedMap ℤ f).homologyMap (d + 1) ((singularComplex ℤ Y).cycleClass a hac) = 0 := by
    refine (ChainMap.homologyMap_cycleClass _ hac).trans ?_
    refine (Complex.cycleClass_eq_zero_iff _ _).2 ⟨push ℤ torus (d + 2) (push ℤ glue (d + 2) z), ?_⟩
    change boundary ℤ (d + 1) (push ℤ torus (d + 2) (push ℤ glue (d + 2) z)) =
      push ℤ f (d + 1) a
    rw [← push_boundary, ← push_boundary, hf, ← push_comp, ha]
  have h1 : (singularComplex ℤ Y).cycleClass a hac = 0 := by
    have e := Homology.map_eq_of_homotopic ℤ hs (d + 1)
    rw [Homology.map_comp, Homology.map_id] at e
    have e' := LinearMap.congr_fun e ((singularComplex ℤ Y).cycleClass a hac)
    change Homology.map ℤ s (d + 1) ((inducedMap ℤ f).homologyMap (d + 1)
      ((singularComplex ℤ Y).cycleClass a hac)) = (singularComplex ℤ Y).cycleClass a hac at e'
    rw [h0, map_zero] at e'
    exact e'.symm
  obtain ⟨β, hβ⟩ := (Complex.cycleClass_eq_zero_iff _ _).1 h1
  refine ⟨β, ?_⟩
  change boundary ℤ (d + 1) β = a at hβ
  rw [hβ]
  exact ha

private theorem exists_torus_section (y : StructureRep k n) :
    ∃ s : C(Torus n, y.manifold),
      (s.comp ((⟨Prod.snd, continuous_snd⟩ : C(Target k n, Torus n)).comp y.map)).Homotopic
        (ContinuousMap.id y.manifold) := by
  obtain ⟨e, he⟩ := y.isHomotopyEquiv
  let o : Disc k := ⟨0, mem_closedBall_self zero_le_one⟩
  let r : C(Target k n, Target k n) := ⟨fun p => (o, p.2), continuous_const.prodMk continuous_snd⟩
  have hmem (t : I) (v : Disc k) :
      (t : ℝ) • (v : EuclideanSpace ℝ (Fin k)) ∈ closedBall (0 : EuclideanSpace ℝ (Fin k)) 1 := by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg t.2.1]
    exact (mul_le_mul t.2.2 (mem_closedBall_zero_iff.1 v.2) (norm_nonneg _) zero_le_one).trans_eq
      (one_mul 1)
  have hr : r.Homotopic (ContinuousMap.id _) := by
    refine ⟨{ toFun := fun a => (⟨(a.1 : ℝ) • (a.2.1 : EuclideanSpace ℝ (Fin k)),
                hmem a.1 a.2.1⟩, a.2.2)
              continuous_toFun := ?_
              map_zero_left := fun p => Prod.ext (Subtype.ext ?_) rfl
              map_one_left := fun p => Prod.ext (Subtype.ext ?_) rfl }⟩
    · exact (((continuous_subtype_val.comp continuous_fst).smul
        (continuous_subtype_val.comp (continuous_fst.comp continuous_snd))).subtype_mk _).prodMk
        (continuous_snd.comp continuous_snd)
    · exact zero_smul ℝ _
    · exact one_smul ℝ _
  refine ⟨e.invFun.comp ⟨fun t => (o, t), continuous_const.prodMk continuous_id⟩, ?_⟩
  have h := (ContinuousMap.Homotopic.refl e.invFun).comp
    (hr.comp (ContinuousMap.Homotopic.refl e.toFun))
  rw [ContinuousMap.id_comp] at h
  rw [← he]
  exact h.trans e.left_inv

theorem Cobordism.exists_closure_cycle {c : Cobordism y y} (m : c.Marking) (h : 5 ≤ k + n)
    (he : Even (k + n)) {Z : Type} [TopologicalSpace Z] [T2Space Z] [CompactSpace Z]
    [SecondCountableTopology Z] [ChartedSpace (Fin (k + n + 1) → ℝ) Z]
    [IsManifold 𝓘(ℝ, Fin (k + n + 1) → ℝ) ∞ Z] (glue : C(c.data.2.manifold, Z))
    (surjective : Surjective glue)
    (glue_eq_iff : ∀ p p', glue p = glue p' ↔ Cobordism.FoldRel m p p')
    (torus : C(Z, Torus n)) (torus_glue : ∀ p, torus (glue p) = (c.data.2.map p).2) :
    ∃ (w : Chains ℤ Z (k + n + 1)) (hw : w ∈ (singularComplex ℤ Z).cycles (k + n + 1)),
      (∀ x : Z, ∃ e : Relative.Homology ℤ ({x}ᶜ : Set Z) (k + n + 1) ≃ₗ[ℤ] ℤ,
        e (pointClass (k + n + 1) w hw x) = 1) ∧
      ∃ z : Chains ℤ c.data.2.manifold (k + n + 1), c.IsFundamentalChain z ∧
        w - push ℤ glue (k + n + 1) z ∈ LinearMap.range (boundary ℤ (k + n + 1)) ⊔
          supportedIn ℤ (glue '' c.boundarySet) (k + n + 1) := by
  obtain ⟨z, hz⟩ := c.exists_isFundamentalChain h he
  have hzL := hz.isFundamentalChain (by omega)
  have hlo (q : y.manifold) : m.lower q ∈ c.boundarySet :=
    (show m.lower q ∈ lowerFace c.data.2 from m.range_lower ▸ mem_range_self q).1
  have hup (q : y.manifold) : m.upper q ∈ c.boundarySet :=
    (show m.upper q ∈ upperFace c.data.2 from m.range_upper ▸ mem_range_self q).1
  have hbd : c.boundarySet = range m.lower ∪ range m.upper := by
    refine Subset.antisymm (fun p hp => ?_)
      (union_subset (range_subset_iff.2 hlo) (range_subset_iff.2 hup))
    have hn := c.data.2.norm_map p hp
    rcases le_total (((c.data.2.map p).1 : EuclideanSpace ℝ (Fin (k + 1))) (Fin.last k)) 0 with
      hl | hl
    · exact Or.inl (m.range_lower.ge ⟨hp, hn, hl⟩)
    · exact Or.inr (m.range_upper.ge ⟨hp, hn, hl⟩)
  have hglue (q : y.manifold) : glue (m.upper q) = glue (m.lower q) :=
    (glue_eq_iff _ _).2 (Or.inr ⟨q, Or.inr ⟨rfl, rfl⟩⟩)
  have hlc : Continuous m.lower := m.isSmoothEmbedding_lower.isEmbedding.continuous
  have huc : Continuous m.upper := m.isSmoothEmbedding_upper.isEmbedding.continuous
  have hB : IsClosed c.boundarySet :=
    hbd ▸ ((isCompact_range hlc).union (isCompact_range huc)).isClosed
  let g : C(y.manifold, Z) := glue.comp ⟨m.lower, hlc⟩
  have hginj : Injective g := fun q q' hqq => by
    have inj := m.isSmoothEmbedding_lower.isEmbedding.injective
    rcases (glue_eq_iff _ _).1 hqq with e | ⟨r, ⟨e1, e2⟩ | ⟨e1, e2⟩⟩
    · exact inj e
    · exact (inj e1).trans ((m.lower_eq_upper_iff _ _).1 e2).1.symm
    · exact ((m.lower_eq_upper_iff _ _).1 e1).1.trans (inj e2).symm
  have hg : IsEmbedding g := (g.continuous.isClosedEmbedding hginj).isEmbedding
  have hrange : range g = glue '' c.boundarySet := by
    refine Subset.antisymm (range_subset_iff.2 fun q => ⟨_, hlo q, rfl⟩) ?_
    rintro x ⟨p, hp, rfl⟩
    rcases hbd.le hp with ⟨q, rfl⟩ | ⟨q, rfl⟩
    · exact ⟨q, rfl⟩
    · exact ⟨q, (hglue q).symm⟩
  have hfib (p) (hp : p ∉ c.boundarySet) (q) (hq : glue q = glue p) : q = p := by
    rcases (glue_eq_iff _ _).1 hq with e | ⟨r, ⟨-, e⟩ | ⟨-, e⟩⟩
    · exact e
    · exact absurd (e ▸ hup r) hp
    · exact absurd (e ▸ hlo r) hp
  have hsat (p) (hp : glue p ∈ glue '' c.boundarySet) : p ∈ c.boundarySet := by
    obtain ⟨b, hb, e⟩ := hp
    by_contra h'
    exact h' (hfib p h' b e ▸ hb)
  have hop : IsOpenEmbedding (glue.comp
      (⟨Subtype.val, continuous_subtype_val⟩ : C((c.boundarySetᶜ : Set c.data.2.manifold), _))) := by
    refine .of_continuous_injective_isOpenMap (ContinuousMap.continuous _)
      (fun a b e => Subtype.ext (hfib b.1 b.2 a.1 e)) fun O hO => ?_
    have hO' : IsOpen (Subtype.val '' O : Set c.data.2.manifold) :=
      hB.isOpen_compl.isOpenMap_subtype_val O hO
    have e : glue.comp (⟨Subtype.val, continuous_subtype_val⟩ :
        C((c.boundarySetᶜ : Set c.data.2.manifold), _)) '' O =
        (glue '' (Subtype.val '' O)ᶜ)ᶜ := by
      ext x
      constructor
      · rintro ⟨a, ha, rfl⟩ ⟨q, hq, e⟩
        exact hq ⟨a, ha, (hfib a.1 a.2 q e).symm⟩
      · intro hx
        obtain ⟨q, rfl⟩ := surjective x
        obtain ⟨a, ha, rfl⟩ : q ∈ Subtype.val '' O := by
          by_contra hq
          exact hx ⟨q, hq, rfl⟩
        exact ⟨a, ha, rfl⟩
    rw [e]
    exact (hO'.isClosed_compl.isCompact.image glue.continuous).isClosed.isOpen_compl
  obtain ⟨s, hs⟩ := exists_torus_section y
  have hfg : torus.comp g = (⟨Prod.snd, continuous_snd⟩ : C(Target k n, Torus n)).comp y.map :=
    ContinuousMap.ext fun q => (torus_glue _).trans (m.map_lower q).2
  have hbz : push ℤ glue (k + n) (boundary ℤ (k + n) z) ∈ supportedIn ℤ (range g) (k + n) := by
    rw [hrange]
    exact push_supportedIn ℤ glue (mapsTo_image _ _) _ hzL.boundary_mem
  obtain ⟨β, hβ⟩ := exists_boundary_lift g hg glue torus s (hfg ▸ hs) (k + n) (by omega) z hbz
  set w : Chains ℤ Z (k + n + 1) := push ℤ glue (k + n + 1) z - push ℤ g (k + n + 1) β with hwd
  have hw : w ∈ (singularComplex ℤ Z).cycles (k + n + 1) := by
    refine ((singularComplex ℤ Z).mem_cycles_succ ..).2 ?_
    change boundary ℤ (k + n) w = 0
    rw [hwd, map_sub, ← push_boundary, ← push_boundary, hβ, sub_self]
  have hgβ : push ℤ g (k + n + 1) β ∈ supportedIn ℤ (range g) (k + n + 1) := by
    rw [← image_univ]
    exact push_supportedIn ℤ g (mapsTo_image _ _) _ (mem_supportedIn_univ _)
  have hint (x : Z) (hx : x ∉ range g) : ∃ e : Relative.Homology ℤ ({x}ᶜ : Set Z) (k + n + 1) ≃ₗ[ℤ] ℤ,
      e (pointClass (k + n + 1) w hw x) = 1 := by
    obtain ⟨p, rfl⟩ := surjective x
    have hp : p ∉ c.boundarySet := fun hp => hx (hrange.ge ⟨p, hp, rfl⟩)
    have h1 := isLocalGenerator_glue glue (k + n) z hB.isOpen_compl hp hop (hfib p hp)
      (hzL.isLocalGenerator p hp)
    have h2 : IsLocalGenerator (k + n + 1) (glue p) w := by
      refine localGenerator_congr (Submodule.mem_sup_right ?_) h1
      rw [hwd, sub_sub_cancel_left]
      exact neg_mem (supportedComplex_mono (show range g ⊆ {glue p}ᶜ from
        fun _ h e => hx (e ▸ h)) _ hgβ)
    obtain ⟨hc, e, hge⟩ := h2
    refine ⟨e, Eq.trans (congrArg e ?_) hge⟩
    exact ChainMap.homologyMap_cycleClass _ _
  refine ⟨w, hw, fun x => ?_, z, hz, ?_⟩
  · by_cases hx : x ∈ range g
    swap
    · exact hint x hx
    have hcl : x ∈ closure (range g)ᶜ := by
      obtain ⟨q, rfl⟩ := hx
      obtain ⟨col, hcol, hcol0, -⟩ := (isCollaredManifold_boundary_of_eq
        (by omega : k + 1 + n = k + n + 1) c.data.2.manifold).collar
      let a : c.boundarySet := ⟨m.lower q, hlo q⟩
      have h0 : (0 : I) ∈ closure (Ioi (0 : I)) := by
        rw [closure_Ioi' ⟨1, zero_lt_one⟩]
        exact self_mem_Ici
      have h1 : m.lower q ∈ closure c.boundarySetᶜ := by
        have h2 := map_mem_closure (f := fun t : I => col (a, t)) (t := c.boundarySetᶜ)
          (hcol.continuous.comp (continuous_const.prodMk continuous_id)) h0 fun t ht hb => by
            have e := hcol.injective (hcol0 ⟨_, hb⟩)
            exact ht.ne (congrArg (fun p => ((p.2 : I) : ℝ)) e)
        simp only [hcol0] at h2
        exact h2
      change glue (m.lower q) ∈ closure (range g)ᶜ
      exact map_mem_closure glue.continuous h1 fun p hp hr => hp (hsat p (hrange.le hr))
    obtain ⟨u, hu, hg'⟩ := ((mem_closure_iff_frequently.1 hcl).and_eventually
      (exists_nhds_localGenerator w hw x)).exists
    exact hg' (hint u hu)
  · rw [hwd, sub_sub_cancel_left]
    exact neg_mem (Submodule.mem_sup_right (hrange ▸ hgβ))

end Novikov.WallSurgery.Tori
