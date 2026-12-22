module

public import Novikov.TopologicalBordism.Positive
public import Novikov.TopologicalBordism.NormalBundle
public import Novikov.TopologicalBordism.Bordant

@[expose] public section

noncomputable section

open Set Topology Filter CategoryTheory
open OAI.Topology.SingularHomology OAI.AlgebraicGeometry.CycleClass.Geometric

namespace Novikov

open MicrobundleThomSpace TopologicalMicrobundle

def orientedUniversalNeighborhood (k : ℕ) :
    (orientedUniversalTwist k).universalMicrobundle.EuclideanBundleNeighborhood where
  total := univ
  isOpen_total := isOpen_univ
  section_mem _ := mem_univ _
  locallyTrivial x := by
    obtain ⟨c, hx⟩ := (orientedUniversalTwist k).exists_chart x
    have hmem (w : RealizationModel (orientedBundleClassifyingSimplicialSet k) × (Fin k → ℝ))
        (hw : w.1 ∈ c.baseSet) : c.inverse w.1 w.2 ∈ c.totalSet := by
      change (orientedUniversalTwist k).projection (c.inverse w.1 w.2) ∈ c.baseSet
      rw [c.projection_inverse]
      exact hw
    let e : OpenPartialHomeomorph
        (RealizationModel (orientedBundleClassifyingSimplicialSet k) × (Fin k → ℝ))
        (orientedUniversalTwist k).Total :=
      { toFun := fun w => c.inverse w.1 w.2
        invFun := c.coord
        source := c.baseSet ×ˢ univ
        target := c.totalSet
        map_source' := fun w hw => hmem w hw.1
        map_target' := fun z hz => ⟨by
          rw [c.coord_fst]
          exact hz, mem_univ _⟩
        left_inv' := fun w hw => c.coord_inverse w.1 hw.1 w.2
        right_inv' := fun z hz => c.inverse_coord z hz
        open_source := c.isOpen_baseSet.prod isOpen_univ
        open_target := c.isOpen_totalSet
        continuousOn_toFun := by
          rw [continuousOn_iff_continuous_domRestrict]
          exact c.continuous_inverse.comp (show Continuous
              fun w : ↥(c.baseSet ×ˢ (univ : Set (Fin k → ℝ))) =>
                ((⟨w.1.1, w.2.1⟩ : c.baseSet), w.1.2) from
            ((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
              (continuous_snd.comp continuous_subtype_val))
        continuousOn_invFun := c.continuousOn_coord }
    refine ⟨c.baseSet, e, hx, c.isOpen_baseSet, rfl, (univ_inter _).symm, fun w hw => ?_,
      fun y hy => ?_⟩
    · exact c.projection_inverse w.1 w.2
    · change c.inverse y 0 = (orientedUniversalTwist k).zeroSection y
      have h : (orientedUniversalTwist k).zeroSection y ∈ c.totalSet := by
        change (orientedUniversalTwist k).projection
          ((orientedUniversalTwist k).zeroSection y) ∈ c.baseSet
        rw [(orientedUniversalTwist k).projection_zeroSection]
        exact hy
      have e' := c.inverse_coord _ h
      rwa [c.coord_zeroSection y hy] at e'

theorem chartLocalClass_refl (m : ℕ) (v : Fin m → ℝ) :
    chartLocalClass m (OpenPartialHomeomorph.refl (Fin m → ℝ)) v (mem_univ v) =
      ClosedBall.Cycles.realCoordinatePointClass m v := by
  have h : (LocalChartMaps.Cycles.openPartialLocalHomologyIsoTo
      (X := TopCat.of (Fin m → ℝ)) (Y := TopCat.of (Fin m → ℝ))
      (OpenPartialHomeomorph.refl (Fin m → ℝ)) v v (mem_univ v) rfl m).hom = 𝟙 _ :=
    LocalChartMaps.Cycles.openPartialLocalHomologyIsoTo_eq_id
      (X := TopCat.of (Fin m → ℝ)) (OpenPartialHomeomorph.refl (Fin m → ℝ)) v (mem_univ v)
      (fun _ _ => rfl) m
  have e : LocalHomologyCharts.Cycles.openPartialHomeomorphLocalHomologyIso
      (X := TopCat.of (Fin m → ℝ)) (Y := TopCat.of (Fin m → ℝ))
      (OpenPartialHomeomorph.refl (Fin m → ℝ)) v (mem_univ v) m = Iso.refl _ := by
    refine Iso.ext ((Category.comp_id _).symm.trans ?_)
    exact h
  refine (chartLocalClass_eq_coordinate m (OpenPartialHomeomorph.refl (Fin m → ℝ)) v
    (mem_univ v)).trans ?_
  exact congrArg (fun i => i.inv (ClosedBall.Cycles.realCoordinatePointClass m v)) e

theorem exists_closedBall_multiple (m : ℕ) (r : ℝ) (hr : 0 ≤ r)
    (b : Relative.Homology ℤ (Metric.closedBall (0 : Fin m → ℝ) r)ᶜ m) :
    ∃ n : ℤ, ∀ (v : Fin m → ℝ), v ∈ Metric.closedBall (0 : Fin m → ℝ) r →
      ∀ h : MapsTo (ContinuousMap.id (Fin m → ℝ)) (Metric.closedBall (0 : Fin m → ℝ) r)ᶜ
        ({v}ᶜ : Set (Fin m → ℝ)),
      (Relative.inducedMap ℤ (Metric.closedBall (0 : Fin m → ℝ) r)ᶜ ({v}ᶜ : Set (Fin m → ℝ))
        (ContinuousMap.id _) h).homologyMap m b =
        n • (Relative.inducedMap ℤ ({0}ᶜ : Set (Fin m → ℝ)) ({v}ᶜ : Set (Fin m → ℝ))
          (translationMap m v) (mapsTo_translationMap m v)).homologyMap m
          (localStandardClass m) := by
  obtain ⟨a, rfl⟩ := (relativeEquivChains (TopCat.of (Fin m → ℝ))
    (Metric.closedBall (0 : Fin m → ℝ) r)ᶜ m).surjective b
  let I := (ClosedBall.Cycles.realClosedBallTopHomologyIso m r hr).toLinearEquiv
  have ha : a = I a • ClosedBall.Cycles.realClosedBallClass m r hr := by
    apply I.injective
    have e : I (ClosedBall.Cycles.realClosedBallClass m r hr) = 1 := I.apply_symm_apply 1
    rw [map_zsmul, e, smul_eq_mul, mul_one]
  refine ⟨I a, fun v hv h => ?_⟩
  have key : (relativeEquivChains (TopCat.of (Fin m → ℝ)) ({v}ᶜ : Set (Fin m → ℝ)) m)
      (ClosedBall.Cycles.closedBallPointHomologyMap (Fin m → ℝ) r v hv m a) =
      (Relative.inducedMap ℤ (Metric.closedBall (0 : Fin m → ℝ) r)ᶜ ({v}ᶜ : Set (Fin m → ℝ))
        (ContinuousMap.id _) h).homologyMap m
        (relativeEquivChains (TopCat.of (Fin m → ℝ))
          (Metric.closedBall (0 : Fin m → ℝ) r)ᶜ m a) :=
    relativeEquivChains_natural (𝟙 (TopCat.of (Fin m → ℝ)))
      (ClosedBall.Cycles.closedBallOutside_mapsTo_point (Fin m → ℝ) r v hv) m a
  have hpt : ClosedBall.Cycles.closedBallPointHomologyMap (Fin m → ℝ) r v hv m a =
      I a • ClosedBall.Cycles.realCoordinatePointClass m v := by
    refine (congrArg (ClosedBall.Cycles.closedBallPointHomologyMap (Fin m → ℝ) r v hv m) ha).trans
      ((map_zsmul (ClosedBall.Cycles.closedBallPointHomologyMap (Fin m → ℝ) r v hv m).hom _ _).trans
        (congrArg (I a • ·) (ClosedBall.Cycles.realClosedBallClass_atPoint m r hr v hv)))
  rw [← key, hpt, map_zsmul, translationClass_eq_chartLocalClass]
  refine congrArg (fun z => I a • relativeEquivChains (TopCat.of (Fin m → ℝ))
    ({v}ᶜ : Set (Fin m → ℝ)) m z) ?_
  exact (chartLocalClass_refl m v).symm

theorem compatibleLocalClasses_point_eq_of_frame {m k : ℕ} {L : Set (Fin (m + k) → ℝ)}
    [ChartedSpace (Fin m → ℝ) L]
    (o : ∀ x : L, Relative.Homology ℤ ({x}ᶜ : Set L) m) (ho : CompatibleLocalClasses m o)
    (p : ProductFrame (Subtype.val : L → Fin (m + k) → ℝ)) (s : ℤ)
    (h0 : o (p.base 0) = s • p.classAt 0 (p.base 0) rfl) :
    ∃ r : ℝ, 0 < r ∧ ∀ u : Fin m → ℝ, ‖u‖ ≤ r → o (p.base u) = s • p.classAt u (p.base u) rfl := by
  obtain ⟨V, hV, hVo⟩ := ho (p.base 0)
  have hn : p.base ⁻¹' V ∈ 𝓝 (0 : Fin m → ℝ) :=
    p.isOpenEmbedding_base.continuous.continuousAt.preimage_mem_nhds hV
  obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hn
  refine ⟨r, hr, fun u hu => ?_⟩
  let B : Set (Fin m → ℝ) := Metric.closedBall 0 r
  let C : Set L := p.base '' B
  have hC : IsCompact C := (isCompact_closedBall _ _).image p.isOpenEmbedding_base.continuous
  obtain ⟨b, hb⟩ := hVo C (by
    rintro _ ⟨v, hv, rfl⟩
    exact hsub hv) hC
  have hBC : MapsTo p.baseMap Bᶜ Cᶜ := fun v hv h =>
    hv ((p.isOpenEmbedding_base.injective.mem_set_image).mp h)
  have hq : (Relative.inducedMap ℤ Bᶜ Cᶜ p.baseMap hBC).QuasiIso := by
    refine relativeExcision_of_preimage p.baseMap ?_ _ hC.isClosed.isOpen_compl
      p.isOpenEmbedding_base ?_
    · ext v
      exact not_congr (p.isOpenEmbedding_base.injective.mem_set_image).symm
    · refine eq_univ_of_forall fun z => ?_
      by_cases h : z ∈ C
      · obtain ⟨v, -, rfl⟩ := h
        exact Or.inl (mem_range_self v)
      · exact Or.inr h
  obtain ⟨b', hb'⟩ := (hq m).2 b
  obtain ⟨n, hn⟩ := exists_closedBall_multiple m r hr.le b'
  have hres (v : Fin m → ℝ) (hv : v ∈ B) : o (p.base v) = n • p.classAt v (p.base v) rfl := by
    have hBv : MapsTo (ContinuousMap.id (Fin m → ℝ)) Bᶜ ({v}ᶜ : Set (Fin m → ℝ)) :=
      fun w hw (e : w = v) => hw (e ▸ hv)
    have h1 := hn v hv hBv
    have h2 := relativeInducedMap_comp p.baseMap (ContinuousMap.id L) hBC
      (show MapsTo (ContinuousMap.id L) Cᶜ ({p.base v}ᶜ : Set L) from
        fun z hz (e : z = p.base v) => hz (e ▸ mem_image_of_mem _ hv)) m b'
    have h3 := relativeInducedMap_comp (ContinuousMap.id (Fin m → ℝ)) p.baseMap hBv
      (p.mapsTo_baseMap v _ rfl) m b'
    rw [← hb (p.base v) (mem_image_of_mem _ hv), ← hb']
    refine h2.trans (h3.symm.trans ?_)
    rw [h1, map_zsmul, p.classAt_eq_push v _ rfl]
  have hns : n = s := by
    have h := hres 0 (Metric.mem_closedBall_self hr.le)
    rw [h0] at h
    obtain ⟨e, he⟩ := p.classAt_generator 0 (p.base 0) rfl
    have h' := congrArg e h
    rw [map_zsmul, map_zsmul, he] at h'
    simpa using h'.symm
  rw [← hns]
  exact hres u (by
    change u ∈ Metric.closedBall (0 : Fin m → ℝ) r
    rwa [Metric.mem_closedBall, dist_zero_right])

structure OrientedFrame {m k : ℕ} {L : Set (Fin (m + k) → ℝ)} (ν : NormalMicrobundle L k)
    (o : ∀ x : L, Relative.Homology ℤ ({x}ᶜ : Set L) m) where
  frame : ProductFrame (Subtype.val : L → Fin (m + k) → ℝ)
  fibered : FiberedFrame ν frame
  radius : ℝ
  radius_pos : 0 < radius
  agrees : ∀ u : Fin m → ℝ, ‖u‖ < radius →
    o (frame.base u) = frame.sign u • frame.classAt u (frame.base u) rfl

theorem exists_orientedFrame {m k : ℕ} (hk : 0 < k) {L : Set (Fin (m + k) → ℝ)}
    [ChartedSpace (Fin m → ℝ) L] (ν : NormalMicrobundle L k)
    (o : ∀ x : L, Relative.Homology ℤ ({x}ᶜ : Set L) m) (ho : CompatibleLocalClasses m o)
    (hg : ∀ x, ∃ e : Relative.Homology ℤ ({x}ᶜ : Set L) m ≃ₗ[ℤ] ℤ, e (o x) = 1) (x : L) :
    ∃ q : OrientedFrame ν o, q.frame.base 0 = x := by
  obtain ⟨p, hp0, -, hp⟩ := exists_fiberedFrame ν isOpen_univ x (mem_univ x)
  have key : ∀ (p : ProductFrame (Subtype.val : L → Fin (m + k) → ℝ)), p.base 0 = x →
      FiberedFrame ν p → o (p.base 0) = p.sign 0 • p.classAt 0 (p.base 0) rfl →
      ∃ q : OrientedFrame ν o, q.frame.base 0 = x := by
    intro p hp0 hp h
    obtain ⟨r, hr, hag⟩ := compatibleLocalClasses_point_eq_of_frame o ho p (p.sign 0) h
    exact ⟨⟨p, hp, r, hr, fun u hu => by rw [p.sign_eq_sign_zero u]; exact hag u hu.le⟩, hp0⟩
  obtain ⟨e₁, he₁⟩ := hg (p.base 0)
  obtain ⟨e₂, he₂⟩ := p.classAt_generator 0 (p.base 0) rfl
  have hsgn : o (p.base 0) = p.classAt 0 (p.base 0) rfl ∨
      o (p.base 0) = -p.classAt 0 (p.base 0) rfl := by
    set c := e₂ (o (p.base 0)) with hc
    have ho : o (p.base 0) = c • p.classAt 0 (p.base 0) rfl := by
      apply e₂.injective
      rw [map_zsmul, he₂, smul_eq_mul, mul_one]
    have hu : c * e₁ (p.classAt 0 (p.base 0) rfl) = 1 := by
      have h := congrArg e₁ ho
      rwa [he₁, map_zsmul, smul_eq_mul, eq_comm] at h
    rcases Int.eq_one_or_neg_one_of_mul_eq_one hu with h | h
    · exact Or.inl (by rw [ho, h, one_smul])
    · exact Or.inr (by rw [ho, h, neg_one_smul])
  have hs : p.sign 0 = 1 ∨ p.sign 0 = -1 := by
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' (p.sign_mul_self 0) with ⟨h, -⟩ | ⟨h, -⟩
    exacts [Or.inl h, Or.inr h]
  by_cases hgood : o (p.base 0) = p.sign 0 • p.classAt 0 (p.base 0) rfl
  · exact key p hp0 hp hgood
  have hbad : o (p.base 0) = -(p.sign 0 • p.classAt 0 (p.base 0) rfl) := by
    rcases hs with h | h <;> rcases hsgn with h' | h'
    · exact absurd (by rw [h, one_smul]; exact h') hgood
    · rw [h, one_smul]
      exact h'
    · rw [h, neg_one_smul, neg_neg]
      exact h'
    · exact absurd (by rw [h, neg_one_smul]; exact h') hgood
  obtain ⟨ρ, hρ0, hρd⟩ := exists_reflection hk
  let q := p.reparametrize id IsOpenEmbedding.id ρ ρ.isOpenEmbedding hρ0
  have hq : FiberedFrame ν q := fun z => hp (z.1, ρ z.2)
  have hsign : q.sign 0 = -p.sign 0 := by
    have gp : IsEmbeddingGerm (p.germ 0) := by
      refine .of_injective (p.continuous_germ.comp (continuous_const.prodMk continuous_id))
        (fun a b h => ?_) ((p.germ_eq_zero_iff 0 0).mpr rfl)
      have h' := p.isOpenEmbedding_total.injective (sub_left_inj.mp h)
      exact splitCoordinatesMap_injective m k (Prod.ext
        (add_left_cancel (congrArg Prod.fst h' :)) (congrArg Prod.snd h' :))
    let R : C(Fin (m + k) → ℝ, Fin (m + k) → ℝ) := blockMap (ContinuousMap.id (Fin m → ℝ))
      ((⟨ρ, ρ.continuous⟩ : C(Fin k → ℝ, Fin k → ℝ)).comp ContinuousMap.snd)
    have hρp : PunctureMap ⟨ρ, ρ.continuous⟩ := fun v hv e =>
      hv (ρ.injective (e.trans hρ0.symm))
    have hRp : PunctureMap R := punctureMap_blockMap (punctureMap_id m) hρp
    have hRinj : Function.Injective R := by
      intro a b h
      have h1 := congrArg (fun v : Fin (m + k) → ℝ => fun i => v (Fin.castAdd k i)) h
      have h2 := congrArg (fun v : Fin (m + k) → ℝ => fun j => v (Fin.natAdd m j)) h
      have e1 : (fun i => a (Fin.castAdd k i)) = fun i => b (Fin.castAdd k i) := by
        funext i
        have := congrFun h1 i
        change Fin.append _ _ (Fin.castAdd k i) = Fin.append _ _ (Fin.castAdd k i) at this
        rwa [Fin.append_left, Fin.append_left] at this
      have e2 : (fun j => a (Fin.natAdd m j)) = fun j => b (Fin.natAdd m j) := by
        refine ρ.injective (funext fun j => ?_)
        have := congrFun h2 j
        change Fin.append _ _ (Fin.natAdd m j) = Fin.append _ _ (Fin.natAdd m j) at this
        rwa [Fin.append_right, Fin.append_right] at this
      exact splitCoordinatesMap_injective m k (Prod.ext e1 e2)
    have hR0 : R 0 = 0 := by
      change Fin.append _ _ = 0
      exact (append_eq_zero_iff _ _).mpr ⟨rfl, hρ0⟩
    have gR : IsEmbeddingGerm (R : (Fin (m + k) → ℝ) → (Fin (m + k) → ℝ)) :=
      .of_injective R.continuous hRinj hR0
    have hRd : germDegree (R : (Fin (m + k) → ℝ) → (Fin (m + k) → ℝ)) = -1 := by
      rw [germDegree_eq_localDegree R hRp (.of_forall fun _ => rfl) gR.isPunctureGerm,
        localDegree_blockMap (ContinuousMap.id (Fin m → ℝ)) _ (punctureMap_id m) hρp,
        localDegree_id, one_mul]
      have gρ : IsEmbeddingGerm (ρ : (Fin k → ℝ) → (Fin k → ℝ)) :=
        .of_injective ρ.continuous ρ.injective hρ0
      exact (germDegree_eq_localDegree (f := ρ) ⟨ρ, ρ.continuous⟩ hρp (.of_forall fun _ => rfl)
        gρ.isPunctureGerm).symm.trans hρd
    have e : q.germ 0 = p.germ 0 ∘ R := by
      funext z
      have h1 : leftCoordinates m k (R z) = leftCoordinates m k z :=
        funext fun i => Fin.append_left _ _ i
      have h2 : rightCoordinates m k (R z) = ρ (rightCoordinates m k z) :=
        funext fun j => Fin.append_right _ _ j
      change p.total (0 + leftCoordinates m k z, ρ (rightCoordinates m k z)) -
        p.total (0, ρ 0) =
        p.total (0 + leftCoordinates m k (R z), rightCoordinates m k (R z)) - p.total (0, 0)
      rw [h1, h2, hρ0]
    unfold ProductFrame.sign
    rw [e, gp.degree_comp gR, hRd, mul_neg_one]
  have hclass : q.classAt 0 (q.base 0) rfl = p.classAt 0 (p.base 0) rfl := rfl
  refine key q hp0 hq ?_
  change o (p.base 0) = q.sign 0 • p.classAt 0 (p.base 0) rfl
  rw [hsign, neg_smul]
  exact hbad

theorem OrientedFrame.localDegree_transition {m k : ℕ} {L : Set (Fin (m + k) → ℝ)}
    {ν : NormalMicrobundle L k} {o : ∀ x : L, Relative.Homology ℤ ({x}ᶜ : Set L) m}
    (q q' : OrientedFrame ν o) (u u' : Fin m → ℝ) (hu : ‖u‖ < q.radius) (hu' : ‖u'‖ < q'.radius)
    (τ : C(Fin m → ℝ, Fin m → ℝ)) (γ : C((Fin m → ℝ) × (Fin k → ℝ), Fin k → ℝ))
    (hτ0 : τ 0 = 0) (hτ : PunctureMap τ) (hγ : PunctureMap (fiberSlice γ 0))
    (hbase : ∀ᶠ v in 𝓝 0, q.frame.base (u + v) = q'.frame.base (u' + τ v))
    (htotal : ∀ᶠ z in 𝓝 0,
      q.frame.total (u + z.1, z.2) = q'.frame.total (u' + τ z.1, γ z)) :
    localDegree (fiberSlice γ 0) hγ = 1 := by
  have hb : q.frame.base u = q'.frame.base u' := by
    have e := hbase.self_of_nhds
    rwa [add_zero, hτ0, add_zero] at e
  have hs := ProductFrame.sign_eq_of_transition τ γ hτ0 hτ hγ hbase htotal
  have hc := ProductFrame.classAt_eq_of_baseChange τ hτ hbase (q.frame.base u) rfl hb.symm
  have h1 := q.agrees u hu
  have h2 : o (q.frame.base u) =
      q'.frame.sign u' • q'.frame.classAt u' (q.frame.base u) hb.symm := by
    have key : ∀ (x : L) (h : q'.frame.base u' = x),
        o x = q'.frame.sign u' • q'.frame.classAt u' x h := by
      rintro x rfl
      exact q'.agrees u' hu'
    exact key _ hb.symm
  obtain ⟨e, he⟩ := q'.frame.classAt_generator u' (q.frame.base u) hb.symm
  have h := h1.symm.trans h2
  rw [hc, smul_smul] at h
  have h' := congrArg e h
  rw [map_zsmul, map_zsmul, he, smul_eq_mul, smul_eq_mul, mul_one, mul_one, hs] at h'
  set a := localDegree τ hτ
  set b := localDegree (fiberSlice γ 0) hγ
  set c := q'.frame.sign u'
  have hc1 : c * c = 1 := q'.frame.sign_mul_self u'
  have hq : q.frame.sign u * q.frame.sign u = 1 := q.frame.sign_mul_self u
  rw [hs] at hq
  change c * (a * b) * (c * (a * b)) = 1 at hq
  have hab : (a * a) * (b * b) = 1 := by
    have e : c * (a * b) * (c * (a * b)) = (c * c) * ((a * a) * (b * b)) := by ring
    rw [e, hc1, one_mul] at hq
    exact hq
  have ha : a * a = 1 := by
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' hab with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact h1
    · have := mul_self_nonneg a
      omega
  have h3 : c * ((a * a) * b) = c * 1 := by
    rw [mul_one]
    calc c * ((a * a) * b) = c * (a * b) * a := by ring
      _ = c := h'
  have h4 := mul_left_cancel₀ (show c ≠ 0 from fun h0 => by rw [h0, zero_mul] at hc1; omega) h3
  rwa [ha, one_mul] at h4

def frameOrientation {d k : ℕ} (hk : 0 < k) {L : Set (Fin (d + k) → ℝ)}
    [ChartedSpace (Fin d → ℝ) L] (ν₀ : NormalMicrobundle L k)
    (o : ∀ x : L, Relative.Homology ℤ ({x}ᶜ : Set L) d) (ho : CompatibleLocalClasses d o)
    (hog : ∀ x, ∃ e : Relative.Homology ℤ ({x}ᶜ : Set L) d ≃ₗ[ℤ] ℤ, e (o x) = 1) :
    MicrobundleOrientation ν₀.bundle :=
  have hball (q : OrientedFrame ν₀ o) : IsOpen (q.frame.total ''
      (Metric.ball 0 q.radius ×ˢ univ)) :=
    q.frame.isOpenEmbedding_total.isOpenMap _ (Metric.isOpen_ball.prod isOpen_univ)
  have hbase_total (q : OrientedFrame ν₀ o) (z : (Fin d → ℝ) × (Fin k → ℝ)) :
      ∃ h : q.frame.total z ∈ ν₀.total,
        ν₀.bundle.projection ⟨q.frame.total z, h⟩ = q.frame.base z.1 := q.fibered z
  { Index := OrientedFrame ν₀ o
    chart := fun q => by
      let t := q.frame.isOpenEmbedding_total.toOpenPartialHomeomorph q.frame.total
      let b := q.frame.isOpenEmbedding_base.toOpenPartialHomeomorph q.frame.base
      have ht (z) : t.symm (q.frame.total z) = z :=
        q.frame.isOpenEmbedding_total.toOpenPartialHomeomorph_left_inv q.frame.total
      have hbl (u) : b.symm (q.frame.base u) = u :=
        q.frame.isOpenEmbedding_base.toOpenPartialHomeomorph_left_inv q.frame.base
      let S : Set ν₀.total := Subtype.val ⁻¹' (q.frame.total ''
        (Metric.ball 0 q.radius ×ˢ univ))
      let T : Set (L × (Fin k → ℝ)) := (q.frame.base '' Metric.ball 0 q.radius) ×ˢ univ
      have hmem (w : L × (Fin k → ℝ)) : q.frame.total (b.symm w.1, w.2) ∈ ν₀.total :=
        (hbase_total q _).choose
      let inv : L × (Fin k → ℝ) → ν₀.total := fun w => ⟨_, hmem w⟩
      have hfw (u : Fin d → ℝ) (w : Fin k → ℝ) (z : ν₀.total)
          (hz : z.1 = q.frame.total (u, w)) :
          (ν₀.bundle.projection z, (t.symm z.1).2) = (q.frame.base u, w) := by
        obtain ⟨h, hπ⟩ := hbase_total q (u, w)
        have e' : z = ⟨q.frame.total (u, w), h⟩ := Subtype.ext hz
        rw [hz, ht, e', hπ]
      have htc : ContinuousOn t.symm (range q.frame.total) := by
        have h := t.continuousOn_symm
        rwa [show t.target = range q.frame.total from
          q.frame.isOpenEmbedding_total.toOpenPartialHomeomorph_target _] at h
      have hbc : ContinuousOn b.symm (range q.frame.base) := by
        have h := b.continuousOn_symm
        rwa [show b.target = range q.frame.base from
          q.frame.isOpenEmbedding_base.toOpenPartialHomeomorph_target _] at h
      exact
        { toFun := fun z => (ν₀.bundle.projection z, (t.symm z.1).2)
          invFun := inv
          source := S
          target := T
          map_source' := fun z hz => by
            obtain ⟨⟨u, w⟩, hu, hz'⟩ := hz
            rw [hfw u w z hz'.symm]
            exact ⟨mem_image_of_mem _ hu.1, mem_univ _⟩
          map_target' := fun w hw => by
            obtain ⟨⟨u, hu, hw1⟩, -⟩ := hw
            refine ⟨(b.symm w.1, w.2), ⟨?_, mem_univ _⟩, rfl⟩
            rw [← hw1, hbl]
            exact hu
          left_inv' := fun z hz => by
            obtain ⟨⟨u, w⟩, -, hz'⟩ := hz
            rw [hfw u w z hz'.symm]
            refine Subtype.ext ?_
            change q.frame.total (b.symm (q.frame.base u), w) = z.1
            rw [hbl]
            exact hz'
          right_inv' := fun w hw => by
            obtain ⟨⟨u, -, hw1⟩, -⟩ := hw
            have h := hfw (b.symm w.1) w.2 (inv w) rfl
            rw [← hw1, hbl] at h
            rw [h]
            exact Prod.ext hw1 rfl
          open_source := (hball q).preimage continuous_subtype_val
          open_target := (q.frame.isOpenEmbedding_base.isOpenMap _ Metric.isOpen_ball).prod
            isOpen_univ
          continuousOn_toFun := by
            refine ν₀.bundle.projection.continuous.continuousOn.prodMk
              (continuous_snd.comp_continuousOn (htc.comp
                continuous_subtype_val.continuousOn fun z hz => ?_))
            obtain ⟨w, -, hz'⟩ := hz
            exact ⟨w, hz'⟩
          continuousOn_invFun := by
            rw [continuousOn_iff_continuous_domRestrict]
            refine Continuous.subtype_mk (q.frame.isOpenEmbedding_total.continuous.comp
              (Continuous.prodMk ?_ (continuous_snd.comp continuous_subtype_val))) _
            refine hbc.comp_continuous (continuous_fst.comp continuous_subtype_val)
              fun w => ?_
            obtain ⟨u, -, h⟩ := w.2.1
            exact ⟨u, h⟩ }
    projection := fun _ _ _ => rfl
    zero := fun q x hx => by
      obtain ⟨⟨u, w⟩, -, hz⟩ := hx
      have hz' : (ν₀.bundle.sectionMap x).1 = q.frame.total (u, w) := hz.symm
      obtain ⟨h, hπ⟩ := hbase_total q (u, w)
      have e' : ν₀.bundle.sectionMap x = ⟨q.frame.total (u, w), h⟩ := Subtype.ext hz'
      have hx' : x = q.frame.base u := by
        rw [← hπ, ← e', ν₀.bundle.projection_section]
      have hw : w = 0 := by
        have h2 : q.frame.total (u, w) = q.frame.total (u, 0) := by
          rw [q.frame.total_zero, ← hx', ← hz', ν₀.section_eq]
        exact congrArg Prod.snd (q.frame.isOpenEmbedding_total.injective h2)
      refine Prod.ext (ν₀.bundle.projection_section x) ?_
      change ((q.frame.isOpenEmbedding_total.toOpenPartialHomeomorph q.frame.total).symm
        (ν₀.bundle.sectionMap x).1).2 = 0
      rw [hz', q.frame.isOpenEmbedding_total.toOpenPartialHomeomorph_left_inv q.frame.total]
      exact hw
    cover := fun x => by
      obtain ⟨q, hq⟩ := exists_orientedFrame hk ν₀ o ho hog x
      refine ⟨q, (0, 0), ⟨Metric.mem_ball_self q.radius_pos, mem_univ _⟩, ?_⟩
      change q.frame.total (0, 0) = (ν₀.bundle.sectionMap x).1
      rw [q.frame.total_zero, hq, ν₀.section_eq]
    compatible := fun q q' x hx hx' => by
      obtain ⟨⟨u, w⟩, hu, hz⟩ := hx
      obtain ⟨⟨u', w'⟩, hu', hz'⟩ := hx'
      have key (q : OrientedFrame ν₀ o) (u : Fin d → ℝ) (w : Fin k → ℝ)
          (hz : q.frame.total (u, w) = (ν₀.bundle.sectionMap x).1) :
          x = q.frame.base u ∧ w = 0 := by
        obtain ⟨h, hπ⟩ := hbase_total q (u, w)
        have e' : ν₀.bundle.sectionMap x = ⟨q.frame.total (u, w), h⟩ := Subtype.ext hz.symm
        have hx' : x = q.frame.base u := by
          rw [← hπ, ← e', ν₀.bundle.projection_section]
        have h2 : q.frame.total (u, w) = q.frame.total (u, 0) := by
          rw [q.frame.total_zero, ← hx', hz, ν₀.section_eq]
        exact ⟨hx', congrArg Prod.snd (q.frame.isOpenEmbedding_total.injective h2)⟩
      have hxu := (key q u w hz).1
      have hxu' := (key q' u' w' hz').1
      have hbb : q.frame.base u = q'.frame.base u' := hxu.symm.trans hxu'
      obtain ⟨τ, γ, hτ0, hτ, hγ, hbase, htot⟩ :=
        exists_transition ν₀ q.fibered q'.fibered hbb
      have hdeg := OrientedFrame.localDegree_transition q q' u u'
        (by rw [← dist_zero_right]; exact hu.1) (by rw [← dist_zero_right]; exact hu'.1)
        τ γ hτ0 hτ hγ hbase htot
      have htot0 : ∀ᶠ v in 𝓝 (0 : Fin k → ℝ),
          q.frame.total (u, v) = q'.frame.total (u', γ (0, v)) := by
        have hc : Tendsto (fun v : Fin k → ℝ => ((0 : Fin d → ℝ), v)) (𝓝 0) (𝓝 0) :=
          (continuous_const.prodMk continuous_id).tendsto' 0 0 rfl
        filter_upwards [hc.eventually htot] with v hv
        change q.frame.total (u + 0, v) = q'.frame.total (u' + τ 0, γ (0, v)) at hv
        rwa [add_zero, hτ0, add_zero] at hv
      have hbl : (q.frame.isOpenEmbedding_base.toOpenPartialHomeomorph q.frame.base).symm x =
          u := by
        rw [hxu]
        exact q.frame.isOpenEmbedding_base.toOpenPartialHomeomorph_left_inv q.frame.base
      have ev : (fun v => ((q'.frame.isOpenEmbedding_total.toOpenPartialHomeomorph
            q'.frame.total).symm (q.frame.total
            ((q.frame.isOpenEmbedding_base.toOpenPartialHomeomorph q.frame.base).symm x,
              v))).2) =ᶠ[𝓝 0] fiberSlice γ 0 := by
        filter_upwards [htot0] with v hv
        rw [hbl, hv,
          q'.frame.isOpenEmbedding_total.toOpenPartialHomeomorph_left_inv q'.frame.total]
        rfl
      have hg : IsPunctureGerm (fiberSlice γ 0 : (Fin k → ℝ) → (Fin k → ℝ)) :=
        ⟨1, one_pos, (fiberSlice γ 0).continuous.continuousOn, fun v _ =>
          ⟨fun hv => by_contra fun c => hγ c hv, fun hv => by
            subst hv
            have h0 := htot0.self_of_nhds
            rw [show q.frame.total (u, 0) = q'.frame.total (u', 0) by
              rw [q.frame.total_zero, q'.frame.total_zero, hbb]] at h0
            exact (congrArg Prod.snd
              (q'.frame.isOpenEmbedding_total.injective h0)).symm⟩⟩
      refine (germDegree_congr (hg.congr ev.symm) ev).trans ?_
      exact (germDegree_eq_localDegree (fiberSlice γ 0) hγ (.of_forall fun _ => rfl)
        hg).trans hdeg }

structure ClassifiedNormalBundle (d : ℕ) (M : Type) [TopologicalSpace M]
    (μ : ∀ x : M, Relative.Homology ℤ ({x}ᶜ : Set M) d) (k : ℕ) where
  rank_pos : 0 < k
  carrier : Set (Fin (d + k) → ℝ)
  homeo : M ≃ₜ carrier
  [charts : ChartedSpace (Fin d → ℝ) carrier]
  normal : NormalMicrobundle carrier k
  o : ∀ x : carrier, Relative.Homology ℤ ({x}ᶜ : Set carrier) d
  compatible : CompatibleLocalClasses d o
  generator : ∀ x, ∃ e : Relative.Homology ℤ ({x}ᶜ : Set carrier) d ≃ₗ[ℤ] ℤ, e (o x) = 1
  pushes : ∀ x, (Relative.inducedMap ℤ ({x}ᶜ : Set M) ({homeo x}ᶜ : Set carrier)
    ⟨homeo, homeo.continuous⟩
    (fun _ hy (c : homeo _ = homeo x) => hy (homeo.injective c))).homologyMap d (μ x) =
      o (homeo x)
  base : C(carrier, OrientedBase k)
  classify : MicrobundleMap normal.bundle (orientedUniversalTwist k).universalMicrobundle base
  positive : ∀ (x : carrier) (s : (Fin k → ℝ) → normal.total), (∀ v, s v ∈ classify.domain) →
    IsFiberFrame normal.bundle x s →
    (frameOrientation rank_pos normal o compatible generator).Positive x s →
    FiberPositive (base x) (classify.toFun ∘ s)

attribute [instance] ClassifiedNormalBundle.charts

theorem exists_orientation_homeomorph {d : ℕ} {M L : Type} [TopologicalSpace M]
    [TopologicalSpace L] [T2Space M] [LocallyCompactSpace L] (e : M ≃ₜ L)
    (μ : ∀ x : M, Relative.Homology ℤ ({x}ᶜ : Set M) d) (hμ : CompatibleLocalClasses d μ)
    (hμg : ∀ x, ∃ e : Relative.Homology ℤ ({x}ᶜ : Set M) d ≃ₗ[ℤ] ℤ, e (μ x) = 1) :
    ∃ o : ∀ x : L, Relative.Homology ℤ ({x}ᶜ : Set L) d, CompatibleLocalClasses d o ∧
      (∀ x, ∃ e : Relative.Homology ℤ ({x}ᶜ : Set L) d ≃ₗ[ℤ] ℤ, e (o x) = 1) ∧
      ∀ x, (Relative.inducedMap ℤ ({x}ᶜ : Set M) ({e x}ᶜ : Set L) ⟨e, e.continuous⟩
        (fun _ hy (c : e _ = e x) => hy (e.injective c))).homologyMap d (μ x) = o (e x) := by
  let ei : C(L, M) := ⟨e.symm, e.symm.continuous⟩
  obtain ⟨o, ho, hog, hoμ⟩ := exists_pullback_orientation ei e.symm.isOpenEmbedding μ hμ hμg
  refine ⟨o, ho, hog, fun x => ?_⟩
  have hsym (y : L) (hy : y ≠ e x) : ei y ≠ x := fun c => hy (by
    have h' := congrArg e c
    rwa [show e (ei y) = y from e.apply_symm_apply y] at h')
  have hq : (Relative.inducedMap ℤ ({e x}ᶜ : Set L) ({x}ᶜ : Set M) ei hsym).homologyMap d
      ((Relative.inducedMap ℤ ({x}ᶜ : Set M) ({e x}ᶜ : Set L) ⟨e, e.continuous⟩
        (fun _ hy (c : e _ = e x) => hy (e.injective c))).homologyMap d (μ x)) = μ x := by
    refine (relativeInducedMap_comp ⟨e, e.continuous⟩ ei _ _ d (μ x)).trans ?_
    have eid : ei.comp ⟨e, e.continuous⟩ = ContinuousMap.id M :=
      ContinuousMap.ext fun y => e.symm_apply_apply y
    obtain ⟨z, hz, hzμ⟩ := exists_relative_chain _ d (μ x)
    rw [← hzμ]
    refine (ChainMap.homologyMap_cycleClass _ _).trans ?_
    refine congrArg ((Relative.complex ℤ ({x}ᶜ : Set M)).quotientMap d) (Subtype.ext ?_)
    change (Chains.supportedComplex ℤ ({x}ᶜ : Set M)).projection.f d
      (Chains.push ℤ (ei.comp ⟨e, e.continuous⟩) d z) =
      (Chains.supportedComplex ℤ ({x}ᶜ : Set M)).projection.f d z
    rw [eid]
    exact congrArg _ (push_id ℤ d z)
  have hinj : Function.Injective
      ((Relative.inducedMap ℤ ({e x}ᶜ : Set L) ({x}ᶜ : Set M) ei hsym).homologyMap d) := by
    have h := relativeExcision_of_preimage ei (U := ({e x}ᶜ : Set L)) (V := ({x}ᶜ : Set M))
      (by
        ext y
        refine not_congr ⟨fun c => ?_, fun c => ?_⟩
        · rw [c]
          exact e.symm_apply_apply x
        · have h' := congrArg e c
          rwa [show e (ei y) = y from e.apply_symm_apply y] at h')
      hsym isOpen_compl_singleton e.symm.isOpenEmbedding (by
        refine eq_univ_of_forall fun y => Or.inl ⟨e y, ?_⟩
        exact e.symm_apply_apply y)
    exact (h d).1
  refine hinj (hq.trans ?_)
  have h' : ∀ (y : M) (_ : ei (e x) = y) (hm : MapsTo ei ({e x}ᶜ : Set L) ({y}ᶜ : Set M)),
      (Relative.inducedMap ℤ ({e x}ᶜ : Set L) ({y}ᶜ : Set M) ei hm).homologyMap d (o (e x)) =
        μ y := by
    rintro y rfl hm
    exact hoμ (e x)
  exact (h' x (e.symm_apply_apply x) hsym).symm

theorem exists_classifiedNormalBundle (d : ℕ) (M : Type) [TopologicalSpace M] [T2Space M]
    [CompactSpace M] [ChartedSpace (Fin d → ℝ) M]
    (μ : ∀ x : M, Relative.Homology ℤ ({x}ᶜ : Set M) d) (hμ : CompatibleLocalClasses d μ)
    (hμg : ∀ x, ∃ e : Relative.Homology ℤ ({x}ᶜ : Set M) d ≃ₗ[ℤ] ℤ, e (μ x) = 1) :
    ∃ k : ℕ, Nonempty (ClassifiedNormalBundle d M μ k) := by
  obtain ⟨k, i, hk, hi, ⟨ν₀⟩⟩ := exists_normalMicrobundle_euclidean d M
  let L : Set (Fin (d + k) → ℝ) := range i
  let e : M ≃ₜ L := hi.isEmbedding.toHomeomorph
  let _ : ChartedSpace (Fin d → ℝ) L :=
    { atlas := (fun c => e.symm.transOpenPartialHomeomorph c) '' atlas (Fin d → ℝ) M
      chartAt := fun y => e.symm.transOpenPartialHomeomorph (chartAt (Fin d → ℝ) (e.symm y))
      mem_chart_source := fun y => mem_chart_source (Fin d → ℝ) (e.symm y)
      chart_mem_atlas := fun y => mem_image_of_mem _ (chart_mem_atlas _ _) }
  have : LocallyCompactSpace L := ChartedSpace.locallyCompactSpace (Fin d → ℝ) L
  have : CompactSpace L := e.compactSpace
  let ei : C(L, M) := ⟨e.symm, e.symm.continuous⟩
  obtain ⟨o, ho, hog, pushes⟩ := exists_orientation_homeomorph e μ hμ hμg
  have hENR : IsEuclideanNeighborhoodRetract L := by
    obtain ⟨n, V, hV, a, b, hab⟩ := isEuclideanNeighborhoodRetract_of_compactManifold d M
    refine ⟨n, V, hV, a.comp ei, (⟨e, e.continuous⟩ : C(M, L)).comp b, fun y => ?_⟩
    change e (b (a (e.symm y))) = y
    rw [hab, e.apply_symm_apply]
  let φ₀ : C((∅ : Set L), OrientedBase k) :=
    ⟨fun x => (notMem_empty _ x.2).elim, continuous_of_discreteTopology⟩
  let f₀ : MicrobundleMap (ν₀.bundle.restrict ∅)
      (orientedUniversalTwist k).universalMicrobundle φ₀ :=
    { domain := ∅
      isOpen_domain := isOpen_empty
      section_mem := fun x => (notMem_empty _ x.2).elim
      toFun := fun z => (notMem_empty _ z.2).elim
      continuousOn := continuousOn_empty _
      section_eq := fun x => (notMem_empty _ x.2).elim
      projection_eq := fun _ h => h.elim
      isOpenEmbedding_fiber := fun x => (notMem_empty _ x.2).elim }
  obtain ⟨φ, F, -, -, hF⟩ := exists_classifyingMap_orientedUniversalTopologicalMicrobundle k
    ν₀.bundle (frameOrientation hk ν₀ o ho hog) hENR ∅ ∅ isClosed_empty isOpen_empty subset_rfl φ₀ f₀
    (fun x => (notMem_empty _ x.2).elim)
  exact ⟨k, ⟨{
    rank_pos := hk
    carrier := L
    homeo := e
    normal := ν₀
    o := o
    compatible := ho
    generator := hog
    pushes := pushes
    base := φ
    classify := F
    positive := hF }⟩⟩

def comapUniversalNeighborhood (k : ℕ) {N : Type*} [TopologicalSpace N]
    (ψ : C(N, OrientedBase k)) :
    ((orientedUniversalTwist k).universalMicrobundle.comap ψ).EuclideanBundleNeighborhood where
  total := univ
  isOpen_total := isOpen_univ
  section_mem _ := mem_univ _
  locallyTrivial y₀ := by
    classical
    obtain ⟨V, ε, hb, hV, hs, ht, hp, h0⟩ :=
      (orientedUniversalNeighborhood k).locallyTrivial (ψ y₀)
    change ε.target = univ ∩ _ at ht
    rw [univ_inter] at ht
    have hsrc (w : N × (Fin k → ℝ)) (hw : ψ w.1 ∈ V) : (ψ w.1, w.2) ∈ ε.source := by
      rw [hs]
      exact ⟨hw, mem_univ _⟩
    have htgt (z : {z : N × (orientedUniversalTwist k).Total //
        ψ z.1 = (orientedUniversalTwist k).universalMicrobundle.projection z.2})
        (hz : ψ z.1.1 ∈ V) : z.1.2 ∈ ε.target := by
      rw [ht, mem_preimage, ← z.2]
      exact hz
    let ξ := (orientedUniversalTwist k).universalMicrobundle
    let f : OpenPartialHomeomorph (N × (Fin k → ℝ))
        {z : N × (orientedUniversalTwist k).Total // ψ z.1 = ξ.projection z.2} :=
      { toFun := fun w => if h : ψ w.1 ∈ V then
          ⟨(w.1, ε (ψ w.1, w.2)), (hp _ (hsrc w h)).symm⟩
          else (ξ.comap ψ).sectionMap w.1
        invFun := fun z => (z.1.1, (ε.symm z.1.2).2)
        source := (ψ ⁻¹' V) ×ˢ univ
        target := {z | ψ z.1.1 ∈ V}
        map_source' := fun w hw => by
          rw [dite_eq_left (show ψ w.1 ∈ V from hw.1)]
          exact hw.1
        map_target' := fun z hz => ⟨hz, mem_univ _⟩
        left_inv' := fun w hw => by
          rw [dite_eq_left (show ψ w.1 ∈ V from hw.1)]
          change (w.1, (ε.symm (ε (ψ w.1, w.2))).2) = w
          rw [ε.left_inv (hsrc w hw.1)]
        right_inv' := fun z hz => by
          have hz' : ψ z.1.1 ∈ V := hz
          rw [dite_eq_left hz']
          refine Subtype.ext (Prod.ext rfl ?_)
          have h1 : (ε.symm z.1.2).1 = ψ z.1.1 := by
            have h2 := hp _ (ε.map_target (htgt z hz'))
            rw [ε.right_inv (htgt z hz')] at h2
            exact h2.symm.trans z.2.symm
          change ε (ψ z.1.1, (ε.symm z.1.2).2) = z.1.2
          rw [← h1]
          exact ε.right_inv (htgt z hz')
        open_source := (hV.preimage ψ.continuous).prod isOpen_univ
        open_target := hV.preimage (ψ.continuous.comp
          (continuous_fst.comp continuous_subtype_val))
        continuousOn_toFun := by
          rw [continuousOn_iff_continuous_domRestrict]
          have hm (w : ((ψ ⁻¹' V) ×ˢ (univ : Set (Fin k → ℝ)) : Set (N × (Fin k → ℝ)))) :
              ψ w.1.1 ∈ V := w.2.1
          have hc : Continuous fun w : ((ψ ⁻¹' V) ×ˢ (univ : Set (Fin k → ℝ)) :
              Set (N × (Fin k → ℝ))) => ε (ψ w.1.1, w.1.2) :=
            ε.continuousOn.comp_continuous ((ψ.continuous.comp
              (continuous_fst.comp continuous_subtype_val)).prodMk
                (continuous_snd.comp continuous_subtype_val)) fun w => hsrc w.1 (hm w)
          refine Continuous.congr (f := fun w => ⟨(w.1.1, ε (ψ w.1.1, w.1.2)),
            (hp _ (hsrc w.1 (hm w))).symm⟩)
            (((continuous_fst.comp continuous_subtype_val).prodMk hc).subtype_mk _) fun w => ?_
          change _ = dite _ _ _
          rw [dite_eq_left (hm w)]
        continuousOn_invFun := by
          refine (continuous_fst.comp continuous_subtype_val).continuousOn.prodMk
            (continuous_snd.comp_continuousOn (ε.continuousOn_symm.comp
              (continuous_snd.comp continuous_subtype_val).continuousOn fun z hz => htgt z hz)) }
    refine ⟨ψ ⁻¹' V, f, hb, hV.preimage ψ.continuous, rfl, (univ_inter _).symm, fun w hw => ?_,
      fun y hy => ?_⟩
    · change (ξ.comap ψ).projection (dite _ _ _) = w.1
      rw [dite_eq_left (show ψ w.1 ∈ V from hw.1)]
      rfl
    · change dite _ _ _ = _
      rw [dite_eq_left (show ψ y ∈ V from hy)]
      exact Subtype.ext (Prod.ext rfl (h0 (ψ y) hy))

theorem ClassifiedNormalBundle.exists_collapse {d : ℕ} {M : Type} [TopologicalSpace M]
    [T2Space M] [CompactSpace M] [ChartedSpace (Fin d → ℝ) M]
    {μ : ∀ x : M, Relative.Homology ℤ ({x}ᶜ : Set M) d} {k : ℕ}
    (N₀ : ClassifiedNormalBundle d M μ k) {X : Type} [TopologicalSpace X] (f : C(M, X)) :
    ∃ (g : C(Fin (d + k) → ℝ, MicrobundleThomSpace (orientedThomBundle k X))) (R : ℝ)
      (_ : ChartedSpace (Fin d → ℝ) (g ⁻¹' zeroSection (orientedThomBundle k X)))
      (ν : NormalMicrobundle (g ⁻¹' zeroSection (orientedThomBundle k X)) k)
      (h : ThomTransverse g ν) (e : M ≃ₜ g ⁻¹' zeroSection (orientedThomBundle k X))
      (o : ∀ y : g ⁻¹' zeroSection (orientedThomBundle k X),
        Relative.Homology ℤ ({y}ᶜ : Set (g ⁻¹' zeroSection (orientedThomBundle k X))) d),
      (∀ y, R ≤ ‖y‖ → g y = infinity (orientedThomBundle k X)) ∧ CompatibleLocalClasses d o ∧
      (∀ x, (Relative.inducedMap ℤ ({x}ᶜ : Set M)
        ({e x}ᶜ : Set (g ⁻¹' zeroSection (orientedThomBundle k X))) ⟨e, e.continuous⟩
        (fun _ hy (c : e _ = e x) => hy (e.injective c))).homologyMap d (μ x) = o (e x)) ∧
      (∀ (p : ProductFrame (Subtype.val : g ⁻¹' zeroSection (orientedThomBundle k X) →
          Fin (d + k) → ℝ)) (hp : FiberedFrame ν p), h.Positive p hp →
        ∀ u x (c : p.base u = x), o x = p.sign u • p.classAt u x c) ∧
      (∀ x, (h.value (ν.bundle.sectionMap (e x))).2 = f x) ∧
      ∃ γ : C(Fin (d + k) → ℝ, MicrobundleThomSpace
          (((orientedUniversalTwist k).universalMicrobundle.comap
            (N₀.base.comp ⟨N₀.homeo, N₀.homeo.continuous⟩)).prodSpace M)),
        (∀ y, R ≤ ‖y‖ → γ y = MicrobundleThomSpace.infinity _) ∧
          ∀ y, g y = Option.map (fun q => (q.1.1.2, f q.2)) (γ y) := by
  have hk : 0 < k := N₀.rank_pos
  let L : Set (Fin (d + k) → ℝ) := N₀.carrier
  let e : M ≃ₜ L := N₀.homeo
  let _ : ChartedSpace (Fin d → ℝ) L := N₀.charts
  have : LocallyCompactSpace L := ChartedSpace.locallyCompactSpace (Fin d → ℝ) L
  have : CompactSpace L := e.compactSpace
  let ei : C(L, M) := ⟨e.symm, e.symm.continuous⟩
  let ν₀ : NormalMicrobundle L k := N₀.normal
  let o : ∀ x : L, Relative.Homology ℤ ({x}ᶜ : Set L) d := N₀.o
  have ho : CompatibleLocalClasses d o := N₀.compatible
  have hog : ∀ x, ∃ e : Relative.Homology ℤ ({x}ᶜ : Set L) d ≃ₗ[ℤ] ℤ, e (o x) = 1 := N₀.generator
  have hENR : IsEuclideanNeighborhoodRetract L := by
    obtain ⟨n, V, hV, a, b, hab⟩ := isEuclideanNeighborhoodRetract_of_compactManifold d M
    refine ⟨n, V, hV, a.comp ei, (⟨e, e.continuous⟩ : C(M, L)).comp b, fun y => ?_⟩
    change e (b (a (e.symm y))) = y
    rw [hab, e.apply_symm_apply]
  let O : MicrobundleOrientation ν₀.bundle := frameOrientation hk ν₀ o N₀.compatible N₀.generator
  let φ : C(L, OrientedBase k) := N₀.base
  let F : MicrobundleMap ν₀.bundle (orientedUniversalTwist k).universalMicrobundle φ := N₀.classify
  have hF : ∀ (x : L) (s : (Fin k → ℝ) → ν₀.total), (∀ v, s v ∈ F.domain) →
      IsFiberFrame ν₀.bundle x s → O.Positive x s → FiberPositive (φ x) (F.toFun ∘ s) := N₀.positive
  obtain ⟨Rb, hRb⟩ := (isCompact_range (continuous_subtype_val (p := (· ∈ L)))).isBounded
    |>.subset_ball (0 : Fin (d + k) → ℝ)
  let D : Set ν₀.total := Subtype.val ⁻¹' Metric.ball 0 Rb
  have hD : IsOpen D := Metric.isOpen_ball.preimage continuous_subtype_val
  have hsD (x : L) : ν₀.bundle.sectionMap x ∈ D := by
    change (ν₀.bundle.sectionMap x).1 ∈ Metric.ball 0 Rb
    rw [ν₀.section_eq]
    exact hRb ⟨x, rfl⟩
  obtain ⟨U, hUD, hUF, H, hHb, hHs, hHd⟩ := exists_straightening (d := d) ν₀.bundle
    (orientedUniversalTwist k).universalMicrobundle (orientedUniversalNeighborhood k) rfl hENR φ F
    hD hsD
  let U' : Set (Fin (d + k) → ℝ) := Subtype.val '' U.total
  have hU' : IsOpen U' := ν₀.isOpen_total.isOpenMap_subtype_val _ U.isOpen_total
  let ι : U.total ≃ₜ U' := IsEmbedding.subtypeVal.homeomorphImage U.total
  let fL : C(L, X) := f.comp ei
  let qm : U' → (orientedUniversalTwist k).Total × X :=
    fun z => ((H (ι.symm z)).1.2, fL (ν₀.bundle.projection (ι.symm z).1))
  have hqm : Continuous qm :=
    ((continuous_snd.comp continuous_subtype_val).comp (H.continuous.comp
      ι.symm.continuous)).prodMk (fL.continuous.comp (ν₀.bundle.projection.continuous.comp
        (continuous_subtype_val.comp ι.symm.continuous)))
  have hproper : ∀ A : Set ((orientedUniversalTwist k).Total × X), IsClosed A →
      ProperOver (orientedThomBundle k X) A → IsCompact (Subtype.val '' (qm ⁻¹' A)) := by
    intro A hA hp
    have hc := isCompact_pullback_preimage (orientedUniversalTwist k).universalMicrobundle
      (orientedUniversalNeighborhood k) rfl φ fL hA hp
    have e : Subtype.val '' (qm ⁻¹' A) = (fun w => (ι (H.symm w)).1) ''
        ((fun z : PullbackTotal (orientedUniversalTwist k).universalMicrobundle φ =>
          (z.1.2, fL z.1.1)) ⁻¹' A) := by
      have hq (w : PullbackTotal (orientedUniversalTwist k).universalMicrobundle φ) :
          qm (ι (H.symm w)) = (w.1.2, fL w.1.1) := by
        change ((H (ι.symm (ι (H.symm w)))).1.2,
          fL (ν₀.bundle.projection (ι.symm (ι (H.symm w))).1)) = _
        rw [ι.symm_apply_apply, H.apply_symm_apply, ← hHb, H.apply_symm_apply]
      ext y
      constructor
      · rintro ⟨z, hz, rfl⟩
        have ez : ι (H.symm (H (ι.symm z))) = z := by
          rw [H.symm_apply_apply, ι.apply_symm_apply]
        refine ⟨H (ι.symm z), ?_, congrArg Subtype.val ez⟩
        rw [mem_preimage, ← hq, ez]
        exact hz
      · rintro ⟨w, hw, rfl⟩
        exact ⟨ι (H.symm w), by
          rw [mem_preimage, hq]
          exact hw, rfl⟩
    rw [e]
    exact hc.image (continuous_subtype_val.comp (ι.continuous.comp H.symm.continuous))
  let g : C(Fin (d + k) → ℝ, MicrobundleThomSpace (orientedThomBundle k X)) :=
    ⟨collapseMap (orientedThomBundle k X) U' qm,
      continuous_collapseMap (orientedThomBundle k X) hU' hqm hproper⟩
  have hgU (z : U.total) : g z.1.1 =
      of (orientedThomBundle k X) ((H z).1.2, fL (ν₀.bundle.projection z.1)) := by
    have h := collapseMap_of_mem (orientedThomBundle k X) qm (ι z)
    refine h.trans (congrArg (of (orientedThomBundle k X)) ?_)
    change ((H (ι.symm (ι z))).1.2, fL (ν₀.bundle.projection (ι.symm (ι z)).1)) = _
    rw [ι.symm_apply_apply]
  have hpiece := isTransversePiece_collapse ν₀ (orientedUniversalTwist k).universalMicrobundle
    φ fL U H hHb hHs g hgU
  have hZ : g ⁻¹' zeroSection (orientedThomBundle k X) = L := by
    refine Subset.antisymm (fun y hy => ?_) hpiece.subset_preimage
    by_cases hyU : y ∈ U'
    swap
    · change g y ∈ zeroSection (orientedThomBundle k X) at hy
      change collapseMap (orientedThomBundle k X) U' qm y ∈ _ at hy
      rw [collapseMap_of_notMem (orientedThomBundle k X) qm hyU] at hy
      exact (infinity_notMem_zeroSection _ hy).elim
    obtain ⟨z, hz, rfl⟩ := hyU
    change g z.1 ∈ zeroSection (orientedThomBundle k X) at hy
    rw [hgU ⟨z, hz⟩] at hy
    obtain ⟨b, hb⟩ := hy
    have hb' := (isOpenEmbedding_of (orientedThomBundle k X)).injective hb
    have h1 : (orientedUniversalTwist k).universalMicrobundle.sectionMap b.1 =
        (H ⟨z, hz⟩).1.2 := congrArg Prod.fst hb'
    set x := ν₀.bundle.projection z with hx
    have hHx : (H ⟨z, hz⟩).1.1 = x := hHb _
    have hbx : b.1 = φ x := by
      have h2 := (H ⟨z, hz⟩).2
      rw [hHx, ← h1,
        (orientedUniversalTwist k).universalMicrobundle.projection_section] at h2
      exact h2.symm
    have he : (⟨z, hz⟩ : U.total) = ⟨ν₀.bundle.sectionMap x, U.section_mem x⟩ := by
      refine H.injective (Subtype.ext ?_)
      rw [hHs x]
      exact Prod.ext hHx (by rw [← h1, hbx])
    have he' : z = ν₀.bundle.sectionMap x := congrArg Subtype.val he
    rw [he', ν₀.section_eq]
    exact x.2
  have hR (y : Fin (d + k) → ℝ) (hy : Rb ≤ ‖y‖) :
      g y = infinity (orientedThomBundle k X) := by
    refine collapseMap_of_notMem (orientedThomBundle k X) qm fun hyU => ?_
    obtain ⟨z, hz, rfl⟩ := hyU
    have h := hUD hz
    change z.1 ∈ Metric.ball 0 Rb at h
    rw [Metric.mem_ball, dist_zero_right] at h
    exact absurd hy (not_le.mpr h)
  let ν₁ := TopologicalMicrobundle.normalOfNeighborhood ν₀ U
  have htr : ThomTransverse g ν₁ := ⟨hpiece⟩
  have hpos (p : ProductFrame (Subtype.val : L → Fin (d + k) → ℝ)) (hp : FiberedFrame ν₁ p)
      (hP : htr.Positive p hp) (u : Fin d → ℝ) (x : L) (c : p.base u = x) :
      o x = p.sign u • p.classAt u x c := by
    subst c
    set x := p.base u with hx
    have hfr (w : Fin k → ℝ) : ∃ z : U.total, z.1.1 = p.total (u, w) := by
      obtain ⟨h, -⟩ := hp (u, w)
      obtain ⟨z, hz, e'⟩ := h
      exact ⟨⟨z, hz⟩, e'⟩
    choose s hs using hfr
    have hsπ (w : Fin k → ℝ) : ν₀.bundle.projection (s w).1 = x := by
      obtain ⟨h, hπ⟩ := hp (u, w)
      have e' : ν₁.bundle.projection ⟨p.total (u, w), h⟩ =
          ν₀.bundle.projection (s w).1 := by
        change ν₀.bundle.projection ((IsEmbedding.subtypeVal.homeomorphImage U.total).symm
          ⟨p.total (u, w), h⟩).1 = _
        have e'' : (IsEmbedding.subtypeVal.homeomorphImage U.total).symm
            ⟨p.total (u, w), h⟩ = s w := by
          refine (IsEmbedding.subtypeVal.homeomorphImage U.total).symm_apply_eq.mpr
            (Subtype.ext ?_)
          exact (hs w).symm
        rw [e'']
      rw [← e', hπ]
    have hsc : Continuous s := by
      refine Continuous.subtype_mk (Continuous.subtype_mk ?_ fun w => (s w).1.2) fun w => (s w).2
      have e' : (fun w => (s w).1.1) = fun w => p.total (u, w) := funext hs
      rw [e']
      exact p.isOpenEmbedding_total.continuous.comp (continuous_const.prodMk continuous_id)
    have hsi : Function.Injective s := by
      intro a b h
      have e' : p.total (u, a) = p.total (u, b) := by rw [← hs, ← hs, h]
      exact congrArg Prod.snd (p.isOpenEmbedding_total.injective e')
    have hs0 : (s 0).1 = ν₀.bundle.sectionMap x := by
      refine Subtype.ext ?_
      rw [hs, p.total_zero, ν₀.section_eq]
    have hfib : htr.fiber p hp u = fun w => (H (s w)).1.2 := by
      funext w
      have e' : htr.value (ThomTransverse.framePoint p hp u w) =
          ((H (s w)).1.2, fL (ν₀.bundle.projection (s w).1)) := by
        refine (isOpenEmbedding_of (orientedThomBundle k X)).injective ?_
        rw [htr.of_value, ← hgU (s w), hs]
        rfl
      exact congrArg Prod.fst e'
    have hb : htr.basePoint p hp u = φ x := by
      change (orientedUniversalTwist k).projection (htr.fiber p hp u 0) = φ x
      rw [hfib]
      change (orientedUniversalTwist k).projection (H (s 0)).1.2 = φ x
      have h2 := (H (s 0)).2
      rw [hHb, hsπ] at h2
      exact h2.symm
    obtain ⟨c, hcb, hco⟩ := exists_orientedChart (φ x)
    have hz := htr.isZeroFrame_fiber p hp u
    rw [hb] at hz
    have hP' := hP u
    rw [hb, hfib] at hP'
    rw [hfib] at hz
    have hFs : IsZeroFrame (φ x) (fun w => F.toFun (s w).1) := by
      have hdom (w) : (s w).1 ∈ F.domain := hUF (s w).2
      refine ⟨F.continuousOn.comp_continuous (continuous_subtype_val.comp hsc) hdom,
        fun w => ?_, ?_, fun a b h => ?_⟩
      · change (orientedUniversalTwist k).universalMicrobundle.projection (F.toFun (s w).1) = _
        rw [F.projection_eq _ (hdom w), hsπ]
      · change F.toFun (s 0).1 = _
        rw [hs0, F.section_eq]
        rfl
      · have h1 := (F.isOpenEmbedding_fiber x).injective
          (a₁ := ⟨⟨(s a).1, hdom a⟩, hsπ a⟩) (a₂ := ⟨⟨(s b).1, hdom b⟩, hsπ b⟩)
          (Subtype.ext h)
        exact hsi (Subtype.ext (congrArg (fun q => q.1.1) h1))
    have hdeg : germDegree (fun w => (c.coord (F.toFun (s w).1)).2) = 1 := by
      have h1 := (fiberPositive_iff c hco hcb hz).mp hP'
      have h2 := hHd x s hsc hsi hsπ hs0 (fun y => (c.coord y).2) c.totalSet c.isOpen_totalSet
        (by
          change (orientedUniversalTwist k).projection
            ((orientedUniversalTwist k).universalMicrobundle.sectionMap (φ x)) ∈ c.baseSet
          exact Eq.subst (motive := (· ∈ c.baseSet))
            ((orientedUniversalTwist k).universalMicrobundle.projection_section (φ x)).symm hcb)
        (continuous_snd.comp_continuousOn c.continuousOn_coord)
        (fun a ha a' ha' h => by
          have e' : c.coord a = c.coord a' := by
            refine Prod.ext ?_ h
            rw [c.coord_fst, c.coord_fst]
            exact ha.2.trans ha'.2.symm
          rw [← c.inverse_coord a ha.1, ← c.inverse_coord a' ha'.1, e'])
        (by
          change (c.coord ((orientedUniversalTwist k).zeroSection (φ x))).2 = 0
          rw [c.coord_zeroSection (φ x) hcb])
      exact h2.symm.trans h1
    have hFpos := (fiberPositive_iff c hco hcb hFs).mpr hdeg
    obtain ⟨q, hq⟩ := exists_orientedFrame hk ν₀ o ho hog x
    have hbb : p.base u = q.frame.base 0 := hx.symm.trans hq.symm
    have hp₀ : FiberedFrame ν₀ p := fun z => by
      obtain ⟨h, hπ⟩ := hp z
      obtain ⟨a, ha, e'⟩ := id h
      refine ⟨e' ▸ a.2, ?_⟩
      have e1 : (⟨p.total z, e' ▸ a.2⟩ : ν₀.total) = a := Subtype.ext e'.symm
      have e2 : ν₁.bundle.projection ⟨p.total z, h⟩ = ν₀.bundle.projection a := by
        change ν₀.bundle.projection ((IsEmbedding.subtypeVal.homeomorphImage U.total).symm
          ⟨p.total z, h⟩).1 = _
        have e'' : (IsEmbedding.subtypeVal.homeomorphImage U.total).symm
            ⟨p.total z, h⟩ = ⟨a, ha⟩ :=
          (IsEmbedding.subtypeVal.homeomorphImage U.total).symm_apply_eq.mpr
            (Subtype.ext e'.symm)
        rw [e'']
      rw [e1, ← e2]
      exact hπ
    obtain ⟨τ, γ, hτ0, hτ, hγ, hbase, htot⟩ := exists_transition ν₀ hp₀ q.fibered hbb
    have htot0 : ∀ᶠ w in 𝓝 (0 : Fin k → ℝ),
        p.total (u, w) = q.frame.total (0, γ (0, w)) := by
      have hc' : Tendsto (fun w : Fin k → ℝ => ((0 : Fin d → ℝ), w)) (𝓝 0) (𝓝 0) :=
        (continuous_const.prodMk continuous_id).tendsto' 0 0 rfl
      filter_upwards [hc'.eventually htot] with w hw
      change p.total (u + 0, w) = q.frame.total (0 + τ 0, γ (0, w)) at hw
      rwa [add_zero, hτ0, add_zero] at hw
    have hγ1 : localDegree (fiberSlice γ 0) hγ = 1 := by
      have gs : IsEmbeddingGerm (fun w => (c.coord (F.toFun (s w).1)).2) :=
        hFs.coordinate_germ c hcb
      have hpos1 := hF x (fun w => (s w).1) (fun w => hUF (s w).2)
        ⟨continuous_subtype_val.comp hsc, hsπ, hs0,
          fun a b h => hsi (Subtype.ext h)⟩
      have hO : O.Positive x (fun w => (s w).1) := by
        have hs' : IsFiberFrame ν₀.bundle x (fun w => (s w).1) :=
          ⟨continuous_subtype_val.comp hsc, hsπ, hs0, fun a b h => hsi (Subtype.ext h)⟩
        obtain ⟨σ, hσ0, hσ⟩ := O.exists_adjust hs'
        have hF1 := hF x ((fun w => (s w).1) ∘ σ) (fun w => hUF (s (σ w)).2)
          ⟨hs'.continuous.comp σ.continuous, fun w => hsπ (σ w), by
            change (s (σ 0)).1 = _
            rw [hσ0, hs0], hs'.injective.comp σ.injective⟩ hσ
        have gσ : IsEmbeddingGerm (σ : (Fin k → ℝ) → (Fin k → ℝ)) :=
          .of_injective σ.continuous σ.injective hσ0
        have hFs' : IsZeroFrame (φ x) (fun w => F.toFun (s (σ w)).1) :=
          ⟨hFs.continuous.comp σ.continuous, fun w => hFs.projection (σ w), by
            rw [hσ0]
            exact hFs.zero, hFs.injective.comp σ.injective⟩
        have h1 := (fiberPositive_iff c hco hcb hFs').mp hF1
        have h2 := gs.degree_comp gσ
        have hσd : germDegree (σ : (Fin k → ℝ) → (Fin k → ℝ)) = 1 := by
          change germDegree (fun w => (c.coord (F.toFun (s (σ w)).1)).2) = _ at h2
          rw [h1, hdeg, one_mul] at h2
          exact h2.symm
        intro j hj
        have gj : IsEmbeddingGerm (fun w => (O.chart j (s w).1).2) := O.germ j hs' hj
        have h3 := hσ j hj
        have h4 := gj.degree_comp gσ
        change germDegree (fun w => (O.chart j (s (σ w)).1).2) = _ at h4
        rw [show germDegree (fun w => (O.chart j (s (σ w)).1).2) = 1 from h3, hσd,
          mul_one] at h4
        exact h4.symm
      have hx0 : ν₀.bundle.sectionMap x ∈ (O.chart q).source := by
        refine ⟨(0, 0), ⟨Metric.mem_ball_self q.radius_pos, mem_univ _⟩, ?_⟩
        rw [q.frame.total_zero, hq, ν₀.section_eq]
      have h := hO q hx0
      have ev : (fun w => (O.chart q (s w).1).2) =ᶠ[𝓝 0] fiberSlice γ 0 := by
        filter_upwards [htot0] with w hw
        change ((q.frame.isOpenEmbedding_total.toOpenPartialHomeomorph q.frame.total).symm
          (s w).1.1).2 = γ (0, w)
        rw [hs, hw,
          q.frame.isOpenEmbedding_total.toOpenPartialHomeomorph_left_inv q.frame.total]
      have hg : IsPunctureGerm (fiberSlice γ 0 : (Fin k → ℝ) → (Fin k → ℝ)) :=
        ⟨1, one_pos, (fiberSlice γ 0).continuous.continuousOn, fun w _ =>
          ⟨fun hw => by_contra fun c => hγ c hw, fun hw => by
            subst hw
            have h0 := htot0.self_of_nhds
            rw [show p.total (u, 0) = q.frame.total (0, 0) by
              rw [p.total_zero, q.frame.total_zero, hbb]] at h0
            exact (congrArg Prod.snd
              (q.frame.isOpenEmbedding_total.injective h0)).symm⟩⟩
      refine ((germDegree_eq_localDegree (fiberSlice γ 0) hγ (.of_forall fun _ => rfl)
        hg).symm.trans ?_)
      exact (germDegree_congr (hg.congr ev.symm) ev).symm.trans h
    have hsign := ProductFrame.sign_eq_of_transition τ γ hτ0 hτ hγ hbase htot
    have hcls := ProductFrame.classAt_eq_of_baseChange τ hτ hbase x hx.symm hq
    have hag := q.agrees 0 (by rw [norm_zero]; exact q.radius_pos)
    have key : ∀ (y : L) (h : q.frame.base 0 = y),
        o y = q.frame.sign 0 • q.frame.classAt 0 y h := by
      rintro y rfl
      exact hag
    rw [key x hq, hcls, smul_smul, hsign, hγ1, mul_one]
    have ha : localDegree τ hτ * localDegree τ hτ = 1 := by
      have h1 := p.sign_mul_self u
      have h2 := q.frame.sign_mul_self 0
      rw [hsign, hγ1, mul_one] at h1
      have e' : q.frame.sign 0 * localDegree τ hτ * (q.frame.sign 0 * localDegree τ hτ) =
          (q.frame.sign 0 * q.frame.sign 0) * (localDegree τ hτ * localDegree τ hτ) := by ring
      rw [e', h2, one_mul] at h1
      exact h1
    rw [mul_assoc, ha, mul_one]
  let ψ : C(M, OrientedBase k) := φ.comp ⟨e, e.continuous⟩
  let ξM := (orientedUniversalTwist k).universalMicrobundle.comap ψ
  have hγp (z : U') : ψ (ei (ν₀.bundle.projection (ι.symm z).1)) =
      (orientedUniversalTwist k).universalMicrobundle.projection (H (ι.symm z)).1.2 := by
    change φ (e (e.symm _)) = _
    rw [e.apply_symm_apply, ← hHb]
    exact (H (ι.symm z)).2
  let qγ : U' → {w : M × (orientedUniversalTwist k).Total //
      ψ w.1 = (orientedUniversalTwist k).universalMicrobundle.projection w.2} × M :=
    fun z => (⟨(ei (ν₀.bundle.projection (ι.symm z).1), (H (ι.symm z)).1.2), hγp z⟩,
      ei (ν₀.bundle.projection (ι.symm z).1))
  have hxc : Continuous fun z : U' => ei (ν₀.bundle.projection (ι.symm z).1) :=
    ei.continuous.comp (ν₀.bundle.projection.continuous.comp
      (continuous_subtype_val.comp ι.symm.continuous))
  have hqγ : Continuous qγ :=
    ((hxc.prodMk ((continuous_snd.comp continuous_subtype_val).comp
      (H.continuous.comp ι.symm.continuous))).subtype_mk _).prodMk hxc
  have hγproper : ∀ A : Set ({w : M × (orientedUniversalTwist k).Total //
        ψ w.1 = (orientedUniversalTwist k).universalMicrobundle.projection w.2} × M),
      IsClosed A → ProperOver (ξM.prodSpace M) A → IsCompact (Subtype.val '' (qγ ⁻¹' A)) := by
    intro A hA hp
    have hc := isCompact_pullback_preimage ξM (comapUniversalNeighborhood k ψ) rfl
      (ContinuousMap.id M) (ContinuousMap.id M) hA hp
    set K := (fun z : PullbackTotal ξM (ContinuousMap.id M) =>
      (z.1.2, (ContinuousMap.id M) z.1.1)) ⁻¹' A with hK
    have hr (z : PullbackTotal ξM (ContinuousMap.id M)) :
        φ (e z.1.1) = (orientedUniversalTwist k).universalMicrobundle.projection z.1.2.1.2 := by
      have h1 : z.1.1 = z.1.2.1.1 := z.2
      rw [h1]
      exact z.1.2.2
    let r : PullbackTotal ξM (ContinuousMap.id M) →
        PullbackTotal (orientedUniversalTwist k).universalMicrobundle φ :=
      fun z => ⟨(e z.1.1, z.1.2.1.2), hr z⟩
    have hrc : Continuous r :=
      ((e.continuous.comp (continuous_fst.comp continuous_subtype_val)).prodMk
        (continuous_snd.comp (continuous_subtype_val.comp
          (continuous_snd.comp continuous_subtype_val)))).subtype_mk _
    have hHq (w : PullbackTotal (orientedUniversalTwist k).universalMicrobundle φ) :
        ν₀.bundle.projection (ι.symm (ι (H.symm w))).1 = w.1.1 ∧
          (H (ι.symm (ι (H.symm w)))).1.2 = w.1.2 := by
      rw [ι.symm_apply_apply, ← hHb, H.apply_symm_apply]
      exact ⟨rfl, rfl⟩
    have e1 : Subtype.val '' (qγ ⁻¹' A) = (fun w => (ι (H.symm w)).1) '' (r '' K) := by
      ext y
      constructor
      · rintro ⟨z, hz, rfl⟩
        set w := H (ι.symm z) with hw
        have hw1 : w.1.1 = ν₀.bundle.projection (ι.symm z).1 := hHb _
        have ez : ι (H.symm w) = z := by
          rw [hw, H.symm_apply_apply, ι.apply_symm_apply]
        refine ⟨w, ⟨⟨(ei w.1.1, ⟨(ei w.1.1, w.1.2), by
          change φ (e (e.symm _)) = _
          rw [e.apply_symm_apply]
          exact w.2⟩), rfl⟩, ?_, Subtype.ext (Prod.ext (e.apply_symm_apply _) rfl)⟩,
          congrArg Subtype.val ez⟩
        have e2 : qγ z = (⟨(ei w.1.1, w.1.2), by
            change φ (e (e.symm _)) = _
            rw [e.apply_symm_apply]
            exact w.2⟩, ei w.1.1) :=
          Prod.ext (Subtype.ext (Prod.ext (congrArg ei hw1.symm) rfl)) (congrArg ei hw1.symm)
        have hz' : qγ z ∈ A := hz
        rw [e2] at hz'
        exact hz'
      · rintro ⟨w, ⟨z, hz, rfl⟩, rfl⟩
        refine ⟨ι (H.symm (r z)), ?_, rfl⟩
        obtain ⟨h1, h2⟩ := hHq (r z)
        have h3 : ei (ν₀.bundle.projection (ι.symm (ι (H.symm (r z)))).1) = z.1.1 := by
          rw [h1]
          exact e.symm_apply_apply _
        have h4 : z.1.1 = z.1.2.1.1 := z.2
        have e2 : qγ (ι (H.symm (r z))) = (z.1.2, z.1.1) :=
          Prod.ext (Subtype.ext (Prod.ext (h3.trans h4) h2)) h3
        change qγ _ ∈ A
        rw [e2]
        exact hz
    rw [e1]
    exact (hc.image hrc).image (continuous_subtype_val.comp
      (ι.continuous.comp H.symm.continuous))
  let γ : C(Fin (d + k) → ℝ, MicrobundleThomSpace (ξM.prodSpace M)) :=
    ⟨collapseMap (ξM.prodSpace M) U' qγ,
      continuous_collapseMap (ξM.prodSpace M) hU' hqγ hγproper⟩
  have hγR (y : Fin (d + k) → ℝ) (hy : Rb ≤ ‖y‖) :
      γ y = MicrobundleThomSpace.infinity (ξM.prodSpace M) := by
    refine collapseMap_of_notMem (ξM.prodSpace M) qγ fun hyU => ?_
    obtain ⟨z, hz, rfl⟩ := hyU
    have h := hUD hz
    change z.1 ∈ Metric.ball 0 Rb at h
    rw [Metric.mem_ball, dist_zero_right] at h
    exact absurd hy (not_le.mpr h)
  have hgγ (y : Fin (d + k) → ℝ) : g y = Option.map (fun q => (q.1.1.2, f q.2)) (γ y) := by
    change collapseMap (orientedThomBundle k X) U' qm y =
      Option.map (fun q => (q.1.1.2, f q.2)) (collapseMap (ξM.prodSpace M) U' qγ y)
    by_cases hy : y ∈ U'
    · rw [collapseMap_of_mem (orientedThomBundle k X) qm ⟨y, hy⟩,
        collapseMap_of_mem (ξM.prodSpace M) qγ ⟨y, hy⟩]
      rfl
    · rw [collapseMap_of_notMem (orientedThomBundle k X) qm hy,
        collapseMap_of_notMem (ξM.prodSpace M) qγ hy]
      rfl
  have hfinal : ∀ (Z : Set (Fin (d + k) → ℝ)) (_ : Z = L),
      ∃ (_ : ChartedSpace (Fin d → ℝ) Z) (ν : NormalMicrobundle Z k)
        (h : ThomTransverse g ν) (e' : M ≃ₜ Z)
        (o' : ∀ y : Z, Relative.Homology ℤ ({y}ᶜ : Set Z) d),
        CompatibleLocalClasses d o' ∧
        (∀ x, (Relative.inducedMap ℤ ({x}ᶜ : Set M) ({e' x}ᶜ : Set Z) ⟨e', e'.continuous⟩
          (fun _ hy (c : e' _ = e' x) => hy (e'.injective c))).homologyMap d (μ x) = o' (e' x)) ∧
        (∀ (p : ProductFrame (Subtype.val : Z → Fin (d + k) → ℝ)) (hp : FiberedFrame ν p),
          h.Positive p hp → ∀ u x (c : p.base u = x), o' x = p.sign u • p.classAt u x c) ∧
        ∀ x, (h.value (ν.bundle.sectionMap (e' x))).2 = f x := by
    rintro Z rfl
    refine ⟨‹ChartedSpace (Fin d → ℝ) L›, ν₁, htr, e, o, ho, fun x => ?_, hpos, fun x => ?_⟩
    · exact N₀.pushes x
    · have h1 := hgU ⟨ν₀.bundle.sectionMap (e x), U.section_mem (e x)⟩
      have h2 : htr.value (ν₁.bundle.sectionMap (e x)) =
          ((H ⟨ν₀.bundle.sectionMap (e x), U.section_mem (e x)⟩).1.2,
            fL (ν₀.bundle.projection (ν₀.bundle.sectionMap (e x)))) := by
        refine (isOpenEmbedding_of (orientedThomBundle k X)).injective ?_
        rw [htr.of_value, ← h1, ν₁.section_eq, ν₀.section_eq]
      rw [h2]
      change f (e.symm (ν₀.bundle.projection (ν₀.bundle.sectionMap (e x)))) = f x
      rw [ν₀.bundle.projection_section, e.symm_apply_apply]
  obtain ⟨c, ν, h, e', o', h1, h2, h3, h4⟩ := hfinal _ hZ
  exact ⟨g, Rb, c, ν, h, e', o', hR, h1, h2, h3, h4, γ, hγR, hgγ⟩

end Novikov
