module

public import Novikov.TopologicalBordism.SmoothNormal
public import Novikov.GoodExistence
public import Novikov.Microbundle.Basic

@[expose] public section

noncomputable section

open Set Function Filter Topology
open scoped ContDiff Manifold unitInterval

namespace Novikov

open ThomSpace

theorem exists_thomSpace_normalMicrobundle (n k q : ℕ) {Y : Type} [TopologicalSpace Y]
    [Nonempty Y] (γ : C(Fin (n + k) → ℝ, ThomSpace q k Y)) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hr₁ : r₀ ≤ 1) {K : Set (Fin (n + k) → ℝ)} (hK : IsCompact K)
    (hγK : ∀ y, height (γ y) < r₀ → y ∈ K)
    (hP : ContDiffOn ℝ ∞ (fun y => projection (γ y)) {y | height (γ y) < r₀})
    (hv : ContDiffOn ℝ ∞ (fun y => vector (γ y)) {y | height (γ y) < r₀})
    (hreg : ∀ y, height (γ y) < r₀ → projection (γ y) (vector (γ y)) = 0 →
      ∀ w, projection (γ y) w = w →
        ∃ u, fderiv ℝ (fun z => projection (γ z) (vector (γ z))) y u = w) :
    ∃ (Z : Set (Fin (n + k) → ℝ)) (_ : CompactSpace Z) (_ : ChartedSpace (Fin n → ℝ) Z)
      (_ : IsManifold 𝓘(ℝ, Fin n → ℝ) ∞ Z) (γ' : C(Fin (n + k) → ℝ, ThomSpace q k Y))
      (ν : NormalMicrobundle Z k) (w : (Fin (n + k) → ℝ) → EuclideanSpace ℝ (Fin q)),
      Nonempty (γ.HomotopyRel γ' {y | r₀ ≤ height (γ y)}) ∧
      (∀ y, height (γ' y) = 0 ↔ y ∈ Z) ∧ (∀ x : Z, γ' x = γ x) ∧
      (∀ z : ν.total, ∃ h : height (γ (ν.bundle.projection z).1) < 1,
        ‖w z‖ < 1 ∧ (plane ⟨_, h⟩).projection (w z) = w z ∧
          γ' z = point (plane ⟨_, h⟩) (w z) (label (γ (ν.bundle.projection z).1))) ∧
      ∀ x : Z, ∃ e : {z : ν.total // ν.bundle.projection z = x} →
          {f : EuclideanSpace ℝ (Fin q) // projection (γ x) f = f},
        IsOpenEmbedding e ∧ ∀ z, (e z).1 = w z.1.1 := by
  classical
  let U : Set (Fin (n + k) → ℝ) := {y | height (γ y) < r₀}
  have hU : IsOpen U := isOpen_lt (continuous_height.comp γ.continuous) continuous_const
  have hU1 (y) (hy : y ∈ U) : height (γ y) < 1 := lt_of_lt_of_le hy hr₁
  have hd (y) (hy : y ∈ U) := data_of_height_lt (hU1 y hy)
  let S : RegularSection (Fin (n + k) → ℝ) (EuclideanSpace ℝ (Fin q)) n k :=
    { domain := U
      isOpen_domain := hU
      projection := fun y => projection (γ y)
      vector := fun y => vector (γ y)
      contDiffOn_projection := hP
      contDiffOn_vector := hv
      projection_idem := fun y hy => (hd y hy).1
      finrank_range := fun y hy => (hd y hy).2.2.1
      finrank_domain := by rw [Module.finrank_fin_fun]
      regular := hreg }
  have hval (y) (hy : y ∈ U) : S.value y = vector (γ y) := (hd y hy).2.2.2.1
  have hzero (y) (hy : y ∈ U) : S.value y = 0 ↔ height (γ y) = 0 := by
    rw [hval y hy, ← norm_eq_zero, (hd y hy).2.2.2.2]
  let Z : Set (Fin (n + k) → ℝ) := {y | y ∈ S.domain ∧ S.value y = 0}
  have hZh (y : Fin (n + k) → ℝ) : y ∈ Z ↔ height (γ y) = 0 := by
    refine ⟨fun h => (hzero y h.1).mp h.2, fun h => ?_⟩
    have hy : y ∈ U := show height (γ y) < r₀ by rw [h]; exact hr₀
    exact ⟨hy, (hzero y hy).mpr h⟩
  have hZc : IsCompact Z := by
    have e : Z = {y | height (γ y) = 0} := Set.ext hZh
    refine hK.of_isClosed_subset (e ▸ isClosed_eq (continuous_height.comp γ.continuous)
      continuous_const) fun y hy => hγK y ?_
    exact hy.1
  have : CompactSpace S.ZeroSet := isCompact_iff_compactSpace.mp hZc
  obtain ⟨W, r, hW, hZW, hWU, hr, hrz, Φ, hΦ, hΦv⟩ := S.exists_tube
  let m (s : ℝ) (y : Fin (n + k) → ℝ) : Fin (n + k) → ℝ := y + s • (r y - y)
  have hm0 (y) : m 0 y = y := by
    change y + (0 : ℝ) • (r y - y) = y
    rw [zero_smul, add_zero]
  have hm1 (y) : m 1 y = r y := by
    change y + (1 : ℝ) • (r y - y) = r y
    rw [one_smul, add_sub_cancel]
  have hmz (s : ℝ) (y : Fin (n + k) → ℝ) (hy : y ∈ Z) : m s y = y := by
    change y + s • (r y - y) = y
    rw [hrz ⟨y, hy⟩, sub_self, smul_zero, add_zero]
  have hwc : ContinuousOn (fun y => S.projection (r y) (S.value y)) W := by
    have h1 : ContinuousOn (fun y => S.projection (r y)) W := by
      refine S.contDiffOn_projection.continuousOn.comp hr fun y hy => ?_
      have h := (Φ ⟨y, hy⟩).1.1.2.1
      rwa [(hΦv ⟨y, hy⟩).1] at h
    exact h1.clm_apply (S.contDiffOn_value.continuousOn.mono hWU)
  let W' : Set (Fin (n + k) → ℝ) := {y | y ∈ W ∧ ‖S.projection (r y) (S.value y)‖ < 1 ∧
    ∀ s ∈ Icc (0 : ℝ) 1, m s y ∈ U ∧ ‖projection (γ (m s y)) - projection (γ y)‖ < 1 / 2}
  have hmc : ContinuousOn (fun a : (Fin (n + k) → ℝ) × ℝ => m a.2 a.1) (W ×ˢ univ) :=
    continuous_fst.continuousOn.add (continuous_snd.continuousOn.smul
      ((hr.comp continuous_fst.continuousOn fun a ha => ha.1).sub continuous_fst.continuousOn))
  have hW' : IsOpen W' := by
    refine isOpen_iff_mem_nhds.mpr fun y hy => ?_
    have h1 : ∀ᶠ z in 𝓝 y, z ∈ W := hW.mem_nhds hy.1
    have h2 : ∀ᶠ z in 𝓝 y, ‖S.projection (r z) (S.value z)‖ < 1 :=
      (hwc.continuousAt (hW.mem_nhds hy.1)).norm.eventually_lt_const hy.2.1
    have h3 : ∀ᶠ z in 𝓝 y, ∀ s ∈ Icc (0 : ℝ) 1,
        m s z ∈ U ∧ ‖projection (γ (m s z)) - projection (γ z)‖ < 1 / 2 := by
      refine isCompact_Icc.eventually_forall_of_forall_eventually fun s hs => ?_
      have hmat : ContinuousAt (fun a : (Fin (n + k) → ℝ) × ℝ => m a.2 a.1) (y, s) :=
        hmc.continuousAt ((hW.prod isOpen_univ).mem_nhds ⟨hy.1, mem_univ _⟩)
      have hUm := (hy.2.2 s hs).1
      have hyU : y ∈ U := by
        have h := (hy.2.2 0 ⟨le_rfl, zero_le_one⟩).1
        rwa [hm0] at h
      have e1 : ∀ᶠ a : (Fin (n + k) → ℝ) × ℝ in 𝓝 (y, s), m a.2 a.1 ∈ U :=
        hmat.preimage_mem_nhds (hU.mem_nhds hUm)
      have hc1 : ContinuousAt (fun a : (Fin (n + k) → ℝ) × ℝ =>
          projection (γ (m a.2 a.1))) (y, s) :=
        ContinuousAt.comp (g := fun z => projection (γ z))
          (f := fun a : (Fin (n + k) → ℝ) × ℝ => m a.2 a.1)
          (hP.continuousOn.continuousAt (hU.mem_nhds hUm)) hmat
      have hc2 : ContinuousAt (fun a : (Fin (n + k) → ℝ) × ℝ => projection (γ a.1)) (y, s) :=
        ContinuousAt.comp (g := fun z => projection (γ z)) (f := Prod.fst)
          (hP.continuousOn.continuousAt (hU.mem_nhds hyU)) continuousAt_fst
      exact e1.and ((hc1.sub hc2).norm.eventually_lt_const (hy.2.2 s hs).2)
    filter_upwards [h1, h2, h3] with z a b c
    exact ⟨a, b, c⟩
  have hZW' : Z ⊆ W' := by
    intro y hy
    have hyU : y ∈ U := hy.1
    refine ⟨hZW ⟨y, hy⟩, ?_, fun s _ => ?_⟩
    · rw [hy.2, map_zero, norm_zero]
      exact one_pos
    · rw [hmz s y hy, sub_self, norm_zero]
      exact ⟨hyU, by norm_num⟩
  have hW'U (y) (hy : y ∈ W') : y ∈ U := by
    have h := (hy.2.2 0 ⟨le_rfl, zero_le_one⟩).1
    rwa [hm0] at h
  obtain ⟨C, hC, hZC, hCW⟩ := exists_compact_between hZc hW' hZW'
  obtain ⟨C', hC', hCC', hC'W⟩ := exists_compact_between hC hW' hCW
  obtain ⟨β, hβ0, hβ1, hβ⟩ := exists_continuous_zero_one_of_isClosed
    (isOpen_interior (s := C')).isClosed_compl hC.isClosed
    (disjoint_compl_left_iff_subset.mpr hCC')
  have hsβ (s : I) (y) : (s : ℝ) * β y ∈ Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg s.2.1 (hβ y).1,
      (mul_le_mul s.2.2 (hβ y).2 (hβ y).1 zero_le_one).trans_eq (one_mul 1)⟩
  let M : I × (Fin (n + k) → ℝ) → (Fin (n + k) → ℝ) := fun p => m ((p.1 : ℝ) * β p.2) p.2
  have hMU (p : I × (Fin (n + k) → ℝ)) (hp : p.2 ∈ W') : M p ∈ U := (hp.2.2 _ (hsβ _ _)).1
  let vec : I × (Fin (n + k) → ℝ) → EuclideanSpace ℝ (Fin q) := fun p =>
    projection (γ (M p)) (vector (γ p.2))
  let F : I × (Fin (n + k) → ℝ) → ThomSpace q k Y := fun p =>
    if hp : p.2 ∈ W' then
      point (plane ⟨γ (M p), hU1 _ (hMU p hp)⟩) (vec p) (label (γ (M p)))
    else γ p.2
  have hplane (p : I × (Fin (n + k) → ℝ)) (hp : p.2 ∈ W') :
      (plane ⟨γ (M p), hU1 _ (hMU p hp)⟩).projection = projection (γ (M p)) :=
    projection_plane _
  have hfix (p : I × (Fin (n + k) → ℝ)) (hp : p.2 ∈ W') :
      (plane ⟨γ (M p), hU1 _ (hMU p hp)⟩).projection (vec p) = vec p := by
    rw [hplane p hp]
    exact DFunLike.congr_fun (hd _ (hMU p hp)).1 _
  have hvn (p : I × (Fin (n + k) → ℝ)) (hp : p.2 ∈ W') : ‖vec p‖ < 1 := by
    refine lt_of_le_of_lt ((projection (γ (M p))).le_of_opNorm_le (hd _ (hMU p hp)).2.1 _) ?_
    rw [one_mul, (hd _ (hW'U _ hp)).2.2.2.2]
    exact hU1 _ (hW'U _ hp)
  have hstill (p : I × (Fin (n + k) → ℝ)) (h : (p.1 : ℝ) * β p.2 = 0) : F p = γ p.2 := by
    by_cases hp : p.2 ∈ W'
    · have e : M p = p.2 := by
        change m _ p.2 = p.2
        rw [h, hm0]
      have hyU := hW'U _ hp
      have key (z : Fin (n + k) → ℝ) (hz : z = p.2) (hz1 : height (γ z) < 1) :
          point (plane ⟨γ z, hz1⟩) (projection (γ z) (vector (γ p.2))) (label (γ z)) =
            γ p.2 := by
        subst hz
        rw [(hd _ hyU).2.2.2.1]
        exact point_plane ⟨γ p.2, hz1⟩
      rw [show F p = _ from dite_eq_left hp]
      exact key (M p) e _
    · exact dite_eq_right hp
  have hout (p : I × (Fin (n + k) → ℝ)) (hp : p.2 ∉ C') : F p = γ p.2 := by
    refine hstill p ?_
    have h : β p.2 = 0 := hβ0 fun h => hp (interior_subset h)
    rw [h, mul_zero]
  have hMc : ContinuousOn M {p | p.2 ∈ W'} := by
    have h1 : ContinuousOn (fun p : I × (Fin (n + k) → ℝ) => (p.2, (p.1 : ℝ) * β p.2))
        {p | p.2 ∈ W'} :=
      (continuous_snd.prodMk ((continuous_subtype_val.comp continuous_fst).mul
        (β.continuous.comp continuous_snd))).continuousOn
    exact hmc.comp h1 fun p hp => ⟨hp.1, mem_univ _⟩
  have hFc : Continuous F := by
    have hO : IsOpen {p : I × (Fin (n + k) → ℝ) | p.2 ∈ W'} := hW'.preimage continuous_snd
    have h1 : ContinuousOn F {p | p.2 ∈ W'} := by
      refine continuousOn_iff_continuous_domRestrict.mpr ?_
      let D := {p : I × (Fin (n + k) → ℝ) | p.2 ∈ W'}
      have hMd : Continuous fun p : D => M p.1 := hMc.domRestrict
      have hg : Continuous fun p : D => γ (M p.1) := γ.continuous.comp hMd
      have hg1 (p : D) : height (γ (M p.1)) < 1 := hU1 _ (hMU p.1 p.2)
      have hpl : Continuous fun p : D => plane ⟨γ (M p.1), hg1 p⟩ :=
        ThomSpace.continuous_plane.comp (hg.subtype_mk hg1)
      have hvec : Continuous fun p : D => vec p.1 := by
        refine (hP.continuousOn.comp_continuous hMd fun p => hMU p.1 p.2).clm_apply ?_
        exact hv.continuousOn.comp_continuous (continuous_snd.comp continuous_subtype_val)
          fun p => hW'U _ p.2
      have hlab : Continuous fun p : D => label (γ (M p.1)) :=
        ThomSpace.continuousOn_label.comp_continuous hg hg1
      exact (ThomSpace.continuous_point hpl hvec hlab).congr fun p =>
        (show F p.1 = _ from dite_eq_left p.2).symm
    refine continuous_iff_continuousAt.mpr fun p => ?_
    by_cases hp : p.2 ∈ W'
    · exact h1.continuousAt (hO.mem_nhds hp)
    · have h2 : ∀ᶠ z : I × (Fin (n + k) → ℝ) in 𝓝 p, z.2 ∉ C' :=
        continuous_snd.continuousAt.preimage_mem_nhds
          (hC'.isClosed.isOpen_compl.mem_nhds fun h => hp (hC'W h))
      refine (γ.continuous.comp continuous_snd).continuousAt.congr ?_
      filter_upwards [h2] with z hz
      exact (hout z hz).symm
  let γ' : C(Fin (n + k) → ℝ, ThomSpace q k Y) :=
    ⟨fun y => F (1, y), hFc.comp (continuous_const.prodMk continuous_id)⟩
  let H : γ.HomotopyRel γ' {y | r₀ ≤ height (γ y)} :=
    { toFun := F
      continuous_toFun := hFc
      map_zero_left := fun y => hstill (0, y) (zero_mul _)
      map_one_left := fun _ => rfl
      prop' := fun _ y hy => dite_eq_right fun h =>
        absurd (show height (γ y) < r₀ from hW'U y h) (not_lt.mpr hy) }
  have hht (y) : height (γ' y) = 0 ↔ y ∈ Z := by
    by_cases hy : y ∈ W'
    · have e : γ' y = _ := dite_eq_left (show ((1 : I), y).2 ∈ W' from hy)
      have h := (exists_point (hfix (1, y) hy) (hvn (1, y) hy).le
        (label (γ (M (1, y))))).1
      have hyU := hW'U _ hy
      rw [e, h, norm_eq_zero]
      constructor
      · intro h0
        have hv0 : vector (γ y) = 0 := by
          refine RegularSection.eq_zero_of_projection (P := projection (γ y))
            (Q := projection (γ (M (1, y)))) ?_ (hd y hyU).2.2.2.1 h0
          rw [norm_sub_rev]
          exact (hy.2.2 _ (hsβ _ _)).2.trans (by norm_num)
        exact ⟨hyU, by rw [hval y hyU, hv0]⟩
      · intro hyZ
        change projection (γ (M (1, y))) (vector (γ y)) = 0
        rw [← hval y hyU, hyZ.2, map_zero]
    · have e : γ' y = γ y := dite_eq_right hy
      rw [e, ← hZh]
  have htot (y) (hy : y ∈ interior C) : y ∈ W' := hCW (interior_subset hy)
  let incl : interior C → W := fun z => ⟨z.1, (htot z.1 z.2).1⟩
  have hincl : IsOpenEmbedding incl := by
    have h : IsOpenEmbedding (Subtype.val ∘ incl) := isOpen_interior.isOpenEmbedding_subtypeVal
    exact IsOpenEmbedding.of_comp incl hW.isOpenEmbedding_subtypeVal h
  let Φ' : interior C → S.TotalSpace := Φ ∘ incl
  have hΦ' : IsOpenEmbedding Φ' := hΦ.comp hincl
  have hπv (z : interior C) : (Φ' z).1.1.1 = r z.1 := (hΦv (incl z)).1
  have hwv (z : interior C) : (Φ' z).1.2 = S.projection (r z.1) (S.value z.1) :=
    (hΦv (incl z)).2
  have hZtot (x : S.ZeroSet) : x.1 ∈ interior C := hZC x.2
  let sec : C(S.ZeroSet, interior C) :=
    ⟨fun x => ⟨x.1, hZtot x⟩, continuous_subtype_val.subtype_mk _⟩
  let π : C(interior C, S.ZeroSet) :=
    ⟨fun z => (Φ' z).1.1, continuous_fst.comp (continuous_subtype_val.comp hΦ'.continuous)⟩
  have hπs (x : S.ZeroSet) : π (sec x) = x :=
    Subtype.ext ((hπv (sec x)).trans (hrz x))
  have hws (x : S.ZeroSet) : (Φ' (sec x)).1.2 = 0 := by
    rw [hwv]
    change S.projection (r x.1) (S.value x.1) = 0
    rw [x.2.2, map_zero]
  let bundle : TopologicalMicrobundle S.ZeroSet (interior C) (Fin k → ℝ) :=
    { sectionMap := sec
      projection := π
      projection_section := hπs
      localCoordinates := fun x => by
        let P : S.ZeroSet → EuclideanSpace ℝ (Fin q) →L[ℝ] EuclideanSpace ℝ (Fin q) :=
          fun x' => S.projection x'.1
        have hPc : Continuous P := S.continuous_zeroProjection
        have hPx1 : ‖P x‖ ≤ 1 := (hd x.1 x.2.1).2.1
        have hPP (x' : S.ZeroSet) (f : EuclideanSpace ℝ (Fin q)) : P x' (P x' f) = P x' f :=
          DFunLike.congr_fun (S.projection_idem x'.1 x'.2.1) f
        have hfx (g : S.fibre x) : P x g.1 = g.1 := by
          obtain ⟨f, hf⟩ := g.2
          have hf' : P x f = g.1 := hf
          rw [← hf', hPP]
        let A : S.ZeroSet → (S.fibre x →L[ℝ] S.fibre x) := fun x' =>
          (S.fibreMap x).comp ((P x').comp (S.fibre x).subtypeL)
        have hAc : Continuous A :=
          continuous_const.clm_comp (hPc.clm_comp continuous_const)
        let N : Set S.ZeroSet := {x' | ‖P x' - P x‖ < 1}
        have hN : IsOpen N := isOpen_lt (hPc.sub continuous_const).norm continuous_const
        have hunit (x') (hx' : x' ∈ N) : IsUnit (A x') := by
          have h : ‖1 - A x'‖ < 1 := by
            refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg
              (P x' - P x)) fun g => ?_) hx'
            have e : (((1 - A x') g : S.fibre x) : EuclideanSpace ℝ (Fin q)) =
                P x ((P x - P x') g.1) := by
              change g.1 - P x (P x' g.1) = P x (P x g.1 - P x' g.1)
              rw [map_sub, hfx, hfx]
            change ‖(((1 - A x') g : S.fibre x) : EuclideanSpace ℝ (Fin q))‖ ≤ _
            rw [e, norm_sub_rev]
            refine ((P x).le_of_opNorm_le hPx1 _).trans ?_
            rw [one_mul]
            exact (P x - P x').le_opNorm _
          have : CompleteSpace (S.fibre x) := FiniteDimensional.complete ℝ _
          have h' := isUnit_one_sub_of_norm_lt_one (R := S.fibre x →L[ℝ] S.fibre x) h
          rwa [sub_sub_cancel] at h'
        let B : S.ZeroSet × S.fibre x → EuclideanSpace ℝ (Fin q) := fun a =>
          P a.1 (Ring.inverse (A a.1) a.2).1
        have hBP (a : S.ZeroSet × S.fibre x) : S.projection a.1.1 (B a) = B a := hPP _ _
        have hAB (a : S.ZeroSet × S.fibre x) (ha : a.1 ∈ N) : S.fibreMap x (B a) = a.2 := by
          change (A a.1 * Ring.inverse (A a.1)) a.2 = a.2
          rw [Ring.mul_inverse_cancel _ (hunit _ ha)]
          rfl
        have hBc : ContinuousOn B (N ×ˢ univ) := by
          have h1 : ContinuousOn (fun a : S.ZeroSet × S.fibre x => Ring.inverse (A a.1))
              (N ×ˢ univ) := by
            intro a ha
            obtain ⟨u, hu⟩ := hunit _ ha.1
            have : CompleteSpace (S.fibre x) := FiniteDimensional.complete ℝ _
            have h := NormedRing.inverse_continuousAt (R := S.fibre x →L[ℝ] S.fibre x) u
            rw [hu] at h
            exact (ContinuousAt.comp (f := fun a : S.ZeroSet × S.fibre x => A a.1) (x := a) h
              (hAc.comp continuous_fst).continuousAt).continuousWithinAt
          exact (hPc.comp continuous_fst).continuousOn.clm_apply
            (continuous_subtype_val.comp_continuousOn
              (h1.clm_apply continuous_snd.continuousOn))
        let χ : OpenPartialHomeomorph S.TotalSpace (S.ZeroSet × S.fibre x) :=
          { toFun := fun p => (p.1.1, S.fibreMap x p.1.2)
            invFun := fun a => ⟨(a.1, B a), hBP a⟩
            source := {p | p.1.1 ∈ N}
            target := N ×ˢ univ
            map_source' := fun p hp => ⟨hp, mem_univ _⟩
            map_target' := fun a ha => ha.1
            left_inv' := fun p hp => by
              refine Subtype.ext (Prod.ext rfl (sub_eq_zero.mp ?_))
              refine RegularSection.eq_zero_of_projection (P := P p.1.1) (Q := P x) hp ?_ ?_
              · rw [map_sub, show P p.1.1 p.1.2 = p.1.2 from p.2]
                exact congrArg (· - p.1.2) (hBP (p.1.1, S.fibreMap x p.1.2))
              · have h := congrArg (fun g : S.fibre x => g.1)
                  (hAB (p.1.1, S.fibreMap x p.1.2) hp)
                change P x (B _) = P x p.1.2 at h
                rw [map_sub, h, sub_self]
            right_inv' := fun a ha => Prod.ext rfl (hAB a ha.1)
            open_source := hN.preimage (continuous_fst.comp continuous_subtype_val)
            open_target := hN.prod isOpen_univ
            continuousOn_toFun := ((continuous_fst.comp continuous_subtype_val).prodMk
              ((S.fibreMap x).continuous.comp
                (continuous_snd.comp continuous_subtype_val))).continuousOn
            continuousOn_invFun := by
              rw [continuousOn_iff_continuous_domRestrict]
              refine Continuous.subtype_mk (Continuous.prodMk
                (continuous_fst.comp continuous_subtype_val) ?_) _
              exact hBc.domRestrict }
        have hrank : Module.finrank ℝ (S.fibre x) = Module.finrank ℝ (Fin k → ℝ) := by
          rw [Module.finrank_fin_fun]
          exact S.finrank_range x.1 x.2.1
        let a : S.fibre x ≃L[ℝ] (Fin k → ℝ) := ContinuousLinearEquiv.ofFinrankEq hrank
        have : Nonempty (interior C) := ⟨sec x⟩
        let t := hΦ'.toOpenPartialHomeomorph Φ'
        have hts : t.source = univ := hΦ'.toOpenPartialHomeomorph_source Φ'
        let e := (t.trans χ).transHomeomorph
          ((Homeomorph.refl S.ZeroSet).prodCongr a.toHomeomorph)
        have hsrc (z : interior C) : z ∈ e.source ↔ (Φ' z).1.1 ∈ N := by
          change z ∈ t.source ∧ Φ' z ∈ χ.source ↔ _
          rw [hts]
          exact ⟨fun h => h.2, fun h => ⟨mem_univ _, h⟩⟩
        have hxN : x ∈ N := by
          change ‖P x - P x‖ < 1
          rw [sub_self, norm_zero]
          exact one_pos
        refine ⟨e, ?_, fun z _ => rfl, fun y hy => ?_⟩
        · refine (hsrc _).mpr ?_
          rw [show (Φ' (sec x)).1.1 = x from hπs x]
          exact hxN
        · refine Prod.ext (hπs y) ?_
          change a (S.fibreMap x (Φ' (sec y)).1.2) = 0
          rw [hws, map_zero, map_zero] }
  let ν : NormalMicrobundle Z k :=
    { total := interior C
      isOpen_total := isOpen_interior
      bundle := bundle
      section_eq := fun _ => rfl }
  let w : (Fin (n + k) → ℝ) → EuclideanSpace ℝ (Fin q) := fun y =>
    S.projection (r y) (S.value y)
  refine ⟨Z, this, S.chartedSpace, S.isManifold, γ', ν, w, ⟨H⟩, hht,
    fun x => ?_, fun z => ?_, fun x => ?_⟩
  · have hx : x.1 ∈ W' := hZW' x.2
    have e : γ' x.1 = _ := dite_eq_left (show ((1 : I), x.1).2 ∈ W' from hx)
    have eM : M (1, x.1) = x.1 := hmz _ _ x.2
    have hxU := hW'U _ hx
    have key (z : Fin (n + k) → ℝ) (hz : z = x.1) (hz1 : height (γ z) < 1) :
        point (plane ⟨γ z, hz1⟩) (projection (γ z) (vector (γ x.1))) (label (γ z)) =
          γ x.1 := by
      subst hz
      rw [(hd _ hxU).2.2.2.1]
      exact point_plane ⟨γ x.1, hz1⟩
    rw [e]
    exact key (M (1, x.1)) eM _
  · have hz : z.1 ∈ W' := htot z.1 z.2
    have hp : (ν.bundle.projection z).1 = r z.1 := hπv z
    have hzU : r z.1 ∈ U := by
      have h := (hz.2.2 1 ⟨zero_le_one, le_rfl⟩).1
      rwa [hm1] at h
    have h1 : height (γ (ν.bundle.projection z).1) < 1 := by
      rw [hp]
      exact hU1 _ hzU
    refine ⟨h1, hz.2.1, ?_, ?_⟩
    · rw [projection_plane]
      change projection (γ (ν.bundle.projection z).1) (w z.1) = w z.1
      rw [hp]
      exact DFunLike.congr_fun (hd _ hzU).1 _
    · have e : γ' z.1 = _ := dite_eq_left (show ((1 : I), z.1).2 ∈ W' from hz)
      have hb : β z.1 = 1 := hβ1 (interior_subset z.2)
      have eM : M (1, z.1) = (ν.bundle.projection z).1 := by
        change m ((1 : ℝ) * β z.1) z.1 = _
        rw [hb, mul_one, hm1, hp]
      have key (a : Fin (n + k) → ℝ) (ha : a = (ν.bundle.projection z).1)
          (ha1 : height (γ a) < 1) :
          point (plane ⟨γ a, ha1⟩) (projection (γ a) (vector (γ z.1))) (label (γ a)) =
            point (plane ⟨_, h1⟩) (w z.1) (label (γ (ν.bundle.projection z).1)) := by
        subst ha
        have ew : projection (γ (ν.bundle.projection z).1) (vector (γ z.1)) = w z.1 := by
          change _ = projection (γ (r z.1)) (S.value z.1)
          rw [hp, hval z.1 (hW'U _ hz)]
        rw [ew]
      rw [e]
      exact key (M (1, z.1)) eM _
  · let G : Set S.TotalSpace := {p | p.1.1 = x}
    have hG (p : G) : projection (γ x.1) p.1.1.2 = p.1.1.2 := by
      have h := p.1.2
      rw [show p.1.1.1 = x from p.2] at h
      exact h
    let κ : G ≃ₜ {f : EuclideanSpace ℝ (Fin q) // projection (γ x.1) f = f} :=
      { toFun := fun p => ⟨p.1.1.2, hG p⟩
        invFun := fun f => ⟨⟨(x, f.1), f.2⟩, rfl⟩
        left_inv := fun p => Subtype.ext (Subtype.ext (Prod.ext p.2.symm rfl))
        right_inv := fun f => rfl
        continuous_toFun := Continuous.subtype_mk
          (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)) hG
        continuous_invFun := Continuous.subtype_mk (Continuous.subtype_mk
          (continuous_const.prodMk continuous_subtype_val) _) _ }
    exact ⟨fun z => κ ⟨Φ' z.1, z.2⟩, κ.isOpenEmbedding.comp (hΦ'.restrictPreimage G),
      fun z => hwv z.1⟩

end Novikov
