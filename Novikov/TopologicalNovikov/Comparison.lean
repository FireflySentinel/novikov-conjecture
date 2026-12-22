module

public import Novikov.TopologicalPontryaginExistence
public import Novikov.PontryaginTangentComparison
public import Novikov.SmoothPontryagin
public import Novikov.SmoothTubular
public import NovikovDefinitions.SmoothHirzebruchClass

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Filter Set Topology HomologicalComplex
  MonoidalCategory
open scoped Simplicial Manifold ContDiff Matrix

namespace Novikov

open PontryaginDef

theorem isHirzebruchLClass_existsUnique {d : ℕ} (M : ClosedOrientedManifold.{0} d) (i : ℕ) :
    ∃! L, IsHirzebruchLClass M i L := by
  have h (j : ℕ) : ∃! a, IsRationalPontryagin M j a := by
    obtain ⟨c, hc, hn⟩ := exists_normalizedPontryagin j
    exact isRationalPontryagin_existsUnique_of_stableClass M j c hc hn
      (fun _ hc' hn' => stableCochain_classes_eq j hc hn hc' hn')
  choose p hp hu using fun j : Fin i => (h j.val).exists.imp (fun a ha =>
    And.intro ha (fun b (hb : IsRationalPontryagin M j.val b) => (h j.val).unique hb ha))
  refine ⟨_, ⟨p, hp, rfl⟩, ?_⟩
  rintro _ ⟨q, hq, rfl⟩
  exact congrArg (hirzebruchClassFromPontryagin M.space i i) (funext fun j => hu j _ (hq j))

namespace PontryaginDef

section Germ

variable {d : ℕ} {n m : SimplexCategory}

def linearGermRepresentative (g : LinearBarSimplex d n) (hg : IsLinearBarSimplex g)
    (i j : Fin (n.len+1)) : GermRepresentative d n where
  coordinates := Homeomorph.toOpenPartialHomeomorph
    { toFun := fun z => (z.1, g i j z.1 *ᵥ z.2)
      invFun := fun z => (z.1, g j i z.1 *ᵥ z.2)
      left_inv := fun z => by
        refine Prod.ext rfl ?_
        change g j i z.1 *ᵥ (g i j z.1 *ᵥ z.2) = z.2
        rw [Matrix.mulVec_mulVec, ← hg.2 i j i, hg.1, Matrix.one_mulVec]
      right_inv := fun z => by
        refine Prod.ext rfl ?_
        change g i j z.1 *ᵥ (g j i z.1 *ᵥ z.2) = z.2
        rw [Matrix.mulVec_mulVec, ← hg.2 j i j, hg.1, Matrix.one_mulVec]
      continuous_toFun := continuous_fst.prodMk
        (Continuous.matrix_mulVec ((g i j).continuous.comp continuous_fst) continuous_snd)
      continuous_invFun := continuous_fst.prodMk
        (Continuous.matrix_mulVec ((g j i).continuous.comp continuous_fst) continuous_snd) }
  zero_mem _ := mem_univ _
  zero_apply x := Prod.ext rfl (Matrix.mulVec_zero (g i j x))
  projection_eq _ _ := rfl

def linearGerm (g : LinearBarSimplex d n) (hg : IsLinearBarSimplex g) : GermBarSimplex d n :=
  linearGermRepresentative g hg

theorem linearGerm_valid (g : LinearBarSimplex d n) (hg : IsLinearBarSimplex g) :
    IsGermBarSimplex (linearGerm g hg) := by
  refine ⟨fun i => Eventually.of_forall fun z => ?_, fun i j k => Eventually.of_forall fun z => ?_⟩
  · refine Prod.ext rfl ?_
    change g i i z.1 *ᵥ z.2 = z.2
    rw [hg.1, Matrix.one_mulVec]
  · refine Prod.ext rfl ?_
    change g i k z.1 *ᵥ z.2 = g j k z.1 *ᵥ (g i j z.1 *ᵥ z.2)
    rw [Matrix.mulVec_mulVec, ← hg.2 i j k]

def linearToGermCochain {q : ℕ} (c : StableCochain q) : LinearStableCochain q :=
  fun d g => by
    classical
    exact if hg : IsLinearBarSimplex g then c d (linearGerm g hg) else 0

theorem linearToGermCochain_apply {q : ℕ} (c : StableCochain q) (d : ℕ)
    (g : LinearBarSimplex d ⦋q⦌) (hg : IsLinearBarSimplex g) :
    linearToGermCochain c d g = c d (linearGerm g hg) := by
  unfold linearToGermCochain
  rw [dite_eq_left hg]

theorem isLinearStableCocycle_linearToGermCochain {q : ℕ} (c : StableCochain q)
    (hc : IsStableCocycle c) : IsLinearStableCocycle (linearToGermCochain c) := by
  constructor
  · intro d g h hg hh hs
    rw [linearToGermCochain_apply c d g hg, linearToGermCochain_apply c (d+1) h hh]
    refine hc.2.1 d _ _ (linearGerm_valid g hg) (linearGerm_valid h hh)
      (fun i j => Eventually.of_forall fun z => Prod.ext rfl ?_)
    exact hs i j z.1 z.2
  · intro d g faces hg hf hr
    simp_rw [fun i => linearToGermCochain_apply c d (faces i) (hf i)]
    refine hc.2.2 d (linearGerm g hg) (fun i => linearGerm (faces i) (hf i))
      (linearGerm_valid g hg) (fun i => linearGerm_valid _ (hf i))
      (fun k i j => Eventually.of_forall fun z => Prod.ext rfl ?_)
    change faces k i j z.1 *ᵥ z.2 = _
    rw [hr k i j z.1]
    rfl

theorem linearNormalizedPontryagin_linearToGermCochain (i : ℕ) (c : StableCochain (4*(i+1)))
    (hn : NormalizedPontryagin i c) :
    LinearNormalizedPontryagin i (linearToGermCochain c) := by
  intro r
  obtain ⟨correction, h⟩ := hn r
  refine ⟨correction, fun p g hg ht => ?_⟩
  rw [linearToGermCochain_apply c _ g hg]
  refine h p (linearGerm g hg) (linearGerm_valid g hg)
    (fun a b => Eventually.of_forall fun z => Prod.ext rfl ?_)
  exact ht a b z.1 z.2

end Germ

section Exponential

variable {d N : ℕ} {M : ClosedOrientedManifold.{0} d}

attribute [local instance] ClosedOrientedManifold.charts

variable (T : TubularEmbedding M.space d N)

theorem proj_embed (x : M.space) : T.proj (T.embed x) = x := by
  refine T.isEmbedding.injective ?_
  rw [T.embed_proj _ (T.embed_mem_neighbourhood x), T.retraction_embed]

theorem exists_exponentialChart (φ : OpenPartialHomeomorph M.space (Fiber d))
    (hφ : IsSmoothChart M φ) :
    ∃ H : OpenPartialHomeomorph (Fiber d × Fiber d) (Fiber d × Fiber d),
      (∀ u ∈ φ.target, (u, (0 : Fiber d)) ∈ H.source) ∧
      (∀ u ∈ φ.target, H (u, 0) = (u, 0)) ∧
      ∀ p ∈ H.source, p.1 ∈ φ.target ∧
        T.proj (T.embed (φ.symm p.1) + fderiv ℝ (fun w => T.embed (φ.symm w)) p.1 p.2) ∈
          φ.source ∧
        H p = (p.1, -p.1 + φ (T.proj
          (T.embed (φ.symm p.1) + fderiv ℝ (fun w => T.embed (φ.symm w)) p.1 p.2))) := by
  classical
  let E : Fiber d → Fin N → ℝ := fun w => T.embed (φ.symm w)
  have hE : ContDiffOn ℝ ∞ E φ.target :=
    contMDiffOn_iff_contDiffOn.mp
      (T.contMDiff_embed.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas hφ))
  have hDE : ContDiffOn ℝ ∞ (fderiv ℝ E) φ.target :=
    hE.fderiv_of_isOpen φ.open_target (by exact_mod_cast le_top)
  let V : Fiber d × Fiber d → Fin N → ℝ := fun p => E p.1 + fderiv ℝ E p.1 p.2
  have hfst : MapsTo Prod.fst (φ.target ×ˢ (univ : Set (Fiber d))) φ.target := fun _ h => h.1
  have hV : ContDiffOn ℝ ∞ V (φ.target ×ˢ univ) :=
    (hE.comp contDiff_fst.contDiffOn hfst).add
      ((hDE.comp contDiff_fst.contDiffOn hfst).clm_apply contDiff_snd.contDiffOn)
  let P : Set (Fin N → ℝ) := T.neighbourhood ∩ T.proj ⁻¹' φ.source
  have hP : IsOpen P :=
    T.contMDiffOn_proj.continuousOn.isOpen_inter_preimage T.isOpen_neighbourhood φ.open_source
  let Q : (Fin N → ℝ) → Fiber d := fun y => φ (T.proj y)
  have hQ : ContDiffOn ℝ ∞ Q P :=
    contMDiffOn_iff_contDiffOn.mp
      ((contMDiffOn_of_mem_maximalAtlas hφ).comp (T.contMDiffOn_proj.mono inter_subset_left)
        (fun _ h => h.2))
  let O : Set (Fiber d × Fiber d) := (φ.target ×ˢ univ) ∩ V ⁻¹' P
  have hO : IsOpen O :=
    hV.continuousOn.isOpen_inter_preimage (φ.open_target.prod isOpen_univ) hP
  let Φ : Fiber d × Fiber d → Fiber d := fun p => -p.1 + Q (V p)
  have hΦ : ContDiffOn ℝ ∞ Φ O :=
    contDiff_fst.neg.contDiffOn.add (hQ.comp (hV.mono inter_subset_left) (fun _ h => h.2))
  have hQE (u : Fiber d) (hu : u ∈ φ.target) : Q (E u) = u := by
    change φ (T.proj (T.embed (φ.symm u))) = u
    rw [proj_embed, φ.right_inv hu]
  have hEP (u : Fiber d) (hu : u ∈ φ.target) : E u ∈ P := by
    refine ⟨T.embed_mem_neighbourhood _, ?_⟩
    change T.proj (T.embed (φ.symm u)) ∈ φ.source
    rw [proj_embed]
    exact φ.map_target hu
  have hV0 (u : Fiber d) : V (u, 0) = E u := by
    change E u + fderiv ℝ E u 0 = E u
    rw [map_zero, add_zero]
  have hO0 (u : Fiber d) (hu : u ∈ φ.target) : (u, (0 : Fiber d)) ∈ O :=
    ⟨⟨hu, mem_univ _⟩, by change V (u, 0) ∈ P; rw [hV0]; exact hEP u hu⟩
  have hΦ0 (u : Fiber d) (hu : u ∈ φ.target) : Φ (u, 0) = 0 := by
    change -u + Q (V (u, 0)) = 0
    rw [hV0, hQE u hu, neg_add_cancel]
  have hΦd (p) (hp : p ∈ O) : DifferentiableAt ℝ Φ p :=
    (hΦ.contDiffAt (hO.mem_nhds hp)).differentiableAt (by simp)
  let D : Fiber d × Fiber d → Fiber d →L[ℝ] Fiber d :=
    fun p => (fderiv ℝ Φ p).comp (ContinuousLinearMap.inr ℝ (Fiber d) (Fiber d))
  have hD (p) (hp : p ∈ O) : HasFDerivAt (fun v => Φ (p.1, v)) (D p) p.2 := by
    have h : HasFDerivAt Φ (fderiv ℝ Φ p) (p.1, p.2) := (hΦd p hp).hasFDerivAt
    exact h.comp p.2 (hasFDerivAt_prodMk_right p.1 p.2)
  have hDc : ContinuousOn D O :=
    (hΦ.continuousOn_fderiv_of_isOpen hO (by simp)).clm_comp continuousOn_const
  have hD0 (u : Fiber d) (hu : u ∈ φ.target) : D (u, 0) = 1 := by
    have h₁ := hD (u, 0) (hO0 u hu)
    have h₂ : HasFDerivAt (fun v => Φ (u, v))
        ((fderiv ℝ Q (E u)).comp (fderiv ℝ E u)) 0 := by
      have hQd : HasFDerivAt Q (fderiv ℝ Q (E u)) (V (u, 0)) := by
        rw [hV0]
        exact ((hQ.contDiffAt (hP.mem_nhds (hEP u hu))).differentiableAt (by simp)).hasFDerivAt
      have hVd : HasFDerivAt (fun v => V (u, v)) (fderiv ℝ E u) 0 :=
        (fderiv ℝ E u).hasFDerivAt.const_add (E u)
      exact (hQd.comp 0 hVd).const_add (-u)
    have h₃ : (fderiv ℝ Q (E u)).comp (fderiv ℝ E u) = 1 := by
      have hc : HasFDerivAt (Q ∘ E) ((fderiv ℝ Q (E u)).comp (fderiv ℝ E u)) u :=
        ((hQ.contDiffAt (hP.mem_nhds (hEP u hu))).differentiableAt (by simp)).hasFDerivAt.comp u
          ((hE.contDiffAt (φ.open_target.mem_nhds hu)).differentiableAt (by simp)).hasFDerivAt
      have hid : Q ∘ E =ᶠ[𝓝 u] id :=
        Filter.eventuallyEq_of_mem (φ.open_target.mem_nhds hu) hQE
      exact (hc.congr_of_eventuallyEq hid.symm).unique (hasFDerivAt_id u)
    exact (h₁.unique h₂).trans h₃
  let U' : Set (Fiber d × Fiber d) := O ∩ D ⁻¹' Metric.ball 1 (1/2)
  have hU' : IsOpen U' := hDc.isOpen_inter_preimage hO Metric.isOpen_ball
  let Wset : Set (Fiber d × Fiber d) := Set.ofPred fun p =>
    ∃ r : ℝ, ‖p.2‖ < r ∧ ∀ w : Fiber d, ‖w‖ ≤ r → (p.1, w) ∈ U'
  have hW : IsOpen Wset := by
    rw [isOpen_iff_mem_nhds]
    rintro p ⟨r, hr, h⟩
    have hsub : ({p.1} : Set (Fiber d)) ×ˢ Metric.closedBall (0 : Fiber d) r ⊆ U' := by
      rintro ⟨a, w⟩ ⟨ha, hw⟩
      obtain rfl : a = p.1 := ha
      exact h w (mem_closedBall_zero_iff.mp hw)
    obtain ⟨A, B, hA, -, hpA, hrB, hAB⟩ := generalized_tube_lemma isCompact_singleton
      (isCompact_closedBall (0 : Fiber d) r) hU' hsub
    refine Filter.mem_of_superset ((hA.prod (isOpen_lt continuous_norm continuous_const)).mem_nhds
      (show p ∈ A ×ˢ (Set.ofPred fun w : Fiber d => ‖w‖ < r) from ⟨hpA rfl, hr⟩)) ?_
    rintro q ⟨hqA, hqr⟩
    exact ⟨r, hqr, fun w hw => hAB ⟨hqA, hrB (mem_closedBall_zero_iff.mpr hw)⟩⟩
  have hWU (p) (hp : p ∈ Wset) : p ∈ U' := by
    obtain ⟨r, hr, h⟩ := hp
    exact h p.2 hr.le
  have hW0 (u : Fiber d) (hu : u ∈ φ.target) : (u, (0 : Fiber d)) ∈ Wset := by
    have h0 : (u, (0 : Fiber d)) ∈ U' :=
      ⟨hO0 u hu, by change D (u, 0) ∈ Metric.ball 1 (1/2); rw [hD0 u hu]
                    exact Metric.mem_ball_self (by norm_num)⟩
    obtain ⟨ε, hε, h⟩ := Metric.isOpen_iff.mp hU' _ h0
    refine ⟨ε/2, by rw [norm_zero]; positivity, fun w hw => h ?_⟩
    rw [Metric.mem_ball, Prod.dist_eq, dist_self, dist_zero_right]
    exact max_lt hε (lt_of_le_of_lt hw (by linarith))
  let F : Fiber d × Fiber d → Fiber d × Fiber d := fun p => (p.1, Φ p)
  have hinj : InjOn F Wset := by
    rintro ⟨u, v⟩ ⟨r, hr, h⟩ ⟨u', v'⟩ ⟨r', hr', h'⟩ he
    obtain ⟨rfl, hv⟩ := Prod.ext_iff.mp he
    refine Prod.ext rfl ?_
    have hball : ∀ w : Fiber d, ‖w‖ ≤ max r r' → (u, w) ∈ U' := fun w hw => by
      rcases le_total r r' with hrr | hrr
      · exact h' w (by rwa [max_eq_right hrr] at hw)
      · exact h w (by rwa [max_eq_left hrr] at hw)
    let g : Fiber d → Fiber d := fun w => Φ (u, w) - w
    have hg : ‖g v - g v'‖ ≤ (1/2) * ‖v - v'‖ := by
      refine (convex_closedBall (0 : Fiber d) (max r r')).norm_image_sub_le_of_norm_hasFDerivWithin_le
        (f' := fun w => D (u, w) - 1) (fun w hw => ?_) (fun w hw => ?_)
        (mem_closedBall_zero_iff.mpr (hr'.le.trans (le_max_right _ _)))
        (mem_closedBall_zero_iff.mpr (hr.le.trans (le_max_left _ _)))
      · exact ((hD (u, w) (hball w (mem_closedBall_zero_iff.mp hw)).1).sub
          (hasFDerivAt_id w)).hasFDerivWithinAt
      · have h2 := (hball w (mem_closedBall_zero_iff.mp hw)).2
        change D (u, w) ∈ Metric.ball 1 (1/2) at h2
        rw [Metric.mem_ball, dist_eq_norm] at h2
        exact h2.le
    have he' : g v - g v' = -(v - v') := by
      change (Φ (u, v) - v) - (Φ (u, v') - v') = -(v - v')
      rw [show Φ (u, v) = Φ (u, v') from hv]
      abel
    rw [he', norm_neg] at hg
    have h0 : ‖v - v'‖ = 0 := le_antisymm (by linarith) (norm_nonneg _)
    exact sub_eq_zero.mp (norm_eq_zero.mp h0)
  have hFc : ContDiffOn ℝ ∞ F O := contDiff_fst.contDiffOn.prodMk hΦ
  have hopen : IsOpenMap (Wset.domRestrict F) := by
    refine IsOpenMap.of_nhds_le fun p => ?_
    have hp := hWU _ p.2
    have hunit : IsUnit (D p.1) := by
      have h2 := hp.2
      change D p.1 ∈ Metric.ball 1 (1/2) at h2
      rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev] at h2
      have h3 := isUnit_one_sub_of_norm_lt_one (x := 1 - D p.1) (h2.trans (by norm_num))
      rwa [sub_sub_cancel] at h3
    let B : Fiber d ≃L[ℝ] Fiber d := ContinuousLinearEquiv.unitsEquiv ℝ (Fiber d) hunit.unit
    have hB (w : Fiber d) : B w = fderiv ℝ Φ p.1 (0, w) := rfl
    let A : Fiber d →L[ℝ] Fiber d :=
      (fderiv ℝ Φ p.1).comp (ContinuousLinearMap.inl ℝ (Fiber d) (Fiber d))
    have hsplit (a b : Fiber d) : fderiv ℝ Φ p.1 (a, b) = A a + B b := by
      rw [hB]
      change _ = fderiv ℝ Φ p.1 (a, 0) + fderiv ℝ Φ p.1 (0, b)
      rw [← map_add]
      simp
    let L : (Fiber d × Fiber d) ≃L[ℝ] (Fiber d × Fiber d) :=
      ContinuousLinearEquiv.equivOfInverse
        ((ContinuousLinearMap.fst ℝ _ _).prod (fderiv ℝ Φ p.1))
        ((ContinuousLinearMap.fst ℝ _ _).prod ((B.symm : Fiber d →L[ℝ] Fiber d).comp
          (ContinuousLinearMap.snd ℝ _ _ - A.comp (ContinuousLinearMap.fst ℝ _ _))))
        (fun q => by
          refine Prod.ext rfl ?_
          change B.symm (fderiv ℝ Φ p.1 q - A q.1) = q.2
          rw [show fderiv ℝ Φ p.1 q = A q.1 + B q.2 from hsplit q.1 q.2, add_sub_cancel_left,
            B.symm_apply_apply])
        (fun q => by
          refine Prod.ext rfl ?_
          change fderiv ℝ Φ p.1 (q.1, B.symm (q.2 - A q.1)) = q.2
          rw [hsplit, B.apply_symm_apply, add_sub_cancel])
    have hs : HasStrictFDerivAt F (L : (Fiber d × Fiber d) →L[ℝ] (Fiber d × Fiber d)) p.1 :=
      hasStrictFDerivAt_fst.prodMk ((hΦ.contDiffAt (hO.mem_nhds hp.1)).hasStrictFDerivAt (by simp))
    have hm := hs.map_nhds_eq_of_equiv
    change 𝓝 (F p.1) ≤ map (F ∘ Subtype.val) (𝓝 p)
    rw [← Filter.map_map, hW.isOpenEmbedding_subtypeVal.map_nhds_eq, hm]
  let H : OpenPartialHomeomorph (Fiber d × Fiber d) (Fiber d × Fiber d) :=
    OpenPartialHomeomorph.ofContinuousOpenRestrict (hinj.toPartialEquiv F Wset)
      (hFc.continuousOn.mono (fun p hp => (hWU p hp).1)) hopen hW
  refine ⟨H, hW0, fun u hu => ?_, fun p hp => ?_⟩
  · exact Prod.ext rfl (hΦ0 u hu)
  · have h := (hWU p hp).1
    exact ⟨h.1.1, h.2.2, rfl⟩

def exponentialChart (φ : OpenPartialHomeomorph M.space (Fiber d)) (hφ : IsSmoothChart M φ) :
    OpenPartialHomeomorph (Fiber d × Fiber d) (Fiber d × Fiber d) :=
  Classical.choose (exists_exponentialChart T φ hφ)

theorem exponentialChart_spec (φ : OpenPartialHomeomorph M.space (Fiber d))
    (hφ : IsSmoothChart M φ) :
    (∀ u ∈ φ.target, (u, (0 : Fiber d)) ∈ (exponentialChart T φ hφ).source) ∧
    (∀ u ∈ φ.target, exponentialChart T φ hφ (u, 0) = (u, 0)) ∧
    ∀ p ∈ (exponentialChart T φ hφ).source, p.1 ∈ φ.target ∧
      T.proj (T.embed (φ.symm p.1) + fderiv ℝ (fun w => T.embed (φ.symm w)) p.1 p.2) ∈ φ.source ∧
      exponentialChart T φ hφ p = (p.1, -p.1 + φ (T.proj
        (T.embed (φ.symm p.1) + fderiv ℝ (fun w => T.embed (φ.symm w)) p.1 p.2))) :=
  Classical.choose_spec (exists_exponentialChart T φ hφ)

theorem exponentialChart_fst (φ : OpenPartialHomeomorph M.space (Fiber d))
    (hφ : IsSmoothChart M φ) (p) (hp : p ∈ (exponentialChart T φ hφ).source) :
    (exponentialChart T φ hφ p).1 = p.1 := by
  rw [((exponentialChart_spec T φ hφ).2.2 p hp).2.2]

def exponentialRepresentative {n : SimplexCategory} (φ : OpenPartialHomeomorph M.space (Fiber d))
    (hφ : IsSmoothChart M φ) (base : C(Weight n, M.space)) (hb : ∀ x, base x ∈ φ.source) :
    GermRepresentative d n :=
  let u : C(Weight n, Fiber d) :=
    ⟨fun x => φ (base x), φ.continuousOn.comp_continuous base.continuous hb⟩
  { coordinates := FiberGermRepresentative.pullbackCoordinates u (exponentialChart T φ hφ)
      (exponentialChart_fst T φ hφ)
    zero_mem := fun x => (exponentialChart_spec T φ hφ).1 _ (φ.map_source (hb x))
    zero_apply := fun x => Prod.ext rfl (by
      change (exponentialChart T φ hφ (φ (base x), 0)).2 = 0
      rw [(exponentialChart_spec T φ hφ).2.1 _ (φ.map_source (hb x))])
    projection_eq := fun _ _ => rfl }

theorem transition_mul_exponential {n : SimplexCategory} (p : TangentChartSimplex M n)
    (hp : ∀ i, IsSmoothChart M (p.charts i)) (g : LinearBarSimplex d n)
    (hg : IsLinearBarSimplex g) (ht : IsTangentDerivative p g) (i j : Fin (n.len+1)) :
    (p.germBar i j).germ *
        (exponentialRepresentative T (p.charts i) (hp i) p.baseMap (p.image_mem i)).germ =
      (exponentialRepresentative T (p.charts j) (hp j) p.baseMap (p.image_mem j)).germ *
        (linearGerm g hg i j).germ := by
  let a := (p.germBar i j).existing
  let b := (exponentialRepresentative T (p.charts i) (hp i) p.baseMap (p.image_mem i)).existing
  let c := (exponentialRepresentative T (p.charts j) (hp j) p.baseMap (p.image_mem j)).existing
  let l := (linearGerm g hg i j).existing
  change FiberGerm.mk (a * b) = FiberGerm.mk (c * l)
  rw [FiberGerm.mk_eq_iff]
  filter_upwards [(a * b).source_eventually, (c * l).source_eventually] with z h₁ h₂
  change z ∈ (b.coordinates.trans a.coordinates).source at h₁
  change z ∈ (l.coordinates.trans c.coordinates).source at h₂
  rw [OpenPartialHomeomorph.trans_source] at h₁ h₂
  change a.coordinates (b.coordinates z) = c.coordinates (l.coordinates z)
  let x := z.1
  let y := p.baseMap x
  let φ := p.charts i
  let ψ := p.charts j
  have hyφ : y ∈ φ.source := p.image_mem i x
  have hyψ : y ∈ ψ.source := p.image_mem j x
  have hb : (φ y, z.2) ∈ (exponentialChart T φ (hp i)).source := h₁.1
  obtain ⟨-, hbm, hbv⟩ := (exponentialChart_spec T φ (hp i)).2.2 _ hb
  have hc : (ψ y, g i j x *ᵥ z.2) ∈ (exponentialChart T ψ (hp j)).source := h₂.2
  obtain ⟨-, -, hcv⟩ := (exponentialChart_spec T ψ (hp j)).2.2 _ hc
  have hbz : b.coordinates z = (x, -φ y + φ (T.proj
      (T.embed (φ.symm (φ y)) + fderiv ℝ (fun w => T.embed (φ.symm w)) (φ y) z.2))) := by
    change (x, (exponentialChart T φ (hp i) (φ y, z.2)).2) = _
    rw [hbv]
  have hcz : c.coordinates (l.coordinates z) = (x, -ψ y + ψ (T.proj
      (T.embed (ψ.symm (ψ y)) + fderiv ℝ (fun w => T.embed (ψ.symm w)) (ψ y)
        (g i j x *ᵥ z.2)))) := by
    change (x, (exponentialChart T ψ (hp j) (ψ y, g i j x *ᵥ z.2)).2) = _
    rw [hcv]
  refine (p.transition_form i j (b.coordinates z) h₁.2).trans ?_
  rw [hcz, hbz]
  refine Prod.ext rfl ?_
  change -ψ y + ψ (φ.symm (φ y + (-φ y + φ (T.proj
      (T.embed (φ.symm (φ y)) + fderiv ℝ (fun w => T.embed (φ.symm w)) (φ y) z.2))))) = _
  rw [add_neg_cancel_left, φ.left_inv hbm]
  have hchain : fderiv ℝ (fun w => T.embed (ψ.symm w)) (ψ y) (g i j x *ᵥ z.2) =
      fderiv ℝ (fun w => T.embed (φ.symm w)) (φ y) z.2 := by
    have hτ : ContDiffAt ℝ ∞ (fun w => ψ (φ.symm w)) (φ y) := by
      have h := (contMDiffOn_of_mem_maximalAtlas (hp j)).comp
        ((contMDiffOn_symm_of_mem_maximalAtlas (hp i)).mono
          (inter_subset_left (s := φ.target) (t := φ.symm ⁻¹' ψ.source)))
        (fun _ h => h.2)
      refine (contMDiffOn_iff_contDiffOn.mp h).contDiffAt
        ((φ.isOpen_inter_preimage_symm ψ.open_source).mem_nhds ⟨φ.map_source hyφ, ?_⟩)
      change φ.symm (φ y) ∈ ψ.source
      rw [φ.left_inv hyφ]
      exact hyψ
    have hEψ : ContDiffAt ℝ ∞ (fun w => T.embed (ψ.symm w)) (ψ y) :=
      (contMDiffOn_iff_contDiffOn.mp (T.contMDiff_embed.comp_contMDiffOn
        (contMDiffOn_symm_of_mem_maximalAtlas (hp j)))).contDiffAt
        (ψ.open_target.mem_nhds (ψ.map_source hyψ))
    have hval : ψ (φ.symm (φ y)) = ψ y := by rw [φ.left_inv hyφ]
    have hcomp : HasFDerivAt ((fun w => T.embed (ψ.symm w)) ∘ fun w => ψ (φ.symm w))
        ((fderiv ℝ (fun w => T.embed (ψ.symm w)) (ψ y)).comp
          (fderiv ℝ (fun w => ψ (φ.symm w)) (φ y))) (φ y) := by
      refine HasFDerivAt.comp (φ y) ?_ (hτ.differentiableAt (by simp)).hasFDerivAt
      change HasFDerivAt _ _ (ψ (φ.symm (φ y)))
      rw [hval]
      exact (hEψ.differentiableAt (by simp)).hasFDerivAt
    have heq : ((fun w => T.embed (ψ.symm w)) ∘ fun w => ψ (φ.symm w)) =ᶠ[𝓝 (φ y)]
        fun w => T.embed (φ.symm w) := by
      have hn : φ.target ∩ φ.symm ⁻¹' ψ.source ∈ 𝓝 (φ y) :=
        (φ.isOpen_inter_preimage_symm ψ.open_source).mem_nhds ⟨φ.map_source hyφ, by
          change φ.symm (φ y) ∈ ψ.source
          rw [φ.left_inv hyφ]
          exact hyψ⟩
      refine Filter.eventuallyEq_of_mem hn fun w hw => ?_
      change T.embed (ψ.symm (ψ (φ.symm w))) = T.embed (φ.symm w)
      rw [ψ.left_inv hw.2]
    have hd := (hcomp.congr_of_eventuallyEq heq.symm).fderiv
    rw [hd, ContinuousLinearMap.comp_apply]
    exact congrArg _ (ht i j x z.2)
  rw [hchain, φ.left_inv hyφ, ψ.left_inv hyψ]

end Exponential

section Homotopy

attribute [local instance] ClosedOrientedManifold.charts

variable {d N : ℕ} {M : ClosedOrientedManifold.{0} d} (T : TubularEmbedding M.space d N)

variable (C : TangentChartCover M) (hC : ∀ x, IsSmoothChart M (C.charts x))

def smoothSection : (C.small : SSet.{0}) ⟶ smoothChartNerve M.space d where
  app n := TypeCat.ofHom fun s =>
    { simplex := s.val
      charts := (C.chartSimplex (n:=n.unop) s).charts
      smooth := fun _ => hC _
      image_mem := (C.chartSimplex (n:=n.unop) s).image_mem }
  naturality n k f := by
    apply ConcreteCategory.hom_ext
    intro s
    apply SmoothChartSimplex.extensionality
    · rfl
    · exact congrArg TangentChartSimplex.charts (C.chartSimplex_natural f.unop s)

def derivativeGerm {n : SimplexCategory} (q : SmoothChartSimplex M.space d n) :
    GermBarSimplex d n :=
  linearGerm q.derivative q.isLinearBarSimplex_derivative

def derivativeGermNerve : smoothChartNerve M.space d ⟶ germClassifyingSimplicialSet (Fiber d) where
  app n := TypeCat.ofHom fun q => (derivativeGerm (M:=M) (n:=n.unop) q).arrows
  naturality n k f := by
    apply ConcreteCategory.hom_ext
    intro q
    let q' : SmoothChartSimplex M.space d n.unop := q
    have h : GermEquivalent (derivativeGerm (M:=M) (q'.restrict f.unop))
        (GermBarSimplex.restrict f.unop (derivativeGerm (M:=M) q')) := by
      apply (GermBarSimplex.restricts_iff f.unop _ _).mp
      intro i j
      refine Eventually.of_forall fun z => Prod.ext rfl ?_
      change (q'.restrict f.unop).derivative i j z.1 *ᵥ z.2 = _
      rw [q'.linearRestricts_derivative f.unop i j z.1]
      rfl
    exact (GermBarSimplex.arrows_congr h).trans
      (GermBarSimplex.arrows_restrict f.unop (linearGerm_valid _ _))

def vertexGerm {n : SimplexCategory} (p : TangentChartSimplex M n)
    (hp : ∀ i, IsSmoothChart M (p.charts i)) (τ : Fin (n.len+1) → Fin 2) (i : Fin (n.len+1)) :
    FiberGerm (Weight n) (Fiber d) :=
  if τ i = 0 then 1
  else (exponentialRepresentative T (p.charts i) (hp i) p.baseMap (p.image_mem i)).germ

def twistedGerm {n : SimplexCategory} (p : TangentChartSimplex M n)
    (hp : ∀ i, IsSmoothChart M (p.charts i)) (τ : Fin (n.len+1) → Fin 2) : GermBarSimplex d n :=
  fun i j => GermRepresentative.out
    ((vertexGerm T p hp τ j)⁻¹ * (p.germBar i j).germ * vertexGerm T p hp τ i)

theorem twistedGerm_germ {n : SimplexCategory} (p : TangentChartSimplex M n)
    (hp : ∀ i, IsSmoothChart M (p.charts i)) (τ : Fin (n.len+1) → Fin 2) (i j : Fin (n.len+1)) :
    (twistedGerm T p hp τ i j).germ =
      (vertexGerm T p hp τ j)⁻¹ * (p.germBar i j).germ * vertexGerm T p hp τ i :=
  GermRepresentative.germ_out _

theorem twistedGerm_valid {n : SimplexCategory} (p : TangentChartSimplex M n)
    (hp : ∀ i, IsSmoothChart M (p.charts i)) (τ : Fin (n.len+1) → Fin 2) :
    IsGermBarSimplex (twistedGerm T p hp τ) := by
  have h := (isGermBarSimplex_iff _).mp p.germBar_valid
  rw [isGermBarSimplex_iff]
  refine ⟨fun i => ?_, fun i j k => ?_⟩
  · rw [twistedGerm_germ, h.1, mul_one, inv_mul_cancel]
  · simp only [twistedGerm_germ]
    rw [h.2 i j k]
    group

def twistedHomotopyMap : (C.small : SSet.{0}) ⊗ Δ[1] ⟶ germClassifyingSimplicialSet (Fiber d) where
  app n := TypeCat.ofHom fun z =>
    (twistedGerm T (C.chartSimplex (n:=n.unop) z.1) (fun _ => hC _)
      (fun i => SSet.stdSimplex.asOrderHom z.2 i)).arrows
  naturality n k f := by
    apply ConcreteCategory.hom_ext
    intro z
    let p : TangentChartSimplex M n.unop := C.chartSimplex z.1
    let τ : Fin (n.unop.len+1) → Fin 2 := fun i => SSet.stdSimplex.asOrderHom z.2 i
    have e : C.chartSimplex (((C.small : SSet.{0}).map f) z.1) = p.restrict f.unop :=
      C.chartSimplex_natural f.unop z.1
    have h : GermEquivalent
        (twistedGerm T (p.restrict f.unop) (fun _ => hC _) (fun i => τ (f.unop i)))
        (GermBarSimplex.restrict f.unop (twistedGerm T p (fun _ => hC _) τ)) := by
      rw [germEquivalent_iff]
      intro i j
      have hg : ((p.restrict f.unop).germBar i j).germ =
          FiberGerm.changeBase (weightMap f.unop) (p.germBar (f.unop i) (f.unop j)).germ :=
        (germEquivalent_iff _ _).mp (p.restrict_germBar f.unop) i j
      have hv (i : Fin (k.unop.len+1)) :
          vertexGerm T (p.restrict f.unop) (fun _ => hC _) (fun i => τ (f.unop i)) i =
            FiberGerm.changeBase (weightMap f.unop)
              (vertexGerm T p (fun _ => hC _) τ (f.unop i)) := by
        unfold vertexGerm
        split_ifs
        · rw [map_one]
        · rfl
      refine (twistedGerm_germ T _ _ _ i j).trans (Eq.trans ?_ (congrArg
        (FiberGerm.changeBase (weightMap f.unop))
        (twistedGerm_germ T p (fun _ => hC _) τ (f.unop i) (f.unop j))).symm)
      rw [map_mul, map_mul, map_inv, hg, hv, hv]
    have key : (twistedGerm T (C.chartSimplex (((C.small : SSet.{0}).map f) z.1)) (fun _ => hC _)
        (fun i => τ (f.unop i))).arrows =
        (germClassifyingSimplicialSet (Fiber d)).map f
          (twistedGerm T p (fun _ => hC _) τ).arrows := by
      have e' : ∀ (q : TangentChartSimplex M k.unop) (hq : ∀ i, IsSmoothChart M (q.charts i)),
          q = p.restrict f.unop →
          (twistedGerm T q hq (fun i => τ (f.unop i))).arrows =
            (twistedGerm T (p.restrict f.unop) (fun _ => hC _) (fun i => τ (f.unop i))).arrows := by
        rintro q hq rfl
        rfl
      exact (e' _ _ e).trans ((GermBarSimplex.arrows_congr h).trans
        (GermBarSimplex.arrows_restrict f.unop (twistedGerm_valid T p _ τ)))
    exact key

def twistedHomotopy : SSet.Homotopy C.classifying (smoothSection C hC ≫ derivativeGermNerve) where
  h := twistedHomotopyMap T C hC
  h₀ := by
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro s
    let p : TangentChartSimplex M n.unop := C.chartSimplex s
    change (twistedGerm T p (fun _ => hC _) (fun _ => 0)).arrows = p.germBar.arrows
    refine GermBarSimplex.arrows_congr ((germEquivalent_iff _ _).mpr fun i j => ?_)
    have h0 (i : Fin (n.unop.len+1)) : vertexGerm T p (fun _ => hC _) (fun _ => 0) i = 1 := ite_eq_left rfl
    refine (twistedGerm_germ T p _ _ i j).trans ?_
    rw [h0, h0, inv_one, one_mul, mul_one]
  h₁ := by
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro s
    let p : TangentChartSimplex M n.unop := C.chartSimplex s
    let q : SmoothChartSimplex M.space d n.unop := (smoothSection C hC).app n s
    change (twistedGerm T p (fun _ => hC _) (fun _ => 1)).arrows = (derivativeGerm (M:=M) q).arrows
    refine GermBarSimplex.arrows_congr ((germEquivalent_iff _ _).mpr fun i j => ?_)
    refine (twistedGerm_germ T p _ _ i j).trans ?_
    have h1 (i : Fin (n.unop.len+1)) : vertexGerm T p (fun _ => hC _) (fun _ => 1) i =
        (exponentialRepresentative T (p.charts i) (hC _) p.baseMap (p.image_mem i)).germ :=
      ite_eq_right one_ne_zero
    have h := transition_mul_exponential T p (fun _ => hC _) q.derivative
      q.isLinearBarSimplex_derivative (fun a b x v => q.derivative_mulVec a b x v) i j
    rw [h1, h1, mul_assoc, h, inv_mul_cancel_left]
    rfl
  rel := by
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro x
    exact x.1.property.elim

end Homotopy

attribute [local instance] ClosedOrientedManifold.charts in
theorem eq_of_smoothTangentPullback {d N : ℕ} {M : ClosedOrientedManifold.{0} d}
    (T : TubularEmbedding M.space d N) {q : ℕ} (c : StableCochain (q+1)) (hc : IsStableCocycle c)
    (a : rationalCohomology M.space (q+1)) (ha : IsTangentPullback M q c a)
    (a' : rationalCohomology M.space (q+1))
    (ha' : IsSmoothTangentPullback M q (linearToGermCochain c) a') : a = a' := by
  let := M.charts
  let c' := linearToGermCochain c
  have hc' : IsLinearStableCocycle c' := isLinearStableCocycle_linearToGermCochain c hc
  obtain ⟨b, hb, C, hC, correction, hcorr⟩ := ha'
  have hC' : a = C.pullback ((q+1))
      (simplicialFreeCohomologyClass (stableCochainDesc c hc)) := by
    obtain ⟨C₀, h₀⟩ := (tangentPullback_iff (q:=q) hc a).mp ha
    exact h₀.trans (C₀.pullback_independent _ _ _)
  let z := stableCochainDesc c hc
  have hz : simplicialCoboundary z = 0 := stableCochainDesc_closed c hc
  let σ := smoothSection C hC
  have hab : cochainPullback C.small.ι
        (simplicialCochainValues (TopCat.toSSet.obj M.space) ((q+1)) b.1) -
      cochainPullback σ (smoothNerveCochain c') = simplicialCoboundary correction := by
    funext s
    let q : SmoothChartSimplex M.space d ⦋(q+1)⦌ := σ.app _ s
    exact hcorr s q.derivative q.isLinearBarSimplex_derivative
      (fun a b x v => q.derivative_mulVec a b x v)
  have h₂ : (C.homologyIso ((q+1))).toLinearEquiv.dualMap a' =
      simplicialClassPullback σ ((q+1))
        (simplicialFreeCohomologyClass (smoothNerveCochain (V:=M.space) (m:=d) c')) := by
    have h₂ := (C.cocycleClass_pullback ((q+1)) b).symm.trans
      (simplicialClass_eq_of_sub_coboundary correction hab)
    rw [hb] at h₂
    exact h₂.trans (simplicialClassPullback_classes σ _ (smoothNerveCochain_closed hc')).symm
  have hco : cochainPullback (derivativeGermNerve (M:=M) ≫ germClassifying_toStable d) z =
      smoothNerveCochain (V:=M.space) (m:=d) c' := by
    funext s
    let q : SmoothChartSimplex M.space d ⦋(q+1)-1+1⦌ := s
    change z ((germClassifying_toStable d).app _ (derivativeGerm (M:=M) q).arrows) = c' d q.derivative
    refine (stableCochainDesc_stage c hc d _).trans ((stableCochainStage_arrows hc
      (linearGerm_valid _ q.isLinearBarSimplex_derivative)).trans ?_)
    exact (linearToGermCochain_apply c d _ q.isLinearBarSimplex_derivative).symm
  have h₃ : simplicialClassPullback C.stableClassifying ((q+1))
        (simplicialFreeCohomologyClass z) =
      simplicialClassPullback σ ((q+1))
        (simplicialFreeCohomologyClass (smoothNerveCochain (V:=M.space) (m:=d) c')) := by
    rw [← hco, ← simplicialClassPullback_classes _ z hz]
    apply LinearMap.ext
    intro w
    rw [simplicialClassPullback_apply_homology, simplicialClassPullback_apply_homology,
      simplicialClassPullback_apply_homology]
    have hm := freeSimplicialHomologyMap_homotopy (twistedHomotopy T C hC) ((q+1))
    have hsplit {S₁ S₂ S₃ : SSet.{0}} (u : S₁ ⟶ S₂) (v : S₂ ⟶ S₃) :
        homologyMap (freeSimplicialComplexMap (u ≫ v)) ((q+1)) =
          homologyMap (freeSimplicialComplexMap u) ((q+1)) ≫
            homologyMap (freeSimplicialComplexMap v) ((q+1)) := by
      rw [freeSimplicialComplexMap_comp_exact, homologyMap_comp]
    have hfinal : homologyMap (freeSimplicialComplexMap C.stableClassifying) ((q+1)) =
        homologyMap (freeSimplicialComplexMap σ) ((q+1)) ≫
          homologyMap (freeSimplicialComplexMap
            (derivativeGermNerve (M:=M) ≫ germClassifying_toStable d)) ((q+1)) := by
      unfold TangentChartCover.stableClassifying
      rw [hsplit, hm, hsplit, hsplit, Category.assoc]
    exact congrArg _ (ConcreteCategory.congr_hom hfinal w)
  rw [← h₃] at h₂
  rw [hC']
  apply LinearMap.ext
  intro x
  let ee := (C.homologyIso ((q+1))).toLinearEquiv
  obtain ⟨y, rfl⟩ := ee.surjective x
  change (simplicialClassPullback C.stableClassifying ((q+1))
    (simplicialFreeCohomologyClass z)) (ee.symm (ee y)) = a' (ee y)
  rw [ee.symm_apply_apply, ← h₂]
  rfl

theorem isSmoothRationalPontryagin_of_isRationalPontryagin {d : ℕ}
    (M : ClosedOrientedManifold.{0} d) (hM : IsSmoothAtlas M) (i : ℕ)
    (a : rationalCohomology M.space (4*(i+1))) (h : IsRationalPontryagin M i a) :
    IsSmoothRationalPontryagin M i a := by
  obtain ⟨c, hc, hn, ha⟩ := h
  let := M.charts
  have : IsManifold 𝓘(ℝ, Fiber d) ∞ M.space := hM
  have := M.hausdorff
  have := M.compact
  by_cases hne : Nonempty M.space
  swap
  · have : IsEmpty M.space := not_nonempty_iff.mp hne
    obtain ⟨b, hb, -⟩ := isSmoothRationalPontryagin_existsUnique M hM i
    have h0 : Subsingleton (rationalHomology M.space (4*(i+1))) := by
      obtain ⟨C⟩ : Nonempty (TangentChartCover M) := ⟨tangentChartCover M⟩
      have hs : IsEmpty ((C.small : SSet.{0}) _⦋4*(i+1)⦌) :=
        ⟨fun s => isEmptyElim ((M.space.toSSetObjEquiv (op ⦋4*(i+1)⦌) s.val)
          (Convexity.StdSimplex.single 0))⟩
      have hz : Subsingleton ((freeSimplicialComplex (C.small : SSet.{0})).X (4*(i+1))) :=
        inferInstanceAs (Subsingleton ((C.small : SSet.{0}) _⦋4*(i+1)⦌ →₀ ℚ))
      have hzz : IsZero ((freeSimplicialComplex (C.small : SSet.{0})).X (4*(i+1))) :=
        @ModuleCat.isZero_of_subsingleton _ _ _ hz
      have hh : IsZero ((freeSimplicialComplex (C.small : SSet.{0})).homology (4*(i+1))) :=
        ShortComplex.isZero_homology_of_isZero_X₂ _ hzz
      have : Subsingleton ((freeSimplicialComplex (C.small : SSet.{0})).homology (4*(i+1))) :=
        ModuleCat.subsingleton_of_isZero hh
      exact (C.homologyIso (4*(i+1))).toLinearEquiv.symm.injective.subsingleton
    have e : a = b := by
      refine LinearMap.ext fun x => ?_
      rw [Subsingleton.elim x 0, map_zero, map_zero]
    exact e ▸ hb
  obtain ⟨d₁, h₁⟩ := exists_tubularEmbedding_forall M.space (n := d)
  obtain ⟨T⟩ := h₁ d₁ le_rfl
  let c' := linearToGermCochain c
  have hc' : IsLinearStableCocycle c' := isLinearStableCocycle_linearToGermCochain c hc
  refine ⟨c', hc', linearNormalizedPontryagin_linearToGermCochain i c hn, ?_⟩
  obtain ⟨a', ha'⟩ := exists_isSmoothTangentPullback M hM (q:=4*(i+1)-1) (c:=c') hc'
  have e : a = a' := eq_of_smoothTangentPullback T (q:=4*(i+1)-1) c hc a ha a' ha'
  change IsSmoothTangentPullback M (4*(i+1)-1) c' a
  exact Eq.mpr (congrArg (IsSmoothTangentPullback M (4*(i+1)-1) c') e) ha'

end PontryaginDef

theorem isSmoothHirzebruchLClass_of_isHirzebruchLClass {d : ℕ}
    (M : ClosedOrientedManifold.{0} d) (hM : IsSmoothAtlas M) (i : ℕ)
    (L : rationalCohomology M.space (4*i)) (hL : IsHirzebruchLClass M i L) :
    IsSmoothHirzebruchLClass M i L := by
  obtain ⟨p, hp, e⟩ := hL
  exact ⟨p, fun j => isSmoothRationalPontryagin_of_isRationalPontryagin M hM j.val _ (hp j), e⟩

end Novikov
