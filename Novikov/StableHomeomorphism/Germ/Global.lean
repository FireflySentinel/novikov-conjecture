module

public import Novikov.StableHomeomorphism.Annulus

@[expose] public section

noncomputable section

open Set Filter Topology Metric Function Bornology

namespace Novikov

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def sphereInversion (x : E) : E := (‖x‖ ^ 2)⁻¹ • x

theorem norm_sphereInversion (x : E) : ‖sphereInversion x‖ = ‖x‖⁻¹ :=
  norm_inversion x

@[simp]
theorem sphereInversion_zero : sphereInversion (0 : E) = 0 :=
  smul_zero _

theorem sphereInversion_involutive : Involutive (sphereInversion (E := E)) := by
  intro x
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have h : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  change (‖sphereInversion x‖ ^ 2)⁻¹ • sphereInversion x = x
  rw [norm_sphereInversion, sphereInversion, smul_smul]
  have h1 : ((‖x‖⁻¹) ^ 2)⁻¹ * (‖x‖ ^ 2)⁻¹ = 1 := by
    field_simp
  rw [h1, one_smul]

theorem sphereInversion_eq_zero {x : E} : sphereInversion x = 0 ↔ x = 0 :=
  ⟨fun h => sphereInversion_involutive.injective (h.trans sphereInversion_zero.symm),
    fun h => by rw [h, sphereInversion_zero]⟩

theorem sphereInversion_of_norm_eq_one {x : E} (hx : ‖x‖ = 1) : sphereInversion x = x := by
  rw [sphereInversion, hx, one_pow, inv_one, one_smul]

theorem continuousOn_sphereInversion : ContinuousOn (sphereInversion (E := E)) {0}ᶜ :=
  ((continuous_norm.pow 2).continuousOn.inv₀ fun _ hx =>
    pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)).smul continuousOn_id

theorem isOpen_image_sphereInversion {W : Set E} (hW : IsOpen W) (h0 : (0 : E) ∉ W) :
    IsOpen (sphereInversion '' W) := by
  rw [image_eq_preimage_of_inverse sphereInversion_involutive.leftInverse
    sphereInversion_involutive.rightInverse]
  have h : sphereInversion ⁻¹' W = {(0 : E)}ᶜ ∩ sphereInversion ⁻¹' W := by
    refine (inter_eq_right.mpr fun y hy (h : y = 0) => h0 ?_).symm
    rwa [mem_preimage, h, sphereInversion_zero] at hy
  rw [h]
  exact continuousOn_sphereInversion.isOpen_inter_preimage isOpen_compl_singleton hW

theorem isPreconnected_ball_diff_zero (hrank : 1 < Module.rank ℝ E) :
    IsPreconnected (ball (0 : E) 1 \ {0}) := by
  have h1 : ball (0 : E) 1 \ {0} =
      (fun q : E × ℝ => q.2 • q.1) '' (sphere (0 : E) 1 ×ˢ Ioo (0 : ℝ) 1) := by
    ext x
    constructor
    · rintro ⟨hx, h0⟩
      have h : x ≠ 0 := h0
      refine ⟨(‖x‖⁻¹ • x, ‖x‖), ⟨mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm h),
        norm_pos_iff.mpr h, mem_ball_zero_iff.mp hx⟩, ?_⟩
      change ‖x‖ • ‖x‖⁻¹ • x = x
      rw [smul_inv_smul₀ (norm_ne_zero_iff.mpr h)]
    · rintro ⟨⟨y, r⟩, ⟨hy, hr0, hr1⟩, rfl⟩
      have hn : ‖r • y‖ = r := by
        rw [norm_smul, Real.norm_of_nonneg hr0.le, mem_sphere_zero_iff_norm.mp hy, mul_one]
      exact ⟨mem_ball_zero_iff.mpr (hn.trans_lt hr1),
        norm_pos_iff.mp (show 0 < ‖r • y‖ from hn.symm ▸ hr0)⟩
  rw [h1]
  exact ((isPreconnected_sphere hrank 0 1).prod isPreconnected_Ioo).image _
    (continuous_snd.smul continuous_fst).continuousOn

theorem exists_closedBall_move_zero [CompleteSpace E] {p : E} (hp : ‖p‖ < 1) :
    ∃ τ : closedBall (0 : E) 1 → closedBall (0 : E) 1, Continuous τ ∧ Bijective τ ∧
      (∀ y : closedBall (0 : E) 1, (y : E) = 0 → (τ y : E) = p) ∧
      (∀ y : closedBall (0 : E) 1, ‖(y : E)‖ = 1 → (τ y : E) = y) ∧
      ∀ y : closedBall (0 : E) 1, ‖(τ y : E)‖ = 1 → ‖(y : E)‖ = 1 := by
  have hmem : ∀ y : closedBall (0 : E) 1, (y : E) + (1 - ‖(y : E)‖) • p ∈ closedBall (0 : E) 1 := by
    intro y
    have hy : ‖(y : E)‖ ≤ 1 := mem_closedBall_zero_iff.mp y.2
    rw [mem_closedBall_zero_iff]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hy)]
    nlinarith [mul_le_mul_of_nonneg_left hp.le (sub_nonneg.mpr hy)]
  have hsphere : ∀ y : closedBall (0 : E) 1,
      ‖(y : E) + (1 - ‖(y : E)‖) • p‖ = 1 → ‖(y : E)‖ = 1 := by
    intro y h
    have hy : ‖(y : E)‖ ≤ 1 := mem_closedBall_zero_iff.mp y.2
    refine hy.antisymm (not_lt.mp fun hlt => ?_)
    have h1 := norm_add_le (y : E) ((1 - ‖(y : E)‖) • p)
    rw [h, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hy)] at h1
    nlinarith [mul_pos (sub_pos.mpr hlt) (sub_pos.mpr hp)]
  refine ⟨fun y => ⟨_, hmem y⟩, ?_, ⟨fun a b hab => ?_, fun z => ?_⟩, fun y hy => ?_,
    fun y hy => ?_, hsphere⟩
  · exact (continuous_subtype_val.add ((continuous_const.sub
      continuous_subtype_val.norm).smul continuous_const)).subtype_mk _
  · have h : (a : E) + (1 - ‖(a : E)‖) • p = b + (1 - ‖(b : E)‖) • p := congrArg Subtype.val hab
    have h1 : (a : E) - b = (‖(a : E)‖ - ‖(b : E)‖) • p := by
      linear_combination (norm := module) h
    have h2 : ‖(a : E) - b‖ ≤ ‖(a : E) - b‖ * ‖p‖ := by
      conv_lhs => rw [h1, norm_smul]
      exact mul_le_mul_of_nonneg_right (abs_norm_sub_norm_le _ _) (norm_nonneg _)
    have h3 : ‖(a : E) - b‖ = 0 := by
      refine le_antisymm (not_lt.mp fun hc => ?_) (norm_nonneg _)
      nlinarith [mul_pos hc (sub_pos.mpr hp)]
    exact Subtype.ext (sub_eq_zero.mp (norm_eq_zero.mp h3))
  · have hT : ContractingWith ‖p‖₊ fun y : E => (z : E) - (1 - ‖y‖) • p := by
      refine ⟨by exact_mod_cast hp, LipschitzWith.of_dist_le_mul fun a b => ?_⟩
      rw [dist_eq_norm, dist_eq_norm, coe_nnnorm,
        show (z : E) - (1 - ‖a‖) • p - (z - (1 - ‖b‖) • p) = (‖a‖ - ‖b‖) • p by module,
        norm_smul, mul_comm ‖p‖]
      exact mul_le_mul_of_nonneg_right (abs_norm_sub_norm_le _ _) (norm_nonneg _)
    set y : E := hT.fixedPoint with hydef
    have hy : (z : E) - (1 - ‖y‖) • p = y := hT.fixedPoint_isFixedPt
    have hz : y + (1 - ‖y‖) • p = z := (eq_sub_iff_add_eq.mp hy.symm)
    have hy1 : ‖y‖ ≤ 1 := by
      refine not_lt.mp fun hc => ?_
      have h1 : ‖y‖ ≤ ‖(z : E)‖ + (‖y‖ - 1) * ‖p‖ := by
        conv_lhs => rw [← hy]
        refine (norm_sub_le _ _).trans ?_
        rw [norm_smul, Real.norm_of_nonpos (by linarith), neg_sub]
      have h2 : ‖(z : E)‖ ≤ 1 := mem_closedBall_zero_iff.mp z.2
      nlinarith [mul_pos (sub_pos.mpr hc) (sub_pos.mpr hp)]
    exact ⟨⟨y, mem_closedBall_zero_iff.mpr hy1⟩, Subtype.ext hz⟩
  · change (y : E) + (1 - ‖(y : E)‖) • p = p
    rw [hy, norm_zero, sub_zero, one_smul, zero_add]
  · change (y : E) + (1 - ‖(y : E)‖) • p = y
    rw [hy, sub_self, zero_smul, add_zero]

theorem exists_homeomorph_eqOn_closedBall [FiniteDimensional ℝ E] (hrank : 1 < Module.rank ℝ E)
    {g : E → E} (hgc : ContinuousOn g (ball 0 2)) (hgi : InjOn g (ball 0 2))
    (hgo : ∀ V ⊆ ball (0 : E) 2, IsOpen V → IsOpen (g '' V)) (hg0 : g 0 = 0) :
    ∃ G : E ≃ₜ E, EqOn G g (closedBall 0 1) := by
  have h0 : (0 : E) ∈ ball (0 : E) 2 := mem_ball_self two_pos
  have hcb : closedBall (0 : E) 1 ⊆ ball 0 2 := closedBall_subset_ball one_lt_two
  have hb : ball (0 : E) 1 ⊆ ball 0 2 := ball_subset_ball one_le_two
  have hsb : sphere (0 : E) 1 ⊆ ball 0 2 := sphere_subset_closedBall.trans hcb
  have hg_eq : ∀ y ∈ ball (0 : E) 2, g y = 0 → y = 0 := fun y hy h =>
    hgi hy h0 (h.trans hg0.symm)
  set r : openAnnulus E 1 2 → E := fun y => (4 / 5 : ℝ) • (y : E) with hr
  have hro : IsOpenEmbedding r :=
    (Homeomorph.smulOfNeZero (4 / 5 : ℝ) (by norm_num)).isOpenEmbedding.comp
      (isOpen_openAnnulus (E := E) 1 2).isOpenEmbedding_subtypeVal
  set k : Bicollar E → E := fun q => r ⟨(5 / 4 + (q.2 : ℝ) / 8) • (q.1 : E), by
    have h1 := q.2.2.1
    have h2 := q.2.2.2
    have h3 : 0 ≤ 5 / 4 + (q.2 : ℝ) / 8 := by linarith
    change 1 < ‖_‖ ∧ ‖_‖ < 2
    rw [norm_smul, Real.norm_of_nonneg h3, mem_sphere_zero_iff_norm.mp q.1.2, mul_one]
    constructor <;> linarith⟩ with hk
  have hko : IsOpenEmbedding k := hro.comp isOpenEmbedding_bicollarRadial
  have hkn : ∀ q, ‖k q‖ = 1 + (q.2 : ℝ) / 10 := by
    intro q
    have h3 : 0 ≤ 5 / 4 + (q.2 : ℝ) / 8 := by linarith [q.2.2.1]
    change ‖(4 / 5 : ℝ) • (5 / 4 + (q.2 : ℝ) / 8) • (q.1 : E)‖ = _
    rw [norm_smul, norm_smul, Real.norm_of_nonneg h3, mem_sphere_zero_iff_norm.mp q.1.2,
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 4 / 5)]
    ring
  have hk2 : ∀ q, k q ∈ ball (0 : E) 2 := fun q =>
    mem_ball_zero_iff.mpr (by rw [hkn]; linarith [q.2.2.2])
  have hgk0 : ∀ q, g (k q) ≠ 0 := by
    intro q h
    have h1 := hkn q
    rw [hg_eq _ (hk2 q) h, norm_zero] at h1
    linarith [q.2.2.1]
  have hkS : ∀ q : Bicollar E, (q.2 : ℝ) = 0 → k q = q.1 := by
    intro q hq
    change (4 / 5 : ℝ) • (5 / 4 + (q.2 : ℝ) / 8) • (q.1 : E) = q.1
    rw [hq, smul_smul]
    norm_num
  set h : Bicollar E → E := fun q => sphereInversion (g (k q)) with hh
  have hho : IsOpenEmbedding h := by
    refine IsOpenEmbedding.of_continuous_injective_isOpenMap ?_ ?_ ?_
    · exact continuousOn_sphereInversion.comp_continuous
        (hgc.comp_continuous hko.continuous hk2) hgk0
    · exact fun a b hab =>
        hko.injective (hgi (hk2 a) (hk2 b) (sphereInversion_involutive.injective hab))
    · intro V hV
      have h1 : h '' V = sphereInversion '' (g '' (k '' V)) := by
        rw [image_image, image_image]
      rw [h1]
      refine isOpen_image_sphereInversion (hgo _ (image_subset_iff.mpr fun q _ => hk2 q)
        (hko.isOpenMap V hV)) ?_
      rintro ⟨_, ⟨q, _, rfl⟩, hq⟩
      exact hgk0 q hq
  set S : Set E := sphereInversion '' (g '' sphere 0 1) with hS
  have hmid : middleSphere h = S := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨q, hq, rfl⟩
      have h1 : k q = q.1 := hkS q hq
      exact mem_image_of_mem _ (mem_image_of_mem _ (h1 ▸ q.1.2))
    · rintro _ ⟨_, ⟨s, hs, rfl⟩, rfl⟩
      refine ⟨(⟨s, hs⟩, ⟨0, by norm_num⟩), rfl, ?_⟩
      change sphereInversion (g (k _)) = _
      rw [hkS _ rfl]
  obtain ⟨D, hDo, hDb, -, hDS, hDc, hDfr, φ, hφ, hφr, hφS⟩ := exists_ball_of_bicollar hho hrank
  rw [hmid] at hDS hDc hDfr hφr
  have hφs : ∀ y : closedBall (0 : E) 1, ∀ hy : (y : E) ∈ sphere (0 : E) 1,
      φ y = sphereInversion (g y) := by
    intro y hy
    rw [hφS (⟨y, hy⟩, ⟨0, by norm_num⟩) y rfl rfl]
    change sphereInversion (g (k _)) = _
    rw [hkS _ rfl]
  set I : Set E := g '' ball 0 1 with hI
  set O : Set E := (g '' closedBall 0 1)ᶜ with hO
  have hIo : IsOpen I := hgo _ hb isOpen_ball
  have hKc : IsCompact (g '' closedBall (0 : E) 1) :=
    (isCompact_closedBall 0 1).image_of_continuousOn (hgc.mono hcb)
  have h0I : (0 : E) ∈ I := ⟨0, mem_ball_self one_pos, hg0⟩
  have h0O : (0 : E) ∉ O := fun hc => hc ⟨0, mem_closedBall_self zero_le_one, hg0⟩
  have hIO : Disjoint I O :=
    disjoint_compl_right.mono_left (image_mono ball_subset_closedBall)
  have hinv : ∀ (A : Set E) (y : E), y ∈ sphereInversion '' A ↔ sphereInversion y ∈ A := by
    intro A y
    rw [image_eq_preimage_of_inverse sphereInversion_involutive.leftInverse
      sphereInversion_involutive.rightInverse, mem_preimage]
  set O' : Set E := insert 0 (sphereInversion '' O) with hO'
  set I' : Set E := sphereInversion '' (I \ {0}) with hI'
  have hO'o : IsOpen O' := by
    obtain ⟨R, hR0, hR⟩ := hKc.isBounded.exists_pos_norm_le
    have h1 : O' = sphereInversion '' O ∪ ball 0 R⁻¹ := by
      refine Subset.antisymm (insert_subset (Or.inr (mem_ball_self (inv_pos.mpr hR0)))
        subset_union_left) (union_subset (subset_insert _ _) fun y hy => ?_)
      rcases eq_or_ne y 0 with rfl | hy0
      · exact mem_insert _ _
      refine mem_insert_of_mem _ ((hinv _ _).mpr fun hc => ?_)
      have h2 := hR _ hc
      rw [norm_sphereInversion] at h2
      exact (mem_ball_zero_iff.mp hy).not_ge (inv_le_of_inv_le₀ (norm_pos_iff.mpr hy0) h2)
    rw [h1]
    exact (isOpen_image_sphereInversion hKc.isClosed.isOpen_compl h0O).union isOpen_ball
  have hI'o : IsOpen I' :=
    isOpen_image_sphereInversion (hIo.sdiff isClosed_singleton) fun hc => hc.2 rfl
  have hI'c : IsPreconnected I' := by
    have h1 : I \ {0} = g '' (ball 0 1 \ {0}) := by
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨⟨y, hy, rfl⟩, hne⟩
        refine mem_image_of_mem _ ⟨hy, fun hc => hne ?_⟩
        rw [mem_singleton_iff.mp hc, hg0]
        exact rfl
      · rintro _ ⟨y, ⟨hy, hne⟩, rfl⟩
        exact ⟨mem_image_of_mem _ hy, fun hc => hne (hg_eq y (hb hy) hc)⟩
    refine IsPreconnected.image ?_ _ (continuousOn_sphereInversion.mono fun y hy => hy.2)
    rw [h1]
    exact (isPreconnected_ball_diff_zero hrank).image _ (hgc.mono (sdiff_subset.trans hb))
  have hI'u : ¬IsBounded I' := by
    intro hc
    obtain ⟨R, hR0, hR⟩ := hc.exists_pos_norm_le
    obtain ⟨ε, hε, hεI⟩ := Metric.isOpen_iff.mp hIo 0 h0I
    have : Nontrivial E := (rank_pos_iff_nontrivial (R := ℝ)).mp (lt_trans one_pos hrank)
    obtain ⟨z, hz⟩ := (NormedSpace.sphere_nonempty (x := (0 : E))).mpr
      (le_of_lt (lt_min (half_pos hε) (inv_pos.mpr (add_pos hR0 one_pos))))
    rw [mem_sphere_zero_iff_norm] at hz
    have hz0 : 0 < ‖z‖ := hz ▸ lt_min (half_pos hε) (inv_pos.mpr (add_pos hR0 one_pos))
    have hzI : z ∈ I \ {0} := by
      refine ⟨hεI (mem_ball_zero_iff.mpr ?_), norm_pos_iff.mp hz0⟩
      exact hz ▸ (min_le_left _ _).trans_lt (half_lt_self hε)
    have h1 := hR _ (mem_image_of_mem sphereInversion hzI)
    rw [norm_sphereInversion] at h1
    have h2 : ‖z‖ ≤ (R + 1)⁻¹ := hz ▸ min_le_right _ _
    have h3 : R + 1 ≤ ‖z‖⁻¹ := le_inv_of_le_inv₀ hz0 h2
    linarith
  have h0S : (0 : E) ∉ S := by
    intro hc
    rw [hS, hinv, sphereInversion_zero] at hc
    obtain ⟨s, hs, hs0⟩ := hc
    have h1 := mem_sphere_zero_iff_norm.mp hs
    rw [hg_eq s (hsb hs) hs0, norm_zero] at h1
    exact zero_ne_one h1
  have hSc : Sᶜ = O' ∪ I' := by
    have hsplit : ∀ z : E, z ∉ g '' sphere 0 1 ↔ z ∈ O ∨ z ∈ I := by
      intro z
      have h1 : g '' closedBall (0 : E) 1 = I ∪ g '' sphere 0 1 := by
        rw [hI, ← image_union, ball_union_sphere]
      have h2 : Disjoint I (g '' sphere (0 : E) 1) := by
        refine disjoint_left.mpr ?_
        rintro _ ⟨a, ha, rfl⟩ ⟨b, hb', hab⟩
        rw [hgi (hsb hb') (hb ha) hab, mem_sphere] at hb'
        exact (mem_ball.mp ha).ne hb'
      rw [hO, h1, mem_compl_iff, mem_union]
      have h3 : z ∈ I → z ∉ g '' sphere 0 1 := fun hz => disjoint_left.mp h2 hz
      tauto
    ext y
    rw [mem_compl_iff, hS, hinv, hsplit, mem_union, hO', hI', mem_insert_iff, hinv, hinv,
      Set.mem_sdiff, mem_singleton_iff, sphereInversion_eq_zero]
    refine ⟨?_, ?_⟩
    · rintro (h1 | h1)
      · exact Or.inl (Or.inr h1)
      rcases eq_or_ne y 0 with rfl | hy
      · exact Or.inl (Or.inl rfl)
      · exact Or.inr ⟨h1, hy⟩
    · rintro ((rfl | h1) | h1)
      · rw [sphereInversion_zero]
        exact Or.inr h0I
      · exact Or.inl h1
      · exact Or.inr h1.1
  have hO'I' : Disjoint O' I' := by
    refine disjoint_left.mpr fun y hy hy' => ?_
    rw [hI', hinv] at hy'
    rcases hy with rfl | hy
    · exact hy'.2 sphereInversion_zero
    · exact disjoint_left.mp hIO hy'.1 ((hinv _ _).mp hy)
  have hDO : D = O' := by
    set F : Set E := (D ∪ S)ᶜ with hF
    have hFo : IsOpen F := by
      rw [hF, ← hDfr, ← closure_eq_self_union_frontier]
      exact isClosed_closure.isOpen_compl
    have hDF : Disjoint D F :=
      disjoint_compl_right.mono_left subset_union_left
    have hcov : D ∪ F = Sᶜ := by
      ext y
      have h1 : y ∈ D → y ∉ S := fun hy => hDS hy
      simp only [hF, mem_union, mem_compl_iff]
      tauto
    have hI'F : I' ⊆ F := by
      have h1 : I' ⊆ D ∪ F := hcov ▸ hSc ▸ subset_union_right
      rcases hI'c.subset_or_subset hDo hFo hDF h1 with h2 | h2
      · exact absurd (hDb.subset h2) hI'u
      · exact h2
    have hFI' : F ⊆ I' := by
      have h1 : F ⊆ O' ∪ I' := hSc ▸ hcov ▸ subset_union_right
      rcases hDc.isPreconnected.subset_or_subset hO'o hI'o hO'I' h1 with h2 | h2
      · obtain ⟨y, hy⟩ : I'.Nonempty := nonempty_of_not_isBounded hI'u
        exact absurd hy (disjoint_left.mp hO'I' (h2 (hI'F hy)))
      · exact h2
    have hFI : F = I' := hFI'.antisymm hI'F
    have h1 : D ∪ I' = O' ∪ I' := by rw [← hFI, hcov, hSc, hFI]
    refine Subset.antisymm (fun y hy => ?_) fun y hy => ?_
    · exact (h1 ▸ Or.inl hy : y ∈ O' ∪ I').resolve_right
        (disjoint_left.mp (hFI ▸ hDF) hy)
    · exact (h1.symm ▸ Or.inl hy : y ∈ D ∪ I').resolve_right (disjoint_left.mp hO'I' hy)
  rw [hDO] at hφr
  have hφS' : ∀ y : closedBall (0 : E) 1, φ y ∈ S ↔ ‖(y : E)‖ = 1 := by
    intro y
    refine ⟨fun hy => ?_, fun hy => ?_⟩
    · obtain ⟨_, ⟨s, hs, rfl⟩, he⟩ := hy
      have h1 := hφs ⟨s, sphere_subset_closedBall hs⟩ hs
      have h2 : (⟨s, sphere_subset_closedBall hs⟩ : closedBall (0 : E) 1) = y :=
        hφ.injective (h1.trans he)
      exact h2 ▸ mem_sphere_zero_iff_norm.mp hs
    · have hy' : (y : E) ∈ sphere (0 : E) 1 := mem_sphere_zero_iff_norm.mpr hy
      rw [hφs y hy']
      exact mem_image_of_mem _ (mem_image_of_mem _ hy')
  obtain ⟨p, hp⟩ : (0 : E) ∈ range φ := hφr.symm ▸ Or.inl (mem_insert _ _)
  have hp1 : ‖(p : E)‖ < 1 :=
    (mem_closedBall_zero_iff.mp p.2).lt_of_ne fun hc => h0S (hp ▸ (hφS' p).mpr hc)
  obtain ⟨τ, hτc, hτb, hτ0, hτs, hτs'⟩ := exists_closedBall_move_zero hp1
  set ψ : closedBall (0 : E) 1 → E := φ ∘ τ with hψ
  have hψc : Continuous ψ := hφ.continuous.comp hτc
  have hψi : Injective ψ := hφ.injective.comp hτb.injective
  have hψr : range ψ = O' ∪ S := by
    rw [hψ, hτb.surjective.range_comp, hφr]
  have hψ0 : ∀ y : closedBall (0 : E) 1, (y : E) = 0 → ψ y = 0 := by
    intro y hy
    change φ (τ y) = 0
    rw [show τ y = p from Subtype.ext (hτ0 y hy), hp]
  have hψ0' : ∀ y : closedBall (0 : E) 1, ψ y = 0 → (y : E) = 0 := fun y hy =>
    congrArg Subtype.val (hψi (a₂ := ⟨0, mem_closedBall_self zero_le_one⟩)
      (hy.trans (hψ0 _ rfl).symm))
  have hψs : ∀ y : closedBall (0 : E) 1, ‖(y : E)‖ = 1 → ψ y = sphereInversion (g y) := by
    intro y hy
    change φ (τ y) = _
    rw [show τ y = y from Subtype.ext (hτs y hy), hφs y (mem_sphere_zero_iff_norm.mpr hy)]
  have hψO : ∀ y : closedBall (0 : E) 1, ‖(y : E)‖ < 1 → ψ y ∈ O' := by
    intro y hy
    have h1 : ψ y ∈ O' ∪ S := hψr ▸ mem_range_self y
    exact h1.resolve_right fun hc => hy.ne (hτs' y ((hφS' _).mp hc))
  have hinvmem : ∀ z : E, 1 ≤ ‖z‖ → sphereInversion z ∈ closedBall (0 : E) 1 := fun z hz => by
    rw [mem_closedBall_zero_iff, norm_sphereInversion]
    exact inv_le_one_of_one_le₀ hz
  set ι : E → closedBall (0 : E) 1 := fun z =>
    if hz : 1 ≤ ‖z‖ then ⟨sphereInversion z, hinvmem z hz⟩
    else ⟨0, mem_closedBall_self zero_le_one⟩ with hι
  have hιv : ∀ z, 1 ≤ ‖z‖ → (ι z : E) = sphereInversion z := fun z hz => by
    simp only [hι, dite_eq_left hz]
  set G : E → E := fun z => if ‖z‖ ≤ 1 then g z else sphereInversion (ψ (ι z)) with hG
  have hGin : ∀ z, ‖z‖ ≤ 1 → G z = g z := fun z hz => ite_eq_left hz
  have hGout : ∀ z, 1 ≤ ‖z‖ → G z = sphereInversion (ψ (ι z)) := by
    intro z hz
    rcases hz.eq_or_lt with h1 | h1
    · have h2 : (ι z : E) = z := by rw [hιv z hz, sphereInversion_of_norm_eq_one h1.symm]
      rw [hGin z h1.ge, hψs (ι z) (h2.symm ▸ h1.symm), h2,
        sphereInversion_involutive]
    · exact ite_eq_right h1.not_ge
  have hιne : ∀ z : E, 1 ≤ ‖z‖ → (ι z : E) ≠ 0 := by
    intro z hz hc
    rw [hιv z hz, sphereInversion_eq_zero] at hc
    rw [hc, norm_zero] at hz
    exact zero_lt_one.not_ge hz
  have hGc : Continuous G := by
    have h1 : ContinuousOn G {z | ‖z‖ ≤ 1} := by
      refine (hgc.mono fun z hz => hcb (mem_closedBall_zero_iff.mpr hz)).congr fun z hz => hGin z hz
    have h2 : ContinuousOn G {z | 1 ≤ ‖z‖} := by
      refine ContinuousOn.congr (f := fun z => sphereInversion (ψ (ι z))) ?_ fun z hz => hGout z hz
      have h3 : ContinuousOn ι {z | 1 ≤ ‖z‖} := by
        refine IsInducing.subtypeVal.continuousOn_iff.mpr ?_
        refine (continuousOn_sphereInversion.mono fun z (hz : 1 ≤ ‖z‖) (hc : z = 0) => ?_).congr
          fun z hz => hιv z hz
        rw [hc, norm_zero] at hz
        exact zero_lt_one.not_ge hz
      exact continuousOn_sphereInversion.comp (hψc.comp_continuousOn h3) fun z hz hc =>
        hιne z hz (hψ0' _ hc)
    have h3 := h1.union_of_isClosed h2 (isClosed_le continuous_norm continuous_const)
      (isClosed_le continuous_const continuous_norm)
    rw [← continuousOn_univ]
    exact h3.mono fun z _ => le_total ‖z‖ 1
  have houtO : ∀ z, 1 < ‖z‖ → G z ∈ O := by
    intro z hz
    have h1 : ‖(ι z : E)‖ < 1 := by
      rw [hιv z hz.le, norm_sphereInversion]
      exact inv_lt_one_of_one_lt₀ hz
    rcases hψO _ h1 with h2 | h2
    · exact absurd (hψ0' _ h2) (hιne z hz.le)
    · rw [hGout z hz.le]
      exact (hinv _ _).mp h2
  have hinK : ∀ z : E, ‖z‖ ≤ 1 → G z ∈ g '' closedBall 0 1 := fun z hz =>
    hGin z hz ▸ mem_image_of_mem _ (mem_closedBall_zero_iff.mpr hz)
  have hGi : Injective G := by
    intro a b hab
    rcases le_or_gt ‖a‖ 1 with ha | ha <;> rcases le_or_gt ‖b‖ 1 with hb' | hb'
    · rw [hGin a ha, hGin b hb'] at hab
      exact hgi (hcb (mem_closedBall_zero_iff.mpr ha)) (hcb (mem_closedBall_zero_iff.mpr hb')) hab
    · exact absurd (hab ▸ hinK a ha) (houtO b hb')
    · exact absurd (hab.symm ▸ hinK b hb') (houtO a ha)
    · rw [hGout a ha.le, hGout b hb'.le] at hab
      have h1 : (ι a : E) = ι b :=
        congrArg Subtype.val (hψi (sphereInversion_involutive.injective hab))
      rw [hιv a ha.le, hιv b hb'.le] at h1
      exact sphereInversion_involutive.injective h1
  have hGs : Surjective G := by
    intro w
    by_cases hw : w ∈ g '' closedBall 0 1
    · obtain ⟨z, hz, rfl⟩ := hw
      exact ⟨z, hGin z (mem_closedBall_zero_iff.mp hz)⟩
    have hw0 : w ≠ 0 := fun hc => h0O (hc ▸ hw)
    have h1 : sphereInversion w ∈ O' := mem_insert_of_mem _ (mem_image_of_mem _ hw)
    obtain ⟨y, hy⟩ : sphereInversion w ∈ range ψ := hψr.symm ▸ Or.inl h1
    have hy0 : (y : E) ≠ 0 := fun hc =>
      hw0 (sphereInversion_eq_zero.mp (hy.symm.trans (hψ0 y hc)))
    have hy1 : ‖(y : E)‖ < 1 := by
      refine (mem_closedBall_zero_iff.mp y.2).lt_of_ne fun hc => ?_
      have h2 : ψ y ∈ S := by
        change φ (τ y) ∈ S
        rw [show τ y = y from Subtype.ext (hτs y hc)]
        exact (hφS' y).mpr hc
      exact (hSc.symm ▸ Or.inl (hy ▸ h1) : ψ y ∈ Sᶜ) h2
    have hz : 1 < ‖sphereInversion (y : E)‖ := by
      rw [norm_sphereInversion]
      exact (one_lt_inv₀ (norm_pos_iff.mpr hy0)).mpr hy1
    refine ⟨sphereInversion y, ?_⟩
    have h2 : ι (sphereInversion (y : E)) = y :=
      Subtype.ext (by rw [hιv _ hz.le, sphereInversion_involutive])
    rw [hGout _ hz.le, h2, hy, sphereInversion_involutive]
  have hGp : IsProperMap G := by
    refine isProperMap_iff_isCompact_preimage.mpr ⟨hGc, fun C hC => ?_⟩
    obtain ⟨R, hR0, hR⟩ := hC.isBounded.exists_pos_norm_le
    have hψ00 : ψ ⟨0, mem_closedBall_self zero_le_one⟩ = 0 := hψ0 _ rfl
    obtain ⟨δ, hδ, hδψ⟩ := Metric.continuous_iff.mp hψc ⟨0, mem_closedBall_self zero_le_one⟩
      R⁻¹ (inv_pos.mpr hR0)
    refine (isCompact_closedBall (0 : E) (max 1 δ⁻¹)).of_isClosed_subset
      (hC.isClosed.preimage hGc) fun z hz => mem_closedBall_zero_iff.mpr ?_
    rcases le_or_gt ‖z‖ 1 with h1 | h1
    · exact h1.trans (le_max_left _ _)
    refine le_trans ?_ (le_max_right _ _)
    have h2 := hR _ hz
    rw [hGout z h1.le, norm_sphereInversion] at h2
    have h3 : (ψ (ι z)) ≠ 0 := fun hc => hιne z h1.le (hψ0' _ hc)
    have h4 : R⁻¹ ≤ ‖ψ (ι z)‖ := inv_le_of_inv_le₀ (norm_pos_iff.mpr h3) h2
    have h5 : δ ≤ ‖z‖⁻¹ := by
      refine not_lt.mp fun hc => h4.not_gt ?_
      have h6 := hδψ (ι z) (by
        rw [Subtype.dist_eq, dist_zero_right, hιv z h1.le, norm_sphereInversion]
        exact hc)
      rwa [hψ00, dist_zero_right] at h6
    exact le_inv_of_le_inv₀ hδ h5
  exact ⟨(Equiv.ofBijective G ⟨hGi, hGs⟩).toHomeomorphOfContinuousClosed hGc hGp.isClosedMap,
    fun z hz => hGin z (mem_closedBall_zero_iff.mp hz)⟩

theorem exists_homeomorph_eventuallyEq [FiniteDimensional ℝ E] (hrank : 1 < Module.rank ℝ E)
    {U : Set E} (hU : IsOpen U) {f : U → E} (hf : IsOpenEmbedding f) (x : U) :
    ∃ F : E ≃ₜ E, ∀ᶠ y : U in 𝓝 x, F y = f y := by
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.mp hU x x.2
  set A : E ≃ₜ E := (Homeomorph.smulOfNeZero (ε / 2) (half_pos hε).ne').trans
    (Homeomorph.addLeft (x : E)) with hA
  have hAv : ∀ y, A y = x + (ε / 2) • y := fun _ => rfl
  have hA0 : A 0 = x := by rw [hAv, smul_zero, add_zero]
  have hAU : ∀ y ∈ ball (0 : E) 2, A y ∈ U := by
    intro y hy
    refine hεU ?_
    rw [mem_ball, dist_eq_norm, hAv, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (half_pos hε).le]
    calc ε / 2 * ‖y‖ < ε / 2 * 2 :=
          mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hy) (half_pos hε)
      _ = ε := by ring
  classical
  set g : E → E := fun y => if h : A y ∈ U then f ⟨A y, h⟩ - f x else 0 with hg
  have hgv : ∀ y (h : A y ∈ U), g y = f ⟨A y, h⟩ - f x := fun y h => dite_eq_left h
  have hgc : ContinuousOn g (ball 0 2) := by
    refine continuousOn_iff_continuous_domRestrict.mpr ?_
    have h1 : (ball (0 : E) 2).domRestrict g =
        fun y : ball (0 : E) 2 => f ⟨A y, hAU y y.2⟩ - f x :=
      funext fun y => hgv _ (hAU y y.2)
    rw [h1]
    exact (hf.continuous.comp ((A.continuous.comp continuous_subtype_val).subtype_mk _)).sub
      continuous_const
  have hgi : InjOn g (ball 0 2) := by
    intro a ha b hb hab
    rw [hgv a (hAU a ha), hgv b (hAU b hb), sub_left_inj] at hab
    exact A.injective (congrArg Subtype.val (hf.injective hab))
  have hgo : ∀ V ⊆ ball (0 : E) 2, IsOpen V → IsOpen (g '' V) := by
    intro V hV hVo
    have h1 : g '' V = (Homeomorph.addRight (-f x)) '' (f '' (Subtype.val ⁻¹' (A '' V))) := by
      rw [image_image]
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨y, hy, rfl⟩
        refine ⟨⟨A y, hAU y (hV hy)⟩, mem_image_of_mem _ hy, ?_⟩
        rw [hgv y (hAU y (hV hy)), sub_eq_add_neg]
        rfl
      · rintro _ ⟨u, ⟨y, hy, hyu⟩, rfl⟩
        refine ⟨y, hy, ?_⟩
        rw [hgv y (hAU y (hV hy)), sub_eq_add_neg,
          show (⟨A y, hAU y (hV hy)⟩ : U) = u from Subtype.ext hyu]
        rfl
    rw [h1]
    exact (Homeomorph.addRight (-f x)).isOpenMap _
      (hf.isOpenMap _ ((A.isOpenMap V hVo).preimage continuous_subtype_val))
  have hg0 : g 0 = 0 := by
    have h1 : A 0 ∈ U := hA0.symm ▸ x.2
    rw [hgv 0 h1, show (⟨A 0, h1⟩ : U) = x from Subtype.ext hA0, sub_self]
  obtain ⟨G, hG⟩ := exists_homeomorph_eqOn_closedBall hrank hgc hgi hgo hg0
  refine ⟨(A.symm.trans G).trans (Homeomorph.addRight (f x)), ?_⟩
  have h1 : ∀ᶠ y : U in 𝓝 x, A.symm y ∈ ball (0 : E) 1 := by
    refine (A.symm.continuous.comp continuous_subtype_val).continuousAt.preimage_mem_nhds
      (isOpen_ball.mem_nhds ?_)
    change A.symm x ∈ ball (0 : E) 1
    rw [← hA0, A.symm_apply_apply]
    exact mem_ball_self one_pos
  filter_upwards [h1] with y hy
  have h2 : A (A.symm y) ∈ U := by rw [A.apply_symm_apply]; exact y.2
  change G (A.symm y) + f x = f y
  rw [hG (ball_subset_closedBall hy), hgv _ h2,
    show (⟨A (A.symm y), h2⟩ : U) = y from Subtype.ext (A.apply_symm_apply _), sub_add_cancel]

end Novikov
