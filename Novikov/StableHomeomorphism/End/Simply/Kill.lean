module

public import Novikov.StableHomeomorphism.End.Simply.Moves

@[expose] public section

noncomputable section

open Set Function Topology Metric
open Novikov.SmoothCobordism Novikov.SmoothCobordism.LevelGroup
open scoped Manifold ContDiff unitInterval

namespace Novikov.EndCollar

universe u

theorem homotopic_conj_of_square {X : Type*} [TopologicalSpace X] (F : C(I × I, X))
    (h : ∀ s, F (s, 0) = F (s, 1)) {a : Path (F (0, 0)) (F (0, 0))}
    {τ : Path (F (0, 0)) (F (1, 0))} {b : Path (F (1, 0)) (F (1, 0))}
    (ha : ∀ t, a t = F (0, t)) (hτ : ∀ s, τ s = F (s, 0)) (hb : ∀ t, b t = F (1, t)) :
    a.Homotopic (τ.trans (b.trans τ.symm)) := by
  have : ContractibleSpace I :=
    (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, left_mem_Icc.mpr zero_le_one⟩
  have : SimplyConnectedSpace (I × I) := simplyConnectedSpace_prod
  let bottom : Path ((0, 0) : I × I) (0, 1) :=
    ⟨⟨fun t => (0, t), by fun_prop⟩, rfl, rfl⟩
  let left : Path ((0, 0) : I × I) (1, 0) :=
    ⟨⟨fun s => (s, 0), by fun_prop⟩, rfl, rfl⟩
  let top : Path ((1, 0) : I × I) (1, 1) :=
    ⟨⟨fun t => (1, t), by fun_prop⟩, rfl, rfl⟩
  let right : Path ((0, 1) : I × I) (1, 1) :=
    ⟨⟨fun s => (s, 1), by fun_prop⟩, rfl, rfl⟩
  obtain ⟨H⟩ := SimplyConnectedSpace.paths_homotopic bottom (left.trans (top.trans right.symm))
  refine ⟨{ toFun := fun z => F (H z)
            continuous_toFun := F.continuous.comp H.continuous
            map_zero_left := fun t => ?_
            map_one_left := fun t => ?_
            prop' := fun s t ht => ?_ }⟩
  · exact (congrArg F (H.apply_zero t)).trans (ha t).symm
  · refine (congrArg F (H.apply_one t)).trans ?_
    change F ((left.trans (top.trans right.symm)) t) = (τ.trans (b.trans τ.symm)) t
    simp only [Path.trans_apply, Path.symm_apply]
    split_ifs
    · exact (hτ _).symm
    · exact (hb _).symm
    · exact ((h _).symm.trans (hτ _).symm)
  · exact (congrArg F (H.eq_fst s ht)).trans (ha t).symm

theorem isPathConnected_of_frontier {X : Type*} [TopologicalSpace X] {D K V : Set X}
    (hD : IsClosed D) (hKc : IsClosed K) (hfr : frontier D ⊆ K) (hKD : K ⊆ D) (hKV : K ⊆ V)
    (hK : IsPathConnected K) (hV : IsPathConnected V) : IsPathConnected (D ∩ V) := by
  obtain ⟨x, hxK, hx⟩ := hK
  refine ⟨x, ⟨hKD hxK, hKV hxK⟩, fun {y} hy => ?_⟩
  have hj := hV.joinedIn y hy.2 x (hKV hxK)
  set γ := hj.somePath with hγ
  set T : Set I := γ ⁻¹' K with hT
  have hTc : IsCompact T := (hKc.preimage γ.continuous).isCompact
  have hTne : T.Nonempty := ⟨1, by
    change γ 1 ∈ K
    rwa [γ.target]⟩
  obtain ⟨t₀, ht₀, hmin⟩ := hTc.exists_isLeast hTne
  have hbefore : ∀ t ≤ t₀, γ t ∈ D := by
    intro t ht
    rcases ht.lt_or_eq with ht | rfl
    swap
    · exact hKD ht₀
    have hsub : Ico 0 t₀ ⊆ γ ⁻¹' interior D ∪ γ ⁻¹' Dᶜ := fun s hs => by
      by_cases h : γ s ∈ D
      · by_cases hi : γ s ∈ interior D
        · exact Or.inl hi
        exact absurd (hmin (hfr ⟨subset_closure h, hi⟩)) (not_le.2 hs.2)
      · exact Or.inr h
    have h00 : (0 : I) ∈ Ico 0 t₀ := ⟨le_rfl, lt_of_le_of_lt unitInterval.nonneg' ht⟩
    have h0 : (0 : I) ∈ γ ⁻¹' interior D := by
      refine (hsub h00).resolve_right fun h => h ?_
      rw [γ.source]
      exact hy.1
    have h1 : Ico 0 t₀ ⊆ γ ⁻¹' interior D :=
      isPreconnected_Ico.subset_left_of_subset_union (isOpen_interior.preimage γ.continuous)
        (hD.isOpen_compl.preimage γ.continuous)
        (Disjoint.preimage _ (disjoint_compl_right.mono_left interior_subset)) hsub
        ⟨0, h00, h0⟩
    exact interior_subset (s := D) (h1 ⟨unitInterval.nonneg', ht⟩)
  have h1 : JoinedIn (D ∩ V) y (γ t₀) := by
    set ρ : Path y (γ t₀) := (γ.subpath 0 t₀).cast γ.source.symm rfl with hρ
    refine ⟨ρ, fun s => ?_⟩
    have hs : ρ s ∈ γ '' Icc 0 t₀ := by
      have : ρ s ∈ range (γ.subpath 0 t₀) := ⟨s, rfl⟩
      rwa [Path.range_subpath_of_le γ 0 t₀ unitInterval.nonneg'] at this
    obtain ⟨t, ht, e⟩ := hs
    rw [← e]
    exact ⟨hbefore t ht.2, hj.somePath_mem t⟩
  have h2 : JoinedIn (D ∩ V) x (γ t₀) := (hx ht₀).mono (subset_inter hKD hKV)
  exact h2.trans h1.symm

theorem isThinAt_core {k l : ℕ} {X : Type*} [TopologicalSpace X] {φ : HandleSpace k l → X}
    (hφ : IsOpenEmbedding φ) {A : Set X} (hA : φ ⁻¹' A = closedBall 0 1 ×ˢ univ) (hl : 3 ≤ l) :
    ∀ z ∈ (Subtype.val ⁻¹' handleCore φ : Set A),
      IsThinAt (Subtype.val ⁻¹' handleCore φ : Set A) z := by
  intro z hz N hN
  obtain ⟨⟨x₀, y₀⟩, ⟨hx₀, hy₀ : y₀ = 0⟩, hz0⟩ := hz
  subst hy₀
  have hmem (p : HandleSpace k l) : φ p ∈ A ↔ p.1 ∈ closedBall 0 1 := by
    have h := Set.ext_iff.1 hA p
    exact h.trans (and_iff_left (mem_univ _))
  obtain ⟨M, hM, hMN⟩ := mem_nhds_subtype A z N |>.1 hN
  have hM' : φ ⁻¹' M ∈ 𝓝 ((x₀, 0) : HandleSpace k l) :=
    hφ.continuous.continuousAt.preimage_mem_nhds (hz0 ▸ hM)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hM'
  set C : Set (EuclideanSpace ℝ (Fin k)) := closedBall 0 1 ∩ ball x₀ r with hC
  have hCc : Convex ℝ C := (convex_closedBall _ _).inter (convex_ball _ _)
  have : ContractibleSpace C := hCc.contractibleSpace ⟨x₀, hx₀, mem_ball_self hr⟩
  set e := OpenPartialHomeomorph.univBall (0 : EuclideanSpace ℝ (Fin l)) r with he
  have hs : e.source = univ := OpenPartialHomeomorph.univBall_source _ _
  have ht : e.target = ball 0 r := OpenPartialHomeomorph.univBall_target _ hr
  have he0 : e 0 = 0 := OpenPartialHomeomorph.univBall_apply_zero _ _
  have heo : IsOpenEmbedding e := e.isOpenEmbedding hs
  have heb (y) : e y ∈ ball (0 : EuclideanSpace ℝ (Fin l)) r :=
    ht ▸ e.map_source (hs ▸ mem_univ y)
  set g : C × EuclideanSpace ℝ (Fin l) → A :=
    fun q => ⟨φ (q.1.1, e q.2), (hmem _).2 q.1.2.1⟩ with hg
  have hge : IsEmbedding g := by
    refine IsEmbedding.of_comp ?_ continuous_subtype_val ?_
    · exact (hφ.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk
        (heo.continuous.comp continuous_snd))).subtype_mk _
    · exact hφ.isEmbedding.comp (IsEmbedding.subtypeVal.prodMap heo.isEmbedding)
  have hrange : range g = Subtype.val ⁻¹' (φ '' (ball x₀ r ×ˢ ball 0 r)) := by
    ext a
    constructor
    · rintro ⟨q, rfl⟩
      exact ⟨(q.1.1, e q.2), ⟨q.1.2.2, heb _⟩, rfl⟩
    · rintro ⟨⟨x, y⟩, ⟨hx, hy⟩, ha⟩
      have hx1 : x ∈ closedBall 0 1 := (hmem (x, y)).1 (ha ▸ a.2)
      have hy' : y ∈ e.target := ht.symm ▸ hy
      refine ⟨(⟨x, hx1, hx⟩, e.symm y), Subtype.ext ?_⟩
      change φ (x, e (e.symm y)) = a.1
      rw [e.right_inv hy', ha]
  have hgS : range g \ (Subtype.val ⁻¹' handleCore φ : Set A) =
      g '' (univ ×ˢ ({0}ᶜ : Set (EuclideanSpace ℝ (Fin l)))) := by
    have key (q : C × EuclideanSpace ℝ (Fin l)) :
        g q ∈ (Subtype.val ⁻¹' handleCore φ : Set A) ↔ q.2 = 0 := by
      change φ (q.1.1, e q.2) ∈ φ '' (closedBall 0 1 ×ˢ {0}) ↔ q.2 = 0
      rw [hφ.injective.mem_set_image, mem_prod, mem_singleton_iff]
      refine ⟨fun h => heo.injective (h.2.trans he0.symm), fun h => ⟨q.1.2.1, h ▸ he0⟩⟩
    ext a
    constructor
    · rintro ⟨⟨q, rfl⟩, hq⟩
      exact ⟨q, ⟨trivial, fun h => hq ((key q).2 h)⟩, rfl⟩
    · rintro ⟨q, ⟨-, hq⟩, rfl⟩
      exact ⟨mem_range_self q, fun h => hq ((key q).1 h)⟩
  refine ⟨range g, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hrange]
    exact (hφ.isOpenMap _ (isOpen_ball.prod isOpen_ball)).preimage continuous_subtype_val
  · rw [hrange]
    exact ⟨(x₀, 0), ⟨mem_ball_self hr, mem_ball_self hr⟩, hz0⟩
  · rw [hrange]
    rintro a ⟨p, hp, ha⟩
    refine hMN (show a.1 ∈ M from ha ▸ hball ?_)
    rw [← ball_prod_same]
    exact hp
  · have : SimplyConnectedSpace (C × EuclideanSpace ℝ (Fin l)) := simplyConnectedSpace_prod
    exact hge.toHomeomorph.toHomotopyEquiv.symm.simplyConnectedSpace
  · rw [hgS]
    refine hge.isSimplyConnected_image.2 ?_
    have : PathConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin l)) 1) := by
      refine isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_sphere ?_ 0 zero_le_one)
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
      exact_mod_cast (by omega : 1 < l)
    have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin l)) 1) :=
      Novikov.SmoothCobordism.Slide.simplyConnectedSpace_sphere
        (by rw [finrank_euclideanSpace_fin]; omega)
    have : ContractibleSpace (Ioi (0 : ℝ)) :=
      (convex_Ioi (0 : ℝ)).contractibleSpace ⟨1, mem_Ioi.2 one_pos⟩
    have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin l)) 1 × Ioi (0 : ℝ)) :=
      simplyConnectedSpace_prod
    have : SimplyConnectedSpace ({0}ᶜ : Set (EuclideanSpace ℝ (Fin l))) :=
      (homeomorphUnitSphereProd (EuclideanSpace ℝ (Fin l))).toHomotopyEquiv.simplyConnectedSpace
    have : SimplyConnectedSpace (C × ({0}ᶜ : Set (EuclideanSpace ℝ (Fin l)))) :=
      simplyConnectedSpace_prod
    have e' : ((univ ×ˢ {0}ᶜ : Set (C × EuclideanSpace ℝ (Fin l)))) ≃ₜ
        C × ({0}ᶜ : Set (EuclideanSpace ℝ (Fin l))) :=
      (Homeomorph.Set.prod univ {0}ᶜ).trans ((Homeomorph.Set.univ C).prodCongr (.refl _))
    exact e'.toHomotopyEquiv.simplyConnectedSpace

def slide {k l : ℕ} (s : ℝ) (p : HandleSpace k l) : HandleSpace k l :=
  (((1 - s) + s * ‖p.2‖) • p.1,
    (min ((1 - s) * ‖p.2‖ + s * sheetRadius ‖p.2‖) (sheetRadius ((1 - s) + s * ‖p.2‖)) *
      ‖p.2‖⁻¹) • p.2)

theorem slide_zero {k l : ℕ} {p : HandleSpace k l} (h0 : p.2 ≠ 0) (h : ‖p.2‖ ≤ 1) :
    slide 0 p = p := by
  have hn : ‖p.2‖ ≠ 0 := norm_ne_zero_iff.2 h0
  have e : ((1 : ℝ) - 0) + 0 * ‖p.2‖ = 1 := by ring
  have e' : ((1 : ℝ) - 0) * ‖p.2‖ + 0 * sheetRadius ‖p.2‖ = ‖p.2‖ := by ring
  rw [slide, e, e', sheetRadius_one, min_eq_left h, mul_inv_cancel₀ hn, one_smul, one_smul]

theorem slide_one {k l : ℕ} (p : HandleSpace k l) : slide 1 p = surgeryMap p := by
  have e : ((1 : ℝ) - 1) + 1 * ‖p.2‖ = ‖p.2‖ := by ring
  have e' : ((1 : ℝ) - 1) * ‖p.2‖ + 1 * sheetRadius ‖p.2‖ = sheetRadius ‖p.2‖ := by ring
  rw [slide, e, e', min_self, surgeryMap]

theorem slide_of_norm_eq_one {k l : ℕ} (s : ℝ) {p : HandleSpace k l} (h : ‖p.2‖ = 1) :
    slide s p = p := by
  have e : (1 - s) + s * 1 = 1 := by ring
  have e' : (1 - s) * 1 + s * 1 = 1 := by ring
  rw [slide, h, sheetRadius_one, e, e', sheetRadius_one, min_self, inv_one, mul_one, one_smul,
    one_smul]

theorem continuousOn_slide {k l : ℕ} :
    ContinuousOn (fun q : ℝ × HandleSpace k l => slide q.1 q.2) {q | q.2.2 ≠ 0} := by
  have hn : Continuous fun q : ℝ × HandleSpace k l => ‖q.2.2‖ :=
    (continuous_snd.comp continuous_snd).norm
  have ha : Continuous fun q : ℝ × HandleSpace k l => (1 - q.1) + q.1 * ‖q.2.2‖ :=
    (continuous_const.sub continuous_fst).add (continuous_fst.mul hn)
  have hb : Continuous fun q : ℝ × HandleSpace k l =>
      min ((1 - q.1) * ‖q.2.2‖ + q.1 * sheetRadius ‖q.2.2‖)
        (sheetRadius ((1 - q.1) + q.1 * ‖q.2.2‖)) :=
    (((continuous_const.sub continuous_fst).mul hn).add
      (continuous_fst.mul (continuous_sheetRadius.comp hn))).min (continuous_sheetRadius.comp ha)
  have hi : ContinuousOn (fun q : ℝ × HandleSpace k l => ‖q.2.2‖⁻¹) {q | q.2.2 ≠ 0} :=
    hn.continuousOn.inv₀ fun q hq => norm_ne_zero_iff.2 hq
  exact ((ha.smul (continuous_fst.comp continuous_snd)).continuousOn).prodMk
    ((hb.continuousOn.mul hi).smul (continuous_snd.comp continuous_snd).continuousOn)

theorem slide_mem {k l : ℕ} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {p : HandleSpace k l}
    (h1 : ‖p.1‖ = 1) (h0 : p.2 ≠ 0) (h : ‖p.2‖ ≤ 1) :
    ‖(slide s p).1‖ ≤ 1 ∧ 1 ≤ handleDefect (slide s p) := by
  obtain ⟨hs0, hs1⟩ := hs
  set a : ℝ := (1 - s) + s * ‖p.2‖ with ha
  have ha0 : 0 ≤ a := add_nonneg (by linarith) (mul_nonneg hs0 (norm_nonneg _))
  have ha1 : a ≤ 1 := by
    have := mul_le_mul_of_nonneg_left h hs0
    rw [ha]
    linarith
  set b : ℝ := min ((1 - s) * ‖p.2‖ + s * sheetRadius ‖p.2‖) (sheetRadius a) with hb
  have hb0 : 0 ≤ b := le_min (add_nonneg (mul_nonneg (by linarith) (norm_nonneg _))
    (mul_nonneg hs0 sheetRadius_pos.le)) sheetRadius_pos.le
  have e1 : ‖(slide s p).1‖ = a := by
    change ‖a • p.1‖ = a
    rw [norm_smul, Real.norm_of_nonneg ha0, h1, mul_one]
  have e2 : ‖(slide s p).2‖ = b := by
    change ‖(b * ‖p.2‖⁻¹) • p.2‖ = b
    rw [norm_smul, norm_mul, norm_inv, norm_norm, Real.norm_of_nonneg hb0, mul_assoc,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 h0), mul_one]
  refine ⟨e1.le.trans ha1, ?_⟩
  have hr : 1 - a ^ 2 ∈ Icc (0 : ℝ) 1 :=
    ⟨by nlinarith, by nlinarith [sq_nonneg a]⟩
  have h2 : b ^ 2 ≤ handleHeight (1 - a ^ 2) := by
    rw [← sq_sheetRadius]
    exact pow_le_pow_left₀ hb0 (min_le_right _ _) 2
  have h3 := antitone_handleProfile h2
  rw [handleProfile_height hr] at h3
  rw [handleDefect, e1, e2]
  linarith

section Step

variable {m k l : ℕ} {W : Type u} [TopologicalSpace W] [ChartedSpace (Fin (m + 2) → ℝ) W]
  [IsManifold (closedModel (m + 2)) ∞ W] [T2Space W]

def toPart {K A V : Set W} (h : K ⊆ A) (hV : K ⊆ V) : C(K, ↥(A ∩ V)) :=
  ⟨Set.inclusion (subset_inter h hV), continuous_inclusion _⟩

def widen {A B V : Set W} (h : A ⊆ B) : C(↥(A ∩ V), ↥(B ∩ V)) :=
  ⟨Set.inclusion (inter_subset_inter_left V h), continuous_inclusion _⟩

omit [IsManifold (closedModel (m + 2)) ∞ W] in
theorem Cut.exists_step (d d' : Cut m W) {V : Set W} {φ : HandleSpace k l → W}
    (hφ : IsSmoothOpenEmbedding 𝓘(ℝ, HandleSpace k l) (closedModel (m + 2)) φ) (hk : 2 ≤ k)
    (hl : 3 ≤ l) (hside : φ ⁻¹' d.side = closedBall 0 1 ×ˢ univ)
    (hbox : φ '' (closedBall 0 1 ×ˢ univ) ⊆ V) (hd' : d'.side = d.side \ handleRemoved φ)
    (e : Exchange φ d.level d'.level) {x : W} (hx : x ∈ d.level)
    (hxφ : x ∉ φ '' (closedBall 0 1 ×ˢ univ)) (hK : d.level ⊆ V) (hKc : IsPathConnected d.level)
    (hVc : IsPathConnected V) :
    ∃ (hx' : x ∈ d'.level) (hK' : d'.level ⊆ V), IsPathConnected d'.level ∧
      ∃ (χ : FundamentalGroup d.level ⟨x, hx⟩ →* FundamentalGroup d'.level ⟨x, hx'⟩)
        (i : FundamentalGroup ↥(d'.side ∩ V) ⟨x, d'.level_subset_side hx', hK' hx'⟩ →*
          FundamentalGroup ↥(d.side ∩ V) ⟨x, d.level_subset_side hx, hK hx⟩)
        (j : FundamentalGroup ↥(d.coside ∩ V) ⟨x, d.level_subset_coside hx, hK hx⟩ →*
          FundamentalGroup ↥(d'.coside ∩ V) ⟨x, d'.level_subset_coside hx', hK' hx'⟩),
        Surjective χ ∧ Bijective i ∧
          (∀ g, i (FundamentalGroup.map (toPart d'.level_subset_side hK') ⟨x, hx'⟩ (χ g)) =
            FundamentalGroup.map (toPart d.level_subset_side hK) ⟨x, hx⟩ g) ∧
          (∀ g, FundamentalGroup.map (toPart d'.level_subset_coside hK') ⟨x, hx'⟩ (χ g) =
            j (FundamentalGroup.map (toPart d.level_subset_coside hK) ⟨x, hx⟩ g)) ∧
          ∀ (y : d.level) (α : Path ⟨x, hx⟩ y) (β : Path y y)
            (u : C(I, sphere (0 : EuclideanSpace ℝ (Fin k)) 1)),
            (∀ t, (β t).1 = φ ((u t).1, 0)) →
              χ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
                (α.trans (β.trans α.symm)))) = 1 := by
  classical
  have hinj : Injective φ := hφ.isOpenEmbedding.injective
  have htube : Exchange.tube φ ⊆ φ '' (closedBall 0 1 ×ˢ univ) := by
    rintro _ ⟨p, ⟨hp, -⟩, rfl⟩
    exact ⟨p, ⟨sphere_subset_closedBall hp, trivial⟩, rfl⟩
  have hxt : x ∉ Exchange.tube φ := fun h => hxφ (htube h)
  have hx' : x ∈ d'.level := by
    have h := (e.forward_mem hx fun h => hxt (Exchange.core_subset_tube h)).1
    rwa [Exchange.forward_of_notMem hxt] at h
  have hmemK' : d'.level ⊆ V := by
    intro z hz
    by_cases hr : z ∈ range φ
    · obtain ⟨p, rfl⟩ := hr
      refine hbox ⟨p, ⟨mem_closedBall_zero_iff.2 ?_, trivial⟩, rfl⟩
      rcases (e.mem_new_iff p).1 hz with h | h
      · exact h.1.le
      · exact (mem_newSheet.1 h).1
    · exact hK ((e.away z hr).1 hz)
  have : PathConnectedSpace d.level := isPathConnected_iff_pathConnectedSpace.1 hKc
  obtain ⟨hpc', χ, hχs, hχ⟩ := e.exists_surjection_fundamentalGroup hk hl ⟨x, hx⟩ hxt hx'
  have hd'c : d'.side ⊆ d.side := hd' ▸ sdiff_subset
  have hco : d.coside ⊆ d'.coside := compl_subset_compl.2 (interior_mono hd'c)
  have hA : φ ⁻¹' (d.side ∩ V) = closedBall 0 1 ×ˢ univ := by
    rw [preimage_inter, hside]
    exact inter_eq_left.2 fun p hp => hbox ⟨p, hp, rfl⟩
  have hApc : IsPathConnected (d.side ∩ V) :=
    isPathConnected_of_frontier d.isClosed (d.level_eq_frontier ▸ d.isClosed.frontier_eq ▸
      (d.isClosed.sdiff isOpen_interior)) d.level_eq_frontier.symm.subset d.level_subset_side hK
      hKc hVc
  have : PathConnectedSpace ↥(d.side ∩ V) := isPathConnected_iff_pathConnectedSpace.1 hApc
  set S : Set ↥(d.side ∩ V) := Subtype.val ⁻¹' handleCore φ with hS
  have hSc : IsClosed S :=
    (((isCompact_closedBall _ _).prod isCompact_singleton).image
      hφ.isOpenEmbedding.continuous).isClosed.preimage continuous_subtype_val
  have hthin := isThinAt_core hφ.isOpenEmbedding hA hl
  have hxS : x ∉ handleCore φ := fun ⟨p, hp, h⟩ => hxφ ⟨p, ⟨hp.1, trivial⟩, h⟩
  set a0 : ↥(d.side ∩ V) := ⟨x, d.level_subset_side hx, hK hx⟩ with ha0
  have hSne : (Sᶜ : Set ↥(d.side ∩ V)).Nonempty := ⟨a0, hxS⟩
  have : PathConnectedSpace (Sᶜ : Set ↥(d.side ∩ V)) :=
    pathConnectedSpace_compl hSc (fun z hz => (hthin z hz).isSliceAt) hSne
  obtain ⟨D, hD0, hD1, hDfix⟩ := exists_handle_side_retraction hφ hA
  have hA' : d'.side ∩ V = (d.side ∩ V) \ handleRemoved φ := by
    rw [hd']
    ext z
    exact ⟨fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩, fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩⟩
  have hcore : handleCore φ ⊆ handleRemoved φ := by
    rintro _ ⟨⟨a, b⟩, ⟨-, hb : b = 0⟩, rfl⟩
    refine ⟨(a, b), show 1 < handleDefect (a, b) from ?_, rfl⟩
    rw [handleDefect, hb, norm_zero, zero_pow two_ne_zero, handleProfile_zero]
    nlinarith [sq_nonneg ‖a‖]
  have hincl : Bijective (FundamentalGroup.map (widen (V := V) hd'c)
      ⟨x, d'.level_subset_side hx', hmemK' hx'⟩) := by
    have hA'S (z : ↥(d'.side ∩ V)) : widen (V := V) hd'c z ∈ Sᶜ := fun h => by
      have hz : z.1 ∈ (d.side ∩ V) \ handleRemoved φ := hA' ▸ z.2
      exact hz.2 (hcore h)
    set w : C(↥(d'.side ∩ V), (Sᶜ : Set ↥(d.side ∩ V))) :=
      ⟨fun z => ⟨widen (V := V) hd'c z, hA'S z⟩, (widen (V := V) hd'c).continuous.subtype_mk _⟩
      with hw
    have hmemS (z : (Sᶜ : Set ↥(d.side ∩ V))) : z.1.1 ∈ (d.side ∩ V) \ handleCore φ :=
      ⟨z.1.2, z.2⟩
    set ρ : C((Sᶜ : Set ↥(d.side ∩ V)), ↥(d'.side ∩ V)) :=
      ⟨fun z => ⟨(D (⟨z.1.1, hmemS z⟩, 1)).1, hA'.symm ▸ hD1 _⟩,
        (continuous_subtype_val.comp (D.continuous.comp
          (((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).prodMk
            continuous_const))).subtype_mk _⟩ with hρ
    have hρw (z : ↥(d'.side ∩ V)) : ρ (w z) = z := by
      refine Subtype.ext ?_
      have hz : z.1 ∈ (d.side ∩ V) \ handleRemoved φ := hA' ▸ z.2
      have h := congrArg Subtype.val (hDfix ⟨z.1, hmemS (w z)⟩ hz 1)
      exact h
    constructor
    · refine (injective_iff_map_eq_one _).2 fun g hg => ?_
      obtain ⟨p, hp⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath g)
      have hg' : g = FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p) :=
        (congrArg FundamentalGroup.fromPath hp).symm
      subst hg'
      have h1 : (p.map (widen (V := V) hd'c).continuous).Homotopic (Path.refl _) :=
        Path.Homotopic.Quotient.eq.1 (congrArg FundamentalGroup.toPath hg)
      have h2 : (p.map w.continuous).Homotopic (Path.refl _) :=
        reflects_of_isThinAt hSc hthin _ (p.map w.continuous) h1
      have h3 := h2.map ρ
      have h4 : p.Homotopic (Path.refl _) := by
        have e1 : (p.map w.continuous).map ρ.continuous =
            p.cast (hρw _) (hρw _) := by
          ext t
          exact congrArg Subtype.val (hρw (p t))
        have e2 : (Path.refl (w ⟨x, d'.level_subset_side hx', hmemK' hx'⟩)).map ρ.continuous =
            (Path.refl ⟨x, d'.level_subset_side hx', hmemK' hx'⟩).cast (hρw _) (hρw _) := by
          ext t
          exact congrArg Subtype.val (hρw _)
        change ((p.map w.continuous).map ρ.continuous).Homotopic
          ((Path.refl _).map ρ.continuous) at h3
        rw [e1, e2] at h3
        obtain ⟨H⟩ := h3
        exact ⟨{ toFun := H, continuous_toFun := H.continuous
                 map_zero_left := H.apply_zero
                 map_one_left := H.apply_one
                 prop' := fun s t ht => H.eq_fst s ht }⟩
      exact congrArg FundamentalGroup.fromPath (Path.Homotopic.Quotient.eq.2 h4)
    · intro g
      obtain ⟨g1, hg1⟩ := surjective_map_val_compl hSc (fun z hz => (hthin z hz).isSliceAt)
        ⟨a0, hxS⟩ g
      obtain ⟨p, hp⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath g1)
      have hρ0 : ρ ⟨a0, hxS⟩ = ⟨x, d'.level_subset_side hx', hmemK' hx'⟩ :=
        hρw ⟨x, d'.level_subset_side hx', hmemK' hx'⟩
      set p' : Path (⟨x, d'.level_subset_side hx', hmemK' hx'⟩ : ↥(d'.side ∩ V))
          ⟨x, d'.level_subset_side hx', hmemK' hx'⟩ :=
        (p.map ρ.continuous).cast hρ0.symm hρ0.symm with hp'
      refine ⟨FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p'), ?_⟩
      have hg' : g = FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
          (p.map (continuous_subtype_val (p := (· ∈ Sᶜ))))) := by
        rw [← hg1]
        have : g1 = FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p) :=
          (congrArg FundamentalGroup.fromPath hp).symm
        rw [this]
        rfl
      rw [hg']
      refine congrArg FundamentalGroup.fromPath (Path.Homotopic.Quotient.eq.2 ?_)
      refine Path.Homotopic.symm ⟨{ toFun := fun z => ⟨(D (⟨(p z.2).1.1, hmemS (p z.2)⟩, z.1)).1,
                                      (D (⟨(p z.2).1.1, hmemS (p z.2)⟩, z.1)).2.1⟩
                                    continuous_toFun := ?_
                                    map_zero_left := fun t => ?_
                                    map_one_left := fun t => rfl
                                    prop' := fun s t ht => ?_ }⟩
      · exact (continuous_subtype_val.comp (D.continuous.comp
          (((continuous_subtype_val.comp (continuous_subtype_val.comp
            (p.continuous.comp continuous_snd))).subtype_mk _).prodMk
            continuous_fst))).subtype_mk _
      · refine Subtype.ext ?_
        have h := congrArg Subtype.val (hD0 ⟨(p t).1.1, hmemS (p t)⟩)
        exact h
      · refine Subtype.ext ?_
        have h1 : (p t).1 = a0 := by
          rcases ht with rfl | rfl
          · exact congrArg Subtype.val p.source
          · exact congrArg Subtype.val p.target
        have h2 : (p t).1.1 ∈ (d.side ∩ V) \ handleRemoved φ := by
          rw [h1]
          exact hA' ▸ (⟨d'.level_subset_side hx', hmemK' hx'⟩ : x ∈ d'.side ∩ V)
        have h3 := congrArg Subtype.val (hDfix ⟨(p t).1.1, hmemS (p t)⟩ h2 s)
        exact h3
  refine ⟨hx', hmemK', isPathConnected_iff_pathConnectedSpace.2 hpc', χ,
    FundamentalGroup.map (widen (V := V) hd'c) ⟨x, d'.level_subset_side hx', hmemK' hx'⟩,
    FundamentalGroup.map (widen (V := V) hco) ⟨x, d.level_subset_coside hx, hK hx⟩,
    hχs, hincl, ?_⟩
  set C0 : Set d.level := Subtype.val ⁻¹' (φ '' (sphere 0 1 ×ˢ {0})) with hC0
  have hcoreIn : Exchange.coreIn φ d.level = C0 := rfl
  have hC0c : IsClosed C0 := hcoreIn ▸ e.isClosed_coreIn
  have hslice : ∀ z ∈ C0, IsSliceAt C0 z := hcoreIn ▸ e.isSliceAt_coreIn (by omega) (by omega)
  have hxC : (⟨x, hx⟩ : d.level) ∉ C0 := fun h => hxt (Exchange.core_subset_tube h)
  have hcompat : ∀ g : FundamentalGroup d.level ⟨x, hx⟩,
      FundamentalGroup.map (widen (V := V) hd'c) ⟨x, d'.level_subset_side hx', hmemK' hx'⟩
          (FundamentalGroup.map (toPart d'.level_subset_side hmemK') ⟨x, hx'⟩ (χ g)) =
          FundamentalGroup.map (toPart d.level_subset_side hK) ⟨x, hx⟩ g ∧
        FundamentalGroup.map (toPart d'.level_subset_coside hmemK') ⟨x, hx'⟩ (χ g) =
          FundamentalGroup.map (widen (V := V) hco) ⟨x, d.level_subset_coside hx, hK hx⟩
            (FundamentalGroup.map (toPart d.level_subset_coside hK) ⟨x, hx⟩ g) := by
    intro g
    obtain ⟨g1, hg1⟩ := surjective_map_val_compl hC0c hslice ⟨⟨x, hx⟩, hxC⟩ g
    obtain ⟨p, hp⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath g1)
    set q : Path (⟨x, hx⟩ : d.level) ⟨x, hx⟩ := p.map continuous_subtype_val with hq
    have hqC (t : I) : q t ∉ C0 := (p t).2
    have hg : g = FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q) := by
      rw [← hg1]
      have : g1 = FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p) :=
        (congrArg FundamentalGroup.fromPath hp).symm
      rw [this]
      rfl
    have hfwd (t : I) := e.forward_mem (q t).2 (hqC t)
    have hfix : Exchange.forward φ x = x := Exchange.forward_of_notMem hxt
    set q' : Path (⟨x, hx'⟩ : d'.level) ⟨x, hx'⟩ :=
      { toFun := fun t => ⟨Exchange.forward φ (q t).1, (hfwd t).1⟩
        continuous_toFun := (e.continuousOn_forward.comp_continuous
          (continuous_subtype_val.comp q.continuous) fun t => ⟨(q t).2, hqC t⟩).subtype_mk _
        source' := Subtype.ext (by
          change Exchange.forward φ (q 0).1 = x
          rw [q.source]
          exact hfix)
        target' := Subtype.ext (by
          change Exchange.forward φ (q 1).1 = x
          rw [q.target]
          exact hfix) } with hq'
    have hχg : χ g = FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q') := by
      rw [hg]
      exact hχ q hqC q' fun _ => rfl
    set Q : Set d.level := C0ᶜ with hQ
    set H : I × Q → W := fun z =>
      if z.2.1.1 ∈ Exchange.tube φ then φ (slide z.1.1 (invFun φ z.2.1.1)) else z.2.1.1 with hH
    have hdata (z : Q) (p : HandleSpace k l) (hp : φ p = z.1.1) :
        ‖p.1‖ = 1 ∧ p.2 ≠ 0 := by
      have h1 : ‖p.1‖ = 1 := (e.mem_old_iff p).1 (hp ▸ z.1.2)
      refine ⟨h1, fun h0 => z.2 ?_⟩
      exact ⟨p, ⟨mem_sphere_zero_iff_norm.2 h1, h0⟩, hp⟩
    have hHtube (z : I × Q) (p : HandleSpace k l) (hp : φ p = z.2.1.1) (h : ‖p.2‖ ≤ 1) :
        H z = φ (slide z.1.1 p) := by
      obtain ⟨h1, h0⟩ := hdata z.2 p hp
      rcases h.lt_or_eq with h | h
      · have ht : z.2.1.1 ∈ Exchange.tube φ := hp ▸
          ⟨p, ⟨mem_sphere_zero_iff_norm.2 h1, mem_ball_zero_iff.2 h⟩, rfl⟩
        refine (ite_eq_left ht).trans ?_
        rw [← hp, Exchange.invFun_apply hinj]
      · have ht : z.2.1.1 ∉ Exchange.tube φ := by
          rw [← hp, Exchange.mem_tube_iff hinj]
          exact fun ht => ht.2.ne h
        refine (ite_eq_right ht).trans ?_
        rw [slide_of_norm_eq_one _ h, hp]
    have hHc : Continuous H := by
      set C₁ : Set (I × Q) := (fun z => z.2.1.1) ⁻¹' (φ '' (sphere 0 1 ×ˢ closedBall 0 1))
        with hC₁
      set C₂ : Set (I × Q) := (fun z => z.2.1.1) ⁻¹' (φ '' (univ ×ˢ ball 0 1))ᶜ with hC₂
      have hv : Continuous fun z : I × Q => z.2.1.1 :=
        continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)
      refine continuousOn_of_two_closed (C := C₁) (D := C₂)
        ((((isCompact_sphere _ _).prod (isCompact_closedBall _ _)).image
          hφ.isOpenEmbedding.continuous).isClosed.preimage hv)
        ((hφ.isOpenEmbedding.isOpenMap _ (isOpen_univ.prod isOpen_ball)).isClosed_compl.preimage hv)
        ?_ ?_ ?_
      · refine eq_univ_of_forall fun z => ?_
        by_cases h : z.2.1.1 ∈ φ '' (univ ×ˢ ball 0 1)
        · obtain ⟨p, ⟨-, hp⟩, he⟩ := h
          exact Or.inl ⟨p, ⟨mem_sphere_zero_iff_norm.2 (hdata z.2 p he).1,
            ball_subset_closedBall hp⟩, he⟩
        · exact Or.inr h
      · have h1 : ContinuousOn (fun z : I × Q => invFun φ z.2.1.1) C₁ :=
          e.continuousOn_invFun.comp hv.continuousOn fun z hz => image_subset_range _ _ hz
        have h2 : ContinuousOn (fun z : I × Q => slide z.1.1 (invFun φ z.2.1.1)) C₁ := by
          refine continuousOn_slide.comp ((continuous_subtype_val.comp
            continuous_fst).continuousOn.prodMk h1) fun z hz => ?_
          obtain ⟨p, _, hp⟩ := hz
          change φ p = z.2.1.1 at hp
          change (invFun φ z.2.1.1).2 ≠ 0
          rw [← hp, Exchange.invFun_apply hinj]
          exact (hdata z.2 p hp).2
        refine (hφ.isOpenEmbedding.continuous.comp_continuousOn h2).congr fun z hz => ?_
        obtain ⟨p, ⟨-, hp'⟩, hp⟩ := hz
        change φ p = z.2.1.1 at hp
        change H z = φ (slide z.1.1 (invFun φ z.2.1.1))
        rw [hHtube z p hp (mem_closedBall_zero_iff.1 hp'), ← hp, Exchange.invFun_apply hinj]
      · refine hv.continuousOn.congr fun z hz => ?_
        exact ite_eq_right fun ht => hz (image_mono (prod_mono (subset_univ _) Subset.rfl) ht)
    have hHmem (z : I × Q) : H z ∈ d.side ∩ V ∧ H z ∈ d'.coside := by
      by_cases ht : z.2.1.1 ∈ Exchange.tube φ
      · obtain ⟨p, ⟨-, hp'⟩, hp⟩ := ht
        have hp2 := (mem_ball_zero_iff.1 hp').le
        obtain ⟨h1, h0⟩ := hdata z.2 p hp
        obtain ⟨h3, h4⟩ := slide_mem z.1.2 h1 h0 hp2
        rw [hHtube z p hp hp2]
        refine ⟨(Set.ext_iff.1 hA _).2 ⟨mem_closedBall_zero_iff.2 h3, trivial⟩, fun hi => ?_⟩
        rw [hd'] at hi
        exact not_lt.2 h4
          ((Set.ext_iff.1 (preimage_interior_removeHandle hφ hside).2 _).1 hi)
      · have e1 : H z = z.2.1.1 := ite_eq_right ht
        rw [e1]
        refine ⟨⟨d.level_subset_side z.2.1.2, hK z.2.1.2⟩, d'.level_subset_coside ?_⟩
        have h := (e.forward_mem z.2.1.2 z.2.2).1
        rwa [Exchange.forward_of_notMem ht] at h
    set qQ : I → Q := fun t => ⟨q t, hqC t⟩ with hqQ
    have hqQc : Continuous qQ := q.continuous.subtype_mk _
    have hH0 (t : I) : H (0, qQ t) = (q t).1 := by
      by_cases ht : (q t).1 ∈ Exchange.tube φ
      · obtain ⟨p, ⟨-, hp'⟩, hp⟩ := ht
        have hp2 := (mem_ball_zero_iff.1 hp').le
        rw [hHtube (0, qQ t) p hp hp2]
        change φ (slide 0 p) = (q t).1
        rw [slide_zero (hdata (qQ t) p hp).2 hp2, hp]
      · exact ite_eq_right ht
    have hH1 (t : I) : H (1, qQ t) = Exchange.forward φ (q t).1 := by
      by_cases ht : (q t).1 ∈ Exchange.tube φ
      · obtain ⟨p, ⟨-, hp'⟩, hp⟩ := ht
        have hp2 := (mem_ball_zero_iff.1 hp').le
        rw [hHtube (1, qQ t) p hp hp2]
        change φ (slide 1 p) = Exchange.forward φ (q t).1
        rw [slide_one, ← hp, e.forward_apply (hdata (qQ t) p hp).1 hp2]
      · rw [Exchange.forward_of_notMem ht]
        exact ite_eq_right ht
    have hHx (s : I) (t : I) (ht : t = 0 ∨ t = 1) : H (s, qQ t) = x := by
      have h1 : (q t).1 = x := by
        rcases ht with rfl | rfl
        · exact congrArg Subtype.val q.source
        · exact congrArg Subtype.val q.target
      have h2 : (q t).1 ∉ Exchange.tube φ := by
        rw [h1]
        exact hxt
      exact (ite_eq_right h2).trans h1
    have hHqc : Continuous fun z : I × I => H (z.1, qQ z.2) :=
      hHc.comp (continuous_fst.prodMk (hqQc.comp continuous_snd))
    constructor
    · rw [hχg, hg]
      refine congrArg FundamentalGroup.fromPath (Path.Homotopic.Quotient.eq.2 ?_)
      refine Path.Homotopic.symm ⟨{ toFun := fun z => ⟨H (z.1, qQ z.2), (hHmem _).1⟩
                                    continuous_toFun := hHqc.subtype_mk _
                                    map_zero_left := fun t => Subtype.ext (hH0 t)
                                    map_one_left := fun t => Subtype.ext (hH1 t)
                                    prop' := fun s t ht => Subtype.ext
                                      ((hHx s t ht).trans ((hHx 0 t ht).symm.trans (hH0 t))) }⟩
    · rw [hχg, hg]
      refine congrArg FundamentalGroup.fromPath (Path.Homotopic.Quotient.eq.2 ?_)
      refine Path.Homotopic.symm ⟨{ toFun := fun z => ⟨H (z.1, qQ z.2), (hHmem _).2,
                                        (hHmem _).1.2⟩
                                    continuous_toFun := hHqc.subtype_mk _
                                    map_zero_left := fun t => Subtype.ext (hH0 t)
                                    map_one_left := fun t => Subtype.ext (hH1 t)
                                    prop' := fun s t ht => Subtype.ext
                                      ((hHx s t ht).trans ((hHx 0 t ht).symm.trans (hH0 t))) }⟩
  refine ⟨fun g => (hcompat g).1, fun g => (hcompat g).2, fun y α β u hu => ?_⟩
  set v : EuclideanSpace ℝ (Fin l) := EuclideanSpace.single ⟨0, by omega⟩ 1 with hv
  have hv1 : ‖v‖ = 1 := by rw [hv, PiLp.norm_single, norm_one]
  have hv0 : v ≠ 0 := norm_ne_zero_iff.1 (by rw [hv1]; exact one_ne_zero)
  have hu1 (t : I) : ‖(u t).1‖ = 1 := mem_sphere_zero_iff_norm.1 (u t).2
  have hu01 : u 0 = u 1 := by
    have h : φ ((u 0).1, 0) = φ ((u 1).1, 0) := by
      rw [← hu 0, ← hu 1, β.source, β.target]
    exact Subtype.ext (congrArg Prod.fst (hinj h))
  have hFK (z : I × I) : φ ((u z.2).1, (z.1 : ℝ) • v) ∈ d.level := e.sheet_mem (hu1 _)
  set F : C(I × I, d.level) := ⟨fun z => ⟨φ ((u z.2).1, (z.1 : ℝ) • v), hFK z⟩,
    (hφ.isOpenEmbedding.continuous.comp
      ((continuous_subtype_val.comp (u.continuous.comp continuous_snd)).prodMk
        ((continuous_subtype_val.comp continuous_fst).smul continuous_const))).subtype_mk _⟩
    with hF
  have hF01 (s : I) : F (s, 0) = F (s, 1) := by
    refine Subtype.ext ?_
    change φ ((u 0).1, (s : ℝ) • v) = φ ((u 1).1, (s : ℝ) • v)
    rw [hu01]
  have hF00 : F (0, 0) = y := by
    refine Subtype.ext ?_
    change φ ((u 0).1, (0 : ℝ) • v) = y.1
    rw [zero_smul, ← hu 0, β.source]
  have hF1 (t : I) : (F (1, t)).1 = φ ((u t).1, v) := by
    change φ ((u t).1, (1 : ℝ) • v) = _
    rw [one_smul]
  set τ : Path (F (0, 0)) (F (1, 0)) :=
    ⟨⟨fun s => F (s, 0), F.continuous.comp (continuous_id.prodMk continuous_const)⟩, rfl, rfl⟩
    with hτ
  set bw : Path (F (1, 0)) (F (1, 0)) :=
    ⟨⟨fun t => F (1, t), F.continuous.comp (continuous_const.prodMk continuous_id)⟩, rfl,
      (hF01 1).symm⟩ with hbw
  have h1 := homotopic_conj_of_square F hF01 (a := β.cast hF00 hF00) (τ := τ) (b := bw)
    (fun t => Subtype.ext (by
      change (β t).1 = φ ((u t).1, (0 : ℝ) • v)
      rw [zero_smul, hu t])) (fun _ => rfl) (fun _ => rfl)
  have hz : F (1, 0) ∉ C0 := fun h => by
    have h2 : φ ((u 0).1, v) ∈ Exchange.core φ := hF1 0 ▸ h
    exact hv0 ((Exchange.mem_core_iff hinj _).1 h2).2
  set ατ : Path (⟨x, hx⟩ : d.level) (F (1, 0)) := (α.cast rfl hF00).trans τ with hατ
  obtain ⟨α', hα'C, hα'⟩ := exists_path_disjoint hC0c hslice ατ hxC hz
  have hbwC (t : I) : bw t ∉ C0 := fun h => by
    have h2 : φ ((u t).1, v) ∈ Exchange.core φ := hF1 t ▸ h
    exact hv0 ((Exchange.mem_core_iff hinj _).1 h2).2
  set ℓ : Path (⟨x, hx⟩ : d.level) ⟨x, hx⟩ := α'.trans (bw.trans α'.symm) with hℓ
  have hℓC (t : I) : ℓ t ∉ C0 := by
    have h : ℓ t ∈ range ℓ := mem_range_self t
    rw [hℓ, Path.trans_range, Path.trans_range, Path.symm_range] at h
    rcases h with ⟨s, hs⟩ | ⟨s, hs⟩ | ⟨s, hs⟩
    · exact hs ▸ hα'C s
    · exact hs ▸ hbwC s
    · exact hs ▸ hα'C s
  have hclass : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
      (α.trans (β.trans α.symm))) =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ℓ) := by
    refine congrArg FundamentalGroup.fromPath ?_
    have h2 : Path.Homotopic.Quotient.mk (β.cast hF00 hF00) =
        Path.Homotopic.Quotient.mk (τ.trans (bw.trans τ.symm)) :=
      Path.Homotopic.Quotient.eq.2 h1
    have h3 : Path.Homotopic.Quotient.mk α' = Path.Homotopic.Quotient.mk ατ :=
      Path.Homotopic.Quotient.eq.2 hα'
    have h4 : α.trans (β.trans α.symm) =
        (α.cast rfl hF00).trans ((β.cast hF00 hF00).trans (α.cast rfl hF00).symm) := by
      ext t
      simp only [Path.trans_apply, Path.symm_apply, Path.cast_coe, Function.comp_apply]
    have h5 {a b c : d.level} (p : Path.Homotopic.Quotient a b)
        (q : Path.Homotopic.Quotient b c) : (p.trans q).symm = q.symm.trans p.symm := by
      induction p using Path.Homotopic.Quotient.ind
      induction q using Path.Homotopic.Quotient.ind
      rw [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_symm,
        ← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.mk_symm,
        ← Path.Homotopic.Quotient.mk_trans, Path.trans_symm]
    rw [h4, hℓ]
    simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm, h2, h3,
      hατ, h5, Path.Homotopic.Quotient.trans_assoc]
  have hfz : (F (1, 0)).1 ∉ Exchange.tube φ := by
    rw [hF1, Exchange.mem_tube_iff hinj]
    exact fun h => h.2.ne hv1
  have hfix : Exchange.forward φ x = x := Exchange.forward_of_notMem hxt
  have hfw (t : I) := e.forward_mem (α' t).2 (hα'C t)
  have hbwt (t : I) : (bw t).1 ∉ Exchange.tube φ := by
    change (F (1, t)).1 ∉ Exchange.tube φ
    rw [hF1, Exchange.mem_tube_iff hinj]
    exact fun h => h.2.ne hv1
  have hbwK' (t : I) : (bw t).1 ∈ d'.level := by
    have h := (e.forward_mem (bw t).2 (hbwC t)).1
    rwa [Exchange.forward_of_notMem (hbwt t)] at h
  set z' : d'.level := ⟨(F (1, 0)).1, hbwK' 0⟩ with hz'
  set α1 : Path (⟨x, hx'⟩ : d'.level) z' :=
    { toFun := fun t => ⟨Exchange.forward φ (α' t).1, (hfw t).1⟩
      continuous_toFun := (e.continuousOn_forward.comp_continuous
        (continuous_subtype_val.comp α'.continuous) fun t => ⟨(α' t).2, hα'C t⟩).subtype_mk _
      source' := Subtype.ext (by
        change Exchange.forward φ (α' 0).1 = x
        rw [α'.source]
        exact hfix)
      target' := Subtype.ext (by
        change Exchange.forward φ (α' 1).1 = (F (1, 0)).1
        rw [α'.target]
        exact Exchange.forward_of_notMem hfz) } with hα1
  set β1 : Path z' z' :=
    { toFun := fun t => ⟨(bw t).1, hbwK' t⟩
      continuous_toFun := (continuous_subtype_val.comp bw.continuous).subtype_mk _
      source' := Subtype.ext (show (bw 0).1 = z'.1 from congrArg Subtype.val bw.source)
      target' := Subtype.ext (show (bw 1).1 = z'.1 from congrArg Subtype.val bw.target) } with hβ1
  set ℓ' : Path (⟨x, hx'⟩ : d'.level) ⟨x, hx'⟩ := α1.trans (β1.trans α1.symm) with hℓ'
  have hℓℓ' (t : I) : (ℓ' t).1 = Exchange.forward φ (ℓ t).1 := by
    simp only [hℓ, hℓ', Path.trans_apply, Path.symm_apply]
    split_ifs
    · rfl
    · exact (Exchange.forward_of_notMem (hbwt _)).symm
    · rfl
  have hG (z : I × I) : φ ((1 - (z.1 : ℝ)) • (u z.2).1, sheetRadius (1 - (z.1 : ℝ)) • v)
      ∈ d'.level := by
    refine e.newSheet_mem (mem_newSheet.2 ?_)
    have h0 : 0 ≤ 1 - (z.1 : ℝ) := sub_nonneg.2 z.1.2.2
    have h2 : ‖(1 - (z.1 : ℝ)) • (u z.2).1‖ = 1 - (z.1 : ℝ) := by
      rw [norm_smul, Real.norm_of_nonneg h0, hu1, mul_one]
    refine ⟨h2.le.trans (by linarith [z.1.2.1]), ?_⟩
    rw [h2, norm_smul, Real.norm_of_nonneg sheetRadius_pos.le, hv1, mul_one]
  set G : C(I × I, d'.level) := ⟨fun z =>
      ⟨φ ((1 - (z.1 : ℝ)) • (u z.2).1, sheetRadius (1 - (z.1 : ℝ)) • v), hG z⟩,
    (hφ.isOpenEmbedding.continuous.comp
      (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
        (continuous_subtype_val.comp (u.continuous.comp continuous_snd))).prodMk
        ((continuous_sheetRadius.comp (continuous_const.sub
          (continuous_subtype_val.comp continuous_fst))).smul continuous_const))).subtype_mk _⟩
    with hGd
  have hG01 (s : I) : G (s, 0) = G (s, 1) := by
    refine Subtype.ext ?_
    change φ ((1 - (s : ℝ)) • (u 0).1, _) = φ ((1 - (s : ℝ)) • (u 1).1, _)
    rw [hu01]
  have hG0 (t : I) : G (0, t) = β1 t := by
    refine Subtype.ext ?_
    change φ ((1 - (0 : ℝ)) • (u t).1, sheetRadius (1 - 0) • v) = (F (1, t)).1
    rw [sub_zero, one_smul, sheetRadius_one, one_smul, hF1]
  have h00 : G (0, 0) = z' := hG0 0 |>.trans β1.source
  set τ' : Path (G (0, 0)) (G (1, 0)) :=
    ⟨⟨fun s => G (s, 0), G.continuous.comp (continuous_id.prodMk continuous_const)⟩, rfl, rfl⟩
    with hτ'
  have h5 := homotopic_conj_of_square G hG01 (a := β1.cast h00 h00) (τ := τ')
    (b := Path.refl (G (1, 0))) (fun t => (hG0 t).symm) (fun _ => rfl) (fun t => by
      refine Subtype.ext ?_
      change φ ((1 - (1 : ℝ)) • (u 0).1, _) = φ ((1 - (1 : ℝ)) • (u t).1, _)
      rw [sub_self, zero_smul, zero_smul])
  have h6 : Path.Homotopic.Quotient.mk (β1.cast h00 h00) = Path.Homotopic.Quotient.refl _ := by
    rw [Path.Homotopic.Quotient.eq.2 h5]
    simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
      Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.refl_trans,
      Path.Homotopic.Quotient.trans_symm]
  have h7 : Path.Homotopic.Quotient.mk β1 = Path.Homotopic.Quotient.refl z' := by
    have key : ∀ (a : d'.level) (ha : a = z') (p : Path z' z'),
        Path.Homotopic.Quotient.mk (p.cast ha ha) = Path.Homotopic.Quotient.refl a →
          Path.Homotopic.Quotient.mk p = Path.Homotopic.Quotient.refl z' := by
      rintro a rfl p h
      exact h
    exact key _ h00 β1 h6
  have h8 : χ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ℓ)) =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ℓ') := hχ ℓ hℓC ℓ' hℓℓ'
  rw [hclass, h8]
  have h9 : Path.Homotopic.Quotient.mk ℓ' = Path.Homotopic.Quotient.refl _ := by
    rw [hℓ', Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans, h7,
      Path.Homotopic.Quotient.refl_trans, Path.Homotopic.Quotient.mk_symm,
      Path.Homotopic.Quotient.trans_symm]
  rw [h9]
  rfl

end Step

end Novikov.EndCollar
