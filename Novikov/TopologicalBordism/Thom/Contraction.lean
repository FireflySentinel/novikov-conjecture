module

public import Novikov.TopologicalBordism.Thom.RadialPush
public import Novikov.TopologicalBordism.Thom.Suspension

@[expose] public section

noncomputable section

open Set Topology Function
open scoped unitInterval Topology

namespace Novikov

open MicrobundleThomSpace

variable {B E X : Type} [TopologicalSpace B] [TopologicalSpace E] [TopologicalSpace X] {k m : ℕ}
  (ξ : TopologicalMicrobundle B E (Fin k → ℝ)) (K : Set B)

abbrev thomRestrictTotal : Set E := ξ.projection ⁻¹' K

def thomRestrictProjection (z : thomRestrictTotal ξ K) : K := ⟨ξ.projection z.1, z.2⟩

def thomRestrictSection (b : K) : thomRestrictTotal ξ K :=
  ⟨ξ.sectionMap b.1, by
    change ξ.projection (ξ.sectionMap b.1) ∈ K
    rw [ξ.projection_section]
    exact b.2⟩

variable {ξ K}

theorem continuous_thomRestrictProjection : Continuous (thomRestrictProjection ξ K) :=
  (ξ.projection.continuous.comp continuous_subtype_val).subtype_mk _

variable (A : RadialAtlas (thomRestrictProjection ξ K) (thomRestrictSection ξ K) k m)

def RadialAtlas.collarPiece (j : Fin m) (δ : ℝ) : Set (thomRestrictTotal ξ K) :=
  {z | thomRestrictProjection ξ K z ∈ A.support j ∧
    ∃ h : thomRestrictProjection ξ K z ∈ (A.chart j).base, ‖(A.chart j).coordinate z h‖ ≤ δ}

theorem RadialAtlas.collarPiece_eq_image (j : Fin m) (δ : ℝ) :
    A.collarPiece j δ = range fun p : A.support j × Metric.closedBall (0 : Fin k → ℝ) δ =>
      ((A.chart j).equiv.symm (⟨p.1.1, A.support_subset j p.1.2⟩, p.2.1)).1 := by
  ext z
  constructor
  · rintro ⟨hs, hb, hle⟩
    refine ⟨(⟨_, hs⟩, ⟨(A.chart j).coordinate z hb, ?_⟩), (A.chart j).symm_coordinate z hb⟩
    rwa [Metric.mem_closedBall, dist_zero_right]
  · rintro ⟨⟨b, v⟩, rfl⟩
    have hp := (A.chart j).projection_symm ⟨b.1, A.support_subset j b.2⟩ v.1
    have hb : thomRestrictProjection ξ K
        ((A.chart j).equiv.symm (⟨b.1, A.support_subset j b.2⟩, v.1)).1 ∈ (A.chart j).base := by
      rw [hp]
      exact A.support_subset j b.2
    refine ⟨by
      rw [hp]
      exact b.2, hb, ?_⟩
    rw [(A.chart j).coordinate_symm _ _ hb]
    have h := v.2
    rwa [Metric.mem_closedBall, dist_zero_right] at h

theorem RadialAtlas.isCompact_collarPiece (j : Fin m) (δ : ℝ) : IsCompact (A.collarPiece j δ) := by
  rw [A.collarPiece_eq_image]
  have : CompactSpace (A.support j) := isCompact_iff_compactSpace.mp (A.isCompact_support j)
  have : CompactSpace (Metric.closedBall (0 : Fin k → ℝ) δ) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  refine isCompact_range (continuous_subtype_val.comp ((A.chart j).equiv.symm.continuous.comp ?_))
  exact (Continuous.subtype_mk (continuous_subtype_val.comp continuous_fst) _).prodMk
    (continuous_subtype_val.comp continuous_snd)

theorem RadialAtlas.isClosed_collarPiece [T2Space K] (j : Fin m) (δ : ℝ) :
    IsClosed (A.collarPiece j δ) := by
  let U : Set (thomRestrictTotal ξ K) := thomRestrictProjection ξ K ⁻¹' (A.chart j).base
  let T : Set (thomRestrictTotal ξ K) := thomRestrictProjection ξ K ⁻¹' A.support j
  have hU : IsOpen U := (A.chart j).isOpen_base.preimage continuous_thomRestrictProjection
  have hT : IsClosed T :=
    (A.isCompact_support j).isClosed.preimage continuous_thomRestrictProjection
  have h₁ : Continuous fun w : U => ‖((A.chart j).equiv ⟨w.1, w.2⟩).2‖ :=
    continuous_norm.comp (continuous_snd.comp ((A.chart j).equiv.continuous.comp
      (continuous_subtype_val.subtype_mk _)))
  have h₂ : IsOpen (Subtype.val '' {w : U | δ < ‖((A.chart j).equiv ⟨w.1, w.2⟩).2‖}) :=
    hU.isOpenEmbedding_subtypeVal.isOpenMap _ (isOpen_lt continuous_const h₁)
  have e : A.collarPiece j δ =
      T ∩ (Subtype.val '' {w : U | δ < ‖((A.chart j).equiv ⟨w.1, w.2⟩).2‖})ᶜ := by
    ext z
    constructor
    · rintro ⟨hs, hb, hle⟩
      refine ⟨hs, ?_⟩
      rintro ⟨w, hw, rfl⟩
      exact absurd hle (not_le.mpr hw)
    · rintro ⟨hs, hn⟩
      have hb := A.support_subset j hs
      exact ⟨hs, hb, le_of_not_gt fun hlt => hn ⟨⟨z, hb⟩, hlt, rfl⟩⟩
  rw [e]
  exact hT.inter h₂.isClosed_compl

theorem isClosed_thomOf_image [CompactSpace X] [T2Space X] [T2Space K] (hK : IsClosed K)
    (W : Set (thomRestrictTotal ξ K × X)) (hW : IsCompact W) (hWc : IsClosed W) :
    IsClosed (of (ξ.prodSpace X) '' (Prod.map Subtype.val id '' W)) := by
  let V : Set (E × X) := Prod.map Subtype.val id '' W
  have hres : IsClosed (thomRestrictTotal ξ K) := hK.preimage ξ.projection.continuous
  have hV : IsClosed V :=
    (hres.isClosedEmbedding_subtypeVal.prodMap IsClosedEmbedding.id).isClosedMap _ hWc
  have hpre : of (ξ.prodSpace X) ⁻¹' (of (ξ.prodSpace X) '' V)ᶜ = Vᶜ := by
    rw [preimage_compl, preimage_image_eq _ (isOpenEmbedding_of (ξ.prodSpace X)).injective]
  refine isOpen_compl_iff.mp ⟨show IsOpen (of (ξ.prodSpace X) ⁻¹' _) by
    rw [hpre]
    exact hV.isOpen_compl, fun _ => ?_⟩
  rw [hpre, compl_compl]
  have : CompactSpace W := isCompact_iff_compactSpace.mp hW
  let f : W → K × X := fun p => (thomRestrictProjection ξ K p.1.1, p.1.2)
  have hf : Continuous f := (continuous_thomRestrictProjection.comp
    (continuous_fst.comp continuous_subtype_val)).prodMk
      (continuous_snd.comp continuous_subtype_val)
  have hfp : IsProperMap f := hf.isProperMap
  have hinc : IsProperMap (Prod.map (Subtype.val : K → B) (id : X → X)) :=
    (hK.isClosedEmbedding_subtypeVal.prodMap IsClosedEmbedding.id).isProperMap
  let a : W → V := fun p => ⟨(p.1.1.1, p.1.2), ⟨p.1, p.2, rfl⟩⟩
  have ha : Continuous a := Continuous.subtype_mk
    ((continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).prodMk
      (continuous_snd.comp continuous_subtype_val)) _
  refine isProperMap_of_comp_of_surj ha (continuous_restrict_projection (ξ.prodSpace X) V)
    (hinc.comp hfp) ?_
  rintro ⟨y, hy⟩
  obtain ⟨w, hw, e⟩ := hy
  exact ⟨⟨w, hw⟩, Subtype.ext e⟩

theorem RadialAtlas.coordinate_eq_zero_iff (j : Fin m) (z : thomRestrictTotal ξ K)
    (h : thomRestrictProjection ξ K z ∈ (A.chart j).base)
    (hz : (A.chart j).coordinate z h = 0) :
    z = thomRestrictSection ξ K (thomRestrictProjection ξ K z) := by
  obtain ⟨h', e⟩ := (A.chart j).zero ⟨_, h⟩
  have e₁ := (A.chart j).symm_coordinate z h
  rw [hz, ← e, (A.chart j).equiv.symm_apply_apply] at e₁
  exact e₁.symm

theorem RadialAtlas.exists_somewhere_of_avoids [CompactSpace X] [T2Space X] [T2Space K]
    (hK : IsClosed K) {S : Type*} [TopologicalSpace S] [CompactSpace S]
    (c : C(S, MicrobundleThomSpace (ξ.prodSpace X)))
    (hc : ∀ s (z : thomRestrictTotal ξ K) (x : X), c s = of (ξ.prodSpace X) (z.1, x) →
      z ≠ thomRestrictSection ξ K (thomRestrictProjection ξ K z)) :
    ∃ δ > 0, ∀ s (z : thomRestrictTotal ξ K) (x : X), c s = of (ξ.prodSpace X) (z.1, x) →
      A.Somewhere δ z := by
  let W (n : ℕ) : Set (thomRestrictTotal ξ K × X) :=
    (⋃ j, A.collarPiece j (1 / (n + 1 : ℝ))) ×ˢ univ
  let C (n : ℕ) : Set S := c ⁻¹' (of (ξ.prodSpace X) '' (Prod.map Subtype.val id '' W n))
  have hCc (n : ℕ) : IsClosed (C n) := by
    refine (isClosed_thomOf_image hK (W n) ?_ ?_).preimage c.continuous
    · exact (isCompact_iUnion fun j => A.isCompact_collarPiece j _).prod isCompact_univ
    · exact (isClosed_iUnion_of_finite fun j => A.isClosed_collarPiece j _).prod isClosed_univ
  have hmono : Antitone C := by
    intro a b hab s hs
    obtain ⟨y, ⟨⟨z, x⟩, ⟨hz, -⟩, hy⟩, e⟩ := hs
    refine ⟨y, ⟨⟨z, x⟩, ⟨?_, mem_univ _⟩, hy⟩, e⟩
    obtain ⟨j, hj, hb, hle⟩ := mem_iUnion.mp hz
    refine mem_iUnion.mpr ⟨j, hj, hb, le_trans hle ?_⟩
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hab 1)
  have hmem (n : ℕ) (s : S) (hs : s ∈ C n) : ∃ z x, c s = of (ξ.prodSpace X) (z.1, x) ∧
      ∃ j, z ∈ A.collarPiece j (1 / (n + 1 : ℝ)) := by
    obtain ⟨y, ⟨⟨z, x⟩, ⟨hz, -⟩, hy⟩, e⟩ := hs
    exact ⟨z, x, e.symm.trans (congrArg _ hy.symm), mem_iUnion.mp hz⟩
  have hempty : (univ : Set S) ∩ ⋂ n, C n = ∅ := by
    refine eq_empty_of_forall_notMem fun s hs => ?_
    have h := mem_iInter.mp hs.2
    obtain ⟨z, x, e, -⟩ := hmem 0 s (h 0)
    have hsame (n : ℕ) : ∃ j, z ∈ A.collarPiece j (1 / (n + 1 : ℝ)) := by
      obtain ⟨z', x', e', hj⟩ := hmem n s (h n)
      have h₁ := (isOpenEmbedding_of (ξ.prodSpace X)).injective (e.symm.trans e')
      have h₂ : z = z' := Subtype.ext (Prod.mk.inj h₁).1
      rwa [h₂]
    have hj : ∃ j, ∀ N : ℕ, ∃ n, N ≤ n ∧ z ∈ A.collarPiece j (1 / (n + 1 : ℝ)) := by
      by_contra hcon
      push Not at hcon
      choose N hN using hcon
      obtain ⟨M, hM⟩ := (Set.finite_range N).bddAbove
      obtain ⟨j, hj⟩ := hsame M
      exact hN j M (hM (mem_range_self j)) hj
    obtain ⟨j, hj⟩ := hj
    obtain ⟨n₀, -, -, hb, -⟩ := hj 0
    have h0 : (A.chart j).coordinate z hb = 0 := by
      refine norm_eq_zero.mp (le_antisymm (le_of_forall_pos_lt_add fun ε hε => ?_) (norm_nonneg _))
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
      obtain ⟨n, hn, -, hb', hle⟩ := hj N
      rw [zero_add]
      exact lt_of_le_of_lt (le_trans hle (one_div_le_one_div_of_le (by positivity)
        (show (N : ℝ) + 1 ≤ (n : ℝ) + 1 by exact_mod_cast Nat.add_le_add_right hn 1))) hN
    exact hc s z x e (A.coordinate_eq_zero_iff j z hb h0)
  obtain ⟨n, hn⟩ := isCompact_univ.elim_directed_family_closed C hCc
    (disjoint_iff_inter_eq_empty.mpr hempty) fun a b => ⟨max a b, hmono (le_max_left _ _), hmono (le_max_right _ _)⟩
  refine ⟨1 / (n + 1 : ℝ), by positivity, fun s z x e => ?_⟩
  obtain ⟨j, hj⟩ := A.weight_large (thomRestrictProjection ξ K z)
  have hs : thomRestrictProjection ξ K z ∈ A.support j := by
    by_contra h
    rw [A.weight_zero j _ h] at hj
    have : (0 : ℝ) < m := Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le _) j.isLt)
    exact absurd hj (not_le.mpr (one_div_pos.mpr this))
  have hb := A.support_subset j hs
  refine ⟨j, hs, hb, le_of_not_gt fun hlt => ?_⟩
  have h : s ∈ C n := ⟨_, ⟨(z, x), ⟨mem_iUnion.mpr ⟨j, hs, hb, hlt.le⟩, mem_univ _⟩, rfl⟩, e.symm⟩
  exact Set.disjoint_left.mp hn (mem_univ s) h

theorem RadialAtlas.pushList_section (l : List (Fin m)) (a : ℝ) (b : K) :
    A.pushList l a (thomRestrictSection ξ K b) = thomRestrictSection ξ K b := by
  have hb : thomRestrictProjection ξ K (thomRestrictSection ξ K b) = b :=
    Subtype.ext (ξ.projection_section _)
  induction l with
  | nil => rfl
  | cons j l ih =>
    have h : (A.chart j).push (A.weight j) a (thomRestrictSection ξ K b) =
        thomRestrictSection ξ K b := by
      by_cases hz : thomRestrictProjection ξ K (thomRestrictSection ξ K b) ∈ (A.chart j).base
      · have h₀ : (A.chart j).coordinate (thomRestrictSection ξ K b) hz = 0 := by
          obtain ⟨h', e⟩ := (A.chart j).zero ⟨b, hb ▸ hz⟩
          exact congrArg Prod.snd e
        rw [(A.chart j).push_of_mem _ _ _ hz, h₀, smul_zero, ← h₀, (A.chart j).symm_coordinate]
      · exact dite_eq_right hz
    change A.pushList l a ((A.chart j).push (A.weight j) a (thomRestrictSection ξ K b)) = _
    rw [h, ih]

open Classical in
def RadialAtlas.thomPush (X : Type) [TopologicalSpace X] (a : ℝ)
    (w : MicrobundleThomSpace (ξ.prodSpace X)) : MicrobundleThomSpace (ξ.prodSpace X) :=
  Option.map (fun q : E × X =>
    if h : ξ.projection q.1 ∈ K then
      ((A.pushList (List.finRange m) a ⟨q.1, h⟩).1, q.2)
    else q) w

theorem RadialAtlas.thomPush_of (a : ℝ) (z : thomRestrictTotal ξ K) (x : X) :
    A.thomPush X a (of (ξ.prodSpace X) (z.1, x)) =
      of (ξ.prodSpace X) ((A.pushList (List.finRange m) a z).1, x) := by
  refine congrArg some ?_
  exact dite_eq_left z.2

include A in
theorem RadialAtlas.exists_nullhomotopy [CompactSpace X] [T2Space X] [T2Space K]
    (hK : IsClosed K) (hKcpt : IsCompact K) {S : Type*} [TopologicalSpace S] [CompactSpace S]
    (c : C(S, MicrobundleThomSpace (ξ.prodSpace X)))
    (hcK : ∀ s (q : E × X), c s = of (ξ.prodSpace X) q → ξ.projection q.1 ∈ K)
    (hc : ∀ s (z : thomRestrictTotal ξ K) (x : X), c s = of (ξ.prodSpace X) (z.1, x) →
      z ≠ thomRestrictSection ξ K (thomRestrictProjection ξ K z)) :
    ∃ H : C(I × S, MicrobundleThomSpace (ξ.prodSpace X)), (∀ s, H (0, s) = c s) ∧
      (∀ s, H (1, s) = infinity (ξ.prodSpace X)) ∧
      (∀ t s, c s = infinity (ξ.prodSpace X) → H (t, s) = infinity (ξ.prodSpace X)) ∧
      ∀ t s, H (t, s) ∉ zeroSection (ξ.prodSpace X) := by
  classical
  have hcases (s : S) : c s = infinity (ξ.prodSpace X) ∨
      ∃ z : thomRestrictTotal ξ K, ∃ x : X, c s = of (ξ.prodSpace X) (z.1, x) := by
    rcases h : c s with _ | q
    · exact Or.inl rfl
    · exact Or.inr ⟨⟨q.1, hcK s q h⟩, q.2, rfl⟩
  have hzero (s : S) (a : ℝ) (h : c s = infinity (ξ.prodSpace X)) :
      A.thomPush X a (c s) = infinity (ξ.prodSpace X) := by
    rw [h]
    rfl
  have hstart (s : S) : A.thomPush X 0 (c s) = c s := by
    rcases hcases s with h | ⟨z, x, h⟩
    · rw [hzero s 0 h, h]
    · have e : A.pushList (List.finRange m) 0 z = z := by
        have : ∀ l : List (Fin m), A.pushList l 0 z = z := by
          intro l
          induction l with
          | nil => rfl
          | cons j l ih =>
            have h₀ : (A.chart j).push (A.weight j) 0 z = z := by
              by_cases hz : thomRestrictProjection ξ K z ∈ (A.chart j).base
              · rw [(A.chart j).push_of_mem _ _ _ hz, zero_mul, add_zero, one_smul,
                  (A.chart j).symm_coordinate]
              · exact dite_eq_right hz
            change A.pushList l 0 ((A.chart j).push (A.weight j) 0 z) = z
            rw [h₀, ih]
        exact this _
      rw [h, A.thomPush_of, e]
  let rate (t : I) : ℝ := (t : ℝ) / (1 - t)
  let H : I × S → MicrobundleThomSpace (ξ.prodSpace X) := fun p =>
    if (p.1 : ℝ) < 1 then A.thomPush X (rate p.1) (c p.2) else infinity (ξ.prodSpace X)
  have hrate0 (t : I) (ht : (t : ℝ) < 1) : 0 ≤ rate t :=
    div_nonneg t.2.1 (by linarith)
  have hcontrol (U : Set (MicrobundleThomSpace (ξ.prodSpace X))) (hU : IsOpen U)
      (hinf : infinity (ξ.prodSpace X) ∈ U) :
      let Kc : Set (thomRestrictTotal ξ K × X) :=
        {p | of (ξ.prodSpace X) (p.1.1, p.2) ∉ U}
      IsCompact Kc ∧ IsClosed Kc := by
    intro Kc
    have hcl : IsClosed Kc := by
      have h : Continuous fun p : thomRestrictTotal ξ K × X => of (ξ.prodSpace X) (p.1.1, p.2) :=
        (isOpenEmbedding_of (ξ.prodSpace X)).continuous.comp
          ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
      exact (hU.preimage h).isClosed_compl
    refine ⟨?_, hcl⟩
    have hres : IsClosed (thomRestrictTotal ξ K) := hK.preimage ξ.projection.continuous
    let V : Set (E × X) := (of (ξ.prodSpace X) ⁻¹' U)ᶜ
    have hV : IsProperMap (V.domRestrict (ξ.prodSpace X).projection) := hU.2 hinf
    have hKX : IsCompact (K ×ˢ (univ : Set X)) := hKcpt.prod isCompact_univ
    have h₁ := (hV.isCompact_preimage hKX).image continuous_subtype_val
    have e : Prod.map Subtype.val id '' Kc =
        Subtype.val '' (V.domRestrict (ξ.prodSpace X).projection ⁻¹' (K ×ˢ univ)) := by
      ext q
      constructor
      · rintro ⟨⟨z, x⟩, hp, rfl⟩
        exact ⟨⟨(z.1, x), hp⟩, ⟨z.2, mem_univ _⟩, rfl⟩
      · rintro ⟨⟨q', hq'⟩, hm, rfl⟩
        exact ⟨(⟨q'.1, hm.1⟩, q'.2), hq', rfl⟩
    rw [← e] at h₁
    exact (hres.isClosedEmbedding_subtypeVal.prodMap
      (IsClosedEmbedding.id (X := X))).isEmbedding.isCompact_iff.mpr h₁
  obtain ⟨δ, hδ, hsome⟩ := A.exists_somewhere_of_avoids hK c hc
  have hcont : Continuous H := by
    refine continuous_def.mpr fun U hU => isOpen_iff_mem_nhds.mpr fun ⟨t, s⟩ hts => ?_
    by_cases ht : (t : ℝ) < 1
    · have hIio : IsOpen {p : I × S | (p.1 : ℝ) < 1} :=
        isOpen_lt (continuous_subtype_val.comp continuous_fst) continuous_const
      have hrc : ContinuousOn (fun p : I × S => rate p.1) {p : I × S | (p.1 : ℝ) < 1} := by
        refine ContinuousOn.div (by fun_prop) (by fun_prop) fun p hp => ?_
        exact (sub_pos.mpr hp).ne'
      rcases hcases s with hs | ⟨z, x, hs⟩
      · have hHs : H (t, s) = infinity (ξ.prodSpace X) := (ite_eq_left ht).trans (hzero s _ hs)
        have hinf : infinity (ξ.prodSpace X) ∈ U := hHs ▸ hts
        obtain ⟨hKc, hKcl⟩ := hcontrol U hU hinf
        let a₁ := rate t + 1
        have ha₁ : (0 : ℝ) ≤ a₁ := add_nonneg (hrate0 t ht) zero_le_one
        let D : Set ((thomRestrictTotal ξ K × X) × Icc (0 : ℝ) a₁) :=
          {w | of (ξ.prodSpace X) ((A.pushList (List.finRange m) w.2.1 w.1.1).1, w.1.2) ∉ U}
        have hD : IsClosed D := by
          have h : Continuous fun w : (thomRestrictTotal ξ K × X) × Icc (0 : ℝ) a₁ =>
              of (ξ.prodSpace X) ((A.pushList (List.finRange m) w.2.1 w.1.1).1, w.1.2) := by
            refine (isOpenEmbedding_of (ξ.prodSpace X)).continuous.comp
              (Continuous.prodMk (continuous_subtype_val.comp ?_)
                (continuous_snd.comp continuous_fst))
            exact (A.continuous_pushList continuous_thomRestrictProjection _).comp
              (f := fun w : (thomRestrictTotal ξ K × X) × Icc (0 : ℝ) a₁ =>
                ((⟨w.2.1, w.2.2.1⟩ : {a : ℝ // 0 ≤ a}), w.1.1))
              ((Continuous.subtype_mk (continuous_subtype_val.comp continuous_snd) _).prodMk
                (continuous_fst.comp continuous_fst))
          exact (hU.preimage h).isClosed_compl
        let M : Set (thomRestrictTotal ξ K × X) := Prod.fst '' D
        have hMcl : IsClosed M := isClosedMap_fst_of_compactSpace _ hD
        have hMc : IsCompact M := by
          have : CompactSpace ({p : thomRestrictTotal ξ K × X |
              of (ξ.prodSpace X) (p.1.1, p.2) ∉ U}) := isCompact_iff_compactSpace.mp hKc
          let g : Icc (0 : ℝ) a₁ × {p : thomRestrictTotal ξ K × X |
              of (ξ.prodSpace X) (p.1.1, p.2) ∉ U} → thomRestrictTotal ξ K × X := fun w =>
            (A.unpushList (List.finRange m) w.1.1 w.2.1.1, w.2.1.2)
          have hg : Continuous g := by
            refine Continuous.prodMk ?_ (continuous_snd.comp
              (continuous_subtype_val.comp continuous_snd))
            exact (A.continuous_unpushList continuous_thomRestrictProjection _).comp
              (f := fun w : Icc (0 : ℝ) a₁ × {p : thomRestrictTotal ξ K × X |
                  of (ξ.prodSpace X) (p.1.1, p.2) ∉ U} =>
                ((⟨w.1.1, w.1.2.1⟩ : {a : ℝ // 0 ≤ a}), w.2.1.1))
              ((Continuous.subtype_mk (continuous_subtype_val.comp continuous_fst) _).prodMk
                (continuous_fst.comp (continuous_subtype_val.comp continuous_snd)))
          have e : M = range g := by
            ext p
            constructor
            · rintro ⟨⟨p, a⟩, hp, rfl⟩
              refine ⟨(a, ⟨(A.pushList (List.finRange m) a.1 p.1, p.2), hp⟩), ?_⟩
              exact Prod.ext (A.unpushList_pushList _ a.2.1 _) rfl
            · rintro ⟨⟨a, q, hq⟩, rfl⟩
              refine ⟨((A.unpushList (List.finRange m) a.1 q.1, q.2), a), ?_, rfl⟩
              change of (ξ.prodSpace X) ((A.pushList (List.finRange m) a.1
                (A.unpushList (List.finRange m) a.1 q.1)).1, q.2) ∉ U
              rw [A.pushList_unpushList _ a.2.1]
              exact hq
          rw [e]
          exact isCompact_range hg
        have hN := isClosed_thomOf_image hK M hMc hMcl
        have hsN : c s ∈ (of (ξ.prodSpace X) '' (Prod.map Subtype.val id '' M))ᶜ := by
          rw [hs]
          rintro ⟨y, -, hy⟩
          exact Option.some_ne_none _ hy
        have h₂ : IsOpen {p : I × S | (p.1 : ℝ) < 1 ∧ rate p.1 < a₁} :=
          hrc.isOpen_inter_preimage hIio (isOpen_Iio (a := a₁))
        refine Filter.mem_of_superset (Filter.inter_mem (h₂.mem_nhds
          (show (t, s) ∈ {p : I × S | (p.1 : ℝ) < 1 ∧ rate p.1 < a₁} from
            ⟨ht, lt_add_one _⟩))
          ((hN.isOpen_compl.preimage (c.continuous.comp continuous_snd)).mem_nhds hsN)) ?_
        rintro ⟨t', s'⟩ ⟨⟨ht', ha⟩, hs'⟩
        change H (t', s') ∈ U
        have e : H (t', s') = A.thomPush X (rate t') (c s') := ite_eq_left ht'
        rw [e]
        rcases hcases s' with h | ⟨z, x, h⟩
        · rw [hzero s' _ h]
          exact hinf
        · rw [h, A.thomPush_of]
          by_contra hcon
          refine hs' ⟨(z.1, x), ⟨(z, x), ?_, rfl⟩, h.symm⟩
          exact ⟨((z, x), ⟨rate t', hrate0 t' ht', ha.le⟩), hcon, rfl⟩
      · let S₀ : Set S := c ⁻¹' range (of (ξ.prodSpace X))
        have hS₀ : IsOpen S₀ :=
          (isOpenEmbedding_of (ξ.prodSpace X)).isOpen_range.preimage c.continuous
        let W : Set (I × S) := {p | (p.1 : ℝ) < 1} ∩ Prod.snd ⁻¹' S₀
        have hW : IsOpen W := hIio.inter (hS₀.preimage continuous_snd)
        have htsW : (t, s) ∈ W := ⟨ht, ⟨_, hs.symm⟩⟩
        have hHW : ContinuousOn H W := by
          rw [continuousOn_iff_continuous_domRestrict]
          have hlift (p : W) : ∃ q : thomRestrictTotal ξ K × X,
              of (ξ.prodSpace X) (q.1.1, q.2) = c p.1.2 := by
            obtain ⟨q, hq⟩ := p.2.2
            exact ⟨(⟨q.1, hcK _ q hq.symm⟩, q.2), hq⟩
          choose q hq using hlift
          have hqc : Continuous fun p : W => ((q p).1.1, (q p).2) := by
            refine (isOpenEmbedding_of (ξ.prodSpace X)).isInducing.continuous_iff.mpr ?_
            exact (c.continuous.comp (continuous_snd.comp continuous_subtype_val)).congr
              fun p => (hq p).symm
          have hq₁ : Continuous fun p : W => (q p).1.1 := (continuous_fst.comp hqc :)
          have hq₂ : Continuous fun p : W => (q p).2 := (continuous_snd.comp hqc :)
          have h₁ : Continuous fun p : W => of (ξ.prodSpace X)
              ((A.pushList (List.finRange m) (rate p.1.1) (q p).1).1, (q p).2) := by
            refine (isOpenEmbedding_of (ξ.prodSpace X)).continuous.comp
              (Continuous.prodMk (continuous_subtype_val.comp ?_) hq₂)
            refine (A.continuous_pushList continuous_thomRestrictProjection _).comp
              (f := fun p : W => ((⟨rate p.1.1, hrate0 _ p.2.1⟩ : {a : ℝ // 0 ≤ a}), (q p).1))
              ((Continuous.subtype_mk ?_ _).prodMk (hq₁.subtype_mk _))
            exact hrc.comp_continuous continuous_subtype_val fun p => p.2.1
          refine h₁.congr fun p => ?_
          change _ = H p.1
          have e : H p.1 = A.thomPush X (rate p.1.1) (c p.1.2) := ite_eq_left p.2.1
          rw [e, ← hq p, A.thomPush_of]
        exact (hHW.continuousAt (hW.mem_nhds htsW)).preimage_mem_nhds (hU.mem_nhds hts)
    · have hHs : H (t, s) = infinity (ξ.prodSpace X) := ite_eq_right ht
      have hinf : infinity (ξ.prodSpace X) ∈ U := hHs ▸ hts
      obtain ⟨hKc, -⟩ := hcontrol U hU hinf
      by_cases hm : 0 < m
      swap
      · refine Filter.mem_of_superset Filter.univ_mem fun p _ => ?_
        change H p ∈ U
        have hp : c p.2 = infinity (ξ.prodSpace X) := by
          rcases hcases p.2 with h | ⟨z, x, -⟩
          · exact h
          · obtain ⟨j, -⟩ := A.weight_large (thomRestrictProjection ξ K z)
            exact absurd (lt_of_le_of_lt (Nat.zero_le _) j.isLt) hm
        have e : H p = infinity (ξ.prodSpace X) := by
          change (if (p.1 : ℝ) < 1 then _ else _) = _
          split
          · exact hzero _ _ hp
          · rfl
        rwa [e]
      have hbound (j : Fin m) : ∃ T : ℝ, ∀ p : thomRestrictTotal ξ K × X,
          of (ξ.prodSpace X) (p.1.1, p.2) ∉ U → thomRestrictProjection ξ K p.1 ∈ A.support j →
          ∀ h : thomRestrictProjection ξ K p.1 ∈ (A.chart j).base,
            ‖(A.chart j).coordinate p.1 h‖ < T := by
        let Kj : Set (thomRestrictTotal ξ K × X) :=
          {p | of (ξ.prodSpace X) (p.1.1, p.2) ∉ U} ∩
            (fun p => thomRestrictProjection ξ K p.1) ⁻¹' A.support j
        have hKj : IsCompact Kj := hKc.inter_right
          ((A.isCompact_support j).isClosed.preimage
            (continuous_thomRestrictProjection.comp continuous_fst))
        have : CompactSpace Kj := isCompact_iff_compactSpace.mp hKj
        have hf : Continuous fun p : Kj => ‖((A.chart j).equiv
            ⟨p.1.1, A.support_subset j p.2.2⟩).2‖ :=
          continuous_norm.comp (continuous_snd.comp ((A.chart j).equiv.continuous.comp
            ((continuous_fst.comp continuous_subtype_val).subtype_mk _)))
        obtain ⟨M, hM⟩ := (isCompact_range hf).bddAbove
        refine ⟨M + 1, fun p hp hs h => ?_⟩
        exact lt_of_le_of_lt (hM (mem_range_self (⟨p, hp, hs⟩ : Kj))) (lt_add_one M)
      choose T hT using hbound
      obtain ⟨Tm, hTm⟩ := (Set.finite_range T).bddAbove
      obtain ⟨a₀, ha₀, hfar⟩ := A.exists_far_pushList Tm δ hδ hm
      let t₀ : ℝ := a₀ / (1 + a₀)
      have ht₀ : t₀ < 1 := by
        rw [div_lt_one (by linarith)]
        linarith
      have hnear : {p : I × S | t₀ < (p.1 : ℝ)} ∈ 𝓝 (t, s) := by
        refine (isOpen_lt continuous_const
          (continuous_subtype_val.comp continuous_fst)).mem_nhds ?_
        exact lt_of_lt_of_le ht₀ (not_lt.mp ht)
      refine Filter.mem_of_superset hnear ?_
      rintro ⟨t', s'⟩ (ht' : t₀ < (t' : ℝ))
      change H (t', s') ∈ U
      by_cases h1 : (t' : ℝ) < 1
      swap
      · have e : H (t', s') = infinity (ξ.prodSpace X) := ite_eq_right h1
        rwa [e]
      have e : H (t', s') = A.thomPush X (rate t') (c s') := ite_eq_left h1
      rw [e]
      rcases hcases s' with h | ⟨z, x, h⟩
      · rw [hzero s' _ h]
        exact hinf
      · have ha : a₀ ≤ rate t' := by
          change a₀ ≤ (t' : ℝ) / (1 - t')
          rw [le_div_iff₀ (by linarith)]
          rw [div_lt_iff₀ (by linarith)] at ht'
          nlinarith
        have hf := hfar _ ha z (hsome s' z x h)
        rw [h, A.thomPush_of]
        by_contra hcon
        set w := A.pushList (List.finRange m) (rate t') z
        obtain ⟨j, hj⟩ := A.weight_large (thomRestrictProjection ξ K w)
        have hs : thomRestrictProjection ξ K w ∈ A.support j := by
          by_contra h'
          rw [A.weight_zero j _ h'] at hj
          exact absurd hj (not_le.mpr (one_div_pos.mpr (Nat.cast_pos.mpr hm)))
        have hb := A.support_subset j hs
        have h₁ := hf j hs hb
        have h₂ := hT j (w, x) hcon hs hb
        exact absurd (lt_of_lt_of_le h₂ (le_trans (hTm (mem_range_self j)) h₁)) (lt_irrefl _)
  have havoid (a : ℝ) (ha : 0 ≤ a) (s : S) :
      A.thomPush X a (c s) ∉ zeroSection (ξ.prodSpace X) := by
    rcases hcases s with h | ⟨z, x, h⟩
    · rw [hzero s a h]
      exact infinity_notMem_zeroSection _
    · rw [h, A.thomPush_of]
      rintro ⟨b, hb⟩
      have h₁ := (isOpenEmbedding_of (ξ.prodSpace X)).injective hb
      have h₂ : ξ.sectionMap b.1 = (A.pushList (List.finRange m) a z).1 := congrArg Prod.fst h₁
      have h₃ : b.1 = ξ.projection z.1 := by
        have h₄ := congrArg ξ.projection h₂
        rw [ξ.projection_section] at h₄
        exact h₄.trans (congrArg Subtype.val (A.projection_pushList _ _ _))
      have h₅ : A.pushList (List.finRange m) a z =
          thomRestrictSection ξ K (thomRestrictProjection ξ K z) :=
        Subtype.ext (h₂.symm.trans (congrArg ξ.sectionMap h₃))
      refine hc s z x h ?_
      have h₆ := A.unpushList_pushList (List.finRange m) ha z
      rw [h₅, ← A.pushList_section (List.finRange m) a, A.unpushList_pushList _ ha] at h₆
      exact h₆.symm
  refine ⟨⟨H, hcont⟩, fun s => ?_, fun s => ?_, fun t s h => ?_, fun t s => ?_⟩
  · have e : H (0, s) = A.thomPush X (rate 0) (c s) := ite_eq_left (by simp)
    have e0 : rate 0 = 0 := by simp [rate]
    change H (0, s) = c s
    rw [e, e0, hstart]
  · exact ite_eq_right (by simp)
  · change (if (t : ℝ) < 1 then A.thomPush X (rate t) (c s) else infinity (ξ.prodSpace X)) = _
    split
    · exact hzero _ _ h
    · rfl
  · change (if (t : ℝ) < 1 then A.thomPush X (rate t) (c s) else infinity (ξ.prodSpace X)) ∉ _
    split
    next ht => exact havoid _ (hrate0 t ht) s
    next => exact infinity_notMem_zeroSection _

end Novikov
