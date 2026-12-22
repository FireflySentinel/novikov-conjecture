module

public import Novikov.Fibering.ChapterII.Nilpotent
public import Novikov.HomotopySphere.EvenSurgery.Hurewicz
public import Novikov.LefschetzDuality.Collar
public import Mathlib.Analysis.Convex.Contractible

@[expose] public section

noncomputable section

open Set Function Topology OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
  OAI.Topology.SingularHomology.Endpoints
open Novikov.SmoothCobordism Novikov.LefschetzDuality
open scoped Manifold ContDiff unitInterval

namespace Novikov.Fibering.ChapterII

theorem exists_boundary_eq_of_simplyConnected {X : Type} [TopologicalSpace X]
    [SimplyConnectedSpace X] (z : Chains ℤ X 1) (hz : boundary ℤ 0 z = 0) :
    ∃ d : Chains ℤ X 2, boundary ℤ 1 d = z := by
  obtain ⟨y⟩ := (inferInstance : Nonempty X)
  have h : Subsingleton (Homology ℤ X 1) := by
    refine Novikov.HomotopySphere.EvenSurgery.subsingleton_homology_of_vanishes y 2 (fun i hi => ?_) 0
      (by omega)
    match i, hi with
    | 0, _ => exact OAI.Topology.HomotopyGroup.Hurewicz.LowDegree.vanishes_zero
    | 1, _ => exact OAI.Topology.HomotopyGroup.Hurewicz.LowDegree.vanishes_one
  have hc : z ∈ (singularComplex ℤ X).cycles 1 := hz
  exact ((singularComplex ℤ X).cycleClass_eq_zero_iff hc).1 (Subsingleton.elim _ _)

variable {X : Type} [TopologicalSpace X] {A : Set X}

theorem exists_boundary_add_eq {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = univ)
    (z : Chains ℤ X 1) (hz : boundary ℤ 0 z = 0) (hzU : z ∈ supportedIn ℤ U 1)
    (hb : ∃ d : Chains ℤ X 2, boundary ℤ 1 d = z) :
    ∃ cU cV : Chains ℤ X 2, cU ∈ supportedIn ℤ U 2 ∧ cV ∈ supportedIn ℤ V 2 ∧
      boundary ℤ 1 cU + boundary ℤ 1 cV = z := by
  have key (w : (singularComplex ℤ X).M 1) (hw : w ∈ (singularComplex ℤ X).cycles 1)
      (hwU : w ∈ (supportedComplex ℤ U).chains 1)
      (hwb : (singularComplex ℤ X).cycleClass w hw = 0) :
      ∃ cU ∈ (supportedComplex ℤ U).chains 2, ∃ cV ∈ (supportedComplex ℤ V).chains 2,
        (singularComplex ℤ X).d 1 cU + (singularComplex ℤ X).d 1 cV = w := by
    let D := (Excision.smallComplex ℤ U V).complex
    have hws : w ∈ (Excision.smallComplex ℤ U V).chains 1 := Submodule.mem_sup_left hwU
    have hwc : (⟨w, hws⟩ : D.M 1) ∈ D.cycles 1 := Subtype.ext hw
    have h0 : D.cycleClass (⟨w, hws⟩ : D.M 1) hwc = 0 := by
      refine (Excision.quasiIso_of_cover ℤ hU hV hUV 1).1 ?_
      rw [map_zero]
      exact ((Excision.smallComplex ℤ U V).inclusion.homologyMap_cycleClass hwc).trans hwb
    obtain ⟨c, hc⟩ := (D.cycleClass_eq_zero_iff hwc).1 h0
    obtain ⟨cU, hcU, cV, hcV, hsum⟩ := Submodule.mem_sup.1 c.2
    refine ⟨cU, hcU, cV, hcV, ?_⟩
    exact (map_add ((singularComplex ℤ X).d 1) cU cV).symm.trans
      ((congrArg ((singularComplex ℤ X).d 1) hsum).trans (congrArg Subtype.val hc))
  have hzc : z ∈ (singularComplex ℤ X).cycles 1 := hz
  obtain ⟨cU, hcU, cV, hcV, h⟩ := key z hzc hzU
    (((singularComplex ℤ X).cycleClass_eq_zero_iff hzc).2 hb)
  exact ⟨cU, cV, hcU, hcV, h⟩

theorem exists_push_inclusion_eq {n : ℕ} {c : Chains ℤ X n} (hc : c ∈ supportedIn ℤ A n) :
    ∃ c₀ : Chains ℤ A n, push ℤ (Chains.inclusion A) n c₀ = c := by
  have h : (supportedIn ℤ (univ : Set A) n).map (push ℤ (Chains.inclusion A) n) =
      supportedIn ℤ A n := by
    rw [map_supportedIn ℤ (Chains.inclusion A) (n := n) IsInducing.subtypeVal]
    exact congrArg (fun S => supportedIn ℤ S n) (by
      change Subtype.val '' (univ : Set A) = A
      rw [image_univ, Subtype.range_coe])
  rw [← h] at hc
  obtain ⟨c₀, -, h₀⟩ := hc
  exact ⟨c₀, h₀⟩

theorem subsingleton_relative_zero [PathConnectedSpace X] (hA : A.Nonempty) :
    Subsingleton ((Relative.complex ℤ A).Homology 0) := by
  obtain ⟨a, ha⟩ := hA
  refine subsingleton_of_forall_eq 0 fun x => ?_
  obtain ⟨z, hz, rfl⟩ := (Relative.complex ℤ A).exists_representative 0 x
  obtain ⟨c, rfl⟩ : ∃ c : Chains ℤ X 0, Submodule.Quotient.mk c = z :=
    Submodule.Quotient.mk_surjective (supportedIn ℤ A 0) z
  refine ((Relative.complex ℤ A).cycleClass_eq_zero_iff hz).2
    ⟨Submodule.Quotient.mk (pathLift ℤ a c), ?_⟩
  refine (Submodule.Quotient.eq (supportedIn ℤ A 0)).2 ?_
  change boundary ℤ 0 (pathLift ℤ a c) - c ∈ supportedIn ℤ A 0
  rw [boundary_pathLift, sub_sub_cancel_left]
  refine Submodule.neg_mem _ (Submodule.smul_mem _ _ ?_)
  exact generator_mem_supported fun _ => ha

theorem subsingleton_relative_one [SimplyConnectedSpace X] [PathConnectedSpace A] :
    Subsingleton ((Relative.complex ℤ A).Homology 1) := by
  refine subsingleton_of_forall_eq 0 fun x => ?_
  obtain ⟨z, hz, rfl⟩ := (Relative.complex ℤ A).exists_representative 1 x
  obtain ⟨c, rfl⟩ : ∃ c : Chains ℤ X 1, Submodule.Quotient.mk c = z :=
    Submodule.Quotient.mk_surjective (supportedIn ℤ A 1) z
  have hc : boundary ℤ 0 c ∈ supportedIn ℤ A 0 := (Submodule.Quotient.mk_eq_zero _).1 hz
  obtain ⟨c₀, h₀⟩ := exists_push_inclusion_eq hc
  obtain ⟨a⟩ := (inferInstance : Nonempty A)
  have ha : augment ℤ c₀ = 0 := by
    rw [← augment_push ℤ (Chains.inclusion A), h₀, augment_boundary]
  let d₀ := pathLift ℤ a c₀
  have hd₀ : boundary ℤ 0 d₀ = c₀ := by
    rw [boundary_pathLift, ha, zero_smul, sub_zero]
  let d := push ℤ (Chains.inclusion A) 1 d₀
  have hd : d ∈ supportedIn ℤ A 1 :=
    push_supportedIn ℤ (Chains.inclusion A) (A := univ) (fun y _ => y.2) 1
      (mem_supportedIn_univ d₀)
  have hcyc : boundary ℤ 0 (c - d) = 0 := by
    rw [map_sub, ← push_boundary, hd₀, h₀, sub_self]
  obtain ⟨e, he⟩ := exists_boundary_eq_of_simplyConnected (c - d) hcyc
  refine ((Relative.complex ℤ A).cycleClass_eq_zero_iff hz).2 ⟨Submodule.Quotient.mk e, ?_⟩
  refine (Submodule.Quotient.eq (supportedIn ℤ A 1)).2 ?_
  change boundary ℤ 1 e - c ∈ supportedIn ℤ A 1
  rw [he, sub_sub_cancel_left]
  exact Submodule.neg_mem _ hd

end Novikov.Fibering.ChapterII

namespace Novikov.Fibering.Splitting

open Novikov.Fibering.ChapterII

variable {k : ℕ} {M : CompactManifold.{0} (manifoldModel (k + 1))} {f : C(M, Circle)}
  {B : CompactManifold.{0} (closedModel k)} {β : BoundaryParametrization B M}
  {C : CircleCover f} (S : Splitting β C)

theorem pathConnectedSpace_below [SimplyConnectedSpace S.fibre] :
    PathConnectedSpace S.below := by
  obtain ⟨y⟩ := (inferInstance : Nonempty S.fibre)
  have hy : (y : C.total) ∈ S.below := le_of_eq y.2
  refine isPathConnected_iff_pathConnectedSpace.1 ⟨y, hy, fun {x} hx => JoinedIn.symm ?_⟩
  let γ : Path x (y : C.total) := PathConnectedSpace.somePath x y
  let h : unitInterval → ℝ := fun t => S.height (γ t)
  have hh : Continuous h := S.height.continuous.comp γ.continuous
  let T : Set unitInterval := h ⁻¹' {0}
  have hT : IsClosed T := isClosed_singleton.preimage hh
  have h1 : (1 : unitInterval) ∈ T := by
    change S.height (γ 1) = 0
    rw [γ.target]
    exact y.2
  obtain ⟨t₀, ht₀, hmin⟩ := hT.isCompact.exists_isLeast ⟨1, h1⟩
  have hle (t : unitInterval) (ht : t ≤ t₀) : h t ≤ 0 := by
    by_contra hpos
    push Not at hpos
    have h0 : h 0 ≤ 0 := by
      change S.height (γ 0) ≤ 0
      rw [γ.source]
      exact hx
    obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc (show (0 : unitInterval) ≤ t from t.2.1)
      hh.continuousOn ⟨h0, hpos.le⟩
    have h2 : t = t₀ := le_antisymm ht ((hmin hs0).trans hs.2)
    rw [h2] at hpos
    exact hpos.ne' ht₀
  have hj : JoinedIn S.fibre (γ t₀) (y : C.total) :=
    (isPathConnected_iff_pathConnectedSpace (F := S.fibre)).2 inferInstance |>.joinedIn _ ht₀ _ y.2
  refine JoinedIn.trans ?_ (hj.mono fun z hz => le_of_eq hz)
  have hc : Continuous fun s : unitInterval => γ (min s t₀) :=
    γ.continuous.comp (continuous_id.min continuous_const)
  refine ⟨⟨⟨fun s => γ (min s t₀), hc⟩, ?_, ?_⟩, fun s => hle _ (min_le_right _ _)⟩
  · change γ (min 0 t₀) = x
    rw [min_eq_left (show (0 : unitInterval) ≤ t₀ from t₀.2.1), γ.source]
  · change γ (min 1 t₀) = γ t₀
    rw [min_eq_right (show t₀ ≤ (1 : unitInterval) from t₀.2.2)]

theorem exists_boundary_eq_below [SimplyConnectedSpace S.fibre]
    (col : Collar (Subtype.val ⁻¹' S.fibre : Set S.above))
    (z : Chains ℤ C.total 1) (hz : z ∈ supportedIn ℤ S.below 1) (hz0 : boundary ℤ 0 z = 0) :
    ∃ d ∈ supportedIn ℤ S.below 2, boundary ℤ 1 d = z := by
  let emb : S.fibre → (Subtype.val ⁻¹' S.fibre : Set S.above) := fun x =>
    ⟨⟨x.1, le_of_eq x.2.symm⟩, x.2⟩
  have hemb : Continuous emb :=
    (continuous_subtype_val.subtype_mk _).subtype_mk _
  let K : S.fibre × unitInterval → C.total := fun p => (col.map (emb p.1, p.2)).1
  have habove : IsClosed S.above := isClosed_le continuous_const S.height.continuous
  have hfibre : IsClosed S.fibre := isClosed_eq S.height.continuous continuous_const
  let e : S.fibre ≃ₜ (Subtype.val ⁻¹' S.fibre : Set S.above) :=
    { toFun := emb
      invFun := fun a => ⟨a.1.1, a.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := hemb
      continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
  have hK : IsClosedEmbedding K :=
    habove.isClosedEmbedding_subtypeVal.comp
      (col.closedEmbedding.comp
        (e.prodCongr (Homeomorph.refl unitInterval)).isClosedEmbedding)
  have hK0 (x : S.fibre) : K (x, 0) = x.1 := congrArg Subtype.val (col.zero (emb x))
  have hKpos (p : S.fibre × unitInterval) : 0 ≤ S.height (K p) := (col.map (emb p.1, p.2)).2
  have hKzero (p : S.fibre × unitInterval) : S.height (K p) = 0 ↔ p.2 = 0 :=
    col.mem_iff (emb p.1, p.2)
  let U : Set C.total := S.below ∪ K '' {p | (p.2 : ℝ) < 1}
  let V : Set C.total := {x | 0 < S.height x}
  have hV : IsOpen V := isOpen_lt continuous_const S.height.continuous
  have hU : IsOpen U := by
    have h1 : Uᶜ = Subtype.val '' (col.map '' {p | (p.2 : ℝ) < 1})ᶜ := by
      ext x
      constructor
      · intro hx
        have hx0 : ¬ S.height x ≤ 0 := fun h => hx (Or.inl h)
        have hxa : x ∈ S.above := (not_le.1 hx0).le
        refine ⟨⟨x, hxa⟩, ?_, rfl⟩
        rintro ⟨⟨a, s⟩, hs, h2⟩
        refine hx (Or.inr ⟨(e.symm a, s), hs, ?_⟩)
        change (col.map (e (e.symm a), s)).1 = x
        rw [e.apply_symm_apply, h2]
      · rintro ⟨y, hy, rfl⟩ (h2 | ⟨p, hp, h2⟩)
        · have h3 : S.height y.1 = 0 := le_antisymm h2 y.2
          refine hy ⟨(⟨y, h3⟩, 0), show ((0 : unitInterval) : ℝ) < 1 by norm_num, ?_⟩
          exact col.zero ⟨y, h3⟩
        · exact hy ⟨(emb p.1, p.2), hp, Subtype.ext h2⟩
    rw [← isClosed_compl_iff, h1]
    exact habove.isClosedEmbedding_subtypeVal.isClosedMap _ col.open_initial.isClosed_compl
  have hUV : U ∪ V = univ := eq_univ_of_forall fun x => by
    rcases le_or_gt (S.height x) 0 with h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inr h
  let J : S.fibre × Ioo (0 : ℝ) 1 → C.total := fun p =>
    K (p.1, ⟨p.2.1, p.2.2.1.le, p.2.2.2.le⟩)
  have hJ : IsEmbedding J := by
    have h1 : IsEmbedding fun s : Ioo (0 : ℝ) 1 =>
        (⟨s.1, s.2.1.le, s.2.2.le⟩ : unitInterval) :=
      IsEmbedding.inclusion Ioo_subset_Icc_self
    exact hK.isEmbedding.comp (IsEmbedding.id.prodMap h1)
  have hrange : range J = U ∩ V := by
    ext x
    constructor
    · rintro ⟨p, rfl⟩
      refine ⟨Or.inr ⟨(p.1, ⟨p.2.1, p.2.2.1.le, p.2.2.2.le⟩), p.2.2.2, rfl⟩, ?_⟩
      refine lt_of_le_of_ne (hKpos _) fun h => ?_
      have h2 := (hKzero _).1 h.symm
      exact p.2.2.1.ne' (congrArg Subtype.val h2)
    · rintro ⟨h1 | ⟨p, hp, rfl⟩, h2⟩
      · exact absurd (show S.height x ≤ 0 from h1) (not_le.2 h2)
      · have h0 : (0 : ℝ) < p.2 := by
          refine lt_of_le_of_ne p.2.2.1 fun h => ?_
          have h3 : p.2 = 0 := Subtype.ext h.symm
          exact h2.ne' ((hKzero p).2 h3)
        exact ⟨(p.1, ⟨p.2, h0, hp⟩), rfl⟩
  have hsc : SimplyConnectedSpace (U ∩ V : Set C.total) := by
    have : ContractibleSpace (Ioo (0 : ℝ) 1) :=
      (convex_Ioo (0 : ℝ) 1).contractibleSpace (nonempty_Ioo.2 zero_lt_one)
    have h1 : SimplyConnectedSpace (S.fibre × Ioo (0 : ℝ) 1) := by
      obtain ⟨u⟩ := ContractibleSpace.hequiv_unit (Ioo (0 : ℝ) 1)
      exact (((ContinuousMap.HomotopyEquiv.refl S.fibre).prodCongr u).trans
        (Homeomorph.prodUnique S.fibre Unit).toHomotopyEquiv).simplyConnectedSpace
    exact ((hJ.toHomeomorph.trans (Homeomorph.setCongr hrange)).symm.toHomotopyEquiv
      ).simplyConnectedSpace
  have hzU : z ∈ supportedIn ℤ U 1 := supportedComplex_mono subset_union_left 1 hz
  obtain ⟨cU, cV, hcU, hcV, hcz⟩ :=
    exists_boundary_add_eq hU hV hUV z hz0 hzU (exists_boundary_eq_of_simplyConnected z hz0)
  have hcVU : boundary ℤ 1 cV ∈ supportedIn ℤ U 1 := by
    have h1 : boundary ℤ 1 cV = z - boundary ℤ 1 cU := eq_sub_of_add_eq' hcz
    rw [h1]
    exact Submodule.sub_mem _ hzU ((supportedComplex ℤ U).d_mem hcU)
  have hcVV : boundary ℤ 1 cV ∈ supportedIn ℤ V 1 := (supportedComplex ℤ V).d_mem hcV
  have hcI : boundary ℤ 1 cV ∈ supportedIn ℤ (U ∩ V) 1 := by
    change _ ∈ (supportedComplex ℤ (U ∩ V)).chains 1
    rw [supportedComplex_inter]
    exact ⟨hcVU, hcVV⟩
  obtain ⟨y₀, hy₀⟩ := exists_push_inclusion_eq hcI
  have hy0 : boundary ℤ 0 y₀ = 0 := by
    refine injective_push ℤ (Chains.inclusion (U ∩ V)) Subtype.val_injective 0 ?_
    rw [push_boundary, hy₀, map_zero]
    exact (singularComplex ℤ C.total).d_mem_cycles 1 cV
  obtain ⟨d₀, hd₀⟩ := exists_boundary_eq_of_simplyConnected y₀ hy0
  let d₁ := push ℤ (Chains.inclusion (U ∩ V)) 2 d₀
  have hd₁ : d₁ ∈ supportedIn ℤ U 2 :=
    push_supportedIn ℤ (Chains.inclusion (U ∩ V)) (A := univ) (fun y _ => y.2.1) 2
      (mem_supportedIn_univ d₀)
  have htot : boundary ℤ 1 (cU + d₁) = z := by
    rw [map_add, ← push_boundary, hd₀, hy₀, hcz]
  obtain ⟨w, hw⟩ := exists_push_inclusion_eq (Submodule.add_mem _ hcU hd₁)
  obtain ⟨z₀, hz₀⟩ := exists_push_inclusion_eq hz
  classical
  let r₀ : C.total → C.total := fun x =>
    if S.height x ≤ 0 then x else
      if h : x ∈ range K then (h.choose.1 : C.total) else x
  have hr₀b (x : C.total) (hx : x ∈ S.below) : r₀ x = x := ite_eq_left hx
  have hr₀K (p : S.fibre × unitInterval) : r₀ (K p) = p.1.1 := by
    by_cases h : S.height (K p) ≤ 0
    · have h2 : p.2 = 0 := (hKzero p).1 (le_antisymm h (hKpos p))
      rw [hr₀b _ h]
      exact (congrArg K (Prod.ext rfl h2 : p = (p.1, 0))).trans (hK0 p.1)
    · have h3 : K p ∈ range K := mem_range_self p
      have h4 : h3.choose = p := hK.injective h3.choose_spec
      simp only [r₀, ite_eq_right h, dite_eq_left h3, h4]
  have hr₀c : ContinuousOn r₀ U := by
    have h1 : ContinuousOn r₀ S.below :=
      continuousOn_id.congr fun x hx => hr₀b x hx
    have h2 : ContinuousOn r₀ (range K) := by
      rw [continuousOn_iff_continuous_domRestrict]
      let h := hK.isEmbedding.toHomeomorph
      have he : (range K).domRestrict r₀ = fun x => ((h.symm x).1 : C.total) := by
        funext x
        have hx : K (h.symm x) = x.1 := congrArg Subtype.val (h.apply_symm_apply x)
        change r₀ x.1 = _
        rw [← hx, hr₀K]
      rw [he]
      exact continuous_subtype_val.comp (continuous_fst.comp h.symm.continuous)
    have h3 := h1.union_of_isClosed h2
      (isClosed_le S.height.continuous continuous_const) hK.isClosed_range
    refine h3.mono ?_
    rintro x (hx | ⟨p, -, rfl⟩)
    · exact Or.inl hx
    · exact Or.inr (mem_range_self p)
  have hr₀m (x : C.total) (hx : x ∈ U) : r₀ x ∈ S.below := by
    rcases hx with hx | ⟨p, -, rfl⟩
    · rw [hr₀b x hx]
      exact hx
    · rw [hr₀K]
      exact le_of_eq p.1.2
  let r : C(U, C.total) := ⟨fun x => r₀ x.1,
    continuousOn_iff_continuous_domRestrict.1 hr₀c⟩
  let i : C(S.below, U) := ⟨fun x => ⟨x.1, Or.inl x.2⟩, continuous_subtype_val.subtype_mk _⟩
  have hri : r.comp i = Chains.inclusion S.below :=
    ContinuousMap.ext fun x => hr₀b x.1 x.2
  have hiz : (Chains.inclusion U).comp i = Chains.inclusion S.below := rfl
  have hwz : boundary ℤ 1 w = push ℤ i 1 z₀ := by
    refine injective_push ℤ (Chains.inclusion U) Subtype.val_injective 1 ?_
    rw [push_boundary, hw, htot]
    refine (hz₀.symm.trans ?_).trans (push_comp ℤ i (Chains.inclusion U) 1 z₀).symm
    rw [hiz]
  refine ⟨push ℤ r 2 w, push_supportedIn ℤ r (A := univ) (fun y _ => hr₀m y.1 y.2) 2
    (mem_supportedIn_univ w), ?_⟩
  rw [← push_boundary, hwz]
  refine (push_comp ℤ i r 1 z₀).trans ?_
  rw [hri, hz₀]

theorem surjective_phi_two [SimplyConnectedSpace S.fibre]
    (col : Collar (Subtype.val ⁻¹' S.fibre : Set S.above)) : Surjective (S.phi 2) := by
  intro x
  let D := Relative.complex ℤ S.below
  let T : ChainMap D D :=
    Relative.inducedMap ℤ S.below S.below (translate C.group C.tinv) S.mapsTo_below
  obtain ⟨z, hz, rfl⟩ := D.exists_representative 2 x
  obtain ⟨c, rfl⟩ : ∃ c : Chains ℤ C.total 2, Submodule.Quotient.mk c = z :=
    Submodule.Quotient.mk_surjective (supportedIn ℤ S.below 2) z
  have hc : boundary ℤ 1 c ∈ supportedIn ℤ S.below 1 := (Submodule.Quotient.mk_eq_zero _).1 hz
  obtain ⟨d, hd, hdc⟩ := S.exists_boundary_eq_below col (boundary ℤ 1 c) hc
    ((singularComplex ℤ C.total).d_mem_cycles 1 c)
  let w := c - d
  have hw : boundary ℤ 1 w = 0 := by rw [map_sub, hdc, sub_self]
  let y := push ℤ (translate C.group C.t) 2 w
  have hy : boundary ℤ 1 y = 0 := by rw [← push_boundary, hw, map_zero]
  have hyc : (Submodule.Quotient.mk y : D.M 2) ∈ D.cycles 2 := by
    change (Submodule.Quotient.mk (boundary ℤ 1 y) : D.M 1) = 0
    rw [hy]
    rfl
  refine ⟨D.cycleClass (n := 2) (Submodule.Quotient.mk y : D.M 2) hyc, ?_⟩
  refine (T.homologyMap_cycleClass hyc).trans ?_
  have key (a b : D.M 2) (ha : a ∈ D.cycles 2) (hb : b ∈ D.cycles 2) (hab : a = b) :
      D.cycleClass a ha = D.cycleClass b hb := by
    subst hab
    rfl
  refine key _ _ (T.maps_cycles hyc) hz ?_
  have hty : push ℤ (translate C.group C.tinv) 2 y = w := by
    have h1 : (translate C.group C.tinv).comp (translate C.group C.t) =
        ContinuousMap.id C.total := ContinuousMap.ext fun a => by
      change C.tinv • C.t • a = a
      rw [← mul_smul, mul_eq_one_comm.1 C.t_mul_tinv, one_smul]
    refine (push_comp ℤ (translate C.group C.t) (translate C.group C.tinv) 2 w).trans ?_
    rw [h1, push_id]
  have h3 : (Submodule.Quotient.mk (push ℤ (translate C.group C.tinv) 2 y) :
      Chains ℤ C.total 2 ⧸ supportedIn ℤ S.below 2) = Submodule.Quotient.mk c := by
    rw [hty]
    refine (Submodule.Quotient.eq (supportedIn ℤ S.below 2)).2 ?_
    change c - d - c ∈ _
    rw [sub_sub_cancel_left]
    exact Submodule.neg_mem _ hd
  exact h3

theorem isConnected_two_of_collar (h : SimplyConnectedSpace S.fibre)
    (col : Collar (Subtype.val ⁻¹' S.fibre : Set S.above))
    (hfin : S.IsConnected 1 → Module.Finite C.Ring (S.HBelow 2)) : S.IsConnected 2 := by
  have := S.pathConnectedSpace_below
  have hne : (S.below : Set C.total).Nonempty := by
    obtain ⟨y⟩ := (inferInstance : Nonempty S.fibre)
    exact ⟨y.1, le_of_eq y.2⟩
  have h1 : S.IsConnected 1 := by
    refine ⟨h, fun i hi => ?_⟩
    match i, hi with
    | 0, _ => exact subsingleton_relative_zero hne
    | 1, _ => exact subsingleton_relative_one
  refine ⟨h, fun i hi => ?_⟩
  rcases Nat.lt_or_eq_of_le hi with hi' | rfl
  · exact h1.vanishing i (by omega)
  have := hfin h1
  obtain ⟨m, hm⟩ := S.exists_iterate_phi_eq_zero_of_finite 2
  refine subsingleton_of_forall_eq 0 fun x => ?_
  obtain ⟨y, rfl⟩ := (S.surjective_phi_two col).iterate m x
  exact hm y

end Novikov.Fibering.Splitting
