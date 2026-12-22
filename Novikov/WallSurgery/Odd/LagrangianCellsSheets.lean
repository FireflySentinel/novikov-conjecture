module

public import Novikov.WallSurgery.Odd.LagrangianCellsModel
public import Novikov.WallSurgery.Odd.TubeSheets

@[expose] public section

noncomputable section

open Set Function Metric Topology
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains

namespace Novikov.WallSurgery.Odd

open Novikov.Wall Novikov.LefschetzDuality
open Novikov.WallSurgery.Normal
open Novikov.WallSurgery.Even (UniversalCover Cover)
open Novikov.SmoothCobordism (HandleSphere)
open Novikov.HomotopySphere.OddSurgery (Ambient)

universe u

section Lift

variable {π : Type} [Group π] {Y : Type*} [TopologicalSpace Y] {M : Type*} [TopologicalSpace M]
  {U : UniversalCover π Y} {φ : C(M, Y)}

theorem exists_smul_eq_of_base_eq (x y : Cover U φ) (h : x.1.1 = y.1.1) : ∃ g : π, g • y = x := by
  have h1 : U.proj x.1.2 = U.proj y.1.2 := by
    rw [← x.2, ← y.2, h]
  obtain ⟨g, hg⟩ := U.isQuotientCoveringMap.apply_eq_iff_mem_orbit.1 h1
  exact ⟨g, Subtype.ext (Prod.ext h.symm hg)⟩

theorem isOpenMap_smul_lift {V : Type*} [TopologicalSpace V] (lam : C(V, Cover U φ))
    (hG : IsOpenEmbedding fun v => (lam v).1.1) (g : π) : IsOpenMap fun v => g • lam v := by
  intro W hW
  refine isOpen_iff_forall_mem_open.2 ?_
  rintro _ ⟨v₀, hv₀, rfl⟩
  have cov : IsCoveringMap U.proj := U.isQuotientCoveringMap.isCoveringMap
  obtain ⟨e, he, hpe⟩ := cov.isLocalHomeomorph (g • (lam v₀).1.2)
  have hsc : Continuous fun v => g • (lam v).1.2 :=
    (continuous_const_smul g).comp
      (continuous_snd.comp (continuous_subtype_val.comp lam.continuous))
  set W' := W ∩ (fun v => g • (lam v).1.2) ⁻¹' e.source with hW'
  have hW'o : IsOpen W' := hW.inter (e.open_source.preimage hsc)
  have hbc : Continuous fun p : Cover U φ => p.1.1 := (Cover.base U φ).continuous
  have hsnd : Continuous fun p : Cover U φ => p.1.2 := (Cover.map U φ).continuous
  refine ⟨{p | p.1.1 ∈ (fun v => (lam v).1.1) '' W' ∧ p.1.2 ∈ e.source}, ?_,
    ((hG.isOpenMap W' hW'o).preimage hbc).inter (e.open_source.preimage hsnd),
    ⟨v₀, ⟨hv₀, he⟩, rfl⟩, he⟩
  rintro p ⟨⟨v, hv, hGv⟩, hp⟩
  refine ⟨v, hv.1, ?_⟩
  have h1 : U.proj p.1.2 = U.proj (g • (lam v).1.2) := by
    rw [U.proj_smul, ← p.2, ← (lam v).2]
    exact congrArg φ hGv.symm
  have h2 : p.1.2 = g • (lam v).1.2 :=
    e.injOn hp hv.2 ((congrFun hpe _).symm.trans (h1.trans (congrFun hpe _)))
  exact Subtype.ext (Prod.ext hGv h2.symm)

end Lift

section Sheets

variable {d k : ℕ} {Y : Type u} [TopologicalSpace Y] {A : Set Y}
  {U : UniversalCover (Multiplicative (Fin d → ℤ)) Y}
  {z : Chains ℤ U.space (2 * k + 1)} {ξ : ProjectionBundle Y} {ι : Type}

local notation "π" => Multiplicative (Fin d → ℤ)

variable {P : DegreeOneNormalMap.{u} (1 : Multiplicative (Fin d → ℤ) →* ℤˣ) U A ξ k z}
  {f : ι → FramedTube U P.map k}

theorem tubeSystem_isOpenEmbedding (hf : P.IsTubeSystem f) (i : ι) :
    IsOpenEmbedding fun p => (f i p).1.1 :=
  (hf.framed i).isSmoothOpenEmbedding.isOpenEmbedding

theorem tubeSystem_base_eq (hf : P.IsTubeSystem f) {i j : ι}
    {p q : HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1))}
    (h : (f i p).1.1 = (f j q).1.1) : i = j ∧ p = q := by
  have hij : i = j := by
    by_contra hne
    exact Set.disjoint_left.1 (hf.disjoint hne) (mem_range_self p) ⟨q, h.symm⟩
  subst hij
  exact ⟨rfl, (tubeSystem_isOpenEmbedding hf i).injective h⟩

variable [TopologicalSpace ι] [DiscreteTopology ι]

variable (P f) in
def tubeSheets : C(((ι × π) × HandleSphere (k + 1)) × Ambient (k + 1), Cover U P.map) :=
  ⟨fun q => q.1.1.2 • f q.1.1.1 (q.1.2, q.2), by
    have h : Continuous fun r : (ι × π) × (HandleSphere (k + 1) × Ambient (k + 1)) =>
        r.1.2 • f r.1.1 r.2 :=
      continuous_prod_of_discrete_left.2 fun d =>
        (continuous_const_smul d.2).comp (f d.1).continuous
    exact h.comp (Homeomorph.prodAssoc (ι × π) (HandleSphere (k + 1)) (Ambient (k + 1))).continuous⟩

theorem injective_tubeSheets (hf : P.IsTubeSystem f) : Injective (tubeSheets P f) := by
  rintro ⟨⟨⟨i, g⟩, s⟩, v⟩ ⟨⟨⟨j, h⟩, t⟩, w⟩ e
  change g • f i (s, v) = h • f j (t, w) at e
  have e₁ := congrArg (fun x : Cover U P.map => x.1.1) e
  obtain ⟨rfl, hp⟩ := tubeSystem_base_eq hf e₁
  obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hp
  have h₂ : g • (f i (s, v)).1.2 = h • (f i (s, v)).1.2 :=
    congrArg (fun x : Cover U P.map => x.1.2) e
  have h₃ : (h⁻¹ * g) • (f i (s, v)).1.2 = (f i (s, v)).1.2 := by
    rw [mul_smul, h₂, inv_smul_smul]
  have h₄ := U.eq_one_of_smul_eq _ _ h₃
  rw [inv_mul_eq_one.1 h₄]

theorem isOpenEmbedding_tubeSheets (hf : P.IsTubeSystem f) : IsOpenEmbedding (tubeSheets P f) := by
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap (tubeSheets P f).continuous
    (injective_tubeSheets hf) fun W hW => ?_
  have e : tubeSheets P f '' W = ⋃ d : ι × π,
      (fun p => d.2 • f d.1 p) '' ((fun p : HandleSphere (k + 1) × Ambient (k + 1) =>
        ((d, p.1), p.2)) ⁻¹' W) := by
    ext x
    rw [mem_iUnion]
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨q.1.1, (q.1.2, q.2), hq, rfl⟩
    · rintro ⟨d, p, hp, rfl⟩
      exact ⟨_, hp, rfl⟩
  rw [e]
  exact isOpen_iUnion fun d => isOpenMap_smul_lift (f d.1) (tubeSystem_isOpenEmbedding hf d.1) d.2 _
    (hW.preimage (by fun_prop))

omit [TopologicalSpace ι] [DiscreteTopology ι] in
variable (P f) in
def coreOff : Set (Cover U P.map) := (Cover.base U P.map ⁻¹' coreUnion f)ᶜ

omit [TopologicalSpace ι] [DiscreteTopology ι] in
theorem isOpen_coreOff [Finite ι] : IsOpen (coreOff P f) := by
  have h : IsCompact (coreUnion f) := by
    refine isCompact_iUnion fun i => isCompact_range ?_
    exact (Cover.base U P.map).continuous.comp
      ((f i).continuous.comp (continuous_id.prodMk continuous_const))
  exact (h.isClosed.preimage (Cover.base U P.map).continuous).isOpen_compl

theorem tubeSheets_mem_coreOff (hf : P.IsTubeSystem f)
    (q : ((ι × π) × HandleSphere (k + 1)) × Ambient (k + 1)) :
    q ∈ tubeSheets P f ⁻¹' coreOff P f ↔ q.2 ≠ 0 := by
  obtain ⟨⟨⟨i, g⟩, s⟩, v⟩ := q
  change (f i (s, v)).1.1 ∉ coreUnion f ↔ v ≠ 0
  refine ⟨fun h hv => h ?_, fun hv => hf.notMem_coreUnion i s hv⟩
  subst hv
  exact mem_iUnion.2 ⟨i, s, rfl⟩

theorem range_tubeSheets_union_coreOff :
    range (tubeSheets P f) ∪ coreOff P f = univ := by
  refine eq_univ_of_forall fun x => ?_
  by_cases hx : x ∈ coreOff P f
  · exact Or.inr hx
  · obtain ⟨i, a, ha⟩ := mem_iUnion.1 (not_not.1 hx)
    obtain ⟨g, hg⟩ := exists_smul_eq_of_base_eq x (f i (a, 0)) ha.symm
    exact Or.inl ⟨(((i, g), a), 0), hg⟩

omit [TopologicalSpace ι] [DiscreteTopology ι] in
theorem exteriorCover_subset_coreOff : exteriorCover P f ⊆ coreOff P f := by
  intro x hx hc
  obtain ⟨i, a, ha⟩ := mem_iUnion.1 hc
  exact hx (mem_iUnion.2 ⟨i, (a, 0), ⟨mem_univ _, mem_ball_self zero_lt_one⟩, ha⟩)

omit [TopologicalSpace ι] [DiscreteTopology ι] in
theorem base_mem_tube_iff (hf : P.IsTubeSystem f) (i : ι)
    (p : HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1)))
    (S : Set (EuclideanSpace ℝ (Fin (k + 1)))) :
    (f i p).1.1 ∈ (⋃ j, tubeInBase P f j '' (univ ×ˢ S)) ↔ p.2 ∈ S := by
  constructor
  · intro h
    obtain ⟨j, q, hq, e⟩ := mem_iUnion.1 h
    obtain ⟨-, rfl⟩ := tubeSystem_base_eq hf (show (f j q).1.1 = (f i p).1.1 from e)
    exact hq.2
  · exact fun h => mem_iUnion.2 ⟨i, p, ⟨mem_univ _, h⟩, rfl⟩

theorem tubeSheets_mem_exteriorCover (hf : P.IsTubeSystem f)
    (q : ((ι × π) × HandleSphere (k + 1)) × Ambient (k + 1)) :
    tubeSheets P f q ∈ exteriorCover P f ↔ 1 ≤ ‖q.2‖ := by
  obtain ⟨⟨⟨i, g⟩, s⟩, v⟩ := q
  change (f i (s, v)).1.1 ∉ removedTubes P f ↔ 1 ≤ ‖v‖
  rw [show (f i (s, v)).1.1 ∈ removedTubes P f ↔ v ∈ ball (0 : Ambient (k + 1)) 1 from
    base_mem_tube_iff hf i (s, v) _, mem_ball_zero_iff, not_lt]

theorem mem_range_tubeSheets_of_base_mem {x : Cover U P.map}
    {S : Set (EuclideanSpace ℝ (Fin (k + 1)))}
    (hx : x.1.1 ∈ ⋃ j, tubeInBase P f j '' (univ ×ˢ S)) :
    ∃ q : ((ι × π) × HandleSphere (k + 1)) × Ambient (k + 1),
      q.2 ∈ S ∧ tubeSheets P f q = x := by
  obtain ⟨i, p, hp, e⟩ := mem_iUnion.1 hx
  obtain ⟨g, hg⟩ := exists_smul_eq_of_base_eq x (f i p) e.symm
  exact ⟨(((i, g), p.1), p.2), hp.2, hg⟩

theorem image_tubeSheets_closedBall (hf : P.IsTubeSystem f) :
    tubeSheets P f '' {q | ‖q.2‖ ≤ 1} = Cover.base U P.map ⁻¹'
      (⋃ j, tubeInBase P f j '' (univ ×ˢ closedBall 0 1)) := by
  refine Subset.antisymm ?_ fun x hx => ?_
  · rintro _ ⟨⟨⟨⟨i, g⟩, s⟩, v⟩, hv, rfl⟩
    exact (base_mem_tube_iff hf i (s, v) _).2 (mem_closedBall_zero_iff.2 hv)
  · obtain ⟨q, hq, e⟩ := mem_range_tubeSheets_of_base_mem (P := P) (f := f) hx
    exact ⟨q, mem_closedBall_zero_iff.1 hq, e⟩

theorem exists_exterior_retraction [Finite ι] (hf : P.IsTubeSystem f) :
    ∃ r : C(coreOff P f, exteriorCover P f),
      r.comp (ContinuousMap.inclusion (exteriorCover_subset_coreOff (P := P) (f := f))) =
        ContinuousMap.id _ ∧
      ((ContinuousMap.inclusion (exteriorCover_subset_coreOff (P := P) (f := f))).comp r).Homotopic
        (ContinuousMap.id _) := by
  classical
  let t := tubeSheets P f
  have ht := isOpenEmbedding_tubeSheets hf
  let h := ht.isEmbedding.toHomeomorph
  have hsymm : ∀ (x : range t), t (h.symm x) = x := fun x =>
    congrArg Subtype.val (h.apply_symm_apply x)
  have hrange : ∀ x : Cover U P.map, x ∉ exteriorCover P f → x ∈ range t := by
    intro x hx
    obtain ⟨q, -, e⟩ := mem_range_tubeSheets_of_base_mem (P := P) (f := f) (not_not.1 hx)
    exact ⟨q, e⟩
  let c : ℝ → Ambient (k + 1) → ℝ := fun s v => (1 - s) + s * ‖v‖⁻¹
  have hc : ∀ (s : unitInterval) (v : Ambient (k + 1)), v ≠ 0 → 0 < c s v := by
    intro s v hv
    have h0 := s.2.1
    have h1 := s.2.2
    have hn : 0 < ‖v‖⁻¹ := inv_pos.2 (norm_pos_iff.2 hv)
    rcases eq_or_lt_of_le h0 with e | e
    · change 0 < (1 - (s : ℝ)) + (s : ℝ) * ‖v‖⁻¹
      rw [← e]
      norm_num
    · exact add_pos_of_nonneg_of_pos (sub_nonneg.2 h1) (mul_pos e hn)
  have hne : ∀ x : coreOff P f, ∀ hx : (x : Cover U P.map) ∈ range t,
      (h.symm ⟨x, hx⟩).2 ≠ 0 := by
    intro x hx
    refine (tubeSheets_mem_coreOff hf _).1 ?_
    change t (h.symm ⟨x, hx⟩) ∈ coreOff P f
    rw [hsymm]
    exact x.2
  have hmem : ∀ (s : unitInterval) (q : ((ι × π) × HandleSphere (k + 1)) × Ambient (k + 1)),
      q.2 ≠ 0 → t (q.1, c s q.2 • q.2) ∈ coreOff P f := fun s q hq =>
    (tubeSheets_mem_coreOff hf _).2 (smul_ne_zero (hc s _ hq).ne' hq)
  let H : unitInterval × coreOff P f → coreOff P f := fun w =>
    if hx : (w.2 : Cover U P.map) ∈ exteriorCover P f then w.2
    else ⟨t ((h.symm ⟨w.2, hrange _ hx⟩).1,
        c w.1 (h.symm ⟨w.2, hrange _ hx⟩).2 • (h.symm ⟨w.2, hrange _ hx⟩).2),
      hmem _ _ (hne _ _)⟩
  let A₁ : Set (unitInterval × coreOff P f) := {w | (w.2 : Cover U P.map) ∈ exteriorCover P f}
  let A₂ : Set (unitInterval × coreOff P f) := {w | (w.2 : Cover U P.map) ∈ t '' {q | ‖q.2‖ ≤ 1}}
  have hsnd : Continuous fun w : unitInterval × coreOff P f => (w.2 : Cover U P.map) :=
    continuous_subtype_val.comp continuous_snd
  have h₁ : IsClosed A₁ := by
    have ho : IsOpen (removedTubes P f) := by
      refine isOpen_iUnion fun i => ?_
      exact (tubeSystem_isOpenEmbedding hf i).isOpenMap _ (isOpen_univ.prod isOpen_ball)
    exact (ho.isClosed_compl.preimage (Cover.base U P.map).continuous).preimage hsnd
  have h₂ : IsClosed A₂ := by
    have hc : IsCompact (⋃ j, tubeInBase P f j '' (univ ×ˢ closedBall 0 1)) :=
      isCompact_iUnion fun j =>
        (isCompact_univ.prod (isCompact_closedBall _ _)).image (tubeInBase P f j).continuous
    have h' : IsClosed (t '' {q | ‖q.2‖ ≤ 1}) := by
      rw [image_tubeSheets_closedBall hf]
      exact hc.isClosed.preimage (Cover.base U P.map).continuous
    exact h'.preimage hsnd
  have hcover : A₁ ∪ A₂ = univ := by
    refine eq_univ_of_forall fun w => ?_
    by_cases hx : (w.2 : Cover U P.map) ∈ exteriorCover P f
    · exact Or.inl hx
    · obtain ⟨q, hq, e⟩ := mem_range_tubeSheets_of_base_mem (P := P) (f := f) (not_not.1 hx)
      exact Or.inr ⟨q, (mem_ball_zero_iff.1 hq).le, e⟩
  have hA₂ : ∀ w ∈ A₂, (w.2 : Cover U P.map) ∈ range t := fun w hw => image_subset_range _ _ hw
  have hfix : ∀ (s : unitInterval) (q : ((ι × π) × HandleSphere (k + 1)) × Ambient (k + 1)),
      ‖q.2‖ = 1 → c s q.2 • q.2 = q.2 := by
    intro s q hq
    have e : c s q.2 = 1 := by
      change (1 - (s : ℝ)) + (s : ℝ) * ‖q.2‖⁻¹ = 1
      rw [hq, inv_one, mul_one, sub_add_cancel]
    rw [e, one_smul]
  have c₁ : ContinuousOn H A₁ := by
    refine continuous_snd.continuousOn.congr fun w hw => ?_
    exact dite_eq_left hw
  have c₂ : ContinuousOn H A₂ := by
    rw [continuousOn_iff_continuous_domRestrict]
    let q : A₂ → ((ι × π) × HandleSphere (k + 1)) × Ambient (k + 1) := fun w =>
      h.symm ⟨w.1.2, hA₂ _ w.2⟩
    have hq : Continuous q := h.symm.continuous.comp
      ((hsnd.comp continuous_subtype_val).subtype_mk _)
    have hq0 : ∀ w, (q w).2 ≠ 0 := fun w => hne _ _
    have hcont : Continuous fun w : A₂ => c w.1.1 (q w).2 := by
      refine (continuous_const.sub (continuous_subtype_val.comp
        (continuous_fst.comp continuous_subtype_val))).add
        ((continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).mul ?_)
      exact (continuous_snd.comp hq).norm.inv₀ fun w => norm_ne_zero_iff.2 (hq0 w)
    have hg : Continuous fun w : A₂ => (⟨t ((q w).1, c w.1.1 (q w).2 • (q w).2),
        hmem _ _ (hq0 w)⟩ : coreOff P f) :=
      (t.continuous.comp ((continuous_fst.comp hq).prodMk
        (hcont.smul (continuous_snd.comp hq)))).subtype_mk _
    refine hg.congr fun w => ?_
    change _ = H w.1
    by_cases hx : (w.1.2 : Cover U P.map) ∈ exteriorCover P f
    · refine Eq.trans ?_ (dite_eq_left hx).symm
      refine Subtype.ext ?_
      have hx' : t (q w) = w.1.2 := hsymm _
      have hle : ‖(q w).2‖ ≤ 1 := by
        obtain ⟨p, hp, e⟩ := w.2
        rwa [show q w = p from ht.injective (hx'.trans e.symm)]
      have hge : 1 ≤ ‖(q w).2‖ := (tubeSheets_mem_exteriorCover hf _).1 (hx' ▸ hx)
      change t ((q w).1, c w.1.1 (q w).2 • (q w).2) = w.1.2
      rw [hfix _ _ (le_antisymm hle hge)]
      exact hx'
    · exact (Eq.symm (show H w.1 = ⟨t ((h.symm ⟨w.1.2, hrange _ hx⟩).1,
          c w.1.1 (h.symm ⟨w.1.2, hrange _ hx⟩).2 • (h.symm ⟨w.1.2, hrange _ hx⟩).2),
          hmem _ _ (hne _ _)⟩ from dite_eq_right hx))
  have hH : Continuous H :=
    continuousOn_univ.1 (hcover ▸ c₁.union_of_isClosed c₂ h₁ h₂)
  have hH0 : ∀ x, H (0, x) = x := by
    intro x
    by_cases hx : (x : Cover U P.map) ∈ exteriorCover P f
    · exact dite_eq_left hx
    · refine (dite_eq_right hx).trans (Subtype.ext ?_)
      have e : c (0 : unitInterval) (h.symm ⟨x, hrange _ hx⟩).2 = 1 := by
        change (1 - (0 : ℝ)) + (0 : ℝ) * ‖_‖⁻¹ = 1
        rw [sub_zero, zero_mul, add_zero]
      change t (_, c (0 : unitInterval) _ • _) = x
      rw [e, one_smul]
      exact hsymm _
  have hH1 : ∀ x, (H (1, x) : Cover U P.map) ∈ exteriorCover P f := by
    intro x
    by_cases hx : (x : Cover U P.map) ∈ exteriorCover P f
    · have e : H (1, x) = x := dite_eq_left hx
      rw [e]
      exact hx
    · have e : H (1, x) = ⟨t ((h.symm ⟨x, hrange _ hx⟩).1,
          c (1 : unitInterval) (h.symm ⟨x, hrange _ hx⟩).2 • (h.symm ⟨x, hrange _ hx⟩).2),
          hmem _ _ (hne _ _)⟩ := dite_eq_right hx
      rw [e]
      refine (tubeSheets_mem_exteriorCover hf _).2 (le_of_eq ?_)
      have hv := hne x (hrange _ hx)
      have e' : c (1 : unitInterval) (h.symm ⟨x, hrange _ hx⟩).2 =
          ‖(h.symm ⟨x, hrange _ hx⟩).2‖⁻¹ := by
        change (1 - (1 : ℝ)) + (1 : ℝ) * ‖_‖⁻¹ = _
        rw [sub_self, one_mul, zero_add]
      change 1 = ‖c (1 : unitInterval) _ • _‖
      rw [e', norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hv)]
  refine ⟨⟨fun x => ⟨H (1, x), hH1 x⟩, ?_⟩, ?_, ?_⟩
  · exact (continuous_subtype_val.comp
      (hH.comp (continuous_const.prodMk continuous_id))).subtype_mk _
  · refine ContinuousMap.ext fun x => Subtype.ext ?_
    have e : H (1, ContinuousMap.inclusion (exteriorCover_subset_coreOff (P := P) (f := f)) x) =
        ContinuousMap.inclusion (exteriorCover_subset_coreOff (P := P) (f := f)) x := dite_eq_left x.2
    change (H (1, ContinuousMap.inclusion
      (exteriorCover_subset_coreOff (P := P) (f := f)) x) : Cover U P.map) = x
    exact congrArg Subtype.val e
  · exact ContinuousMap.Homotopic.symm ⟨{
      toFun := H
      continuous_toFun := hH
      map_zero_left := hH0
      map_one_left := fun _ => Subtype.ext rfl }⟩

theorem exists_exterior_of_coreOff [Finite ι] (hf : P.IsTubeSystem f) {n : ℕ}
    {u : Chains ℤ (Cover U P.map) (n + 1)} (hu : u ∈ supportedIn ℤ (coreOff P f) (n + 1))
    (hbu : boundary ℤ n u ∈ supportedIn ℤ (exteriorCover P f) n) :
    ∃ e ∈ supportedIn ℤ (exteriorCover P f) (n + 1),
      ∃ w : Chains ℤ (Cover U P.map) (n + 1 + 1), u = e + boundary ℤ (n + 1) w := by
  obtain ⟨r, hr, hr'⟩ := exists_exterior_retraction hf
  let j := ContinuousMap.inclusion (exteriorCover_subset_coreOff (P := P) (f := f))
  have hbij : ∀ m, Bijective (Homology.map ℤ j m) := fun m =>
    Homology.quasiIso_of_homotopy_inverse ℤ j r (hr ▸ ContinuousMap.Homotopic.refl _) hr' m
  let iU := Chains.inclusion (coreOff P f)
  let iE := Chains.inclusion (exteriorCover P f)
  obtain ⟨v, hv⟩ := exists_chain_of_mem_supportedIn _ hu
  obtain ⟨c, hc⟩ := exists_chain_of_mem_supportedIn _ hbu
  have hij : ∀ m (a : Chains ℤ (exteriorCover P f) m),
      push ℤ iU m (push ℤ j m a) = push ℤ iE m a := by
    intro m a
    rw [push_comp]
    rfl
  have hbv : boundary ℤ n v = push ℤ j n c := by
    refine push_injective iU Subtype.val_injective n ?_
    rw [hij, push_boundary, hv, hc]
  have hcc : c ∈ (singularComplex ℤ (exteriorCover P f)).cycles n := by
    refine mem_cycles_of_push (f := iE) Subtype.val_injective ?_
    rw [hc]
    exact (singularComplex ℤ _).d_mem_cycles n u
  obtain ⟨e, he⟩ := exists_boundary_of_injective j (hbij n).1 hcc hbv
  have hz : v - push ℤ j (n + 1) e ∈ (singularComplex ℤ (coreOff P f)).cycles (n + 1) := by
    refine (OAI.Topology.SingularHomology.Complex.mem_cycles_succ _ _ _).2 ?_
    change boundary ℤ n (v - push ℤ j (n + 1) e) = 0
    rw [map_sub, ← push_boundary, he, hbv, sub_self]
  obtain ⟨a, -, w, hw⟩ := exists_add_boundary_of_surjective j (hbij (n + 1)).2 hz
  refine ⟨push ℤ iE (n + 1) (e + a), push_inclusion_mem_supportedIn _ _ _,
    push ℤ iU (n + 1 + 1) w, ?_⟩
  have hv' : v = push ℤ j (n + 1) (e + a) + boundary ℤ (n + 1) w := by
    refine (show v = (v - push ℤ j (n + 1) e) + push ℤ j (n + 1) e by abel).trans ?_
    refine (congrArg (fun y => y + push ℤ j (n + 1) e) hw).trans ?_
    rw [map_add]
    abel
  rw [← hv, ← hij, ← push_boundary, ← map_add]
  exact congrArg (push ℤ iU (n + 1)) hv'

end Sheets

section Coefficients

variable {π : Type} [Monoid π] {ι : Type} [DecidableEq ι]

def tubeCoefficients : (ι × π →₀ ℤ) →+ (ι → MonoidAlgebra ℤ π) :=
  Finsupp.liftAddHom fun d => (AddMonoidHom.single (fun _ : ι => MonoidAlgebra ℤ π) d.1).comp
    (AddMonoidHom.mk' (MonoidAlgebra.single d.2) fun a b => MonoidAlgebra.single_add d.2 a b)

theorem tubeCoefficients_single (d : ι × π) (m : ℤ) :
    tubeCoefficients (Finsupp.single d m) = Pi.single d.1 (MonoidAlgebra.single d.2 m) :=
  Finsupp.liftAddHom_apply_single _ _ _

theorem sum_tubeCoefficients_smul [Fintype ι] {M : Type*} [AddCommGroup M]
    [Module (MonoidAlgebra ℤ π) M] (D : ι → M) (n : ι × π →₀ ℤ) :
    ∑ i, tubeCoefficients n i • D i =
      n.sum fun d m => m • (MonoidAlgebra.single d.2 1 : MonoidAlgebra ℤ π) • D d.1 := by
  induction n using Finsupp.induction_linear with
  | zero =>
    rw [map_zero, Finsupp.sum_zero_index]
    exact Finset.sum_eq_zero fun i _ => zero_smul _ _
  | add a b ha hb =>
    rw [map_add, Finsupp.sum_add_index'
      (h := fun (d : ι × π) (m : ℤ) => m • (MonoidAlgebra.single d.2 1 : MonoidAlgebra ℤ π) • D d.1)
      (fun _ => zero_smul ℤ _) (fun _ _ _ => add_smul _ _ _),
      ← ha, ← hb, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => add_smul _ _ _
  | single d m =>
    rw [tubeCoefficients_single, Finsupp.sum_single_index (a := d) (b := m)
      (h := fun (d : ι × π) (m : ℤ) => m • (MonoidAlgebra.single d.2 1 : MonoidAlgebra ℤ π) • D d.1)
      (zero_smul ℤ _), Finset.sum_eq_single d.1]
    · rw [Pi.single_eq_same, ← smul_assoc, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
    · intro i _ hi
      rw [Pi.single_eq_of_ne hi, zero_smul]
    · exact fun h => absurd (Finset.mem_univ _) h

theorem surjective_tubeCoefficients [Finite ι] :
    Surjective (tubeCoefficients (π := π) (ι := ι)) := by
  have := Fintype.ofFinite ι
  intro a
  have h : ∀ (i : ι) (y : MonoidAlgebra ℤ π),
      Pi.single i y ∈ (tubeCoefficients (π := π) (ι := ι)).range := by
    intro i y
    induction y using MonoidAlgebra.induction_linear with
    | zero =>
      rw [Pi.single_zero]
      exact zero_mem _
    | add b c hb hc =>
      rw [Pi.single_add]
      exact add_mem hb hc
    | single g m => exact ⟨Finsupp.single (i, g) m, tubeCoefficients_single _ _⟩
  change a ∈ (tubeCoefficients (π := π) (ι := ι)).range
  rw [← Finset.univ_sum_single a]
  exact sum_mem fun i _ => h i (a i)

end Coefficients

section Action

variable {π : Type} [CommGroup π] {Y : Type*} [TopologicalSpace Y] {M : Type u} [TopologicalSpace M]
  {U : UniversalCover π Y} {φ : C(M, Y)} {k : ℕ}

theorem cycleClass_smul_cover (a : MonoidAlgebra ℤ π) {b : Chains ℤ (Cover U φ) k}
    (hb : b ∈ (singularComplex ℤ (Cover U φ)).cycles k) (c : Chains ℤ (Cover U φ) k)
    (hc : c = (Novikov.WallSurgery.Even.toEquivariant π (Cover U φ) k).symm
      (a • Novikov.WallSurgery.Even.toEquivariant π (Cover U φ) k b)) :
    ∃ h : c ∈ (singularComplex ℤ (Cover U φ)).cycles k,
      (singularComplex ℤ (Cover U φ)).cycleClass c h =
        Novikov.WallSurgery.Even.inversion (1 : π →* ℤˣ) a •
          (singularComplex ℤ (Cover U φ)).cycleClass b hb := by
  induction a using MonoidAlgebra.induction_linear generalizing c with
  | zero =>
    rw [zero_smul, map_zero] at hc
    subst hc
    refine ⟨zero_mem _, ?_⟩
    rw [map_zero, zero_smul]
    exact ((singularComplex ℤ (Cover U φ)).cycleClass_eq_zero_iff _).2 (zero_mem _)
  | add x y hx hy =>
    rw [add_smul, map_add] at hc
    obtain ⟨cx, ex⟩ := hx _ rfl
    obtain ⟨cy, ey⟩ := hy _ rfl
    subst hc
    refine ⟨add_mem cx cy, ?_⟩
    rw [map_add, add_smul, ← ex, ← ey]
    exact (singularComplex ℤ (Cover U φ)).cycleClass_add cx cy
  | single g n =>
    have e : c = n • push ℤ (LefschetzDuality.translate π g) k b := by
      rw [hc, Novikov.WallSurgery.Even.single_smul_chains]
      rfl
    have hg : push ℤ (LefschetzDuality.translate π g) k b ∈
        (singularComplex ℤ (Cover U φ)).cycles k :=
      (inducedMap ℤ (LefschetzDuality.translate π g)).maps_cycles hb
    subst e
    refine ⟨zsmul_mem hg n, ?_⟩
    have h₁ : Novikov.WallSurgery.Even.inversion (1 : π →* ℤˣ) (MonoidAlgebra.single g n) •
        (singularComplex ℤ (Cover U φ)).cycleClass b hb =
        n • Novikov.WallSurgery.Even.deckAction U φ k g
          ((singularComplex ℤ (Cover U φ)).cycleClass b hb) := by
      have e₁ : (MonoidAlgebra.single g n : MonoidAlgebra ℤ π) =
          n • MonoidAlgebra.single g 1 := by
        rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
      rw [e₁, map_zsmul, smul_assoc, Novikov.WallSurgery.Even.inversion_single,
        op_single_smul, one_smul, inv_inv]
    have h₂ : Novikov.WallSurgery.Even.deckAction U φ k g
        ((singularComplex ℤ (Cover U φ)).cycleClass b hb) =
        (singularComplex ℤ (Cover U φ)).cycleClass _ hg :=
      ChainMap.homologyMap_cycleClass (inducedMap ℤ (LefschetzDuality.translate π g)) hb
    rw [h₁, h₂]
    exact (singularComplex ℤ (Cover U φ)).cycleClass_smul n hg

end Action

end Novikov.WallSurgery.Odd
