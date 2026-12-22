module

public import Novikov.Fibering.Splitting
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Topology.Homotopy.LocallyContractible
public import Mathlib.Topology.Subpath

@[expose] public section

noncomputable section

open Set Function Topology TopologicalSpace Filter unitInterval
open Novikov.SmoothCobordism
open scoped Manifold ContDiff

namespace Novikov.Fibering

universe u

section UniversalCover

variable {X : Type u} [TopologicalSpace X]

lemma quotient_symm_symm {x y : X} (p : Path.Homotopic.Quotient x y) : p.symm.symm = p := by
  induction p using Path.Homotopic.Quotient.ind with
  | mk p =>
    rw [← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.mk_symm, Path.symm_symm]

lemma quotient_symm_comp {x y z : X} (p : Path.Homotopic.Quotient x y)
    (q : Path.Homotopic.Quotient y z) : (p.trans q).symm = q.symm.trans p.symm := by
  induction p using Path.Homotopic.Quotient.ind with
  | mk p =>
    induction q using Path.Homotopic.Quotient.ind with
    | mk q =>
      rw [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_symm,
        ← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.mk_symm,
        ← Path.Homotopic.Quotient.mk_trans, Path.trans_symm]

lemma quotient_refl_symm (x : X) :
    (Path.Homotopic.Quotient.refl x).symm = .refl x := by
  rw [← Path.Homotopic.Quotient.mk_refl, ← Path.Homotopic.Quotient.mk_symm, Path.refl_symm]

structure IsGoodSet (V : Set X) : Prop where
  isOpen : IsOpen V
  isPathConnected : IsPathConnected V
  homotopic : ∀ (x y : X) (p q : Path x y), range p ⊆ V → range q ⊆ V → p.Homotopic q

lemma exists_isGoodSet_subset [StronglyLocallyContractibleSpace X] {U : Set X} (hU : IsOpen U)
    {x : X} (hx : x ∈ U) : ∃ V : Set X, IsGoodSet V ∧ x ∈ V ∧ V ⊆ U := by
  obtain ⟨s, ⟨hs, hc, hsU⟩, -⟩ :=
    (contractible_subset_basis hU hx).mem_iff.mp (univ_mem : (univ : Set X) ∈ 𝓝 x)
  have hxs : x ∈ interior s := mem_interior_iff_mem_nhds.mpr hs
  have hV : pathComponentIn (interior s) x ⊆ s :=
    pathComponentIn_subset.trans interior_subset
  refine ⟨pathComponentIn (interior s) x,
    ⟨isOpen_interior.pathComponentIn x, isPathConnected_pathComponentIn hxs, ?_⟩,
    mem_pathComponentIn_self hxs, hV.trans hsU⟩
  intro a b p q hp hq
  have ha : a ∈ s := hV (hp ⟨0, p.source⟩)
  have hb : b ∈ s := hV (hp ⟨1, p.target⟩)
  let p' : Path (⟨a, ha⟩ : s) ⟨b, hb⟩ :=
    { toFun t := ⟨p t, hV (hp (mem_range_self t))⟩
      continuous_toFun := p.continuous.subtype_mk _
      source' := Subtype.ext p.source
      target' := Subtype.ext p.target }
  let q' : Path (⟨a, ha⟩ : s) ⟨b, hb⟩ :=
    { toFun t := ⟨q t, hV (hq (mem_range_self t))⟩
      continuous_toFun := q.continuous.subtype_mk _
      source' := Subtype.ext q.source
      target' := Subtype.ext q.target }
  exact (SimplyConnectedSpace.paths_homotopic p' q').map ⟨Subtype.val, continuous_subtype_val⟩

class HasGoodSets (X : Type*) [TopologicalSpace X] : Prop where
  exists_isGoodSet_subset : ∀ {U : Set X}, IsOpen U → ∀ {x : X}, x ∈ U →
    ∃ V : Set X, IsGoodSet V ∧ x ∈ V ∧ V ⊆ U

instance hasGoodSets_of_stronglyLocallyContractible [StronglyLocallyContractibleSpace X] :
    HasGoodSets X :=
  ⟨fun hU _ hx => exists_isGoodSet_subset hU hx⟩

variable (x₀ : X)

abbrev PathCover : Type u := Σ y : X, Path.Homotopic.Quotient x₀ y

variable {x₀}

def sheet (V : Set X) {y : X} (α : Path.Homotopic.Quotient x₀ y) : Set (PathCover x₀) :=
  {a | ∃ β : Path y a.1, range β ⊆ V ∧ a.2 = α.trans (.mk β)}

instance : TopologicalSpace (PathCover x₀) :=
  generateFrom {S | ∃ (V : Set X) (y : X) (α : Path.Homotopic.Quotient x₀ y),
    IsGoodSet V ∧ y ∈ V ∧ S = sheet V α}

lemma isOpen_sheet {V : Set X} (hV : IsGoodSet V) {y : X} (hy : y ∈ V)
    (α : Path.Homotopic.Quotient x₀ y) : IsOpen (sheet V α) :=
  isOpen_generateFrom_of_mem ⟨V, y, α, hV, hy, rfl⟩

lemma mem_sheet_self {V : Set X} {y : X} (hy : y ∈ V) (α : Path.Homotopic.Quotient x₀ y) :
    (⟨y, α⟩ : PathCover x₀) ∈ sheet V α := by
  refine ⟨Path.refl y, ?_, ?_⟩
  · rw [Path.refl_range]
    exact singleton_subset_iff.mpr hy
  · exact (Path.Homotopic.Quotient.trans_refl α).symm

lemma sheet_subset {V W : Set X} (hVW : V ⊆ W) {y : X} {α : Path.Homotopic.Quotient x₀ y}
    {a : PathCover x₀} (ha : a ∈ sheet W α) : sheet V a.2 ⊆ sheet W α ∨ a.1 ∉ W := by
  obtain ⟨β, hβ, e⟩ := ha
  refine .inl fun b ⟨γ, hγ, e'⟩ => ⟨β.trans γ, ?_, ?_⟩
  · rw [Path.trans_range]
    exact union_subset hβ (hγ.trans hVW)
  · rw [e', e, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.trans_assoc]

lemma fst_mem_of_mem_sheet {V : Set X} {y : X} {α : Path.Homotopic.Quotient x₀ y}
    {a : PathCover x₀} (ha : a ∈ sheet V α) : a.1 ∈ V := by
  obtain ⟨β, hβ, -⟩ := ha
  exact hβ ⟨1, β.target⟩

variable [HasGoodSets X]

lemma isTopologicalBasis_sheet :
    IsTopologicalBasis {S : Set (PathCover x₀) |
      ∃ (V : Set X) (y : X) (α : Path.Homotopic.Quotient x₀ y),
        IsGoodSet V ∧ y ∈ V ∧ S = sheet V α} := by
  refine ⟨?_, ?_, rfl⟩
  · rintro _ ⟨V₁, y₁, α₁, h₁, -, rfl⟩ _ ⟨V₂, y₂, α₂, h₂, -, rfl⟩ a ⟨ha₁, ha₂⟩
    obtain ⟨V, hV, haV, hsub⟩ := HasGoodSets.exists_isGoodSet_subset (h₁.isOpen.inter h₂.isOpen)
      ⟨fst_mem_of_mem_sheet ha₁, fst_mem_of_mem_sheet ha₂⟩
    refine ⟨sheet V a.2, ⟨V, a.1, a.2, hV, haV, rfl⟩, mem_sheet_self haV a.2,
      subset_inter ?_ ?_⟩
    · exact (sheet_subset (hsub.trans inter_subset_left) ha₁).resolve_right
        fun h => h (fst_mem_of_mem_sheet ha₁)
    · exact (sheet_subset (hsub.trans inter_subset_right) ha₂).resolve_right
        fun h => h (fst_mem_of_mem_sheet ha₂)
  · refine eq_univ_of_forall fun a => ?_
    obtain ⟨V, hV, haV, -⟩ := HasGoodSets.exists_isGoodSet_subset isOpen_univ (mem_univ a.1)
    exact ⟨sheet V a.2, ⟨V, a.1, a.2, hV, haV, rfl⟩, mem_sheet_self haV a.2⟩

lemma continuous_fst_pathCover : Continuous fun a : PathCover x₀ => a.1 := by
  refine continuous_def.mpr fun U hU => isOpen_iff_forall_mem_open.mpr fun a ha => ?_
  obtain ⟨V, hV, haV, hsub⟩ := HasGoodSets.exists_isGoodSet_subset hU ha
  exact ⟨sheet V a.2, fun b hb => hsub (fst_mem_of_mem_sheet hb), isOpen_sheet hV haV a.2,
    mem_sheet_self haV a.2⟩

lemma isOpenMap_fst_pathCover : IsOpenMap fun a : PathCover x₀ => a.1 := by
  refine isTopologicalBasis_sheet.isOpenMap_iff.mpr ?_
  rintro _ ⟨V, y, α, hV, hy, rfl⟩
  have : (fun a : PathCover x₀ => a.1) '' sheet V α = V := by
    refine Subset.antisymm (image_subset_iff.mpr fun a ha => fst_mem_of_mem_sheet ha)
      fun z hz => ?_
    have hj := hV.isPathConnected.joinedIn y hy z hz
    exact ⟨⟨z, α.trans (.mk hj.somePath)⟩,
      ⟨hj.somePath, range_subset_iff.mpr hj.somePath_mem, rfl⟩, rfl⟩
  rw [this]
  exact hV.isOpen

instance : SMul (FundamentalGroup X x₀) (PathCover x₀) :=
  ⟨fun g a => ⟨a.1, (FundamentalGroup.toPath g).symm.trans a.2⟩⟩

omit [HasGoodSets X] in
lemma pathCover_smul (g : FundamentalGroup X x₀) (a : PathCover x₀) :
    g • a = ⟨a.1, (FundamentalGroup.toPath g).symm.trans a.2⟩ := rfl

instance : MulAction (FundamentalGroup X x₀) (PathCover x₀) where
  one_smul a := by
    refine Sigma.ext rfl (heq_of_eq ?_)
    change (Path.Homotopic.Quotient.refl x₀).symm.trans a.2 = a.2
    rw [quotient_refl_symm, Path.Homotopic.Quotient.refl_trans]
  mul_smul g h a := by
    refine Sigma.ext rfl (heq_of_eq ?_)
    change (Path.Homotopic.Quotient.trans (FundamentalGroup.toPath h)
      (FundamentalGroup.toPath g)).symm.trans a.2 =
        (FundamentalGroup.toPath g).symm.trans
          ((FundamentalGroup.toPath h).symm.trans a.2)
    rw [quotient_symm_comp, Path.Homotopic.Quotient.trans_assoc]

omit [HasGoodSets X] in
lemma smul_mem_sheet {V : Set X} {y : X} {α : Path.Homotopic.Quotient x₀ y}
    (g : FundamentalGroup X x₀) {a : PathCover x₀} (ha : a ∈ sheet V α) :
    g • a ∈ sheet V ((FundamentalGroup.toPath g).symm.trans α) := by
  obtain ⟨β, hβ, e⟩ := ha
  refine ⟨β, hβ, ?_⟩
  change (FundamentalGroup.toPath g).symm.trans a.2 = _
  rw [e, Path.Homotopic.Quotient.trans_assoc]

instance : ContinuousConstSMul (FundamentalGroup X x₀) (PathCover x₀) := by
  refine ⟨fun g => isTopologicalBasis_sheet.continuous_iff.mpr ?_⟩
  rintro _ ⟨V, y, α, hV, hy, rfl⟩
  refine isOpen_iff_forall_mem_open.mpr fun a ha => ?_
  obtain ⟨W, hW, haW, hsub⟩ := HasGoodSets.exists_isGoodSet_subset hV.isOpen
    (fst_mem_of_mem_sheet ha)
  refine ⟨sheet W a.2, fun b hb => ?_, isOpen_sheet hW haW a.2, mem_sheet_self haW a.2⟩
  have h1 := smul_mem_sheet g hb
  have h2 : sheet W (g • a).2 ⊆ sheet V α :=
    (sheet_subset hsub ha).resolve_right fun h => h (fst_mem_of_mem_sheet ha)
  exact h2 h1

lemma isQuotientCoveringMap_pathCover [PathConnectedSpace X] :
    IsQuotientCoveringMap (fun a : PathCover x₀ => a.1) (FundamentalGroup X x₀) where
  toIsQuotientMap := isOpenMap_fst_pathCover.isQuotientMap continuous_fst_pathCover
    fun y => ⟨⟨y, .mk (PathConnectedSpace.somePath x₀ y)⟩, rfl⟩
  continuous_const_smul := continuous_const_smul
  apply_eq_iff_mem_orbit := by
    rintro ⟨y, α⟩ ⟨z, β⟩
    constructor
    · rintro (rfl : y = z)
      refine ⟨FundamentalGroup.fromPath (β.trans α.symm), ?_⟩
      refine Sigma.ext rfl (heq_of_eq ?_)
      change (β.trans α.symm).symm.trans β = α
      rw [quotient_symm_comp, quotient_symm_symm,
        Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
        Path.Homotopic.Quotient.trans_refl]
    · rintro ⟨g, hg⟩
      exact (congrArg Sigma.fst hg).symm
  disjoint a := by
    obtain ⟨V, hV, haV, -⟩ := HasGoodSets.exists_isGoodSet_subset isOpen_univ (mem_univ a.1)
    refine ⟨sheet V a.2, (isOpen_sheet hV haV a.2).mem_nhds (mem_sheet_self haV a.2), ?_⟩
    rintro g ⟨_, ⟨b, hb, rfl⟩, hgb⟩
    obtain ⟨β, hβ, e⟩ := hb
    obtain ⟨γ, hγ, e'⟩ := hgb
    have hβγ : Path.Homotopic.Quotient.mk β = .mk γ :=
      Path.Homotopic.Quotient.eq.mpr (hV.homotopic _ _ β γ hβ hγ)
    have key : (FundamentalGroup.toPath g).symm.trans (a.2.trans (.mk β)) =
        a.2.trans (.mk β) := by
      rw [← e]
      refine Eq.trans (show _ = a.2.trans (.mk γ) from e') ?_
      rw [← hβγ, e]
    have h1 := congrArg (fun p => (p.trans (Path.Homotopic.Quotient.mk β).symm).trans a.2.symm) key
    simp only [Path.Homotopic.Quotient.trans_assoc] at h1
    rw [← Path.Homotopic.Quotient.trans_assoc (.mk β), Path.Homotopic.Quotient.trans_symm,
      Path.Homotopic.Quotient.refl_trans, Path.Homotopic.Quotient.trans_symm,
      Path.Homotopic.Quotient.trans_refl] at h1
    have h2 : FundamentalGroup.toPath g = .refl x₀ := by
      have h3 := congrArg Path.Homotopic.Quotient.symm h1
      rwa [quotient_symm_symm, quotient_refl_symm] at h3
    exact congrArg FundamentalGroup.fromPath h2

def initialPath {y : X} (γ : Path x₀ y) (t : I) : Path x₀ (γ t) :=
  (γ.subpath 0 t).cast γ.source.symm rfl

omit [HasGoodSets X] in
lemma mk_initialPath {y : X} (γ : Path x₀ y) (s t : I) :
    Path.Homotopic.Quotient.mk (initialPath γ t) =
      (Path.Homotopic.Quotient.mk (initialPath γ s)).trans (.mk (γ.subpath s t)) := by
  rw [← Path.Homotopic.Quotient.mk_trans]
  refine (Path.Homotopic.Quotient.eq.mpr ?_).symm
  have h : (γ.subpath 0 s).trans (γ.subpath s t) |>.Homotopic (γ.subpath 0 t) :=
    ⟨Path.Homotopy.subpathTransSubpath γ 0 s t⟩
  have e : (initialPath γ s).trans (γ.subpath s t) =
      ((γ.subpath 0 s).trans (γ.subpath s t)).cast γ.source.symm rfl := by
    ext r
    rfl
  rw [e]
  exact h.pathCast _ _

def canonicalLift {y : X} (γ : Path x₀ y) : C(I, PathCover x₀) := by
  refine ⟨fun t => ⟨γ t, .mk (initialPath γ t)⟩, ?_⟩
  refine continuous_iff_continuousAt.mpr fun s => ?_
  refine (isTopologicalBasis_sheet.nhds_hasBasis.tendsto_right_iff).mpr ?_
  rintro _ ⟨⟨V, z, α, hV, hz, rfl⟩, hs⟩
  obtain ⟨W, hW, hsW, hsub⟩ := HasGoodSets.exists_isGoodSet_subset hV.isOpen
    (fst_mem_of_mem_sheet hs)
  have hsheet : sheet W (Path.Homotopic.Quotient.mk (initialPath γ s)) ⊆ sheet V α :=
    (sheet_subset hsub hs).resolve_right fun h => h (fst_mem_of_mem_sheet hs)
  obtain ⟨J, hJ, hsJ, hJc⟩ : ∃ J : Set I, J ∈ 𝓝 s ∧ J ⊆ γ ⁻¹' W ∧ OrdConnected J := by
    obtain ⟨l, r, hs, hsub⟩ :=
      mem_nhds_iff_exists_Ioo_subset.mp (show
        Subtype.val '' (γ ⁻¹' W) ∪ Iio 0 ∪ Ioi 1 ∈ 𝓝 (s : ℝ) by
          have hopen : IsOpen (γ ⁻¹' W) := hW.isOpen.preimage γ.continuous
          obtain ⟨O, hO, hOe⟩ := isOpen_induced_iff.mp hopen
          refine mem_of_superset (hO.mem_nhds (show (s : ℝ) ∈ O by
            change s ∈ Subtype.val ⁻¹' O
            rw [hOe]
            exact hsW)) fun x hx => ?_
          rcases lt_or_ge x 0 with h0 | h0
          · exact .inl (.inr h0)
          rcases le_or_gt x 1 with h1 | h1
          · refine .inl (.inl ⟨⟨x, h0, h1⟩, ?_, rfl⟩)
            rw [← hOe]
            exact hx
          · exact .inr h1)
    refine ⟨Subtype.val ⁻¹' Ioo l r, continuous_subtype_val.continuousAt.preimage_mem_nhds
      (Ioo_mem_nhds hs.1 hs.2), fun t ht => ?_, ?_⟩
    · rcases hsub ht with (⟨u, hu, e⟩ | h) | h
      · exact Subtype.ext e ▸ hu
      · exact absurd t.2.1 (not_le.mpr h)
      · exact absurd t.2.2 (not_le.mpr h)
    · exact (ordConnected_Ioo (a := l) (b := r)).preimage_mono (Subtype.mono_coe _)
  filter_upwards [hJ] with t ht
  refine hsheet ⟨γ.subpath s t, ?_, mk_initialPath γ s t⟩
  rw [Path.range_subpath]
  exact image_subset_iff.mpr ((hJc.uIcc_subset (mem_of_mem_nhds hJ) ht).trans hsJ)

omit [HasGoodSets X] in
lemma initialPath_zero_eq {y : X} (γ : Path x₀ y) :
    (⟨γ 0, .mk (initialPath γ 0)⟩ : PathCover x₀) = ⟨x₀, .refl x₀⟩ := by
  have key : ∀ (z : X) (h : z = x₀) (p : Path x₀ z), (∀ t, p t = x₀) →
      (⟨z, .mk p⟩ : PathCover x₀) = ⟨x₀, .refl x₀⟩ := by
    rintro z rfl p hp
    have : p = Path.refl z := Path.ext (funext hp)
    rw [this]
    rfl
  refine key _ γ.source _ fun t => ?_
  change γ.subpath 0 0 t = x₀
  rw [Path.subpath_self]
  exact γ.source

omit [HasGoodSets X] in
lemma initialPath_one_eq {y : X} (γ : Path x₀ y) :
    (⟨γ 1, .mk (initialPath γ 1)⟩ : PathCover x₀) = ⟨y, .mk γ⟩ := by
  have key : ∀ (z : X) (h : z = y) (p : Path x₀ z), (∀ t, p t = γ t) →
      (⟨z, .mk p⟩ : PathCover x₀) = ⟨y, .mk γ⟩ := by
    rintro z rfl p hp
    have : p = γ := Path.ext (funext hp)
    rw [this]
  refine key _ γ.target _ fun t => ?_
  change γ.subpath 0 1 t = γ t
  rw [Path.subpath_zero_one]
  rfl

lemma simplyConnectedSpace_pathCover [PathConnectedSpace X] :
    SimplyConnectedSpace (PathCover x₀) := by
  have hcov := (isQuotientCoveringMap_pathCover (x₀ := x₀)).isCoveringMap
  have joined : ∀ a : PathCover x₀, Joined ⟨x₀, .refl x₀⟩ a := by
    rintro ⟨y, α⟩
    induction α using Path.Homotopic.Quotient.ind with
    | mk γ =>
      exact ⟨{ toContinuousMap := canonicalLift γ
               source' := initialPath_zero_eq γ
               target' := initialPath_one_eq γ }⟩
  have : PathConnectedSpace (PathCover x₀) :=
    ⟨⟨⟨x₀, .refl x₀⟩⟩, fun a b => (joined a).symm.trans (joined b)⟩
  refine simply_connected_iff_loops_nullhomotopic.mpr ⟨this, fun a => ?_⟩
  have base : ∀ p : Path (⟨x₀, .refl x₀⟩ : PathCover x₀) ⟨x₀, .refl x₀⟩,
      p.Homotopic (Path.refl _) := by
    intro p
    let P : C(PathCover x₀, X) := ⟨fun a => a.1, continuous_fst_pathCover⟩
    let γ : Path x₀ x₀ := p.map P.continuous
    have huniq : (p : C(I, PathCover x₀)) = canonicalLift γ := by
      have h0 : (γ : C(I, X)) 0 = (⟨x₀, .refl x₀⟩ : PathCover x₀).1 := γ.source
      have h1 : (p : C(I, PathCover x₀)) = hcov.liftPath γ ⟨x₀, .refl x₀⟩ h0 :=
        (hcov.eq_liftPath_iff' h0).mpr ⟨rfl, p.source⟩
      have h2 : canonicalLift γ = hcov.liftPath γ ⟨x₀, .refl x₀⟩ h0 :=
        (hcov.eq_liftPath_iff' h0).mpr ⟨rfl, initialPath_zero_eq γ⟩
      exact h1.trans h2.symm
    have h1 : (⟨x₀, .refl x₀⟩ : PathCover x₀) = ⟨x₀, .mk γ⟩ := by
      refine p.target.symm.trans ?_
      refine Eq.trans ?_ (initialPath_one_eq γ)
      exact DFunLike.congr_fun huniq 1
    have h2 : Path.Homotopic.Quotient.refl x₀ = .mk γ := eq_of_heq (Sigma.mk.inj h1).2
    have h3 : γ.Homotopic (Path.refl x₀) := Path.Homotopic.Quotient.eq.mp h2.symm
    exact hcov.injective_path_homotopic_map _ _
      (a₁ := Path.Homotopic.Quotient.mk p) (a₂ := .mk (Path.refl _))
      (Path.Homotopic.Quotient.eq.mpr h3) |> Path.Homotopic.Quotient.eq.mp
  intro p
  obtain ⟨c⟩ := joined a
  have h := base ((c.trans p).trans c.symm)
  have h' := Path.Homotopic.Quotient.eq.mpr h
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.mk_refl] at h'
  refine Path.Homotopic.Quotient.eq.mp ?_
  rw [Path.Homotopic.Quotient.mk_refl]
  have h4 := congrArg (fun q => ((Path.Homotopic.Quotient.mk c).symm.trans q).trans (.mk c)) h'
  simp only [Path.Homotopic.Quotient.trans_assoc] at h4
  rw [← Path.Homotopic.Quotient.trans_assoc (.symm (.mk c)) (.mk c),
    Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans,
    Path.Homotopic.Quotient.trans_refl, Path.Homotopic.Quotient.refl_trans,
    Path.Homotopic.Quotient.symm_trans] at h4
  exact h4

end UniversalCover

lemma stronglyLocallyContractibleSpace_of_charts {H M : Type u} [TopologicalSpace H]
    [TopologicalSpace M] [StronglyLocallyContractibleSpace H]
    (h : ∀ x : M, ∃ e : OpenPartialHomeomorph M H, x ∈ e.source) :
    StronglyLocallyContractibleSpace M := by
  refine .of_bases (ι := Set M) (p := fun x U => U ∈ 𝓝 x ∧ ContractibleSpace U)
    (s := fun _ U => U) (fun x => ⟨fun W => ⟨fun hW => ?_, fun ⟨U, ⟨hU, _⟩, hsub⟩ =>
      mem_of_superset hU hsub⟩⟩) fun _ _ h => h.2
  obtain ⟨e, hx⟩ := h x
  have := e.open_target.stronglyLocallyContractibleSpace
  have : StronglyLocallyContractibleSpace e.source :=
    e.toHomeomorphSourceTarget.isOpenEmbedding.stronglyLocallyContractibleSpace
  have hW' : ((↑) : e.source → M) ⁻¹' W ∈ 𝓝 (⟨x, hx⟩ : e.source) :=
    continuous_subtype_val.continuousAt.preimage_mem_nhds hW
  obtain ⟨V, ⟨hV, hVc⟩, hVW⟩ := (contractible_basis (⟨x, hx⟩ : e.source)).mem_iff.mp hW'
  have hemb : IsOpenEmbedding ((↑) : e.source → M) := e.open_source.isOpenEmbedding_subtypeVal
  refine ⟨(↑) '' V, ⟨hemb.isOpenMap.image_mem_nhds hV, ?_⟩, fun _ ⟨v, hv, e⟩ => e ▸ hVW hv⟩
  exact (hemb.toIsEmbedding.homeomorphImage V).contractibleSpace_iff.mp hVc

instance stronglyLocallyContractibleSpace_halfSpace (m : ℕ) :
    StronglyLocallyContractibleSpace (ManifoldHalfSpace m) := by
  refine .of_bases (p := fun _ r => (0 : ℝ) < r) (s := fun x r => Metric.ball x r)
    (fun x => Metric.nhds_basis_ball) fun x r hr => ?_
  have hc : Convex ℝ {v : Fin m → ℝ | ∀ i : Fin m, i.val = 0 → 0 ≤ v i} :=
    fun _ hu _ hv _ _ ha hb _ i hi =>
      add_nonneg (mul_nonneg ha (hu i hi)) (mul_nonneg hb (hv i hi))
  have himage : (Subtype.val : ManifoldHalfSpace m → Fin m → ℝ) '' Metric.ball x r =
      Metric.ball x.val r ∩ {v | ∀ i : Fin m, i.val = 0 → 0 ≤ v i} := by
    ext v
    exact ⟨fun ⟨w, hw, e⟩ => e ▸ ⟨hw, w.2⟩, fun ⟨h1, h2⟩ => ⟨⟨v, h2⟩, h1, rfl⟩⟩
  have : ContractibleSpace ((Subtype.val : ManifoldHalfSpace m → Fin m → ℝ) ''
      Metric.ball x r) := by
    rw [himage]
    exact ((convex_ball _ _).inter hc).contractibleSpace
      ⟨x.val, Metric.mem_ball_self hr, x.2⟩
  exact (IsEmbedding.subtypeVal.homeomorphImage (Metric.ball x r)).contractibleSpace_iff.mpr this

variable {k : ℕ} {M : CompactManifold.{0} (manifoldModel (k + 1))} {f : C(M, Circle)}

theorem nonempty_circleCover [ConnectedSpace M] [PathConnectedSpace (InfiniteCyclicCover f)] :
    Nonempty (CircleCover f) := by
  have : StronglyLocallyContractibleSpace M :=
    stronglyLocallyContractibleSpace_of_charts (H := ManifoldHalfSpace (k + 1))
      fun x => ⟨chartAt _ x, mem_chart_source _ x⟩
  have : PathConnectedSpace M := .of_locallyPathConnectedSpace
  obtain ⟨z₀⟩ : Nonempty (InfiniteCyclicCover f) := inferInstance
  obtain ⟨⟨x₀, θ₀⟩, hθ⟩ := z₀
  let T := PathCover x₀
  let a₀ : T := ⟨x₀, .refl x₀⟩
  have hq : IsQuotientCoveringMap (fun a : T => a.1) (FundamentalGroup M x₀) :=
    isQuotientCoveringMap_pathCover
  have hsc : SimplyConnectedSpace T := simplyConnectedSpace_pathCover
  have : StronglyLocallyContractibleSpace T :=
    stronglyLocallyContractibleSpace_of_charts (H := M) fun a => by
      obtain ⟨e, ha, -⟩ := hq.isCoveringMap.isLocalHomeomorph a
      exact ⟨e, ha⟩
  let P : C(T, M) := ⟨fun a => a.1, continuous_fst_pathCover⟩
  obtain ⟨h, ⟨h0, hP⟩, huniq⟩ :=
    Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts (f.comp P) a₀ θ₀ hθ
  have hexp : ∀ a : T, Circle.exp (h a) = f a.1 := fun a => congrFun hP a
  have hshift : ∀ g : FundamentalGroup M x₀, ∃ m : ℤ,
      ∀ a : T, h (g • a) = h a + 2 * Real.pi * m := by
    intro g
    have e0 : Circle.exp (h (g • a₀)) = Circle.exp θ₀ := (hexp _).trans hθ.symm
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp e0
    refine ⟨m, fun a => ?_⟩
    have hg : Continuous fun a : T => g • a := continuous_const_smul g
    have hl : (⟨fun a => h (g • a) - m * (2 * Real.pi), (h.continuous.comp hg).sub
        continuous_const⟩ : C(T, ℝ)) = h := by
      refine huniq _ ⟨?_, funext fun b => ?_⟩
      · change h (g • a₀) - m * (2 * Real.pi) = θ₀
        rw [hm]
        ring
      · change Circle.exp (h (g • b) - m * (2 * Real.pi)) = f b.1
        rw [Circle.exp_sub, Circle.exp_int_mul_two_pi, div_one]
        exact hexp (g • b)
    have h1 := DFunLike.congr_fun hl a
    change h (g • a) - m * (2 * Real.pi) = h a at h1
    linarith
  choose d hd using hshift
  have hπ : (2 : ℝ) * Real.pi ≠ 0 := by positivity
  have hinj : ∀ m n : ℤ, h a₀ + 2 * Real.pi * m = h a₀ + 2 * Real.pi * n → m = n :=
    fun m n e => by exact_mod_cast mul_left_cancel₀ hπ (add_left_cancel e)
  have hmul : ∀ g g' : FundamentalGroup M x₀, d (g * g') = d g + d g' := by
    intro g g'
    refine hinj _ _ ?_
    rw [← hd, mul_smul, hd, hd]
    push_cast
    ring
  let degree : FundamentalGroup M x₀ →* Multiplicative ℤ :=
    MonoidHom.mk' (fun g => Multiplicative.ofAdd (d g)) fun g g' => by
      rw [hmul, ofAdd_add]
  obtain ⟨t, ht⟩ : ∃ t : FundamentalGroup M x₀, d t = 1 := by
    have hθ' : Circle.exp (θ₀ + 2 * Real.pi) = f x₀ := by
      rw [Circle.exp_add, Circle.exp_two_pi, mul_one]
      exact hθ
    obtain ⟨τ⟩ := PathConnectedSpace.joined (X := InfiniteCyclicCover f)
      ⟨(x₀, θ₀), hθ⟩ ⟨(x₀, θ₀ + 2 * Real.pi), hθ'⟩
    let κ : C(unitInterval, InfiniteCyclicCover f) := τ.toContinuousMap
    have hsource : (κ 0).val = (x₀, θ₀) := congrArg Subtype.val τ.source
    have htarget : (κ 1).val = (x₀, θ₀ + 2 * Real.pi) := congrArg Subtype.val τ.target
    have hτ : Continuous fun s : unitInterval => (κ s).val :=
      continuous_subtype_val.comp κ.continuous
    let γ : Path x₀ x₀ :=
      { toFun s := (κ s).val.1
        continuous_toFun := continuous_fst.comp hτ
        source' := by rw [hsource]
        target' := by rw [htarget] }
    have hlift : h.comp (canonicalLift γ) = ⟨fun s => (κ s).val.2, continuous_snd.comp hτ⟩ := by
      have hfγ : ∀ s, f (γ s) = Circle.exp (κ s).val.2 := fun s => (κ s).property.symm
      have h00 : f (γ 0) = Circle.exp θ₀ := by
        rw [γ.source]
        exact hθ.symm
      have h01 : (f.comp (γ : C(unitInterval, M))) 0 = Circle.exp θ₀ := h00
      refine ((Circle.isCoveringMap_exp.eq_liftPath_iff' h01
        (Γ := h.comp (canonicalLift γ))).mpr
        ⟨funext fun s => hexp (canonicalLift γ s), ?_⟩).trans
        ((Circle.isCoveringMap_exp.eq_liftPath_iff' h01
          (Γ := ⟨fun s => (κ s).val.2, continuous_snd.comp hτ⟩)).mpr
          ⟨funext fun s => (hfγ s).symm, ?_⟩).symm
      · change h (canonicalLift γ 0) = θ₀
        rw [show canonicalLift γ 0 = a₀ from initialPath_zero_eq γ]
        exact h0
      · change (κ 0).val.2 = θ₀
        rw [hsource]
    have h1 : h ⟨x₀, .mk γ⟩ = θ₀ + 2 * Real.pi := by
      have h2 := DFunLike.congr_fun hlift 1
      change h (canonicalLift γ 1) = (κ 1).val.2 at h2
      rw [show canonicalLift γ 1 = (⟨x₀, .mk γ⟩ : T) from initialPath_one_eq γ, htarget] at h2
      exact h2
    refine ⟨FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ).symm, hinj _ _ ?_⟩
    have e : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ).symm • a₀ =
        (⟨x₀, .mk γ⟩ : T) := by
      refine Sigma.ext rfl (heq_of_eq ?_)
      change (Path.Homotopic.Quotient.mk γ).symm.symm.trans (.refl x₀) = .mk γ
      rw [quotient_symm_symm, Path.Homotopic.Quotient.trans_refl]
    rw [← hd, e, h1, h0]
    push_cast
    ring
  exact ⟨{
    total := T
    group := FundamentalGroup M x₀
    proj := P
    isQuotientCoveringMap := hq
    degree := degree
    G := degree.ker
    mem_G := fun _ => Iff.rfl
    t := t
    tinv := t⁻¹
    t_mul_tinv := mul_inv_cancel t
    degree_t := congrArg Multiplicative.ofAdd ht
    height := h
    exp_height := hexp
    height_smul := fun g a => hd g a }⟩

theorem CircleCover.nonempty_mulEquiv (C : CircleCover f) (x : InfiniteCyclicCover f) :
    Nonempty (C.G ≃* FundamentalGroup (InfiniteCyclicCover f) x) := by
  have hq := C.isQuotientCoveringMap
  have hloc := hq.isCoveringMap.isLocalHomeomorph
  let e : C.total → InfiniteCyclicCover f := fun a => ⟨(C.proj a, C.height a), C.exp_height a⟩
  have hec : Continuous e :=
    (C.proj.continuous.prodMk C.height.continuous).subtype_mk _
  have hheight : ∀ (g : C.G) (a : C.total), C.height ((g : C.group) • a) = C.height a := by
    intro g a
    rw [C.height_smul, C.degree_eq_one]
    simp
  have hproj : ∀ (γ : C.group) (a : C.total), C.proj (γ • a) = C.proj a := fun γ a =>
    hq.apply_eq_iff_mem_orbit.mpr ⟨γ, rfl⟩
  have horbit : ∀ a b, e a = e b ↔ a ∈ MulAction.orbit C.G b := by
    intro a b
    constructor
    · intro h
      have h' := congrArg Subtype.val h
      obtain ⟨γ, hγ⟩ := hq.apply_eq_iff_mem_orbit.mp (congrArg Prod.fst h')
      have hγ' : γ • b = a := hγ
      have h2 : C.height a = C.height b := congrArg Prod.snd h'
      rw [← hγ', C.height_smul] at h2
      have h3 : (2 * Real.pi) * ((Multiplicative.toAdd (C.degree γ) : ℤ) : ℝ) = 0 :=
        add_eq_left.mp h2
      have h4 : Multiplicative.toAdd (C.degree γ) = 0 := by
        have hπ : (2 : ℝ) * Real.pi ≠ 0 := by positivity
        exact_mod_cast (mul_eq_zero.mp h3).resolve_left hπ
      exact ⟨⟨γ, (C.mem_G γ).mpr (toAdd_eq_zero.mp h4)⟩, hγ'⟩
    · rintro ⟨g, rfl⟩
      exact Subtype.ext (Prod.ext (hproj (g : C.group) b) (hheight g b))
  have hsurj : Surjective e := by
    rintro ⟨⟨m, θ⟩, h⟩
    have hsp : Surjective C.proj := hq.toIsQuotientMap.surjective
    obtain ⟨a, rfl⟩ := hsp m
    obtain ⟨n, hn⟩ := Circle.exp_eq_exp.mp (h.trans (C.exp_height a).symm)
    have hn' : θ = C.height a + n * (2 * Real.pi) := hn
    refine ⟨C.t ^ n • a, Subtype.ext (Prod.ext (hproj _ _) ?_)⟩
    change C.height (C.t ^ n • a) = θ
    rw [C.height_smul, map_zpow, C.degree_t, hn']
    simp
    ring
  have hopen : IsOpenMap e := by
    refine fun W hW => isOpen_iff_forall_mem_open.mpr ?_
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨φ, haφ, hφ⟩ := hloc a
    let W' := W ∩ φ.source ∩ C.height ⁻¹' Metric.ball (C.height a) Real.pi
    have hW' : IsOpen W' :=
      (hW.inter φ.open_source).inter (Metric.isOpen_ball.preimage C.height.continuous)
    have hpW : IsOpen (C.proj '' W') := by
      have h1 := φ.isOpen_image_of_subset_source hW' fun b hb => hb.1.2
      rwa [← hφ] at h1
    refine ⟨{z | z.val.1 ∈ C.proj '' W' ∧ z.val.2 ∈ Metric.ball (C.height a) Real.pi}, ?_,
      (hpW.preimage (continuous_fst.comp continuous_subtype_val)).inter
        (Metric.isOpen_ball.preimage (continuous_snd.comp continuous_subtype_val)),
      ⟨a, ⟨⟨ha, haφ⟩, Metric.mem_ball_self Real.pi_pos⟩, rfl⟩,
      Metric.mem_ball_self Real.pi_pos⟩
    rintro ⟨⟨m, θ⟩, hz⟩ ⟨⟨b, hb, hbm⟩, hθ⟩
    change C.proj b = m at hbm
    subst hbm
    obtain ⟨n, hn⟩ := Circle.exp_eq_exp.mp (hz.trans (C.exp_height b).symm)
    have hn' : θ = C.height b + n * (2 * Real.pi) := hn
    have h1 : |θ - C.height a| < Real.pi := by
      rw [← Real.dist_eq]
      exact hθ
    have h2 : |C.height b - C.height a| < Real.pi := by
      rw [← Real.dist_eq]
      exact hb.2
    have h3 : |(n : ℝ) * (2 * Real.pi)| < 1 * (2 * Real.pi) := by
      have h4 : (n : ℝ) * (2 * Real.pi) = (θ - C.height a) - (C.height b - C.height a) := by
        rw [hn']
        ring
      rw [h4]
      exact lt_of_le_of_lt (abs_sub _ _) (by linarith)
    have h5 : |(n : ℝ)| < 1 := by
      rw [abs_mul, abs_of_pos Real.two_pi_pos] at h3
      exact lt_of_mul_lt_mul_right h3 Real.two_pi_pos.le
    have h6 : n = 0 := by
      have : |n| < 1 := by exact_mod_cast h5
      exact Int.abs_lt_one_iff.mp this
    refine ⟨b, hb.1.1, Subtype.ext (Prod.ext rfl ?_)⟩
    change C.height b = θ
    rw [hn', h6]
    simp
  have hqe : IsQuotientCoveringMap e C.G := by
    refine { toIsQuotientMap := hopen.isQuotientMap hec hsurj
             continuous_const_smul := fun g => continuous_const_smul (g : C.group)
             apply_eq_iff_mem_orbit := horbit _ _
             disjoint := fun a => ?_ }
    obtain ⟨U, hU, hd⟩ := hq.disjoint a
    exact ⟨U, hU, fun g hg => Subtype.ext (hd (g : C.group) hg)⟩
  obtain ⟨a, ha⟩ := hsurj x
  exact ⟨(MulEquiv.inv' C.G).trans (hqe.fundamentalGroupEquiv ⟨a, ha⟩).symm⟩

end Novikov.Fibering
