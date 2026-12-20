module

public import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.CategoryTheory.Limits.IsLimit
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
public import Mathlib.Geometry.Convex.ConvexSpace.PathConnectedSpaceStdSimplex
public import Mathlib.Topology.Category.TopCat.Basic
public import Mathlib.Topology.Homotopy.Contractible
public import Mathlib.Topology.LocallyFinite

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Convexity Opposite Set
open scoped Classical unitInterval

namespace Novikov

variable {V : Type*} (K : PreAbstractSimplicialComplex V)

abbrev SimplicialFace := {s : Finset V // s ∈ K}

theorem simplicialFace_finite [Finite V] : Finite (SimplicialFace K) := by
  let : Fintype V := Fintype.ofFinite V
  exact Finite.of_injective (fun s : SimplicialFace K => s.val) Subtype.val_injective

def barycentricRealization : Set (StdSimplex ℝ (SimplicialFace K)) :=
  {t | ∀ a b : SimplicialFace K, t.weights a ≠ 0 → t.weights b ≠ 0 → a ≤ b ∨ b ≤ a}

def barycentricDualBlock (face : SimplicialFace K) : Set (StdSimplex ℝ (SimplicialFace K)) :=
  {t | t ∈ barycentricRealization K ∧ ∀ a : SimplicialFace K, t.weights a ≠ 0 → face ≤ a}

def barycentricDualBoundary (face : SimplicialFace K) : Set (StdSimplex ℝ (SimplicialFace K)) :=
  {t | t ∈ barycentricRealization K ∧ ∀ a : SimplicialFace K, t.weights a ≠ 0 → face < a}

theorem barycentricDualBlock_antitone : Antitone (barycentricDualBlock K) := by
  intro a b hab t ht
  exact ⟨ht.1,fun c hc => hab.trans (ht.2 c hc)⟩

theorem barycentricDualBoundary_subset (face : SimplicialFace K) :
    barycentricDualBoundary K face ⊆ barycentricDualBlock K face := by
  intro t ht
  exact ⟨ht.1,fun a ha => (ht.2 a ha).le⟩

theorem barycentricRealization_isClosed : IsClosed (barycentricRealization K) := by
  let T := StdSimplex ℝ (SimplicialFace K)
  let BadPairs := {ab : SimplicialFace K × SimplicialFace K // ¬ (ab.1 ≤ ab.2 ∨ ab.2 ≤ ab.1)}
  have he : barycentricRealization K =
      ⋂ ab : BadPairs, ({t : T | t.weights ab.val.1=0} ∪ {t : T | t.weights ab.val.2=0}) := by
    ext t
    simp only [barycentricRealization,Set.mem_iInter,Set.mem_ofPred_eq,Set.mem_union]
    constructor
    · intro h ab
      by_cases a : t.weights ab.val.1 = 0
      · exact Or.inl a
      · exact Or.inr (not_ne_iff.mp (fun b => ab.property (h _ _ a b)))
    · intro h a b ha hb
      by_contra hne
      exact (h ⟨(a,b),hne⟩).elim ha hb
  rw [he]
  exact isClosed_iInter (fun ab =>
    (isClosed_eq (StdSimplex.continuous_weights_apply ℝ ab.val.1) continuous_const).union
      (isClosed_eq (StdSimplex.continuous_weights_apply ℝ ab.val.2) continuous_const))

private theorem dualWeights_isClosed (s : Set (SimplicialFace K)) :
    IsClosed {t : StdSimplex ℝ (SimplicialFace K) | ∀ a, t.weights a ≠ 0 → a ∈ s} := by
  have he : {t : StdSimplex ℝ (SimplicialFace K) | ∀ a, t.weights a ≠ 0 → a ∈ s} =
      ⋂ a : {a : SimplicialFace K // a ∉ s}, {t | t.weights a.val=0} := by
    ext t
    simp only [Set.mem_iInter,Set.mem_ofPred_eq]
    constructor
    · intro ht a
      exact not_ne_iff.mp (fun h => a.property (ht a.val h))
    · intro ht a ha
      exact Classical.byContradiction (fun hs => ha (ht ⟨a,hs⟩))
  rw [he]
  exact isClosed_iInter (fun a => isClosed_eq (StdSimplex.continuous_weights_apply ℝ a.val) continuous_const)

theorem barycentricDualBlock_isClosed (face : SimplicialFace K) : IsClosed (barycentricDualBlock K face) :=
  (barycentricRealization_isClosed K).inter (dualWeights_isClosed K {a | face ≤ a})

theorem barycentricDualBoundary_isClosed (face : SimplicialFace K) : IsClosed (barycentricDualBoundary K face) :=
  (barycentricRealization_isClosed K).inter (dualWeights_isClosed K {a | face < a})

theorem barycentricDualBlock_isCompact [Finite V] (face : SimplicialFace K) : IsCompact (barycentricDualBlock K face) := by
  let : Finite (SimplicialFace K) := simplicialFace_finite K
  exact (barycentricDualBlock_isClosed K face).isCompact

private theorem barycentricRealization_exists_minimal_face
    {t : StdSimplex ℝ (SimplicialFace K)} (ht : t ∈ barycentricRealization K) :
    ∃ τ : SimplicialFace K, t.weights τ ≠ 0 ∧ ∀ a, t.weights a ≠ 0 → τ ≤ a := by
  let s := t.weights.support
  obtain ⟨τ,hτ,hmin⟩ := s.exists_min_image (fun a : SimplicialFace K => a.val.card) t.support_weights_nonempty
  refine ⟨τ,Finsupp.mem_support_iff.mp hτ,?_⟩
  intro a ha
  rcases ht τ a (Finsupp.mem_support_iff.mp hτ) ha with h | h
  · exact h
  · exact (Subtype.ext (Finset.eq_of_subset_of_card_le h (hmin a (Finsupp.mem_support_iff.mpr ha)))).ge

theorem barycentricRealization_eq_union : barycentricRealization K = ⋃ τ : SimplicialFace K, barycentricDualBlock K τ := by
  ext t
  rw [Set.mem_iUnion]
  constructor
  · intro ht
    obtain ⟨τ,_,ha⟩ := barycentricRealization_exists_minimal_face K ht
    exact ⟨τ,ht,ha⟩
  · rintro ⟨τ,ht⟩
    exact ht.1

theorem barycentricDualBoundary_eq_union (face : SimplicialFace K) :
    barycentricDualBoundary K face = ⋃ τ : {τ : SimplicialFace K // face < τ}, barycentricDualBlock K τ.val := by
  ext t
  rw [Set.mem_iUnion]
  constructor
  · intro ht
    obtain ⟨τ,hτ,ha⟩ := barycentricRealization_exists_minimal_face K ht.1
    exact ⟨⟨τ,ht.2 τ hτ⟩,ht.1,ha⟩
  · rintro ⟨τ,ht⟩
    exact ⟨ht.1,fun a ha => lt_of_lt_of_le τ.property (ht.2 a ha)⟩

theorem barycentricDualBoundary_eq_zero_weight (face : SimplicialFace K) :
    barycentricDualBoundary K face = barycentricDualBlock K face ∩ {t | t.weights face = 0} := by
  ext t
  constructor
  · intro ht
    refine ⟨barycentricDualBoundary_subset K face ht,?_⟩
    exact not_ne_iff.mp (fun h => (lt_irrefl face) (ht.2 face h))
  · rintro ⟨ht,hσ⟩
    exact ⟨ht.1,fun a ha => lt_of_le_of_ne (ht.2 a ha) (fun e => ha (e ▸ hσ))⟩

theorem barycentricDualBlock_inter (face τ : SimplicialFace K) (h : face.val ∪ τ.val ∈ K) :
    barycentricDualBlock K face ∩ barycentricDualBlock K τ = barycentricDualBlock K ⟨face.val ∪ τ.val,h⟩ := by
  ext t
  constructor
  · rintro ⟨hσ,hτ⟩
    exact ⟨hσ.1,fun a ha => Finset.union_subset (hσ.2 a ha) (hτ.2 a ha)⟩
  · intro ht
    exact ⟨⟨ht.1,fun a ha => Finset.subset_union_left.trans (ht.2 a ha)⟩,
      ⟨ht.1,fun a ha => Finset.subset_union_right.trans (ht.2 a ha)⟩⟩

theorem barycentricDualBlock_inter_empty (face τ : SimplicialFace K) (h : face.val ∪ τ.val ∉ K) :
    barycentricDualBlock K face ∩ barycentricDualBlock K τ = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro t ⟨hσ,hτ⟩
  obtain ⟨a,ha⟩ := t.support_weights_nonempty
  have ha' := Finsupp.mem_support_iff.mp ha
  have hsub : face.val ∪ τ.val ⊆ a.val := Finset.union_subset (hσ.2 a ha') (hτ.2 a ha')
  have hnonempty : (face.val ∪ τ.val).Nonempty :=
    (K.isRelLowerSet_faces face.property).1.mono Finset.subset_union_left
  exact h ((K.isRelLowerSet_faces a.property).2 hsub hnonempty)

theorem barycentricDualBlock_apex (face : SimplicialFace K) :
    (StdSimplex.single face : StdSimplex ℝ (SimplicialFace K)) ∈ barycentricDualBlock K face := by
  have hs (a : SimplicialFace K) (h : (StdSimplex.single face : StdSimplex ℝ (SimplicialFace K)).weights a ≠ 0) : a=face := by
    by_contra hne
    apply h
    simp [StdSimplex.weights_single,Finsupp.single_eq_of_ne hne]
  exact ⟨fun a b ha hb => Or.inl (le_of_eq ((hs a ha).trans (hs b hb).symm)),
    fun a ha => le_of_eq (hs a ha).symm⟩

theorem barycentricDualBlock_convexComb_apex (face : SimplicialFace K) (t : StdSimplex ℝ (SimplicialFace K))
    (ht : t ∈ barycentricDualBlock K face) (u : unitInterval) :
    convexCombPair (1-(u:ℝ)) (u:ℝ) (sub_nonneg.mpr u.property.2) u.property.1 (by ring)
      t (StdSimplex.single face) ∈ barycentricDualBlock K face := by
  let v := convexCombPair (1-(u:ℝ)) (u:ℝ) (sub_nonneg.mpr u.property.2) u.property.1 (by ring)
    t (StdSimplex.single face)
  have hs (a : SimplicialFace K) (ha : v.weights a ≠ 0) : a=face ∨ t.weights a ≠ 0 := by
    by_cases h : a=face
    · exact Or.inl h
    · refine Or.inr (fun hz => ha ?_)
      simp [v,StdSimplex.weights_convexCombPair,StdSimplex.weights_single,Finsupp.single_eq_of_ne h,hz]
  have hσ (a : SimplicialFace K) (ha : v.weights a ≠ 0) : face ≤ a :=
    (hs a ha).elim (fun e => le_of_eq e.symm) (ht.2 a)
  refine ⟨?_,hσ⟩
  intro a b ha hb
  rcases hs a ha with rfl | ha'
  · exact Or.inl (hσ b hb)
  · rcases hs b hb with rfl | hb'
    · exact Or.inr (hσ a ha)
    · exact ht.1 a b ha' hb'

theorem barycentricDualBlock_contractible [Finite V] (face : SimplicialFace K) :
    ContractibleSpace (barycentricDualBlock K face) := by
  let : Finite (SimplicialFace K) := simplicialFace_finite K
  let B := barycentricDualBlock K face
  let apex : B := ⟨StdSimplex.single face,barycentricDualBlock_apex K face⟩
  let H (p : unitInterval × B) : StdSimplex ℝ (SimplicialFace K) :=
    convexCombPair (1-(p.1:ℝ)) (p.1:ℝ) (sub_nonneg.mpr p.1.property.2) p.1.property.1 (by ring)
      p.2.val (StdSimplex.single face)
  have hH : Continuous H := by
    rw [(StdSimplex.isEmbedding_toFun_comp_weights ℝ (SimplicialFace K)).continuous_iff]
    unfold Function.comp
    apply continuous_pi
    intro a
    simp only [H,StdSimplex.weights_convexCombPair,Finsupp.coe_add,Finsupp.coe_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
      ((StdSimplex.continuous_weights_apply ℝ a).comp (continuous_subtype_val.comp continuous_snd))).add
        ((continuous_subtype_val.comp continuous_fst).mul continuous_const)
  refine (contractible_iff_id_nullhomotopic B).mpr ⟨apex,⟨{
    toFun := fun p => ⟨H p,barycentricDualBlock_convexComb_apex K face p.2.val p.2.property p.1⟩
    continuous_toFun := hH.subtype_mk _
    map_zero_left := ?_
    map_one_left := ?_ }⟩⟩
  · intro t
    apply Subtype.ext
    apply StdSimplex.ext
    simp [H]
  · intro t
    apply Subtype.ext
    apply StdSimplex.ext
    simp [H,apex]

theorem barycentricDualBlock_cone (face : SimplicialFace K) :
    barycentricDualBlock K face =
      {t | t=StdSimplex.single face ∨ ∃ v ∈ barycentricDualBoundary K face, ∃ u : unitInterval,
        t=convexCombPair (1-(u:ℝ)) (u:ℝ) (sub_nonneg.mpr u.property.2) u.property.1 (by ring)
          v (StdSimplex.single face)} := by
  ext t
  constructor
  · intro ht
    by_cases he : t=StdSimplex.single face
    · exact Or.inl he
    · right
      by_cases hw : t.weights face=0
      · have htb : t ∈ barycentricDualBoundary K face := by
          rw [barycentricDualBoundary_eq_zero_weight]
          exact ⟨ht,hw⟩
        refine ⟨t,htb,0,?_⟩
        apply StdSimplex.ext
        simp
      let s : Set (SimplicialFace K) := {face}
      have hnz : ∃ a ∈ s, t.weights a ≠ 0 := ⟨face,Set.mem_singleton _,hw⟩
      have hcomp : ∃ a ∈ sᶜ, t.weights a ≠ 0 := by
        by_contra h
        apply he
        apply StdSimplex.support_weights_eq_singleton.mp
        have hsub : t.weights.support ⊆ {face} := by
          intro a ha
          by_contra hn
          exact h ⟨a,by simpa [s] using hn,Finsupp.mem_support_iff.mp ha⟩
        exact Finset.Subset.antisymm hsub (Finset.singleton_subset_iff.mpr (Finsupp.mem_support_iff.mpr hw))
      let v := t.restrict sᶜ hcomp
      have hv (a : SimplicialFace K) (ha : v.weights a ≠ 0) : t.weights a ≠ 0 ∧ a ∈ sᶜ := by
        have hm := Finsupp.mem_support_iff.mpr ha
        change a ∈ (t.restrict sᶜ hcomp).weights.support at hm
        rw [StdSimplex.support_weights_restrict] at hm
        exact ⟨Finsupp.mem_support_iff.mp (Finset.mem_filter.mp hm).1,(Finset.mem_filter.mp hm).2⟩
      have hvb : v ∈ barycentricDualBoundary K face := by
        rw [barycentricDualBoundary_eq_zero_weight]
        exact ⟨⟨fun a b ha hb => ht.1 a b (hv a ha).1 (hv b hb).1,fun a ha => ht.2 a (hv a ha).1⟩,
          not_ne_iff.mp (fun h => (hv face h).2 (Set.mem_singleton _))⟩
      let u : unitInterval := ⟨t.weights face,t.weights_nonneg face,t.weights_apply_le_one face⟩
      have hs : t.weights.filter (· ∈ s) = Finsupp.single face (t.weights face) := by
        ext a
        by_cases ha : a=face
        · subst a
          simp [s]
        · simp [s,Finsupp.single_eq_of_ne ha]
      have ha : (t.weights.filter (· ∈ s)).sum (fun _ r => r)=u.val := by simp [hs,u]
      have hb : (t.weights.filter (· ∉ s)).sum (fun _ r => r)=1-u.val := by
        have hsum := congrArg (fun w : (SimplicialFace K) →₀ ℝ => w.sum (fun _ r => r))
          (Finsupp.filter_add_filter_not t.weights (· ∈ s))
        rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),ha,StdSimplex.total] at hsum
        linarith
      have hmean := congrArg StdSimplex.weights (StdSimplex.convexCombPair_restrict_restrict_compl t s hnz hcomp)
      have hsingle : t.restrict s hnz=StdSimplex.single face := StdSimplex.restrict_singleton t face hnz
      rw [StdSimplex.weights_convexCombPair,ha,hb,hsingle,add_comm] at hmean
      refine ⟨v,hvb,u,?_⟩
      apply StdSimplex.ext
      rw [StdSimplex.weights_convexCombPair]
      exact hmean.symm
  · rintro (rfl | ⟨v,hv,u,rfl⟩)
    · exact barycentricDualBlock_apex K face
    · exact barycentricDualBlock_convexComb_apex K face v (barycentricDualBoundary_subset K face hv) u

def barycentricDualCollar (face : SimplicialFace K) (r : ℝ) : Set (StdSimplex ℝ (SimplicialFace K)) :=
  {t | t ∈ barycentricDualBlock K face ∧ t.weights face ≤ r}

def barycentricDualCollarHomeomorph [Finite V] (face : SimplicialFace K) (r : ℝ) (hr : r < 1) :
    Set.Icc (0 : ℝ) r × barycentricDualBoundary K face ≃ₜ barycentricDualCollar K face r := by
  let : Finite (SimplicialFace K) := simplicialFace_finite K
  let : T2Space (StdSimplex ℝ (SimplicialFace K)) :=
    (StdSimplex.isEmbedding_toFun_comp_weights ℝ (SimplicialFace K)).t2Space
  let : CompactSpace (barycentricDualBoundary K face) :=
    isCompact_iff_compactSpace.mp (barycentricDualBoundary_isClosed K face).isCompact
  let toInterval (s : Set.Icc (0 : ℝ) r) : unitInterval := ⟨s.val,s.property.1,s.property.2.trans hr.le⟩
  let P := Set.Icc (0 : ℝ) r × barycentricDualBoundary K face
  let H (p : P) : StdSimplex ℝ (SimplicialFace K) :=
    convexCombPair (1-p.1.val) p.1.val (sub_nonneg.mpr (toInterval p.1).property.2) p.1.property.1
      (by ring) p.2.val (StdSimplex.single face)
  have Hface (p : P) : (H p).weights face = p.1.val := by
    have hz : p.2.val.weights face = 0 := ((barycentricDualBoundary_eq_zero_weight K face).subset p.2.property).2
    simp [H,StdSimplex.weights_convexCombPair,StdSimplex.weights_single,hz]
  let g (p : P) : barycentricDualCollar K face r := ⟨H p,⟨
    barycentricDualBlock_convexComb_apex K face p.2.val (barycentricDualBoundary_subset K face p.2.property)
      (toInterval p.1), (Hface p).trans_le p.1.property.2⟩⟩
  have hg : Continuous g := by
    apply Continuous.subtype_mk
    rw [(StdSimplex.isEmbedding_toFun_comp_weights ℝ (SimplicialFace K)).continuous_iff]
    unfold Function.comp
    apply continuous_pi
    intro a
    simp only [H,StdSimplex.weights_convexCombPair,Finsupp.coe_add,Finsupp.coe_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
      ((StdSimplex.continuous_weights_apply ℝ a).comp (continuous_subtype_val.comp continuous_snd))).add
        ((continuous_subtype_val.comp continuous_fst).mul continuous_const)
  have hgi : Function.Injective g := by
    intro p q e
    have he : H p = H q := congrArg Subtype.val e
    have hval : p.1.val = q.1.val := (Hface p).symm.trans ((congrArg (fun t => t.weights face) he).trans (Hface q))
    refine Prod.ext (Subtype.ext hval) (Subtype.ext (StdSimplex.ext ?_))
    ext a
    have hw := congrArg (fun t => t.weights a) he
    simp only [H,StdSimplex.weights_convexCombPair,Finsupp.coe_add,Finsupp.coe_smul,Pi.add_apply,Pi.smul_apply,
      smul_eq_mul,hval] at hw
    exact mul_left_cancel₀ (ne_of_gt (sub_pos.mpr (q.1.property.2.trans_lt hr))) (add_right_cancel hw)
  have hgs : Function.Surjective g := by
    intro t
    have h := (barycentricDualBlock_cone K face).subset t.property.1
    rcases h with he | ⟨v,hv,u,hu⟩
    · have ht := t.property.2
      change t.val.weights face ≤ r at ht
      rw [he] at ht
      simp [StdSimplex.weights_single] at ht
      exact (not_le_of_gt hr ht).elim
    · have hz : v.weights face = 0 := ((barycentricDualBoundary_eq_zero_weight K face).subset hv).2
      have hweight : t.val.weights face = u.val := by
        rw [hu]
        simp [StdSimplex.weights_convexCombPair,StdSimplex.weights_single,hz]
      refine ⟨(⟨u.val,u.property.1,hweight.symm.trans_le t.property.2⟩,⟨v,hv⟩),Subtype.ext ?_⟩
      exact hu.symm
  exact Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g ⟨hgi,hgs⟩) hg

section CompactPreimages

variable {M : Type*} [TopologicalSpace M] (f : C(M,barycentricRealization K))

def barycentricDualBlockPreimage (face : SimplicialFace K) : Set M :=
  (fun x => (f x).val) ⁻¹' barycentricDualBlock K face

def barycentricDualBoundaryPreimage (face : SimplicialFace K) : Set M :=
  (fun x => (f x).val) ⁻¹' barycentricDualBoundary K face

theorem barycentricDualBlockPreimage_antitone : Antitone (barycentricDualBlockPreimage K f) := by
  intro a b hab x hx
  exact barycentricDualBlock_antitone K hab hx

def barycentricDualBlockPreimageDiagram : (SimplicialFace K)ᵒᵖ ⥤ TopCat where
  obj a := TopCat.of (barycentricDualBlockPreimage K f a.unop)
  map h := TopCat.ofHom (ContinuousMap.inclusion (barycentricDualBlockPreimage_antitone K f (leOfHom h.unop)))
  map_id _ := by ext x; rfl
  map_comp _ _ := by ext x; rfl

theorem barycentricDualBlockPreimage_compact [CompactSpace M] (face : SimplicialFace K) : IsCompact (barycentricDualBlockPreimage K f face) :=
  ((barycentricDualBlock_isClosed K face).preimage (continuous_subtype_val.comp f.continuous)).isCompact

theorem barycentricDualBoundaryPreimage_compact [CompactSpace M] (face : SimplicialFace K) :
    IsCompact (barycentricDualBoundaryPreimage K f face) :=
  ((barycentricDualBoundary_isClosed K face).preimage (continuous_subtype_val.comp f.continuous)).isCompact

theorem barycentricDualBlockPreimage_cover : ⋃ face : SimplicialFace K, barycentricDualBlockPreimage K f face = Set.univ := by
  apply Set.eq_univ_of_forall
  intro x
  obtain ⟨face,_,hface⟩ := barycentricRealization_exists_minimal_face K (f x).property
  exact Set.mem_iUnion.mpr ⟨face,(f x).property,hface⟩

theorem barycentricDualBoundaryPreimage_eq_union (face : SimplicialFace K) :
    barycentricDualBoundaryPreimage K f face = ⋃ τ : {τ : SimplicialFace K // face < τ},
      barycentricDualBlockPreimage K f τ.val := by
  unfold barycentricDualBoundaryPreimage barycentricDualBlockPreimage
  rw [barycentricDualBoundary_eq_union,Set.preimage_iUnion]

abbrev BarycentricProperCoface (face : SimplicialFace K) := {a : SimplicialFace K // face < a}

def barycentricProperCofaceInclusion (face : SimplicialFace K) :
    (BarycentricProperCoface K face)ᵒᵖ ⥤ (SimplicialFace K)ᵒᵖ where
  obj a := op a.unop.val
  map {a b} h := (homOfLE (show b.unop.val ≤ a.unop.val from leOfHom h.unop)).op
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

abbrev barycentricDualBoundaryPreimageDiagram (face : SimplicialFace K) :=
  barycentricProperCofaceInclusion K face ⋙ barycentricDualBlockPreimageDiagram K f

theorem barycentricDualBlockPreimage_in_boundary {face : SimplicialFace K} (a : BarycentricProperCoface K face) :
    barycentricDualBlockPreimage K f a.val ⊆ barycentricDualBoundaryPreimage K f face := by
  intro x hx
  exact ⟨hx.1,fun c hc => a.property.trans_le (hx.2 c hc)⟩

def barycentricDualBoundaryPreimageCocone (face : SimplicialFace K) :
    Cocone (barycentricDualBoundaryPreimageDiagram K f face) where
  pt := TopCat.of (barycentricDualBoundaryPreimage K f face)
  ι := {
    app a := TopCat.ofHom (ContinuousMap.inclusion (barycentricDualBlockPreimage_in_boundary K f a.unop))
    naturality := by intro a b h; ext x; rfl }

set_option backward.isDefEq.respectTransparency false in
def barycentricDualBoundaryPreimageIsColimit [Finite V] (face : SimplicialFace K) :
    IsColimit (barycentricDualBoundaryPreimageCocone K f face) := by
  let Cofaces := BarycentricProperCoface K face
  let B := barycentricDualBoundaryPreimage K f face
  let D (a : Cofaces) := barycentricDualBlockPreimage K f a.val
  let F := barycentricDualBoundaryPreimageDiagram K f face
  let c := barycentricDualBoundaryPreimageCocone K f face
  let : Finite (SimplicialFace K) := simplicialFace_finite K
  let : Finite Cofaces := Finite.of_injective (fun a : Cofaces => a.val) Subtype.val_injective
  have cover (x : B) : ∃ a : Cofaces, x.val ∈ D a := by
    exact Set.mem_iUnion.mp ((congrArg (fun S : Set M => x.val ∈ S)
      (barycentricDualBoundaryPreimage_eq_union K f face)).mp x.property)
  have compatible (s : Cocone F) (x : M) (a b : Cofaces) (ha : x ∈ D a) (hb : x ∈ D b) :
      s.ι.app (op a) (⟨x,ha⟩ : D a) = s.ι.app (op b) (⟨x,hb⟩ : D b) := by
    have hK : a.val.val ∪ b.val.val ∈ K := by
      by_contra h
      have hx : (f x).val ∈ barycentricDualBlock K a.val ∩ barycentricDualBlock K b.val := ⟨ha,hb⟩
      exact (notMem_empty _)
        ((congrArg (fun S : Set (StdSimplex ℝ (SimplicialFace K)) => (f x).val ∈ S)
          (barycentricDualBlock_inter_empty K a.val b.val h)).mp hx)
    let u : SimplicialFace K := ⟨a.val.val ∪ b.val.val,hK⟩
    have hau : a.val ≤ u := Finset.subset_union_left
    have hbu : b.val ≤ u := Finset.subset_union_right
    let j : Cofaces := ⟨u,a.property.trans_le hau⟩
    have hj : x ∈ D j :=
      (congrArg (fun S : Set (StdSimplex ℝ (SimplicialFace K)) => (f x).val ∈ S)
        (barycentricDualBlock_inter K a.val b.val hK)).mp ⟨ha,hb⟩
    let y : D j := ⟨x,hj⟩
    have Ea := ConcreteCategory.congr_hom (s.ι.naturality (homOfLE (show a ≤ j from hau)).op) y
    have Eb := ConcreteCategory.congr_hom (s.ι.naturality (homOfLE (show b ≤ j from hbu)).op) y
    change s.ι.app (op a) (⟨x,ha⟩ : D a) = s.ι.app (op j) y at Ea
    change s.ι.app (op b) (⟨x,hb⟩ : D b) = s.ι.app (op j) y at Eb
    exact Ea.trans Eb.symm
  let g (s : Cocone F) (x : B) : s.pt :=
    s.ι.app (op (cover x).choose) (⟨x.val,(cover x).choose_spec⟩ : D (cover x).choose)
  have g_eq (s : Cocone F) (x : B) (a : Cofaces) (ha : x.val ∈ D a) :
      g s x = s.ι.app (op a) (⟨x.val,ha⟩ : D a) :=
    compatible s x.val (cover x).choose a (cover x).choose_spec ha
  have g_cont (s : Cocone F) : Continuous (g s) := by
    let S (a : Cofaces) : Set B := Subtype.val ⁻¹' D a
    have hS : ⋃ a, S a = Set.univ := Set.eq_univ_of_forall fun x => Set.mem_iUnion.mpr (cover x)
    apply (locallyFinite_of_finite S).continuous hS
    · intro a
      exact (barycentricDualBlock_isClosed K a.val).preimage
        (continuous_subtype_val.comp (f.continuous.comp continuous_subtype_val))
    · intro a
      apply continuousOn_iff_continuous_domRestrict.mpr
      let e (x : S a) : D a := ⟨x.val.val,x.property⟩
      have he : Continuous e := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      have hEq : (S a).domRestrict (g s) = (s.ι.app (op a)) ∘ e := funext fun x => g_eq s x.val a x.property
      rw [hEq]
      exact (s.ι.app (op a)).hom.continuous.comp he
  refine (show IsColimit c from {
    desc := fun s => TopCat.ofHom ⟨g s,g_cont s⟩
    fac := ?_
    uniq := ?_ })
  · intro s a
    apply TopCat.ext
    intro x
    change D a.unop at x
    let xb : B := ⟨x.val,barycentricDualBlockPreimage_in_boundary K f a.unop x.property⟩
    change g s xb = s.ι.app a x
    exact g_eq s xb a.unop x.property
  · intro s m hm
    apply TopCat.ext
    intro x
    change B at x
    let a := (cover x).choose
    let y : D a := ⟨x.val,(cover x).choose_spec⟩
    have e := ConcreteCategory.congr_hom (hm (op a)) y
    change m x = g s x
    exact e

end CompactPreimages

end Novikov
