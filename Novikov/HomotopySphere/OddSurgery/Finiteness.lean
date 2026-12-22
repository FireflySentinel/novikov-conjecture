module

public import Novikov.HomotopySphere.Collar
public import Novikov.Transversality.Tubular
public import Novikov.HomotopySphere.OddSurgery.Modification
public import Novikov.HomotopySphere.OddSurgery.SphereHomology
public import Novikov.HomotopySphere.OddSurgery.Comparison

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace unitInterval
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open scoped Manifold ContDiff NNReal

namespace Novikov.HomotopySphere.OddSurgery

open SmoothCobordism (closedModel CompactManifold BoundaryParametrization)

universe u v

section Homology

variable {Y : Type u} [TopologicalSpace Y]

lemma fg_of_exact {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [AddGroup.FG A] [AddGroup.FG C] (f : A →+ B) (g : B →+ C)
    (h : ∀ b, g b = 0 → b ∈ f.range) : AddGroup.FG B := by
  have : Module.Finite ℤ A := Module.Finite.iff_addGroup_fg.2 ‹_›
  have : Module.Finite ℤ C := Module.Finite.iff_addGroup_fg.2 ‹_›
  have : IsNoetherian ℤ C := isNoetherian_of_isNoetherianRing_of_finite ℤ C
  have hf : (LinearMap.range f.toIntLinearMap).FG := by
    rw [LinearMap.range_eq_map]
    exact Module.Finite.fg_top.map _
  have hk : LinearMap.ker g.toIntLinearMap ≤ LinearMap.range f.toIntLinearMap :=
    fun b hb => h b hb
  have : IsNoetherian ℤ (LinearMap.range f.toIntLinearMap) :=
    isNoetherian_of_fg_of_noetherian _ hf
  have hB : Module.Finite ℤ B := by
    refine ⟨Submodule.fg_of_fg_map_of_fg_inf_ker g.toIntLinearMap
      (IsNoetherian.noetherian _) ?_⟩
    rw [top_inf_eq]
    exact hf.of_le hk
  exact Module.Finite.iff_addGroup_fg.1 hB

lemma fg_homology_of_homotopyEquiv {Z : Type v} [TopologicalSpace Z]
    (f : C(Y, Z)) (g : C(Z, Y)) (h : (g.comp f).Homotopic (ContinuousMap.id Y)) (n : ℕ)
    [AddGroup.FG (Homology ℤ Z n)] : AddGroup.FG (Homology ℤ Y n) :=
  AddGroup.fg_of_surjective (f := (homologyHom g n).toAddMonoidHom) fun a =>
    ⟨homologyHom f n a, by
      change homologyHom g n (homologyHom f n a) = a
      rw [homologyHom_comp_apply, homologyHom_congr h, homologyHom_id_apply]⟩

lemma fg_homology_congr {Z : Type v} [TopologicalSpace Z] (e : Y ≃ₜ Z) (n : ℕ)
    [AddGroup.FG (Homology ℤ Z n)] : AddGroup.FG (Homology ℤ Y n) :=
  fg_homology_of_homotopyEquiv (e : C(Y, Z)) (e.symm : C(Z, Y))
    (by rw [e.symm_comp_toContinuousMap]) n

lemma fg_homology_zero_unit : AddGroup.FG (Homology ℤ Unit 0) := by
  have : Finite (SingularSimplex Unit 0) := Finite.of_subsingleton
  have h : Module.Finite ℤ (SingularSimplex Unit 0 →₀ ℤ) := inferInstance
  have : AddGroup.FG (SingularSimplex Unit 0 →₀ ℤ) := Module.Finite.iff_addGroup_fg.1 h
  let q : (SingularSimplex Unit 0 →₀ ℤ) →+ Homology ℤ Unit 0 :=
    { toFun := fun c => (singularComplex ℤ Unit).cycleClass (n := 0) c trivial
      map_zero' := (singularComplex ℤ Unit).cycleClass_zero 0 (Submodule.zero_mem _)
      map_add' := fun a b => (singularComplex ℤ Unit).cycleClass_add (n := 0) trivial trivial }
  refine AddGroup.fg_of_surjective (f := q) fun a => ?_
  obtain ⟨c, hc, rfl⟩ := (singularComplex ℤ Unit).exists_representative 0 a
  exact ⟨c, rfl⟩

lemma fg_homology_of_subsingleton (n : ℕ) [Subsingleton (Homology ℤ Y n)] :
    AddGroup.FG (Homology ℤ Y n) :=
  AddGroup.fg_of_surjective (f := (0 : ℤ →+ Homology ℤ Y n))
    fun _ => ⟨0, Subsingleton.elim _ _⟩

lemma fg_homology_of_contractible [ContractibleSpace Y] (n : ℕ) :
    AddGroup.FG (Homology ℤ Y n) := by
  cases n with
  | zero =>
    have := fg_homology_zero_unit
    obtain ⟨y, hy⟩ := id_nullhomotopic Y
    exact fg_homology_of_homotopyEquiv (ContinuousMap.const Y ())
      (ContinuousMap.const Unit y) hy.symm 0
  | succ n =>
    have := subsingleton_of_contractible ℤ (X := Y) n
    exact fg_homology_of_subsingleton _

lemma fg_homology_of_isEmpty [IsEmpty Y] (n : ℕ) : AddGroup.FG (Homology ℤ Y n) := by
  have : IsEmpty (SingularSimplex Y n) := ⟨fun s => isEmptyElim (s (vertex 0))⟩
  have h : Subsingleton (SingularSimplex Y n →₀ ℤ) := inferInstance
  have : Subsingleton (Homology ℤ Y n) := by
    refine ⟨fun a b => ?_⟩
    obtain ⟨x, hx, rfl⟩ := (singularComplex ℤ Y).exists_representative n a
    obtain ⟨y, hy, rfl⟩ := (singularComplex ℤ Y).exists_representative n b
    obtain rfl : x = y := h.elim x y
    rfl
  exact fg_homology_of_subsingleton _

lemma fg_homology_union {A B : Set Y} (hA : IsOpen A) (hB : IsOpen B) (hc : A ∪ B = univ)
    (h₁ : ∀ n, AddGroup.FG (Homology ℤ A n)) (h₂ : ∀ n, AddGroup.FG (Homology ℤ B n))
    (h₃ : ∀ n, AddGroup.FG (Homology ℤ (Subtype.val ⁻¹' A : Set B) n)) (n : ℕ) :
    AddGroup.FG (Homology ℤ Y n) := by
  let f : C(B, Y) := ⟨Subtype.val, continuous_subtype_val⟩
  have hf : IsOpenEmbedding f := hB.isOpenEmbedding_subtypeVal
  have hcover : range f ∪ A = univ := by
    rw [show range f = B from Subtype.range_val, union_comm, hc]
  let P : Set B := f ⁻¹' A
  have hpair (m : ℕ) : AddGroup.FG ((pairComplex P).Homology m) := by
    let sP := (supportedComplex ℤ P).shortExact
    have := h₂ m
    cases m with
    | zero =>
      exact AddGroup.fg_of_surjective
        (f := ((supportedComplex ℤ P).projection.homologyMap 0).toAddMonoidHom)
        sP.surjective_zero
    | succ m =>
      have := h₃ m
      have : AddGroup.FG ((supportedComplex ℤ P).complex.Homology m) :=
        AddGroup.fg_of_surjective (f := ((subspaceMap ℤ P).homologyMap m).toAddMonoidHom)
          (subspace_surjective P m)
      exact fg_of_exact ((supportedComplex ℤ P).projection.homologyMap (m + 1)).toAddMonoidHom
        (sP.connecting m).toAddMonoidHom fun z hz => (sP.exact_right m z).1 hz
  have : AddGroup.FG ((pairComplex A).Homology n) := by
    have := hpair n
    exact AddGroup.fg_of_surjective
      (f := ((excisionMap f (U := A)).homologyMap n).toAddMonoidHom)
      (Relative.excision ℤ f hA hf hcover n).2
  have := h₁ n
  exact fg_of_exact (homologyHom (Chains.inclusion A) n).toAddMonoidHom
    ((supportedComplex ℤ A).projection.homologyMap n).toAddMonoidHom fun z hz =>
      (exact_inclusion_projection A n z).1 hz

def preimageHomeomorph {A C : Set Y} (h : A ⊆ C) : (Subtype.val ⁻¹' A : Set C) ≃ₜ A where
  toFun x := ⟨x.1.1, x.2⟩
  invFun x := ⟨⟨x.1, h x.2⟩, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

lemma fg_homology_union_sets {A B : Set Y} (hA : IsOpen A) (hB : IsOpen B)
    (h₁ : ∀ n, AddGroup.FG (Homology ℤ A n)) (h₂ : ∀ n, AddGroup.FG (Homology ℤ B n))
    (h₃ : ∀ n, AddGroup.FG (Homology ℤ (A ∩ B : Set Y) n)) (n : ℕ) :
    AddGroup.FG (Homology ℤ (A ∪ B : Set Y) n) := by
  let A' : Set (A ∪ B : Set Y) := Subtype.val ⁻¹' A
  let B' : Set (A ∪ B : Set Y) := Subtype.val ⁻¹' B
  have hA' : IsOpen A' := hA.preimage continuous_subtype_val
  have hB' : IsOpen B' := hB.preimage continuous_subtype_val
  have hc : A' ∪ B' = univ := eq_univ_of_forall fun x => x.2
  refine fg_homology_union (A := A') (B := B') hA' hB' hc (fun m => ?_) (fun m => ?_)
    (fun m => ?_) n
  · have := h₁ m
    exact fg_homology_congr (preimageHomeomorph subset_union_left) m
  · have := h₂ m
    exact fg_homology_congr (preimageHomeomorph subset_union_right) m
  · have := h₃ m
    let e : (Subtype.val ⁻¹' A' : Set B') ≃ₜ (A ∩ B : Set Y) :=
      { toFun := fun x => ⟨x.1.1.1, x.2, x.1.2⟩
        invFun := fun x => ⟨⟨⟨x.1, Or.inl x.2.1⟩, x.2.2⟩, x.2.1⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := (continuous_subtype_val.comp
          (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _
        continuous_invFun := ((continuous_subtype_val.subtype_mk _).subtype_mk _).subtype_mk _ }
    exact fg_homology_congr e m

lemma fg_homology_biUnion_convex {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (l : List (Set E)) (hl : ∀ s ∈ l, IsOpen s ∧ Convex ℝ s) (n : ℕ) :
    AddGroup.FG (Homology ℤ (⋃ s ∈ l, s : Set E) n) := by
  induction hm : l.length using Nat.strong_induction_on generalizing l n with
  | _ m ih =>
    cases l with
    | nil =>
      have : IsEmpty (⋃ s ∈ ([] : List (Set E)), s : Set E) :=
        ⟨fun x => by simpa using x.2⟩
      exact fg_homology_of_isEmpty n
    | cons a l =>
      have ha := hl a List.mem_cons_self
      have hl' : ∀ s ∈ l, IsOpen s ∧ Convex ℝ s := fun s hs => hl s (List.mem_cons_of_mem _ hs)
      have e : (⋃ s ∈ a :: l, s) = a ∪ ⋃ s ∈ l, s := by
        ext x
        simp
      refine (congrArg (fun T : Set E => AddGroup.FG (Homology ℤ T n)) e).mpr ?_
      have hlen : l.length < m := by
        rw [← hm]
        exact Nat.lt_succ_self _
      refine fg_homology_union_sets ha.1
        (isOpen_biUnion fun s hs => (hl' s hs).1) (fun i => ?_) (fun i => ?_) (fun i => ?_) n
      · rcases a.eq_empty_or_nonempty with h | h
        · have : IsEmpty a := isEmpty_coe_sort.2 h
          exact fg_homology_of_isEmpty i
        · have := ha.2.contractibleSpace h
          exact fg_homology_of_contractible i
      · exact ih _ hlen l hl' i rfl
      · have e' : a ∩ (⋃ s ∈ l, s) = ⋃ s ∈ l.map (a ∩ ·), s := by
          ext x
          simp
        refine (congrArg (fun T : Set E => AddGroup.FG (Homology ℤ T i)) e').mpr ?_
        refine ih _ (by rwa [List.length_map]) (l.map (a ∩ ·)) (fun s hs => ?_) i rfl
        obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hs
        exact ⟨ha.1.inter (hl' t ht).1, ha.2.inter (hl' t ht).2⟩

end Homology

section Interior

variable {n : ℕ} {V : CompactManifold.{u} (manifoldModel (n + 1))}

def positiveChart (n : ℕ) :
    OpenPartialHomeomorph (ManifoldHalfSpace (n + 1)) (Fin (n + 1) → ℝ) where
  toFun := manifoldModel (n + 1)
  invFun := (manifoldModel (n + 1)).symm
  source := {x | 0 < x.1 0}
  target := {v | 0 < v 0}
  map_source' _ h := h
  map_target' v h := by
    change 0 < ((manifoldModel (n + 1)).symm v).1 0
    have e : manifoldModel (n + 1) ((manifoldModel (n + 1)).symm v) = v :=
      (manifoldModel (n + 1)).right_inv (by
        rw [range_manifoldModel]
        exact le_of_lt (show 0 < v 0 from h))
    change ((manifoldModel (n + 1)).symm v).1 = v at e
    rw [e]
    exact h
  left_inv' x _ := (manifoldModel (n + 1)).left_inv x
  right_inv' v h := (manifoldModel (n + 1)).right_inv (by
    rw [range_manifoldModel]
    exact le_of_lt (show 0 < v 0 from h))
  open_source := isOpen_lt continuous_const
    ((continuous_apply 0).comp continuous_subtype_val)
  open_target := isOpen_lt continuous_const (continuous_apply 0)
  continuousOn_toFun := (manifoldModel (n + 1)).continuous.continuousOn
  continuousOn_invFun := (manifoldModel (n + 1)).continuous_symm.continuousOn

lemma positive_chartAt {x : V} (h : (manifoldModel (n + 1)).IsInteriorPoint x) :
    0 < (chartAt (ManifoldHalfSpace (n + 1)) x x).1 0 := by
  have h' : extChartAt (manifoldModel (n + 1)) x x ∈
      interior (range (manifoldModel (n + 1))) := h
  rw [range_manifoldModel, interior_closedHalfSpace] at h'
  exact h'

def interiorChart (Ω : Opens V) (y : Ω) : OpenPartialHomeomorph Ω (Fin (n + 1) → ℝ) :=
  ((Ω.openPartialHomeomorphSubtypeCoe ⟨y⟩).trans
    (chartAt (ManifoldHalfSpace (n + 1)) y.1)).trans (positiveChart n)

@[implicit_reducible]
def interiorChartedSpace (Ω : Opens V)
    (h : ∀ y : Ω, (manifoldModel (n + 1)).IsInteriorPoint y.1) :
    ChartedSpace (Fin (n + 1) → ℝ) Ω where
  atlas := range (interiorChart Ω)
  chartAt := interiorChart Ω
  mem_chart_source y := ⟨⟨mem_univ _, mem_chart_source (ManifoldHalfSpace (n + 1)) y.1⟩,
    positive_chartAt (h y)⟩
  chart_mem_atlas y := mem_range_self y

lemma contDiffOn_interiorChart_transition (Ω : Opens V) (y z : Ω) :
    ContDiffOn ℝ ∞ (fun v => interiorChart Ω z ((interiorChart Ω y).symm v))
      ((interiorChart Ω y).symm.trans (interiorChart Ω z)).source := by
  let e := chartAt (ManifoldHalfSpace (n + 1)) y.1
  let e' := chartAt (ManifoldHalfSpace (n + 1)) z.1
  have hg : e.symm.trans e' ∈ contDiffGroupoid ∞ (manifoldModel (n + 1)) :=
    HasGroupoid.compatible (chart_mem_atlas _ _) (chart_mem_atlas _ _)
  have h := (contMDiffOn_of_mem_contDiffGroupoid hg)
  rw [contMDiffOn_iff] at h
  have h' := h.2 ⟨fun _ => 0, fun _ _ => le_rfl⟩ ⟨fun _ => 0, fun _ _ => le_rfl⟩
  have hsub : ((interiorChart Ω y).symm.trans (interiorChart Ω z)).source ⊆
      (extChartAt (manifoldModel (n + 1))
        (⟨fun _ => 0, fun _ _ => le_rfl⟩ : ManifoldHalfSpace (n + 1))).target ∩
      (extChartAt (manifoldModel (n + 1))
        (⟨fun _ => 0, fun _ _ => le_rfl⟩ : ManifoldHalfSpace (n + 1))).symm ⁻¹'
        ((e.symm.trans e').source ∩ (e.symm.trans e') ⁻¹'
          (extChartAt (manifoldModel (n + 1))
            (⟨fun _ => 0, fun _ _ => le_rfl⟩ : ManifoldHalfSpace (n + 1))).source) := by
    intro v hv
    have hv₁ : v ∈ (interiorChart Ω y).target := hv.1
    have hv₂ : (interiorChart Ω y).symm v ∈ (interiorChart Ω z).source := hv.2
    have hpos : 0 < v 0 := hv₁.1
    have hrange : v ∈ range (manifoldModel (n + 1)) := by
      rw [range_manifoldModel]
      exact le_of_lt hpos
    have h₁ : (manifoldModel (n + 1)).symm v ∈ e.target := hv₁.2.1
    have h₂ : e.symm ((manifoldModel (n + 1)).symm v) ∈ Ω := by
      have h := hv₁.2.2
      change e.symm ((manifoldModel (n + 1)).symm v) ∈
        (Ω.openPartialHomeomorphSubtypeCoe ⟨y⟩).target at h
      simpa using h
    have h₃ : (((interiorChart Ω y).symm v : Ω) : V) =
        e.symm ((manifoldModel (n + 1)).symm v) := by
      change (((Ω.openPartialHomeomorphSubtypeCoe ⟨y⟩).symm
        (e.symm ((manifoldModel (n + 1)).symm v)) : Ω) : V) = _
      exact (Ω.openPartialHomeomorphSubtypeCoe ⟨y⟩).right_inv (by simpa using h₂)
    refine ⟨?_, ?_, ?_⟩
    · simpa using hrange
    · change (manifoldModel (n + 1)).symm v ∈ (e.symm.trans e').source
      refine ⟨h₁, ?_⟩
      have h := hv₂.1.2
      change (((interiorChart Ω y).symm v : Ω) : V) ∈ e'.source at h
      rwa [h₃] at h
    · change (e.symm.trans e') ((manifoldModel (n + 1)).symm v) ∈
        (extChartAt (manifoldModel (n + 1))
          (⟨fun _ => 0, fun _ _ => le_rfl⟩ : ManifoldHalfSpace (n + 1))).source
      simp
  refine (h'.mono hsub).congr fun v hv => ?_
  have hv₁ : v ∈ (interiorChart Ω y).target := hv.1
  have h₂ : e.symm ((manifoldModel (n + 1)).symm v) ∈ Ω := by
    have h := hv₁.2.2
    change e.symm ((manifoldModel (n + 1)).symm v) ∈
      (Ω.openPartialHomeomorphSubtypeCoe ⟨y⟩).target at h
    simpa using h
  have h₃ : (((interiorChart Ω y).symm v : Ω) : V) =
      e.symm ((manifoldModel (n + 1)).symm v) := by
    change (((Ω.openPartialHomeomorphSubtypeCoe ⟨y⟩).symm
      (e.symm ((manifoldModel (n + 1)).symm v)) : Ω) : V) = _
    exact (Ω.openPartialHomeomorphSubtypeCoe ⟨y⟩).right_inv (by simpa using h₂)
  change manifoldModel (n + 1) (e' (((interiorChart Ω y).symm v : Ω) : V)) = _
  rw [h₃]
  rfl

lemma isManifold_interior (Ω : Opens V)
    (h : ∀ y : Ω, (manifoldModel (n + 1)).IsInteriorPoint y.1) :
    letI := interiorChartedSpace Ω h
    IsManifold 𝓘(ℝ, Fin (n + 1) → ℝ) ∞ Ω := by
  let := interiorChartedSpace Ω h
  refine isManifold_of_contDiffOn _ _ _ ?_
  rintro _ _ ⟨y, rfl⟩ ⟨z, rfl⟩
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.comp_id,
    Function.id_comp, preimage_id_eq, id_eq, range_id, inter_univ]
  exact contDiffOn_interiorChart_transition Ω y z

end Interior

section Retract

variable {n : ℕ} {B : CompactManifold.{u} (closedModel n)}
  {V : CompactManifold.{u} (manifoldModel (n + 1))}

lemma exists_push_into_interior_of_disjoint [Nonempty B] (β : BoundaryParametrization B V)
    (K : Set V) (hK : IsCompact K) (hKβ : Disjoint K (range β.toFun)) :
    ∃ H : C(I × V, V), (∀ x, H (0, x) = x) ∧ (∀ x, H (1, x) ∉ range β.toFun) ∧
      (∀ s x, x ∉ range β.toFun → H (s, x) ∉ range β.toFun) ∧ ∀ s x, H (s, x) ∈ K ↔ x ∈ K := by
  obtain ⟨c, hc, hc0⟩ := exists_collar β.isSmoothEmbedding β.range_eq.le
  let κ₀ : B × ℝ≥0 → V := fun p => c (p.1, halfLineHomeomorph p.2)
  have hκ₀ : IsOpenEmbedding κ₀ := hc.isOpenEmbedding.comp
    (IsOpenEmbedding.id.prodMap halfLineHomeomorph.isOpenEmbedding)
  have hκ₀0 (b : B) : κ₀ (b, 0) = β b := hc0 b
  obtain ⟨δ, hδ, hKδ⟩ : ∃ δ : ℝ≥0, 0 < δ ∧ ∀ (b : B) (t : ℝ≥0), t ≤ δ → κ₀ (b, t) ∉ K := by
    obtain ⟨O, O', -, hO', hO, h0, h⟩ := generalized_tube_lemma
      (isCompact_univ : IsCompact (univ : Set B)) (isCompact_singleton (x := (0 : ℝ≥0)))
      (hK.isClosed.isOpen_compl.preimage hκ₀.continuous) (by
        rintro ⟨b, t⟩ ⟨-, ht⟩
        rw [mem_singleton_iff] at ht
        subst ht
        intro hmem
        change κ₀ (b, 0) ∈ K at hmem
        rw [hκ₀0] at hmem
        exact Set.disjoint_left.1 hKβ hmem (mem_range_self b))
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hO' 0 (h0 rfl)
    refine ⟨Real.toNNReal (ε / 2), Real.toNNReal_pos.2 (half_pos hε), fun b t ht => ?_⟩
    refine h ⟨hO (mem_univ b), hball ?_⟩
    rw [Metric.mem_ball, NNReal.dist_eq, NNReal.coe_zero, sub_zero]
    have h1 : (t : ℝ) ≤ ε / 2 :=
      (NNReal.coe_le_coe.2 ht).trans_eq (Real.coe_toNNReal _ (half_pos hε).le)
    exact abs_lt.2 ⟨(neg_neg_of_pos hε).trans_le t.coe_nonneg, h1.trans_lt (half_lt_self hε)⟩
  let κ : B × ℝ≥0 → V := κ₀ ∘ Prod.map id (Homeomorph.mulLeft₀ δ hδ.ne')
  have hκ : IsOpenEmbedding κ :=
    hκ₀.comp (IsOpenEmbedding.id.prodMap (Homeomorph.mulLeft₀ δ hδ.ne').isOpenEmbedding)
  have hκ0 (b : B) : κ (b, 0) = β b := by
    change κ₀ (b, δ * 0) = β b
    rw [mul_zero, hκ₀0]
  have hCK : ∀ q : B × ℝ≥0, q.2 ≤ 1 → κ q ∉ K := fun q hq =>
    hKδ q.1 (δ * q.2) (mul_le_of_le_one_right zero_le hq)
  have : Nonempty (B × ℝ≥0) := ⟨(Classical.arbitrary B, 0)⟩
  let E := hκ.toOpenPartialHomeomorph κ
  have hEκ (p : B × ℝ≥0) : E.symm (κ p) = p := hκ.toOpenPartialHomeomorph_left_inv κ
  let C : Set V := κ '' (univ ×ˢ Iic 1)
  have hC : IsClosed C := ((isCompact_univ.prod (show IsCompact (Iic (1 : ℝ≥0)) by
    rw [show Iic (1 : ℝ≥0) = Icc 0 1 from (Icc_bot (a := (1 : ℝ≥0))).symm]
    exact isCompact_Icc)).image hκ.continuous).isClosed
  let shift : I × ℝ≥0 → ℝ≥0 := fun p =>
    p.2 + Real.toNNReal ((p.1 : ℝ) * max 0 (1 - (p.2 : ℝ)) / 2)
  have hshift : Continuous shift := continuous_snd.add (continuous_real_toNNReal.comp
    (((continuous_subtype_val.comp continuous_fst).mul (continuous_const.max
      (continuous_const.sub (NNReal.continuous_coe.comp continuous_snd)))).div_const 2))
  have hshift1 (s : I) (t : ℝ≥0) (ht : 1 ≤ t) : shift (s, t) = t := by
    have h : max 0 (1 - (t : ℝ)) = 0 := max_eq_left (by
      have : (1 : ℝ) ≤ t := ht
      linarith)
    change t + Real.toNNReal ((s : ℝ) * max 0 (1 - (t : ℝ)) / 2) = t
    rw [h, mul_zero, zero_div, Real.toNNReal_zero, add_zero]
  classical
  let H : I × V → V := fun p =>
    if p.2 ∈ range κ then κ ((E.symm p.2).1, shift (p.1, (E.symm p.2).2)) else p.2
  have hHκ (s : I) (q : B × ℝ≥0) : H (s, κ q) = κ (q.1, shift (s, q.2)) := by
    change (if κ q ∈ range κ then κ ((E.symm (κ q)).1, shift (s, (E.symm (κ q)).2))
      else κ q) = _
    rw [ite_eq_left (mem_range_self q), hEκ]
  have hHfix (s : I) (x : V) (hx : x ∉ C) : H (s, x) = x := by
    by_cases h : x ∈ range κ
    · obtain ⟨q, rfl⟩ := h
      have hq : 1 ≤ q.2 := by
        by_contra hq
        exact hx ⟨q, ⟨mem_univ _, (not_le.1 hq).le⟩, rfl⟩
      rw [hHκ, hshift1 s _ hq]
    · exact ite_eq_right h
  have hHc : Continuous H := by
    refine continuous_iff_continuousAt.2 fun p => ?_
    by_cases hp : p.2 ∈ range κ
    · have hU : IsOpen {p : I × V | p.2 ∈ range κ} := hκ.isOpen_range.preimage continuous_snd
      refine ContinuousOn.continuousAt (s := {p : I × V | p.2 ∈ range κ}) ?_ (hU.mem_nhds hp)
      have hE : ContinuousOn (fun p : I × V => E.symm p.2) {p : I × V | p.2 ∈ range κ} :=
        E.continuousOn_symm.comp continuous_snd.continuousOn fun q hq => by
          rw [hκ.toOpenPartialHomeomorph_target]
          exact hq
      have h : ContinuousOn
          (fun p : I × V => κ ((E.symm p.2).1, shift (p.1, (E.symm p.2).2)))
          {p : I × V | p.2 ∈ range κ} :=
        hκ.continuous.comp_continuousOn ((continuous_fst.comp_continuousOn hE).prodMk
          (hshift.comp_continuousOn (continuous_fst.continuousOn.prodMk
            (continuous_snd.comp_continuousOn hE))))
      exact h.congr fun q hq => ite_eq_left hq
    · have hpC : p.2 ∉ C := fun ⟨q, _, hq⟩ => hp ⟨q, hq⟩
      have hU : IsOpen {p : I × V | p.2 ∉ C} := hC.isOpen_compl.preimage continuous_snd
      exact continuous_snd.continuousAt.congr
        (Filter.eventuallyEq_of_mem (hU.mem_nhds hpC) fun q hq => (hHfix q.1 q.2 hq).symm)
  have hH0 (x : V) : H (0, x) = x := by
    by_cases h : x ∈ range κ
    · obtain ⟨q, rfl⟩ := h
      rw [hHκ]
      have e : shift (0, q.2) = q.2 := by
        change q.2 + Real.toNNReal (((0 : I) : ℝ) * max 0 (1 - (q.2 : ℝ)) / 2) = q.2
        rw [Set.Icc.coe_zero, zero_mul, zero_div, Real.toNNReal_zero, add_zero]
      rw [e]
    · exact ite_eq_right h
  have hpos (s : I) (q : B × ℝ≥0) (hq : 0 < shift (s, q.2)) : H (s, κ q) ∉ range β.toFun := by
    rintro ⟨b, hb⟩
    change β b = H (s, κ q) at hb
    rw [← hκ0, hHκ] at hb
    exact hq.ne (congrArg Prod.snd (hκ.injective hb))
  have hint (s : I) (x : V) (hx : x ∉ range β.toFun) : H (s, x) ∉ range β.toFun := by
    by_cases h : x ∈ range κ
    · obtain ⟨q, rfl⟩ := h
      refine hpos s q (lt_of_lt_of_le (pos_iff_ne_zero.2 fun h0 => hx ?_) le_self_add)
      exact ⟨q.1, ((hκ0 q.1).symm.trans (congrArg κ (Prod.ext rfl h0.symm)))⟩
    · rwa [show H (s, x) = x from ite_eq_right h]
  refine ⟨⟨H, hHc⟩, hH0, fun x => ?_, hint, fun s x => ?_⟩
  · by_cases h : x ∈ range κ
    · obtain ⟨q, rfl⟩ := h
      by_cases h0 : q.2 = 0
      · refine hpos 1 q ?_
        rw [h0]
        change 0 < 0 + Real.toNNReal (((1 : I) : ℝ) * max 0 (1 - ((0 : ℝ≥0) : ℝ)) / 2)
        rw [zero_add, Real.toNNReal_pos, Set.Icc.coe_one, NNReal.coe_zero]
        norm_num
      · exact hpos 1 q (lt_of_lt_of_le (pos_iff_ne_zero.2 h0) le_self_add)
    · change H (1, x) ∉ range β.toFun
      rw [show H (1, x) = x from ite_eq_right h]
      exact fun ⟨b, hb⟩ => h ⟨(b, 0), (hκ0 b).trans hb⟩
  · change H (s, x) ∈ K ↔ x ∈ K
    by_cases hx : x ∈ C
    swap
    · rw [hHfix s x hx]
    obtain ⟨q, ⟨-, hq⟩, rfl⟩ := hx
    have hq1 : q.2 ≤ 1 := hq
    have hs1 : shift (s, q.2) ≤ 1 := by
      have h1 : (q.2 : ℝ) ≤ 1 := hq1
      have h2 : max 0 (1 - (q.2 : ℝ)) = 1 - (q.2 : ℝ) := max_eq_right (by linarith)
      have h3 : (s : ℝ) * (1 - (q.2 : ℝ)) / 2 ≤ 1 - (q.2 : ℝ) := by
        have := mul_le_of_le_one_left (sub_nonneg.2 h1) s.2.2
        linarith [sub_nonneg.2 h1]
      change q.2 + Real.toNNReal ((s : ℝ) * max 0 (1 - (q.2 : ℝ)) / 2) ≤ 1
      rw [h2, ← NNReal.coe_le_coe, NNReal.coe_add, NNReal.coe_one, Real.coe_toNNReal _
        (div_nonneg (mul_nonneg s.2.1 (sub_nonneg.2 h1)) zero_le_two)]
      linarith
    rw [hHκ]
    exact iff_of_false (hCK (q.1, _) hs1) (hCK q hq1)

lemma exists_push_into_interior [Nonempty B] (β : BoundaryParametrization B V) :
    ∃ h : C(V, V), (ContinuousMap.id V).Homotopic h ∧ ∀ x, h x ∉ range β.toFun := by
  obtain ⟨H, h0, h1, -, -⟩ := exists_push_into_interior_of_disjoint β ∅ isCompact_empty
    (empty_disjoint _)
  exact ⟨⟨fun x => H (1, x), H.continuous.comp (continuous_const.prodMk continuous_id)⟩,
    ⟨{ toContinuousMap := H, map_zero_left := h0, map_one_left := fun _ => rfl }⟩, h1⟩

theorem exists_homotopy_retract_of_balls [Nonempty B] (β : BoundaryParametrization B V) :
    ∃ (N : ℕ) (l : List (Set (ULift.{u} (EuclideanSpace ℝ (Fin N)))))
      (f : C(V, (⋃ s ∈ l, s : Set (ULift.{u} (EuclideanSpace ℝ (Fin N))))))
      (g : C((⋃ s ∈ l, s : Set (ULift.{u} (EuclideanSpace ℝ (Fin N)))), V)),
      (∀ s ∈ l, IsOpen s ∧ Convex ℝ s) ∧ (g.comp f).Homotopic (ContinuousMap.id V) := by
  rcases isEmpty_or_nonempty V with hV | hV
  · exact ⟨0, [], ⟨fun x => hV.elim x, continuous_of_discreteTopology⟩,
      ⟨fun x => by
        have h := x.2
        simp at h, by
        have : IsEmpty (⋃ s ∈ ([] : List (Set (ULift.{u} (EuclideanSpace ℝ (Fin 0))))), s :
            Set (ULift.{u} (EuclideanSpace ℝ (Fin 0)))) := ⟨fun x => by simpa using x.2⟩
        exact continuous_of_discreteTopology⟩, by simp,
      by
        have e : ∀ f : C(V, V), f = ContinuousMap.id V := fun f => by
          ext x
          exact hV.elim x
        rw [e (ContinuousMap.comp _ _)]⟩
  obtain ⟨h, hh, hint⟩ := exists_push_into_interior β
  have hβ : Continuous β.toFun := β.isSmoothEmbedding.isEmbedding.continuous
  let Ω : Opens V := ⟨(range β.toFun)ᶜ, (isCompact_range hβ).isClosed.isOpen_compl⟩
  have hΩ (y : Ω) : (manifoldModel (n + 1)).IsInteriorPoint y.1 := by
    refine (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).2 fun hb => y.2 ?_
    rw [β.range_eq]
    exact hb
  let := interiorChartedSpace Ω hΩ
  have := isManifold_interior Ω hΩ
  let h' : C(V, Ω) := ⟨fun x => ⟨h x, hint x⟩, h.continuous.subtype_mk _⟩
  have : Nonempty Ω := ⟨h' (Classical.arbitrary V)⟩
  obtain ⟨N, j, hjs, hj, hjd⟩ := Transversality.exists_closedEmbedding (m := n + 1) Ω
  obtain ⟨π, hπj, hπs⟩ := Transversality.exists_smooth_nearestPoint j hj hjs hjd
  let U : Set (EuclideanSpace ℝ (Fin N)) := interior {w | ContinuousAt π w}
  have hjU (y : Ω) : j y ∈ U := mem_interior_iff_mem_nhds.2
    ((hπs y).mono fun w hw => hw.continuousAt)
  have hπU : ContinuousOn π U := fun w hw =>
    (show ContinuousAt π w from interior_subset (s := {w | ContinuousAt π w}) hw).continuousWithinAt
  let K : Set (EuclideanSpace ℝ (Fin N)) := range (j ∘ h')
  have hK : IsCompact K := isCompact_range (hj.continuous.comp h'.continuous)
  have hKU : K ⊆ U := by
    rintro _ ⟨x, rfl⟩
    exact hjU _
  choose r hr0 hr using fun w : U => Metric.isOpen_iff.1 isOpen_interior w.1 w.2
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun w : U => ball w.1 (r w)) (fun _ => isOpen_ball)
    fun w hw => mem_iUnion.2 ⟨⟨w, hKU hw⟩, mem_ball_self (hr0 _)⟩
  let l : List (Set (ULift.{u} (EuclideanSpace ℝ (Fin N)))) :=
    t.toList.map fun w => ULift.down ⁻¹' ball w.1 (r w)
  have hmem (z : ULift.{u} (EuclideanSpace ℝ (Fin N))) :
      z ∈ (⋃ s ∈ l, s) ↔ ∃ w ∈ t, z.down ∈ ball w.1 (r w) := by
    simp only [l, List.mem_map, Finset.mem_toList, mem_iUnion, exists_prop]
    constructor
    · rintro ⟨s, ⟨w, hw, rfl⟩, hz⟩
      exact ⟨w, hw, hz⟩
    · rintro ⟨w, hw, hz⟩
      exact ⟨_, ⟨w, hw, rfl⟩, hz⟩
  have hCU (z : (⋃ s ∈ l, s : Set (ULift.{u} (EuclideanSpace ℝ (Fin N))))) : z.1.down ∈ U := by
    obtain ⟨w, _, hw⟩ := (hmem _).1 z.2
    exact hr w hw
  have hfC (x : V) : ULift.up (j (h' x)) ∈ (⋃ s ∈ l, s) := by
    obtain ⟨w, hw⟩ := mem_iUnion.1 (ht ⟨x, rfl⟩)
    obtain ⟨hwt, hwb⟩ := mem_iUnion.1 hw
    exact (hmem _).2 ⟨w, hwt, hwb⟩
  let f : C(V, (⋃ s ∈ l, s : Set (ULift.{u} (EuclideanSpace ℝ (Fin N))))) :=
    ⟨fun x => ⟨_, hfC x⟩,
      (continuous_uliftUp.comp (hj.continuous.comp h'.continuous)).subtype_mk _⟩
  let g : C((⋃ s ∈ l, s : Set (ULift.{u} (EuclideanSpace ℝ (Fin N)))), V) :=
    ⟨fun z => (π z.1.down).1, continuous_subtype_val.comp
      (hπU.comp_continuous (continuous_uliftDown.comp continuous_subtype_val) hCU)⟩
  refine ⟨N, l, f, g, fun s hs => ?_, ?_⟩
  · obtain ⟨w, _, rfl⟩ := List.mem_map.1 hs
    exact ⟨isOpen_ball.preimage continuous_uliftDown,
      (convex_ball w.1 (r w)).linear_preimage
        (ULift.moduleEquiv (R := ℝ) (M := EuclideanSpace ℝ (Fin N))).toLinearMap⟩
  · have e : g.comp f = h := by
      ext x
      change (π (j (h' x))).1 = h x
      rw [hπj]
      rfl
    rw [e]
    exact hh.symm

theorem fg_integralHomology_of_boundary [Nonempty B] (β : BoundaryParametrization B V) (i : ℕ) :
    AddGroup.FG (integralHomology (TopCat.of V) i) := by
  obtain ⟨N, l, f, g, hl, hgf⟩ := exists_homotopy_retract_of_balls β
  have := fg_homology_biUnion_convex l hl i
  have := fg_homology_of_homotopyEquiv f g hgf i
  exact AddGroup.fg_of_surjective (f := (homologyEquiv V i).symm.toAddEquiv.toAddMonoidHom)
    (homologyEquiv V i).symm.surjective

end Retract

end Novikov.HomotopySphere.OddSurgery
