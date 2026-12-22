module

public import Novikov.StableHomeomorphism.End.Acyclic.Far
public import Novikov.SmoothCobordism.Fundamental.Exchange

@[expose] public section

noncomputable section

open Set Function Topology Metric
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open Novikov.SmoothCobordism Novikov.Fibering
open scoped Manifold ContDiff unitInterval

namespace Novikov.EndCollar

universe u

theorem finite_of_fg {M : Type*} [AddCommGroup M] [Module ℤ M] (h : AddGroup.FG M) :
    Module.Finite ℤ M := by
  have := (Module.Finite.iff_addGroup_fg (G := M)).2 h
  convert this
  exact Subsingleton.elim _ _

theorem fg_of_finite {M : Type*} [AddCommGroup M] [Module ℤ M] (h : Module.Finite ℤ M) :
    AddGroup.FG M :=
  (Module.Finite.iff_addGroup_fg (G := M)).1 (by
    convert h
    exact Subsingleton.elim _ _)

theorem fg_of_exact {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [Module ℤ A] [Module ℤ B] [Module ℤ C] {f : A →ₗ[ℤ] B} {g : B →ₗ[ℤ] C} (h : Exact f g)
    (hA : AddGroup.FG A) (hC : AddGroup.FG C) : AddGroup.FG B := by
  have := finite_of_fg hA
  have := finite_of_fg hC
  refine fg_of_finite ⟨Submodule.fg_of_fg_map_of_fg_inf_ker g (IsNoetherian.noetherian _) ?_⟩
  rw [top_inf_eq, h.linearMap_ker_eq, ← Submodule.map_top]
  exact Module.Finite.fg_top.map _

section Pair

variable {X : Type u} [TopologicalSpace X] (A : Set X)

theorem subsingleton_relative_zero
    (hs : Surjective (Homology.map ℤ (Chains.inclusion A) 0)) :
    Subsingleton ((Relative.complex ℤ A).Homology 0) := by
  have E := (Chains.supportedComplex ℤ A).shortExact
  refine subsingleton_of_forall_eq 0 fun x => ?_
  obtain ⟨y, rfl⟩ := E.surjective_zero x
  obtain ⟨z, rfl⟩ := hs y
  rw [← Relative.inclusion_subspaceEquiv]
  exact (E.exact_middle 0 _).2 ⟨_, rfl⟩

theorem subsingleton_relative_succ (n : ℕ)
    (hs : Surjective (Homology.map ℤ (Chains.inclusion A) (n + 1)))
    (hi : Injective (Homology.map ℤ (Chains.inclusion A) n)) :
    Subsingleton ((Relative.complex ℤ A).Homology (n + 1)) := by
  have E := (Chains.supportedComplex ℤ A).shortExact
  refine subsingleton_of_forall_eq 0 fun x => ?_
  have hc : E.connecting n x = 0 := by
    obtain ⟨y, hy⟩ := (Relative.subspaceEquiv ℤ A n).surjective (E.connecting n x)
    have h0 : (Chains.supportedComplex ℤ A).inclusion.homologyMap n (E.connecting n x) = 0 :=
      (E.exact_left n _).2 ⟨x, rfl⟩
    rw [← hy, Relative.inclusion_subspaceEquiv] at h0
    rw [← hy, hi (h0.trans (map_zero _).symm), map_zero]
  obtain ⟨y, rfl⟩ := (E.exact_right n x).1 hc
  obtain ⟨z, rfl⟩ := hs y
  rw [← Relative.inclusion_subspaceEquiv]
  exact (E.exact_middle (n + 1) _).2 ⟨_, rfl⟩

theorem fg_relative_succ (n : ℕ) (hX : AddGroup.FG (Homology ℤ X (n + 1)))
    (hA : AddGroup.FG (Homology ℤ A n)) :
    AddGroup.FG ((Relative.complex ℤ A).Homology (n + 1)) := by
  have E := (Chains.supportedComplex ℤ A).shortExact
  have h₁ : AddGroup.FG ((Chains.supportedComplex ℤ A).complex.Homology n) :=
    AddGroup.fg_of_surjective (f := (Relative.subspaceEquiv ℤ A n).toLinearMap.toAddMonoidHom)
      (Relative.subspaceEquiv ℤ A n).surjective
  exact fg_of_exact (E.exact_right n) hX h₁

end Pair

section Triple

variable {X : Type u} [TopologicalSpace X] {U V : Set X} (h : U ⊆ V)

include h

theorem subsingleton_pair_of_triple (n : ℕ)
    (h₁ : Subsingleton ((Relative.complex ℤ U).Homology n))
    (h₂ : Subsingleton ((Relative.complex ℤ V).Homology (n + 1))) :
    Subsingleton ((pairComplex U V).Homology n) := by
  have E := tripleShortExact h
  refine subsingleton_of_forall_eq 0 fun x => ?_
  obtain ⟨y, rfl⟩ := (E.exact_left n x).1 (h₁.elim _ _)
  rw [h₂.elim y 0, map_zero]

theorem subsingleton_relative_of_triple (n : ℕ)
    (hs : Surjective ((tripleIncl U V).homologyMap (n + 1)))
    (hz : Subsingleton ((pairComplex U V).Homology n)) :
    Subsingleton ((Relative.complex ℤ V).Homology (n + 1)) := by
  have E := tripleShortExact h
  refine subsingleton_of_forall_eq 0 fun x => ?_
  obtain ⟨y, rfl⟩ := (E.exact_right n x).1 (hz.elim _ _)
  obtain ⟨z, rfl⟩ := hs y
  exact (E.exact_middle (n + 1) _).2 ⟨_, rfl⟩

theorem subsingleton_relative_of_triple_zero
    (hs : Surjective ((tripleIncl U V).homologyMap 0)) :
    Subsingleton ((Relative.complex ℤ V).Homology 0) := by
  have E := tripleShortExact h
  refine subsingleton_of_forall_eq 0 fun x => ?_
  obtain ⟨y, rfl⟩ := E.surjective_zero x
  obtain ⟨z, rfl⟩ := hs y
  exact (E.exact_middle 0 _).2 ⟨_, rfl⟩

end Triple

variable {m : ℕ} {W : Type u} [TopologicalSpace W] [ChartedSpace (Fin (m + 2) → ℝ) W]

namespace Cut

variable (c d : Cut m W)

theorem inclusion_sideLevel_comp [T2Space W] :
    (Chains.inclusion c.sideLevel).comp (c.levelHomeomorph : C(c.S, c.sideLevel)) = c.toSide :=
  ContinuousMap.ext fun _ => rfl

theorem surjective_homology_sideLevel [T2Space W] (n : ℕ)
    (h : Surjective (Homology.map ℤ c.toSide n)) :
    Surjective (Homology.map ℤ (Chains.inclusion c.sideLevel) n) := by
  rw [← c.inclusion_sideLevel_comp, Homology.map_comp, LinearMap.coe_comp] at h
  exact h.of_comp

theorem injective_homology_sideLevel [T2Space W] (n : ℕ)
    (h : Injective (Homology.map ℤ c.toSide n)) :
    Injective (Homology.map ℤ (Chains.inclusion c.sideLevel) n) := by
  set e := c.levelHomeomorph with he
  have hs : (e : C(c.S, c.sideLevel)).comp (e.symm : C(c.sideLevel, c.S)) =
      ContinuousMap.id c.sideLevel := ContinuousMap.ext e.apply_symm_apply
  have hi : Chains.inclusion c.sideLevel = c.toSide.comp (e.symm : C(c.sideLevel, c.S)) := by
    rw [← c.inclusion_sideLevel_comp, ContinuousMap.comp_assoc, ← he, hs, ContinuousMap.comp_id]
  rw [hi, Homology.map_comp, LinearMap.coe_comp]
  refine h.comp (LeftInverse.injective (g := Homology.map ℤ (e : C(c.S, c.sideLevel)) n)
    fun a => ?_)
  rw [← LinearMap.comp_apply, ← Homology.map_comp, hs, Homology.map_id, LinearMap.id_apply]

theorem fg_homology_level [T2Space W] (n : ℕ) : AddGroup.FG (Homology ℤ c.S n) :=
  fg_of_finite (finite_homology_of_compactManifold (m + 1) c.S n)

theorem fg_homology_sideLevel [T2Space W] (n : ℕ) : AddGroup.FG (Homology ℤ c.sideLevel n) := by
  have := c.fg_homology_level n
  set e := c.levelHomeomorph
  have hs : (e : C(c.S, c.sideLevel)).comp (e.symm : C(c.sideLevel, c.S)) =
      ContinuousMap.id c.sideLevel := ContinuousMap.ext e.apply_symm_apply
  refine AddGroup.fg_of_surjective (f := (Homology.map ℤ (e : C(c.S, c.sideLevel)) n).toAddMonoidHom)
    fun a => ⟨Homology.map ℤ (e.symm : C(c.sideLevel, c.S)) n a, ?_⟩
  change Homology.map ℤ (e : C(c.S, c.sideLevel)) n _ = a
  rw [← LinearMap.comp_apply, ← Homology.map_comp, hs, Homology.map_id, LinearMap.id_apply]

variable (h : W ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1 × ℝ)

include h

theorem fg_relative_side (k : ℕ) (hk : k + 1 ≠ m + 1) :
    AddGroup.FG ((Relative.complex ℤ c.sideLevel).Homology (k + 1)) := by
  have : T2Space W := h.symm.t2Space
  have := c.fg_homology_level (k + 1)
  have h₁ : AddGroup.FG (Homology ℤ c.side (k + 1)) :=
    AddGroup.fg_of_surjective (f := (Homology.map ℤ c.toSide (k + 1)).toAddMonoidHom)
      (c.surjective_homology_toSide h k hk)
  exact fg_relative_succ c.sideLevel k h₁ (c.fg_homology_sideLevel k)

theorem subsingleton_relative_low (hm : 4 ≤ m) (hs : c.IsSimplyConnected) (i : ℕ) (hi : i < 3) :
    Subsingleton ((Relative.complex ℤ c.sideLevel).Homology i) := by
  have : T2Space W := h.symm.t2Space
  have : SecondCountableTopology W := h.secondCountableTopology
  obtain ⟨hS, hside, -⟩ := hs
  have : Nonempty c.sideLevel := ⟨c.levelHomeomorph (Classical.arbitrary c.S)⟩
  have : PathConnectedSpace c.sideLevel :=
    c.levelHomeomorph.surjective.pathConnectedSpace c.levelHomeomorph.continuous
  have hH1 : Subsingleton (Homology ℤ c.S 1) := by
    refine Novikov.HomotopySphere.EvenSurgery.subsingleton_homology_of_homotopyGroup 2
      (fun i h0 h2 x => ?_) 0 (by omega)
    obtain rfl : i = 1 := by omega
    exact (HomotopyGroup.pi1EquivFundamentalGroup (X := c.S) (x := x)).subsingleton
  have : SecondCountableTopology c.side := inferInstance
  have hS1 : Subsingleton (Homology ℤ c.side 1) := by
    refine Novikov.HomotopySphere.EvenSurgery.subsingleton_homology_of_homotopyGroup 2
      (fun i h0 h2 x => ?_) 0 (by omega)
    obtain rfl : i = 1 := by omega
    exact (HomotopyGroup.pi1EquivFundamentalGroup (X := c.side) (x := x)).subsingleton
  match i, hi with
  | 0, _ => exact Relative.subsingleton_zero ℤ c.sideLevel
  | 1, _ =>
    exact subsingleton_relative_succ c.sideLevel 0 (fun y => ⟨0, hS1.elim _ _⟩)
      (Homology.injective_map_zero ℤ _)
  | 2, _ =>
    refine subsingleton_relative_succ c.sideLevel 1
      (c.surjective_homology_sideLevel 2 (c.surjective_homology_toSide h 1 (by omega)))
      (c.injective_homology_sideLevel 1 fun a b _ => hH1.elim a b)

omit h

theorem isClosed_beyond : IsClosed (c.beyond d) :=
  d.isClosed_coside.preimage continuous_subtype_val

theorem nonempty_excision (hdc : d.side ⊆ c.side) (n : ℕ) :
    Nonempty ((Relative.complex ℤ d.sideLevel).Homology n ≃ₗ[ℤ]
      (Relative.complex ℤ (c.beyond d)).Homology n) := by
  classical
  set A : Set c.side := c.beyond d with hA
  set Y : Set c.side := Subtype.val ⁻¹' d.side with hY
  have hopen := d.smooth.isOpenEmbedding
  set C : Set W := d.map '' (univ ×ˢ Iio (1 : ℝ)) with hC
  set O : Set c.side := Subtype.val ⁻¹' (d.coside ∪ C) with hO
  have hinj : Injective d.map := hopen.injective
  have hmemC (q : d.S × ℝ) : d.map q ∈ C ↔ q.2 < 1 := by
    rw [hC, hinj.mem_set_image]
    simp
  have hcos (q : d.S × ℝ) : d.map q ∈ d.coside ↔ q.2 ≤ 0 := d.mem_coside q.1 q.2
  have hsid (q : d.S × ℝ) : d.map q ∈ d.side ↔ 0 ≤ q.2 := d.mem_side q.1 q.2
  have hrange (x : W) (h1 : x ∈ d.coside) (h2 : x ∈ d.side) : x ∈ range d.map := by
    obtain ⟨s, hs⟩ := d.mem_level h2 h1
    exact ⟨_, hs⟩
  have hOo : IsOpen O := by
    have e : d.coside ∪ C = d.sideᶜ ∪ C := by
      refine Subset.antisymm (union_subset (fun x hx => ?_) subset_union_right)
        (union_subset_union_left _ fun x hx h => hx (interior_subset h))
      by_cases h : x ∈ d.side
      · obtain ⟨q, rfl⟩ := hrange x hx h
        exact Or.inr ((hmemC q).2 (((hcos q).1 hx).trans_lt one_pos))
      · exact Or.inl h
    rw [hO, e]
    exact (d.isClosed.isOpen_compl.union
      (hopen.isOpenMap _ (isOpen_univ.prod isOpen_Iio))).preimage continuous_subtype_val
  let push (p : I × (d.S × ℝ)) : d.S × ℝ := (p.2.1, min p.2.2 0 + (p.1 : ℝ) * max p.2.2 0)
  have hpush : Continuous push :=
    (continuous_fst.comp continuous_snd).prodMk
      (((continuous_snd.comp continuous_snd).min continuous_const).add
        ((continuous_subtype_val.comp continuous_fst).mul
          ((continuous_snd.comp continuous_snd).max continuous_const)))
  have push_neg (t : I) (q : d.S × ℝ) (h : q.2 ≤ 0) : push (t, q) = q := by
    refine Prod.ext rfl ?_
    change min q.2 0 + (t : ℝ) * max q.2 0 = q.2
    rw [min_eq_left h, max_eq_right h, mul_zero, add_zero]
  have push_pos (t : I) (q : d.S × ℝ) (h : 0 ≤ q.2) : (push (t, q)).2 = (t : ℝ) * q.2 := by
    change min q.2 0 + (t : ℝ) * max q.2 0 = _
    rw [min_eq_right h, max_eq_left h, zero_add]
  let G (p : I × W) : W := if h : p.2 ∈ range d.map then d.map (push (p.1, h.choose)) else p.2
  have hG (t : I) (q : d.S × ℝ) : G (t, d.map q) = d.map (push (t, q)) := by
    have h : d.map q ∈ range d.map := mem_range_self q
    simp only [G, dite_eq_left h]
    rw [hinj h.choose_spec]
  have hGout (t : I) (x : W) (h : x ∉ range d.map) : G (t, x) = x := dite_eq_right h
  have hGoff (t : I) (x : W) (h : x ∉ d.side) : G (t, x) = x := by
    by_cases hr : x ∈ range d.map
    · obtain ⟨q, rfl⟩ := hr
      rw [hG, push_neg t q (le_of_lt (not_le.1 fun h' => h ((hsid q).2 h')))]
    · exact hGout t x hr
  have hGc (p : I × W) (hp : p.2 ∈ d.coside ∪ C) : ContinuousAt G p := by
    by_cases hr : p.2 ∈ range d.map
    · obtain ⟨t, x⟩ := p
      obtain ⟨q, rfl⟩ := hr
      have e := (IsOpenEmbedding.id.prodMap hopen).continuousAt_iff (g := G) (x := (t, q))
      refine e.1 ?_
      have : G ∘ Prod.map id d.map = d.map ∘ push := funext fun z => hG z.1 z.2
      rw [this]
      exact (hopen.continuous.comp hpush).continuousAt
    · have h : p.2 ∉ d.side := fun h => hr (hp.elim (fun h' => hrange _ h' h)
        fun ⟨q, _, hq⟩ => ⟨q, hq⟩)
      refine continuousAt_snd.congr ?_
      filter_upwards [continuousAt_snd.preimage_mem_nhds (d.isClosed.isOpen_compl.mem_nhds h)]
        with z hz
      exact (hGoff z.1 z.2 hz).symm
  have hGside (t : I) (x : W) (hx : x ∈ c.side) : G (t, x) ∈ c.side := by
    by_cases hr : x ∈ range d.map
    · obtain ⟨q, rfl⟩ := hr
      rw [hG]
      rcases le_total q.2 0 with h | h
      · rwa [push_neg t q h]
      · refine hdc ((hsid _).2 ?_)
        rw [push_pos t q h]
        exact mul_nonneg t.2.1 h
    · rwa [hGout t x hr]
  let H : C(I × (O ∩ (A ∪ Y) : Set c.side), c.side) :=
    ⟨fun p => ⟨G (p.1, p.2.1.1), hGside _ _ p.2.1.2⟩, by
      refine Continuous.subtype_mk (continuous_iff_continuousAt.2 fun p => ?_) _
      exact (hGc (p.1, p.2.1.1) p.2.2.1).comp
        (f := fun z : I × (O ∩ (A ∪ Y) : Set c.side) => (z.1, (z.2.1.1 : W)))
        (continuous_fst.prodMk (continuous_subtype_val.comp
          (continuous_subtype_val.comp continuous_snd))).continuousAt⟩
  have hcover (x : c.side) : x ∈ A ∪ Y := by
    have h : x.1 ∈ d.side ∪ d.coside := by rw [d.side_union_coside]; trivial
    exact h.symm
  have hAO : A ⊆ O := fun x hx => Or.inl hx
  have h1 (x : (O ∩ (A ∪ Y) : Set c.side)) : H (1, x) = x.1 := by
    refine Subtype.ext ?_
    change G (1, x.1.1) = x.1.1
    by_cases hr : x.1.1 ∈ range d.map
    · obtain ⟨q, hq⟩ := hr
      rw [← hq, hG]
      refine congrArg d.map (Prod.ext rfl ?_)
      change min q.2 0 + ((1 : I) : ℝ) * max q.2 0 = q.2
      rw [Set.Icc.coe_one, one_mul, min_add_max, add_zero]
    · exact hGout _ _ hr
  have h0 (x : (O ∩ (A ∪ Y) : Set c.side)) : H (0, x) ∈ A := by
    change G (0, x.1.1) ∈ d.coside
    by_cases hr : x.1.1 ∈ range d.map
    · obtain ⟨q, hq⟩ := hr
      rw [← hq, hG, hcos]
      change min q.2 0 + ((0 : I) : ℝ) * max q.2 0 ≤ 0
      rw [Set.Icc.coe_zero, zero_mul, add_zero]
      exact min_le_right _ _
    · rw [hGout _ _ hr]
      exact x.2.1.elim id fun ⟨q, _, hq⟩ => (hr ⟨q, hq⟩).elim
  have hHO (t : I) (x : (O ∩ (A ∪ Y) : Set c.side)) : H (t, x) ∈ O ∩ (A ∪ Y) := by
    refine ⟨?_, hcover _⟩
    change G (t, x.1.1) ∈ d.coside ∪ C
    by_cases hr : x.1.1 ∈ range d.map
    · obtain ⟨q, hq⟩ := hr
      have hq1 : q.2 < 1 := by
        have h := x.2.1
        change x.1.1 ∈ d.coside ∪ C at h
        rw [← hq] at h
        exact h.elim (fun h => ((hcos q).1 h).trans_lt one_pos) (hmemC q).1
      rw [← hq, hG]
      refine Or.inr ((hmemC _).2 ?_)
      rcases le_total q.2 0 with h | h
      · rwa [push_neg t q h]
      · rw [push_pos t q h]
        exact (mul_le_of_le_one_left h t.2.2).trans_lt hq1
    · rw [hGout _ _ hr]
      exact x.2.1
  have hfix (t : I) (x : (O ∩ (A ∪ Y) : Set c.side)) (hx : x.1 ∈ A) : H (t, x) = x.1 := by
    refine Subtype.ext ?_
    change G (t, x.1.1) = x.1.1
    by_cases hr : x.1.1 ∈ range d.map
    · obtain ⟨q, hq⟩ := hr
      have h : x.1.1 ∈ d.coside := hx
      rw [← hq] at h
      rw [← hq, hG, push_neg t q ((hcos q).1 h)]
    · exact hGout _ _ hr
  have hHY (t : I) (x : (O ∩ (A ∪ Y) : Set c.side)) (hx : x.1 ∈ Y) : H (t, x) ∈ Y := by
    change G (t, x.1.1) ∈ d.side
    by_cases hr : x.1.1 ∈ range d.map
    · obtain ⟨q, hq⟩ := hr
      have h : x.1.1 ∈ d.side := hx
      rw [← hq, hsid] at h
      rw [← hq, hG, hsid, push_pos t q h]
      exact mul_nonneg t.2.1 h
    · rw [hGout _ _ hr]
      exact hx
  have hq := ClosedExcision.quasiIso_pairMap_of_retract (A := A) (Y := Y)
    (c.isClosed_beyond d) hOo hAO H h1 h0 hHO hfix hHY
  have hrY : range (Set.inclusion hdc) = Y := Set.range_inclusion hdc
  have hW : d.sideLevel = Set.inclusion hdc ⁻¹' (A ∩ Y) := by
    ext x
    change x.1 ∈ d.level ↔ x.1 ∈ d.coside ∧ x.1 ∈ d.side
    exact ⟨fun h => ⟨d.level_subset_coside h, x.2⟩, fun h => d.mem_level h.2 h.1⟩
  obtain ⟨e₁, he₁, -⟩ := ClosedExcision.quasiIso_embeddingPair
    ⟨Set.inclusion hdc, continuous_inclusion hdc⟩ (IsEmbedding.inclusion hdc) (U := A ∩ Y)
    (V := Y) hrY hW
  have hrid : range (ContinuousMap.id c.side) = A ∪ Y := by
    refine (range_id.trans (Eq.symm (eq_univ_of_forall hcover)))
  obtain ⟨e₂, he₂, -⟩ := ClosedExcision.quasiIso_embeddingPair (ContinuousMap.id c.side)
    IsEmbedding.id (U := A) (V := A ∪ Y) hrid (W := A) rfl
  exact ⟨((e₁.homologyEquiv he₁ n).trans (ChainMap.homologyEquiv _ hq n)).trans
    (e₂.homologyEquiv he₂ n).symm⟩

end Cut

end Novikov.EndCollar