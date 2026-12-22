module

public import Novikov.SmoothStructure.Handle.Gluing

@[expose] public section

noncomputable section

open Set Function Topology TopologicalSpace Filter Metric
open scoped Manifold ContDiff

namespace Novikov

open DiffStructure EndCobordism Collaring Engulfing HandleDomain

open scoped Classical

theorem exists_two_glue {p : ℕ} {V : Type*} [TopologicalSpace V]
    [ChartedSpace (ManifoldHalfSpace p) V] [IsManifold (manifoldModel p) ∞ V]
    (D : Opens (V × unitInterval)) (W : Opens V) (S : Opens (V × unitInterval))
    (Θ : DiffStructure ((manifoldModel p).prod (𝓡∂ 1)) (W × unitInterval))
    (near : ∀ Q : Opens (W × unitInterval), (∀ z ∈ Q, ((z.1 : V), z.2) ∈ S) →
      Θ.restrict Q
        = (ofChartedSpace ((manifoldModel p).prod (𝓡∂ 1)) (W × unitInterval)).restrict Q)
    (cover : ∀ z ∈ D, z.1 ∈ W ∨ z ∈ S) :
    ∃ L : DiffStructure ((manifoldModel p).prod (𝓡∂ 1)) D,
      (∀ (M : Type _) [TopologicalSpace M] (j : M → D) (hj : IsOpenEmbedding j)
        (k : M → W × unitInterval) (hk : IsOpenEmbedding k),
        (∀ m, (j m).1 = (((k m).1 : V), (k m).2)) → L.comap j hj = Θ.comap k hk) ∧
      ∀ (M : Type _) [TopologicalSpace M] (j : M → D) (hj : IsOpenEmbedding j)
        (i : M → V × unitInterval) (hi : IsOpenEmbedding i),
        (∀ m, (j m).1 = i m) → (∀ m, i m ∈ S) →
        L.comap j hj
          = (ofChartedSpace ((manifoldModel p).prod (𝓡∂ 1)) (V × unitInterval)).comap i hi := by
  have eWo : IsOpenEmbedding (Prod.map (Subtype.val : W → V) (id : unitInterval → _)) :=
    W.isOpen.isOpenEmbedding_subtypeVal.prodMap IsOpenEmbedding.id
  let P1 : Opens D := ⟨{z | z.1.1 ∈ W}, W.isOpen.preimage
    (continuous_fst.comp continuous_subtype_val)⟩
  let P2 : Opens D := ⟨{z | z.1 ∈ S}, S.isOpen.preimage continuous_subtype_val⟩
  let f1 : P1 → W × unitInterval := fun z => (⟨z.1.1.1, z.2⟩, z.1.1.2)
  have v1 : IsOpenEmbedding fun z : P1 => z.1.1 :=
    D.isOpen.isOpenEmbedding_subtypeVal.comp P1.isOpen.isOpenEmbedding_subtypeVal
  have f1o : IsOpenEmbedding f1 := IsOpenEmbedding.of_comp f1 eWo v1
  have v2 : IsOpenEmbedding fun z : P2 => z.1.1 :=
    D.isOpen.isOpenEmbedding_subtypeVal.comp P2.isOpen.isOpenEmbedding_subtypeVal
  have stW := ofChartedSpace_comap_opens (p := p) W eWo
  have compat : ∀ (A : Opens D) (i1 : A ≤ P1) (i2 : A ≤ P2),
      (Θ.comap f1 f1o).comap (Opens.inclusion i1) (Opens.isOpenEmbedding_of_le i1)
        = ((ofChartedSpace ((manifoldModel p).prod (𝓡∂ 1)) (V × unitInterval)).comap _ v2).comap
          (Opens.inclusion i2) (Opens.isOpenEmbedding_of_le i2) := by
    intro A i1 i2
    have a1 : IsOpenEmbedding (f1 ∘ Opens.inclusion i1) :=
      f1o.comp (Opens.isOpenEmbedding_of_le i1)
    have l : (Θ.comap f1 f1o).comap (Opens.inclusion i1) (Opens.isOpenEmbedding_of_le i1)
        = Θ.comap _ a1 := comap_comp _ _ _
    have r : ((ofChartedSpace ((manifoldModel p).prod (𝓡∂ 1)) (V × unitInterval)).comap _ v2).comap
          (Opens.inclusion i2) (Opens.isOpenEmbedding_of_le i2)
        = (ofChartedSpace ((manifoldModel p).prod (𝓡∂ 1)) (W × unitInterval)).comap _ a1 := by
      rw [← stW, comap_comp, comap_comp]
      rfl
    rw [l, r]
    refine comap_eq_of_eq_restrict (S := ⟨range (f1 ∘ Opens.inclusion i1), a1.isOpen_range⟩)
      (near _ ?_) a1 fun w => mem_range_self w
    rintro _ ⟨w, rfl⟩
    exact i2 w.2
  have glued : ∃ L : DiffStructure ((manifoldModel p).prod (𝓡∂ 1)) D,
      L.restrict P1 = Θ.comap f1 f1o ∧ L.restrict P2
        = (ofChartedSpace ((manifoldModel p).prod (𝓡∂ 1)) (V × unitInterval)).comap _ v2 := by
    let Q : Bool → Opens D := fun i => bif i then P1 else P2
    let ρ : ∀ i, DiffStructure ((manifoldModel p).prod (𝓡∂ 1)) (Q i) := fun i =>
      Bool.rec (motive := fun i => DiffStructure ((manifoldModel p).prod (𝓡∂ 1)) (Q i))
        ((ofChartedSpace ((manifoldModel p).prod (𝓡∂ 1)) (V × unitInterval)).comap _ v2)
        (Θ.comap f1 f1o) i
    have c : ∀ i j : Bool,
        (ρ i).comap (Opens.inclusion (inf_le_left : Q i ⊓ Q j ≤ Q i))
            (Opens.isOpenEmbedding_of_le inf_le_left)
          = (ρ j).comap (Opens.inclusion (inf_le_right : Q i ⊓ Q j ≤ Q j))
            (Opens.isOpenEmbedding_of_le inf_le_right) := by
      intro i j
      cases i <;> cases j
      · rfl
      · exact (compat (P2 ⊓ P1) inf_le_right inf_le_left).symm
      · exact compat (P1 ⊓ P2) inf_le_left inf_le_right
      · rfl
    have cv : ∀ z : D, ∃ i, z ∈ Q i := fun z =>
      (cover z.1 z.2).elim (fun a => ⟨true, a⟩) fun a => ⟨false, a⟩
    obtain ⟨L, hL⟩ := exists_glue Q cv ρ c
    exact ⟨L, hL true, hL false⟩
  obtain ⟨L, L1, L2⟩ := glued
  refine ⟨L, fun M _ j hj k hk e => ?_, fun M _ j hj i hi e hS => ?_⟩
  · have m : ∀ m, j m ∈ P1 := fun m => by
      change (j m).1.1 ∈ W
      rw [e]
      exact (k m).1.2
    let j' : M → P1 := fun x => ⟨j x, m x⟩
    have j'o : IsOpenEmbedding j' :=
      IsOpenEmbedding.of_comp j' P1.isOpen.isOpenEmbedding_subtypeVal hj
    have a : L.comap j hj = (L.restrict P1).comap j' j'o := by
      unfold DiffStructure.restrict
      rw [comap_comp]
      rfl
    have b : f1 ∘ j' = k := funext fun x => by
      refine Prod.ext (Subtype.ext ?_) ?_
      · exact (Prod.ext_iff.1 (e x)).1
      · exact (Prod.ext_iff.1 (e x)).2
    rw [a, L1, comap_comp]
    congr 1
  · have m : ∀ m, j m ∈ P2 := fun m => by
      change (j m).1 ∈ S
      rw [e]
      exact hS m
    let j' : M → P2 := fun x => ⟨j x, m x⟩
    have j'o : IsOpenEmbedding j' :=
      IsOpenEmbedding.of_comp j' P2.isOpen.isOpenEmbedding_subtypeVal hj
    have a : L.comap j hj = (L.restrict P2).comap j' j'o := by
      unfold DiffStructure.restrict
      rw [comap_comp]
      rfl
    have b : (fun z : P2 => z.1.1) ∘ j' = i := funext e
    rw [a, L2, comap_comp]
    congr 1

end Novikov
