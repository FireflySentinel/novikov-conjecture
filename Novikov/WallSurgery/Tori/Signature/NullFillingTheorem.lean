module

public import Novikov.WallSurgery.Tori.Signature.NullFilling

@[expose] public section

noncomputable section

open CategoryTheory Set Function Topology TopologicalSpace
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
  OAI.AlgebraicGeometry.CycleClass.Geometric Novikov.LefschetzDuality Novikov.CollarPinch
open scoped unitInterval NNReal

namespace Novikov.WallSurgery.Tori

namespace FoldData

variable (D : FoldData) {m : ℕ}

theorem isOpenEmbedding_glue_free : IsOpenEmbedding fun v : D.Lower => D.glue v.1 := by
  have key (v : D.V) (w : D.Lower) (h : D.glue v = D.glue w.1) : v = w.1 := by
    rcases D.of_glue_eq _ _ h with h | ⟨-, hw⟩
    exacts [h, absurd hw w.2]
  refine .of_continuous_injective_isOpenMap (D.glue.continuous.comp continuous_subtype_val)
    (fun a b h => Subtype.ext (key a.1 b h)) fun U hU => ?_
  refine D.isQuotientMap_glue.isOpen_preimage.1 ?_
  have e : D.glue ⁻¹' ((fun v : D.Lower => D.glue v.1) '' U) = Subtype.val '' U := by
    ext v
    constructor
    · rintro ⟨w, hw, h⟩
      exact ⟨w, hw, (key v w h.symm).symm⟩
    · rintro ⟨w, hw, rfl⟩
      exact ⟨w, hw, rfl⟩
  rw [e]
  exact (isCompact_range D.base.continuous).isClosed.isOpen_compl.isOpenMap_subtype_val U hU

theorem nonempty_topologicalFilling [Nonempty D.V] [SecondCountableTopology D.Glued]
    [ChartedSpace (Fin (m + 1) → ℝ) D.W] [ChartedSpace (Fin (m + 1) → ℝ) D.Lower]
    [ChartedSpace (Fin (m + 1) → ℝ) D.Higher]
    [ChartedSpace (Fin (m + 2) → ℝ) {x : D.X // x ∉ D.bdry}] {Y : TopCat.{0}}
    (M : Fin 2 → ClosedOrientedManifold.{0} (m + 1)) (e₀ : (M 0).space ≃ₜ D.W)
    (e₁ : (M 1).space ≃ₜ D.Upper) (ε : Fin 2 → ℤ) (hε : ∀ i, IsUnit (ε i))
    (w : ∀ i, Chains ℤ (M i).space (m + 1)) (hw : ∀ i, boundary ℤ m (w i) = 0)
    (hfund : ∀ i, integralAbsoluteHomologyEquiv (M i).space (m + 1) (M i).fundamentalClass =
      (singularComplex ℤ (M i).space).cycleClass (w i)
        (((singularComplex ℤ (M i).space).mem_cycles_succ m (w i)).mpr (hw i)))
    (hsum : ε 0 • push ℤ (D.lowerMap.comp ⟨e₀, e₀.continuous⟩) (m + 1) (w 0) +
      ε 1 • push ℤ (D.upperMap.comp ⟨e₁, e₁.continuous⟩) (m + 1) (w 1) ∈
        LinearMap.range (boundary ℤ (m + 1)))
    (F : C(D.Glued, Y)) (f : ∀ i, (M i).space ⟶ Y) (hF₀ : ∀ x, F (D.lowerMap (e₀ x)) = f 0 x)
    (hF₁ : ∀ x, F (D.upperMap (e₁ x)) = f 1 x) :
    Nonempty (TopologicalFilling (Y := Y) M ε f) := by
  obtain ⟨collar⟩ := D.nonempty_endsCollar
  obtain ⟨cs⟩ := D.nonempty_chartedSpace_interior (m := m)
  let β : ∀ i, C((M i).space, D.Glued) := fun i =>
    match i with
    | 0 => D.lowerMap.comp ⟨e₀, e₀.continuous⟩
    | 1 => D.upperMap.comp ⟨e₁, e₁.continuous⟩
  have hβ : Injective fun x : Σ i, (M i).space => β x.1 x.2 := by
    rintro ⟨i, x⟩ ⟨j, y⟩ h
    match i, j, x, y, h with
    | 0, 0, x, y, h =>
      have e : x = y := e₀.injective (D.injective_lowerMap h)
      rw [e]
    | 0, 1, x, y, h => exact absurd h (D.lowerMap_ne_upperMap _ _)
    | 1, 0, x, y, h => exact absurd h.symm (D.lowerMap_ne_upperMap _ _)
    | 1, 1, x, y, h =>
      have e : x = y := e₁.injective (D.injective_upperMap h)
      rw [e]
  have hβA : range (fun x : Σ i, (M i).space => β x.1 x.2) = D.ends := by
    refine Subset.antisymm ?_ (union_subset ?_ ?_)
    · rintro _ ⟨⟨i, x⟩, rfl⟩
      match i, x with
      | 0, x => exact Or.inl ⟨_, rfl⟩
      | 1, x => exact Or.inr ⟨_, rfl⟩
    · rintro _ ⟨z, rfl⟩
      exact ⟨⟨0, e₀.symm z⟩, congrArg D.lowerMap (e₀.apply_symm_apply z)⟩
    · rintro _ ⟨z, rfl⟩
      exact ⟨⟨1, e₁.symm z⟩, congrArg D.upperMap (e₁.apply_symm_apply z)⟩
  have hsum' : ∑ i, ε i • push ℤ (β i) (m + 1) (w i) ∈ LinearMap.range (boundary ℤ (m + 1)) := by
    rw [Fin.sum_univ_two]
    exact hsum
  refine nonempty_topologicalFilling_of_propagation D.ends collar M ε hε β hβ hβA w hw hfund hsum'
    D.basePoints (fun c hc hcA h x hx => ?_) (fun y hy => ?_) F f fun i x => ?_
  · obtain ⟨Z, hZ, hZe, hxZ, s, hsZ, hs⟩ := D.exists_preconnected x hx
    have hA := D.isClosed_ends
    let P : Set D.Glued := {y | ∃ hy : y ∉ D.ends,
      ∃ e : Relative.Homology ℤ ({y}ᶜ : Set D.Glued) (m + 2) ≃ₗ[ℤ] ℤ,
        e (ManifoldCollar.integralRelativeChainClass (W := TopCat.of D.Glued) c ({y}ᶜ : Set D.Glued)
          (hc y hy)) = 1}
    let Q : Set D.Glued := {y | ∃ hy : y ∉ D.ends,
      ¬∃ e : Relative.Homology ℤ ({y}ᶜ : Set D.Glued) (m + 2) ≃ₗ[ℤ] ℤ,
        e (ManifoldCollar.integralRelativeChainClass (W := TopCat.of D.Glued) c ({y}ᶜ : Set D.Glued)
          (hc y hy)) = 1}
    have hPo : IsOpen P := isOpen_iff_mem_nhds.2 fun y ⟨hy, hg⟩ => by
      obtain ⟨N, hN, hn⟩ := exists_nhds_generator_iff (W := TopCat.of D.Glued) hA c hc hcA y hy
      refine Filter.mem_of_superset hN fun z hz => ?_
      obtain ⟨hz', h⟩ := hn z hz
      exact ⟨hz', h.2 hg⟩
    have hQo : IsOpen Q := isOpen_iff_mem_nhds.2 fun y ⟨hy, hg⟩ => by
      obtain ⟨N, hN, hn⟩ := exists_nhds_generator_iff (W := TopCat.of D.Glued) hA c hc hcA y hy
      refine Filter.mem_of_superset hN fun z hz => ?_
      obtain ⟨hz', h'⟩ := hn z hz
      exact ⟨hz', mt h'.1 hg⟩
    have hPQ : Disjoint P Q := Set.disjoint_left.2 fun y ⟨_, h₁⟩ ⟨_, h₂⟩ => h₂ h₁
    have hcov : Z ⊆ P ∪ Q := fun y hy => by
      rcases em (∃ e : Relative.Homology ℤ ({y}ᶜ : Set D.Glued) (m + 2) ≃ₗ[ℤ] ℤ,
        e (ManifoldCollar.integralRelativeChainClass (W := TopCat.of D.Glued) c ({y}ᶜ : Set D.Glued)
          (hc y (hZe hy))) = 1) with g | g
      exacts [Or.inl ⟨hZe hy, g⟩, Or.inr ⟨hZe hy, g⟩]
    have hsP : s ∈ P := ⟨hZe hsZ, h s hs (hZe hsZ)⟩
    obtain ⟨_, g⟩ := hZ.subset_left_of_subset_union hPo hQo hPQ hcov ⟨s, hsZ, hsP⟩ hxZ
    exact g
  · rcases hy with ⟨v, rfl⟩ | ⟨v, rfl⟩
    · obtain ⟨χ, hχ, hχ0⟩ := exists_openEmbedding_centered (E := Fin (m + 1) → ℝ) (Z := D.Lower) v
      let χ₀ : C(Fin (m + 1) → ℝ, (M 0).space) :=
        ⟨fun u => e₀.symm (D.glue (χ u).1), e₀.symm.continuous.comp
          (D.glue.continuous.comp (continuous_subtype_val.comp χ.continuous))⟩
      let g : C(NNReal × (Fin (m + 1) → ℝ), D.Glued) :=
        ⟨fun p => D.lowerTube (χ p.2, p.1), D.isOpenEmbedding_lowerTube.continuous.comp
          ((χ.continuous.comp continuous_snd).prodMk continuous_fst)⟩
      have hχ₀ : IsOpenEmbedding χ₀ :=
        e₀.symm.isOpenEmbedding.comp (D.isOpenEmbedding_glue_free.comp hχ)
      have hg : IsOpenEmbedding g :=
        D.isOpenEmbedding_lowerTube.comp ((hχ.prodMap IsOpenEmbedding.id).comp
          (Homeomorph.prodComm NNReal (Fin (m + 1) → ℝ)).isOpenEmbedding)
      refine ⟨0, χ₀, g, hχ₀, hg, fun u => ?_, fun t u h => (D.lowerTube_mem_ends_iff _ _).1 h, ?_⟩
      · change D.lowerTube (χ u, 0) = D.lowerMap (e₀ (e₀.symm (D.glue (χ u).1)))
        rw [e₀.apply_symm_apply, D.lowerTube_zero]
      · change D.lowerTube (χ 0, 1 / 4) = D.lowerTube (v, 1 / 4)
        rw [hχ0]
    · obtain ⟨χ, hχ, hχ0⟩ := exists_openEmbedding_centered (E := Fin (m + 1) → ℝ) (Z := D.Higher) v
      let χ₁ : C(Fin (m + 1) → ℝ, (M 1).space) :=
        ⟨fun u => e₁.symm (D.mkUpper (χ u).1), e₁.symm.continuous.comp
          (D.mkUpper.continuous.comp (continuous_subtype_val.comp χ.continuous))⟩
      let g : C(NNReal × (Fin (m + 1) → ℝ), D.Glued) :=
        ⟨fun p => D.higherTube (χ p.2, p.1), D.isOpenEmbedding_higherTube.continuous.comp
          ((χ.continuous.comp continuous_snd).prodMk continuous_fst)⟩
      have hχ₁ : IsOpenEmbedding χ₁ :=
        e₁.symm.isOpenEmbedding.comp (D.isOpenEmbedding_mkUpper_free.comp hχ)
      have hg : IsOpenEmbedding g :=
        D.isOpenEmbedding_higherTube.comp ((hχ.prodMap IsOpenEmbedding.id).comp
          (Homeomorph.prodComm NNReal (Fin (m + 1) → ℝ)).isOpenEmbedding)
      refine ⟨1, χ₁, g, hχ₁, hg, fun u => ?_, fun t u h => (D.higherTube_mem_ends_iff _ _).1 h, ?_⟩
      · change D.higherTube (χ u, 0) = D.upperMap (e₁ (e₁.symm (D.mkUpper (χ u).1)))
        rw [e₁.apply_symm_apply, D.higherTube_zero]
      · change D.higherTube (χ 0, 1 / 4) = D.higherTube (v, 1 / 4)
        rw [hχ0]
  · match i, x with
    | 0, x => exact hF₀ x
    | 1, x => exact hF₁ x

end FoldData

end Novikov.WallSurgery.Tori
