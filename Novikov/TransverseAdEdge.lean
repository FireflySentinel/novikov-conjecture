module

public import Novikov.TransverseFilling
public import Novikov.CollaredSymmetricSignature

@[expose] public section

noncomputable section

open Set Function CategoryTheory OAI.Topology.SingularHomology
  OAI.Topology.SingularHomology.Chains OAI.Analysis OAI.AlgebraicGeometry.CycleClass.Geometric
open scoped ContDiff Topology Manifold Simplicial

namespace Novikov

variable {q k m t : ℕ} {Y : Type} [TopologicalSpace Y]

theorem exists_chartLocalClass_generator {M : Type} [TopologicalSpace M] [T2Space M] (n : ℕ)
    (e : OpenPartialHomeomorph M (Fin n → ℝ)) (x : M) (hx : x ∈ e.source) :
    ∃ E : Relative.Homology ℤ ({x}ᶜ : Set M) n ≃ₗ[ℤ] ℤ,
      E (relativeEquivChains (TopCat.of M) ({x}ᶜ : Set M) n (chartLocalClass n e x hx)) = 1 := by
  refine ⟨(relativeEquivChains (TopCat.of M) ({x}ᶜ : Set M) n).symm.trans
    (chartIso n e x hx n ≪≫ RealLocalHomology.Cycles.topIso n).toLinearEquiv, ?_⟩
  exact (congrArg (chartIso n e x hx n ≪≫ RealLocalHomology.Cycles.topIso n).toLinearEquiv
    ((relativeEquivChains (TopCat.of M) ({x}ᶜ : Set M) n).symm_apply_apply
      (chartLocalClass n e x hx))).trans
    (LinearEquiv.apply_symm_apply
      (chartIso n e x hx n ≪≫ RealLocalHomology.Cycles.topIso n).toLinearEquiv (1 : ℤ))

def zeroBoundaryChain (τ : C(Simplex m, ThomSpace q k Y)) (F : ⦋t+1⦌ₛ ⟶ ⦋m⦌ₛ) (n : ℕ)
    (z : ∀ i : Fin (t+2), Chains ℤ (zeroSet τ (facetMorphism i ≫ F)) n) :
    Chains ℤ (zeroEdge τ F) n :=
  orientationSign (n+1) • ∑ i : Fin (t+2), (-1 : ℤ)^i.val •
    Chains.push ℤ (edgeInclusion τ F i) n (z i)

theorem push_zeroBoundaryChain (τ : C(Simplex m, ThomSpace q k Y)) (F : ⦋t+1⦌ₛ ⟶ ⦋m⦌ₛ)
    (n : ℕ) (z : ∀ i : Fin (t+2), Chains ℤ (zeroSet τ (facetMorphism i ≫ F)) n) :
    Chains.push ℤ (Chains.inclusion (X := TopCat.of (zeroSet τ F)) (zeroEdge τ F)) n
        (zeroBoundaryChain τ F n z) =
      orientationSign (n+1) • ∑ i : Fin (t+2), (-1 : ℤ)^i.val •
        Chains.push ℤ (zeroInclusion τ F (facetMorphism i)) n (z i) := by
  rw [zeroBoundaryChain, map_zsmul, map_sum]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
  rw [map_zsmul, push_comp]
  rfl

theorem zeroBoundaryChain_cycle (τ : C(Simplex m, ThomSpace q k Y)) (F : ⦋t+1⦌ₛ ⟶ ⦋m⦌ₛ)
    (n : ℕ) (z : ∀ i : Fin (t+2), Chains ℤ (zeroSet τ (facetMorphism i ≫ F)) n)
    (hz : ∑ i : Fin (t+2), (-1 : ℤ)^i.val •
      Chains.push ℤ (zeroInclusion τ F (facetMorphism i)) n (z i) ∈
        (singularComplex ℤ (zeroSet τ F)).cycles n) :
    zeroBoundaryChain τ F n z ∈ (singularComplex ℤ (zeroEdge τ F)).cycles n := by
  refine mem_cycles_of_push (Chains.inclusion (X := TopCat.of (zeroSet τ F)) (zeroEdge τ F))
    Subtype.val_injective n _ ?_
  rw [push_zeroBoundaryChain]
  exact Submodule.smul_mem _ _ hz

theorem localIntegralGenerator_zeroBoundary {τ : C(Simplex m, ThomSpace q k Y)}
    (h : IsTransverseSimplex τ) {n : ℕ} (F : ⦋n+k+1⦌ₛ ⟶ ⦋m⦌ₛ)
    [ChartedSpace (Fin n → ℝ) (zeroEdge τ F)]
    (z : ∀ i : Fin (n+k+2), Chains ℤ (zeroSet τ (facetMorphism i ≫ F)) n)
    (hor : ∀ i, IsOrientedZeroChain τ (facetMorphism i ≫ F) n (z i))
    (hmc : zeroBoundaryChain τ F n z ∈ (singularComplex ℤ (zeroEdge τ F)).cycles n)
    (x : zeroEdge τ F) :
    localIntegralGenerator (Z := TopCat.of (zeroEdge τ F))
      ((singularComplex ℤ (zeroEdge τ F)).cycleClass _ hmc) x := by
  have hF : n+k+1 = n+1+k := by omega
  have : T2Space (TopCat.of (zeroEdge τ F)) := inferInstanceAs (T2Space (zeroEdge τ F))
  have : CompactSpace (zeroEdge τ F) :=
    isCompact_iff_compactSpace.mp (isClosed_zeroEdge τ F).isCompact
  have : CompactSpace (TopCat.of (zeroEdge τ F)) := inferInstanceAs (CompactSpace (zeroEdge τ F))
  have : ChartedSpace (Fin n → ℝ) (TopCat.of (zeroEdge τ F)) :=
    inferInstanceAs (ChartedSpace (Fin n → ℝ) (zeroEdge τ F))
  obtain ⟨cs, hpos, hpar⟩ := exists_interior_charted h F hF n.succ_pos
  let := cs
  obtain ⟨δ₀, hδ₀, hprod⟩ := (h.comp F).product
  obtain ⟨δ, hδ, hδ0, hδ1⟩ : ∃ δ : ℝ, 0 < δ ∧ δ < δ₀ ∧ δ < 1 :=
    ⟨min (δ₀/2) (1/2), lt_min (half_pos hδ₀) (by norm_num),
      lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ₀),
      lt_of_le_of_lt (min_le_right _ _) (by norm_num)⟩
  refine localIntegralGenerator_everywhere_of_dense (E := Fin n → ℝ)
    (Z := TopCat.of (zeroEdge τ F)) _ ((dense_zeroEdge_facets F hδ₀ hprod).mono ?_) x
  intro a ha
  change localIntegralGenerator (Z := TopCat.of (zeroEdge τ F))
    ((singularComplex ℤ (zeroEdge τ F)).cycleClass _ hmc) a
  obtain ⟨f, hf, sg, hσi, hσf, hfA, hσ0, k₀, hk, hpc, _⟩ :=
    exists_edge_halfSpace h F hF hpar hδ hδ0 hδ1 hprod z hor _ rfl hmc a ha
  have hopen : Topology.IsOpenEmbedding sg := by
    refine Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap sg.continuous hσi
      fun V hV => ?_
    have h1 : sg '' V = (Subtype.val : zeroEdge τ F → zeroSet τ F) ⁻¹' (f '' (univ ×ˢ V)) := by
      ext b
      constructor
      · rintro ⟨u, hu, rfl⟩
        exact ⟨(0, u), ⟨mem_univ _, hu⟩, (hσf u).symm⟩
      · rintro ⟨⟨s, u⟩, ⟨-, hu⟩, hb⟩
        have hs : s = 0 := hfA s u (show f (s, u) ∈ zeroEdge τ F from hb ▸ b.2)
        subst hs
        exact ⟨u, hu, Subtype.ext ((hσf u).trans hb)⟩
    rw [h1]
    exact (hf.isOpenMap _ (isOpen_univ.prod hV)).preimage continuous_subtype_val
  subst hσ0
  set a := sg 0 with ha0
  have hx : a ∈ (hopen.toOpenPartialHomeomorph sg).symm.source := ⟨0, mem_univ _, ha0.symm⟩
  have hm : MapsTo sg ({0}ᶜ : Set (Fin n → ℝ)) ({a}ᶜ : Set (zeroEdge τ F)) :=
    mapsTo_compl_point sg hσi 0
  have h2 := relativeEquivChains_embedding sg hopen a ha0.symm hm hx
  obtain ⟨e₀, he₀⟩ := exists_chartLocalClass_generator n
    (hopen.toOpenPartialHomeomorph sg).symm a hx
  have h3 : e₀ ((Relative.inducedMap ℤ ({0}ᶜ : Set (Fin n → ℝ))
      ({a}ᶜ : Set (zeroEdge τ F)) sg hm).homologyMap n (localStandardClass n)) = 1 :=
    (congrArg e₀ h2).symm.trans he₀
  change ∃ e : Relative.Homology ℤ ({a}ᶜ : Set (zeroEdge τ F)) n ≃ₗ[ℤ] ℤ,
    e (pointClass n _ hmc a) = 1
  have h4 : pointClass n _ hmc a = k₀ • (Relative.inducedMap ℤ ({0}ᶜ : Set (Fin n → ℝ))
      ({a}ᶜ : Set (zeroEdge τ F)) sg hm).homologyMap n (localStandardClass n) := hpc
  rcases mul_self_eq_one_iff.mp hk with hk1 | hk1
  · exact ⟨e₀, by rw [h4, hk1, one_smul, h3]⟩
  · exact ⟨e₀.trans (LinearEquiv.neg ℤ), by
      rw [h4, hk1, neg_one_zsmul, map_neg, LinearEquiv.trans_apply, LinearEquiv.neg_apply, h3, neg_neg]⟩

def zeroBoundaryManifold {τ : C(Simplex m, ThomSpace q k Y)}
    (h : IsTransverseSimplex τ) {n : ℕ} (F : ⦋n+k+1⦌ₛ ⟶ ⦋m⦌ₛ)
    [ChartedSpace (Fin n → ℝ) (zeroEdge τ F)]
    (z : ∀ i : Fin (n+k+2), Chains ℤ (zeroSet τ (facetMorphism i ≫ F)) n)
    (hor : ∀ i, IsOrientedZeroChain τ (facetMorphism i ≫ F) n (z i))
    (hmc : zeroBoundaryChain τ F n z ∈ (singularComplex ℤ (zeroEdge τ F)).cycles n) :
    ClosedOrientedManifold.{0} n :=
  have : CompactSpace (zeroEdge τ F) :=
    isCompact_iff_compactSpace.mp (isClosed_zeroEdge τ F).isCompact
  have : T2Space (TopCat.of (zeroEdge τ F)) := inferInstanceAs (T2Space (zeroEdge τ F))
  have : CompactSpace (TopCat.of (zeroEdge τ F)) := inferInstanceAs (CompactSpace (zeroEdge τ F))
  have : SecondCountableTopology (TopCat.of (zeroEdge τ F)) :=
    inferInstanceAs (SecondCountableTopology (zeroEdge τ F))
  have : ChartedSpace (Fin n → ℝ) (TopCat.of (zeroEdge τ F)) :=
    inferInstanceAs (ChartedSpace (Fin n → ℝ) (zeroEdge τ F))
  closedOrientedManifoldOfDenseOrientation (TopCat.of (zeroEdge τ F))
    ((singularComplex ℤ (zeroEdge τ F)).cycleClass _ hmc)
    (dense_univ.mono fun x _ => localIntegralGenerator_zeroBoundary h F z hor hmc x)

theorem exists_interiorGenerator {τ : C(Simplex m, ThomSpace q k Y)}
    (h : IsTransverseSimplex τ) {n : ℕ} (F : ⦋n+k+1⦌ₛ ⟶ ⦋m⦌ₛ)
    (y : Chains ℤ (zeroSet τ F) (n+1)) (hyor : IsOrientedZeroChain τ F (n+1) y)
    (x : zeroSet τ F) (hx : x ∉ zeroEdge τ F)
    (hc : Chains.boundary ℤ n (orientationSign (n+1) • y) ∈
      Chains.supportedIn ℤ ({x}ᶜ : Set (zeroSet τ F)) n) :
    ∃ e : Relative.Homology ℤ ({x}ᶜ : Set (zeroSet τ F)) (n+1) ≃ₗ[ℤ] ℤ,
      e (ManifoldCollar.integralRelativeChainClass (W := TopCat.of (zeroSet τ F))
        (orientationSign (n+1) • y) ({x}ᶜ : Set (zeroSet τ F)) hc) = 1 := by
  have hF : n+k+1 = n+1+k := by omega
  obtain ⟨cs, -, hpar⟩ := exists_interior_charted h F hF n.succ_pos
  let := cs
  have : T2Space (TopCat.of (zeroSet τ F)) := inferInstanceAs (T2Space (zeroSet τ F))
  have hpos : ∀ i, 0 < x.1.1 i := fun i =>
    lt_of_le_of_ne (x.1.2.1 i) fun h0 => hx ⟨i, h0.symm⟩
  obtain ⟨e, H, -⟩ := exists_interior_reference hF hpar x hx
  have h1 : (orientationSign (n+1) * ((1 : ℤˣ) : ℤ)) • y = orientationSign (n+1) • y := by
    rw [Units.val_one, mul_one]
  have H' : HasLocalClass (orientationSign (n+1) • y) x e H.1 := h1 ▸ hyor hF x e 1 hpos H
  obtain ⟨hcyc, hcl⟩ := H'
  obtain ⟨e₀, he₀⟩ := exists_chartLocalClass_generator (M := zeroSet τ F) (n+1) e x H.1
  exact ⟨e₀, (congrArg e₀ hcl).trans he₀⟩

def zeroCollaredCycle {τ : C(Simplex m, ThomSpace q k Y)}
    (h : IsTransverseSimplex τ) {n : ℕ} (F : ⦋n+k+1⦌ₛ ⟶ ⦋m⦌ₛ)
    (z : ∀ i : Fin (n+k+2), Chains ℤ (zeroSet τ (facetMorphism i ≫ F)) n)
    (y : Chains ℤ (zeroSet τ F) (n+1))
    (hy : Chains.boundary ℤ n y = ∑ i : Fin (n+k+2), (-1 : ℤ)^i.val •
      Chains.push ℤ (zeroInclusion τ F (facetMorphism i)) n (z i))
    (hyor : IsOrientedZeroChain τ F (n+1) y) :
    ManifoldCollar.CollaredFundamentalCycle (W := TopCat.of (zeroSet τ F)) (A := zeroEdge τ F)
      n where
  boundaryClosed := isClosed_zeroEdge τ F
  chain := orientationSign (n+1) • y
  edge := zeroBoundaryChain τ F n z
  edge_eq := by
    refine (map_zsmul _ (orientationSign (n+1)) y).trans ?_
    rw [hy]
    exact (push_zeroBoundaryChain τ F n z).symm
  localOrientation x hx := exists_interiorGenerator h F y hyor x hx _

end Novikov

end
