module

public import Novikov.TransverseAdBoundaryExtension

@[expose] public section

noncomputable section

open Set Function CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits Opposite
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains OAI.Analysis
open scoped ContDiff Topology Simplicial ZeroObject

attribute [local instance] CategoryTheory.Limits.hasBinaryBiproducts_of_finite_biproducts

namespace Novikov

theorem isEmpty_zeroSet_of_lt {q k n : ℕ} {Y : Type} [TopologicalSpace Y]
    {τ : C(Simplex n, ThomSpace q k Y)} (hτ : IsTransverseSimplex τ) (hnk : n < k) :
    IsEmpty (zeroSet τ (𝟙 ⦋n⦌ₛ)) := by
  refine ⟨fun x => ?_⟩
  classical
  let w : Simplex n := x.1
  have hw : ThomSpace.height (τ w) = 0 := by
    have h : ThomSpace.height (τ (simplexFace (𝟙 ⦋n⦌ₛ) w)) = 0 := x.2
    rwa [simplexFace_id] at h
  let S : Finset (Fin (n+1)) := Finset.univ.filter fun i => 0 < w.1 i
  have hzero : ∀ j, j ∉ S → w.1 j = 0 := fun j hj =>
    le_antisymm (not_lt.mp fun h => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)) (w.2.1 j)
  have hsum : ∑ j ∈ S, w.1 j = 1 := by
    rw [Finset.sum_subset (Finset.subset_univ S) fun j _ hj => hzero j hj]
    exact w.2.2
  have hS : S.Nonempty := by
    refine Finset.nonempty_of_ne_empty fun h => ?_
    rw [h, Finset.sum_empty] at hsum
    exact zero_ne_one hsum
  obtain ⟨r, hr⟩ : ∃ r, S.card = r+1 := ⟨S.card-1, by
    have := Finset.card_pos.mpr hS
    omega⟩
  have hrn : r ≤ n := by
    have := Finset.card_le_univ S
    rw [Fintype.card_fin] at this
    omega
  let e := S.orderEmbOfFin hr
  let F : ⦋r⦌ₛ ⟶ ⦋n⦌ₛ := SemiSimplexCategory.homEquiv.symm e
  have hF : ∀ i, SemiSimplexCategory.homEquiv F i = e i := fun i =>
    DFunLike.congr_fun (SemiSimplexCategory.homEquiv.apply_symm_apply e) i
  have hmem : ∀ i, e i ∈ S := fun i => S.orderEmbOfFin_mem hr i
  have hysum : ∑ i, w.1 (e i) = 1 := by
    rw [← hsum, ← Finset.image_orderEmbOfFin_univ S hr, Finset.sum_image]
    exact fun a _ b _ h => e.injective h
  let y : Simplex r := ⟨fun i => w.1 (e i), fun i => w.2.1 _, hysum⟩
  have hface : simplexFace F y = w := by
    refine Subtype.ext (funext fun j => ?_)
    by_cases hj : j ∈ S
    · obtain ⟨i, rfl⟩ : ∃ i, e i = j := by
        have h : j ∈ Set.range e := by
          rw [Finset.range_orderEmbOfFin]
          exact hj
        exact h
      have h := simplexFace_apply_image F y i
      rw [hF] at h
      exact h
    · rw [hzero j hj]
      exact simplexFace_apply_of_notMem F y j fun i h => hj (by
        rw [← h, hF]
        exact hmem i)
  have hc : simplexCoordinates y ∈ openCoordinates r := by
    have hpos : ∀ i, 0 < y.1 i := fun i => (Finset.mem_filter.mp (hmem i)).2
    refine ⟨fun i => hpos i.succ, ?_⟩
    have h : y.1 0 + ∑ i : Fin r, y.1 i.succ = 1 := by
      rw [← Fin.sum_univ_succ]
      exact y.2.2
    change ∑ i : Fin r, y.1 i.succ < 1
    linarith [hpos 0]
  have h0 : ThomSpace.height (τ (simplexFace F (coordinatesSimplex (simplexCoordinates y)))) = 0 := by
    rw [coordinatesSimplex_simplexCoordinates, hface]
    exact hw
  obtain ⟨U, -, -, -, -, hsur⟩ := hτ.transverse F (simplexCoordinates y) hc h0
  have hdata := ThomSpace.data_of_height_lt (show ThomSpace.height
    (τ (simplexFace F (coordinatesSimplex (simplexCoordinates y)))) < 1 by
      rw [h0]
      exact zero_lt_one)
  let P := (coordinateProjection τ F (simplexCoordinates y)).toLinearMap
  let D := (fderiv ℝ (fun z => coordinateProjection τ F z (coordinateVector τ F z))
    (simplexCoordinates y)).toLinearMap
  have hle : LinearMap.range P ≤ LinearMap.range D := by
    rintro v ⟨u, rfl⟩
    exact hsur _ (DFunLike.congr_fun hdata.1 u)
  have h₁ : Module.finrank ℝ (LinearMap.range P) = k := hdata.2.2.1
  have h₂ := Submodule.finrank_mono hle
  have h₃ := LinearMap.finrank_range_le D
  rw [Module.finrank_fin_fun] at h₃
  omega

theorem isZero_coverObj_of_isEmpty {Y : Type} [TopologicalSpace Y] {Z : Type} [TopologicalSpace Z]
    [IsEmpty Z] (f : C(Z, Y)) (p : ℕ) : IsZero (coverObj f p) :=
  (IsZero.iff_id_eq_zero _).mpr (Sigma.hom_ext _ _ fun σ =>
    (IsEmpty.false (σ (FunctionSimplex.stdSimplex.vertex 0))).elim)

theorem isZero_sieveObj_of_isEmpty {Y : Type} [TopologicalSpace Y] {Z : Type} [TopologicalSpace Z]
    [IsEmpty Z] (f : C(Z, Y)) (P : CoverSieve Z) (p : ℕ) : IsZero (sieveObj f P p) :=
  (IsZero.iff_id_eq_zero _).mpr (Sigma.hom_ext _ _ fun σ =>
    (IsEmpty.false (σ.1 (FunctionSimplex.stdSimplex.vertex 0))).elim)

def contractionOfEquiv {V : Type*} [Category V] [Preadditive V] {X Z : ChainComplex V ℤ}
    (e : HomotopyEquiv X Z) (hZ : ∀ i, IsZero (Z.X i)) : Homotopy (𝟙 X) 0 :=
  e.homotopyHomInvId.symm.trans (Homotopy.ofEq (by
    have h : e.hom = 0 := HomologicalComplex.hom_ext _ _ fun i => (hZ i).eq_of_tgt _ _
    rw [h, zero_comp]))

def contractionPreimage {V W : Type*} [Category V] [Preadditive V] [Category W] [Preadditive W]
    (F : V ⥤ W) [F.Full] [F.Faithful] [F.Additive] (K : ChainComplex V ℤ)
    (h : Homotopy (𝟙 ((F.mapHomologicalComplex (ComplexShape.down ℤ)).obj K)) 0) :
    Homotopy (𝟙 K) 0 where
  hom i j := F.preimage (h.hom i j)
  zero i j hij := F.map_injective (by
    rw [F.map_preimage, F.map_zero]
    exact h.zero i j hij)
  comm i := by
    have h₁ : (ComplexShape.down ℤ).Rel i (i-1) := by
      change i-1+1 = i
      omega
    have h₂ : (ComplexShape.down ℤ).Rel (i+1) i := rfl
    have c := h.comm i
    rw [dNext_eq _ h₁, prevD_eq _ h₂] at c ⊢
    refine F.map_injective ?_
    rw [F.map_add, F.map_add, F.map_comp, F.map_comp, F.map_preimage, F.map_preimage]
    change F.map (𝟙 (K.X i)) = _ + F.map (0 : K.X i ⟶ K.X i)
    rw [F.map_id, F.map_zero]
    exact c

theorem homotopyEquivalences_of_contractions {V : Type*} [Category V] [Preadditive V]
    {X Z : ChainComplex V ℤ} (f : X ⟶ Z) (hX : Homotopy (𝟙 X) 0) (hZ : Homotopy (𝟙 Z) 0) :
    HomologicalComplex.homotopyEquivalences V (ComplexShape.down ℤ) f :=
  ⟨{ hom := f
     inv := 0
     homotopyHomInvId := (Homotopy.ofEq comp_zero).trans hX.symm
     homotopyInvHomId := (Homotopy.ofEq zero_comp).trans hZ.symm }, rfl⟩

theorem contractible_of_quasiIso_naturalModule {Y : Type} [TopologicalSpace Y]
    (K : ChainComplex (Karoubi (PathMatrix Y)) ℤ) (hK : ∀ j : ℤ, j < 0 → IsZero (K.X j))
    (C : ChainComplex (PathModule Y) ℕ) (hC : ∀ p, IsZero (C.X p)) (φ : C ⟶ naturalModule K)
    [QuasiIso φ] : Nonempty (Homotopy (𝟙 K) 0) := by
  obtain ⟨e, -⟩ := exists_extend_homotopyEquiv K hK C (fun p => by
    have := (hC p).isoZero
    exact Projective.of_iso this.symm inferInstance) φ
  have hz : ∀ j : ℤ, IsZero ((C.extend naturalChainEmbedding).X j) := fun j => by
    by_cases hj : j < 0
    · exact C.isZero_extend_X naturalChainEmbedding j fun p h => by
        rw [naturalChainEmbedding_apply] at h
        omega
    · obtain ⟨p, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.mp hj)
      exact (hC p).of_iso (C.extendXIso naturalChainEmbedding (naturalChainEmbedding_apply p))
  exact ⟨contractionPreimage (pathYoneda Y) K (contractionOfEquiv e.symm hz)⟩

theorem boundaryNondegeneracy_of_lt {q k n : ℕ} {Y : Type} [TopologicalSpace Y] (hnk : n < k) :
    BoundaryNondegeneracy q k n Y := by
  intro τ hτ T vt hv hcm _ hT0 z _ _ _ _ B _ hB0 g _ Φ hΦ _ s _
  have := isEmpty_zeroSet_of_lt hτ hnk
  have := quasiIso_coverChainMap (zeroLabel τ (𝟙 ⦋n⦌ₛ)) T vt hv.1 (hT0 (-1) (by omega)) hcm
  obtain ⟨hT⟩ := contractible_of_quasiIso_naturalModule T hT0 (coverChains (zeroLabel τ (𝟙 ⦋n⦌ₛ)))
    (fun p => isZero_coverObj_of_isEmpty _ p) (coverChainMap (zeroLabel τ (𝟙 ⦋n⦌ₛ)) T vt hv.1)
  obtain ⟨hB⟩ := contractible_of_quasiIso_naturalModule B hB0
    (sieveChains (zeroLabel τ (𝟙 ⦋n⦌ₛ)) (boundarySieve τ))
    (fun p => isZero_sieveObj_of_isEmpty _ _ p) Φ
  have hdual : ∀ (m : ℤ) (X : AdditiveAdjoint.ProjectiveChain (C := PathMatrix Y))
      (_ : Homotopy (𝟙 X) 0),
      Nonempty (Homotopy (𝟙 (AdditiveAdjoint.projectiveDualChain (pathMatrixAdjoint Y) m X)) 0) :=
    fun m X h => by
      have h₀ : AdditiveAdjoint.projectiveDualChainMap (pathMatrixAdjoint Y) m (0 : X ⟶ X) = 0 := by
        refine HomologicalComplex.hom_ext _ _ fun i => ?_
        change AdditiveAdjoint.projectiveAdjoint (pathMatrixAdjoint Y) (0 : X.X (m-i) ⟶ X.X (m-i)) = 0
        exact map_zero (AdditiveAdjoint.projectiveAdjointHom (pathMatrixAdjoint Y) _ _)
      exact ⟨(Homotopy.ofEq (AdditiveAdjoint.projectiveDualChainMap_id
          (pathMatrixAdjoint Y) m X).symm).trans
        ((AdditiveAdjoint.projectiveDualHomotopy (pathMatrixAdjoint Y) m h).trans (Homotopy.ofEq h₀))⟩
  have hcone : Nonempty (Homotopy (𝟙 (HomologicalComplex.homotopyCofiber g)) 0) := by
    let O : ChainComplex (Karoubi (PathMatrix Y)) ℤ := 0
    have hO : ∀ i, IsZero (O.X i) := fun i =>
      (HomologicalComplex.eval _ _ i).map_isZero (isZero_zero _)
    have zeroEquiv : ∀ (X : ChainComplex (Karoubi (PathMatrix Y)) ℤ) (_ : Homotopy (𝟙 X) 0),
        ∃ a : HomotopyEquiv X O, a.hom = 0 := fun X h =>
      ⟨{ hom := 0
         inv := 0
         homotopyHomInvId := (Homotopy.ofEq zero_comp).trans h.symm
         homotopyInvHomId := Homotopy.ofEq ((isZero_zero _).eq_of_src _ _) }, rfl⟩
    obtain ⟨a, ha⟩ := zeroEquiv B hB
    obtain ⟨b, hb⟩ := zeroEquiv T hT
    have hsq : g ≫ b.hom = a.hom ≫ (0 : O ⟶ O) := by
      rw [hb, comp_zero, comp_zero]
    refine ⟨contractionOfEquiv
      (chainConeMapHomotopyEquiv a b hsq) fun i => ?_⟩
    have h : (ComplexShape.down ℤ).Rel i (i-1) := by
      change i-1+1 = i
      omega
    exact IsZero.of_iso ((biprod_isZero_iff _ _).mpr ⟨hO _, hO _⟩)
      (HomologicalComplex.homotopyCofiber.XIsoBiprod (0 : O ⟶ O) i (i-1) h)
  obtain ⟨hdB⟩ := hdual (((n : ℤ)-k)-1) B hB
  obtain ⟨hdT⟩ := hdual ((n : ℤ)-k) T hT
  obtain ⟨hC⟩ := hcone
  exact (AdditiveAdjoint.relativeSymmetricNondegenerate_iff (pathMatrixAdjoint Y) s).mpr
    ⟨homotopyEquivalences_of_contractions _ hdB hB, homotopyEquivalences_of_contractions _ hdT hC⟩

end Novikov
