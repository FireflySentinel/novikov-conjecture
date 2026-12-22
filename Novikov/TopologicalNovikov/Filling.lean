module

public import Novikov.TopologicalBordism.Bordism
public import Novikov.TopologicalBordism.BoundaryClass
public import Novikov.ClosedManifoldSumSignature
public import Novikov.TopologicalNovikov.Comparison
public import Novikov.TopologicalNovikov.Restriction
public import Novikov.CollaredSymmetricSignature
public import Novikov.SignatureOrientation

@[expose] public section

noncomputable section

open CategoryTheory HomologicalComplex OAI.Topology.SingularHomology
  OAI.Topology.SingularHomology.Chains

namespace Novikov

namespace TopologicalFilling

variable {d : ℕ} {Y : TopCat.{0}} {ι : Type} [Fintype ι]
  {M : ι → ClosedOrientedManifold.{0} d} {ε : ι → ℤ} {f : ∀ i, (M i).space ⟶ Y}

theorem exists_hirzebruchClass (W : TopologicalFilling M ε f) (j : ℕ)
    (L : ∀ i, rationalCohomology (M i).space (4*j))
    (hL : ∀ i, PontryaginDef.IsHirzebruchLClass (M i) j (L i)) :
    ∃ c : rationalCohomology W.total (4*j),
      ∀ i, rationalCohomologyMap (W.inclusion i) (4*j) c = L i := by
  let b (i : ι) : (M i).space → W.boundary := fun x => W.boundaryIso ⟨i, x⟩
  have hb (i : ι) : Topology.IsOpenEmbedding (b i) :=
    W.boundaryIso.isOpenEmbedding.comp
      (Topology.IsOpenEmbedding.sigmaMk (σ := fun i => (M i).space) (i := i))
  let chartB (a : W.boundary) : OpenPartialHomeomorph W.boundary (Fin d → ℝ) :=
    have : Nonempty (M (W.boundaryIso.symm a).1).space := ⟨(W.boundaryIso.symm a).2⟩
    letI := (M (W.boundaryIso.symm a).1).charts
    ((hb _).toOpenPartialHomeomorph (b _)).symm.trans
      (chartAt (Fin d → ℝ) (W.boundaryIso.symm a).2)
  let : ChartedSpace (Fin d → ℝ) W.boundary :=
    { atlas := Set.range chartB
      chartAt := chartB
      mem_chart_source := fun a => by
        have : Nonempty (M (W.boundaryIso.symm a).1).space := ⟨(W.boundaryIso.symm a).2⟩
        let := (M (W.boundaryIso.symm a).1).charts
        have ha : b _ (W.boundaryIso.symm a).2 = a := W.boundaryIso.apply_symm_apply a
        have hi : ((hb (W.boundaryIso.symm a).1).toOpenPartialHomeomorph (b _)).symm a =
            (W.boundaryIso.symm a).2 := by
          conv_lhs => arg 2; rw [← ha]
          exact (hb _).toOpenPartialHomeomorph_left_inv _
        refine ⟨?_, ?_⟩
        · exact ((hb (W.boundaryIso.symm a).1).toOpenPartialHomeomorph_target (b _)).symm ▸
            ⟨(W.boundaryIso.symm a).2, ha⟩
        · change ((hb (W.boundaryIso.symm a).1).toOpenPartialHomeomorph (b _)).symm a ∈
            (chartAt (Fin d → ℝ) (W.boundaryIso.symm a).2).source
          rw [hi]
          exact mem_chart_source _ _
      chart_mem_atlas := Set.mem_range_self }
  have : ChartedSpace (Fin (d+1) → ℝ) (↥(W.boundaryᶜ)) := W.charts
  let X := W.collar.orientedDouble W.cycle
  obtain ⟨LX, hLX, -⟩ := isHirzebruchLClass_existsUnique X j
  let p : W.total ⟶ X.space := TopCat.ofHom W.collar.doublePlus
  refine ⟨rationalCohomologyMap p (4*j) LX, fun i => ?_⟩
  let h : ℝ ≃ₜ Set.Ioo (-1 : ℝ) 1 := (orderIsoIooNegOneOne ℝ).toHomeomorph
  let col : (M i).space × ℝ → W.collar.doubleCollar := fun q =>
    W.collar.doubleCollarHomeomorph (b i q.1, h q.2)
  have hcol : Topology.IsOpenEmbedding col :=
    W.collar.doubleCollarHomeomorph.isOpenEmbedding.comp ((hb i).prodMap h.isOpenEmbedding)
  let e₀ : (M i).space × ℝ → W.collar.doubleSpace := Subtype.val ∘ col
  have he₀ : Topology.IsOpenEmbedding e₀ :=
    (IsOpen.isOpenEmbedding_subtypeVal (X := W.collar.doubleSpace)
      W.collar.doubleCollar_isOpen).comp hcol
  let e : C((M i).space × ℝ, X.space) := ⟨e₀, he₀.continuous⟩
  have he : Topology.IsOpenEmbedding e := he₀
  have hz : PontryaginDef.zeroSlice e = W.inclusion i ≫ p := by
    ext x
    have h0 : (h 0 : ℝ) = 0 := by
      change ((orderIsoIooNegOneOne ℝ) 0 : ℝ) = 0
      simp [orderIsoIooNegOneOne]
      exact (show (0:ℝ) / (1 + |(0:ℝ)|) = 0 from zero_div _)
    have habs : ManifoldCollar.doubleCollarAbs (h 0) = 0 := Subtype.ext (by
      change |(h 0 : ℝ)| = 0
      rw [h0, abs_zero])
    change (W.collar.doubleCollarPoint (b i x) (h 0)) = W.collar.doublePlus (b i x).val
    refine Subtype.ext (Prod.ext ?_ ?_)
    · change W.collar.embed (b i x, ManifoldCollar.doubleCollarAbs (h 0)) = (b i x).val
      rw [habs]
      exact W.collar.zero_apply _
    · change (h 0 : ℝ) = W.collar.boundaryCoordinate (b i x).val
      rw [h0]
      exact ((W.collar.boundaryCoordinate_eq_zero_iff _).mpr (b i x).property).symm
  have u := (isHirzebruchLClass_existsUnique (M i) j).unique
    (PontryaginDef.isHirzebruchLClass_zeroSlice e he j LX hLX) (hL i)
  rw [hz] at u
  rw [← u]
  exact LinearMap.ext fun v =>
    (congrArg LX (LinearMap.congr_fun (rationalHomologyMap_comp _ _ _) v)).symm

theorem sum_cupCharacteristicNumber_eq_zero {G : Type} [Group G]
    {f : ∀ i, (M i).space ⟶ classifyingSpace G} (W : TopologicalFilling M ε f)
    (j : ℕ) (hj : 4*j ≤ d) (x : rationalCohomology (classifyingSpace G) (d-4*j))
    (L : ∀ i, rationalCohomology (M i).space (4*j))
    (hL : ∀ i, PontryaginDef.IsHirzebruchLClass (M i) j (L i)) :
    ∑ i, (ε i : ℚ) * cupCharacteristicNumber (M i) (f i) (d-4*j) (4*j)
      (Nat.sub_add_cancel hj) x (L i) =
      0 := by
  obtain ⟨c, hc⟩ := W.exists_hirzebruchClass j L hL
  let z := rationalCupProduct W.total (d-4*j) (4*j) d (Nat.sub_add_cancel hj)
    (rationalCohomologyMap W.map (d-4*j) x) c
  have h (i : ι) : cupCharacteristicNumber (M i) (f i) (d-4*j) (4*j)
      (Nat.sub_add_cancel hj) x (L i) =
      z (rationalHomologyMap (W.inclusion i) d (M i).rationalFundamentalClass) := by
    have hf : W.inclusion i ≫ W.map = f i := by
      ext y
      exact W.map_boundary i y
    have he : rationalCohomologyMap (W.inclusion i) d z =
        rationalCupProduct (M i).space (d-4*j) (4*j) d (Nat.sub_add_cancel hj)
          (rationalCohomologyMap (f i) (d-4*j) x) (L i) := by
      refine (rationalCupProduct_pullback _ _ _ _ _ _ _).trans ?_
      have hcm : rationalCohomologyMap (W.inclusion i) (d-4*j)
          (rationalCohomologyMap W.map (d-4*j) x) = rationalCohomologyMap (f i) (d-4*j) x := by
        rw [← hf]
        exact LinearMap.ext fun v =>
          (congrArg x (LinearMap.congr_fun (rationalHomologyMap_comp _ _ _) v)).symm
      rw [hcm, hc]
    exact (LinearMap.congr_fun he (M i).rationalFundamentalClass).symm
  simp_rw [h, ← smul_eq_mul, ← map_smul z]
  rw [← map_sum]
  refine (congrArg z ?_).trans (map_zero z)
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (sum_fundamentalClass_eq_zero W)
  rfl

end TopologicalFilling

theorem nsmul_complexSymmetricSignature_add_eq_zero_of_filling {G : Type} [Group G] {d k : ℕ}
    (M N : ClosedOrientedManifold.{0} d) (f : M.space ⟶ classifyingSpace G)
    (g : N.space ⟶ classifyingSpace G)
    (W : TopologicalFilling (Y := classifyingSpace G) (ι := Fin k ⊕ Unit)
      (Sum.elim (fun _ => M) fun _ => N) (Sum.elim (fun _ => 1) fun _ => -1)
      (fun i => match i with
        | Sum.inl _ => f
        | Sum.inr _ => g)) :
    (k : ℤ) • complexSymmetricSignature M f +
      complexSymmetricSignature (reverseClosedOrientation N) g = 0 := by
  let fam : Fin k ⊕ Unit → ClosedOrientedManifold.{0} d := Sum.elim (fun _ => M) fun _ => N
  let X : Fin k ⊕ Unit → ClosedOrientedManifold.{0} d :=
    Sum.elim (fun _ => M) fun _ => reverseClosedOrientation N
  let fX : ∀ i, (X i).space ⟶ classifyingSpace G := fun i => match i with
    | Sum.inl _ => f
    | Sum.inr _ => g
  obtain ⟨P, h, gP, hg, hfund, hsig⟩ := exists_disjointUnion X fX
  have (i : Fin k ⊕ Unit) : CompactSpace (fam i).space := (fam i).compact
  let ψ : (Σ i, (X i).space) ≃ₜ (Σ i, (fam i).space) :=
    { toFun := fun y => match y with
        | ⟨.inl a, x⟩ => ⟨.inl a, x⟩
        | ⟨.inr u, x⟩ => ⟨.inr u, x⟩
      invFun := fun y => match y with
        | ⟨.inl a, x⟩ => ⟨.inl a, x⟩
        | ⟨.inr u, x⟩ => ⟨.inr u, x⟩
      left_inv := by rintro ⟨_ | _, x⟩ <;> rfl
      right_inv := by rintro ⟨_ | _, x⟩ <;> rfl
      continuous_toFun := continuous_sigma fun i => by
        cases i with
        | inl a => exact continuous_sigmaMk (σ := fun i => (fam i).space) (i := .inl a)
        | inr u => exact continuous_sigmaMk (σ := fun i => (fam i).space) (i := .inr u)
      continuous_invFun := continuous_sigma fun i => by
        cases i with
        | inl a => exact continuous_sigmaMk (σ := fun i => (X i).space) (i := .inl a)
        | inr u => exact continuous_sigmaMk (σ := fun i => (X i).space) (i := .inr u) }
  let e : P.space ≃ₜ W.boundary := h.symm.trans (ψ.trans W.boundaryIso)
  let hb : P.space ≅ TopCat.of W.boundary := TopCat.isoOfHomeo e
  let : T2Space P.space := P.hausdorff
  let : ChartedSpace (Fin d → ℝ) P.space := P.charts
  let : ChartedSpace P.space W.boundary := e.symm.toOpenPartialHomeomorph.singletonChartedSpace rfl
  let : ChartedSpace (Fin d → ℝ) W.boundary := ChartedSpace.comp (Fin d → ℝ) P.space W.boundary
  let b (i : Fin k ⊕ Unit) : (fam i).space ⟶ TopCat.of W.boundary :=
    TopCat.ofHom ⟨fun x => W.boundaryIso ⟨i, x⟩,
      W.boundaryIso.continuous.comp continuous_sigmaMk⟩
  let c (i : Fin k ⊕ Unit) : (X i).space ⟶ P.space :=
    TopCat.ofHom ⟨fun x => h ⟨i, x⟩, h.continuous.comp continuous_sigmaMk⟩
  let S := TopCat.toSSet.obj (TopCat.of W.boundary)
  let ce : LinearMap.ker (chainDegreeShortComplex (freeSimplicialComplex S) d).g.hom :=
    ⟨oaiIntegralChainToRationalFree (TopCat.of W.boundary) d W.cycle.edge,
      collaredEdge_rational_cycle W.cycle⟩
  let zb (i : Fin k ⊕ Unit) : LinearMap.ker (chainDegreeShortComplex (freeSimplicialComplex S) d).g.hom :=
    shortComplexCycleMap ((shortComplexFunctor' _ _ (d+1) d (d-1)).map
      (freeSimplicialComplexMap (TopCat.toSSet.map (b i)))) (fam i).fundamentalFreeCycleData
  let ε : Fin k ⊕ Unit → ℤ := Sum.elim (fun _ => 1) fun _ => -1
  have hce : chainClass (freeSimplicialComplex S) d ce =
      ∑ i, (ε i : ℚ) • chainClass (freeSimplicialComplex S) d (zb i) := by
    simp_rw [← map_smul]
    rw [← map_sum, chainClass_eq_iff_boundary]
    refine ⟨-W.edgeChain, ?_⟩
    rw [freeSimplicialComplex_d]
    change freeSimplicialBoundary S d (-W.edgeChain) = _
    rw [AddSubmonoidClass.coe_finsetSum, map_neg]
    have he : ∑ i, ((ε i : ℚ) • zb i).1 =
        oaiIntegralChainToRationalFree (TopCat.of W.boundary) d W.cycle.edge +
          freeSimplicialBoundary S d W.edgeChain := by
      refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) W.edge_fundamental
      rw [Submodule.coe_smul, Int.cast_smul_eq_zsmul]
      rfl
    rw [he]
    change _ = oaiIntegralChainToRationalFree (TopCat.of W.boundary) d W.cycle.edge - _
    abel
  have hterm (i : Fin k ⊕ Unit) :
      rationalHomologyMap (c i ≫ hb.hom) d (X i).rationalFundamentalClass =
        (ε i : ℚ) • rationalHomologyMap (b i) d (fam i).rationalFundamentalClass := by
    have hcb : c i ≫ hb.hom = TopCat.ofHom ⟨fun x => W.boundaryIso (ψ ⟨i, x⟩),
        W.boundaryIso.continuous.comp (ψ.continuous.comp continuous_sigmaMk)⟩ := by
      ext x
      exact congrArg (fun y => (W.boundaryIso (ψ y)).val) (h.symm_apply_apply ⟨i, x⟩)
    rw [hcb]
    rcases i with a | u
    · rw [show (ε (.inl a) : ℚ) = 1 from by norm_num [ε], one_smul]
      rfl
    · rw [show (ε (.inr u) : ℚ) = -1 from by norm_num [ε], neg_one_smul]
      change rationalHomologyMap (b (.inr u)) d (reverseClosedOrientation N).rationalFundamentalClass = _
      rw [reverseClosedOrientation_rationalFundamentalClass]
      exact map_neg _ _
  have hedge : homologyMap (simpChainFreeComplexIso S).inv d (chainClass (freeSimplicialComplex S) d ce) =
      rationalHomologyMap hb.hom d P.rationalFundamentalClass := by
    have hP : rationalHomologyMap hb.hom d P.rationalFundamentalClass =
        ∑ i, (ε i : ℚ) • rationalHomologyMap (b i) d (fam i).rationalFundamentalClass := by
      rw [hfund, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← hterm]
      exact (LinearMap.congr_fun (rationalHomologyMap_comp (c i) hb.hom d) _).symm
    have hi : homologyMap (simpChainFreeComplexIso S).hom d ≫
        homologyMap (simpChainFreeComplexIso S).inv d = 𝟙 _ := by
      rw [← homologyMap_comp, Iso.hom_inv_id, homologyMap_id]
    have hz : chainClass (freeSimplicialComplex S) d ce =
        homologyMap (simpChainFreeComplexIso S).hom d
          (rationalHomologyMap hb.hom d P.rationalFundamentalClass) := by
      rw [hce, hP]
      refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_)
        (map_sum (homologyMap (simpChainFreeComplexIso S).hom d).hom _ _).symm
      exact (congrArg ((ε i : ℚ) • ·)
        (chainClass_push_fundamentalFreeCycleData (fam i) (b i))).trans
        (map_smul (homologyMap (simpChainFreeComplexIso S).hom d).hom _ _).symm
    rw [hz]
    exact ConcreteCategory.congr_hom hi _
  have : ChartedSpace (Fin (d+1) → ℝ) (↥(W.boundaryᶜ)) := W.charts
  obtain ⟨w, hw⟩ := exists_collaredEdgeChain (M := P) (h := hb) W.cycle hedge
  have h0 := complexSymmetricSignature_eq_zero_of_collared W.collar W.cycle W.map P hb w hw
  have hmap : (hb.hom ≫ singularSubspaceIncl W.boundary) ≫ W.map = gP := by
    ext p
    obtain ⟨⟨i, x⟩, rfl⟩ := h.surjective p
    change W.map (W.boundaryIso (ψ (h.symm (h ⟨i, x⟩)))).val = gP (h ⟨i, x⟩)
    rw [h.symm_apply_apply, hg]
    rcases i with a | u
    · exact W.map_boundary (.inl a) x
    · exact W.map_boundary (.inr u) x
  rw [hmap, hsig, Fintype.sum_sum_type] at h0
  rw [← h0]
  simp only [X, fX, Sum.elim_inl, Sum.elim_inr, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    Fintype.card_unit, one_smul, natCast_zsmul]

end Novikov
