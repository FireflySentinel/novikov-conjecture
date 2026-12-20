module

public import Novikov.TransverseAdCoverTransport
public import Novikov.TransverseAdEdge
public import Novikov.TransverseAdQuasiIso

@[expose] public section

noncomputable section

open Set Function CategoryTheory CategoryTheory.Limits CategoryTheory.Idempotents HomologicalComplex
  OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains OAI.Analysis
open scoped Simplicial

namespace Novikov

section Homotopy

variable {Y : Type} [TopologicalSpace Y] {Z : Type} [TopologicalSpace Z] {f g : C(Z, Y)}
  (H : g.Homotopy f)

def homotopyPathObjIso (z : Z) : pathObj (g z) ≅ pathObj (f z) where
  hom := pathHom (Path.Homotopic.Quotient.mk (H.evalAt z))
  inv := pathHom (Path.Homotopic.Quotient.mk (H.evalAt z)).symm
  hom_inv_id := by rw [← pathHom_trans, Path.Homotopic.Quotient.trans_symm, pathHom_refl]
  inv_hom_id := by rw [← pathHom_trans, Path.Homotopic.Quotient.symm_trans, pathHom_refl]

theorem coverEdge_homotopy {p r : ℕ} (σ : C(Simplex r, Z)) (θ : Fin (p+1) → Fin (r+1)) :
    coverEdge g σ θ ≫ (homotopyPathObjIso H
        ((σ.comp (simplexMap θ)) (FunctionSimplex.stdSimplex.vertex 0))).hom =
      (homotopyPathObjIso H (σ (FunctionSimplex.stdSimplex.vertex 0))).hom ≫ coverEdge f σ θ := by
  refine (pathHom_trans _ _).symm.trans ((congrArg pathHom ?_).trans (pathHom_trans _ _))
  exact Path.Homotopic.Quotient.eq.mpr (Path.Homotopic.map_trans_evalAt H
    ((simplexSegment (FunctionSimplex.stdSimplex.vertex 0)
      (simplexMap θ (FunctionSimplex.stdSimplex.vertex 0))).map σ.continuous))

def coverObjHomotopyIso (p : ℕ) : coverObj g p ≅ coverObj f p :=
  Sigma.mapIso fun σ : C(Simplex p, Z) =>
    (pathYoneda Y).mapIso (homotopyPathObjIso H (σ (FunctionSimplex.stdSimplex.vertex 0)))

theorem coverInclusion_homotopyIso (p : ℕ) (σ : C(Simplex p, Z)) :
    coverInclusion g σ ≫ (coverObjHomotopyIso H p).hom =
      (pathYoneda Y).map (homotopyPathObjIso H (σ (FunctionSimplex.stdSimplex.vertex 0))).hom ≫
        coverInclusion f σ :=
  Sigma.ι_map (fun τ : C(Simplex p, Z) =>
    ((pathYoneda Y).mapIso (homotopyPathObjIso H (τ (FunctionSimplex.stdSimplex.vertex 0)))).hom) σ

def coverChainsHomotopyIso : coverChains g ≅ coverChains f :=
  (AlgebraicTopology.alternatingFaceMapComplex (PathModule Y)).mapIso
    (NatIso.ofComponents (F := coverSimplicial g) (G := coverSimplicial f)
      (fun n => coverObjHomotopyIso H n.unop.len) fun {a b} θ => by
        refine Sigma.hom_ext _ _ fun σ => ?_
        change coverInclusion g σ ≫ coverMap g θ.unop.toOrderHom ≫
            (coverObjHomotopyIso H b.unop.len).hom =
          coverInclusion g σ ≫ (coverObjHomotopyIso H a.unop.len).hom ≫
            coverMap f θ.unop.toOrderHom
        rw [← Category.assoc, coverInclusion_map, ← Category.assoc (coverInclusion g σ),
          coverInclusion_homotopyIso, Category.assoc, coverInclusion_homotopyIso,
          Category.assoc, coverInclusion_map, ← Category.assoc, ← Category.assoc,
          ← Functor.map_comp, ← Functor.map_comp, coverEdge_homotopy])

end Homotopy

variable {q k n : ℕ} {Y : Type} [TopologicalSpace Y]

theorem exists_zeroSetCoverModel {τ : C(Simplex n, ThomSpace q k Y)} (h : IsTransverseSimplex τ)
    {G : Type} [Group G] (F : TopCat.of (zeroSet τ (𝟙 ⦋n⦌ₛ)) ⟶ classifyingSpace G) :
    ∃ N, Nonempty (CoverChainModel F N) := by
  have : T2Space (TopCat.of (zeroSet τ (𝟙 ⦋n⦌ₛ))) :=
    inferInstanceAs (T2Space (zeroSet τ (𝟙 ⦋n⦌ₛ)))
  have : CompactSpace (TopCat.of (zeroSet τ (𝟙 ⦋n⦌ₛ))) :=
    inferInstanceAs (CompactSpace (zeroSet τ (𝟙 ⦋n⦌ₛ)))
  have : SecondCountableTopology (TopCat.of (zeroSet τ (𝟙 ⦋n⦌ₛ))) :=
    inferInstanceAs (SecondCountableTopology (zeroSet τ (𝟙 ⦋n⦌ₛ)))
  by_cases hn : n ≤ k
  · have key : ∃ (_ : ChartedSpace (Fin 0 → ℝ) (TopCat.of (zeroSet τ (𝟙 ⦋n⦌ₛ))))
        (z : Homology ℤ (TopCat.of (zeroSet τ (𝟙 ⦋n⦌ₛ))) 0),
        ∀ x, localIntegralGenerator z x := by
      rcases hn.lt_or_eq with hlt | heq
      · have hE (x : zeroSet τ (𝟙 ⦋n⦌ₛ)) : False := (le_of_mem_zeroSet h n _ x).not_gt hlt
        exact ⟨{ atlas := ∅
                 chartAt := fun x => (hE x).elim
                 mem_chart_source := fun x => (hE x).elim
                 chart_mem_atlas := fun x => (hE x).elim }, 0, fun x => (hE x).elim⟩
      · have hr : n = 0+k := by omega
        have hint (x : zeroSet τ (𝟙 ⦋n⦌ₛ)) (i : Fin (n+1)) : 0 < x.1.1 i := by
          refine lt_of_le_of_ne (x.1.2.1 i) fun h0 => ?_
          cases n with
          | zero =>
            have h1 := x.1.2.2
            rw [Fin.sum_univ_one] at h1
            rw [Fin.fin_one_eq_zero i, h1] at h0
            exact zero_ne_one h0
          | succ r =>
            obtain ⟨j, y, -⟩ := (mem_zeroEdge_iff τ (𝟙 ⦋r+1⦌ₛ) x).mp ⟨i, h0.symm⟩
            have h1 := le_of_mem_zeroSet h r _ y
            omega
        choose e ε He using fun x => exists_frameParametrization h (𝟙 _) hr x (hint x)
        obtain ⟨c, hc⟩ := exists_zeroPointChain h (𝟙 _) hr
        let cs : ChartedSpace (Fin 0 → ℝ) (TopCat.of (zeroSet τ (𝟙 ⦋n⦌ₛ))) :=
          { atlas := range e
            chartAt := e
            mem_chart_source := fun x => (He x).1
            chart_mem_atlas := fun x => mem_range_self x }
        have hz : c ∈ (singularComplex ℤ (zeroSet τ (𝟙 ⦋n⦌ₛ))).cycles 0 :=
          Complex.mem_cycles_zero _ _
        refine ⟨cs, (singularComplex ℤ (zeroSet τ (𝟙 ⦋n⦌ₛ))).cycleClass c hz, fun x => ?_⟩
        obtain ⟨hcyc, hcl⟩ := hc hr x (e x) (ε x) (hint x) (He x)
        obtain ⟨E, hE⟩ := exists_chartLocalClass_generator (M := zeroSet τ (𝟙 ⦋n⦌ₛ)) 0 (e x) x
          (He x).1
        have hP : (supportedComplex ℤ ({x}ᶜ : Set (zeroSet τ (𝟙 ⦋n⦌ₛ)))).projection.homologyMap 0
              ((ε x : ℤ) • (singularComplex ℤ (zeroSet τ (𝟙 ⦋n⦌ₛ))).cycleClass c hz) =
            relativeEquivChains (TopCat.of (zeroSet τ (𝟙 ⦋n⦌ₛ)))
              ({x}ᶜ : Set (zeroSet τ (𝟙 ⦋n⦌ₛ))) 0 (chartLocalClass 0 (e x) x (He x).1) := by
          have h1 : orientationSign 0 * (ε x : ℤ) = (ε x : ℤ) := one_mul _
          rw [map_zsmul]
          refine (congrArg ((ε x : ℤ) • ·) (ChainMap.homologyMap_cycleClass
            (supportedComplex ℤ ({x}ᶜ : Set (zeroSet τ (𝟙 ⦋n⦌ₛ)))).projection hz)).trans ?_
          rw [← hcl]
          refine (map_zsmul _ _ _).symm.trans (congrArg _ (Subtype.ext ?_))
          rw [h1]
          exact (map_zsmul _ _ _).symm
        rw [← hP, map_zsmul] at hE
        rcases Int.units_eq_one_or (ε x) with h1 | h1
        · rw [h1, Units.val_one, one_zsmul] at hE
          exact ⟨E, hE⟩
        · rw [h1, Units.val_neg, Units.val_one, neg_one_zsmul] at hE
          exact ⟨(LinearEquiv.neg ℤ).trans E, hE⟩
    obtain ⟨cs, z, hz⟩ := key
    let M := closedOrientedManifoldOfDenseOrientation (TopCat.of (zeroSet τ (𝟙 ⦋n⦌ₛ))) z
      (dense_univ.mono fun x _ => hz x)
    exact ⟨0, matrixCoverModel_exists M F⟩
  · obtain ⟨d, rfl⟩ : ∃ d, n = d+k+1 := ⟨n-k-1, by omega⟩
    have hF : d+k+1 = d+1+k := by omega
    obtain ⟨cs, hpos, -⟩ := exists_interior_charted h (𝟙 ⦋d+k+1⦌ₛ) hF d.succ_pos
    let := cs
    obtain ⟨cse⟩ := h.exists_edge_chartedSpace (𝟙 ⦋d+k+1⦌ₛ) hF
    let := cse
    obtain ⟨K⟩ := h.exists_manifoldCollar (𝟙 ⦋d+k+1⦌ₛ)
    obtain ⟨D, -⟩ := ManifoldCollar.exists_collaredFundamentalCycle K
      (isClosed_zeroEdge τ (𝟙 ⦋d+k+1⦌ₛ)) d hpos
    obtain ⟨P, ⟨eP⟩, hp, hb, hf⟩ := K.coverFiniteProjectiveModel_of_collared D F
    exact ⟨d+1, coverChainModel_of_moduleModel F (d+1) P eP hp hb hf⟩

theorem exists_projectiveCoverModel
    (hY : ∃ (G : Type) (_ : Group G) (ψ : C(RealizationModel (groupNerve G), Y))
      (c : C(Y, RealizationModel (groupNerve G))), (ψ.comp c).Homotopic (ContinuousMap.id Y))
    (τ : C(Simplex n, ThomSpace q k Y)) (h : IsTransverseSimplex τ) :
    ∃ D : ChainComplex (Karoubi (PathMatrix Y)) ℤ,
      AdditiveAdjoint.boundedProjectiveChain D ∧ (∀ j : ℤ, j < 0 → IsZero (D.X j)) ∧
      Nonempty (HomotopyEquiv
        ((coverChains (zeroLabel τ (𝟙 ⦋n⦌ₛ))).extend naturalChainEmbedding)
        (((pathYoneda Y).mapHomologicalComplex (ComplexShape.down ℤ)).obj D)) := by
  obtain ⟨G, _, ψ, c, hψ⟩ := hY
  let f := zeroLabel τ (𝟙 ⦋n⦌ₛ)
  let F : TopCat.of (zeroSet τ (𝟙 ⦋n⦌ₛ)) ⟶ classifyingSpace G :=
    TopCat.ofHom (c.comp f) ≫ (realizationModelIso (groupNerve G)).inv
  have hF : classifyingModelMap F = c.comp f := by
    exact congrArg TopCat.Hom.hom ((Category.assoc _ _ _).trans
      ((congrArg (TopCat.ofHom (c.comp f) ≫ ·)
        (realizationModelIso (groupNerve G)).inv_hom_id).trans (Category.comp_id _)))
  have hg : (coverBaseMap ψ F).Homotopic f := by
    unfold coverBaseMap
    rw [hF]
    exact hψ.comp (ContinuousMap.Homotopic.refl f)
  obtain ⟨H⟩ := hg
  obtain ⟨N, ⟨Q⟩⟩ := exists_zeroSetCoverModel h F
  let D := coverPathChain ψ (matrixCoverModelExtended Q)
  have hD (j : ℤ) (hj : j < 0 ∨ (N : ℤ) < j) : IsZero (D.X j) :=
    (coverPathCompleted ψ).map_isZero (matrixCoverModelExtended_bounded Q j hj)
  obtain ⟨e, -⟩ := exists_coverModel_homotopyEquiv (coverBaseMap ψ F) D
    (coverChainVertex ψ F Q) (coverChainVertex_isVertexChain ψ F Q).1 (fun j hj => hD j (Or.inl hj))
    (coverChainVertex_isCoverModel ψ F Q)
  refine ⟨D, ⟨0, N, hD⟩, fun j hj => hD j (Or.inl hj), ⟨HomotopyEquiv.trans
    (HomotopyEquiv.ofIso ?_) e⟩⟩
  exact (ComplexShape.Embedding.extendFunctor naturalChainEmbedding _).mapIso
    (coverChainsHomotopyIso H).symm

end Novikov
