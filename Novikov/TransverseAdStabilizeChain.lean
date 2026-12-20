module

public import Novikov.TransverseAdStabilize
public import Novikov.SignatureSlantAssembly

@[expose] public section

noncomputable section

open Set CategoryTheory CategoryTheory.Idempotents HomologicalComplex Opposite
  OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains OAI.Analysis Matrix
open scoped Simplicial Classical ContDiff

namespace Novikov

open RationalStableSemiSimplicialData PontryaginDef

variable {q k m : ℕ} {Y : Type} [TopologicalSpace Y]

theorem zeroSet_stabilize (τ : C(Simplex m, ThomSpace q k Y)) {r : ℕ} (F : ⦋r⦌ₛ ⟶ ⦋m⦌ₛ) :
    zeroSet ((ThomSpace.stabilize q k Y).comp τ) F = zeroSet τ F :=
  Set.ext fun x => by
    change ThomSpace.height (ThomSpace.stabilize q k Y (τ (simplexFace F x))) = 0 ↔
      ThomSpace.height (τ (simplexFace F x)) = 0
    rw [ThomSpace.height_stabilize]

def zeroStabForward (τ : C(Simplex m, ThomSpace q k Y)) {r : ℕ} (F : ⦋r⦌ₛ ⟶ ⦋m⦌ₛ) :
    C(zeroSet ((ThomSpace.stabilize q k Y).comp τ) F, zeroSet τ F) :=
  ⟨fun x => ⟨x.1, (zeroSet_stabilize τ F) ▸ x.2⟩, continuous_subtype_val.subtype_mk _⟩

def zeroStabBackward (τ : C(Simplex m, ThomSpace q k Y)) {r : ℕ} (F : ⦋r⦌ₛ ⟶ ⦋m⦌ₛ) :
    C(zeroSet τ F, zeroSet ((ThomSpace.stabilize q k Y).comp τ) F) :=
  ⟨fun x => ⟨x.1, (zeroSet_stabilize τ F).symm ▸ x.2⟩, continuous_subtype_val.subtype_mk _⟩

theorem zeroLabel_stabilize (τ : C(Simplex m, ThomSpace q k Y)) {r : ℕ} (F : ⦋r⦌ₛ ⟶ ⦋m⦌ₛ) :
    zeroLabel ((ThomSpace.stabilize q k Y).comp τ) F =
      (zeroLabel τ F).comp (zeroStabForward τ F) := by
  refine ContinuousMap.ext fun x => ?_
  have h : ThomSpace.height (τ (simplexFace F x.1)) = 0 := (zeroStabForward τ F x).2
  have : Nonempty Y := ThomSpace.nonempty_of_height_lt _ (h.le.trans_lt one_pos)
  exact ThomSpace.label_stabilize _

theorem fderiv_coordinateVector_stabilize (τ : C(Simplex m, ThomSpace q k Y)) {r : ℕ}
    (F : ⦋r⦌ₛ ⟶ ⦋m⦌ₛ) (c : Fin r → ℝ) :
    fderiv ℝ (coordinateVector ((ThomSpace.stabilize q k Y).comp τ) F) c =
      (stableVector q).comp (fderiv ℝ (coordinateVector τ F) c) := by
  have e : coordinateVector ((ThomSpace.stabilize q k Y).comp τ) F =
      fun z => stableVector q (coordinateVector τ F z) :=
    funext fun z => ThomSpace.vector_stabilize _
  rw [e]
  by_cases h : DifferentiableAt ℝ (coordinateVector τ F) c
  · exact ((stableVector q).hasFDerivAt.comp c h.hasFDerivAt).fderiv
  · have h' : ¬ DifferentiableAt ℝ (fun z => stableVector q (coordinateVector τ F z)) c := by
      intro hd
      refine h ?_
      have e' : coordinateVector τ F = fun z =>
          frameMap (stabilizationFrame q).1.transpose (stableVector q (coordinateVector τ F z)) :=
        funext fun z => (stableVector_adjoint _).symm
      rw [e']
      exact (frameMap (stabilizationFrame q).1.transpose).differentiableAt.comp c hd
    rw [fderiv_zero_of_not_differentiableAt h, fderiv_zero_of_not_differentiableAt h',
      ContinuousLinearMap.comp_zero]

theorem frameCoordinates_stabilize {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : Frame q k) (D : E →L[ℝ] EuclideanSpace ℝ (Fin q)) :
    frameCoordinates (planeInclusionFrame A).1 ((stableVector q).comp D) =
      frameCoordinates A.1 D := by
  refine ContinuousLinearMap.ext fun v => ?_
  change (EuclideanSpace.equiv (Fin k) ℝ)
      (frameMap (planeInclusionFrame A).1.transpose (stableVector q (D v))) =
    (EuclideanSpace.equiv (Fin k) ℝ) (frameMap A.1.transpose (D v))
  rw [planeInclusionFrame_val, transpose_mul, frameMap_mul]
  exact congrArg (fun w => (EuclideanSpace.equiv (Fin k) ℝ) (frameMap A.1.transpose w))
    (stableVector_adjoint (D v))

theorem ThomSpace.stabilize_zero_point (A : Frame q k) (y : Y)
    (h : ‖(0 : EuclideanSpace ℝ (Fin k))‖ ≤ 1) (h' : ‖(0 : EuclideanSpace ℝ (Fin k))‖ ≤ 1) :
    ThomSpace.stabilize q k Y (ThomSpace.mk (.inl (⟨(A.1, 0), A.2, h⟩, y))) =
      ThomSpace.mk (.inl (⟨((planeInclusionFrame A).1, 0), (planeInclusionFrame A).2, h'⟩, y)) := by
  refine congrArg (fun a => ThomSpace.mk (.inl (a, y))) (Subtype.ext ?_)
  exact Prod.ext (planeInclusionFrame_val A).symm rfl

namespace TransverseAdSimplex

def stabilize (X : TransverseAdSimplex q k Y m) : TransverseAdSimplex (q+1) k Y m where
  simplex := (ThomSpace.stabilize q k Y).comp X.simplex
  isTransverse := isTransverseSimplex_stabilize _ X.isTransverse
  ad := X.ad
  cycle F p := push ℤ (zeroStabBackward X.simplex F) p (X.cycle F p)
  cycle_eq_zero F p h := by rw [X.cycle_eq_zero F p h, map_zero]
  cycle_boundary F p := by
    rw [← push_boundary, X.cycle_boundary F p, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul, push_comp, push_comp]
    rfl
  cycle_oriented F x e t hx h := by
    rw [← map_zsmul]
    refine HasLocalClass.of_val (zeroSet_stabilize X.simplex F).symm _ (fun _ => rfl) _ _ _ _
      fun x' e' hx' hxx htarget hsymm happly => ?_
    have hcoords : (fun u => simplexCoordinates (e'.symm u).1) =
        (fun u => simplexCoordinates (e.symm u).1) := funext fun u => by rw [hsymm]
    have hsign : IsSignedParametrization X.simplex F x' e' t := by
      refine ⟨hx', ?_, fun A hA => ?_⟩
      · rw [hcoords, htarget]
        exact h.2.1
      · obtain ⟨y, hy⟩ := hA
        rw [hcoords, happly, hxx]
        have hz : ((ThomSpace.stabilize q k Y).comp X.simplex) (simplexFace F x.1) =
            ThomSpace.mk (.inl (⟨((planeInclusionFrame A).1, 0), (planeInclusionFrame A).2,
              by simp⟩, y)) := by
          rw [← hxx]
          exact (congrArg (ThomSpace.stabilize q k Y) hy).trans
            (ThomSpace.stabilize_zero_point A y (by simp) (by simp))
        have hp := h.2.2 (planeInclusionFrame A) ⟨y, hz⟩
        rw [fderiv_coordinateVector_stabilize, frameCoordinates_stabilize] at hp
        exact hp
    exact X.cycle_oriented F x' e' t (hxx ▸ hx) hsign
  vertex F p σ :=
    eqToHom (congrArg pathObj (DFunLike.congr_fun (zeroLabel_stabilize X.simplex F) _)) ≫
      X.vertex F p ((zeroStabForward X.simplex F).comp σ)
  vertex_boundary F p σ :=
    vertexBoundary_of_val (zeroSet_stabilize X.simplex F) (zeroStabForward X.simplex F)
      (fun _ => rfl) (zeroLabel_stabilize X.simplex F) (K := X.ad.val.chain.obj (Over.mk F))
      (X.vertex F)
      (fun p σ =>
        eqToHom (congrArg pathObj (DFunLike.congr_fun (zeroLabel_stabilize X.simplex F) _)) ≫
          X.vertex F p ((zeroStabForward X.simplex F).comp σ))
      (fun _ _ => rfl) (X.vertex_boundary F) p σ
  vertex_boundary_zero F σ :=
    vertexBoundaryZero_of_val (zeroStabForward X.simplex F)
      (K := X.ad.val.chain.obj (Over.mk F)) (X.vertex F 0) σ _ (X.vertex_boundary_zero F)
  vertex_natural F G p σ := by
    have h := X.vertex_natural F G p ((zeroStabForward X.simplex (G ≫ F)).comp σ)
    refine (congrArg (CategoryStruct.comp (eqToHom _)) h).trans ?_
    refine (eqToHom_trans_assoc _ _ _).trans ?_
    refine Eq.trans ?_ (congrArg (CategoryStruct.comp (eqToHom _)) (Category.assoc _ _ _)).symm
    exact (eqToHom_trans_assoc _ _ _).symm
  cover_model F :=
    IsCoverModel.of_val (zeroSet_stabilize X.simplex F) (zeroStabForward X.simplex F)
      (fun _ => rfl) (zeroLabel_stabilize X.simplex F) (K := X.ad.val.chain.obj (Over.mk F))
      (v := X.vertex F)
      (v' := fun p σ =>
        eqToHom (congrArg pathObj (DFunLike.congr_fun (zeroLabel_stabilize X.simplex F) _)) ≫
          X.vertex F p ((zeroStabForward X.simplex F).comp σ))
      (fun _ _ => rfl) (X.cover_model F)
  chain_negative F j hj := X.chain_negative F j hj
  ad_pairing {t} F :=
    (X.ad_pairing F).trans (congrArg
      (fun a => (AdditiveAdjoint.averageGradedPairing (pathMatrixAdjoint Y)
        (AdditiveAdjoint.karoubiComplexUniqueHalf (C := PathMatrix Y))
        (X.ad.val.chain.obj (Over.mk F)) ((t : ℤ) - k) a, 0))
      (cycleDiagonal_of_val (zeroSet_stabilize X.simplex F) (zeroStabForward X.simplex F)
        (zeroStabBackward X.simplex F) (fun _ => rfl) (fun _ => rfl)
        (zeroLabel_stabilize X.simplex F) (K := X.ad.val.chain.obj (Over.mk F))
        (v := X.vertex F)
        (v' := fun p σ =>
          eqToHom (congrArg pathObj (DFunLike.congr_fun (zeroLabel_stabilize X.simplex F) _)) ≫
            X.vertex F p ((zeroStabForward X.simplex F).comp σ))
        (fun _ _ => rfl) ((t : ℤ) - k) (X.cycle F)).symm)

theorem stabilize_cycle_heq (X : TransverseAdSimplex q k Y m) {r : ℕ} (F : ⦋r⦌ₛ ⟶ ⦋m⦌ₛ)
    (p : ℕ) : HEq (X.stabilize.cycle F p) (X.cycle F p) :=
  heq_push_of_val (zeroSet_stabilize X.simplex F).symm (zeroStabBackward X.simplex F)
    (fun _ => rfl) _

theorem stabilize_vertex_heq (X : TransverseAdSimplex q k Y m) {r : ℕ} (F : ⦋r⦌ₛ ⟶ ⦋m⦌ₛ)
    (p : ℕ) : HEq (X.stabilize.vertex F p) (X.vertex F p) :=
  hfunext_vertex (zeroSet_stabilize X.simplex F) (zeroStabForward X.simplex F) (fun _ => rfl)
    (zeroLabel_stabilize X.simplex F) (X := fun j => (X.ad.val.chain.obj (Over.mk F)).X j)
    (X.vertex F p) (X.stabilize.vertex F p) (fun _ => rfl)

theorem stabilize_restrict {r : ℕ} (G : ⦋r⦌ₛ ⟶ ⦋m⦌ₛ) (X : TransverseAdSimplex q k Y m) :
    (X.restrict G).stabilize = X.stabilize.restrict G := by
  refine ext rfl rfl (fun s F p => ?_) (fun s F p => ?_)
  · exact ((stabilize_cycle_heq (X.restrict G) F p).trans (restrict_cycle_heq G X F p)).trans
      ((restrict_cycle_heq G X.stabilize F p).trans (stabilize_cycle_heq X (F ≫ G) p)).symm
  · exact ((stabilize_vertex_heq (X.restrict G) F p).trans (restrict_vertex_heq G X F p)).trans
      ((restrict_vertex_heq G X.stabilize F p).trans (stabilize_vertex_heq X (F ≫ G) p)).symm

def stabilizeMap (q k : ℕ) (Y : Type) [TopologicalSpace Y] : level q k Y ⟶ level (q+1) k Y where
  app _ := TypeCat.ofHom fun X => X.stabilize
  naturality _ _ G := ConcreteCategory.hom_ext _ _ fun X => stabilize_restrict (lengthHom G.unop) X

end TransverseAdSimplex

def transverseAdStabilization (q k : ℕ) (Y : Type) [TopologicalSpace Y] :
    transverseAdChains q k Y ⟶ transverseAdChains (q+1) k Y :=
  shiftedSetChainMap (TransverseAdSimplex.stabilizeMap q k Y) (k:ℤ)

theorem transverseAdStabilization_stableMap (q k : ℕ) (Y : Type) [TopologicalSpace Y] :
    transverseAdStabilization q k Y ≫ transverseAdStableMap (q+1) k Y =
      transverseAdStableMap q k Y := by
  have h : semiSimplicialModuleChainMap
        (Functor.whiskerRight (TransverseAdSimplex.stabilizeMap q k Y) stableRationalFree.{1}) ≫
      semiSimplicialModuleChainMap
        (Functor.whiskerRight (transverseAdForget (q+1) k Y) stableRationalFree.{1}) =
      semiSimplicialModuleChainMap
        (Functor.whiskerRight (transverseAdForget q k Y) stableRationalFree.{1}) := by
    refine HomologicalComplex.Hom.ext (funext fun n => ?_)
    exact (stableRationalFree.{1}.map_comp _ _).symm
  unfold transverseAdStabilization transverseAdStableMap
    RationalStableSemiSimplicialData.shiftedSetStableMap shiftedSetChainMap
  rw [← Category.assoc, ← extendMap_comp, h]

theorem transverseAdStabilization_pointComparison (G : Type) [Group G] (q k : ℕ) :
    transverseAdStabilization q k PUnit ≫ transverseAdPointComparison G (q+1) k =
      transverseAdPointComparison G q k := by
  unfold transverseAdPointComparison
  rw [← Category.assoc, transverseAdStabilization_stableMap]

theorem transverseAdStabilization_totalComparison (G : Type) [Group G] (q k : ℕ) :
    transverseAdStabilization q k (classifyingSpace G) ≫ transverseAdTotalComparison G (q+1) k =
      transverseAdTotalComparison G q k := by
  exact (Category.assoc _ _ _).symm.trans (congrArg
    (fun f => f ≫ (classifyingBorelLabelling G).chainMap)
    (transverseAdStabilization_stableMap q k (classifyingSpace G)))

theorem transverseAdStabilization_simplexMap (q k : ℕ) (Y : Type) [TopologicalSpace Y] :
    transverseAdStabilization q k Y ≫
        shiftedSetChainMap (transverseAdSimplexMap (q+1) k Y) (k:ℤ) =
      shiftedSetChainMap (transverseAdSimplexMap q k Y) (k:ℤ) ≫
        shiftedSetChainMap (singularDeltaMap (ThomSpace.stabilize q k Y)) (k:ℤ) := by
  unfold transverseAdStabilization
  rw [← shiftedSetChainMap_comp, ← shiftedSetChainMap_comp]
  rfl

namespace ThomSpace

variable (q r : ℕ) (Y)

def relativeStabilize : OAI.Topology.SingularHomology.ChainMap
    (relativeComplex q r Y) (relativeComplex (q+1) r Y) :=
  Relative.inducedMap ℚ _ _ (ThomSpace.stabilize q (r+2) Y) (fun t ht => by
    change 0 < height (ThomSpace.stabilize q (r+2) Y t)
    rw [height_stabilize]
    exact ht)

theorem thomProjection_stabilize :
    shiftedSetChainMap (singularDeltaMap (ThomSpace.stabilize q (r+2) Y)) ((r+2 : ℕ):ℤ) ≫
        thomProjection (q:=q+1) (r:=r) =
      thomProjection ≫ oaiShiftedMap ((r+2 : ℕ):ℤ) (relativeStabilize Y q r) := by
  refine HomologicalComplex.hom_ext _ _ fun j => ?_
  by_cases hj : j + ((r+2 : ℕ):ℤ) < 0
  · have := shiftedSingular_subsingleton ((r+2 : ℕ):ℤ) (ThomSpace q (r+2) Y) j hj
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    rw [Subsingleton.elim x 0, map_zero, map_zero]
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (n:ℤ) - ((r+2 : ℕ):ℤ) = j :=
    ⟨(j+((r+2 : ℕ):ℤ)).toNat, by omega⟩
  refine ConcreteCategory.hom_ext _ _ fun x => ?_
  apply (oaiEquiv _ (relativeComplex (q+1) r Y) n j hn).injective
  rw [comp_f, comp_f]
  refine (thomProjection_apply n j hn _).trans ?_
  refine Eq.trans ?_ (oaiEquiv_map _ (relativeStabilize Y q r) n j hn _).symm
  refine (congrArg _ (singularShiftedEquiv_map _ _ n j hn x)).trans ?_
  refine Eq.trans ?_ (congrArg _ (thomProjection_apply n j hn x)).symm
  rfl

end ThomSpace

theorem homologyMap_thomChain_stabilize {r q : ℕ} (F : FiberClass r) (Y : Type)
    [TopologicalSpace Y] (j : ℤ) :
    homologyMap (ThomSpace.thomChain (q:=q) (Y:=Y) F) j ≫
        homologyMap (oaiShiftedMap ((r+2 : ℕ):ℤ) (ThomSpace.relativeStabilize Y q r)) j =
      homologyMap (shiftedSetChainMap (singularDeltaMap
          ((planeInclusion (q:=q) (k:=r+2)).prodMap (ContinuousMap.id Y))) 0) j ≫
        homologyMap (ThomSpace.thomChain (q:=q+1) (Y:=Y) F) j := by
  by_cases hj : 0 ≤ j
  swap
  · have := shiftedSingular_subsingleton 0 (OrientedPlane q (r+2) × Y) j (by omega)
    have hz : Limits.IsZero ((shiftedSingular 0 (OrientedPlane q (r+2) × Y)).homology j) := by
      refine (HomologicalComplex.exactAt_iff_isZero_homology _ _).mp
        (HomologicalComplex.ExactAt.of_isZero ?_)
      exact ModuleCat.isZero_of_subsingleton _
    exact hz.eq_of_src _ _
  obtain ⟨d, rfl⟩ := Int.eq_ofNat_of_zero_le hj
  refine ConcreteCategory.hom_ext _ _ fun x => ?_
  obtain ⟨w, rfl⟩ := (ModuleCat.epi_iff_surjective
    ((shiftedSingular 0 (OrientedPlane q (r+2) × Y)).homologyπ (d:ℤ))).mp inferInstance x
  have cyc {K L : ChainComplex (ModuleCat.{1} ℚ) ℤ} (f : K ⟶ L) (y : K.cycles (d:ℤ)) :
      L.iCycles (d:ℤ) (cyclesMap f (d:ℤ) y) = f.f (d:ℤ) (K.iCycles (d:ℤ) y) :=
    ConcreteCategory.congr_hom (cyclesMap_i f (d:ℤ)) y
  have nat {K L : ChainComplex (ModuleCat.{1} ℚ) ℤ} (f : K ⟶ L) (y : K.cycles (d:ℤ)) :
      homologyMap f (d:ℤ) (K.homologyπ (d:ℤ) y) = L.homologyπ (d:ℤ) (cyclesMap f (d:ℤ) y) :=
    ConcreteCategory.congr_hom (homologyπ_naturality f (d:ℤ)) y
  let c := singularShiftedEquiv 0 (OrientedPlane q (r+2) × Y) d (d:ℤ) (sub_zero _)
    ((shiftedSingular 0 (OrientedPlane q (r+2) × Y)).iCycles (d:ℤ) w)
  have hc : c ∈ (singularComplex ℚ (OrientedPlane q (r+2) × Y)).cycles d := by
    have dw : (shiftedSingular 0 (OrientedPlane q (r+2) × Y)).d (d:ℤ) ((d:ℤ)-1)
        ((shiftedSingular 0 (OrientedPlane q (r+2) × Y)).iCycles (d:ℤ) w) = 0 :=
      ConcreteCategory.congr_hom
        ((shiftedSingular 0 (OrientedPlane q (r+2) × Y)).iCycles_d (d:ℤ) ((d:ℤ)-1)) w
    cases d with
    | zero => exact Complex.mem_cycles_zero ..
    | succ n =>
      refine (Complex.mem_cycles_succ ..).mpr ?_
      have hm : (n:ℤ) - 0 = ((n+1 : ℕ):ℤ) - 1 := by push_cast; ring
      have e := singularShiftedEquiv_d 0 (OrientedPlane q (r+2) × Y) n ((n+1 : ℕ):ℤ)
        (((n+1 : ℕ):ℤ) - 1) (sub_zero _) hm
        ((shiftedSingular 0 (OrientedPlane q (r+2) × Y)).iCycles ((n+1 : ℕ):ℤ) w)
      rw [dw, map_zero] at e
      exact e.symm
  obtain ⟨z, hz, he⟩ := (singularComplex ℚ (ThomSpace q (r+2) Y)).exists_representative (r+2+d)
    (F.thomEquiv q Y d ((singularComplex ℚ _).cycleClass c hc))
  have hu (X : Type) [TopologicalSpace X] (N : ℕ) (hN : (N:ℤ) - ((r+2 : ℕ):ℤ) = (d:ℤ))
      (z : Chains ℚ X N) (hz : z ∈ (singularComplex ℚ X).cycles N) :
      ∃ u : (shiftedSingular ((r+2 : ℕ):ℤ) X).cycles (d:ℤ),
        singularShiftedEquiv ((r+2 : ℕ):ℤ) X N (d:ℤ) hN
          ((shiftedSingular ((r+2 : ℕ):ℤ) X).iCycles (d:ℤ) u) = z := by
    obtain ⟨n, rfl⟩ : ∃ n, N = n+1 := ⟨N-1, by omega⟩
    let K := shiftedSingular ((r+2 : ℕ):ℤ) X
    let y := (singularShiftedEquiv ((r+2 : ℕ):ℤ) X (n+1) (d:ℤ) hN).symm z
    have hn' : (n:ℤ) - ((r+2 : ℕ):ℤ) = (d:ℤ) - 1 := by push_cast at hN ⊢; omega
    have dy : K.d (d:ℤ) ((d:ℤ)-1) y = 0 := by
      apply (singularShiftedEquiv ((r+2 : ℕ):ℤ) X n ((d:ℤ)-1) hn').injective
      rw [map_zero]
      refine (singularShiftedEquiv_d ((r+2 : ℕ):ℤ) X n (d:ℤ) ((d:ℤ)-1) hN hn' y).trans ?_
      rw [LinearEquiv.apply_symm_apply]
      exact (Complex.mem_cycles_succ ..).mp hz
    refine ⟨K.cyclesMk y ((d:ℤ)-1) (by simp) dy, ?_⟩
    rw [show K.iCycles (d:ℤ) (K.cyclesMk y ((d:ℤ)-1) (by simp) dy) = y from
      K.i_cyclesMk y ((d:ℤ)-1) (by simp) dy]
    exact LinearEquiv.apply_symm_apply _ _
  obtain ⟨u, eu⟩ := hu (ThomSpace q (r+2) Y) (r+2+d) (by push_cast; omega) z hz
  have h₁ := homologyMap_thomChain_eq F Y d c hc z hz he.symm w rfl u eu
  let P : C(OrientedPlane q (r+2) × Y, OrientedPlane (q+1) (r+2) × Y) :=
    (planeInclusion (q:=q) (k:=r+2)).prodMap (ContinuousMap.id Y)
  let S := shiftedSetChainMap (singularDeltaMap P) 0
  let T := shiftedSetChainMap (singularDeltaMap (ThomSpace.stabilize q (r+2) Y)) ((r+2 : ℕ):ℤ)
  have hc' : Chains.push ℚ P d c ∈ (singularComplex ℚ (OrientedPlane (q+1) (r+2) × Y)).cycles d :=
    (inducedMap ℚ P).maps_cycles hc
  have hz' : Chains.push ℚ (ThomSpace.stabilize q (r+2) Y) (r+2+d) z ∈
      (singularComplex ℚ (ThomSpace (q+1) (r+2) Y)).cycles (r+2+d) :=
    (inducedMap ℚ (ThomSpace.stabilize q (r+2) Y)).maps_cycles hz
  have he' : F.thomEquiv (q+1) Y d ((singularComplex ℚ _).cycleClass _ hc') =
      (singularComplex ℚ _).cycleClass _ hz' := by
    have a : Homology.map ℚ P d ((singularComplex ℚ _).cycleClass c hc) =
        (singularComplex ℚ _).cycleClass _ hc' := (inducedMap ℚ P).homologyMap_cycleClass hc
    have b : Homology.map ℚ (ThomSpace.stabilize q (r+2) Y) (r+2+d)
          ((singularComplex ℚ _).cycleClass z hz) =
        (singularComplex ℚ _).cycleClass _ hz' :=
      (inducedMap ℚ (ThomSpace.stabilize q (r+2) Y)).homologyMap_cycleClass hz
    rw [← a, ← b, he]
    exact F.thomEquiv_stabilize Y d _
  have hw' : singularShiftedEquiv 0 (OrientedPlane (q+1) (r+2) × Y) d (d:ℤ) (sub_zero _)
      ((shiftedSingular 0 (OrientedPlane (q+1) (r+2) × Y)).iCycles (d:ℤ)
        (cyclesMap S (d:ℤ) w)) = Chains.push ℚ P d c := by
    rw [cyc]
    exact singularShiftedEquiv_map _ _ d _ _ _
  have hu' : singularShiftedEquiv ((r+2 : ℕ):ℤ) (ThomSpace (q+1) (r+2) Y) (r+2+d) (d:ℤ)
      (by push_cast; omega)
      ((shiftedSingular ((r+2 : ℕ):ℤ) (ThomSpace (q+1) (r+2) Y)).iCycles (d:ℤ)
        (cyclesMap T (d:ℤ) u)) = Chains.push ℚ (ThomSpace.stabilize q (r+2) Y) (r+2+d) z := by
    rw [cyc]
    exact (singularShiftedEquiv_map _ _ (r+2+d) _ _ _).trans (congrArg _ eu)
  have h₂ := homologyMap_thomChain_eq F Y d _ hc' _ hz' he' _ hw' _ hu'
  change homologyMap (oaiShiftedMap ((r+2 : ℕ):ℤ) (ThomSpace.relativeStabilize Y q r)) (d:ℤ)
      (homologyMap (ThomSpace.thomChain F) (d:ℤ) _) =
    homologyMap (ThomSpace.thomChain F) (d:ℤ) (homologyMap S (d:ℤ) _)
  rw [nat S, h₂, h₁]
  have h₃ := congrArg (fun f => homologyMap f (d:ℤ)) (ThomSpace.thomProjection_stabilize Y q r)
  simp only [homologyMap_comp] at h₃
  have h₄ := ConcreteCategory.congr_hom h₃
    ((shiftedSingular ((r+2 : ℕ):ℤ) (ThomSpace q (r+2) Y)).homologyπ (d:ℤ) u)
  exact h₄.symm.trans (congrArg _ (nat T u))

theorem thom_eq_stabilize {r q : ℕ} (F : FiberClass r) (Y : Type) [TopologicalSpace Y] (j : ℤ)
    (z : (transverseAdChains q (r+2) Y).homology j)
    (w : (shiftedSingular 0 (OrientedPlane q (r+2) × Y)).homology j)
    (h : homologyMap (ThomSpace.thomChain F) j w =
      homologyMap (shiftedSetChainMap (transverseAdSimplexMap q (r+2) Y) ((r+2 : ℕ):ℤ) ≫
        ThomSpace.thomProjection) j z) :
    homologyMap (ThomSpace.thomChain F) j
        (homologyMap (shiftedSetChainMap (singularDeltaMap
          ((planeInclusion (q:=q) (k:=r+2)).prodMap (ContinuousMap.id Y))) 0) j w) =
      homologyMap (shiftedSetChainMap (transverseAdSimplexMap (q+1) (r+2) Y) ((r+2 : ℕ):ℤ) ≫
        ThomSpace.thomProjection) j (homologyMap (transverseAdStabilization q (r+2) Y) j z) := by
  have e : transverseAdStabilization q (r+2) Y ≫
        shiftedSetChainMap (transverseAdSimplexMap (q+1) (r+2) Y) ((r+2 : ℕ):ℤ) ≫
          ThomSpace.thomProjection =
      (shiftedSetChainMap (transverseAdSimplexMap q (r+2) Y) ((r+2 : ℕ):ℤ) ≫
        ThomSpace.thomProjection) ≫
          oaiShiftedMap ((r+2 : ℕ):ℤ) (ThomSpace.relativeStabilize Y q r) := by
    rw [← Category.assoc, transverseAdStabilization_simplexMap, Category.assoc,
      ThomSpace.thomProjection_stabilize, ← Category.assoc]
  have h₁ := ConcreteCategory.congr_hom (homologyMap_thomChain_stabilize (q:=q) F Y j) w
  have h₂ := ConcreteCategory.congr_hom
    ((homologyMap_comp (transverseAdStabilization q (r+2) Y)
      (shiftedSetChainMap (transverseAdSimplexMap (q+1) (r+2) Y) ((r+2 : ℕ):ℤ) ≫
        ThomSpace.thomProjection) j).symm.trans
      ((congrArg (fun f => homologyMap f j) e).trans
        (homologyMap_comp (shiftedSetChainMap (transverseAdSimplexMap q (r+2) Y) ((r+2 : ℕ):ℤ) ≫
          ThomSpace.thomProjection)
          (oaiShiftedMap ((r+2 : ℕ):ℤ) (ThomSpace.relativeStabilize Y q r)) j))) z
  exact h₁.symm.trans ((congrArg (fun t => ConcreteCategory.hom
    (homologyMap (oaiShiftedMap ((r+2 : ℕ):ℤ) (ThomSpace.relativeStabilize Y q r)) j) t) h).trans
      h₂.symm)

theorem planeHirzebruchClass_inclusion {q k d : ℕ} (hq : q = k+d) (hq' : q+1 = k+(d+1)) (i : ℕ) :
    rationalCohomologyMap (TopCat.ofHom planeInclusion :
        TopCat.of (OrientedPlane q k) ⟶ TopCat.of (OrientedPlane (q+1) k)) (4*i)
      (planeHirzebruchClass hq' i) = planeHirzebruchClass hq i := by
  refine (hirzebruchClassFromPontryagin_pullback _ i i _).trans ?_
  exact congrArg (hirzebruchClassFromPontryagin _ i i)
    (funext fun j => planeTangentClass_inclusion hq
      (exists_linearNormalizedPontryagin j.val).choose_spec.1 hq')

end Novikov
