module

public import Novikov.PointSignature
public import Novikov.StableSymmetricSignature
public import Novikov.AssemblyConeNatural
public import Novikov.Assembly
public import Novikov.LZeroMatrix
public import Novikov.RationalWittLComparison
public import Novikov.SymmetricSignatureAssembly
public import Novikov.ContractibleHomology
public import Novikov.OrbitSpectrumAugmentation
public import Novikov.TransverseAdBorel

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits HomologicalComplex Matrix Opposite
open scoped Simplicial TensorProduct Classical ComplexOrder

namespace Novikov

open AdditiveAdjoint RationalStableSemiSimplicialData Banach

theorem complex_rank_idempotent_eq_trace {ι : Type} [Fintype ι] [DecidableEq ι] (p : Matrix ι ι ℂ)
    (hp : p * p = p) : ((p.rank : ℕ) : ℂ) = p.trace := by
  have h : LinearMap.IsProj (LinearMap.range p.mulVecLin) p.mulVecLin :=
    ⟨fun x => LinearMap.mem_range_self _ x, fun x ⟨y, hy⟩ => by
      rw [← hy, ← LinearMap.comp_apply, ← Matrix.mulVecLin_mul, hp]⟩
  have ht := h.trace
  rw [← Matrix.toLin'_apply', Matrix.trace_toLin'_eq] at ht
  exact ht.symm

theorem odd_complexFormSignature_of_trace_one {ι : Type} [Fintype ι] [DecidableEq ι]
    (a : HermitianFormData ℂ ι) (ha : a.projection.trace = 1) : Odd (complexFormSignature a) := by
  have hA : a.gram.IsHermitian := a.gram_selfAdjoint
  have hsig : complexFormSignature a =
      (Fintype.card {i // 0 < hA.eigenvalues i} : ℤ) - (Fintype.card {i // hA.eigenvalues i < 0} : ℤ) :=
    (complexFormSignature_isometry (complexFormDiagonalIsometry a)).trans
      (complexFormSignature_diagonal _)
  have hr₁ : a.gram.rank = a.projection.rank := by
    refine le_antisymm ?_ ?_
    · conv_lhs => rw [← a.gram_corner]
      exact Matrix.rank_mul_le_right _ _
    · conv_lhs => rw [← a.inverse_gram]
      exact Matrix.rank_mul_le_right _ _
  have hr₂ : a.projection.rank = 1 := by
    have h := complex_rank_idempotent_eq_trace a.projection a.projection_sq
    rw [ha] at h
    exact_mod_cast h
  have hc : Fintype.card {i // hA.eigenvalues i ≠ 0} =
      Fintype.card {i // 0 < hA.eigenvalues i} + Fintype.card {i // hA.eigenvalues i < 0} := by
    rw [Fintype.card_subtype, Fintype.card_subtype, Fintype.card_subtype,
      ← Finset.card_union_of_disjoint
        (Finset.disjoint_filter.mpr fun i _ h h' => lt_asymm h h')]
    congr 1
    ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ne_iff_lt_or_gt.trans or_comm
  have h1 : Fintype.card {i // 0 < hA.eigenvalues i} +
      Fintype.card {i // hA.eigenvalues i < 0} = 1 := by
    rw [← hc, ← hA.rank_eq_card_non_zero_eigs, hr₁, hr₂]
  rw [hsig]
  refine Int.odd_iff.mpr ?_
  omega

theorem trace_moduleKaroubiIdempotent_matrix (P : Karoubi (Mat_ (SingleObj ℚ))) :
    (Module.finrank ℚ (matrixProjectiveModule ℚ P) : ℚ) = ∑ i : P.X.ι, (show ℚ from P.p i i) := by
  let E : (P.X.ι → ℚ) →ₗ[ℚ] (P.X.ι → ℚ) :=
    Matrix.toLinearMapRight' (matrixLeftModuleMatrix ℚ P.p)
  have hE : E ∘ₗ E = E := by
    have h := congrArg ModuleCat.Hom.hom
      (moduleKaroubiIdempotent_sq (matrixLeftModuleFunctor ℚ) P)
    exact h
  have h : LinearMap.IsProj (LinearMap.range E) E :=
    ⟨fun x => LinearMap.mem_range_self _ x, fun x ⟨y, hy⟩ => by
      rw [← hy, ← LinearMap.comp_apply, hE]⟩
  have ht := h.trace
  have hm : E = Matrix.toLin' (matrixLeftModuleMatrix ℚ P.p)ᵀ := by
    apply LinearMap.ext
    intro x
    rw [Matrix.toLin'_apply, Matrix.mulVec_transpose]
    rfl
  rw [show LinearMap.trace ℚ _ E = (matrixLeftModuleMatrix ℚ P.p).trace by
    rw [hm, Matrix.trace_toLin'_eq, Matrix.trace_transpose]] at ht
  exact ht.symm

theorem exists_witt_augmentedPointSignature (G : Type) [Group G] (b : classifyingSpace G) :
    ∃ x : Witt ℂ, wittToSymmetricL x =
        projectiveRingLMap (groupRingAugmentation (G:=G)).toRingHom groupRingAugmentation_star
          ((0:ℕ):ℤ) (complexSymmetricSignature pointClosedOrientedManifold
            (TopCat.ofHom (ContinuousMap.const pointClosedOrientedManifold.space b))) ∧
      Odd (complexWittSignature x) := by
  let f : pointClosedOrientedManifold.space ⟶ classifyingSpace G :=
    TopCat.ofHom (ContinuousMap.const pointClosedOrientedManifold.space b)
  let P := (matrixCoverModel_exists pointClosedOrientedManifold f).some
  let ε : MonoidAlgebra ℚ G →+* ℚ := (rationalGroupRingAugmentation (G:=G)).toRingHom
  have hε : ∀ a, ε (star a) = star (ε a) := rationalAugmentationFunctor_adjoint
  let c : ℚ →+* ℂ := Rat.castHom ℂ
  have hc : ∀ a : ℚ, c (star a) = star (c a) := fun a => by simp [c]
  let d := (singleObjAdjointData ℚ).matrixAdjointData
  let q : d.SymmetricPoincareComplex 0 :=
    mapSymmetricPoincareComplex (ringFunctor ε) (singleObjAdjointData (MonoidAlgebra ℚ G))
      (singleObjAdjointData ℚ) (fun g => hε g) (actualCoverSymmetricPoincare P)
  have hq : projectiveRingLMap ε hε 0
      (actualSymmetricSignature pointClosedOrientedManifold f) = d.symmetricLClass q :=
    projectiveSymmetricLMap_class (ringFunctor ε) (singleObjAdjointData (MonoidAlgebra ℚ G))
      (singleObjAdjointData ℚ) (fun g => hε g) (actualCoverSymmetricPoincare P)
  have hext (j : ℤ) (hj : j < 0 ∨ 0 < j) : IsZero (q.chain.X j) :=
    (completedProjectiveFunctor (ringFunctor ε)).map_isZero
      (matrixCoverModelExtended_bounded P j hj)
  obtain ⟨P', bP, hbP, hequiv⟩ := d.nonpositivePoincare_equivalent_form q
    (fun j hj => hext j (Or.inr hj))
  have hfin : Module.finrank ℚ (matrixProjectiveModule ℚ P') = 1 := by
    obtain ⟨E, _⟩ := id hequiv
    have h₁ : E.hom.f 0 ≫ E.inv.f 0 = 𝟙 _ := by
      have h := E.homotopyHomInvId.comm 0
      rw [dNext_eq _ (show (ComplexShape.down ℤ).Rel 0 (-1) by decide),
        prevD_eq _ (show (ComplexShape.down ℤ).Rel 1 0 by decide),
        (hext (-1) (Or.inl (by omega))).eq_of_tgt (q.chain.d 0 (-1)) 0,
        (hext 1 (Or.inr (by omega))).eq_of_tgt (E.homotopyHomInvId.hom 0 1) 0,
        zero_comp, zero_comp, zero_add, zero_add] at h
      exact h
    have h₂ : E.inv.f 0 ≫ E.hom.f 0 = 𝟙 _ := by
      have h := E.homotopyInvHomId.comm 0
      rw [dNext_eq _ (show (ComplexShape.down ℤ).Rel 0 (-1) by decide),
        prevD_eq _ (show (ComplexShape.down ℤ).Rel 1 0 by decide)] at h
      have z₁ : (d.degreeZeroPoincareComplex P' bP hbP).chain.d 0 (-1) = 0 := rfl
      have z₂ : (d.degreeZeroPoincareComplex P' bP hbP).chain.d 1 0 = 0 := rfl
      rw [z₁, z₂, zero_comp, comp_zero, zero_add, zero_add] at h
      exact h
    let e₀ : q.chain.X 0 ≅ (d.degreeZeroPoincareComplex P' bP hbP).chain.X 0 :=
      ⟨E.hom.f 0, E.inv.f 0, h₁, h₂⟩
    let e₁ : (d.degreeZeroPoincareComplex P' bP hbP).chain.X 0 ≅ P' := Iso.refl P'
    let e₂ : (matrixCoverModelExtended P).X 0 ≅ P.K.X 0 :=
      P.K.extendXIso naturalChainEmbedding (show naturalChainEmbedding.f 0 = 0 from rfl)
    let A := augmentProjectiveMatrix G
    let e : A.obj (P.K.X 0) ≅ P' := (A.mapIso e₂).symm ≪≫ e₀ ≪≫ e₁
    let K := augmentedCoverMatrixChain P
    let em : K.X 0 ≅ (matrixProjectiveModuleFunctor ℚ).obj P' :=
      (matrixProjectiveModuleFunctor ℚ).mapIso e
    have hK₁ : IsZero (K.X 1) :=
      (augmentProjectiveMatrix G ⋙ matrixProjectiveModuleFunctor ℚ).map_isZero
        (P.bounded 1 (show 0 < 1 by omega))
    have hd : K.d 1 0 = 0 := hK₁.eq_of_src _ _
    have i₁ : IsIso (K.homologyπ 0) :=
      K.isIso_homologyπ 1 0 (ChainComplex.prev ℕ 0) hd
    have i₂ : IsIso (K.iCycles 0) :=
      K.isIso_iCycles 0 0 ChainComplex.next_nat_zero (K.shape 0 0 (by simp))
    let e₃ : K.X 0 ≅ K.homology 0 := (asIso (K.iCycles 0)).symm ≪≫ asIso (K.homologyπ 0)
    let e₄ : K.homology 0 ≅ rationalHomology pointSpace 0 :=
      (coverMatrixAugmentEquiv P).toHomologyIso 0 ≪≫
        (HomologicalComplex.homologyMapIso (simpChainFreeComplexIso
          (TopCat.toSSet.obj pointClosedOrientedManifold.space)).symm 0)
    exact ((em.symm ≪≫ e₃ ≪≫ e₄).toLinearEquiv.finrank_eq).trans
      ((contractibleHomologyZeroEquiv pointSpace).finrank_eq.trans (Module.finrank_self ℚ))
  let ι := Fin (Fintype.card P'.X.ι)
  let e : ι ≃ P'.X.ι := (Fintype.equivFin P'.X.ι).symm
  let a : HermitianFormData ℚ ι := matrixHermitianForm P' e bP hbP
  have ha : a.projection.trace = 1 := by
    have h₁ : a.projection.trace = ∑ i : ι, (show ℚ from P'.p (e i) (e i)) := rfl
    rw [h₁, Equiv.sum_comp e (fun k => (show ℚ from P'.p k k)),
      ← trace_moduleKaroubiIdempotent_matrix P', hfin, Nat.cast_one]
  have hclass : d.symmetricLClass q = wittToSymmetricL (Witt.of ⟨_, a⟩) := by
    rw [wittToSymmetricL_of, hermitianLClass]
    exact (d.symmetricLClass_equivalent _ _ hequiv).trans
      (d.symmetricLClass_equivalent _ _ (matrixHermitianForm_equivalent P' e bP hbP))
  let x : Witt ℂ := Witt.map (ringHomAsStar c hc) (Witt.of ⟨_, a⟩)
  refine ⟨x, ?_, ?_⟩
  · have hn := DFunLike.congr_fun (wittToSymmetricL_natural c hc) (Witt.of ⟨_, a⟩)
    have congr : ∀ (g g' : MonoidAlgebra ℚ G →+* ℂ) (_ : g = g') (hg : ∀ y, g (star y) = star (g y))
        (hg' : ∀ y, g' (star y) = star (g' y)) (n : ℤ),
        projectiveRingLMap g hg n = projectiveRingLMap g' hg' n := by
      rintro g g' rfl hg hg' n
      rfl
    let κ := rationalGroupRingComplexification G
    let α : MonoidAlgebra ℂ G →+* ℂ := (groupRingAugmentation (G:=G)).toRingHom
    have hακ : ∀ y, (α.comp κ) (star y) = star ((α.comp κ) y) := fun y => by
      change α (κ (star y)) = star (α (κ y))
      exact (congrArg α (rationalGroupRingComplexification_star y)).trans
        (groupRingAugmentation_star _)
    have hcε : ∀ y, (c.comp ε) (star y) = star ((c.comp ε) y) := fun y => by
      change c (ε (star y)) = star (c (ε y))
      rw [hε, hc]
    have h₁ := DFunLike.congr_fun (projectiveRingLMap_comp κ α
      rationalGroupRingComplexification_star groupRingAugmentation_star 0)
      (actualSymmetricSignature pointClosedOrientedManifold f)
    have h₂ := DFunLike.congr_fun (projectiveRingLMap_comp ε c hε hc 0)
      (actualSymmetricSignature pointClosedOrientedManifold f)
    refine (hn.symm.trans ?_)
    change projectiveRingLMap c hc 0 (wittToSymmetricL (Witt.of ⟨_, a⟩)) =
      projectiveRingLMap α groupRingAugmentation_star 0 (projectiveRingLMap κ
        rationalGroupRingComplexification_star 0
          (actualSymmetricSignature pointClosedOrientedManifold f))
    rw [← hclass, ← hq]
    refine (h₂.symm.trans ?_).trans h₁
    exact DFunLike.congr_fun (congr (c.comp ε) (α.comp κ)
      rationalComplexGroupRingAugmentation_comp.symm hcε hακ 0) _
  · change Odd (complexWittSignature (Witt.map (ringHomAsStar c hc) (Witt.of ⟨_, a⟩)))
    rw [Witt.map_of, complexWittSignature_of]
    apply odd_complexFormSignature_of_trace_one
    change (a.projection.map c).trace = 1
    rw [← AddMonoidHom.map_trace c, ha, map_one]

theorem complexSymmetricSignatureStableClass_eq_hurewicz {G : Type} [Group G] {n : ℕ}
    (M : ClosedOrientedManifold n) (f : M.space ⟶ classifyingSpace G) :
    complexSymmetricSignatureStableClass M f =
      stableRingRationalHurewicz (complexRingUniqueHalf (MonoidAlgebra ℂ G))
        (complexRingProjectiveImaginary (MonoidAlgebra ℂ G)) n
        ((1:ℚ) ⊗ₜ[ℤ] complexSymmetricSignature M f) := by
  have key : ∀ (m k : ℤ) (h : -k = m)
      (A : (singleObjAdjointData (MonoidAlgebra ℂ G)).matrixAdjointData.ProjectiveAd k ⦋0⦌ₛ)
      (s : RingProjectiveL (MonoidAlgebra ℂ G) m),
      cast (congrArg (RingProjectiveL (MonoidAlgebra ℂ G)) h)
        (projectiveAdVertexClass (singleObjAdjointData (MonoidAlgebra ℂ G)).matrixAdjointData k A) = s →
      cast (congrArg (fun j => ((canonicalProjectiveStableChains
          (singleObjAdjointData (MonoidAlgebra ℂ G))).homology j : Type 1)) h)
        ((canonicalProjectiveStableData
          (singleObjAdjointData (MonoidAlgebra ℂ G))).stableVertexHurewicz k A) =
        stableRingRationalHurewiczAt (complexRingUniqueHalf (MonoidAlgebra ℂ G))
          (complexRingProjectiveImaginary (MonoidAlgebra ℂ G)) m k h ((1:ℚ) ⊗ₜ[ℤ] s) := by
    intro m k h A s hs
    subst m
    subst s
    change (canonicalProjectiveStableData
        (singleObjAdjointData (MonoidAlgebra ℂ G))).stableVertexHurewicz k A =
      canonicalStableRationalHurewicz (singleObjAdjointData (MonoidAlgebra ℂ G))
        (complexRingUniqueHalf (MonoidAlgebra ℂ G))
        (complexRingProjectiveImaginary (MonoidAlgebra ℂ G)) k
        ((1:ℚ) ⊗ₜ[ℤ] projectiveAdVertexClass
          (singleObjAdjointData (MonoidAlgebra ℂ G)).matrixAdjointData k A)
    rw [canonicalStableRationalHurewicz_tmul_vertex, one_smul]
  exact key n (-(n:ℤ)) (neg_neg _) (complexSymmetricSignatureAd M f) (complexSymmetricSignature M f)
    (complexSymmetricSignatureAd_class M f)

theorem exists_complexSymmetricSignature_point (G : Type) [Group G] (l : ℕ) (b : classifyingSpace G) :
    ∃ s : RingProjectiveL (MonoidAlgebra ℂ G) ((4*l : ℕ):ℤ),
      (1:ℚ) ⊗ₜ[ℤ] s ≠ (0 : ℚ ⊗[ℤ] RingProjectiveL (MonoidAlgebra ℂ G) ((4*l : ℕ):ℤ)) ∧
      ∀ (N : ClosedOrientedManifold.{0} (4*l)), ordinarySignature N = 1 →
        complexSymmetricSignature N (TopCat.ofHom (ContinuousMap.const N.space b)) = s := by
  let W (n : ℤ) := RingProjectiveL (MonoidAlgebra ℂ G) n
  let sp : W ((0:ℕ):ℤ) := complexSymmetricSignature pointClosedOrientedManifold
    (TopCat.ofHom (ContinuousMap.const pointClosedOrientedManifold.space b))
  let T : W ((0:ℕ):ℤ) ≃ₗ[ℤ] W ((4*l : ℕ):ℤ) :=
    (linearPeriodicityIterate W (fun n => (complexRingLPeriodicity (MonoidAlgebra ℂ G) n).toIntLinearEquiv)
      ((0:ℕ):ℤ) (2*(l:ℤ))).trans (linearPeriodicityTransport W
        (show ((0:ℕ):ℤ)+2*(2*(l:ℤ))=((4*l : ℕ):ℤ) by push_cast; ring))
  have hT : ∀ (N : ClosedOrientedManifold.{0} (4*l)), ordinarySignature N = 1 →
      complexSymmetricSignature N (TopCat.ofHom (ContinuousMap.const N.space b)) = T sp := by
    intro N hN
    have e := complexSymmetricSignature_eq_ordinarySignature_smul_point (G:=G) N b
    rw [hN, one_zsmul] at e
    exact e
  refine ⟨T sp, ?_, hT⟩
  obtain ⟨x, hx, hodd⟩ := exists_witt_augmentedPointSignature G b
  let α : W ((0:ℕ):ℤ) →+ RingProjectiveL ℂ 0 :=
    projectiveRingLMap (groupRingAugmentation (G:=G)).toRingHom groupRingAugmentation_star 0
  let f₀ : W ((0:ℕ):ℤ) →+ ℤ :=
    complexWittSignature.comp ((wittSymmetricLEquiv ℂ).symm.toAddMonoidHom.comp α)
  have hf₀ : f₀ sp ≠ 0 := by
    have h : f₀ sp = complexWittSignature x := by
      change complexWittSignature ((wittSymmetricLEquiv ℂ).symm (α sp)) = _
      have h : α sp = wittSymmetricLEquiv ℂ x := hx.symm
      rw [h, AddEquiv.symm_apply_apply]
    rw [h]
    intro h0
    rw [h0] at hodd
    exact Int.not_odd_zero hodd
  let F : W ((4*l : ℕ):ℤ) →ₗ[ℤ] ℤ := f₀.toIntLinearMap ∘ₗ T.symm.toLinearMap
  let Φ : ℚ ⊗[ℤ] W ((4*l : ℕ):ℤ) →ₗ[ℤ] ℚ :=
    TensorProduct.lift ((LinearMap.mul ℤ ℚ).compl₂ ((Int.castAddHom ℚ).toIntLinearMap ∘ₗ F))
  intro h0
  have h := congrArg Φ h0
  rw [map_zero] at h
  change (1:ℚ) * ((f₀ (T.symm (T sp)) : ℤ) : ℚ) = 0 at h
  rw [one_mul, LinearEquiv.symm_apply_apply] at h
  exact hf₀ (by exact_mod_cast h)

theorem exists_stableClass_point (G : Type) [Group G] (l : ℕ) (b : classifyingSpace G) :
    ∃ σ : (canonicalProjectiveStableChains (singleObjAdjointData (MonoidAlgebra ℂ G))).homology
        ((4*l : ℕ):ℤ), σ ≠ 0 ∧
      ∀ (N : ClosedOrientedManifold.{0} (4*l)), ordinarySignature N = 1 →
        complexSymmetricSignatureStableClass N
          (TopCat.ofHom (ContinuousMap.const N.space b)) = σ := by
  obtain ⟨s, hs, hN⟩ := exists_complexSymmetricSignature_point G l b
  let H := stableRingRationalHurewicz (complexRingUniqueHalf (MonoidAlgebra ℂ G))
    (complexRingProjectiveImaginary (MonoidAlgebra ℂ G)) ((4*l : ℕ):ℤ)
  refine ⟨H ((1:ℚ) ⊗ₜ[ℤ] s), fun h => ?_, fun N h => ?_⟩
  · exact hs ((stableRingRationalHurewicz_bijective (MonoidAlgebra ℂ G) _).1
      (h.trans (map_zero H).symm))
  · exact (complexSymmetricSignatureStableClass_eq_hurewicz N _).trans
      (congrArg (fun t => H ((1:ℚ) ⊗ₜ[ℤ] t)) (hN N h))

def pointOrbitTerminal (G : Type) [Group G] : G →[G] G ⧸ (⊤ : Subgroup G) where
  toFun _ := ((1:G) : G ⧸ (⊤ : Subgroup G))
  map_smul' _ _ := by
    have : Subsingleton (G ⧸ (⊤ : Subgroup G)) := QuotientGroup.subsingleton_quotient_top
    exact Subsingleton.elim _ _

def pointGroupRingComparison (G : Type) [Group G] :
    algebraicTransportProjectiveChains G G ⟶
      canonicalProjectiveStableChains (singleObjAdjointData (MonoidAlgebra ℂ G)) :=
  algebraicTransportProjectiveChainMap strictProjectiveAdTransport (pointOrbitTerminal G) ≫
    (terminalAlgebraicTransportSpectrumIso strictProjectiveAdTransport G).hom

theorem pointGroupRingComparison_injective (G : Type) [Group G]
    (h : ∀ K : (Orbit.TrivialOrbits G).FullSubcategory,
      QuasiIso (algebraicTransportRegularAugmentation (G:=G) (S:=G ⧸ K.obj.subgroup)
        strictProjectiveAdTransport)) (n : ℤ) :
    Function.Injective (homologyMap (pointGroupRingComparison G) n) := by
  let K₀ : (Orbit.TrivialOrbits G).FullSubcategory := ⟨⟨⊥⟩, rfl⟩
  let m : G →[G] G ⧸ (⊥ : Subgroup G) :=
    { toFun := fun g => (g : G ⧸ (⊥ : Subgroup G))
      map_smul' := fun _ _ => rfl }
  let m' : G ⧸ (⊥ : Subgroup G) →[G] G :=
    { toFun := fun x => QuotientGroup.quotientBot x
      map_smul' := fun g x => by
        induction x using QuotientGroup.induction_on
        rfl }
  have hm : m'.comp m = MulActionHom.id G := MulActionHom.ext fun _ => rfl
  let M := algebraicTransportProjectiveChainMap strictProjectiveAdTransport m
  let M' := algebraicTransportProjectiveChainMap strictProjectiveAdTransport m'
  have hMM : M ≫ M' = 𝟙 _ :=
    (algebraicTransportProjectiveChainMap_comp strictProjectiveAdTransport m m').symm.trans
      (hm ▸ algebraicTransportProjectiveChainMap_id strictProjectiveAdTransport)
  have hM : Function.Injective (homologyMap M n) := by
    have e : homologyMap M n ≫ homologyMap M' n = 𝟙 _ := by
      rw [← homologyMap_comp, hMM, homologyMap_id]
    intro x y hxy
    have hx := ConcreteCategory.congr_hom e x
    have hy := ConcreteCategory.congr_hom e y
    exact hx.symm.trans ((congrArg (homologyMap M' n) hxy).trans hy)
  have hA : Function.Injective (homologyMap (algebraicTransportRegularAugmentation
      (G:=G) (S:=G) strictProjectiveAdTransport) n) := by
    have e := algebraicTransportRegularAugmentation_natural strictProjectiveAdTransport m
    have h₁ := (quasiIsoAt_iff_isIso_homologyMap _ _).mp ((h K₀).quasiIsoAt n)
    have h₂ := (ConcreteCategory.bijective_of_isIso (homologyMap (algebraicTransportRegularAugmentation
      (G:=G) (S:=G ⧸ K₀.obj.subgroup) strictProjectiveAdTransport) n)).1
    intro x y hxy
    refine hM (h₂ ?_)
    have e' := congrArg (fun t => homologyMap t n) e
    rw [homologyMap_comp] at e'
    exact (ConcreteCategory.congr_hom e' x).trans
      (hxy.trans (ConcreteCategory.congr_hom e' y).symm)
  have hφ : Function.Injective (homologyMap
      (algebraicTransportProjectiveChainMap strictProjectiveAdTransport (pointOrbitTerminal G)) n) := by
    have e := algebraicTransportRegularAugmentation_natural strictProjectiveAdTransport
      (pointOrbitTerminal G)
    have e' := congrArg (fun t => homologyMap t n) e
    rw [homologyMap_comp] at e'
    intro x y hxy
    refine hA ?_
    exact (ConcreteCategory.congr_hom e' x).symm.trans
      ((congrArg _ hxy).trans (ConcreteCategory.congr_hom e' y))
  intro x y hxy
  have i : IsIso (homologyMap
      (terminalAlgebraicTransportSpectrumIso strictProjectiveAdTransport G).hom n) :=
    inferInstanceAs (IsIso ((HomologicalComplex.homologyFunctor _ _ n).map
      (terminalAlgebraicTransportSpectrumIso strictProjectiveAdTransport G).hom))
  have e := homologyMap_comp
    (algebraicTransportProjectiveChainMap strictProjectiveAdTransport (pointOrbitTerminal G))
    (terminalAlgebraicTransportSpectrumIso strictProjectiveAdTransport G).hom n
  refine hφ ((ConcreteCategory.bijective_of_isIso (homologyMap
    (terminalAlgebraicTransportSpectrumIso strictProjectiveAdTransport G).hom n)).1 ?_)
  exact (ConcreteCategory.congr_hom e x).symm.trans (hxy.trans (ConcreteCategory.congr_hom e y))

def pointClassifyingPoint (G : Type) [Group G] : C(PUnit, classifyingSpace G) :=
  ContinuousMap.const PUnit ((realizationModelIso (groupNerve G)).inv.hom (borelBasePoint G))

theorem transverseAdPointComparison_groupRing (G : Type) [Group G] (q k : ℕ) :
    transverseAdPointComparison G q k ≫ pointGroupRingComparison G =
      shiftedSetChainMap (TransverseAdSimplex.levelMap q k (pointClassifyingPoint G)) (k:ℤ) ≫
        transverseAdTotalComparison G q k ≫
          (terminalAlgebraicTransportSpectrumIso strictProjectiveAdTransport G).hom := by
  have e := borelChainMap_natural G (pointBorelLabelling G) (classifyingBorelLabelling G)
    (pointOrbitTerminal G) (pointClassifyingPoint G)
    (ContinuousMap.ext fun _ =>
      ConcreteCategory.congr_hom (realizationModelIso (groupNerve G)).inv_hom_id (borelBasePoint G))
    (fun _ => by
      have : Subsingleton (G ⧸ (⊤ : Subgroup G)) := QuotientGroup.subsingleton_quotient_top
      exact Subsingleton.elim _ _)
  have n := transverseAdStableMap_natural (q:=q) (k:=k) (g:=pointClassifyingPoint G)
  have h₁ : transverseAdPointComparison G q k ≫
        algebraicTransportProjectiveChainMap strictProjectiveAdTransport (pointOrbitTerminal G) =
      shiftedSetChainMap (TransverseAdSimplex.levelMap q k (pointClassifyingPoint G)) (k:ℤ) ≫
        transverseAdTotalComparison G q k :=
    (Category.assoc _ _ _).trans ((congrArg (transverseAdStableMap q k PUnit ≫ ·) e).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (classifyingBorelLabelling G).chainMap)
        n.symm).trans (Category.assoc _ _ _))))
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ (terminalAlgebraicTransportSpectrumIso strictProjectiveAdTransport G).hom)
      h₁).trans (Category.assoc _ _ _))

theorem exists_transversePointClass (G : Type) [Group G] (q k : ℕ)
    (h : ∀ K : (Orbit.TrivialOrbits G).FullSubcategory,
      QuasiIso (algebraicTransportRegularAugmentation (G:=G) (S:=G ⧸ K.obj.subgroup)
        strictProjectiveAdTransport)) (d : ℤ) {ι : Type} [Nonempty ι]
    (x : ι → (transverseAdChains q k PUnit).homology d)
    (σ : (canonicalProjectiveStableChains (singleObjAdjointData (MonoidAlgebra ℂ G))).homology d)
    (hσ : σ ≠ 0)
    (hx : ∀ I, homologyMap (shiftedSetChainMap
        (TransverseAdSimplex.levelMap q k (pointClassifyingPoint G)) (k:ℤ) ≫
      transverseAdTotalComparison G q k ≫
        (terminalAlgebraicTransportSpectrumIso strictProjectiveAdTransport G).hom) d (x I) = σ) :
    ∃ e : (algebraicTransportProjectiveChains G G).homology d, e ≠ 0 ∧
      ∀ I, homologyMap (transverseAdPointComparison G q k) d (x I) = (1:ℚ) • e := by
  let I₀ : ι := Classical.arbitrary ι
  have hx' (I : ι) : homologyMap (pointGroupRingComparison G) d
      (homologyMap (transverseAdPointComparison G q k) d (x I)) = σ := by
    have e := congrArg (fun t => homologyMap t d) (transverseAdPointComparison_groupRing G q k)
    rw [homologyMap_comp] at e
    exact (ConcreteCategory.congr_hom e (x I)).trans (hx I)
  refine ⟨homologyMap (transverseAdPointComparison G q k) d (x I₀), fun h0 => hσ ?_, fun I => ?_⟩
  · rw [← hx' I₀, h0, map_zero]
  · rw [one_smul]
    exact pointGroupRingComparison_injective G h d ((hx' I).trans (hx' I₀).symm)

end Novikov
