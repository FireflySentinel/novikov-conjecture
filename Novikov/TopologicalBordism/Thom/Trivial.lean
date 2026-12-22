module

public import Novikov.TopologicalBordism.Thom.Cap
public import Novikov.EilenbergZilber
public import Novikov.TensorSimplicialComparison
public import Novikov.TensorKunneth
public import Novikov.SingularProductKunneth

@[expose] public section

noncomputable section

open CategoryTheory Opposite HomologicalComplex Set TensorProduct
open scoped Simplicial Classical TensorProduct

namespace Novikov

variable (V : TopCat.{0}) (k : ℕ)

abbrev thomFiberPairComplex := relativeSingularComplex (X := euclideanSpace k) (euclideanPuncture k)

abbrev thomTensorComplex :=
  tensorComplex (freeSimplicialComplex (TopCat.toSSet.obj V)) (thomFiberPairComplex k)

abbrev thomSubfiber : SSet.{0} := TopCat.toSSet.obj (TopCat.of (euclideanPuncture k))

abbrev thomSubfiberInclusion : thomSubfiber k ⟶ TopCat.toSSet.obj (euclideanSpace k) :=
  singularSubspaceMap (X := euclideanSpace k) (euclideanPuncture k)

theorem tensorPairMap_tensorPairTensorEquiv {S T T' : SSet.{0}} (g : T ⟶ T') (p q : ℕ)
    (w : freeSimplicialChain S p ⊗[ℚ] freeSimplicialChain T q) :
    tensorPairMap (𝟙 S) g p q (tensorPairTensorEquiv S T p q w) =
      tensorPairTensorEquiv S T' p q ((freeSimplicialMap g q).lTensor (freeSimplicialChain S p) w) := by
  have e : (tensorPairMap (𝟙 S) g p q).comp (tensorPairTensorEquiv S T p q).toLinearMap =
      (tensorPairTensorEquiv S T' p q).toLinearMap.comp
        ((freeSimplicialMap g q).lTensor (freeSimplicialChain S p)) := by
    refine TensorProduct.ext (Finsupp.lhom_ext fun x a => Finsupp.lhom_ext fun y b => ?_)
    change tensorPairMap (𝟙 S) g p q (tensorPureChain S T p q (Finsupp.single x a) (Finsupp.single y b)) =
      tensorPureChain S T' p q (Finsupp.single x a) (freeSimplicialMap g q (Finsupp.single y b))
    rw [freeSimplicialMap_single, tensorPureChain_single, tensorPureChain_single,
      tensorPairMap_single]
    rfl
  exact LinearMap.congr_fun e w

def thomTensorProjection (n : ℕ) :
    tensorTotal (TopCat.toSSet.obj V) (TopCat.toSSet.obj (euclideanSpace k)) n →ₗ[ℚ]
      (thomTensorComplex V k).X n where
  toFun z := fun p q h =>
    (relativeSingularProject (X := euclideanSpace k) (euclideanPuncture k) q).lTensor
      (freeSimplicialChain (TopCat.toSSet.obj V) p)
      ((tensorPairTensorEquiv (TopCat.toSSet.obj V) (TopCat.toSSet.obj (euclideanSpace k)) p q).symm
        (z p q h))
  map_add' a b := by
    funext p q h
    simp only [Pi.add_apply, map_add]
    rfl
  map_smul' r a := by
    funext p q h
    simp only [Pi.smul_apply, map_smul, RingHom.id_apply]
    rfl

theorem thomTensorProjection_boundary (n : ℕ)
    (z : tensorTotal (TopCat.toSSet.obj V) (TopCat.toSSet.obj (euclideanSpace k)) (n + 1)) :
    chainD (thomTensorComplex V k) (n + 1) n (thomTensorProjection V k (n + 1) z) =
      thomTensorProjection V k n
        (tensorTotalBoundary (TopCat.toSSet.obj V) (TopCat.toSSet.obj (euclideanSpace k)) n z) := by
  have e : chainD (thomTensorComplex V k) (n + 1) n (thomTensorProjection V k (n + 1) z) =
      tensorComplexTotalBoundary (freeSimplicialComplex (TopCat.toSSet.obj V)) (thomFiberPairComplex k) n
        (thomTensorProjection V k (n + 1) z) := by
    change (thomTensorComplex V k).d (n + 1) n _ = _
    rw [tensorComplex_d]
    rfl
  rw [e]
  funext p q h
  let S := TopCat.toSSet.obj V
  let T := TopCat.toSSet.obj (euclideanSpace k)
  let proj (i : ℕ) := relativeSingularProject (X := euclideanSpace k) (euclideanPuncture k) i
  have hL (a : freeSimplicialChain S (p + 1) ⊗[ℚ] freeSimplicialChain T q) :
      tensorComplexLeftBoundary (freeSimplicialComplex S) (thomFiberPairComplex k) p q
          ((proj q).lTensor _ a) =
        (proj q).lTensor _ (tensorComplexLeftBoundary (freeSimplicialComplex S)
          (freeSimplicialComplex T) p q a) := by
    exact LinearMap.congr_fun (show (tensorComplexLeftBoundary (freeSimplicialComplex S)
        (thomFiberPairComplex k) p q).comp ((proj q).lTensor _) =
      ((proj q).lTensor _).comp (tensorComplexLeftBoundary (freeSimplicialComplex S)
        (freeSimplicialComplex T) p q) from TensorProduct.ext' fun _ _ => rfl) a
  have hR (b : freeSimplicialChain S p ⊗[ℚ] freeSimplicialChain T (q + 1)) :
      tensorComplexRightBoundary (freeSimplicialComplex S) (thomFiberPairComplex k) p q
          ((proj (q + 1)).lTensor _ b) =
        (proj q).lTensor _ (tensorComplexRightBoundary (freeSimplicialComplex S)
          (freeSimplicialComplex T) p q b) := by
    refine LinearMap.congr_fun (show (tensorComplexRightBoundary (freeSimplicialComplex S)
        (thomFiberPairComplex k) p q).comp ((proj (q + 1)).lTensor _) =
      ((proj q).lTensor _).comp (tensorComplexRightBoundary (freeSimplicialComplex S)
        (freeSimplicialComplex T) p q) from TensorProduct.ext' fun x y => ?_) b
    refine congrArg (fun t => x ⊗ₜ[ℚ] t) ?_
    have hd : (freeSimplicialComplex T).d (q + 1) q y = freeSimplicialBoundary T q y := by
      rw [freeSimplicialComplex_d]
      rfl
    change chainD (thomFiberPairComplex k) (q + 1) q (proj (q + 1) y) =
      proj q ((freeSimplicialComplex T).d (q + 1) q y)
    rw [hd]
    exact (relativeSingularComplex_chainD (euclideanPuncture k) q _).trans
      (relativeSingularBoundary_project _ q y)
  have eL : (tensorPairTensorEquiv S T p q).symm
      (tensorLeftBoundary S T p q (z (p + 1) q ⟨by have := h.down; omega⟩)) =
      tensorComplexLeftBoundary (freeSimplicialComplex S) (freeSimplicialComplex T) p q
        ((tensorPairTensorEquiv S T (p + 1) q).symm (z (p + 1) q ⟨by have := h.down; omega⟩)) := by
    refine (LinearEquiv.symm_apply_eq _).mpr ?_
    exact ((tensorPairTensorEquiv_leftBoundary S T p q _).trans
      (congrArg _ (LinearEquiv.apply_symm_apply _ _))).symm
  have eR : (tensorPairTensorEquiv S T p q).symm
      (tensorRightBoundary S T p q (z p (q + 1) ⟨by have := h.down; omega⟩)) =
      tensorComplexRightBoundary (freeSimplicialComplex S) (freeSimplicialComplex T) p q
        ((tensorPairTensorEquiv S T p (q + 1)).symm (z p (q + 1) ⟨by have := h.down; omega⟩)) := by
    refine (LinearEquiv.symm_apply_eq _).mpr ?_
    exact ((tensorPairTensorEquiv_rightBoundary S T p q _).trans
      (congrArg _ (LinearEquiv.apply_symm_apply _ _))).symm
  change tensorComplexLeftBoundary (freeSimplicialComplex S) (thomFiberPairComplex k) p q
        ((proj q).lTensor _ ((tensorPairTensorEquiv S T (p + 1) q).symm
          (z (p + 1) q ⟨by have := h.down; omega⟩))) +
      (-1 : ℚ) ^ p • tensorComplexRightBoundary (freeSimplicialComplex S) (thomFiberPairComplex k) p q
        ((proj (q + 1)).lTensor _ ((tensorPairTensorEquiv S T p (q + 1)).symm
          (z p (q + 1) ⟨by have := h.down; omega⟩))) =
    (proj q).lTensor _ ((tensorPairTensorEquiv S T p q).symm
      (tensorLeftBoundary S T p q (z (p + 1) q ⟨by have := h.down; omega⟩) +
        (-1 : ℚ) ^ p • tensorRightBoundary S T p q (z p (q + 1) ⟨by have := h.down; omega⟩)))
  rw [map_add, map_smul, map_add, map_smul, eL, eR, hL, hR]
  rfl

theorem exists_thomTensorProjection (n : ℕ) (y : (thomTensorComplex V k).X n) :
    ∃ z, thomTensorProjection V k n z = y := by
  have h (p q : ℕ) (hpq : PLift (p + q = n)) :
      ∃ a : freeSimplicialChain (TopCat.toSSet.obj V) p ⊗[ℚ]
          freeSimplicialChain (TopCat.toSSet.obj (euclideanSpace k)) q,
        (relativeSingularProject (X := euclideanSpace k) (euclideanPuncture k) q).lTensor
            (freeSimplicialChain (TopCat.toSSet.obj V) p) a =
          (show freeSimplicialChain (TopCat.toSSet.obj V) p ⊗[ℚ]
            relativeSingularDegree (X := euclideanSpace k) (euclideanPuncture k) q from y p q hpq) :=
    LinearMap.lTensor_surjective (freeSimplicialChain (TopCat.toSSet.obj V) p)
      (g := relativeSingularProject (X := euclideanSpace k) (euclideanPuncture k) q)
      (fun c => ⟨c.1, basisProjection_retract _ c⟩) _
  choose a ha using h
  refine ⟨fun p q hpq => tensorPairTensorEquiv _ _ p q (a p q hpq), ?_⟩
  funext p q hpq
  change (relativeSingularProject (X := euclideanSpace k) (euclideanPuncture k) q).lTensor _
    ((tensorPairTensorEquiv _ _ p q).symm (tensorPairTensorEquiv _ _ p q (a p q hpq))) = _
  rw [LinearEquiv.symm_apply_apply]
  exact ha p q hpq

theorem thomFiber_exact (q : ℕ) :
    Function.Exact (freeSimplicialMap (thomSubfiberInclusion k) q)
      (relativeSingularProject (X := euclideanSpace k) (euclideanPuncture k) q) := by
  intro x
  refine (basisProjection_eq_zero_iff _ _).trans ?_
  rw [← singularSubspaceChain_range (X := euclideanSpace k) (euclideanPuncture k) q]
  rfl

theorem thomTensorProjection_map (n : ℕ)
    (u : tensorTotal (TopCat.toSSet.obj V) (thomSubfiber k) n) :
    thomTensorProjection V k n
      (tensorTotalMap (𝟙 (TopCat.toSSet.obj V)) (thomSubfiberInclusion k) n u) = 0 := by
  funext p q h
  change (relativeSingularProject (X := euclideanSpace k) (euclideanPuncture k) q).lTensor _
    ((tensorPairTensorEquiv _ _ p q).symm
      (tensorPairMap (𝟙 _) (thomSubfiberInclusion k) p q (u p q h))) = 0
  obtain ⟨w, hw⟩ := (tensorPairTensorEquiv _ _ p q).surjective (u p q h)
  rw [← hw, tensorPairMap_tensorPairTensorEquiv, LinearEquiv.symm_apply_apply]
  exact (lTensor_exact _ (thomFiber_exact k q)
    (fun c => ⟨c.1, basisProjection_retract _ c⟩)).apply_apply_eq_zero w

theorem exists_of_thomTensorProjection_eq_zero (n : ℕ)
    (z : tensorTotal (TopCat.toSSet.obj V) (TopCat.toSSet.obj (euclideanSpace k)) n)
    (hz : thomTensorProjection V k n z = 0) :
    ∃ u, tensorTotalMap (𝟙 (TopCat.toSSet.obj V)) (thomSubfiberInclusion k) n u = z := by
  have h (p q : ℕ) (hpq : PLift (p + q = n)) :
      ∃ a : freeSimplicialChain (TopCat.toSSet.obj V) p ⊗[ℚ] freeSimplicialChain (thomSubfiber k) q,
        (freeSimplicialMap (thomSubfiberInclusion k) q).lTensor _ a =
          (tensorPairTensorEquiv _ _ p q).symm (z p q hpq) :=
    (lTensor_exact (freeSimplicialChain (TopCat.toSSet.obj V) p) (thomFiber_exact k q)
      (fun c => ⟨c.1, basisProjection_retract _ c⟩) _).mp
      (congrFun (congrFun (congrFun hz p) q) hpq)
  choose a ha using h
  refine ⟨fun p q hpq => tensorPairTensorEquiv _ _ p q (a p q hpq), ?_⟩
  funext p q hpq
  change tensorPairMap (𝟙 _) (thomSubfiberInclusion k) p q
    (tensorPairTensorEquiv _ _ p q (a p q hpq)) = z p q hpq
  rw [tensorPairMap_tensorPairTensorEquiv, ha, LinearEquiv.apply_symm_apply]

abbrev thomProduct := topologicalProduct V (euclideanSpace k)

abbrev thomProductPuncture : Set (thomProduct V k) :=
  topologicalProductSnd V (euclideanSpace k) ⁻¹' euclideanPuncture k

abbrev thomProductHom (n : ℕ) :=
  freeSimplicialMap (singularProductIso V (euclideanSpace k)).hom n

abbrev thomProductInv (n : ℕ) :=
  freeSimplicialMap (singularProductIso V (euclideanSpace k)).inv n

abbrev thomProductSub (n : ℕ) :=
  freeSimplicialMap (simplicialProductMap (𝟙 (TopCat.toSSet.obj V)) (thomSubfiberInclusion k)) n

theorem thomProductHom_inv (n : ℕ)
    (c : freeSimplicialChain (simplicialProduct (TopCat.toSSet.obj V)
      (TopCat.toSSet.obj (euclideanSpace k))) n) :
    thomProductHom V k n (thomProductInv V k n c) = c := by
  have e : (thomProductHom V k n).comp (thomProductInv V k n) = LinearMap.id := by
    refine Finsupp.lhom_ext fun x a => ?_
    rw [LinearMap.comp_apply, freeSimplicialMap_single, freeSimplicialMap_single]
    refine congrArg (fun t => Finsupp.single t a) ?_
    exact ConcreteCategory.congr_hom
      (NatTrans.congr_app (singularProductIso V (euclideanSpace k)).inv_hom_id (op ⦋n⦌)) x
  exact LinearMap.congr_fun e c

theorem thomProductInv_hom (n : ℕ)
    (c : freeSimplicialChain (TopCat.toSSet.obj (thomProduct V k)) n) :
    thomProductInv V k n (thomProductHom V k n c) = c := by
  have e : (thomProductInv V k n).comp (thomProductHom V k n) = LinearMap.id := by
    refine Finsupp.lhom_ext fun x a => ?_
    rw [LinearMap.comp_apply, freeSimplicialMap_single, freeSimplicialMap_single]
    refine congrArg (fun t => Finsupp.single t a) ?_
    exact ConcreteCategory.congr_hom
      (NatTrans.congr_app (singularProductIso V (euclideanSpace k)).hom_inv_id (op ⦋n⦌)) x
  exact LinearMap.congr_fun e c

theorem thomProductHom_inside (n : ℕ)
    (c : freeSimplicialChain (TopCat.toSSet.obj (thomProduct V k)) n)
    (hc : c ∈ insideChainDegree (thomProductPuncture V k) n) :
    ∃ e, thomProductSub V k n e = thomProductHom V k n c := by
  have h : insideChainDegree (thomProductPuncture V k) n ≤
      (LinearMap.range (thomProductSub V k n)).comap (thomProductHom V k n) := by
    change Finsupp.supported ℚ ℚ (singularInside (thomProductPuncture V k) n) ≤ _
    rw [Finsupp.supported_eq_span_single]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨s, hs, rfl⟩
    obtain ⟨y, hy⟩ := singularSubspaceMap_exists_lift (X := euclideanSpace k) (euclideanPuncture k) n
      ((TopCat.toSSet.map (topologicalProductSnd V (euclideanSpace k))).app (op ⦋n⦌) s) (by
        rintro _ ⟨t, rfl⟩
        exact hs ⟨t, rfl⟩)
    refine ⟨Finsupp.single ((TopCat.toSSet.map (topologicalProductFst V (euclideanSpace k))).app _ s, y) 1, ?_⟩
    change thomProductSub V k n (Finsupp.single _ 1) = thomProductHom V k n (Finsupp.single s 1)
    rw [freeSimplicialMap_single, freeSimplicialMap_single]
    exact congrArg (fun t => Finsupp.single (Prod.mk
      ((TopCat.toSSet.map (topologicalProductFst V (euclideanSpace k))).app _ s) t) (1 : ℚ)) hy
  exact h hc

theorem thomProductInv_sub (n : ℕ)
    (e : freeSimplicialChain (simplicialProduct (TopCat.toSSet.obj V) (thomSubfiber k)) n) :
    thomProductInv V k n (thomProductSub V k n e) ∈ insideChainDegree (thomProductPuncture V k) n := by
  have h : (⊤ : Submodule ℚ (freeSimplicialChain (simplicialProduct (TopCat.toSSet.obj V)
      (thomSubfiber k)) n)) ≤
      (insideChainDegree (thomProductPuncture V k) n).comap
        ((thomProductInv V k n).comp (thomProductSub V k n)) := by
    rw [← Finsupp.supported_univ, Finsupp.supported_eq_span_single]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨s, -, rfl⟩
    change thomProductInv V k n (thomProductSub V k n (Finsupp.single s 1)) ∈
      Finsupp.supported ℚ ℚ (singularInside (thomProductPuncture V k) n)
    rw [freeSimplicialMap_single, freeSimplicialMap_single]
    refine Finsupp.single_mem_supported ℚ 1 ?_
    rintro _ ⟨t, rfl⟩
    exact ((TopCat.of (euclideanPuncture k)).toSSetObjEquiv (op ⦋n⦌) s.2 t).2
  exact h (Submodule.mem_top (x := e))

def thomRho (n : ℕ) :
    relativeSingularDegree (thomProductPuncture V k) n →ₗ[ℚ] (thomTensorComplex V k).X n :=
  (thomTensorProjection V k n).comp
    ((tensorAlexanderWhitney (TopCat.toSSet.obj V) (TopCat.toSSet.obj (euclideanSpace k)) n).comp
      ((thomProductHom V k n).comp (relativeSingularDegree (thomProductPuncture V k) n).subtype))

theorem thomRho_sub (n : ℕ)
    (e : freeSimplicialChain (simplicialProduct (TopCat.toSSet.obj V) (thomSubfiber k)) n) :
    thomTensorProjection V k n
      (tensorAlexanderWhitney (TopCat.toSSet.obj V) (TopCat.toSSet.obj (euclideanSpace k)) n
        (thomProductSub V k n e)) = 0 := by
  rw [← tensorAlexanderWhitney_natural]
  exact thomTensorProjection_map V k n _

theorem thomRho_project (n : ℕ) (c : freeSimplicialChain (TopCat.toSSet.obj (thomProduct V k)) n) :
    thomRho V k n (relativeSingularProject (thomProductPuncture V k) n c) =
      thomTensorProjection V k n
        (tensorAlexanderWhitney (TopCat.toSSet.obj V) (TopCat.toSSet.obj (euclideanSpace k)) n
          (thomProductHom V k n c)) := by
  obtain ⟨e, he⟩ := thomProductHom_inside V k n _
    (basisProjection_difference_inside (singularInside (thomProductPuncture V k) n) c)
  have h := thomRho_sub V k n e
  rw [he, map_sub, map_sub, map_sub, sub_eq_zero] at h
  exact h.symm

theorem thomRho_boundary (n : ℕ) (z : relativeSingularDegree (thomProductPuncture V k) (n + 1)) :
    chainD (thomTensorComplex V k) (n + 1) n (thomRho V k (n + 1) z) =
      thomRho V k n (relativeSingularBoundary (thomProductPuncture V k) n z) := by
  have e : relativeSingularBoundary (thomProductPuncture V k) n z =
      relativeSingularProject (thomProductPuncture V k) n
        (freeSimplicialBoundary (TopCat.toSSet.obj (thomProduct V k)) n z.1) := by
    rw [← relativeSingularBoundary_project]
    exact congrArg _ (basisProjection_retract _ z).symm
  rw [e, thomRho_project]
  change chainD (thomTensorComplex V k) (n + 1) n (thomTensorProjection V k (n + 1)
      (tensorAlexanderWhitney _ _ (n + 1) (thomProductHom V k (n + 1) z.1))) = _
  rw [thomTensorProjection_boundary, tensorAlexanderWhitney_boundary, freeSimplicialMap_boundary]

theorem thomRho_surj (n : ℕ) (y : (thomTensorComplex V k).X n)
    (hy : chainD (thomTensorComplex V k) n (n - 1) y = 0) :
    ∃ z : relativeSingularDegree (thomProductPuncture V k) n,
      chainD (relativeSingularComplex (thomProductPuncture V k)) n (n - 1) z = 0 ∧
      ∃ w : (thomTensorComplex V k).X (n + 1),
        chainD (thomTensorComplex V k) (n + 1) n w = thomRho V k n z - y := by
  obtain ⟨Y, hY⟩ := exists_thomTensorProjection V k n y
  let S := TopCat.toSSet.obj V
  let T := TopCat.toSSet.obj (euclideanSpace k)
  let c := simplicialCrossProduct S T n Y
  let z := relativeSingularProject (thomProductPuncture V k) n (thomProductInv V k n c)
  have hz : thomRho V k n z = y +
      thomTensorProjection V k n (awCrossDifference S T n Y) := by
    rw [thomRho_project, thomProductHom_inv, ← hY, ← map_add]
    refine congrArg _ ?_
    change tensorAlexanderWhitney S T n c = Y + (tensorAlexanderWhitney S T n c - Y)
    abel
  refine ⟨z, ?_⟩
  cases n with
  | zero =>
    refine ⟨chainD_zero (relativeSingularComplex (thomProductPuncture V k)) z, 0, ?_⟩
    rw [map_zero, hz, awCrossDifference_zero, map_zero, add_zero, sub_self]
  | succ n =>
    change chainD (thomTensorComplex V k) (n + 1) n y = 0 at hy
    rw [← hY, thomTensorProjection_boundary] at hy
    obtain ⟨U, hU⟩ := exists_of_thomTensorProjection_eq_zero V k n _ hy
    constructor
    · change chainD (relativeSingularComplex (thomProductPuncture V k)) (n + 1) n z = 0
      refine (relativeSingularComplex_chainD (thomProductPuncture V k) n z).trans ?_
      refine (relativeSingularBoundary_project (thomProductPuncture V k) n _).trans
        ((basisProjection_eq_zero_iff _ _).mpr ?_)
      rw [freeSimplicialMap_boundary, simplicialCrossProduct_boundary, ← hU,
        ← simplicialCrossProduct_natural]
      exact thomProductInv_sub V k n _
    · refine ⟨thomTensorProjection V k (n + 1 + 1) (awCrossHomotopy S T (n + 1) Y), ?_⟩
      have hh : tensorTotalBoundary S T (n + 1) (awCrossHomotopy S T (n + 1) Y) +
          awCrossHomotopy S T n (tensorTotalBoundary S T n Y) = awCrossDifference S T (n + 1) Y :=
        awCrossHomotopy_boundary n S T Y
      rw [thomTensorProjection_boundary, hz, add_sub_cancel_left, ← hh, map_add, ← hU,
        ← awCrossHomotopy_natural, thomTensorProjection_map, add_zero]

theorem thomRho_inj (n : ℕ) (z : relativeSingularDegree (thomProductPuncture V k) n)
    (hz : chainD (relativeSingularComplex (thomProductPuncture V k)) n (n - 1) z = 0)
    (w : (thomTensorComplex V k).X (n + 1))
    (hw : chainD (thomTensorComplex V k) (n + 1) n w = thomRho V k n z) :
    ∃ v : relativeSingularDegree (thomProductPuncture V k) (n + 1),
      chainD (relativeSingularComplex (thomProductPuncture V k)) (n + 1) n v = z := by
  obtain ⟨W, hW⟩ := exists_thomTensorProjection V k (n + 1) w
  let S := TopCat.toSSet.obj V
  let T := TopCat.toSSet.obj (euclideanSpace k)
  let c := thomProductHom V k n z.1
  have h0 : thomTensorProjection V k n
      (tensorAlexanderWhitney S T n c - tensorTotalBoundary S T n W) = 0 := by
    rw [map_sub, ← thomTensorProjection_boundary, hW, hw, sub_eq_zero]
    rfl
  obtain ⟨U, hU⟩ := exists_of_thomTensorProjection_eq_zero V k n _ h0
  have key : ∃ a : freeSimplicialChain (simplicialProduct S T) (n + 1),
      ∃ e : freeSimplicialChain (simplicialProduct S (thomSubfiber k)) n,
        c = freeSimplicialBoundary (simplicialProduct S T) n a + thomProductSub V k n e := by
    have hc : simplicialCrossProduct S T n (tensorAlexanderWhitney S T n c) =
        freeSimplicialBoundary (simplicialProduct S T) n (simplicialCrossProduct S T (n + 1) W) +
          thomProductSub V k n (simplicialCrossProduct S (thomSubfiber k) n U) := by
      rw [simplicialCrossProduct_boundary, simplicialCrossProduct_natural, hU, ← map_add,
        add_sub_cancel]
    cases n with
    | zero =>
      refine ⟨simplicialCrossProduct S T 1 W, simplicialCrossProduct S (thomSubfiber k) 0 U, ?_⟩
      have h₀ := crossAWDifference_zero S T c
      change simplicialCrossProduct S T 0 (tensorAlexanderWhitney S T 0 c) - c = 0 at h₀
      rw [← sub_eq_zero.mp h₀, hc]
    | succ n =>
      have hzc : freeSimplicialBoundary (TopCat.toSSet.obj (thomProduct V k)) n z.1 ∈
          insideChainDegree (thomProductPuncture V k) n := by
        refine (basisProjection_eq_zero_iff (singularInside (thomProductPuncture V k) n) _).mp ?_
        refine (relativeSingularBoundary_project (thomProductPuncture V k) n z.1).symm.trans ?_
        rw [show relativeSingularProject (thomProductPuncture V k) (n + 1) z.1 = z from
          basisProjection_retract _ z]
        exact (relativeSingularComplex_chainD (thomProductPuncture V k) n z).symm.trans hz
      obtain ⟨e, he⟩ := thomProductHom_inside V k n _ hzc
      refine ⟨simplicialCrossProduct S T (n + 1 + 1) W - crossAWHomotopy S T (n + 1) c,
        simplicialCrossProduct S (thomSubfiber k) (n + 1) U - crossAWHomotopy S (thomSubfiber k) n e, ?_⟩
      have hh : freeSimplicialBoundary (simplicialProduct S T) (n + 1) (crossAWHomotopy S T (n + 1) c) +
          crossAWHomotopy S T n (freeSimplicialBoundary (simplicialProduct S T) n c) =
            crossAWDifference S T (n + 1) c :=
        crossAWHomotopy_boundary n S T c
      have hdc : freeSimplicialBoundary (simplicialProduct S T) n c = thomProductSub V k n e := by
        rw [he]
        exact freeSimplicialMap_boundary _ _ _
      rw [hdc, ← crossAWHomotopy_natural] at hh
      change _ = simplicialCrossProduct S T (n + 1) (tensorAlexanderWhitney S T (n + 1) c) - c at hh
      rw [hc] at hh
      have hcc := (sub_eq_of_eq_add' (sub_eq_iff_eq_add.mp hh.symm)).symm
      rw [map_sub, map_sub]
      refine hcc.trans ?_
      abel
  obtain ⟨a, e, hae⟩ := key
  refine ⟨relativeSingularProject (thomProductPuncture V k) (n + 1) (thomProductInv V k (n + 1) a), ?_⟩
  refine (relativeSingularComplex_chainD (thomProductPuncture V k) n _).trans ?_
  refine (relativeSingularBoundary_project (thomProductPuncture V k) n _).trans ?_
  have hz1 : z.1 = freeSimplicialBoundary (TopCat.toSSet.obj (thomProduct V k)) n
      (thomProductInv V k (n + 1) a) + thomProductInv V k n (thomProductSub V k n e) := by
    rw [freeSimplicialMap_boundary, ← map_add, ← hae]
    exact (thomProductInv_hom V k n z.1).symm
  have h₁ : relativeSingularProject (thomProductPuncture V k) n
      (thomProductInv V k n (thomProductSub V k n e)) = 0 :=
    (basisProjection_eq_zero_iff _ _).mpr (thomProductInv_sub V k n e)
  have h₂ := congrArg (relativeSingularProject (thomProductPuncture V k) n) hz1
  rw [map_add, h₁, add_zero] at h₂
  exact h₂.symm.trans (basisProjection_retract _ z)

variable (e : (thomFiberPairComplex k).homology k ≃ₗ[ℚ] ℚ)

def thomFiberCochain : Module.Dual ℚ (relativeSingularDegree (X := euclideanSpace k) (euclideanPuncture k) k) :=
  e.toLinearMap.comp (chainSplitProjection (thomFiberPairComplex k) k)

theorem thomFiberCochain_boundary
    (c : relativeSingularDegree (X := euclideanSpace k) (euclideanPuncture k) (k + 1)) :
    thomFiberCochain k e (relativeSingularBoundary (X := euclideanSpace k) (euclideanPuncture k) k c) = 0 := by
  have h : chainSplitProjection (thomFiberPairComplex k) k
      (chainD (thomFiberPairComplex k) (k + 1) k c) = 0 :=
    chainSplitProjection_boundary (thomFiberPairComplex k) k c
  rw [relativeSingularComplex_chainD] at h
  change e (chainSplitProjection (thomFiberPairComplex k) k _) = 0
  rw [h, map_zero]

def thomSlant (m : ℕ) : (thomTensorComplex V k).X (k + m) →ₗ[ℚ]
    freeSimplicialChain (TopCat.toSSet.obj V) m where
  toFun y := TensorProduct.rid ℚ (freeSimplicialChain (TopCat.toSSet.obj V) m)
    ((thomFiberCochain k e).lTensor (freeSimplicialChain (TopCat.toSSet.obj V) m)
      (y m k ⟨Nat.add_comm m k⟩))
  map_add' a b := by
    change TensorProduct.rid ℚ _ ((thomFiberCochain k e).lTensor _
      (a m k ⟨Nat.add_comm m k⟩ + b m k ⟨Nat.add_comm m k⟩)) = _
    exact (congrArg _ (map_add _ _ _)).trans (map_add _ _ _)
  map_smul' r a := by
    change TensorProduct.rid ℚ _ ((thomFiberCochain k e).lTensor _
      (r • a m k ⟨Nat.add_comm m k⟩)) = _
    exact (congrArg _ (map_smul _ _ _)).trans (map_smul _ _ _)

theorem thomSlant_apply (m : ℕ) (y : (thomTensorComplex V k).X (k + m)) :
    thomSlant V k e m y = TensorProduct.rid ℚ (freeSimplicialChain (TopCat.toSSet.obj V) m)
      ((thomFiberCochain k e).lTensor _ (y m k ⟨Nat.add_comm m k⟩)) := rfl

theorem thomSlant_boundary (m : ℕ) (y : (thomTensorComplex V k).X (k + (m + 1))) :
    thomSlant V k e m (chainD (thomTensorComplex V k) (k + m + 1) (k + m) y) =
      freeSimplicialBoundary (TopCat.toSSet.obj V) m (thomSlant V k e (m + 1) y) := by
  let S := TopCat.toSSet.obj V
  have hd : chainD (thomTensorComplex V k) (k + m + 1) (k + m) y =
      tensorComplexTotalBoundary (freeSimplicialComplex S) (thomFiberPairComplex k) (k + m) y := by
    change (thomTensorComplex V k).d (k + m + 1) (k + m) y = _
    rw [tensorComplex_d]
    rfl
  rw [hd]
  let contract (i : ℕ) : freeSimplicialChain S i ⊗[ℚ]
      relativeSingularDegree (X := euclideanSpace k) (euclideanPuncture k) k →ₗ[ℚ]
      freeSimplicialChain S i :=
    (TensorProduct.rid ℚ (freeSimplicialChain S i)).toLinearMap.comp
      ((thomFiberCochain k e).lTensor (freeSimplicialChain S i))
  let left : freeSimplicialChain S (m + 1) ⊗[ℚ]
      relativeSingularDegree (X := euclideanSpace k) (euclideanPuncture k) k →ₗ[ℚ]
      freeSimplicialChain S m ⊗[ℚ]
        relativeSingularDegree (X := euclideanSpace k) (euclideanPuncture k) k :=
    tensorComplexLeftBoundary (freeSimplicialComplex S) (thomFiberPairComplex k) m k
  let right : freeSimplicialChain S m ⊗[ℚ]
      relativeSingularDegree (X := euclideanSpace k) (euclideanPuncture k) (k + 1) →ₗ[ℚ]
      freeSimplicialChain S m ⊗[ℚ]
        relativeSingularDegree (X := euclideanSpace k) (euclideanPuncture k) k :=
    tensorComplexRightBoundary (freeSimplicialComplex S) (thomFiberPairComplex k) m k
  have hL : (contract m).comp left = (freeSimplicialBoundary S m).comp (contract (m + 1)) := by
    refine TensorProduct.ext' fun x c => ?_
    have hx : (freeSimplicialComplex S).d (m + 1) m x = freeSimplicialBoundary S m x := by
      rw [freeSimplicialComplex_d]
      rfl
    change thomFiberCochain k e c • (freeSimplicialComplex S).d (m + 1) m x =
      freeSimplicialBoundary S m (thomFiberCochain k e c • x)
    rw [hx, map_smul]
    rfl
  have hR : (contract m).comp right = 0 := by
    refine TensorProduct.ext' fun x c => ?_
    change thomFiberCochain k e (chainD (thomFiberPairComplex k) (k + 1) k c) •
      (show freeSimplicialChain S m from x) = 0
    rw [relativeSingularComplex_chainD, thomFiberCochain_boundary, zero_smul]
  have key (a : freeSimplicialChain S (m + 1) ⊗[ℚ]
        relativeSingularDegree (X := euclideanSpace k) (euclideanPuncture k) k)
      (b : freeSimplicialChain S m ⊗[ℚ]
        relativeSingularDegree (X := euclideanSpace k) (euclideanPuncture k) (k + 1)) :
      contract m (left a + (-1 : ℚ) ^ m • right b) =
        freeSimplicialBoundary S m (contract (m + 1) a) := by
    rw [map_add, map_smul, show contract m (right b) = 0 from LinearMap.congr_fun hR b,
      smul_zero, add_zero]
    exact LinearMap.congr_fun hL a
  exact key (y (m + 1) k ⟨by omega⟩) (y m (k + 1) ⟨by omega⟩)

theorem thomFiber_tensor_subsingleton (p q : ℕ) (h : q ≠ k) :
    Subsingleton ((chainHomologyAsComplex (freeSimplicialComplex (TopCat.toSSet.obj V))).X p ⊗[ℚ]
      (chainHomologyAsComplex (thomFiberPairComplex k)).X q) := by
  have hz : Subsingleton ((chainHomologyAsComplex (thomFiberPairComplex k)).X q) :=
    ModuleCat.subsingleton_of_isZero (euclideanLocalHomologyOffTop k q h)
  refine subsingleton_of_forall_eq 0 fun x => ?_
  induction x using TensorProduct.inductionOn with
  | tmul a b => rw [Subsingleton.elim b 0, tmul_zero]
  | add a b ha hb => rw [ha, hb, add_zero]

theorem thomTensor_boundary_of_components (n : ℕ) (y : (thomTensorComplex V k).X n)
    (hy : chainD (thomTensorComplex V k) n (n - 1) y = 0)
    (h : ∀ p q (hpq : PLift (p + q = n)), TensorProduct.map
      (chainSplitProjection (freeSimplicialComplex (TopCat.toSSet.obj V)) p)
      (chainSplitProjection (thomFiberPairComplex k) q) (y p q hpq) = 0) :
    ∃ w : (thomTensorComplex V k).X (n + 1), chainD (thomTensorComplex V k) (n + 1) n w = y := by
  have hy' : y ∈ LinearMap.ker (chainDegreeShortComplex (thomTensorComplex V k) n).g.hom := hy
  have h0 : chainClass (thomTensorComplex V k) n ⟨y, hy'⟩ = 0 := by
    refine (tensorKunnethEquiv _ _ n).injective ?_
    rw [map_zero]
    refine (tensorKunnethEquiv_on_class _ _ n ⟨y, hy'⟩).trans ?_
    funext p q hpq
    exact h p q hpq
  exact (chainClass_zero_iff_boundary _ n _).mp h0

theorem thomTensor_low (n : ℕ) (hn : n < k) (y : (thomTensorComplex V k).X n)
    (hy : chainD (thomTensorComplex V k) n (n - 1) y = 0) :
    ∃ w : (thomTensorComplex V k).X (n + 1), chainD (thomTensorComplex V k) (n + 1) n w = y := by
  refine thomTensor_boundary_of_components V k n y hy fun p q hpq => ?_
  have := thomFiber_tensor_subsingleton V k p q (by have := hpq.down; omega)
  exact Subsingleton.elim (α := (chainHomologyAsComplex (freeSimplicialComplex (TopCat.toSSet.obj V))).X p ⊗[ℚ]
    (chainHomologyAsComplex (thomFiberPairComplex k)).X q) _ _

theorem thomSlant_inj (m : ℕ) (y : (thomTensorComplex V k).X (k + m))
    (hy : chainD (thomTensorComplex V k) (k + m) (k + m - 1) y = 0)
    (c : freeSimplicialChain (TopCat.toSSet.obj V) (m + 1))
    (hc : freeSimplicialBoundary (TopCat.toSSet.obj V) m c = thomSlant V k e m y) :
    ∃ w : (thomTensorComplex V k).X (k + m + 1),
      chainD (thomTensorComplex V k) (k + m + 1) (k + m) w = y := by
  refine thomTensor_boundary_of_components V k (k + m) y hy fun p q hpq => ?_
  let S := TopCat.toSSet.obj V
  by_cases hq : q = k
  · subst q
    obtain rfl : p = m := by have := hpq.down; omega
    let PC : freeSimplicialChain S p →ₗ[ℚ] (freeSimplicialComplex S).homology p :=
      chainSplitProjection (freeSimplicialComplex S) p
    let PD := chainSplitProjection (thomFiberPairComplex k) k
    let E : (freeSimplicialComplex S).homology p ⊗[ℚ] (thomFiberPairComplex k).homology k ≃ₗ[ℚ]
        (freeSimplicialComplex S).homology p :=
      (LinearEquiv.lTensor _ e).trans (TensorProduct.rid ℚ _)
    refine E.injective ?_
    rw [map_zero]
    let contract : freeSimplicialChain S p ⊗[ℚ]
        relativeSingularDegree (X := euclideanSpace k) (euclideanPuncture k) k →ₗ[ℚ]
        freeSimplicialChain S p :=
      (TensorProduct.rid ℚ (freeSimplicialChain S p)).toLinearMap.comp
        ((thomFiberCochain k e).lTensor (freeSimplicialChain S p))
    let proj : freeSimplicialChain S p ⊗[ℚ]
        relativeSingularDegree (X := euclideanSpace k) (euclideanPuncture k) k →ₗ[ℚ]
        (freeSimplicialComplex S).homology p ⊗[ℚ] (thomFiberPairComplex k).homology k :=
      TensorProduct.map PC PD
    have key : E.toLinearMap.comp proj = PC.comp contract := by
      refine TensorProduct.ext' fun x d => ?_
      change e (PD d) • PC x = PC (e (PD d) • x)
      rw [map_smul]
    refine (LinearMap.congr_fun key (y p k ⟨by omega⟩)).trans ?_
    have hs : PC (thomSlant V k e p y) = 0 := by
      have h := chainSplitProjection_boundary (freeSimplicialComplex S) p c
      have hd : (freeSimplicialComplex S).d (p + 1) p c = freeSimplicialBoundary S p c := by
        rw [freeSimplicialComplex_d]
        rfl
      rw [hd, hc] at h
      exact h
    exact hs
  · have := thomFiber_tensor_subsingleton V k p q hq
    exact Subsingleton.elim (α := (chainHomologyAsComplex (freeSimplicialComplex S)).X p ⊗[ℚ]
      (chainHomologyAsComplex (thomFiberPairComplex k)).X q) _ _

theorem thomSlant_surj (m : ℕ) (c : freeSimplicialChain (TopCat.toSSet.obj V) m)
    (hc : chainD (freeSimplicialComplex (TopCat.toSSet.obj V)) m (m - 1) c = 0) :
    ∃ y : (thomTensorComplex V k).X (k + m),
      chainD (thomTensorComplex V k) (k + m) (k + m - 1) y = 0 ∧ thomSlant V k e m y = c := by
  let S := TopCat.toSSet.obj V
  obtain ⟨b, hb⟩ := chainClass_surjective (thomFiberPairComplex k) k (e.symm 1)
  have hbc : chainD (thomFiberPairComplex k) k (k - 1) b.1 = 0 := b.2
  have hφ : thomFiberCochain k e b.1 = 1 := by
    change e (chainClass (thomFiberPairComplex k) k
      (chainCycleRetract (thomFiberPairComplex k) k b.1)) = 1
    rw [chainCycleRetract_apply, hb, e.apply_symm_apply]
  let t : tensorComplexDegree (freeSimplicialComplex S) (thomFiberPairComplex k) m k :=
    (show freeSimplicialChain S m from c) ⊗ₜ[ℚ]
      (show relativeSingularDegree (X := euclideanSpace k) (euclideanPuncture k) k from b.1)
  let y : (thomTensorComplex V k).X (k + m) := fun p q _ =>
    if h : p = m ∧ q = k then
      cast (congrArg₂ (tensorComplexDegree (freeSimplicialComplex S) (thomFiberPairComplex k))
        h.1.symm h.2.symm) t
    else 0
  have hym (h : PLift (m + k = k + m)) : y m k h = t := dite_eq_left (And.intro rfl rfl)
  refine ⟨y, ?_, ?_⟩
  · generalize hN : k + m = N at y hym ⊢
    cases N with
    | zero => exact chainD_zero _ _
    | succ N =>
      change chainD (thomTensorComplex V k) (N + 1) N _ = 0
      have hd (w : (thomTensorComplex V k).X (N + 1)) : chainD (thomTensorComplex V k) (N + 1) N w =
          tensorComplexTotalBoundary (freeSimplicialComplex S) (thomFiberPairComplex k) N w := by
        change (thomTensorComplex V k).d (N + 1) N w = _
        rw [tensorComplex_d]
        rfl
      rw [hd]
      funext p q h
      change tensorComplexLeftBoundary (freeSimplicialComplex S) (thomFiberPairComplex k) p q
          (if h : p + 1 = m ∧ q = k then cast (congrArg₂ (tensorComplexDegree
            (freeSimplicialComplex S) (thomFiberPairComplex k)) h.1.symm h.2.symm) t else 0) +
        (-1 : ℚ) ^ p • tensorComplexRightBoundary (freeSimplicialComplex S) (thomFiberPairComplex k) p q
          (if h : p = m ∧ q + 1 = k then cast (congrArg₂ (tensorComplexDegree
            (freeSimplicialComplex S) (thomFiberPairComplex k)) h.1.symm h.2.symm) t else 0) = 0
      have h₁ : tensorComplexLeftBoundary (freeSimplicialComplex S) (thomFiberPairComplex k) p q
          (if h : p + 1 = m ∧ q = k then cast (congrArg₂ (tensorComplexDegree
            (freeSimplicialComplex S) (thomFiberPairComplex k)) h.1.symm h.2.symm) t else 0) = 0 := by
        split_ifs with h₁
        · obtain ⟨rfl, rfl⟩ := h₁
          change (freeSimplicialComplex S).d (p + 1) p c ⊗ₜ[ℚ] b.1 = 0
          rw [show (freeSimplicialComplex S).d (p + 1) p c = 0 from hc, zero_tmul]
        · exact map_zero _
      have h₂ : tensorComplexRightBoundary (freeSimplicialComplex S) (thomFiberPairComplex k) p q
          (if h : p = m ∧ q + 1 = k then cast (congrArg₂ (tensorComplexDegree
            (freeSimplicialComplex S) (thomFiberPairComplex k)) h.1.symm h.2.symm) t else 0) = 0 := by
        split_ifs with h₂
        · obtain ⟨rfl, rfl⟩ := h₂
          change c ⊗ₜ[ℚ] (thomFiberPairComplex (q + 1)).d (q + 1) q b.1 = 0
          rw [show (thomFiberPairComplex (q + 1)).d (q + 1) q b.1 = 0 from hbc, tmul_zero]
        · exact map_zero _
      rw [h₁, h₂, smul_zero, add_zero]
  · rw [thomSlant_apply, hym ⟨Nat.add_comm m k⟩]
    change thomFiberCochain k e b.1 • c = c
    rw [hφ, one_smul]

def thomTrivialCochain : Module.Dual ℚ (relativeSingularDegree (thomProductPuncture V k) k) :=
  (thomFiberCochain k e).comp (relativePairDegreeMap (topologicalProductSnd V (euclideanSpace k))
    (thomProductPuncture V k) (euclideanPuncture k) k)

theorem thomTrivialCochain_cocycle :
    IsRelativeCocycleOn (thomProductPuncture V k) univ k (thomTrivialCochain V k e) := by
  intro c _
  change thomFiberCochain k e (relativePairDegreeMap (topologicalProductSnd V (euclideanSpace k))
    (thomProductPuncture V k) (euclideanPuncture k) k
      (relativeSingularBoundary (thomProductPuncture V k) k c)) = 0
  refine (congrArg (thomFiberCochain k e) (relativePairDegreeMap_boundary
    (topologicalProductSnd V (euclideanSpace k)) (thomProductPuncture V k) (euclideanPuncture k)
    (mapsTo_preimage _ _) k c).symm).trans ?_
  exact thomFiberCochain_boundary k e _

theorem thomTrivialCap_eq (m : ℕ)
    (c : freeSimplicialChain (TopCat.toSSet.obj (thomProduct V k)) (k + m)) :
    freeSimplicialMap (TopCat.toSSet.map (topologicalProductFst V (euclideanSpace k))) m
        (cochainCap (thomProductPuncture V k) m k (k + m) (Nat.add_comm m k)
          (thomTrivialCochain V k e) c) =
      thomSlant V k e m (thomTensorProjection V k (k + m)
        (tensorAlexanderWhitney (TopCat.toSSet.obj V) (TopCat.toSSet.obj (euclideanSpace k)) (k + m)
          (thomProductHom V k (k + m) c))) := by
  let S := TopCat.toSSet.obj V
  let T := TopCat.toSSet.obj (euclideanSpace k)
  have h : (freeSimplicialMap (TopCat.toSSet.map (topologicalProductFst V (euclideanSpace k))) m).comp
      (cochainCap (thomProductPuncture V k) m k (k + m) (Nat.add_comm m k) (thomTrivialCochain V k e)) =
      (thomSlant V k e m).comp ((thomTensorProjection V k (k + m)).comp
        ((tensorAlexanderWhitney S T (k + m)).comp (thomProductHom V k (k + m)))) := by
    refine Finsupp.lhom_ext fun s a => ?_
    let x := simplexRestriction (TopCat.toSSet.obj (thomProduct V k)) 0 m (k + m) (by omega) s
    let y := simplexRestriction (TopCat.toSSet.obj (thomProduct V k)) m k (k + m) (by omega) s
    let x' := (TopCat.toSSet.map (topologicalProductFst V (euclideanSpace k))).app (op ⦋m⦌) x
    let y' := (TopCat.toSSet.map (topologicalProductSnd V (euclideanSpace k))).app (op ⦋k⦌) y
    have hx : simplexRestriction S 0 m (k + m) (by omega)
        ((TopCat.toSSet.map (topologicalProductFst V (euclideanSpace k))).app _ s) = x' :=
      (NatTrans.naturality_apply (TopCat.toSSet.map (topologicalProductFst V (euclideanSpace k))) _ s).symm
    have hy : simplexRestriction T m k (k + m) (by omega)
        ((TopCat.toSSet.map (topologicalProductSnd V (euclideanSpace k))).app _ s) = y' :=
      (NatTrans.naturality_apply (TopCat.toSSet.map (topologicalProductSnd V (euclideanSpace k))) _ s).symm
    have haw : tensorAlexanderWhitney S T (k + m) (thomProductHom V k (k + m) (Finsupp.single s a))
        m k ⟨Nat.add_comm m k⟩ = Finsupp.single (x', y') a := by
      rw [freeSimplicialMap_single]
      change tensorPairMap (simplicialProductFst S T) (simplicialProductSnd S T) m k
        (alexanderWhitneyComponent (simplicialProduct S T) m k (k + m) (Nat.add_comm m k)
          (Finsupp.single ((singularProductIso V (euclideanSpace k)).hom.app _ s) a)) = _
      rw [show alexanderWhitneyComponent (simplicialProduct S T) m k (k + m) (Nat.add_comm m k)
          (Finsupp.single ((singularProductIso V (euclideanSpace k)).hom.app _ s) a) =
          Finsupp.single (alexanderWhitneyPair (simplicialProduct S T) m k (k + m) (Nat.add_comm m k)
            ((singularProductIso V (euclideanSpace k)).hom.app _ s)) a from
          Finsupp.mapDomain_single]
      refine Finsupp.mapDomain_single.trans (congrArg (fun p => Finsupp.single p a) ?_)
      exact Prod.ext hx hy
    have hφ : thomTrivialCochain V k e (relativeSingularProject (thomProductPuncture V k) k
        (Finsupp.single y 1)) = thomFiberCochain k e
          (relativeSingularProject (X := euclideanSpace k) (euclideanPuncture k) k (Finsupp.single y' 1)) := by
      refine congrArg (thomFiberCochain k e) ?_
      refine (relativePairDegreeMap_project _ _ _ (mapsTo_preimage _ _) _ _).trans ?_
      rw [freeSimplicialMap_single]
    have hsym : (tensorPairTensorEquiv S T m k).symm (Finsupp.single (x', y') a) =
        Finsupp.single x' a ⊗ₜ[ℚ] Finsupp.single y' 1 := by
      rw [LinearEquiv.symm_apply_eq]
      exact ((tensorPureChain_single S T m k x' y' a 1).trans
        (congrArg (Finsupp.single (x', y')) (mul_one a))).symm
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      cochainCap_single, map_smul, freeSimplicialMap_single, hφ, thomSlant_apply]
    change _ = TensorProduct.rid ℚ _ ((thomFiberCochain k e).lTensor _
      ((relativeSingularProject (X := euclideanSpace k) (euclideanPuncture k) k).lTensor _
        ((tensorPairTensorEquiv S T m k).symm
          (tensorAlexanderWhitney S T (k + m) (thomProductHom V k (k + m) (Finsupp.single s a))
            m k ⟨Nat.add_comm m k⟩))))
    rw [haw, hsym]
    change (a * _ : ℚ) • (Finsupp.single x' (1 : ℚ) : freeSimplicialChain S m) =
      (_ : ℚ) • (Finsupp.single x' a : freeSimplicialChain S m)
    rw [mul_comm, mul_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
  exact LinearMap.congr_fun h c

theorem thomEquivalence_product :
    ThomEquivalence k (thomCap (topologicalProductFst V (euclideanSpace k)) (thomProductPuncture V k) k
        (thomTrivialCochain V k e))
      (C := relativeSingularComplex (thomProductPuncture V k))
      (D := relativeSingularComplex (∅ : Set V))
      ⟨fun _ => ⊤, fun _ _ _ => trivial⟩ ⟨fun _ => ⊤, fun _ _ _ => trivial⟩ := by
  let S := TopCat.toSSet.obj V
  let A := thomProductPuncture V k
  let φ := thomTrivialCochain V k e
  let f := thomCap (topologicalProductFst V (euclideanSpace k)) A k φ
  have hf (m : ℕ) (z : relativeSingularDegree A (k + m)) :
      (f m z : relativeSingularDegree (∅ : Set V) m).1 = thomSlant V k e m (thomRho V k (k + m) z) := by
    rw [thomCap_coe]
    exact thomTrivialCap_eq V k e m z.1
  have hcomm (m : ℕ) (z : relativeSingularDegree A (k + (m + 1))) :
      chainD (relativeSingularComplex (∅ : Set V)) (m + 1) m (f (m + 1) z) =
        f m (chainD (relativeSingularComplex A) (k + m + 1) (k + m) z) :=
    thomCap_comm _ A univ k φ (thomTrivialCochain_cocycle V k e) m z (by
      change z.1 ∈ Finsupp.supported ℚ ℚ (singularInside univ (k + (m + 1)))
      exact (Finsupp.mem_supported ℚ _).mpr fun s _ => subset_univ _)
  have hbase (m : ℕ) (w : freeSimplicialChain (TopCat.toSSet.obj V) (m + 1)) :
      (chainD (relativeSingularComplex (∅ : Set V)) (m + 1) m
          (relativeSingularProject (∅ : Set V) (m + 1) w) : relativeSingularDegree (∅ : Set V) m).1 =
        freeSimplicialBoundary S m w := by
    have h : chainD (relativeSingularComplex (∅ : Set V)) (m + 1) m
          (relativeSingularProject (∅ : Set V) (m + 1) w) =
        relativeSingularProject (∅ : Set V) m (freeSimplicialBoundary S m w) :=
      (relativeSingularComplex_chainD (∅ : Set V) m _).trans
        (relativeSingularBoundary_project (∅ : Set V) m w)
    exact (congrArg Subtype.val h).trans (relativeSingularProject_empty_coe m _)
  have hbase' (m : ℕ) (w : relativeSingularDegree (∅ : Set V) (m + 1)) :
      (chainD (relativeSingularComplex (∅ : Set V)) (m + 1) m w : relativeSingularDegree (∅ : Set V) m).1 =
        freeSimplicialBoundary S m w.1 := by
    have h := hbase m w.1
    rwa [show relativeSingularProject (∅ : Set V) (m + 1) w.1 = w from basisProjection_retract _ w] at h
  have hcyc (m : ℕ) (y : relativeSingularDegree (∅ : Set V) m)
      (hy : chainD (relativeSingularComplex (∅ : Set V)) m (m - 1) y = 0) :
      chainD (freeSimplicialComplex S) m (m - 1) y.1 = 0 := by
    cases m with
    | zero => exact chainD_zero _ _
    | succ m =>
      change (freeSimplicialComplex S).d (m + 1) m y.1 = 0
      rw [freeSimplicialComplex_d]
      change freeSimplicialBoundary S m y.1 = 0
      rw [← hbase' m y]
      exact congrArg Subtype.val (show chainD (relativeSingularComplex (∅ : Set V)) (m + 1) m y = 0 from hy)
  have hrho (n : ℕ) (z : relativeSingularDegree A n)
      (hz : chainD (relativeSingularComplex A) n (n - 1) z = 0) :
      chainD (thomTensorComplex V k) n (n - 1) (thomRho V k n z) = 0 := by
    cases n with
    | zero => exact chainD_zero _ _
    | succ n =>
      change chainD (thomTensorComplex V k) (n + 1) n (thomRho V k (n + 1) z) = 0
      rw [thomRho_boundary]
      have h : relativeSingularBoundary A n z = 0 :=
        (relativeSingularComplex_chainD A n z).symm.trans hz
      rw [h, map_zero]
  refine ⟨fun _ _ _ => trivial, fun m z _ => hcomm m z, fun n hn z _ hz => ?_,
    fun m y _ hy => ?_, fun m z _ hz hb => ?_⟩
  · obtain ⟨w, hw⟩ := thomTensor_low V k n hn _ (hrho n z hz)
    obtain ⟨v, hv⟩ := thomRho_inj V k n z hz w hw
    exact ⟨v, trivial, hv⟩
  · change relativeSingularDegree (∅ : Set V) m at y
    obtain ⟨Y, hYc, hY⟩ := thomSlant_surj V k e m y.1 (hcyc m y hy)
    obtain ⟨z, hz, w, hw⟩ := thomRho_surj V k (k + m) Y hYc
    refine ⟨z, trivial, hz, relativeSingularProject (∅ : Set V) (m + 1) (thomSlant V k e (m + 1) w),
      trivial, ?_⟩
    apply Subtype.ext
    refine (hbase m _).trans ?_
    have h := thomSlant_boundary V k e m w
    rw [hw, map_sub, hY] at h
    exact h.symm.trans (congrArg (fun t => t - y.1) (hf m z).symm)
  · change relativeSingularDegree A (k + m) at z
    obtain ⟨w, -, hw⟩ := hb
    change relativeSingularDegree (∅ : Set V) (m + 1) at w
    have hc : freeSimplicialBoundary S m w.1 = thomSlant V k e m (thomRho V k (k + m) z) := by
      rw [← hbase' m w, ← hf]
      exact congrArg Subtype.val hw
    obtain ⟨u, hu⟩ := thomSlant_inj V k e m _ (hrho (k + m) z hz) w.1 hc
    obtain ⟨v, hv⟩ := thomRho_inj V k (k + m) z hz u hu
    exact ⟨v, trivial, hv⟩

end Novikov
