module

public import Novikov.TransverseAd

@[expose] public section

noncomputable section

open Set Function CategoryTheory CategoryTheory.Idempotents Matrix OAI.Topology.SingularHomology
  OAI.Topology.SingularHomology.Chains OAI.Analysis
open scoped ContDiff Topology Manifold Simplicial

namespace Novikov

variable {q k m r s p : ℕ} {Y : Type} [TopologicalSpace Y]

theorem simplexFace_id (x : Simplex r) : simplexFace (𝟙 ⦋r⦌ₛ) x = x := by
  have h : ⇑(SemiSimplexCategory.homEquiv (𝟙 ⦋r⦌ₛ)) = id := rfl
  change FunctionSimplex.stdSimplex.map ⇑(SemiSimplexCategory.homEquiv (𝟙 ⦋r⦌ₛ)) x = x
  rw [h, FunctionSimplex.stdSimplex.map_id_apply]

theorem simplexFace_apply_image (G : ⦋r⦌ₛ ⟶ ⦋m⦌ₛ) (x : Simplex r) (i : Fin (r+1)) :
    (simplexFace G x).1 (SemiSimplexCategory.homEquiv G i) = x.1 i := by
  classical
  change FunOnFinite.linearMap ℝ ℝ (SemiSimplexCategory.homEquiv G) x.1
    (SemiSimplexCategory.homEquiv G i) = x.1 i
  rw [FunOnFinite.linearMap_apply_apply]
  refine Finset.sum_eq_single_of_mem i ?_ fun j hj hne => ?_
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩
  · exact absurd ((SemiSimplexCategory.homEquiv G).injective (Finset.mem_filter.mp hj).2) hne

theorem simplexFace_apply_of_notMem (G : ⦋r⦌ₛ ⟶ ⦋m⦌ₛ) (x : Simplex r) (b : Fin (m+1))
    (hb : ∀ i, SemiSimplexCategory.homEquiv G i ≠ b) : (simplexFace G x).1 b = 0 := by
  classical
  change FunOnFinite.linearMap ℝ ℝ (SemiSimplexCategory.homEquiv G) x.1 b = 0
  rw [FunOnFinite.linearMap_apply_apply]
  exact Finset.sum_eq_zero fun j hj => absurd (Finset.mem_filter.mp hj).2 (hb j)

theorem IsProductNearFaces.comp_simplexFace {α : Type*} {τ : Simplex m → α}
    (h : IsProductNearFaces τ) (G : ⦋r⦌ₛ ⟶ ⦋m⦌ₛ) : IsProductNearFaces (τ ∘ simplexFace G) := by
  obtain ⟨ε, hε, h⟩ := h
  refine ⟨ε, hε, fun i x y hx hy hxy => ?_⟩
  refine h (SemiSimplexCategory.homEquiv G i) (simplexFace G x) (simplexFace G y)
    (by rwa [simplexFace_apply_image]) (by rwa [simplexFace_apply_image]) fun j hj => ?_
  rw [simplexFace_apply_image]
  by_cases hr : ∃ a, SemiSimplexCategory.homEquiv G a = j
  · obtain ⟨a, rfl⟩ := hr
    rw [simplexFace_apply_image, simplexFace_apply_image]
    exact hxy a fun ha => hj (congrArg _ ha)
  · have hr' := not_exists.mp hr
    rw [simplexFace_apply_of_notMem G x j hr', simplexFace_apply_of_notMem G y j hr', zero_mul]

theorem comp_simplexFace_comp (τ : C(Simplex m, ThomSpace q k Y)) (G : ⦋r⦌ₛ ⟶ ⦋m⦌ₛ)
    (F : ⦋s⦌ₛ ⟶ ⦋r⦌ₛ) (x : Simplex s) :
    (τ.comp (simplexFace G)) (simplexFace F x) = τ (simplexFace (F ≫ G) x) :=
  congrArg τ (simplexFace_comp F G x).symm

theorem coordinateVector_comp (τ : C(Simplex m, ThomSpace q k Y)) (G : ⦋r⦌ₛ ⟶ ⦋m⦌ₛ)
    (F : ⦋s⦌ₛ ⟶ ⦋r⦌ₛ) :
    coordinateVector (τ.comp (simplexFace G)) F = coordinateVector τ (F ≫ G) :=
  funext fun _ => congrArg ThomSpace.vector (comp_simplexFace_comp τ G F _)

theorem coordinateProjection_comp (τ : C(Simplex m, ThomSpace q k Y)) (G : ⦋r⦌ₛ ⟶ ⦋m⦌ₛ)
    (F : ⦋s⦌ₛ ⟶ ⦋r⦌ₛ) :
    coordinateProjection (τ.comp (simplexFace G)) F = coordinateProjection τ (F ≫ G) :=
  funext fun _ => congrArg ThomSpace.projection (comp_simplexFace_comp τ G F _)

theorem IsTransverseSimplex.comp {τ : C(Simplex m, ThomSpace q k Y)} (h : IsTransverseSimplex τ)
    (G : ⦋r⦌ₛ ⟶ ⦋m⦌ₛ) : IsTransverseSimplex (τ.comp (simplexFace G)) where
  product := h.product.comp_simplexFace G
  transverse F c hc h0 := by
    rw [coordinateProjection_comp, coordinateVector_comp]
    exact h.transverse (F ≫ G) c hc
      ((congrArg ThomSpace.height (comp_simplexFace_comp τ G F _)).symm.trans h0)

theorem zeroSet_comp (τ : C(Simplex m, ThomSpace q k Y)) (G : ⦋r⦌ₛ ⟶ ⦋m⦌ₛ)
    (F : ⦋s⦌ₛ ⟶ ⦋r⦌ₛ) : zeroSet (τ.comp (simplexFace G)) F = zeroSet τ (F ≫ G) := by
  ext x
  change ThomSpace.height ((τ.comp (simplexFace G)) (simplexFace F x)) = 0 ↔
    ThomSpace.height (τ (simplexFace (F ≫ G) x)) = 0
  rw [comp_simplexFace_comp]

def zeroForward (τ : C(Simplex m, ThomSpace q k Y)) (G : ⦋r⦌ₛ ⟶ ⦋m⦌ₛ) (F : ⦋s⦌ₛ ⟶ ⦋r⦌ₛ) :
    C(zeroSet (τ.comp (simplexFace G)) F, zeroSet τ (F ≫ G)) :=
  ⟨fun x => ⟨x.1, (Set.ext_iff.mp (zeroSet_comp τ G F) x.1).mp x.2⟩,
    continuous_subtype_val.subtype_mk _⟩

def zeroBackward (τ : C(Simplex m, ThomSpace q k Y)) (G : ⦋r⦌ₛ ⟶ ⦋m⦌ₛ) (F : ⦋s⦌ₛ ⟶ ⦋r⦌ₛ) :
    C(zeroSet τ (F ≫ G), zeroSet (τ.comp (simplexFace G)) F) :=
  ⟨fun x => ⟨x.1, (Set.ext_iff.mp (zeroSet_comp τ G F) x.1).mpr x.2⟩,
    continuous_subtype_val.subtype_mk _⟩

theorem zeroLabel_forward (τ : C(Simplex m, ThomSpace q k Y)) (G : ⦋r⦌ₛ ⟶ ⦋m⦌ₛ)
    (F : ⦋s⦌ₛ ⟶ ⦋r⦌ₛ) :
    zeroLabel (τ.comp (simplexFace G)) F = (zeroLabel τ (F ≫ G)).comp (zeroForward τ G F) := by
  ext x
  have h : (τ.comp (simplexFace G)) (simplexFace F x.1) =
      τ (simplexFace (F ≫ G) (zeroForward τ G F x).1) := comp_simplexFace_comp τ G F x.1
  unfold zeroLabel
  simp only [ContinuousMap.coe_mk, ContinuousMap.comp_apply] at h ⊢
  simp only [h]

theorem eqToHom_pathHom_singularEdge {Z Z' : Type} [TopologicalSpace Z] [TopologicalSpace Z']
    {f : C(Z, Y)} {f' : C(Z', Y)} (φ : C(Z, Z')) (hf : f = f'.comp φ) (σ : C(Simplex p, Z))
    (a b : Simplex p)
    (ha : pathObj (f (σ a)) = pathObj (f' (φ (σ a))))
    (hb : pathObj (f (σ b)) = pathObj (f' (φ (σ b)))) :
    eqToHom ha ≫ pathHom (singularEdge f' (φ.comp σ) a b) =
      pathHom (singularEdge f σ a b) ≫ eqToHom hb := by
  subst hf
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  rfl

theorem vertexBoundary_of_val {Z Z' : Set (Simplex s)} (hZ : Z' = Z) (φ : C(Z', Z))
    (hφ : ∀ y, (φ y).1 = y.1) {f : C(Z, Y)} {f' : C(Z', Y)} (hf : f' = f.comp φ)
    {K : ChainComplex (Karoubi (PathMatrix Y)) ℤ}
    (v : ∀ (p : ℕ) (σ : C(Simplex p, Z)),
      pathObj (f (σ (FunctionSimplex.stdSimplex.vertex 0))) ⟶ K.X p)
    (v' : ∀ (p : ℕ) (σ : C(Simplex p, Z')),
      pathObj (f' (σ (FunctionSimplex.stdSimplex.vertex 0))) ⟶ K.X p)
    (hv : ∀ p σ, v' p σ = eqToHom (by rw [hf]; rfl) ≫ v p (φ.comp σ))
    (h : ∀ (p : ℕ) (σ : C(Simplex (p+1), Z)), v (p+1) σ ≫ K.d (p+1 : ℕ) p =
      ∑ i : Fin (p+2), (-1 : ℤ)^i.val •
        (pathHom (singularEdge f σ (FunctionSimplex.stdSimplex.vertex 0)
          (facet i (FunctionSimplex.stdSimplex.vertex 0))) ≫ v p (σ.comp (facet i))))
    (p : ℕ) (σ : C(Simplex (p+1), Z')) : v' (p+1) σ ≫ K.d (p+1 : ℕ) p =
      ∑ i : Fin (p+2), (-1 : ℤ)^i.val •
        (pathHom (singularEdge f' σ (FunctionSimplex.stdSimplex.vertex 0)
          (facet i (FunctionSimplex.stdSimplex.vertex 0))) ≫ v' p (σ.comp (facet i))) := by
  subst hZ
  obtain rfl : φ = ContinuousMap.id _ := ContinuousMap.ext fun y => Subtype.ext (hφ y)
  obtain rfl : f' = f := hf
  obtain rfl : v' = v := funext fun p => funext fun σ => by
    rw [hv p σ]
    exact Category.id_comp _
  exact h p σ

theorem vertexBoundaryZero_of_val {Z Z' : Set (Simplex s)} (φ : C(Z', Z)) {f : C(Z, Y)}
    {f' : C(Z', Y)} {K : ChainComplex (Karoubi (PathMatrix Y)) ℤ}
    (v : ∀ (σ : C(Simplex 0, Z)),
      pathObj (f (σ (FunctionSimplex.stdSimplex.vertex 0))) ⟶ K.X (0 : ℕ))
    (σ : C(Simplex 0, Z'))
    (he : pathObj (f' (σ (FunctionSimplex.stdSimplex.vertex 0))) =
      pathObj (f (φ (σ (FunctionSimplex.stdSimplex.vertex 0)))))
    (h : ∀ σ, v σ ≫ K.d (0 : ℕ) (-1) = 0) :
    (eqToHom he ≫ v (φ.comp σ)) ≫ K.d (0 : ℕ) (-1) = 0 :=
  (Category.assoc _ _ _).trans
    ((congrArg (CategoryStruct.comp (eqToHom he)) (h (φ.comp σ))).trans Limits.comp_zero)

theorem IsCoverModel.of_val {Z Z' : Set (Simplex s)} (hZ : Z' = Z) (φ : C(Z', Z))
    (hφ : ∀ y, (φ y).1 = y.1) {f : C(Z, Y)} {f' : C(Z', Y)} (hf : f' = f.comp φ)
    {K : ChainComplex (Karoubi (PathMatrix Y)) ℤ}
    {v : ∀ (p : ℕ) (σ : C(Simplex p, Z)),
      pathObj (f (σ (FunctionSimplex.stdSimplex.vertex 0))) ⟶ K.X p}
    {v' : ∀ (p : ℕ) (σ : C(Simplex p, Z')),
      pathObj (f' (σ (FunctionSimplex.stdSimplex.vertex 0))) ⟶ K.X p}
    (hv : ∀ p σ, v' p σ = eqToHom (by rw [hf]; rfl) ≫ v p (φ.comp σ))
    (h : IsCoverModel f K v) : IsCoverModel f' K v' := by
  subst hZ
  obtain rfl : φ = ContinuousMap.id _ := ContinuousMap.ext fun y => Subtype.ext (hφ y)
  obtain rfl : f' = f := hf
  obtain rfl : v' = v := funext fun p => funext fun σ => by
    rw [hv p σ]
    exact Category.id_comp _
  exact h

theorem cycleDiagonal_of_val {Z Z' : Set (Simplex s)} (hZ : Z' = Z) (φ : C(Z', Z)) (ψ : C(Z, Z'))
    (hφ : ∀ y, (φ y).1 = y.1) (hψ : ∀ y, (ψ y).1 = y.1) {f : C(Z, Y)} {f' : C(Z', Y)}
    (hf : f' = f.comp φ) {K : ChainComplex (Karoubi (PathMatrix Y)) ℤ}
    {v : ∀ (p : ℕ) (σ : C(Simplex p, Z)),
      pathObj (f (σ (FunctionSimplex.stdSimplex.vertex 0))) ⟶ K.X p}
    {v' : ∀ (p : ℕ) (σ : C(Simplex p, Z')),
      pathObj (f' (σ (FunctionSimplex.stdSimplex.vertex 0))) ⟶ K.X p}
    (hv : ∀ p σ, v' p σ = eqToHom (by rw [hf]; rfl) ≫ v p (φ.comp σ)) (n : ℤ)
    (z : ∀ p : ℕ, Chains ℤ Z p) :
    cycleDiagonal f' K v' n (fun p => push ℤ ψ p (z p)) = cycleDiagonal f K v n z := by
  subst hZ
  obtain rfl : φ = ContinuousMap.id _ := ContinuousMap.ext fun y => Subtype.ext (hφ y)
  obtain rfl : ψ = ContinuousMap.id _ := ContinuousMap.ext fun y => Subtype.ext (hψ y)
  obtain rfl : f' = f := hf
  obtain rfl : v' = v := funext fun p => funext fun σ => by
    rw [hv p σ]
    exact Category.id_comp _
  simp only [push_id]

theorem HasLocalClass.of_val {Z Z' : Set (Simplex s)} (hZ : Z' = Z) (ψ : C(Z', Z))
    (hψ : ∀ y, (ψ y).1 = y.1) (c : Chains ℤ Z' p) (x : Z)
    (e : OpenPartialHomeomorph Z (Fin p → ℝ)) (hx : x ∈ e.source)
    (H : ∀ (x' : Z') (e' : OpenPartialHomeomorph Z' (Fin p → ℝ)) (hx' : x' ∈ e'.source),
      x'.1 = x.1 → e'.target = e.target → (∀ u, (e'.symm u).1 = (e.symm u).1) → e' x' = e x →
      HasLocalClass c x' e' hx') :
    HasLocalClass (push ℤ ψ p c) x e hx := by
  subst hZ
  obtain rfl : ψ = ContinuousMap.id _ := ContinuousMap.ext fun y => Subtype.ext (hψ y)
  rw [push_id]
  exact H x e hx rfl rfl (fun _ => rfl) rfl

namespace TransverseAdSimplex

theorem push_cycle_congr {t : ℕ} (X : TransverseAdSimplex q k Y m) {H H' : ⦋s⦌ₛ ⟶ ⦋m⦌ₛ}
    (h : H = H') {Z : Set (Simplex t)} (ψ : C(zeroSet X.simplex H, Z))
    (ψ' : C(zeroSet X.simplex H', Z))
    (hψ : ∀ (x : zeroSet X.simplex H) (y : zeroSet X.simplex H'), x.1 = y.1 → ψ x = ψ' y) (p : ℕ) :
    push ℤ ψ p (X.cycle H p) = push ℤ ψ' p (X.cycle H' p) := by
  subst h
  obtain rfl : ψ = ψ' := ContinuousMap.ext fun x => hψ x x rfl
  rfl

theorem vertex_natural_of_eq (X : TransverseAdSimplex q k Y m) (H₀ : ⦋r⦌ₛ ⟶ ⦋m⦌ₛ)
    (G : ⦋s⦌ₛ ⟶ ⦋r⦌ₛ) (H : ⦋s⦌ₛ ⟶ ⦋m⦌ₛ) (h : G ≫ H₀ = H)
    (φ : C(zeroSet X.simplex H, zeroSet X.simplex H₀))
    (hφ : ∀ x, (φ x).1 = simplexFace G x.1) (w : Over.mk H ⟶ Over.mk H₀) (hw : w.left = G)
    (σ : C(Simplex p, zeroSet X.simplex H))
    (he : pathObj (zeroLabel X.simplex H₀ (φ (σ (FunctionSimplex.stdSimplex.vertex 0)))) =
      pathObj (zeroLabel X.simplex H (σ (FunctionSimplex.stdSimplex.vertex 0)))) :
    X.vertex H₀ p (φ.comp σ) = eqToHom he ≫ X.vertex H p σ ≫ (X.ad.val.chain.map w).f p := by
  subst h
  obtain rfl : φ = zeroInclusion X.simplex H₀ G :=
    ContinuousMap.ext fun x => Subtype.ext (hφ x)
  obtain rfl : w = Over.homMk G := Over.OverMorphism.ext hw
  exact X.vertex_natural H₀ G p σ

def restrict (G : ⦋r⦌ₛ ⟶ ⦋m⦌ₛ) (X : TransverseAdSimplex q k Y m) :
    TransverseAdSimplex q k Y r where
  simplex := X.simplex.comp (simplexFace G)
  isTransverse := X.isTransverse.comp G
  ad := AdditiveAdjoint.projectiveAdRestriction (pathMatrixAdjoint Y) G X.ad
  cycle F p := push ℤ (zeroBackward X.simplex G F) p (X.cycle (F ≫ G) p)
  cycle_eq_zero F p h := by rw [X.cycle_eq_zero (F ≫ G) p h, map_zero]
  cycle_boundary F p := by
    rw [← push_boundary, X.cycle_boundary (F ≫ G) p, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul, push_comp, push_comp]
    refine congrArg _ (X.push_cycle_congr (Category.assoc _ _ _).symm _ _ (fun x y hxy => ?_) p)
    exact Subtype.ext (congrArg (simplexFace (facetMorphism i)) hxy)
  cycle_oriented F x e t hx h := by
    rw [← map_zsmul]
    refine HasLocalClass.of_val (zeroSet_comp X.simplex G F).symm _ (fun _ => rfl) _ _ _ _
      fun x' e' hx' hxx htarget hsymm happly => ?_
    have hcoords : (fun u => simplexCoordinates (e'.symm u).1) =
        (fun u => simplexCoordinates (e.symm u).1) := funext fun u => by rw [hsymm]
    have hpos : IsSignedParametrization X.simplex (F ≫ G) x' e' t := by
      refine ⟨hx', ?_, fun A hA => ?_⟩
      · rw [hcoords, htarget]
        exact h.2.1
      · rw [hcoords, happly, hxx, ← coordinateVector_comp]
        obtain ⟨y, hy⟩ := hA
        exact h.2.2 A ⟨y, (comp_simplexFace_comp X.simplex G F x.1).trans (hxx ▸ hy)⟩
    exact X.cycle_oriented (F ≫ G) x' e' t (hxx ▸ hx) hpos
  vertex F p σ :=
    eqToHom (congrArg pathObj (DFunLike.congr_fun (zeroLabel_forward X.simplex G F) _)) ≫
      X.vertex (F ≫ G) p ((zeroForward X.simplex G F).comp σ)
  vertex_boundary F p σ :=
    vertexBoundary_of_val (zeroSet_comp X.simplex G F) (zeroForward X.simplex G F) (fun _ => rfl)
      (zeroLabel_forward X.simplex G F) (K := X.ad.val.chain.obj (Over.mk (F ≫ G)))
      (X.vertex (F ≫ G))
      (fun p σ =>
        eqToHom (congrArg pathObj (DFunLike.congr_fun (zeroLabel_forward X.simplex G F) _)) ≫
          X.vertex (F ≫ G) p ((zeroForward X.simplex G F).comp σ))
      (fun _ _ => rfl) (X.vertex_boundary (F ≫ G)) p σ
  vertex_boundary_zero F σ :=
    vertexBoundaryZero_of_val (zeroForward X.simplex G F)
      (K := X.ad.val.chain.obj (Over.mk (F ≫ G))) (X.vertex (F ≫ G) 0) σ _
      (X.vertex_boundary_zero (F ≫ G))
  vertex_natural F G' p σ := by
    have h := X.vertex_natural_of_eq (F ≫ G) G' ((G' ≫ F) ≫ G) (Category.assoc _ _ _).symm
      ((zeroForward X.simplex G F).comp ((zeroInclusion (X.simplex.comp (simplexFace G)) F G').comp
        (zeroBackward X.simplex G (G' ≫ F)))) (fun _ => rfl)
      ((Over.map G).map (Over.homMk G' : Over.mk (G' ≫ F) ⟶ Over.mk F)) rfl
      ((zeroForward X.simplex G (G' ≫ F)).comp σ)
      (congrArg pathObj (((DFunLike.congr_fun (zeroLabel_forward X.simplex G F) _).symm.trans
        (zeroLabel_zeroInclusion (X.simplex.comp (simplexFace G)) F G' _)).trans
        (DFunLike.congr_fun (zeroLabel_forward X.simplex G (G' ≫ F)) _)))
    refine (congrArg (CategoryStruct.comp (eqToHom _)) h).trans ?_
    refine (eqToHom_trans_assoc _ _ _).trans ?_
    refine Eq.trans ?_ (congrArg (CategoryStruct.comp (eqToHom _)) (Category.assoc _ _ _)).symm
    exact (eqToHom_trans_assoc _ _ _).symm
  cover_model F :=
    IsCoverModel.of_val (zeroSet_comp X.simplex G F) (zeroForward X.simplex G F) (fun _ => rfl)
      (zeroLabel_forward X.simplex G F) (K := X.ad.val.chain.obj (Over.mk (F ≫ G)))
      (v := X.vertex (F ≫ G))
      (v' := fun p σ =>
        eqToHom (congrArg pathObj (DFunLike.congr_fun (zeroLabel_forward X.simplex G F) _)) ≫
          X.vertex (F ≫ G) p ((zeroForward X.simplex G F).comp σ))
      (fun _ _ => rfl) (X.cover_model (F ≫ G))
  chain_negative F j hj := X.chain_negative (F ≫ G) j hj
  ad_pairing {t} F :=
    (X.ad_pairing (F ≫ G)).trans (congrArg
      (fun a => (AdditiveAdjoint.averageGradedPairing (pathMatrixAdjoint Y)
        (AdditiveAdjoint.karoubiComplexUniqueHalf (C := PathMatrix Y))
        (X.ad.val.chain.obj (Over.mk (F ≫ G))) ((t : ℤ) - k) a, 0))
      (cycleDiagonal_of_val (zeroSet_comp X.simplex G F) (zeroForward X.simplex G F)
        (zeroBackward X.simplex G F) (fun _ => rfl) (fun _ => rfl)
        (zeroLabel_forward X.simplex G F) (K := X.ad.val.chain.obj (Over.mk (F ≫ G)))
        (v := X.vertex (F ≫ G))
        (v' := fun p σ =>
          eqToHom (congrArg pathObj (DFunLike.congr_fun (zeroLabel_forward X.simplex G F) _)) ≫
            X.vertex (F ≫ G) p ((zeroForward X.simplex G F).comp σ))
        (fun _ _ => rfl) ((t : ℤ) - k) (X.cycle (F ≫ G))).symm)

theorem heq_push_of_val {Z Z' : Set (Simplex s)} (hZ : Z = Z') (φ : C(Z, Z'))
    (hφ : ∀ y, (φ y).1 = y.1) (c : Chains ℤ Z p) : HEq (push ℤ φ p c) c := by
  subst hZ
  obtain rfl : φ = ContinuousMap.id _ := ContinuousMap.ext fun y => Subtype.ext (hφ y)
  rw [push_id]

theorem heq_vertex {X : TransverseAdSimplex q k Y m} (F : ⦋s⦌ₛ ⟶ ⦋m⦌ₛ) (p : ℕ)
    {σ σ' : C(Simplex p, zeroSet X.simplex F)} (h : σ = σ') : HEq (X.vertex F p σ) (X.vertex F p σ') := by
  subst h
  rfl

theorem ext {X X' : TransverseAdSimplex q k Y m} (hsimplex : X.simplex = X'.simplex)
    (had : X.ad = X'.ad)
    (hcycle : ∀ (r : ℕ) (F : ⦋r⦌ₛ ⟶ ⦋m⦌ₛ) (p : ℕ), HEq (X.cycle F p) (X'.cycle F p))
    (hvertex : ∀ (r : ℕ) (F : ⦋r⦌ₛ ⟶ ⦋m⦌ₛ) (p : ℕ), HEq (X.vertex F p) (X'.vertex F p)) :
    X = X' := by
  cases X
  cases X'
  subst hsimplex
  subst had
  simp only at hcycle hvertex
  congr
  · funext r F p
    exact eq_of_heq (hcycle r F p)
  · funext r F p
    exact eq_of_heq (hvertex r F p)

theorem cycle_heq (X : TransverseAdSimplex q k Y m) {H H' : ⦋s⦌ₛ ⟶ ⦋m⦌ₛ} (h : H = H') (p : ℕ) :
    HEq (X.cycle H p) (X.cycle H' p) := by
  subst h
  rfl

theorem vertex_heq (X : TransverseAdSimplex q k Y m) {H H' : ⦋s⦌ₛ ⟶ ⦋m⦌ₛ} (h : H = H') (p : ℕ) :
    HEq (X.vertex H p) (X.vertex H' p) := by
  subst h
  rfl

theorem hfunext_vertex {Z Z' : Set (Simplex s)} (hZ : Z' = Z) (φ : C(Z', Z))
    (hφ : ∀ y, (φ y).1 = y.1) {f : C(Z, Y)} {f' : C(Z', Y)} (hf : f' = f.comp φ)
    {X : ℕ → Karoubi (PathMatrix Y)}
    (v : ∀ σ : C(Simplex p, Z), pathObj (f (σ (FunctionSimplex.stdSimplex.vertex 0))) ⟶ X p)
    (v' : ∀ σ : C(Simplex p, Z'), pathObj (f' (σ (FunctionSimplex.stdSimplex.vertex 0))) ⟶ X p)
    (hv : ∀ σ, v' σ = eqToHom (by rw [hf]; rfl) ≫ v (φ.comp σ)) : HEq v' v := by
  subst hZ
  obtain rfl : φ = ContinuousMap.id _ := ContinuousMap.ext fun y => Subtype.ext (hφ y)
  obtain rfl : f' = f := hf
  refine heq_of_eq (funext fun σ => ?_)
  rw [hv σ]
  exact Category.id_comp _

theorem restrict_cycle_heq (G : ⦋r⦌ₛ ⟶ ⦋m⦌ₛ) (X : TransverseAdSimplex q k Y m)
    (F : ⦋s⦌ₛ ⟶ ⦋r⦌ₛ) (p : ℕ) : HEq ((X.restrict G).cycle F p) (X.cycle (F ≫ G) p) :=
  heq_push_of_val (zeroSet_comp X.simplex G F).symm (zeroBackward X.simplex G F) (fun _ => rfl) _

theorem restrict_vertex_heq (G : ⦋r⦌ₛ ⟶ ⦋m⦌ₛ) (X : TransverseAdSimplex q k Y m)
    (F : ⦋s⦌ₛ ⟶ ⦋r⦌ₛ) (p : ℕ) : HEq ((X.restrict G).vertex F p) (X.vertex (F ≫ G) p) :=
  hfunext_vertex (zeroSet_comp X.simplex G F) (zeroForward X.simplex G F) (fun _ => rfl)
    (zeroLabel_forward X.simplex G F) (X := fun j => (X.ad.val.chain.obj (Over.mk (F ≫ G))).X j)
    (X.vertex (F ≫ G) p) ((X.restrict G).vertex F p) (fun _ => rfl)

theorem restrict_id (X : TransverseAdSimplex q k Y m) : X.restrict (𝟙 ⦋m⦌ₛ) = X := by
  have hs : (X.restrict (𝟙 ⦋m⦌ₛ)).simplex = X.simplex :=
    ContinuousMap.ext fun x => congrArg X.simplex (simplexFace_id x)
  have had : (X.restrict (𝟙 ⦋m⦌ₛ)).ad = X.ad :=
    show AdditiveAdjoint.projectiveAdRestriction (pathMatrixAdjoint Y) (𝟙 ⦋m⦌ₛ) X.ad = X.ad from
      ConcreteCategory.congr_hom
        ((AdditiveAdjoint.projectiveCobordismLevel (pathMatrixAdjoint Y) (k : ℤ)).map_id
          (Opposite.op ⦋m⦌ₛ)) X.ad
  exact ext hs had
    (fun _ F p => (restrict_cycle_heq (𝟙 _) X F p).trans (X.cycle_heq (Category.comp_id F) p))
    (fun _ F p => (restrict_vertex_heq (𝟙 _) X F p).trans (X.vertex_heq (Category.comp_id F) p))

theorem restrict_comp (G : ⦋r⦌ₛ ⟶ ⦋m⦌ₛ) (H : ⦋s⦌ₛ ⟶ ⦋r⦌ₛ) (X : TransverseAdSimplex q k Y m) :
    X.restrict (H ≫ G) = (X.restrict G).restrict H := by
  have hs : (X.restrict (H ≫ G)).simplex = ((X.restrict G).restrict H).simplex :=
    ContinuousMap.ext fun x => by
      change X.simplex (simplexFace (H ≫ G) x) = X.simplex (simplexFace G (simplexFace H x))
      rw [simplexFace_comp]
  have had : (X.restrict (H ≫ G)).ad = ((X.restrict G).restrict H).ad :=
    show AdditiveAdjoint.projectiveAdRestriction (pathMatrixAdjoint Y) (H ≫ G) X.ad =
        AdditiveAdjoint.projectiveAdRestriction (pathMatrixAdjoint Y) H
          (AdditiveAdjoint.projectiveAdRestriction (pathMatrixAdjoint Y) G X.ad) from
      ConcreteCategory.congr_hom
        ((AdditiveAdjoint.projectiveCobordismLevel (pathMatrixAdjoint Y) (k : ℤ)).map_comp
          G.op H.op) X.ad
  exact ext hs had
    (fun _ F p => (restrict_cycle_heq (H ≫ G) X F p).trans
      ((X.cycle_heq (Category.assoc F H G).symm p).trans
        ((restrict_cycle_heq H (X.restrict G) F p).trans
          (restrict_cycle_heq G X (F ≫ H) p)).symm))
    (fun _ F p => (restrict_vertex_heq (H ≫ G) X F p).trans
      ((X.vertex_heq (Category.assoc F H G).symm p).trans
        ((restrict_vertex_heq H (X.restrict G) F p).trans
          (restrict_vertex_heq G X (F ≫ H) p)).symm))

def lengthHom {S T : SemiSimplexCategory} (G : S ⟶ T) : ⦋S.len⦌ₛ ⟶ ⦋T.len⦌ₛ :=
  SemiSimplexCategory.homEquiv.symm (SemiSimplexCategory.homEquiv G)

theorem lengthHom_id (S : SemiSimplexCategory) : lengthHom (𝟙 S) = 𝟙 ⦋S.len⦌ₛ := by
  refine SemiSimplexCategory.homEquiv.injective ?_
  rw [lengthHom, Equiv.apply_symm_apply]

theorem lengthHom_comp {S T U : SemiSimplexCategory} (G : S ⟶ T) (H : T ⟶ U) :
    lengthHom (G ≫ H) = lengthHom G ≫ lengthHom H := by
  refine SemiSimplexCategory.homEquiv.injective ?_
  rw [lengthHom, Equiv.apply_symm_apply]
  rfl

attribute [local irreducible] restrict lengthHom in
def level (q k : ℕ) (Y : Type) [TopologicalSpace Y] : SemiSimplexCategoryᵒᵖ ⥤ Type 1 where
  obj S := TransverseAdSimplex q k Y S.unop.len
  map G := TypeCat.ofHom (TransverseAdSimplex.restrict (lengthHom G.unop))
  map_id S := ConcreteCategory.hom_ext _ _ fun X =>
    (congrArg (fun H => TransverseAdSimplex.restrict H X) (lengthHom_id S.unop)).trans
      (TransverseAdSimplex.restrict_id X)
  map_comp G H := ConcreteCategory.hom_ext _ _ fun X =>
    (congrArg (fun F => TransverseAdSimplex.restrict F X) (lengthHom_comp H.unop G.unop)).trans
      (TransverseAdSimplex.restrict_comp (lengthHom G.unop) (lengthHom H.unop) X)

end TransverseAdSimplex

end Novikov
