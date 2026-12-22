module

public import Novikov.WallSurgery.Tori.Normal.SphereProduct
public import Novikov.WallSurgery.Tori.Normal.ClassifyingRetract
public import Novikov.WallSurgery.Tori.Normal.DoubleLemmas
public import Novikov.HomotopySphere.Framed.Obstruction.Pontryagin
public import Novikov.NovikovTheorem
public import Novikov.HirzebruchTriangular
public import Novikov.DisjointCoverCohomology
public import Novikov.SingularCohomologyKunneth
public import Novikov.SingularCrossProductAlgebra
public import Novikov.EuclideanPuncturedHomology

@[expose] public section

noncomputable section

open CategoryTheory Set Function Matrix
open Novikov.PontryaginDef
open scoped Manifold ContDiff TensorProduct

namespace Novikov.WallSurgery.Tori

open SmoothCobordism (HandleSphere)

def southSlice (k n : ℕ) : C(Torus n, SphereProduct k n) :=
  ⟨fun t => (t, stereoSpherePoint true 0), continuous_id.prodMk continuous_const⟩

theorem cohomologyMap_comp {X Y Z : TopCat.{0}} (f : X ⟶ Y) (g : Y ⟶ Z) (j : ℕ)
    (x : rationalCohomology Z j) :
    rationalCohomologyMap (f ≫ g) j x = rationalCohomologyMap f j (rationalCohomologyMap g j x) := by
  refine LinearMap.ext fun z => ?_
  change x (rationalHomologyMap (f ≫ g) j z) =
    x (rationalHomologyMap g j (rationalHomologyMap f j z))
  rw [rationalHomologyMap_comp]
  rfl

theorem cohomologyMap_id (X : TopCat.{0}) (j : ℕ) (x : rationalCohomology X j) :
    rationalCohomologyMap (𝟙 X) j x = x := by
  refine LinearMap.ext fun z => ?_
  change x (rationalHomologyMap (𝟙 X) j z) = x z
  rw [rationalHomologyMap_id]
  rfl

theorem eq_zero_of_dim_lt {d p : ℕ} (M : ClosedOrientedManifold.{0} d) (hp : d < p)
    (a : rationalCohomology M.space p) : a = 0 := by
  have : Subsingleton (rationalHomology M.space p) := by
    let := M.compactPoincareDuality.2.1 p hp
    infer_instance
  exact LinearMap.ext fun z => by rw [Subsingleton.elim z 0, map_zero, map_zero]

theorem cup_zero_left (X : TopCat.{0}) (p q r : ℕ) (h : p + q = r) (b : rationalCohomology X q) :
    rationalCupProduct X p q r h 0 b = 0 := by
  rw [← zero_smul ℚ (0 : rationalCohomology X p), rationalCupProduct_smul_left, zero_smul]

theorem cup_zero_right (X : TopCat.{0}) (p q r : ℕ) (h : p + q = r) (a : rationalCohomology X p) :
    rationalCupProduct X p q r h a 0 = 0 := by
  rw [← zero_smul ℚ (0 : rationalCohomology X q), rationalCupProduct_smul_right, zero_smul]

theorem hirzebruch_congr_low (X : TopCat.{0}) (n k : ℕ)
    (p q : ∀ i : Fin n, rationalCohomology X (4*(i.val+1)))
    (h : ∀ i : Fin n, i.val < k → p i = q i) :
    hirzebruchClassFromPontryagin X n k p = hirzebruchClassFromPontryagin X n k q := by
  unfold hirzebruchClassFromPontryagin characteristicClassOfPolynomial
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [characteristicCupMonomial_congr_on_support X p q d.1 (List.finRange n) fun i hi => h i ?_]
  have hw := hirzebruchLPolynomial_weightedHomogeneous n k (MvPolynomial.mem_support_iff.mp d.2)
  have hi0 : d.1 i ≠ 0 := Finsupp.mem_support_iff.mp hi
  have hle : i.val + 1 ≤ Finsupp.weight (fun i : Fin n => i.val + 1) d.1 :=
    Finsupp.le_weight_of_ne_zero' (fun i : Fin n => i.val + 1) hi0
  rw [hw] at hle
  omega

theorem hirzebruch_zero (X : TopCat.{0}) (n j : ℕ) :
    hirzebruchClassFromPontryagin X n (j+1) (fun _ => 0) = 0 := by
  let c : X ⟶ (torusManifold 0).space := TopCat.ofHom (ContinuousMap.const X (fun _ => 0))
  have h : hirzebruchClassFromPontryagin X n (j+1) (fun _ => 0) =
      hirzebruchClassFromPontryagin X n (j+1) (fun i => rationalCohomologyMap c (4*(i.val+1)) 0) := by
    congr 1
  rw [h, ← hirzebruchClassFromPontryagin_pullback c,
    eq_zero_of_dim_lt (torusManifold 0) (by omega)
      (hirzebruchClassFromPontryagin (torusManifold 0).space n (j+1) fun _ => 0), map_zero]

theorem isSmoothRationalPontryagin_sphereProduct (k n j : ℕ)
    (c : LinearStableCochain (4*(j+1))) (hc : IsLinearStableCocycle c)
    (hn : LinearNormalizedPontryagin j c) :
    IsSmoothRationalPontryagin (sphereProductOriented k n) j 0 := by
  refine ⟨c, hc, hn, ?_⟩
  let L : (EuclideanSpace ℝ (Fin (k+1)) × (Fin n → ℝ)) ≃L[ℝ] (Fin (k+n+1) → ℝ) :=
    ContinuousLinearEquiv.ofFinrankEq (by
      rw [Module.finrank_prod, finrank_euclideanSpace_fin, Module.finrank_fin_fun,
        Module.finrank_fin_fun]
      omega)
  let D : (x : SphereProduct k n) → ((Fin (k+n) → ℝ) × (Fin 1 → ℝ)) →L[ℝ] (Fin (k+n+1) → ℝ) :=
    fun x => (L : (EuclideanSpace ℝ (Fin (k+1)) × (Fin n → ℝ)) →L[ℝ] (Fin (k+n+1) → ℝ)).comp
      (((sphereDeriv x).comp (ContinuousLinearMap.fst ℝ _ _) +
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0).comp
            (ContinuousLinearMap.snd ℝ _ _)).smulRight (sphereAmbient x)).prod
        ((torusDeriv x).comp (ContinuousLinearMap.fst ℝ _ _)))
  have hi : ∀ x, Injective (D x) := by
    intro x
    refine (injective_iff_map_eq_zero _).2 fun p hp => ?_
    have h : ((sphereDeriv x p.1 + p.2 0 • sphereAmbient x, torusDeriv x p.1) :
        EuclideanSpace ℝ (Fin (k+1)) × (Fin n → ℝ)) = 0 :=
      (map_eq_zero_iff L L.injective).1 hp
    have h₁ : sphereDeriv x p.1 + p.2 0 • sphereAmbient x = 0 := congrArg Prod.fst h
    have h₂ : torusDeriv x p.1 = 0 := congrArg Prod.snd h
    have hs : ‖sphereAmbient x‖ = 1 := mem_sphere_zero_iff_norm.1 x.2.2
    have h₃ : p.2 0 = 0 := by
      have h₄ := congrArg (inner ℝ (sphereAmbient x)) h₁
      rwa [inner_add_right, inner_sphereAmbient_sphereDeriv, zero_add, inner_smul_right,
        real_inner_self_eq_norm_sq, hs, one_pow, mul_one, inner_zero_right] at h₄
    have h₅ : sphereDeriv x p.1 = 0 := by rwa [h₃, zero_smul, add_zero] at h₁
    refine Prod.ext (isManifold_tangent_injective x p.1 h₅ h₂) (funext fun i => ?_)
    rw [Subsingleton.elim i 0]
    exact h₃
  have hP (Y : Type) [TopologicalSpace Y] :
      IsProjField (k+n+1) (fun _ : Y => (1 : Matrix (Fin (k+n+1)) (Fin (k+n+1)) ℝ)) :=
    ⟨continuous_const, fun _ => transpose_one, fun _ => Matrix.one_mul 1,
      fun _ => by rw [trace_one, Fintype.card_fin]⟩
  have ha : IsFrameClass (X := SphereProduct k n) (d := k+n+1)
      (fun _ => (1 : Matrix (Fin (k+n+1)) (Fin (k+n+1)) ℝ)) c 0 := by
    obtain ⟨b, hb⟩ := exists_isFrameClass (c := c) (hP (Torus 0))
    have hb0 : b = 0 := eq_zero_of_dim_lt (torusManifold 0) (by omega) b
    have h := hb.comp (ContinuousMap.const (SphereProduct k n) (fun _ => 0 : Torus 0))
    rwa [hb0, map_zero] at h
  refine isSmoothTangentPullback_of_isFrameClass (d := k+n) (r := 1) (j := 4*j+3)
    (sphereProductOriented k n) (isSmoothAtlas_sphereProductOriented k n) D ?_ hi
    (fun _ => 1) (hP (SphereProduct k n)) (fun _ _ => Matrix.one_mulVec _) hc ha
  change ∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, Fin (k+n) → ℝ) ∞ (SphereProduct k n),
    ∀ (v : Fin (k+n) → ℝ) (w : Fin 1 → ℝ), ContinuousOn (fun x => D x
      (mfderiv 𝓘(ℝ, Fin (k+n) → ℝ) 𝓘(ℝ, Fin (k+n) → ℝ) φ.symm (φ x) v, w)) φ.source
  intro φ hφ v w
  have hψ : ContMDiffOn 𝓘(ℝ, Fin (k+n) → ℝ) 𝓘(ℝ, Fin (k+n) → ℝ) ∞ φ.symm φ.target :=
    contMDiffOn_symm_of_mem_maximalAtlas hφ
  have hs := (continuousOn_sphereDeriv φ.open_target hψ v).comp φ.continuousOn
    fun x hx => φ.map_source hx
  have ht := (continuousOn_torusDeriv φ.open_target hψ v).comp φ.continuousOn
    fun x hx => φ.map_source hx
  have ha : Continuous fun x : SphereProduct k n => sphereAmbient x :=
    contMDiff_sphereAmbient.continuous
  refine (L.continuous.comp_continuousOn
    ((hs.add ((continuousOn_const (c := w 0)).smul ha.continuousOn)).prodMk ht)).congr
      fun x hx => ?_
  let m : Fin (k+n) → ℝ :=
    mfderiv 𝓘(ℝ, Fin (k+n) → ℝ) 𝓘(ℝ, Fin (k+n) → ℝ) φ.symm (φ x) v
  exact congrArg (fun y => L (sphereDeriv y m + w 0 • sphereAmbient x, torusDeriv y m))
    (φ.left_inv hx).symm

def crossMap {k n : ℕ} (v : rationalCohomology (TopCat.of (HandleSphere (k+1))) k) (q : ℕ)
    (h : k ≤ q) : rationalCohomology (TopCat.of (Torus n)) (q - k) →ₗ[ℚ]
      rationalCohomology (topologicalProduct (TopCat.of (Torus n))
        (TopCat.of (HandleSphere (k+1)))) q where
  toFun b := rationalCrossProductAt (TopCat.of (Torus n)) (TopCat.of (HandleSphere (k+1)))
    (q - k) k q (by omega) b v
  map_add' a b := by
    unfold rationalCrossProductAt
    rw [map_add, rationalCupProduct_add_left]
  map_smul' t a := by
    unfold rationalCrossProductAt
    rw [map_smul, rationalCupProduct_smul_left]
    rfl

end Novikov.WallSurgery.Tori
