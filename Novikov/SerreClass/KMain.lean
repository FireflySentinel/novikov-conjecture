module

public import Novikov.SerreClass.KReal
public import Novikov.SerreClass.BottElement
public import Novikov.SerreClass.GrassmannPontryagin
public import Novikov.SerreClass.PlaneStable
public import Novikov.SerreClass.LoopClass
public import Novikov.SerreClass.Projection.Whitney
public import Novikov.SerreClass.Projection.Stabilize
public import Novikov.LinearClassifying

@[expose] public section

noncomputable section

open Matrix Set Function Topology CategoryTheory AlgebraicTopology Novikov.PontryaginDef
open Novikov.HomotopySphere
open scoped Topology Topology.Homotopy unitInterval

namespace Novikov.Serre

open VectorK

theorem exists_rotation_frame {q k : ℕ} (hk : k < q) (A B : Frame q k) :
    ∃ R : SO q, R.1 * A.1 = B.1 := by
  have isometry : ∀ C : Frame q k, ∀ w : EuclideanSpace ℝ (Fin k),
      ‖toEuclideanLin C.1 w‖ = ‖w‖ := by
    intro C w
    have h : inner ℝ (toEuclideanLin C.1 w) (toEuclideanLin C.1 w) = inner ℝ w w := by
      rw [EuclideanSpace.inner_eq_star_dotProduct,EuclideanSpace.inner_eq_star_dotProduct,
        ofLp_toLpLin,toLin'_apply,star_trivial,star_trivial,dotProduct_mulVec,vecMul_mulVec,
        C.2,vecMul_one]
    rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at h
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h
  let fa : EuclideanSpace ℝ (Fin k) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin q) :=
    ⟨toEuclideanLin A.1,isometry A⟩
  let fb : EuclideanSpace ℝ (Fin k) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin q) :=
    ⟨toEuclideanLin B.1,isometry B⟩
  let L : LinearMap.range fa.toLinearMap →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin q) :=
    fb.comp fa.equivRange.symm.toLinearIsometry
  set M : Matrix (Fin q) (Fin q) ℝ := toEuclideanLin.symm L.extend.toLinearMap with hM
  have apply : ∀ w, toEuclideanLin M w = L.extend w := by
    intro w
    rw [hM,LinearEquiv.apply_symm_apply]
    rfl
  have carry : M * A.1 = B.1 := by
    apply toEuclideanLin.injective
    refine LinearMap.ext fun w => ?_
    rw [toLpLin_mul 2 2 2,LinearMap.comp_apply,apply]
    have h := L.extend_apply ⟨fa w,⟨w,rfl⟩⟩
    change L.extend (fa w) = fb w
    rw [h]
    change fb (fa.equivRange.symm ⟨fa w,_⟩) = fb w
    refine congrArg fb (fa.equivRange.symm_apply_eq.mpr ?_)
    rfl
  have orth : Mᵀ * M = 1 := by
    apply toEuclideanLin.injective
    refine LinearMap.ext fun w => ?_
    refine ext_inner_right ℝ fun z => ?_
    rw [toLpLin_mul 2 2 2,LinearMap.comp_apply,
      show Mᵀ = Mᴴ from (conjTranspose_eq_transpose_of_trivial M).symm,
      toEuclideanLin_conjTranspose_eq_adjoint,LinearMap.adjoint_inner_left,apply,apply,
      toLpLin_one,LinearMap.id_apply]
    exact L.extend.inner_map_map w z
  have dsq : M.det * M.det = 1 := by
    have h := congrArg det orth
    rwa [det_mul,det_transpose,det_one] at h
  have mem : ∀ N : Matrix (Fin q) (Fin q) ℝ, Nᵀ * N = 1 → N.det = 1 →
      N ∈ specialOrthogonalGroup (Fin q) ℝ := fun N h d =>
    mem_specialOrthogonalGroup_iff.mpr ⟨(mem_orthogonalGroup_iff' (Fin q) ℝ).mpr h,d⟩
  rcases mul_self_eq_one_iff.mp dsq with d | d
  · exact ⟨⟨M,mem M orth d⟩,carry⟩
  obtain ⟨v,v0,hv⟩ : ∃ v : Fin q → ℝ, v ≠ 0 ∧ v ᵥ* B.1 = 0 := by
    have small : Module.finrank ℝ (Fin k → ℝ) < Module.finrank ℝ (Fin q → ℝ) := by
      rw [Module.finrank_fin_fun,Module.finrank_fin_fun]
      exact hk
    have ne := LinearMap.ker_ne_bot_of_finrank_lt (f := toLin' B.1ᵀ) small
    obtain ⟨v,hv,v0⟩ := (Submodule.ne_bot_iff _).mp ne
    refine ⟨v,v0,?_⟩
    rw [LinearMap.mem_ker,toLin'_apply,mulVec_transpose] at hv
    exact hv
  have vv : v ⬝ᵥ v ≠ 0 := fun c => v0 (dotProduct_self_eq_zero.mp c)
  refine ⟨⟨reflectionMatrix v * M,mem _ ?_ ?_⟩,?_⟩
  · rw [transpose_mul,transpose_reflectionMatrix,Matrix.mul_assoc,
      ← Matrix.mul_assoc (reflectionMatrix v),reflectionMatrix_mul_self vv,Matrix.one_mul,orth]
  · rw [det_mul,det_reflectionMatrix vv,d]
    norm_num
  · change reflectionMatrix v * M * A.1 = B.1
    rw [Matrix.mul_assoc,carry,reflectionMatrix,Matrix.sub_mul,Matrix.one_mul,Matrix.smul_mul,
      vecMulVec_mul,hv]
    have zero : vecMulVec v (0 : Fin k → ℝ) = 0 :=
      Matrix.ext fun i j => mul_zero (v i)
    rw [zero,smul_zero,sub_zero]

theorem exists_based_homotopic {Z : Type*} [TopologicalSpace Z] {q k : ℕ} (hk : k < q)
    (g : C(Z, OrientedPlane q k)) (z : Z) (V : OrientedPlane q k) :
    ∃ g' : C(Z, OrientedPlane q k), g.Homotopic g' ∧ g' z = V := by
  cases q with
  | zero => omega
  | succ q => ?_
  obtain ⟨A,hA⟩ := Quotient.mk_surjective (g z)
  obtain ⟨B,hB⟩ := Quotient.mk_surjective V
  obtain ⟨R,hR⟩ := exists_rotation_frame hk A B
  have := pathConnectedSpace_specialOrthogonal (q+1)
  obtain ⟨γ⟩ := PathConnectedSpace.joined (1 : SO (q+1)) R
  refine ⟨(rotatePlane q k).comp (ContinuousMap.prodMk (ContinuousMap.const Z R) g),
    ⟨{ toContinuousMap := (rotatePlane q k).comp
        (ContinuousMap.prodMk (γ.toContinuousMap.comp ContinuousMap.fst)
          (g.comp ContinuousMap.snd))
       map_zero_left := fun w => ?_
       map_one_left := fun w => ?_ }⟩,?_⟩
  · change rotatePlane q k (γ 0,g w) = g w
    rw [γ.source,rotatePlane_one]
  · change rotatePlane q k (γ 1,g w) = rotatePlane q k (R,g w)
    rw [γ.target]
  · change rotatePlane q k (R,g z) = V
    rw [← hA,← hB]
    exact congrArg (Quotient.mk _) (Subtype.ext hR)

end Novikov.Serre

namespace Novikov.HomotopySphere

open Novikov.Serre Novikov.Serre.VectorK

theorem isOfFinOrder_of_pontryagin_eq_zero {k d n : ℕ} [NeZero n] (hn : 2 ≤ n)
    (hk : n+1 < k) (hd : n+1 < d) (f : C(OnePoint (Fin n → ℝ), OrientedPlane (k+d) k))
    (h : ∀ j : ℕ, 4*(j+1) = n → ∀ c : LinearStableCochain (4*(j+1)),
      IsLinearStableCocycle c → LinearNormalizedPontryagin j c →
        rationalCohomologyMap (TopCat.ofHom f) (4*(j+1))
          (planeTangentClass (q := k+d) (k := k) (d := d) rfl c) = 0) :
    IsOfFinOrder (sphereClass f) := by
  by_cases h4 : 4 ∣ n
  swap
  · exact isOfFinOrder_sphereClass_of_not_dvd hn hk hd h4 f
  obtain ⟨i,hi⟩ : ∃ i, n = 4*(i+1) := by
    obtain ⟨m,hm⟩ := h4
    exact ⟨m-1,by omega⟩
  choose c hc hcn using exists_linearNormalizedPontryagin
  set p := planeTangentClass (q := k+d) (k := k) (d := d) rfl (c i) with hp
  obtain ⟨g0,hg0⟩ : ∃ g : C(OnePoint (Fin n → ℝ), OrientedPlane (k+d) k),
      rationalCohomologyMap (TopCat.ofHom g) (4*(i+1)) p ≠ 0 := by
    subst hi
    have e : 4*(i+1) = 4*(i+1) := rfl
    obtain ⟨g,hg⟩ := exists_grassmann_sphere_pontryagin_ne_zero (k := k) (d := d) (m := i+1)
      (by omega) hk hd
    exact ⟨g,hg i rfl (c i) (hc i) (hcn i)⟩
  set V := f OnePoint.infty with hV
  obtain ⟨g,hom,gV⟩ := exists_based_homotopic (by omega : k < k+d) g0 OnePoint.infty V
  have hg : rationalCohomologyMap (TopCat.ofHom g) (4*(i+1)) p ≠ 0 := by
    rwa [← cohomologyMap_homotopic hom]
  have hf : rationalCohomologyMap (TopCat.ofHom f) (4*(i+1)) p = 0 :=
    h i hi.symm (c i) (hc i) (hcn i)
  obtain ⟨m,rfl⟩ : ∃ m, n = m+1 := ⟨n-1,by omega⟩
  set χ : π_ (m+1) (OrientedPlane (k+d) k) V →
      rationalCohomology (TopCat.of (OnePoint (Fin (m+1) → ℝ))) (4*(i+1)) :=
    loopClass m (4*(i+1)) p with hχ
  have χrep : ∀ (F : C(OnePoint (Fin (m+1) → ℝ), OrientedPlane (k+d) k))
      (a : Ω^ (Fin (m+1)) (OrientedPlane (k+d) k) V),
      (∀ t, F (cubeCollapse (m+1) t) = a t) →
      χ (Quotient.mk _ a) = rationalCohomologyMap (TopCat.ofHom F) (4*(i+1)) p :=
    fun F a ha => loopClass_mk m (4*(i+1)) p F a ha
  have χadd : ∀ a b, χ (a * b) = χ a + χ b :=
    fun a b => loopClass_mul (d := d) rfl c hc hcn hi.symm V a b
  let χh : π_ (m+1) (OrientedPlane (k+d) k) V →*
      Multiplicative (rationalCohomology (TopCat.of (OnePoint (Fin (m+1) → ℝ))) (4*(i+1))) :=
    MonoidHom.mk' (fun a => Multiplicative.ofAdd (χ a)) fun a b =>
      congrArg Multiplicative.ofAdd (χadd a b)
  have χtorsion : ∀ a, IsOfFinOrder a → χ a = 0 := by
    intro a ha
    obtain ⟨N,N0,e⟩ := isOfFinOrder_iff_pow_eq_one.mp (χh.isOfFinOrder ha)
    have e' : N • χ a = 0 := congrArg Multiplicative.toAdd e
    have : (N : ℚ) • χ a = 0 := by rwa [Nat.cast_smul_eq_nsmul]
    exact (smul_eq_zero.mp this).resolve_left (Nat.cast_ne_zero.mpr N0.ne')
  have χf : χ (sphereClass f) = 0 := (χrep f _ fun _ => rfl).trans hf
  set ga : Ω^ (Fin (m+1)) (OrientedPlane (k+d) k) V :=
    ⟨g.comp (cubeCollapse (m+1)),fun t ht => (congrArg g (cubeCollapse_boundary ht)).trans gV⟩
    with hga
  set gc : π_ (m+1) (OrientedPlane (k+d) k) V := Quotient.mk _ ga with hgc
  have χg : χ gc ≠ 0 := by
    rw [hgc,χrep g ga fun _ => rfl]
    exact hg
  set x : K (OnePoint (Fin (m+1) → ℝ)) :=
    Multiplicative.toAdd (planeK hn hk hd V (sphereClass f)) with hx
  set y : K (OnePoint (Fin (m+1) → ℝ)) := Multiplicative.toAdd (planeK hn hk hd V gc) with hy
  have reducedImage : ∀ (F : C(OnePoint (Fin (m+1) → ℝ), OrientedPlane (k+d) k)),
      pull (base (m+1)) (cls (planeBundle F) -
        cls (planeBundle (ContinuousMap.const (OnePoint (Fin (m+1) → ℝ))
          (F OnePoint.infty)))) = 0 := by
    intro F
    rw [map_sub,pull_cls,pull_cls,sub_eq_zero]
    rfl
  have reducedK : ∀ a : π_ (m+1) (OrientedPlane (k+d) k) V,
      pull (base (m+1)) (Multiplicative.toAdd (planeK hn hk hd V a)) = 0 := by
    intro a
    induction a using Quotient.inductionOn with
    | h a =>
      set F := (cubeSphereModel m).descLoop a with hF
      have base_value : F OnePoint.infty = V := by
        have e : cubeCollapse (m+1) (SphereModel.corner m) = OnePoint.infty :=
          cubeCollapse_boundary (SphereModel.corner_mem m)
        rw [← e,show F (cubeCollapse (m+1) (SphereModel.corner m)) = a (SphereModel.corner m)
          from (cubeSphereModel m).descLoop_map a _]
        exact a.2 _ (SphereModel.corner_mem m)
      have value : Multiplicative.toAdd (planeK hn hk hd V (Quotient.mk _ a)) =
          cls (planeBundle F) - cls (planeBundle
            (ContinuousMap.const (OnePoint (Fin (m+1) → ℝ)) (F OnePoint.infty))) := by
        rw [base_value]
        rfl
      rw [value]
      exact reducedImage F
  have red : ∀ a : π_ (m+1) (OrientedPlane (k+d) k) V,
      VectorK.Reduced (rat (S (m+1)) (Multiplicative.toAdd (planeK hn hk hd V a))) := by
    intro a
    unfold VectorK.Reduced
    rw [vmap_rat,reducedK,map_zero]
  have torsion : ∀ a : π_ (m+1) (OrientedPlane (k+d) k) V,
      rat (S (m+1)) (Multiplicative.toAdd (planeK hn hk hd V a)) = 0 → IsOfFinOrder a := by
    intro a ha
    obtain ⟨N,N0,e⟩ := (rat_eq_zero _).mp ha
    refine isOfFinOrder_of_planeK hn hk hd V a (isOfFinOrder_iff_zpow_eq_one.mpr ⟨N,N0,?_⟩)
    exact congrArg Multiplicative.ofAdd e
  have line : AtMostLine (m+1) := by
    have e : m+1 = 2*(2*(i+1)) := by omega
    rw [e]
    exact atMostLine_even _
  have ynz : rat (S (m+1)) y ≠ 0 := fun c0 => χg (χtorsion _ (torsion gc c0))
  obtain ⟨a,b,a0,ab⟩ := line _ _ (red (sphereClass f)) (red gc) ynz
  refine torsion _ ?_
  have rel : rat (S (m+1)) (a • x - b • y) = 0 := by
    rw [map_sub,map_zsmul,map_zsmul,ab,sub_self]
  obtain ⟨N,N0,e⟩ := (rat_eq_zero _).mp rel
  set α : π_ (m+1) (OrientedPlane (k+d) k) V := sphereClass f ^ (N * a) * gc ^ (-(N * b)) with hα
  have αK : planeK hn hk hd V α = 1 := by
    rw [hα,map_mul,map_zpow,map_zpow]
    change Multiplicative.ofAdd ((N * a) • x + (-(N * b)) • y) = Multiplicative.ofAdd 0
    refine congrArg _ ?_
    rw [neg_smul,← sub_eq_add_neg,mul_smul,mul_smul,← smul_sub,e]
  have αt : IsOfFinOrder α := by
    refine isOfFinOrder_of_planeK hn hk hd V α ?_
    rw [αK]
    exact IsOfFinOrder.one
  have value := χtorsion α αt
  have expand : χ α = (N * a) • χ (sphereClass f) + (-(N * b)) • χ gc := by
    have h1 := congrArg Multiplicative.toAdd (show χh α =
        χh (sphereClass f) ^ (N * a) * χh gc ^ (-(N * b)) by
      rw [hα,map_mul,map_zpow,map_zpow])
    exact h1
  rw [value,χf,smul_zero,zero_add] at expand
  have b0 : b = 0 := by
    have h1 : (((-(N * b) : ℤ)) : ℚ) • χ gc = 0 := by
      rw [Int.cast_smul_eq_zsmul]
      exact expand.symm
    have h2 := (smul_eq_zero.mp h1).resolve_right χg
    rw [Int.cast_eq_zero,neg_eq_zero,mul_eq_zero] at h2
    exact h2.resolve_left N0
  rw [b0,zero_smul] at ab
  change rat (S (m+1)) x = 0
  have : (a : ℚ) • rat (S (m+1)) x = 0 := by rwa [Int.cast_smul_eq_zsmul]
  exact (smul_eq_zero.mp this).resolve_left (Int.cast_ne_zero.mpr a0)

end Novikov.HomotopySphere
