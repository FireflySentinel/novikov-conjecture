module

public import Novikov.WallSurgery.Odd.LagrangianCellsModel
public import Novikov.WallSurgery.Odd.LocalClass
public import Novikov.WallSurgery.Tori.Signature.TopClass
public import Novikov.HomotopySphere.EvenSurgery.Kronecker
public import Novikov.HomotopySphere.EvenSurgery.SphereProductHomology
public import Novikov.HomotopySphere.EvenSurgery.SphereDegree
public import Novikov.SerreClass.Sphere.SphereHomology
public import Novikov.StableHomeomorphism.End.Acyclic.Classes
public import Novikov.LefschetzDuality.Statements

@[expose] public section

noncomputable section

open Set Function Metric Topology Module
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open scoped Manifold ContDiff RealInnerProductSpace

namespace Novikov.WallSurgery.Odd

open Novikov.LefschetzDuality
open Novikov.SmoothCobordism (HandleSphere)
open Novikov.WallSurgery.Even (sphereClass)
open Novikov.EndCollar (capAt_push_eq)

abbrev TubeTorus (k : ℕ) : Type := HandleSphere (k + 1) × HandleSphere (k + 1)

def torusMeridian (k : ℕ) : C(HandleSphere (k + 1), TubeTorus k) :=
  ⟨fun u => (basePoint k, u), by fun_prop⟩

def torusParallel (k : ℕ) : C(HandleSphere (k + 1), TubeTorus k) :=
  ⟨fun u => (u, basePoint k), by fun_prop⟩

def torusIncl (k : ℕ) :
    C(TubeTorus k, HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1))) :=
  ⟨fun t => (t.1, t.2.1), by fun_prop⟩

def torusMeridianChain (k : ℕ) : Chains ℤ (TubeTorus k) k :=
  push ℤ (torusMeridian k) k (sphereChain k)

def torusParallelChain (k : ℕ) : Chains ℤ (TubeTorus k) k :=
  push ℤ (torusParallel k) k (sphereChain k)

theorem capAt_boundary_int {X : Type*} [TopologicalSpace X] (p q m : ℕ) (h : p + q = m)
    (η : Cochain ℤ X q) (c : Chains ℤ X (m + 1)) :
    boundary ℤ p (capAt ℤ (p + 1) q (m + 1) (by omega) η c) =
      capAt ℤ p q m h η (boundary ℤ m c) +
        (-1 : ℤ) ^ (p + 1) • capAt ℤ p (q + 1) (m + 1) (by omega) (coboundary ℤ q η) c := by
  let := trivialDeck X
  have : ContinuousConstSMul PUnit.{1} X := ⟨fun _ => continuous_id⟩
  have e := groupCapAt_boundary_succ (R := ℤ) (π := PUnit.{1}) (E := X) h
    (trivialCochain ℤ q η) c
  rw [trivialCochain_comp_boundary] at e
  simp only [groupCapAt_trivialCochain] at e
  exact e

theorem capAt_zero_cochain {X : Type*} [TopologicalSpace X] (p q m : ℕ) (h : p + q = m)
    (c : Chains ℤ X m) : capAt ℤ p q m h (0 : Cochain ℤ X q) c = 0 := by
  have e : capAt ℤ p q m h (0 : Cochain ℤ X q) = 0 := hom_ext fun σ => by
    simp only [capAt, linearExtend_generator, LinearMap.zero_apply, zero_smul]
  rw [e, LinearMap.zero_apply]

theorem capAt_add_smul_cochain {X : Type*} [TopologicalSpace X] (p q m : ℕ) (h : p + q = m)
    (s t : ℤ) (a b c' : Cochain ℤ X q) (c : Chains ℤ X m) :
    capAt ℤ p q m h (s • a + t • b + c') c =
      s • capAt ℤ p q m h a c + t • capAt ℤ p q m h b c + capAt ℤ p q m h c' c := by
  refine LinearMap.congr_fun (show capAt ℤ p q m h (s • a + t • b + c') =
    s • capAt ℤ p q m h a + t • capAt ℤ p q m h b + capAt ℤ p q m h c' from
    hom_ext fun σ => ?_) c
  simp only [capAt, linearExtend_generator, LinearMap.add_apply, LinearMap.smul_apply, add_smul,
    smul_eq_mul, mul_smul]

theorem exists_boundary_of_subsingleton_homology {X : Type*} [TopologicalSpace X] (n : ℕ)
    [Subsingleton (Homology ℤ X n)] (c : Chains ℤ X n)
    (hc : c ∈ (singularComplex ℤ X).cycles n) : ∃ w, boundary ℤ n w = c :=
  ((singularComplex ℤ X).cycleClass_eq_zero_iff hc).1
    (Subsingleton.elim (α := Homology ℤ X n) _ _)

theorem cocycle_apply_boundary {X : Type*} [TopologicalSpace X] {n : ℕ} {φ : Cochain ℤ X n}
    (hφ : φ ∘ₗ boundary ℤ n = 0) (w : Chains ℤ X (n + 1)) : φ (boundary ℤ n w) = 0 :=
  LinearMap.congr_fun hφ w

theorem cocycle_push {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y))
    {n : ℕ} {φ : Cochain ℤ Y n} (hφ : φ ∘ₗ boundary ℤ n = 0) :
    (φ ∘ₗ push ℤ f n) ∘ₗ boundary ℤ n = 0 := by
  refine LinearMap.ext fun w => ?_
  change φ (push ℤ f n (boundary ℤ n w)) = 0
  rw [push_boundary]
  exact cocycle_apply_boundary hφ _

theorem sphere_cycle_boundary {k i : ℕ} (hi : i + 1 ≠ k) (hk : 1 ≤ k)
    (c : Chains ℤ (HandleSphere (k + 1)) (i + 1))
    (hc : c ∈ (singularComplex ℤ (HandleSphere (k + 1))).cycles (i + 1)) :
    ∃ w, boundary ℤ (i + 1) w = c := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have : Subsingleton (Homology ℤ (HandleSphere (m + 1 + 1)) (i + 1)) :=
    Novikov.Serre.subsingleton_homology_sphere ℤ m i (by omega)
  exact exists_boundary_of_subsingleton_homology _ c hc

theorem exists_sphere_cocycle (m : ℕ) :
    ∃ μ : Cochain ℤ (HandleSphere (m + 2 + 1)) (m + 2),
      μ ∘ₗ boundary ℤ (m + 2) = 0 ∧ μ (sphereChain (m + 2)) = 1 := by
  have := Novikov.HomotopySphere.EvenSurgery.simplyConnectedSpace_handleSphere m
  obtain ⟨e, he⟩ := Novikov.HomotopySphere.EvenSurgery.exists_sphere_generator m
  have hgen : ∀ y : Homology ℤ (HandleSphere (m + 2 + 1)) (m + 2), ∃ n : ℤ,
      y = n • sphereClass (m + 2) := by
    have h : ∃ z : Homology ℤ (HandleSphere (m + 3)) (m + 2), ∀ y, ∃ n : ℤ, y = n • z :=
      ⟨e.symm 1, fun y => ⟨e y, he y⟩⟩
    exact Classical.epsilon_spec h
  have hunit : e (sphereClass (m + 2)) * e (sphereClass (m + 2)) = 1 := by
    obtain ⟨n, hn⟩ := hgen (e.symm 1)
    have h : n * e (sphereClass (m + 2)) = 1 := by
      have := congrArg e hn
      rw [e.apply_symm_apply, map_zsmul, smul_eq_mul] at this
      exact this.symm
    rcases Int.isUnit_iff.1 (IsUnit.of_mul_eq_one n (by rwa [mul_comm])) with h' | h' <;>
      rw [h'] <;> rfl
  have h0 : Module.Projective ℤ (Homology ℤ (HandleSphere (m + 2 + 1)) 0) :=
    Module.Projective.of_equiv
      (Homology.equivOfPathConnected ℤ (HandleSphere (m + 2 + 1))).symm
  obtain ⟨E, hE⟩ := Novikov.HomotopySphere.EvenSurgery.exists_kroneckerEquiv (R := ℤ)
    (X := HandleSphere (m + 2 + 1)) (m + 1) h0 fun i hi hi' =>
      Novikov.HomotopySphere.EvenSurgery.subsingleton_homology_handleSphere m i hi hi'
  set g : Module.Dual ℤ (Homology ℤ (HandleSphere (m + 2 + 1)) (m + 1 + 1)) :=
    e (sphereClass (m + 2)) • e.toLinearMap with hg
  obtain ⟨φ, hφ⟩ := Submodule.mkQ_surjective _ (E.symm g)
  refine ⟨φ.1, φ.2.2, ?_⟩
  obtain ⟨hc, hcl⟩ := sphereChain_spec (m + 2)
  have h := hE φ ⟨sphereChain (m + 2), hc⟩
  have h' : E (compactClass ℤ φ) = g := (congrArg E hφ).trans (E.apply_symm_apply g)
  rw [h'] at h
  refine h.symm.trans ?_
  change g ((singularComplex ℤ (HandleSphere (m + 2 + 1))).cycleClass (sphereChain (m + 2)) hc) = 1
  rw [hcl]
  exact hunit

variable {m : ℕ}

theorem exists_torus_decomposition (v : Chains ℤ (TubeTorus (m + 2)) (m + 2))
    (hv : v ∈ (singularComplex ℤ (TubeTorus (m + 2))).cycles (m + 2)) :
    ∃ (x y : ℤ) (w : Chains ℤ (TubeTorus (m + 2)) (m + 2 + 1)),
      boundary ℤ (m + 2) w =
        v - (x • torusParallelChain (m + 2) + y • torusMeridianChain (m + 2)) := by
  obtain ⟨e, he⟩ := Novikov.HomotopySphere.EvenSurgery.exists_sphere_generator m
  have hgen : ∀ y : Homology ℤ (HandleSphere (m + 2 + 1)) (m + 2), ∃ n : ℤ,
      y = n • sphereClass (m + 2) := by
    have h : ∃ z : Homology ℤ (HandleSphere (m + 3)) (m + 2), ∀ y, ∃ n : ℤ, y = n • z :=
      ⟨e.symm 1, fun y => ⟨e y, he y⟩⟩
    exact Classical.epsilon_spec h
  set z := (singularComplex ℤ (TubeTorus (m + 2))).cycleClass v hv with hz
  set fst : C(TubeTorus (m + 2), HandleSphere (m + 2 + 1)) := ContinuousMap.fst
  set snd : C(TubeTorus (m + 2), HandleSphere (m + 2 + 1)) := ContinuousMap.snd
  obtain ⟨x, hx⟩ := hgen (Homology.map ℤ fst (m + 2) z)
  set z' := z - x • Homology.map ℤ (torusParallel (m + 2)) (m + 2) (sphereClass (m + 2)) with hz'
  have h1 : Homology.map ℤ fst (m + 2) z' = 0 := by
    rw [hz', map_sub, map_zsmul, ← LinearMap.comp_apply (Homology.map ℤ fst (m + 2)),
      ← Homology.map_comp,
      show fst.comp (torusParallel (m + 2)) = ContinuousMap.id _ from rfl, Homology.map_id,
      LinearMap.id_apply, hx, sub_self]
  have h2 : z' = Homology.map ℤ (torusMeridian (m + 2)) (m + 2)
      (Homology.map ℤ snd (m + 2) z') :=
    Novikov.HomotopySphere.EvenSurgery.homology_eq_map_sphereInr m z' h1
  obtain ⟨y, hy⟩ := hgen (Homology.map ℤ snd (m + 2) z')
  rw [hy, map_zsmul, map_sphereClass_eq_cycleClass] at h2
  rw [hz', map_sphereClass_eq_cycleClass, sub_eq_iff_eq_add'] at h2
  have hp : torusParallelChain (m + 2) ∈ (singularComplex ℤ (TubeTorus (m + 2))).cycles (m + 2) :=
    (inducedMap ℤ (torusParallel (m + 2))).maps_cycles (sphereChain_spec (m + 2)).1
  have hq : torusMeridianChain (m + 2) ∈ (singularComplex ℤ (TubeTorus (m + 2))).cycles (m + 2) :=
    (inducedMap ℤ (torusMeridian (m + 2))).maps_cycles (sphereChain_spec (m + 2)).1
  have h3 : z = (singularComplex ℤ (TubeTorus (m + 2))).cycleClass
      (x • torusParallelChain (m + 2) + y • torusMeridianChain (m + 2))
      (add_mem (Submodule.smul_mem _ x hp) (Submodule.smul_mem _ y hq)) := by
    rw [h2]
    refine Eq.trans ?_ ((map_add ((singularComplex ℤ (TubeTorus (m + 2))).quotientMap (m + 2))
      (x • ⟨_, hp⟩) (y • ⟨_, hq⟩)).symm)
    rw [map_zsmul, map_zsmul]
    rfl
  obtain ⟨w, hw⟩ := ((singularComplex ℤ (TubeTorus (m + 2))).cycleClass_eq_iff hv _).1 h3
  exact ⟨x, y, w, hw⟩

theorem exists_torus_cocycle_boundary (θ : Cochain ℤ (TubeTorus (m + 2)) (m + 2))
    (hθ : θ ∘ₗ boundary ℤ (m + 2) = 0) (hp : θ (torusParallelChain (m + 2)) = 0)
    (hq : θ (torusMeridianChain (m + 2)) = 0) :
    ∃ η : Cochain ℤ (TubeTorus (m + 2)) (m + 1), coboundary ℤ (m + 1) η = θ := by
  have := Novikov.HomotopySphere.EvenSurgery.simplyConnectedSpace_prod_sphere m
  have h0 : Module.Projective ℤ (Homology ℤ (TubeTorus (m + 2)) 0) :=
    Module.Projective.of_equiv (Homology.equivOfPathConnected ℤ (TubeTorus (m + 2))).symm
  obtain ⟨E, hE⟩ := Novikov.HomotopySphere.EvenSurgery.exists_kroneckerEquiv (R := ℤ)
    (X := TubeTorus (m + 2)) (m + 1) h0 fun i hi hi' =>
      Novikov.HomotopySphere.EvenSurgery.subsingleton_homology_prod_sphere m i hi hi'
  have htop : θ ∈ compactCochains ℤ (∅ : Set (TubeTorus (m + 2))) (m + 2) := by
    rw [Novikov.HomotopySphere.EvenSurgery.compactCochains_empty]
    exact Submodule.mem_top
  set φ : compactCocycles ℤ (∅ : Set (TubeTorus (m + 2))) (m + 2) := ⟨θ, htop, hθ⟩ with hφ
  have hzero : E (compactClass ℤ φ) = 0 := by
    refine LinearMap.ext fun a => ?_
    obtain ⟨v, hv, rfl⟩ := (singularComplex ℤ (TubeTorus (m + 2))).exists_representative (m + 2) a
    refine (hE φ ⟨v, hv⟩).trans ?_
    obtain ⟨x, y, w, hw⟩ := exists_torus_decomposition v hv
    have e : v = x • torusParallelChain (m + 2) + y • torusMeridianChain (m + 2) +
        boundary ℤ (m + 2) w :=
      (add_sub_cancel _ _).symm.trans (congrArg _ hw.symm)
    change θ v = 0
    rw [e, map_add, map_add, map_zsmul, map_zsmul, hp, hq, smul_zero, smul_zero, add_zero,
      zero_add]
    exact cocycle_apply_boundary hθ w
  have hc : compactClass ℤ φ = 0 := E.injective (hzero.trans (map_zero E).symm)
  have h := (Submodule.Quotient.mk_eq_zero _).1 hc
  obtain ⟨η, -, hη⟩ := Submodule.mem_map.1 h
  exact ⟨η, hη⟩

structure SphereFrame (k : ℕ) (a : HandleSphere (k + 1)) where
  toLinear : (Fin k → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin (k + 1))
  orthogonal : ∀ u, ⟪a.1, toLinear u⟫ = 0
  injective : Injective toLinear
  surjective : ∀ x, ⟪a.1, x⟫ = 0 → ∃ u, toLinear u = x

theorem nonempty_sphereFrame (k : ℕ) (a : HandleSphere (k + 1)) : Nonempty (SphereFrame k a) := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (k + 1))) = k + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have ha : a.1 ≠ 0 := ne_zero_of_mem_unit_sphere a
  have h : finrank ℝ (ℝ ∙ a.1)ᗮ = k := Submodule.finrank_orthogonal_span_singleton ha
  set e : (Fin k → ℝ) ≃ₗ[ℝ] (ℝ ∙ a.1)ᗮ := LinearEquiv.ofFinrankEq _ _ (by
    rw [finrank_fin_fun, h])
  refine ⟨⟨(ℝ ∙ a.1)ᗮ.subtype ∘ₗ e.toLinearMap, fun u => ?_, ?_, fun x hx => ?_⟩⟩
  · exact Submodule.mem_orthogonal_singleton_iff_inner_right.1 (e u).2
  · exact Subtype.val_injective.comp e.injective
  · refine ⟨e.symm ⟨x, Submodule.mem_orthogonal_singleton_iff_inner_right.2 hx⟩, ?_⟩
    change ((e (e.symm _)) : EuclideanSpace ℝ (Fin (k + 1))) = x
    rw [e.apply_symm_apply]

def sphereFrame (k : ℕ) (a : HandleSphere (k + 1)) : SphereFrame k a :=
  Classical.choice (nonempty_sphereFrame k a)

section Graph

variable {k : ℕ} (a : HandleSphere (k + 1))

theorem inner_sphereFrame_add (u : Fin k → ℝ) :
    ⟪a.1, a.1 + (sphereFrame k a).toLinear u⟫ = 1 := by
  rw [inner_add_right, (sphereFrame k a).orthogonal, add_zero, real_inner_self_eq_norm_sq,
    mem_sphere_zero_iff_norm.1 a.2, one_pow]

theorem sphereFrame_add_ne_zero (u : Fin k → ℝ) : a.1 + (sphereFrame k a).toLinear u ≠ 0 := by
  intro h
  have := inner_sphereFrame_add a u
  rw [h, inner_zero_right] at this
  exact zero_ne_one this

theorem continuous_sphereFrame_add :
    Continuous fun u : Fin k → ℝ => a.1 + (sphereFrame k a).toLinear u :=
  continuous_const.add (sphereFrame k a).toLinear.continuous_of_finiteDimensional

def sphereGraph : C(Fin k → ℝ, HandleSphere (k + 1)) :=
  ⟨fun u => ⟨‖a.1 + (sphereFrame k a).toLinear u‖⁻¹ • (a.1 + (sphereFrame k a).toLinear u),
    mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm (sphereFrame_add_ne_zero a u))⟩,
    (((continuous_sphereFrame_add a).norm.inv₀ fun u =>
      norm_ne_zero_iff.2 (sphereFrame_add_ne_zero a u)).smul
      (continuous_sphereFrame_add a)).subtype_mk _⟩

theorem coe_sphereGraph (u : Fin k → ℝ) :
    (sphereGraph a u).1 =
      ‖a.1 + (sphereFrame k a).toLinear u‖⁻¹ • (a.1 + (sphereFrame k a).toLinear u) := rfl

theorem sphereGraph_zero : sphereGraph a 0 = a := by
  refine Subtype.ext ?_
  rw [coe_sphereGraph, map_zero, add_zero, mem_sphere_zero_iff_norm.1 a.2, inv_one, one_smul]

theorem inner_sphereGraph (u : Fin k → ℝ) :
    ⟪a.1, (sphereGraph a u).1⟫ = ‖a.1 + (sphereFrame k a).toLinear u‖⁻¹ := by
  rw [coe_sphereGraph, real_inner_smul_right, inner_sphereFrame_add, mul_one]

theorem inner_sphereGraph_pos (u : Fin k → ℝ) : 0 < ⟪a.1, (sphereGraph a u).1⟫ := by
  rw [inner_sphereGraph]
  exact inv_pos.2 (norm_pos_iff.2 (sphereFrame_add_ne_zero a u))

theorem isOpenEmbedding_sphereGraph : IsOpenEmbedding (sphereGraph a) := by
  set B := (sphereFrame k a).toLinear with hB
  set W : Set (HandleSphere (k + 1)) := {x | 0 < ⟪a.1, x.1⟫} with hW
  have hWo : IsOpen W :=
    isOpen_lt continuous_const (continuous_const.inner continuous_subtype_val)
  obtain ⟨L, hL⟩ := B.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (sphereFrame k a).injective)
  have hLB : ∀ u, L (B u) = u := fun u => LinearMap.congr_fun hL u
  have hx : ∀ x : W, 0 < ⟪a.1, x.1.1⟫ := fun x => x.2
  have hinv : ∀ x : W, B (L ((⟪a.1, x.1.1⟫)⁻¹ • x.1.1 - a.1)) =
      (⟪a.1, x.1.1⟫)⁻¹ • x.1.1 - a.1 := by
    intro x
    have h0 : ⟪a.1, (⟪a.1, x.1.1⟫)⁻¹ • x.1.1 - a.1⟫ = 0 := by
      rw [inner_sub_right, real_inner_smul_right, inv_mul_cancel₀ (hx x).ne',
        real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.1 a.2, one_pow, sub_self]
    obtain ⟨u, hu⟩ := (sphereFrame k a).surjective _ h0
    rw [← hu]
    exact congrArg B (hLB u)
  let f : (Fin k → ℝ) ≃ₜ W :=
    { toFun := fun u => ⟨sphereGraph a u, inner_sphereGraph_pos a u⟩
      invFun := fun x => L ((⟪a.1, x.1.1⟫)⁻¹ • x.1.1 - a.1)
      left_inv := fun u => by
        change L ((⟪a.1, (sphereGraph a u).1⟫)⁻¹ • (sphereGraph a u).1 - a.1) = u
        rw [inner_sphereGraph, inv_inv, coe_sphereGraph, smul_inv_smul₀
          (norm_ne_zero_iff.2 (sphereFrame_add_ne_zero a u)), add_sub_cancel_left]
        exact hLB u
      right_inv := fun x => by
        refine Subtype.ext (Subtype.ext ?_)
        change ‖a.1 + B (L _)‖⁻¹ • (a.1 + B (L _)) = x.1.1
        rw [hinv, add_sub_cancel, norm_smul, norm_inv, Real.norm_of_nonneg (hx x).le,
          mem_sphere_zero_iff_norm.1 x.1.2, mul_one, inv_inv, smul_inv_smul₀ (hx x).ne']
      continuous_toFun := (sphereGraph a).continuous.subtype_mk _
      continuous_invFun := by
        refine L.continuous_of_finiteDimensional.comp (Continuous.sub ?_ continuous_const)
        have hc : Continuous fun x : W => x.1.1 :=
          continuous_subtype_val.comp continuous_subtype_val
        exact ((continuous_const.inner hc).inv₀ fun x => (hx x).ne').smul hc }
  exact hWo.isOpenEmbedding_subtypeVal.comp f.isOpenEmbedding

end Graph

def torusChart {k : ℕ} (a b : HandleSphere (k + 1)) : C(Fin (2 * k) → ℝ, TubeTorus k) :=
  ((sphereGraph a).prodMap (sphereGraph b)).comp
    ⟨fun v => (fun i => v (finProdFinEquiv (0, i)), fun i => v (finProdFinEquiv (1, i))),
      (continuous_pi fun _ => continuous_apply _).prodMk
        (continuous_pi fun _ => continuous_apply _)⟩

def torusCoordinates (k : ℕ) : (Fin (2 * k) → ℝ) ≃L[ℝ] (Fin k → ℝ) × (Fin k → ℝ) :=
  (((LinearEquiv.funCongrLeft ℝ ℝ finProdFinEquiv).trans
    (LinearEquiv.curry ℝ ℝ (Fin 2) (Fin k))).trans
    (LinearEquiv.piFinTwo ℝ fun _ => Fin k → ℝ)).toContinuousLinearEquiv

theorem torusChart_apply {k : ℕ} (a b : HandleSphere (k + 1)) (v : Fin (2 * k) → ℝ) :
    torusChart a b v =
      (sphereGraph a (torusCoordinates k v).1, sphereGraph b (torusCoordinates k v).2) := rfl

theorem isOpenEmbedding_torusChart {k : ℕ} (a b : HandleSphere (k + 1)) :
    IsOpenEmbedding (torusChart a b) := by
  have e : ⇑(torusChart a b) =
      Prod.map (sphereGraph a) (sphereGraph b) ∘ (torusCoordinates k) := rfl
  rw [e]
  exact ((isOpenEmbedding_sphereGraph a).prodMap (isOpenEmbedding_sphereGraph b)).comp
    (torusCoordinates k).toHomeomorph.isOpenEmbedding

theorem torusChart_zero {k : ℕ} (a b : HandleSphere (k + 1)) : torusChart a b 0 = (a, b) := by
  rw [torusChart_apply, map_zero]
  exact Prod.ext (sphereGraph_zero a) (sphereGraph_zero b)

@[implicit_reducible] def torusChartedSpace (k : ℕ) : ChartedSpace (Fin (2 * k) → ℝ) (TubeTorus k) :=
  let c : TubeTorus k → OpenPartialHomeomorph (TubeTorus k) (Fin (2 * k) → ℝ) := fun p =>
    ((isOpenEmbedding_torusChart p.1 p.2).toOpenPartialHomeomorph _).symm
  { atlas := range c
    chartAt := c
    mem_chart_source := fun p => by
      change p ∈ ((isOpenEmbedding_torusChart p.1 p.2).toOpenPartialHomeomorph _).target
      rw [IsOpenEmbedding.toOpenPartialHomeomorph_target]
      exact ⟨0, torusChart_zero p.1 p.2⟩
    chart_mem_atlas := fun p => mem_range_self p }

theorem capAt_boundary_of_cocycle {X : Type*} [TopologicalSpace X] (p q n : ℕ) (h : p + q = n)
    {φ : Cochain ℤ X q} (hφ : φ ∘ₗ boundary ℤ q = 0) (c : Chains ℤ X (n + 1)) :
    capAt ℤ p q n h φ (boundary ℤ n c) =
      boundary ℤ p (capAt ℤ (p + 1) q (n + 1) (by omega) φ c) := by
  rw [capAt_boundary_int p q n h φ c, show coboundary ℤ q φ = 0 from hφ, capAt_zero_cochain,
    smul_zero, add_zero]

def torusPermutation (k : ℕ) : Equiv.Perm (Fin (2 * k)) :=
  finProdFinEquiv.permCongr (Equiv.prodCongrLeft fun _ : Fin k => Equiv.swap (0 : Fin 2) 1)

theorem sign_torusPermutation (k : ℕ) : Equiv.Perm.sign (torusPermutation k) = (-1) ^ k := by
  rw [torusPermutation, Equiv.Perm.sign_permCongr, Equiv.Perm.sign_prodCongrLeft,
    Finset.prod_const, Equiv.Perm.sign_swap zero_ne_one, Finset.card_univ, Fintype.card_fin]

def torusFlip (k : ℕ) : (Fin (2 * k) → ℝ) ≃L[ℝ] (Fin (2 * k) → ℝ) :=
  (LinearEquiv.funCongrLeft ℝ ℝ (torusPermutation k)).toContinuousLinearEquiv

theorem det_torusFlip (k : ℕ) :
    (torusFlip k : (Fin (2 * k) → ℝ) →L[ℝ] (Fin (2 * k) → ℝ)).det = (-1) ^ k := by
  change LinearMap.det (LinearMap.funLeft ℝ ℝ (torusPermutation k)) = _
  have e : LinearMap.toMatrix' (LinearMap.funLeft ℝ ℝ (torusPermutation k)) =
      (torusPermutation k).permMatrix ℝ := by
    ext i j
    rw [LinearMap.toMatrix'_apply]
    simp only [LinearMap.funLeft_apply, Pi.single_apply, Equiv.Perm.permMatrix,
      PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq]
  rw [← LinearMap.det_toMatrix', e, Matrix.det_permutation, sign_torusPermutation]
  push_cast
  rfl

theorem torusChart_flip {k : ℕ} (a : HandleSphere (k + 1)) (v : Fin (2 * k) → ℝ) :
    torusChart a a (torusFlip k v) = (torusChart a a v).swap := by
  have h : ∀ (j : Fin 2) (i : Fin k),
      torusFlip k v (finProdFinEquiv (j, i)) =
        v (finProdFinEquiv (Equiv.swap 0 1 j, i)) := by
    intro j i
    change v (torusPermutation k (finProdFinEquiv (j, i))) = _
    rw [torusPermutation, Equiv.permCongr_apply, Equiv.symm_apply_apply]
    rfl
  change (sphereGraph a fun i => torusFlip k v (finProdFinEquiv (0, i)),
      sphereGraph a fun i => torusFlip k v (finProdFinEquiv (1, i))) =
    (sphereGraph a fun i => v (finProdFinEquiv (1, i)),
      sphereGraph a fun i => v (finProdFinEquiv (0, i)))
  simp only [h, Equiv.swap_apply_left, Equiv.swap_apply_right]

theorem exists_boundary_torus_swap {m : ℕ} (τ : Chains ℤ (TubeTorus (m + 2)) (2 * (m + 2)))
    (hτ : τ ∈ (singularComplex ℤ (TubeTorus (m + 2))).cycles (2 * (m + 2))) :
    ∃ w, boundary ℤ (2 * (m + 2)) w =
      push ℤ (ContinuousMap.prodSwap : C(TubeTorus (m + 2), TubeTorus (m + 2))) (2 * (m + 2)) τ -
        (-1 : ℤ) ^ (m + 2) • τ := by
  let := torusChartedSpace (m + 2)
  have := Novikov.HomotopySphere.EvenSurgery.simplyConnectedSpace_prod_sphere m
  set σ : C(TubeTorus (m + 2), TubeTorus (m + 2)) := ContinuousMap.prodSwap with hσ
  set a := basePoint (m + 2) with ha
  set χ := torusChart a a with hχ
  have h0 : χ 0 = (a, a) := torusChart_zero a a
  have hχo : IsOpenEmbedding χ := isOpenEmbedding_torusChart a a
  have hm : MapsTo χ ({0}ᶜ : Set (Fin (2 * (m + 2)) → ℝ)) ({(a, a)}ᶜ : Set (TubeTorus (m + 2))) :=
    fun v hv e => hv (hχo.injective (e.trans h0.symm))
  have hσi : Injective σ := Prod.swap_injective
  have hσa : σ (a, a) = (a, a) := rfl
  have hσm : MapsTo σ ({(a, a)}ᶜ : Set (TubeTorus (m + 2))) ({(a, a)}ᶜ : Set _) :=
    fun p hp e => hp (hσi (e.trans hσa.symm))
  set z := (singularComplex ℤ (TubeTorus (m + 2))).cycleClass τ hτ with hz
  obtain ⟨n, hn⟩ := exists_zsmul_chartClass χ hχo (a, a) h0 hm
    (localRestriction (2 * (m + 2)) (a, a) z)
  have hdet : (torusFlip (m + 2) :
      (Fin (2 * (m + 2)) → ℝ) →L[ℝ] (Fin (2 * (m + 2)) → ℝ)).det ≠ 0 := by
    rw [det_torusFlip]
    exact pow_ne_zero _ (by norm_num)
  have hflip : chartClass (σ.comp χ) (a, a) (hσm.comp hm) =
      (-1 : ℤ) ^ (m + 2) • chartClass χ (a, a) hm := by
    have h := chartClass_eq_sign_zsmul (σ.comp χ) χ
      (((Homeomorph.prodComm _ _).isOpenEmbedding).comp hχo) hχo (a, a) (hσm.comp hm) hm
      (torusFlip (m + 2)) _ (map_zero _) (torusFlip (m + 2)).hasFDerivAt hdet
      (Filter.Eventually.of_forall fun v => torusChart_flip a v)
    rw [h, det_torusFlip]
    congr 1
    rcases neg_one_pow_eq_or ℝ (m + 2) with e | e <;>
      rcases neg_one_pow_eq_or ℤ (m + 2) with e' | e'
    · rw [e, e', sign_one, SignType.coe_one]
    · rw [neg_one_pow_eq_one_iff_even (by norm_num)] at e
      rw [e.neg_one_pow] at e'
      exact absurd e' (by decide)
    · rw [neg_one_pow_eq_neg_one_iff_odd (by norm_num)] at e
      rw [e.neg_one_pow] at e'
      exact absurd e' (by decide)
    · rw [e, e', Left.sign_neg, sign_one]
      rfl
  have hloc : localRestriction (2 * (m + 2)) (a, a)
      ((inducedMap ℤ σ).homologyMap (2 * (m + 2)) z - (-1 : ℤ) ^ (m + 2) • z) = 0 := by
    have h : (Relative.inducedMap ℤ ({(a, a)}ᶜ : Set (TubeTorus (m + 2))) ({(a, a)}ᶜ : Set _) σ
        hσm).homologyMap (2 * (m + 2)) (localRestriction (2 * (m + 2)) (a, a) z) =
          localRestriction (2 * (m + 2)) (a, a)
            ((inducedMap ℤ σ).homologyMap (2 * (m + 2)) z) :=
      localRestriction_natural σ hσi (2 * (m + 2)) (a, a) z
    rw [map_sub, map_zsmul]
    refine sub_eq_zero.2 (h.symm.trans ?_)
    rw [hn, map_zsmul]
    have hc : (Relative.inducedMap ℤ ({(a, a)}ᶜ : Set (TubeTorus (m + 2))) ({(a, a)}ᶜ : Set _) σ
        hσm).homologyMap (2 * (m + 2)) (chartClass χ (a, a) hm) =
          chartClass (σ.comp χ) (a, a) (hσm.comp hm) :=
      relativeMap_comp _ _ _ χ σ hm hσm _ _
    refine (congrArg (n • ·) (hc.trans hflip)).trans ?_
    exact (smul_smul _ _ _).trans ((congrArg (· • chartClass χ (a, a) hm) (mul_comm _ _)).trans
      (smul_smul _ _ _).symm)
  have hzero := eq_zero_of_localRestriction_eq_zero _ (a, a) hloc
  rw [sub_eq_zero] at hzero
  have h1 : (singularComplex ℤ (TubeTorus (m + 2))).cycleClass
      (push ℤ σ (2 * (m + 2)) τ) ((inducedMap ℤ σ).maps_cycles hτ) =
        (singularComplex ℤ (TubeTorus (m + 2))).cycleClass ((-1 : ℤ) ^ (m + 2) • τ)
          (Submodule.smul_mem _ _ hτ) := by
    refine (ChainMap.homologyMap_cycleClass (inducedMap ℤ σ) hτ).symm.trans
      (hzero.trans ?_)
    exact (map_zsmul ((singularComplex ℤ (TubeTorus (m + 2))).quotientMap (2 * (m + 2)))
      ((-1 : ℤ) ^ (m + 2)) ⟨τ, hτ⟩).symm
  exact ((singularComplex ℤ (TubeTorus (m + 2))).cycleClass_eq_iff _ _).1 h1

theorem exists_torus_cap {m : ℕ} (τ : Chains ℤ (TubeTorus (m + 2)) (2 * (m + 2)))
    (hτ : τ ∈ (singularComplex ℤ (TubeTorus (m + 2))).cycles (2 * (m + 2))) :
    ∃ c : ℤ, ∀ φ : Cochain ℤ (TubeTorus (m + 2)) (m + 2), φ ∘ₗ boundary ℤ (m + 2) = 0 →
      ∃ w, boundary ℤ (m + 2) w =
        capAt ℤ (m + 2) (m + 2) (2 * (m + 2)) (by omega) φ τ -
          ((c * φ (torusMeridianChain (m + 2))) • torusParallelChain (m + 2) +
            ((-1) ^ (m + 2) * c * φ (torusParallelChain (m + 2))) •
              torusMeridianChain (m + 2)) := by
  obtain ⟨μ, hμ, hμ1⟩ := exists_sphere_cocycle m
  obtain ⟨sw, hsw⟩ := exists_boundary_torus_swap τ hτ
  set fst : C(TubeTorus (m + 2), HandleSphere (m + 2 + 1)) := ContinuousMap.fst with hfst
  set snd : C(TubeTorus (m + 2), HandleSphere (m + 2 + 1)) := ContinuousMap.snd with hsnd
  set σ : C(TubeTorus (m + 2), TubeTorus (m + 2)) := ContinuousMap.prodSwap with hσ
  set a : Cochain ℤ (TubeTorus (m + 2)) (m + 2) := μ ∘ₗ push ℤ fst (m + 2) with ha
  set b : Cochain ℤ (TubeTorus (m + 2)) (m + 2) := μ ∘ₗ push ℤ snd (m + 2) with hb
  have hac : a ∘ₗ boundary ℤ (m + 2) = 0 := cocycle_push fst hμ
  have hbc : b ∘ₗ boundary ℤ (m + 2) = 0 := cocycle_push snd hμ
  set s := sphereChain (m + 2) with hs
  have hsc := (sphereChain_spec (m + 2)).1
  have hconst : μ (push ℤ (ContinuousMap.const (HandleSphere (m + 2 + 1)) (basePoint (m + 2)))
      (m + 2) s) = 0 := by
    set t : C(HandleSphere (m + 2 + 1), PUnit.{1}) := ContinuousMap.const _ PUnit.unit
    set e : C(PUnit.{1}, HandleSphere (m + 2 + 1)) := ContinuousMap.const _ (basePoint (m + 2))
    have he : ContinuousMap.const (HandleSphere (m + 2 + 1)) (basePoint (m + 2)) = e.comp t := rfl
    have : Subsingleton (Homology ℤ PUnit.{1} (m + 2)) :=
      subsingleton_of_contractible ℤ (m + 1)
    obtain ⟨w, hw⟩ := exists_boundary_of_subsingleton_homology (m + 2) (push ℤ t (m + 2) s)
      ((inducedMap ℤ t).maps_cycles hsc)
    rw [he, ← push_comp, ← hw, push_boundary]
    exact cocycle_apply_boundary hμ _
  have hid : μ (push ℤ (ContinuousMap.id (HandleSphere (m + 2 + 1))) (m + 2) s) = 1 := by
    rw [push_id]
    exact hμ1
  have hap : a (torusParallelChain (m + 2)) = 1 := by
    change μ (push ℤ fst (m + 2) (push ℤ (torusParallel (m + 2)) (m + 2) s)) = 1
    rw [push_comp]
    exact hid
  have ham : a (torusMeridianChain (m + 2)) = 0 := by
    change μ (push ℤ fst (m + 2) (push ℤ (torusMeridian (m + 2)) (m + 2) s)) = 0
    rw [push_comp]
    exact hconst
  have hbp : b (torusParallelChain (m + 2)) = 0 := by
    change μ (push ℤ snd (m + 2) (push ℤ (torusParallel (m + 2)) (m + 2) s)) = 0
    rw [push_comp]
    exact hconst
  have hbm : b (torusMeridianChain (m + 2)) = 1 := by
    change μ (push ℤ snd (m + 2) (push ℤ (torusMeridian (m + 2)) (m + 2) s)) = 1
    rw [push_comp]
    exact hid
  have hself : ∀ p : C(TubeTorus (m + 2), HandleSphere (m + 2 + 1)),
      (μ ∘ₗ push ℤ p (m + 2))
        (capAt ℤ (m + 2) (m + 2) (2 * (m + 2)) (by omega) (μ ∘ₗ push ℤ p (m + 2)) τ) = 0 := by
    intro p
    have h1 := capAt_push_eq (m + 2) (m + 2) (2 * (m + 2)) (by omega) p μ τ
    change μ (push ℤ p (m + 2)
      (capAt ℤ (m + 2) (m + 2) (2 * (m + 2)) (by omega) (μ ∘ₗ push ℤ p (m + 2)) τ)) = 0
    rw [← h1]
    obtain ⟨β, hβ⟩ := sphere_cycle_boundary (k := m + 2) (i := 2 * m + 3) (by omega) (by omega)
      (push ℤ p (2 * (m + 2)) τ) ((inducedMap ℤ p).maps_cycles hτ)
    have h2 := capAt_boundary_of_cocycle (m + 2) (m + 2) (2 * (m + 2)) (by omega) hμ β
    have h3 : boundary ℤ (2 * (m + 2)) β = push ℤ p (2 * (m + 2)) τ := hβ
    rw [h3] at h2
    rw [h2]
    exact cocycle_apply_boundary hμ _
  set c := a (capAt ℤ (m + 2) (m + 2) (2 * (m + 2)) (by omega) b τ) with hc
  have hba : b (capAt ℤ (m + 2) (m + 2) (2 * (m + 2)) (by omega) a τ) = (-1) ^ (m + 2) * c := by
    have h1 := capAt_push_eq (m + 2) (m + 2) (2 * (m + 2)) (by omega) σ b τ
    have e1 : b ∘ₗ push ℤ σ (m + 2) = a := by
      refine LinearMap.ext fun d => ?_
      change μ (push ℤ snd (m + 2) (push ℤ σ (m + 2) d)) = μ (push ℤ fst (m + 2) d)
      rw [push_comp]
      rfl
    have e2 : a (push ℤ σ (m + 2)
        (capAt ℤ (m + 2) (m + 2) (2 * (m + 2)) (by omega) a τ)) =
          b (capAt ℤ (m + 2) (m + 2) (2 * (m + 2)) (by omega) a τ) := by
      change μ (push ℤ fst (m + 2) (push ℤ σ (m + 2) _)) = μ (push ℤ snd (m + 2) _)
      rw [push_comp]
      rfl
    rw [e1] at h1
    have e3 : push ℤ σ (2 * (m + 2)) τ =
        (-1 : ℤ) ^ (m + 2) • τ + boundary ℤ (2 * (m + 2)) sw := by
      rw [hsw]
      abel
    have h4 := capAt_boundary_of_cocycle (m + 2) (m + 2) (2 * (m + 2)) (by omega) hbc sw
    have h5 := congrArg a h1
    rw [e3, map_add, map_zsmul, h4, map_add, map_zsmul, e2, cocycle_apply_boundary hac,
      add_zero, smul_eq_mul] at h5
    exact h5.symm
  refine ⟨c, fun φ hφ => ?_⟩
  set v := capAt ℤ (m + 2) (m + 2) (2 * (m + 2)) (by omega) φ τ with hv
  have hτ0 : boundary ℤ (2 * m + 3) τ = 0 := hτ
  have hvc : v ∈ (singularComplex ℤ (TubeTorus (m + 2))).cycles (m + 2) := by
    change boundary ℤ (m + 1) v = 0
    have h := capAt_boundary_int (m + 1) (m + 2) (2 * m + 3) (by omega) φ τ
    rw [hτ0, map_zero, show coboundary ℤ (m + 2) φ = 0 from hφ, capAt_zero_cochain, smul_zero,
      add_zero] at h
    exact h
  obtain ⟨x, y, w, hw⟩ := exists_torus_decomposition v hvc
  have hθ : ∃ η : Cochain ℤ (TubeTorus (m + 2)) (m + 1), coboundary ℤ (m + 1) η =
      φ - φ (torusParallelChain (m + 2)) • a - φ (torusMeridianChain (m + 2)) • b := by
    refine exists_torus_cocycle_boundary _ ?_ ?_ ?_
    · rw [LinearMap.sub_comp, LinearMap.sub_comp, LinearMap.smul_comp, LinearMap.smul_comp,
        hφ, hac, hbc, smul_zero, smul_zero, sub_zero, sub_zero]
    · rw [LinearMap.sub_apply, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.smul_apply,
        hap, hbp, smul_eq_mul, smul_eq_mul, mul_one, mul_zero, sub_self, sub_zero]
    · rw [LinearMap.sub_apply, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.smul_apply,
        ham, hbm, smul_eq_mul, smul_eq_mul, mul_one, mul_zero, sub_zero, sub_self]
  obtain ⟨η, hη⟩ := hθ
  have hφd : φ = φ (torusParallelChain (m + 2)) • a + φ (torusMeridianChain (m + 2)) • b +
      coboundary ℤ (m + 1) η := by
    rw [hη]
    abel
  have hη0 : ∃ d, capAt ℤ (m + 2) (m + 2) (2 * (m + 2)) (by omega) (coboundary ℤ (m + 1) η) τ =
      boundary ℤ (m + 2) d := by
    have h := capAt_boundary_int (m + 2) (m + 1) (2 * m + 3) (by omega) η τ
    rw [hτ0, map_zero, zero_add] at h
    refine ⟨(-1 : ℤ) ^ (m + 2 + 1) •
      capAt ℤ (m + 2 + 1) (m + 1) (2 * m + 3 + 1) (by omega) η τ, ?_⟩
    rw [map_zsmul, h, smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul]
    rfl
  obtain ⟨d, hd⟩ := hη0
  have hvd : v = φ (torusParallelChain (m + 2)) •
      capAt ℤ (m + 2) (m + 2) (2 * (m + 2)) (by omega) a τ +
      φ (torusMeridianChain (m + 2)) •
        capAt ℤ (m + 2) (m + 2) (2 * (m + 2)) (by omega) b τ + boundary ℤ (m + 2) d := by
    rw [← hd, hv]
    conv_lhs => rw [hφd]
    exact capAt_add_smul_cochain _ _ _ _ _ _ a b _ τ
  have ev : ∀ e : Cochain ℤ (TubeTorus (m + 2)) (m + 2), e ∘ₗ boundary ℤ (m + 2) = 0 →
      e v = x * e (torusParallelChain (m + 2)) + y * e (torusMeridianChain (m + 2)) := by
    intro e he
    have h : v = x • torusParallelChain (m + 2) + y • torusMeridianChain (m + 2) +
        boundary ℤ (m + 2) w := by
      rw [hw]
      abel
    rw [h, map_add, map_add, map_zsmul, map_zsmul, cocycle_apply_boundary he, add_zero,
      smul_eq_mul, smul_eq_mul]
  have hx : x = c * φ (torusMeridianChain (m + 2)) := by
    have h := ev a hac
    rw [hap, ham, mul_one, mul_zero, add_zero] at h
    have h' := congrArg a hvd
    rw [map_add, map_add, map_zsmul, map_zsmul, cocycle_apply_boundary hac, add_zero, ← hc,
      show a (capAt ℤ (m + 2) (m + 2) (2 * (m + 2)) (by omega) a τ) = 0 from hself fst,
      smul_zero, zero_add, smul_eq_mul] at h'
    rw [← h, h', mul_comm]
  have hy : y = (-1) ^ (m + 2) * c * φ (torusParallelChain (m + 2)) := by
    have h := ev b hbc
    rw [hbp, hbm, mul_one, mul_zero, zero_add] at h
    have h' := congrArg b hvd
    rw [map_add, map_add, map_zsmul, map_zsmul, cocycle_apply_boundary hbc, add_zero, hba,
      show b (capAt ℤ (m + 2) (m + 2) (2 * (m + 2)) (by omega) b τ) = 0 from hself snd,
      smul_zero, add_zero, smul_eq_mul] at h'
    rw [← h, h', mul_comm]
  exact ⟨w, by rw [hw, hx, hy]⟩

theorem intCast_int {X : Type*} [TopologicalSpace X] (n : ℕ) (c : Chains ℤ X n) :
    intCast ℤ n c = c :=
  Finsupp.ext fun _ => rfl

theorem exists_boundary_of_relativeCycleClass_empty {X : Type*} [TopologicalSpace X] {n : ℕ}
    (u v : Chains ℤ X n)
    (hu : (supportedComplex ℤ (∅ : Set X)).projection.f n u ∈
      (Relative.complex ℤ (∅ : Set X)).cycles n)
    (hv : (supportedComplex ℤ (∅ : Set X)).projection.f n v ∈
      (Relative.complex ℤ (∅ : Set X)).cycles n)
    (h : (Relative.complex ℤ (∅ : Set X)).cycleClass _ hu =
      (Relative.complex ℤ (∅ : Set X)).cycleClass _ hv) :
    ∃ w, boundary ℤ n w = u - v := by
  obtain ⟨q, hq⟩ := ((Relative.complex ℤ (∅ : Set X)).cycleClass_eq_iff hu hv).1 h
  obtain ⟨w : Chains ℤ X (n + 1), rfl⟩ := Submodule.mkQ_surjective _ q
  set P := (supportedComplex ℤ (∅ : Set X)).projection
  have h5 : P.f n (boundary ℤ n w) = P.f n (u - v) :=
    (P.comm n w).symm.trans (hq.trans (map_sub (P.f n) _ _).symm)
  refine ⟨w, sub_eq_zero.1 ?_⟩
  have h6 : boundary ℤ n w - (u - v) ∈ supportedIn ℤ (∅ : Set X) n :=
    (supportedComplex ℤ (∅ : Set X)).projection_eq_zero_iff.1
      ((map_sub (P.f n) _ _).trans (sub_eq_zero.2 h5))
  rwa [Novikov.HomotopySphere.EvenSurgery.supportedIn_empty_eq_bot, Submodule.mem_bot] at h6

theorem torus_cap_coefficient_ne_zero {m : ℕ}
    (τ : Chains ℤ (TubeTorus (m + 2)) (2 * m + 3 + 1))
    (hτ : IsFundamentalChain (∅ : Set (TubeTorus (m + 2))) (2 * m + 3) τ) (c : ℤ)
    (hc : ∀ φ : Cochain ℤ (TubeTorus (m + 2)) (m + 2), φ ∘ₗ boundary ℤ (m + 2) = 0 →
      ∃ w, boundary ℤ (m + 2) w =
        capAt ℤ (m + 2) (m + 2) (2 * m + 3 + 1) (by omega) φ τ -
          ((c * φ (torusMeridianChain (m + 2))) • torusParallelChain (m + 2) +
            ((-1) ^ (m + 2) * c * φ (torusParallelChain (m + 2))) •
              torusMeridianChain (m + 2))) :
    c ≠ 0 := by
  intro h0
  obtain ⟨μ, hμ, hμ1⟩ := exists_sphere_cocycle m
  let : ChartedSpace (Fin (2 * m + 3 + 1) → ℝ) (TubeTorus (m + 2)) := torusChartedSpace (m + 2)
  have hcol := Novikov.EndCollar.isCollaredManifold_empty (TubeTorus (m + 2)) (2 * m + 3)
  obtain ⟨D, hD⟩ := exists_lefschetzDuality_absolute ℤ hcol hτ (m + 2) (m + 2) (by omega)
  have hsc := (sphereChain_spec (m + 2)).1
  have hmer : boundary ℤ (m + 1) (torusMeridianChain (m + 2)) = 0 :=
    (inducedMap ℤ (torusMeridian (m + 2))).maps_cycles hsc
  have hrel : (supportedComplex ℤ (∅ : Set (TubeTorus (m + 2)))).projection.f (m + 2)
      (torusMeridianChain (m + 2)) ∈
        (Relative.complex ℤ (∅ : Set (TubeTorus (m + 2)))).cycles (m + 2) := by
    refine (supportedComplex ℤ _).projection_mem_cycles.2 ?_
    change boundary ℤ (m + 1) (torusMeridianChain (m + 2)) ∈ _
    rw [hmer]
    exact Submodule.zero_mem _
  obtain ⟨φ, hφ⟩ := Submodule.mkQ_surjective _
    (D.symm ((Relative.complex ℤ (∅ : Set (TubeTorus (m + 2)))).cycleClass _ hrel))
  obtain ⟨hcyc, e⟩ := hD φ
  have e' := (congrArg D hφ).symm.trans e
  rw [D.apply_symm_apply] at e'
  obtain ⟨v, hv⟩ := exists_boundary_of_relativeCycleClass_empty _ _ hcyc hrel e'.symm
  rw [intCast_int] at hv
  obtain ⟨w, hw⟩ := hc φ.1 φ.2.2
  rw [h0] at hw
  simp only [zero_mul, mul_zero, zero_smul, add_zero, sub_zero] at hw
  set b : Cochain ℤ (TubeTorus (m + 2)) (m + 2) :=
    μ ∘ₗ push ℤ (ContinuousMap.snd : C(TubeTorus (m + 2), HandleSphere (m + 2 + 1))) (m + 2)
    with hb
  have hbc : b ∘ₗ boundary ℤ (m + 2) = 0 := cocycle_push _ hμ
  have hbm : b (torusMeridianChain (m + 2)) = 1 := by
    change μ (push ℤ (ContinuousMap.snd : C(TubeTorus (m + 2), HandleSphere (m + 2 + 1))) (m + 2)
      (push ℤ (torusMeridian (m + 2)) (m + 2) (sphereChain (m + 2)))) = 1
    rw [push_comp, show (ContinuousMap.snd :
        C(TubeTorus (m + 2), HandleSphere (m + 2 + 1))).comp (torusMeridian (m + 2)) =
          ContinuousMap.id _ from rfl, push_id]
    exact hμ1
  have e1 : torusMeridianChain (m + 2) = boundary ℤ (m + 2) w - boundary ℤ (m + 2) v := by
    rw [hw, hv]
    abel
  have h1 := congrArg b e1
  rw [hbm, map_sub, cocycle_apply_boundary hbc, cocycle_apply_boundary hbc, sub_zero] at h1
  exact one_ne_zero h1

end Novikov.WallSurgery.Odd
