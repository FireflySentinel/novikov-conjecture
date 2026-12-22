module

public import Novikov.HomotopySphere.EvenSurgery.Naturality
public import Novikov.HomotopySphere.OddSurgery.Linking.Sphere
public import Novikov.HomotopySphere.OddSurgery.Primitive

@[expose] public section

noncomputable section

open Set Function Metric Topology unitInterval AddSubgroup
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open Novikov.LefschetzDuality
open scoped Manifold ContDiff

namespace Novikov.HomotopySphere.OddSurgery

open SmoothCobordism (CompactManifold SurgeryTube HandleSphere)

universe u

section Sphere

variable (m : ℕ)

local notation "S" => HandleSphere (m + 2 + 1)

lemma pathConnectedSpace_handleSphere : PathConnectedSpace S := by
  refine isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_sphere ?_ 0 zero_le_one)
  rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
  exact_mod_cast (by omega : 1 < m + 2 + 1)

def sphereFirst (u₀ : S) : C(S, S × S) :=
  (ContinuousMap.id S).prodMk (ContinuousMap.const S u₀)

def sphereSecond (u₀ : S) : C(S, S × S) :=
  (ContinuousMap.const S u₀).prodMk (ContinuousMap.id S)

lemma homology_sphere_prod_eq (u₀ : S) (b : Homology ℤ (S × S) (m + 2)) :
    b = homologyHom (sphereFirst m u₀) (m + 2) (homologyHom (prodFst S S) (m + 2) b) +
      homologyHom (sphereSecond m u₀) (m + 2)
        (homologyHom ⟨Prod.snd, continuous_snd⟩ (m + 2) b) := by
  have := pathConnectedSpace_handleSphere m
  rw [← sub_eq_zero]
  refine homology_prod_sphere_eq_zero (m + 2) S _ ?_ fun _ => ?_
  · rw [map_sub, map_add, homologyHom_comp_apply ⟨Prod.snd, continuous_snd⟩ (sphereFirst m u₀),
      homologyHom_comp_apply ⟨Prod.snd, continuous_snd⟩ (sphereSecond m u₀),
      show (⟨Prod.snd, continuous_snd⟩ : C(S × S, S)).comp (sphereFirst m u₀) =
        ContinuousMap.const S u₀ from rfl,
      show (⟨Prod.snd, continuous_snd⟩ : C(S × S, S)).comp (sphereSecond m u₀) =
        ContinuousMap.id S from rfl, homologyHom_const, homologyHom_id_apply, zero_add, sub_self]
  · rw [map_sub, map_add, homologyHom_comp_apply (prodFst S S) (sphereFirst m u₀),
      homologyHom_comp_apply (prodFst S S) (sphereSecond m u₀),
      show (prodFst S S).comp (sphereFirst m u₀) = ContinuousMap.id S from rfl,
      show (prodFst S S).comp (sphereSecond m u₀) = ContinuousMap.const S u₀ from rfl,
      homologyHom_const, homologyHom_id_apply, add_zero, sub_self]

lemma exists_functional_of_generator {w : Homology ℤ S (m + 2)} (hw : zmultiples w = ⊤) :
    ∃ lam : Homology ℤ S (m + 2) →ₗ[ℤ] ℤ, lam w = 1 := by
  obtain ⟨⟨e⟩, -⟩ := exists_homology_sphere_equiv m
  obtain ⟨r, hr⟩ := mem_zmultiples_iff.1 (show e.symm 1 ∈ zmultiples w from hw ▸ mem_top _)
  have h : r * e w = 1 := by
    have h := congrArg e hr
    rwa [map_zsmul, e.apply_symm_apply, smul_eq_mul] at h
  refine ⟨e w • e.toLinearMap, ?_⟩
  change e w * e w = 1
  rcases Int.isUnit_iff.1 (IsUnit.of_mul_eq_one_right r h) with h1 | h1 <;> rw [h1] <;> norm_num

lemma exists_eq_zsmul_of_generator {w : Homology ℤ S (m + 2)} (hw : zmultiples w = ⊤)
    (y : Homology ℤ S (m + 2)) : ∃ n : ℤ, y = n • w := by
  obtain ⟨n, hn⟩ := mem_zmultiples_iff.1 (show y ∈ zmultiples w from hw ▸ mem_top _)
  exact ⟨n, hn.symm⟩

end Sphere

section Tube

variable {m : ℕ} {V : CompactManifold.{u} (manifoldModel (2 * (m + 2) + 1))}
  (T : SurgeryTube V (m + 2 + 1) (m + 2))

local notation "S" => HandleSphere (m + 2 + 1)
local notation "E" => EuclideanSpace ℝ (Fin (m + 2 + 1))

abbrev tubeFar : Set V := tubeOutside T (1 / 4)

lemma mem_tubeFar (s : S) {v : E} (hv : 1 / 4 < ‖v‖) : T.toFun (s, v) ∈ tubeFar T :=
  mapsTo_tubeOutside T (1 / 4) (show (s, v) ∈ tubeOuter (m + 2) (1 / 4) from hv)

lemma norm_half_sphere (y : S) : ‖(1 / 2 : ℝ) • (y : E)‖ = 1 / 2 := by
  rw [norm_smul, norm_sphere, Real.norm_of_nonneg (by norm_num), mul_one]

lemma quarter_lt_half_sphere (y : S) : 1 / 4 < ‖(1 / 2 : ℝ) • (y : E)‖ := by
  rw [norm_half_sphere]
  norm_num

def farProduct : C(S × S, tubeFar T) :=
  ⟨fun p => ⟨T.toFun (p.1, (1 / 2 : ℝ) • (p.2 : E)),
      mem_tubeFar T p.1 (quarter_lt_half_sphere p.2)⟩,
    ((tubeMap T).continuous.comp (continuous_fst.prodMk
      ((continuous_subtype_val.comp continuous_snd).const_smul (1 / 2 : ℝ)))).subtype_mk _⟩

def farParallel (φ : C(S, S)) : C(S, tubeFar T) :=
  (farProduct T).comp ((ContinuousMap.id S).prodMk φ)

def farMeridian (u₀ : S) : C(S, tubeFar T) := (farProduct T).comp (sphereSecond m u₀)

lemma homology_farParallel (u₀ : S) (φ : C(S, S)) (w : Homology ℤ S (m + 2)) (d : ℤ)
    (hφ : homologyHom φ (m + 2) w = d • w) :
    homologyHom (farParallel T φ) (m + 2) w =
      homologyHom (farParallel T (ContinuousMap.const S u₀)) (m + 2) w +
        d • homologyHom (farMeridian T u₀) (m + 2) w := by
  have h := homology_sphere_prod_eq m u₀ (homologyHom ((ContinuousMap.id S).prodMk φ) (m + 2) w)
  rw [homologyHom_comp_apply (prodFst S S), homologyHom_comp_apply ⟨Prod.snd, continuous_snd⟩,
    show (prodFst S S).comp ((ContinuousMap.id S).prodMk φ) = ContinuousMap.id S from rfl,
    show (⟨Prod.snd, continuous_snd⟩ : C(S × S, S)).comp ((ContinuousMap.id S).prodMk φ) = φ
      from rfl, homologyHom_id_apply, hφ, map_zsmul (homologyHom (sphereSecond m u₀) (m + 2))] at h
  have h' := congrArg (homologyHom (farProduct T) (m + 2)) h
  rw [map_add, map_zsmul (homologyHom (farProduct T) (m + 2)), homologyHom_comp_apply,
    homologyHom_comp_apply, homologyHom_comp_apply] at h'
  exact h'

lemma norm_far_ne_zero (p : tubeMap T ⁻¹' tubeFar T) : ‖p.1.2‖ ≠ 0 := by
  have h : p.1 ∈ tubeOuter (m + 2) (1 / 4) := by
    rw [← preimage_tubeOutside T]
    exact p.2
  have h' : 1 / 4 < ‖p.1.2‖ := h
  linarith

lemma norm_far_direction (p : tubeMap T ⁻¹' tubeFar T) :
    (‖p.1.2‖⁻¹ • p.1.2 : E) ∈ sphere (0 : E) 1 := by
  rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
    inv_mul_cancel₀ (norm_far_ne_zero T p)]

lemma continuous_far_direction :
    Continuous fun p : tubeMap T ⁻¹' tubeFar T => (‖p.1.2‖⁻¹ • p.1.2 : E) := by
  have h : Continuous fun p : tubeMap T ⁻¹' tubeFar T => (p.1.2 : E) :=
    continuous_snd.comp continuous_subtype_val
  exact (h.norm.inv₀ (norm_far_ne_zero T)).smul h

def farRadial : C(tubeMap T ⁻¹' tubeFar T, S × S) :=
  ⟨fun p => (p.1.1, ⟨‖p.1.2‖⁻¹ • p.1.2, norm_far_direction T p⟩),
    (continuous_fst.comp continuous_subtype_val).prodMk
      ((continuous_far_direction T).subtype_mk (norm_far_direction T))⟩

def farSection : C(S × S, tubeMap T ⁻¹' tubeFar T) :=
  ⟨fun p => ⟨(p.1, (1 / 2 : ℝ) • (p.2 : E)), mem_tubeFar T p.1 (quarter_lt_half_sphere p.2)⟩,
    (continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd).const_smul
      (1 / 2 : ℝ))).subtype_mk _⟩

lemma farSection_radial :
    ((farSection T).comp (farRadial T)).Homotopic (ContinuousMap.id _) := by
  have h4 (p : tubeMap T ⁻¹' tubeFar T) : 1 / 4 < ‖p.1.2‖ := by
    have h : p.1 ∈ tubeOuter (m + 2) (1 / 4) := by
      rw [← preimage_tubeOutside T]
      exact p.2
    exact h
  have hn (p : tubeMap T ⁻¹' tubeFar T) : ‖p.1.2‖ ≠ 0 := by
    have := h4 p
    linarith
  let c (z : I × (tubeMap T ⁻¹' tubeFar T)) : ℝ :=
    (1 - (z.1 : ℝ)) * ((1 / 2) * ‖z.2.1.2‖⁻¹) + z.1
  have hnorm (z : I × (tubeMap T ⁻¹' tubeFar T)) :
      ‖c z • z.2.1.2‖ = (1 - (z.1 : ℝ)) * (1 / 2) + z.1 * ‖z.2.1.2‖ := by
    have h0 : 0 ≤ c z := add_nonneg (mul_nonneg (sub_nonneg.2 z.1.2.2) (by positivity)) z.1.2.1
    rw [norm_smul, Real.norm_of_nonneg h0]
    change ((1 - (z.1 : ℝ)) * ((1 / 2) * ‖z.2.1.2‖⁻¹) + z.1) * ‖z.2.1.2‖ = _
    have := hn z.2
    field_simp
  have hmem (z : I × (tubeMap T ⁻¹' tubeFar T)) :
      T.toFun (z.2.1.1, c z • z.2.1.2) ∈ tubeFar T := by
    refine mem_tubeFar T _ ?_
    rw [hnorm]
    have h1 := h4 z.2
    have h2 := z.1.2.1
    have h3 := z.1.2.2
    rcases eq_or_lt_of_le h2 with h | h
    · rw [← h]
      norm_num
    · have a := mul_lt_mul_of_pos_left h1 h
      have b : (1 - (z.1 : ℝ)) * (1 / 4) ≤ (1 - (z.1 : ℝ)) * (1 / 2) :=
        mul_le_mul_of_nonneg_left (by norm_num) (sub_nonneg.2 h3)
      linarith
  have hc : Continuous c := by
    have h1 : Continuous fun z : I × (tubeMap T ⁻¹' tubeFar T) => (z.1 : ℝ) :=
      continuous_subtype_val.comp continuous_fst
    have h2 : Continuous fun z : I × (tubeMap T ⁻¹' tubeFar T) => ‖z.2.1.2‖⁻¹ :=
      ((continuous_snd.comp (continuous_subtype_val.comp continuous_snd)).norm).inv₀
        fun z => hn z.2
    exact ((continuous_const.sub h1).mul (continuous_const.mul h2)).add h1
  refine ⟨{ toFun := fun z => ⟨(z.2.1.1, c z • z.2.1.2), hmem z⟩
            continuous_toFun := Continuous.subtype_mk ((continuous_fst.comp
              (continuous_subtype_val.comp continuous_snd)).prodMk (hc.smul
                (continuous_snd.comp (continuous_subtype_val.comp continuous_snd)))) _
            map_zero_left := fun p => ?_
            map_one_left := fun p => ?_ }⟩
  · refine Subtype.ext (Prod.ext rfl ?_)
    change c (0, p) • p.1.2 = (1 / 2 : ℝ) • ‖p.1.2‖⁻¹ • p.1.2
    rw [smul_smul]
    congr 1
    change (1 - ((0 : I) : ℝ)) * ((1 / 2) * ‖p.1.2‖⁻¹) + ((0 : I) : ℝ) = _
    rw [Set.Icc.coe_zero, sub_zero, one_mul, add_zero]
  · refine Subtype.ext (Prod.ext rfl ?_)
    change c (1, p) • p.1.2 = p.1.2
    have : c (1, p) = 1 := by
      change (1 - ((1 : I) : ℝ)) * ((1 / 2) * ‖p.1.2‖⁻¹) + ((1 : I) : ℝ) = 1
      rw [Set.Icc.coe_one, sub_self, zero_mul, zero_add]
    rw [this, one_smul]

lemma farSection_radial_homology (n : ℕ) (a : Homology ℤ (tubeMap T ⁻¹' tubeFar T) n) :
    homologyHom (farSection T) n (homologyHom (farRadial T) n a) = a := by
  rw [homologyHom_comp_apply, homologyHom_congr (farSection_radial T), homologyHom_id_apply]

lemma prodFst_farRadial (n : ℕ) (a : Homology ℤ (tubeMap T ⁻¹' tubeFar T) n) :
    homologyHom (prodFst S S) n (homologyHom (farRadial T) n a) =
      homologyHom (prodFst S E) n
        (homologyHom (Chains.inclusion (tubeMap T ⁻¹' tubeFar T)) n a) := by
  rw [homologyHom_comp_apply, homologyHom_comp_apply]
  rfl

lemma exists_eq_zsmul_farMeridian (u₀ : S) {w : Homology ℤ S (m + 2)} (hw : zmultiples w = ⊤)
    (x : Homology ℤ (tubeFar T) (m + 2))
    (hx : homologyHom (Chains.inclusion (tubeFar T)) (m + 2) x = 0) :
    ∃ n : ℤ, x = n • homologyHom (farMeridian T u₀) (m + 2) w := by
  obtain ⟨a, ha0, hax⟩ := exists_eq_boundary_of_inclusion_eq_zero (tubeMap T)
    (isOpen_tubeOutside T (1 / 4)) T.isSmoothOpenEmbedding.isOpenEmbedding
    (range_union_tubeOutside T (1 / 4)) (m + 2) x hx
  have h := homology_sphere_prod_eq m u₀ (homologyHom (farRadial T) (m + 2) a)
  rw [prodFst_farRadial, ha0, map_zero, map_zero, zero_add] at h
  obtain ⟨n, hn⟩ := exists_eq_zsmul_of_generator m hw
    (homologyHom ⟨Prod.snd, continuous_snd⟩ (m + 2) (homologyHom (farRadial T) (m + 2) a))
  rw [hn, map_zsmul (homologyHom (sphereSecond m u₀) (m + 2))] at h
  have h' := congrArg (homologyHom (farSection T) (m + 2)) h
  rw [farSection_radial_homology, map_zsmul (homologyHom (farSection T) (m + 2))] at h'
  refine ⟨n, ?_⟩
  rw [← hax, h', map_zsmul (homologyHom ((tubeMap T).restrictPreimage (tubeFar T)) (m + 2)),
    homologyHom_comp_apply, homologyHom_comp_apply]
  rfl

lemma inclusion_farMeridian (u₀ : S) (w : Homology ℤ S (m + 2)) :
    homologyHom (Chains.inclusion (tubeFar T)) (m + 2)
      (homologyHom (farMeridian T u₀) (m + 2) w) = 0 := by
  have h : ((Chains.inclusion (tubeFar T)).comp (farMeridian T u₀)).Homotopic
      (ContinuousMap.const S (T.toFun (u₀, 0))) :=
    ⟨{ toFun := fun p => T.toFun (u₀, ((1 - (p.1 : ℝ)) * (1 / 2)) • (p.2 : E))
       continuous_toFun := (tubeMap T).continuous.comp (continuous_const.prodMk
         (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
           continuous_const).smul (continuous_subtype_val.comp continuous_snd)))
       map_zero_left := fun y => by
         change T.toFun (u₀, ((1 - ((0 : I) : ℝ)) * (1 / 2)) • (y : E)) =
           T.toFun (u₀, (1 / 2 : ℝ) • (y : E))
         rw [Set.Icc.coe_zero, sub_zero, one_mul]
       map_one_left := fun y => by
         change T.toFun (u₀, ((1 - ((1 : I) : ℝ)) * (1 / 2)) • (y : E)) = T.toFun (u₀, 0)
         rw [Set.Icc.coe_one, sub_self, zero_mul, zero_smul] }⟩
  rw [homologyHom_comp_apply, homologyHom_congr h, homologyHom_const]

lemma inclusion_farParallel (u₀ : S) (w : Homology ℤ S (m + 2)) :
    homologyHom (Chains.inclusion (tubeFar T)) (m + 2)
      (homologyHom (farParallel T (ContinuousMap.const S u₀)) (m + 2) w) =
      homologyHom (coreMap T) (m + 2) w := by
  have h : (coreMap T).Homotopic
      ((Chains.inclusion (tubeFar T)).comp (farParallel T (ContinuousMap.const S u₀))) :=
    ⟨{ toFun := fun p => T.toFun (p.2, ((p.1 : ℝ) * (1 / 2)) • (u₀ : E))
       continuous_toFun := (tubeMap T).continuous.comp (continuous_snd.prodMk
         (((continuous_subtype_val.comp continuous_fst).mul continuous_const).smul
           continuous_const))
       map_zero_left := fun s => by
         change T.toFun (s, (((0 : I) : ℝ) * (1 / 2)) • (u₀ : E)) = T.toFun (s, 0)
         rw [Set.Icc.coe_zero, zero_mul, zero_smul]
       map_one_left := fun s => by
         change T.toFun (s, (((1 : I) : ℝ) * (1 / 2)) • (u₀ : E)) =
           T.toFun (s, (1 / 2 : ℝ) • (u₀ : E))
         rw [Set.Icc.coe_one, one_mul] }⟩
  rw [homologyHom_comp_apply, homologyHom_congr h]

end Tube

end Novikov.HomotopySphere.OddSurgery
