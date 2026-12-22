module

public import Novikov.WallSurgery.Tori.Target
public import Novikov.WallSurgery.Tori.PoincareDuality
public import Novikov.SmoothCobordism.LevelGroup.Complement
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.Complex.Isometry
public import Mathlib.Geometry.Euclidean.Inversion.Calculus

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace Module
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open scoped unitInterval

namespace Novikov.WallSurgery.Tori

open _root_.Novikov.WallSurgery.Even (IsPoincarePair UniversalCover)
open _root_.Novikov.SmoothCobordism (HandleSphere)
open Novikov.LefschetzDuality

section Covers

@[instance_reducible]
def prodAction (G H X Y : Type*) [Monoid G] [Monoid H] [MulAction G X] [MulAction H Y] :
    MulAction (G × H) (X × Y) where
  smul g x := (g.1 • x.1, g.2 • x.2)
  one_smul x := Prod.ext (one_smul G x.1) (one_smul H x.2)
  mul_smul g h x := Prod.ext (mul_smul g.1 h.1 x.1) (mul_smul g.2 h.2 x.2)

@[instance_reducible]
def translationAction (n : ℕ) : MulAction (FreeAbelian n) (Fin n → ℝ) where
  smul g x := x + fun i => (Multiplicative.toAdd g i : ℝ)
  one_smul x := by
    change x + _ = x
    exact funext fun i => by simp
  mul_smul g h x := by
    change x + _ = (x + _) + _
    refine funext fun i => ?_
    simp only [Pi.add_apply, toAdd_mul, Int.cast_add]
    ring

attribute [local instance] translationAction

theorem continuous_translation (n : ℕ) (g : FreeAbelian n) :
    Continuous fun x : Fin n → ℝ => g • x := by
  change Continuous fun x : Fin n → ℝ => x + fun i => (Multiplicative.toAdd g i : ℝ)
  fun_prop

def torusCover (n : ℕ) : UniversalCover (FreeAbelian n) (Torus n) where
  space := Fin n → ℝ
  action := translationAction n
  continuousConstSMul := ⟨continuous_translation n⟩
  simplyConnected := inferInstanceAs (SimplyConnectedSpace (Fin n → ℝ))
  proj := ⟨torusMk, continuous_torusMk n⟩
  isQuotientCoveringMap := by
    have ho : IsOpenMap (torusMk (n := n)) :=
      IsOpenMap.piMap (fun _ => QuotientAddGroup.isOpenMap_coe)
        (Filter.Eventually.of_forall fun _ => QuotientAddGroup.mk_surjective)
    have hs : Surjective (torusMk (n := n)) :=
      Surjective.piMap fun _ => QuotientAddGroup.mk_surjective
    refine
      { toIsQuotientMap := ho.isQuotientMap (continuous_torusMk n) hs
        continuous_const_smul := continuous_translation n
        apply_eq_iff_mem_orbit := fun {x y} => ?_
        disjoint := fun e => ?_ }
    · constructor
      · intro h
        choose m hm using (torusMk_eq_iff _ _).1 h
        exact ⟨Multiplicative.ofAdd m, funext fun i => (hm i).symm⟩
      · rintro ⟨g, rfl⟩
        exact torusMk_add_intCast y (Multiplicative.toAdd g)
    · refine ⟨ball e (1 / 2), ball_mem_nhds _ (by norm_num), ?_⟩
      rintro g ⟨z, ⟨w, hw, rfl⟩, hz⟩
      have h : dist (w + fun i => (Multiplicative.toAdd g i : ℝ)) w < 1 := by
        refine (dist_triangle_right _ _ e).trans_lt ?_
        have h₁ : dist (w + fun i => (Multiplicative.toAdd g i : ℝ)) e < 1 / 2 := hz
        have h₂ : dist w e < 1 / 2 := hw
        linarith
      rw [dist_self_add_left, pi_norm_lt_iff one_pos] at h
      refine Multiplicative.toAdd.injective (funext fun i => ?_)
      have hi := h i
      rw [Real.norm_eq_abs, ← Int.cast_abs, ← Int.cast_one, Int.cast_lt] at hi
      exact Int.abs_lt_one_iff.1 hi

def prodCover {G H X Y : Type} [Group G] [Group H] [TopologicalSpace X] [TopologicalSpace Y]
    (U : UniversalCover G X) (V : UniversalCover H Y) : UniversalCover (G × H) (X × Y) where
  space := U.space × V.space
  action := prodAction G H U.space V.space
  continuousConstSMul := by
    let := prodAction G H U.space V.space
    exact ⟨fun g => (continuous_const_smul g.1).prodMap (continuous_const_smul g.2)⟩
  simplyConnected := Novikov.SmoothCobordism.LevelGroup.simplyConnectedSpace_prod
  proj := U.proj.prodMap V.proj
  isQuotientCoveringMap := by
    let := prodAction G H U.space V.space
    have hU := U.isQuotientCoveringMap
    have hV := V.isQuotientCoveringMap
    refine
      { toIsQuotientMap := (hU.isCoveringMap.isOpenMap.prodMap
          hV.isCoveringMap.isOpenMap).isQuotientMap (U.proj.prodMap V.proj).continuous
          (hU.surjective.prodMap hV.surjective)
        continuous_const_smul := fun g =>
          (continuous_const_smul g.1).prodMap (continuous_const_smul g.2)
        apply_eq_iff_mem_orbit := fun {x y} => ?_
        disjoint := fun e => ?_ }
    · constructor
      · intro h
        obtain ⟨g, hg⟩ := hU.apply_eq_iff_mem_orbit.1 (congrArg Prod.fst h)
        obtain ⟨k, hk⟩ := hV.apply_eq_iff_mem_orbit.1 (congrArg Prod.snd h)
        exact ⟨(g, k), Prod.ext hg hk⟩
      · rintro ⟨g, rfl⟩
        exact Prod.ext (hU.apply_eq_iff_mem_orbit.2 ⟨g.1, rfl⟩)
          (hV.apply_eq_iff_mem_orbit.2 ⟨g.2, rfl⟩)
    · obtain ⟨S, hS, hS'⟩ := hU.disjoint e.1
      obtain ⟨T, hT, hT'⟩ := hV.disjoint e.2
      refine ⟨S ×ˢ T, prod_mem_nhds hS hT, fun g => ?_⟩
      rintro ⟨_, ⟨w, hw, rfl⟩, hz⟩
      exact Prod.ext (hS' g.1 ⟨_, ⟨w.1, hw.1, rfl⟩, hz.1⟩) (hT' g.2 ⟨_, ⟨w.2, hw.2, rfl⟩, hz.2⟩)

attribute [local instance] trivialDeck

def selfCover (X : Type) [TopologicalSpace X] [SimplyConnectedSpace X] :
    UniversalCover PUnit.{1} X where
  space := X
  action := trivialDeck X
  continuousConstSMul := ⟨fun _ => continuous_id⟩
  simplyConnected := inferInstance
  proj := ContinuousMap.id X
  isQuotientCoveringMap := trivialDeck_covering X

def circleSphere : Torus 1 ≃ₜ HandleSphere 2 :=
  (Homeomorph.funUnique (Fin 1) (AddCircle (1 : ℝ))).trans
    ((AddCircle.homeomorphCircle one_ne_zero).trans
      (Complex.orthonormalBasisOneI.repr.toHomeomorph.subtype
        (p := fun z : ℂ => z ∈ sphere (0 : ℂ) 1)
        (q := fun y => y ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) fun z => by
          rw [mem_sphere_zero_iff_norm, mem_sphere_zero_iff_norm]
          change ‖z‖ = 1 ↔ ‖Complex.orthonormalBasisOneI.repr z‖ = 1
          rw [LinearIsometryEquiv.norm_map]))

theorem pathConnectedSpace_sphere (k : ℕ) : PathConnectedSpace (HandleSphere (k + 2)) := by
  refine isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_sphere ?_ _ zero_le_one)
  rw [← finrank_eq_rank, finrank_euclideanSpace_fin]
  exact_mod_cast (by omega : 1 < k + 2)

theorem exists_sphereCover (k : ℕ) :
    ∃ (G : Type) (_ : Group G), Nonempty (UniversalCover G (HandleSphere (k + 2))) := by
  have := pathConnectedSpace_sphere k
  cases k with
  | zero => exact ⟨_, inferInstance, ⟨transportCover (torusCover 1) circleSphere⟩⟩
  | succ k =>
    have : SimplyConnectedSpace (HandleSphere (k + 1 + 2)) :=
      Novikov.SmoothCobordism.Slide.simplyConnectedSpace_sphere
        (by rw [finrank_euclideanSpace_fin]; omega)
    exact ⟨_, inferInstance, ⟨selfCover _⟩⟩

end Covers

section Charts

theorem isPositiveTransition_self {X V : Type*} [TopologicalSpace X] [NormedAddCommGroup V]
    [NormedSpace ℝ V] (e : OpenPartialHomeomorph X V) : IsPositiveTransition e e := by
  intro z hz
  refine ⟨ContinuousLinearMap.id ℝ V, ?_, ?_⟩
  · refine (hasFDerivAt_id z).congr_of_eventuallyEq <| Filter.eventually_of_mem
      ((e.symm.trans e).open_source.mem_nhds hz) fun w hw => ?_
    exact e.right_inv hw.1
  · change 0 < LinearMap.det (LinearMap.id : V →ₗ[ℝ] V)
    rw [LinearMap.det_id]
    exact one_pos

theorem torusChart_cover {n : ℕ} (t : Torus n) :
    ∃ a : Fin n → ℝ, t ∈ (torusChart a).symm.source := by
  have h : ∀ i, ∃ a : ℝ, t i ≠ (a : AddCircle (1 : ℝ)) := by
    intro i
    obtain ⟨r, hr⟩ := QuotientAddGroup.mk_surjective (t i)
    refine ⟨r + 1 / 2, fun h => ?_⟩
    have e : ((r + 1 / 2 : ℝ) : AddCircle (1 : ℝ)) = (r : AddCircle (1 : ℝ)) :=
      h.symm.trans hr.symm
    rw [AddCircle.coe_add, add_eq_left, AddCircle.coe_eq_zero_iff] at e
    obtain ⟨m, hm⟩ := e
    rw [zsmul_one] at hm
    have h2 : (2 * m : ℤ) = 1 := by
      have : (2 : ℝ) * m = 1 := by
        rw [hm]
        norm_num
      exact_mod_cast this
    omega
  choose a ha using h
  refine ⟨a, ?_⟩
  simp [torusChart, Set.mem_pi, ha]

theorem isPositiveTransition_torus {n : ℕ} (a b : Fin n → ℝ) :
    IsPositiveTransition (torusChart a).symm (torusChart b).symm := by
  intro z hz
  set T := (torusChart a).symm.symm.trans (torusChart b).symm with hT
  have hcont : ContinuousAt T z := T.continuousAt hz
  have he : ∀ᶠ y in 𝓝 z, torusMk (T y) = torusMk (id y) := by
    refine Filter.eventually_of_mem (T.open_source.mem_nhds hz) fun y hy => ?_
    exact (torusChart b).right_inv hy.2
  obtain ⟨m, hm⟩ := exists_eventually_eq_add_intCast hcont continuousAt_id he
  refine ⟨ContinuousLinearMap.id ℝ _, ?_, ?_⟩
  · exact ((hasFDerivAt_id z).add_const fun i => (m i : ℝ)).congr_of_eventuallyEq hm
  · change 0 < LinearMap.det (LinearMap.id : (Fin n → ℝ) →ₗ[ℝ] _)
    rw [LinearMap.det_id]
    exact one_pos

def sphereProj (k : ℕ) (s : ℝ) (x : EuclideanSpace ℝ (Fin (k + 2))) :
    EuclideanSpace ℝ (Fin (k + 1)) :=
  (1 - s * x 0)⁻¹ • WithLp.toLp 2 fun i => x i.succ

def sphereInv (k : ℕ) (s : ℝ) (y : EuclideanSpace ℝ (Fin (k + 1))) :
    EuclideanSpace ℝ (Fin (k + 2)) :=
  WithLp.toLp 2 (Fin.cons (s * (‖y‖ ^ 2 - 1) / (‖y‖ ^ 2 + 1))
    fun i => 2 * y i / (‖y‖ ^ 2 + 1))

variable {k : ℕ} {s : ℝ}

theorem sphereInv_zero (y : EuclideanSpace ℝ (Fin (k + 1))) :
    sphereInv k s y 0 = s * (‖y‖ ^ 2 - 1) / (‖y‖ ^ 2 + 1) := rfl

theorem sphereInv_succ (y : EuclideanSpace ℝ (Fin (k + 1))) (i : Fin (k + 1)) :
    sphereInv k s y i.succ = 2 * y i / (‖y‖ ^ 2 + 1) := rfl

theorem toLp_sphereInv (y : EuclideanSpace ℝ (Fin (k + 1))) :
    (WithLp.toLp 2 fun i : Fin (k + 1) => sphereInv k s y i.succ) =
      (2 / (‖y‖ ^ 2 + 1)) • y := by
  refine PiLp.ext fun i => ?_
  change 2 * y i / (‖y‖ ^ 2 + 1) = 2 / (‖y‖ ^ 2 + 1) * y i
  ring

theorem norm_sphereInv (hs : s * s = 1) (y : EuclideanSpace ℝ (Fin (k + 1))) :
    ‖sphereInv k s y‖ = 1 := by
  have h0 : (0 : ℝ) < ‖y‖ ^ 2 + 1 := by positivity
  have h : ‖sphereInv k s y‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ, sphereInv_zero]
    simp only [sphereInv_succ]
    have e : ∑ i, (2 * y i / (‖y‖ ^ 2 + 1)) ^ 2 = 4 * ‖y‖ ^ 2 / (‖y‖ ^ 2 + 1) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq y, Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [div_pow]
      ring
    have e' : (s * (‖y‖ ^ 2 - 1) / (‖y‖ ^ 2 + 1)) ^ 2 =
        (‖y‖ ^ 2 - 1) ^ 2 / (‖y‖ ^ 2 + 1) ^ 2 := by
      rw [div_pow, mul_pow, sq s, hs, one_mul]
    rw [e, e', ← add_div, div_eq_one_iff_eq (pow_ne_zero _ h0.ne')]
    ring
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h

theorem sphereProj_sphereInv (hs : s * s = 1) (y : EuclideanSpace ℝ (Fin (k + 1))) :
    sphereProj k s (sphereInv k s y) = y := by
  have h0 : (0 : ℝ) < ‖y‖ ^ 2 + 1 := by positivity
  have e : 1 - s * sphereInv k s y 0 = 2 / (‖y‖ ^ 2 + 1) := by
    rw [sphereInv_zero, ← mul_div_assoc, ← mul_assoc, hs, one_mul]
    field_simp
    ring
  rw [sphereProj, e, toLp_sphereInv, inv_smul_smul₀ (div_ne_zero two_ne_zero h0.ne')]

theorem sphereProj_neg_sphereInv (hs : s * s = 1) (y : EuclideanSpace ℝ (Fin (k + 1))) :
    sphereProj k (-s) (sphereInv k s y) = (‖y‖ ^ 2)⁻¹ • y := by
  have h0 : (0 : ℝ) < ‖y‖ ^ 2 + 1 := by positivity
  have e : 1 - -s * sphereInv k s y 0 = 2 * ‖y‖ ^ 2 / (‖y‖ ^ 2 + 1) := by
    rw [sphereInv_zero, neg_mul, sub_neg_eq_add, ← mul_div_assoc, ← mul_assoc, hs, one_mul]
    field_simp
    ring
  rw [sphereProj, e, toLp_sphereInv, smul_smul]
  congr 1
  rcases eq_or_ne (‖y‖ ^ 2) 0 with h | h
  · simp [h]
  · field_simp

theorem sphereInv_sphereProj (hs : s * s = 1) (x : EuclideanSpace ℝ (Fin (k + 2)))
    (hx : ‖x‖ = 1) (hx0 : s * x 0 ≠ 1) : sphereInv k s (sphereProj k s x) = x := by
  set a := s * x 0 with ha
  have h1 : 1 - a ≠ 0 := sub_ne_zero.2 (Ne.symm hx0)
  set x' : EuclideanSpace ℝ (Fin (k + 1)) := WithLp.toLp 2 fun i => x i.succ with hx'
  have haa : a * a = x 0 ^ 2 := by
    rw [ha, mul_mul_mul_comm, hs, one_mul, sq]
  have hn : ‖x'‖ ^ 2 = (1 - a) * (1 + a) := by
    have h : ‖x‖ ^ 2 = x 0 ^ 2 + ‖x'‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ]
    rw [hx] at h
    linear_combination -h + haa
  have hy : ‖sphereProj k s x‖ ^ 2 = (1 + a) / (1 - a) := by
    rw [sphereProj, ← ha, ← hx', norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hn]
    field_simp
  have h2 : ‖sphereProj k s x‖ ^ 2 + 1 = 2 / (1 - a) := by
    rw [hy]
    field_simp
    ring
  have h3 : ‖sphereProj k s x‖ ^ 2 - 1 = 2 * a / (1 - a) := by
    rw [hy]
    field_simp
    ring
  refine PiLp.ext fun i => ?_
  refine Fin.cases ?_ (fun i => ?_) i
  · rw [sphereInv_zero, h2, h3]
    have e : s * a = x 0 := by
      rw [ha, ← mul_assoc, hs, one_mul]
    rw [← e]
    field_simp
  · rw [sphereInv_succ, h2]
    have e : sphereProj k s x i = (1 - a)⁻¹ * x i.succ := rfl
    rw [e]
    field_simp

theorem continuous_sphereInv : Continuous (sphereInv k s) := by
  have h0 : ∀ y : EuclideanSpace ℝ (Fin (k + 1)), (‖y‖ ^ 2 + 1) ≠ 0 := fun y => by positivity
  have hn : Continuous fun y : EuclideanSpace ℝ (Fin (k + 1)) => ‖y‖ ^ 2 + 1 := by fun_prop
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  refine Fin.cases ?_ (fun i => ?_) i
  · exact (continuous_const.mul ((continuous_norm.pow 2).sub continuous_const)).div hn h0
  · exact (continuous_const.mul (PiLp.continuous_apply 2 _ i)).div hn h0

def stereoChart (k : ℕ) (s : ℝ) (hs : s * s = 1) :
    OpenPartialHomeomorph (HandleSphere (k + 2)) (EuclideanSpace ℝ (Fin (k + 1))) where
  toFun x := sphereProj k s x.1
  invFun y := ⟨sphereInv k s y, mem_sphere_zero_iff_norm.2 (norm_sphereInv hs y)⟩
  source := {x | s * x.1 0 ≠ 1}
  target := univ
  map_source' _ _ := mem_univ _
  map_target' y _ := by
    have h0 : (0 : ℝ) < ‖y‖ ^ 2 + 1 := by positivity
    change s * sphereInv k s y 0 ≠ 1
    rw [sphereInv_zero, ← mul_div_assoc, ← mul_assoc, hs, one_mul, Ne, div_eq_one_iff_eq h0.ne']
    intro h
    linarith
  left_inv' x hx := Subtype.ext
    (sphereInv_sphereProj hs x.1 (mem_sphere_zero_iff_norm.1 x.2) hx)
  right_inv' y _ := sphereProj_sphereInv hs y
  open_source := isOpen_ne_fun
    (continuous_const.mul ((PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val))
    continuous_const
  open_target := isOpen_univ
  continuousOn_toFun := by
    have h : Continuous fun x : HandleSphere (k + 2) => 1 - s * x.1 0 :=
      continuous_const.sub
        (continuous_const.mul ((PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val))
    refine ContinuousOn.smul (h.continuousOn.inv₀ fun x hx => sub_ne_zero.2 (Ne.symm hx)) ?_
    exact ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i =>
      (PiLp.continuous_apply 2 _ i.succ).comp continuous_subtype_val)).continuousOn
  continuousOn_invFun := (continuous_sphereInv.subtype_mk _).continuousOn

def sphereMirror (k : ℕ) :
    EuclideanSpace ℝ (Fin (k + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (k + 1)) :=
  (ℝ ∙ EuclideanSpace.single (0 : Fin (k + 1)) (1 : ℝ))ᗮ.reflection

def sphereChart (k : ℕ) (b : Bool) :
    OpenPartialHomeomorph (HandleSphere (k + 2)) (EuclideanSpace ℝ (Fin (k + 1))) :=
  cond b (stereoChart k 1 (one_mul 1))
    ((stereoChart k (-1) (by norm_num)).transHomeomorph (sphereMirror k).toHomeomorph)

theorem sphereChart_cover (x : HandleSphere (k + 2)) : ∃ b, x ∈ (sphereChart k b).source := by
  by_cases h : x.1 0 = 1
  · refine ⟨false, ?_⟩
    change -1 * x.1 0 ≠ 1
    rw [h]
    norm_num
  · refine ⟨true, ?_⟩
    change 1 * x.1 0 ≠ 1
    rwa [one_mul]

theorem det_reflection_line {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {v : V} (hv : v ≠ 0) :
    LinearMap.det ((ℝ ∙ v)ᗮ.reflection.toLinearEquiv : V →ₗ[ℝ] V) = -1 := by
  have h := Submodule.det_reflection (ℝ ∙ v)ᗮ
  rw [Submodule.orthogonal_orthogonal, finrank_span_singleton hv, pow_one] at h
  exact h

theorem exists_hasFDerivAt_inversion {y : EuclideanSpace ℝ (Fin (k + 1))} (hy : y ≠ 0) :
    ∃ D : EuclideanSpace ℝ (Fin (k + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (k + 1)),
      HasFDerivAt (fun w : EuclideanSpace ℝ (Fin (k + 1)) => (‖w‖ ^ 2)⁻¹ • w) D y ∧
        D.det < 0 := by
  have h := EuclideanGeometry.hasFDerivAt_inversion (c := (0 : EuclideanSpace ℝ (Fin (k + 1))))
    (R := 1) hy
  have e : EuclideanGeometry.inversion (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 =
      fun w => (‖w‖ ^ 2)⁻¹ • w := by
    funext w
    simp [EuclideanGeometry.inversion, one_div, inv_pow]
  rw [e] at h
  refine ⟨_, h, ?_⟩
  have hd : 0 < (1 / dist y 0) ^ 2 := by
    rw [dist_zero_right]
    have := norm_pos_iff.2 hy
    positivity
  have hr := det_reflection_line (V := EuclideanSpace ℝ (Fin (k + 1)))
    (v := y - 0) (by rwa [sub_zero])
  change LinearMap.det ((1 / dist y 0) ^ 2 •
    ((ℝ ∙ (y - 0))ᗮ.reflection.toLinearEquiv :
      EuclideanSpace ℝ (Fin (k + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (k + 1)))) < 0
  rw [LinearMap.det_smul, hr, mul_neg_one, neg_lt_zero]
  exact pow_pos hd _

theorem det_sphereMirror : LinearMap.det
    ((sphereMirror k).toLinearEquiv : EuclideanSpace ℝ (Fin (k + 1)) →ₗ[ℝ] _) = -1 :=
  det_reflection_line (by
    intro h
    have := congrArg (fun v : EuclideanSpace ℝ (Fin (k + 1)) => v 0) h
    simp at this)

theorem isPositiveTransition_sphere (b c : Bool) :
    IsPositiveTransition (sphereChart k b) (sphereChart k c) := by
  have hdet : ∀ (M : EuclideanSpace ℝ (Fin (k + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (k + 1))),
      M.det < 0 →
      0 < ((sphereMirror k : EuclideanSpace ℝ (Fin (k + 1)) →L[ℝ]
        EuclideanSpace ℝ (Fin (k + 1))).comp M).det ∧
      0 < (M.comp (sphereMirror k : EuclideanSpace ℝ (Fin (k + 1)) →L[ℝ]
        EuclideanSpace ℝ (Fin (k + 1)))).det := by
    intro M hM
    have h1 : LinearMap.det (M : EuclideanSpace ℝ (Fin (k + 1)) →ₗ[ℝ] _) < 0 := hM
    constructor
    · change 0 < LinearMap.det (((sphereMirror k).toLinearEquiv :
        EuclideanSpace ℝ (Fin (k + 1)) →ₗ[ℝ] _) ∘ₗ (M : EuclideanSpace ℝ (Fin (k + 1)) →ₗ[ℝ] _))
      rw [LinearMap.det_comp, det_sphereMirror, neg_one_mul]
      exact neg_pos.2 h1
    · change 0 < LinearMap.det ((M : EuclideanSpace ℝ (Fin (k + 1)) →ₗ[ℝ] _) ∘ₗ
        ((sphereMirror k).toLinearEquiv : EuclideanSpace ℝ (Fin (k + 1)) →ₗ[ℝ] _))
      rw [LinearMap.det_comp, det_sphereMirror, mul_neg_one]
      exact neg_pos.2 h1
  cases b <;> cases c
  · exact isPositiveTransition_self _
  · intro z hz
    have hne : sphereMirror k z ≠ 0 := by
      intro h0
      have h1 : (1 : ℝ) * sphereInv k (-1) ((sphereMirror k).symm z) 0 ≠ 1 := hz.2
      have e : (sphereMirror k).symm z = sphereMirror k z := by
        rw [sphereMirror, Submodule.reflection_symm]
      rw [e, h0, sphereInv_zero, norm_zero] at h1
      norm_num at h1
    obtain ⟨M, hM, hMd⟩ := exists_hasFDerivAt_inversion hne
    refine ⟨_, ?_, (hdet M hMd).2⟩
    have hR : HasFDerivAt (sphereMirror k) (sphereMirror k :
        EuclideanSpace ℝ (Fin (k + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (k + 1))) z :=
      (sphereMirror k).toContinuousLinearEquiv.hasFDerivAt
    refine (hM.comp z hR).congr_of_eventuallyEq (Filter.Eventually.of_forall fun w => ?_)
    have e : (sphereMirror k).symm w = sphereMirror k w := by
      rw [sphereMirror, Submodule.reflection_symm]
    change sphereProj k 1 (sphereInv k (-1) ((sphereMirror k).symm w)) = _
    rw [e]
    have h := sphereProj_neg_sphereInv (k := k) (s := -1) (by norm_num) (sphereMirror k w)
    rwa [neg_neg] at h
  · intro z hz
    have hne : z ≠ 0 := by
      intro h0
      have h1 : (-1 : ℝ) * sphereInv k 1 z 0 ≠ 1 := hz.2
      rw [h0, sphereInv_zero, norm_zero] at h1
      norm_num at h1
    obtain ⟨M, hM, hMd⟩ := exists_hasFDerivAt_inversion hne
    refine ⟨_, ?_, (hdet M hMd).1⟩
    have hR : HasFDerivAt (sphereMirror k) (sphereMirror k :
        EuclideanSpace ℝ (Fin (k + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (k + 1)))
        ((‖z‖ ^ 2)⁻¹ • z) :=
      (sphereMirror k).toContinuousLinearEquiv.hasFDerivAt
    refine (HasFDerivAt.comp (g := sphereMirror k)
      (f := fun w : EuclideanSpace ℝ (Fin (k + 1)) => (‖w‖ ^ 2)⁻¹ • w) z hR
        hM).congr_of_eventuallyEq (Filter.Eventually.of_forall fun w => ?_)
    change sphereMirror k (sphereProj k (-1) (sphereInv k 1 w)) = _
    rw [sphereProj_neg_sphereInv (one_mul 1)]
    rfl
  · exact isPositiveTransition_self _

end Charts

section Pieces

variable {j n : ℕ}

def pieceMap {B : Type} [TopologicalSpace B] (φ : C(B, Disc j)) : C(B × Torus n, Target j n) :=
  φ.prodMap (ContinuousMap.id _)

theorem exists_isPoincarePair_target_of_pieces {m d : ℕ} (h : m + 1 = j + n) (hm : d + n = m)
    {ι : Type} [Fintype ι] [Nonempty ι] {B : Type} [TopologicalSpace B] [T2Space B] [CompactSpace B]
    [PathConnectedSpace B] {G : Type} [Group G] (U : UniversalCover G B) (φ : ι → C(B, Disc j))
    (hφ : ∀ i, Injective (φ i)) (hd : Pairwise (Disjoint on fun i => range (φ i)))
    (hA : ∀ v : Disc j, ‖(v : EuclideanSpace ℝ (Fin j))‖ = 1 ↔ ∃ i, v ∈ range (φ i))
    {α V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (hV : finrank ℝ V = d) (e : α → OpenPartialHomeomorph B V)
    (cover : ∀ x, ∃ a, x ∈ (e a).source) (pos : ∀ a a', IsPositiveTransition (e a) (e a'))
    (hpoint : m = 0 → Nonempty (Unique B) ∧ Nonempty (Unique U.space) ∧ Nonempty (Unique G))
    (s : ι → ℤ) (hs : ∀ i, s i * s i = 1)
    (hnull : ∀ c : Chains ℤ (B × Torus n) m, IsGeneratingCycle m c →
      (∀ m', ∀ h : m = m' + 1, IsFundamentalChain (∅ : Set (B × Torus n)) m' (h ▸ c)) →
      ∑ i, push ℤ (pieceMap (φ i)) m (s i • c) ∈ (singularComplex ℤ (Target j n)).boundaries m) :
    ∃ z : Chains ℤ (targetCover j n).space (m + 1),
      IsPoincarePair (1 : FreeAbelian n →* ℤˣ) (targetCover j n)
        (targetBoundary j n : Set (Target j n)) m z := by
  set A : Set (Target j n) := (targetBoundary j n : Set (Target j n))
  have hmemA : ∀ z : Target j n, z ∈ A ↔ ‖(z.1 : EuclideanSpace ℝ (Fin j))‖ = 1 :=
    fun _ => Iff.rfl
  have hAc : IsClosed A := (targetBoundary j n).closed
  have : CompactSpace A := isCompact_iff_compactSpace.1 hAc.isCompact
  have hnorm : ∀ (a : A) (t : unitInterval),
      ‖(1 - (t : ℝ) / 2) • (a.1.1 : EuclideanSpace ℝ (Fin j))‖ = 1 - (t : ℝ) / 2 := by
    intro a t
    have h₁ : (t : ℝ) ≤ 1 := t.2.2
    rw [norm_smul, (hmemA _).1 a.2, mul_one, Real.norm_of_nonneg (by linarith)]
  let cl : A × unitInterval → Target j n := fun p =>
    (⟨(1 - (p.2 : ℝ) / 2) • (p.1.1.1 : EuclideanSpace ℝ (Fin j)), mem_closedBall_zero_iff.2 (by
      rw [hnorm]
      have := p.2.2.1
      linarith)⟩, p.1.1.2)
  have hclc : Continuous cl := by
    refine (Continuous.subtype_mk ?_ _).prodMk
      (continuous_snd.comp (continuous_subtype_val.comp continuous_fst))
    exact (continuous_const.sub
      ((continuous_subtype_val.comp continuous_snd).div_const 2)).smul
        (continuous_subtype_val.comp (continuous_fst.comp
          (continuous_subtype_val.comp continuous_fst)))
  have hcli : Injective cl := by
    rintro ⟨a, t⟩ ⟨a', t'⟩ h
    have h1 : (1 - (t : ℝ) / 2) • (a.1.1 : EuclideanSpace ℝ (Fin j)) =
        (1 - (t' : ℝ) / 2) • (a'.1.1 : EuclideanSpace ℝ (Fin j)) :=
      congrArg (fun p : Target j n => (p.1 : EuclideanSpace ℝ (Fin j))) h
    have h2 : (cl (a, t)).2 = (cl (a', t')).2 := congrArg Prod.snd h
    have h3 := congrArg norm h1
    rw [hnorm, hnorm] at h3
    have ht : t = t' := Subtype.ext (by linarith)
    subst ht
    have h4 : (1 - (t : ℝ) / 2) ≠ 0 := by
      have := t.2.2
      exact (by linarith : (0 : ℝ) < 1 - (t : ℝ) / 2).ne'
    exact Prod.ext (Subtype.ext (Prod.ext (Subtype.ext (smul_right_injective _ h4 h1)) h2)) rfl
  have hcl : IsClosedEmbedding cl := hclc.isClosedEmbedding hcli
  have h₀ : ∀ a : A, cl (a, 0) = a := by
    intro a
    refine Prod.ext (Subtype.ext ?_) rfl
    change (1 - ((0 : unitInterval) : ℝ) / 2) • (a.1.1 : EuclideanSpace ℝ (Fin j)) = a.1.1
    rw [Set.Icc.coe_zero, zero_div, sub_zero, one_smul]
  have ho : IsOpen (cl '' {p | (p.2 : ℝ) < 1}) := by
    have e : cl '' {p | (p.2 : ℝ) < 1} =
        {z : Target j n | 1 / 2 < ‖(z.1 : EuclideanSpace ℝ (Fin j))‖} := by
      ext z
      constructor
      · rintro ⟨⟨a, t⟩, ht, rfl⟩
        change 1 / 2 < ‖(1 - (t : ℝ) / 2) • (a.1.1 : EuclideanSpace ℝ (Fin j))‖
        rw [hnorm]
        have : (t : ℝ) < 1 := ht
        linarith
      · intro hz
        have hz' : 1 / 2 < ‖(z.1 : EuclideanSpace ℝ (Fin j))‖ := hz
        set r := ‖(z.1 : EuclideanSpace ℝ (Fin j))‖ with hr
        have hr1 : r ≤ 1 := norm_coe_disc_le z.1
        have hr0 : 0 < r := lt_trans (by norm_num) hz'
        have hu : ‖r⁻¹ • (z.1 : EuclideanSpace ℝ (Fin j))‖ = 1 := by
          rw [norm_smul, norm_inv, Real.norm_of_nonneg hr0.le, ← hr, inv_mul_cancel₀ hr0.ne']
        let u : Disc j := ⟨r⁻¹ • (z.1 : EuclideanSpace ℝ (Fin j)),
          mem_closedBall_zero_iff.2 hu.le⟩
        refine ⟨(⟨(u, z.2), (hmemA _).2 hu⟩, ⟨2 * (1 - r), by linarith, by linarith⟩),
          show 2 * (1 - r) < 1 by linarith, Prod.ext (Subtype.ext ?_) rfl⟩
        change (1 - 2 * (1 - r) / 2) • (r⁻¹ • (z.1 : EuclideanSpace ℝ (Fin j))) = z.1
        rw [show 1 - 2 * (1 - r) / 2 = r by ring, smul_inv_smul₀ hr0.ne']
    rw [e]
    exact isOpen_lt continuous_const
      (continuous_norm.comp (continuous_subtype_val.comp continuous_fst))
  let L : ((Fin j → ℝ) × (Fin n → ℝ)) ≃L[ℝ] (Fin (m + 1) → ℝ) :=
    ContinuousLinearEquiv.ofFinrankEq (by
      rw [finrank_prod, finrank_fin_fun, finrank_fin_fun, finrank_fin_fun, h])
  let L' : (V × (Fin n → ℝ)) ≃L[ℝ] (Fin m → ℝ) :=
    ContinuousLinearEquiv.ofFinrankEq (by
      rw [finrank_prod, finrank_fin_fun, finrank_fin_fun, hV, hm])
  let E : (Fin n → ℝ) → OpenPartialHomeomorph (Target j n) (Fin (m + 1) → ℝ) := fun a =>
    ((discChart j).symm.prod (torusChart a).symm).transHomeomorph L.toHomeomorph
  let E' : α × (Fin n → ℝ) → OpenPartialHomeomorph (B × Torus n) (Fin m → ℝ) := fun a =>
    ((e a.1).prod (torusChart a.2).symm).transHomeomorph L'.toHomeomorph
  have Ecover : ∀ x ∈ Aᶜ, ∃ a, x ∈ (E a).source := by
    intro x hx
    obtain ⟨a, ha⟩ := torusChart_cover x.2
    refine ⟨a, ?_, ha⟩
    exact lt_of_le_of_ne (norm_coe_disc_le x.1) fun h => hx ((hmemA x).2 h)
  have Epos : ∀ a a', IsPositiveTransition (E a) (E a') := fun a a' =>
    (isPositiveTransition_self (discChart j).symm).prod (isPositiveTransition_torus a a') L
  have E'cover : ∀ x, ∃ a, x ∈ (E' a).source := by
    intro x
    obtain ⟨a, ha⟩ := cover x.1
    obtain ⟨t, ht⟩ := torusChart_cover x.2
    exact ⟨(a, t), ha, ht⟩
  have E'pos : ∀ a a', IsPositiveTransition (E' a) (E' a') := fun a a' =>
    (pos a.1 a'.1).prod (isPositiveTransition_torus a.2 a'.2) L'
  let V' : UniversalCover (G × FreeAbelian n) (B × Torus n) := prodCover U (torusCover n)
  have hpoint' : m = 0 → Nonempty (Unique (B × Torus n)) ∧ Nonempty (Unique V'.space) ∧
      Nonempty (Unique (G × FreeAbelian n)) := by
    intro h0
    obtain ⟨⟨_⟩, ⟨_⟩, ⟨_⟩⟩ := hpoint h0
    obtain rfl : n = 0 := by omega
    have : Unique (torusCover 0).space := inferInstanceAs (Unique (Fin 0 → ℝ))
    have : Unique (FreeAbelian 0) := inferInstanceAs (Unique (Multiplicative (Fin 0 → ℤ)))
    have hu : ∀ (X Y : Type) [Unique X] [Unique Y], Nonempty (Unique (X × Y)) := fun X Y _ _ =>
      ⟨{ default := (default, default), uniq := fun _ => Subsingleton.elim _ _ }⟩
    exact ⟨hu B (Torus 0), hu U.space (torusCover 0).space, hu G (FreeAbelian 0)⟩
  obtain ⟨c, hg, hfc, hdual⟩ := exists_closed_piece V' m E' E'cover E'pos hpoint'
  have hf : ∀ i, Injective (pieceMap (n := n) (φ i)) := fun i => (hφ i).prodMap injective_id
  have hrange : ∀ i (x : Target j n), x ∈ range (pieceMap (n := n) (φ i)) ↔ x.1 ∈ range (φ i) := by
    intro i x
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨y.1, rfl⟩
    · rintro ⟨b, hb⟩
      exact ⟨(b, x.2), Prod.ext hb rfl⟩
  have hdisj : Pairwise (Disjoint on fun i => range (pieceMap (n := n) (φ i))) := by
    intro i i' hne
    refine disjoint_left.2 fun x hx hx' => ?_
    exact (hd hne).le_bot ⟨(hrange i x).1 hx, (hrange i' x).1 hx'⟩
  have hunion : ⋃ i, range (pieceMap (n := n) (φ i)) = A := by
    ext x
    rw [mem_iUnion, hmemA, hA]
    exact exists_congr fun i => hrange i x
  have charts : Nonempty (ChartedSpace (Fin m → ℝ) A) := by
    let g : ∀ i : ι, B × Torus n → A := fun i x => ⟨pieceMap (φ i) x,
      hunion ▸ mem_iUnion.2 ⟨i, mem_range_self x⟩⟩
    have hgc : ∀ i, Continuous (g i) := fun i => (pieceMap (φ i)).continuous.subtype_mk _
    have hge : ∀ i, IsOpenEmbedding (g i) := by
      intro i
      have hemb : IsEmbedding (g i) :=
        (((pieceMap (φ i)).continuous.isClosedEmbedding (hf i)).isEmbedding).codRestrict A _
      refine ⟨hemb, ?_⟩
      have e : range (g i) =
          Subtype.val ⁻¹' (⋃ i' ∈ ({i}ᶜ : Set ι), range (pieceMap (n := n) (φ i')))ᶜ := by
        ext x
        constructor
        · rintro ⟨y, rfl⟩ h
          obtain ⟨i', hi', h⟩ := mem_iUnion₂.1 h
          exact (hdisj (show i' ≠ i from hi')).le_bot ⟨h, mem_range_self y⟩
        · intro hx
          obtain ⟨i', y, hy⟩ := mem_iUnion.1 (hunion.ge x.2)
          by_cases e : i' = i
          · subst e
            exact ⟨y, Subtype.ext hy⟩
          · exact (hx (mem_iUnion₂.2 ⟨i', e, y, hy⟩)).elim
      rw [e]
      refine (((toFinite _).isClosed_biUnion fun i' _ => ?_).isOpen_compl).preimage
        continuous_subtype_val
      exact (isCompact_range (pieceMap (φ i')).continuous).isClosed
    obtain ⟨x₀⟩ := (inferInstance : Nonempty (B × Torus n))
    have : Nonempty (B × Torus n) := ⟨x₀⟩
    refine nonempty_chartedSpace_of_cover
      (fun p : ι × α × (Fin n → ℝ) =>
        ((hge p.1).toOpenPartialHomeomorph (g p.1)).symm.trans (E' p.2)) fun x => ?_
    obtain ⟨i, y, hy⟩ := mem_iUnion.1 (hunion.ge x.2)
    obtain ⟨a, ha⟩ := E'cover y
    have hx : g i y = x := Subtype.ext hy
    refine ⟨(i, a), ?_, ?_⟩
    · exact ⟨y, mem_univ _, hx⟩
    · change ((hge i).toOpenPartialHomeomorph (g i)).symm x ∈ (E' a).source
      rw [← hx, (hge i).toOpenPartialHomeomorph_left_inv]
      exact ha
  let lift : ∀ i : ι, C(V'.space, (targetCover j n).space) := fun i =>
    ((φ i).comp U.proj).prodMap (ContinuousMap.id (Fin n → ℝ))
  have hbd := hnull c hg hfc
  obtain ⟨y, hy⟩ := hbd
  refine exists_isPoincarePair_of_pieces (targetCover j n) cl hcl h₀ ho E Ecover Epos
    (fun i => pieceMap (φ i)) hf hdisj hunion charts (fun _ => V')
    (fun _ => MonoidHom.snd G (FreeAbelian n)) lift (fun i x => rfl) (fun i g x => ?_)
    (fun _ => c) (fun _ => hg) (fun _ => hdual) s hs y hy
  refine Prod.ext (congrArg (φ i) ?_) rfl
  exact U.proj_smul g.1 x.1

end Pieces

theorem exists_isPoincarePair_target {j n N : ℕ} (hj : 0 < j) (h : N + 1 = j + n) :
    ∃ z : Chains ℤ (targetCover j n).space (N + 1),
      IsPoincarePair (1 : FreeAbelian n →* ℤˣ) (targetCover j n)
        (targetBoundary j n : Set (Target j n)) N z := by
  obtain rfl | ⟨k, rfl⟩ : j = 1 ∨ ∃ k, j = k + 2 := by
    rcases j with _ | _ | k
    · exact (lt_irrefl 0 hj).elim
    · exact Or.inl rfl
    · exact Or.inr ⟨k, rfl⟩
  · obtain rfl : N = n := by omega
    have : SimplyConnectedSpace PUnit.{1} := inferInstance
    let v : Bool → EuclideanSpace ℝ (Fin 1) := fun b => EuclideanSpace.single 0 (cond b 1 (-1))
    have hv : ∀ b, ‖v b‖ = 1 := fun b => by
      cases b <;> simp [v]
    let p : Bool → Disc 1 := fun b => ⟨v b, mem_closedBall_zero_iff.2 (hv b).le⟩
    let φ : Bool → C(PUnit.{1}, Disc 1) := fun b => ContinuousMap.const _ (p b)
    have hp : Injective p := by
      intro a b hab
      have h := congrArg (fun x : Disc 1 => (x : EuclideanSpace ℝ (Fin 1)) 0) hab
      cases a <;> cases b <;> simp [p, v] at h ⊢ <;> norm_num at h
    let e : OpenPartialHomeomorph PUnit.{1} (Fin 0 → ℝ) :=
      (Homeomorph.homeomorphOfUnique PUnit.{1} (Fin 0 → ℝ)).toOpenPartialHomeomorph
    refine exists_isPoincarePair_target_of_pieces h (d := 0) (Nat.zero_add N) (selfCover PUnit.{1})
      φ
      (fun _ a b _ => Subsingleton.elim a b) ?_ ?_ (V := Fin 0 → ℝ) (finrank_fin_fun ℝ)
      (fun _ : Unit => e) (fun x => ⟨(), mem_univ x⟩) (fun _ _ => isPositiveTransition_self e)
      (fun _ => ⟨⟨inferInstance⟩, ⟨inferInstanceAs (Unique PUnit.{1})⟩, ⟨inferInstance⟩⟩)
      (fun b => cond b 1 (-1)) (fun b => by cases b <;> norm_num) fun c hg _ => ?_
    · intro a b hab
      refine disjoint_left.2 fun x hx hx' => hab (hp ?_)
      obtain ⟨_, rfl⟩ := hx
      obtain ⟨_, h⟩ := hx'
      exact h.symm
    · intro w
      constructor
      · intro hw
        have e1 : (w : EuclideanSpace ℝ (Fin 1)) =
            EuclideanSpace.single 0 ((w : EuclideanSpace ℝ (Fin 1)) 0) := by
          refine PiLp.ext fun i => ?_
          rw [Fin.fin_one_eq_zero i, PiLp.single_apply, ite_eq_left rfl]
        have h1 : |(w : EuclideanSpace ℝ (Fin 1)) 0| = 1 := by
          rw [e1, PiLp.norm_single, Real.norm_eq_abs] at hw
          exact hw
        rcases (abs_eq zero_le_one).1 h1 with h2 | h2
        · exact ⟨true, PUnit.unit, Subtype.ext (by
            change v true = w
            rw [e1, h2]
            rfl)⟩
        · exact ⟨false, PUnit.unit, Subtype.ext (by
            change v false = w
            rw [e1, h2]
            rfl)⟩
      · rintro ⟨b, _, rfl⟩
        exact hv b
    · have hpath : (pieceMap (n := N) (φ true)).Homotopic (pieceMap (φ false)) := by
        have hmem : ∀ t : unitInterval, (1 - (t : ℝ)) • v true + (t : ℝ) • v false ∈
            closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 := fun t =>
          convex_closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 (p true).2 (p false).2
            (sub_nonneg.2 t.2.2) t.2.1 (sub_add_cancel _ _)
        have hc : Continuous fun q : unitInterval × (PUnit.{1} × Torus N) =>
            (1 - (q.1 : ℝ)) • v true + (q.1 : ℝ) • v false := by fun_prop
        exact ⟨{ toFun := fun q => (⟨_, hmem q.1⟩, q.2.2)
                 continuous_toFun := (hc.subtype_mk _).prodMk
                   (continuous_snd.comp continuous_snd)
                 map_zero_left := fun x => Prod.ext (Subtype.ext (by
                   change (1 - ((0 : unitInterval) : ℝ)) • v true +
                     ((0 : unitInterval) : ℝ) • v false = v true
                   rw [Set.Icc.coe_zero, sub_zero, one_smul, zero_smul, add_zero])) rfl
                 map_one_left := fun x => Prod.ext (Subtype.ext (by
                   change (1 - ((1 : unitInterval) : ℝ)) • v true +
                     ((1 : unitInterval) : ℝ) • v false = v false
                   rw [Set.Icc.coe_one, sub_self, zero_smul, one_smul, zero_add])) rfl }⟩
      have e1 : ∑ b, push ℤ (pieceMap (n := N) (φ b)) N ((cond b 1 (-1) : ℤ) • c) =
          push ℤ (pieceMap (φ true)) N c - push ℤ (pieceMap (φ false)) N c := by
        rw [Fintype.sum_bool, sub_eq_add_neg]
        exact congrArg₂ (· + ·) (congrArg _ (one_smul ℤ c))
          ((congrArg _ (neg_one_zsmul c)).trans (map_neg _ c))
      rw [e1]
      exact push_sub_push_mem_boundaries hpath N c hg.mem_cycles
  · obtain rfl : N = k + n + 1 := by omega
    have := pathConnectedSpace_sphere k
    obtain ⟨G, _, ⟨U⟩⟩ := exists_sphereCover k
    have hmem : ∀ u : HandleSphere (k + 2), (u : EuclideanSpace ℝ (Fin (k + 2))) ∈
        closedBall (0 : EuclideanSpace ℝ (Fin (k + 2))) 1 := fun u =>
      sphere_subset_closedBall u.2
    let φ : C(HandleSphere (k + 2), Disc (k + 2)) :=
      ⟨fun u => ⟨u.1, hmem u⟩, continuous_subtype_val.subtype_mk _⟩
    have hφ : Injective φ := fun a b hab =>
      Subtype.ext (congrArg (fun x : Disc (k + 2) => (x : EuclideanSpace ℝ (Fin (k + 2)))) hab)
    refine exists_isPoincarePair_target_of_pieces h (d := k + 1) (by omega) U (fun _ : Unit => φ)
      (fun _ => hφ)
      (fun a b hab => (hab (Subsingleton.elim a b)).elim) ?_
      (V := EuclideanSpace ℝ (Fin (k + 1))) finrank_euclideanSpace_fin (sphereChart k)
      sphereChart_cover isPositiveTransition_sphere (fun h0 => by omega) (fun _ => 1)
      (fun _ => one_mul 1) fun c hg hfc => ?_
    · intro w
      constructor
      · intro hw
        exact ⟨(), ⟨w.1, mem_sphere_zero_iff_norm.2 hw⟩, rfl⟩
      · rintro ⟨_, u, rfl⟩
        exact norm_coe_sphere u
    · rw [Fintype.sum_unique, one_smul]
      set f := pieceMap (n := n) φ
      let u₀ : HandleSphere (k + 2) :=
        ⟨EuclideanSpace.single 0 1, mem_sphere_zero_iff_norm.2 (by simp)⟩
      let u₁ : HandleSphere (k + 2) :=
        ⟨EuclideanSpace.single 0 (-1), mem_sphere_zero_iff_norm.2 (by simp)⟩
      have hu : u₀ ≠ u₁ := fun h => by
        have := congrArg (fun x : HandleSphere (k + 2) => x.1 0) h
        simp [u₀, u₁] at this
        norm_num at this
      let g : C(HandleSphere (k + 2) × Torus n, HandleSphere (k + 2) × Torus n) :=
        ⟨fun x => (u₀, x.2), continuous_const.prodMk continuous_snd⟩
      have hpath : (f.comp g).Homotopic f := by
        have hseg : ∀ (t : unitInterval) (u : HandleSphere (k + 2)),
            (1 - (t : ℝ)) • (u₀ : EuclideanSpace ℝ (Fin (k + 2))) + (t : ℝ) • (u : _) ∈
              closedBall (0 : EuclideanSpace ℝ (Fin (k + 2))) 1 := fun t u =>
          convex_closedBall (0 : EuclideanSpace ℝ (Fin (k + 2))) 1 (hmem u₀) (hmem u)
            (sub_nonneg.2 t.2.2) t.2.1 (sub_add_cancel _ _)
        have hc : Continuous fun q : unitInterval × (HandleSphere (k + 2) × Torus n) =>
            (1 - (q.1 : ℝ)) • (u₀ : EuclideanSpace ℝ (Fin (k + 2))) +
              (q.1 : ℝ) • (q.2.1 : EuclideanSpace ℝ (Fin (k + 2))) := by fun_prop
        exact ⟨{ toFun := fun q => (⟨_, hseg q.1 q.2.1⟩, q.2.2)
                 continuous_toFun := (hc.subtype_mk _).prodMk
                   (continuous_snd.comp continuous_snd)
                 map_zero_left := fun x => Prod.ext (Subtype.ext (by
                   change (1 - ((0 : unitInterval) : ℝ)) • (u₀ : EuclideanSpace ℝ (Fin (k + 2))) +
                     ((0 : unitInterval) : ℝ) • (x.1 : EuclideanSpace ℝ (Fin (k + 2))) = u₀.1
                   rw [Set.Icc.coe_zero, sub_zero, one_smul, zero_smul, add_zero])) rfl
                 map_one_left := fun x => Prod.ext (Subtype.ext (by
                   change (1 - ((1 : unitInterval) : ℝ)) • (u₀ : EuclideanSpace ℝ (Fin (k + 2))) +
                     ((1 : unitInterval) : ℝ) • (x.1 : EuclideanSpace ℝ (Fin (k + 2))) = x.1.1
                   rw [Set.Icc.coe_one, sub_self, zero_smul, one_smul, zero_add])) rfl }⟩
      have hgc : push ℤ g (k + n + 1) c ∈
          (singularComplex ℤ (HandleSphere (k + 2) × Torus n)).cycles (k + n + 1) :=
        (inducedMap ℤ g).maps_cycles hg.mem_cycles
      obtain ⟨a, w : Chains ℤ (HandleSphere (k + 2) × Torus n) (k + n + 1 + 1), hw⟩ :=
        hg.generates _ hgc
      replace hw : boundary ℤ (k + n + 1) w = push ℤ g (k + n + 1) c - a • c := hw
      have ha : a = 0 := by
        set x : HandleSphere (k + 2) × Torus n := (u₁, 0)
        obtain ⟨hx1, ex, hex⟩ := (hfc (k + n) rfl).isLocalGenerator x (notMem_empty x)
        set P := (supportedComplex ℤ ({x}ᶜ : Set (HandleSphere (k + 2) × Torus n))).projection
        have h0 : P.f (k + n + 1) (push ℤ g (k + n + 1) c) = 0 := by
          refine (supportedComplex ℤ _).projection_eq_zero_iff.2 ?_
          refine push_supportedIn ℤ g (A := univ) ?_ _ (mem_supportedIn_univ c)
          intro y _ h
          exact hu (congrArg Prod.fst h)
        have h1 : (Relative.complex ℤ ({x}ᶜ : Set (HandleSphere (k + 2) × Torus n))).d
            (k + n + 1) (P.f (k + n + 1 + 1) w) = -(a • P.f (k + n + 1) c) := by
          refine (P.comm (k + n + 1) w).trans ?_
          refine (congrArg (P.f (k + n + 1)) hw).trans ?_
          refine (map_sub (P.f (k + n + 1)) _ _).trans ?_
          rw [h0, zero_sub]
          exact congrArg Neg.neg (map_smul (P.f (k + n + 1)) a c)
        have h2 : a • (Relative.complex ℤ ({x}ᶜ : Set _)).cycleClass _ hx1 = 0 := by
          refine (map_smul ((Relative.complex ℤ ({x}ᶜ : Set _)).quotientMap (k + n + 1)) a
            ⟨_, hx1⟩).symm.trans ?_
          refine (Submodule.Quotient.mk_eq_zero _).2 ⟨-P.f (k + n + 1 + 1) w, ?_⟩
          refine (map_neg _ _).trans ?_
          rw [h1, neg_neg]
          rfl
        have h3 := congrArg ex h2
        rw [map_smul, map_zero, hex] at h3
        simpa using h3
      rw [ha, zero_smul, sub_zero] at hw
      have h1 : push ℤ (f.comp g) (k + n + 1) c ∈
          (singularComplex ℤ (Target (k + 2) n)).boundaries (k + n + 1) := by
        refine ⟨push ℤ f (k + n + 1 + 1) w, ?_⟩
        change boundary ℤ (k + n + 1) (push ℤ f (k + n + 1 + 1) w) = _
        rw [← push_boundary, hw, push_comp]
      have h2 := push_sub_push_mem_boundaries hpath (k + n + 1) c hg.mem_cycles
      have h3 := Submodule.sub_mem _ h1 h2
      rwa [sub_sub_cancel] at h3

end Novikov.WallSurgery.Tori
