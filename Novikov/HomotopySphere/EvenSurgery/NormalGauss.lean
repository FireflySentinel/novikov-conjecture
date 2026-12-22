module

public import Novikov.HomotopySphere.EvenSurgery.SphereDegree
public import Novikov.HomotopySphere.Framed.Bundle
public import Novikov.HomotopySphere.Framed.Cobordant.Normal

@[expose] public section

noncomputable section

open Set Function Metric Topology unitInterval
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open scoped RealInnerProductSpace

namespace Novikov.HomotopySphere.EvenSurgery

open SmoothCobordism (HandleSphere)
open OddSurgery (sphereReflect norm_sphereReflect contDiff_sphereReflect)
open Framed (HasFrame IsFrameOf leftInverseMap leftInverseMap_apply_self
  continuousAt_leftInverseMap)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

def perpProjection (d : ℕ) (v : HandleSphere d) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  ContinuousLinearMap.id ℝ _ - (innerSL ℝ v.1).smulRight v.1

theorem perpProjection_apply (d : ℕ) (v : HandleSphere d) (x : EuclideanSpace ℝ (Fin d)) :
    perpProjection d v x = x - ⟪v.1, x⟫ • v.1 := rfl

theorem inner_self_sphere {d : ℕ} (v : HandleSphere d) : ⟪v.1, v.1⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere, one_pow]

theorem mem_range_perpProjection {d : ℕ} {v : HandleSphere d} {y : EuclideanSpace ℝ (Fin d)} :
    y ∈ range (perpProjection d v) ↔ ⟪v.1, y⟫ = 0 := by
  constructor
  · rintro ⟨x, rfl⟩
    rw [perpProjection_apply, inner_sub_right, real_inner_smul_right, inner_self_sphere, mul_one,
      sub_self]
  · intro h
    exact ⟨y, by rw [perpProjection_apply, h, zero_smul, sub_zero]⟩

theorem perpProjection_mul_self (d : ℕ) (v : HandleSphere d) :
    perpProjection d v * perpProjection d v = perpProjection d v := by
  refine ContinuousLinearMap.ext fun x => ?_
  change perpProjection d v (perpProjection d v x) = perpProjection d v x
  have h : ⟪v.1, perpProjection d v x⟫ = 0 := mem_range_perpProjection.1 (mem_range_self x)
  rw [perpProjection_apply d v (perpProjection d v x), h, zero_smul, sub_zero]

theorem continuous_perpProjection {X : Type*} [TopologicalSpace X] {d : ℕ}
    (u : C(X, HandleSphere d)) : Continuous fun x => perpProjection d (u x) := by
  refine continuous_clm_apply.2 fun y => ?_
  simp only [perpProjection_apply]
  have h : Continuous fun x => (u x).1 := continuous_subtype_val.comp u.continuous
  have h2 : Continuous fun x => ⟪(u x).1, y⟫ := h.inner continuous_const
  exact continuous_const.sub (h2.smul h)

structure GaussFrame (d : ℕ) {X : Type*} [TopologicalSpace X] (N : X → E →L[ℝ] E) where
  frame : X → EuclideanSpace ℝ (Fin d) →L[ℝ] E × ℝ
  isFrameOf : IsFrameOf (fun x => (N x).prodMap (ContinuousLinearMap.id ℝ ℝ)) frame
  gauss : C(X, HandleSphere d)
  height : X → ℝ
  height_pos : ∀ x, 0 < height x
  frame_gauss : ∀ x, frame x (gauss x).1 = (0, height x)

theorem nonempty_gaussFrame {d : ℕ} {X : Type*} [TopologicalSpace X] {N : X → E →L[ℝ] E}
    {B : X → EuclideanSpace ℝ (Fin d) →L[ℝ] E × ℝ}
    (hB : IsFrameOf (fun x => (N x).prodMap (ContinuousLinearMap.id ℝ ℝ)) B) :
    ∃ G : GaussFrame d N, G.frame = B := by
  set e : (E × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ (E × ℝ))) :=
    ContinuousLinearEquiv.ofFinrankEq (by rw [finrank_euclideanSpace_fin])
  set D : X → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ (E × ℝ))) :=
    fun x => (e : E × ℝ →L[ℝ] _).comp (B x) with hD
  have hDi (x) : Injective (D x) := e.injective.comp (hB.injective x)
  have hDc : Continuous D := continuous_const.clm_comp hB.continuous
  set v : X → EuclideanSpace ℝ (Fin d) := fun x => leftInverseMap (D x) (e (0, 1)) with hv
  have hvc : Continuous v := (continuous_iff_continuousAt.2 fun x =>
    continuousAt_leftInverseMap hDc.continuousAt (hDi x)).clm_apply continuous_const
  have hBv (x) : B x (v x) = (0, 1) := by
    have h : ((0, 1) : E × ℝ) ∈ range (B x) := by
      rw [hB.range_eq]
      exact ⟨(0, 1), Prod.ext (map_zero (N x)) rfl⟩
    obtain ⟨w, hw⟩ := h
    have : v x = w := by
      change leftInverseMap (D x) (e (0, 1)) = w
      rw [← hw]
      exact leftInverseMap_apply_self (hDi x) w
    rw [this, hw]
  have hv0 (x) : v x ≠ 0 := fun h => by
    have h1 := hBv x
    rw [h, map_zero] at h1
    exact zero_ne_one (congrArg Prod.snd h1)
  refine ⟨⟨B, hB, sphereOfNe ⟨v, hvc⟩ hv0, fun x => ‖v x‖⁻¹,
    fun x => inv_pos.2 (norm_pos_iff.2 (hv0 x)), fun x => ?_⟩, rfl⟩
  change B x (‖v x‖⁻¹ • v x) = _
  rw [map_smul, hBv, Prod.smul_mk, smul_zero, smul_eq_mul, mul_one]

omit [FiniteDimensional ℝ E] in
theorem GaussFrame.gauss_eq {d : ℕ} {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {N : X → E →L[ℝ] E} {N' : Y → E →L[ℝ] E} (G : GaussFrame d N) (G' : GaussFrame d N')
    {x : X} {y : Y} (h : G.frame x = G'.frame y) : G.gauss x = G'.gauss y := by
  have h1 : G.frame x (G'.gauss y).1 = (0, G'.height y) := by rw [h, G'.frame_gauss]
  have h2 : (G'.height y) • (G.gauss x).1 = (G.height x) • (G'.gauss y).1 := by
    refine G.isFrameOf.injective x ?_
    rw [map_smul, map_smul, G.frame_gauss, h1, Prod.smul_mk, Prod.smul_mk, smul_zero, smul_zero,
      smul_eq_mul, smul_eq_mul, mul_comm]
  have h3 := congrArg norm h2
  rw [norm_smul, norm_smul, norm_eq_of_mem_sphere, norm_eq_of_mem_sphere, mul_one, mul_one,
    Real.norm_of_nonneg (G'.height_pos y).le, Real.norm_of_nonneg (G.height_pos x).le] at h3
  rw [h3] at h2
  exact Subtype.ext (smul_right_injective _ (G.height_pos x).ne' h2)

omit [FiniteDimensional ℝ E] in
theorem GaussFrame.hasFrame {m : ℕ} {X : Type*} [TopologicalSpace X] {N : X → E →L[ℝ] E}
    (G : GaussFrame (m + 1) N)
    (h : HasFrame (EuclideanSpace ℝ (Fin m)) fun x => perpProjection (m + 1) (G.gauss x)) :
    HasFrame (EuclideanSpace ℝ (Fin m)) N := by
  obtain ⟨C, hC⟩ := h
  have hperp (x a) : ⟪(G.gauss x).1, C x a⟫ = 0 :=
    mem_range_perpProjection.1 (hC.range_eq x ▸ mem_range_self a)
  refine ⟨fun x => (ContinuousLinearMap.fst ℝ E ℝ).comp ((G.frame x).comp (C x)),
    continuous_const.clm_comp (G.isFrameOf.continuous.clm_comp hC.continuous), fun x => ?_,
    fun x => ?_⟩
  · refine (injective_iff_map_eq_zero _).2 fun a ha => ?_
    change (G.frame x (C x a)).1 = 0 at ha
    set t := (G.frame x (C x a)).2 with ht
    have h1 : C x a = (t / G.height x) • (G.gauss x).1 := by
      refine G.isFrameOf.injective x ?_
      rw [map_smul, G.frame_gauss, Prod.smul_mk, smul_zero, smul_eq_mul,
        div_mul_cancel₀ _ (G.height_pos x).ne']
      exact Prod.ext ha rfl
    have h2 : t / G.height x = 0 := by
      have := hperp x a
      rwa [h1, real_inner_smul_right, inner_self_sphere, mul_one] at this
    rw [h2, zero_smul] at h1
    exact hC.injective x (h1.trans (map_zero _).symm)
  · apply Subset.antisymm
    · rintro _ ⟨a, rfl⟩
      have h1 : G.frame x (C x a) ∈ range (G.frame x) := mem_range_self _
      rw [G.isFrameOf.range_eq] at h1
      obtain ⟨p, hp⟩ := h1
      exact ⟨p.1, congrArg Prod.fst hp⟩
    · rintro _ ⟨z, rfl⟩
      have h1 : ((N x z, 0) : E × ℝ) ∈ range (G.frame x) := by
        rw [G.isFrameOf.range_eq]
        exact ⟨(z, 0), rfl⟩
      obtain ⟨w, hw⟩ := h1
      set t := ⟪(G.gauss x).1, w⟫ with ht
      have h2 : w - t • (G.gauss x).1 ∈ range (C x) := by
        rw [hC.range_eq, mem_range_perpProjection, inner_sub_right, real_inner_smul_right,
          inner_self_sphere, mul_one, sub_self]
      obtain ⟨a, ha⟩ := h2
      refine ⟨a, ?_⟩
      change (G.frame x (C x a)).1 = N x z
      rw [ha, map_sub, map_smul, hw, G.frame_gauss, Prod.fst_sub, Prod.smul_fst, smul_zero,
        sub_zero]

def tailInclusion (d : ℕ) : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin (d + 1)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => WithLp.toLp 2 (Fin.cons 0 fun i => x i)
      map_add' := fun x y => by
        ext i
        refine Fin.cases ?_ (fun j => ?_) i <;> simp
      map_smul' := fun c x => by
        ext i
        refine Fin.cases ?_ (fun j => ?_) i <;> simp }

theorem tailInclusion_zero (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) : tailInclusion d x 0 = 0 := rfl

theorem tailInclusion_succ (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    tailInclusion d x i.succ = x i := rfl

theorem injective_tailInclusion (d : ℕ) : Injective (tailInclusion d) := fun x y h => by
  ext i
  exact congrArg (fun z : EuclideanSpace ℝ (Fin (d + 1)) => z i.succ) h

theorem mem_range_tailInclusion {d : ℕ} {y : EuclideanSpace ℝ (Fin (d + 1))} (h : y 0 = 0) :
    y ∈ range (tailInclusion d) := by
  refine ⟨WithLp.toLp 2 fun i => y i.succ, ?_⟩
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [tailInclusion_zero, h]
  · rfl

theorem inner_poleAxis (d : ℕ) (y : EuclideanSpace ℝ (Fin (d + 1))) : ⟪poleAxis d, y⟫ = y 0 := by
  rw [poleAxis, EuclideanSpace.inner_single_left, map_one, one_mul]

theorem inner_sphereReflect {d : ℕ} {u : EuclideanSpace ℝ (Fin (d + 1))} (hu : ‖u‖ = 1)
    (x y : EuclideanSpace ℝ (Fin (d + 1))) :
    ⟪sphereReflect u x, sphereReflect u y⟫ = ⟪x, y⟫ :=
  (LinearIsometry.mk (sphereReflect u).toLinearMap (norm_sphereReflect hu)).inner_map_map x y

theorem sphereReflect_involutive {d : ℕ} {u : EuclideanSpace ℝ (Fin (d + 1))} (hu : ‖u‖ = 1)
    (x : EuclideanSpace ℝ (Fin (d + 1))) : sphereReflect u (sphereReflect u x) = x :=
  DFunLike.congr_fun (OddSurgery.sphereReflect_mul_self hu) x

theorem hasFrame_perp_reflectMap {X : Type*} [TopologicalSpace X] (d : ℕ)
    (w : C(X, HandleSphere (d + 1))) :
    HasFrame (EuclideanSpace ℝ (Fin d))
      fun x => perpProjection (d + 1) (reflectMap d (w x)) := by
  have hu (x) : ‖(w x).1‖ = 1 := norm_eq_of_mem_sphere _
  refine ⟨fun x => (sphereReflect (w x).1).comp (tailInclusion d),
    (contDiff_sphereReflect.continuous.comp
      (continuous_subtype_val.comp w.continuous)).clm_comp continuous_const, fun x => ?_,
    fun x => ?_⟩
  · intro a b h
    have h1 := congrArg (sphereReflect (w x).1) h
    change sphereReflect (w x).1 (sphereReflect (w x).1 (tailInclusion d a)) =
      sphereReflect (w x).1 (sphereReflect (w x).1 (tailInclusion d b)) at h1
    rw [sphereReflect_involutive (hu x), sphereReflect_involutive (hu x)] at h1
    exact injective_tailInclusion d h1
  · have hR : (reflectMap d (w x)).1 = sphereReflect (w x).1 (poleAxis d) := rfl
    apply Subset.antisymm
    · rintro _ ⟨a, rfl⟩
      rw [mem_range_perpProjection, hR]
      change ⟪sphereReflect (w x).1 (poleAxis d),
        sphereReflect (w x).1 (tailInclusion d a)⟫ = 0
      rw [inner_sphereReflect (hu x), inner_poleAxis, tailInclusion_zero]
    · intro y hy
      rw [mem_range_perpProjection, hR] at hy
      have h0 : sphereReflect (w x).1 y 0 = 0 := by
        rw [← inner_poleAxis, ← inner_sphereReflect (hu x), sphereReflect_involutive (hu x)]
        exact hy
      obtain ⟨a, ha⟩ := mem_range_tailInclusion h0
      refine ⟨a, ?_⟩
      change sphereReflect (w x).1 (tailInclusion d a) = y
      rw [ha, sphereReflect_involutive (hu x)]

theorem hasFrame_perp_of_even_degree (m : ℕ) (hm : Even (m + 3))
    (u : C(HandleSphere (m + 3), HandleSphere (m + 3))) (d : ℤ)
    (hu : ∀ x : Homology ℤ (HandleSphere (m + 3)) (m + 2),
      Homology.map ℤ u (m + 2) x = (d + d) • x) :
    HasFrame (EuclideanSpace ℝ (Fin (m + 2))) fun s => perpProjection (m + 3) (u s) := by
  obtain ⟨w, hw⟩ := exists_map_of_degree m d
  have h : ((reflectMap (m + 2)).comp w).Homotopic u := by
    refine homotopic_of_homology_map_eq m _ _ fun x => ?_
    rw [Homology.map_comp, LinearMap.comp_apply, hw, map_zsmul, homology_map_reflectMap m hm, hu,
      smul_smul, mul_two]
  obtain ⟨H⟩ := h
  have h0 : HasFrame (EuclideanSpace ℝ (Fin (m + 2)))
      fun s => perpProjection (m + 3) (H.toContinuousMap (0, s)) := by
    have e : (fun s => perpProjection (m + 3) (H.toContinuousMap (0, s))) =
        fun s => perpProjection (m + 3) (reflectMap (m + 2) (w s)) :=
      funext fun s => congrArg _ (H.apply_zero s)
    rw [e]
    exact hasFrame_perp_reflectMap (m + 2) w
  have h1 := Framed.HasFrame.of_homotopy
    ⟨fun p => perpProjection (m + 3) (H.toContinuousMap p),
      continuous_perpProjection H.toContinuousMap⟩
    (fun p => perpProjection_mul_self _ _) h0
  have e : (fun s => perpProjection (m + 3) (H.toContinuousMap (1, s))) =
      fun s => perpProjection (m + 3) (u s) :=
    funext fun s => congrArg _ (H.apply_one s)
  change HasFrame _ (fun s => perpProjection (m + 3) (H.toContinuousMap (1, s))) at h1
  rwa [e] at h1

omit [FiniteDimensional ℝ E] in
theorem GaussFrame.odd_degree {m : ℕ} (hm : Even (m + 3))
    {N : HandleSphere (m + 3) → E →L[ℝ] E} (G : GaussFrame (m + 3) N)
    (hN : ¬HasFrame (EuclideanSpace ℝ (Fin (m + 2))) N) {d : ℤ}
    (hd : ∀ x : Homology ℤ (HandleSphere (m + 3)) (m + 2),
      Homology.map ℤ G.gauss (m + 2) x = d • x) : Odd d := by
  rw [← Int.not_even_iff_odd]
  rintro ⟨c, rfl⟩
  exact hN (G.hasFrame (hasFrame_perp_of_even_degree m hm G.gauss c hd))

theorem exists_gaussFrame_eqOn {d : ℕ} {X : Type*} [TopologicalSpace X]
    {N N' : X → E →L[ℝ] E} (G : GaussFrame d N) (G' : GaussFrame d N') (ρ : C(X, X))
    (hN : ∀ x, N (ρ x) = N' (ρ x)) {U : Set X} (hρ : ∀ x ∈ U, ρ x = x) :
    ∃ H : GaussFrame d N, EqOn H.frame G'.frame U := by
  set e : (E × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ (E × ℝ))) :=
    ContinuousLinearEquiv.ofFinrankEq (by rw [finrank_euclideanSpace_fin])
  set D : X → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ (E × ℝ))) :=
    fun x => (e : E × ℝ →L[ℝ] _).comp (G'.frame x) with hD
  have hDi (x) : Injective (D x) := e.injective.comp (G'.isFrameOf.injective x)
  have hDc : Continuous D := continuous_const.clm_comp G'.isFrameOf.continuous
  set α : X → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) := fun x =>
    (leftInverseMap (D (ρ x))).comp ((e : E × ℝ →L[ℝ] _).comp (G.frame (ρ x))) with hα
  have hαc : Continuous α := by
    have h₁ : Continuous fun x => leftInverseMap (D x) := continuous_iff_continuousAt.2 fun x =>
      continuousAt_leftInverseMap hDc.continuousAt (hDi x)
    exact (h₁.comp ρ.continuous).clm_comp
      (continuous_const.clm_comp (G.isFrameOf.continuous.comp ρ.continuous))
  have hr (x) : range (G.frame (ρ x)) = range (G'.frame (ρ x)) := by
    rw [G.isFrameOf.range_eq, G'.isFrameOf.range_eq, hN]
  have hαv (x v) : G'.frame (ρ x) (α x v) = G.frame (ρ x) v := by
    obtain ⟨w, hw⟩ : G.frame (ρ x) v ∈ range (G'.frame (ρ x)) := hr x ▸ mem_range_self v
    have : α x v = w := by
      change leftInverseMap (D (ρ x)) (e (G.frame (ρ x) v)) = w
      rw [← hw]
      exact leftInverseMap_apply_self (hDi (ρ x)) w
    rw [this, hw]
  have hαu (x) : IsUnit (α x) := by
    have hinj : Injective (α x) := fun a b h => by
      refine G.isFrameOf.injective (ρ x) ?_
      rw [← hαv, ← hαv, h]
    have hsur : Surjective (α x) :=
      (LinearMap.injective_iff_surjective (f := (α x).toLinearMap)).1 hinj
    exact ⟨ContinuousLinearEquiv.toUnit (LinearEquiv.ofBijective (α x).toLinearMap
      ⟨hinj, hsur⟩).toContinuousLinearEquiv, ContinuousLinearMap.ext fun _ => rfl⟩
  set β : X → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) := fun x =>
    Ring.inverse (α x) with hβ
  have hβc : Continuous β := continuous_iff_continuousAt.2 fun x => by
    obtain ⟨a, ha⟩ := hαu x
    refine ContinuousAt.comp (g := Ring.inverse) ?_ hαc.continuousAt
    rw [← ha]
    exact NormedRing.inverse_continuousAt a
  have h1 (x v) : α x (β x v) = v := by
    change (α x * Ring.inverse (α x)) v = v
    rw [Ring.mul_inverse_cancel _ (hαu x)]
    rfl
  have h2 (x v) : β x (α x v) = v := by
    change (Ring.inverse (α x) * α x) v = v
    rw [Ring.inverse_mul_cancel _ (hαu x)]
    rfl
  have hF : IsFrameOf (fun x => (N x).prodMap (ContinuousLinearMap.id ℝ ℝ))
      fun x => (G.frame x).comp (β x) := by
    refine ⟨G.isFrameOf.continuous.clm_comp hβc, fun x => ?_, fun x => ?_⟩
    · intro a b h
      have h' := congrArg (α x) (G.isFrameOf.injective x h)
      exact (h1 x a).symm.trans (h'.trans (h1 x b))
    · rw [← G.isFrameOf.range_eq]
      apply Subset.antisymm
      · rintro _ ⟨v, rfl⟩
        exact mem_range_self (β x v)
      · rintro _ ⟨v, rfl⟩
        exact ⟨α x v, congrArg (G.frame x) (h2 x v)⟩
  obtain ⟨H, hH⟩ := nonempty_gaussFrame hF
  refine ⟨H, fun x hx => ?_⟩
  rw [hH]
  refine ContinuousLinearMap.ext fun v => ?_
  have h := hαv x (β x v)
  rw [h1, hρ x hx] at h
  exact h.symm

omit [FiniteDimensional ℝ E] in
theorem exists_gaussFrame_constant {m : ℕ} {X : Type*} [TopologicalSpace X] {N : X → E →L[ℝ] E}
    (h : HasFrame (EuclideanSpace ℝ (Fin m)) N) :
    ∃ G : GaussFrame (m + 1) N, G.gauss = ContinuousMap.const X
      ⟨poleAxis m, mem_sphere_zero_iff_norm.2 (norm_poleAxis m)⟩ := by
  obtain ⟨C, hC⟩ := h
  set t : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun y => WithLp.toLp 2 fun i => y i.succ
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl } with ht
  have htt (a) : t (tailInclusion m a) = a := rfl
  have ht0 : t (poleAxis m) = 0 := by
    ext i
    change poleAxis m i.succ = 0
    rw [poleAxis, PiLp.single_apply, ite_eq_right (Fin.succ_ne_zero i)]
  set B : X → EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] E × ℝ := fun x =>
    ((C x).comp t).prod (PiLp.proj 2 (fun _ => ℝ) 0) with hB
  have hBapp (x y) : B x y = (C x (t y), y 0) := rfl
  have hF : IsFrameOf (fun x => (N x).prodMap (ContinuousLinearMap.id ℝ ℝ)) B := by
    refine ⟨?_, fun x => ?_, fun x => ?_⟩
    · refine continuous_clm_apply.2 fun y => ?_
      simp only [hBapp]
      exact (hC.continuous.clm_apply continuous_const).prodMk continuous_const
    · refine (injective_iff_map_eq_zero (B x)).2 fun y hy => ?_
      rw [hBapp, Prod.mk_eq_zero] at hy
      have h1 : t y = 0 := hC.injective x (hy.1.trans (map_zero _).symm)
      ext i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact hy.2
      · exact congrArg (fun z : EuclideanSpace ℝ (Fin m) => z j) h1
    · apply Subset.antisymm
      · rintro _ ⟨y, rfl⟩
        have h1 : C x (t y) ∈ range (N x) := hC.range_eq x ▸ mem_range_self _
        obtain ⟨z, hz⟩ := h1
        exact ⟨(z, y 0), Prod.ext hz rfl⟩
      · rintro _ ⟨⟨z, r⟩, rfl⟩
        have h1 : N x z ∈ range (C x) := (hC.range_eq x).symm ▸ mem_range_self _
        obtain ⟨a, ha⟩ := h1
        refine ⟨tailInclusion m a + r • poleAxis m, ?_⟩
        rw [hBapp]
        refine Prod.ext ?_ ?_
        · change C x (t (tailInclusion m a + r • poleAxis m)) = N x z
          rw [map_add, map_smul, htt, ht0, smul_zero, add_zero, ha]
        · change tailInclusion m a 0 + r * poleAxis m 0 = r
          rw [tailInclusion_zero, zero_add, poleAxis, PiLp.single_apply, ite_eq_left rfl, mul_one]
  refine ⟨⟨B, hF, ContinuousMap.const X
    ⟨poleAxis m, mem_sphere_zero_iff_norm.2 (norm_poleAxis m)⟩, fun _ => 1, fun _ => one_pos,
    fun x => ?_⟩, rfl⟩
  change B x (poleAxis m) = (0, 1)
  rw [hBapp, ht0, map_zero, poleAxis, PiLp.single_apply, ite_eq_left rfl]

theorem hasFrame_of_glued {m : ℕ} (hm : Even (m + 3))
    {Nf Ng Ne Nh : HandleSphere (m + 3) → E →L[ℝ] E}
    (hf : HasFrame (EuclideanSpace ℝ (Fin (m + 3)))
      fun s => (Nf s).prodMap (ContinuousLinearMap.id ℝ ℝ))
    (hg : HasFrame (EuclideanSpace ℝ (Fin (m + 3)))
      fun s => (Ng s).prodMap (ContinuousLinearMap.id ℝ ℝ))
    (hh : HasFrame (EuclideanSpace ℝ (Fin (m + 2))) Nh)
    (hfn : ¬HasFrame (EuclideanSpace ℝ (Fin (m + 2))) Nf)
    (hgn : ¬HasFrame (EuclideanSpace ℝ (Fin (m + 2))) Ng)
    {U V : Set (HandleSphere (m + 3))} (hU : IsOpen U) (hV : IsOpen V) (hc : U ∪ V = univ)
    (heU : EqOn Ne Ng U) (heV : EqOn Ne Nf V)
    (ρ₁ ρ₂ : C(HandleSphere (m + 3), HandleSphere (m + 3)))
    (hρ₁ : ∀ s ∈ U, ρ₁ s = s) (hρ₂ : ∀ s ∈ V, ρ₂ s = s)
    (h₁ : ∀ s, Nf (ρ₁ s) = Nh (ρ₁ s)) (h₂ : ∀ s, Ng (ρ₂ s) = Nh (ρ₂ s)) :
    HasFrame (EuclideanSpace ℝ (Fin (m + 2))) Ne := by
  obtain ⟨Bf, hBf⟩ := hf
  obtain ⟨Bg, hBg⟩ := hg
  obtain ⟨Gf₀, -⟩ := nonempty_gaussFrame hBf
  obtain ⟨Gg₀, -⟩ := nonempty_gaussFrame hBg
  obtain ⟨Gh, hGh⟩ := exists_gaussFrame_constant hh
  obtain ⟨Gf, hGf⟩ := exists_gaussFrame_eqOn Gf₀ Gh ρ₁ h₁ hρ₁
  obtain ⟨Gg, hGg⟩ := exists_gaussFrame_eqOn Gg₀ Gh ρ₂ h₂ hρ₂
  classical
  set B : HandleSphere (m + 3) → EuclideanSpace ℝ (Fin (m + 3)) →L[ℝ] E × ℝ :=
    fun s => if s ∈ U then Gg.frame s else Gf.frame s with hB
  have hcover (s) (hs : s ∉ U) : s ∈ V :=
    ((hc.symm ▸ mem_univ s : s ∈ U ∪ V)).resolve_left hs
  have hBU : EqOn B Gg.frame U := fun s hs => ite_eq_left hs
  have hBV : EqOn B Gf.frame V := fun s hs => by
    by_cases h : s ∈ U
    · rw [hBU h, hGg hs, hGf h]
    · exact ite_eq_right h
  have hF : IsFrameOf (fun s => (Ne s).prodMap (ContinuousLinearMap.id ℝ ℝ)) B := by
    refine ⟨continuous_iff_continuousAt.2 fun s => ?_, fun s => ?_, fun s => ?_⟩
    · by_cases h : s ∈ U
      · exact Gg.isFrameOf.continuous.continuousAt.congr
          (Filter.mem_of_superset (hU.mem_nhds h) fun t ht => (hBU ht).symm)
      · exact Gf.isFrameOf.continuous.continuousAt.congr
          (Filter.mem_of_superset (hV.mem_nhds (hcover s h)) fun t ht => (hBV ht).symm)
    · by_cases h : s ∈ U
      · rw [hBU h]
        exact Gg.isFrameOf.injective s
      · rw [hBV (hcover s h)]
        exact Gf.isFrameOf.injective s
    · by_cases h : s ∈ U
      · rw [hBU h, Gg.isFrameOf.range_eq, heU h]
      · rw [hBV (hcover s h), Gf.isFrameOf.range_eq, heV (hcover s h)]
  obtain ⟨Ge, hGe⟩ := nonempty_gaussFrame hF
  have hglue := homology_map_add_glue hU hV hc (a := Gf.gauss) (b := Gg.gauss) (e := Ge.gauss)
    (h := Gh.gauss)
    (fun s hs => Ge.gauss_eq Gg (by rw [hGe, hBU hs]))
    (fun s hs => Ge.gauss_eq Gf (by rw [hGe, hBV hs]))
    (fun s hs => Gh.gauss_eq Gf (hGf hs).symm)
    (fun s hs => Gh.gauss_eq Gg (hGg hs).symm) (m + 2)
  obtain ⟨df, hdf⟩ := homology_map_eq_smul m Gf.gauss
  obtain ⟨dg, hdg⟩ := homology_map_eq_smul m Gg.gauss
  obtain ⟨c, hc'⟩ := (Gf.odd_degree hm hfn hdf).add_odd (Gg.odd_degree hm hgn hdg)
  refine Ge.hasFrame (hasFrame_perp_of_even_degree m hm Ge.gauss c fun x => ?_)
  have h := hglue x
  rw [hGh, homology_map_const_eq_zero _ (m + 1), add_zero, hdf, hdg, ← add_smul, hc'] at h
  exact h

end Novikov.HomotopySphere.EvenSurgery
