module

public import Novikov.HomotopySphere.EvenSurgery.SphereDegree

@[expose] public section

noncomputable section

open Set Function Metric Topology Module
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open OAI.Topology.HomotopyGroup OAI.Topology.HomotopyGroup.BasedSimplex
open scoped unitInterval RealInnerProductSpace

namespace Novikov.HomotopySphere.EvenSurgery

open SmoothCobordism (HandleSphere)
open OddSurgery (lastReflect lastReflect_apply exists_homology_sphere_equiv)

def sphereBase (m : ℕ) : HandleSphere (m + 3) :=
  ⟨EuclideanSpace.single 0 1, mem_sphere_zero_iff_norm.2 (by simp)⟩

def sphereInr (m : ℕ) : C(HandleSphere (m + 3), HandleSphere (m + 3) × HandleSphere (m + 3)) :=
  (ContinuousMap.const _ (sphereBase m)).prodMk (ContinuousMap.id _)

theorem vanishes_prod {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {x : X} {y : Y}
    {i : ℕ} (hx : Hurewicz.Vanishes x i) (hy : Hurewicz.Vanishes y i) :
    Hurewicz.Vanishes (x, y) i := by
  intro f
  let f₁ : BasedSimplex x i :=
    ⟨ContinuousMap.fst.comp f.simplex, fun s hs => congrArg Prod.fst (f.boundary_eq s hs)⟩
  let f₂ : BasedSimplex y i :=
    ⟨ContinuousMap.snd.comp f.simplex, fun s hs => congrArg Prod.snd (f.boundary_eq s hs)⟩
  obtain ⟨H₁⟩ := hx f₁
  obtain ⟨H₂⟩ := hy f₂
  exact ⟨{ toContinuousMap := H₁.toContinuousMap.prodMk H₂.toContinuousMap
           map_zero_left := fun s => Prod.ext (H₁.apply_zero s) (H₂.apply_zero s)
           map_one_left := fun s => Prod.ext (H₁.apply_one s) (H₂.apply_one s)
           prop' := fun t s hs => Prod.ext (H₁.eq_fst t hs) (H₂.eq_fst t hs) }⟩

theorem simplyConnectedSpace_prod_sphere (m : ℕ) :
    SimplyConnectedSpace (HandleSphere (m + 3) × HandleSphere (m + 3)) := by
  have := simplyConnectedSpace_handleSphere m
  refine simply_connected_iff_loops_nullhomotopic.2 ⟨inferInstance, fun x γ => ?_⟩
  have h₁ := SimplyConnectedSpace.paths_homotopic (γ.map continuous_fst) (Path.refl x.1)
  have h₂ := SimplyConnectedSpace.paths_homotopic (γ.map continuous_snd) (Path.refl x.2)
  obtain ⟨H₁⟩ := h₁
  obtain ⟨H₂⟩ := h₂
  exact ⟨{ toContinuousMap := H₁.toContinuousMap.prodMk H₂.toContinuousMap
           map_zero_left := fun s => Prod.ext (H₁.apply_zero s) (H₂.apply_zero s)
           map_one_left := fun s => Prod.ext (H₁.apply_one s) (H₂.apply_one s)
           prop' := fun t s hs => Prod.ext (H₁.eq_fst t hs) (H₂.eq_fst t hs) }⟩

theorem subsingleton_homology_prod_sphere (m i : ℕ) (h0 : 0 < i) (hi : i < m + 2) :
    Subsingleton (Homology ℤ (HandleSphere (m + 3) × HandleSphere (m + 3)) i) := by
  have := simplyConnectedSpace_handleSphere m
  have hv : ∀ l < m + 2, Hurewicz.Vanishes (sphereBase m, sphereBase m) l := by
    intro l hl
    have h := vanishes_of_homology_lt (sphereBase m) (m + 2)
      (subsingleton_homology_handleSphere m) l hl
    exact vanishes_prod h h
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  exact subsingleton_homology_of_vanishes _ (m + 2) hv j hi

theorem homology_eq_map_sphereInr (m : ℕ)
    (z : Homology ℤ (HandleSphere (m + 3) × HandleSphere (m + 3)) (m + 2))
    (hz : Homology.map ℤ ContinuousMap.fst (m + 2) z = 0) :
    z = Homology.map ℤ (sphereInr m) (m + 2) (Homology.map ℤ ContinuousMap.snd (m + 2) z) := by
  have := simplyConnectedSpace_prod_sphere m
  obtain ⟨h, w, hw, hwz⟩ := exists_sphere_map (m + 1) (by omega)
    (X := HandleSphere (m + 3) × HandleSphere (m + 3))
    (subsingleton_homology_prod_sphere m) z
  have hcomp (p : C(HandleSphere (m + 3) × HandleSphere (m + 3), HandleSphere (m + 3))) :
      Homology.map ℤ (p.comp h) (m + 2) w = Homology.map ℤ p (m + 2) z := by
    rw [Homology.map_comp, LinearMap.comp_apply, hwz]
  have h₁ : (ContinuousMap.fst.comp h).Homotopic
      (ContinuousMap.const _ (sphereBase m)) := by
    refine homotopic_of_homology_map_eq m _ _ fun x => ?_
    obtain ⟨c, hc⟩ := AddSubgroup.mem_zmultiples_iff.1
      (show x ∈ AddSubgroup.zmultiples w from hw ▸ AddSubgroup.mem_top _)
    rw [homology_map_const_eq_zero, ← hc, map_zsmul, hcomp, hz, zsmul_zero]
  have h₂ : h.Homotopic ((sphereInr m).comp (ContinuousMap.snd.comp h)) := by
    have := ContinuousMap.Homotopic.prodMk h₁
      (ContinuousMap.Homotopic.refl (ContinuousMap.snd.comp h))
    have e₁ : (ContinuousMap.fst.comp h).prodMk (ContinuousMap.snd.comp h) = h :=
      ContinuousMap.ext fun _ => rfl
    have e₂ : (ContinuousMap.const _ (sphereBase m)).prodMk (ContinuousMap.snd.comp h) =
        (sphereInr m).comp (ContinuousMap.snd.comp h) := ContinuousMap.ext fun _ => rfl
    rwa [e₁, e₂] at this
  calc z = Homology.map ℤ h (m + 2) w := hwz.symm
    _ = Homology.map ℤ ((sphereInr m).comp (ContinuousMap.snd.comp h)) (m + 2) w := by
      rw [Homology.map_eq_of_homotopic ℤ h₂]
    _ = _ := by rw [Homology.map_comp, LinearMap.comp_apply, hcomp]

theorem homology_map_sphereNeg_of_even (m : ℕ) (hm : Even m)
    (x : Homology ℤ (HandleSphere (m + 3)) (m + 2)) :
    Homology.map ℤ (sphereNeg (m + 3)) (m + 2) x = -x := by
  set e : EuclideanSpace ℝ (Fin (m + 3)) := EuclideanSpace.single (Fin.last (m + 2)) 1 with he
  have he1 : ‖e‖ = 1 := by simp [he]
  have he0 : e ≠ 0 := fun h => by
    rw [h, norm_zero] at he1
    exact zero_ne_one he1
  set T : EuclideanSpace ℝ (Fin (m + 3)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (m + 3)) :=
    (ℝ ∙ e)ᗮ.reflection with hT
  have hTv (v : HandleSphere (m + 3)) : (lastReflect m v).1 = T v.1 := by
    ext i
    rw [lastReflect_apply, hT, Submodule.reflection_orthogonal_apply,
      Submodule.reflection_singleton_apply, he1]
    change _ = -(2 • (⟪e, v.1⟫ / ((1 : ℝ) : ℝ) ^ 2) • e - v.1) i
    rw [he, EuclideanSpace.inner_single_left, map_one, one_mul, one_pow, div_one]
    split_ifs with h
    · subst h
      simp only [PiLp.sub_apply, PiLp.smul_apply, PiLp.single_apply, ite_eq_left,
        smul_eq_mul, mul_one, nsmul_eq_mul, Nat.cast_ofNat]
      ring
    · simp only [PiLp.sub_apply, PiLp.smul_apply, PiLp.single_apply,
        ite_eq_right h, smul_eq_mul, mul_zero, smul_zero, zero_sub, neg_neg]
  have hTd : LinearMap.det (T.toLinearEquiv : EuclideanSpace ℝ (Fin (m + 3)) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin (m + 3))) = -1 := by
    have h := Submodule.det_reflection (𝕜 := ℝ) (K := (ℝ ∙ e)ᗮ)
    rw [Submodule.orthogonal_orthogonal, finrank_span_singleton he0, pow_one] at h
    exact h
  have hR : (ContinuousMap.id _).Homotopic ((lastReflect m).comp (sphereNeg (m + 3))) := by
    refine homotopic_id_of_det_pos
      ((-1 : ℝ) • (T.toLinearEquiv : EuclideanSpace ℝ (Fin (m + 3)) →ₗ[ℝ]
        EuclideanSpace ℝ (Fin (m + 3)))) ?_ _ fun s => ?_
    · rw [LinearMap.det_smul, finrank_euclideanSpace_fin, hTd, pow_add, hm.neg_one_pow]
      norm_num
    · have h : ((-1 : ℝ) • (T.toLinearEquiv : EuclideanSpace ℝ (Fin (m + 3)) →ₗ[ℝ]
          EuclideanSpace ℝ (Fin (m + 3)))) s.1 = T (-s.1) := by
        rw [LinearMap.smul_apply, neg_one_smul, map_neg]
        rfl
      change (lastReflect m (sphereNeg (m + 3) s)).1 = _
      rw [h, hTv, LinearIsometryEquiv.norm_map, norm_neg, norm_eq_of_mem_sphere, inv_one,
        one_smul]
      rfl
  have h1 : Homology.map ℤ (lastReflect m) (m + 2)
      (Homology.map ℤ (sphereNeg (m + 3)) (m + 2) x) = x := by
    rw [← LinearMap.comp_apply, ← Homology.map_comp,
      Homology.map_eq_of_homotopic ℤ hR.symm, Homology.map_id]
    rfl
  have h2 := (exists_homology_sphere_equiv m).2 (Homology.map ℤ (sphereNeg (m + 3)) (m + 2) x)
  change Homology.map ℤ (lastReflect m) (m + 2) _ = -_ at h2
  rw [h1] at h2
  exact (neg_eq_iff_eq_neg.2 h2).symm

theorem homology_graph_sub_antigraph (m : ℕ) (hm : Even m)
    (u : C(HandleSphere (m + 3), HandleSphere (m + 3))) (d : ℤ)
    (hd : ∀ x : Homology ℤ (HandleSphere (m + 3)) (m + 2), Homology.map ℤ u (m + 2) x = d • x)
    (g : Homology ℤ (HandleSphere (m + 3)) (m + 2)) :
    Homology.map ℤ ((ContinuousMap.id _).prodMk u) (m + 2) g -
      Homology.map ℤ ((ContinuousMap.id _).prodMk ((sphereNeg (m + 3)).comp u)) (m + 2) g =
      Homology.map ℤ (sphereInr m) (m + 2) ((2 * d) • g) := by
  have hfst (v : C(HandleSphere (m + 3), HandleSphere (m + 3))) :
      Homology.map ℤ ContinuousMap.fst (m + 2)
        (Homology.map ℤ ((ContinuousMap.id _).prodMk v) (m + 2) g) = g := by
    rw [← LinearMap.comp_apply, ← Homology.map_comp]
    change Homology.map ℤ (ContinuousMap.id _) (m + 2) g = g
    rw [Homology.map_id]
    rfl
  have hsnd (v : C(HandleSphere (m + 3), HandleSphere (m + 3))) :
      Homology.map ℤ ContinuousMap.snd (m + 2)
        (Homology.map ℤ ((ContinuousMap.id _).prodMk v) (m + 2) g) =
        Homology.map ℤ v (m + 2) g := by
    rw [← LinearMap.comp_apply, ← Homology.map_comp]
    rfl
  set z := Homology.map ℤ ((ContinuousMap.id _).prodMk u) (m + 2) g -
    Homology.map ℤ ((ContinuousMap.id _).prodMk ((sphereNeg (m + 3)).comp u)) (m + 2) g with hz
  have h1 : Homology.map ℤ ContinuousMap.fst (m + 2) z = 0 := by
    rw [hz, map_sub, hfst, hfst, sub_self]
  have h2 : Homology.map ℤ ContinuousMap.snd (m + 2) z = (2 * d) • g := by
    rw [hz, map_sub, hsnd, hsnd, Homology.map_comp, LinearMap.comp_apply,
      homology_map_sphereNeg_of_even m hm, hd, sub_neg_eq_add, two_mul, add_smul]
  rw [← h2]
  exact homology_eq_map_sphereInr m z h1

end Novikov.HomotopySphere.EvenSurgery
