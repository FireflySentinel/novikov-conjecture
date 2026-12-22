module

public import Novikov.WallSurgery.Tori.Normal.NovikovSpan

@[expose] public section

noncomputable section

open CategoryTheory Set Function Module
open Novikov.PontryaginDef
open scoped TensorProduct

namespace Novikov.WallSurgery.Tori

open SmoothCobordism (HandleSphere)

theorem sphereOne_eq (y : HandleSphere 1) :
    y = stereoSpherePoint true 0 ∨ y = stereoSpherePoint false 0 := by
  have h : y.1 (Fin.last 0) ^ 2 = 1 := by
    have h := norm_sq_succ (k := 0) y.1
    rw [mem_sphere_zero_iff_norm.1 y.2, one_pow, Fin.sum_univ_zero, zero_add] at h
    exact h.symm
  have h₀ : (stereoSpherePoint (k := 0) false 0).1 (Fin.last 0) = 1 := by
    change stereoUp (0 : EuclideanSpace ℝ (Fin 0)) (Fin.last 0) = 1
    rw [stereoUp_last, norm_zero]
    norm_num
  have h₁ : (stereoSpherePoint (k := 0) true 0).1 (Fin.last 0) = -1 := by
    change southFlip 0 (stereoUp (stereoMirror 0 0)) (Fin.last 0) = -1
    rw [southFlip_last, stereoUp_last, map_zero, norm_zero]
    norm_num
  have ext (z : HandleSphere 1) (e : y.1 (Fin.last 0) = z.1 (Fin.last 0)) : y = z :=
    Subtype.ext (PiLp.ext fun i => by rwa [Subsingleton.elim i (Fin.last 0)])
  rcases sq_eq_one_iff.1 h with h | h
  · exact Or.inr (ext _ (h.trans h₀.symm))
  · exact Or.inl (ext _ (h.trans h₁.symm))

theorem stereoSpherePoint_zero_ne :
    stereoSpherePoint (k := 0) true 0 ≠ stereoSpherePoint false 0 := by
  intro h
  have h' := congrArg (fun z : HandleSphere 1 => z.1 (Fin.last 0)) h
  change southFlip 0 (stereoUp (stereoMirror 0 0)) (Fin.last 0) =
    stereoUp (0 : EuclideanSpace ℝ (Fin 0)) (Fin.last 0) at h'
  rw [southFlip_last, stereoUp_last, stereoUp_last, map_zero, norm_zero] at h'
  norm_num at h'

theorem pairing_eq_zero_zero (n q r : ℕ) (h : q + r = 0 + n)
    (β : rationalCohomology (TopCat.of (SphereProduct 0 n)) q)
    (hs : rationalCohomologyMap (TopCat.ofHom (southSlice 0 n)) q β = 0)
    (hz : ∀ z : rationalCohomology (TopCat.of (Torus n)) r,
      rationalCupProduct (TopCat.of (SphereProduct 0 n)) r q (0+n) (by omega)
        (rationalCohomologyMap (topologicalProductFst (TopCat.of (Torus n))
          (TopCat.of (HandleSphere (0+1)))) r z) β
        (sphereProductOriented 0 n).rationalFundamentalClass = 0)
    (γ : rationalCohomology (TopCat.of (SphereProduct 0 n)) r) :
    rationalCupProduct (TopCat.of (SphereProduct 0 n)) r q (0+n) (by omega) γ β
      (sphereProductOriented 0 n).rationalFundamentalClass = 0 := by
  let X := TopCat.of (SphereProduct 0 n)
  let pr : X ⟶ TopCat.of (Torus n) := TopCat.ofHom ⟨Prod.fst, continuous_fst⟩
  let sN : TopCat.of (Torus n) ⟶ X := TopCat.ofHom
    ⟨fun t => (t, stereoSpherePoint false 0), continuous_id.prodMk continuous_const⟩
  let sS : TopCat.of (Torus n) ⟶ X := TopCat.ofHom (southSlice 0 n)
  set z := rationalCohomologyMap sN r γ with hzdef
  set γ' := γ - rationalCohomologyMap pr r z with hγ'
  let U : Set X := (fun x : SphereProduct 0 n => x.2) ⁻¹' {stereoSpherePoint true 0}
  let V : Set X := (fun x : SphereProduct 0 n => x.2) ⁻¹' {stereoSpherePoint false 0}
  have hUV : U = Vᶜ := by
    ext x
    change x.2 = stereoSpherePoint true 0 ↔ ¬x.2 = stereoSpherePoint false 0
    constructor
    · intro e e'
      exact stereoSpherePoint_zero_ne (e.symm.trans e')
    · exact fun e => (sphereOne_eq x.2).resolve_right e
  have hVc : IsClosed V :=
    isClosed_singleton.preimage (continuous_snd : Continuous fun x : SphereProduct 0 n => x.2)
  have hUc : IsClosed U :=
    isClosed_singleton.preimage (continuous_snd : Continuous fun x : SphereProduct 0 n => x.2)
  have hUo : IsOpen U := hUV ▸ hVc.isOpen_compl
  have hVo : IsOpen V := by
    have e : V = Uᶜ := by rw [hUV, compl_compl]
    exact e ▸ hUc.isOpen_compl
  have hc : U ∪ V = univ := by rw [hUV, compl_union_self]
  have hd : Disjoint U V := hUV ▸ disjoint_compl_left
  have hcup : rationalCupProduct X r q (0+n) (by omega) γ' β = 0 := by
    refine (disjointCoverCohomologyEquiv U V hUo hVo hc hd (0+n)).injective ?_
    rw [map_zero, disjointCoverCohomologyEquiv_apply, rationalCupProduct_pullback,
      rationalCupProduct_pullback]
    have hβ : rationalCohomologyMap (singularSubspaceIncl U) q β = 0 := by
      let g : TopCat.of U ⟶ TopCat.of (Torus n) := singularSubspaceIncl U ≫ pr
      have e : singularSubspaceIncl U = g ≫ sS :=
        TopCat.hom_ext (ContinuousMap.ext fun x => Prod.ext rfl x.2)
      rw [e, cohomologyMap_comp, hs, map_zero]
    have hγ : rationalCohomologyMap (singularSubspaceIncl V) r γ' = 0 := by
      let g : TopCat.of V ⟶ TopCat.of (Torus n) := singularSubspaceIncl V ≫ pr
      have e : singularSubspaceIncl V = g ≫ sN :=
        TopCat.hom_ext (ContinuousMap.ext fun x => Prod.ext rfl x.2)
      have e' : sN ≫ pr = 𝟙 _ := rfl
      have h₀ : rationalCohomologyMap sN r γ' = 0 := by
        rw [hγ', map_sub, ← cohomologyMap_comp, e', cohomologyMap_id, sub_self]
      rw [e, cohomologyMap_comp, h₀, map_zero]
    rw [hβ, hγ, cup_zero_right, cup_zero_left]
    rfl
  have e : γ = rationalCohomologyMap pr r z + γ' := by
    rw [hγ']
    abel
  rw [e, rationalCupProduct_add_left, hcup, add_zero]
  exact hz z

theorem pairing_eq_zero_succ (m n q r : ℕ) (h : q + r = m+1+n)
    (β : rationalCohomology (TopCat.of (SphereProduct (m+1) n)) q)
    (hs : rationalCohomologyMap (TopCat.ofHom (southSlice (m+1) n)) q β = 0)
    (hz : ∀ z : rationalCohomology (TopCat.of (Torus n)) r,
      rationalCupProduct (TopCat.of (SphereProduct (m+1) n)) r q ((m+1)+n) (by omega)
        (rationalCohomologyMap (topologicalProductFst (TopCat.of (Torus n))
          (TopCat.of (HandleSphere ((m+1)+1)))) r z) β
        (sphereProductOriented (m+1) n).rationalFundamentalClass = 0)
    (γ : rationalCohomology (TopCat.of (SphereProduct (m+1) n)) r) :
    rationalCupProduct (TopCat.of (SphereProduct (m+1) n)) r q ((m+1)+n) (by omega) γ β
      (sphereProductOriented (m+1) n).rationalFundamentalClass = 0 := by
  obtain ⟨v, hv0, hv1, hv2⟩ := exists_sphereGenerator m
  let T := torusTop n
  let S := sphereTop (m+1)
  set sS : T ⟶ topologicalProduct T S := TopCat.ofHom (southSlice (m+1) n) with hsS
  have hsfst : sS ≫ topologicalProductFst T S = 𝟙 T := rfl
  have hpt : rationalCohomologyMap (sS ≫ topologicalProductSnd T S) (m+1) v = 0 := by
    let a : T ⟶ (torusManifold 0).space :=
      TopCat.ofHom (ContinuousMap.const (Torus n) (fun _ => 0 : Torus 0))
    let b : (torusManifold 0).space ⟶ S :=
      TopCat.ofHom (ContinuousMap.const (Torus 0) (stereoSpherePoint true 0))
    have e : sS ≫ topologicalProductSnd T S = a ≫ b := rfl
    rw [e, cohomologyMap_comp,
      eq_zero_of_dim_lt (torusManifold 0) (by omega) (rationalCohomologyMap b (m+1) v),
      map_zero]
  obtain ⟨x, ⟨a, rfl⟩, y, hy, hxy⟩ :=
    Submodule.mem_sup.1 (mem_span_cross m n q v hv0 hv1 hv2 β)
  by_cases hk : m+1 ≤ q
  swap
  · rw [iSup_neg hk, Submodule.mem_bot] at hy
    rw [hy, add_zero] at hxy
    rw [← hxy, ← cohomologyMap_comp, hsfst, cohomologyMap_id] at hs
    rw [← hxy, hs, map_zero, cup_zero_right]
    rfl
  rw [iSup_pos hk] at hy
  obtain ⟨b, rfl⟩ := hy
  have hb : rationalCohomologyMap sS q (crossMap (n := n) v q hk b) = 0 := by
    change rationalCohomologyMap sS q (rationalCrossProductAt T S (q - (m+1)) (m+1) q
      (by omega) b v) = 0
    unfold rationalCrossProductAt
    rw [rationalCupProduct_pullback, ← cohomologyMap_comp, ← cohomologyMap_comp, hpt,
      cup_zero_right]
  have ha : a = 0 := by
    rw [← hxy, map_add, hb, add_zero, ← cohomologyMap_comp, hsfst, cohomologyMap_id] at hs
    exact hs
  rw [ha, map_zero, zero_add] at hxy
  rw [← hxy]
  have hr : r = m+1+n - q := by omega
  let L : rationalCohomology (topologicalProduct T S) r →ₗ[ℚ] ℚ :=
    (Module.Dual.eval ℚ _ (sphereProductOriented (m+1) n).rationalFundamentalClass).comp
      ((rationalCupBilinear (topologicalProduct T S) r q (m+1+n) (by omega)).flip
        (crossMap (n := n) v q hk b))
  have hL : LinearMap.range (rationalCohomologyMap (topologicalProductFst T S) r) ⊔
      (⨆ h : m+1 ≤ r, LinearMap.range (crossMap (n := n) v r h)) ≤ LinearMap.ker L := by
    refine sup_le ?_ (iSup_le fun hr' => ?_)
    · rintro _ ⟨z, rfl⟩
      rw [LinearMap.mem_ker]
      have h' := hz z
      rw [← hxy] at h'
      exact h'
    · rintro _ ⟨c, rfl⟩
      rw [LinearMap.mem_ker]
      change rationalCupProduct (topologicalProduct T S) r q (m+1+n) (by omega)
        (rationalCrossProductAt T S (r - (m+1)) (m+1) r (by omega) c v)
        (rationalCrossProductAt T S (q - (m+1)) (m+1) q (by omega) b v)
        (sphereProductOriented (m+1) n).rationalFundamentalClass = 0
      have hvv : rationalCupProduct S (m+1) (m+1) (m+1+(m+1)) rfl v v = 0 :=
        hv2 _ (by omega) (by omega) _
      have e : rationalCupProduct (topologicalProduct T S) r q (m+1+n) (by omega)
          (rationalCrossProductAt T S (r - (m+1)) (m+1) r (by omega) c v)
          (rationalCrossProductAt T S (q - (m+1)) (m+1) q (by omega) b v) = 0 := by
        rw [rationalCrossProduct_cupAt, hvv]
        have e₀ (i j t : ℕ) (hij : i + j = t) (u : rationalCohomology T i) :
            rationalCrossProductAt T S i j t hij u 0 = 0 := by
          unfold rationalCrossProductAt
          rw [map_zero, cup_zero_right]
        rw [e₀, smul_zero]
      rw [e]
      rfl
  exact hL (mem_span_cross m n r v hv0 hv1 hv2 γ)

theorem eq_zero_of_slices (k n q r : ℕ) (h : q + r = k + n)
    (β : rationalCohomology (TopCat.of (SphereProduct k n)) q)
    (hs : rationalCohomologyMap (TopCat.ofHom (southSlice k n)) q β = 0)
    (hz : ∀ z : rationalCohomology (TopCat.of (Torus n)) r,
      rationalCupProduct (TopCat.of (SphereProduct k n)) r q (k+n) (by omega)
        (rationalCohomologyMap (topologicalProductFst (TopCat.of (Torus n))
          (TopCat.of (HandleSphere (k+1)))) r z) β
        (sphereProductOriented k n).rationalFundamentalClass = 0) :
    β = 0 := by
  have key : ∀ γ : rationalCohomology (TopCat.of (SphereProduct k n)) r,
      rationalCupProduct (TopCat.of (SphereProduct k n)) r q (k+n) (by omega) γ β
        (sphereProductOriented k n).rationalFundamentalClass = 0 := by
    intro γ
    cases k with
    | zero => exact pairing_eq_zero_zero n q r h β hs hz γ
    | succ m => exact pairing_eq_zero_succ m n q r h β hs hz γ
  refine (LinearEquiv.map_eq_zero_iff
    (rationalManifoldPairingEquiv (sphereProductOriented k n) q r h)).1 ?_
  refine LinearMap.ext fun (γ : rationalCohomology (TopCat.of (SphereProduct k n)) r) => ?_
  change rationalCupProduct (TopCat.of (SphereProduct k n)) q r (k+n) h β γ
    (sphereProductOriented k n).rationalFundamentalClass = 0
  rw [rationalCupProduct_gradedComm]
  exact (congrArg (fun t : ℚ => (-1 : ℚ)^(q*r) • t) (key γ)).trans (smul_zero _)

end Novikov.WallSurgery.Tori
