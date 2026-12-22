module

public import Novikov.WallSurgery.Immersion.Smale.Deform

@[expose] public section

noncomputable section

open Set Function Metric Topology ContinuousMap
open scoped ContDiff unitInterval

namespace Novikov.WallSurgery.Smale

variable {k n : ℕ}

theorem compresses_derivativeMap_point (hn : 0 + 1 ≤ n) :
    Compresses (derivativeMap (hemisphereImm (k := 0) hn)) := by
  intro m u v hv
  let f₀ := hemisphereImm (k := 0) hn
  have hsph : ∀ x : 𝔼 0, x ∉ sphere (0 : 𝔼 0) 1 := fun x hx =>
    Sphere.ne_zero ⟨x, hx⟩ (Subsingleton.elim _ _)
  let F : I × RelativeImm f₀ → 𝔼 0 → 𝔼 n := fun q x =>
    (q.1 : ℝ) • q.2.1.ext x + (1 - (q.1 : ℝ)) • f₀.ext x
  have hFs : ∀ q, ContDiff ℝ ∞ (F q) := fun q =>
    (q.2.1.contDiff_ext.const_smul _).add (f₀.contDiff_ext.const_smul _)
  have hFf : SmoothFamily F (closedBall (0 : 𝔼 0) 1) := by
    have ht : SmoothFamily (fun (q : I × RelativeImm f₀) (_ : 𝔼 0) => (q.1 : ℝ))
        (closedBall (0 : 𝔼 0) 1) := SmoothFamily.param (by fun_prop)
    have h1t : SmoothFamily (fun (q : I × RelativeImm f₀) (_ : 𝔼 0) => 1 - (q.1 : ℝ))
        (closedBall (0 : 𝔼 0) 1) := SmoothFamily.param (by fun_prop)
    exact (ht.smul (smoothFamily_ext (continuous_subtype_val.comp continuous_snd))).add
      (h1t.smul (SmoothFamily.of_contDiff f₀.contDiff_ext))
  let c₀ : I × RelativeImm f₀ → DiskImm 0 n := fun q =>
    ⟨fun x => F q x, F q, hFs q, fun _ => rfl, fun _ _ _ _ _ => Subsingleton.elim _ _⟩
  have hc₀ : Continuous c₀ := continuous_diskImm hFf hFs fun _ _ => rfl
  let c : C(I × RelativeImm f₀, RelativeImm f₀) :=
    ⟨fun q => ⟨c₀ q, fun x hx => (hsph x hx).elim⟩, hc₀.subtype_mk _⟩
  have hE : Extends (RelativeImm f₀) := by
    refine extends_of_contraction c ⟨f₀, fun x hx => (hsph x hx).elim⟩ (fun h => ?_) fun h => ?_
    · refine Subtype.ext (DiskImm.eq_of_apply fun x => ?_)
      change F (0, h) x = f₀ x
      simp only [F, Set.Icc.coe_zero, zero_smul, zero_add, sub_zero, one_smul, f₀.ext_apply]
    · refine Subtype.ext (DiskImm.eq_of_apply fun x => ?_)
      change F (1, h) x = h.1 x
      simp only [F, Set.Icc.coe_one, one_smul, sub_self, zero_smul, add_zero, h.1.ext_apply]
  obtain ⟨w, hw⟩ := hE m u
  have hsub : ∀ a b : RelativeFrame f₀, a = b := fun a b =>
    Subtype.ext (ContinuousMap.ext fun x => by
      ext1 y
      rw [Subsingleton.elim y 0, map_zero, map_zero])
  have he : (derivativeMap f₀).comp w = v := ContinuousMap.ext fun z => hsub _ _
  refine ⟨w, hw, ?_⟩
  rw [he]
  exact ContinuousMap.HomotopicRel.refl v

theorem compresses_derivativeMap_isometry (e : 𝔼 n ≃ₗᵢ[ℝ] 𝔼 n) (g g' : 𝔼 k →ₗᵢ[ℝ] 𝔼 n)
    (he : ∀ x, e (g x) = g' x) (h : Compresses (derivativeMap (flatDisk g))) :
    Compresses (derivativeMap (flatDisk g')) := by
  set L : 𝔼 n →L[ℝ] 𝔼 n := e.toLinearIsometry.toContinuousLinearMap with hL
  set L' : 𝔼 n →L[ℝ] 𝔼 n := e.symm.toLinearIsometry.toContinuousLinearMap with hL'
  refine compresses_derivativeMap_of_diffeomorph (Θ := L) (Θ' := L') L.contDiff L'.contDiff
    (fun q => e.symm_apply_apply q) (fun q => e.apply_symm_apply q) (f₀ := flatDisk g)
    (f₁ := flatDisk g') (fun x _ => ⟨he x, ?_⟩) h
  rw [L.fderiv, flatDisk_deriv, flatDisk_deriv]
  exact ContinuousLinearMap.ext he

theorem exists_isometry_extending (g g' : 𝔼 k →ₗᵢ[ℝ] 𝔼 n) :
    ∃ e : 𝔼 n ≃ₗᵢ[ℝ] 𝔼 n, ∀ x, e (g x) = g' x := by
  let L : LinearMap.range g.toLinearMap →ₗᵢ[ℝ] 𝔼 n :=
    g'.comp g.equivRange.symm.toLinearIsometry
  refine ⟨L.extend.toLinearIsometryEquiv rfl, fun x => ?_⟩
  have h : L.extend (g x) = L (g.equivRange x) := L.extend_apply (g.equivRange x)
  refine h.trans ?_
  change g' (g.equivRange.symm (g.equivRange x)) = g' x
  rw [g.equivRange.symm_apply_apply]

theorem compresses_derivativeMap_hemisphere_of_flat (hn : k + 1 ≤ n)
    (h : Compresses (derivativeMap (flatDisk (inclusion (k := k) (Nat.le_of_succ_le hn))))) :
    Compresses (derivativeMap (hemisphereImm (k := k) hn)) := by
  have hkn : k < n := hn
  set g := inclusion (k := k) (n := n) (Nat.le_of_succ_le hn) with hg
  set e := lastVector (k := k) hkn with hed
  have he : ∀ y, inner ℝ e (g y) = (0 : ℝ) := fun y => inner_lastVector_inclusion hkn y
  have he1 : ‖e‖ = 1 := norm_lastVector hkn
  have hb : hemispherePoint k n = bent g e := funext fun x => hemispherePoint_eq hkn x
  refine compresses_derivativeMap_of_diffeomorph (Θ := twist g e 1) (Θ' := twist g e (-1))
    (contDiff_twist g e 1) (contDiff_twist g e (-1)) (fun q => twist_neg_twist g e he he1 1 q)
    (fun q => ?_) (f₀ := flatDisk g) (f₁ := hemisphereImm hn) (fun x hx => ?_) h
  · have h' := twist_neg_twist g e he he1 (-1) q
    rwa [neg_neg] at h'
  obtain ⟨h1, h2⟩ := twist_jet g e he hx
  refine ⟨h1.trans (congrFun hb x).symm, ?_⟩
  rw [flatDisk_deriv, (hemisphereImm hn).deriv_eq_fderiv contDiff_hemispherePoint fun _ => rfl,
    hb]
  exact h2

theorem compresses_derivativeMap (k : ℕ) : ∀ n : ℕ, ∀ hn : k + 1 ≤ n,
    Compresses (derivativeMap (hemisphereImm (k := k) hn)) := by
  induction k with
  | zero => exact fun n hn => compresses_derivativeMap_point hn
  | succ k ih =>
    intro n hn
    have hK : k + 1 ≤ n := Nat.le_of_succ_le hn
    refine compresses_derivativeMap_hemisphere_of_flat hn ?_
    exact compresses_derivativeMap_flat hK hn (compresses_framingMap hK (ih n hK))

theorem compresses_derivativeMap_flatDisk (hk : 1 ≤ k) (hkn : k < n)
    (g : 𝔼 k →ₗᵢ[ℝ] 𝔼 n) : Compresses (derivativeMap (flatDisk g)) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have hK : j + 1 ≤ n := hkn.le
  obtain ⟨e, he⟩ := exists_isometry_extending (inclusion (k := j + 1) hK) g
  exact compresses_derivativeMap_isometry e _ g he
    (compresses_derivativeMap_flat hK hkn (compresses_framingMap hK (compresses_derivativeMap j n
      hK)))

theorem isSerreFibration_boundaryMap (hkn : k < n) :
    Novikov.Serre.IsSerreFibration (boundaryMap k n) :=
  isSerreFibration_boundaryMap_of_lt hkn

theorem isWeakHomotopyEquivalence_derivativeMap_hemisphere (hkn : k < n) :
    IsWeakHomotopyEquivalence (derivativeMap (hemisphereImm (k := k) (n := n) hkn)) :=
  (compresses_derivativeMap k n hkn).isWeakHomotopyEquivalence

theorem isWeakHomotopyEquivalence_derivativeMap_flatDisk (hk : 1 ≤ k) (hkn : k < n)
    (g : 𝔼 k →ₗᵢ[ℝ] 𝔼 n) : IsWeakHomotopyEquivalence (derivativeMap (flatDisk g)) :=
  (compresses_derivativeMap_flatDisk hk hkn g).isWeakHomotopyEquivalence

end Novikov.WallSurgery.Smale
