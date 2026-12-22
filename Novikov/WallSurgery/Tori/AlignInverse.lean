module

public import Novikov.WallSurgery.Tori.CobordismFace
public import Novikov.WallSurgery.Tori.CobordismNormal
public import Novikov.WallSurgery.Tori.Normal.Hemisphere
public import Novikov.WallSurgery.Tori.Tools
public import Mathlib.Geometry.Manifold.Instances.Sphere

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace Filter
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Tori

open SmoothCobordism (HandleSphere)
open _root_.Novikov.WallSurgery.Normal (liftTo eventually_liftTo contMDiffAt_liftTo)

variable {k n : ℕ}

theorem exists_inverse_on_collar (y : StructureRep k n) (g₀ : C(Target k n, y.manifold)) :
    ∃ e : Target k n → y.manifold,
      ContinuousOn e {z | 1 / 2 < ‖(z.1 : EuclideanSpace ℝ (Fin k))‖} ∧
      (∀ z : Target k n, 1 / 2 < ‖(z.1 : EuclideanSpace ℝ (Fin k))‖ → y.map (e z) = z) ∧
      (∀ x, 1 / 2 < ‖((y.map x).1 : EuclideanSpace ℝ (Fin k))‖ → e (y.map x) = x) := by
  let O : Set (Target k n) := {z | 1 / 2 < ‖(z.1 : EuclideanSpace ℝ (Fin k))‖}
  have hinj : Injective (O.restrictPreimage y.map) := by
    rintro ⟨x, hx⟩ ⟨x', hx'⟩ e
    have e' : y.map x = y.map x' := congrArg Subtype.val e
    obtain ⟨a, ha⟩ := exists_collar_eq y hx
    obtain ⟨b, hb⟩ := exists_collar_eq y hx'
    refine Subtype.ext ?_
    change x = x'
    rw [← ha, ← hb]
    refine collar_eq_of_collarPoint_eq y ?_
    rw [← y.collar.map_toFun, ← y.collar.map_toFun, ha, hb, e']
  have hsurj : Surjective (O.restrictPreimage y.map) := by
    rintro ⟨z, hz⟩
    obtain ⟨a, ha⟩ := exists_collarPoint_eq hz
    have e : y.map (y.collar.toFun a) = z := (y.collar.map_toFun a).trans ha
    exact ⟨⟨y.collar.toFun a, show y.map (y.collar.toFun a) ∈ O from e.symm ▸ hz⟩, Subtype.ext e⟩
  have hres : Continuous (O.restrictPreimage y.map) := y.map.continuous.restrictPreimage
  have hcl : IsClosedMap (O.restrictPreimage y.map) := y.map.continuous.isClosedMap.restrictPreimage O
  obtain ⟨φ, hφ⟩ : ∃ φ : (y.map ⁻¹' O) ≃ₜ O, ∀ x, φ x = O.restrictPreimage y.map x :=
    ⟨(Equiv.ofBijective _ ⟨hinj, hsurj⟩).toHomeomorphOfContinuousClosed hres hcl, fun _ => rfl⟩
  classical
  refine ⟨fun z => if hz : z ∈ O then (φ.symm ⟨z, hz⟩).1 else g₀ z, ?_, fun z hz => ?_,
    fun x hx => ?_⟩
  · change ContinuousOn _ O
    rw [continuousOn_iff_continuous_domRestrict]
    refine (continuous_subtype_val.comp φ.symm.continuous).congr fun z => ?_
    change (φ.symm z).1 = dite (z.1 ∈ O) (fun hz => (φ.symm ⟨z.1, hz⟩).1) (fun _ => g₀ z.1)
    rw [dite_eq_left z.2]
  · have h₁ := congrArg Subtype.val (φ.apply_symm_apply ⟨z, hz⟩)
    rw [hφ] at h₁
    change y.map (dite (z ∈ O) (fun hz => (φ.symm ⟨z, hz⟩).1) (fun _ => g₀ z)) = z
    rw [dite_eq_left (show z ∈ O from hz)]
    exact h₁
  · have h₁ : φ.symm ⟨y.map x, hx⟩ = ⟨x, hx⟩ := by
      rw [φ.symm_apply_eq]
      exact (hφ ⟨x, hx⟩).symm
    change dite (y.map x ∈ O) (fun hz => (φ.symm ⟨y.map x, hz⟩).1) (fun _ => g₀ (y.map x)) = x
    rw [dite_eq_left (show y.map x ∈ O from hx), h₁]

theorem exists_retime_homotopy {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (g g₀ : C(Y, X)) (f : C(X, Y)) (K₀ : ContinuousMap.Homotopy (g₀.comp f) (ContinuousMap.id X))
    (τ : C(X, unitInterval)) (hg : ∀ x, g (f x) = K₀ (τ x, x)) :
    ∃ K : ContinuousMap.Homotopy (g.comp f) (ContinuousMap.id X),
      ∀ s x, τ x = 1 → K (s, x) = x := by
  have hr : Continuous fun p : unitInterval × X =>
      projIcc (0 : ℝ) 1 zero_le_one ((1 - (p.1 : ℝ)) * (τ p.2 : ℝ) + (p.1 : ℝ)) :=
    continuous_projIcc.comp (((continuous_const.sub
      (continuous_subtype_val.comp continuous_fst)).mul (continuous_subtype_val.comp
        (τ.continuous.comp continuous_snd))).add (continuous_subtype_val.comp continuous_fst))
  have h0 : ∀ x, projIcc (0 : ℝ) 1 zero_le_one
      ((1 - ((0 : unitInterval) : ℝ)) * (τ x : ℝ) + ((0 : unitInterval) : ℝ)) = τ x := by
    intro x
    rw [Icc.coe_zero, sub_zero, one_mul, add_zero, projIcc_val]
  have h1 : ∀ x, projIcc (0 : ℝ) 1 zero_le_one
      ((1 - ((1 : unitInterval) : ℝ)) * (τ x : ℝ) + ((1 : unitInterval) : ℝ)) = 1 := by
    intro x
    rw [Icc.coe_one, sub_self, zero_mul, zero_add]
    exact projIcc_right zero_le_one
  have hend : ∀ x, K₀ (1, x) = x := fun x => K₀.apply_one x
  refine ⟨{ toContinuousMap := ⟨fun p => K₀ (projIcc (0 : ℝ) 1 zero_le_one
              ((1 - (p.1 : ℝ)) * (τ p.2 : ℝ) + (p.1 : ℝ)), p.2),
              K₀.continuous.comp (hr.prodMk continuous_snd)⟩
            map_zero_left := fun x => (congrArg (fun a => K₀ (a, x)) (h0 x)).trans (hg x).symm
            map_one_left := fun x => (congrArg (fun a => K₀ (a, x)) (h1 x)).trans (hend x) },
    fun s x hx => ?_⟩
  change K₀ (projIcc (0 : ℝ) 1 zero_le_one ((1 - (s : ℝ)) * (τ x : ℝ) + (s : ℝ)), x) = x
  have e : projIcc (0 : ℝ) 1 zero_le_one ((1 - (s : ℝ)) * (τ x : ℝ) + (s : ℝ)) = 1 := by
    rw [hx, Icc.coe_one, mul_one, sub_add_cancel]
    exact projIcc_right zero_le_one
  rw [e]
  exact hend x

theorem exists_rel_homotopyInverse (y : StructureRep k n) :
    ∃ g : C(Target k n, y.manifold),
      (∀ z : Target k n, 3 / 4 ≤ ‖(z.1 : EuclideanSpace ℝ (Fin k))‖ → y.map (g z) = z) ∧
      (∀ x, 3 / 4 ≤ ‖((y.map x).1 : EuclideanSpace ℝ (Fin k))‖ → g (y.map x) = x) ∧
      (∃ K : ContinuousMap.Homotopy (g.comp y.map) (ContinuousMap.id _),
        ∀ s x, 3 / 4 ≤ ‖((y.map x).1 : EuclideanSpace ℝ (Fin k))‖ → K (s, x) = x) ∧
      (y.map.comp g).Homotopic (ContinuousMap.id _) := by
  obtain ⟨g₀, hK, hR⟩ : ∃ g₀ : C(Target k n, y.manifold),
      (g₀.comp y.map).Homotopic (ContinuousMap.id _) ∧
        (y.map.comp g₀).Homotopic (ContinuousMap.id _) := by
    obtain ⟨h, hh⟩ := y.isHomotopyEquiv
    exact ⟨h.invFun, hh ▸ h.left_inv, hh ▸ h.right_inv⟩
  obtain ⟨K₀⟩ := hK
  obtain ⟨e, hec, hfe, hef⟩ := exists_inverse_on_collar y g₀
  have hrad : Continuous fun z : Target k n => ‖(z.1 : EuclideanSpace ℝ (Fin k))‖ :=
    continuous_norm.comp (continuous_subtype_val.comp continuous_fst)
  obtain ⟨t, htc, ht0, ht1⟩ : ∃ t : ℝ → unitInterval, Continuous t ∧ (∀ a ≤ 5 / 8, t a = 0) ∧
      ∀ a, 3 / 4 ≤ a → t a = 1 :=
    ⟨fun a => projIcc 0 1 zero_le_one (8 * a - 5),
      continuous_projIcc.comp ((continuous_const.mul continuous_id).sub continuous_const),
      fun a ha => projIcc_of_le_left zero_le_one (by linarith),
      fun a ha => projIcc_of_right_le zero_le_one (by linarith)⟩
  have hend0 : ∀ x, K₀ (0, x) = g₀ (y.map x) := fun x => K₀.apply_zero x
  have hglue : ∀ z : Target k n, ‖(z.1 : EuclideanSpace ℝ (Fin k))‖ = 5 / 8 →
      g₀ z = K₀ (t ‖(z.1 : EuclideanSpace ℝ (Fin k))‖, e z) := by
    intro z hz
    have hzO : 1 / 2 < ‖(z.1 : EuclideanSpace ℝ (Fin k))‖ := by rw [hz]; norm_num
    rw [ht0 _ hz.le, hend0, hfe z hzO]
  obtain ⟨g, hg⟩ : ∃ g : C(Target k n, y.manifold), ∀ z, g z =
      if ‖(z.1 : EuclideanSpace ℝ (Fin k))‖ ≤ 5 / 8 then g₀ z
      else K₀ (t ‖(z.1 : EuclideanSpace ℝ (Fin k))‖, e z) := by
    refine ⟨⟨_, continuous_if_le hrad continuous_const g₀.continuous.continuousOn ?_ hglue⟩,
      fun _ => rfl⟩
    have hsub : {z : Target k n | 5 / 8 ≤ ‖(z.1 : EuclideanSpace ℝ (Fin k))‖} ⊆
        {z | 1 / 2 < ‖(z.1 : EuclideanSpace ℝ (Fin k))‖} := by
      intro z hz
      exact lt_of_lt_of_le (by norm_num : (1 : ℝ) / 2 < 5 / 8) hz
    exact K₀.continuous.comp_continuousOn ((htc.comp hrad).continuousOn.prodMk (hec.mono hsub))
  have hgy : ∀ x, g (y.map x) = K₀ (t ‖((y.map x).1 : EuclideanSpace ℝ (Fin k))‖, x) := by
    intro x
    rw [hg]
    split_ifs with hx
    · rw [ht0 _ hx, hend0]
    · rw [hef x (lt_of_lt_of_le (by norm_num : (1 : ℝ) / 2 < 5 / 8) (not_le.1 hx).le)]
  have hend1 : ∀ x, K₀ (1, x) = x := fun x => K₀.apply_one x
  have hgf : ∀ x, 3 / 4 ≤ ‖((y.map x).1 : EuclideanSpace ℝ (Fin k))‖ → g (y.map x) = x := by
    intro x hx
    rw [hgy, ht1 _ hx, hend1]
  have hfg : ∀ z : Target k n, 3 / 4 ≤ ‖(z.1 : EuclideanSpace ℝ (Fin k))‖ → y.map (g z) = z := by
    intro z hz
    have h₁ : y.map (e z) = z := hfe z (lt_of_lt_of_le (by norm_num : (1 : ℝ) / 2 < 3 / 4) hz)
    have h₂ := hgf (e z) (h₁.symm ▸ hz)
    rw [h₁] at h₂
    rw [h₂, h₁]
  obtain ⟨K, hrel⟩ := exists_retime_homotopy g g₀ y.map K₀
    ⟨fun x => t ‖((y.map x).1 : EuclideanSpace ℝ (Fin k))‖,
      htc.comp (hrad.comp y.map.continuous)⟩ hgy
  refine ⟨g, hfg, hgf, ⟨K, fun s x hx => hrel s x (ht1 _ hx)⟩, ?_⟩
  have h₁ : ((y.map.comp g).comp (y.map.comp g₀)).Homotopic (y.map.comp g) :=
    (ContinuousMap.Homotopic.refl (y.map.comp g)).comp hR
  have h₂ : ((y.map.comp g).comp (y.map.comp g₀)).Homotopic (y.map.comp g₀) :=
    (ContinuousMap.Homotopic.refl y.map).comp
      ((show (g.comp y.map).Homotopic (ContinuousMap.id _) from ⟨K⟩).comp
        (ContinuousMap.Homotopic.refl g₀))
  exact (h₁.symm.trans h₂).trans hR

end Novikov.WallSurgery.Tori
