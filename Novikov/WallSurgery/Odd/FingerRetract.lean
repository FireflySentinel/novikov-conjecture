module

public import Novikov.WallSurgery.Odd.FingerFrame
public import Novikov.WallSurgery.Odd.FingerTransport

@[expose] public section

noncomputable section

open Set Function Metric Topology Module
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open Novikov.SmoothCobordism (HandleSphere)
open Novikov.WallSurgery.Normal
open Novikov.WallSurgery.Even (UniversalCover Cover sphereClass)
open scoped RealInnerProductSpace

namespace Novikov.WallSurgery.Odd

universe u v w'

theorem continuous_piecewise_glue {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z]
    {O K : Set X} [∀ x, Decidable (x ∈ O)] (hO : IsOpen O) (hK : IsClosed K) (hKO : K ⊆ O)
    {F G : X → Z} (hF : ContinuousOn F O) (hG : Continuous G) (h : ∀ x ∈ O, x ∉ K → F x = G x) :
    Continuous (O.piecewise F G) := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  by_cases hx : x ∈ O
  · refine (hF.continuousAt (hO.mem_nhds hx)).congr ?_
    filter_upwards [hO.mem_nhds hx] with y hy
    exact (piecewise_eq_of_mem O F G hy).symm
  · refine hG.continuousAt.congr ?_
    filter_upwards [hK.isOpen_compl.mem_nhds fun h => hx (hKO h)] with y hy
    by_cases hyO : y ∈ O
    · rw [piecewise_eq_of_mem O F G hyO, h y hyO hy]
    · rw [piecewise_eq_of_notMem O F G hyO]

theorem sphereImage_sub_of_chart {k : ℕ} (hk : 1 ≤ k) {X : Type w'} [TopologicalSpace X]
    {T : Type} [TopologicalSpace T] (e : C(T, X)) (he : IsEmbedding e)
    (r : C(T, HandleSphere (k + 1))) (s : C(HandleSphere (k + 1), T))
    (hrs : r.comp s = ContinuousMap.id _) (hsr : (s.comp r).Homotopic (ContinuousMap.id _))
    (f₁ f₂ : C(HandleSphere (k + 1), X)) (B B' : Set (HandleSphere (k + 1)))
    (hB : IsClosed B) (hB' : IsOpen B') (hBB : B ⊆ B') (heq : ∀ a ∉ B, f₁ a = f₂ a)
    (v₁ v₂ : HandleSphere (k + 1) → T) (h1 : ∀ a ∈ B', f₁ a = e (v₁ a))
    (h2 : ∀ a ∈ B', f₂ a = e (v₂ a))
    (q₁ q₂ : C(HandleSphere (k + 1), HandleSphere (k + 1))) (hq : ∀ a ∉ B, q₁ a = q₂ a)
    (hq1 : ∀ a ∈ B', q₁ a = r (v₁ a)) (hq2 : ∀ a ∈ B', q₂ a = r (v₂ a)) (δ : ℤ)
    (hδ : (sphereImage q₁ : Homology ℤ (HandleSphere (k + 1)) k) - sphereImage q₂ =
      δ • sphereClass k) :
    (sphereImage f₁ : Homology ℤ X k) - sphereImage f₂ = δ • sphereImage (e.comp s) := by
  set E : T ≃ₜ range e := he.toHomeomorph with hE
  set e' : C(T, range e) := (E : C(T, range e)) with he'
  set es : C(range e, T) := (E.symm : C(range e, T)) with hes
  have hee : es.comp e' = ContinuousMap.id _ := ContinuousMap.ext fun x => E.symm_apply_apply x
  have hee' : e'.comp es = ContinuousMap.id _ := ContinuousMap.ext fun x => E.apply_symm_apply x
  have hr : Bijective (Homology.map ℤ r k) :=
    bijective_homology_homotopyEquiv ⟨r, s, hsr, hrs ▸ ContinuousMap.Homotopic.refl _⟩ k
  have hes' : Bijective (Homology.map ℤ es k) := by
    refine ⟨fun x y h => ?_, fun y => ⟨Homology.map ℤ e' k y, ?_⟩⟩
    · have h' := congrArg (Homology.map ℤ e' k) h
      rwa [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← Homology.map_comp, hee',
        Homology.map_id, LinearMap.id_apply, LinearMap.id_apply] at h'
    · rw [← LinearMap.comp_apply, ← Homology.map_comp, hee, Homology.map_id,
        LinearMap.id_apply]
  have hρ : Bijective (Homology.map ℤ (r.comp es) k) := by
    rw [Homology.map_comp, LinearMap.coe_comp]
    exact hr.comp hes'
  set y : Homology ℤ (range e) k := Homology.map ℤ (e'.comp s) k (δ • sphereClass k) with hy
  set j : C(range e, X) := ⟨Subtype.val, continuous_subtype_val⟩ with hj
  have hρy : Homology.map ℤ (r.comp es) k y = δ • sphereClass k := by
    have h : (r.comp es).comp (e'.comp s) = ContinuousMap.id _ := by
      refine ContinuousMap.ext fun a => ?_
      change r (es (e' (s a))) = a
      rw [show es (e' (s a)) = s a from E.symm_apply_apply _]
      exact DFunLike.congr_fun hrs a
    rw [hy, ← LinearMap.comp_apply, ← Homology.map_comp, h, Homology.map_id, LinearMap.id_apply]
  have hmap : ∀ (f : C(HandleSphere (k + 1), X)) (v : HandleSphere (k + 1) → T)
      (h : ∀ a ∈ B', f a = e (v a)), MapsTo f B' (range e) := fun f v h a ha =>
    ⟨v a, (h a ha).symm⟩
  have hval : ∀ (f : C(HandleSphere (k + 1), X)) (v : HandleSphere (k + 1) → T)
      (h : ∀ a ∈ B', f a = e (v a)) (a : HandleSphere (k + 1)) (ha : a ∈ B'),
      es ⟨f a, hmap f v h ha⟩ = v a := by
    intro f v h a ha
    change E.symm _ = _
    rw [E.symm_apply_eq]
    exact Subtype.ext (h a ha)
  have hmain := sphereImage_sub_sphereImage hk f₁ f₂ (range e) B B' hB hB' hBB heq
    (hmap f₁ v₁ h1) (hmap f₂ v₂ h2) (r.comp es) q₁ q₂ hq
    (fun a ha => (hq1 a ha).trans (congrArg r (hval f₁ v₁ h1 a ha).symm))
    (fun a ha => (hq2 a ha).trans (congrArg r (hval f₂ v₂ h2 a ha).symm)) hρ y
    (hρy.trans hδ.symm) j fun _ => rfl
  have hjs : j.comp (e'.comp s) = e.comp s := ContinuousMap.ext fun _ => rfl
  rw [hmain, hy, ← LinearMap.comp_apply, ← Homology.map_comp, hjs, map_smul]
  rfl

section Chart

variable {k : ℕ}

local notation "F₁" => EuclideanSpace ℝ (Fin (k + 1))

local notation "F₂" => EuclideanSpace ℝ (Fin k)

local notation "S" => HandleSphere (k + 1)

local notation "V" => FingerSpace k

def cut (y : ℝ) : ℝ := Real.smoothTransition (2 - y)

theorem continuous_cut : Continuous cut :=
  Real.smoothTransition.continuous.comp (continuous_const.sub continuous_id)

theorem cut_one {y : ℝ} (h : y ≤ 1) : cut y = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem cut_zero {y : ℝ} (h : 2 ≤ y) : cut y = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem cut_nonneg (y : ℝ) : 0 ≤ cut y := Real.smoothTransition.nonneg _

theorem cut_le_one (y : ℝ) : cut y ≤ 1 := Real.smoothTransition.le_one _

def unitVector (x : F₁) (hx : x ≠ 0) : S :=
  ⟨‖x‖⁻¹ • x, by rw [mem_sphere_zero_iff_norm, norm_inv_norm_smul hx]⟩

theorem continuous_unitVector {T : Type*} [TopologicalSpace T] {g : T → F₁} (hg : Continuous g)
    (h : ∀ t, g t ≠ 0) : Continuous fun t => unitVector (g t) (h t) :=
  ((hg.norm.inv₀ fun t => norm_ne_zero_iff.2 (h t)).smul hg).subtype_mk _

theorem unitVector_smul (u : S) {c : ℝ} (hc : 0 < c) (h : c • (u : F₁) ≠ 0) :
    unitVector (c • (u : F₁)) h = u := by
  refine Subtype.ext ?_
  change ‖c • (u : F₁)‖⁻¹ • c • (u : F₁) = u
  rw [norm_smul, Real.norm_of_nonneg hc.le, mem_sphere_zero_iff_norm.1 u.2, mul_one,
    inv_smul_smul₀ hc.ne']

theorem unitVector_congr {x y : F₁} (h : x = y) (hx : x ≠ 0) :
    unitVector x hx = unitVector y (h ▸ hx) := by subst h; rfl

theorem norm_initCoords_le (x : F₁) : ‖initCoords k x‖ ≤ ‖x‖ := by
  have h := coordinateInclusion_initCoords_add x
  have h2 : ‖initCoords k x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_castSucc]
    exact le_add_of_nonneg_right (sq_nonneg _)
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h2

theorem lastCoord_le_norm (x : F₁) : |lastCoord k x| ≤ ‖x‖ := by
  have h := PiLp.norm_apply_le x (Fin.last k)
  exact h

def flatRegion (k : ℕ) : Set (FingerSpace k) :=
  {v | v.2.1 < fingerHeight v.1 ∧ ¬(v.1 = 0 ∧ v.2.1 = 3)}

def flatVector (τ : ℝ) (v : V) : F₁ :=
  coordinateInclusion k (k + 1) ((1 - τ * (1 - cut ‖v.1‖)) • v.1) +
    ((τ * (1 - cut ‖v.1‖)) + (1 - τ * (1 - cut ‖v.1‖)) * (v.2.1 - fingerHeight v.1 + 1)) • pole k

theorem initCoords_flatVector (τ : ℝ) (v : V) :
    initCoords k (flatVector τ v) = (1 - τ * (1 - cut ‖v.1‖)) • v.1 := by
  rw [flatVector, map_add, map_smul _ _ (pole k), initCoords_coordinateInclusion, initCoords_pole,
    smul_zero, add_zero]

theorem lastCoord_flatVector (τ : ℝ) (v : V) :
    lastCoord k (flatVector τ v) =
      τ * (1 - cut ‖v.1‖) + (1 - τ * (1 - cut ‖v.1‖)) * (v.2.1 - fingerHeight v.1 + 1) := by
  rw [flatVector, map_add, map_smul _ _ (pole k), lastCoord_coordinateInclusion_zero,
    lastCoord_pole_one, zero_add, smul_eq_mul, mul_one]

theorem flatVector_ne_zero {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) {v : V} (hv : v ∈ flatRegion k) :
    flatVector τ v ≠ 0 := by
  intro h
  have h1 := congrArg (initCoords k) h
  have h2 := congrArg (lastCoord k) h
  rw [initCoords_flatVector, map_zero] at h1
  rw [lastCoord_flatVector, map_zero] at h2
  have hc0 := cut_nonneg ‖v.1‖
  have hc1 := cut_le_one ‖v.1‖
  have hle : τ * (1 - cut ‖v.1‖) ≤ 1 := by
    have h := mul_le_mul hτ.2 (show 1 - cut ‖v.1‖ ≤ 1 by linarith)
      (sub_nonneg.2 hc1) zero_le_one
    rwa [one_mul] at h
  by_cases h3 : τ * (1 - cut ‖v.1‖) = 1
  · rw [h3, sub_self, zero_mul, add_zero] at h2
    exact one_ne_zero h2
  have hx : v.1 = 0 := (smul_eq_zero.1 h1).resolve_left (sub_ne_zero.2 (Ne.symm h3))
  have hc : cut ‖v.1‖ = 1 := by rw [hx, norm_zero]; exact cut_one zero_le_one
  have h4 : fingerHeight v.1 = 4 := by
    rw [hx]; exact fingerHeight_eq_four (by rw [norm_zero]; norm_num)
  rw [hc, sub_self, mul_zero, sub_zero, one_mul, zero_add, h4] at h2
  exact hv.2 ⟨hx, by linarith⟩

theorem continuous_flatVector : Continuous fun p : ℝ × V => flatVector p.1 p.2 := by
  have hc : Continuous fun p : ℝ × V => cut ‖p.2.1‖ :=
    continuous_cut.comp (continuous_fst.comp continuous_snd).norm
  have hh : Continuous fun p : ℝ × V => fingerHeight p.2.1 :=
    contDiff_fingerHeight.continuous.comp (continuous_fst.comp continuous_snd)
  have ha : Continuous fun p : ℝ × V => p.1 * (1 - cut ‖p.2.1‖) :=
    continuous_fst.mul (continuous_const.sub hc)
  have ht : Continuous fun p : ℝ × V => p.2.2.1 :=
    continuous_fst.comp (continuous_snd.comp continuous_snd)
  exact ((coordinateInclusion k (k + 1)).continuous.comp
    ((continuous_const.sub ha).smul (continuous_fst.comp continuous_snd))).add
    ((ha.add ((continuous_const.sub ha).mul ((ht.sub hh).add continuous_const))).smul
      continuous_const)

def flatRetract : C(flatRegion k, S) :=
  ⟨fun v => unitVector (flatVector 1 v.1) (flatVector_ne_zero (right_mem_Icc.2 zero_le_one) v.2),
    continuous_unitVector (continuous_flatVector.comp
      (continuous_const.prodMk continuous_subtype_val)) _⟩

theorem flatSection_mem (u : S) :
    ((4 : ℝ)⁻¹ • initCoords k u.1, 3 + (4 : ℝ)⁻¹ * lastCoord k u.1, (0 : F₂)) ∈
      flatRegion k := by
  have hu : ‖(u : F₁)‖ = 1 := mem_sphere_zero_iff_norm.1 u.2
  have h1 : ‖(4 : ℝ)⁻¹ • initCoords k u.1‖ ≤ 1 / 4 := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    have := (norm_initCoords_le u.1).trans hu.le
    linarith
  have h2 := abs_le.1 ((lastCoord_le_norm u.1).trans hu.le)
  have h4 : fingerHeight ((4 : ℝ)⁻¹ • initCoords k u.1) = 4 :=
    fingerHeight_eq_four (by nlinarith [norm_nonneg ((4 : ℝ)⁻¹ • initCoords k u.1)])
  refine ⟨?_, fun ⟨hx, ht⟩ => ?_⟩
  · change 3 + (4 : ℝ)⁻¹ * lastCoord k u.1 < fingerHeight ((4 : ℝ)⁻¹ • initCoords k u.1)
    rw [h4]
    linarith [h2.2]
  · have hx' : initCoords k u.1 = 0 := (smul_eq_zero.1 hx).resolve_left (by norm_num)
    have ht' : lastCoord k u.1 = 0 := by
      change 3 + (4 : ℝ)⁻¹ * lastCoord k u.1 = 3 at ht
      linarith
    have h := coordinateInclusion_initCoords_add (k := k) u.1
    rw [hx', ht', map_zero, zero_smul, add_zero] at h
    rw [← h, norm_zero] at hu
    exact zero_ne_one hu

def flatSection : C(S, flatRegion k) :=
  ⟨fun u => ⟨((4 : ℝ)⁻¹ • initCoords k u.1, 3 + (4 : ℝ)⁻¹ * lastCoord k u.1, (0 : F₂)),
    flatSection_mem u⟩, by
    refine Continuous.subtype_mk ?_ _
    have h1 : Continuous fun u : S => (4 : ℝ)⁻¹ • initCoords k u.1 :=
      ((initCoords k).continuous.comp continuous_subtype_val).const_smul ((4 : ℝ)⁻¹)
    have h2 : Continuous fun u : S => 3 + (4 : ℝ)⁻¹ * lastCoord k u.1 :=
      continuous_const.add (continuous_const.mul
        ((lastCoord k).continuous.comp continuous_subtype_val))
    have h3 : Continuous fun _ : S => (0 : F₂) := continuous_const
    exact h1.prodMk (h2.prodMk h3)⟩

theorem flatRetract_comp_section :
    (flatRetract (k := k)).comp flatSection = ContinuousMap.id _ := by
  refine ContinuousMap.ext fun u => ?_
  have hu : ‖(u : F₁)‖ = 1 := mem_sphere_zero_iff_norm.1 u.2
  have h1 : ‖(4 : ℝ)⁻¹ • initCoords k u.1‖ ≤ 1 / 4 := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    have := (norm_initCoords_le u.1).trans hu.le
    linarith
  have hc : cut ‖(4 : ℝ)⁻¹ • initCoords k u.1‖ = 1 := cut_one (h1.trans (by norm_num))
  have h4 : fingerHeight ((4 : ℝ)⁻¹ • initCoords k u.1) = 4 :=
    fingerHeight_eq_four (by nlinarith [norm_nonneg ((4 : ℝ)⁻¹ • initCoords k u.1)])
  have hv : flatVector 1 (flatSection u).1 = (4 : ℝ)⁻¹ • (u : F₁) := by
    change coordinateInclusion k (k + 1)
        ((1 - 1 * (1 - cut ‖(4 : ℝ)⁻¹ • initCoords k u.1‖)) • (4 : ℝ)⁻¹ • initCoords k u.1) +
      ((1 * (1 - cut ‖(4 : ℝ)⁻¹ • initCoords k u.1‖)) +
        (1 - 1 * (1 - cut ‖(4 : ℝ)⁻¹ • initCoords k u.1‖)) *
          (3 + (4 : ℝ)⁻¹ * lastCoord k u.1 -
            fingerHeight ((4 : ℝ)⁻¹ • initCoords k u.1) + 1)) • pole k = (4 : ℝ)⁻¹ • (u : F₁)
    rw [hc, h4, sub_self, mul_zero, sub_zero, one_smul, zero_add, one_mul, map_smul]
    conv_rhs => rw [← coordinateInclusion_initCoords_add (k := k) u.1]
    rw [smul_add, smul_smul]
    congr 2
    ring
  have hne : flatVector 1 (flatSection u).1 ≠ 0 :=
    flatVector_ne_zero (right_mem_Icc.2 zero_le_one) (flatSection u).2
  change unitVector (flatVector 1 (flatSection u).1) hne = u
  rw [unitVector_congr hv]
  exact unitVector_smul u (by norm_num) _

theorem flatSection_comp_retract :
    (flatSection.comp (flatRetract (k := k))).Homotopic (ContinuousMap.id _) := by
  have h0 : ∀ v : flatRegion k, flatVector 0 v.1 ≠ 0 := fun v =>
    flatVector_ne_zero (left_mem_Icc.2 zero_le_one) v.2
  set r0 : C(flatRegion k, S) := ⟨fun v => unitVector (flatVector 0 v.1) (h0 v),
    continuous_unitVector (continuous_flatVector.comp
      (continuous_const.prodMk continuous_subtype_val)) h0⟩ with hr0
  have hA : (flatRetract (k := k)).Homotopic r0 := by
    refine ContinuousMap.Homotopic.symm ⟨{
      toFun := fun p => unitVector (flatVector p.1.1 p.2.1) (flatVector_ne_zero p.1.2 p.2.2)
      continuous_toFun := continuous_unitVector (continuous_flatVector.comp
        ((continuous_subtype_val.comp continuous_fst).prodMk
          (continuous_subtype_val.comp continuous_snd))) _
      map_zero_left := fun v => rfl
      map_one_left := fun v => rfl }⟩
  have hW : ∀ v : V, flatVector 0 v =
      coordinateInclusion k (k + 1) v.1 + (v.2.1 - fingerHeight v.1 + 1) • pole k := by
    intro v
    rw [flatVector, zero_mul, sub_zero, one_smul, zero_add, one_mul]
  set c : unitInterval × flatRegion k → ℝ := fun p =>
    (1 - p.1.1) + p.1.1 * ((4 : ℝ)⁻¹ * ‖flatVector 0 p.2.1‖⁻¹) with hc
  have hcpos : ∀ p, 0 < c p := by
    intro p
    have hn : 0 < (4 : ℝ)⁻¹ * ‖flatVector 0 p.2.1‖⁻¹ :=
      mul_pos (by norm_num) (inv_pos.2 (norm_pos_iff.2 (h0 p.2)))
    rcases eq_or_lt_of_le p.1.2.1 with h | h
    · rw [hc]
      change 0 < (1 - p.1.1) + p.1.1 * _
      rw [← h]
      norm_num
    · exact add_pos_of_nonneg_of_pos (sub_nonneg.2 p.1.2.2) (mul_pos h hn)
  set W : unitInterval × flatRegion k → F₁ := fun p => c p • flatVector 0 p.2.1 with hWd
  have hWc : Continuous W := by
    have h1 : Continuous fun p : unitInterval × flatRegion k => flatVector 0 p.2.1 :=
      continuous_flatVector.comp (continuous_const.prodMk
        (continuous_subtype_val.comp continuous_snd))
    have h2 : Continuous c :=
      (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).add
        ((continuous_subtype_val.comp continuous_fst).mul
          (continuous_const.mul (h1.norm.inv₀ fun p => norm_ne_zero_iff.2 (h0 p.2))))
    exact h2.smul h1
  set Φ : unitInterval × flatRegion k → V := fun p =>
    (initCoords k (W p), lastCoord k (W p) + fingerHeight (initCoords k (W p)) - 1,
      (1 - p.1.1) • p.2.1.2.2) with hΦ
  have hΦm : ∀ p, Φ p ∈ flatRegion k := by
    intro p
    have hlast : lastCoord k (W p) < 1 := by
      have h1 : lastCoord k (flatVector 0 p.2.1) < 1 := by
        rw [hW, map_add, map_smul _ _ (pole k), lastCoord_coordinateInclusion_zero,
          lastCoord_pole_one, zero_add, smul_eq_mul, mul_one]
        linarith [p.2.2.1]
      have h2 : (4 : ℝ)⁻¹ * ‖flatVector 0 p.2.1‖⁻¹ * lastCoord k (flatVector 0 p.2.1) ≤
          4⁻¹ := by
        have hn : 0 < ‖flatVector 0 p.2.1‖ := norm_pos_iff.2 (h0 p.2)
        have h3 := (le_abs_self _).trans (lastCoord_le_norm (flatVector 0 p.2.1))
        rw [mul_assoc]
        refine mul_le_of_le_one_right (by norm_num) ?_
        rw [inv_mul_le_iff₀ hn, mul_one]
        exact h3
      have h4 : lastCoord k (W p) = (1 - p.1.1) * lastCoord k (flatVector 0 p.2.1) +
          p.1.1 * ((4 : ℝ)⁻¹ * ‖flatVector 0 p.2.1‖⁻¹ * lastCoord k (flatVector 0 p.2.1)) := by
        rw [hWd]
        change lastCoord k (c p • flatVector 0 p.2.1) = _
        rw [map_smul, smul_eq_mul, hc]
        ring
      rw [h4]
      rcases eq_or_lt_of_le p.1.2.1 with h | h
      · rw [← h, sub_zero, one_mul, zero_mul, add_zero]
        exact h1
      · have h5 := mul_le_mul_of_nonneg_left h1.le (sub_nonneg.2 p.1.2.2)
        have h6 := mul_lt_mul_of_pos_left (h2.trans_lt (by norm_num : (4 : ℝ)⁻¹ < 1)) h
        linarith
    refine ⟨?_, fun ⟨hx, ht⟩ => ?_⟩
    · change lastCoord k (W p) + fingerHeight (initCoords k (W p)) - 1 <
        fingerHeight (initCoords k (W p))
      linarith
    · change initCoords k (W p) = 0 at hx
      change lastCoord k (W p) + fingerHeight (initCoords k (W p)) - 1 = 3 at ht
      rw [hx, fingerHeight_eq_four (by rw [norm_zero]; norm_num)] at ht
      have hl : lastCoord k (W p) = 0 := by linarith
      have h := coordinateInclusion_initCoords_add (k := k) (W p)
      rw [hx, hl, map_zero, zero_smul, add_zero] at h
      exact (smul_ne_zero (hcpos p).ne' (h0 p.2)) h.symm
  have hΦc : Continuous Φ := by
    have h1 : Continuous fun p => initCoords k (W p) := (initCoords k).continuous.comp hWc
    exact h1.prodMk ((((lastCoord k).continuous.comp hWc).add
      (contDiff_fingerHeight.continuous.comp h1)).sub continuous_const |>.prodMk
        ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
          (continuous_snd.comp (continuous_snd.comp
            (continuous_subtype_val.comp continuous_snd)))))
  have hB : (ContinuousMap.id (flatRegion k)).Homotopic (flatSection.comp r0) := by
    refine ⟨{
      toFun := fun p => ⟨Φ p, hΦm p⟩
      continuous_toFun := hΦc.subtype_mk _
      map_zero_left := fun v => ?_
      map_one_left := fun v => ?_ }⟩
    · have hWv : W (0, v) = flatVector 0 v.1 := by
        rw [hWd]
        change ((1 - (0 : ℝ)) + 0 * _) • flatVector 0 v.1 = _
        rw [sub_zero, zero_mul, add_zero, one_smul]
      have h1 : initCoords k (W (0, v)) = v.1.1 := by
        rw [hWv, initCoords_flatVector, zero_mul, sub_zero, one_smul]
      have h2 : lastCoord k (W (0, v)) = v.1.2.1 - fingerHeight v.1.1 + 1 := by
        rw [hWv, lastCoord_flatVector, zero_mul, sub_zero, one_mul, zero_add]
      refine Subtype.ext (Prod.ext h1 (Prod.ext ?_ ?_))
      · change lastCoord k (W (0, v)) + fingerHeight (initCoords k (W (0, v))) - 1 = v.1.2.1
        rw [h1, h2]
        ring
      · change (1 - (0 : ℝ)) • v.1.2.2 = v.1.2.2
        rw [sub_zero, one_smul]
    · have hWv : W (1, v) = (4 : ℝ)⁻¹ • (r0 v : F₁) := by
        rw [hWd]
        change ((1 - (1 : ℝ)) + 1 * ((4 : ℝ)⁻¹ * ‖flatVector 0 v.1‖⁻¹)) • flatVector 0 v.1 = _
        rw [sub_self, zero_add, one_mul, mul_smul]
        rfl
      have hu : ‖(r0 v : F₁)‖ = 1 := mem_sphere_zero_iff_norm.1 (r0 v).2
      have h1 : initCoords k (W (1, v)) = (4 : ℝ)⁻¹ • initCoords k (r0 v : F₁) := by
        rw [hWv, map_smul]
      have h4 : fingerHeight ((4 : ℝ)⁻¹ • initCoords k (r0 v : F₁)) = 4 := by
        have h : ‖(4 : ℝ)⁻¹ • initCoords k (r0 v : F₁)‖ ≤ 1 / 4 := by
          rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
          have := (norm_initCoords_le (r0 v : F₁)).trans hu.le
          linarith
        exact fingerHeight_eq_four
          (by nlinarith [norm_nonneg ((4 : ℝ)⁻¹ • initCoords k (r0 v : F₁))])
      refine Subtype.ext (Prod.ext h1 (Prod.ext ?_ ?_))
      · change lastCoord k (W (1, v)) + fingerHeight (initCoords k (W (1, v))) - 1 =
          3 + (4 : ℝ)⁻¹ * lastCoord k (r0 v : F₁)
        rw [h1, h4, hWv, map_smul, smul_eq_mul]
        ring
      · change (1 - (1 : ℝ)) • v.1.2.2 = 0
        rw [sub_self, zero_smul]
  exact ((ContinuousMap.Homotopic.refl flatSection).comp hA).trans hB.symm

end Chart

end Novikov.WallSurgery.Odd
