module

public import Novikov.CollarSign
public import Novikov.HomotopySphere.EvenSurgery.Orthogonality
public import Novikov.HomotopySphere.OddSurgery.Contractibility
public import Novikov.HomotopySphere.OddSurgery.Lemma56

@[expose] public section

noncomputable section

open Set Function Metric Topology unitInterval AddSubgroup
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open Novikov.LefschetzDuality
open scoped Manifold ContDiff

namespace Novikov.HomotopySphere.OddSurgery

open SmoothCobordism (closedModel CompactManifold SurgeryTube Surgery HandleSphere
  BoundaryParametrization)

universe u

lemma cycleClass_zsmul (B : Complex ℤ) (m : ℕ) (n : ℤ) (x y : B.M m) (hx : x ∈ B.cycles m)
    (hy : y ∈ B.cycles m) (h : y = n • x) :
    B.cycleClass y hy = n • B.cycleClass x hx := by
  have e : (⟨y, hy⟩ : B.cycles m) = n • ⟨x, hx⟩ :=
    Subtype.ext (h.trans (Submodule.coe_smul_of_tower n (⟨x, hx⟩ : B.cycles m)).symm)
  exact (congrArg (B.quotientMap m) e).trans (map_zsmul (B.quotientMap m) n ⟨x, hx⟩)

def intDual {A : Type*} [AddCommGroup A] [Module ℤ A] (f : A →+ ℤ) : Module.Dual ℤ A where
  toFun := f
  map_add' := map_add f
  map_smul' n a :=
    (congrArg f (int_smul_eq_zsmul ‹Module ℤ A› n a)).trans (map_zsmul f n a)

lemma nonempty_charted_of_homeomorph {H M M' : Type*} [TopologicalSpace H] [TopologicalSpace M]
    [TopologicalSpace M'] [Nonempty M] [ChartedSpace H M'] (e : M ≃ₜ M') :
    Nonempty (ChartedSpace H M) := by
  let : ChartedSpace M' M :=
    e.toOpenPartialHomeomorph.singletonChartedSpace rfl
  exact ⟨ChartedSpace.comp H M' M⟩

lemma nonempty_charted_prod (a b n : ℕ) (h : a + b = n) {M M' : Type*} [TopologicalSpace M]
    [TopologicalSpace M'] [Nonempty M] [ChartedSpace (EuclideanSpace ℝ (Fin a)) M]
    [Nonempty M'] [ChartedSpace (EuclideanSpace ℝ (Fin b)) M'] :
    Nonempty (ChartedSpace (Fin n → ℝ) (M × M')) := by
  let e : (Fin n → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b) :=
    ContinuousLinearEquiv.ofFinrankEq (by
      rw [Module.finrank_fin_fun, Module.finrank_prod, finrank_euclideanSpace_fin,
        finrank_euclideanSpace_fin, h])
  let : ChartedSpace (Fin n → ℝ) (ModelProd (EuclideanSpace ℝ (Fin a))
      (EuclideanSpace ℝ (Fin b))) :=
    e.symm.toHomeomorph.toOpenPartialHomeomorph.singletonChartedSpace rfl
  exact ⟨ChartedSpace.comp (Fin n → ℝ)
    (ModelProd (EuclideanSpace ℝ (Fin a)) (EuclideanSpace ℝ (Fin b))) (M × M')⟩

lemma relative_boundary_of_class_eq {X : Type*} [TopologicalSpace X] (A : Set X) (n : ℕ)
    (c d : Chains ℤ X (n + 1))
    (hc : (supportedComplex ℤ A).projection.f (n + 1) c ∈ (Relative.complex ℤ A).cycles (n + 1))
    (hd : (supportedComplex ℤ A).projection.f (n + 1) d ∈ (Relative.complex ℤ A).cycles (n + 1))
    (h : (Relative.complex ℤ A).cycleClass _ hc = (Relative.complex ℤ A).cycleClass _ hd) :
    ∃ w, c - d - Chains.boundary ℤ (n + 1) w ∈ supportedIn ℤ A (n + 1) :=
  EvenSurgery.exists_boundary_of_relative_cycleClass_eq A n c d hc hd h

lemma supportedIn_boundary_of_relative_cycle {X : Type*} [TopologicalSpace X] (A : Set X) (n : ℕ)
    (c : Chains ℤ X (n + 1))
    (hc : (supportedComplex ℤ A).projection.f (n + 1) c ∈ (Relative.complex ℤ A).cycles (n + 1)) :
    Chains.boundary ℤ n c ∈ supportedIn ℤ A n :=
  (supportedComplex ℤ A).projection_mem_cycles.1 hc

lemma relative_cycle_of_boundary_mem {X : Type*} [TopologicalSpace X] (A : Set X) (n : ℕ)
    (c : Chains ℤ X (n + 1)) (hc : Chains.boundary ℤ n c ∈ supportedIn ℤ A n) :
    (supportedComplex ℤ A).projection.f (n + 1) c ∈ (Relative.complex ℤ A).cycles (n + 1) :=
  (supportedComplex ℤ A).projection_mem_cycles.2 hc

lemma push_mem_supportedIn {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y))
    {A : Set X} {B : Set Y} (h : MapsTo f A B) {n : ℕ} {c : Chains ℤ X n}
    (hc : c ∈ supportedIn ℤ A n) : push ℤ f n c ∈ supportedIn ℤ B n :=
  push_supportedIn ℤ f h n hc

lemma capAt_mem_supportedIn {X : Type*} [TopologicalSpace X] (A : Set X) (p q r : ℕ)
    (h : p + q = r) (φ : Cochain ℤ X q) (c : Chains ℤ X r) (hc : c ∈ supportedIn ℤ A r) :
    capAt ℤ p q r h φ c ∈ supportedIn ℤ A p := by
  rw [← range_push_inclusion] at hc
  obtain ⟨d, rfl⟩ := hc
  rw [EvenSurgery.cap_push]
  exact push_inclusion_mem ℤ A _

section Tube

variable {k : ℕ}

abbrev TubeModel (k : ℕ) := HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1))

abbrev ClosedTube (k : ℕ) :=
  HandleSphere (k + 1) × closedBall (0 : EuclideanSpace ℝ (Fin (k + 1))) (1 / 2)

def tubeRim (k : ℕ) : Set (ClosedTube k) := {p | ‖p.2.1‖ = 1 / 2}

def tubeInclusion (k : ℕ) : C(ClosedTube k, TubeModel k) :=
  ⟨fun p => (p.1, p.2.1), continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)⟩

def tubeScale (v : EuclideanSpace ℝ (Fin (k + 1))) : ℝ := (max 1 (2 * ‖v‖))⁻¹

lemma continuous_tubeScale : Continuous (tubeScale (k := k)) :=
  (continuous_const.max (continuous_const.mul continuous_norm)).inv₀ fun _ =>
    (lt_of_lt_of_le one_pos (le_max_left _ _)).ne'

lemma norm_tubeScale_smul_le (v : EuclideanSpace ℝ (Fin (k + 1))) :
    tubeScale v • v ∈ closedBall (0 : EuclideanSpace ℝ (Fin (k + 1))) (1 / 2) := by
  have h0 : 0 < max 1 (2 * ‖v‖) := lt_of_lt_of_le one_pos (le_max_left _ _)
  rw [mem_closedBall_zero_iff, tubeScale, norm_smul, norm_inv, Real.norm_of_nonneg h0.le,
    inv_mul_le_iff₀ h0]
  have := le_max_right (1 : ℝ) (2 * ‖v‖)
  linarith

def tubeRetraction (k : ℕ) : C(TubeModel k, ClosedTube k) :=
  ⟨fun p => (p.1, ⟨tubeScale p.2 • p.2, norm_tubeScale_smul_le p.2⟩),
    continuous_fst.prodMk (((continuous_tubeScale.comp continuous_snd).smul
      continuous_snd).subtype_mk _)⟩

lemma tubeScale_of_le {v : EuclideanSpace ℝ (Fin (k + 1))} (h : ‖v‖ ≤ 1 / 2) :
    tubeScale v = 1 := by
  rw [tubeScale, max_eq_left (by linarith), inv_one]

lemma norm_tubeScale_smul_of_ge {v : EuclideanSpace ℝ (Fin (k + 1))} (h : 1 / 2 ≤ ‖v‖) :
    ‖tubeScale v • v‖ = 1 / 2 := by
  have h0 : (0 : ℝ) < 2 * ‖v‖ := by linarith
  rw [tubeScale, max_eq_right (by linarith), norm_smul, norm_inv, Real.norm_of_nonneg h0.le]
  field_simp

lemma tubeRetraction_inclusion (p : ClosedTube k) :
    tubeRetraction k (tubeInclusion k p) = p := by
  refine Prod.ext rfl (Subtype.ext ?_)
  change tubeScale p.2.1 • p.2.1 = p.2.1
  rw [tubeScale_of_le (mem_closedBall_zero_iff.1 p.2.2), one_smul]

def tubeOuter (k : ℕ) (ρ : ℝ) : Set (TubeModel k) := {p | ρ < ‖p.2‖}

lemma norm_radial_homotopy {v : EuclideanSpace ℝ (Fin (k + 1))} (t : I) (h : 1 / 2 ≤ ‖v‖) :
    ‖((1 - (t : ℝ)) + (t : ℝ) * tubeScale v) • v‖ = (1 - (t : ℝ)) * ‖v‖ + (t : ℝ) * (1 / 2) := by
  have h0 : 0 ≤ tubeScale v := inv_nonneg.2 (le_trans zero_le_one (le_max_left _ _))
  have h1 : ‖tubeScale v • v‖ = 1 / 2 := norm_tubeScale_smul_of_ge h
  rw [norm_smul, Real.norm_of_nonneg h0] at h1
  rw [norm_smul, Real.norm_of_nonneg (add_nonneg (sub_nonneg.2 t.2.2) (mul_nonneg t.2.1 h0)),
    add_mul, mul_assoc, h1]

def radialHomotopy (k : ℕ) :
    ContinuousMap.Homotopy (ContinuousMap.id (TubeModel k))
      ((tubeInclusion k).comp (tubeRetraction k)) where
  toFun z := (z.2.1, ((1 - (z.1 : ℝ)) + (z.1 : ℝ) * tubeScale z.2.2) • z.2.2)
  continuous_toFun := by
    have h1 : Continuous fun z : I × TubeModel k => tubeScale z.2.2 :=
      continuous_tubeScale.comp (continuous_snd.comp continuous_snd)
    fun_prop
  map_zero_left p := by
    refine Prod.ext rfl ?_
    change ((1 - ((0 : I) : ℝ)) + ((0 : I) : ℝ) * tubeScale p.2) • p.2 = p.2
    rw [Set.Icc.coe_zero, sub_zero, zero_mul, add_zero, one_smul]
  map_one_left p := by
    refine Prod.ext rfl ?_
    change ((1 - ((1 : I) : ℝ)) + ((1 : I) : ℝ) * tubeScale p.2) • p.2 = tubeScale p.2 • p.2
    rw [Set.Icc.coe_one, sub_self, one_mul, zero_add]

lemma radialHomotopy_outer {ρ : ℝ} (hρ : ρ < 1 / 2) (t : I) (p : TubeModel k)
    (h : p ∈ tubeOuter k ρ) : radialHomotopy k (t, p) ∈ tubeOuter k ρ := by
  change ρ < ‖((1 - (t : ℝ)) + (t : ℝ) * tubeScale p.2) • p.2‖
  rcases le_total ‖p.2‖ (1 / 2) with h1 | h1
  · rw [tubeScale_of_le h1, mul_one, sub_add_cancel, one_smul]
    exact h
  · rw [norm_radial_homotopy t h1]
    have h2 := t.2.1
    have h3 := t.2.2
    have h4 : (1 - (t : ℝ)) * (1 / 2) ≤ (1 - (t : ℝ)) * ‖p.2‖ :=
      mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 h3)
    linarith

lemma isCollaredManifold_tubeRim : IsCollaredManifold (2 * k) (tubeRim k) := by
  have hrim : IsClosed (tubeRim k) :=
    isClosed_eq (continuous_norm.comp (continuous_subtype_val.comp continuous_snd))
      continuous_const
  have : CompactSpace (tubeRim k) := isCompact_iff_compactSpace.1 hrim.isCompact
  have hmem (a : tubeRim k) (t : I) :
      (1 - (t : ℝ) / 2) • a.1.2.1 ∈ closedBall (0 : EuclideanSpace ℝ (Fin (k + 1))) (1 / 2) := by
    have h2 := t.2.1
    have h3 := t.2.2
    have h : ‖a.1.2.1‖ = 1 / 2 := a.2
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by linarith), h]
    linarith
  have hnorm (a : tubeRim k) (t : I) :
      ‖(1 - (t : ℝ) / 2) • a.1.2.1‖ = (1 - (t : ℝ) / 2) * (1 / 2) := by
    have h3 := t.2.2
    have h : ‖a.1.2.1‖ = 1 / 2 := a.2
    rw [norm_smul, Real.norm_of_nonneg (by linarith), h]
  let c : tubeRim k × I → ClosedTube k := fun z => (z.1.1.1, ⟨_, hmem z.1 z.2⟩)
  have hc : Continuous c := by
    have h1 : Continuous fun z : tubeRim k × I => z.1.1.1 :=
      continuous_fst.comp (continuous_subtype_val.comp continuous_fst)
    have h2 : Continuous fun z : tubeRim k × I => z.1.1.2.1 :=
      continuous_subtype_val.comp (continuous_snd.comp
        (continuous_subtype_val.comp continuous_fst))
    have h3 : Continuous fun z : tubeRim k × I => 1 - (z.2 : ℝ) / 2 :=
      continuous_const.sub ((continuous_subtype_val.comp continuous_snd).div_const 2)
    exact h1.prodMk (Continuous.subtype_mk (h3.smul h2) _)
  have hinj : Injective c := by
    rintro ⟨a, t⟩ ⟨b, t'⟩ h
    have h1 : a.1.1 = b.1.1 := (congrArg (fun p : ClosedTube k => p.1) h :)
    have h2 : (1 - (t : ℝ) / 2) • a.1.2.1 = (1 - (t' : ℝ) / 2) • b.1.2.1 :=
      (congrArg (fun p : ClosedTube k => p.2.1) h :)
    have h3 := congrArg norm h2
    rw [hnorm, hnorm] at h3
    have ht : t = t' := Subtype.ext (by linarith)
    subst ht
    have hne : (1 - (t : ℝ) / 2) ≠ 0 := by
      have := t.2.2
      intro h0
      linarith
    have h4 : a.1.2.1 = b.1.2.1 := smul_right_injective _ hne h2
    exact Prod.ext (Subtype.ext (Prod.ext h1 (Subtype.ext h4))) rfl
  have himage : c '' {z | (z.2 : ℝ) < 1} = {p : ClosedTube k | 1 / 4 < ‖p.2.1‖} := by
    ext p
    constructor
    · rintro ⟨⟨a, t⟩, ht, rfl⟩
      change 1 / 4 < ‖(1 - (t : ℝ) / 2) • a.1.2.1‖
      rw [hnorm]
      change (t : ℝ) < 1 at ht
      linarith
    · intro hp
      change 1 / 4 < ‖p.2.1‖ at hp
      have hle : ‖p.2.1‖ ≤ 1 / 2 := mem_closedBall_zero_iff.1 p.2.2
      have hpos : (0 : ℝ) < ‖p.2.1‖ := by linarith
      have hmemv : (1 / 2 / ‖p.2.1‖) • p.2.1 ∈
          closedBall (0 : EuclideanSpace ℝ (Fin (k + 1))) (1 / 2) := by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity),
          div_mul_cancel₀ _ hpos.ne']
      let a : tubeRim k := ⟨(p.1, ⟨_, hmemv⟩), by
        change ‖(1 / 2 / ‖p.2.1‖) • p.2.1‖ = 1 / 2
        rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hpos.ne']⟩
      let t : I := ⟨2 - 4 * ‖p.2.1‖, by linarith, by linarith⟩
      refine ⟨(a, t), show 2 - 4 * ‖p.2.1‖ < 1 by linarith, ?_⟩
      refine Prod.ext rfl (Subtype.ext ?_)
      change (1 - (2 - 4 * ‖p.2.1‖) / 2) • (1 / 2 / ‖p.2.1‖) • p.2.1 = p.2.1
      rw [smul_smul, show (1 - (2 - 4 * ‖p.2.1‖) / 2) * (1 / 2 / ‖p.2.1‖) = 1 by
        field_simp
        ring, one_smul]
  have hS : Nonempty (HandleSphere (k + 1)) := ⟨pole k⟩
  refine ⟨⟨c, hc.isClosedEmbedding hinj, fun a => ?_, ?_⟩, ?_, ?_⟩
  · refine Prod.ext rfl (Subtype.ext ?_)
    change (1 - ((0 : I) : ℝ) / 2) • a.1.2.1 = a.1.2.1
    rw [Set.Icc.coe_zero, zero_div, sub_zero, one_smul]
  · rw [himage]
    exact isOpen_lt continuous_const
      (continuous_norm.comp (continuous_subtype_val.comp continuous_snd))
  · let B : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (k + 1))) := ⟨ball 0 (1 / 2), isOpen_ball⟩
    have : Nonempty B := ⟨⟨0, mem_ball_self (by norm_num)⟩⟩
    have hlt (p : ((tubeRim k)ᶜ : Set (ClosedTube k))) : ‖p.1.2.1‖ < 1 / 2 :=
      lt_of_le_of_ne (mem_closedBall_zero_iff.1 p.1.2.2) p.2
    let e : ((tubeRim k)ᶜ : Set (ClosedTube k)) ≃ₜ HandleSphere (k + 1) × B :=
      { toFun := fun p => (p.1.1, ⟨p.1.2.1, mem_ball_zero_iff.2 (hlt p)⟩)
        invFun := fun q => ⟨(q.1, ⟨q.2.1, ball_subset_closedBall q.2.2⟩),
          ne_of_lt (mem_ball_zero_iff.1 q.2.2)⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := (continuous_fst.comp continuous_subtype_val).prodMk
          ((continuous_subtype_val.comp (continuous_snd.comp
            continuous_subtype_val)).subtype_mk _)
        continuous_invFun := (continuous_fst.prodMk ((continuous_subtype_val.comp
          continuous_snd).subtype_mk _)).subtype_mk _ }
    have : Nonempty ((tubeRim k)ᶜ : Set (ClosedTube k)) :=
      ⟨e.symm (pole k, ⟨0, mem_ball_self (by norm_num)⟩)⟩
    have := hS
    let : ChartedSpace (EuclideanSpace ℝ (Fin k)) (HandleSphere (k + 1)) :=
      SmoothCobordism.chartedSpaceHandleSphere (k + 1)
    obtain ⟨hch⟩ := nonempty_charted_prod k (k + 1) (2 * k + 1) (by omega)
      (M := HandleSphere (k + 1)) (M' := B)
    exact nonempty_charted_of_homeomorph e
  · let R : Set (EuclideanSpace ℝ (Fin (k + 1))) := sphere 0 (1 / 2)
    let e : tubeRim k ≃ₜ HandleSphere (k + 1) × HandleSphere (k + 1) :=
      { toFun := fun p => (p.1.1, ⟨(2 : ℝ) • p.1.2.1, by
          have h : ‖p.1.2.1‖ = 1 / 2 := p.2
          rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg zero_le_two, h]
          norm_num⟩)
        invFun := fun q => ⟨(q.1, ⟨(1 / 2 : ℝ) • q.2.1, by
          rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by norm_num),
            mem_sphere_zero_iff_norm.1 q.2.2, mul_one]⟩), by
          change ‖(1 / 2 : ℝ) • q.2.1‖ = 1 / 2
          rw [norm_smul, Real.norm_of_nonneg (by norm_num), mem_sphere_zero_iff_norm.1 q.2.2,
            mul_one]⟩
        left_inv := fun p => Subtype.ext (Prod.ext rfl (Subtype.ext (by
          change (1 / 2 : ℝ) • (2 : ℝ) • p.1.2.1 = p.1.2.1
          rw [smul_smul]
          norm_num)))
        right_inv := fun q => Prod.ext rfl (Subtype.ext (by
          change (2 : ℝ) • (1 / 2 : ℝ) • q.2.1 = q.2.1
          rw [smul_smul]
          norm_num))
        continuous_toFun := by
          refine (continuous_fst.comp continuous_subtype_val).prodMk (Continuous.subtype_mk ?_ _)
          exact (continuous_subtype_val.comp (continuous_snd.comp
            continuous_subtype_val)).const_smul (2 : ℝ)
        continuous_invFun := by
          refine Continuous.subtype_mk (continuous_fst.prodMk (Continuous.subtype_mk ?_ _)) _
          exact (continuous_subtype_val.comp continuous_snd).const_smul (1 / 2 : ℝ) }
    have : Nonempty (tubeRim k) := ⟨e.symm (pole k, pole k)⟩
    have := hS
    let : ChartedSpace (EuclideanSpace ℝ (Fin k)) (HandleSphere (k + 1)) :=
      SmoothCobordism.chartedSpaceHandleSphere (k + 1)
    obtain ⟨hch⟩ := nonempty_charted_prod k k (2 * k) (by omega)
      (M := HandleSphere (k + 1)) (M' := HandleSphere (k + 1))
    exact nonempty_charted_of_homeomorph e

lemma isLocalGenerator_of_tube (p : ClosedTube k) (hp : ‖p.2.1‖ < 1 / 2) (m : ℕ)
    (z : Chains ℤ (ClosedTube k) m)
    (hz : (supportedComplex ℤ ({p}ᶜ : Set (ClosedTube k))).projection.f m z ∈
      (Relative.complex ℤ ({p}ᶜ : Set (ClosedTube k))).cycles m)
    (h : IsLocalGenerator m (tubeInclusion k p) (push ℤ (tubeInclusion k) m z)) :
    IsLocalGenerator m p z := by
  set x := tubeInclusion k p with hx
  set ι := tubeInclusion k with hι
  set r := tubeRetraction k with hr
  have hmι : MapsTo ι ({p}ᶜ : Set (ClosedTube k)) ({x}ᶜ : Set (TubeModel k)) := fun q hq h' => by
    have h2 := congrArg r h'
    rw [hx, tubeRetraction_inclusion, tubeRetraction_inclusion] at h2
    exact hq h2
  have havoid (t : I) (q : TubeModel k) (hq : q ≠ x) : radialHomotopy k (t, q) ≠ x := by
    intro h'
    rcases le_or_gt ‖q.2‖ (1 / 2) with h1 | h1
    · refine hq (Eq.trans ?_ h')
      refine Prod.ext rfl ?_
      change q.2 = ((1 - (t : ℝ)) + (t : ℝ) * tubeScale q.2) • q.2
      rw [tubeScale_of_le h1, mul_one, sub_add_cancel, one_smul]
    · have h2 := congrArg (fun a : TubeModel k => ‖a.2‖) h'
      change ‖((1 - (t : ℝ)) + (t : ℝ) * tubeScale q.2) • q.2‖ = ‖p.2.1‖ at h2
      rw [norm_radial_homotopy t h1.le] at h2
      have h3 := t.2.1
      have h4 := t.2.2
      have h5 : (1 - (t : ℝ)) * (1 / 2) ≤ (1 - (t : ℝ)) * ‖q.2‖ :=
        mul_le_mul_of_nonneg_left h1.le (sub_nonneg.2 h4)
      linarith
  have hmr : MapsTo r ({x}ᶜ : Set (TubeModel k)) ({p}ᶜ : Set (ClosedTube k)) := fun q hq h' => by
    have h2 := havoid 1 q hq
    rw [ContinuousMap.Homotopy.apply_one] at h2
    exact h2 (congrArg ι h')
  have hmid : MapsTo (ContinuousMap.id (TubeModel k)) ({x}ᶜ : Set (TubeModel k)) {x}ᶜ :=
    fun _ h => h
  have hmir : MapsTo (ι.comp r) ({x}ᶜ : Set (TubeModel k)) ({x}ᶜ : Set (TubeModel k)) :=
    hmι.comp hmr
  set ρ := Relative.inducedMap ℤ ({p}ᶜ : Set (ClosedTube k)) ({x}ᶜ : Set (TubeModel k)) ι hmι
    with hρ
  set τr := Relative.inducedMap ℤ ({x}ᶜ : Set (TubeModel k)) ({p}ᶜ : Set (ClosedTube k)) r hmr
    with hτr
  have hσρ (a : Relative.Homology ℤ ({p}ᶜ : Set (ClosedTube k)) m) :
      τr.homologyMap m (ρ.homologyMap m a) = a := by
    obtain ⟨y, hy, rfl⟩ := (Relative.complex ℤ ({p}ᶜ : Set (ClosedTube k))).exists_representative
      m a
    obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    change (Relative.complex ℤ ({p}ᶜ : Set (ClosedTube k))).cycleClass
      ((supportedComplex ℤ ({p}ᶜ : Set (ClosedTube k))).projection.f m
        (push ℤ r m (push ℤ ι m c))) _ =
      (Relative.complex ℤ ({p}ᶜ : Set (ClosedTube k))).cycleClass
        ((supportedComplex ℤ ({p}ᶜ : Set (ClosedTube k))).projection.f m c) hy
    have e : push ℤ r m (push ℤ ι m c) = c :=
      (push_comp ℤ ι r m c).trans (by
        rw [show r.comp ι = ContinuousMap.id _ from ContinuousMap.ext tubeRetraction_inclusion]
        exact push_id ℤ m c)
    congr 1
    exact congrArg _ e
  have hρσ (a : Relative.Homology ℤ ({x}ᶜ : Set (TubeModel k)) m) :
      ρ.homologyMap m (τr.homologyMap m a) = a := by
    have h1 := Novikov.relative_homologyMap_eq_of_homotopy (radialHomotopy k).symm
      ({x}ᶜ : Set (TubeModel k)) ({x}ᶜ : Set (TubeModel k)) hmir hmid
      (fun t q hq => havoid (σ t) q hq) m a
    have e1 : (Relative.inducedMap ℤ _ _ (ι.comp r) hmir).homologyMap m a =
        ρ.homologyMap m (τr.homologyMap m a) := by
      obtain ⟨y, hy, rfl⟩ := (Relative.complex ℤ ({x}ᶜ : Set (TubeModel k))).exists_representative
        m a
      obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ y
      change (Relative.complex ℤ ({x}ᶜ : Set (TubeModel k))).cycleClass
        ((supportedComplex ℤ ({x}ᶜ : Set (TubeModel k))).projection.f m
          (push ℤ (ι.comp r) m c)) _ =
        (Relative.complex ℤ ({x}ᶜ : Set (TubeModel k))).cycleClass
          ((supportedComplex ℤ ({x}ᶜ : Set (TubeModel k))).projection.f m
            (push ℤ ι m (push ℤ r m c))) _
      congr 1
      exact congrArg _ (push_comp ℤ r ι m c).symm
    have e2 : (Relative.inducedMap ℤ _ _ (ContinuousMap.id (TubeModel k)) hmid).homologyMap m a =
        a := by
      obtain ⟨y, hy, rfl⟩ := (Relative.complex ℤ ({x}ᶜ : Set (TubeModel k))).exists_representative
        m a
      obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ y
      change (Relative.complex ℤ ({x}ᶜ : Set (TubeModel k))).cycleClass
        ((supportedComplex ℤ ({x}ᶜ : Set (TubeModel k))).projection.f m
          (push ℤ (ContinuousMap.id (TubeModel k)) m c)) _ =
        (Relative.complex ℤ ({x}ᶜ : Set (TubeModel k))).cycleClass
          ((supportedComplex ℤ ({x}ᶜ : Set (TubeModel k))).projection.f m c) hy
      congr 1
      exact congrArg _ (push_id ℤ m c)
    rw [← e1, h1, e2]
  obtain ⟨hcyc, e, he⟩ := h
  let E : Relative.Homology ℤ ({p}ᶜ : Set (ClosedTube k)) m ≃ₗ[ℤ]
      Relative.Homology ℤ ({x}ᶜ : Set (TubeModel k)) m :=
    { ρ.homologyMap m with
      invFun := τr.homologyMap m
      left_inv := hσρ
      right_inv := hρσ }
  refine ⟨hz, E.trans e, ?_⟩
  exact he

end Tube

section TubeChain

variable {k : ℕ}

def tubeOutside {V : CompactManifold.{u} (manifoldModel (2 * k + 1))}
    (T : SurgeryTube V (k + 1) k) (ρ : ℝ) : Set V :=
  (T.toFun '' (univ ×ˢ closedBall (0 : EuclideanSpace ℝ (Fin (k + 1))) ρ))ᶜ

def tubeMap {V : CompactManifold.{u} (manifoldModel (2 * k + 1))}
    (T : SurgeryTube V (k + 1) k) : C(TubeModel k, V) :=
  ⟨T.toFun, T.isSmoothOpenEmbedding.isOpenEmbedding.continuous⟩

section Outside

variable {V : CompactManifold.{u} (manifoldModel (2 * k + 1))} (T : SurgeryTube V (k + 1) k)

lemma isOpen_tubeOutside (ρ : ℝ) : IsOpen (tubeOutside T ρ) :=
  ((isCompact_univ.prod (isCompact_closedBall _ _)).image
    (tubeMap T).continuous).isClosed.isOpen_compl

lemma preimage_tubeOutside (ρ : ℝ) : tubeMap T ⁻¹' tubeOutside T ρ = tubeOuter k ρ := by
  have hTo := T.isSmoothOpenEmbedding.isOpenEmbedding
  ext q
  change T.toFun q ∉ T.toFun '' _ ↔ ρ < ‖q.2‖
  rw [Function.Injective.mem_set_image (show Injective T.toFun from hTo.injective), mem_prod,
    mem_closedBall_zero_iff, ← not_le]
  exact not_congr (and_iff_right (mem_univ _))

lemma mapsTo_tubeOutside (ρ : ℝ) : MapsTo (tubeMap T) (tubeOuter k ρ) (tubeOutside T ρ) :=
  fun q hq => by
    rw [← preimage_tubeOutside T] at hq
    exact hq

lemma range_union_tubeOutside (ρ : ℝ) : range (tubeMap T) ∪ tubeOutside T ρ = univ := by
  refine eq_univ_of_forall fun v => ?_
  by_cases hv : v ∈ range (tubeMap T)
  · exact Or.inl hv
  · exact Or.inr fun ⟨q, _, hq⟩ => hv ⟨q, hq⟩

lemma subset_tubeOutside_range {S : CompactManifold.{u} (closedModel (2 * k))}
    (β : BoundaryParametrization S V) (ρ : ℝ) : range β.toFun ⊆ tubeOutside T ρ := by
  rintro v ⟨b, rfl⟩ ⟨q, _, hq⟩
  have hne : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have h1 : (manifoldModel (2 * k + 1)).IsInteriorPoint (T.toFun q) :=
    ((T.isSmoothOpenEmbedding.isLocalDiffeomorph q).isInteriorPoint_iff hne).1
      BoundarylessManifold.isInteriorPoint
  have h2 : (manifoldModel (2 * k + 1)).IsBoundaryPoint (β.toFun b) := by
    change β.toFun b ∈ (manifoldModel (2 * k + 1)).boundary V
    rw [← β.range_eq]
    exact mem_range_self b
  rw [hq] at h1
  exact (ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint _).1 h2 h1

end Outside

lemma exists_tubeRetraction_homologous (ρ : ℝ) (hρ : ρ < 1 / 2) (n : ℕ)
    (d : Chains ℤ (TubeModel k) (n + 1))
    (hd : (supportedComplex ℤ (tubeOuter k (1 / 2))).projection.f (n + 1) d ∈
      (Relative.complex ℤ (tubeOuter k (1 / 2))).cycles (n + 1)) :
    ∃ w, push ℤ ((tubeInclusion k).comp (tubeRetraction k)) (n + 1) d - d -
      Chains.boundary ℤ (n + 1) w ∈ supportedIn ℤ (tubeOuter k ρ) (n + 1) := by
  have hmono (ρ : ℝ) (hρ : ρ ≤ 1 / 2) : tubeOuter k (1 / 2) ⊆ tubeOuter k ρ :=
    fun q hq => lt_of_le_of_lt hρ hq
  have hid : MapsTo (ContinuousMap.id (TubeModel k)) (tubeOuter k (1 / 2))
      (tubeOuter k ρ) := hmono ρ hρ.le
  have hir : MapsTo ((tubeInclusion k).comp (tubeRetraction k)) (tubeOuter k (1 / 2)) (tubeOuter k ρ) :=
    fun q hq => by
      have h1 := radialHomotopy_outer hρ 1 q (hmono ρ hρ.le hq)
      rwa [ContinuousMap.Homotopy.apply_one] at h1
  have h1 := Novikov.relative_homologyMap_eq_of_homotopy (radialHomotopy k).symm
    (tubeOuter k (1 / 2)) (tubeOuter k ρ) hir hid
    (fun t q hq => radialHomotopy_outer hρ (σ t) q (hmono ρ hρ.le hq)) (n + 1)
    ((Relative.complex ℤ (tubeOuter k (1 / 2))).cycleClass _ hd)
  have hd' : (supportedComplex ℤ (tubeOuter k ρ)).projection.f (n + 1) d ∈
      (Relative.complex ℤ (tubeOuter k ρ)).cycles (n + 1) :=
    relative_cycle_of_boundary_mem _ _ d (supportedComplex_mono (hmono ρ hρ.le) _
      (supportedIn_boundary_of_relative_cycle _ _ d hd))
  refine relative_boundary_of_class_eq _ _ _ _
    ((Relative.inducedMap ℤ _ _ ((tubeInclusion k).comp (tubeRetraction k)) hir).maps_cycles hd) hd' (h1.trans ?_)
  change (Relative.complex ℤ (tubeOuter k ρ)).cycleClass
    ((supportedComplex ℤ (tubeOuter k ρ)).projection.f (n + 1)
      (push ℤ (ContinuousMap.id (TubeModel k)) (n + 1) d)) _ = _
  congr 1
  rw [push_id]

theorem exists_tubeFundamentalChain {j : ℕ}
    {V : CompactManifold.{u} (manifoldModel (2 * (j + 1) + 1))}
    (T : SurgeryTube V (j + 1 + 1) (j + 1)) (A : Set V) (hAU : ∀ ρ : ℝ, A ⊆ tubeOutside T ρ)
    (z : Chains ℤ V (2 * (j + 1) + 1))
    (hz : LefschetzDuality.IsFundamentalChain A (2 * (j + 1)) z) :
    ∃ zT : Chains ℤ (ClosedTube (j + 1)) (2 * (j + 1) + 1),
      LefschetzDuality.IsFundamentalChain (tubeRim (j + 1)) (2 * (j + 1)) zT ∧
      ∀ ρ : ℝ, ρ < 1 / 2 → ∃ W',
        push ℤ ((tubeMap T).comp (tubeInclusion (j + 1))) (2 * (j + 1) + 1) zT - z -
          Chains.boundary ℤ (2 * (j + 1) + 1) W' ∈
            supportedIn ℤ (tubeOutside T ρ) (2 * (j + 1) + 1) := by
  have hTo := T.isSmoothOpenEmbedding.isOpenEmbedding
  let f : C(TubeModel (j + 1), V) := tubeMap T
  let inc := tubeInclusion (j + 1)
  let r := tubeRetraction (j + 1)
  let ι : C(ClosedTube (j + 1), V) := f.comp inc
  let U : ℝ → Set V := tubeOutside T
  have hU (ρ : ℝ) : IsOpen (U ρ) := isOpen_tubeOutside T ρ
  have hpre (ρ : ℝ) : f ⁻¹' U ρ = tubeOuter (j + 1) ρ := preimage_tubeOutside T ρ
  have hfU (ρ : ℝ) : MapsTo f (tubeOuter (j + 1) ρ) (U ρ) := mapsTo_tubeOutside T ρ
  have hcover (ρ : ℝ) : range f ∪ U ρ = univ := range_union_tubeOutside T ρ
  have hzU (ρ : ℝ) : (supportedComplex ℤ (U ρ)).projection.f (2 * (j + 1) + 1) z ∈
      (Relative.complex ℤ (U ρ)).cycles (2 * (j + 1) + 1) :=
    relative_cycle_of_boundary_mem _ _ z (supportedComplex_mono (hAU ρ) _ hz.boundary_mem)
  have hlift (ρ : ℝ) : ∃ c : Chains ℤ (TubeModel (j + 1)) (2 * (j + 1) + 1),
      (supportedComplex ℤ (tubeOuter (j + 1) ρ)).projection.f (2 * (j + 1) + 1) c ∈
        (Relative.complex ℤ (tubeOuter (j + 1) ρ)).cycles (2 * (j + 1) + 1) ∧
      ∃ w, push ℤ f (2 * (j + 1) + 1) c - z - Chains.boundary ℤ (2 * (j + 1) + 1) w ∈
        supportedIn ℤ (U ρ) (2 * (j + 1) + 1) := by
    obtain ⟨c, hc, hw⟩ := EvenSurgery.exists_relative_cycle_lift (j := f) hTo (U ρ) (hU ρ)
      (hcover ρ) (2 * (j + 1)) z (hzU ρ)
    rw [hpre] at hc
    exact ⟨c, hc, hw⟩
  obtain ⟨c, hc, w, hw⟩ := hlift (1 / 2)
  let zT := push ℤ r (2 * (j + 1) + 1) c
  have hrA : MapsTo r (tubeOuter (j + 1) (1 / 2)) (tubeRim (j + 1)) := fun q hq =>
    norm_tubeScale_smul_of_ge (le_of_lt hq)
  have hmono (ρ : ℝ) (hρ : ρ ≤ 1 / 2) : tubeOuter (j + 1) (1 / 2) ⊆ tubeOuter (j + 1) ρ :=
    fun q hq => lt_of_le_of_lt hρ hq
  have hUmono (ρ : ℝ) (hρ : ρ ≤ 1 / 2) : U (1 / 2) ⊆ U ρ :=
    compl_subset_compl.2 (image_mono (prod_mono_right (closedBall_subset_closedBall hρ)))
  have hzT_sharp (ρ : ℝ) (hρ : ρ < 1 / 2) :
      ∃ W', push ℤ ι (2 * (j + 1) + 1) zT - z - Chains.boundary ℤ (2 * (j + 1) + 1) W' ∈
        supportedIn ℤ (U ρ) (2 * (j + 1) + 1) := by
    obtain ⟨w', hw'⟩ := exists_tubeRetraction_homologous ρ hρ (2 * (j + 1)) c hc
    refine ⟨w + push ℤ f (2 * (j + 1) + 1 + 1) w', ?_⟩
    have e : push ℤ ι (2 * (j + 1) + 1) zT =
        push ℤ f (2 * (j + 1) + 1) (push ℤ (inc.comp r) (2 * (j + 1) + 1) c) := by
      exact (push_comp ℤ r (f.comp inc) _ c).trans (push_comp ℤ (inc.comp r) f _ c).symm
    have h1 := push_mem_supportedIn f (hfU ρ) hw'
    have h2 := supportedComplex_mono (hUmono ρ hρ.le) _ hw
    rw [map_sub, map_sub, push_boundary] at h1
    have h3 := add_mem h1 h2
    rw [e]
    refine Eq.mp ?_ h3
    congr 1
    rw [map_add]
    abel
  have hzT : LefschetzDuality.IsFundamentalChain (tubeRim (j + 1)) (2 * (j + 1)) zT := by
    have hbd : Chains.boundary ℤ (2 * (j + 1)) zT ∈
        supportedIn ℤ (tubeRim (j + 1)) (2 * (j + 1)) := by
      change Chains.boundary ℤ _ (push ℤ r _ c) ∈ _
      rw [← push_boundary]
      exact push_mem_supportedIn r hrA (supportedIn_boundary_of_relative_cycle _ _ c hc)
    refine ⟨hbd, fun p hp => ?_⟩
    have hp' : ‖p.2.1‖ < 1 / 2 := lt_of_le_of_ne (mem_closedBall_zero_iff.1 p.2.2) hp
    obtain ⟨W', hW'⟩ := hzT_sharp ‖p.2.1‖ hp'
    have hιA : ι p ∉ A := fun hA' => by
      have h1 := hAU ‖p.2.1‖ hA'
      exact h1 ⟨inc p, ⟨mem_univ _, mem_closedBall_zero_iff.2 le_rfl⟩, rfl⟩
    have hout : U ‖p.2.1‖ ⊆ {ι p}ᶜ := fun v hv h' =>
      hv ⟨inc p, ⟨mem_univ _, mem_closedBall_zero_iff.2 le_rfl⟩, h'.symm⟩
    have h1 : IsLocalGenerator (2 * (j + 1) + 1) (ι p) (push ℤ ι (2 * (j + 1) + 1) zT) := by
      refine EvenSurgery.isLocalGenerator_of_sub_mem (hz.isLocalGenerator (ι p) hιA)
        (Submodule.mem_sup.2 ⟨_, ⟨W', rfl⟩, _, supportedComplex_mono hout _ hW', ?_⟩)
      abel
    have hinc : (supportedComplex ℤ ({inc p}ᶜ : Set (TubeModel (j + 1)))).projection.f
        (2 * (j + 1) + 1) (push ℤ inc (2 * (j + 1) + 1) zT) ∈
        (Relative.complex ℤ ({inc p}ᶜ : Set (TubeModel (j + 1)))).cycles (2 * (j + 1) + 1) := by
      refine relative_cycle_of_boundary_mem _ _ _ ?_
      rw [← push_boundary]
      refine push_mem_supportedIn inc (show MapsTo inc (tubeRim (j + 1))
        ({inc p}ᶜ : Set (TubeModel (j + 1))) from fun q hq h' => ?_) hbd
      refine hp ?_
      have h2 := congrArg r h'
      change tubeRetraction (j + 1) (tubeInclusion (j + 1) q) =
        tubeRetraction (j + 1) (tubeInclusion (j + 1) p) at h2
      rw [tubeRetraction_inclusion, tubeRetraction_inclusion] at h2
      exact h2 ▸ hq
    have h2 : IsLocalGenerator (2 * (j + 1) + 1) (inc p) (push ℤ inc (2 * (j + 1) + 1) zT) := by
      refine (localGenerator_push (j := f) hTo hinc).2 ?_
      rw [show push ℤ f (2 * (j + 1) + 1) (push ℤ inc (2 * (j + 1) + 1) zT) =
        push ℤ ι (2 * (j + 1) + 1) zT from push_comp ℤ inc f _ _]
      exact h1
    have hp0 : (supportedComplex ℤ ({p}ᶜ : Set (ClosedTube (j + 1)))).projection.f
        (2 * (j + 1) + 1) zT ∈
        (Relative.complex ℤ ({p}ᶜ : Set (ClosedTube (j + 1)))).cycles (2 * (j + 1) + 1) :=
      relative_cycle_of_boundary_mem _ _ _ (supportedComplex_mono
        (show tubeRim (j + 1) ⊆ ({p}ᶜ : Set (ClosedTube (j + 1))) from
          fun q hq h' => hp (mem_singleton_iff.1 h' ▸ hq)) _ hbd)
    exact isLocalGenerator_of_tube p hp' _ zT hp0 h2
  exact ⟨zT, hzT, hzT_sharp⟩

end TubeChain

section Primitive

variable {k : ℕ}

theorem beltClasses_eq_bot_of_primitive (hk : 2 ≤ k) (M : OrientedHomotopySphere.{u} (2 * k))
    (V : Filling k M.toCompactManifold) (h : IsConnectedBelow k V.total)
    {T : SurgeryTube V.total (k + 1) k} {W : CompactManifold.{u} (manifoldModel (2 * k + 1))}
    (s : Surgery T W) (x : V.homology) (φ : V.homology →+ ℤ) (hx : φ x = 1)
    (hT : coreClasses T = zmultiples x) : beltClasses s = ⊥ := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have := h.1
  have : SimplyConnectedSpace V.total :=
    EvenSurgery.simplyConnectedSpace_of_subsingleton_pi (h.2 1 one_pos (by omega))
  have := pathConnectedSpace_homotopySphere (by omega) M
  have : Nonempty M.toCompactManifold := inferInstanceAs (Nonempty M.space)
  let β := V.boundary
  have hβ : Continuous β.toFun := β.isSmoothEmbedding.isEmbedding.continuous
  let A : Set V.total := range β.toFun
  have hcol := LefschetzDuality.isCollaredManifold_range_boundaryParametrization β
  obtain ⟨z, hz⟩ : ∃ z : Chains ℤ V.total (2 * (j + 1) + 1),
      LefschetzDuality.IsFundamentalChain A (2 * (j + 1)) z :=
    EvenSurgery.exists_relativeFundamentalChain (n := 2 * j + 1) β
  have hlow (i : ℕ) (h0 : 0 < i) (hi : i < j + 1) : Subsingleton (Homology ℤ V.total i) := by
    obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
    exact EvenSurgery.subsingleton_homology_of_homotopyGroup (j + 1) h.2 m hi
  have hAk : Subsingleton (Homology ℤ A (j + 1)) := by
    have := EvenSurgery.subsingleton_homology_of_homotopySphere M (j := j + 1) (by omega)
      (by omega)
    let e : M.space ≃ₜ A := β.isSmoothEmbedding.isEmbedding.toHomeomorph
    have hinj := injective_of_retraction (e.symm : C(A, M.space)) (e : C(M.space, A))
      (by
        rw [show (e : C(M.space, A)).comp (e.symm : C(A, M.space)) = ContinuousMap.id _ from
          ContinuousMap.ext e.apply_symm_apply]) (j + 1)
    exact ⟨fun a b => hinj (Subsingleton.elim (α := Homology ℤ M.space (j + 1)) _ _)⟩
  let eV := homologyEquiv V.total (j + 1)
  obtain ⟨eK, heK⟩ := EvenSurgery.exists_kroneckerEquiv (R := ℤ) (X := V.total) j
    EvenSurgery.projective_homology_zero hlow
  obtain ⟨φc, hφc⟩ := Submodule.Quotient.mk_surjective _
    (eK.symm (intDual (φ.comp eV.symm.toAddEquiv.toAddMonoidHom)))
  have hφeval (y : (singularComplex ℤ V.total).cycles (j + 1)) :
      φc.1 y.1 = φ (eV.symm ((singularComplex ℤ V.total).cycleClass y.1 y.2)) := by
    have h1 := heK φc y
    have h2 : compactClass ℤ φc =
        eK.symm (intDual (φ.comp eV.symm.toAddEquiv.toAddMonoidHom)) := hφc
    rw [h2] at h1
    exact h1.symm.trans (LinearMap.congr_fun (eK.apply_symm_apply _) _)
  let S := HandleSphere (j + 1 + 1)
  have hTo := T.isSmoothOpenEmbedding.isOpenEmbedding
  let f : C(TubeModel (j + 1), V.total) := tubeMap T
  let inc := tubeInclusion (j + 1)
  let r := tubeRetraction (j + 1)
  let ι : C(ClosedTube (j + 1), V.total) := f.comp inc
  let U : ℝ → Set V.total := tubeOutside T
  have hU (ρ : ℝ) : IsOpen (U ρ) := isOpen_tubeOutside T ρ
  have hpre (ρ : ℝ) : f ⁻¹' U ρ = tubeOuter (j + 1) ρ := preimage_tubeOutside T ρ
  have hfU (ρ : ℝ) : MapsTo f (tubeOuter (j + 1) ρ) (U ρ) := mapsTo_tubeOutside T ρ
  have hcover (ρ : ℝ) : range f ∪ U ρ = univ := range_union_tubeOutside T ρ
  have hAU (ρ : ℝ) : A ⊆ U ρ := subset_tubeOutside_range T β ρ
  obtain ⟨zT, hzT, hzT_sharp⟩ := exists_tubeFundamentalChain T A hAU z hz
  have hrA : MapsTo r (tubeOuter (j + 1) (1 / 2)) (tubeRim (j + 1)) := fun q hq =>
    norm_tubeScale_smul_of_ge (le_of_lt hq)
  have hUmono (ρ : ℝ) (hρ : ρ ≤ 1 / 2) : U (1 / 2) ⊆ U ρ :=
    compl_subset_compl.2 (image_mono (prod_mono_right (closedBall_subset_closedBall hρ)))
  let a : C(S, ClosedTube (j + 1)) :=
    ⟨fun y => (y, ⟨0, mem_closedBall_self (by norm_num)⟩),
      continuous_id.prodMk continuous_const⟩
  let b : C(ClosedTube (j + 1), S) := ⟨Prod.fst, continuous_fst⟩
  have hab : (a.comp b).Homotopic (ContinuousMap.id _) := by
    have hmem (t : I) (q : ClosedTube (j + 1)) : (t : ℝ) • q.2.1 ∈
        closedBall (0 : EuclideanSpace ℝ (Fin (j + 1 + 1))) (1 / 2) := by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg t.2.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) t.2.2).trans (mem_closedBall_zero_iff.1 q.2.2)
    refine ⟨{ toFun := fun z => (z.2.1, ⟨(z.1 : ℝ) • z.2.2.1, hmem z.1 z.2⟩)
              continuous_toFun := ?_
              map_zero_left := fun q => ?_
              map_one_left := fun q => ?_ }⟩
    · refine (continuous_fst.comp continuous_snd).prodMk (Continuous.subtype_mk ?_ _)
      exact (continuous_subtype_val.comp continuous_fst).smul
        (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))
    · exact Prod.ext rfl (Subtype.ext (zero_smul ℝ _))
    · exact Prod.ext rfl (Subtype.ext (one_smul ℝ _))
  have : PathConnectedSpace S := by
    have h1 : PathConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin (j + 1 + 1))) 1) :=
      isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_sphere
        (by
          rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
          exact_mod_cast (by omega : 1 < j + 1 + 1)) 0 zero_le_one)
    exact h1
  have : PathConnectedSpace (closedBall (0 : EuclideanSpace ℝ (Fin (j + 1 + 1))) (1 / 2)) :=
    isPathConnected_iff_pathConnectedSpace.1 ((convex_closedBall _ _).isPathConnected
      ⟨0, mem_closedBall_self (by norm_num)⟩)
  have hTlow (i : ℕ) (h0 : 0 < i) (hi : i < j + 1) :
      Subsingleton (Homology ℤ (ClosedTube (j + 1)) i) := by
    have := EvenSurgery.subsingleton_homology_sphere (m := j + 1) h0 hi
    have hinj := injective_of_retraction b a hab i
    exact ⟨fun p q => hinj (Subsingleton.elim (α := Homology ℤ S i) _ _)⟩
  obtain ⟨eKT, heKT⟩ := EvenSurgery.exists_kroneckerEquiv (R := ℤ) (X := ClosedTube (j + 1)) j
    EvenSurgery.projective_homology_zero hTlow
  have hmapx : eV x ∈ (homologyHom (coreMap T) (j + 1)).toAddMonoidHom.range := by
    rw [← sphereClasses_map (coreMap T)]
    refine ⟨x, ?_, rfl⟩
    change x ∈ coreClasses T
    rw [hT]
    exact mem_zmultiples x
  obtain ⟨g, hg⟩ := hmapx
  change homologyHom (coreMap T) (j + 1) g = eV x at hg
  have hgen (y : Homology ℤ S (j + 1)) : ∃ n : ℤ, y = n • g := by
    have hcyc := isAddCyclic_homology_sphere (j + 1) (by omega)
    obtain ⟨γ, hγ⟩ := hcyc.exists_generator
    have hγmem : homologyHom (coreMap T) (j + 1) γ ∈
        (coreClasses T).map eV.toAddEquiv.toAddMonoidHom := by
      change _ ∈ (sphereClasses (j + 1) (coreMap T)).map
        (homologyEquiv V.total (j + 1)).toAddEquiv.toAddMonoidHom
      rw [sphereClasses_map]
      exact ⟨γ, rfl⟩
    rw [hT, AddMonoidHom.map_zmultiples] at hγmem
    obtain ⟨m, hm⟩ := mem_zmultiples_iff.1 hγmem
    change m • eV x = homologyHom (coreMap T) (j + 1) γ at hm
    obtain ⟨l, hl⟩ := mem_zmultiples_iff.1 (hγ g)
    have h1 : (l * m) • eV x = eV x := by
      rw [mul_smul, hm, ← map_zsmul (homologyHom (coreMap T) (j + 1)), hl, hg]
    have h2 : (l * m) • x = x := by
      apply eV.injective
      rw [map_zsmul]
      exact h1
    have h3 := congrArg φ h2
    rw [map_zsmul, hx, smul_eq_mul, mul_one] at h3
    have hγg : γ = m • g := by
      rw [← hl, smul_smul, mul_comm, h3, one_smul]
    obtain ⟨n, hn⟩ := mem_zmultiples_iff.1 (hγ y)
    exact ⟨n * m, by rw [← hn, hγg, smul_smul]⟩
  let ψ : Cochain ℤ (ClosedTube (j + 1)) (j + 1) := φc.1.comp (push ℤ ι (j + 1))
  have hψco : coboundary ℤ (j + 1) ψ = 0 := by
    have h1 : coboundary ℤ (j + 1) φc.1 = 0 := LinearMap.mem_ker.1 φc.2.2
    refine LinearMap.ext fun d => ?_
    change φc.1 (push ℤ ι (j + 1) (Chains.boundary ℤ (j + 1) d)) = 0
    rw [push_boundary]
    exact LinearMap.congr_fun h1 _
  let ψc : compactCocycles ℤ (∅ : Set (ClosedTube (j + 1))) (j + 1) :=
    ⟨ψ, by rw [EvenSurgery.compactCochains_empty]; exact Submodule.mem_top, hψco⟩
  have hψy0 : eKT (compactClass ℤ ψc)
      (homologyHom a (j + 1) g) = 1 := by
    obtain ⟨cg, hcg, rfl⟩ := (singularComplex ℤ S).exists_representative (j + 1) g
    have h1 := heKT ψc ⟨push ℤ a (j + 1) cg, (inducedMap ℤ a).maps_cycles hcg⟩
    refine h1.trans ?_
    change φc.1 (push ℤ ι (j + 1) (push ℤ a (j + 1) cg)) = 1
    refine (congrArg φc.1 (push_comp ℤ a ι (j + 1) cg)).trans ?_
    have h2 := hφeval ⟨push ℤ (coreMap T) (j + 1) cg, (inducedMap ℤ (coreMap T)).maps_cycles hcg⟩
    refine h2.trans ?_
    change φ (eV.symm (homologyHom (coreMap T) (j + 1)
      ((singularComplex ℤ S).cycleClass cg hcg))) = 1
    rw [hg, LinearEquiv.symm_apply_apply, hx]
  have hgenT (q : CompactCohomology ℤ (∅ : Set (ClosedTube (j + 1))) (j + 1)) :
      ∃ n : ℤ, q = n • compactClass ℤ ψc := by
    refine ⟨eKT q (homologyHom a (j + 1) g), eKT.injective (LinearMap.ext fun y => ?_)⟩
    obtain ⟨n, hn⟩ := hgen (homologyHom b (j + 1) y)
    have hy : y = n • homologyHom a (j + 1) g := by
      rw [← map_zsmul, ← hn, homologyHom_comp_apply, homologyHom_congr hab,
        homologyHom_id_apply]
    rw [map_zsmul eKT, LinearMap.smul_apply, hy, map_zsmul, map_zsmul, hψy0]
    simp only [smul_eq_mul, mul_one]
    ring
  obtain ⟨DT, hDT⟩ := LefschetzDuality.exists_lefschetzDuality_absolute ℤ
    (isCollaredManifold_tubeRim (k := j + 1)) hzT (j + 2) (j + 1) (by omega)
  obtain ⟨hcap, hDψ⟩ := hDT ψc
  have cast (n : ℕ) {Y : Type} [TopologicalSpace Y] (d : Chains ℤ Y n) : intCast ℤ n d = d :=
    Finsupp.ext fun _ => rfl
  have castV (n : ℕ) (d : Chains ℤ V.total n) : intCast ℤ n d = d := Finsupp.ext fun _ => rfl
  obtain ⟨DV, hDV⟩ := LefschetzDuality.exists_lefschetzDuality_absolute ℤ hcol hz
    (j + 2) (j + 1) (by omega)
  obtain ⟨hcapV, -⟩ := hDV ⟨φc.1, by
    rw [EvenSurgery.compactCochains_empty]; exact Submodule.mem_top, φc.2.2⟩
  let cz := capAt ℤ (j + 2) (j + 1) (2 * (j + 1) + 1) (by omega) φc.1 z
  have hcz : Chains.boundary ℤ (j + 1) cz ∈ supportedIn ℤ A (j + 1) := by
    have h1 := supportedIn_boundary_of_relative_cycle A (j + 1) _ hcapV
    change Chains.boundary ℤ (j + 1) (capAt ℤ (j + 2) (j + 1) (2 * (j + 1) + 1) _ φc.1
      (intCast ℤ (2 * (j + 1) + 1) z)) ∈ _ at h1
    rwa [castV] at h1
  obtain ⟨b0, hb0, hμ⟩ : ∃ b0 ∈ supportedIn ℤ A (j + 2),
      Chains.boundary ℤ (j + 1) (cz - b0) = 0 := by
    rw [← range_push_inclusion] at hcz
    obtain ⟨d, hd⟩ := hcz
    have hdc : d ∈ (singularComplex ℤ A).cycles (j + 1) := by
      change Chains.boundary ℤ j d = 0
      refine injective_push ℤ (Chains.inclusion A)
        (show Injective (Chains.inclusion A) from Subtype.val_injective) j ?_
      rw [push_boundary, hd, map_zero]
      exact (singularComplex ℤ V.total).d_sq j cz
    obtain ⟨e, he⟩ := ((singularComplex ℤ A).cycleClass_eq_zero_iff hdc).1
      (Subsingleton.elim _ _)
    change Chains.boundary ℤ (j + 1) e = d at he
    refine ⟨push ℤ (Chains.inclusion A) (j + 2) e, push_inclusion_mem ℤ A _, ?_⟩
    exact (map_sub _ _ _).trans (sub_eq_zero.2
      ((push_boundary ℤ (Chains.inclusion A) (j + 1) e).symm.trans
        ((congrArg (push ℤ (Chains.inclusion A) (j + 1)) he).trans hd)).symm)
  have hmer (cS : Chains ℤ S (j + 1)) (hcS : cS ∈ (singularComplex ℤ S).cycles (j + 1))
      (s0 : S) (mer : C(S, V.total)) (hmerdef : ∀ y, mer y = T.toFun (s0, (3 / 4 : ℝ) • y.1))
      (merU : C(S, U (1 / 4))) (hmerU : (Chains.inclusion (U (1 / 4))).comp merU = mer) :
      (singularComplex ℤ (U (1 / 4))).cycleClass (push ℤ merU (j + 1) cS)
        ((inducedMap ℤ merU).maps_cycles hcS) = 0 := by
    have hnull : mer.Homotopic (ContinuousMap.const S (T.toFun (s0, 0))) := by
      refine ⟨{ toFun := fun p => T.toFun (s0, ((1 - (p.1 : ℝ)) * (3 / 4)) • p.2.1)
                continuous_toFun := ?_
                map_zero_left := fun y => ?_
                map_one_left := fun y => ?_ }⟩
      · have h1 : Continuous fun p : I × S => (1 - (p.1 : ℝ)) * (3 / 4) := by fun_prop
        have h2 : Continuous fun p : I × S => (p.2.1 : EuclideanSpace ℝ (Fin (j + 1 + 1))) :=
          continuous_subtype_val.comp continuous_snd
        exact hTo.continuous.comp (continuous_const.prodMk (h1.smul h2))
      · change T.toFun (s0, ((1 - ((0 : I) : ℝ)) * (3 / 4)) • y.1) = mer y
        rw [Set.Icc.coe_zero, sub_zero, one_mul, hmerdef]
      · change T.toFun (s0, ((1 - ((1 : I) : ℝ)) * (3 / 4)) • y.1) = T.toFun (s0, 0)
        rw [Set.Icc.coe_one, sub_self, zero_mul, zero_smul]
    have hm0 : (singularComplex ℤ V.total).cycleClass (push ℤ mer (j + 1) cS)
        ((inducedMap ℤ mer).maps_cycles hcS) = 0 := by
      have h1 : homologyHom mer (j + 1) ((singularComplex ℤ S).cycleClass cS hcS) = 0 := by
        rw [homologyHom_congr hnull,
          show ContinuousMap.const S (T.toFun (s0, 0)) =
            (ContinuousMap.const PUnit.{1} (T.toFun (s0, 0))).comp
              (ContinuousMap.const S PUnit.unit) from rfl, ← homologyHom_comp_apply]
        have : Subsingleton (Homology ℤ PUnit.{1} (j + 1)) := subsingleton_of_contractible ℤ j
        rw [Subsingleton.elim (homologyHom (ContinuousMap.const S PUnit.unit) (j + 1)
          ((singularComplex ℤ S).cycleClass cS hcS)) 0, map_zero]
      exact h1
    obtain ⟨D, hD⟩ := ((singularComplex ℤ V.total).cycleClass_eq_zero_iff _).1 hm0
    change Chains.boundary ℤ (j + 1) D = push ℤ mer (j + 1) cS at hD
    change Chains ℤ V.total (j + 2) at D
    have hmerU' : ∀ y, mer y ∈ U (1 / 2) := by
      intro y ⟨q, hq, hqe⟩
      rw [hmerdef] at hqe
      have h1 := congrArg (fun p : TubeModel (j + 1) => ‖p.2‖) (hTo.injective hqe)
      change ‖q.2‖ = ‖(3 / 4 : ℝ) • y.1‖ at h1
      rw [norm_smul, mem_sphere_zero_iff_norm.1 y.2, Real.norm_of_nonneg (by norm_num),
        mul_one] at h1
      have h2 := mem_closedBall_zero_iff.1 hq.2
      linarith
    have hDrel : (supportedComplex ℤ (U (1 / 2))).projection.f (j + 2) D ∈
        (Relative.complex ℤ (U (1 / 2))).cycles (j + 2) := by
      refine relative_cycle_of_boundary_mem _ _ D ?_
      rw [hD]
      exact push_mem_supportedIn mer (A := univ) (fun y _ => hmerU' y) (mem_supportedIn_univ cS)
    obtain ⟨ca, hca, wa, hwa⟩ := EvenSurgery.exists_relative_cycle_lift (j := f) hTo (U (1 / 2))
      (hU _) (hcover _) (j + 1) D hDrel
    rw [hpre] at hca
    have hrca : (supportedComplex ℤ (tubeRim (j + 1))).projection.f (j + 2)
        (push ℤ r (j + 2) ca) ∈ (Relative.complex ℤ (tubeRim (j + 1))).cycles (j + 2) := by
      refine relative_cycle_of_boundary_mem _ _ _ ?_
      rw [← push_boundary]
      exact push_mem_supportedIn r hrA (supportedIn_boundary_of_relative_cycle _ _ ca hca)
    obtain ⟨n, hn⟩ := hgenT (DT.symm ((Relative.complex ℤ (tubeRim (j + 1))).cycleClass _ hrca))
    have hcls : (Relative.complex ℤ (tubeRim (j + 1))).cycleClass _ hrca =
        n • (Relative.complex ℤ (tubeRim (j + 1))).cycleClass _ hcap := by
      rw [← hDψ, ← map_zsmul DT, ← hn, LinearEquiv.apply_symm_apply]
    let cψ := capAt ℤ (j + 2) (j + 1) (2 * (j + 1) + 1) (by omega) ψ zT
    have hcψ : (supportedComplex ℤ (tubeRim (j + 1))).projection.f (j + 2) cψ ∈
        (Relative.complex ℤ (tubeRim (j + 1))).cycles (j + 2) := by
      have h1 := hcap
      change (supportedComplex ℤ (tubeRim (j + 1))).projection.f (j + 2)
        (capAt ℤ (j + 2) (j + 1) (2 * (j + 1) + 1) _ ψ
          (intCast ℤ (2 * (j + 1) + 1) zT)) ∈ _ at h1
      rwa [cast] at h1
    have hncψ : (supportedComplex ℤ (tubeRim (j + 1))).projection.f (j + 2) (n • cψ) ∈
        (Relative.complex ℤ (tubeRim (j + 1))).cycles (j + 2) := by
      refine relative_cycle_of_boundary_mem _ _ _ ?_
      have h1 := zsmul_mem (supportedIn_boundary_of_relative_cycle _ _ cψ hcψ) n
      exact Eq.mp (by
        congr 1
        exact (map_zsmul (Chains.boundary ℤ (j + 1)) n cψ).symm) h1
    have hcls' : (Relative.complex ℤ (tubeRim (j + 1))).cycleClass _ hrca =
        (Relative.complex ℤ (tubeRim (j + 1))).cycleClass _ hncψ := by
      refine hcls.trans ?_
      have e : (supportedComplex ℤ (tubeRim (j + 1))).projection.f (j + 2)
          (capAt ℤ (j + 2) (j + 1) (2 * (j + 1) + 1) (by omega) ψc.1
            (intCast ℤ (2 * (j + 1) + 1) zT)) =
          (supportedComplex ℤ (tubeRim (j + 1))).projection.f (j + 2) cψ := by
        rw [cast]
      rw [show (Relative.complex ℤ (tubeRim (j + 1))).cycleClass _ hcap =
        (Relative.complex ℤ (tubeRim (j + 1))).cycleClass _ hcψ by congr 1]
      exact (cycleClass_zsmul _ _ n _ _ hcψ hncψ
        (map_zsmul ((supportedComplex ℤ (tubeRim (j + 1))).projection.f (j + 2)) n cψ)).symm
    obtain ⟨w1, hw1⟩ := relative_boundary_of_class_eq _ _ _ _ hrca hncψ hcls'
    obtain ⟨w2, hw2⟩ := exists_tubeRetraction_homologous (1 / 4) (by norm_num) (j + 1) ca hca
    obtain ⟨W', hW'⟩ := hzT_sharp (1 / 4) (by norm_num)
    have hquarter : (1 : ℝ) / 4 ≤ 1 / 2 := by norm_num
    have hrimU : MapsTo ι (tubeRim (j + 1)) (U (1 / 4)) := by
      intro p hp ⟨q, hq, hqe⟩
      have h1 := congrArg (fun p : TubeModel (j + 1) => ‖p.2‖) (hTo.injective hqe)
      change ‖q.2‖ = ‖p.2.1‖ at h1
      have h2 := mem_closedBall_zero_iff.1 hq.2
      have h3 : ‖p.2.1‖ = 1 / 2 := hp
      linarith
    obtain ⟨β1, hβ1⟩ : ∃ β1, capAt ℤ (j + 2) (j + 1) (2 * (j + 1) + 1) (by omega) φc.1
        (Chains.boundary ℤ (2 * (j + 1) + 1) W') = Chains.boundary ℤ (j + 2) β1 :=
      EvenSurgery.exists_boundary_capAt_boundary (j + 2) (j + 1) (2 * (j + 1) + 1) (by omega)
        φc.1 (LinearMap.mem_ker.1 φc.2.2) W'
    obtain ⟨u3, hu3⟩ : ∃ u3, u3 = push ℤ ι (2 * (j + 1) + 1) zT - z -
        Chains.boundary ℤ (2 * (j + 1) + 1) W' := ⟨_, rfl⟩
    rw [← hu3] at hW'
    have hιcψ : push ℤ ι (j + 2) cψ = cz + Chains.boundary ℤ (j + 2) β1 +
        capAt ℤ (j + 2) (j + 1) (2 * (j + 1) + 1) (by omega) φc.1 u3 := by
      have h1 := EvenSurgery.cap_push ι (j + 2) (j + 1) (2 * (j + 1) + 1) (by omega) φc.1 zT
      change _ = push ℤ ι (j + 2) cψ at h1
      rw [← h1, ← hβ1]
      have e : push ℤ ι (2 * (j + 1) + 1) zT =
          z + Chains.boundary ℤ (2 * (j + 1) + 1) W' + u3 := by
        rw [hu3]
        abel
      rw [e, map_add, map_add]
    obtain ⟨E, hE⟩ : ∃ E, E = D - n • (cz - b0) -
        Chains.boundary ℤ (j + 2) (n • β1 + push ℤ ι (j + 3) w1 - push ℤ f (j + 3) w2 - wa) :=
      ⟨_, rfl⟩
    have hEU : E ∈ supportedIn ℤ (U (1 / 4)) (j + 2) := by
      have h1 := push_mem_supportedIn ι hrimU hw1
      have h2 := push_mem_supportedIn f (hfU (1 / 4)) hw2
      have h3 := supportedComplex_mono (hUmono (1 / 4) hquarter) _ hwa
      have h4 := capAt_mem_supportedIn (U (1 / 4)) (j + 2) (j + 1) (2 * (j + 1) + 1) (by omega)
        φc.1 u3 hW'
      have h5 := supportedComplex_mono (hAU (1 / 4)) _ hb0
      have h := sub_mem (sub_mem (add_mem (add_mem (zsmul_mem h4 n) (zsmul_mem h5 n)) h1) h2) h3
      refine Eq.mp ?_ h
      congr 1
      have eι : push ℤ ι (j + 2) (push ℤ r (j + 2) ca) =
          push ℤ f (j + 2) (push ℤ (inc.comp r) (j + 2) ca) := by
        exact (push_comp ℤ r (f.comp inc) _ ca).trans (push_comp ℤ (inc.comp r) f _ ca).symm
      rw [hE]
      simp only [map_sub, map_add, map_zsmul, push_boundary]
      rw [eι, hιcψ]
      simp only [smul_sub, smul_add]
      have hz (t : Chains ℤ V.total (j + 2)) :
          (@HSMul.hSMul ℤ ((singularComplex ℤ V.total).M (j + 2))
            ((singularComplex ℤ V.total).M (j + 2)) _ n t) = n • t :=
        int_smul_eq_zsmul _ n t
      simp only [hz]
      abel
    have hEbd : Chains.boundary ℤ (j + 1) E = push ℤ mer (j + 1) cS := by
      have hd2 (q : Chains ℤ V.total (j + 3)) :
          Chains.boundary ℤ (j + 1) (Chains.boundary ℤ (j + 2) q) = 0 :=
        (singularComplex ℤ V.total).d_sq (j + 1) q
      rw [hE, map_sub, map_sub, map_zsmul, hμ, smul_zero, sub_zero, hd2, sub_zero, hD]
    rw [← range_push_inclusion] at hEU
    obtain ⟨E', hE'⟩ := hEU
    refine ((singularComplex ℤ (U (1 / 4))).cycleClass_eq_zero_iff _).2 ⟨E', ?_⟩
    change Chains.boundary ℤ (j + 1) E' = push ℤ merU (j + 1) cS
    refine injective_push ℤ (Chains.inclusion (U (1 / 4)))
      (show Injective (Chains.inclusion (U (1 / 4))) from Subtype.val_injective) (j + 1) ?_
    rw [push_boundary, hE', hEbd, push_comp ℤ merU (Chains.inclusion (U (1 / 4))), hmerU]
  have hbelt : ∀ h : Homology ℤ S (j + 1), homologyHom (beltMap s) (j + 1) h = 0 := by
    intro h
    obtain ⟨cS, hcS, rfl⟩ := (singularComplex ℤ S).exists_representative (j + 1) h
    let s0 : S := pole (j + 1)
    let mer : C(S, V.total) := ⟨fun y => T.toFun (s0, (3 / 4 : ℝ) • y.1),
      hTo.continuous.comp (continuous_const.prodMk
        (Continuous.const_smul continuous_subtype_val (3 / 4 : ℝ)))⟩
    have hmerU' : ∀ y, mer y ∈ U (1 / 4) := by
      intro y ⟨q, hq, hqe⟩
      have h1 := congrArg (fun p : TubeModel (j + 1) => ‖p.2‖) (hTo.injective hqe)
      change ‖q.2‖ = ‖(3 / 4 : ℝ) • y.1‖ at h1
      rw [norm_smul, mem_sphere_zero_iff_norm.1 y.2, Real.norm_of_nonneg (by norm_num),
        mul_one] at h1
      have h2 := mem_closedBall_zero_iff.1 hq.2
      linarith
    let merU : C(S, U (1 / 4)) := ⟨fun y => ⟨mer y, hmerU' y⟩, mer.continuous.subtype_mk _⟩
    have h0 := hmer cS hcS s0 mer (fun _ => rfl) merU rfl
    have hcore : U (1 / 4) ⊆ (T.complement : Set V.total) := by
      intro v hv ⟨y, hy⟩
      exact hv ⟨(y, 0), ⟨mem_univ _, mem_closedBall_self (by norm_num)⟩, hy⟩
    let oldU : C(U (1 / 4), W) := ⟨fun v => s.old ⟨v.1, hcore v.2⟩,
      s.old_isSmoothOpenEmbedding.isOpenEmbedding.continuous.comp
        (continuous_subtype_val.subtype_mk _)⟩
    have hx0 : (3 / 4 : ℝ) • (pole (j + 1) : EuclideanSpace ℝ (Fin (j + 1 + 1))) ∈
        ball (0 : EuclideanSpace ℝ (Fin (j + 1 + 1))) 1 := by
      rw [mem_ball_zero_iff, norm_smul, norm_sphere, Real.norm_of_nonneg (by norm_num)]
      norm_num
    have hhom : (beltMap s).Homotopic (oldU.comp merU) := by
      have hmem (t : I) : (t : ℝ) • (3 / 4 : ℝ) •
          (pole (j + 1) : EuclideanSpace ℝ (Fin (j + 1 + 1))) ∈
          ball (0 : EuclideanSpace ℝ (Fin (j + 1 + 1))) 1 := by
        rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg t.2.1]
        exact (mul_le_of_le_one_left (norm_nonneg _) t.2.2).trans_lt (mem_ball_zero_iff.1 hx0)
      refine ⟨{ toFun := fun p => s.new (⟨_, hmem p.1⟩, p.2)
                continuous_toFun := ?_
                map_zero_left := fun y => ?_
                map_one_left := fun y => ?_ }⟩
      · refine s.new_isSmoothOpenEmbedding.isOpenEmbedding.continuous.comp
          ((Continuous.subtype_mk ?_ _).prodMk continuous_snd)
        exact (continuous_subtype_val.comp continuous_fst).smul continuous_const
      · exact congrArg (fun q => s.new (q, y)) (Subtype.ext (zero_smul ℝ _))
      · change s.new (⟨((1 : I) : ℝ) • _, _⟩, y) = s.old ⟨mer y, _⟩
        have hn : ‖(3 / 4 : ℝ) • (pole (j + 1) : EuclideanSpace ℝ (Fin (j + 1 + 1)))‖ =
            3 / 4 := by
          rw [norm_smul, norm_sphere, Real.norm_of_nonneg (by norm_num), mul_one]
        refine ((s.old_eq_new ⟨mer y, hcore (hmerU' y)⟩
          ⟨_, hmem 1⟩ y).2 ⟨?_, s0, ?_, ?_⟩).symm
        · change ((1 : I) : ℝ) • (3 / 4 : ℝ) •
            (pole (j + 1) : EuclideanSpace ℝ (Fin (j + 1 + 1))) ≠ 0
          rw [Set.Icc.coe_one, one_smul]
          exact norm_ne_zero_iff.1 (by rw [hn]; norm_num)
        · change ((1 : I) : ℝ) • (3 / 4 : ℝ) •
              (pole (j + 1) : EuclideanSpace ℝ (Fin (j + 1 + 1))) =
            ‖((1 : I) : ℝ) • (3 / 4 : ℝ) •
              (pole (j + 1) : EuclideanSpace ℝ (Fin (j + 1 + 1)))‖ •
              (pole (j + 1) : EuclideanSpace ℝ (Fin (j + 1 + 1)))
          rw [Set.Icc.coe_one, one_smul, hn]
        · change T.toFun (s0, (3 / 4 : ℝ) • y.1) = T.toFun (s0,
            ‖((1 : I) : ℝ) • (3 / 4 : ℝ) •
              (pole (j + 1) : EuclideanSpace ℝ (Fin (j + 1 + 1)))‖ • y.1)
          rw [Set.Icc.coe_one, one_smul, hn]
    rw [homologyHom_congr hhom, ← homologyHom_comp_apply]
    have h1 : homologyHom merU (j + 1) ((singularComplex ℤ S).cycleClass cS hcS) = 0 := h0
    rw [h1, map_zero]
  rw [eq_bot_iff]
  intro y hy
  have h1 : homologyEquiv W (j + 1) y ∈
      (homologyHom (beltMap s) (j + 1)).toAddMonoidHom.range := by
    rw [← sphereClasses_map (beltMap s)]
    exact ⟨y, hy, rfl⟩
  obtain ⟨h, hh⟩ := h1
  change homologyHom (beltMap s) (j + 1) h = homologyEquiv W (j + 1) y at hh
  rw [hbelt h] at hh
  exact (LinearEquiv.map_eq_zero_iff (homologyEquiv W (j + 1))).1 hh.symm

end Primitive

end Novikov.HomotopySphere.OddSurgery
