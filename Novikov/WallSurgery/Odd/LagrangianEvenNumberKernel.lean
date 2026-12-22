module

public import Novikov.WallSurgery.Odd.LagrangianEvenNumberCover
public import Novikov.WallSurgery.Odd.DegreeSurjective
public import Novikov.WallSurgery.Odd.LagrangianAlgebra
public import Novikov.WallSurgery.Odd.LagrangianFormTorus

@[expose] public section

noncomputable section

open Set Function Metric Topology MulOpposite
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open scoped Manifold ContDiff unitInterval

namespace Novikov.WallSurgery.Odd

open Novikov.Wall Novikov.LefschetzDuality
open Novikov.HomotopySphere.EvenSurgery (cap_push cap_eq_zero exists_boundary_capAt_boundary
  exists_extension_compact supportedIn_empty_eq_bot)
open Novikov.WallSurgery.Normal
open Novikov.WallSurgery.Even (UniversalCover Cover surgeryKernel IsPoincarePair sphereClass
  deckAction op_single_smul_coverHomology)
open Novikov.SmoothCobordism

universe u v

theorem interpolation_mem {s : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1) (t : I) :
    (1 - (t : ℝ)) * s + t ∈ I := by
  have h₀ := t.2.1
  have h₁ := t.2.2
  constructor <;> nlinarith

theorem continuous_interpolation (s : ℝ) : Continuous fun t : I => (1 - (t : ℝ)) * s + t :=
  ((continuous_const.sub continuous_subtype_val).mul continuous_const).add continuous_subtype_val

def interpolation (s : ℝ) (hs : 0 ≤ s) (hs1 : s ≤ 1) : C(I, I) :=
  ⟨fun t => ⟨_, interpolation_mem hs hs1 t⟩,
    (continuous_interpolation s).subtype_mk (interpolation_mem hs hs1)⟩

def collarCoefficient (t : I) : ℝ := 1 - (t : ℝ) / 2

theorem collarCoefficient_pos (t : I) : 0 < collarCoefficient t := by
  unfold collarCoefficient
  linarith [t.2.2]

theorem collarCoefficient_le (t : I) : collarCoefficient t ≤ 1 := by
  unfold collarCoefficient
  linarith [t.2.1]

section Collar

variable (k : ℕ)

theorem collarCoefficient_smul_mem (t : I) (b : handleDisc k) :
    collarCoefficient t • (b : EuclideanSpace ℝ (Fin (k + 1))) ∈ handleDisc k := by
  rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (collarCoefficient_pos t).le]
  exact (mul_le_of_le_one_left (norm_nonneg _) (collarCoefficient_le t)).trans
    (norm_handleDisc_le k b)

def handleCollarPoint (p : handleOpenBoundary k × I) : HandleOpen k :=
  ⟨(p.1.1.1.1, ⟨collarCoefficient p.2 • (p.1.1.1.2 : EuclideanSpace ℝ (Fin (k + 1))),
    collarCoefficient_smul_mem k p.2 p.1.1.1.2⟩), p.1.1.2⟩

theorem norm_handleCollarPoint (p : handleOpenBoundary k × I) :
    ‖((handleCollarPoint k p).1.2 : EuclideanSpace ℝ (Fin (k + 1)))‖ = collarCoefficient p.2 := by
  change ‖collarCoefficient p.2 • (p.1.1.1.2 : EuclideanSpace ℝ (Fin (k + 1)))‖ = _
  rw [norm_smul, Real.norm_of_nonneg (collarCoefficient_pos p.2).le,
    show ‖(p.1.1.1.2 : EuclideanSpace ℝ (Fin (k + 1)))‖ = 1 from p.1.2, mul_one]

theorem continuous_handleCollarPoint : Continuous (handleCollarPoint k) := by
  have c₁ : Continuous fun p : handleOpenBoundary k × I => p.1.1.1 :=
    continuous_subtype_val.comp (continuous_subtype_val.comp continuous_fst)
  have c₂ : Continuous fun p : handleOpenBoundary k × I => collarCoefficient p.2 :=
    continuous_const.sub ((continuous_subtype_val.comp continuous_snd).div_const 2)
  refine Continuous.subtype_mk (Continuous.prodMk (continuous_fst.comp c₁) ?_) _
  exact Continuous.subtype_mk (c₂.smul (continuous_subtype_val.comp (continuous_snd.comp c₁))) _

def handleOuter : Set (HandleOpen k) :=
  {q | 1 / 2 ≤ ‖(q.1.2 : EuclideanSpace ℝ (Fin (k + 1)))‖}

theorem handleOuter_ne (q : handleOuter k) :
    ‖(q.1.1.2 : EuclideanSpace ℝ (Fin (k + 1)))‖ ≠ 0 := by
  have h : 1 / 2 ≤ ‖(q.1.1.2 : EuclideanSpace ℝ (Fin (k + 1)))‖ := q.2
  intro h0
  rw [h0] at h
  norm_num at h

theorem normalize_mem_handleDisc (q : handleOuter k) :
    ‖(q.1.1.2 : EuclideanSpace ℝ (Fin (k + 1)))‖⁻¹ •
      (q.1.1.2 : EuclideanSpace ℝ (Fin (k + 1))) ∈ handleDisc k := by
  rw [mem_closedBall_zero_iff, norm_smul, norm_inv, norm_norm,
    inv_mul_cancel₀ (handleOuter_ne k q)]

theorem norm_normalize_handleOuter (q : handleOuter k) :
    ‖‖(q.1.1.2 : EuclideanSpace ℝ (Fin (k + 1)))‖⁻¹ •
      (q.1.1.2 : EuclideanSpace ℝ (Fin (k + 1)))‖ = 1 := by
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (handleOuter_ne k q)]

def handleOuterBase (q : handleOuter k) : handleOpenBoundary k :=
  ⟨⟨(q.1.1.1, ⟨_, normalize_mem_handleDisc k q⟩), q.1.2⟩, norm_normalize_handleOuter k q⟩

theorem handleOuterTime_mem (q : handleOuter k) :
    2 * (1 - ‖(q.1.1.2 : EuclideanSpace ℝ (Fin (k + 1)))‖) ∈ I := by
  have h : 1 / 2 ≤ ‖(q.1.1.2 : EuclideanSpace ℝ (Fin (k + 1)))‖ := q.2
  have h' := norm_handleDisc_le k q.1.1.2
  exact ⟨by linarith, by linarith⟩

theorem handleCollarPoint_mem (p : handleOpenBoundary k × I) :
    handleCollarPoint k p ∈ handleOuter k := by
  change 1 / 2 ≤ ‖((handleCollarPoint k p).1.2 : EuclideanSpace ℝ (Fin (k + 1)))‖
  rw [norm_handleCollarPoint]
  unfold collarCoefficient
  linarith [p.2.2.2]

def handleCollarMap (p : handleOpenBoundary k × I) : handleOuter k :=
  ⟨handleCollarPoint k p, handleCollarPoint_mem k p⟩

def handleCollarInverse (q : handleOuter k) : handleOpenBoundary k × I :=
  (handleOuterBase k q, ⟨_, handleOuterTime_mem k q⟩)

theorem handleCollar_left_inv (p : handleOpenBoundary k × I) :
    handleCollarInverse k (handleCollarMap k p) = p := by
  have h := norm_handleCollarPoint k p
  refine Prod.ext (Subtype.ext (Subtype.ext (Prod.ext rfl (Subtype.ext ?_)))) (Subtype.ext ?_)
  · change ‖((handleCollarPoint k p).1.2 : EuclideanSpace ℝ (Fin (k + 1)))‖⁻¹ •
      (collarCoefficient p.2 • (p.1.1.1.2 : EuclideanSpace ℝ (Fin (k + 1)))) = p.1.1.1.2
    rw [h, inv_smul_smul₀ (collarCoefficient_pos p.2).ne']
  · change 2 * (1 - ‖((handleCollarPoint k p).1.2 : EuclideanSpace ℝ (Fin (k + 1)))‖) = p.2
    rw [h]
    unfold collarCoefficient
    ring

theorem handleCollar_right_inv (q : handleOuter k) :
    handleCollarMap k (handleCollarInverse k q) = q := by
  refine Subtype.ext (Subtype.ext (Prod.ext rfl (Subtype.ext ?_)))
  change collarCoefficient ⟨_, handleOuterTime_mem k q⟩ •
    (‖(q.1.1.2 : EuclideanSpace ℝ (Fin (k + 1)))‖⁻¹ •
      (q.1.1.2 : EuclideanSpace ℝ (Fin (k + 1)))) = q.1.1.2
  have e : collarCoefficient ⟨_, handleOuterTime_mem k q⟩ =
      ‖(q.1.1.2 : EuclideanSpace ℝ (Fin (k + 1)))‖ := by
    change 1 - 2 * (1 - ‖(q.1.1.2 : EuclideanSpace ℝ (Fin (k + 1)))‖) / 2 = _
    ring
  rw [e, smul_inv_smul₀ (handleOuter_ne k q)]

theorem continuous_handleCollarInverse : Continuous (handleCollarInverse k) := by
  have c₁ : Continuous fun q : handleOuter k => q.1.1 :=
    continuous_subtype_val.comp continuous_subtype_val
  have c₂ : Continuous fun q : handleOuter k =>
      (q.1.1.2 : EuclideanSpace ℝ (Fin (k + 1))) :=
    continuous_subtype_val.comp (continuous_snd.comp c₁)
  refine Continuous.prodMk ?_ ?_
  · refine Continuous.subtype_mk (Continuous.subtype_mk
      (Continuous.prodMk (continuous_fst.comp c₁) ?_) _) _
    exact Continuous.subtype_mk ((c₂.norm.inv₀ (handleOuter_ne k)).smul c₂) _
  · exact Continuous.subtype_mk (continuous_const.mul (continuous_const.sub c₂.norm)) _

theorem continuous_handleCollarMap : Continuous (handleCollarMap k) :=
  (continuous_handleCollarPoint k).subtype_mk _

def handleCollarHomeomorph : handleOpenBoundary k × I ≃ₜ handleOuter k :=
  { toFun := handleCollarMap k
    invFun := handleCollarInverse k
    left_inv := handleCollar_left_inv k
    right_inv := handleCollar_right_inv k
    continuous_toFun := continuous_handleCollarMap k
    continuous_invFun := continuous_handleCollarInverse k }

theorem isClosedEmbedding_handleCollarPoint : IsClosedEmbedding (handleCollarPoint k) := by
  have h : IsClosed (handleOuter k) :=
    isClosed_le continuous_const (continuous_norm.comp (continuous_subtype_val.comp
      (continuous_snd.comp continuous_subtype_val)))
  exact h.isClosedEmbedding_subtypeVal.comp (handleCollarHomeomorph k).isClosedEmbedding

theorem handleCollarPoint_zero (a : handleOpenBoundary k) : handleCollarPoint k (a, 0) = a.1 := by
  refine Subtype.ext (Prod.ext rfl (Subtype.ext ?_))
  change collarCoefficient 0 • (a.1.1.2 : EuclideanSpace ℝ (Fin (k + 1))) = a.1.1.2
  rw [show collarCoefficient 0 = 1 by simp [collarCoefficient], one_smul]

theorem isOpen_image_handleCollarPoint :
    IsOpen (handleCollarPoint k '' {p | (p.2 : ℝ) < 1}) := by
  have e : handleCollarPoint k '' {p | (p.2 : ℝ) < 1} =
      {q | 1 / 2 < ‖(q.1.2 : EuclideanSpace ℝ (Fin (k + 1)))‖} := by
    ext q
    constructor
    · rintro ⟨p, hp, rfl⟩
      change 1 / 2 < ‖((handleCollarPoint k p).1.2 : EuclideanSpace ℝ (Fin (k + 1)))‖
      rw [norm_handleCollarPoint]
      unfold collarCoefficient
      have : (p.2 : ℝ) < 1 := hp
      linarith
    · intro hq
      have hq' : 1 / 2 < ‖(q.1.2 : EuclideanSpace ℝ (Fin (k + 1)))‖ := hq
      let q' : handleOuter k := ⟨q, hq'.le⟩
      refine ⟨handleCollarInverse k q', ?_,
        congrArg Subtype.val (handleCollar_right_inv k q')⟩
      change 2 * (1 - ‖(q.1.2 : EuclideanSpace ℝ (Fin (k + 1)))‖) < 1
      linarith
  rw [e]
  exact isOpen_lt continuous_const (continuous_norm.comp (continuous_subtype_val.comp
    (continuous_snd.comp continuous_subtype_val)))

def handleOpenCollar : Collar (handleOpenBoundary k) :=
  { map := handleCollarPoint k
    closedEmbedding := isClosedEmbedding_handleCollarPoint k
    zero := handleCollarPoint_zero k
    open_initial := isOpen_image_handleCollarPoint k }

def handleFst : C(HandleOpen k, ball (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) :=
  ⟨fun q => ⟨q.1.1.1, mem_ball_zero_iff.2 q.2⟩,
    Continuous.subtype_mk (continuous_subtype_val.comp
      (continuous_fst.comp continuous_subtype_val)) _⟩

theorem norm_smul_handleDisc_lt {s : ℝ} (hs : 0 ≤ s) (hs1 : s < 1) (b : handleDisc k) :
    ‖s • (b : EuclideanSpace ℝ (Fin (k + 1)))‖ < 1 := by
  rw [norm_smul, Real.norm_of_nonneg hs]
  exact lt_of_le_of_lt (mul_le_of_le_one_right hs (norm_handleDisc_le k b)) hs1

def baseDisc : handleDisc k := sphereDisc k (basePoint k)

def shrunkDisc {s : ℝ} (hs : 0 ≤ s) (hs1 : s < 1) : C(handleDisc k, HandleOpen k) :=
  ⟨fun b => ⟨(⟨s • (b : EuclideanSpace ℝ (Fin (k + 1))),
      mem_closedBall_zero_iff.2 (norm_smul_handleDisc_lt k hs hs1 b).le⟩, baseDisc k),
      norm_smul_handleDisc_lt k hs hs1 b⟩,
    Continuous.subtype_mk (Continuous.prodMk
      (Continuous.subtype_mk (continuous_subtype_val.const_smul s) _) continuous_const) _⟩

end Collar

theorem push_cycle_eq {Z : Type*} [TopologicalSpace Z] (k : ℕ) (hk : 2 ≤ k)
    (F : C(handleDisc k, Z)) :
    boundary ℤ k (push ℤ F (k + 1) (discFilling k hk)) =
      push ℤ (F.comp (sphereDisc k)) k (sphereCycle k) := by
  rw [← push_boundary, boundary_discFilling, push_comp]

theorem push_disc_mem {Z : Type*} [TopologicalSpace Z] (k : ℕ) (hk : 2 ≤ k)
    (F : C(handleDisc k, Z)) {S : Set Z} (h : ∀ s, F (sphereDisc k s) ∈ S) :
    boundary ℤ k (push ℤ F (k + 1) (discFilling k hk)) ∈ supportedIn ℤ S k := by
  rw [push_cycle_eq]
  exact push_supportedIn ℤ (F.comp (sphereDisc k)) (A := univ) (fun s _ => h s) _
    (mem_supportedIn_univ _)

theorem push_range_mem {Z Z' : Type*} [TopologicalSpace Z] [TopologicalSpace Z'] (F : C(Z, Z'))
    {S : Set Z'} (h : ∀ z, F z ∈ S) {n : ℕ} (c : Chains ℤ Z n) :
    push ℤ F n c ∈ supportedIn ℤ S n :=
  push_supportedIn ℤ F (A := univ) (fun z _ => h z) _ (mem_supportedIn_univ _)

theorem op_smul_coverHomology_sum {π : Type} [Group π] {w : π →* ℤˣ} {Y : Type*}
    [TopologicalSpace Y] {M : Type*} [TopologicalSpace M] {U : UniversalCover π Y} {φ : C(M, Y)}
    {k : ℕ} (s : OrientedGroupRing w) (y : Homology ℤ (Cover U φ) k) :
    (op s) • y = (OrientedGroupRing.toGroupRing s).coeff.sum
      fun g n => n • deckAction U φ k g⁻¹ y := by
  have key : ∀ a : MonoidAlgebra ℤ π,
      (op (OrientedGroupRing.toGroupRing.symm a : OrientedGroupRing w)) • y =
        a.coeff.sum fun g n => n • deckAction U φ k g⁻¹ y := by
    intro a
    induction a using MonoidAlgebra.induction_linear with
    | zero => rw [map_zero, op_zero, zero_smul, MonoidAlgebra.coeff_zero, Finsupp.sum_zero_index]
    | add a b ha hb =>
      rw [map_add, op_add, add_smul, ha, hb, MonoidAlgebra.coeff_add]
      exact (Finsupp.sum_add_index' (h := fun g (n : ℤ) => n • deckAction U φ k g⁻¹ y)
        (fun _ => zero_smul ℤ _) (fun _ m n => add_smul m n _)).symm
    | single g n =>
      have e : (MonoidAlgebra.single g n : MonoidAlgebra ℤ π) =
          n • MonoidAlgebra.single g 1 := by
        rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
      rw [MonoidAlgebra.coeff_single]
      refine Eq.trans ?_ (Finsupp.sum_single_index (h := fun g (n : ℤ) =>
        n • deckAction U φ k g⁻¹ y) (zero_smul ℤ _)).symm
      rw [e, map_zsmul, op_smul, smul_assoc, op_single_smul_coverHomology]
  have := key (OrientedGroupRing.toGroupRing s)
  rwa [RingEquiv.symm_apply_apply] at this

theorem op_smul_cycleClass {π : Type} [Group π] {w : π →* ℤˣ} {Y : Type*}
    [TopologicalSpace Y] {M : Type*} [TopologicalSpace M] {U : UniversalCover π Y} {φ : C(M, Y)}
    {k : ℕ} (s : OrientedGroupRing w) (c : Chains ℤ (Cover U φ) k)
    (hc : c ∈ (singularComplex ℤ (Cover U φ)).cycles k) :
    ∃ h : ((OrientedGroupRing.toGroupRing s).coeff.sum fun g n =>
        n • push ℤ (translate π g⁻¹) k c) ∈ (singularComplex ℤ (Cover U φ)).cycles k,
      (op s) • (singularComplex ℤ (Cover U φ)).cycleClass c hc =
        (singularComplex ℤ (Cover U φ)).cycleClass _ h := by
  have hg : ∀ g : π, push ℤ (translate π g) k c ∈ (singularComplex ℤ (Cover U φ)).cycles k :=
    fun g => (inducedMap ℤ (translate π g)).maps_cycles hc
  have h : ((OrientedGroupRing.toGroupRing s).coeff.sum fun g n =>
      n • push ℤ (translate π g⁻¹) k c) ∈ (singularComplex ℤ (Cover U φ)).cycles k :=
    Submodule.sum_mem _ fun g _ => Submodule.smul_mem _ _ (hg _)
  refine ⟨h, ?_⟩
  rw [op_smul_coverHomology_sum]
  have hd : ∀ g : π, deckAction U φ k g ((singularComplex ℤ (Cover U φ)).cycleClass c hc) =
      (singularComplex ℤ (Cover U φ)).cycleClass _ (hg g) := fun g =>
    (inducedMap ℤ (translate π g)).homologyMap_cycleClass hc
  let cl : (singularComplex ℤ (Cover U φ)).cycles k →ₗ[ℤ] Homology ℤ (Cover U φ) k :=
    ((singularComplex ℤ (Cover U φ)).boundariesInCycles k).mkQ
  have e : (⟨_, h⟩ : (singularComplex ℤ (Cover U φ)).cycles k) =
      ∑ g ∈ (OrientedGroupRing.toGroupRing s).coeff.support,
        (OrientedGroupRing.toGroupRing s).coeff g • ⟨_, hg g⁻¹⟩ := by
    refine Subtype.ext ?_
    rw [AddSubmonoidClass.coe_finsetSum]
    rfl
  have r : (singularComplex ℤ (Cover U φ)).cycleClass _ h = cl ⟨_, h⟩ := rfl
  rw [r, e, map_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [map_zsmul]
  exact congrArg _ (hd g⁻¹)

theorem coeff_star_mul_one {d : ℕ}
    (a b : OrientedGroupRing (1 : Multiplicative (Fin d → ℤ) →* ℤˣ)) :
    (OrientedGroupRing.toGroupRing (star a * b)).coeff 1 =
      (OrientedGroupRing.toGroupRing a).coeff.sum
        fun g n => n * (OrientedGroupRing.toGroupRing b).coeff g := by
  have key : ∀ c : MonoidAlgebra ℤ (Multiplicative (Fin d → ℤ)),
      (OrientedGroupRing.toGroupRing (star (OrientedGroupRing.toGroupRing.symm c :
        OrientedGroupRing (1 : Multiplicative (Fin d → ℤ) →* ℤˣ)) * b)).coeff 1 =
        c.coeff.sum fun g n => n * (OrientedGroupRing.toGroupRing b).coeff g := by
    intro c
    induction c using MonoidAlgebra.induction_linear with
    | zero => rw [map_zero, star_zero, zero_mul, map_zero, MonoidAlgebra.coeff_zero,
        Finsupp.sum_zero_index, Finsupp.coe_zero, Pi.zero_apply]
    | add x y hx hy =>
      rw [map_add, star_add, add_mul, map_add, MonoidAlgebra.coeff_add, Finsupp.add_apply, hx, hy,
        MonoidAlgebra.coeff_add]
      exact (Finsupp.sum_add_index' (h := fun g (n : ℤ) =>
        n * (OrientedGroupRing.toGroupRing b).coeff g)
        (fun _ => zero_mul _) (fun _ m n => add_mul m n _)).symm
    | single g n =>
      have e : OrientedGroupRing.toGroupRing (star (OrientedGroupRing.toGroupRing.symm
          (MonoidAlgebra.single g n) :
          OrientedGroupRing (1 : Multiplicative (Fin d → ℤ) →* ℤˣ))) =
          MonoidAlgebra.single g⁻¹ n := by
        classical
        refine MonoidAlgebra.ext (Finsupp.ext fun h => ?_)
        rw [coeff_star, RingEquiv.apply_symm_apply, MonoidAlgebra.coeff_single,
          MonoidAlgebra.coeff_single, Finsupp.single_apply, Finsupp.single_apply]
        refine if_congr ?_ rfl rfl
        exact ⟨fun h' => by rw [h', inv_inv], fun h' => by rw [← h', inv_inv]⟩
      rw [map_mul, e, MonoidAlgebra.coeff_single_mul_apply, MonoidAlgebra.coeff_single]
      refine Eq.trans ?_ (Finsupp.sum_single_index (h := fun g (n : ℤ) =>
        n * (OrientedGroupRing.toGroupRing b).coeff g) (zero_mul _)).symm
      rw [inv_inv, mul_one]
  have := key (OrientedGroupRing.toGroupRing a)
  rwa [RingEquiv.symm_apply_apply] at this

theorem exists_extension_universe {N : Type*} {X : Type*} [TopologicalSpace N]
    [TopologicalSpace X] [T2Space N] [T2Space X] {j : C(N, X)} (hj : IsOpenEmbedding j)
    {K : Set N} (hK : IsCompact K) (k : ℕ) (ψ : LefschetzDuality.Cochain ℤ N (k + 1))
    (hψ : coboundary ℤ (k + 1) ψ = 0) (hψK : ∀ c ∈ supportedIn ℤ Kᶜ (k + 1), ψ c = 0) :
    ∃ (Φ : LefschetzDuality.Cochain ℤ X (k + 1)) (χ : LefschetzDuality.Cochain ℤ N k),
      coboundary ℤ (k + 1) Φ = 0 ∧ (∀ c ∈ supportedIn ℤ (j '' K)ᶜ (k + 1), Φ c = 0) ∧
      (∀ c ∈ supportedIn ℤ Kᶜ k, χ c = 0) ∧
      Φ ∘ₗ push ℤ j (k + 1) - ψ = coboundary ℤ k χ := by
  obtain ⟨N', _, _, ⟨e⟩⟩ : ∃ (N' : Type (max u_1 u_2)) (_ : TopologicalSpace N') (_ : T2Space N'),
      Nonempty (N' ≃ₜ N) :=
    ⟨ULift.{u_2} N, inferInstance, inferInstance, ⟨Homeomorph.ulift⟩⟩
  obtain ⟨X', _, _, ⟨f⟩⟩ : ∃ (X' : Type (max u_1 u_2)) (_ : TopologicalSpace X') (_ : T2Space X'),
      Nonempty (X' ≃ₜ X) :=
    ⟨ULift.{u_1} X, inferInstance, inferInstance, ⟨Homeomorph.ulift⟩⟩
  let eN : C(N', N) := ⟨e, e.continuous⟩
  let eN' : C(N, N') := ⟨e.symm, e.symm.continuous⟩
  let fX : C(X', X) := ⟨f, f.continuous⟩
  let fX' : C(X, X') := ⟨f.symm, f.symm.continuous⟩
  let j' : C(N', X') := fX'.comp (j.comp eN)
  have hj' : IsOpenEmbedding j' := f.symm.isOpenEmbedding.comp (hj.comp e.isOpenEmbedding)
  have hK' : IsCompact (e.symm '' K) := hK.image e.symm.continuous
  have hee : eN.comp eN' = ContinuousMap.id N := ContinuousMap.ext fun a => e.apply_symm_apply a
  have hff : fX.comp fX' = ContinuousMap.id X := ContinuousMap.ext fun a => f.apply_symm_apply a
  have hff' : fX'.comp fX = ContinuousMap.id X' := ContinuousMap.ext fun a => f.symm_apply_apply a
  have hjj : j'.comp eN' = fX'.comp j := ContinuousMap.ext fun a => by
    change f.symm (j (e (e.symm a))) = f.symm (j a)
    rw [e.apply_symm_apply]
  have hm₁ : MapsTo eN (e.symm '' K)ᶜ Kᶜ := fun a ha h => ha ⟨e a, h, e.symm_apply_apply a⟩
  have hm₂ : MapsTo fX' (j '' K)ᶜ (j' '' (e.symm '' K))ᶜ := by
    rintro a ha ⟨b, ⟨c, hc, rfl⟩, h⟩
    refine ha ⟨c, hc, ?_⟩
    change f.symm (j (e (e.symm c))) = f.symm a at h
    rw [e.apply_symm_apply] at h
    exact f.symm.injective h
  have hm₃ : MapsTo eN' Kᶜ (e.symm '' K)ᶜ := by
    rintro a ha ⟨b, hb, h⟩
    exact ha (e.symm.injective h ▸ hb)
  obtain ⟨Φ, χ, hΦ, hΦK, hχK, hΦχ⟩ := exists_extension_compact hj' hK' k (ψ ∘ₗ push ℤ eN (k + 1))
    (LinearMap.ext fun c => by
      change ψ (push ℤ eN (k + 1) (boundary ℤ (k + 1) c)) = 0
      rw [push_boundary]
      exact LinearMap.congr_fun hψ _)
    (fun c hc => hψK _ (push_supportedIn ℤ eN hm₁ _ hc))
  refine ⟨Φ ∘ₗ push ℤ fX' (k + 1), χ ∘ₗ push ℤ eN' k, LinearMap.ext fun c => ?_,
    fun c hc => hΦK _ (push_supportedIn ℤ fX' hm₂ _ hc),
    fun c hc => hχK _ (push_supportedIn ℤ eN' hm₃ _ hc), LinearMap.ext fun c => ?_⟩
  · change Φ (push ℤ fX' (k + 1) (boundary ℤ (k + 1) c)) = 0
    rw [push_boundary]
    exact LinearMap.congr_fun hΦ _
  · have h := LinearMap.congr_fun hΦχ (push ℤ eN' (k + 1) c)
    change Φ (push ℤ j' (k + 1) (push ℤ eN' (k + 1) c)) -
      ψ (push ℤ eN (k + 1) (push ℤ eN' (k + 1) c)) =
        χ (boundary ℤ k (push ℤ eN' (k + 1) c)) at h
    rw [push_comp, push_comp, hjj, hee, push_id, ← push_comp, ← push_boundary] at h
    exact h

section Local

variable {X : Type*} [TopologicalSpace X] [T2Space X] {A : Set X} {k : ℕ}

theorem exists_handleCocycle (hk : 2 ≤ k) (hX : IsCollaredManifold (2 * k + 1) A)
    (μ : FundamentalFamily A (2 * k + 1)) {j : C(HandleOpen k, X)} (hj : IsOpenEmbedding j)
    (hjA : j ⁻¹' A = handleOpenBoundary k) (F : C(handleDisc k, X))
    (hF : ∀ (s : ℝ) (hs : 0 ≤ s) (hs1 : s < 1) (b : handleDisc k),
      F ⟨s • (b : EuclideanSpace ℝ (Fin (k + 1))),
        mem_closedBall_zero_iff.2 (norm_smul_handleDisc_lt k hs hs1 b).le⟩ =
        j (shrunkDisc k hs hs1 b))
    (hF1 : ∀ a, F (sphereDisc k a) ∉ range j) :
    ∃ Θ : compactCocycles ℤ (∅ : Set X) (k + 1),
      (∀ c ∈ supportedIn ℤ (range j)ᶜ (k + 1), Θ.1 c = 0) ∧
      (Θ.1 (push ℤ F (k + 1) (discFilling k hk)) = 1 ∨
        Θ.1 (push ℤ F (k + 1) (discFilling k hk)) = -1) ∧
      ∃ (K : Set X) (hK : IsCompact K), (∀ c ∈ supportedIn ℤ Kᶜ (k + 1), Θ.1 c = 0) ∧
        capAt ℤ (k + 1) (k + 1) (2 * k + 1 + 1) (by omega) Θ.1
            (intCast ℤ (2 * k + 1 + 1) (μ.chain K hK)) -
          push ℤ (j.comp (handleCore k)) (k + 1) (discFilling k hk) ∈
            LinearMap.range (boundary ℤ (k + 1)) ⊔ supportedIn ℤ A (k + 1) := by
  have : T2Space (HandleOpen k) := inferInstance
  have hN : IsCollaredManifold (2 * k + 1) (handleOpenBoundary k) := by
    have C : Collar (j ⁻¹' A) := hjA ▸ handleOpenCollar k
    have h := isCollaredManifold_of_isLocalHomeomorph hX (p := j)
      (hj.restrictPreimage A).isLocalHomeomorph (hj.restrictPreimage Aᶜ).isLocalHomeomorph C
    rwa [hjA] at h
  obtain ⟨μN, hμN⟩ : ∃ μN : FundamentalFamily (handleOpenBoundary k) (2 * k + 1),
      ∀ (K : Set (HandleOpen k)) (hK : IsCompact K),
        push ℤ j (2 * k + 1 + 1) (μN.chain K hK) - μ.chain (j '' K) (hK.image j.continuous) ∈
          LinearMap.range (boundary ℤ (2 * k + 1 + 1)) ⊔
            (supportedIn ℤ A (2 * k + 1 + 1) ⊔ supportedIn ℤ (j '' K)ᶜ (2 * k + 1 + 1)) := by
    have h := exists_fundamentalFamily_restrictPair hj μ
    rwa [hjA] at h
  obtain ⟨DN, hDN⟩ := exists_absoluteDuality ℤ hN μN (k + 1) (k + 1) (by omega)
  set d := discFilling k hk with hd
  set κ := push ℤ (handleCore k) (k + 1) d with hκ
  have hκb : boundary ℤ k κ ∈ supportedIn ℤ (handleOpenBoundary k) k :=
    push_disc_mem k hk (handleCore k) fun s => mem_sphere_zero_iff_norm.1 s.2
  have hrel : ∀ c : Chains ℤ (HandleOpen k) (k + 1),
      boundary ℤ k c ∈ supportedIn ℤ (handleOpenBoundary k) k →
        (supportedComplex ℤ (handleOpenBoundary k)).projection.f (k + 1) c ∈
          (Relative.complex ℤ (handleOpenBoundary k)).cycles (k + 1) := fun c h =>
    (Subcomplex.projection_mem_cycles _).2 h
  set κc := (Relative.complex ℤ (handleOpenBoundary k)).cycleClass _ (hrel κ hκb) with hκc
  obtain ⟨θ, hθ⟩ := Submodule.Quotient.mk_surjective _ (DN.symm κc)
  have hθc : DN (compactClass ℤ θ) = κc := by
    rw [show compactClass ℤ θ = DN.symm κc from hθ, DN.apply_symm_apply]
  obtain ⟨u, hu0, huA, hu1⟩ := exists_annulusCocycle k hk (r := 1 / 2) (by norm_num) (by norm_num)
  set c₀ : LefschetzDuality.Cochain ℤ (HandleOpen k) (k + 1) :=
    u ∘ₗ push ℤ (handleFst k) (k + 1) with hc₀
  have hfst : ∀ r : ℝ, r < 1 → IsCompact
      {q : HandleOpen k | ‖(q.1.1 : EuclideanSpace ℝ (Fin (k + 1)))‖ ≤ r} := by
    intro r hr
    have h : IsCompact {q : handleDisc k × handleDisc k |
        ‖(q.1 : EuclideanSpace ℝ (Fin (k + 1)))‖ ≤ r} :=
      (isClosed_le (continuous_norm.comp (continuous_subtype_val.comp continuous_fst))
        continuous_const).isCompact
    refine IsInducing.subtypeVal.isCompact_preimage' h fun q hq => ?_
    rw [Subtype.range_coe_subtype]
    exact lt_of_le_of_lt hq hr
  have hc₀K : ∀ c ∈ supportedIn ℤ
      {q : HandleOpen k | ‖(q.1.1 : EuclideanSpace ℝ (Fin (k + 1)))‖ ≤ 1 / 2}ᶜ (k + 1),
      c₀ c = 0 := fun c hc => by
    refine huA _ (push_supportedIn ℤ (handleFst k)
      (A := {q : HandleOpen k | ‖(q.1.1 : EuclideanSpace ℝ (Fin (k + 1)))‖ ≤ 1 / 2}ᶜ)
      (U := outerAnnulus k (1 / 2)) (fun q hq => ?_) _ hc)
    exact not_le.1 (show ¬‖(q.1.1 : EuclideanSpace ℝ (Fin (k + 1)))‖ ≤ 1 / 2 from hq)
  have hc₀c : c₀ ∈ compactCocycles ℤ (∅ : Set (HandleOpen k)) (k + 1) := by
    refine ⟨⟨fun c hc => ?_, _, hfst (1 / 2) (by norm_num), hc₀K⟩, ?_⟩
    · rw [supportedIn_empty_eq_bot, Submodule.mem_bot] at hc
      rw [hc, map_zero]
    · refine LinearMap.mem_ker.2 (LinearMap.ext fun c => ?_)
      change u (push ℤ (handleFst k) (k + 1) (boundary ℤ (k + 1) c)) = 0
      rw [push_boundary]
      exact LinearMap.congr_fun hu0 _
  obtain ⟨m, hm⟩ : ∃ m : ℤ, DN (compactClass ℤ ⟨c₀, hc₀c⟩) = m • κc := by
    obtain ⟨c, hc, e⟩ := (Relative.complex ℤ (handleOpenBoundary k)).exists_representative
      (k + 1) (DN (compactClass ℤ ⟨c₀, hc₀c⟩))
    obtain ⟨z, rfl⟩ : ∃ z, (supportedComplex ℤ (handleOpenBoundary k)).projection.f (k + 1) z = c :=
      (supportedComplex ℤ (handleOpenBoundary k)).shortExact.surjective (k + 1) c
    have hz : boundary ℤ k z ∈ supportedIn ℤ (handleOpenBoundary k) k :=
      (Subcomplex.projection_mem_cycles _).1 hc
    obtain ⟨m, hm⟩ := exists_multiple_cocore k hk z hz
    refine ⟨m, e.symm.trans ?_⟩
    have hmκ : boundary ℤ k (m • κ) ∈ supportedIn ℤ (handleOpenBoundary k) k := by
      rw [map_zsmul]
      exact Submodule.smul_mem _ _ hκb
    have h₁ := relativeClass_eq_of_sub_mem (A := handleOpenBoundary k) (hrel z hz)
      (hrel _ hmκ) hm
    refine h₁.trans ?_
    exact (Relative.complex ℤ (handleOpenBoundary k)).cycleClass_smul m (hrel κ hκb)
  have hdiff : (⟨c₀, hc₀c⟩ : compactCocycles ℤ (∅ : Set (HandleOpen k)) (k + 1)) - m • θ ∈
      (compactCoboundaries ℤ (∅ : Set (HandleOpen k)) (k + 1)).comap
        (compactCocycles ℤ (∅ : Set (HandleOpen k)) (k + 1)).subtype := by
    refine (Submodule.Quotient.mk_eq_zero _).1 ?_
    change compactClass ℤ (⟨c₀, hc₀c⟩ - m • θ) = 0
    refine DN.injective ?_
    rw [map_sub, map_zsmul, map_sub, map_zsmul, hθc, hm, sub_self, map_zero]
  obtain ⟨η, ⟨-, Kη, hKη, hη⟩, hηe⟩ := hdiff
  have hηe' : coboundary ℤ k η = c₀ - m • θ.1 := hηe
  obtain ⟨-, Kθ, hKθ, hθK⟩ := θ.2.1
  have hbound : ∀ K : Set (HandleOpen k), IsCompact K → ∃ r : ℝ, 1 / 2 < r ∧ r < 1 ∧
      ∀ q ∈ K, ‖(q.1.1 : EuclideanSpace ℝ (Fin (k + 1)))‖ < r := by
    intro K hK
    rcases K.eq_empty_or_nonempty with rfl | hne
    · exact ⟨3 / 4, by norm_num, by norm_num, fun q hq => absurd hq (notMem_empty _)⟩
    obtain ⟨q₀, hq₀, hmax⟩ := hK.exists_isMaxOn hne
      (f := fun q : HandleOpen k => ‖(q.1.1 : EuclideanSpace ℝ (Fin (k + 1)))‖)
      (continuous_norm.comp (continuous_subtype_val.comp
        (continuous_fst.comp continuous_subtype_val))).continuousOn
    have h₁ := q₀.2
    obtain ⟨r, hr, hr1⟩ := exists_between (max_lt h₁ (by norm_num : (1 : ℝ) / 2 < 1))
    refine ⟨r, lt_of_le_of_lt (le_max_right _ _) hr, hr1, fun q hq => ?_⟩
    exact lt_of_le_of_lt (hmax hq) (lt_of_le_of_lt (le_max_left _ _) hr)
  obtain ⟨s, hs2, hs1, hsK⟩ := hbound (Kη ∪ Kθ) (hKη.union hKθ)
  have hs0 : (0 : ℝ) ≤ s := by linarith
  set e := push ℤ (shrunkDisc k hs0 hs1) (k + 1) d with he
  have hsph : ∀ (a : HandleSphere (k + 1)),
      ‖((shrunkDisc k hs0 hs1 (sphereDisc k a)).1.1 : EuclideanSpace ℝ (Fin (k + 1)))‖ = s :=
    fun a => norm_smul_sphere k hs0 a
  have hbe : ∀ K : Set (HandleOpen k), K ⊆ Kη ∪ Kθ →
      boundary ℤ k e ∈ supportedIn ℤ Kᶜ k := by
    intro K hK
    refine push_disc_mem k hk (shrunkDisc k hs0 hs1) fun a ha => ?_
    exact (hsK _ (hK ha)).ne (hsph a)
  have hce : c₀ e = 1 ∨ c₀ e = -1 := by
    refine hu1 _ s hs2 hs1 ?_
    rw [← push_boundary, he, hd, push_cycle_eq, push_comp]
    rfl
  have hθe : θ.1 e = 1 ∨ θ.1 e = -1 := by
    have h := LinearMap.congr_fun hηe' e
    change η (boundary ℤ k e) = c₀ e - m • θ.1 e at h
    rw [hη _ (hbe Kη subset_union_left), eq_comm, sub_eq_zero, smul_eq_mul] at h
    rw [h] at hce
    have hu : IsUnit (m * θ.1 e) := Int.isUnit_iff.2 hce
    exact Int.isUnit_iff.1 (isUnit_of_mul_isUnit_right hu)
  have hθcoc : coboundary ℤ (k + 1) θ.1 = 0 := LinearMap.mem_ker.1 θ.2.2
  obtain ⟨Φ, χ, hΦ, hΦK, hχK, hΦχ⟩ := exists_extension_universe hj hKθ k θ.1 hθcoc hθK
  have hjK : IsCompact (j '' Kθ) := hKθ.image j.continuous
  have hΦc : Φ ∈ compactCocycles ℤ (∅ : Set X) (k + 1) := by
    refine ⟨⟨fun c hc => ?_, _, hjK, hΦK⟩, LinearMap.mem_ker.2 hΦ⟩
    rw [supportedIn_empty_eq_bot, Submodule.mem_bot] at hc
    rw [hc, map_zero]
  have hΦj : Φ ∘ₗ push ℤ j (k + 1) = θ.1 + coboundary ℤ k χ := by
    rw [← hΦχ]
    exact (add_sub_cancel _ _).symm
  have hout : ∀ c ∈ supportedIn ℤ (range j)ᶜ (k + 1), Φ c = 0 := fun c hc =>
    hΦK c (supportedComplex_mono (compl_subset_compl.2 (image_subset_range _ _)) _ hc)
  refine ⟨⟨Φ, hΦc⟩, hout, ?_, j '' Kθ, hjK, hΦK, ?_⟩
  · change Φ (push ℤ F (k + 1) d) = 1 ∨ Φ (push ℤ F (k + 1) d) = -1
    let sc : C(handleDisc k, handleDisc k) :=
      ⟨fun b => ⟨s • (b : EuclideanSpace ℝ (Fin (k + 1))),
        mem_closedBall_zero_iff.2 (norm_smul_handleDisc_lt k hs0 hs1 b).le⟩,
        Continuous.subtype_mk (continuous_subtype_val.const_smul s) _⟩
    have hFs : F.comp sc = j.comp (shrunkDisc k hs0 hs1) :=
      ContinuousMap.ext fun b => hF s hs0 hs1 b
    let H : C(I × handleDisc k, handleDisc k) :=
      shrinkDisc.comp ((interpolation s hs0 hs1.le).prodMap (ContinuousMap.id _))
    let Tm : ContinuousMap.Homotopy (F.comp sc) F :=
      { toContinuousMap := F.comp H
        map_zero_left := fun b => by
          refine congrArg F (Subtype.ext ?_)
          change ((1 - ((0 : I) : ℝ)) * s + ((0 : I) : ℝ)) •
            (b : EuclideanSpace ℝ (Fin (k + 1))) = s • (b : EuclideanSpace ℝ (Fin (k + 1)))
          rw [Set.Icc.coe_zero, sub_zero, one_mul, add_zero]
        map_one_left := fun b => by
          refine congrArg F (Subtype.ext ?_)
          change ((1 - ((1 : I) : ℝ)) * s + ((1 : I) : ℝ)) •
            (b : EuclideanSpace ℝ (Fin (k + 1))) = b
          rw [Set.Icc.coe_one, sub_self, zero_mul, zero_add, one_smul] }
    have hfar : ∀ (t : I), ∀ b ∈ discSphere k, Tm (t, b) ∈ (j '' Kθ)ᶜ := by
      rintro t b hb ⟨q, hq, hqb⟩
      change j q = F (H (t, b)) at hqb
      obtain ⟨a, ha⟩ : ∃ a, sphereDisc k a = b := by
        rw [← mem_range, range_sphereDisc]
        exact hb
      set τ : ℝ := (1 - (t : ℝ)) * s + t with hτ
      have hτs : s ≤ τ := by
        have := t.2.1
        have := t.2.2
        rw [hτ]
        nlinarith
      have hτ1 : τ ≤ 1 := by
        have := t.2.1
        have := t.2.2
        rw [hτ]
        nlinarith
      have hτ0 : 0 ≤ τ := hs0.trans hτs
      rcases lt_or_eq_of_le hτ1 with hlt | heq
      · have e₁ : H (t, b) = ⟨τ • (b : EuclideanSpace ℝ (Fin (k + 1))),
            mem_closedBall_zero_iff.2 (norm_smul_handleDisc_lt k hτ0 hlt b).le⟩ :=
          Subtype.ext rfl
        rw [e₁, hF τ hτ0 hlt b] at hqb
        have e₂ := hj.injective hqb
        have e₃ : ‖(q.1.1 : EuclideanSpace ℝ (Fin (k + 1)))‖ = τ := by
          rw [e₂, ← ha]
          exact norm_smul_sphere k hτ0 a
        have := hsK q (Or.inr hq)
        rw [e₃] at this
        exact absurd this (not_lt.2 hτs)
      · have e₁ : H (t, b) = sphereDisc k a := by
          rw [ha]
          refine Subtype.ext ?_
          change τ • (b : EuclideanSpace ℝ (Fin (k + 1))) = b
          rw [heq, one_smul]
        rw [e₁] at hqb
        exact hF1 a ⟨q, hqb⟩
    have hprism := push_sub_mem ℤ Tm (k + 1) (S := (j '' Kθ)ᶜ) (S₀ := discSphere k) hfar d
      (fun a e₀ => by
        obtain rfl : k = a := by omega
        change boundary ℤ k d ∈ _
        rw [hd, boundary_discFilling]
        rw [← range_sphereDisc]
        exact push_range_mem (sphereDisc k) (fun z => mem_range_self z) _)
    obtain ⟨p, ⟨w, hw⟩, r, hr, hpr⟩ := Submodule.mem_sup.1 hprism
    have h₁ : Φ (push ℤ (F.comp sc) (k + 1) d) = Φ (push ℤ F (k + 1) d) := by
      have h₂ : Φ p = 0 := by
        rw [← hw]
        exact LinearMap.congr_fun hΦ w
      have h₃ := congrArg Φ hpr
      rw [map_add, map_sub, h₂, hΦK r hr, add_zero, eq_comm, sub_eq_zero] at h₃
      exact h₃
    have h₄ : Φ (push ℤ (F.comp sc) (k + 1) d) = θ.1 e := by
      rw [hFs, ← push_comp]
      change (Φ ∘ₗ push ℤ j (k + 1)) e = θ.1 e
      rw [hΦj, LinearMap.add_apply]
      change θ.1 e + χ (boundary ℤ k e) = θ.1 e
      rw [hχK _ (hbe Kθ subset_union_right), add_zero]
    rw [← h₁, h₄]
    exact hθe
  · change capAt ℤ (k + 1) (k + 1) (2 * k + 1 + 1) (by omega) Φ
        (intCast ℤ (2 * k + 1 + 1) (μ.chain (j '' Kθ) hjK)) -
          push ℤ (j.comp (handleCore k)) (k + 1) d ∈ _
    rw [intCast_int]
    set cN := μN.chain Kθ hKθ with hcN
    set cX := μ.chain (j '' Kθ) hjK with hcX
    obtain ⟨p, ⟨w, hw⟩, r, hr, hpr⟩ := Submodule.mem_sup.1 (hμN Kθ hKθ)
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 hr
    have hdec : cX = push ℤ j (2 * k + 1 + 1) cN - boundary ℤ (2 * k + 1 + 1) w - a - b := by
      rw [hw]
      have : push ℤ j (2 * k + 1 + 1) cN - cX = p + (a + b) := by
        rw [hab]
        exact hpr.symm
      rw [sub_eq_iff_eq_add] at this
      rw [this]
      abel
    obtain ⟨b', hb'⟩ := exists_boundary_capAt_boundary (k + 1) (k + 1) (2 * k + 1 + 1)
      (by omega) Φ hΦ w
    obtain ⟨hcc, hcce⟩ := hDN θ Kθ hKθ hθK
    have hθcap : capAt ℤ (k + 1) (k + 1) (2 * k + 1 + 1) (by omega) θ.1 cN - κ ∈
        LinearMap.range (boundary ℤ (k + 1)) ⊔
          supportedIn ℤ (handleOpenBoundary k) (k + 1) := by
      have h₁ := hθc.symm.trans hcce
      have h₂ := ((Relative.complex ℤ (handleOpenBoundary k)).cycleClass_eq_iff _ _).1 h₁.symm
      have h₃ : (supportedComplex ℤ (handleOpenBoundary k)).projection.f (k + 1)
          (capAt ℤ (k + 1) (k + 1) (2 * k + 1 + 1) (by omega) θ.1
            (intCast ℤ (2 * k + 1 + 1) cN) - κ) ∈
          (Relative.complex ℤ (handleOpenBoundary k)).boundaries (k + 1) :=
        Eq.mpr (congrArg (· ∈ (Relative.complex ℤ (handleOpenBoundary k)).boundaries (k + 1))
          (map_sub _ _ _)) h₂
      simp only [intCast_int] at h₃
      obtain ⟨t, ht⟩ := (supportedComplex ℤ (handleOpenBoundary k)).projection_mem_boundaries.1 h₃
      exact Submodule.mem_sup.2 ⟨_, ⟨t, rfl⟩, _, ht, add_sub_cancel _ _⟩
    have hbN : boundary ℤ (2 * k + 1) cN ∈ supportedIn ℤ (handleOpenBoundary k) (2 * k + 1) ⊔
        supportedIn ℤ Kθᶜ (2 * k + 1) := μN.boundary_mem Kθ hKθ
    have hχcap := capAt_coboundary_mem (k + 1) k (2 * k + 1) (by omega) χ cN
      (handleOpenBoundary k) Kθᶜ hχK hbN
    have hpushmem : ∀ c ∈ LinearMap.range (boundary ℤ (k + 1)) ⊔
        supportedIn ℤ (handleOpenBoundary k) (k + 1),
        push ℤ j (k + 1) c ∈ LinearMap.range (boundary ℤ (k + 1)) ⊔ supportedIn ℤ A (k + 1) := by
      intro c hc
      obtain ⟨y, ⟨t, rfl⟩, z, hz, rfl⟩ := Submodule.mem_sup.1 hc
      rw [map_add, push_boundary]
      refine add_mem (Submodule.mem_sup_left (LinearMap.mem_range_self _ _))
        (Submodule.mem_sup_right (push_supportedIn ℤ j (A := handleOpenBoundary k) (U := A)
          (fun q hq => ?_) _ hz))
      rw [← hjA] at hq
      exact hq
    have hcapX : capAt ℤ (k + 1) (k + 1) (2 * k + 1 + 1) (by omega) Φ cX =
        push ℤ j (k + 1) (capAt ℤ (k + 1) (k + 1) (2 * k + 1 + 1) (by omega) θ.1 cN) +
          push ℤ j (k + 1) (capAt ℤ (k + 1) (k + 1) (2 * k + 1 + 1) (by omega)
            (coboundary ℤ k χ) cN) - boundary ℤ (k + 1) b' -
          capAt ℤ (k + 1) (k + 1) (2 * k + 1 + 1) (by omega) Φ a := by
      have h₀ : capAt ℤ (k + 1) (k + 1) (2 * k + 1 + 1) (by omega) Φ b = 0 :=
        cap_eq_zero (j '' Kθ)ᶜ (k + 1) (k + 1) (2 * k + 1 + 1) (by omega) Φ hΦK b hb
      have hsum : capAt ℤ (k + 1) (k + 1) (2 * k + 1 + 1) (by omega)
          (θ.1 + coboundary ℤ k χ) =
          capAt ℤ (k + 1) (k + 1) (2 * k + 1 + 1) (by omega) θ.1 +
            capAt ℤ (k + 1) (k + 1) (2 * k + 1 + 1) (by omega) (coboundary ℤ k χ) :=
        Chains.hom_ext fun τ => by
          simp only [capAt, LinearMap.add_apply, linearExtend_generator, add_smul]
      rw [hdec, map_sub, map_sub, map_sub, h₀, sub_zero, hb', cap_push, hΦj, hsum,
        LinearMap.add_apply, map_add]
    rw [hcapX]
    have h₁ := hpushmem _ hθcap
    rw [map_sub, hκ, push_comp] at h₁
    have h₂ := hpushmem _ hχcap
    have h₃ : capAt ℤ (k + 1) (k + 1) (2 * k + 1 + 1) (by omega) Φ a ∈ supportedIn ℤ A (k + 1) :=
      capAt_mem_supportedIn _ Φ ha
    have := sub_mem (sub_mem (add_mem h₁ h₂)
      (Submodule.mem_sup_left (T := supportedIn ℤ A (k + 1))
        (LinearMap.mem_range_self (boundary ℤ (k + 1)) b')))
      (Submodule.mem_sup_right (S := LinearMap.range (boundary ℤ (k + 1))) h₃)
    convert this using 1
    abel

end Local

end Novikov.WallSurgery.Odd
