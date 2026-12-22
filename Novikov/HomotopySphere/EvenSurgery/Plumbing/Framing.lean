module

public import Novikov.HomotopySphere.Framed.Parallelizable.Orient

@[expose] public section

noncomputable section

open Set Function Metric Topology Module
open scoped Manifold ContDiff

namespace Novikov.HomotopySphere.EvenSurgery

open SmoothCobordism (closedModel IsSmoothOpenEmbedding HandleSphere)

variable {n k : ℕ}

def sphereSplit (n k : ℕ) (y : Fin (n + (k + 1)) → ℝ) :
    EuclideanSpace ℝ (Fin (n + 1)) × (Fin k → ℝ) :=
  (WithLp.toLp 2 fun i => y (Fin.cast (by omega) (Fin.castAdd k i)),
    fun i => y (Fin.cast (by omega) (Fin.natAdd (n + 1) i)))

def sphereJoin (n k : ℕ) (a : EuclideanSpace ℝ (Fin (n + 1))) (b : Fin k → ℝ) :
    Fin (n + (k + 1)) → ℝ :=
  fun i => Fin.append (WithLp.ofLp a) b (Fin.cast (by omega) i)

theorem sphereSplit_sphereJoin (a : EuclideanSpace ℝ (Fin (n + 1))) (b : Fin k → ℝ) :
    sphereSplit n k (sphereJoin n k a b) = (a, b) := by
  refine Prod.ext (PiLp.ext fun i => ?_) (funext fun i => ?_)
  · change Fin.append (WithLp.ofLp a) b _ = a i
    rw [show Fin.cast (by omega : n + (k + 1) = n + 1 + k)
      (Fin.cast (by omega : n + 1 + k = n + (k + 1)) (Fin.castAdd k i)) = Fin.castAdd k i from rfl,
      Fin.append_left]
  · change Fin.append (WithLp.ofLp a) b _ = b i
    rw [show Fin.cast (by omega : n + (k + 1) = n + 1 + k)
      (Fin.cast (by omega : n + 1 + k = n + (k + 1)) (Fin.natAdd (n + 1) i)) =
        Fin.natAdd (n + 1) i from rfl, Fin.append_right]

theorem sphereJoin_sphereSplit (y : Fin (n + (k + 1)) → ℝ) :
    sphereJoin n k (sphereSplit n k y).1 (sphereSplit n k y).2 = y := by
  funext i
  obtain ⟨j, rfl⟩ : ∃ j : Fin (n + 1 + k), i = Fin.cast (by omega) j :=
    ⟨Fin.cast (by omega) i, rfl⟩
  change Fin.append _ _ j = y (Fin.cast _ j)
  induction j using Fin.addCases with
  | left j => rw [Fin.append_left]; rfl
  | right j => rw [Fin.append_right]; rfl

theorem contDiff_sphereSplit : ContDiff ℝ ∞ (sphereSplit n k) :=
  (PiLp.contDiff_toLp.comp (contDiff_pi.mpr fun _ => contDiff_apply ℝ (fun _ => ℝ) _)).prodMk
    (contDiff_pi.mpr fun _ => contDiff_apply ℝ (fun _ => ℝ) _)

theorem contDiff_sphereJoin :
    ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin (n + 1)) × (Fin k → ℝ) =>
      sphereJoin n k q.1 q.2 := by
  refine contDiff_pi.mpr fun i => ?_
  obtain ⟨j, rfl⟩ : ∃ j : Fin (n + 1 + k), i = Fin.cast (by omega) j :=
    ⟨Fin.cast (by omega) i, rfl⟩
  change ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin (n + 1)) × (Fin k → ℝ) =>
    Fin.append (WithLp.ofLp q.1) q.2 j
  induction j using Fin.addCases with
  | left j =>
    simp only [Fin.append_left]
    exact (contDiff_apply ℝ (fun _ => ℝ) j).comp (PiLp.contDiff_ofLp.comp contDiff_fst)
  | right j =>
    simp only [Fin.append_right]
    exact (contDiff_apply ℝ (fun _ => ℝ) j).comp contDiff_snd

instance factFinrankEuclideanSucc : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

def radialTube (p : HandleSphere (n + 1) × (Fin (k + 1) → ℝ)) : Fin (n + (k + 1)) → ℝ :=
  sphereJoin n k (Real.exp (p.2 0) • (p.1 : EuclideanSpace ℝ (Fin (n + 1)))) (Fin.tail p.2)

def radialDomain (n k : ℕ) : Set (Fin (n + (k + 1)) → ℝ) := {y | (sphereSplit n k y).1 ≠ 0}

theorem isOpen_radialDomain : IsOpen (radialDomain n k) :=
  isOpen_ne_fun (contDiff_sphereSplit.continuous.fst) continuous_const

theorem radialTube_mem (p : HandleSphere (n + 1) × (Fin (k + 1) → ℝ)) :
    radialTube p ∈ radialDomain n k := by
  change (sphereSplit n k (sphereJoin n k _ _)).1 ≠ 0
  rw [sphereSplit_sphereJoin]
  exact smul_ne_zero (Real.exp_ne_zero _) (ne_zero_of_mem_unit_sphere p.1)

def radialInverse (y : radialDomain n k) : HandleSphere (n + 1) × (Fin (k + 1) → ℝ) :=
  (⟨‖(sphereSplit n k y.1).1‖⁻¹ • (sphereSplit n k y.1).1,
      mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm y.2)⟩,
    Fin.cons (Real.log ‖(sphereSplit n k y.1).1‖) (sphereSplit n k y.1).2)

def radialHomeomorph : OpenPartialHomeomorph (HandleSphere (n + 1) × (Fin (k + 1) → ℝ))
    (Fin (n + (k + 1)) → ℝ) := by
  classical
  have left : ∀ p, radialInverse ⟨radialTube p, radialTube_mem (n := n) (k := k) p⟩ = p := by
    intro p
    have h : sphereSplit n k (radialTube p) =
        (Real.exp (p.2 0) • (p.1 : EuclideanSpace ℝ (Fin (n + 1))), Fin.tail p.2) :=
      sphereSplit_sphereJoin _ _
    have norm : ‖Real.exp (p.2 0) • (p.1 : EuclideanSpace ℝ (Fin (n + 1)))‖ =
        Real.exp (p.2 0) := by
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le,
        mem_sphere_zero_iff_norm.mp p.1.2, mul_one]
    refine Prod.ext (Subtype.ext ?_) ?_
    · change ‖(sphereSplit n k (radialTube p)).1‖⁻¹ • (sphereSplit n k (radialTube p)).1 = p.1.1
      rw [h]
      change ‖Real.exp (p.2 0) • p.1.1‖⁻¹ • (Real.exp (p.2 0) • p.1.1) = p.1.1
      rw [norm, inv_smul_smul₀ (Real.exp_ne_zero _)]
    · change Fin.cons (Real.log ‖(sphereSplit n k (radialTube p)).1‖)
        (sphereSplit n k (radialTube p)).2 = p.2
      rw [h]
      change Fin.cons (Real.log ‖Real.exp (p.2 0) • p.1.1‖) (Fin.tail p.2) = p.2
      rw [norm, Real.log_exp, Fin.cons_self_tail]
  have right : ∀ y : radialDomain n k, radialTube (radialInverse y) = y.1 := by
    intro y
    have pos : 0 < ‖(sphereSplit n k y.1).1‖ := norm_pos_iff.mpr y.2
    change sphereJoin n k (Real.exp (Real.log ‖(sphereSplit n k y.1).1‖) •
      (‖(sphereSplit n k y.1).1‖⁻¹ • (sphereSplit n k y.1).1))
      (Fin.tail (Fin.cons (Real.log ‖(sphereSplit n k y.1).1‖) (sphereSplit n k y.1).2 :
        Fin (k + 1) → ℝ)) = y.1
    rw [Real.exp_log pos, smul_inv_smul₀ pos.ne', Fin.tail_cons, sphereJoin_sphereSplit]
  have cont : Continuous (radialTube (n := n) (k := k)) :=
    contDiff_sphereJoin.continuous.comp
      (((Real.continuous_exp.comp ((continuous_apply 0).comp continuous_snd)).smul
        (continuous_subtype_val.comp continuous_fst)).prodMk
        (continuous_pi fun i => (continuous_apply i.succ).comp continuous_snd))
  have split : Continuous fun y : radialDomain n k => (sphereSplit n k y.1).1 :=
    contDiff_sphereSplit.continuous.fst.comp continuous_subtype_val
  have normc : Continuous fun y : radialDomain n k => ‖(sphereSplit n k y.1).1‖ := split.norm
  have inv : Continuous (radialInverse (n := n) (k := k)) := by
    refine (Continuous.subtype_mk ((normc.inv₀ fun y => (norm_pos_iff.mpr y.2).ne').smul split)
      _).prodMk (continuous_pi fun i => ?_)
    induction i using Fin.cases with
    | zero =>
      simp only [Fin.cons_zero]
      exact normc.log fun y => (norm_pos_iff.mpr y.2).ne'
    | succ i =>
      simp only [Fin.cons_succ]
      exact (continuous_apply i).comp
        (contDiff_sphereSplit.continuous.snd.comp continuous_subtype_val)
  let fallback : HandleSphere (n + 1) × (Fin (k + 1) → ℝ) :=
    (⟨EuclideanSpace.single 0 1, by simp⟩, 0)
  exact
    { toFun := radialTube
      invFun := fun y => if h : y ∈ radialDomain n k then radialInverse ⟨y, h⟩ else fallback
      source := univ
      target := radialDomain n k
      map_source' := fun p _ => radialTube_mem p
      map_target' := fun _ _ => mem_univ _
      left_inv' := fun p _ => by
        rw [dite_eq_left (radialTube_mem p)]
        exact left p
      right_inv' := fun y hy => by
        rw [dite_eq_left hy]
        exact right ⟨y, hy⟩
      open_source := isOpen_univ
      open_target := isOpen_radialDomain
      continuousOn_toFun := cont.continuousOn
      continuousOn_invFun := by
        rw [continuousOn_iff_continuous_domRestrict]
        refine inv.congr fun y => ?_
        change radialInverse y = dite _ _ _
        rw [dite_eq_left y.2] }

theorem radialHomeomorph_symm_apply (y : Fin (n + (k + 1)) → ℝ) (h : y ∈ radialDomain n k) :
    radialHomeomorph.symm y = radialInverse ⟨y, h⟩ := by
  classical
  change dite _ _ _ = _
  exact dite_eq_left h

theorem contMDiff_radialTube :
    ContMDiff ((𝓡 n).prod 𝓘(ℝ, Fin (k + 1) → ℝ)) 𝓘(ℝ, Fin (n + (k + 1)) → ℝ) ∞
      (radialTube (n := n) (k := k)) := by
  have coe : ContMDiff ((𝓡 n).prod 𝓘(ℝ, Fin (k + 1) → ℝ))
      𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) ∞
      fun p : HandleSphere (n + 1) × (Fin (k + 1) → ℝ) =>
        (p.1 : EuclideanSpace ℝ (Fin (n + 1))) :=
    contMDiff_coe_sphere.comp contMDiff_fst
  have v : ContMDiff ((𝓡 n).prod 𝓘(ℝ, Fin (k + 1) → ℝ)) 𝓘(ℝ, Fin (k + 1) → ℝ) ∞
      fun p : HandleSphere (n + 1) × (Fin (k + 1) → ℝ) => p.2 := contMDiff_snd
  have first : ContMDiff ((𝓡 n).prod 𝓘(ℝ, Fin (k + 1) → ℝ))
      𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) ∞
      fun p : HandleSphere (n + 1) × (Fin (k + 1) → ℝ) =>
        Real.exp (p.2 0) • (p.1 : EuclideanSpace ℝ (Fin (n + 1))) :=
    ((Real.contDiff_exp.comp (contDiff_apply ℝ (fun _ => ℝ) (0 : Fin (k + 1)))).comp_contMDiff v).smul coe
  have tail : ContMDiff ((𝓡 n).prod 𝓘(ℝ, Fin (k + 1) → ℝ)) 𝓘(ℝ, Fin k → ℝ) ∞
      fun p : HandleSphere (n + 1) × (Fin (k + 1) → ℝ) => Fin.tail p.2 :=
    (contDiff_pi.mpr fun i : Fin k => contDiff_apply ℝ (fun _ => ℝ) i.succ).comp_contMDiff v
  have pair := first.prodMk_space tail
  exact (contDiff_sphereJoin (n := n) (k := k)).comp_contMDiff pair

theorem contMDiffOn_radialInverse :
    ContMDiffOn 𝓘(ℝ, Fin (n + (k + 1)) → ℝ) ((𝓡 n).prod 𝓘(ℝ, Fin (k + 1) → ℝ)) ∞
      (radialHomeomorph (n := n) (k := k)).symm (radialDomain n k) := by
  intro y hy
  have : Nonempty (radialDomain n k) := ⟨⟨y, hy⟩⟩
  let U : TopologicalSpace.Opens (Fin (n + (k + 1)) → ℝ) := ⟨radialDomain n k, isOpen_radialDomain⟩
  have smooth : ContMDiff 𝓘(ℝ, Fin (n + (k + 1)) → ℝ) ((𝓡 n).prod 𝓘(ℝ, Fin (k + 1) → ℝ)) ∞
      fun z : U => radialInverse (n := n) (k := k) z := by
    have val : ContMDiff 𝓘(ℝ, Fin (n + (k + 1)) → ℝ) 𝓘(ℝ, Fin (n + (k + 1)) → ℝ) ∞
        (Subtype.val : U → Fin (n + (k + 1)) → ℝ) := contMDiff_subtype_val
    have split : ContMDiff 𝓘(ℝ, Fin (n + (k + 1)) → ℝ)
        𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) ∞ fun z : U => (sphereSplit n k z.1).1 :=
      (contDiff_sphereSplit.fst).comp_contMDiff val
    have other : ContMDiff 𝓘(ℝ, Fin (n + (k + 1)) → ℝ) 𝓘(ℝ, Fin k → ℝ) ∞
        fun z : U => (sphereSplit n k z.1).2 := (contDiff_sphereSplit.snd).comp_contMDiff val
    have norm : ContMDiff 𝓘(ℝ, Fin (n + (k + 1)) → ℝ) 𝓘(ℝ, ℝ) ∞
        fun z : U => ‖(sphereSplit n k z.1).1‖ := fun z => by
      have ne : (sphereSplit n k z.1).1 ≠ 0 := z.2
      exact (contDiffAt_norm ℝ ne).contMDiffAt.comp z (split z)
    have inverse : ContMDiff 𝓘(ℝ, Fin (n + (k + 1)) → ℝ) 𝓘(ℝ, ℝ) ∞
        fun z : U => ‖(sphereSplit n k z.1).1‖⁻¹ := norm.inv₀ fun z => (norm_pos_iff.mpr z.2).ne'
    have logarithm : ContMDiff 𝓘(ℝ, Fin (n + (k + 1)) → ℝ) 𝓘(ℝ, ℝ) ∞
        fun z : U => Real.log ‖(sphereSplit n k z.1).1‖ := fun z => by
      have pos : 0 < ‖(sphereSplit n k z.1).1‖ := norm_pos_iff.mpr z.2
      exact (Real.contDiffAt_log.mpr pos.ne').contMDiffAt.comp z (norm z)
    have unit : ContMDiff 𝓘(ℝ, Fin (n + (k + 1)) → ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) ∞
        fun z : U => ‖(sphereSplit n k z.1).1‖⁻¹ • (sphereSplit n k z.1).1 := inverse.smul split
    have first : ContMDiff 𝓘(ℝ, Fin (n + (k + 1)) → ℝ) (𝓡 n) ∞
        fun z : U => (radialInverse (n := n) (k := k) z).1 :=
      (unit.codRestrict_sphere fun z => mem_sphere_zero_iff_norm.mpr
        (norm_smul_inv_norm z.2)).congr fun z => Subtype.ext rfl
    have second : ContMDiff 𝓘(ℝ, Fin (n + (k + 1)) → ℝ) 𝓘(ℝ, Fin (k + 1) → ℝ) ∞
        fun z : U => (radialInverse (n := n) (k := k) z).2 := by
      refine contMDiff_pi_module_iff.mpr fun i => ?_
      induction i using Fin.cases with
      | zero => exact logarithm.congr fun z => rfl
      | succ i =>
        exact ((contDiff_apply ℝ (fun _ => ℝ) i).comp_contMDiff other).congr fun z => rfl
    exact first.prodMk second
  refine ContMDiffAt.contMDiffWithinAt ?_
  refine (contMDiffAt_subtype_iff (U := U) (x := ⟨y, hy⟩)).mp ?_
  refine (smooth ⟨y, hy⟩).congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => ?_)
  exact radialHomeomorph_symm_apply z.1 z.2

theorem isSmoothOpenEmbedding_radialTube :
    IsSmoothOpenEmbedding ((𝓡 n).prod 𝓘(ℝ, Fin (k + 1) → ℝ)) 𝓘(ℝ, Fin (n + (k + 1)) → ℝ)
      (radialTube (n := n) (k := k)) := by
  refine ⟨(radialHomeomorph (n := n) (k := k)).isOpenEmbedding rfl, fun p => ?_⟩
  let Φ : PartialDiffeomorph ((𝓡 n).prod 𝓘(ℝ, Fin (k + 1) → ℝ))
      𝓘(ℝ, Fin (n + (k + 1)) → ℝ) (HandleSphere (n + 1) × (Fin (k + 1) → ℝ))
      (Fin (n + (k + 1)) → ℝ) ∞ :=
    { toPartialEquiv := (radialHomeomorph (n := n) (k := k)).toPartialEquiv
      open_source := (radialHomeomorph (n := n) (k := k)).open_source
      open_target := (radialHomeomorph (n := n) (k := k)).open_target
      contMDiffOn_toFun := contMDiff_radialTube.contMDiffOn
      contMDiffOn_invFun := contMDiffOn_radialInverse }
  exact Φ.isLocalDiffeomorphAt _ _ _ (mem_univ p)

end Novikov.HomotopySphere.EvenSurgery
