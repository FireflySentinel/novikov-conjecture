module

public import Novikov.SmoothStructure.Handle.Domain
public import Novikov.SmoothCobordism.Slide.Sphere
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.Complex.Isometry
public import Mathlib.Topology.Covering.FundamentalGroupCircle
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Topology.Homotopy.Product

@[expose] public section

noncomputable section

open Set Function Topology TopologicalSpace Metric Module
open scoped Manifold ContDiff Real

namespace Novikov.HandleDomain

variable {k n q : ℕ}

def sphereConstraint (h : k + n = q + 2) : Constraint k 1 q (EuclideanSpace ℝ (Fin n)) where
  dim_eq := by
    rw [finrank_euclideanSpace_fin]
    omega
  map y _ := ‖y‖ ^ 2 - 1
  contDiff := contDiff_pi' fun _ => (contDiff_norm_sq ℝ).sub contDiff_const
  isCompact := by
    have e : {y : EuclideanSpace ℝ (Fin n) | (fun _ : Fin 1 => ‖y‖ ^ 2 - 1) = 0}
        = sphere 0 1 := by
      ext y
      rw [mem_ofPred_eq, mem_sphere_zero_iff_norm, funext_iff]
      simp only [Pi.zero_apply, sub_eq_zero, forall_const]
      rw [sq_eq_one_iff]
      constructor
      · rintro (h | h)
        · exact h
        · linarith [norm_nonneg y]
      · exact Or.inl
    rw [e]
    exact isCompact_sphere _ _
  surjective y hy w := by
    have d : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) => fun _ : Fin 1 => ‖y‖ ^ 2 - 1)
        (ContinuousLinearMap.pi fun _ => 2 • innerSL ℝ y) y :=
      hasFDerivAt_pi.2 fun _ => (hasStrictFDerivAt_norm_sq y).hasFDerivAt.sub_const 1
    rw [d.fderiv]
    have n1 : ‖y‖ ^ 2 = 1 := by
      have := congrFun hy 0
      rwa [Pi.zero_apply, sub_eq_zero] at this
    refine ⟨(w 0 / 2) • y, funext fun i => ?_⟩
    change 2 • inner ℝ y ((w 0 / 2) • y) = w i
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq, n1, two_smul, Subsingleton.elim i 0]
    ring

abbrev SphereDomain (h : k + n = q + 2) := Carrier (sphereConstraint h)

variable (h : k + n = q + 2)

theorem norm_second_sphere (p : SphereDomain h) : ‖second (sphereConstraint h) p‖ = 1 := by
  have := congrFun (map_second (sphereConstraint h) p) 0
  change ‖second (sphereConstraint h) p‖ ^ 2 - 1 = 0 at this
  rw [sub_eq_zero, sq_eq_one_iff] at this
  rcases this with this | this
  · exact this
  · linarith [norm_nonneg (second (sphereConstraint h) p)]

def spherePoint (x : EuclideanSpace ℝ (Fin k)) (y : EuclideanSpace ℝ (Fin n)) (hx : ‖x‖ ≤ 1)
    (hy : ‖y‖ = 1) : SphereDomain h :=
  point (sphereConstraint h) x y hx (funext fun _ => by
    change ‖y‖ ^ 2 - 1 = 0
    rw [hy, one_pow, sub_self])

def sphereHomeomorph : closedBall (0 : EuclideanSpace ℝ (Fin k)) 1 ×
    sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ≃ₜ SphereDomain h where
  toFun p := spherePoint h p.1.1 p.2.1 (mem_closedBall_zero_iff.1 p.1.2)
    (mem_sphere_zero_iff_norm.1 p.2.2)
  invFun v := (⟨first (sphereConstraint h) v,
    mem_closedBall_zero_iff.2 (norm_first_le (sphereConstraint h) v)⟩,
    ⟨second (sphereConstraint h) v, mem_sphere_zero_iff_norm.2 (norm_second_sphere h v)⟩)
  left_inv p := Prod.ext (Subtype.ext (first_point (sphereConstraint h) _ _))
    (Subtype.ext (second_point (sphereConstraint h) _ _))
  right_inv v := ext_first_second (sphereConstraint h) (first_point (sphereConstraint h) _ _)
    (second_point (sphereConstraint h) _ _)
  continuous_toFun := by
    refine continuous_induced_rng.2 ?_
    exact (coords k (EuclideanSpace ℝ (Fin n))).symm.continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd))
  continuous_invFun := ((continuous_first (sphereConstraint h)).subtype_mk _).prodMk
    ((continuous_second (sphereConstraint h)).subtype_mk _)

def polar (p : SphereDomain h × ℝ) :
    EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n) :=
  ((2 : ℝ) • first (sphereConstraint h) p.1, Real.exp p.2 • second (sphereConstraint h) p.1)

theorem contMDiff_polar : ContMDiff ((manifoldModel (q + 1)).prod 𝓘(ℝ, ℝ))
    𝓘(ℝ, EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n)) ∞ (polar h) := by
  have a : ContMDiff ((manifoldModel (q + 1)).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) ∞
      (fun p : SphereDomain h × ℝ => (2 : ℝ) • first (sphereConstraint h) p.1) :=
    (contDiff_id.const_smul (2 : ℝ)).contMDiff.comp
      ((contMDiff_first (sphereConstraint h)).comp contMDiff_fst)
  have b : ContMDiff ((manifoldModel (q + 1)).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞
      (fun p : SphereDomain h × ℝ => Real.exp p.2 • second (sphereConstraint h) p.1) :=
    (Real.contDiff_exp.contMDiff.comp contMDiff_snd).smul
      ((contMDiff_second (sphereConstraint h)).comp contMDiff_fst)
  exact a.prodMk_space b

theorem norm_polar_second (p : SphereDomain h × ℝ) : ‖(polar h p).2‖ = Real.exp p.2 := by
  change ‖Real.exp p.2 • second (sphereConstraint h) p.1‖ = _
  rw [norm_smul, norm_second_sphere, mul_one, Real.norm_of_nonneg (Real.exp_pos _).le]

theorem norm_polar_first (p : SphereDomain h × ℝ) :
    ‖(polar h p).1‖ = 2 * ‖first (sphereConstraint h) p.1‖ := by
  change ‖(2 : ℝ) • first (sphereConstraint h) p.1‖ = _
  rw [norm_smul, Real.norm_of_nonneg zero_le_two]

theorem exists_local_polar (p₀ : SphereDomain h × ℝ)
    (hp : ‖first (sphereConstraint h) p₀.1‖ < 1) :
    ∃ e : OpenPartialHomeomorph (SphereDomain h × ℝ)
        (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n)),
      p₀ ∈ e.source ∧ ⇑e = polar h ∧
        e.source = {p | ‖first (sphereConstraint h) p.1‖ < 1} ∧
        e.target = {z | ‖z.1‖ < 2 ∧ z.2 ≠ 0} ∧
        ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n))
          ((manifoldModel (q + 1)).prod 𝓘(ℝ, ℝ)) ∞ e.symm e.target := by
  set T : Set (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n)) :=
    {z | ‖z.1‖ < 2 ∧ z.2 ≠ 0} with hT
  have To : IsOpen T := (isOpen_lt continuous_fst.norm continuous_const).inter
    (isOpen_ne.preimage continuous_snd)
  have half : ∀ z ∈ T, ‖(2 : ℝ)⁻¹ • z.1‖ ≤ 1 := by
    intro z hz
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹)]
    linarith [hz.1]
  have unit : ∀ z ∈ T, ‖‖z.2‖⁻¹ • z.2‖ = 1 := fun z hz => by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hz.2)]
  classical
  let inv : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n) → SphereDomain h × ℝ :=
    fun z => if hz : z ∈ T then
      (spherePoint h ((2 : ℝ)⁻¹ • z.1) (‖z.2‖⁻¹ • z.2) (half z hz) (unit z hz), Real.log ‖z.2‖)
    else p₀
  have inv1 : ∀ z ∈ T, first (sphereConstraint h) (inv z).1 = (2 : ℝ)⁻¹ • z.1 := by
    intro z hz
    simp only [inv, dite_eq_left hz]
    exact first_point (sphereConstraint h) _ _
  have inv2 : ∀ z ∈ T, second (sphereConstraint h) (inv z).1 = ‖z.2‖⁻¹ • z.2 := by
    intro z hz
    simp only [inv, dite_eq_left hz]
    exact second_point (sphereConstraint h) _ _
  have inv3 : ∀ z ∈ T, (inv z).2 = Real.log ‖z.2‖ := by
    intro z hz
    simp only [inv, dite_eq_left hz]
  have map : ∀ p : SphereDomain h × ℝ, ‖first (sphereConstraint h) p.1‖ < 1 → polar h p ∈ T := by
    intro p hp
    refine ⟨by rw [norm_polar_first]; linarith, fun e => ?_⟩
    have := norm_polar_second h p
    rw [e, norm_zero] at this
    exact (Real.exp_pos p.2).ne this
  have left : ∀ p : SphereDomain h × ℝ, ‖first (sphereConstraint h) p.1‖ < 1 →
      inv (polar h p) = p := by
    intro p hp
    have hz := map p hp
    refine Prod.ext (ext_first_second (sphereConstraint h) ?_ ?_) ?_
    · rw [inv1 _ hz]
      exact inv_smul_smul₀ two_ne_zero _
    · rw [inv2 _ hz, norm_polar_second]
      exact inv_smul_smul₀ (Real.exp_pos _).ne' _
    · rw [inv3 _ hz, norm_polar_second, Real.log_exp]
  have right : ∀ z ∈ T, polar h (inv z) = z := by
    intro z hz
    refine Prod.ext ?_ ?_
    · change (2 : ℝ) • first (sphereConstraint h) (inv z).1 = z.1
      rw [inv1 z hz, smul_inv_smul₀ two_ne_zero]
    · change Real.exp (inv z).2 • second (sphereConstraint h) (inv z).1 = z.2
      rw [inv2 z hz, inv3 z hz, Real.exp_log (norm_pos_iff.2 hz.2),
        smul_inv_smul₀ (norm_ne_zero_iff.2 hz.2)]
  have low : ∀ z ∈ T, ‖first (sphereConstraint h) (inv z).1‖ < 1 := by
    intro z hz
    rw [inv1 z hz, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹)]
    linarith [hz.1]
  have smooth : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n))
      ((manifoldModel (q + 1)).prod 𝓘(ℝ, ℝ)) ∞ inv T := by
    set U : Opens (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n)) := ⟨T, To⟩ with hU
    have n0 : ∀ z : U, ‖z.1.2‖ ≠ 0 := fun z => norm_ne_zero_iff.2 z.2.2
    have ns : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, ℝ) ∞
        (fun z : U => ‖z.1.2‖) := by
      intro z
      have c : ContDiffAt ℝ ∞ (fun w : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n) =>
          ‖w.2‖) z.1 := contDiffAt_snd.norm ℝ z.2.2
      exact c.contMDiffAt.comp z (contMDiff_subtype_val z)
    have a : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n))
        (manifoldModel (q + 1)) ∞ (fun z : U => (inv z.1).1) := by
      refine contMDiff_of_first_second (sphereConstraint h) ?_ ?_
      · have c : ContDiff ℝ ∞ fun w : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n) =>
            (2 : ℝ)⁻¹ • w.1 := contDiff_fst.const_smul _
        exact (c.contMDiff.comp contMDiff_subtype_val).congr fun z => inv1 z.1 z.2
      · have c : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n))
            𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ (fun z : U => ‖z.1.2‖⁻¹ • z.1.2) :=
          (ns.inv₀ n0).smul (contDiff_snd.contMDiff.comp contMDiff_subtype_val)
        exact c.congr fun z => inv2 z.1 z.2
    have b : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, ℝ) ∞
        (fun z : U => (inv z.1).2) := by
      have c : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, ℝ) ∞
          (fun z : U => Real.log ‖z.1.2‖) := by
        intro z
        exact (Real.contDiffAt_log.2 (n0 z)).contMDiffAt.comp z (ns z)
      exact c.congr fun z => inv3 z.1 z.2
    have s : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n))
        ((manifoldModel (q + 1)).prod 𝓘(ℝ, ℝ)) ∞ (fun z : U => inv z.1) := a.prodMk b
    intro z hz
    exact ((contMDiffAt_subtype_iff (U := U) (x := ⟨z, hz⟩)).1 (s ⟨z, hz⟩)).contMDiffWithinAt
  have So : IsOpen {p : SphereDomain h × ℝ | ‖first (sphereConstraint h) p.1‖ < 1} :=
    isOpen_lt ((continuous_first (sphereConstraint h)).comp continuous_fst).norm continuous_const
  refine ⟨{ toFun := polar h
            invFun := inv
            source := {p | ‖first (sphereConstraint h) p.1‖ < 1}
            target := T
            map_source' := map
            map_target' := low
            left_inv' := left
            right_inv' := right
            open_source := So
            open_target := To
            continuousOn_toFun := (contMDiff_polar h).continuous.continuousOn
            continuousOn_invFun := smooth.continuousOn }, hp, rfl, rfl, rfl, smooth⟩

theorem nonempty_fundamentalGroup_homeomorph {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) (x : X) :
    Nonempty (FundamentalGroup X x ≃* FundamentalGroup Y (e x)) := by
  set f : C(X, Y) := ⟨e, e.continuous⟩ with hf
  set g : C(Y, X) := ⟨e.symm, e.symm.continuous⟩ with hg
  refine ⟨MulEquiv.ofBijective (FundamentalGroup.map f x) ⟨fun a b hab => ?_, fun c => ?_⟩⟩
  · have h1 : a.toPath.map f = b.toPath.map f := congrArg FundamentalGroup.toPath hab
    have h2 := congrArg (fun p => (p.map g).cast (e.symm_apply_apply x).symm
      (e.symm_apply_apply x).symm) h1
    have key : ∀ p : Path.Homotopic.Quotient x x, ((p.map f).map g).cast
        (e.symm_apply_apply x).symm (e.symm_apply_apply x).symm = p := by
      intro p
      induction p using Quotient.ind with
      | _ γ =>
        refine congrArg (Quotient.mk _) (Path.ext (funext fun t => ?_))
        exact e.symm_apply_apply (γ t)
    exact congrArg FundamentalGroup.fromPath ((key _).symm.trans (h2.trans (key _)))
  · have key : ∀ p : Path.Homotopic.Quotient (e x) (e x), (((p.map g).cast
        (e.symm_apply_apply x).symm (e.symm_apply_apply x).symm).map f) = p := by
      intro p
      induction p using Quotient.ind with
      | _ γ =>
        refine congrArg (Quotient.mk _) (Path.ext (funext fun t => ?_))
        exact e.apply_symm_apply (γ t)
    exact ⟨FundamentalGroup.fromPath ((c.toPath.map g).cast (e.symm_apply_apply x).symm
      (e.symm_apply_apply x).symm), congrArg FundamentalGroup.fromPath (key c.toPath)⟩

theorem exists_fundamentalGroup_sphereDomain (hn : 2 ≤ n) (v : SphereDomain h) :
    PathConnectedSpace (SphereDomain h) ∧
      ∃ r : ℕ, Nonempty (FundamentalGroup (SphereDomain h) v ≃* Multiplicative (Fin r → ℤ)) := by
  set B := closedBall (0 : EuclideanSpace ℝ (Fin k)) 1 with hB
  set S := sphere (0 : EuclideanSpace ℝ (Fin n)) 1 with hS
  have : ContractibleSpace B :=
    (convex_closedBall _ _).contractibleSpace ⟨0, mem_closedBall_self zero_le_one⟩
  have rk : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin n)) := by
    rw [← finrank_eq_rank, finrank_euclideanSpace_fin]
    exact_mod_cast hn
  have : PathConnectedSpace S :=
    isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_sphere rk 0 zero_le_one)
  have pc : PathConnectedSpace (SphereDomain h) :=
    (sphereHomeomorph h).surjective.pathConnectedSpace (sphereHomeomorph h).continuous
  set w := (sphereHomeomorph h).symm v with hw
  have v' : sphereHomeomorph h w = v := (sphereHomeomorph h).apply_symm_apply v
  have main : ∃ r : ℕ, Nonempty (FundamentalGroup S w.2 ≃* Multiplicative (Fin r → ℤ)) := by
    rcases eq_or_lt_of_le hn with h2 | h3
    · subst h2
      refine ⟨1, ?_⟩
      have p0 : Fact (0 < 2 * π) := ⟨by positivity⟩
      set L : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) := Complex.orthonormalBasisOneI.repr with hL
      have m : ∀ z : ℂ, z ∈ sphere (0 : ℂ) 1 ↔ L.toHomeomorph z ∈ S := by
        intro z
        rw [mem_sphere_zero_iff_norm, hS, mem_sphere_zero_iff_norm]
        change ‖z‖ = 1 ↔ ‖L z‖ = 1
        rw [L.norm_map]
      set e1 : Circle ≃ₜ S := L.toHomeomorph.subtype m with he1
      set e : S ≃ₜ AddCircle (2 * π) :=
        e1.symm.trans (AddCircle.homeomorphCircle (by positivity : (2 * π) ≠ 0)).symm with he
      obtain ⟨a⟩ := nonempty_fundamentalGroup_homeomorph e w.2
      exact ⟨a.trans ((AddCircle.windingNumberIso (e w.2)).trans
        (MulEquiv.funUnique (Fin 1) (Multiplicative ℤ)).symm)⟩
    · have : SimplyConnectedSpace S := SmoothCobordism.Slide.simplyConnectedSpace_sphere
        (by rw [finrank_euclideanSpace_fin]; omega)
      refine ⟨0, ?_⟩
      have : Unique (FundamentalGroup S w.2) := Unique.mk' (FundamentalGroup S w.2)
      exact ⟨MulEquiv.ofUnique⟩
  obtain ⟨r, ⟨a⟩⟩ := main
  refine ⟨pc, r, ?_⟩
  obtain ⟨b⟩ := nonempty_fundamentalGroup_homeomorph (sphereHomeomorph h) w
  have prodw : Nonempty (FundamentalGroup (B × S) w ≃* FundamentalGroup S w.2) := by
    have : Unique (FundamentalGroup B w.1) := Unique.mk' (FundamentalGroup B w.1)
    refine ⟨MulEquiv.ofBijective (FundamentalGroup.map (ContinuousMap.snd : C(B × S, S)) w) ?_⟩
    set ι : C(S, B × S) := (ContinuousMap.const S w.1).prodMk (ContinuousMap.id S) with hι
    refine ⟨fun x y hxy => ?_, fun c => ?_⟩
    · have h1 : Path.Homotopic.projRight x.toPath = Path.Homotopic.projRight y.toPath :=
        congrArg FundamentalGroup.toPath hxy
      have h2 : Path.Homotopic.projLeft x.toPath = Path.Homotopic.projLeft y.toPath :=
        Subsingleton.elim _ _
      have e : x.toPath = y.toPath := by
        rw [← Path.Homotopic.prod_projLeft_projRight x.toPath,
          ← Path.Homotopic.prod_projLeft_projRight y.toPath]
        exact congrArg₂ Path.Homotopic.prod h2 h1
      exact congrArg FundamentalGroup.fromPath e
    · refine ⟨FundamentalGroup.fromPath (c.toPath.map ι), ?_⟩
      have key : ∀ p : Path.Homotopic.Quotient w.2 w.2,
          Path.Homotopic.projRight (p.map ι) = p := by
        intro p
        induction p using Quotient.ind with
        | _ γ => exact congrArg (Quotient.mk _) (Path.ext rfl)
      exact congrArg FundamentalGroup.fromPath (key c.toPath)
  obtain ⟨c⟩ := prodw
  rw [← v']
  exact ⟨b.symm.trans (c.trans a)⟩

end Novikov.HandleDomain
