module

public import Novikov.SmoothCobordism.Slide.Eliminate.One.CircleLoop
public import Novikov.SmoothCobordism.Slide.Eliminate.One.CircleCoord
public import Novikov.SmoothCobordism.Slide.Eliminate.One.Perturb

@[expose] public section

noncomputable section

open Set Function Filter Metric Topology TopologicalSpace Module Real
open scoped Manifold ContDiff unitInterval

namespace Novikov.SmoothCobordism.Slide

open RelativeCobordism RelativeCobordism.MorseFunction
  RelativeCobordism.MorseFunction.GradientLikeField Rearrange Level LevelGroup Whitney

universe u

variable {k : ℕ} {V V' : CompactManifold.{u} (manifoldModel (k + 1))}
  {B : CompactManifold.{u} (closedModel k)} {c : RelativeCobordism V V' B} {f : c.MorseFunction}
  {ξ : f.GradientLikeField} {b₀ b₁ b₂ : ℝ} {L : f.Level b₁} {z : c.total}

def circleOuter : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | ‖x‖ = 1 ∧ ¬(0 < x 0 ∧ |x 1| < Real.sin (π / 12))}

def circleCore : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | ‖x‖ = 1 ∧ 0 ≤ x 0 ∧ Real.sin (π / 12) ≤ |x 1| ∧ |x 1| ≤ Real.sin (π / 4)}

def circleSide : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | 0 < x 0 ∧ Real.sin (π / 12) / 2 < |x 1| ∧ |x 1| < 7 / 8}

theorem isCompact_circleOuter : IsCompact circleOuter := by
  have hx0c : Continuous fun x : EuclideanSpace ℝ (Fin 2) => x 0 := PiLp.continuous_apply 2 _ 0
  have hx1c : Continuous fun x : EuclideanSpace ℝ (Fin 2) => x 1 := PiLp.continuous_apply 2 _ 1
  have h : circleOuter = sphere 0 1 ∩ {x | 0 < x 0 ∧ |x 1| < Real.sin (π / 12)}ᶜ := by
    ext x
    simp [circleOuter]
  rw [h]
  exact (isCompact_sphere _ _).inter_right
    ((isOpen_lt continuous_const hx0c).inter (isOpen_lt hx1c.abs continuous_const)).isClosed_compl

theorem isCompact_circleCore : IsCompact circleCore := by
  have hx0c : Continuous fun x : EuclideanSpace ℝ (Fin 2) => x 0 := PiLp.continuous_apply 2 _ 0
  have hx1c : Continuous fun x : EuclideanSpace ℝ (Fin 2) => x 1 := PiLp.continuous_apply 2 _ 1
  have h : circleCore = sphere 0 1 ∩ ({x | 0 ≤ x 0} ∩
      ({x | Real.sin (π / 12) ≤ |x 1|} ∩ {x | |x 1| ≤ Real.sin (π / 4)})) := by
    ext x
    simp [circleCore]
  rw [h]
  exact (isCompact_sphere _ _).inter_right ((isClosed_le continuous_const hx0c).inter
    ((isClosed_le continuous_const hx1c.abs).inter (isClosed_le hx1c.abs continuous_const)))

theorem isOpen_circleSide : IsOpen circleSide := by
  have hx0c : Continuous fun x : EuclideanSpace ℝ (Fin 2) => x 0 := PiLp.continuous_apply 2 _ 0
  have hx1c : Continuous fun x : EuclideanSpace ℝ (Fin 2) => x 1 := PiLp.continuous_apply 2 _ 1
  exact (isOpen_lt continuous_const hx0c).inter
    ((isOpen_lt continuous_const hx1c.abs).inter (isOpen_lt hx1c.abs continuous_const))

theorem circleCore_subset_circleSide : circleCore ⊆ circleSide := by
  intro x hx
  have hsg1 : Real.sin (π / 4) < 1 := sin_pi_div_four_lt_seven_eighths.trans (by norm_num)
  have hsq := circle_sq ⟨x, mem_sphere_zero_iff_norm.2 hx.1⟩
  change x 0 ^ 2 + x 1 ^ 2 = 1 at hsq
  refine ⟨lt_of_le_of_ne hx.2.1 fun h => ?_, by linarith [hx.2.2.1, sin_pi_div_twelve_pos],
    lt_of_le_of_lt hx.2.2.2 sin_pi_div_four_lt_seven_eighths⟩
  have h1 : |x 1| < 1 := lt_of_le_of_lt hx.2.2.2 hsg1
  have h3 := (sq_lt_one_iff_abs_lt_one (x 1)).2 h1
  rw [← h] at hsq
  nlinarith

structure CirclePerturbation {S' : HandleSphere (k + 1) → LevelInt L}
    {A : CircleArc ξ L b₀ b₂ z S'} (Lp : CircleLoop A) where
  h : EuclideanSpace ℝ (Fin 2) → circleDomain ξ L b₀ b₂
  smooth : ∀ x ∈ circleOuter,
    ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, Fin (k + 1) → ℝ) ∞ h x
  core : ∀ x ∈ circleCore, (h x).1 = A.arc (A.ε * x 1)
  avoid : ∀ x ∈ circleOuter, x ∉ circleCore → ∀ t : ℝ, t ≠ 0 → |t| < A.ε → (h x).1 ≠ A.arc t
  immersion : ∀ θ : HandleSphere 2, (θ : EuclideanSpace ℝ (Fin 2)) ∈ circleOuter →
    Injective (mfderiv (𝓡 1) 𝓘(ℝ, Fin (k + 1) → ℝ) (fun q : HandleSphere 2 => (h q).1) θ)
  injective : ∀ x ∈ circleOuter, x ∉ circleCore → ∀ y ∈ circleOuter, h x = h y → x = y
  H : ℝ × EuclideanSpace ℝ (Fin 2) → circleDomain ξ L b₀ b₂
  continuousOn : ContinuousOn H (Icc 0 1 ×ˢ circleOuter)
  ends : ∀ x ∈ circleOuter, H (0, x) = Lp.F (circleAngle x) ∧ H (1, x) = h x
  rel : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ circleCore ∩ circleOuter, H (s, x) = Lp.F (circleAngle x)

theorem exists_circlePerturbation (hk : 4 ≤ k) {S' : HandleSphere (k + 1) → LevelInt L}
    {Ar : CircleArc ξ L b₀ b₂ z S'} (Lp : CircleLoop Ar) :
    Nonempty (CirclePerturbation Lp) := by
  classical
  set ε : ℝ := Ar.ε with hεA
  have hε : 0 < ε := Ar.ε_pos
  set arc : ℝ → LevelInt L := Ar.arc with harcA
  have harcsm : ∀ t : ℝ, |t| < ε → ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin (k + 1) → ℝ) ∞ arc t := Ar.smooth
  set O : Set (LevelInt L) := (circleDomain ξ L b₀ b₂ : Set (LevelInt L)) with hO
  have harcO : ∀ t : ℝ, |t| < ε → t ≠ 0 → arc t ∈ O := Ar.mem
  set sg : ℝ := Real.sin (π / 4) with hsg
  have hsg35 : 3 / 5 ≤ sg := three_fifths_le_sin_pi_div_four
  have hsg1 : sg < 1 := sin_pi_div_four_lt_seven_eighths.trans (by norm_num)
  have hsg0 : 0 < sg := by linarith
  set s1 : ℝ := Real.sin (π / 12) with hs1
  have hs10 : 0 < s1 := sin_pi_div_twelve_pos
  have hεsg : ∀ u : ℝ, |u| < 1 → |ε * u| < ε := fun u hu => by
    rw [abs_mul, abs_of_pos hε]
    exact mul_lt_of_lt_one_right hε hu
  set N : Opens (LevelInt L) := circleDomain ξ L b₀ b₂ with hN
  have hpO : arc (ε * sg) ∈ O := by
    refine harcO _ (hεsg sg ?_) (mul_pos hε hsg0).ne'
    rwa [abs_of_pos hsg0]
  set arcE : ℝ → N := fun t => if h : arc t ∈ O then ⟨arc t, h⟩ else ⟨_, hpO⟩ with harcE
  have harcEv : ∀ t, arc t ∈ O → (arcE t).1 = arc t := fun t h => by
    simp only [harcE, dite_eq_left h]
  have he18 : Real.sin (2 * π * (1 / 8)) = sg := by
    rw [show 2 * π * (1 / 8) = π / 4 by ring]
  set F0 : ℝ → N := Lp.F with hF0
  have hF0c : Continuous F0 := Lp.continuous
  set K : Set (EuclideanSpace ℝ (Fin 2)) := circleOuter with hK
  set Ls : Set (EuclideanSpace ℝ (Fin 2)) := circleCore with hLs
  have hKc : IsCompact K := isCompact_circleOuter
  have hLc : IsCompact Ls := isCompact_circleCore
  set f0 : EuclideanSpace ℝ (Fin 2) → N := fun x => F0 (circleAngle x) with hf0
  have hf0c : ContinuousOn f0 K := hF0c.comp_continuousOn continuousOn_circleAngle
  set g : EuclideanSpace ℝ (Fin 2) → N := fun x => arcE (ε * x 1) with hg

  set U : Set (EuclideanSpace ℝ (Fin 2)) := circleSide with hU
  have hUo : IsOpen U := isOpen_circleSide
  have hLU : Ls ⊆ U := circleCore_subset_circleSide
  have hxU1 : ∀ x ∈ U, |ε * x 1| < ε ∧ ε * x 1 ≠ 0 := by
    intro x hx
    refine ⟨hεsg _ (lt_trans hx.2.2 (by norm_num)), mul_ne_zero hε.ne' ?_⟩
    exact abs_pos.1 (lt_trans (by positivity) hx.2.1)
  have hgs : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, Fin (k + 1) → ℝ) ∞ g U := by
    intro x hx
    refine ((ContMDiffAt.subtypeVal_comp_iff N g x).1 ?_).contMDiffWithinAt
    have h1 : ContDiff ℝ ∞ fun y : EuclideanSpace ℝ (Fin 2) => ε * y 1 :=
      contDiff_const.mul (contDiff_piLp_apply 2)
    refine (ContMDiffAt.comp x (g := arc) (harcsm _ (hxU1 x hx).1)
      h1.contMDiff.contMDiffAt).congr_of_eventuallyEq ?_
    filter_upwards [hUo.mem_nhds hx] with y hy
    exact harcEv _ (harcO _ (hxU1 y hy).1 (hxU1 y hy).2)
  have hgv : ∀ x : EuclideanSpace ℝ (Fin 2), x ∈ U → (g x).1 = arc (ε * x 1) := fun x hx =>
    harcEv _ (harcO _ (hxU1 x hx).1 (hxU1 x hx).2)
  have hgf : EqOn g f0 (Ls ∩ K) := by
    intro x hx
    set x' : HandleSphere 2 := ⟨x, mem_sphere_zero_iff_norm.2 hx.1.1⟩ with hx'
    obtain ⟨h3, t0, t1⟩ := circleAngle_bounds x' hx.2.2
    change circleLoop (circleAngle x) = x' at h3
    change 1 / 24 ≤ circleAngle x at t0
    change circleAngle x ≤ 23 / 24 at t1
    have hc0 : x 0 = Real.cos (2 * π * circleAngle x) := by
      rw [← coe_circleLoop_zero, h3]
    have hc1 : x 1 = Real.sin (2 * π * circleAngle x) := by
      rw [← coe_circleLoop_one, h3]
    have hor := le_or_ge_of_sin_le (t := circleAngle x) (a := 1 / 8) (by linarith) (by linarith)
      (by norm_num) (by norm_num) (hc0 ▸ hx.1.2.1)
      (by rw [he18, ← hc1]; exact hx.1.2.2.2)
    change arcE (ε * x 1) = F0 (circleAngle x)
    refine Subtype.ext ((hgv x (hLU hx.1)).trans ?_)
    rcases hor with h | h
    · rw [Lp.lower _ t0 h, hc1]
    · rw [Lp.upper _ (by linarith) t1, hc1]
  have h2f : finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace_fin
  have hdimk : finrank ℝ (Fin (k + 1) → ℝ) = k + 1 := finrank_fin_fun ℝ
  have : Nonempty N := ⟨⟨_, hpO⟩⟩
  obtain ⟨A⟩ := nonempty_ambient (Fin (k + 1) → ℝ) N
  set rR : Unit → EuclideanSpace ℝ (Fin 1) → N := fun _ u => arcE (u 0) with hrR
  set WR : Unit → Set (EuclideanSpace ℝ (Fin 1)) := fun _ => {u | u 0 ≠ 0 ∧ |u 0| < ε} with hWR
  have hu0c : Continuous fun u : EuclideanSpace ℝ (Fin 1) => u 0 := PiLp.continuous_apply 2 _ 0
  have hWRo : ∀ i, IsOpen (WR i) := fun _ =>
    (isOpen_ne_fun hu0c continuous_const).inter (isOpen_lt hu0c.abs continuous_const)
  have hrRs : ∀ i, ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) 𝓘(ℝ, Fin (k + 1) → ℝ) ∞
      (rR i) (WR i) := by
    intro i u hu
    refine ((ContMDiffAt.subtypeVal_comp_iff N (rR i) u).1 ?_).contMDiffWithinAt
    have h1 : ContDiff ℝ ∞ fun y : EuclideanSpace ℝ (Fin 1) => y 0 := contDiff_piLp_apply 2
    refine (ContMDiffAt.comp u (g := arc) (harcsm _ hu.2)
      h1.contMDiff.contMDiffAt).congr_of_eventuallyEq ?_
    filter_upwards [(hWRo i).mem_nhds hu] with y hy
    exact harcEv _ (harcO _ hy.2 hy.1)
  obtain ⟨h, hsm, heq, hder, havoid, himm, hinj, H, hHc, hH, hHL⟩ := exists_perturbation A
    (K := K) (L := Ls) hKc hLc hf0c hUo hLU hgs hgf rR WR hWRo hrRs (t := 1) (fun _ => le_rfl)
    (by rw [h2f, hdimk]; omega)
  have himm' := himm (by rw [h2f, hdimk]; omega)
  have hinj' := hinj (by rw [h2f, hdimk]; omega)
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 1 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hcoe : ContMDiff (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞
      (Subtype.val : HandleSphere 2 → EuclideanSpace ℝ (Fin 2)) := contMDiff_coe_sphere
  have hhcoe : ∀ θ : HandleSphere 2, (θ : EuclideanSpace ℝ (Fin 2)) ∈ K →
      ContMDiffAt (𝓡 1) 𝓘(ℝ, Fin (k + 1) → ℝ) ∞ (fun q : HandleSphere 2 => h q) θ := fun θ hθ =>
    ((hsm _ hθ).self_of_nhds).comp θ hcoe.contMDiffAt
  have himmθ : ∀ θ : HandleSphere 2, (θ : EuclideanSpace ℝ (Fin 2)) ∈ K →
      Injective (mfderiv (𝓡 1) 𝓘(ℝ, Fin (k + 1) → ℝ) (fun q : HandleSphere 2 => (h q).1) θ) := by
    intro θ hθ
    have hax : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, Fin (k + 1) → ℝ) ∞ h (θ : EuclideanSpace ℝ (Fin 2)) :=
      (hsm _ hθ).self_of_nhds
    have h1 := mfderiv_comp (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
      (I'' := 𝓘(ℝ, Fin (k + 1) → ℝ)) θ (g := h) (f := Subtype.val)
      (hax.mdifferentiableAt (by simp)) (hcoe.mdifferentiableAt (by simp))
    have hhd : Injective (mfderiv (𝓡 1) 𝓘(ℝ, Fin (k + 1) → ℝ)
        (fun q : HandleSphere 2 => h q) θ) := by
      by_cases hL : (θ : EuclideanSpace ℝ (Fin 2)) ∈ Ls
      swap
      · have h3 := himm' (θ : EuclideanSpace ℝ (Fin 2)) hθ hL
        have h4 : Injective (mfderiv (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
            (Subtype.val : HandleSphere 2 → EuclideanSpace ℝ (Fin 2)) θ) :=
          injective_mvfderiv_subtypeVal_sphere (n := 1) (E := EuclideanSpace ℝ (Fin 2)) θ
        intro a b e1
        refine h4 (h3 ?_)
        exact ((DFunLike.congr_fun h1 a).symm.trans e1).trans (DFunLike.congr_fun h1 b)
      have h0' : 0 < (θ : EuclideanSpace ℝ (Fin 2)) 0 := (hLU hL).1
      have h1' : |(θ : EuclideanSpace ℝ (Fin 2)) 1| ≤ sg := hL.2.2.2
      have hgx : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, Fin (k + 1) → ℝ) ∞ g (θ : EuclideanSpace ℝ (Fin 2)) :=
        hgs.contMDiffAt (hUo.mem_nhds (hLU hL))
      have heh : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
          𝓘(ℝ, EuclideanSpace ℝ (Fin A.N)) ∞ (A.e ∘ h) (θ : EuclideanSpace ℝ (Fin 2)) := A.contMDiff.contMDiffAt.comp _ hax
      have heg : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
          𝓘(ℝ, EuclideanSpace ℝ (Fin A.N)) ∞ (A.e ∘ g) (θ : EuclideanSpace ℝ (Fin 2)) := A.contMDiff.contMDiffAt.comp _ hgx
      have h5 := mfderiv_comp (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
        (I'' := 𝓘(ℝ, EuclideanSpace ℝ (Fin A.N))) θ (g := A.e ∘ h) (f := Subtype.val)
        (heh.mdifferentiableAt (by simp)) (hcoe.mdifferentiableAt (by simp))
      have h6 := mfderiv_comp (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
        (I'' := 𝓘(ℝ, EuclideanSpace ℝ (Fin A.N))) θ (g := A.e ∘ g) (f := Subtype.val)
        (heg.mdifferentiableAt (by simp)) (hcoe.mdifferentiableAt (by simp))
      have hde : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin A.N))
            (A.e ∘ h) (θ : EuclideanSpace ℝ (Fin 2)) =
          mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin A.N))
            (A.e ∘ g) (θ : EuclideanSpace ℝ (Fin 2)) := by
        rw [mfderiv_eq_fderiv, mfderiv_eq_fderiv]
        exact hder _ hL
      have hgd : MDifferentiableAt (𝓡 1) 𝓘(ℝ, Fin (k + 1) → ℝ)
          (fun q : HandleSphere 2 => g q) θ := (hgx.comp θ hcoe.contMDiffAt).mdifferentiableAt
        (by simp)
      have h7 := mfderiv_comp (I' := 𝓘(ℝ, Fin (k + 1) → ℝ))
        (I'' := 𝓘(ℝ, EuclideanSpace ℝ (Fin A.N))) θ (g := A.e) (f := fun q : HandleSphere 2 => g q)
        (A.contMDiff.mdifferentiableAt (by simp)) hgd
      have h8 := mfderiv_comp (I' := 𝓘(ℝ, Fin (k + 1) → ℝ))
        (I'' := 𝓘(ℝ, EuclideanSpace ℝ (Fin A.N))) θ (g := A.e) (f := fun q : HandleSphere 2 => h q)
        (A.contMDiff.mdifferentiableAt (by simp)) ((hhcoe θ hθ).mdifferentiableAt (by simp))
      have hgm : (Subtype.val ∘ fun q : HandleSphere 2 => g q) =ᶠ[𝓝 θ]
          fun q : HandleSphere 2 => arc (ε * (q : EuclideanSpace ℝ (Fin 2)) 1) := by
        filter_upwards [(hUo.preimage continuous_subtype_val).mem_nhds
          (show (θ : EuclideanSpace ℝ (Fin 2)) ∈ U from hLU hL)] with q hq
        exact hgv _ hq
      have hgimm : Injective (mfderiv (𝓡 1) 𝓘(ℝ, Fin (k + 1) → ℝ)
          (fun q : HandleSphere 2 => g q) θ) := by
        have h9 := mfderiv_comp (I' := 𝓘(ℝ, Fin (k + 1) → ℝ))
          (I'' := 𝓘(ℝ, Fin (k + 1) → ℝ)) θ (g := (Subtype.val : N → LevelInt L))
          (f := fun q : HandleSphere 2 => g q)
          (contMDiff_subtype_val.mdifferentiableAt (n := ∞) (by simp)) hgd
        refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
        refine (injective_iff_map_eq_zero _).1 (Ar.injective_mfderiv_circle θ h0' h1') w ?_
        have h10 : mfderiv (𝓡 1) 𝓘(ℝ, Fin (k + 1) → ℝ)
            (Subtype.val ∘ fun q : HandleSphere 2 => g q) θ w = 0 := by
          refine (DFunLike.congr_fun h9 w).trans ?_
          change mfderiv 𝓘(ℝ, Fin (k + 1) → ℝ) 𝓘(ℝ, Fin (k + 1) → ℝ)
            (Subtype.val : N → LevelInt L) (g (θ : EuclideanSpace ℝ (Fin 2)))
            (mfderiv (𝓡 1) 𝓘(ℝ, Fin (k + 1) → ℝ) (fun q : HandleSphere 2 => g q) θ w) = 0
          rw [hw]
          exact map_zero _
        rw [hgm.mfderiv_eq] at h10
        exact h10
      refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
      refine (injective_iff_map_eq_zero _).1 hgimm w (A.injective_mfderiv (g (θ : EuclideanSpace ℝ (Fin 2))) ?_)
      refine (DFunLike.congr_fun h7 w).symm.trans (Eq.trans ?_ (map_zero _).symm)
      have e1 : mfderiv (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin A.N))
            (A.e ∘ fun q : HandleSphere 2 => h q) θ w =
          mfderiv (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin A.N))
            (A.e ∘ fun q : HandleSphere 2 => g q) θ w :=
        (DFunLike.congr_fun h5 w).trans ((DFunLike.congr_fun hde _).trans
          (DFunLike.congr_fun h6 w).symm)
      refine e1.symm.trans ((DFunLike.congr_fun h8 w).trans ?_)
      change mfderiv 𝓘(ℝ, Fin (k + 1) → ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin A.N)) A.e
        (h (θ : EuclideanSpace ℝ (Fin 2))) (mfderiv (𝓡 1) 𝓘(ℝ, Fin (k + 1) → ℝ) (fun q : HandleSphere 2 => h q) θ w) = 0
      rw [hw]
      exact map_zero _
    have h9 := mfderiv_comp (I' := 𝓘(ℝ, Fin (k + 1) → ℝ))
      (I'' := 𝓘(ℝ, Fin (k + 1) → ℝ)) θ (g := (Subtype.val : N → LevelInt L))
      (f := fun q : HandleSphere 2 => h q)
      (contMDiff_subtype_val.mdifferentiableAt (n := ∞) (by simp))
      ((hhcoe θ hθ).mdifferentiableAt (by simp))
    refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
    refine (injective_iff_map_eq_zero _).1 hhd w ?_
    have hval : Injective (mfderiv 𝓘(ℝ, Fin (k + 1) → ℝ) 𝓘(ℝ, Fin (k + 1) → ℝ)
        (Subtype.val : N → LevelInt L) (h θ)) :=
      ((Manifold.IsImmersion.of_opens (n := ∞) N).isImmersionOfComplement_complement (h θ)).mfderiv_injective (by simp)
    exact (injective_iff_map_eq_zero _).1 hval _ ((DFunLike.congr_fun h9 w).symm.trans hw)
  refine ⟨{ h := h, smooth := fun x hx => (hsm x hx).self_of_nhds, core := fun x hx => ?_,
            avoid := fun x hx hxL t ht0 htε e2 => ?_, immersion := himmθ, injective := hinj',
            H := H, continuousOn := hHc, ends := hH, rel := hHL }⟩
  · rw [heq hx]
    exact hgv _ (hLU hx)
  · refine havoid _ hx hxL () ⟨EuclideanSpace.single 0 t, ?_, ?_⟩
    · change _ ≠ 0 ∧ _
      rw [PiLp.single_eq_same]
      exact ⟨ht0, htε⟩
    · change arcE _ = h x
      rw [PiLp.single_eq_same]
      exact Subtype.ext ((harcEv _ (harcO _ htε ht0)).trans e2.symm)

end Novikov.SmoothCobordism.Slide
