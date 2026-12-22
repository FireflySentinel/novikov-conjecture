module

public import Novikov.HomotopySphere.UnitSum
public import Novikov.HomotopySphere.DiscTheorem
public import Novikov.HomotopySphere.Disc.Homotopy
public import Novikov.HomotopySphere.ProductModel
public import Novikov.HomotopySphere.Gluing
public import Mathlib.Topology.Homotopy.Contractible
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Geometry.Manifold.Instances.Icc

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace Filter
open scoped Manifold ContDiff unitInterval

namespace Novikov.HomotopySphere

universe u

open SmoothCobordism (closedModel IsSmoothOpenEmbedding openUnitBall CompactManifold
  BoundaryParametrization)

variable {n : ℕ}

section HalfProduct

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]

theorem contMDiff_halfProduct [IsManifold (closedModel n) ∞ M] :
    letI := productChartedSpaceHalfSpace (n := n) M
    ContMDiff ((closedModel n).prod (𝓡∂ 1)) (manifoldModel (n + 1)) ∞ (id : M × I → M × I) ∧
      ContMDiff (manifoldModel (n + 1)) ((closedModel n).prod (𝓡∂ 1)) ∞ (id : M × I → M × I) := by
  let := productChartedSpaceHalfSpace (n := n) M
  have := isManifold_productHalfSpace (n := n) M
  have hext (p x : M × I) : extChartAt (manifoldModel (n + 1)) p x =
      vectorProdLinearEquiv n (extChartAt ((closedModel n).prod (𝓡∂ 1)) p x) := rfl
  have hsource (p : M × I) : (chartAt (ManifoldHalfSpace (n + 1)) p).source =
      (chartAt (ModelProd (Fin n → ℝ) (EuclideanHalfSpace 1)) p).source := rfl
  constructor
  · intro p
    refine contMDiffAt_iff_target.2 ⟨continuous_id.continuousAt, ?_⟩
    have h₁ : ContMDiffAt ((closedModel n).prod (𝓡∂ 1))
        𝓘(ℝ, (Fin n → ℝ) × EuclideanSpace ℝ (Fin 1)) ∞
        (extChartAt ((closedModel n).prod (𝓡∂ 1)) p) p :=
      contMDiffAt_extChartAt
    exact (vectorProdLinearEquiv n).contDiff.contMDiff.contMDiffAt.comp p h₁
  · intro p
    refine contMDiffAt_iff_target.2 ⟨continuous_id.continuousAt, ?_⟩
    have h₁ : ContMDiffAt (manifoldModel (n + 1)) 𝓘(ℝ, Fin (n + 1) → ℝ) ∞
        (extChartAt (manifoldModel (n + 1)) p) p :=
      contMDiffAt_extChartAt
    have h₂ := (vectorProdLinearEquiv n).symm.contDiff.contMDiff.contMDiffAt.comp p h₁
    refine h₂.congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
    change extChartAt ((closedModel n).prod (𝓡∂ 1)) p x =
      (vectorProdLinearEquiv n).symm (extChartAt (manifoldModel (n + 1)) p x)
    rw [hext, ContinuousLinearEquiv.symm_apply_apply]

theorem isBoundaryPoint_halfProduct_iff (p : M × I) :
    letI := productChartedSpaceHalfSpace (n := n) M
    p ∈ (manifoldModel (n + 1)).boundary (M × I) ↔ p.2 = ⊥ ∨ p.2 = ⊤ := by
  let := productChartedSpaceHalfSpace (n := n) M
  have h : p ∈ (manifoldModel (n + 1)).boundary (M × I) ↔
      p ∈ ((closedModel n).prod (𝓡∂ 1)).boundary (M × I) := by
    change manifoldModel (n + 1) (halfSpaceProdHomeomorph n
        (chartAt (ModelProd (Fin n → ℝ) (EuclideanHalfSpace 1)) p p)) ∈
          frontier (range (manifoldModel (n + 1))) ↔
      (closedModel n).prod (𝓡∂ 1) (chartAt (ModelProd (Fin n → ℝ) (EuclideanHalfSpace 1)) p p) ∈
        frontier (range ((closedModel n).prod (𝓡∂ 1)))
    rw [range_manifoldModel_succ, manifoldModel_halfSpaceProdHomeomorph]
    have h := (vectorProdLinearEquiv n).toHomeomorph.image_frontier
      (range ((closedModel n).prod (𝓡∂ 1)))
    change vectorProdLinearEquiv n '' _ = frontier (vectorProdLinearEquiv n '' _) at h
    rw [← h]
    exact (vectorProdLinearEquiv n).injective.mem_set_image
  rw [h, boundary_product]
  exact ⟨fun h => h.2, fun h => ⟨mem_univ _, h⟩⟩

theorem isImmersionAt_of_normalForm {N Y : Type u} [TopologicalSpace N]
    [ChartedSpace (Fin n → ℝ) N] [TopologicalSpace Y] [ChartedSpace (ManifoldHalfSpace (n + 1)) Y]
    {f : N → Y} {x : N} (hf : ContinuousAt f x)
    (φ : OpenPartialHomeomorph N (Fin n → ℝ))
    (ψ : OpenPartialHomeomorph Y (ManifoldHalfSpace (n + 1)))
    (hx : x ∈ φ.source) (hfx : f x ∈ ψ.source)
    (hφ : φ ∈ IsManifold.maximalAtlas (closedModel n) ∞ N)
    (hψ : ψ ∈ IsManifold.maximalAtlas (manifoldModel (n + 1)) ∞ Y)
    (h : ∀ w ∈ φ.target, (ψ (f (φ.symm w))).1 = Fin.cons 0 w) :
    Manifold.IsImmersionAtOfComplement ℝ (closedModel n) (manifoldModel (n + 1)) ∞ f x := by
  refine Manifold.IsImmersionAtOfComplement.mk_of_continuousAt hf
    ((ContinuousLinearEquiv.prodComm ℝ (Fin n → ℝ) ℝ).trans
      (LinearEquiv.toContinuousLinearEquiv (Fin.consLinearEquiv ℝ fun _ : Fin (n + 1) => ℝ)))
    φ ψ hx hfx hφ hψ fun w hw => ?_
  have hw' : w ∈ φ.target := by simpa [OpenPartialHomeomorph.extend_target] using hw
  exact h w hw'

end HalfProduct

def angle (a b : ℝ) : ℝ :=
  Real.pi / 2 - Complex.arg ⟨a, b⟩

theorem angle_mem {a b : ℝ} (ha : 0 ≤ a) : angle a b ∈ Icc 0 Real.pi := by
  have h := Complex.abs_arg_le_pi_div_two_iff.2 (show 0 ≤ (⟨a, b⟩ : ℂ).re from ha)
  rw [abs_le] at h
  unfold angle
  constructor <;> linarith [h.1, h.2, Real.pi_pos]

theorem norm_mul_sin_cos_angle (a b : ℝ) :
    √(a ^ 2 + b ^ 2) * Real.sin (angle a b) = a ∧
      √(a ^ 2 + b ^ 2) * Real.cos (angle a b) = b := by
  have h : ‖(⟨a, b⟩ : ℂ)‖ = √(a ^ 2 + b ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_mk]
    congr 1
    ring
  unfold angle
  rw [Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub, ← h]
  exact ⟨Complex.norm_mul_cos_arg _, Complex.norm_mul_sin_arg _⟩

theorem angle_polar {r θ : ℝ} (hr : 0 < r) (hθ : θ ∈ Icc 0 Real.pi) :
    angle (r * Real.sin θ) (r * Real.cos θ) = θ := by
  have h : (⟨r * Real.sin θ, r * Real.cos θ⟩ : ℂ) =
      r * (Complex.cos (Real.pi / 2 - θ : ℝ) + Complex.sin (Real.pi / 2 - θ : ℝ) * Complex.I) := by
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_two_sub,
      Real.sin_pi_div_two_sub]
    refine Complex.ext ?_ ?_ <;> simp [Complex.mul_re, Complex.mul_im, Complex.sin_ofReal_re, Complex.cos_ofReal_re]
  unfold angle
  rw [h, Complex.arg_mul_cos_add_sin_mul_I hr]
  · ring
  · constructor <;> linarith [hθ.1, hθ.2, Real.pi_pos]

theorem contDiffAt_angle {a b : ℝ} (ha : 0 ≤ a) (h : a ≠ 0 ∨ b ≠ 0) :
    ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => angle p.1 p.2) (a, b) := by
  have hs : (⟨a, b⟩ : ℂ) ∈ Complex.slitPlane := by
    rcases ha.lt_or_eq with h' | h'
    · exact Or.inl h'
    · exact Or.inr (h.resolve_left (not_not.2 h'.symm))
  have h₁ : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => (⟨p.1, p.2⟩ : ℂ)) (a, b) := by
    have e : (fun p : ℝ × ℝ => (⟨p.1, p.2⟩ : ℂ)) = Complex.equivRealProdCLM.symm := rfl
    rw [e]
    exact Complex.equivRealProdCLM.symm.contDiff.contDiffAt
  have h₂ : ContDiffAt ℝ ∞ Complex.log (⟨a, b⟩ : ℂ) :=
    (Complex.contDiffAt_log hs).restrict_scalars ℝ
  have h₃ : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => (Complex.log ⟨p.1, p.2⟩).im) (a, b) :=
    Complex.imCLM.contDiff.contDiffAt.comp _ (ContDiffAt.comp (g := Complex.log)
      (f := fun p : ℝ × ℝ => (⟨p.1, p.2⟩ : ℂ)) (a, b) h₂ h₁)
  have h₄ : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => Real.pi / 2 - (Complex.log ⟨p.1, p.2⟩).im)
      (a, b) := contDiffAt_const.sub h₃
  refine h₄.congr_of_eventuallyEq (Filter.Eventually.of_forall fun p => ?_)
  change Real.pi / 2 - Complex.arg ⟨p.1, p.2⟩ = Real.pi / 2 - (Complex.log ⟨p.1, p.2⟩).im
  rw [Complex.log_im]

section Bound

variable {M : OrientedHomotopySphere.{u} n}
  (e : OpenPartialHomeomorph (Fin n → ℝ) M.space)

def inner : Set M.space :=
  e '' {x | coordinateNorm x < 1}

def rim : Set M.space :=
  e '' {x | coordinateNorm x = 1}

def neckRetraction (y : M.space) : M.space :=
  haveI := Classical.dec (y ∈ inner e)
  if y ∈ inner e then e ((coordinateNorm (e.symm y))⁻¹ • e.symm y) else y

def neckHeight (y : M.space) : ℝ :=
  haveI := Classical.dec (y ∈ inner e)
  if y ∈ inner e then 2 * coordinateNorm (e.symm y) - 1 else 1

def rotationSpace : Set (M.space × (ℝ × ℝ)) :=
  {w | 0 ≤ w.2.1 ∧ ((w.1 ∉ inner e ∧ w.2.1 ^ 2 + w.2.2 ^ 2 = 1) ∨
    (w.1 ∈ rim e ∧ w.2.1 ^ 2 + w.2.2 ^ 2 ≤ 1))}

end Bound

theorem exists_contractible_bound_of_discs (hn : 5 ≤ n) (M : OrientedHomotopySphere.{u} n)
    (e : OpenPartialHomeomorph (Fin n → ℝ) M.space)
    (hsrc : e.source = {x | coordinateNorm x < 2})
    (hesm : ContMDiffOn (closedModel n) (closedModel n) ∞ e e.source)
    (hesymm : ContMDiffOn (closedModel n) (closedModel n) ∞ e.symm e.target)
    (d : openUnitBall n → M.space) (hd : ∀ z, d z = e ((discCoords n).symm z.1))
    (P : OrientedHomotopySphere.{u} n) (c : ConnectedSum M M.neg P)
    (hc₁ : c.disc₁ = d) (hc₂ : c.disc₂ = d) :
    ∃ (V : CompactManifold.{u} (manifoldModel (n + 1)))
      (_ : BoundaryParametrization P.toCompactManifold V), ContractibleSpace V := by
  have hsph : ∀ x : Fin n → ℝ, coordinateNorm x ≤ 1 → x ∈ e.source := fun x hx => by
    rw [hsrc]
    exact lt_of_le_of_lt hx one_lt_two
  have hinner : IsOpen (inner e) := by
    refine e.isOpen_image_of_subset_source
      (isOpen_lt continuous_coordinateNorm continuous_const) fun x hx => ?_
    exact hsph x (le_of_lt hx)
  have hcompact : ∀ r : ℝ, r < 2 → IsCompact (e '' {x | coordinateNorm x ≤ r}) := fun r hr => by
    have h : IsCompact {x : Fin n → ℝ | coordinateNorm x ≤ r} := by
      have e' : {x : Fin n → ℝ | coordinateNorm x ≤ r} =
          (discCoords n).symm '' closedBall 0 r := by
        ext x
        rw [mem_ofPred_eq, coordinateNorm_eq_norm]
        constructor
        · intro hx
          exact ⟨discCoords n x, mem_closedBall_zero_iff.2 hx, (discCoords n).symm_apply_apply x⟩
        · rintro ⟨v, hv, rfl⟩
          rw [(discCoords n).apply_symm_apply]
          exact mem_closedBall_zero_iff.1 hv
      rw [e']
      exact (isCompact_closedBall _ _).image (discCoords n).symm.continuous
    refine h.image_of_continuousOn (e.continuousOn.mono fun x hx => ?_)
    rw [hsrc]
    exact lt_of_le_of_lt hx hr
  have hrim : IsClosed (rim e) := by
    have h : IsCompact {x : Fin n → ℝ | coordinateNorm x = 1} := by
      have e' : {x : Fin n → ℝ | coordinateNorm x = 1} =
          (discCoords n).symm '' sphere 0 1 := by
        ext x
        rw [mem_ofPred_eq, coordinateNorm_eq_norm]
        constructor
        · intro hx
          exact ⟨discCoords n x, mem_sphere_zero_iff_norm.2 hx, (discCoords n).symm_apply_apply x⟩
        · rintro ⟨v, hv, rfl⟩
          rw [(discCoords n).apply_symm_apply]
          exact mem_sphere_zero_iff_norm.1 hv
      rw [e']
      exact (isCompact_sphere _ _).image (discCoords n).symm.continuous
    exact (h.image_of_continuousOn (e.continuousOn.mono fun x hx => hsph x (le_of_eq hx))).isClosed
  have hmeminner : ∀ x ∈ e.source, (e x ∈ inner e ↔ coordinateNorm x < 1) := fun x hx => by
    constructor
    · rintro ⟨x', hx', h⟩
      rw [← e.injOn (hsph x' (le_of_lt hx')) hx h]
      exact hx'
    · exact fun h => mem_image_of_mem e h
  have hR_in : ∀ x ∈ e.source, coordinateNorm x ≤ 1 →
      neckRetraction e (e x) = e ((coordinateNorm x)⁻¹ • x) := fun x hx h => by
    classical
    rcases h.lt_or_eq with h' | h'
    · rw [neckRetraction, ite_eq_left ((hmeminner x hx).2 h'), e.left_inv hx]
    · rw [neckRetraction, ite_eq_right (fun hc => h'.not_lt ((hmeminner x hx).1 hc)), h', inv_one,
        one_smul]
  have hρ_in : ∀ x ∈ e.source, coordinateNorm x ≤ 1 →
      neckHeight e (e x) = 2 * coordinateNorm x - 1 := fun x hx h => by
    classical
    rcases h.lt_or_eq with h' | h'
    · rw [neckHeight, ite_eq_left ((hmeminner x hx).2 h'), e.left_inv hx]
    · rw [neckHeight, ite_eq_right (fun hc => h'.not_lt ((hmeminner x hx).1 hc)), h']
      norm_num
  have hR_out : ∀ y ∉ inner e, neckRetraction e y = y ∧ neckHeight e y = 1 := fun y hy => by
    classical
    exact ⟨ite_eq_right hy, ite_eq_right hy⟩
  have hunit : ∀ x : Fin n → ℝ, x ≠ 0 → coordinateNorm ((coordinateNorm x)⁻¹ • x) = 1 :=
    fun x hx => by
    have h := coordinateNorm_pos hx
    rw [coordinateNorm_smul (inv_nonneg.2 h.le), inv_mul_cancel₀ h.ne']
  have h0src : (0 : Fin n → ℝ) ∈ e.source := by
    refine hsph 0 ?_
    rw [coordinateNorm_zero]
    exact zero_le_one
  have hne0 : ∀ x ∈ e.source, e x ≠ e 0 → x ≠ 0 := fun x _ h h' => h (h' ▸ rfl)
  set X := rotationSpace e with hX
  have hXc : IsCompact X := by
    have h₁ : IsClosed X := by
      have e₁ : X = {w : M.space × (ℝ × ℝ) | 0 ≤ w.2.1} ∩
          (((Prod.fst ⁻¹' (inner e)ᶜ) ∩ {w | w.2.1 ^ 2 + w.2.2 ^ 2 = 1}) ∪
            ((Prod.fst ⁻¹' rim e) ∩ {w | w.2.1 ^ 2 + w.2.2 ^ 2 ≤ 1})) := rfl
      rw [e₁]
      have hq : Continuous fun w : M.space × (ℝ × ℝ) => w.2.1 ^ 2 + w.2.2 ^ 2 := by fun_prop
      refine (isClosed_le continuous_const (by fun_prop)).inter
        (((hinner.isClosed_compl.preimage continuous_fst).inter
          (isClosed_eq hq continuous_const)).union
          ((hrim.preimage continuous_fst).inter (isClosed_le hq continuous_const)))
    refine (isCompact_univ.prod ((isCompact_Icc (a := (-1 : ℝ)) (b := 1)).prod
      (isCompact_Icc (a := (-1 : ℝ)) (b := 1)))).of_isClosed_subset h₁ fun w hw => ?_
    have h : w.2.1 ^ 2 + w.2.2 ^ 2 ≤ 1 := by
      rcases hw.2 with h | h
      exacts [h.2.le, h.2]
    refine ⟨mem_univ _, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> nlinarith
  have : CompactSpace X := isCompact_iff_compactSpace.1 hXc
  have : SecondCountableTopology M.space := M.toClosedOrientedManifold.secondCountable
  set CA : Opens M.space :=
    ⟨(e '' {x | coordinateNorm x ≤ 1 / 2})ᶜ,
      (hcompact _ (by norm_num)).isClosed.isOpen_compl⟩ with hCA
  have hCAx : ∀ x ∈ e.source, (e x ∈ CA ↔ 1 / 2 < coordinateNorm x) := fun x hx => by
    change e x ∉ e '' {x | coordinateNorm x ≤ 1 / 2} ↔ _
    constructor
    · intro h
      exact lt_of_not_ge fun hc => h (mem_image_of_mem e hc)
    · rintro h ⟨x', hx', h'⟩
      have hx's : x' ∈ e.source := hsph x' (hx'.trans (by norm_num))
      rw [e.injOn hx's hx h'] at hx'
      exact h.not_ge hx'
  have hCAρ : ∀ y ∈ CA, 0 < neckHeight e y ∧ neckHeight e y ≤ 1 := fun y hy => by
    by_cases h : y ∈ inner e
    · obtain ⟨x, hx, rfl⟩ := h
      have hxs := hsph x (le_of_lt hx)
      have h2 := (hCAx x hxs).1 hy
      rw [hρ_in x hxs (le_of_lt hx)]
      have h3 : coordinateNorm x < 1 := hx
      exact ⟨by linarith, by linarith⟩
    · rw [(hR_out y h).2]
      norm_num
  have hcos : ∀ s : I, 0 ≤ Real.sin (Real.pi * s) := fun s =>
    Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le s.2.1)
      (mul_le_of_le_one_right Real.pi_pos.le s.2.2)
  have hsq : ∀ (r θ : ℝ), (r * Real.sin θ) ^ 2 + (r * Real.cos θ) ^ 2 = r ^ 2 := fun r θ => by
    linear_combination r ^ 2 * Real.sin_sq_add_cos_sq θ
  have hAmem : ∀ y ∈ CA, ∀ s : I, (neckRetraction e y,
      (neckHeight e y * Real.sin (Real.pi * s), neckHeight e y * Real.cos (Real.pi * s))) ∈ X := by
    intro y hy s
    have hρ := hCAρ y hy
    refine ⟨mul_nonneg hρ.1.le (hcos s), ?_⟩
    by_cases h : y ∈ inner e
    · obtain ⟨x, hx, rfl⟩ := h
      have hxs := hsph x (le_of_lt hx)
      have h2 := (hCAx x hxs).1 hy
      have hx0 : x ≠ 0 := fun h0 => by
        rw [h0, coordinateNorm_zero] at h2
        norm_num at h2
      refine Or.inr ⟨?_, ?_⟩
      · rw [hR_in x hxs (le_of_lt hx)]
        exact mem_image_of_mem e (hunit x hx0)
      · rw [hsq]
        exact pow_le_one₀ hρ.1.le hρ.2
    · refine Or.inl ⟨by rwa [(hR_out y h).1], ?_⟩
      rw [hsq, (hR_out y h).2, one_pow]
  set φA : CA × I → X := fun a => ⟨_, hAmem a.1.1 a.1.2 a.2⟩ with hφA
  set CB : Opens ((Fin n → ℝ) × I) :=
    ⟨{v | 0 < coordinateNorm v.1 ∧ (coordinateNorm v.1 - 2) ^ 2 + (v.2 : ℝ) ^ 2 < 1}, by
      have h₁ : Continuous fun v : (Fin n → ℝ) × I => coordinateNorm v.1 :=
        continuous_coordinateNorm.comp continuous_fst
      exact (isOpen_lt continuous_const h₁).inter (isOpen_lt
        (((h₁.sub continuous_const).pow 2).add
          ((continuous_subtype_val.comp continuous_snd).pow 2)) continuous_const)⟩ with hCB
  have hCBv : ∀ v : CB, v.1.1 ≠ 0 := fun v h => by
    have h₁ := v.2.1
    rw [h, coordinateNorm_zero] at h₁
    exact lt_irrefl _ h₁
  have hBmem : ∀ v : CB, (e ((coordinateNorm v.1.1)⁻¹ • v.1.1),
      ((v.1.2 : ℝ), coordinateNorm v.1.1 - 2)) ∈ X := by
    intro v
    have h₁ : (v.1.2 : ℝ) ^ 2 + (coordinateNorm v.1.1 - 2) ^ 2 < 1 := by
      rw [add_comm]
      exact v.2.2
    exact ⟨v.1.2.2.1, Or.inr ⟨mem_image_of_mem e (hunit _ (hCBv v)), h₁.le⟩⟩
  set φB : CB → X := fun v => ⟨_, hBmem v⟩ with hφB
  have hXsq : ∀ w : X, 0 ≤ w.1.2.1 ∧ w.1.2.1 ^ 2 + w.1.2.2 ^ 2 ≤ 1 := fun w => by
    refine ⟨w.2.1, ?_⟩
    rcases w.2.2 with h | h
    exacts [h.2.le, h.2]
  have hXz : ∀ w : X, w.1.1 ∉ inner e := fun w h => by
    rcases w.2.2 with h' | h'
    · exact h'.1 h
    · obtain ⟨x, hx, hxw⟩ := h'.1
      rw [← hxw, hmeminner x (hsph x (le_of_eq hx))] at h
      exact h.ne hx
  have hXrim : ∀ w : X, w.1.2.1 ^ 2 + w.1.2.2 ^ 2 < 1 → w.1.1 ∈ rim e := fun w h => by
    rcases w.2.2 with h' | h'
    · exact absurd h'.2 h.ne
    · exact h'.1
  have hrimx : ∀ y ∈ rim e, y ∈ e.target ∧ coordinateNorm (e.symm y) = 1 := by
    rintro _ ⟨x, hx, rfl⟩
    have hxs := hsph x (le_of_eq hx)
    exact ⟨e.map_source hxs, by rw [e.left_inv hxs]; exact hx⟩
  set height : X → ℝ := fun w => √(w.1.2.1 ^ 2 + w.1.2.2 ^ 2) with hheight
  have hheightc : Continuous height := by
    rw [hheight]
    fun_prop
  have hheight1 : ∀ w : X, height w ≤ 1 := fun w => by
    rw [hheight]
    exact Real.sqrt_le_one.2 (hXsq w).2
  have hφAp : ∀ a : CA × I, height (φA a) = neckHeight e a.1.1 := fun a => by
    change √((neckHeight e a.1.1 * Real.sin (Real.pi * a.2)) ^ 2 +
      (neckHeight e a.1.1 * Real.cos (Real.pi * a.2)) ^ 2) = _
    rw [hsq, Real.sqrt_sq (hCAρ a.1.1 a.1.2).1.le]
  set back : X → M.space := fun w =>
    haveI := Classical.dec (w.1.1 ∈ e.target)
    if w.1.1 ∈ e.target then e (((1 + height w) / 2) • e.symm w.1.1) else w.1.1 with hback
  have hback_far : ∀ w : X, w.1.1 ∉ e '' {x | coordinateNorm x ≤ 1} → back w = w.1.1 := by
    intro w hw
    classical
    by_cases ht : w.1.1 ∈ e.target
    swap
    · exact ite_eq_right ht
    have h1 : height w = 1 := by
      rcases w.2.2 with h | h
      · rw [hheight]
        change √(w.1.2.1 ^ 2 + w.1.2.2 ^ 2) = 1
        rw [h.2, Real.sqrt_one]
      · obtain ⟨x, hx, hxw⟩ := h.1
        exact absurd ⟨x, le_of_eq hx, hxw⟩ hw
    change (if w.1.1 ∈ e.target then e (((1 + height w) / 2) • e.symm w.1.1) else w.1.1) = _
    rw [ite_eq_left ht, h1]
    norm_num
    exact e.right_inv ht
  have hback_near : ∀ w : X, w.1.1 ∈ e.target →
      back w = e (((1 + height w) / 2) • e.symm w.1.1) := fun w hw => by
    classical
    exact ite_eq_left hw
  have hbackc : Continuous back := by
    refine continuous_iff_continuousAt.2 fun w => ?_
    have hw1 : Continuous fun w : X => w.1.1 := continuous_fst.comp continuous_subtype_val
    by_cases ht : w.1.1 ∈ e.target
    · have hev : ∀ᶠ w' in 𝓝 w, w'.1.1 ∈ e.target :=
        hw1.continuousAt.preimage_mem_nhds (e.open_target.mem_nhds ht)
      have hsc : ContinuousAt (fun w' : X => ((1 + height w') / 2) • e.symm w'.1.1) w := by
        have h₅ : ContinuousAt (fun w' : X => (1 + height w') / 2) w :=
          ((continuous_const.add hheightc).div_const 2).continuousAt
        have h₆ : ContinuousAt (fun w' : X => e.symm w'.1.1) w :=
          ContinuousAt.comp (g := e.symm) (f := fun w' : X => w'.1.1) (e.continuousAt_symm ht)
            hw1.continuousAt
        exact h₅.smul h₆
      have hmem : ((1 + height w) / 2) • e.symm w.1.1 ∈ e.source := by
        rw [hsrc]
        have h1 := e.map_target ht
        rw [hsrc] at h1
        have h2 : 0 ≤ height w := Real.sqrt_nonneg _
        change coordinateNorm _ < 2
        rw [coordinateNorm_smul (by linarith)]
        have h3 : coordinateNorm (e.symm w.1.1) < 2 := h1
        nlinarith [hheight1 w, coordinateNorm_nonneg (e.symm w.1.1)]
      refine (ContinuousAt.comp (g := e) (f := fun w' : X => ((1 + height w') / 2) • e.symm w'.1.1)
        (e.continuousAt hmem) hsc).congr_of_eventuallyEq ?_
      filter_upwards [hev] with w' hw'
      exact hback_near w' hw'
    · have hfar : w.1.1 ∉ e '' {x | coordinateNorm x ≤ 1} := fun ⟨x, hx, h⟩ =>
        ht (h ▸ e.map_source (hsph x hx))
      refine hw1.continuousAt.congr_of_eventuallyEq ?_
      filter_upwards [hw1.continuousAt.preimage_mem_nhds
        ((hcompact 1 one_lt_two).isClosed.isOpen_compl.mem_nhds hfar)] with w' hw'
      exact hback_far w' hw'
  have hcont : ∀ y, y ≠ e 0 →
      ContinuousAt (neckRetraction e) y ∧ ContinuousAt (neckHeight e) y := by
    intro y hy
    by_cases ht : y ∈ e.target
    · set x := e.symm y with hx
      have hxs : x ∈ e.source := e.map_target ht
      have hyx : y = e x := (e.right_inv ht).symm
      have hx2 : 0 < coordinateNorm x := coordinateNorm_pos fun h => hy (by rw [hyx, h])
      have hsc : ContinuousAt (fun y' => coordinateNorm (e.symm y')) y :=
        continuous_coordinateNorm.continuousAt.comp (e.continuousAt_symm ht)
      have hev : ∀ᶠ y' in 𝓝 y, y' ∈ e.target ∧ 0 < coordinateNorm (e.symm y') :=
        (e.open_target.eventually_mem ht).and
          (hsc.tendsto.eventually_const_lt hx2)
      have hm : ∀ y', y' ∈ e.target → 0 < coordinateNorm (e.symm y') →
          neckRetraction e y' =
              e (max 1 (coordinateNorm (e.symm y'))⁻¹ • e.symm y') ∧
            neckHeight e y' = 2 * min 1 (coordinateNorm (e.symm y')) - 1 := by
        intro y' ht' h'
        have hxs' := e.map_target ht'
        have hy' : y' = e (e.symm y') := (e.right_inv ht').symm
        have hpos : 0 < coordinateNorm (e.symm y') := h'
        rcases le_or_gt (coordinateNorm (e.symm y')) 1 with h1 | h1
        · rw [min_eq_right h1, max_eq_right ((one_le_inv₀ hpos).2 h1)]
          constructor
          · conv_lhs => rw [hy', hR_in _ hxs' h1]
          · conv_lhs => rw [hy', hρ_in _ hxs' h1]
        · have hout : y' ∉ inner e := by
            rw [hy', hmeminner _ hxs']
            exact not_lt.2 h1.le
          rw [min_eq_left h1.le, max_eq_left (inv_le_one_of_one_le₀ h1.le), one_smul, ← hy']
          exact ⟨(hR_out _ hout).1, by rw [(hR_out _ hout).2]; norm_num⟩
      have hne : coordinateNorm x ≠ 0 := hx2.ne'
      constructor
      · have hmem : max 1 (coordinateNorm x)⁻¹ • x ∈ e.source := by
          have h1 := hxs
          rw [hsrc] at h1 ⊢
          change coordinateNorm _ < 2
          rw [coordinateNorm_smul (le_trans zero_le_one (le_max_left _ _))]
          rcases le_or_gt (coordinateNorm x) 1 with h2 | h2
          · rw [max_eq_right ((one_le_inv₀ hx2).2 h2),
              inv_mul_cancel₀ hne]
            exact one_lt_two
          · rw [max_eq_left (inv_le_one_of_one_le₀ h2.le), one_mul]
            exact h1
        have hc : ContinuousAt (fun y' => max 1 (coordinateNorm (e.symm y'))⁻¹ • e.symm y')
            y :=
          (continuousAt_const.max (hsc.inv₀ hne)).smul (e.continuousAt_symm ht)
        refine (ContinuousAt.comp (g := e) (f := fun y' =>
          max 1 (coordinateNorm (e.symm y'))⁻¹ • e.symm y') (e.continuousAt hmem)
          hc).congr_of_eventuallyEq ?_
        filter_upwards [hev] with y' hy'
        exact (hm y' hy'.1 hy'.2).1
      · have h₅ : ContinuousAt (fun y' => 2 * min 1 (coordinateNorm (e.symm y')) - 1) y :=
          ((continuousAt_const.min hsc).const_mul 2).sub continuousAt_const
        refine h₅.congr_of_eventuallyEq ?_
        filter_upwards [hev] with y' hy'
        exact (hm y' hy'.1 hy'.2).2
    · have hfar : y ∉ e '' {x | coordinateNorm x ≤ 1} := fun ⟨x, hx, h⟩ =>
        ht (h ▸ e.map_source (hsph x hx))
      have hev := (hcompact 1 one_lt_two).isClosed.isOpen_compl.eventually_mem hfar
      have hout : ∀ y' ∉ e '' {x | coordinateNorm x ≤ 1}, y' ∉ inner e := fun y' h ⟨x, hx, h'⟩ =>
        h ⟨x, show coordinateNorm x ≤ 1 from le_of_lt (show coordinateNorm x < 1 from hx), h'⟩
      constructor
      · refine continuousAt_id.congr_of_eventuallyEq ?_
        filter_upwards [hev] with y' hy'
        exact (hR_out _ (hout _ hy')).1
      · refine (continuousAt_const (y := (1 : ℝ))).congr_of_eventuallyEq ?_
        filter_upwards [hev] with y' hy'
        exact (hR_out _ (hout _ hy')).2
  have hbackA : ∀ a : CA × I, back (φA a) = a.1.1 := by
    intro a
    have hρ := hCAρ a.1.1 a.1.2
    by_cases h : a.1.1 ∈ inner e
    · obtain ⟨x, hx, hxa⟩ := h
      have hxs := hsph x (le_of_lt hx)
      have h2 := (hCAx x hxs).1 (hxa ▸ a.1.2)
      have hx0 : x ≠ 0 := fun h0 => by
        rw [h0, coordinateNorm_zero] at h2
        norm_num at h2
      have hfst : (φA a).1.1 = e ((coordinateNorm x)⁻¹ • x) := by
        change neckRetraction e a.1.1 = _
        rw [← hxa, hR_in x hxs (le_of_lt hx)]
      have hus : (coordinateNorm x)⁻¹ • x ∈ e.source := hsph _ (le_of_eq (hunit x hx0))
      rw [hback_near _ (hfst ▸ e.map_source hus), hfst, e.left_inv hus, hφAp, ← hxa,
        hρ_in x hxs (le_of_lt hx), smul_smul]
      have h3 := coordinateNorm_pos hx0
      have h4 : (1 + (2 * coordinateNorm x - 1)) / 2 * (coordinateNorm x)⁻¹ = 1 := by
        field_simp
        ring
      rw [h4, one_smul]
    · have hfst : (φA a).1.1 = a.1.1 := (hR_out _ h).1
      have h1 : height (φA a) = 1 := by rw [hφAp]; exact (hR_out _ h).2
      by_cases ht : a.1.1 ∈ e.target
      · rw [hback_near _ (hfst.symm ▸ ht), hfst, h1]
        norm_num
        exact e.right_inv ht
      · rw [← hfst]
        refine hback_far _ fun ⟨x, hx, h'⟩ => ht ?_
        rw [← hfst, ← h']
        exact e.map_source (hsph x hx)
  set turn : X → ℝ := fun w => angle w.1.2.1 w.1.2.2 / Real.pi with hturn
  have hturnmem : ∀ w : X, turn w ∈ Icc (0 : ℝ) 1 := fun w => by
    have h := angle_mem (b := w.1.2.2) (hXsq w).1
    exact ⟨div_nonneg h.1 Real.pi_pos.le, (div_le_one Real.pi_pos).2 h.2⟩
  set OA : Set X := {w | w.1.2 ≠ 0} with hOA
  have hOAo : IsOpen OA :=
    isOpen_ne.preimage (continuous_snd.comp continuous_subtype_val)
  have hOAne : ∀ w ∈ OA, w.1.2.1 ≠ 0 ∨ w.1.2.2 ≠ 0 := fun w hw => by
    by_contra h
    rw [not_or, not_not, not_not] at h
    exact hw (Prod.ext h.1 h.2)
  have hheightpos : ∀ w ∈ OA, 0 < height w := fun w hw => by
    refine Real.sqrt_pos.2 ?_
    rcases hOAne w hw with h | h
    · exact add_pos_of_pos_of_nonneg (by positivity) (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (by positivity)
  have hturnc : ContinuousOn turn OA := fun w hw => by
    have h := (contDiffAt_angle (hXsq w).1 (hOAne w hw)).continuousAt
    have h₂ : ContinuousAt (fun w' : X => w'.1.2) w :=
      (continuous_snd.comp continuous_subtype_val).continuousAt
    exact ((ContinuousAt.comp (g := fun p : ℝ × ℝ => angle p.1 p.2)
      (f := fun w' : X => w'.1.2) h h₂).div_const _).continuousWithinAt
  have hφAOA : ∀ a, φA a ∈ OA := fun a h => by
    have h₁ : height (φA a) = 0 := by
      rw [hheight]
      change √((φA a).1.2.1 ^ 2 + (φA a).1.2.2 ^ 2) = 0
      rw [h]
      simp
    rw [hφAp] at h₁
    exact (hCAρ _ a.1.2).1.ne' h₁
  have hturnA : ∀ a : CA × I, turn (φA a) = a.2 := fun a => by
    have h := angle_polar (hCAρ _ a.1.2).1
      (show Real.pi * (a.2 : ℝ) ∈ Icc 0 Real.pi from
        ⟨mul_nonneg Real.pi_pos.le a.2.2.1, mul_le_of_le_one_right Real.pi_pos.le a.2.2.2⟩)
    change angle _ _ / Real.pi = _
    rw [h]
    field_simp
  have hbackCA : ∀ w ∈ OA, back w ∈ CA ∧ neckRetraction e (back w) = w.1.1 ∧
      neckHeight e (back w) = height w := by
    intro w hw
    have hpos := hheightpos w hw
    by_cases ht : w.1.1 ∈ e.target
    · set x := e.symm w.1.1 with hx
      have hxs : x ∈ e.source := e.map_target ht
      have hwx : w.1.1 = e x := (e.right_inv ht).symm
      have hx1 : 1 ≤ coordinateNorm x := by
        refine le_of_not_gt fun h => hXz w ?_
        rw [hwx]
        exact mem_image_of_mem e h
      rcases hx1.lt_or_eq with h1 | h1
      · have hfar : w.1.1 ∉ e '' {x | coordinateNorm x ≤ 1} := fun ⟨x', hx', h⟩ => by
          have := e.injOn (hsph x' hx') hxs (h.trans hwx)
          exact h1.not_ge (this ▸ hx')
        have hh : height w = 1 := by
          rcases w.2.2 with h | h
          · change √(w.1.2.1 ^ 2 + w.1.2.2 ^ 2) = 1
            rw [h.2, Real.sqrt_one]
          · exact absurd (hrimx _ h.1).2 h1.ne'
        rw [hback_far w hfar, hh]
        refine ⟨fun ⟨x', hx', h⟩ => hfar ⟨x', hx'.trans (show (1 / 2 : ℝ) ≤ 1 by norm_num), h⟩,
          (hR_out _ (hXz w)).1, (hR_out _ (hXz w)).2⟩
      · have hy : ((1 + height w) / 2) • x ∈ e.source ∧
            coordinateNorm (((1 + height w) / 2) • x) = (1 + height w) / 2 := by
          have h2 : coordinateNorm (((1 + height w) / 2) • x) = (1 + height w) / 2 := by
            rw [coordinateNorm_smul (by linarith), ← h1, mul_one]
          refine ⟨hsph _ ?_, h2⟩
          rw [h2]
          linarith [hheight1 w]
        have hle : coordinateNorm (((1 + height w) / 2) • x) ≤ 1 := by
          rw [hy.2]
          linarith [hheight1 w]
        rw [hback_near w ht, ← hx]
        refine ⟨(hCAx _ hy.1).2 (by rw [hy.2]; linarith), ?_, ?_⟩
        · rw [hR_in _ hy.1 hle, hy.2, smul_smul, inv_mul_cancel₀ (by linarith), one_smul]
          exact hwx.symm
        · rw [hρ_in _ hy.1 hle, hy.2]
          ring
    · have hfar : w.1.1 ∉ e '' {x | coordinateNorm x ≤ 1} := fun ⟨x, hx, h⟩ =>
        ht (h ▸ e.map_source (hsph x hx))
      have hh : height w = 1 := by
        rcases w.2.2 with h | h
        · change √(w.1.2.1 ^ 2 + w.1.2.2 ^ 2) = 1
          rw [h.2, Real.sqrt_one]
        · exact absurd (hrimx _ h.1).1 ht
      rw [hback_far w hfar, hh]
      refine ⟨fun ⟨x', hx', h⟩ => hfar ⟨x', hx'.trans (show (1 / 2 : ℝ) ≤ 1 by norm_num), h⟩,
        (hR_out _ (hXz w)).1, (hR_out _ (hXz w)).2⟩
  have hφArec : ∀ w (hw : w ∈ OA), φA (⟨back w, (hbackCA w hw).1⟩, ⟨turn w, hturnmem w⟩) = w := by
    intro w hw
    obtain ⟨-, h₁, h₂⟩ := hbackCA w hw
    refine Subtype.ext (Prod.ext h₁ ?_)
    have h := norm_mul_sin_cos_angle w.1.2.1 w.1.2.2
    have e' : Real.pi * turn w = angle w.1.2.1 w.1.2.2 := by
      rw [hturn]
      field_simp
    change (neckHeight e (back w) * Real.sin (Real.pi * turn w),
      neckHeight e (back w) * Real.cos (Real.pi * turn w)) = w.1.2
    rw [h₂, e']
    exact Prod.ext h.1 h.2
  have hCAne : ∀ y ∈ CA, y ≠ e 0 := fun y hy h => by
    rw [h, hCAx 0 h0src, coordinateNorm_zero] at hy
    norm_num at hy
  have hφAc : Continuous φA := by
    have hR : ContinuousOn (neckRetraction e) CA ∧ ContinuousOn (neckHeight e) CA :=
      ⟨fun y hy => (hcont y (hCAne y hy)).1.continuousWithinAt,
        fun y hy => (hcont y (hCAne y hy)).2.continuousWithinAt⟩
    have h₁ : Continuous fun a : CA × I => (a.1 : M.space) :=
      continuous_subtype_val.comp continuous_fst
    have h₂ : Continuous fun a : CA × I => neckRetraction e a.1 :=
      hR.1.comp_continuous h₁ fun a => a.1.2
    have h₃ : Continuous fun a : CA × I => neckHeight e a.1 :=
      hR.2.comp_continuous h₁ fun a => a.1.2
    have h₄ : Continuous fun a : CA × I => Real.pi * (a.2 : ℝ) :=
      continuous_const.mul (continuous_subtype_val.comp continuous_snd)
    exact Continuous.subtype_mk (h₂.prodMk ((h₃.mul (Real.continuous_sin.comp h₄)).prodMk
      (h₃.mul (Real.continuous_cos.comp h₄)))) _
  have hφAe : IsOpenEmbedding φA := by
    refine IsOpenEmbedding.of_continuous_injective_isOpenMap hφAc (fun a a' h => ?_) fun U hU => ?_
    · have h₁ : a.1.1 = a'.1.1 := by rw [← hbackA a, h, hbackA a']
      have h₂ : (a.2 : ℝ) = a'.2 := by rw [← hturnA a, h, hturnA a']
      exact Prod.ext (Subtype.ext h₁) (Subtype.ext h₂)
    · set ψ : OA → CA × I := fun w =>
        (⟨back w.1, (hbackCA w.1 w.2).1⟩, ⟨turn w.1, hturnmem w.1⟩) with hψ
      have hψc : Continuous ψ := by
        refine Continuous.prodMk (Continuous.subtype_mk
          (hbackc.comp continuous_subtype_val) _) (Continuous.subtype_mk ?_ _)
        exact hturnc.comp_continuous continuous_subtype_val fun w => w.2
      have e' : φA '' U = Subtype.val '' (ψ ⁻¹' U) := by
        ext w
        constructor
        · rintro ⟨a, ha, rfl⟩
          have h : ψ ⟨φA a, hφAOA a⟩ = a :=
            Prod.ext (Subtype.ext (hbackA a)) (Subtype.ext (hturnA a))
          exact ⟨⟨φA a, hφAOA a⟩, by rw [mem_preimage, h]; exact ha, rfl⟩
        · rintro ⟨w, hw, rfl⟩
          exact ⟨ψ w, hw, hφArec w.1 w.2⟩
      rw [e']
      exact hOAo.isOpenMap_subtype_val _ (hU.preimage hψc)
  have hφBc : Continuous φB := by
    have h₁ : Continuous fun v : CB => coordinateNorm v.1.1 :=
      continuous_coordinateNorm.comp (continuous_fst.comp continuous_subtype_val)
    have h₂ : Continuous fun v : CB => (coordinateNorm v.1.1)⁻¹ • v.1.1 :=
      (h₁.inv₀ fun v => (coordinateNorm_pos (hCBv v)).ne').smul
        (continuous_fst.comp continuous_subtype_val)
    have h₃ : Continuous fun v : CB => e ((coordinateNorm v.1.1)⁻¹ • v.1.1) :=
      e.continuousOn.comp_continuous h₂ fun v => hsph _ (le_of_eq (hunit _ (hCBv v)))
    exact Continuous.subtype_mk (h₃.prodMk ((continuous_subtype_val.comp
      (continuous_snd.comp continuous_subtype_val)).prodMk (h₁.sub continuous_const))) _
  set OB : Set X := {w | w.1.2.1 ^ 2 + w.1.2.2 ^ 2 < 1} with hOB
  have hOBo : IsOpen OB := by
    have h : Continuous fun w : X => w.1.2.1 ^ 2 + w.1.2.2 ^ 2 := by fun_prop
    exact isOpen_lt h continuous_const
  have hOBp : ∀ w ∈ OB, -1 < w.1.2.2 := fun w hw => by
    have h : w.1.2.1 ^ 2 + w.1.2.2 ^ 2 < 1 := hw
    nlinarith [sq_nonneg w.1.2.1]
  have hOBI : ∀ w ∈ OB, w.1.2.1 ∈ Icc (0 : ℝ) 1 := fun w hw => by
    have h : w.1.2.1 ^ 2 + w.1.2.2 ^ 2 < 1 := hw
    exact ⟨(hXsq w).1, by nlinarith [sq_nonneg w.1.2.2, (hXsq w).1]⟩
  have hvB : ∀ w ∈ OB, coordinateNorm ((2 + w.1.2.2) • e.symm w.1.1) = 2 + w.1.2.2 := by
    intro w hw
    have h1 := (hrimx _ (hXrim w hw)).2
    have h2 := hOBp w hw
    rw [coordinateNorm_smul (by linarith), h1, mul_one]
  have hCBmem : ∀ w (hw : w ∈ OB),
      (((2 + w.1.2.2) • e.symm w.1.1, (⟨w.1.2.1, hOBI w hw⟩ : I)) : (Fin n → ℝ) × I) ∈ CB := by
    intro w hw
    have h2 := hOBp w hw
    refine ⟨?_, ?_⟩
    · change 0 < coordinateNorm ((2 + w.1.2.2) • e.symm w.1.1)
      rw [hvB w hw]
      linarith
    · change (coordinateNorm ((2 + w.1.2.2) • e.symm w.1.1) - 2) ^ 2 + w.1.2.1 ^ 2 < 1
      rw [hvB w hw, add_sub_cancel_left, add_comm]
      exact hw
  have hφBOB : ∀ v : CB, φB v ∈ OB := fun v => by
    change (v.1.2 : ℝ) ^ 2 + (coordinateNorm v.1.1 - 2) ^ 2 < 1
    rw [add_comm]
    exact v.2.2
  have hφBrec : ∀ w (hw : w ∈ OB), φB ⟨_, hCBmem w hw⟩ = w := by
    intro w hw
    have h1 := hrimx _ (hXrim w hw)
    have h2 := hOBp w hw
    have hv := hvB w hw
    refine Subtype.ext (Prod.ext ?_ (Prod.ext rfl ?_))
    · change e ((coordinateNorm ((2 + w.1.2.2) • e.symm w.1.1))⁻¹ •
        ((2 + w.1.2.2) • e.symm w.1.1)) = w.1.1
      rw [hv, smul_smul, inv_mul_cancel₀ (by linarith), one_smul]
      exact e.right_inv h1.1
    · change coordinateNorm ((2 + w.1.2.2) • e.symm w.1.1) - 2 = w.1.2.2
      rw [hv, add_sub_cancel_left]
  have hsymmB : ∀ v : CB, e.symm (φB v).1.1 = (coordinateNorm v.1.1)⁻¹ • v.1.1 := fun v =>
    e.left_inv (hsph _ (le_of_eq (hunit _ (hCBv v))))
  have hBrec : ∀ v : CB, (2 + (φB v).1.2.2) • e.symm (φB v).1.1 = v.1.1 := fun v => by
    rw [hsymmB]
    change (2 + (coordinateNorm v.1.1 - 2)) • _ = _
    rw [add_sub_cancel, smul_smul, mul_inv_cancel₀ (coordinateNorm_pos (hCBv v)).ne', one_smul]
  have hφBe : IsOpenEmbedding φB := by
    refine IsOpenEmbedding.of_continuous_injective_isOpenMap hφBc (fun v v' h => ?_) fun U hU => ?_
    · have h₁ : v.1.1 = v'.1.1 := by rw [← hBrec v, h, hBrec v']
      have h₂ : (v.1.2 : ℝ) = v'.1.2 := congrArg (fun w : X => w.1.2.1) h
      exact Subtype.ext (Prod.ext h₁ (Subtype.ext h₂))
    · set ψ : OB → CB := fun w => ⟨_, hCBmem w.1 w.2⟩ with hψ
      have hψc : Continuous ψ := by
        have c₁ : Continuous fun w : OB => w.1.1 :=
          continuous_subtype_val.comp continuous_subtype_val
        have cz : Continuous fun w : OB => w.1.1.1 := continuous_fst.comp c₁
        have c₂ : Continuous fun w : OB => w.1.1.2.1 :=
          continuous_fst.comp (continuous_snd.comp c₁)
        have c₃ : Continuous fun w : OB => w.1.1.2.2 :=
          continuous_snd.comp (continuous_snd.comp c₁)
        have cx : Continuous fun w : OB => e.symm w.1.1.1 :=
          e.continuousOn_symm.comp_continuous cz fun w => (hrimx _ (hXrim w.1 w.2)).1
        have cv : Continuous fun w : OB => (2 + w.1.1.2.2) • e.symm w.1.1.1 :=
          (continuous_const.add c₃).smul cx
        exact Continuous.subtype_mk (cv.prodMk (Continuous.subtype_mk c₂ _)) _
      have e' : φB '' U = Subtype.val '' (ψ ⁻¹' U) := by
        ext w
        constructor
        · rintro ⟨v, hv, rfl⟩
          have h : ψ ⟨φB v, hφBOB v⟩ = v :=
            Subtype.ext (Prod.ext (hBrec v) (Subtype.ext rfl))
          exact ⟨⟨φB v, hφBOB v⟩, by rw [mem_preimage, h]; exact hv, rfl⟩
        · rintro ⟨w, hw, rfl⟩
          exact ⟨ψ w, hw, hφBrec w.1 w.2⟩
      rw [e']
      exact hOBo.isOpenMap_subtype_val _ (hU.preimage hψc)
  let := productChartedSpaceHalfSpace (n := n) CA
  let := productChartedSpaceHalfSpace (n := n) (Fin n → ℝ)
  have := isManifold_productHalfSpace (n := n) CA
  have := isManifold_productHalfSpace (n := n) (Fin n → ℝ)
  have : Nonempty (ManifoldHalfSpace (n + 1)) := ⟨⟨0, fun _ _ => le_rfl⟩⟩
  set U := (CA × I) ⊕ CB with hU
  set π : U → X := Sum.elim φA φB with hπ
  have hπc : Continuous π := hφAc.sumElim hφBc
  have hπo : IsOpenMap π := isOpenMap_sumElim.2 ⟨hφAe.isOpenMap, hφBe.isOpenMap⟩
  have hπs : Surjective π := fun w => by
    by_cases h : w.1.2 = 0
    · have hw : w ∈ OB := by
        change w.1.2.1 ^ 2 + w.1.2.2 ^ 2 < 1
        rw [h]
        norm_num
      exact ⟨Sum.inr ⟨_, hCBmem w hw⟩, hφBrec w hw⟩
    · exact ⟨Sum.inl (⟨back w, (hbackCA w h).1⟩, ⟨turn w, hturnmem w⟩), hφArec w h⟩
  have hlocal : IsLocalHomeomorph π := by
    refine isLocalHomeomorph_iff_isOpenEmbedding_restrict.2 fun u => ?_
    have key : ∀ V : Set U, IsOpen V → u ∈ V → InjOn π V →
        ∃ V' ∈ 𝓝 u, IsOpenEmbedding (V'.domRestrict π) := fun V hV hu hinj =>
      ⟨V, hV.mem_nhds hu, IsOpenEmbedding.of_continuous_injective_isOpenMap
        (hπc.comp continuous_subtype_val) hinj.injective
        (hπo.comp hV.isOpenMap_subtype_val)⟩
    rcases u with a | v
    · refine key (range Sum.inl) isOpen_range_inl (mem_range_self a) ?_
      rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ h
      exact congrArg Sum.inl (hφAe.injective h)
    · refine key (range Sum.inr) isOpen_range_inr (mem_range_self v) ?_
      rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ h
      exact congrArg Sum.inr (hφBe.injective h)
  have hinnerx : ∀ y ∈ CA, y ∈ e.target → coordinateNorm (e.symm y) < 1 →
      1 / 2 < coordinateNorm (e.symm y) := fun y hy ht _ =>
    (hCAx _ (e.map_target ht)).1 (by rwa [e.right_inv ht])
  have htransAB : ∀ (a : CA × I) (v : CB), φA a = φB v →
      (∃ g : U → U, ContMDiffAt (manifoldModel (n + 1)) (manifoldModel (n + 1)) ∞ g (Sum.inl a) ∧
        g (Sum.inl a) = Sum.inr v ∧ ∀ᶠ u in 𝓝 (Sum.inl a : U), π (g u) = π u) ∧
      ∃ g : U → U, ContMDiffAt (manifoldModel (n + 1)) (manifoldModel (n + 1)) ∞ g (Sum.inr v) ∧
        g (Sum.inr v) = Sum.inl a ∧ ∀ᶠ u in 𝓝 (Sum.inr v : U), π (g u) = π u := by
    intro a v h
    have haOB : φA a ∈ OB := h ▸ hφBOB v
    have hvOA : φB v ∈ OA := h ▸ hφAOA a
    constructor
    · set G : CA × I → CB := fun a' =>
        haveI := Classical.dec (φA a' ∈ OB)
        if h' : φA a' ∈ OB then ⟨_, hCBmem _ h'⟩ else v with hG
      set g : U → U := fun u => Sum.inr (G (Sum.elim id (fun _ => a) u)) with hg
      have hev : ∀ᶠ a' in 𝓝 a, φA a' ∈ OB :=
        hφAc.continuousAt.preimage_mem_nhds (hOBo.mem_nhds haOB)
      have hGev : ∀ᶠ a' in 𝓝 a, ∀ h' : φA a' ∈ OB, G a' = ⟨_, hCBmem _ h'⟩ := by
        refine Eventually.of_forall fun a' h' => ?_
        classical
        exact dite_eq_left h'
      have hGa : G a = v := by
        rw [hGev.self_of_nhds haOB]
        refine Subtype.ext (Prod.ext ?_ (Subtype.ext ?_))
        · change (2 + (φA a).1.2.2) • e.symm (φA a).1.1 = v.1.1
          rw [h]
          exact hBrec v
        · change (φA a).1.2.1 = v.1.2
          rw [h]
      have hya : a.1.1 ∈ inner e := by
        refine by_contra fun hn' => ?_
        have h1 : height (φA a) = 1 := by rw [hφAp]; exact (hR_out _ hn').2
        have h2 : (φA a).1.2.1 ^ 2 + (φA a).1.2.2 ^ 2 < 1 := haOB
        rw [hheight] at h1
        exact h2.ne (by
          have := congrArg (fun t => t ^ 2) h1
          simp only [one_pow] at this
          rwa [Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))] at this)
      obtain ⟨x, hx, hxa⟩ := hya
      have hxs := hsph x (le_of_lt hx)
      have hat : a.1.1 ∈ e.target := hxa ▸ e.map_source hxs
      have hsa : e.symm a.1.1 = x := by
        rw [← hxa, e.left_inv hxs]
      have h12 : 1 / 2 < coordinateNorm x := (hCAx x hxs).1 (hxa ▸ a.1.2)
      have hx1 : coordinateNorm x < 1 := hx
      set F : CA × I → (Fin n → ℝ) × ℝ := fun a' =>
        ((2 + (2 * coordinateNorm (e.symm a'.1) - 1) * Real.cos (Real.pi * a'.2)) •
            ((coordinateNorm (e.symm a'.1))⁻¹ • e.symm a'.1),
          (2 * coordinateNorm (e.symm a'.1) - 1) * Real.sin (Real.pi * a'.2)) with hF
      have hsm : ContMDiffAt (manifoldModel (n + 1)) 𝓘(ℝ, Fin n → ℝ) ∞
          (fun a' : CA × I => e.symm a'.1) a ∧
          ContMDiffAt (manifoldModel (n + 1)) 𝓘(ℝ, ℝ) ∞ (fun a' : CA × I => (a'.2 : ℝ)) a := by
        have hid := (contMDiff_halfProduct (n := n) (M := CA)).2 a
        constructor
        · have h₁ : ContMDiffAt ((closedModel n).prod (𝓡∂ 1)) (closedModel n) ∞
              (fun a' : CA × I => (a'.1 : M.space)) a :=
            contMDiff_subtype_val.contMDiffAt.comp a contMDiffAt_fst
          have h₂ : ContMDiffAt (closedModel n) 𝓘(ℝ, Fin n → ℝ) ∞ e.symm (a.1 : M.space) :=
            hesymm.contMDiffAt (e.open_target.mem_nhds hat)
          exact ContMDiffAt.comp (g := fun a' : CA × I => e.symm a'.1) (f := id) a
            (h₂.comp a h₁) hid
        · have h₁ : ContMDiffAt ((closedModel n).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) ∞
              (fun a' : CA × I => (a'.2 : ℝ)) a := by
            have h₂ : ContMDiff (𝓡∂ 1) 𝓘(ℝ, ℝ) ∞ (fun t : I => (t : ℝ)) :=
              contMDiff_subtypeVal_Icc
            exact h₂.contMDiffAt.comp a contMDiffAt_snd
          exact ContMDiffAt.comp (g := fun a' : CA × I => (a'.2 : ℝ)) (f := id) a h₁ hid
      have hnorm : ContMDiffAt (manifoldModel (n + 1)) 𝓘(ℝ, ℝ) ∞
          (fun a' : CA × I => coordinateNorm (e.symm a'.1)) a := by
        have hx0 : e.symm a.1.1 ≠ 0 := by
          rw [hsa]
          intro h0
          rw [h0, coordinateNorm_zero] at h12
          norm_num at h12
        exact ContMDiffAt.comp (g := coordinateNorm) (f := fun a' : CA × I => e.symm a'.1) a
          (contDiffAt_coordinateNorm hx0).contMDiffAt hsm.1
      have hρs : ContMDiffAt (manifoldModel (n + 1)) 𝓘(ℝ, ℝ) ∞
          (fun a' : CA × I => 2 * coordinateNorm (e.symm a'.1) - 1) a := by
        have h₁ : ContDiff ℝ ∞ fun r : ℝ => 2 * r - 1 := by fun_prop
        exact h₁.contMDiff.contMDiffAt.comp a hnorm
      have hθs : ContMDiffAt (manifoldModel (n + 1)) 𝓘(ℝ, ℝ) ∞
          (fun a' : CA × I => Real.pi * (a'.2 : ℝ)) a := by
        have h₁ : ContDiff ℝ ∞ fun r : ℝ => Real.pi * r := by fun_prop
        exact h₁.contMDiff.contMDiffAt.comp a hsm.2
      have hF₁ : ContMDiffAt (manifoldModel (n + 1)) 𝓘(ℝ, Fin n → ℝ) ∞ (fun a' => (F a').1) a := by
        have h₁ : ContMDiffAt (manifoldModel (n + 1)) 𝓘(ℝ, ℝ) ∞ (fun a' : CA × I =>
            2 + (2 * coordinateNorm (e.symm a'.1) - 1) * Real.cos (Real.pi * a'.2)) a := by
          have h₂ : ContDiff ℝ ∞ fun q : ℝ × ℝ => 2 + q.1 * Real.cos q.2 := by fun_prop
          exact h₂.contMDiff.contMDiffAt.comp a (hρs.prodMk_space hθs)
        have h₃ : ContMDiffAt (manifoldModel (n + 1)) 𝓘(ℝ, Fin n → ℝ) ∞ (fun a' : CA × I =>
            (coordinateNorm (e.symm a'.1))⁻¹ • e.symm a'.1) a := by
          have h₄ : ContMDiffAt (manifoldModel (n + 1)) 𝓘(ℝ, ℝ) ∞
              (fun a' : CA × I => (coordinateNorm (e.symm a'.1))⁻¹) a := by
            refine (contDiffAt_inv ℝ ?_).contMDiffAt.comp a hnorm
            rw [hsa]
            linarith
          exact h₄.smul hsm.1
        exact h₁.smul h₃
      have hF₂ : ContMDiffAt (manifoldModel (n + 1)) 𝓘(ℝ, ℝ) ∞ (fun a' => (F a').2) a := by
        have h₂ : ContDiff ℝ ∞ fun q : ℝ × ℝ => q.1 * Real.sin q.2 := by fun_prop
        exact h₂.contMDiff.contMDiffAt.comp a (hρs.prodMk_space hθs)
      have hrange : ∀ᶠ a' in 𝓝 a, (F a').2 ∈ Icc (0 : ℝ) 1 := by
        have h₁ : ∀ᶠ a' : CA × I in 𝓝 a, a'.1.1 ∈ e.target ∧
            coordinateNorm (e.symm a'.1) < 1 := by
          have hc : ContinuousAt (fun a' : CA × I => coordinateNorm (e.symm a'.1)) a :=
            hnorm.continuousAt
          have hc' : Continuous fun a' : CA × I => (a'.1 : M.space) :=
            continuous_subtype_val.comp continuous_fst
          refine Filter.Eventually.and (hc'.continuousAt.preimage_mem_nhds
            (e.open_target.mem_nhds hat)) (hc.tendsto.eventually_lt_const ?_)
          rw [hsa]
          exact hx1
        filter_upwards [h₁] with a' ha'
        have h₂ := hinnerx _ a'.1.2 ha'.1 ha'.2
        have h₃ : 0 ≤ 2 * coordinateNorm (e.symm a'.1) - 1 := by linarith
        refine ⟨mul_nonneg h₃ (hcos _), (mul_le_of_le_one_right h₃ (Real.sin_le_one _)).trans (by linarith [ha'.2])⟩
      have hGs : ContMDiffAt (manifoldModel (n + 1)) (manifoldModel (n + 1)) ∞ G a := by
        refine contMDiffAt_opens ?_
        have ht : ContMDiffAt (manifoldModel (n + 1)) (𝓡∂ 1) ∞
            (fun a' => projIcc (0 : ℝ) 1 zero_le_one (F a').2) a := by
          have h₁ := (contMDiffOn_projIcc (x := (0 : ℝ)) (y := 1) (n := ∞))
          have h₂ : ContMDiffWithinAt (manifoldModel (n + 1)) (𝓡∂ 1) ∞
              ((projIcc (0 : ℝ) 1 zero_le_one) ∘ fun a' => (F a').2)
              {a' | (F a').2 ∈ Icc (0 : ℝ) 1} a :=
            (h₁ (F a).2 hrange.self_of_nhds).comp a hF₂.contMDiffWithinAt fun _ h => h
          exact h₂.contMDiffAt hrange
        have h₃ : ContMDiffAt (manifoldModel (n + 1)) ((closedModel n).prod (𝓡∂ 1)) ∞
            (fun a' => ((F a').1, projIcc (0 : ℝ) 1 zero_le_one (F a').2)) a :=
          hF₁.prodMk ht
        have h₄ := ((contMDiff_halfProduct (n := n) (M := Fin n → ℝ)).1 _).comp a h₃
        refine h₄.congr_of_eventuallyEq ?_
        filter_upwards [hev, hrange, (show ∀ᶠ a' : CA × I in 𝓝 a, a'.1.1 ∈ e.target ∧
            coordinateNorm (e.symm a'.1) < 1 from by
          have hc : ContinuousAt (fun a' : CA × I => coordinateNorm (e.symm a'.1)) a :=
            hnorm.continuousAt
          have hc' : Continuous fun a' : CA × I => (a'.1 : M.space) :=
            continuous_subtype_val.comp continuous_fst
          refine Filter.Eventually.and (hc'.continuousAt.preimage_mem_nhds
            (e.open_target.mem_nhds hat)) (hc.tendsto.eventually_lt_const ?_)
          rw [hsa]
          exact hx1)] with a' h' hr' ha'
        have hxs' := e.map_target ha'.1
        have hy' : (a'.1 : M.space) = e (e.symm a'.1) := (e.right_inv ha'.1).symm
        have hR' : neckRetraction e a'.1 =
            e ((coordinateNorm (e.symm a'.1))⁻¹ • e.symm a'.1) := by
          conv_lhs => rw [hy', hR_in _ hxs' ha'.2.le]
        have hρ' : neckHeight e a'.1 = 2 * coordinateNorm (e.symm a'.1) - 1 := by
          conv_lhs => rw [hy', hρ_in _ hxs' ha'.2.le]
        have hu : coordinateNorm ((coordinateNorm (e.symm a'.1))⁻¹ • e.symm a'.1) = 1 := by
          refine hunit _ fun h0 => ?_
          have := hinnerx _ a'.1.2 ha'.1 ha'.2
          rw [h0, coordinateNorm_zero] at this
          norm_num at this
        have h₅ : (G a').1 = ((F a').1, projIcc (0 : ℝ) 1 zero_le_one (F a').2) := by
          rw [show G a' = ⟨_, hCBmem _ h'⟩ by classical exact dite_eq_left h']
          refine Prod.ext ?_ (Subtype.ext ?_)
          · change (2 + neckHeight e a'.1 * Real.cos (Real.pi * a'.2)) •
              e.symm (neckRetraction e a'.1) = (F a').1
            rw [hR', hρ', e.left_inv (hsph _ (le_of_eq hu))]
          · change neckHeight e a'.1 * Real.sin (Real.pi * a'.2) =
              (projIcc (0 : ℝ) 1 zero_le_one (F a').2 : ℝ)
            rw [projIcc_of_mem zero_le_one hr', hρ']
        exact h₅
      refine ⟨g, ?_, ?_, ?_⟩
      · have h₁ : ContMDiffAt (manifoldModel (n + 1)) (manifoldModel (n + 1)) ∞
            (Sum.elim id (fun _ => a) : U → CA × I) (Sum.inl a) :=
          (contMDiff_id.sumElim contMDiff_const).contMDiffAt
        exact ContMDiff.inr.contMDiffAt.comp _ (ContMDiffAt.comp (g := G)
          (f := (Sum.elim id (fun _ => a) : U → CA × I)) (Sum.inl a) hGs h₁)
      · change Sum.inr (G a) = Sum.inr v
        rw [hGa]
      · have hr : ∀ᶠ u in 𝓝 (Sum.inl a : U), u ∈ range Sum.inl :=
          isOpen_range_inl.mem_nhds (mem_range_self a)
        have h₁ : ∀ᶠ u in 𝓝 (Sum.inl a : U), ∀ a', u = Sum.inl a' → φA a' ∈ OB := by
          rw [nhds_inl]
          refine eventually_map.2 (hev.mono fun a' h' a'' he => ?_)
          exact Sum.inl_injective he ▸ h'
        filter_upwards [hr, h₁] with u hu h'
        obtain ⟨a', rfl⟩ := hu
        have h'' := h' a' rfl
        change φB (G a') = φA a'
        rw [show G a' = ⟨_, hCBmem _ h''⟩ by classical exact dite_eq_left h'']
        exact hφBrec _ h''
    · set H : CB → CA × I := fun v' =>
        haveI := Classical.dec (φB v' ∈ OA)
        if h' : φB v' ∈ OA then (⟨back (φB v'), (hbackCA _ h').1⟩, ⟨turn (φB v'), hturnmem _⟩)
        else a with hH
      set g : U → U := fun u => Sum.inl (H (Sum.elim (fun _ => v) id u)) with hg
      have hev : ∀ᶠ v' in 𝓝 v, φB v' ∈ OA :=
        hφBc.continuousAt.preimage_mem_nhds (hOAo.mem_nhds hvOA)
      have hHa : H v = a := by
        rw [show H v = (⟨back (φB v), (hbackCA _ hvOA).1⟩, ⟨turn (φB v), hturnmem _⟩) by
          classical exact dite_eq_left hvOA]
        refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
        · change back (φB v) = a.1.1
          rw [← h, hbackA]
        · change turn (φB v) = a.2
          rw [← h, hturnA]
      set r : CB → ℝ := fun v' => √((v'.1.2 : ℝ) ^ 2 + (coordinateNorm v'.1.1 - 2) ^ 2) with hr
      set F : CB → M.space := fun v' =>
        e (((1 + r v') / 2) • ((coordinateNorm v'.1.1)⁻¹ • v'.1.1)) with hF
      have hsm : ContMDiffAt (manifoldModel (n + 1)) 𝓘(ℝ, Fin n → ℝ) ∞
          (fun v' : CB => v'.1.1) v ∧
          ContMDiffAt (manifoldModel (n + 1)) 𝓘(ℝ, ℝ) ∞ (fun v' : CB => (v'.1.2 : ℝ)) v := by
        have hval : ContMDiffAt (manifoldModel (n + 1)) ((closedModel n).prod (𝓡∂ 1)) ∞
            (fun v' : CB => v'.1) v :=
          ((contMDiff_halfProduct (n := n) (M := Fin n → ℝ)).2 _).comp v
            contMDiff_subtype_val.contMDiffAt
        refine ⟨contMDiffAt_fst.comp v hval, ?_⟩
        have h₂ : ContMDiff (𝓡∂ 1) 𝓘(ℝ, ℝ) ∞ (fun t : I => (t : ℝ)) := contMDiff_subtypeVal_Icc
        exact h₂.contMDiffAt.comp v (contMDiffAt_snd.comp v hval)
      have hnorm : ContMDiffAt (manifoldModel (n + 1)) 𝓘(ℝ, ℝ) ∞
          (fun v' : CB => coordinateNorm v'.1.1) v :=
        ContMDiffAt.comp (g := coordinateNorm) (f := fun v' : CB => v'.1.1) v
          (contDiffAt_coordinateNorm (hCBv v)).contMDiffAt hsm.1
      have hρs : ContMDiffAt (manifoldModel (n + 1)) 𝓘(ℝ, ℝ) ∞
          (fun v' : CB => coordinateNorm v'.1.1 - 2) v := by
        have h₁ : ContDiff ℝ ∞ fun r : ℝ => r - 2 := by fun_prop
        exact h₁.contMDiff.contMDiffAt.comp v hnorm
      have hpos : (v.1.2 : ℝ) ≠ 0 ∨ coordinateNorm v.1.1 - 2 ≠ 0 := by
        rcases hOAne _ hvOA with h' | h'
        exacts [Or.inl h', Or.inr h']
      have hr0 : (v.1.2 : ℝ) ^ 2 + (coordinateNorm v.1.1 - 2) ^ 2 ≠ 0 := by
        rcases hpos with h' | h'
        · exact (add_pos_of_pos_of_nonneg (by positivity) (sq_nonneg _)).ne'
        · exact (add_pos_of_nonneg_of_pos (sq_nonneg _) (by positivity)).ne'
      have hrs : ContMDiffAt (manifoldModel (n + 1)) 𝓘(ℝ, ℝ) ∞ r v := by
        have h₁ : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => √(q.1 ^ 2 + q.2 ^ 2))
            ((v.1.2 : ℝ), coordinateNorm v.1.1 - 2) := by
          have h₂ : ContDiff ℝ ∞ fun q : ℝ × ℝ => q.1 ^ 2 + q.2 ^ 2 := by fun_prop
          exact h₂.contDiffAt.sqrt hr0
        exact ContMDiffAt.comp (g := fun q : ℝ × ℝ => √(q.1 ^ 2 + q.2 ^ 2))
          (f := fun v' : CB => ((v'.1.2 : ℝ), coordinateNorm v'.1.1 - 2)) v h₁.contMDiffAt
          (hsm.2.prodMk_space hρs)
      have hmemF : ((1 + r v) / 2) • ((coordinateNorm v.1.1)⁻¹ • v.1.1) ∈ e.source := by
        refine hsph _ ?_
        have h₁ : 0 ≤ r v := Real.sqrt_nonneg _
        have h₂ : r v ≤ 1 := hheight1 (φB v)
        rw [coordinateNorm_smul (by linarith), hunit _ (hCBv v), mul_one]
        linarith
      have hFs : ContMDiffAt (manifoldModel (n + 1)) (closedModel n) ∞ F v := by
        have h₁ : ContMDiffAt (manifoldModel (n + 1)) 𝓘(ℝ, ℝ) ∞ (fun v' => (1 + r v') / 2) v := by
          have h₂ : ContDiff ℝ ∞ fun t : ℝ => (1 + t) / 2 := by fun_prop
          exact h₂.contMDiff.contMDiffAt.comp v hrs
        have h₃ : ContMDiffAt (manifoldModel (n + 1)) 𝓘(ℝ, Fin n → ℝ) ∞
            (fun v' : CB => (coordinateNorm v'.1.1)⁻¹ • v'.1.1) v :=
          ((contDiffAt_inv ℝ (coordinateNorm_pos (hCBv v)).ne').contMDiffAt.comp v hnorm).smul
            hsm.1
        have h₄ : ContMDiffAt (closedModel n) (closedModel n) ∞ e
            (((1 + r v) / 2) • ((coordinateNorm v.1.1)⁻¹ • v.1.1)) :=
          hesm.contMDiffAt (e.open_source.mem_nhds hmemF)
        exact ContMDiffAt.comp (g := e) (f := fun v' : CB =>
          ((1 + r v') / 2) • ((coordinateNorm v'.1.1)⁻¹ • v'.1.1)) v h₄ (h₁.smul h₃)
      have hFback : ∀ v' : CB, F v' = back (φB v') := fun v' => by
        have h₁ : (φB v').1.1 ∈ e.target := (hrimx _ (hXrim _ (hφBOB v'))).1
        rw [hback_near _ h₁, hsymmB]
      have hFCA : ∀ᶠ v' in 𝓝 v, F v' ∈ CA := by
        filter_upwards [hev] with v' h'
        rw [hFback]
        exact (hbackCA _ h').1
      set T : CB → ℝ := fun v' => angle v'.1.2 (coordinateNorm v'.1.1 - 2) / Real.pi with hT
      have hTs : ContMDiffAt (manifoldModel (n + 1)) 𝓘(ℝ, ℝ) ∞ T v := by
        have h₁ := contDiffAt_angle (a := (v.1.2 : ℝ)) (b := coordinateNorm v.1.1 - 2)
          v.1.2.2.1 hpos
        have h₂ := ContMDiffAt.comp (g := fun q : ℝ × ℝ => angle q.1 q.2)
          (f := fun v' : CB => ((v'.1.2 : ℝ), coordinateNorm v'.1.1 - 2)) v h₁.contMDiffAt
          (hsm.2.prodMk_space hρs)
        have h₃ : ContDiff ℝ ∞ fun t : ℝ => t / Real.pi := by fun_prop
        exact h₃.contMDiff.contMDiffAt.comp v h₂
      have hTrange : ∀ v' : CB, T v' ∈ Icc (0 : ℝ) 1 := fun v' => hturnmem (φB v')
      have hHs : ContMDiffAt (manifoldModel (n + 1)) (manifoldModel (n + 1)) ∞ H v := by
        classical
        set F' : CB → CA := fun v' => if h' : F v' ∈ CA then ⟨F v', h'⟩ else a.1 with hF'
        have hF's : ContMDiffAt (manifoldModel (n + 1)) (closedModel n) ∞ F' v := by
          refine contMDiffAt_opens (hFs.congr_of_eventuallyEq ?_)
          filter_upwards [hFCA] with v' h'
          simp only [hF', dite_eq_left h']
        have ht : ContMDiffAt (manifoldModel (n + 1)) (𝓡∂ 1) ∞
            (fun v' => projIcc (0 : ℝ) 1 zero_le_one (T v')) v := by
          have h₁ := (contMDiffOn_projIcc (x := (0 : ℝ)) (y := 1) (n := ∞))
          have h₂ : ContMDiffWithinAt (manifoldModel (n + 1)) (𝓡∂ 1) ∞
              ((projIcc (0 : ℝ) 1 zero_le_one) ∘ T) univ v :=
            (h₁ (T v) (hTrange v)).comp v hTs.contMDiffWithinAt fun v' _ => hTrange v'
          exact h₂.contMDiffAt univ_mem
        have h₃ := ((contMDiff_halfProduct (n := n) (M := CA)).1 _).comp v (hF's.prodMk ht)
        refine h₃.congr_of_eventuallyEq ?_
        filter_upwards [hev, hFCA] with v' h' h''
        rw [show H v' = (⟨back (φB v'), (hbackCA _ h').1⟩, ⟨turn (φB v'), hturnmem _⟩) by
          exact dite_eq_left h']
        change _ = (F' v', projIcc (0 : ℝ) 1 zero_le_one (T v'))
        refine Prod.ext (Subtype.ext ?_) ?_
        · simp only [hF', dite_eq_left h'']
          exact (hFback v').symm
        · rw [projIcc_of_mem zero_le_one (hTrange v')]
      refine ⟨g, ?_, ?_, ?_⟩
      · have h₁ : ContMDiffAt (manifoldModel (n + 1)) (manifoldModel (n + 1)) ∞
            (Sum.elim (fun _ => v) id : U → CB) (Sum.inr v) :=
          (contMDiff_const.sumElim contMDiff_id).contMDiffAt
        exact ContMDiff.inl.contMDiffAt.comp _ (ContMDiffAt.comp (g := H)
          (f := (Sum.elim (fun _ => v) id : U → CB)) (Sum.inr v) hHs h₁)
      · change Sum.inl (H v) = Sum.inl a
        rw [hHa]
      · have h₁ : ∀ᶠ u in 𝓝 (Sum.inr v : U), ∃ v', u = Sum.inr v' ∧ φB v' ∈ OA := by
          rw [nhds_inr]
          exact eventually_map.2 (hev.mono fun v' h' => ⟨v', rfl, h'⟩)
        filter_upwards [h₁] with u hu
        obtain ⟨v', rfl, h'⟩ := hu
        change φA (H v') = φB v'
        rw [show H v' = (⟨back (φB v'), (hbackCA _ h').1⟩, ⟨turn (φB v'), hturnmem _⟩) by
          classical exact dite_eq_left h']
        exact hφArec _ h'
  have hsame : ∀ u : U, ∃ g : U → U,
      ContMDiffAt (manifoldModel (n + 1)) (manifoldModel (n + 1)) ∞ g u ∧ g u = u ∧
        ∀ᶠ v in 𝓝 u, π (g v) = π v := fun u =>
    ⟨id, contMDiffAt_id, rfl, Eventually.of_forall fun _ => rfl⟩
  have htrans : ∀ a b : U, π a = π b → ∃ g : U → U,
      ContMDiffAt (manifoldModel (n + 1)) (manifoldModel (n + 1)) ∞ g a ∧ g a = b ∧
        ∀ᶠ v in 𝓝 a, π (g v) = π v := by
    rintro (a | v) (a' | v') h
    · obtain rfl := hφAe.injective h
      exact hsame _
    · exact (htransAB a v' h).1
    · exact (htransAB a' v h.symm).2
    · obtain rfl := hφBe.injective h
      exact hsame _
  obtain ⟨cs, hXm, hπsm, hσ⟩ := exists_manifold_of_surjective π
    hlocal hπs htrans
  have : SecondCountableTopology X :=
    ChartedSpace.secondCountable_of_sigmaCompact (ManifoldHalfSpace (n + 1)) X
  let V : CompactManifold.{u} (manifoldModel (n + 1)) := { carrier := X }
  set z0 : I := 0 with hz0
  set p₀ : M.space := e 0 with hp₀
  have hc1 : c.disc₁ (ballCenter n) = p₀ := by
    rw [hc₁, hd]
    change e ((discCoords n).symm 0) = e 0
    rw [map_zero]
  have hc2 : c.disc₂ (ballCenter n) = p₀ := by
    rw [hc₂, hd]
    change e ((discCoords n).symm 0) = e 0
    rw [map_zero]
  have hbound : ∀ y, y ≠ p₀ → -1 < neckHeight e y ∧ neckHeight e y ≤ 1 := fun y hy => by
    by_cases h : y ∈ inner e
    · obtain ⟨x, hx, rfl⟩ := h
      have hxs := hsph x (le_of_lt hx)
      have hx1 : coordinateNorm x < 1 := hx
      have hx0 : x ≠ 0 := fun h0 => hy (by rw [h0])
      rw [hρ_in x hxs hx1.le]
      have := coordinateNorm_pos hx0
      exact ⟨by linarith, by linarith⟩
    · rw [(hR_out y h).2]
      norm_num
  have hjmem : ∀ y, y ≠ p₀ → ∀ ε : ℝ, ε = 1 ∨ ε = -1 →
      (neckRetraction e y, ((0 : ℝ), ε * neckHeight e y)) ∈ X := by
    intro y hy ε hε
    have hb := hbound y hy
    have hsqρ : (ε * neckHeight e y) ^ 2 = neckHeight e y ^ 2 := by
      rcases hε with h | h <;> rw [h] <;> ring
    refine ⟨le_rfl, ?_⟩
    by_cases h : y ∈ inner e
    · obtain ⟨x, hx, rfl⟩ := h
      have hxs := hsph x (le_of_lt hx)
      have hx1 : coordinateNorm x < 1 := hx
      have hx0 : x ≠ 0 := fun h0 => hy (by rw [h0])
      refine Or.inr ⟨?_, ?_⟩
      · rw [hR_in x hxs hx1.le]
        exact mem_image_of_mem e (hunit x hx0)
      · change (0 : ℝ) ^ 2 + (ε * neckHeight e (e x)) ^ 2 ≤ 1
        rw [hsqρ]
        nlinarith
    · refine Or.inl ⟨by rwa [(hR_out y h).1], ?_⟩
      change (0 : ℝ) ^ 2 + (ε * neckHeight e y) ^ 2 = 1
      rw [hsqρ, (hR_out y h).2]
      norm_num
  set j : (ε : ℝ) → (ε = 1 ∨ ε = -1) → ({p₀}ᶜ : Set M.space) → X := fun ε hε y =>
    ⟨_, hjmem y.1 y.2 ε hε⟩ with hj
  set j₁ : puncture M (c.disc₁ (ballCenter n)) → X := fun a =>
    j 1 (Or.inl rfl) ⟨a.1, fun h => a.2 (h.trans hc1.symm)⟩ with hj₁
  set j₂ : puncture M.neg (c.disc₂ (ballCenter n)) → X := fun b =>
    j (-1) (Or.inr rfl) ⟨b.1, fun h => b.2 (h.trans hc2.symm)⟩ with hj₂
  have hinnerx' : ∀ y ∈ inner e, y ≠ p₀ → ∃ x, x ∈ e.source ∧ y = e x ∧ x ≠ 0 ∧
      coordinateNorm x < 1 ∧ neckRetraction e y = e ((coordinateNorm x)⁻¹ • x) ∧
      neckHeight e y = 2 * coordinateNorm x - 1 := by
    rintro _ ⟨x, hx, rfl⟩ hy
    have hxs := hsph x (le_of_lt hx)
    have hx1 : coordinateNorm x < 1 := hx
    exact ⟨x, hxs, rfl, fun h0 => hy (by rw [h0]), hx1, hR_in x hxs hx1.le, hρ_in x hxs hx1.le⟩
  have hjinj : ∀ (y y' : M.space), y ≠ p₀ → y' ≠ p₀ → neckRetraction e y = neckRetraction e y' →
      neckHeight e y = neckHeight e y' → y = y' := by
    intro y y' hy hy' hR hρ
    by_cases h : y ∈ inner e <;> by_cases h' : y' ∈ inner e
    · obtain ⟨x, hxs, rfl, hx0, hx1, hRx, hρx⟩ := hinnerx' y h hy
      obtain ⟨x', hxs', rfl, hx0', hx1', hRx', hρx'⟩ := hinnerx' y' h' hy'
      have hn' : coordinateNorm x = coordinateNorm x' := by
        rw [hρx, hρx'] at hρ
        linarith
      rw [hRx, hRx'] at hR
      have hv := e.injOn (hsph _ (le_of_eq (hunit x hx0))) (hsph _ (le_of_eq (hunit x' hx0'))) hR
      rw [hn'] at hv
      rw [smul_right_injective _ (inv_ne_zero (coordinateNorm_pos hx0').ne') hv]
    · obtain ⟨x, hxs, rfl, hx0, hx1, -, hρx⟩ := hinnerx' y h hy
      rw [hρx, (hR_out y' h').2] at hρ
      exact absurd hρ (by intro hc; linarith)
    · obtain ⟨x, hxs, rfl, hx0, hx1, -, hρx⟩ := hinnerx' y' h' hy'
      rw [hρx, (hR_out y h).2] at hρ
      exact absurd hρ (by intro hc; linarith)
    · rwa [(hR_out y h).1, (hR_out y' h').1] at hR
  have hfst : ∀ (ε : ℝ) hε y, (j ε hε y).1.1 = neckRetraction e y.1 := fun _ _ _ => rfl
  have hsnd : ∀ (ε : ℝ) hε y, (j ε hε y).1.2 = (0, ε * neckHeight e y.1) := fun _ _ _ => rfl
  have hj₁inj : Injective j₁ := fun a a' h => by
    have h₁ := congrArg (fun w : X => w.1.1) h
    have h₂ := congrArg (fun w : X => w.1.2.2) h
    change neckRetraction e a.1 = neckRetraction e a'.1 at h₁
    change 1 * neckHeight e a.1 = 1 * neckHeight e a'.1 at h₂
    rw [one_mul, one_mul] at h₂
    exact Subtype.ext (hjinj _ _ (fun h => a.2 (h.trans hc1.symm))
      (fun h => a'.2 (h.trans hc1.symm)) h₁ h₂)
  have hj₂inj : Injective j₂ := fun b b' h => by
    have h₁ := congrArg (fun w : X => w.1.1) h
    have h₂ := congrArg (fun w : X => w.1.2.2) h
    change neckRetraction e b.1 = neckRetraction e b'.1 at h₁
    change -1 * neckHeight e b.1 = -1 * neckHeight e b'.1 at h₂
    exact Subtype.ext (hjinj _ _ (fun h => b.2 (h.trans hc2.symm))
      (fun h => b'.2 (h.trans hc2.symm)) h₁ (by linarith))
  have hsphere : ∀ s : SmoothCobordism.HandleSphere n,
      coordinateNorm ((discCoords n).symm s.1) = 1 := fun s => by
    rw [coordinateNorm_eq_norm, (discCoords n).apply_symm_apply]
    exact mem_sphere_zero_iff_norm.1 s.2
  have hjpair : ∀ (v : Fin n → ℝ) (t : ℝ), coordinateNorm v = 1 → 0 < t → t < 1 →
      e (t • v) ≠ p₀ ∧ neckRetraction e (e (t • v)) = e v ∧
        neckHeight e (e (t • v)) = 2 * t - 1 := by
    intro v t hv ht0 ht1
    have hn' : coordinateNorm (t • v) = t := by rw [coordinateNorm_smul ht0.le, hv, mul_one]
    have hs : t • v ∈ e.source := hsph _ (by rw [hn']; exact ht1.le)
    have h0 : t • v ≠ 0 := fun h => by
      rw [h, coordinateNorm_zero] at hn'
      exact ht0.ne hn'
    refine ⟨fun h => h0 (e.injOn hs h0src h), ?_, ?_⟩
    · rw [hR_in _ hs (by rw [hn']; exact ht1.le), hn', smul_smul, inv_mul_cancel₀ ht0.ne', one_smul]
    · rw [hρ_in _ hs (by rw [hn']; exact ht1.le), hn']
  have hagree : ∀ a b, c.old₁ a = c.old₂ b ↔ j₁ a = j₂ b := by
    intro a b
    rw [c.old_eq_old]
    constructor
    · rintro ⟨s, t, z, w, ⟨ht0, ht1⟩, hz, hw, ha, hb⟩
      set v := (discCoords n).symm s.1 with hv
      have hv1 : coordinateNorm v = 1 := hsphere s
      have hae : a.1 = e (t • v) := by
        rw [← ha, hc₁, hd, hz, map_smul]
      have hbe : b.1 = e ((1 - t) • v) := by
        rw [← hb, hc₂, hd, hw, map_smul]
      obtain ⟨-, h₁, h₂⟩ := hjpair v t hv1 ht0 ht1
      obtain ⟨-, h₃, h₄⟩ := hjpair v (1 - t) hv1 (sub_pos.2 ht1) (sub_lt_self 1 ht0)
      refine Subtype.ext (Prod.ext ?_ (Prod.ext rfl ?_))
      · change neckRetraction e a.1 = neckRetraction e b.1
        rw [hae, hbe, h₁, h₃]
      · change 1 * neckHeight e a.1 = -1 * neckHeight e b.1
        rw [hae, hbe, h₂, h₄]
        ring
    · intro h
      have h₁ := congrArg (fun w : X => w.1.1) h
      have h₂ := congrArg (fun w : X => w.1.2.2) h
      change neckRetraction e a.1 = neckRetraction e b.1 at h₁
      change 1 * neckHeight e a.1 = -1 * neckHeight e b.1 at h₂
      have ha0 : a.1 ≠ p₀ := fun h => a.2 (h.trans hc1.symm)
      have hb0 : b.1 ≠ p₀ := fun h => b.2 (h.trans hc2.symm)
      have hab := hbound a.1 ha0
      have hbb := hbound b.1 hb0
      have hain : a.1 ∈ inner e := by
        refine by_contra fun hn' => ?_
        rw [(hR_out _ hn').2] at h₂
        linarith [hbb.1]
      have hbin : b.1 ∈ inner e := by
        refine by_contra fun hn' => ?_
        rw [(hR_out _ hn').2] at h₂
        linarith [hab.1]
      obtain ⟨x, hxs, hax, hx0, hx1, hRx, hρx⟩ := hinnerx' _ hain ha0
      obtain ⟨y, hys, hby, hy0, hy1, hRy, hρy⟩ := hinnerx' _ hbin hb0
      have hxy : coordinateNorm y = 1 - coordinateNorm x := by
        rw [hρx, hρy] at h₂
        linarith
      rw [hRx, hRy] at h₁
      have hv := e.injOn (hsph _ (le_of_eq (hunit x hx0))) (hsph _ (le_of_eq (hunit y hy0))) h₁
      set t := coordinateNorm x with ht
      have ht0 : 0 < t := coordinateNorm_pos hx0
      set v := t⁻¹ • x with hv'
      have hv1 : coordinateNorm v = 1 := hunit x hx0
      have hxv : x = t • v := by rw [hv', smul_smul, mul_inv_cancel₀ ht0.ne', one_smul]
      have hyv : y = (1 - t) • v := by
        rw [hv, ← hxy, smul_smul, mul_inv_cancel₀ (coordinateNorm_pos hy0).ne', one_smul]
      have hvn : ‖discCoords n v‖ = 1 := by rw [← coordinateNorm_eq_norm, hv1]
      set s : SmoothCobordism.HandleSphere n :=
        ⟨discCoords n v, mem_sphere_zero_iff_norm.2 hvn⟩ with hs
      have hz : t • discCoords n v ∈ openUnitBall n := by
        change t • discCoords n v ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1
        rw [mem_ball_zero_iff, norm_smul, hvn, mul_one, Real.norm_of_nonneg ht0.le]
        exact hx1
      have hw : (1 - t) • discCoords n v ∈ openUnitBall n := by
        change (1 - t) • discCoords n v ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1
        rw [mem_ball_zero_iff, norm_smul, hvn, mul_one,
          Real.norm_of_nonneg (sub_nonneg.2 hx1.le)]
        exact sub_lt_self 1 ht0
      refine ⟨s, t, ⟨_, hz⟩, ⟨_, hw⟩, ⟨ht0, hx1⟩, rfl, rfl, ?_, ?_⟩
      · have e₁ : c.disc₁ ⟨_, hz⟩ = e (t • v) := by
          rw [hc₁, hd]
          change e ((discCoords n).symm (t • discCoords n v)) = e (t • v)
          rw [map_smul, (discCoords n).symm_apply_apply]
        exact e₁.trans (by rw [← hxv]; exact hax.symm)
      · have e₁ : c.disc₂ ⟨_, hw⟩ = e ((1 - t) • v) := by
          rw [hc₂, hd]
          change e ((discCoords n).symm ((1 - t) • discCoords n v)) = e ((1 - t) • v)
          rw [map_smul, (discCoords n).symm_apply_apply]
        exact e₁.trans (by rw [← hyv]; exact hby.symm)
  have ho₁i := c.old₁_isSmoothOpenEmbedding.isOpenEmbedding.injective
  have ho₂i := c.old₂_isSmoothOpenEmbedding.isOpenEmbedding.injective
  have hne₁ : Nonempty (puncture M (c.disc₁ (ballCenter n))) := by
    obtain ⟨v, hv⟩ : ∃ v : Fin n → ℝ, coordinateNorm v = 1 := by
      have : NeZero n := ⟨by omega⟩
      refine ⟨(discCoords n).symm (EuclideanSpace.single 0 1), ?_⟩
      rw [coordinateNorm_eq_norm, (discCoords n).apply_symm_apply]
      simp
    refine ⟨⟨e ((1 / 2 : ℝ) • v), fun h => ?_⟩⟩
    exact (hjpair v (1 / 2) hv (by norm_num) (by norm_num)).1 (h.trans hc1)
  have hne₂ : Nonempty (puncture M.neg (c.disc₂ (ballCenter n))) :=
    ⟨⟨hne₁.some.1, fun h => hne₁.some.2 (h.trans (hc2.trans hc1.symm))⟩⟩
  classical
  set β : P.space → X := fun q =>
    if q ∈ range c.old₁ then j₁ (invFun c.old₁ q) else j₂ (invFun c.old₂ q) with hβ
  have hβ₁ : ∀ a, β (c.old₁ a) = j₁ a := fun a => by
    change (if c.old₁ a ∈ range c.old₁ then j₁ (invFun c.old₁ (c.old₁ a))
      else j₂ (invFun c.old₂ (c.old₁ a))) = j₁ a
    rw [ite_eq_left (mem_range_self a), leftInverse_invFun ho₁i a]
  have hβ₂ : ∀ b, β (c.old₂ b) = j₂ b := fun b => by
    by_cases h : c.old₂ b ∈ range c.old₁
    · obtain ⟨a, ha⟩ := h
      rw [← ha, hβ₁]
      exact (hagree a b).1 ha
    · change (if c.old₂ b ∈ range c.old₁ then j₁ (invFun c.old₁ (c.old₂ b))
        else j₂ (invFun c.old₂ (c.old₂ b))) = j₂ b
      rw [ite_eq_right h, leftInverse_invFun ho₂i b]
  have hPcov : ∀ q : P.space, q ∈ range c.old₁ ∨ q ∈ range c.old₂ := fun q => by
    have h : q ∈ range c.old₁ ∪ range c.old₂ := c.covers ▸ mem_univ q
    exact h
  have hβinj : Injective β := fun q q' h => by
    rcases hPcov q with ⟨a, rfl⟩ | ⟨b, rfl⟩ <;> rcases hPcov q' with ⟨a', rfl⟩ | ⟨b', rfl⟩
    · rw [hβ₁, hβ₁] at h
      rw [hj₁inj h]
    · rw [hβ₁, hβ₂] at h
      exact (hagree a b').2 h
    · rw [hβ₂, hβ₁] at h
      exact ((hagree a' b).2 h.symm).symm
    · rw [hβ₂, hβ₂] at h
      rw [hj₂inj h]
  have hAsm : ∀ a : CA × I, ContMDiffAt (manifoldModel (n + 1)) (manifoldModel (n + 1)) ∞ φA a :=
    fun a => by
    have h := (hπsm (Sum.inl a)).comp a ContMDiff.inl.contMDiffAt
    exact h
  have hBsm : ∀ v : CB, ContMDiffAt (manifoldModel (n + 1)) (manifoldModel (n + 1)) ∞ φB v :=
    fun v => by
    have h := (hπsm (Sum.inr v)).comp v ContMDiff.inr.contMDiffAt
    exact h
  have hAne : Nonempty (CA × I) := by
    obtain ⟨v, hv⟩ : ∃ v : Fin n → ℝ, coordinateNorm v = 1 := by
      have : NeZero n := ⟨by omega⟩
      refine ⟨(discCoords n).symm (EuclideanSpace.single 0 1), ?_⟩
      rw [coordinateNorm_eq_norm, (discCoords n).apply_symm_apply]
      simp
    have hs : (3 / 4 : ℝ) • v ∈ e.source := hsph _ (by
      rw [coordinateNorm_smul (by norm_num), hv]
      norm_num)
    refine ⟨(⟨e ((3 / 4 : ℝ) • v), (hCAx _ hs).2 ?_⟩, 0)⟩
    rw [coordinateNorm_smul (by norm_num), hv]
    norm_num
  have hBne : Nonempty CB := by
    obtain ⟨v, hv⟩ : ∃ v : Fin n → ℝ, coordinateNorm v = 1 := by
      have : NeZero n := ⟨by omega⟩
      refine ⟨(discCoords n).symm (EuclideanSpace.single 0 1), ?_⟩
      rw [coordinateNorm_eq_norm, (discCoords n).apply_symm_apply]
      simp
    have h2 : coordinateNorm ((2 : ℝ) • v) = 2 := by
      rw [coordinateNorm_smul (by norm_num), hv, mul_one]
    refine ⟨⟨((2 : ℝ) • v, 0), ?_, ?_⟩⟩
    · change 0 < coordinateNorm ((2 : ℝ) • v)
      rw [h2]
      norm_num
    · change (coordinateNorm ((2 : ℝ) • v) - 2) ^ 2 + ((0 : I) : ℝ) ^ 2 < 1
      rw [h2]
      norm_num
  have hFA : ∃ F : PartialDiffeomorph (manifoldModel (n + 1)) (manifoldModel (n + 1))
      (CA × I) X ∞, F.source = univ ∧ EqOn φA F F.source := by
    suffices h : ∃ F : PartialDiffeomorph (manifoldModel (n + 1)) (manifoldModel (n + 1))
        (CA × I) X ∞, F.source = univ ∧ EqOn φA F univ by
      obtain ⟨F, hF, he⟩ := h
      exact ⟨F, hF, hF.symm ▸ he⟩
    refine exists_partialDiffeomorph_of_inverse isOpen_univ hφAe.injective.injOn
      (by rw [image_univ]; exact hφAe.isOpen_range) (fun a _ => (hAsm a).contMDiffWithinAt)
      fun a _ => ?_
    obtain ⟨τ, hσa, hσπ, hσs⟩ := hσ (Sum.inl a)
    have hmem : φA a ∈ τ.target := by
      have h := τ.map_source hσa
      rw [hσπ] at h
      exact h
    have hback' : τ.symm (φA a) = Sum.inl a := by
      have h := τ.left_inv hσa
      rw [hσπ] at h
      exact h
    refine ⟨fun w => Sum.elim id (fun _ => a) (τ.symm w), ?_, ?_⟩
    · have h₁ : ContMDiff (manifoldModel (n + 1)) (manifoldModel (n + 1)) ∞
          (Sum.elim id (fun _ => a) : U → CA × I) := contMDiff_id.sumElim contMDiff_const
      exact h₁.contMDiffAt.comp _ (hσs.contMDiffAt (τ.open_target.mem_nhds hmem))
    · have h₁ : ∀ᶠ w in 𝓝 (φA a), τ.symm w ∈ range Sum.inl := by
        refine (τ.continuousAt_symm hmem).preimage_mem_nhds ?_
        rw [hback']
        exact isOpen_range_inl.mem_nhds (mem_range_self a)
      filter_upwards [h₁, τ.open_target.mem_nhds hmem] with w ⟨a', ha'⟩ hw
      refine ⟨mem_univ _, ?_⟩
      have h := τ.right_inv hw
      rw [hσπ, ← ha'] at h
      rw [← ha']
      exact h
  have hFB : ∃ F : PartialDiffeomorph (manifoldModel (n + 1)) (manifoldModel (n + 1))
      CB X ∞, F.source = univ ∧ EqOn φB F F.source := by
    suffices h : ∃ F : PartialDiffeomorph (manifoldModel (n + 1)) (manifoldModel (n + 1))
        CB X ∞, F.source = univ ∧ EqOn φB F univ by
      obtain ⟨F, hF, he⟩ := h
      exact ⟨F, hF, hF.symm ▸ he⟩
    refine exists_partialDiffeomorph_of_inverse isOpen_univ hφBe.injective.injOn
      (by rw [image_univ]; exact hφBe.isOpen_range) (fun a _ => (hBsm a).contMDiffWithinAt)
      fun a _ => ?_
    obtain ⟨τ, hσa, hσπ, hσs⟩ := hσ (Sum.inr a)
    have hmem : φB a ∈ τ.target := by
      have h := τ.map_source hσa
      rw [hσπ] at h
      exact h
    have hback' : τ.symm (φB a) = Sum.inr a := by
      have h := τ.left_inv hσa
      rw [hσπ] at h
      exact h
    refine ⟨fun w => Sum.elim (fun _ => a) id (τ.symm w), ?_, ?_⟩
    · have h₁ : ContMDiff (manifoldModel (n + 1)) (manifoldModel (n + 1)) ∞
          (Sum.elim (fun _ => a) id : U → CB) := contMDiff_const.sumElim contMDiff_id
      exact h₁.contMDiffAt.comp _ (hσs.contMDiffAt (τ.open_target.mem_nhds hmem))
    · have h₁ : ∀ᶠ w in 𝓝 (φB a), τ.symm w ∈ range Sum.inr := by
        refine (τ.continuousAt_symm hmem).preimage_mem_nhds ?_
        rw [hback']
        exact isOpen_range_inr.mem_nhds (mem_range_self a)
      filter_upwards [h₁, τ.open_target.mem_nhds hmem] with w ⟨a', ha'⟩ hw
      refine ⟨mem_univ _, ?_⟩
      have h := τ.right_inv hw
      rw [hσπ, ← ha'] at h
      rw [← ha']
      exact h
  obtain ⟨FA, hFAs, hFAe⟩ := hFA
  obtain ⟨FB, hFBs, hFBe⟩ := hFB
  have hFAa : ∀ a, FA a = φA a := fun a => (hFAe (hFAs ▸ mem_univ a)).symm
  have hFBv : ∀ v, FB v = φB v := fun v => (hFBe (hFBs ▸ mem_univ v)).symm
  have hφA0 : ∀ (y : CA) (hy : y.1 ≠ p₀), φA (y, 0) = j 1 (Or.inl rfl) ⟨y.1, hy⟩ := fun y hy => by
    refine Subtype.ext (Prod.ext rfl (Prod.ext ?_ ?_))
    · change neckHeight e y.1 * Real.sin (Real.pi * ((0 : I) : ℝ)) = 0
      simp
    · change neckHeight e y.1 * Real.cos (Real.pi * ((0 : I) : ℝ)) = 1 * neckHeight e y.1
      simp
  have hφA1 : ∀ (y : CA) (hy : y.1 ≠ p₀), φA (y, 1) = j (-1) (Or.inr rfl) ⟨y.1, hy⟩ :=
    fun y hy => by
    refine Subtype.ext (Prod.ext rfl (Prod.ext ?_ ?_))
    · change neckHeight e y.1 * Real.sin (Real.pi * ((1 : I) : ℝ)) = 0
      simp
    · change neckHeight e y.1 * Real.cos (Real.pi * ((1 : I) : ℝ)) = -1 * neckHeight e y.1
      simp
  have hβsm : ∀ q, ContMDiffAt (closedModel n) (manifoldModel (n + 1)) ∞ β q ∧
      Manifold.IsImmersionAtOfComplement ℝ (closedModel n) (manifoldModel (n + 1)) ∞ β q := by
    have key : ∀ (ε : ℝ) (hε : ε = 1 ∨ ε = -1) {S : Opens M.space} (old : S → P.space)
        (hold : IsSmoothOpenEmbedding (closedModel n) (closedModel n) old)
        (hS : ∀ a : S, a.1 ≠ p₀) (hSne : ∀ y : M.space, y ≠ p₀ → y ∈ S)
        (hβo : ∀ a : S, β (old a) = j ε hε ⟨a.1, hS a⟩) (a : S),
        ContMDiffAt (closedModel n) (manifoldModel (n + 1)) ∞ β (old a) ∧
          Manifold.IsImmersionAtOfComplement ℝ (closedModel n) (manifoldModel (n + 1)) ∞ β
            (old a) := by
      intro ε hε S old hold hS hSne hβo a
      have : Nonempty S := ⟨a⟩
      obtain ⟨oi, hoi, hois⟩ := exists_smooth_inverse hold
      have hoo : IsOpen (range old) := hold.isOpenEmbedding.isOpen_range
      have hoo' : ∀ q ∈ range old, ContMDiffAt (closedModel n) (closedModel n) ∞
          (fun q => (oi q : M.space)) q := by
        rintro _ ⟨b, rfl⟩
        exact contMDiff_subtype_val.contMDiffAt.comp _ (hois b)
      have hcoe : ∀ q ∈ range old, old (oi q) = q := by
        rintro _ ⟨b, rfl⟩
        rw [hoi]
      have hmap : ∀ (ψ : OpenPartialHomeomorph M.space (Fin n → ℝ)),
          ψ ∈ IsManifold.maximalAtlas (closedModel n) ∞ M.space → ψ.source ⊆ S →
          ∃ φ : OpenPartialHomeomorph P.space (Fin n → ℝ),
            φ ∈ IsManifold.maximalAtlas (closedModel n) ∞ P.space ∧ φ.target = ψ.target ∧
              (∀ q, q ∈ φ.source ↔ q ∈ range old ∧ (oi q : M.space) ∈ ψ.source) ∧
              (∀ w ∈ φ.target, ∃ b : S, (b : M.space) = ψ.symm w ∧ φ.symm w = old b) ∧
              ∀ q ∈ φ.source, φ q = ψ (oi q) := by
        intro ψ hψ hψS
        have hback₁ : ∀ w ∈ ψ.target, ψ.symm w ∈ S := fun w hw => hψS (ψ.map_target hw)
        set inv : (Fin n → ℝ) → P.space := fun w =>
          if h : ψ.symm w ∈ S then old ⟨_, h⟩ else old a with hinv
        have hinvw : ∀ w ∈ ψ.target, ∃ b : S, (b : M.space) = ψ.symm w ∧ inv w = old b :=
          fun w hw => ⟨⟨_, hback₁ w hw⟩, rfl, dite_eq_left (hback₁ w hw)⟩
        set φ : OpenPartialHomeomorph P.space (Fin n → ℝ) :=
          { toFun := fun q => ψ (oi q)
            invFun := inv
            source := range old ∩ (fun q => (oi q : M.space)) ⁻¹' ψ.source
            target := ψ.target
            map_source' := fun q hq => ψ.map_source hq.2
            map_target' := fun w hw => by
              obtain ⟨b, hb, e'⟩ := hinvw w hw
              rw [e']
              refine ⟨mem_range_self b, ?_⟩
              change (oi (old b) : M.space) ∈ ψ.source
              rw [hoi, hb]
              exact ψ.map_target hw
            left_inv' := fun q hq => by
              obtain ⟨b, hb, e'⟩ := hinvw _ (ψ.map_source hq.2)
              rw [e']
              have h : b = oi q := Subtype.ext (hb.trans (ψ.left_inv hq.2))
              rw [h]
              exact hcoe q hq.1
            right_inv' := fun w hw => by
              obtain ⟨b, hb, e'⟩ := hinvw w hw
              rw [e', hoi, hb]
              exact ψ.right_inv hw
            open_source := by
              refine ContinuousOn.isOpen_inter_preimage (fun q hq => ?_) hoo ψ.open_source
              exact (hoo' q hq).continuousAt.continuousWithinAt
            open_target := ψ.open_target
            continuousOn_toFun := ψ.continuousOn.comp
              (fun q hq => (hoo' q hq.1).continuousAt.continuousWithinAt) fun q hq => hq.2
            continuousOn_invFun := by
              have h₁ : ContinuousOn (fun w => inv w) ψ.target := by
                intro w hw
                have h₂ : ∀ᶠ w' in 𝓝 w, w' ∈ ψ.target := ψ.open_target.mem_nhds hw
                have h₃ : ContinuousAt inv w := by
                  have h₄ : ContinuousAt (fun w' => if h : ψ.symm w' ∈ S then
                      (⟨ψ.symm w', h⟩ : S) else a) w := by
                    refine IsInducing.subtypeVal.continuousAt_iff.2 ?_
                    refine (ψ.continuousAt_symm hw).congr_of_eventuallyEq ?_
                    filter_upwards [h₂] with w' hw'
                    simp only [comp_apply, dite_eq_left (hback₁ w' hw')]
                  have h₅ := (hold.isOpenEmbedding.continuous.continuousAt).comp h₄
                  refine h₅.congr_of_eventuallyEq ?_
                  filter_upwards [h₂] with w' hw'
                  exact (dite_eq_left (hback₁ w' hw')).trans
                    (congrArg old (dite_eq_left (hback₁ w' hw')).symm)
                exact h₃.continuousWithinAt
              exact h₁ } with hφ
        refine ⟨φ, ?_, rfl, fun q => Iff.rfl, hinvw, fun q _ => rfl⟩
        refine OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _ ?_ ?_
        · exact (contMDiffOn_of_mem_maximalAtlas hψ).comp
            (fun q hq => (hoo' q hq.1).contMDiffWithinAt) fun q hq => hq.2
        · intro w hw
          have h₁ : ContMDiffAt (closedModel n) (closedModel n) ∞ ψ.symm w :=
            (contMDiffOn_symm_of_mem_maximalAtlas hψ).contMDiffAt (ψ.open_target.mem_nhds hw)
          have h₂ : ContMDiffAt (closedModel n) (closedModel n) ∞
              (fun w' => if h : ψ.symm w' ∈ S then (⟨ψ.symm w', h⟩ : S) else a) w := by
            refine contMDiffAt_opens (h₁.congr_of_eventuallyEq ?_)
            filter_upwards [ψ.open_target.mem_nhds hw] with w' hw'
            simp only [dite_eq_left (hback₁ w' hw')]
          have h₃ := (hold.isLocalDiffeomorph.contMDiff _).comp w h₂
          refine (h₃.congr_of_eventuallyEq ?_).contMDiffWithinAt
          filter_upwards [ψ.open_target.mem_nhds hw] with w' hw'
          exact (dite_eq_left (hback₁ w' hw')).trans
            (congrArg old (dite_eq_left (hback₁ w' hw')).symm)
      have hβq : ∀ q ∈ range old, ∀ (h : (oi q : M.space) ≠ p₀), β q = j ε hε ⟨oi q, h⟩ := by
        intro q hq h
        conv_lhs => rw [← hcoe q hq]
        rw [hβo]
      have hoia : oi (old a) = a := hoi a
      have hcontβ : ContinuousAt β (old a) → Manifold.IsImmersionAtOfComplement ℝ (closedModel n)
          (manifoldModel (n + 1)) ∞ β (old a) →
          ContMDiffAt (closedModel n) (manifoldModel (n + 1)) ∞ β (old a) ∧
            Manifold.IsImmersionAtOfComplement ℝ (closedModel n) (manifoldModel (n + 1)) ∞ β
              (old a) := fun _ h => ⟨h.contMDiffAt, h⟩
      have hβc : ContinuousAt β (old a) := by
        have h₁ : ContinuousAt (fun q => (oi q : M.space)) (old a) :=
          (hoo' _ (mem_range_self a)).continuousAt
        have h₂ : ContinuousAt (fun q => ((neckRetraction e (oi q),
            ((0 : ℝ), ε * neckHeight e (oi q))) : M.space × (ℝ × ℝ))) (old a) := by
          have h₃ := hcont (oi (old a)) (hS _)
          exact (ContinuousAt.comp (f := fun q => (oi q : M.space)) h₃.1 h₁).prodMk
            (continuousAt_const.prodMk (continuousAt_const.mul
              (ContinuousAt.comp (f := fun q => (oi q : M.space)) h₃.2 h₁)))
        refine IsInducing.subtypeVal.continuousAt_iff.2 (h₂.congr_of_eventuallyEq ?_)
        filter_upwards [hoo.mem_nhds (mem_range_self a)] with q hq
        change (β q).1 = _
        rw [hβq q hq (hS _)]
      refine hcontβ hβc ?_
      by_cases ha : a.1 ∈ CA
      · set ψ := (chartAt (Fin n → ℝ) a.1).restrOpen (S ∩ CA : Set M.space)
          (S.isOpen.inter CA.isOpen) with hψ
        have hψmem : ψ ∈ IsManifold.maximalAtlas (closedModel n) ∞ M.space := by
          refine OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _ ?_ ?_
          · exact (contMDiffOn_of_mem_maximalAtlas
              (IsManifold.chart_mem_maximalAtlas a.1)).mono fun _ h => h.1
          · exact (contMDiffOn_symm_of_mem_maximalAtlas
              (IsManifold.chart_mem_maximalAtlas a.1)).mono fun _ h => h.1
        obtain ⟨φ, hφm, hφt, hφs, hφi, -⟩ := hmap ψ hψmem fun _ h => h.2.1
        set aA : CA := ⟨a.1, ha⟩ with haA
        set tε : I := if ε = 1 then 0 else 1 with htε
        set χ := (chartAt (ManifoldHalfSpace (n + 1)) ((aA, tε) : CA × I)) with hχ
        set ψ' := FA.toOpenPartialHomeomorph.symm.trans χ with hψ'
        have hψ'm : ψ' ∈ IsManifold.maximalAtlas (manifoldModel (n + 1)) ∞ X := by
          refine OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _ ?_ ?_
          · exact (contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).comp
              (FA.contMDiffOn_invFun.mono fun _ h => h.1) fun _ h => h.2
          · exact FA.contMDiffOn_toFun.comp
              ((contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).mono
                fun _ h => h.1) fun _ h => h.2
        have hφa : (oi (old a) : M.space) ∈ ψ.source := by
          rw [hoia]
          exact ⟨mem_chart_source _ _, a.2, ha⟩
        have hβA : ∀ (y : CA) (hy : y.1 ≠ p₀), j ε hε ⟨y.1, hy⟩ = φA (y, tε) := fun y hy => by
          rcases hε with h | h
          · subst h
            rw [htε, ite_eq_left rfl, hφA0 y hy]
          · subst h
            rw [htε, ite_eq_right (by norm_num), hφA1 y hy]
        have hFsymm : ∀ z, FA.toOpenPartialHomeomorph.symm (φA z) = z := fun z => by
          rw [← hFAa]
          exact FA.toOpenPartialHomeomorph.left_inv (show z ∈ FA.source from hFAs ▸ mem_univ z)
        refine isImmersionAt_of_normalForm hβc φ ψ' ((hφs _).2 ⟨mem_range_self a, hφa⟩) ?_
          hφm hψ'm fun w hw => ?_
        · have h₁ : β (old a) = φA (aA, tε) := by
            rw [hβo, hβA aA (hS a)]
          rw [h₁]
          refine ⟨?_, ?_⟩
          · change φA (aA, tε) ∈ FA.target
            rw [← hFAa]
            exact FA.toPartialEquiv.map_source (hFAs ▸ mem_univ _)
          · change FA.toOpenPartialHomeomorph.symm (φA (aA, tε)) ∈ χ.source
            rw [hFsymm]
            exact mem_chart_source _ _
        · obtain ⟨b, hb, hφw⟩ := hφi w hw
          have hwψ : w ∈ ψ.target := hφt ▸ hw
          have hbCA : (b : M.space) ∈ CA := by
            rw [hb]
            exact (ψ.map_target hwψ).2.2
          have h₁ : β (φ.symm w) = φA (⟨b.1, hbCA⟩, tε) := by
            rw [hφw, hβo, hβA ⟨b.1, hbCA⟩ (hS b)]
          change (χ (FA.toOpenPartialHomeomorph.symm (β (φ.symm w)))).1 = _
          rw [h₁, hFsymm]
          change Fin.cons ((chartAt (EuclideanHalfSpace 1) tε tε).1 0)
            (chartAt (Fin n → ℝ) a.1 b.1) = (Fin.cons 0 w : Fin (n + 1) → ℝ)
          have h₂ : (chartAt (EuclideanHalfSpace 1) tε tε).1 0 = 0 := by
            rcases hε with h | h
            · rw [htε, h, ite_eq_left rfl]
              have h₃ : chartAt (EuclideanHalfSpace 1) (0 : I) = IccLeftChart 0 1 :=
                ite_eq_left zero_lt_one
              rw [h₃]
              change ((0 : I) : ℝ) - 0 = 0
              simp
            · rw [htε, h, ite_eq_right (by norm_num)]
              have h₃ : chartAt (EuclideanHalfSpace 1) (1 : I) = IccRightChart 0 1 :=
                ite_eq_right (lt_irrefl 1)
              rw [h₃]
              change 1 - ((1 : I) : ℝ) = 0
              simp
          have h₃ : chartAt (Fin n → ℝ) a.1 b.1 = w := by
            rw [hb]
            exact (chartAt (Fin n → ℝ) a.1).right_inv hwψ.1
          rw [h₂, h₃]
      · have hin : a.1 ∈ e '' {x | coordinateNorm x ≤ 1 / 2} := not_not.1 ha
        obtain ⟨x, hx, hxa⟩ := hin
        have hxs : x ∈ e.source := hsph x (le_trans hx (by norm_num))
        have hx0 : x ≠ 0 := fun h => hS a (by rw [← hxa, h])
        have hxpos := coordinateNorm_pos hx0
        have hx12 : coordinateNorm x ≤ 1 / 2 := hx
        have hεsq : ε * ε = 1 := by rcases hε with h | h <;> rw [h] <;> norm_num
        have hε0 : ε ≠ 0 := by rcases hε with h | h <;> rw [h] <;> norm_num
        set g : ℝ → ℝ := fun r => 2 * ε * r + (2 - ε) with hg
        set h : ℝ → ℝ := fun t => (t - (2 - ε)) / (2 * ε) with hh
        have hhg : ∀ r, h (g r) = r := fun r => by
          rw [hh, hg]
          field_simp
          ring
        have hgh : ∀ t, g (h t) = t := fun t => by
          rw [hg, hh]
          field_simp
          ring
        have hgpos : ∀ r, 0 < r → r < 3 / 4 → 1 < g r ∧ g r < 3 := fun r h0 h1 => by
          rcases hε with h | h <;> rw [hg] <;> simp only [h] <;> constructor <;> linarith
        have hnorm : ∀ (f : ℝ → ℝ) (z : Fin n → ℝ), z ≠ 0 → 0 < f (coordinateNorm z) →
            coordinateNorm ((f (coordinateNorm z) / coordinateNorm z) • z) =
              f (coordinateNorm z) := fun f z hz hf => by
          have hz' := coordinateNorm_pos hz
          rw [coordinateNorm_smul (div_pos hf hz').le, div_mul_cancel₀ _ hz'.ne']
        have hne : ∀ z : Fin n → ℝ, 0 < coordinateNorm z → z ≠ 0 := fun z hz h => by
          rw [h, coordinateNorm_zero] at hz
          exact lt_irrefl _ hz
        set A : Set (Fin n → ℝ) := {z | 0 < coordinateNorm z ∧ coordinateNorm z < 3 / 4} with hA
        set B : Set (Fin n → ℝ) := {w | 0 < coordinateNorm w ∧ 0 < h (coordinateNorm w) ∧
          h (coordinateNorm w) < 3 / 4} with hB
        have hAo : IsOpen A := (isOpen_lt continuous_const continuous_coordinateNorm).inter
          (isOpen_lt continuous_coordinateNorm continuous_const)
        have hhc : Continuous h := by rw [hh]; fun_prop
        have hBo : IsOpen B := (isOpen_lt continuous_const continuous_coordinateNorm).inter
          ((isOpen_lt continuous_const (hhc.comp continuous_coordinateNorm)).inter
            (isOpen_lt (hhc.comp continuous_coordinateNorm) continuous_const))
        have hsmooth : ∀ f : ℝ → ℝ, ContDiff ℝ ∞ f → ∀ z : Fin n → ℝ, 0 < coordinateNorm z →
            ContDiffAt ℝ ∞ (fun z : Fin n → ℝ => (f (coordinateNorm z) / coordinateNorm z) • z)
              z := fun f hf z hz => by
          have h₁ := contDiffAt_coordinateNorm (hne z hz)
          exact ((hf.contDiffAt.comp z h₁).div h₁ hz.ne').smul contDiffAt_id
        have hgs : ContDiff ℝ ∞ g := by rw [hg]; fun_prop
        have hhs : ContDiff ℝ ∞ h := by rw [hh]; fun_prop
        have hfwd : ∀ z ∈ A, (g (coordinateNorm z) / coordinateNorm z) • z ∈ B ∧
            coordinateNorm ((g (coordinateNorm z) / coordinateNorm z) • z) =
              g (coordinateNorm z) := fun z hz => by
          have h₁ := hgpos _ hz.1 hz.2
          have h₂ := hnorm g z (hne z hz.1) (lt_trans one_pos h₁.1)
          refine ⟨⟨?_, ?_, ?_⟩, h₂⟩
          · rw [h₂]; exact lt_trans one_pos h₁.1
          · rw [h₂, hhg]; exact hz.1
          · rw [h₂, hhg]; exact hz.2
        have hbwd : ∀ w ∈ B, (h (coordinateNorm w) / coordinateNorm w) • w ∈ A ∧
            coordinateNorm ((h (coordinateNorm w) / coordinateNorm w) • w) =
              h (coordinateNorm w) := fun w hw => by
          have h₂ := hnorm h w (hne w hw.1) hw.2.1
          refine ⟨⟨?_, ?_⟩, h₂⟩
          · rw [h₂]; exact hw.2.1
          · rw [h₂]; exact hw.2.2
        set κ : OpenPartialHomeomorph (Fin n → ℝ) (Fin n → ℝ) :=
          { toFun := fun z => (g (coordinateNorm z) / coordinateNorm z) • z
            invFun := fun w => (h (coordinateNorm w) / coordinateNorm w) • w
            source := A
            target := B
            map_source' := fun z hz => (hfwd z hz).1
            map_target' := fun w hw => (hbwd w hw).1
            left_inv' := fun z hz => by
              have h₁ := hgpos _ hz.1 hz.2
              change (h (coordinateNorm ((g (coordinateNorm z) / coordinateNorm z) • z)) /
                coordinateNorm ((g (coordinateNorm z) / coordinateNorm z) • z)) •
                  ((g (coordinateNorm z) / coordinateNorm z) • z) = z
              rw [(hfwd z hz).2, hhg, smul_smul,
                div_mul_div_cancel₀ (lt_trans one_pos h₁.1).ne', div_self hz.1.ne', one_smul]
            right_inv' := fun w hw => by
              rw [(hbwd w hw).2, hgh, smul_smul, div_mul_div_cancel₀ hw.2.1.ne',
                div_self hw.1.ne', one_smul]
            open_source := hAo
            open_target := hBo
            continuousOn_toFun := fun z hz =>
              (hsmooth g hgs z hz.1).continuousAt.continuousWithinAt
            continuousOn_invFun := fun w hw =>
              (hsmooth h hhs w hw.1).continuousAt.continuousWithinAt } with hκ
        set ψ := (e.symm.restrOpen (S : Set M.space) S.isOpen).trans κ with hψ
        have hψmem : ψ ∈ IsManifold.maximalAtlas (closedModel n) ∞ M.space := by
          refine OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _ ?_ ?_
          · intro y hy
            have h₁ : ContMDiffAt (closedModel n) (closedModel n) ∞ e.symm y :=
              hesymm.contMDiffAt (e.open_target.mem_nhds hy.1.1)
            have h₂ : ContMDiffAt (closedModel n) (closedModel n) ∞
                (fun z => (g (coordinateNorm z) / coordinateNorm z) • z) (e.symm y) :=
              (hsmooth g hgs _ hy.2.1).contMDiffAt
            exact (h₂.comp y h₁).contMDiffWithinAt
          · intro w hw
            have h₁ : ContMDiffAt (closedModel n) (closedModel n) ∞
                (fun w => (h (coordinateNorm w) / coordinateNorm w) • w) w :=
              (hsmooth h hhs w hw.1.1).contMDiffAt
            have h₂ : ContMDiffAt (closedModel n) (closedModel n) ∞ e
                ((h (coordinateNorm w) / coordinateNorm w) • w) := by
              refine hesm.contMDiffAt (e.open_source.mem_nhds (hsph _ ?_))
              exact le_of_lt (lt_trans (hbwd w hw.1).1.2 (by norm_num))
            exact (ContMDiffAt.comp (g := e)
              (f := fun w : Fin n → ℝ => (h (coordinateNorm w) / coordinateNorm w) • w)
              w h₂ h₁).contMDiffWithinAt
        have hψS : ψ.source ⊆ (S : Set M.space) := fun y hy => hy.1.2
        obtain ⟨φ, hφm, hφt, hφs, hφi, -⟩ := hmap ψ hψmem hψS
        have hex : e.symm (oi (old a)) = x := by
          rw [hoia, ← hxa, e.left_inv hxs]
        have hxA : x ∈ A := ⟨hxpos, lt_of_le_of_lt hx12 (by norm_num)⟩
        have hCBw : ∀ w ∈ B, ((w, (0 : I)) : (Fin n → ℝ) × I) ∈ CB := fun w hw => by
          have h₁ := hgpos _ hw.2.1 hw.2.2
          rw [hgh] at h₁
          refine ⟨hw.1, ?_⟩
          change (coordinateNorm w - 2) ^ 2 + (0 : ℝ) ^ 2 < 1
          nlinarith [mul_pos (sub_pos.2 h₁.1) (sub_pos.2 h₁.2)]
        have hjφB : ∀ (y : CB) (z : M.space) (hz : z ≠ p₀), z ∈ e.target → e.symm z ∈ A →
            y.1 = (κ (e.symm z), 0) → j ε hε ⟨z, hz⟩ = φB y := by
          intro y z hz hzt hzA hy
          have hzs := e.map_target hzt
          have hze : z = e (e.symm z) := (e.right_inv hzt).symm
          have h1 : coordinateNorm (e.symm z) ≤ 1 := le_of_lt (lt_trans hzA.2 (by norm_num))
          have hR' : neckRetraction e z =
              e ((coordinateNorm (e.symm z))⁻¹ • e.symm z) := by
            conv_lhs => rw [hze, hR_in _ hzs h1]
          have hρ' : neckHeight e z = 2 * coordinateNorm (e.symm z) - 1 := by
            conv_lhs => rw [hze, hρ_in _ hzs h1]
          have hκn := (hfwd _ hzA).2
          have hg0 : 0 < g (coordinateNorm (e.symm z)) :=
            lt_trans one_pos (hgpos _ hzA.1 hzA.2).1
          have hy1 : y.1.1 = (g (coordinateNorm (e.symm z)) / coordinateNorm (e.symm z)) •
              e.symm z := congrArg Prod.fst hy
          have hy2 : y.1.2 = 0 := congrArg Prod.snd hy
          have hyn : coordinateNorm y.1.1 = g (coordinateNorm (e.symm z)) := by
            rw [hy1]; exact hκn
          refine Subtype.ext (Prod.ext ?_ (Prod.ext ?_ ?_))
          · change neckRetraction e z = e ((coordinateNorm y.1.1)⁻¹ • y.1.1)
            rw [hR', hyn, hy1, smul_smul, inv_mul_eq_div,
              div_div_cancel_left' hg0.ne']
          · change (0 : ℝ) = (y.1.2 : ℝ)
            rw [hy2]
            rfl
          · change ε * neckHeight e z = coordinateNorm y.1.1 - 2
            rw [hρ', hyn, hg]
            ring
        set b₀ : CB := ⟨(κ x, 0), hCBw _ (κ.map_source hxA)⟩ with hb₀
        set χ := chartAt (ManifoldHalfSpace (n + 1)) b₀ with hχ
        set ψ' := FB.toOpenPartialHomeomorph.symm.trans χ with hψ'
        have hψ'm : ψ' ∈ IsManifold.maximalAtlas (manifoldModel (n + 1)) ∞ X := by
          refine OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _ ?_ ?_
          · exact (contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).comp
              (FB.contMDiffOn_invFun.mono fun _ h => h.1) fun _ h => h.2
          · exact FB.contMDiffOn_toFun.comp
              ((contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).mono
                fun _ h => h.1) fun _ h => h.2
        have hFsymm : ∀ z, FB.toOpenPartialHomeomorph.symm (φB z) = z := fun z => by
          rw [← hFBv]
          exact FB.toOpenPartialHomeomorph.left_inv (show z ∈ FB.source from hFBs ▸ mem_univ z)
        have hat : a.1 ∈ e.target := hxa ▸ e.map_source hxs
        have hesa : e.symm a.1 = x := by rw [← hxa, e.left_inv hxs]
        have hβa : β (old a) = φB b₀ := by
          rw [hβo]
          exact hjφB b₀ a.1 (hS a) hat (hesa.symm ▸ hxA) (by rw [hesa])
        have hφa : old a ∈ φ.source := by
          refine (hφs _).2 ⟨mem_range_self a, ?_⟩
          rw [hoia]
          refine ⟨⟨hat, a.2⟩, ?_⟩
          change e.symm a.1 ∈ A
          rw [hesa]
          exact hxA
        refine isImmersionAt_of_normalForm hβc φ ψ' hφa ?_ hφm hψ'm fun w hw => ?_
        · rw [hβa]
          refine ⟨?_, ?_⟩
          · change φB b₀ ∈ FB.target
            rw [← hFBv]
            exact FB.toPartialEquiv.map_source (hFBs ▸ mem_univ _)
          · change FB.toOpenPartialHomeomorph.symm (φB b₀) ∈ χ.source
            rw [hFsymm]
            exact mem_chart_source _ _
        · obtain ⟨b, hb, hφw⟩ := hφi w hw
          have hwψ : w ∈ ψ.target := hφt ▸ hw
          have hbsrc := ψ.map_target hwψ
          have hbt : (b : M.space) ∈ e.target := by rw [hb]; exact hbsrc.1.1
          have hbA : e.symm b.1 ∈ A := by rw [hb]; exact hbsrc.2
          have hκb : κ (e.symm b.1) = w := by
            rw [hb]
            exact ψ.right_inv hwψ
          have hwB : w ∈ B := hκb ▸ κ.map_source hbA
          set y : CB := ⟨(w, 0), hCBw w hwB⟩ with hy
          have h₁ : β (φ.symm w) = φB y := by
            rw [hφw, hβo]
            exact hjφB y b.1 (hS b) hbt hbA (by rw [hκb])
          change (χ (FB.toOpenPartialHomeomorph.symm (β (φ.symm w)))).1 = _
          rw [h₁, hFsymm]
          change Fin.cons ((chartAt (EuclideanHalfSpace 1) (0 : I) (0 : I)).1 0) w =
            (Fin.cons 0 w : Fin (n + 1) → ℝ)
          have h₂ : chartAt (EuclideanHalfSpace 1) (0 : I) = IccLeftChart 0 1 :=
            ite_eq_left zero_lt_one
          have h₃ : (chartAt (EuclideanHalfSpace 1) (0 : I) (0 : I)).1 0 = 0 := by
            rw [h₂]
            change ((0 : I) : ℝ) - 0 = 0
            simp
          rw [h₃]
    intro q
    rcases hPcov q with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · exact key 1 (Or.inl rfl) c.old₁ c.old₁_isSmoothOpenEmbedding
        (fun a h => a.2 (h.trans hc1.symm)) (fun y hy h => hy (h.trans hc1))
        (fun a => hβ₁ a) a
    · exact key (-1) (Or.inr rfl) (S := puncture M.neg (c.disc₂ (ballCenter n))) c.old₂
        c.old₂_isSmoothOpenEmbedding
        (fun a h => a.2 (h.trans hc2.symm)) (fun y hy h => hy (h.trans hc2))
        (fun a => hβ₂ a) b
  have hβc : Continuous β := continuous_iff_continuousAt.2 fun q => (hβsm q).1.continuousAt
  have hβemb : Manifold.IsSmoothEmbedding (closedModel n) (manifoldModel (n + 1)) ∞
      (β : P.space → V) := by
    have : T2Space V := V.hausdorff
    exact ⟨Manifold.IsImmersionOfComplement.isImmersion (F := ℝ) fun q => (hβsm q).2,
      (hβc.isClosedEmbedding hβinj).isEmbedding⟩
  have hn0 : (∞ : ℕ∞ω) ≠ 0 := by simp
  have hbdry : ∀ u : U, π u ∈ (manifoldModel (n + 1)).boundary X ↔
      u ∈ (manifoldModel (n + 1)).boundary U := fun u => by
    obtain ⟨τ, hσa, hσπ, hσs⟩ := hσ u
    let F : PartialDiffeomorph (manifoldModel (n + 1)) (manifoldModel (n + 1)) U X ∞ :=
      { toPartialEquiv := τ.toPartialEquiv
        open_source := τ.open_source
        open_target := τ.open_target
        contMDiffOn_toFun := by
          change ContMDiffOn _ _ ∞ τ τ.source
          rw [hσπ]
          exact fun a _ => (hπsm a).contMDiffWithinAt
        contMDiffOn_invFun := hσs }
    have h := (F.isLocalDiffeomorphAt _ _ _ hσa).isBoundaryPoint_iff hn0
    have hF : F u = π u := by
      change τ u = π u
      rw [hσπ]
    rw [hF] at h
    exact h.symm
  have hbdryA : ∀ a : CA × I, (Sum.inl a : U) ∈ (manifoldModel (n + 1)).boundary U ↔
      a.2 = ⊥ ∨ a.2 = ⊤ := fun a => by
    rw [← isBoundaryPoint_halfProduct_iff (n := n) a, ModelWithCorners.boundary_disjointUnion]
    constructor
    · rintro (⟨y, hy, e'⟩ | ⟨y, _, e'⟩)
      · exact Sum.inl_injective e' ▸ hy
      · exact absurd e' Sum.inr_ne_inl
    · exact fun h => Or.inl ⟨a, h, rfl⟩
  have hbdryB : ∀ v : CB, (Sum.inr v : U) ∈ (manifoldModel (n + 1)).boundary U ↔
      v.1.2 = ⊥ := fun v => by
    have h₁ : (Sum.inr v : U) ∈ (manifoldModel (n + 1)).boundary U ↔
        v ∈ (manifoldModel (n + 1)).boundary CB := by
      rw [ModelWithCorners.boundary_disjointUnion]
      constructor
      · rintro (⟨y, _, e'⟩ | ⟨y, hy, e'⟩)
        · exact absurd e' Sum.inl_ne_inr
        · exact Sum.inr_injective e' ▸ hy
      · exact fun h => Or.inr ⟨v, h, rfl⟩
    have h₂ : v ∈ (manifoldModel (n + 1)).boundary CB ↔
        v.1 ∈ (manifoldModel (n + 1)).boundary ((Fin n → ℝ) × I) := Iff.rfl
    rw [h₁, h₂, isBoundaryPoint_halfProduct_iff]
    refine ⟨fun h => h.resolve_right fun h' => ?_, Or.inl⟩
    have h₃ : (coordinateNorm v.1.1 - 2) ^ 2 + (v.1.2 : ℝ) ^ 2 < 1 := v.2.2
    rw [h'] at h₃
    change (coordinateNorm v.1.1 - 2) ^ 2 + (1 : ℝ) ^ 2 < 1 at h₃
    nlinarith [sq_nonneg (coordinateNorm v.1.1 - 2)]
  have hbd : ∀ w : X, w ∈ (manifoldModel (n + 1)).boundary X ↔ w.1.2.1 = 0 := by
    intro w
    obtain ⟨u, rfl⟩ := hπs w
    rw [hbdry]
    rcases u with a | v
    · rw [hbdryA]
      have hρ := (hCAρ a.1.1 a.1.2).1
      change _ ↔ neckHeight e a.1.1 * Real.sin (Real.pi * (a.2 : ℝ)) = 0
      rw [mul_eq_zero, or_iff_right hρ.ne']
      constructor
      · rintro (h | h) <;> rw [h]
        · change Real.sin (Real.pi * 0) = 0
          simp
        · change Real.sin (Real.pi * 1) = 0
          simp
      · intro h
        by_contra hc
        rw [not_or] at hc
        have h0 : 0 < (a.2 : ℝ) := lt_of_le_of_ne a.2.2.1 fun h' =>
          hc.1 (Subtype.ext h'.symm)
        have h1 : (a.2 : ℝ) < 1 := lt_of_le_of_ne a.2.2.2 fun h' => hc.2 (Subtype.ext h')
        exact (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos h0)
          (mul_lt_of_lt_one_right Real.pi_pos h1)).ne' h
    · rw [hbdryB]
      change _ ↔ (v.1.2 : ℝ) = 0
      exact ⟨fun h => by rw [h]; rfl, fun h => Subtype.ext h⟩
  have hrange : range β = (manifoldModel (n + 1)).boundary X := by
    refine Subset.antisymm ?_ fun w hw => ?_
    · rintro _ ⟨q, rfl⟩
      rw [hbd]
      rcases hPcov q with ⟨a, rfl⟩ | ⟨b, rfl⟩
      · rw [hβ₁]
      · rw [hβ₂]
    rw [hbd] at hw
    have hsq2 : w.1.2.2 ^ 2 ≤ 1 := by
      have h := (hXsq w).2
      rw [hw] at h
      linarith
    have hp2 : -1 ≤ w.1.2.2 ∧ w.1.2.2 ≤ 1 := abs_le.1 (by
      rw [← sq_le_one_iff_abs_le_one]
      exact hsq2)
    have hzn := hXz w
    rcases hp2.1.lt_or_eq with hgt | heq
    · have hex : ∃ y : M.space, y ≠ p₀ ∧ neckRetraction e y = w.1.1 ∧
          neckHeight e y = w.1.2.2 := by
        by_cases hr : w.1.1 ∈ rim e
        · obtain ⟨x, hx, hxw⟩ := hr
          have hx1 : coordinateNorm x = 1 := hx
          have hr0 : 0 < (1 + w.1.2.2) / 2 := by linarith
          have hr1 : (1 + w.1.2.2) / 2 ≤ 1 := by linarith [hp2.2]
          have hn' : coordinateNorm (((1 + w.1.2.2) / 2) • x) = (1 + w.1.2.2) / 2 := by
            rw [coordinateNorm_smul hr0.le, hx1, mul_one]
          have hs : ((1 + w.1.2.2) / 2) • x ∈ e.source := hsph _ (by rw [hn']; exact hr1)
          refine ⟨e (((1 + w.1.2.2) / 2) • x), fun h => ?_, ?_, ?_⟩
          · have h' := e.injOn hs h0src h
            rw [h', coordinateNorm_zero] at hn'
            exact hr0.ne hn'
          · rw [hR_in _ hs (by rw [hn']; exact hr1), hn', smul_smul, inv_mul_cancel₀ hr0.ne',
              one_smul, hxw]
          · rw [hρ_in _ hs (by rw [hn']; exact hr1), hn']
            ring
        · have h1 : w.1.2.2 = 1 := by
            rcases w.2.2 with h | h
            · have h' := h.2
              rw [hw] at h'
              have h'' : w.1.2.2 ^ 2 = 1 := by linarith
              rcases sq_eq_one_iff.1 h'' with h₅ | h₅
              · exact h₅
              · linarith
            · exact absurd h.1 hr
          refine ⟨w.1.1, fun h => ?_, (hR_out _ hzn).1, (hR_out _ hzn).2.trans h1.symm⟩
          refine hzn (h ▸ (hmeminner 0 h0src).2 ?_)
          rw [coordinateNorm_zero]
          exact one_pos
      obtain ⟨y, hy, h₁, h₂⟩ := hex
      have hyj : j 1 (Or.inl rfl) ⟨y, hy⟩ = w := by
        refine Subtype.ext (Prod.ext h₁ (Prod.ext hw.symm ?_))
        change 1 * neckHeight e y = w.1.2.2
        rw [one_mul, h₂]
      have hyc : y ∈ puncture M (c.disc₁ (ballCenter n)) := fun h => hy (h.trans hc1)
      exact ⟨c.old₁ ⟨y, hyc⟩, (hβ₁ _).trans hyj⟩
    · have hy : w.1.1 ≠ p₀ := fun h => by
        refine hzn (h ▸ (hmeminner 0 h0src).2 ?_)
        rw [coordinateNorm_zero]
        exact one_pos
      have hyj : j (-1) (Or.inr rfl) ⟨w.1.1, hy⟩ = w := by
        refine Subtype.ext (Prod.ext (hR_out _ hzn).1 (Prod.ext hw.symm ?_))
        change -1 * neckHeight e w.1.1 = w.1.2.2
        rw [(hR_out _ hzn).2, ← heq]
        ring
      have hyc : w.1.1 ∈ puncture M.neg (c.disc₂ (ballCenter n)) := fun h => hy (h.trans hc2)
      exact ⟨c.old₂ ⟨_, hyc⟩, (hβ₂ _).trans hyj⟩
  let bd : BoundaryParametrization P.toCompactManifold V :=
    { toFun := β
      isSmoothEmbedding := hβemb
      range_eq := hrange }
  refine ⟨V, bd, ?_⟩
  change ContractibleSpace X
  set K : Set M.space := (inner e)ᶜ with hK
  have hKc : IsCompact K := hinner.isClosed_compl.isCompact
  have : CompactSpace K := isCompact_iff_compactSpace.1 hKc
  have hKp : ∀ k : K, k.1 ≠ p₀ := fun k h => by
    refine k.2 (h.symm ▸ (hmeminner 0 h0src).2 ?_)
    rw [coordinateNorm_zero]
    exact one_pos
  have hXK : ContractibleSpace K := by
    obtain ⟨m, hm⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
    set q := modelHomeomorph M p₀ with hq
    have : SimplyConnectedSpace (Model M) := simplyConnectedSpace_model M (by omega)
    have : SecondCountableTopology (Model M) :=
      (modelHomeomorph M).symm.isInducing.secondCountableTopology
    have : LocallyPathConnectedSpace (Model M) :=
      ChartedSpace.locallyPathConnectedSpace (Fin n → ℝ) (Model M)
    set K₀ : Set (Model M) := modelHomeomorph M '' K with hK₀
    have : CompactSpace K₀ := isCompact_iff_compactSpace.1 (hKc.image (modelHomeomorph M).continuous)
    obtain ⟨g, hg⟩ : ∃ g : K ≃ₜ K₀, ∀ k, (g k).1 = modelHomeomorph M k.1 :=
      ⟨(modelHomeomorph M).image K, fun _ => rfl⟩
    have hK₀q : ∀ z ∈ K₀, z ≠ q := by
      rintro _ ⟨k, hk, rfl⟩ h
      exact hKp ⟨k, hk⟩ ((modelHomeomorph M).injective h)
    have hrcont : Continuous fun z : ({q}ᶜ : Set (Model M)) =>
        neckRetraction e ((modelHomeomorph M).symm z.1) := by
      refine continuous_iff_continuousAt.2 fun z => ?_
      have hz : (modelHomeomorph M).symm z.1 ≠ p₀ := fun h => z.2
        (((modelHomeomorph M).apply_symm_apply z.1).symm.trans
          ((congrArg (modelHomeomorph M) h).trans hq.symm))
      exact ContinuousAt.comp (g := neckRetraction e)
        (f := fun z : ({q}ᶜ : Set (Model M)) => (modelHomeomorph M).symm z.1) (hcont _ hz).1
        ((modelHomeomorph M).symm.continuous.comp continuous_subtype_val).continuousAt
    have hrmem : ∀ y, y ≠ p₀ → neckRetraction e y ∈ K := fun y hy => by
      by_cases h : y ∈ inner e
      · obtain ⟨x, hxs, rfl, hx0, hx1, hRx, -⟩ := hinnerx' y h hy
        rw [hRx]
        change e _ ∉ inner e
        rw [hmeminner _ (hsph _ (le_of_eq (hunit x hx0))), hunit x hx0]
        exact lt_irrefl 1
      · rw [(hR_out y h).1]
        exact h
    have hbK : Nonempty K₀ := by
      obtain ⟨b⟩ := hBne
      exact ⟨g ⟨(φB b).1.1, hXz _⟩⟩
    have key : (ContinuousMap.id K₀).Nullhomotopic := by
      subst hm
      obtain ⟨f, hf, hf0⟩ := exists_ballChart (n := m + 3) q
      set s : OAI.Topology.HomologySphere.EuclideanChart m (Model M) :=
        ⟨f ∘ (OAI.Topology.LocalHomology.DimensionShift.splitCoordinate (m + 2)).symm,
          hf.comp (OAI.Topology.LocalHomology.DimensionShift.splitCoordinate (m + 2)).symm.isOpenEmbedding⟩
        with hs
      have hcenter : s.center = q := by
        change f ((OAI.Topology.LocalHomology.DimensionShift.splitCoordinate (m + 2)).symm 0) = q
        have e' : (OAI.Topology.LocalHomology.DimensionShift.splitCoordinate (m + 2)).symm 0 = 0 := by
          rw [Homeomorph.symm_apply_eq]
          rfl
        rw [e', hf0]
      have charts : OAI.Topology.LocalHomology.HasCharts (Model M) (m + 2 + 1) :=
        hasCharts_of_chartedSpace (n := m + 3) (Homeomorph.refl (Model M))
      have t : ∀ i, i + 1 ≠ m + 2 + 1 →
          Subsingleton (OAI.Topology.SingularHomology.Homology ℤ (Model M) (i + 1)) :=
        fun i hi => subsingleton_homology_model M (by omega) i hi
      have hpd : s.puncturedDomain = ({q}ᶜ : Set (Model M)) := by
        change ({s.center}ᶜ : Set (Model M)) = {q}ᶜ
        rw [hcenter]
      have hin : ∀ z : K₀, z.1 ∈ s.puncturedDomain := fun z => by
        rw [hpd]
        exact hK₀q z.1 z.2
      set f₀ : C(K₀, s.puncturedDomain) :=
        ⟨fun z => ⟨z.1, hin z⟩, continuous_subtype_val.subtype_mk _⟩ with hf₀
      obtain ⟨z₀⟩ := hbK
      obtain ⟨H⟩ := s.nullhomotopic_punctured charts t (f₀ z₀) f₀
      have hmemq : ∀ z : s.puncturedDomain, z.1 ∈ ({q}ᶜ : Set (Model M)) := fun z => hpd ▸ z.2
      have hrK : ∀ z : ({q}ᶜ : Set (Model M)),
          modelHomeomorph M (neckRetraction e ((modelHomeomorph M).symm z.1)) ∈ K₀ := fun z => by
        exact mem_image_of_mem _ (hrmem _ fun h => z.2
          (((modelHomeomorph M).apply_symm_apply z.1).symm.trans
            ((congrArg (modelHomeomorph M) h).trans hq.symm)))
      set r : C(s.puncturedDomain, K₀) :=
        ⟨fun z => ⟨_, hrK ⟨z.1, hmemq z⟩⟩, Continuous.subtype_mk
          ((modelHomeomorph M).continuous.comp (hrcont.comp
            (continuous_subtype_val.subtype_mk _))) _⟩ with hr
      have hrf : r.comp f₀ = ContinuousMap.id K₀ := by
        refine ContinuousMap.ext fun z => Subtype.ext ?_
        change modelHomeomorph M (neckRetraction e ((modelHomeomorph M).symm z.1)) = z.1
        obtain ⟨k, hk, hkz⟩ := z.2
        rw [← hkz, (modelHomeomorph M).symm_apply_apply, (hR_out k hk).1]
      refine ⟨r (f₀ z₀), ?_⟩
      have h := (ContinuousMap.Homotopic.refl r).comp ⟨H⟩
      rwa [hrf, ContinuousMap.comp_const] at h
    have : ContractibleSpace K₀ := (contractible_iff_id_nullhomotopic K₀).2 key
    exact g.contractibleSpace
  set i₀ : C(K, X) := ⟨fun k => ⟨(k.1, ((0 : ℝ), (1 : ℝ))), ⟨le_rfl, Or.inl ⟨k.2, by norm_num⟩⟩⟩,
    Continuous.subtype_mk (continuous_subtype_val.prodMk continuous_const) _⟩ with hi₀
  set pr : C(X, K) := ⟨fun w => ⟨w.1.1, hXz w⟩,
    Continuous.subtype_mk (continuous_fst.comp continuous_subtype_val) _⟩ with hpr
  have hpri : pr.comp i₀ = ContinuousMap.id K := ContinuousMap.ext fun _ => rfl
  set θ : X → ℝ := fun w => angle w.1.2.1 w.1.2.2 with hθ
  have hθmem : ∀ w, θ w ∈ Icc 0 Real.pi := fun w => angle_mem (hXsq w).1
  set G : unitInterval × X → ℝ × ℝ := fun z =>
    (height z.2 * Real.sin ((1 - (z.1 : ℝ)) * θ z.2),
      height z.2 * Real.cos ((1 - (z.1 : ℝ)) * θ z.2)) with hG
  have hGc : Continuous G := by
    refine continuous_iff_continuousAt.2 fun z => ?_
    have hh : Continuous fun z : unitInterval × X => height z.2 := hheightc.comp continuous_snd
    by_cases hz : z.2.1.2 = 0
    · have h0 : height z.2 = 0 := by
        rw [hheight]
        change √(z.2.1.2.1 ^ 2 + z.2.1.2.2 ^ 2) = 0
        rw [hz]
        simp
      have key : ∀ f : ℝ → ℝ, (∀ t, |f t| ≤ 1) → ∀ a : unitInterval × X → ℝ,
          Tendsto (fun z' => height z'.2 * f (a z')) (𝓝 z) (𝓝 0) := fun f hf a => by
        have h₁ : Tendsto (fun z' : unitInterval × X => height z'.2) (𝓝 z) (𝓝 0) := by
          have h := hh.tendsto z
          rwa [h0] at h
        refine squeeze_zero_norm (fun z' => ?_) h₁
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _ : 0 ≤ height z'.2)]
        exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (hf _)
      have hGz : G z = (0, 0) := by
        rw [hG]
        change (height z.2 * _, height z.2 * _) = _
        rw [h0, zero_mul, zero_mul]
      change Tendsto G (𝓝 z) (𝓝 (G z))
      rw [hGz]
      exact (key Real.sin Real.abs_sin_le_one _).prodMk_nhds (key Real.cos Real.abs_cos_le_one _)
    · have hθc : ContinuousAt (fun z' : unitInterval × X => θ z'.2) z := by
        have h₁ := (contDiffAt_angle (hXsq z.2).1 (hOAne z.2 hz)).continuousAt
        have h₂ : ContinuousAt (fun z' : unitInterval × X => z'.2.1.2) z :=
          (continuous_snd.comp (continuous_subtype_val.comp continuous_snd)).continuousAt
        exact ContinuousAt.comp (g := fun p : ℝ × ℝ => angle p.1 p.2)
          (f := fun z' : unitInterval × X => z'.2.1.2) h₁ h₂
      have hτ : ContinuousAt (fun z' : unitInterval × X => (1 - (z'.1 : ℝ)) * θ z'.2) z :=
        (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).continuousAt.mul hθc
      exact (hh.continuousAt.mul (Real.continuous_sin.continuousAt.comp hτ)).prodMk
        (hh.continuousAt.mul (Real.continuous_cos.continuousAt.comp hτ))
  have hGθ : ∀ (t : unitInterval) (w : X), 0 ≤ (1 - (t : ℝ)) * θ w ∧
      (1 - (t : ℝ)) * θ w ≤ Real.pi := fun t w => by
    have h₁ : 0 ≤ 1 - (t : ℝ) := sub_nonneg.2 t.2.2
    have h₂ : 1 - (t : ℝ) ≤ 1 := sub_le_self 1 t.2.1
    exact ⟨mul_nonneg h₁ (hθmem w).1,
      (mul_le_of_le_one_left (hθmem w).1 h₂).trans (hθmem w).2⟩
  have hGmem : ∀ (t : unitInterval) (w : X), (w.1.1, G (t, w)) ∈ X := fun t w => by
    have hr : 0 ≤ height w := Real.sqrt_nonneg _
    have hr2 : height w ^ 2 = w.1.2.1 ^ 2 + w.1.2.2 ^ 2 :=
      Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
    have e' : (G (t, w)).1 ^ 2 + (G (t, w)).2 ^ 2 = w.1.2.1 ^ 2 + w.1.2.2 ^ 2 := by
      rw [← hr2]
      exact hsq _ _
    refine ⟨mul_nonneg hr (Real.sin_nonneg_of_nonneg_of_le_pi (hGθ t w).1 (hGθ t w).2), ?_⟩
    change (w.1.1 ∉ inner e ∧ (G (t, w)).1 ^ 2 + (G (t, w)).2 ^ 2 = 1) ∨
      (w.1.1 ∈ rim e ∧ (G (t, w)).1 ^ 2 + (G (t, w)).2 ^ 2 ≤ 1)
    rw [e']
    exact w.2.2
  have hm₁mem : ∀ w : X, (w.1.1, ((0 : ℝ), height w)) ∈ X := fun w => by
    have h := hGmem 1 w
    have e' : G (1, w) = (0, height w) := by
      change (height w * Real.sin ((1 - ((1 : unitInterval) : ℝ)) * θ w),
        height w * Real.cos ((1 - ((1 : unitInterval) : ℝ)) * θ w)) = _
      simp
    rwa [e'] at h
  have hm₁c : Continuous fun w : X => (w.1.1, ((0 : ℝ), height w)) :=
    (continuous_fst.comp continuous_subtype_val).prodMk (continuous_const.prodMk hheightc)
  set m₁ : C(X, X) := ⟨fun w => ⟨_, hm₁mem w⟩, hm₁c.subtype_mk hm₁mem⟩ with hm₁
  have hH₁ : (ContinuousMap.id X).Homotopic m₁ := ⟨{
    toFun := fun z => ⟨(z.2.1.1, G z), hGmem z.1 z.2⟩
    continuous_toFun := Continuous.subtype_mk
      ((continuous_fst.comp (continuous_subtype_val.comp continuous_snd)).prodMk hGc) _
    map_zero_left := fun w => by
      refine Subtype.ext (Prod.ext rfl ?_)
      have h := norm_mul_sin_cos_angle w.1.2.1 w.1.2.2
      change (height w * Real.sin ((1 - ((0 : unitInterval) : ℝ)) * θ w),
        height w * Real.cos ((1 - ((0 : unitInterval) : ℝ)) * θ w)) = w.1.2
      simp only [Set.Icc.coe_zero, sub_zero, one_mul]
      exact Prod.ext h.1 h.2
    map_one_left := fun w => by
      refine Subtype.ext (Prod.ext rfl ?_)
      change (height w * Real.sin ((1 - ((1 : unitInterval) : ℝ)) * θ w),
        height w * Real.cos ((1 - ((1 : unitInterval) : ℝ)) * θ w)) = (0, height w)
      simp }⟩
  have hR2 : ∀ (t : unitInterval) (w : X),
      (w.1.1, ((0 : ℝ), (1 - (t : ℝ)) * height w + t)) ∈ X := fun t w => by
    have h₁ : 0 ≤ 1 - (t : ℝ) := sub_nonneg.2 t.2.2
    have hr : 0 ≤ height w := Real.sqrt_nonneg _
    have hr1 := hheight1 w
    have ht0 := t.2.1
    refine ⟨le_rfl, ?_⟩
    have hb : (1 - (t : ℝ)) * height w + t ≤ 1 := by
      nlinarith [mul_le_mul_of_nonneg_left hr1 h₁]
    have hb0 : 0 ≤ (1 - (t : ℝ)) * height w + t := add_nonneg (mul_nonneg h₁ hr) ht0
    rcases w.2.2 with h | h
    · have h1 : height w = 1 := by
        rw [hheight]
        change √(w.1.2.1 ^ 2 + w.1.2.2 ^ 2) = 1
        rw [h.2, Real.sqrt_one]
      refine Or.inl ⟨h.1, ?_⟩
      change (0 : ℝ) ^ 2 + ((1 - (t : ℝ)) * height w + t) ^ 2 = 1
      rw [h1]
      ring
    · refine Or.inr ⟨h.1, ?_⟩
      change (0 : ℝ) ^ 2 + ((1 - (t : ℝ)) * height w + t) ^ 2 ≤ 1
      nlinarith
  have hH₂ : m₁.Homotopic (i₀.comp pr) := ⟨{
    toFun := fun z => ⟨(z.2.1.1, ((0 : ℝ), (1 - (z.1 : ℝ)) * height z.2 + z.1)), hR2 z.1 z.2⟩
    continuous_toFun := by
      have h₁ : Continuous fun z : unitInterval × X => (z.1 : ℝ) :=
        continuous_subtype_val.comp continuous_fst
      exact Continuous.subtype_mk
        ((continuous_fst.comp (continuous_subtype_val.comp continuous_snd)).prodMk
          (continuous_const.prodMk (((continuous_const.sub h₁).mul
            (hheightc.comp continuous_snd)).add h₁))) _
    map_zero_left := fun w => by
      refine Subtype.ext (Prod.ext rfl (Prod.ext rfl ?_))
      change (1 - ((0 : unitInterval) : ℝ)) * height w + ((0 : unitInterval) : ℝ) = height w
      simp
    map_one_left := fun w => by
      refine Subtype.ext (Prod.ext rfl (Prod.ext rfl ?_))
      change (1 - ((1 : unitInterval) : ℝ)) * height w + ((1 : unitInterval) : ℝ) = 1
      simp }⟩
  have hXe : ContinuousMap.HomotopyEquiv X K :=
    { toFun := pr
      invFun := i₀
      left_inv := (hH₁.trans hH₂).symm
      right_inv := hpri ▸ ContinuousMap.Homotopic.refl _ }
  exact hXe.contractibleSpace

theorem chartSign_neg (M : OrientedHomotopySphere.{u} n)
    (φ : OpenPartialHomeomorph M.space (Fin n → ℝ)) (x : M.space) (hx : x ∈ φ.source) :
    chartSign M.neg φ x hx = -chartSign M φ x hx := by
  have h : modelClass M.neg = -modelClass M := by
    unfold modelClass
    exact map_neg _ _
  have h' : modelLocalClass M.neg (modelHomeomorph M.neg x) =
      -modelLocalClass M (modelHomeomorph M x) := by
    unfold modelLocalClass
    rw [h]
    exact (congrArg _ (map_neg _ _)).trans (map_neg _ _)
  unfold chartSign
  rw [h']
  exact (congrArg _ (map_neg _ _)).trans (map_neg _ _)

theorem isSmoothEmbedding_comp_diffeomorph {M M' V : Type u} [TopologicalSpace M]
    [ChartedSpace (Fin n → ℝ) M] [IsManifold (closedModel n) ∞ M] [TopologicalSpace M']
    [ChartedSpace (Fin n → ℝ) M'] [IsManifold (closedModel n) ∞ M'] [TopologicalSpace V]
    [ChartedSpace (ManifoldHalfSpace (n + 1)) V] [IsManifold (manifoldModel (n + 1)) ∞ V]
    {f : M' → V}
    (hf : Manifold.IsSmoothEmbedding (closedModel n) (manifoldModel (n + 1)) ∞ f)
    (φ : M ≃ₘ⟮closedModel n, closedModel n⟯ M') :
    Manifold.IsSmoothEmbedding (closedModel n) (manifoldModel (n + 1)) ∞ (f ∘ φ) := by
  have hc : Continuous (f ∘ φ) := hf.isEmbedding.continuous.comp φ.continuous
  refine ⟨?_, hf.isEmbedding.comp φ.toHomeomorph.isEmbedding⟩
  have h := hf.isImmersion
  refine Manifold.IsImmersionOfComplement.isImmersion (F := h.complement) fun x => ?_
  have hx := h.isImmersionOfComplement_complement (φ x)
  set dom := φ.toHomeomorph.transOpenPartialHomeomorph hx.domChart with hdom
  have hdommem : dom ∈ IsManifold.maximalAtlas (closedModel n) ∞ M := by
    refine OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _ ?_ ?_
    · exact (contMDiffOn_of_mem_maximalAtlas hx.domChart_mem_maximalAtlas).comp
        φ.contMDiff.contMDiffOn fun y hy => hy
    · exact φ.symm.contMDiff.comp_contMDiffOn
        (contMDiffOn_symm_of_mem_maximalAtlas hx.domChart_mem_maximalAtlas)
  refine Manifold.IsImmersionAtOfComplement.mk_of_continuousAt hc.continuousAt hx.equiv dom
    hx.codChart hx.mem_domChart_source hx.mem_codChart_source hdommem
    hx.codChart_mem_maximalAtlas fun w hw => ?_
  have h₁ := hx.writtenInCharts hw
  change hx.codChart.extend (manifoldModel (n + 1))
    (f (φ (φ.symm ((hx.domChart.extend (closedModel n)).symm w)))) = _
  rw [φ.apply_symm_apply]
  exact h₁

theorem exists_contractible_bound_of_neg (hn : 5 ≤ n) {M P : OrientedHomotopySphere.{u} n}
    (h : ConnectedSum M M.neg P) :
    ∃ (V : CompactManifold.{u} (manifoldModel (n + 1)))
      (_ : BoundaryParametrization P.toCompactManifold V), ContractibleSpace V := by
  have : NeZero n := ⟨by omega⟩
  have : PathConnectedSpace M.space := M.pathConnectedSpace (by omega)
  obtain ⟨p⟩ : Nonempty M.space := inferInstance
  obtain ⟨d₀, h₀, -, -, q₀⟩ := exists_positiveDisc M p isOpen_univ (mem_univ _)
  set f := discChart h₀ with hf
  set e : OpenPartialHomeomorph (Fin n → ℝ) M.space :=
    (Homeomorph.smulOfNeZero (1 / 2 : ℝ) (by norm_num)).transOpenPartialHomeomorph f with he
  have hea : ∀ x, e x = f ((1 / 2 : ℝ) • x) := fun _ => rfl
  have hfsrc : ∀ w : Fin n → ℝ, w ∈ f.source ↔ coordinateNorm w < 1 := fun w => by
    rw [hf, discChart_source, mem_preimage, mem_ball_zero_iff, coordinateNorm_eq_norm]
  have hesrc : e.source = {x | coordinateNorm x < 2} := by
    ext x
    change (1 / 2 : ℝ) • x ∈ f.source ↔ coordinateNorm x < 2
    rw [hfsrc, coordinateNorm_smul (by norm_num)]
    constructor <;> intro h <;> linarith
  have hesm : ContMDiffOn (closedModel n) (closedModel n) ∞ e e.source := by
    have h₁ : ContMDiff (closedModel n) (closedModel n) ∞ fun x : Fin n → ℝ => (1 / 2 : ℝ) • x :=
      (contDiff_id.const_smul (1 / 2 : ℝ)).contMDiff
    exact (contMDiffOn_discChart h₀).comp h₁.contMDiffOn fun x hx => hx
  have hesymm : ContMDiffOn (closedModel n) (closedModel n) ∞ e.symm e.target := by
    have h₁ : ContMDiff (closedModel n) (closedModel n) ∞ fun x : Fin n → ℝ => (2 : ℝ) • x :=
      (contDiff_id.const_smul (2 : ℝ)).contMDiff
    have h₂ := h₁.comp_contMDiffOn (contMDiffOn_discChart_symm h₀)
    refine (h₂.mono fun x hx => hx).congr fun x _ => ?_
    change (Homeomorph.smulOfNeZero (1 / 2 : ℝ) _).symm (f.symm x) = (2 : ℝ) • f.symm x
    rw [Homeomorph.smulOfNeZero_symm_apply]
    norm_num
  have hsub : ∀ z : openUnitBall n, (discCoords n).symm z.1 ∈ e.source := fun z => by
    rw [hesrc]
    change coordinateNorm _ < 2
    rw [coordinateNorm_eq_norm, (discCoords n).apply_symm_apply]
    exact lt_trans (mem_ball_zero_iff.1 z.2) one_lt_two
  set d : openUnitBall n → M.space := fun z => e ((discCoords n).symm z.1) with hd
  have hdsm : IsSmoothOpenEmbedding (𝓡 n) (closedModel n) d := by
    have : Nonempty (openUnitBall n) := ⟨ballCenter n⟩
    have hval : ContMDiff (𝓡 n) (𝓡 n) ∞ (fun z : openUnitBall n => z.1) :=
      contMDiff_subtype_val
    have h₁ : ContMDiff (𝓡 n) (closedModel n) ∞
        (fun z : openUnitBall n => (discCoords n).symm z.1) :=
      (discCoords n).symm.contDiff.contMDiff.comp hval
    classical
    set g : M.space → openUnitBall n := fun y =>
      if h : discCoords n (e.symm y) ∈ openUnitBall n then ⟨_, h⟩ else ballCenter n with hg
    refine isSmoothOpenEmbedding_of_local_inverse (fun z w hzw => ?_) (fun z => ?_)
      fun z => ?_
    · have h₂ := e.injOn (hsub z) (hsub w) hzw
      exact Subtype.ext ((discCoords n).symm.injective h₂)
    · exact (hesm.contMDiffAt (e.open_source.mem_nhds (hsub z))).comp z h₁.contMDiffAt
    · have h₂ : discCoords n (e.symm (d z)) = z.1 := by
        rw [hd, e.left_inv (hsub z), (discCoords n).apply_symm_apply]
      have h₃ : discCoords n (e.symm (d z)) ∈ openUnitBall n := h₂.symm ▸ z.2
      have hdz : d z ∈ e.target := e.map_source (hsub z)
      have h₄ : ContMDiffAt (closedModel n) (𝓡 n) ∞ (fun y => discCoords n (e.symm y)) (d z) :=
        ContMDiffAt.comp (g := discCoords n) (f := e.symm) (d z)
          (discCoords n).contDiff.contMDiff.contMDiffAt
          (hesymm.contMDiffAt (e.open_target.mem_nhds hdz))
      have h₅ : ∀ᶠ y in 𝓝 (d z), y ∈ e.target ∧ discCoords n (e.symm y) ∈ openUnitBall n :=
        Filter.Eventually.and (e.open_target.mem_nhds hdz)
          (h₄.continuousAt.preimage_mem_nhds ((openUnitBall n).isOpen.mem_nhds h₃))
      refine ⟨g, ?_, ?_, ?_⟩
      · refine contMDiffAt_opens (h₄.congr_of_eventuallyEq ?_)
        filter_upwards [h₅] with y hy
        exact congrArg Subtype.val (dite_eq_left hy.2)
      · exact (dite_eq_left h₃).trans (Subtype.ext h₂)
      · filter_upwards [h₅] with y hy
        have hgy : (g y).1 = discCoords n (e.symm y) :=
          congrArg Subtype.val (dite_eq_left hy.2)
        change e ((discCoords n).symm (g y).1) = y
        rw [hgy, (discCoords n).symm_apply_apply, e.right_inv hy.1]
  have hp₁ : IsPositiveDisc hdsm := by
    refine isPositiveChart_of_det_pos _ fun x hx => ⟨f.symm, q₀, ?_⟩
    change x ∈ (discChart hdsm).target at hx
    rw [discChart_target] at hx
    obtain ⟨z, rfl⟩ := hx
    set w₀ : Fin n → ℝ := (1 / 2 : ℝ) • (discCoords n).symm z.1 with hw₀
    have hw₀n : coordinateNorm w₀ < 1 / 2 := by
      rw [hw₀, coordinateNorm_smul (by norm_num), coordinateNorm_eq_norm,
        (discCoords n).apply_symm_apply]
      have := mem_ball_zero_iff.1 z.2
      linarith
    have hw₀s : w₀ ∈ f.source := (hfsrc _).2 (by linarith)
    have hdz : d z = f w₀ := rfl
    have hφx : f.symm (d z) = w₀ := by rw [hdz, f.left_inv hw₀s]
    refine ⟨hdz ▸ f.map_source hw₀s, ?_⟩
    have heq : (f.symm.symm.trans (discChart hdsm).symm : (Fin n → ℝ) → (Fin n → ℝ))
        =ᶠ[𝓝 w₀] fun w => (2 : ℝ) • w := by
      have ho : IsOpen {w : Fin n → ℝ | coordinateNorm w < 1 / 2} :=
        isOpen_lt continuous_coordinateNorm continuous_const
      filter_upwards [ho.mem_nhds hw₀n] with w (hw : coordinateNorm w < 1 / 2)
      have h₂ : (2 : ℝ) • w ∈ (discChart hdsm).source := by
        rw [discChart_source, mem_preimage, mem_ball_zero_iff, ← coordinateNorm_eq_norm,
          coordinateNorm_smul (by norm_num)]
        linarith
      have h₃ : discChart hdsm ((2 : ℝ) • w) = f w := by
        have h₄ : discCoords n ((2 : ℝ) • w) ∈ openUnitBall n := by
          rwa [discChart_source] at h₂
        rw [discChart_apply hdsm h₄]
        change e ((discCoords n).symm (discCoords n ((2 : ℝ) • w))) = f w
        rw [(discCoords n).symm_apply_apply, hea, smul_smul]
        norm_num
      change (discChart hdsm).symm (f w) = (2 : ℝ) • w
      rw [← h₃, (discChart hdsm).left_inv h₂]
    have h2 : HasFDerivAt (fun w : Fin n → ℝ => (2 : ℝ) • w)
        ((2 : ℝ) • ContinuousLinearMap.id ℝ (Fin n → ℝ)) w₀ :=
      (hasFDerivAt_id w₀).const_smul (2 : ℝ)
    rw [hφx, heq.fderiv_eq, h2.fderiv]
    change 0 < LinearMap.det ((2 : ℝ) • (LinearMap.id : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)))
    rw [LinearMap.det_smul, LinearMap.det_id, mul_one]
    exact pow_pos two_pos _
  have hp₂ : IsPositiveDisc (M := M.neg) (isSmoothOpenEmbedding_comp_ballReflect
      (M := M.neg) hdsm) := by
    refine (isPositiveDisc_or_reflect (M := M.neg) hdsm).resolve_left fun h => ?_
    have hm : d (ballCenter n) ∈ (discChart hdsm).symm.source := by
      change d (ballCenter n) ∈ (discChart hdsm).target
      rw [discChart_target]
      exact mem_range_self _
    have h₁ := (isPositiveChart_iff M.neg _).1 h _ hm
    have h₂ := (isPositiveChart_iff M _).1 hp₁ _ hm
    have h₃ : -chartSign M (discChart hdsm).symm (d (ballCenter n)) hm = generatorSign.{u} n :=
      (chartSign_neg M _ _ hm).symm.trans h₁
    rw [h₂] at h₃
    rcases Int.isUnit_iff.1 (isUnit_generatorSign.{u} n) with h₄ | h₄ <;> rw [h₄] at h₃ <;>
      omega
  obtain ⟨P', c, hc₁, hc₂⟩ := exists_connectedSum_of_discs hn M M.neg d d hdsm hdsm hp₁ hp₂
  obtain ⟨V, β, hV⟩ := exists_contractible_bound_of_discs hn M e hesrc hesm hesymm d
    (fun _ => rfl) P' c hc₁ hc₂
  obtain ⟨g⟩ := nonempty_orientedDiffeomorph_of_connectedSum hn h c
  let β' : BoundaryParametrization P.toCompactManifold V :=
    { toFun := β.toFun ∘ g.toDiffeomorph
      isSmoothEmbedding := isSmoothEmbedding_comp_diffeomorph β.isSmoothEmbedding g.toDiffeomorph
      range_eq := (g.toDiffeomorph.surjective.range_comp β.toFun).trans β.range_eq }
  exact ⟨V, β', hV⟩

end Novikov.HomotopySphere
