module

public import Novikov.HomotopySphere.Basic
public import Novikov.HomotopySphere.EvenSurgery.Plumbing.Framing
public import Novikov.HomotopySphere.Gluing
public import Novikov.HomotopySphere.Collar
public import Novikov.HomotopySphere.Framed.Parallelizable.Bounds

@[expose] public section

noncomputable section

open Set Function Metric Topology Module
open scoped Manifold ContDiff

namespace Novikov.HomotopySphere.EvenSurgery

open SmoothCobordism (closedModel CompactManifold BoundaryParametrization IsSmoothOpenEmbedding
  HandleSphere)

variable {n : ℕ}

def discEquation (n : ℕ) (p : Fin (n + 2) → ℝ) : Fin 1 → ℝ :=
  fun _ => p 0 + ∑ i : Fin (n + 1), p i.succ ^ 2 - 1

theorem contDiff_discEquation : ContDiff ℝ ∞ (discEquation n) :=
  contDiff_pi.mpr fun _ => ((contDiff_apply ℝ (fun _ => ℝ) 0).add
    (ContDiff.sum fun i _ => (contDiff_apply ℝ (fun _ => ℝ) i.succ).pow 2)).sub contDiff_const

theorem fderiv_discEquation (p w : Fin (n + 2) → ℝ) :
    fderiv ℝ (discEquation n) p w =
      fun _ => w 0 + ∑ i : Fin (n + 1), 2 * p i.succ * w i.succ := by
  have h : HasFDerivAt (discEquation n)
      (ContinuousLinearMap.pi fun _ : Fin 1 =>
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 2) => ℝ) 0 +
          ∑ i : Fin (n + 1), (2 * p i.succ) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 2) => ℝ) i.succ) p := by
    refine hasFDerivAt_pi.mpr fun _ => ?_
    refine ((hasFDerivAt_apply (𝕜 := ℝ) 0 p).add (HasFDerivAt.fun_sum fun i _ => ?_)).sub_const 1
    have := (hasFDerivAt_apply (𝕜 := ℝ) i.succ p).pow 2
    simpa [pow_one, two_smul, two_mul, add_smul] using this
  rw [h.fderiv]
  funext _
  simp

def discLevel (n : ℕ) : Framed.RegularLevel (n + 2) n 1 where
  dom := univ
  isOpen_dom := isOpen_univ
  map := discEquation n
  height p := p 0
  contDiffOn_map := contDiff_discEquation.contDiffOn
  contDiffOn_height := (contDiff_apply ℝ (fun _ => ℝ) 0).contDiffOn
  dim_eq := rfl
  isCompact := by
    have closed : IsClosed {p : Fin (n + 2) → ℝ | p ∈ univ ∧ discEquation n p = 0 ∧ 0 ≤ p 0} :=
      (isClosed_univ.inter ((isClosed_eq contDiff_discEquation.continuous continuous_const).inter
        (isClosed_le continuous_const (continuous_apply 0))))
    refine (isCompact_closedBall (0 : Fin (n + 2) → ℝ) 1).of_isClosed_subset closed fun p hp => ?_
    have e := congrFun hp.2.1 0
    change p 0 + ∑ i : Fin (n + 1), p i.succ ^ 2 - 1 = 0 at e
    have sum0 : 0 ≤ ∑ i : Fin (n + 1), p i.succ ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    rw [Real.norm_eq_abs]
    induction i using Fin.cases with
    | zero =>
      rw [abs_of_nonneg hp.2.2]
      linarith
    | succ i =>
      have one : p i.succ ^ 2 ≤ ∑ j : Fin (n + 1), p j.succ ^ 2 :=
        Finset.single_le_sum (f := fun j : Fin (n + 1) => p j.succ ^ 2)
          (fun j _ => sq_nonneg _) (Finset.mem_univ i)
      have h0 := hp.2.2
      exact abs_le_one_iff_mul_self_le_one.mpr (by nlinarith)
  surjective_fderiv p _ _ _ a := by
    refine ⟨Pi.single 0 (a 0), ?_⟩
    rw [fderiv_discEquation]
    funext i
    rw [Fin.fin_one_eq_zero i]
    simp [Fin.succ_ne_zero]
  surjective_boundary p _ hp h0 := by
    have e := congrFun hp 0
    change p 0 + ∑ i : Fin (n + 1), p i.succ ^ 2 - 1 = 0 at e
    obtain ⟨j, hj⟩ : ∃ j : Fin (n + 1), p j.succ ≠ 0 := by
      by_contra h
      push Not at h
      rw [h0, Finset.sum_eq_zero fun i _ => by rw [h i]; ring] at e
      norm_num at e
    rintro ⟨a, t⟩
    let w : Fin (n + 2) → ℝ := Pi.single 0 t + Pi.single j.succ ((a 0 - t) / (2 * p j.succ))
    have w0 : w 0 = t := by
      simp [w, (Fin.succ_ne_zero j).symm]
    refine ⟨w, Prod.ext ?_ ?_⟩
    · change fderiv ℝ (discEquation n) p w = a
      rw [fderiv_discEquation]
      funext i
      rw [Fin.fin_one_eq_zero i, w0]
      have value : ∀ l : Fin (n + 1), w l.succ = if l = j then (a 0 - t) / (2 * p j.succ) else 0 := by
        intro l
        simp [w, Pi.single_apply, Fin.succ_ne_zero]
      simp only [value, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      have : (2 : ℝ) * p j.succ ≠ 0 := mul_ne_zero two_ne_zero hj
      field_simp
      ring
    · change fderiv ℝ (fun q : Fin (n + 2) → ℝ => q 0) p w = t
      rw [(hasFDerivAt_apply (𝕜 := ℝ) 0 p).fderiv]
      exact w0

abbrev Disc (n : ℕ) : Type := (discLevel n).Carrier

def discHomeomorph (n : ℕ) : Disc n ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 := by
  have sq : ∀ y : EuclideanSpace ℝ (Fin (n + 1)), ∑ i, y i ^ 2 = ‖y‖ ^ 2 := fun y => by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ => by rw [Real.norm_eq_abs, sq_abs]
  have equation : ∀ p : Disc n, p.1 0 + ‖WithLp.toLp 2 (Fin.tail p.1)‖ ^ 2 = 1 := by
    intro p
    have e := congrFun p.2.2.1 0
    change p.1 0 + ∑ i : Fin (n + 1), p.1 i.succ ^ 2 - 1 = 0 at e
    have s : ∑ i : Fin (n + 1), p.1 i.succ ^ 2 = ‖WithLp.toLp 2 (Fin.tail p.1)‖ ^ 2 :=
      sq (WithLp.toLp 2 (Fin.tail p.1))
    linarith
  have back : ∀ y : closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
      (Fin.cons (1 - ‖y.1‖ ^ 2) (WithLp.ofLp y.1) : Fin (n + 2) → ℝ) ∈ (discLevel n).carrierSet := by
    intro y
    have le : ‖y.1‖ ≤ 1 := mem_closedBall_zero_iff.mp y.2
    refine ⟨mem_univ _, funext fun _ => ?_, ?_⟩
    · change (Fin.cons (1 - ‖y.1‖ ^ 2) (WithLp.ofLp y.1) : Fin (n + 2) → ℝ) 0 +
        ∑ i : Fin (n + 1),
          (Fin.cons (1 - ‖y.1‖ ^ 2) (WithLp.ofLp y.1) : Fin (n + 2) → ℝ) i.succ ^ 2 - 1 = 0
      simp only [Fin.cons_zero, Fin.cons_succ]
      rw [sq y.1]
      ring
    · change 0 ≤ (Fin.cons (1 - ‖y.1‖ ^ 2) (WithLp.ofLp y.1) : Fin (n + 2) → ℝ) 0
      rw [Fin.cons_zero]
      have := pow_le_one₀ (n := 2) (norm_nonneg y.1) le
      linarith
  exact
    { toFun := fun p => ⟨WithLp.toLp 2 (Fin.tail p.1), mem_closedBall_zero_iff.mpr (by
        have h0 : 0 ≤ p.1 0 := p.2.2.2
        have e := equation p
        nlinarith [norm_nonneg (WithLp.toLp 2 (Fin.tail p.1))])⟩
      invFun := fun y => ⟨Fin.cons (1 - ‖y.1‖ ^ 2) (WithLp.ofLp y.1), back y⟩
      left_inv := fun p => by
        refine Subtype.ext ?_
        change (Fin.cons (1 - ‖WithLp.toLp 2 (Fin.tail p.1)‖ ^ 2) (Fin.tail p.1) :
          Fin (n + 2) → ℝ) = p.1
        have e := equation p
        rw [show 1 - ‖WithLp.toLp 2 (Fin.tail p.1)‖ ^ 2 = p.1 0 by linarith, Fin.cons_self_tail]
      right_inv := fun y => by
        refine Subtype.ext ?_
        change WithLp.toLp 2 (Fin.tail (Fin.cons (1 - ‖y.1‖ ^ 2) (WithLp.ofLp y.1) :
          Fin (n + 2) → ℝ)) = y.1
        rw [Fin.tail_cons]
      continuous_toFun := ((PiLp.continuous_toLp 2 _).comp
        (continuous_pi fun i => (continuous_apply i.succ).comp continuous_subtype_val)).subtype_mk _
      continuous_invFun := by
        refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
        induction i using Fin.cases with
        | zero =>
          simp only [Fin.cons_zero]
          exact continuous_const.sub (continuous_subtype_val.norm.pow 2)
        | succ i =>
          simp only [Fin.cons_succ]
          exact (continuous_apply i).comp
            ((PiLp.continuous_ofLp 2 _).comp continuous_subtype_val) }

def discBoundaryPoint (n : ℕ) (u : HandleSphere (n + 1)) : Disc n :=
  (discHomeomorph n).symm ⟨u.1, sphere_subset_closedBall u.2⟩

theorem discBoundaryPoint_val (u : HandleSphere (n + 1)) :
    (discBoundaryPoint n u).1 = Fin.cons 0 (WithLp.ofLp u.1) := by
  change (Fin.cons (1 - ‖u.1‖ ^ 2) (WithLp.ofLp u.1) : Fin (n + 2) → ℝ) = _
  rw [mem_sphere_zero_iff_norm.mp u.2, one_pow, sub_self]

theorem isSmoothEmbedding_discBoundary (M : OrientedHomotopySphere.{0} n)
    (e : M.space ≃ₘ⟮closedModel n, 𝓡 n⟯ HandleSphere (n + 1)) :
    Manifold.IsSmoothEmbedding (closedModel n) (manifoldModel (n + 1)) ∞
        (fun x => discBoundaryPoint n (e x)) ∧
      range (fun x => discBoundaryPoint n (e x)) =
        (manifoldModel (n + 1)).boundary (Disc n) := by
  let R := discLevel n
  set T : EuclideanSpace ℝ (Fin (n + 2)) ≃L[ℝ] (Fin (n + 2) → ℝ) :=
    EuclideanSpace.equiv (Fin (n + 2)) ℝ with hT
  set j : Disc n → EuclideanSpace ℝ (Fin (n + 2)) := fun y => T.symm y.1 with hj
  have hloc : ∀ z : Disc n, Nonempty (Framed.LocalCoordinates n j z) := by
    intro z
    set c := R.chartData z with hc
    have hval : ∀ y : Disc n, y ∈ (chartAt (ManifoldHalfSpace (n + 1)) z).source →
        y.1 ∈ c.source := fun _ hy => hy
    have hext : ∀ y : Disc n, y ∈ (chartAt (ManifoldHalfSpace (n + 1)) z).source →
        extChartAt (manifoldModel (n + 1)) z y = (c.toFun y.1).1 :=
      fun y hy => R.halfChart_apply (c := c) (p := z) (z := y) hy
    have hsnd : ∀ y : Disc n, y ∈ (chartAt (ManifoldHalfSpace (n + 1)) z).source →
        c.toFun y.1 = ((c.toFun y.1).1, 0) := fun y hy => R.toFun_eq_of_mem (hval y hy) y.2
    exact ⟨{
      ψ := fun w => (c.toFun (T w)).1
      H := fun w => T.symm (c.invFun (w, 0))
      O := T ⁻¹' c.source
      P := {w | (w, (0 : Fin 1 → ℝ)) ∈ c.target}
      isOpen_O := c.isOpen_source.preimage T.continuous
      isOpen_P := c.isOpen_target.preimage (continuous_id.prodMk continuous_const)
      contDiffOn_ψ := contDiff_fst.comp_contDiffOn
        (c.contDiffOn_toFun.comp T.contDiff.contDiffOn fun _ hw => hw)
      contDiffOn_H := T.symm.contDiff.comp_contDiffOn
        (c.contDiffOn_invFun.comp (contDiff_id.prodMk contDiff_const).contDiffOn fun _ hw => hw)
      mem_O := fun y hy => by
        change T (T.symm y.1) ∈ c.source
        rw [T.apply_symm_apply]
        exact hval y hy
      mem_P := fun y hy => by
        change (extChartAt (manifoldModel (n + 1)) z y, (0 : Fin 1 → ℝ)) ∈ c.target
        rw [hext y hy, ← hsnd y hy]
        exact c.map_source (hval y hy)
      ψ_eq := fun y hy => by
        change (c.toFun (T (T.symm y.1))).1 = _
        rw [T.apply_symm_apply, hext y hy]
      H_eq := fun y hy => by
        change T.symm (c.invFun (extChartAt (manifoldModel (n + 1)) z y, 0)) = T.symm y.1
        rw [hext y hy, ← hsnd y hy, c.left_inv _ (hval y hy)] }⟩
  set β : M.space → Disc n := fun x => discBoundaryPoint n (e x) with hβ
  have hβc : Continuous β :=
    (discHomeomorph n).symm.continuous.comp
      ((continuous_subtype_val.comp e.continuous).subtype_mk _)
  have hβinj : Injective β := by
    intro x y h
    have h' := (discHomeomorph n).symm.injective h
    exact e.injective (Subtype.ext (congrArg (fun v => v.1) h'))
  have hboundary : ∀ y : Disc n, y ∈ (manifoldModel (n + 1)).boundary (Disc n) ↔ y.1 0 = 0 :=
    fun y => R.isBoundaryPoint_iff y
  have hrange : range β = (manifoldModel (n + 1)).boundary (Disc n) := by
    ext y
    rw [hboundary]
    constructor
    · rintro ⟨x, rfl⟩
      change (discBoundaryPoint n (e x)).1 0 = 0
      rw [discBoundaryPoint_val, Fin.cons_zero]
    · intro h0
      have eq := congrFun y.2.2.1 0
      change y.1 0 + ∑ i : Fin (n + 1), y.1 i.succ ^ 2 - 1 = 0 at eq
      have unit : WithLp.toLp 2 (Fin.tail y.1) ∈ sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 := by
        rw [mem_sphere_zero_iff_norm, ← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero,
          EuclideanSpace.norm_sq_eq]
        rw [h0, zero_add, sub_eq_zero] at eq
        rw [← eq]
        exact Finset.sum_congr rfl fun i _ => by
          rw [Real.norm_eq_abs, sq_abs]
          rfl
      refine ⟨e.symm ⟨_, unit⟩, Subtype.ext ?_⟩
      change (discBoundaryPoint n (e (e.symm ⟨_, unit⟩))).1 = y.1
      rw [e.apply_symm_apply, discBoundaryPoint_val]
      change (Fin.cons 0 (Fin.tail y.1) : Fin (n + 2) → ℝ) = y.1
      rw [← h0, Fin.cons_self_tail]
  have cons : ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin (n + 1)) =>
      T.symm (Fin.cons 0 (WithLp.ofLp v) : Fin (n + 2) → ℝ) := by
    refine T.symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
    induction i using Fin.cases with
    | zero => simpa only [Fin.cons_zero] using contDiff_const
    | succ i =>
      simp only [Fin.cons_succ]
      exact (contDiff_apply ℝ (fun _ => ℝ) i).comp PiLp.contDiff_ofLp
  have hjβ : j ∘ β = fun x => T.symm (Fin.cons 0 (WithLp.ofLp (e x).1) : Fin (n + 2) → ℝ) := by
    funext x
    exact congrArg T.symm (discBoundaryPoint_val (e x))
  have coe : ContMDiff (closedModel n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) ∞
      fun x => (e x).1 := contMDiff_coe_sphere.comp e.contMDiff
  have hjβs : ContMDiff (closedModel n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 2))) ∞ (j ∘ β) := by
    rw [hjβ]
    exact cons.comp_contMDiff coe
  have hjβd : ∀ x (v : TangentSpace (closedModel n) x),
      mfderiv (closedModel n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 2))) (j ∘ β) x v = 0 →
        v = 0 := by
    intro x v hv
    have h1 : (∞ : WithTop ℕ∞) ≠ 0 := by simp
    let π : EuclideanSpace ℝ (Fin (n + 2)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
      (EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm.toContinuousLinearMap.comp
        ((ContinuousLinearMap.pi fun i : Fin (n + 1) =>
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 2) => ℝ) i.succ).comp
            T.toContinuousLinearMap)
    have back : π ∘ (j ∘ β) = fun x => (e x).1 := by
      funext y
      rw [hjβ]
      refine PiLp.ext fun i => ?_
      change (T (T.symm (Fin.cons 0 (WithLp.ofLp (e y).1) : Fin (n + 2) → ℝ))) i.succ = (e y).1 i
      rw [T.apply_symm_apply, Fin.cons_succ]
    have hc := mfderiv_comp (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 2)))) x (g := π)
      (f := j ∘ β) (π.contDiff.contMDiff.mdifferentiableAt h1) (hjβs.mdifferentiableAt h1)
    rw [back] at hc
    have zero : mfderiv (closedModel n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))
        (fun x => (e x).1) x v = 0 := by
      refine (DFunLike.congr_fun hc v).trans ?_
      change mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 2))) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) π
        ((j ∘ β) x) (mfderiv (closedModel n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 2)))
          (j ∘ β) x v) = 0
      rw [hv]
      exact map_zero _
    have chain := mfderiv_comp (I' := 𝓡 n) x
      (g := ((↑) : HandleSphere (n + 1) → EuclideanSpace ℝ (Fin (n + 1)))) (f := e)
      (contMDiff_coe_sphere.mdifferentiableAt h1) (e.contMDiff.mdifferentiableAt h1)
    have zero' := (DFunLike.congr_fun chain v).symm.trans zero
    change mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))
      (Subtype.val : HandleSphere (n + 1) → EuclideanSpace ℝ (Fin (n + 1))) (e x)
      (mfderiv (closedModel n) (𝓡 n) e x v) = 0 at zero'
    have h2 : mfderiv (closedModel n) (𝓡 n) e x v = 0 :=
      injective_mvfderiv_subtypeVal_sphere (n := n) (E := EuclideanSpace ℝ (Fin (n + 1))) (e x)
        (zero'.trans (map_zero _).symm)
    have inj := ((e.isLocalDiffeomorph x).mfderivToContinuousLinearEquiv h1).injective
    exact inj (h2.trans (map_zero _).symm)
  exact ⟨Framed.isSmoothEmbedding_of_boundary hloc hβc hβinj
    (fun x => by rw [← hrange]; exact mem_range_self x) hjβs hjβd, hrange⟩

theorem exists_capped (hn : 1 ≤ n) (M : OrientedHomotopySphere.{0} n)
    (e : M.space ≃ₘ⟮closedModel n, 𝓡 n⟯ HandleSphere (n + 1))
    (V : CompactManifold.{0} (manifoldModel (n + 1)))
    (β : BoundaryParametrization M.toCompactManifold V) :
    ∃ (W : CompactManifold.{0} (manifoldModel (n + 1))) (ι : C(V, W))
      (D : C(closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, W)),
      (manifoldModel (n + 1)).boundary W = ∅ ∧ IsEmbedding ι ∧ IsEmbedding D ∧
        range ι ∪ range D = univ ∧ range ι ∩ range D = range (fun x => ι (β x)) ∧
        (∀ x, D ⟨(e x).1, sphere_subset_closedBall (e x).2⟩ = ι (β x)) ∧
        ∀ v y, ι v = D y → ∃ x, v = β x ∧
          (y : EuclideanSpace ℝ (Fin (n + 1))) = (e x).1 := by
  have : Nonempty M.space := by
    have := M.pathConnectedSpace hn
    exact PathConnectedSpace.nonempty
  have : Nonempty M.toCompactManifold := this
  obtain ⟨smooth, hrange⟩ := isSmoothEmbedding_discBoundary M e
  let D₀ : CompactManifold.{0} (manifoldModel (n + 1)) := (discLevel n).toCompactManifold
  let iD : M.toCompactManifold → D₀ := fun x => discBoundaryPoint n (e x)
  obtain ⟨κ₁, h₁, hκ₁⟩ := exists_collar β.isSmoothEmbedding (by rw [β.range_eq])
  obtain ⟨κ₂, h₂, hκ₂⟩ := exists_collar (show Manifold.IsSmoothEmbedding (closedModel n)
    (manifoldModel (n + 1)) ∞ iD from smooth)
    (by rw [show range iD = (manifoldModel (n + 1)).boundary D₀ from hrange])
  obtain ⟨W, j₁, j₂, hj₁, hj₂, hglue, hcover, hinter, -, -, hbd⟩ :=
    exists_glued M.toCompactManifold V D₀ κ₁ κ₂ h₁ h₂
  have hr₁ : (range fun x => κ₁ (x, halfLine 0 le_rfl)) = (manifoldModel (n + 1)).boundary V := by
    rw [show (fun x => κ₁ (x, halfLine 0 le_rfl)) = β from funext hκ₁]
    exact β.range_eq
  have hr₂ : (range fun x => κ₂ (x, halfLine 0 le_rfl)) = (manifoldModel (n + 1)).boundary D₀ := by
    rw [show (fun x => κ₂ (x, halfLine 0 le_rfl)) = iD from funext hκ₂]
    exact hrange
  rw [hr₁, hr₂] at hbd
  let D : C(closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, W) :=
    j₂.comp ((discHomeomorph n).symm : C(_, Disc n))
  have rangeD : range D = range j₂ := by
    change range (j₂ ∘ (discHomeomorph n).symm) = range j₂
    exact (discHomeomorph n).symm.surjective.range_comp _
  refine ⟨W, j₁, D, ?_, (j₁.continuous.isClosedEmbedding hj₁).isEmbedding,
    ((j₂.continuous.isClosedEmbedding hj₂).isEmbedding).comp (discHomeomorph n).symm.isEmbedding,
    ?_, ?_, ?_, ?_⟩
  · rw [hbd, sdiff_self, sdiff_self]
    rw [image_empty, image_empty, union_empty]
  · rw [rangeD]
    exact hcover
  · rw [rangeD]
    have glue : ∀ x, j₁ (β x) = j₂ (iD x) := fun x => by
      have g := hglue x
      rwa [hκ₁, hκ₂] at g
    ext w
    constructor
    · rintro ⟨⟨a, ha⟩, b, hb⟩
      obtain ⟨x, hx, -⟩ := hinter a b (ha.trans hb.symm)
      exact ⟨x, by rw [← ha, hx, hκ₁]⟩
    · rintro ⟨x, rfl⟩
      exact ⟨⟨β x, rfl⟩, iD x, (glue x).symm⟩
  · intro x
    exact (congrArg j₂ (hκ₂ x)).symm.trans ((hglue x).symm.trans (congrArg j₁ (hκ₁ x)))
  · intro v y h
    obtain ⟨x, hx, hy⟩ := hinter v ((discHomeomorph n).symm y) h
    refine ⟨x, hx.trans (hκ₁ x), ?_⟩
    have e2 : (discHomeomorph n).symm y = discBoundaryPoint n (e x) := hy.trans (hκ₂ x)
    have e3 := (discHomeomorph n).symm.injective e2
    exact congrArg Subtype.val e3

end Novikov.HomotopySphere.EvenSurgery
