module

public import Novikov.WallSurgery.Tori.Basic
public import Novikov.WallSurgery.Tori.Signature.DiscFraming
public import Novikov.HomotopySphere.Gluing
public import Novikov.ProjectiveProductManifold

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace Filter
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Tori

open SmoothCobordism (closedModel CompactManifold)
open HomotopySphere.EvenSurgery.Closing (expShift logShift)

section Halved

variable {N : ℕ}

def halfChart (N : ℕ) : OpenPartialHomeomorph (Fin (N + 1) → ℝ) (ManifoldHalfSpace (N + 1)) where
  toFun v := (manifoldModel (N + 1)).symm (expShift v)
  invFun q := logShift q.1
  source := univ
  target := {q | 0 < q.1 0}
  map_source' v _ := by
    change 0 < ((manifoldModel (N + 1)).symm (expShift v)).1 0
    rw [HomotopySphere.EvenSurgery.Closing.model_symm_of_nonneg
      (by rw [HomotopySphere.EvenSurgery.Closing.expShift_zero]; positivity),
      HomotopySphere.EvenSurgery.Closing.expShift_zero]
    exact Real.exp_pos _
  map_target' _ _ := mem_univ _
  left_inv' v _ := by
    rw [HomotopySphere.EvenSurgery.Closing.model_symm_of_nonneg
      (by rw [HomotopySphere.EvenSurgery.Closing.expShift_zero]; positivity),
      HomotopySphere.EvenSurgery.Closing.logShift_expShift]
  right_inv' q hq := by
    rw [HomotopySphere.EvenSurgery.Closing.expShift_logShift hq]
    exact (manifoldModel (N + 1)).left_inv q
  open_source := isOpen_univ
  open_target := isOpen_lt continuous_const ((continuous_apply 0).comp continuous_subtype_val)
  continuousOn_toFun := ((manifoldModel (N + 1)).continuous_symm.comp
    HomotopySphere.EvenSurgery.Closing.contDiff_expShift.continuous).continuousOn
  continuousOn_invFun := HomotopySphere.EvenSurgery.Closing.contDiffOn_logShift.continuousOn.comp
    continuous_subtype_val.continuousOn fun _ h => h

structure Halved (N : ℕ) (X : Type) where
  val : X

variable {X : Type} [TopologicalSpace X]

instance : TopologicalSpace (Halved N X) := TopologicalSpace.induced Halved.val inferInstance

def halvedHomeomorph (N : ℕ) (X : Type) [TopologicalSpace X] : Halved N X ≃ₜ X where
  toFun := Halved.val
  invFun := Halved.mk
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.2 continuous_id

instance [T2Space X] : T2Space (Halved N X) := (halvedHomeomorph N X).symm.t2Space

instance [SecondCountableTopology X] : SecondCountableTopology (Halved N X) :=
  (halvedHomeomorph N X).secondCountableTopology

variable [ChartedSpace (Fin (N + 1) → ℝ) X]

def halvedChart (c : OpenPartialHomeomorph X (Fin (N + 1) → ℝ)) :
    OpenPartialHomeomorph (Halved N X) (ManifoldHalfSpace (N + 1)) :=
  (halvedHomeomorph N X).toOpenPartialHomeomorph.trans (c.trans (halfChart N))

instance : ChartedSpace (ManifoldHalfSpace (N + 1)) (Halved N X) where
  atlas := halvedChart '' atlas (Fin (N + 1) → ℝ) X
  chartAt x := halvedChart (chartAt (Fin (N + 1) → ℝ) x.val)
  mem_chart_source x := ⟨mem_univ _, mem_chart_source (Fin (N + 1) → ℝ) x.val, mem_univ _⟩
  chart_mem_atlas x := mem_image_of_mem _ (chart_mem_atlas _ x.val)

variable [IsManifold (closedModel (N + 1)) ∞ X]

instance : IsManifold (manifoldModel (N + 1)) ∞ (Halved N X) := by
  refine isManifold_of_contDiffOn _ _ _ fun e e' he he' => ?_
  obtain ⟨c, hc, rfl⟩ := he
  obtain ⟨c', hc', rfl⟩ := he'
  have trans : ContDiffOn ℝ ∞ (c.symm.trans c') (c.symm.trans c').source := by
    have h := (contDiffGroupoid ∞ (closedModel (N + 1))).compatible hc hc'
    have h1 := h.1
    simp only [contDiffPregroupoid, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
      Function.id_comp, Function.comp_id, preimage_id, range_id, inter_univ] at h1
    exact h1
  have key : ∀ w ∈ (manifoldModel (N + 1)).symm ⁻¹'
      (((halvedChart c).symm.trans (halvedChart c')).source) ∩ range (manifoldModel (N + 1)),
      (0 < w 0 ∧ logShift w ∈ (c.symm.trans c').source) ∧
        (manifoldModel (N + 1)) (((halvedChart c).symm.trans (halvedChart c'))
          ((manifoldModel (N + 1)).symm w)) = expShift (c.symm.trans c' (logShift w)) := by
    rintro w ⟨hw, hr⟩
    have hr' : 0 ≤ w 0 := by
      rw [HomotopySphere.EvenSurgery.Closing.range_model] at hr
      exact hr
    have e : ((manifoldModel (N + 1)).symm w).1 = w :=
      HomotopySphere.EvenSurgery.Closing.model_symm_of_nonneg hr'
    have pos : 0 < ((manifoldModel (N + 1)).symm w).1 0 := hw.1.1.1
    rw [e] at pos
    have back : (halfChart N).symm ((manifoldModel (N + 1)).symm w) = logShift w := by
      change logShift ((manifoldModel (N + 1)).symm w).1 = logShift w
      rw [e]
    have h1 : logShift w ∈ c.target := by
      rw [← back]
      exact hw.1.1.2
    have h2 : c.symm (logShift w) ∈ c'.source := by
      rw [← back]
      exact hw.2.2.1
    refine ⟨⟨pos, h1, h2⟩, ?_⟩
    change ((manifoldModel (N + 1)).symm (expShift (c' (c.symm
      ((halfChart N).symm ((manifoldModel (N + 1)).symm w)))))).1 = _
    rw [back, HomotopySphere.EvenSurgery.Closing.model_symm_of_nonneg
      (by rw [HomotopySphere.EvenSurgery.Closing.expShift_zero]; positivity)]
    rfl
  have smooth : ContDiffOn ℝ ∞ (fun w => expShift (c.symm.trans c' (logShift w)))
      {w : Fin (N + 1) → ℝ | 0 < w 0 ∧ logShift w ∈ (c.symm.trans c').source} :=
    HomotopySphere.EvenSurgery.Closing.contDiff_expShift.comp_contDiffOn
      (trans.comp (HomotopySphere.EvenSurgery.Closing.contDiffOn_logShift.mono fun w h => h.1)
        fun w h => h.2)
  exact (smooth.mono fun w hw => (key w hw).1).congr fun w hw => (key w hw).2

omit [IsManifold (closedModel (N + 1)) ∞ X] in
theorem extChartAt_halved (x : Halved N X) :
    extChartAt (manifoldModel (N + 1)) x x = expShift (chartAt (Fin (N + 1) → ℝ) x.val x.val) :=
  HomotopySphere.EvenSurgery.Closing.model_symm_of_nonneg
    (by rw [HomotopySphere.EvenSurgery.Closing.expShift_zero]; positivity)

omit [IsManifold (closedModel (N + 1)) ∞ X] in
theorem contMDiff_halvedVal :
    ContMDiff (manifoldModel (N + 1)) (closedModel (N + 1)) ∞ (Halved.val (N := N) (X := X)) := by
  intro x
  refine contMDiffAt_iff.2 ⟨(halvedHomeomorph N X).continuous.continuousAt, ?_⟩
  set c := chartAt (Fin (N + 1) → ℝ) x.val with hc
  have pos : 0 < extChartAt (manifoldModel (N + 1)) x x 0 := by
    rw [extChartAt_halved, HomotopySphere.EvenSurgery.Closing.expShift_zero]
    exact Real.exp_pos _
  have smooth : ContDiffAt ℝ ∞ (logShift (n := N)) (extChartAt (manifoldModel (N + 1)) x x) :=
    HomotopySphere.EvenSurgery.Closing.contDiffOn_logShift.contDiffAt
      ((isOpen_lt continuous_const (continuous_apply 0)).mem_nhds pos)
  refine smooth.contDiffWithinAt.congr_of_eventuallyEq ?_ ?_
  · have o := extChartAt_target_mem_nhdsWithin (I := manifoldModel (N + 1)) x
    have p : ∀ᶠ w in 𝓝[range (manifoldModel (N + 1))] (extChartAt (manifoldModel (N + 1)) x x),
        0 < w 0 :=
      nhdsWithin_le_nhds ((isOpen_lt continuous_const (continuous_apply 0)).mem_nhds pos)
    filter_upwards [o, p] with w hw hw0
    have e : ((manifoldModel (N + 1)).symm w).1 = w :=
      HomotopySphere.EvenSurgery.Closing.model_symm_of_nonneg hw0.le
    rw [extChartAt_target] at hw
    have t' : logShift w ∈ c.target := by
      have h : (halfChart N).symm ((manifoldModel (N + 1)).symm w) ∈ c.target := hw.1.1.2
      change logShift ((manifoldModel (N + 1)).symm w).1 ∈ c.target at h
      rwa [e] at h
    change c (c.symm (logShift ((manifoldModel (N + 1)).symm w).1)) = logShift w
    rw [e]
    exact c.right_inv t'
  · have l := extChartAt_to_inv (I := manifoldModel (N + 1)) x
    change c ((extChartAt (manifoldModel (N + 1)) x).symm
      (extChartAt (manifoldModel (N + 1)) x x)).val = _
    rw [l, extChartAt_halved, HomotopySphere.EvenSurgery.Closing.logShift_expShift]

omit [IsManifold (closedModel (N + 1)) ∞ X] in
theorem contMDiff_halvedMk :
    ContMDiff (closedModel (N + 1)) (manifoldModel (N + 1)) ∞ (Halved.mk (N := N) (X := X)) := by
  intro x
  refine contMDiffAt_iff.2 ⟨(halvedHomeomorph N X).symm.continuous.continuousAt, ?_⟩
  set c := chartAt (Fin (N + 1) → ℝ) x with hc
  refine (HomotopySphere.EvenSurgery.Closing.contDiff_expShift (n := N)).contDiffAt.contDiffWithinAt
    |>.congr_of_eventuallyEq ?_ ?_
  · refine nhdsWithin_le_nhds ?_
    filter_upwards [(isOpen_extChartAt_target (I := closedModel (N + 1)) x).mem_nhds
      (mem_extChartAt_target x)] with w hw
    have hw' : w ∈ c.target := by simpa [hc] using hw
    change ((manifoldModel (N + 1)).symm (expShift (c (c.symm w)))).1 = expShift w
    rw [c.right_inv hw']
    exact HomotopySphere.EvenSurgery.Closing.model_symm_of_nonneg
      (by rw [HomotopySphere.EvenSurgery.Closing.expShift_zero]; positivity)
  · have l := extChartAt_to_inv (I := closedModel (N + 1)) x
    change extChartAt (manifoldModel (N + 1)) (Halved.mk (N := N) x)
      (Halved.mk ((extChartAt (closedModel (N + 1)) x).symm
        (extChartAt (closedModel (N + 1)) x x))) = _
    rw [l, extChartAt_halved]
    rfl

end Halved

section Product

variable {N r m : ℕ} (h : r + (m + 1) = N + 1) {M : Type} [TopologicalSpace M]
  [ChartedSpace (Fin (m + 1) → ℝ) M]

theorem contMDiff_sideProd [IsManifold (closedModel (m + 1)) ∞ M] :
    letI := productChartedSpace h (X := Fin r → ℝ) (Y := M)
    ContMDiff (closedModel (N + 1)) (𝓘(ℝ, Fin r → ℝ).prod (closedModel (m + 1))) ∞
      (fun x : (Fin r → ℝ) × M => x) := by
  let := productChartedSpace h (X := Fin r → ℝ) (Y := M)
  have := productChartedSpace_isManifold h (X := Fin r → ℝ) (Y := M)
  intro x
  set x' : (Fin r → ℝ) × M := x with hx'
  set c := chartAt (Fin (m + 1) → ℝ) x'.2 with hc
  set L := productModelEquiv h with hL
  have hx : x ∈ (chartAt (Fin (N + 1) → ℝ) x).source := mem_chart_source _ x
  have coords : ContMDiffAt (closedModel (N + 1)) 𝓘(ℝ, Fin (N + 1) → ℝ) ∞
      (extChartAt (closedModel (N + 1)) x) x := contMDiffAt_extChartAt
  have split : ContMDiffAt (closedModel (N + 1))
      (𝓘(ℝ, Fin r → ℝ).prod 𝓘(ℝ, Fin (m + 1) → ℝ)) ∞
      (fun y => L.symm (extChartAt (closedModel (N + 1)) x y)) x := by
    have l : ContDiff ℝ ∞ L.symm := L.symm.contDiff
    exact ((contDiff_fst.comp l).contMDiff.contMDiffAt.comp x coords).prodMk
      ((contDiff_snd.comp l).contMDiff.contMDiffAt.comp x coords)
  have val : L.symm (extChartAt (closedModel (N + 1)) x x) = (x'.1, c x'.2) := by
    change L.symm (L (x'.1, c x'.2)) = _
    rw [L.symm_apply_apply]
  have back : ContMDiffAt (𝓘(ℝ, Fin r → ℝ).prod 𝓘(ℝ, Fin (m + 1) → ℝ))
      (𝓘(ℝ, Fin r → ℝ).prod (closedModel (m + 1))) ∞
      (fun p : (Fin r → ℝ) × (Fin (m + 1) → ℝ) => (p.1, c.symm p.2)) (x'.1, c x'.2) := by
    refine contMDiffAt_fst.prodMk ?_
    have s : ContMDiffAt 𝓘(ℝ, Fin (m + 1) → ℝ) (closedModel (m + 1)) ∞ c.symm (c x'.2) :=
      (contMDiffOn_chart_symm (I := closedModel (m + 1)) (n := ∞) (x := x'.2)).contMDiffAt
        (c.open_target.mem_nhds (mem_chart_target (Fin (m + 1) → ℝ) x'.2))
    exact s.comp (x'.1, c x'.2) contMDiffAt_snd
  rw [← val] at back
  refine (back.comp x split).congr_of_eventuallyEq ?_
  filter_upwards [(chartAt (Fin (N + 1) → ℝ) x).open_source.mem_nhds hx] with y hy
  set y' : (Fin r → ℝ) × M := y with hy'
  have e : L.symm (extChartAt (closedModel (N + 1)) x y) = (y'.1, c y'.2) := by
    change L.symm (L (y'.1, c y'.2)) = _
    rw [L.symm_apply_apply]
  change y' = _
  rw [comp_apply, e]
  have m2 : y'.2 ∈ c.source := hy.2
  exact Prod.ext rfl (c.left_inv m2).symm

theorem contMDiff_sideMk :
    letI := productChartedSpace h (X := Fin r → ℝ) (Y := M)
    ContMDiff (𝓘(ℝ, Fin r → ℝ).prod (closedModel (m + 1))) (closedModel (N + 1)) ∞
      (fun p : (Fin r → ℝ) × M => p) := by
  let := productChartedSpace h (X := Fin r → ℝ) (Y := M)
  intro p
  have hcont : Continuous fun p : (Fin r → ℝ) × M => p := continuous_id
  refine contMDiffAt_iff_target.2 ⟨hcont.continuousAt, ?_⟩
  set c := chartAt (Fin (m + 1) → ℝ) p.2 with hc
  set L := productModelEquiv h with hL
  have h₁ : ContMDiffAt (𝓘(ℝ, Fin r → ℝ).prod (closedModel (m + 1))) 𝓘(ℝ, Fin (m + 1) → ℝ) ∞
      (fun q => c q.2) p :=
    (contMDiffAt_extChartAt (I := closedModel (m + 1)) (n := ∞) (x := p.2)).comp p
      contMDiffAt_snd
  have h₂ : ContMDiffAt (𝓘(ℝ, Fin r → ℝ).prod (closedModel (m + 1)))
      𝓘(ℝ, (Fin r → ℝ) × (Fin (m + 1) → ℝ)) ∞ (fun q => (q.1, c q.2)) p :=
    contMDiffAt_fst.prodMk_space h₁
  exact L.contDiff.contMDiff.contMDiffAt.comp p h₂

end Product

structure BoxDatum (N r m : ℕ) where
  total : CompactManifold.{0} (manifoldModel (N + 1))
  box : (Fin r → ℝ) × EuclideanSpace ℝ (Fin (m + 1)) → total
  isLocalDiffeomorph_box : IsLocalDiffeomorph
    (𝓘(ℝ, Fin r → ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1)))) (manifoldModel (N + 1)) ∞ box
  box_eq_iff : ∀ a b, box a = box b ↔ torusMk a.1 = torusMk b.1 ∧ a.2 = b.2
  manifold : CompactManifold.{0} (closedModel (m + 1))
  disc : HomotopySphere.EvenSurgery.Closing.Disc manifold
  dimension : r + (m + 1) = N + 1

theorem exists_latticeRepresentative {r : ℕ} (a : Fin r → ℝ) :
    ∃ b ∈ Icc (0 : Fin r → ℝ) 1, torusMk b = torusMk a := by
  refine ⟨fun i => Int.fract (a i), ⟨fun i => Int.fract_nonneg _, fun i => (Int.fract_lt_one _).le⟩,
    funext fun i => ?_⟩
  change ((Int.fract (a i) : ℝ) : AddCircle (1 : ℝ)) = (a i : AddCircle (1 : ℝ))
  rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
  refine ⟨-⌊a i⌋, ?_⟩
  rw [Int.fract]
  simp

theorem torusMk_add {r : ℕ} (a b : Fin r → ℝ) : torusMk (a + b) = torusMk a + torusMk b := by
  funext i
  exact AddCircle.coe_add 1 _ _

theorem torusMk_sub {r : ℕ} (a b : Fin r → ℝ) : torusMk (a - b) = torusMk a - torusMk b := by
  funext i
  exact AddCircle.coe_sub 1 _ _

theorem torusMk_injOn_ball {r : ℕ} (a₀ : Fin r → ℝ) : InjOn torusMk (ball a₀ (1 / 2)) := by
  intro a ha b hb h
  funext i
  have e : ((a i - b i : ℝ) : AddCircle (1 : ℝ)) = 0 := by
    rw [AddCircle.coe_sub, sub_eq_zero]
    exact congrFun h i
  obtain ⟨z, hz⟩ := (AddCircle.coe_eq_zero_iff 1).1 e
  have d : dist a b < 1 := (dist_triangle_right a b a₀).trans_lt
    (by rw [mem_ball] at ha hb; linarith)
  have di : |a i - b i| < 1 := (dist_le_pi_dist a b i).trans_lt d
  have zz : |(z : ℝ)| < 1 := by
    rw [zsmul_eq_mul, mul_one] at hz
    rwa [hz]
  have : z = 0 := by
    have : |z| < 1 := by exact_mod_cast zz
    exact Int.abs_lt_one_iff.1 this
  rw [this, zero_smul] at hz
  linarith

namespace BoxDatum

variable {N r m : ℕ} (B : BoxDatum N r m)

instance : ChartedSpace (Fin (N + 1) → ℝ) ((Fin r → ℝ) × B.manifold) :=
  productChartedSpace B.dimension (X := Fin r → ℝ) (Y := B.manifold)

instance : IsManifold (closedModel (N + 1)) ∞ ((Fin r → ℝ) × B.manifold) :=
  productChartedSpace_isManifold B.dimension (X := Fin r → ℝ) (Y := B.manifold)

theorem box_periodic {a b : Fin r → ℝ} (h : torusMk a = torusMk b)
    (x : EuclideanSpace ℝ (Fin (m + 1))) : B.box (a, x) = B.box (b, x) :=
  (B.box_eq_iff _ _).2 ⟨h, rfl⟩

def closedBox (s : ℝ) : Set B.total := B.box '' (univ ×ˢ closedBall 0 s)

theorem isCompact_closedBox (s : ℝ) : IsCompact (B.closedBox s) := by
  have e : B.closedBox s = B.box '' (Icc (0 : Fin r → ℝ) 1 ×ˢ closedBall 0 s) := by
    refine Subset.antisymm ?_ (image_mono (prod_mono_left (subset_univ _)))
    rintro _ ⟨⟨a, x⟩, ⟨-, hx⟩, rfl⟩
    obtain ⟨b, hb, e⟩ := exists_latticeRepresentative a
    exact ⟨(b, x), ⟨hb, hx⟩, B.box_periodic e x⟩
  rw [e]
  exact (isCompact_Icc.prod (isCompact_closedBall _ _)).image
    B.isLocalDiffeomorph_box.contMDiff.continuous

theorem box_mem_closedBox {a : Fin r → ℝ} {x : EuclideanSpace ℝ (Fin (m + 1))} {s : ℝ} :
    B.box (a, x) ∈ B.closedBox s ↔ ‖x‖ ≤ s := by
  constructor
  · rintro ⟨⟨b, z⟩, ⟨-, hz⟩, e⟩
    obtain rfl := ((B.box_eq_iff _ _).1 e).2
    exact mem_closedBall_zero_iff.1 hz
  · intro h
    exact ⟨(a, x), ⟨mem_univ _, mem_closedBall_zero_iff.2 h⟩, rfl⟩

def outside : Opens B.total :=
  ⟨(B.closedBox 1)ᶜ, (B.isCompact_closedBox 1).isClosed.isOpen_compl⟩

def inside : Opens (Halved N (((Fin r → ℝ) × B.manifold))) :=
  ⟨(fun p => (show (Fin r → ℝ) × B.manifold from p.val).2) ⁻¹' B.disc.core,
    B.disc.isOpen_core.preimage (continuous_snd.comp
      (halvedHomeomorph N (((Fin r → ℝ) × B.manifold))).continuous)⟩

abbrev Source := B.outside ⊕ B.inside

def side (p : B.inside) : (Fin r → ℝ) × B.manifold := p.1.val

def sidePoint (a : Fin r → ℝ) (z : B.manifold) (h : z ∈ B.disc.core) : B.inside :=
  ⟨⟨(a, z)⟩, h⟩

def Glues (p : B.outside) (q : B.inside) : Prop :=
  ∃ x : EuclideanSpace ℝ (Fin (m + 1)), 1 < ‖x‖ ∧ ‖x‖ < 2 ∧
    p.1 = B.box ((B.side q).1, x) ∧ (B.side q).2 = discSection B.disc x

def Rel : B.Source → B.Source → Prop
  | .inl p, .inl p' => p = p'
  | .inr q, .inr q' => torusMk (B.side q).1 = torusMk (B.side q').1 ∧ (B.side q).2 = (B.side q').2
  | .inl p, .inr q => B.Glues p q
  | .inr q, .inl p => B.Glues p q

theorem discSection_injective {x x' : EuclideanSpace ℝ (Fin (m + 1))}
    (h : discSection B.disc x = discSection B.disc x') : x = x' := by
  have e := B.disc.injective h
  rw [← discInversion_discInversion x, e, discInversion_discInversion]

theorem glues_congr {p : B.outside} {q q' : B.inside} (h : B.Glues p q)
    (e : torusMk (B.side q).1 = torusMk (B.side q').1) (e' : (B.side q).2 = (B.side q').2) :
    B.Glues p q' := by
  obtain ⟨x, h1, h2, hp, hz⟩ := h
  exact ⟨x, h1, h2, hp.trans (B.box_periodic e x), e' ▸ hz⟩

theorem equivalence : Equivalence B.Rel where
  refl := by
    rintro (p | q)
    · rfl
    · exact ⟨rfl, rfl⟩
  symm := by
    rintro (p | q) (p' | q') h
    · exact Eq.symm h
    · exact h
    · exact h
    · exact ⟨h.1.symm, h.2.symm⟩
  trans := by
    rintro (p | q) (p' | q') (p'' | q'') h h'
    · exact Eq.trans h h'
    · change B.Glues p q''
      rw [show p = p' from h]
      exact h'
    · obtain ⟨x, -, -, hp, hz⟩ := h
      obtain ⟨x', -, -, hp', hz'⟩ := h'
      change p = p''
      have ex : x = x' := B.discSection_injective (hz.symm.trans hz')
      exact Subtype.ext (hp.trans (ex ▸ hp'.symm))
    · exact B.glues_congr h h'.1 h'.2
    · change B.Glues p'' q
      rw [show p'' = p' from (show p' = p'' from h').symm]
      exact h
    · obtain ⟨x, -, -, hp, hz⟩ := h
      obtain ⟨x', -, -, hp', hz'⟩ := h'
      have e := (B.box_eq_iff _ _).1 (hp.symm.trans hp')
      refine ⟨e.1, ?_⟩
      rw [hz, hz', show x = x' from e.2]
    · exact B.glues_congr h' h.1.symm h.2.symm
    · exact ⟨h.1.trans h'.1, h.2.trans h'.2⟩

def setoid : Setoid B.Source := ⟨B.Rel, B.equivalence⟩

abbrev Glued := Quotient B.setoid

def proj (a : B.Source) : B.Glued := Quotient.mk B.setoid a

theorem proj_eq_iff (a b : B.Source) : B.proj a = B.proj b ↔ B.Rel a b := by
  exact Quotient.eq

theorem surjective_proj : Surjective B.proj := Quotient.mk_surjective

theorem continuous_proj : Continuous B.proj := continuous_quotient_mk'

theorem contMDiff_side : ContMDiff (manifoldModel (N + 1))
    (𝓘(ℝ, Fin r → ℝ).prod (closedModel (m + 1))) ∞ B.side :=
  (contMDiff_sideProd B.dimension).comp (contMDiff_halvedVal.comp contMDiff_subtype_val)

theorem contMDiffAt_inside {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace X] [ChartedSpace H X]
    (f : X → (Fin r → ℝ) × B.manifold) (x : X)
    (hf : ContMDiffAt I (𝓘(ℝ, Fin r → ℝ).prod (closedModel (m + 1))) ∞ f x) (g : X → B.inside)
    (hg : ∀ᶠ y in 𝓝 x, B.side (g y) = f y) :
    ContMDiffAt I (manifoldModel (N + 1)) ∞ g x := by
  have mk : ContMDiffAt I (manifoldModel (N + 1)) ∞
      (fun y => Halved.mk (N := N) (f y)) x :=
    contMDiff_halvedMk.contMDiffAt.comp x ((contMDiff_sideMk B.dimension).contMDiffAt.comp x hf)
  refine HomotopySphere.contMDiffAt_opens (mk.congr_of_eventuallyEq ?_)
  filter_upwards [hg] with y hy
  exact congrArg (fun p => Halved.mk (N := N) (p)) hy

theorem contMDiffAt_source_inl {g : B.Source → B.Source} {p : B.outside}
    (h : ContMDiffAt (manifoldModel (N + 1)) (manifoldModel (N + 1)) ∞ (g ∘ Sum.inl) p) :
    ContMDiffAt (manifoldModel (N + 1)) (manifoldModel (N + 1)) ∞ g (Sum.inl p) := by
  have back : ContMDiff (manifoldModel (N + 1)) (manifoldModel (N + 1)) ∞
      (Sum.elim (id : B.outside → B.outside) (fun _ : B.inside => p)) :=
    contMDiff_id.sumElim contMDiff_const
  have h' : ContMDiffAt (manifoldModel (N + 1)) (manifoldModel (N + 1)) ∞ (g ∘ Sum.inl)
      (Sum.elim (id : B.outside → B.outside) (fun _ : B.inside => p) (Sum.inl p)) := h
  refine (h'.comp (Sum.inl p : B.Source) back.contMDiffAt).congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_range_inl (X := B.outside) (Y := B.inside)).mem_nhds
    (mem_range_self p)] with v hv
  obtain ⟨w, rfl⟩ := hv
  rfl

theorem contMDiffAt_source_inr {g : B.Source → B.Source} {q : B.inside}
    (h : ContMDiffAt (manifoldModel (N + 1)) (manifoldModel (N + 1)) ∞ (g ∘ Sum.inr) q) :
    ContMDiffAt (manifoldModel (N + 1)) (manifoldModel (N + 1)) ∞ g (Sum.inr q) := by
  have back : ContMDiff (manifoldModel (N + 1)) (manifoldModel (N + 1)) ∞
      (Sum.elim (fun _ : B.outside => q) (id : B.inside → B.inside)) :=
    contMDiff_const.sumElim contMDiff_id
  have h' : ContMDiffAt (manifoldModel (N + 1)) (manifoldModel (N + 1)) ∞ (g ∘ Sum.inr)
      (Sum.elim (fun _ : B.outside => q) (id : B.inside → B.inside) (Sum.inr q)) := h
  refine (h'.comp (Sum.inr q : B.Source) back.contMDiffAt).congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_range_inr (X := B.outside) (Y := B.inside)).mem_nhds
    (mem_range_self q)] with v hv
  obtain ⟨w, rfl⟩ := hv
  rfl

theorem exists_transition (a b : B.Source) (hab : B.Rel a b) :
    ∃ g : B.Source → B.Source, ContMDiffAt (manifoldModel (N + 1)) (manifoldModel (N + 1)) ∞ g a ∧
      g a = b ∧ ∀ᶠ v in 𝓝 a, B.proj (g v) = B.proj v := by
  classical
  have side_smooth := B.contMDiff_side
  rcases a with p | q <;> rcases b with p' | q'
  · exact ⟨id, contMDiffAt_id, congrArg Sum.inl hab, Eventually.of_forall fun _ => rfl⟩
  · obtain ⟨x, h1, h2, hp, hz⟩ := hab
    set a := (B.side q').1 with ha
    have hbox := B.isLocalDiffeomorph_box (a, x)
    set Λ := hbox.localInverse with hΛ
    have Λp : Λ p.1 = (a, x) := by
      rw [hp]
      exact hbox.localInverse_left_inv hbox.localInverse_mem_target
    have psource : p.1 ∈ Λ.source := hp ▸ hbox.localInverse_mem_source
    have Λsmooth : ContMDiffAt (manifoldModel (N + 1))
        (𝓘(ℝ, Fin r → ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1)))) ∞ Λ p.1 :=
      Λ.contMDiffOn_toFun.contMDiffAt (Λ.open_source.mem_nhds psource)
    let G : B.outside → B.inside := fun v =>
      if h : discSection B.disc (Λ v.1).2 ∈ B.disc.core then B.sidePoint (Λ v.1).1 _ h else q'
    have near : ∀ᶠ v : B.outside in 𝓝 p, v.1 ∈ Λ.source ∧ 1 < ‖(Λ v.1).2‖ ∧ ‖(Λ v.1).2‖ < 2 := by
      have c : ContinuousAt (fun v : B.outside => Λ v.1) p :=
        ContinuousAt.comp (g := Λ) Λsmooth.continuousAt continuous_subtype_val.continuousAt
      have o : IsOpen {w : (Fin r → ℝ) × EuclideanSpace ℝ (Fin (m + 1)) |
          1 < ‖w.2‖ ∧ ‖w.2‖ < 2} :=
        (isOpen_lt continuous_const continuous_snd.norm).inter
          (isOpen_lt continuous_snd.norm continuous_const)
      have s : ∀ᶠ v : B.outside in 𝓝 p, v.1 ∈ Λ.source :=
        continuous_subtype_val.continuousAt.preimage_mem_nhds (Λ.open_source.mem_nhds psource)
      refine s.and (c.preimage_mem_nhds (o.mem_nhds ?_))
      change 1 < ‖(Λ p.1).2‖ ∧ ‖(Λ p.1).2‖ < 2
      rw [Λp]
      exact ⟨h1, h2⟩
    have incore (w : EuclideanSpace ℝ (Fin (m + 1))) (w1 : 1 < ‖w‖) (w2 : ‖w‖ < 2) :
        discSection B.disc w ∈ B.disc.core :=
      discSection_mem_core B.disc (norm_pos_iff.1 (lt_trans one_pos w1)) w2
    have value : ∀ᶠ v in 𝓝 p, B.side (G v) = ((Λ v.1).1, discSection B.disc (Λ v.1).2) := by
      filter_upwards [near] with v hv
      simp only [G, dite_eq_left (incore _ hv.2.1 hv.2.2)]
      rfl
    have Gsmooth : ContMDiffAt (manifoldModel (N + 1)) (manifoldModel (N + 1)) ∞ G p := by
      have L : ContMDiffAt (manifoldModel (N + 1))
          (𝓘(ℝ, Fin r → ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1)))) ∞
          (fun v : B.outside => Λ v.1) p :=
        ContMDiffAt.comp (g := Λ) p Λsmooth contMDiff_subtype_val.contMDiffAt
      have xne : (Λ p.1).2 ≠ 0 := by
        rw [Λp]
        exact norm_pos_iff.1 (lt_trans one_pos h1)
      have s : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) (closedModel (m + 1)) ∞
          (discSection B.disc) (Λ p.1).2 :=
        (contMDiffOn_discSection B.disc).contMDiffAt (isOpen_compl_singleton.mem_nhds xne)
      exact B.contMDiffAt_inside _ p
        ((contMDiffAt_fst.comp p L).prodMk
          (ContMDiffAt.comp (g := discSection B.disc) p s (contMDiffAt_snd.comp p L))) G value
    refine ⟨Sum.elim (fun v => Sum.inr (G v)) (fun _ => Sum.inr q'),
      B.contMDiffAt_source_inl ((ContMDiff.inr : ContMDiff (manifoldModel (N + 1)) _ ∞
          (@Sum.inr B.outside B.inside)).contMDiffAt.comp p Gsmooth), ?_, ?_⟩
    · change (Sum.inr (G p) : B.Source) = Sum.inr q'
      refine congrArg Sum.inr ?_
      have c : discSection B.disc (Λ p.1).2 ∈ B.disc.core := by
        rw [Λp]
        exact incore x h1 h2
      simp only [G, dite_eq_left c]
      refine Subtype.ext ?_
      change Halved.mk (N := N) (show ((Fin r → ℝ) × B.manifold) from
        ((Λ p.1).1, discSection B.disc (Λ p.1).2)) = q'.1
      rw [Λp, ← hz]
      rfl
    · have e : ∀ᶠ v : B.outside in 𝓝 p, B.proj (Sum.inr (G v)) = B.proj (Sum.inl v) := by
        have right : ∀ᶠ v : B.outside in 𝓝 p, B.box (Λ v.1) = v.1 := by
          have c : ContinuousAt (Subtype.val : B.outside → B.total) p :=
            continuous_subtype_val.continuousAt
          exact c.eventually (hp ▸ hbox.localInverse_eventuallyEq_right :
            ∀ᶠ w in 𝓝 p.1, (B.box ∘ Λ) w = id w)
        filter_upwards [near, right, value] with v hv hr hval
        refine (B.proj_eq_iff _ _).2 ⟨(Λ v.1).2, hv.2.1, hv.2.2, ?_, ?_⟩
        · rw [hval]
          exact hr.symm
        · rw [hval]
      have r : range (Sum.inl : B.outside → B.Source) ∈ 𝓝 (Sum.inl p : B.Source) :=
        isOpen_range_inl.mem_nhds (mem_range_self p)
      have m : map (Sum.inl : B.outside → B.Source) (𝓝 p) = 𝓝 (Sum.inl p) :=
        (IsOpenEmbedding.inl).map_nhds_eq p
      rw [← m, eventually_map]
      exact e
  · obtain ⟨x, h1, h2, hp, hz⟩ := hab
    set a := (B.side q).1 with ha
    have xne : x ≠ 0 := norm_pos_iff.1 (lt_trans one_pos h1)
    have zcore : (B.side q).2 ∈ B.disc.core := by
      rw [hz]
      exact discSection_mem_core B.disc xne h2
    have zrange : (B.side q).2 ∈ range B.disc.toFun := by
      rw [hz]
      exact mem_range_self _
    have proj_x : discProjection B.disc (B.side q).2 = x := by
      rw [hz, discProjection_discSection]
    let G : B.inside → B.outside := fun w =>
      if h : B.box ((B.side w).1, discProjection B.disc (B.side w).2) ∈ B.outside then ⟨_, h⟩
      else p'
    have side_at : ContMDiffAt (manifoldModel (N + 1))
        (𝓘(ℝ, Fin r → ℝ).prod (closedModel (m + 1))) ∞ B.side q := side_smooth.contMDiffAt
    have pr : ContMDiffAt (manifoldModel (N + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) ∞
        (fun w => discProjection B.disc (B.side w).2) q :=
      ContMDiffAt.comp (g := discProjection B.disc) q
        (contMDiffAt_discProjection B.disc zcore zrange) (contMDiffAt_snd.comp q side_at)
    have near : ∀ᶠ w in 𝓝 q, 1 < ‖discProjection B.disc (B.side w).2‖ ∧
        ‖discProjection B.disc (B.side w).2‖ < 2 := by
      have o : IsOpen {w : EuclideanSpace ℝ (Fin (m + 1)) | 1 < ‖w‖ ∧ ‖w‖ < 2} :=
        (isOpen_lt continuous_const continuous_norm).inter
          (isOpen_lt continuous_norm continuous_const)
      refine pr.continuousAt.preimage_mem_nhds (o.mem_nhds ?_)
      change 1 < ‖discProjection B.disc (B.side q).2‖ ∧ ‖discProjection B.disc (B.side q).2‖ < 2
      rw [proj_x]
      exact ⟨h1, h2⟩
    have inout (b : Fin r → ℝ) (w : EuclideanSpace ℝ (Fin (m + 1))) (w1 : 1 < ‖w‖) :
        B.box (b, w) ∈ B.outside := fun hc => not_le.2 w1 (B.box_mem_closedBox.1 hc)
    have value : ∀ᶠ w in 𝓝 q, (G w).1 =
        B.box ((B.side w).1, discProjection B.disc (B.side w).2) := by
      filter_upwards [near] with w hw
      simp only [G, dite_eq_left (inout _ _ hw.1)]
    have Gsmooth : ContMDiffAt (manifoldModel (N + 1)) (manifoldModel (N + 1)) ∞ G q := by
      refine HomotopySphere.contMDiffAt_opens ?_
      refine ContMDiffAt.congr_of_eventuallyEq ?_ value
      exact ContMDiffAt.comp (g := B.box) q B.isLocalDiffeomorph_box.contMDiff.contMDiffAt
        ((contMDiffAt_fst.comp q side_at).prodMk pr)
    refine ⟨Sum.elim (fun _ => Sum.inl p') (fun w => Sum.inl (G w)),
      B.contMDiffAt_source_inr ((ContMDiff.inl : ContMDiff (manifoldModel (N + 1)) _ ∞
          (@Sum.inl B.outside B.inside)).contMDiffAt.comp q Gsmooth), ?_, ?_⟩
    · change (Sum.inl (G q) : B.Source) = Sum.inl p'
      refine congrArg Sum.inl (Subtype.ext ?_)
      have e : B.box ((B.side q).1, discProjection B.disc (B.side q).2) = p'.1 := by
        rw [proj_x, hp]
      have c : B.box ((B.side q).1, discProjection B.disc (B.side q).2) ∈ B.outside :=
        e.symm ▸ p'.2
      simp only [G, dite_eq_left c]
      exact e
    · have e : ∀ᶠ w in 𝓝 q, B.proj (Sum.inl (G w)) = B.proj (Sum.inr w) := by
        filter_upwards [near, value] with w hw hval
        refine (B.proj_eq_iff _ _).2 ⟨discProjection B.disc (B.side w).2, hw.1, hw.2, hval, ?_⟩
        refine (discSection_discProjection B.disc fun h => ?_).symm
        rw [h, norm_zero] at hw
        linarith [hw.1]
      have m : map (Sum.inr : B.inside → B.Source) (𝓝 q) = 𝓝 (Sum.inr q) :=
        (IsOpenEmbedding.inr).map_nhds_eq q
      rw [← m, eventually_map]
      exact e
  · obtain ⟨ht, hz⟩ := hab
    set s := (B.side q').1 - (B.side q).1 with hs
    have s0 : torusMk s = 0 := by rw [hs, torusMk_sub, ht, sub_self]
    have keep (w : B.inside) : (B.side w).2 ∈ B.disc.core := w.2
    let T : B.inside → B.inside := fun w => B.sidePoint ((B.side w).1 + s) (B.side w).2 (keep w)
    have Tsmooth : ContMDiff (manifoldModel (N + 1)) (manifoldModel (N + 1)) ∞ T := fun w => by
      have f : ContMDiffAt (manifoldModel (N + 1))
          (𝓘(ℝ, Fin r → ℝ).prod (closedModel (m + 1))) ∞
          (fun w => ((B.side w).1 + s, (B.side w).2)) w := by
        have a : ContDiff ℝ ∞ fun b : Fin r → ℝ => b + s := contDiff_id.add contDiff_const
        exact (a.contMDiff.contMDiffAt.comp w
          (contMDiffAt_fst.comp w side_smooth.contMDiffAt)).prodMk
          (contMDiffAt_snd.comp w side_smooth.contMDiffAt)
      exact B.contMDiffAt_inside _ w f T (Eventually.of_forall fun _ => rfl)
    refine ⟨Sum.map id T, ?_, ?_, Eventually.of_forall ?_⟩
    · exact (contMDiff_id.sumMap Tsmooth).contMDiffAt
    · refine congrArg Sum.inr (Subtype.ext ?_)
      change Halved.mk (N := N) (show ((Fin r → ℝ) × B.manifold) from
        ((B.side q).1 + s, (B.side q).2)) = q'.1
      rw [show (B.side q).1 + s = (B.side q').1 by rw [hs]; abel, hz]
      rfl
    · rintro (v | w)
      · rfl
      · refine (B.proj_eq_iff _ _).2 ⟨?_, rfl⟩
        change torusMk ((B.side w).1 + s) = torusMk (B.side w).1
        rw [torusMk_add, s0, add_zero]

theorem isOpenMap_proj : IsOpenMap B.proj := by
  intro O hO
  have : IsOpen (B.proj ⁻¹' (B.proj '' O)) := by
    refine isOpen_iff_mem_nhds.2 fun b hb => ?_
    obtain ⟨a, ha, e⟩ := hb
    obtain ⟨g, hg, hga, hgπ⟩ := B.exists_transition b a ((B.proj_eq_iff _ _).1 e.symm)
    have m : ∀ᶠ v in 𝓝 b, g v ∈ O :=
      hg.continuousAt.preimage_mem_nhds (by rw [hga]; exact hO.mem_nhds ha)
    filter_upwards [m, hgπ] with v hv hv'
    exact ⟨g v, hv, hv'⟩
  exact isQuotientMap_quotient_mk'.isOpen_preimage.1 this

theorem isLocalHomeomorph_proj : IsLocalHomeomorph B.proj := by
  refine isLocalHomeomorph_iff_isOpenEmbedding_restrict.2 fun a => ?_
  have key (U : Set B.Source) (hU : IsOpen U) (ha : a ∈ U) (inj : InjOn B.proj U) :
      ∃ V ∈ 𝓝 a, IsOpenEmbedding (V.domRestrict B.proj) :=
    ⟨U, hU.mem_nhds ha, IsOpenEmbedding.of_continuous_injective_isOpenMap
      (B.continuous_proj.comp continuous_subtype_val) (injOn_iff_injective.1 inj)
      (B.isOpenMap_proj.domRestrict hU)⟩
  rcases a with p | q
  · refine key (range Sum.inl) isOpen_range_inl (mem_range_self p) ?_
    rintro _ ⟨v, rfl⟩ _ ⟨w, rfl⟩ h
    exact congrArg Sum.inl ((B.proj_eq_iff _ _).1 h)
  · set U : Set B.inside := (fun w => (B.side w).1) ⁻¹' ball (B.side q).1 (1 / 2) with hU
    have Uo : IsOpen U := isOpen_ball.preimage
      (continuous_fst.comp B.contMDiff_side.continuous)
    refine key (Sum.inr '' U) (IsOpenEmbedding.inr.isOpenMap _ Uo)
      (mem_image_of_mem _ (mem_ball_self one_half_pos)) ?_
    rintro _ ⟨v, hv, rfl⟩ _ ⟨w, hw, rfl⟩ h
    have r := (B.proj_eq_iff _ _).1 h
    have e : (B.side v).1 = (B.side w).1 := torusMk_injOn_ball _ hv hw r.1
    refine congrArg Sum.inr (Subtype.ext ?_)
    change Halved.mk (N := N) ((B.side v).1, (B.side v).2) =
      Halved.mk (N := N) ((B.side w).1, (B.side w).2)
    rw [e, r.2]

theorem glues_iff (p : B.outside) (q : B.inside) :
    B.Glues p q ↔ p.1 = B.box ((B.side q).1, discProjection B.disc (B.side q).2) := by
  constructor
  · rintro ⟨x, -, -, hp, hz⟩
    rw [hz, discProjection_discSection]
    exact hp
  · intro hp
    have one : 1 < ‖discProjection B.disc (B.side q).2‖ :=
      not_le.1 fun hc => p.2 (hp ▸ B.box_mem_closedBox.2 hc)
    refine ⟨_, one, norm_discProjection_lt B.disc q.2, hp,
      (discSection_discProjection B.disc fun h => ?_).symm⟩
    rw [h, norm_zero] at one
    linarith

theorem continuous_sideProjection :
    Continuous fun q : B.inside => discProjection B.disc (B.side q).2 :=
  (continuousOn_discProjection B.disc).comp_continuous
    (continuous_snd.comp B.contMDiff_side.continuous) fun q => q.2

theorem isClosed_glues : IsClosed {p : B.outside × B.inside | B.Glues p.1 p.2} := by
  have e : {p : B.outside × B.inside | B.Glues p.1 p.2} =
      {p | p.1.1 = B.box ((B.side p.2).1, discProjection B.disc (B.side p.2).2)} :=
    Set.ext fun p => B.glues_iff p.1 p.2
  rw [e]
  refine isClosed_eq (continuous_subtype_val.comp continuous_fst)
    (B.isLocalDiffeomorph_box.contMDiff.continuous.comp ?_)
  exact ((continuous_fst.comp B.contMDiff_side.continuous).comp continuous_snd).prodMk
    (B.continuous_sideProjection.comp continuous_snd)

theorem eventually_not_rel (a b : B.Source) (h : ¬ B.Rel a b) :
    ∀ᶠ p in 𝓝 a ×ˢ 𝓝 b, ¬ B.Rel p.1 p.2 := by
  have inlm (p : B.outside) : 𝓝 (Sum.inl p : B.Source) = map Sum.inl (𝓝 p) :=
    ((IsOpenEmbedding.inl).map_nhds_eq p).symm
  have inrm (q : B.inside) : 𝓝 (Sum.inr q : B.Source) = map Sum.inr (𝓝 q) :=
    ((IsOpenEmbedding.inr).map_nhds_eq q).symm
  have torus : Continuous fun w : B.inside => torusMk (B.side w).1 :=
    (continuous_torusMk r).comp (continuous_fst.comp B.contMDiff_side.continuous)
  have second : Continuous fun w : B.inside => (B.side w).2 :=
    continuous_snd.comp B.contMDiff_side.continuous
  rcases a with p | q <;> rcases b with p' | q'
  · rw [inlm, inlm, prod_map_map_eq, eventually_map, ← nhds_prod_eq]
    exact (isClosed_eq continuous_fst continuous_snd).isOpen_compl.mem_nhds h
  · rw [inlm, inrm, prod_map_map_eq, eventually_map, ← nhds_prod_eq]
    exact B.isClosed_glues.isOpen_compl.mem_nhds h
  · rw [inrm, inlm, prod_map_map_eq, eventually_map, ← nhds_prod_eq]
    exact (B.isClosed_glues.preimage continuous_swap).isOpen_compl.mem_nhds h
  · rw [inrm, inrm, prod_map_map_eq, eventually_map, ← nhds_prod_eq]
    have c : IsClosed {w : B.inside × B.inside |
        torusMk (B.side w.1).1 = torusMk (B.side w.2).1 ∧ (B.side w.1).2 = (B.side w.2).2} :=
      (isClosed_eq (torus.comp continuous_fst) (torus.comp continuous_snd)).inter
        (isClosed_eq (second.comp continuous_fst) (second.comp continuous_snd))
    exact c.isOpen_compl.mem_nhds h

theorem t2Space_glued : T2Space B.Glued := by
  refine t2Space_iff_disjoint_nhds.2 fun x y hxy => ?_
  obtain ⟨a, rfl⟩ := B.surjective_proj x
  obtain ⟨b, rfl⟩ := B.surjective_proj y
  have h : ¬ B.Rel a b := fun h => hxy ((B.proj_eq_iff _ _).2 h)
  obtain ⟨U, hU, V, hV, hUV⟩ := eventually_prod_iff.1 (B.eventually_not_rel a b h)
  have m (c : B.Source) (W : B.Source → Prop) (hW : ∀ᶠ v in 𝓝 c, W v) :
      B.proj '' {v | W v} ∈ 𝓝 (B.proj c) := by
    rw [← B.isLocalHomeomorph_proj.map_nhds_eq c]
    exact image_mem_map hW
  refine disjoint_iff_inf_le.2 ?_
  rw [le_bot_iff, ← empty_mem_iff_bot]
  refine mem_of_superset (inter_mem_inf (m a U hU) (m b V hV)) ?_
  rintro z ⟨⟨u, hu, rfl⟩, v, hv, e⟩
  exact hUV hu hv ((B.proj_eq_iff _ _).1 e.symm)

theorem secondCountable_glued : SecondCountableTopology B.Glued := by
  have : SecondCountableTopology B.inside := inferInstance
  have q : IsOpenQuotientMap B.proj :=
    ⟨B.surjective_proj, B.continuous_proj, B.isOpenMap_proj⟩
  have h := q.isTopologicalBasis (isBasis_countableBasis B.Source)
  exact h.secondCountableTopology ((countable_countableBasis B.Source).image _)

theorem compactSpace_glued : CompactSpace B.Glued := by
  have cb : Continuous B.box := B.isLocalDiffeomorph_box.contMDiff.continuous
  have mem_open (a : Fin r → ℝ) (x : EuclideanSpace ℝ (Fin (m + 1))) (s : ℝ) :
      B.box (a, x) ∈ B.box '' (univ ×ˢ ball 0 s) ↔ ‖x‖ < s := by
    constructor
    · rintro ⟨⟨b, z⟩, ⟨-, hz⟩, e⟩
      obtain rfl := ((B.box_eq_iff _ _).1 e).2
      exact mem_ball_zero_iff.1 hz
    · exact fun h => ⟨(a, x), ⟨mem_univ _, mem_ball_zero_iff.2 h⟩, rfl⟩
  have boxopen : IsOpen (B.box '' (univ ×ˢ ball 0 (3 / 2))) :=
    B.isLocalDiffeomorph_box.isOpenMap _ (isOpen_univ.prod isOpen_ball)
  set K₁ : Set B.outside := Subtype.val ⁻¹' (B.box '' (univ ×ˢ ball 0 (3 / 2)))ᶜ with hK₁
  have c₁ : IsCompact K₁ := by
    refine IsEmbedding.subtypeVal.isCompact_iff.2 ?_
    rw [hK₁, image_preimage_eq_of_subset]
    · exact boxopen.isClosed_compl.isCompact
    · intro w hw
      rw [Subtype.range_coe]
      rintro ⟨⟨a, x⟩, ⟨-, hx⟩, rfl⟩
      exact hw ⟨(a, x), ⟨mem_univ _, mem_ball_zero_iff.2
        ((mem_closedBall_zero_iff.1 hx).trans_lt (by norm_num))⟩, rfl⟩
  set T : Set ((Fin r → ℝ) × B.manifold) :=
    Icc (0 : Fin r → ℝ) 1 ×ˢ (B.disc.toFun '' ball 0 (4 / 3))ᶜ with hT
  have cT : IsCompact T := isCompact_Icc.prod
    (B.disc.isSmoothOpenEmbedding.isOpenEmbedding.isOpenMap _ isOpen_ball).isClosed_compl.isCompact
  have Tcore (t : T) : t.1.2 ∈ B.disc.core := by
    intro hc
    exact t.2.2 (image_mono (closedBall_subset_ball (by norm_num)) hc)
  let f : T → B.inside := fun t => B.sidePoint t.1.1 t.1.2 (Tcore t)
  have cf : Continuous f := by
    refine Continuous.subtype_mk ?_ _
    exact (halvedHomeomorph N (((Fin r → ℝ) × B.manifold))).symm.continuous.comp
      (show Continuous fun t : T => (t.1) from
        continuous_subtype_val)
  have : CompactSpace T := isCompact_iff_compactSpace.1 cT
  have c : IsCompact (B.proj '' (Sum.inl '' K₁) ∪ B.proj '' (Sum.inr '' range f)) :=
    ((c₁.image continuous_inl).image B.continuous_proj).union
      (((isCompact_range cf).image continuous_inr).image B.continuous_proj)
  refine ⟨c.of_isClosed_subset isClosed_univ fun z _ => ?_⟩
  have viaT (a : Fin r → ℝ) (w : B.manifold) (hw : w ∉ B.disc.toFun '' ball 0 (4 / 3))
      (core : w ∈ B.disc.core) :
      B.proj (Sum.inr (B.sidePoint a w core)) ∈ B.proj '' (Sum.inr '' range f) := by
    obtain ⟨a', ha', e⟩ := exists_latticeRepresentative a
    refine ⟨_, mem_image_of_mem _ (mem_range_self (⟨(a', w), ha', hw⟩ : T)), ?_⟩
    exact (B.proj_eq_iff _ _).2 ⟨e, rfl⟩
  have far (y : EuclideanSpace ℝ (Fin (m + 1))) (s t : ℝ) (hs : 0 < s) (h : ‖y‖ < s)
      (h0 : 0 < ‖y‖) (e : 2 / s = t) : t < ‖discInversion y‖ := by
    rw [norm_discInversion, ← e]
    exact div_lt_div_of_pos_left two_pos h0 h
  obtain ⟨a, rfl⟩ := B.surjective_proj z
  rcases a with p | q
  · by_cases hp : p.1 ∈ B.box '' (univ ×ˢ ball 0 (3 / 2))
    · obtain ⟨⟨a, x⟩, ⟨-, hx⟩, e⟩ := hp
      rw [mem_ball_zero_iff] at hx
      have x1 : 1 < ‖x‖ := not_le.1 fun hc => p.2 (e ▸ B.box_mem_closedBox.2 hc)
      have core : discSection B.disc x ∈ B.disc.core :=
        discSection_mem_core B.disc (norm_pos_iff.1 (lt_trans one_pos x1))
          (hx.trans (by norm_num))
      have nb : discSection B.disc x ∉ B.disc.toFun '' ball 0 (4 / 3) := by
        rw [discSection, B.disc.injective.mem_set_image, mem_ball_zero_iff, not_lt]
        exact (far x (3 / 2) (4 / 3) (by norm_num) hx (lt_trans one_pos x1) (by norm_num)).le
      refine Or.inr ?_
      have g : B.proj (Sum.inl p) = B.proj (Sum.inr (B.sidePoint a _ core)) :=
        (B.proj_eq_iff _ _).2 ⟨x, x1, hx.trans (by norm_num), e.symm, rfl⟩
      rw [g]
      exact viaT a _ nb core
    · exact Or.inl (mem_image_of_mem _ (mem_image_of_mem _ hp))
  · by_cases hq : (B.side q).2 ∈ B.disc.toFun '' ball 0 (4 / 3)
    · obtain ⟨y, hy, e⟩ := hq
      rw [mem_ball_zero_iff] at hy
      have y1 : 1 < ‖y‖ := (apply_mem_core_iff B.disc y).1 (e.symm ▸ q.2)
      have x32 : 3 / 2 < ‖discInversion y‖ :=
        far y (4 / 3) (3 / 2) (by norm_num) hy (lt_trans one_pos y1) (by norm_num)
      have out : B.box ((B.side q).1, discInversion y) ∈ B.outside := fun hc => by
        have := B.box_mem_closedBox.1 hc
        linarith
      have g : B.proj (Sum.inr q) = B.proj (Sum.inl ⟨_, out⟩) := by
        refine (B.proj_eq_iff _ _).2 ((B.glues_iff _ _).2 ?_)
        rw [← e, discProjection_apply]
      refine Or.inl ?_
      rw [g]
      refine mem_image_of_mem _ (mem_image_of_mem _ ?_)
      change B.box ((B.side q).1, discInversion y) ∉ B.box '' (univ ×ˢ ball 0 (3 / 2))
      rw [mem_open, not_lt]
      exact x32.le
    · exact Or.inr (viaT (B.side q).1 (B.side q).2 hq q.2)

theorem isLocalDiffeomorph_comp_of_retraction {E H V U X : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace V]
    [ChartedSpace H V] [TopologicalSpace U] [ChartedSpace H U] [TopologicalSpace X]
    [ChartedSpace H X] (π : U → X) (hπ : ∀ a, ContMDiffAt I I ∞ π a)
    (hσ : ∀ a, ∃ σ : OpenPartialHomeomorph U X, a ∈ σ.source ∧ ⇑σ = π ∧
      ContMDiffOn I I ∞ σ.symm σ.target)
    (j : V → U) (hj : ContMDiff I I ∞ j) (jo : IsOpenEmbedding j) (ρ : U → V)
    (hρ : ContMDiff I I ∞ ρ) (ρj : ∀ v, ρ (j v) = v) :
    IsLocalDiffeomorph I I ∞ (π ∘ j) := by
  intro v
  obtain ⟨σ, hv, e, hs⟩ := hσ (j v)
  set S : Set U := σ.source ∩ range j with hS
  have So : IsOpen S := σ.open_source.inter jo.isOpen_range
  have To : IsOpen (σ '' S) := σ.isOpen_image_of_subset_source So inter_subset_left
  have back (w : V) (hw : j w ∈ σ.source) : σ.symm (π (j w)) = j w := by
    rw [← e]
    exact σ.left_inv hw
  let Φ : PartialDiffeomorph I I V X ∞ :=
          { toFun := π ∘ j
            invFun := ρ ∘ σ.symm
            source := j ⁻¹' σ.source
            target := σ '' S
            map_source' := fun w hw => ⟨j w, ⟨hw, mem_range_self w⟩, congrFun e _⟩
            map_target' := by
              rintro _ ⟨u, ⟨hu, w, rfl⟩, rfl⟩
              change j (ρ (σ.symm (σ (j w)))) ∈ σ.source
              rw [σ.left_inv hu, ρj]
              exact hu
            left_inv' := fun w hw => by
              change ρ (σ.symm (π (j w))) = w
              rw [back w hw, ρj]
            right_inv' := by
              rintro _ ⟨u, ⟨hu, w, rfl⟩, rfl⟩
              change π (j (ρ (σ.symm (σ (j w))))) = σ (j w)
              rw [σ.left_inv hu, ρj, e]
            open_source := σ.open_source.preimage jo.continuous
            open_target := To
            contMDiffOn_toFun := fun w _ => ((hπ (j w)).comp w (hj w)).contMDiffWithinAt
            contMDiffOn_invFun := hρ.comp_contMDiffOn (hs.mono (by
              rintro _ ⟨u, ⟨hu, -⟩, rfl⟩
              exact σ.map_source hu)) }
  exact Φ.isLocalDiffeomorphAt _ _ _ hv

theorem exists_smooth_glued :
    ∃ (X : CompactManifold.{0} (manifoldModel (N + 1))) (L : B.outside → X) (R : B.inside → X),
      IsLocalDiffeomorph (manifoldModel (N + 1)) (manifoldModel (N + 1)) ∞ L ∧
      IsLocalDiffeomorph (manifoldModel (N + 1)) (manifoldModel (N + 1)) ∞ R ∧
      (∀ x, x ∈ range L ∨ x ∈ range R) ∧
      ∀ a b : B.Source, Sum.elim L R a = Sum.elim L R b ↔ B.Rel a b := by
  have : Nonempty (ManifoldHalfSpace (N + 1)) := ⟨⟨0, fun _ _ => le_rfl⟩⟩
  obtain ⟨cs, sm, hs, hσ⟩ := HomotopySphere.exists_manifold_of_surjective
    (I := manifoldModel (N + 1)) B.proj B.isLocalHomeomorph_proj B.surjective_proj
    fun a b h => B.exists_transition a b ((B.proj_eq_iff _ _).1 h)
  have := B.t2Space_glued
  have := B.secondCountable_glued
  have := B.compactSpace_glued
  by_cases empty : IsEmpty B.Source
  · refine ⟨⟨B.Glued⟩, fun p => B.proj (Sum.inl p), fun q => B.proj (Sum.inr q),
      fun p => (empty.false (Sum.inl p)).elim, fun q => (empty.false (Sum.inr q)).elim,
      fun x => ?_, fun a => (empty.false a).elim⟩
    obtain ⟨a, -⟩ := B.surjective_proj x
    exact (empty.false a).elim
  refine ⟨⟨B.Glued⟩, fun p => B.proj (Sum.inl p), fun q => B.proj (Sum.inr q), ?_, ?_,
    fun x => ?_, fun a b => ?_⟩
  · intro p
    exact isLocalDiffeomorph_comp_of_retraction B.proj hs hσ (Sum.inl : B.outside → B.Source)
      ContMDiff.inl IsOpenEmbedding.inl (Sum.elim id fun _ => p)
      (contMDiff_id.sumElim contMDiff_const) (fun _ => rfl) p
  · intro q
    exact isLocalDiffeomorph_comp_of_retraction B.proj hs hσ (Sum.inr : B.inside → B.Source)
      ContMDiff.inr IsOpenEmbedding.inr (Sum.elim (fun _ => q) id)
      (contMDiff_const.sumElim contMDiff_id) (fun _ => rfl) q
  · obtain ⟨a, rfl⟩ := B.surjective_proj x
    rcases a with p | q
    · exact Or.inl ⟨p, rfl⟩
    · exact Or.inr ⟨q, rfl⟩
  · have e (c : B.Source) : Sum.elim (fun p => B.proj (Sum.inl p)) (fun q => B.proj (Sum.inr q)) c =
        B.proj c := by
      cases c <;> rfl
    exact (Eq.congr (e a) (e b)).trans (B.proj_eq_iff a b)

end BoxDatum

theorem isLocalDiffeomorphAt_of_inverse {E E' H H' X Y : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
    [TopologicalSpace X] [ChartedSpace H X] [TopologicalSpace Y] [ChartedSpace H' Y] {f : X → Y}
    {g : Y → X} {S : Set X} {T : Set Y} (hS : IsOpen S) (hT : IsOpen T) {x : X} (hx : x ∈ S)
    (hf : ∀ a ∈ S, f a ∈ T ∧ g (f a) = a) (hg : ∀ b ∈ T, g b ∈ S ∧ f (g b) = b)
    (sf : ContMDiffOn I J ∞ f S) (sg : ContMDiffOn J I ∞ g T) : IsLocalDiffeomorphAt I J ∞ f x :=
  let Φ : PartialDiffeomorph I J X Y ∞ :=
    { toFun := f
      invFun := g
      source := S
      target := T
      map_source' := fun a ha => (hf a ha).1
      map_target' := fun b hb => (hg b hb).1
      left_inv' := fun a ha => (hf a ha).2
      right_inv' := fun b hb => (hg b hb).2
      open_source := hS
      open_target := hT
      contMDiffOn_toFun := sf
      contMDiffOn_invFun := sg }
  Φ.isLocalDiffeomorphAt _ _ _ hx

def boxOutside {r m : ℕ} {W : Type} [TopologicalSpace W]
    (box : (Fin r → ℝ) × EuclideanSpace ℝ (Fin (m + 1)) → W) : Set W :=
  (box '' (univ ×ˢ closedBall 0 1))ᶜ

theorem exists_boxSurgery {D r m : ℕ} (hD : r + (m + 1) = D)
    (W : CompactManifold.{0} (manifoldModel D))
    (box : (Fin r → ℝ) × EuclideanSpace ℝ (Fin (m + 1)) → W)
    (hbox : IsLocalDiffeomorph (𝓘(ℝ, Fin r → ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))))
      (manifoldModel D) ∞ box)
    (heq : ∀ a b, box a = box b ↔ torusMk a.1 = torusMk b.1 ∧ a.2 = b.2)
    (M : CompactManifold.{0} (closedModel (m + 1)))
    (d : HomotopySphere.EvenSurgery.Closing.Disc M) :
    IsClosed (box '' (univ ×ˢ closedBall 0 1)) ∧
    ∃ (X : CompactManifold.{0} (manifoldModel D)) (L : W → X) (R : (Fin r → ℝ) × M → X),
      (∀ p ∈ boxOutside box,
        IsLocalDiffeomorphAt (manifoldModel D) (manifoldModel D) ∞ L p) ∧
      (∀ a : (Fin r → ℝ) × M, a.2 ∈ d.core →
        IsLocalDiffeomorphAt (𝓘(ℝ, Fin r → ℝ).prod (closedModel (m + 1))) (manifoldModel D) ∞ R a) ∧
      (∀ y, (∃ p ∈ boxOutside box, L p = y) ∨ ∃ a : (Fin r → ℝ) × M, a.2 ∈ d.core ∧ R a = y) ∧
      InjOn L (boxOutside box) ∧
      (∀ a b : (Fin r → ℝ) × M, a.2 ∈ d.core → b.2 ∈ d.core →
        (R a = R b ↔ torusMk a.1 = torusMk b.1 ∧ a.2 = b.2)) ∧
      (∀ p ∈ boxOutside box, ∀ a : (Fin r → ℝ) × M, a.2 ∈ d.core →
        (L p = R a ↔ p = box (a.1, discProjection d a.2))) ∧
      ∀ a : (Fin r → ℝ) × M, a.2 ∈ d.core → ∀ y, R a = y →
        (manifoldModel D).IsInteriorPoint y := by
  obtain ⟨N, rfl⟩ : ∃ N, D = N + 1 := ⟨D - 1, by omega⟩
  let B : BoxDatum N r m := ⟨W, box, hbox, heq, M, d, hD⟩
  let : ChartedSpace (Fin (N + 1) → ℝ) ((Fin r → ℝ) × M) :=
    productChartedSpace hD (X := Fin r → ℝ) (Y := M)
  have : IsManifold (closedModel (N + 1)) ∞ ((Fin r → ℝ) × M) :=
    productChartedSpace_isManifold hD (X := Fin r → ℝ) (Y := M)
  refine ⟨(B.isCompact_closedBox 1).isClosed, ?_⟩
  obtain ⟨X, L₀, R₀, hL, hR, hcover, hrel⟩ := B.exists_smooth_glued
  have two : (2 : ℝ) • EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ) ≠ 0 := by
    simp
  have base : d.toFun ((2 : ℝ) • EuclideanSpace.single 0 1) ∈ d.core := by
    rw [apply_mem_core_iff, norm_smul]
    simp
  let q₀ : B.inside := B.sidePoint 0 _ base
  classical
  let L : W → X := fun p => if h : p ∈ B.outside then L₀ ⟨p, h⟩ else R₀ q₀
  let R : (Fin r → ℝ) × M → X := fun a =>
    if h : a.2 ∈ d.core then R₀ (B.sidePoint a.1 a.2 h) else R₀ q₀
  have Lv (p : W) (hp : p ∈ B.outside) : L p = L₀ ⟨p, hp⟩ := dite_eq_left hp
  have Rv (a : (Fin r → ℝ) × M) (ha : a.2 ∈ d.core) : R a = R₀ (B.sidePoint a.1 a.2 ha) :=
    dite_eq_left ha
  have relL (p p' : B.outside) : L₀ p = L₀ p' ↔ p = p' := hrel (Sum.inl p) (Sum.inl p')
  have relR (q q' : B.inside) : R₀ q = R₀ q' ↔
      torusMk (B.side q).1 = torusMk (B.side q').1 ∧ (B.side q).2 = (B.side q').2 :=
    hrel (Sum.inr q) (Sum.inr q')
  have relLR (p : B.outside) (q : B.inside) : L₀ p = R₀ q ↔ B.Glues p q :=
    hrel (Sum.inl p) (Sum.inr q)
  have interiorR (q : B.inside) : (manifoldModel (N + 1)).IsInteriorPoint (R₀ q) := by
    refine ((hR q).isInteriorPoint_iff (by simp)).1 ?_
    change extChartAt (manifoldModel (N + 1)) q q ∈ interior (range (manifoldModel (N + 1)))
    have pos : 0 < extChartAt (manifoldModel (N + 1)) q q 0 := by
      have e : extChartAt (manifoldModel (N + 1)) q q =
          extChartAt (manifoldModel (N + 1)) q.1 q.1 := rfl
      rw [e, extChartAt_halved, HomotopySphere.EvenSurgery.Closing.expShift_zero]
      exact Real.exp_pos _
    rw [HomotopySphere.EvenSurgery.Closing.range_model]
    have o : IsOpen {w : Fin (N + 1) → ℝ | 0 < w 0} :=
      isOpen_lt continuous_const (continuous_apply 0)
    refine interior_maximal (t := {w : Fin (N + 1) → ℝ | 0 < w 0}) (fun w hw => ?_) o pos
    exact le_of_lt (show 0 < w 0 from hw)
  refine ⟨X, L, R, fun p hp => ?_, fun a ha => ?_, fun y => ?_, fun p hp p' hp' e => ?_,
    fun a b ha hb => ?_, fun p hp a ha => ?_, fun a ha y e => ?_⟩
  · have h := hL ⟨p, hp⟩
    set g := h.localInverse with hg
    have gmem : (⟨p, hp⟩ : B.outside) ∈ g.target := h.localInverse_mem_target
    have gsmooth : ContMDiffOn (manifoldModel (N + 1)) (manifoldModel (N + 1)) ∞ g g.source :=
      h.contMDiffOn_localInverse
    have gopen : IsOpen g.source := h.localInverse_open_source
    have fg (z : X) (hz : z ∈ g.source) : L₀ (g z) = z := h.localInverse_right_inv hz
    have fmem (w : B.outside) (hw : w ∈ g.target) : L₀ w ∈ g.source ∧ g (L₀ w) = w := by
      have m : g.symm w ∈ g.source := g.map_target' hw
      have r : g (g.symm w) = w := g.right_inv' hw
      have e : L₀ w = g.symm w := by
        conv_lhs => rw [← r]
        exact fg _ m
      exact ⟨e.symm ▸ m, (congrArg g e).trans r⟩
    set S : Set W := Subtype.val '' g.target with hS
    have So : IsOpen S := B.outside.isOpen.isOpenMap_subtype_val _ g.open_target
    refine isLocalDiffeomorphAt_of_inverse (f := L) (g := fun z => (g z).1) So gopen
      (mem_image_of_mem _ gmem) (fun w hw => ?_) (fun z hz => ?_) ?_
      (contMDiff_subtype_val.comp_contMDiffOn gsmooth)
    · obtain ⟨u, hu, rfl⟩ := hw
      rw [Lv u.1 u.2]
      exact ⟨(fmem u hu).1, congrArg Subtype.val (fmem u hu).2⟩
    · refine ⟨mem_image_of_mem _ (g.map_source' hz), ?_⟩
      rw [Lv _ (g z).2]
      exact fg z hz
    · rintro w ⟨u, hu, rfl⟩
      refine ContMDiffAt.contMDiffWithinAt ?_
      have c : ContMDiffAt (manifoldModel (N + 1)) (manifoldModel (N + 1)) ∞
          (fun v : B.outside => L v.1) u :=
        hL.contMDiff.contMDiffAt.congr_of_eventuallyEq
          (Eventually.of_forall fun v => Lv v.1 v.2)
      exact contMDiffAt_subtype_iff.1 c
  · have h := hR (B.sidePoint a.1 a.2 ha)
    set g := h.localInverse with hg
    have gmem : B.sidePoint a.1 a.2 ha ∈ g.target := h.localInverse_mem_target
    have gsmooth : ContMDiffOn (manifoldModel (N + 1)) (manifoldModel (N + 1)) ∞ g g.source :=
      h.contMDiffOn_localInverse
    have gopen : IsOpen g.source := h.localInverse_open_source
    have fg (z : X) (hz : z ∈ g.source) : R₀ (g z) = z := h.localInverse_right_inv hz
    have fmem (w : B.inside) (hw : w ∈ g.target) : R₀ w ∈ g.source ∧ g (R₀ w) = w := by
      have m : g.symm w ∈ g.source := g.map_target' hw
      have r : g (g.symm w) = w := g.right_inv' hw
      have e : R₀ w = g.symm w := by
        conv_lhs => rw [← r]
        exact fg _ m
      exact ⟨e.symm ▸ m, (congrArg g e).trans r⟩
    have co : IsOpen {b : (Fin r → ℝ) × M | b.2 ∈ d.core} := d.isOpen_core.preimage continuous_snd
    let lift : (Fin r → ℝ) × M → B.inside := fun b =>
      if h : b.2 ∈ d.core then B.sidePoint b.1 b.2 h else B.sidePoint a.1 a.2 ha
    have lv (b : (Fin r → ℝ) × M) (hb : b.2 ∈ d.core) : lift b = B.sidePoint b.1 b.2 hb :=
      dite_eq_left hb
    have ls : ContMDiffOn (𝓘(ℝ, Fin r → ℝ).prod (closedModel (m + 1))) (manifoldModel (N + 1)) ∞
        lift {b : (Fin r → ℝ) × M | b.2 ∈ d.core} := fun b hb =>
      (B.contMDiffAt_inside (fun c => c) b contMDiffAt_id lift (by
        filter_upwards [co.mem_nhds hb] with c hc
        rw [lv c hc]
        rfl)).contMDiffWithinAt
    have side_lift (b : (Fin r → ℝ) × M) (hb : b.2 ∈ d.core) : B.side (lift b) = b := by
      rw [lv b hb]
      rfl
    have lift_side (q : B.inside) : lift (B.side q) = q := (lv (B.side q) q.2).trans rfl
    set S : Set ((Fin r → ℝ) × M) := {b | b.2 ∈ d.core} ∩ lift ⁻¹' g.target with hS
    have So : IsOpen S := ls.continuousOn.isOpen_inter_preimage co g.open_target
    refine isLocalDiffeomorphAt_of_inverse (f := R) (g := fun z => B.side (g z)) So gopen
      (show a ∈ S from ⟨ha, by rw [mem_preimage, lv a ha]; exact gmem⟩)
      (fun w hw => ?_) (fun z hz => ?_) (fun w hw => ?_)
      (B.contMDiff_side.comp_contMDiffOn gsmooth)
    · rw [Rv w hw.1, ← lv w hw.1]
      exact ⟨(fmem _ hw.2).1,
        (congrArg B.side (fmem _ hw.2).2).trans (side_lift w hw.1)⟩
    · refine ⟨⟨(g z).2, ?_⟩, ?_⟩
      · rw [mem_preimage, lift_side]
        exact g.map_source' hz
      · rw [Rv (B.side (g z)) (g z).2]
        exact fg z hz
    · refine ContMDiffAt.contMDiffWithinAt ?_
      refine (hR.contMDiff.contMDiffAt.comp w (ls.contMDiffAt (co.mem_nhds hw.1))
        ).congr_of_eventuallyEq ?_
      filter_upwards [co.mem_nhds hw.1] with c hc
      rw [Rv c hc, comp_apply, lv c hc]
  · rcases hcover y with ⟨p, rfl⟩ | ⟨q, rfl⟩
    · exact Or.inl ⟨p.1, p.2, Lv p.1 p.2⟩
    · exact Or.inr ⟨B.side q, q.2, Rv _ q.2⟩
  · rw [Lv p hp, Lv p' hp', relL] at e
    exact congrArg Subtype.val e
  · rw [Rv a ha, Rv b hb, relR]
    rfl
  · rw [Lv p hp, Rv a ha, relLR, B.glues_iff]
    rfl
  · rw [← e, Rv a ha]
    exact interiorR _

end Novikov.WallSurgery.Tori
