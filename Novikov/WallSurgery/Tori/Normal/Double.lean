module

public import Novikov.WallSurgery.Tori.Tools
public import Novikov.WallSurgery.Tori.BoundaryPieces
public import Novikov.WallSurgery.Tori.Normal.SphereProduct
public import Novikov.WallSurgery.Normal.Glue
public import Novikov.SmoothCobordism.Slide.Interior

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace Filter
open scoped Manifold ContDiff unitInterval NNReal

namespace Novikov.WallSurgery.Tori

open SmoothCobordism (HandleSphere)
open SmoothCobordism.Slide (ManifoldInterior)
open _root_.Novikov.WallSurgery.Normal (Glued glueInl glueInr IsSmoothMatching liftTo
  contMDiffAt_liftTo eventually_liftTo contMDiffAt_interval normalizeTo norm_smul_normalizeTo
  contMDiffAt_normalizeTo)

variable {k n : ℕ} (y : StructureRep k n)

def discVec (x : y.manifold) : EuclideanSpace ℝ (Fin k) := (y.map x).1.1

theorem continuous_discVec : Continuous (discVec y) :=
  continuous_subtype_val.comp (continuous_fst.comp y.map.continuous)

theorem norm_discVec_le (x : y.manifold) : ‖discVec y x‖ ≤ 1 :=
  mem_closedBall_zero_iff.1 (y.map x).1.2

def doubleMap (p : Target k n) : SphereProduct k n := (p.2, stereoSpherePoint false p.1.1)

theorem continuous_doubleMap : Continuous (doubleMap (k := k) (n := n)) :=
  continuous_snd.prodMk (Continuous.subtype_mk
    ((contDiff_stereoSphere false).continuous.comp
      (continuous_subtype_val.comp continuous_fst)) _)

theorem doubleMap_injective : Injective (doubleMap (k := k) (n := n)) := by
  intro p q h
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  have e : stereoSphere false p.1.1 = stereoSphere false q.1.1 := congrArg Subtype.val h2
  have c := congrArg (stereoCoord false) e
  rw [stereoCoord_stereoSphere, stereoCoord_stereoSphere] at c
  exact Prod.ext (Subtype.ext c) h1

def outerSet (k n : ℕ) : Opens (SphereProduct k n) :=
  ⟨{z | (z.2 : EuclideanSpace ℝ (Fin (k+1))) (Fin.last k) < 15 / 113},
    isOpen_lt ((PiLp.continuous_apply 2 _ (Fin.last k)).comp
      (continuous_subtype_val.comp continuous_snd)) continuous_const⟩

theorem doubleMap_last (p : Target k n) :
    ((doubleMap p).2 : EuclideanSpace ℝ (Fin (k+1))) (Fin.last k) =
      (1 - ‖(p.1 : EuclideanSpace ℝ (Fin k))‖ ^ 2) /
        (1 + ‖(p.1 : EuclideanSpace ℝ (Fin k))‖ ^ 2) :=
  stereoUp_last _

theorem last_lt_iff (r c : ℝ) (hr : 0 ≤ r) (hc : 0 ≤ c) :
    (1 - r ^ 2) / (1 + r ^ 2) < (1 - c ^ 2) / (1 + c ^ 2) ↔ c < r := by
  rw [div_lt_div_iff₀ (by positivity) (by positivity), ← sq_lt_sq₀ hc hr]
  constructor <;> intro h <;> linarith

theorem doubleMap_mem_outer (p : Target k n) :
    doubleMap p ∈ outerSet k n ↔ 7 / 8 < ‖(p.1 : EuclideanSpace ℝ (Fin k))‖ := by
  change ((doubleMap p).2 : EuclideanSpace ℝ (Fin (k+1))) (Fin.last k) < 15 / 113 ↔ _
  rw [doubleMap_last, show (15 / 113 : ℝ) = (1 - (7 / 8) ^ 2) / (1 + (7 / 8) ^ 2) by norm_num]
  exact last_lt_iff _ _ (norm_nonneg _) (by norm_num)

abbrev CoreInterior := ManifoldInterior (manifoldModel (k + n)) y.manifold

def Matched (a : CoreInterior y) (b : outerSet k n) : Prop :=
  (b : SphereProduct k n) = doubleMap (y.map a.val)

theorem norm_lt_of_mem_interior {x : y.manifold}
    (hx : x ∈ (manifoldModel (k + n)).interior y.manifold) : ‖discVec y x‖ < 1 := by
  refine lt_of_le_of_ne (norm_discVec_le y x) fun h => ?_
  obtain ⟨c, rfl⟩ := exists_collar_eq y (q := x) (by
    change 1 / 2 < ‖discVec y x‖
    rw [h]
    norm_num)
  have h₁ : (c.1.2.2 : ℝ) = 0 := by
    have e : ‖discVec y (y.collar.toFun c)‖ = 1 - (c.1.2.2 : ℝ) / 2 := by
      unfold discVec
      rw [y.collar.map_toFun, norm_collarPoint]
    linarith
  have bd : (collarModel k n).IsBoundaryPoint c := by
    rw [ModelWithCorners.isBoundaryPoint_iff_isBoundaryPoint_val]
    have s : c.1.2.2 = ⊥ := Subtype.ext h₁
    change c.1 ∈ (collarModel k n).boundary _
    rw [ModelWithCorners.boundary_of_boundaryless_left, ModelWithCorners.boundary_of_boundaryless_left]
    refine ⟨mem_univ _, mem_univ _, ?_⟩
    rw [s]
    exact Icc_isBoundaryPoint_bot
  have := ((y.collar.isLocalDiffeomorph c).isBoundaryPoint_iff (by simp)).1 bd
  exact (manifoldModel (k + n)).disjoint_interior_boundary.le_bot ⟨hx, this⟩

theorem mem_interior_of_norm_lt {x : y.manifold} (hx : ‖discVec y x‖ < 1) :
    x ∈ (manifoldModel (k + n)).interior y.manifold := by
  rw [← (manifoldModel (k + n)).compl_boundary]
  exact fun h => hx.ne (y.norm_map x h)

theorem outer_norm {a : CoreInterior y} {b : outerSet k n} (h : Matched y a b) :
    7 / 8 < ‖discVec y a.val‖ :=
  (doubleMap_mem_outer (y.map a.val)).1 (h ▸ b.2)

theorem isPartialMatching_matched :
    _root_.Novikov.WallSurgery.Normal.IsPartialMatching (Matched y) := by
  refine ⟨fun h h' => Subtype.ext (h.trans h'.symm), ?_⟩
  intro a a' b h h'
  have e : y.map a.val = y.map a'.val := doubleMap_injective (h.symm.trans h')
  obtain ⟨c, hc⟩ := exists_collar_eq y (q := a.val) ((by norm_num : (1 / 2 : ℝ) < 7 / 8).trans
    (outer_norm y h))
  obtain ⟨c', hc'⟩ := exists_collar_eq y (q := a'.val) ((by norm_num : (1 / 2 : ℝ) < 7 / 8).trans
    (outer_norm y h'))
  have p : (collarPoint c.1 : Target k n) = collarPoint c'.1 := by
    rw [← y.collar.map_toFun, ← y.collar.map_toFun, hc, hc', e]
  exact SmoothCobordism.Slide.ManifoldInterior.val_injective
    (hc.symm.trans ((collar_eq_of_collarPoint_eq y p).trans hc'))

def collarDouble (a : HandleSphere k × (Fin n → ℝ) × unitInterval) : SphereProduct k n :=
  doubleMap (collarPoint a)

theorem contMDiff_collarDouble :
    ContMDiff (collarModel k n) 𝓘(ℝ, Fin (k + n) → ℝ) ∞ (collarDouble (k := k) (n := n)) := by
  intro a
  have hc : ContinuousAt (collarDouble (k := k) (n := n)) a :=
    (continuous_doubleMap.comp continuous_collarPoint).continuousAt
  have τ : ContMDiff (collarModel k n) 𝓘(ℝ, Fin n → ℝ) ∞
      fun a : HandleSphere k × (Fin n → ℝ) × unitInterval => a.2.1 :=
    contMDiff_fst.comp contMDiff_snd
  refine contMDiffAt_sphereProduct (fun a => a.2.1) (τ a)
    (Eventually.of_forall fun _ => rfl) ?_ hc
  have s : ContMDiff (collarModel k n) 𝓘(ℝ) ∞
      fun a : HandleSphere k × (Fin n → ℝ) × unitInterval => (a.2.2 : ℝ) :=
    contMDiff_subtypeVal_Icc.comp (contMDiff_snd.comp contMDiff_snd)
  have u : ContMDiff (collarModel k n) 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) ∞
      fun a : HandleSphere k × (Fin n → ℝ) × unitInterval =>
        (a.1 : EuclideanSpace ℝ (Fin k)) := by
    refine ContMDiff.comp ?_ contMDiff_fst
    exact contMDiff_coe_handleSphere k
  have v : ContMDiff (collarModel k n) 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) ∞
      fun a : HandleSphere k × (Fin n → ℝ) × unitInterval =>
        (1 - (a.2.2 : ℝ) / 2) • (a.1 : EuclideanSpace ℝ (Fin k)) := by
    have c : ContDiff ℝ ∞ fun t : ℝ => 1 - t / 2 := contDiff_const.sub (contDiff_id.div_const 2)
    exact (c.contMDiff.comp s).smul u
  exact ((contDiff_stereoSphere false).contMDiff.comp v) a

theorem exists_eventually_collar (x : y.manifold) (hx : 1 / 2 < ‖discVec y x‖) :
    ∃ (c : collarDomain k n ⊤) (g : y.manifold → collarDomain k n ⊤),
      y.collar.toFun c = x ∧
      ContMDiffAt (manifoldModel (k + n)) (collarModel k n) ∞ g x ∧
      ∀ᶠ x' in 𝓝 x, y.collar.toFun (g x') = x' := by
  obtain ⟨c, hc⟩ := exists_collar_eq y (q := x) hx
  have h := y.collar.isLocalDiffeomorph c
  subst hc
  exact ⟨c, h.localInverse, rfl, h.contMDiffAt_localInverse, h.localInverse_eventuallyEq_right⟩

theorem contMDiffAt_doubleMap_map (x : y.manifold) (hx : 1 / 2 < ‖discVec y x‖) :
    ContMDiffAt (manifoldModel (k + n)) 𝓘(ℝ, Fin (k + n) → ℝ) ∞
      (fun x' => doubleMap (y.map x')) x := by
  obtain ⟨c, g, hc, hg, hr⟩ := exists_eventually_collar y x hx
  refine ((contMDiff_collarDouble.comp contMDiff_subtype_val).contMDiffAt.comp x
    hg).congr_of_eventuallyEq ?_
  filter_upwards [hr] with x' hx'
  change doubleMap (y.map x') = doubleMap (collarPoint (g x').1)
  rw [← y.collar.map_toFun, hx']

open Classical in
theorem isSmoothMatching_matched :
    IsSmoothMatching 𝓘(ℝ, Fin (k + n) → ℝ) (Matched y) where
  toIsPartialMatching := isPartialMatching_matched y
  isClosed := isClosed_eq (continuous_subtype_val.comp continuous_snd)
    (continuous_doubleMap.comp (y.map.continuous.comp
      (SmoothCobordism.Slide.ManifoldInterior.continuous_val.comp continuous_fst)))
  extendLeft a b hab := by
    have hv := (by norm_num : (1 / 2 : ℝ) < 7 / 8).trans (outer_norm y hab)
    set f : CoreInterior y → SphereProduct k n := fun a' => doubleMap (y.map a'.val) with hf
    have smooth : ContMDiffAt 𝓘(ℝ, Fin (k + n) → ℝ) 𝓘(ℝ, Fin (k + n) → ℝ) ∞ f a :=
      (contMDiffAt_doubleMap_map y a.val hv).comp a
        (SmoothCobordism.Slide.ManifoldInterior.contMDiff_val a)
    have mem : f a ∈ outerSet k n := by
      change doubleMap (y.map a.val) ∈ outerSet k n
      rw [← hab]
      exact b.2
    refine ⟨liftTo (outerSet k n) b f, contMDiffAt_liftTo _ _ smooth mem, ?_⟩
    filter_upwards [eventually_liftTo (outerSet k n) b smooth.continuousAt mem] with a' ha'
    exact ha'
  extendRight a b hab := by
    have hv := outer_norm y hab
    have h1 := norm_lt_of_mem_interior y (SmoothCobordism.Slide.ManifoldInterior.val_mem a)
    have k0 : 0 < k := by
      refine Nat.pos_of_ne_zero fun z => ?_
      subst z
      have : discVec y a.val = 0 := Subsingleton.elim _ _
      rw [this, norm_zero] at hv
      norm_num at hv
    set z₀ : SphereProduct k n := b.1 with hz₀
    have hb : z₀ = doubleMap (y.map a.val) := hab
    set w : SphereProduct k n → EuclideanSpace ℝ (Fin k) := fun z =>
      stereoCoord false (z.2 : EuclideanSpace ℝ (Fin (k+1))) with hw
    have w₀ : w z₀ = discVec y a.val := by
      rw [hw, hb]
      exact stereoCoord_stereoSphere false _
    set a₀ := torusBase z₀.1 with ha₀
    have src : z₀.1 ∈ (torusBaseChart a₀).source := mem_torusBaseChart_source z₀.1
    obtain ⟨torus, sphere⟩ := contMDiffAt_sphereProduct_coords (k := k) z₀ a₀ src
    have pole : 1 + poleSign false * (z₀.2 : EuclideanSpace ℝ (Fin (k+1))) (Fin.last k) ≠ 0 := by
      have e : (z₀.2 : EuclideanSpace ℝ (Fin (k+1))) (Fin.last k) =
          (1 - ‖discVec y a.val‖ ^ 2) / (1 + ‖discVec y a.val‖ ^ 2) := by
        rw [hb]
        exact doubleMap_last _
      have p : 0 ≤ (1 - ‖discVec y a.val‖ ^ 2) / (1 + ‖discVec y a.val‖ ^ 2) := by
        have : ‖discVec y a.val‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) h1.le
        exact div_nonneg (by linarith) (by positivity)
      change 1 + 1 * _ ≠ 0
      rw [e, one_mul]
      exact (by linarith : (0 : ℝ) < 1 + _).ne'
    have ws : ContMDiffAt 𝓘(ℝ, Fin (k + n) → ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) ∞ w z₀ :=
      ContDiffAt.comp_contMDiffAt (g := stereoCoord false)
        (f := fun z : SphereProduct k n => (z.2 : EuclideanSpace ℝ (Fin (k+1))))
        (contDiffAt_stereoCoord false pole) sphere
    have w0 : w z₀ ≠ 0 := by
      rw [w₀, ← norm_pos_iff]
      linarith
    have nw : ContMDiffAt 𝓘(ℝ, Fin (k + n) → ℝ) 𝓘(ℝ) ∞ (fun z => ‖w z‖) z₀ :=
      ContDiffAt.comp_contMDiffAt (g := fun v : EuclideanSpace ℝ (Fin k) => ‖v‖)
        (contDiffAt_norm ℝ w0) ws
    set s : SphereProduct k n → ℝ := fun z => 2 * (1 - ‖w z‖) with hs
    have ss : ContMDiffAt 𝓘(ℝ, Fin (k + n) → ℝ) 𝓘(ℝ) ∞ s z₀ := by
      have c : ContDiff ℝ ∞ fun t : ℝ => 2 * (1 - t) :=
        contDiff_const.mul (contDiff_const.sub contDiff_id)
      exact c.contMDiff.contMDiffAt.comp z₀ nw
    have s0 : s z₀ ∈ Ioo (0 : ℝ) 1 := by
      change 2 * (1 - ‖w z₀‖) ∈ Ioo (0 : ℝ) 1
      rw [w₀]
      constructor <;> linarith
    have sn : ∀ᶠ z in 𝓝 z₀, s z ∈ Ioo (0 : ℝ) 1 :=
      ss.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds s0)
    have wn : ∀ᶠ z in 𝓝 z₀, w z ≠ 0 := ws.continuousAt.eventually_ne w0
    obtain ⟨u₀⟩ : Nonempty (HandleSphere k) :=
      ⟨normalizeTo ⟨EuclideanSpace.single ⟨0, k0⟩ 1, by simp⟩ (w z₀)⟩
    set c : SphereProduct k n → HandleSphere k × (Fin n → ℝ) × unitInterval := fun z =>
      (normalizeTo u₀ (w z), torusBaseChart a₀ z.1, projIcc 0 1 zero_le_one (s z)) with hc
    have cs : ContMDiffAt 𝓘(ℝ, Fin (k + n) → ℝ) (collarModel k n) ∞ c z₀ := by
      have un : ContMDiffAt 𝓘(ℝ, Fin (k + n) → ℝ) (𝓡 (k - 1)) ∞
          (fun z => normalizeTo u₀ (w z)) z₀ := (contMDiffAt_normalizeTo u₀ w0).comp z₀ ws
      have pr : ContMDiffAt 𝓘(ℝ, Fin (k + n) → ℝ) (𝓡∂ 1) ∞
          (fun z => projIcc (0 : ℝ) 1 zero_le_one (s z)) z₀ := by
        refine contMDiffAt_interval (ss.congr_of_eventuallyEq ?_)
        filter_upwards [sn] with z hz
        rw [projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hz)]
      exact un.prodMk (torus.prodMk pr)
    have cmem : c z₀ ∈ collarDomain k n ⊤ := by
      refine ⟨trivial, ?_⟩
      change ((projIcc (0 : ℝ) 1 zero_le_one (s z₀) : unitInterval) : ℝ) < 1
      rw [projIcc_of_mem zero_le_one (Ioo_subset_Icc_self s0)]
      exact s0.2
    set c₀ : collarDomain k n ⊤ := ⟨c z₀, cmem⟩ with hc₀
    set C : SphereProduct k n → collarDomain k n ⊤ := liftTo (collarDomain k n ⊤) c₀ c with hC
    have Cs : ContMDiffAt 𝓘(ℝ, Fin (k + n) → ℝ) (collarModel k n) ∞ C z₀ :=
      contMDiffAt_liftTo _ _ cs cmem
    have value : ∀ᶠ z in 𝓝 z₀, (C z).1 = c z ∧
        collarDouble (C z).1 = z ∧ ‖discVec y (y.collar.toFun (C z))‖ < 1 := by
      have pn : ∀ᶠ z : SphereProduct k n in 𝓝 z₀,
          1 + poleSign false * (z.2 : EuclideanSpace ℝ (Fin (k+1))) (Fin.last k) ≠ 0 :=
        (continuous_const.add (continuous_const.mul ((PiLp.continuous_apply 2 _ (Fin.last k)).comp
          (continuous_subtype_val.comp continuous_snd)))).continuousAt.eventually_ne pole
      have tn : ∀ᶠ z : SphereProduct k n in 𝓝 z₀, z.1 ∈ (torusBaseChart a₀).source :=
        continuous_fst.continuousAt.preimage_mem_nhds
          ((torusBaseChart a₀).open_source.mem_nhds src)
      filter_upwards [eventually_liftTo (collarDomain k n ⊤) c₀ cs.continuousAt cmem, sn, wn,
        pn, tn] with z h1' h2 h3 h4 h5
      have s1 : ((C z).1.2.2 : ℝ) = s z := by
        rw [show (C z).1 = c z from h1']
        change ((projIcc (0 : ℝ) 1 zero_le_one (s z) : unitInterval) : ℝ) = s z
        rw [projIcc_of_mem zero_le_one (Ioo_subset_Icc_self h2)]
      have pt : (1 - ((C z).1.2.2 : ℝ) / 2) • ((C z).1.1 : EuclideanSpace ℝ (Fin k)) = w z := by
        rw [s1, show (C z).1.1 = normalizeTo u₀ (w z) by rw [show (C z).1 = c z from h1']]
        have e : 1 - s z / 2 = ‖w z‖ := by
          rw [hs]
          ring
        rw [e]
        exact norm_smul_normalizeTo u₀ (w z)
      refine ⟨h1', Prod.ext ?_ (Subtype.ext ?_), ?_⟩
      · change torusMk (C z).1.2.1 = z.1
        rw [show (C z).1 = c z from h1']
        exact torusMk_torusBaseChart a₀ h5
      · change stereoSphere false ((1 - ((C z).1.2.2 : ℝ) / 2) •
          ((C z).1.1 : EuclideanSpace ℝ (Fin k))) = z.2
        rw [pt]
        exact stereoSphere_stereoCoord false (mem_sphere_zero_iff_norm.1 z.2.2) h4
      · unfold discVec
        rw [y.collar.map_toFun, norm_collarPoint, s1]
        linarith [h2.1]
    set incl : outerSet k n → SphereProduct k n := Subtype.val with hincl
    have bs : ContMDiffAt 𝓘(ℝ, Fin (k + n) → ℝ) (manifoldModel (k + n)) ∞
        (fun b' : outerSet k n => y.collar.toFun (C b')) b := by
      have h := (y.collar.isLocalDiffeomorph.contMDiff.contMDiffAt
        (x := C z₀)).comp z₀ Cs
      have v : ContMDiff 𝓘(ℝ, Fin (k + n) → ℝ) 𝓘(ℝ, Fin (k + n) → ℝ) ∞
          (fun b' : outerSet k n => (b' : SphereProduct k n)) := contMDiff_subtype_val
      exact ContMDiffAt.comp (g := y.collar.toFun ∘ C)
        (f := fun b' : outerSet k n => (b' : SphereProduct k n)) b h v.contMDiffAt
    set g : outerSet k n → CoreInterior y := fun b' =>
      if h : y.collar.toFun (C b') ∈ (manifoldModel (k + n)).interior y.manifold then
        SmoothCobordism.Slide.ManifoldInterior.mk _ h else a with hg
    have gv : ∀ᶠ b' in 𝓝 b, (g b').val = y.collar.toFun (C b') ∧ Matched y (g b') b' := by
      filter_upwards [continuous_subtype_val.continuousAt.eventually value] with b' hb'
      have m := mem_interior_of_norm_lt y hb'.2.2
      have e : (g b').val = y.collar.toFun (C b') := by
        rw [hg]
        simp only [dite_eq_left m]
        rfl
      refine ⟨e, ?_⟩
      change (b' : SphereProduct k n) = doubleMap (y.map (g b').val)
      rw [e, y.collar.map_toFun]
      exact hb'.2.1.symm
    refine ⟨g, ?_, gv.mono fun _ h => h.2⟩
    refine (SmoothCobordism.Slide.ManifoldInterior.contMDiffAt_iff_val).2
      (bs.congr_of_eventuallyEq ?_)
    filter_upwards [gv] with b' hb'
    exact hb'.1

end Novikov.WallSurgery.Tori
