module

public import Novikov.StableHomeomorphism.End.Cut.Homology
public import Novikov.StableHomeomorphism.End.Acyclic.Orientation
public import Novikov.Microbundle.Basic
public import Novikov.HomotopySphere.Disc.Homotopy
public import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

noncomputable section

open Set Function Topology Metric
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open Novikov.SmoothCobordism Novikov.TopologicalMicrobundle Novikov.LefschetzDuality
open scoped Manifold ContDiff unitInterval

namespace Novikov.EndCollar

universe u

theorem homologyBijective_of_square {A B : Type} {A' B' : Type u} [TopologicalSpace A]
    [TopologicalSpace B] [TopologicalSpace A'] [TopologicalSpace B'] (a : A' ≃ₜ A) (b : B' ≃ₜ B)
    (f' : C(A', B')) (f : C(A, B)) (comm : ∀ x, b (f' x) = f (a x))
    (h : HomologyBijective f') : HomologyBijective f := fun n => by
  have bij : ∀ {P : Type u} {Q : Type} [TopologicalSpace P] [TopologicalSpace Q] (e : P ≃ₜ Q),
      Bijective (Homology.map ℤ (e : C(P, Q)) n) := fun e =>
    Homology.quasiIso_of_homotopy_inverse ℤ e.toHomotopyEquiv.toFun e.toHomotopyEquiv.invFun
      e.toHomotopyEquiv.left_inv e.toHomotopyEquiv.right_inv n
  have s : f.comp (a : C(A', A)) = (b : C(B', B)).comp f' :=
    ContinuousMap.ext fun x => (comm x).symm
  have t : (Homology.map ℤ f n).comp (Homology.map ℤ (a : C(A', A)) n) =
      (Homology.map ℤ (b : C(B', B)) n).comp (Homology.map ℤ f' n) := by
    rw [← Homology.map_comp, ← Homology.map_comp, s]
  have v : Bijective (Homology.map ℤ f n ∘ Homology.map ℤ (a : C(A', A)) n) := by
    rw [← LinearMap.coe_comp, t]
    exact (bij b).comp (h n)
  exact (Bijective.of_comp_iff _ (bij a)).mp v

theorem isEuclideanNeighborhoodRetract_of_retract_open {X : Type} [TopologicalSpace X] {d : ℕ}
    (i : C(X, EuclideanSpace ℝ (Fin d))) (O : Set (EuclideanSpace ℝ (Fin d))) (hO : IsOpen O)
    (hi : ∀ x, i x ∈ O) (r : C(O, X)) (hr : ∀ x, r ⟨i x, hi x⟩ = x) :
    IsEuclideanNeighborhoodRetract X := by
  let e : EuclideanSpace ℝ (Fin d) ≃ₜ (Fin d → ℝ) :=
    (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin d => ℝ).toHomeomorph
  let f : O ≃ₜ (e '' O) := e.image O
  let i' : C(X, O) := ⟨fun x => ⟨i x, hi x⟩, i.continuous.subtype_mk hi⟩
  refine ⟨d, e '' O, e.isOpenMap O hO, (f : C(O, e '' O)).comp i',
    r.comp (f.symm : C(e '' O, O)), fun x => ?_⟩
  change r (f.symm (f ⟨i x, hi x⟩)) = x
  rw [f.symm_apply_apply]
  exact hr x

section Model

variable (m : ℕ)

abbrev CutSpace := EuclideanSpace ℝ (Fin (m + 2))

variable {m}

def radialScale (s : ℝ) (y : CutSpace m) : CutSpace m := (s / ‖y‖) • y

theorem norm_radialScale {s : ℝ} (hs : 0 ≤ s) {y : CutSpace m} (hy : y ≠ 0) :
    ‖radialScale s y‖ = s := by
  have n : 0 < ‖y‖ := norm_pos_iff.mpr hy
  rw [radialScale, norm_smul, Real.norm_of_nonneg (div_nonneg hs n.le), div_mul_cancel₀ _ n.ne']

theorem radialScale_norm {y : CutSpace m} (hy : y ≠ 0) : radialScale ‖y‖ y = y := by
  rw [radialScale, div_self (norm_pos_iff.mpr hy).ne', one_smul]

theorem continuous_radialScale {Z : Type*} [TopologicalSpace Z] {s : Z → ℝ} {y : Z → CutSpace m}
    (hs : Continuous s) (hy : Continuous y) (h0 : ∀ z, y z ≠ 0) :
    Continuous fun z => radialScale (s z) (y z) :=
  (hs.div hy.norm fun z => (norm_pos_iff.mpr (h0 z)).ne').smul hy

end Model

section Whitehead

open Novikov.Fibering.Whitehead

theorem exists_homotopyEquiv_of_inclusion {L K : Type} [TopologicalSpace L] [TopologicalSpace K]
    [CompactSpace L] [CompactSpace K] [SimplyConnectedSpace L] [SimplyConnectedSpace K]
    (hL : IsEuclideanNeighborhoodRetract L) (hK : IsEuclideanNeighborhoodRetract K) (i : C(L, K))
    (h : HomologyBijective i) : ∃ e : ContinuousMap.HomotopyEquiv L K, ⇑e.toFun = i := by
  have sub : ∀ (Z : Type) [TopologicalSpace Z] [SimplyConnectedSpace Z] (z : Z),
      Subsingleton (FundamentalGroup Z z) := fun Z _ _ z =>
    ⟨fun a b => congrArg FundamentalGroup.fromPath
      (Subsingleton.elim (FundamentalGroup.toPath a) (FundamentalGroup.toPath b))⟩
  have hπ : ∀ x, Bijective (FundamentalGroup.map i x) := by
    intro x
    have := sub L x
    have := sub K (i x)
    exact ⟨fun a b _ => Subsingleton.elim a b, fun b => ⟨1, Subsingleton.elim _ _⟩⟩
  let q : PullbackCover i (ContinuousMap.id K) ≃ₜ L :=
    { toFun := fun z => z.1.1
      invFun := fun x => ⟨(x, i x), rfl⟩
      left_inv := fun z => Subtype.ext (Prod.ext rfl z.2)
      right_inv := fun _ => rfl
      continuous_toFun := continuous_fst.comp continuous_subtype_val
      continuous_invFun := (continuous_id.prodMk i.continuous).subtype_mk _ }
  have e : pullbackSnd i (ContinuousMap.id K) =
      i.comp (q : C(PullbackCover i (ContinuousMap.id K), L)) :=
    ContinuousMap.ext fun z => z.2.symm
  have hom : IsHomologyIso (pullbackSnd i (ContinuousMap.id K)) := by
    refine isHomologyIso_of_homologyBijective _ ?_
    rw [e]
    exact h.comp (HomologyBijective.of_homeomorph q)
  let := trivialDeck K
  have : ContinuousConstSMul PUnit.{1} K := ⟨fun _ => continuous_id⟩
  exact exists_homotopyEquiv_of_fundamentalGroup i (ContinuousMap.id K)
    (trivialDeck_covering K).isCoveringMap hL hK hπ hom

end Whitehead

namespace Cut

variable {m : ℕ} {W : Type u} [TopologicalSpace W] [ChartedSpace (Fin (m + 2) → ℝ) W]
  (c : Cut m W)

def slide (g : ℝ → ℝ) : W → W := Function.extend c.map (fun q => c.map (q.1, g q.2)) id

theorem slide_map (g : ℝ → ℝ) (s : c.S) (t : ℝ) : c.slide g (c.map (s, t)) = c.map (s, g t) :=
  c.smooth.isOpenEmbedding.injective.extend_apply _ _ (s, t)

theorem slide_off (g : ℝ → ℝ) {x : W} (hx : x ∉ range c.map) : c.slide g x = x :=
  extend_apply' _ _ _ hx

theorem slide_eq_self {g : ℝ → ℝ} {x : W} (hg : ∀ s t, c.map (s, t) = x → g t = t) :
    c.slide g x = x := by
  by_cases hx : x ∈ range c.map
  · obtain ⟨⟨s, t⟩, rfl⟩ := hx
    rw [slide_map, hg s t rfl]
  · exact c.slide_off g hx

theorem continuous_slide {Y : Type*} [TopologicalSpace Y] {f : Y → W} (hf : Continuous f)
    {g : Y → ℝ → ℝ} (hg : Continuous fun q : Y × ℝ => g q.1 q.2) {V : Set W} (hV : IsOpen V)
    (hfix : ∀ y, f y ∈ V → c.slide (g y) (f y) = f y) (hmem : ∀ y, f y ∈ V ∪ range c.map) :
    Continuous fun y => c.slide (g y) (f y) := by
  have e : IsOpenEmbedding (Prod.map id c.map : Y × (c.S × ℝ) → Y × W) :=
    IsOpenEmbedding.id.prodMap c.smooth.isOpenEmbedding
  refine continuous_iff_continuousAt.mpr fun y => ?_
  rcases hmem y with hy | ⟨⟨s, t⟩, hy⟩
  · exact hf.continuousAt.congr (by
      filter_upwards [(hV.preimage hf).mem_nhds hy] with z hz using (hfix z hz).symm)
  · have h1 : ContinuousAt (fun q : Y × W => c.slide (g q.1) q.2)
        (Prod.map id c.map (y, (s, t))) := by
      refine e.continuousAt_iff.mp ?_
      have : (fun q : Y × W => c.slide (g q.1) q.2) ∘ Prod.map id c.map =
          fun q => c.map (q.2.1, g q.1 q.2.2) := funext fun q => c.slide_map _ _ _
      rw [this]
      exact (c.smooth.isOpenEmbedding.continuous.comp ((continuous_fst.comp continuous_snd).prodMk
        (hg.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))))).continuousAt
    have h2 : Prod.map id c.map (y, (s, t)) = (y, f y) := Prod.ext rfl hy
    rw [h2] at h1
    exact h1.comp (f := fun z => (z, f z)) (continuous_id.prodMk hf).continuousAt

theorem exists_slideDeformation {V Z : Set W} (hV : IsOpen V) (hZ : Z ⊆ V ∪ range c.map)
    {g : I → ℝ → ℝ} (hg : Continuous fun q : I × ℝ => g q.1 q.2) (g0 : ∀ t, g 0 t = t)
    (hVid : ∀ u, ∀ x ∈ V, c.slide (g u) x = x) (hZid : ∀ u, ∀ x ∈ Z, c.slide (g u) x = x)
    (h1 : ∀ x ∈ V ∪ range c.map, c.slide (g 1) x ∈ Z) :
    ∃ r : C((V ∪ range c.map : Set W), Z),
      r.comp ⟨inclusion hZ, continuous_inclusion hZ⟩ = ContinuousMap.id Z ∧
        (ContinuousMap.comp ⟨inclusion hZ, continuous_inclusion hZ⟩ r).Homotopic
          (ContinuousMap.id _) := by
  have keep : ∀ (k : ℝ → ℝ), ∀ x ∈ V ∪ range c.map, c.slide k x ∈ V ∪ range c.map := by
    intro k x hx
    by_cases hr : x ∈ range c.map
    · obtain ⟨⟨s, t⟩, rfl⟩ := hr
      rw [slide_map]
      exact Or.inr (mem_range_self _)
    · rw [slide_off _ _ hr]
      exact hx
  have S : Continuous fun q : I × (V ∪ range c.map : Set W) => c.slide (g q.1) q.2.1 :=
    c.continuous_slide (continuous_subtype_val.comp continuous_snd)
      (hg.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)) hV
      (fun q hq => hVid q.1 _ hq) fun q => q.2.2
  let r : C((V ∪ range c.map : Set W), Z) :=
    ⟨fun x => ⟨c.slide (g 1) x.1, h1 _ x.2⟩,
      (S.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩
  refine ⟨r, ContinuousMap.ext fun x => Subtype.ext (hZid 1 _ x.2), ⟨?_⟩⟩
  refine ⟨⟨fun q => ⟨c.slide (g (σ q.1)) q.2.1, keep _ _ q.2.2⟩,
    (S.comp ((unitInterval.continuous_symm.comp continuous_fst).prodMk
      continuous_snd)).subtype_mk _⟩, fun x => Subtype.ext ?_, fun x => Subtype.ext ?_⟩
  · change c.slide (g (σ 0)) x.1 = c.slide (g 1) x.1
    rw [unitInterval.symm_zero]
  · change c.slide (g (σ 1)) x.1 = x.1
    rw [unitInterval.symm_one]
    exact c.slide_eq_self fun _ t _ => g0 t

theorem simplyConnectedSpace_interior [T2Space W] [SimplyConnectedSpace c.side] :
    SimplyConnectedSpace (interior c.side) := by
  set V : Set W := interior c.side \ c.map '' (univ ×ˢ Icc 0 1)
  have hV : IsOpen V := isOpen_interior.sdiff
    ((isCompact_univ.prod isCompact_Icc).image c.smooth.isOpenEmbedding.continuous).isClosed
  set g : I → ℝ → ℝ := fun v t => (1 - (v : ℝ)) * t + v * max t 1 with hgdef
  have le : ∀ v t, t ≤ g v t := by
    intro v t
    have h0 := v.2.1
    simp only [hgdef]
    nlinarith [le_max_left t 1]
  have g1 : ∀ t, 0 < g 1 t := fun t => by
    simp only [hgdef, Set.Icc.coe_one, sub_self, zero_mul, one_mul, zero_add]
    exact one_pos.trans_le (le_max_right _ _)
  have g0 : ∀ t, g 0 t = t := fun t => by
    simp only [hgdef, Set.Icc.coe_zero, sub_zero, one_mul, zero_mul, add_zero]
  have fix : ∀ v, ∀ x ∈ V, c.slide (g v) x = x := by
    intro v x hx
    refine c.slide_eq_self fun s t e => ?_
    have t0 : 0 < t := (c.mem_interior_side s t).1 (e ▸ hx.1)
    have t1 : 1 ≤ t := by
      by_contra h
      exact hx.2 ⟨(s, t), ⟨mem_univ _, t0.le, le_of_not_ge h⟩, e⟩
    simp only [hgdef, max_eq_left t1]
    ring
  have cover : ∀ x ∈ c.side, x ∈ V ∪ range c.map := by
    intro x hx
    by_cases hr : x ∈ range c.map
    · exact Or.inr hr
    · refine Or.inl ⟨?_, fun ⟨q, _, e⟩ => hr ⟨q, e⟩⟩
      by_contra hi
      obtain ⟨s, e⟩ := c.mem_level hx hi
      exact hr ⟨(s, 0), e⟩
  have side : ∀ v, ∀ x ∈ c.side, c.slide (g v) x ∈ c.side := by
    intro v x hx
    by_cases hr : x ∈ range c.map
    · obtain ⟨⟨s, t⟩, rfl⟩ := hr
      rw [slide_map]
      exact (c.mem_side s _).2 (((c.mem_side s t).1 hx).trans (le v t))
    · rwa [slide_off _ _ hr]
  have inner : ∀ v, ∀ x ∈ interior c.side, c.slide (g v) x ∈ interior c.side := by
    intro v x hx
    by_cases hr : x ∈ range c.map
    · obtain ⟨⟨s, t⟩, rfl⟩ := hr
      rw [slide_map]
      exact (c.mem_interior_side s _).2 (((c.mem_interior_side s t).1 hx).trans_le (le v t))
    · rwa [slide_off _ _ hr]
  have into : ∀ x ∈ c.side, c.slide (g 1) x ∈ interior c.side := by
    intro x hx
    by_cases hr : x ∈ range c.map
    · obtain ⟨⟨s, t⟩, rfl⟩ := hr
      rw [slide_map]
      exact (c.mem_interior_side s _).2 (g1 t)
    · rw [slide_off _ _ hr]
      exact ((cover x hx).resolve_right hr).1
  have S : Continuous fun q : I × c.side => c.slide (g q.1) q.2.1 := by
    refine c.continuous_slide (continuous_subtype_val.comp continuous_snd) ?_ hV
      (fun q hq => fix q.1 _ hq) fun q => cover _ q.2.2
    have v : Continuous fun q : (I × c.side) × ℝ => (q.1.1 : ℝ) :=
      continuous_subtype_val.comp (continuous_fst.comp continuous_fst)
    exact ((continuous_const.sub v).mul continuous_snd).add
      (v.mul (continuous_snd.max continuous_const))
  let r : C(c.side, interior c.side) :=
    ⟨fun x => ⟨c.slide (g 1) x.1, into _ x.2⟩,
      (S.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩
  let i : C(interior c.side, c.side) :=
    ⟨inclusion interior_subset, continuous_inclusion interior_subset⟩
  have left : (r.comp i).Homotopic (ContinuousMap.id _) := by
    refine ⟨⟨⟨fun q => ⟨c.slide (g (σ q.1)) q.2.1, inner _ _ q.2.2⟩,
      (S.comp ((unitInterval.continuous_symm.comp continuous_fst).prodMk
        (i.continuous.comp continuous_snd))).subtype_mk _⟩,
      fun x => Subtype.ext ?_, fun x => Subtype.ext ?_⟩⟩
    · change c.slide (g (σ 0)) x.1 = c.slide (g 1) x.1
      rw [unitInterval.symm_zero]
    · change c.slide (g (σ 1)) x.1 = x.1
      rw [unitInterval.symm_one]
      exact c.slide_eq_self fun _ t _ => g0 t
  have right : (i.comp r).Homotopic (ContinuousMap.id _) := by
    refine ⟨⟨⟨fun q => ⟨c.slide (g (σ q.1)) q.2.1, side _ _ q.2.2⟩,
      (S.comp ((unitInterval.continuous_symm.comp continuous_fst).prodMk
        continuous_snd)).subtype_mk _⟩, fun x => Subtype.ext ?_, fun x => Subtype.ext ?_⟩⟩
    · change c.slide (g (σ 0)) x.1 = c.slide (g 1) x.1
      rw [unitInterval.symm_zero]
    · change c.slide (g (σ 1)) x.1 = x.1
      rw [unitInterval.symm_one]
      exact c.slide_eq_self fun _ t _ => g0 t
  exact (⟨i, r, left, right⟩ :
    ContinuousMap.HomotopyEquiv (interior c.side) c.side).simplyConnectedSpace

end Cut

theorem homologyBijective_reparam {S : Type u} [TopologicalSpace S] {E : Type} [TopologicalSpace E]
    {k : S × ℝ → E} (hk : IsOpenEmbedding k) {J J' : Set ℝ} (hJ : J ⊆ J') (f : C(ℝ, ℝ))
    (hf : MapsTo f J' J) (hf' : ∀ v : I, ∀ t ∈ J', (1 - (v : ℝ)) * t + v * f t ∈ J')
    (hfJ : ∀ v : I, ∀ t ∈ J, (1 - (v : ℝ)) * t + v * f t ∈ J) :
    HomologyBijective (⟨inclusion (image_mono (prod_mono Subset.rfl hJ)),
      continuous_inclusion _⟩ : C(k '' (univ ×ˢ J), k '' (univ ×ˢ J'))) := by
  have sub (T : Set ℝ) (y : k '' (univ ×ˢ T)) : y.1 ∈ range k := image_subset_range _ _ y.2
  let kh : S × ℝ ≃ₜ range k := hk.isEmbedding.toHomeomorph
  let q (T : Set ℝ) : C(k '' (univ ×ˢ T), S × ℝ) :=
    ⟨fun y => kh.symm ⟨y.1, sub T y⟩,
      kh.symm.continuous.comp (continuous_subtype_val.subtype_mk _)⟩
  have kq (T : Set ℝ) (y) : k (q T y) = y.1 := congrArg Subtype.val (kh.apply_symm_apply _)
  have qm (T : Set ℝ) (y) : (q T y).2 ∈ T := by
    obtain ⟨p, hp, e⟩ := y.2
    have : q T y = p := hk.injective ((kq T y).trans e.symm)
    rw [this]
    exact hp.2
  have mk {T : Set ℝ} (s : S) {t : ℝ} (ht : t ∈ T) : k (s, t) ∈ k '' (univ ×ˢ T) :=
    mem_image_of_mem _ ⟨mem_univ _, ht⟩
  let r : C(k '' (univ ×ˢ J'), k '' (univ ×ˢ J)) :=
    ⟨fun y => ⟨k ((q J' y).1, f (q J' y).2), mk _ (hf (qm _ y))⟩,
      (hk.continuous.comp ((continuous_fst.comp (q J').continuous).prodMk
        (f.continuous.comp (continuous_snd.comp (q J').continuous)))).subtype_mk _⟩
  have H (T : Set ℝ) (hT : ∀ v : I, ∀ t ∈ T, (1 - (v : ℝ)) * t + v * f t ∈ T) :
      ∃ F : C(I × (k '' (univ ×ˢ T)), k '' (univ ×ˢ T)), (∀ y, F (0, y) = y) ∧
        ∀ y, (F (1, y)).1 = k ((q T y).1, f (q T y).2) := by
    have v : Continuous fun p : I × (k '' (univ ×ˢ T)) => (p.1 : ℝ) :=
      continuous_subtype_val.comp continuous_fst
    have t : Continuous fun p : I × (k '' (univ ×ˢ T)) => (q T p.2).2 :=
      continuous_snd.comp ((q T).continuous.comp continuous_snd)
    have s : Continuous fun p : I × (k '' (univ ×ˢ T)) => (q T p.2).1 :=
      continuous_fst.comp ((q T).continuous.comp continuous_snd)
    refine ⟨⟨fun p => ⟨k ((q T p.2).1, (1 - (p.1 : ℝ)) * (q T p.2).2 + p.1 * f (q T p.2).2),
      mk _ (hT p.1 _ (qm T p.2))⟩, (hk.continuous.comp (s.prodMk
        (((continuous_const.sub v).mul t).add (v.mul (f.continuous.comp t))))).subtype_mk _⟩,
      fun y => Subtype.ext ?_, fun y => ?_⟩
    · change k ((q T y).1, (1 - ((0 : I) : ℝ)) * (q T y).2 + ((0 : I) : ℝ) * f (q T y).2) = y.1
      rw [Set.Icc.coe_zero, sub_zero, one_mul, zero_mul, add_zero]
      exact kq T y
    · change k ((q T y).1, (1 - ((1 : I) : ℝ)) * (q T y).2 + ((1 : I) : ℝ) * f (q T y).2) = _
      rw [Set.Icc.coe_one, sub_self, zero_mul, one_mul, zero_add]
  obtain ⟨F, F0, F1⟩ := H J hfJ
  obtain ⟨F', F0', F1'⟩ := H J' hf'
  refine HomologyBijective.of_inverse _ r (ContinuousMap.Homotopic.symm ?_)
    (ContinuousMap.Homotopic.symm ?_)
  · exact ⟨⟨F, F0, fun y => Subtype.ext (F1 y)⟩⟩
  · exact ⟨⟨F', F0', fun y => Subtype.ext (F1' y)⟩⟩

theorem homologyBijective_sphere_of_acyclic {m : ℕ} {U : Set (CutSpace m)} (hU : IsOpen U)
    [SimplyConnectedSpace U] {R : ℝ} (R0 : 0 < R) (hfar : ∀ y : CutSpace m, R / 2 ≤ ‖y‖ → y ∈ U)
    (hc : ∀ q, ∀ φ ∈ compactCocycles ℤ (∅ : Set {v : U | ‖(v : CutSpace m)‖ ≤ R}) q,
      φ ∈ compactCoboundaries ℤ (∅ : Set {v : U | ‖(v : CutSpace m)‖ ≤ R}) q) :
    HomologyBijective (Chains.inclusion
      {z : {v : U | ‖(v : CutSpace m)‖ ≤ R} | ‖((z : U) : CutSpace m)‖ = R}) := by
  set Z : Set U := {v : U | ‖(v : CutSpace m)‖ ≤ R}
  set A : Set Z := {z : Z | ‖((z : U) : CutSpace m)‖ = R}
  let eE : CutSpace m ≃ₜ (Fin (m + 2) → ℝ) :=
    (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin (m + 2) => ℝ).toHomeomorph
  let := chartedSpaceOfHomeomorph (d := m + 2) eE
  let UO : TopologicalSpace.Opens (CutSpace m) := ⟨U, hU⟩
  let : ChartedSpace (Fin (m + 2) → ℝ) U :=
    inferInstanceAs (ChartedSpace (Fin (m + 2) → ℝ) UO)
  obtain ⟨ν⟩ := nonempty_orientationFamily (d := m + 2) (Homeomorph.refl U)
  have pos : ∀ y : CutSpace m, 0 < max ‖y‖ R := fun y => R0.trans_le (le_max_right _ _)
  have scaled : ∀ y : CutSpace m, ‖(R / max ‖y‖ R) • y‖ = R / max ‖y‖ R * ‖y‖ := fun y => by
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg R0.le (pos y).le)]
  have fix : ∀ y : CutSpace m, ‖y‖ ≤ R → (R / max ‖y‖ R) • y = y := fun y hy => by
    rw [max_eq_right hy, div_self R0.ne', one_smul]
  have far : ∀ y : CutSpace m, R ≤ ‖y‖ → ‖(R / max ‖y‖ R) • y‖ = R := fun y hy => by
    rw [scaled, max_eq_left hy, div_mul_cancel₀ _ (R0.trans_le hy).ne']
  have small : ∀ y : CutSpace m, ‖(R / max ‖y‖ R) • y‖ ≤ R := fun y => by
    rcases le_total ‖y‖ R with n | n
    · rwa [fix y n]
    · exact (far y n).le
  have inside : ∀ y ∈ U, (R / max ‖y‖ R) • y ∈ U := fun y hy => by
    rcases le_total ‖y‖ R with n | n
    · rwa [fix y n]
    · refine hfar _ ?_
      rw [far y n]
      linarith
  let ρ : C(U, Z) :=
    ⟨fun x => ⟨⟨(R / max ‖(x : CutSpace m)‖ R) • (x : CutSpace m), inside _ x.2⟩, small _⟩,
      (((continuous_const.div (continuous_subtype_val.norm.max continuous_const)
        fun x => (pos _).ne').smul continuous_subtype_val).subtype_mk _).subtype_mk _⟩
  have hZ : IsClosed Z :=
    isClosed_le (continuous_norm.comp continuous_subtype_val) continuous_const
  obtain ⟨μ⟩ : Nonempty (FundamentalFamily A (m + 1)) := by
    refine nonempty_fundamentalFamily_of_retraction ν hZ isOpen_univ (subset_univ _)
      (ρ.comp ⟨Subtype.val, continuous_subtype_val⟩) (fun x hx => ?_) (fun x hx => ?_)
      fun z hz => ?_
    · exact Subtype.ext (fix _ hx)
    · exact far _ (le_of_lt (not_le.mp hx))
    · refine interior_maximal (t := {v : U | ‖(v : CutSpace m)‖ < R})
        (fun v (hv : ‖(v : CutSpace m)‖ < R) => le_of_lt hv)
        (isOpen_lt (continuous_norm.comp continuous_subtype_val) continuous_const) ?_
      exact lt_of_le_of_ne z.2 hz
  have sn : ∀ s : sphere (0 : CutSpace m) 1, ‖R • (s : CutSpace m)‖ = R := fun s => by
    rw [norm_smul, Real.norm_of_nonneg R0.le, mem_sphere_zero_iff_norm.mp s.2, mul_one]
  have su : ∀ s : sphere (0 : CutSpace m) 1, R • (s : CutSpace m) ∈ U := fun s =>
    hfar _ (by rw [sn]; linarith)
  have am : ∀ a : A, R⁻¹ • ((a.1.1 : U) : CutSpace m) ∈ sphere (0 : CutSpace m) 1 := fun a => by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, Real.norm_of_nonneg R0.le, a.2,
      inv_mul_cancel₀ R0.ne']
  let eA : A ≃ₜ sphere (0 : CutSpace m) 1 :=
    { toFun := fun a => ⟨R⁻¹ • ((a.1.1 : U) : CutSpace m), am a⟩
      invFun := fun s => ⟨⟨⟨R • (s : CutSpace m), su s⟩, (sn s).le⟩, sn s⟩
      left_inv := fun a => Subtype.ext (Subtype.ext (Subtype.ext (smul_inv_smul₀ R0.ne' _)))
      right_inv := fun s => Subtype.ext (inv_smul_smul₀ R0.ne' _)
      continuous_toFun := ((continuous_subtype_val.comp (continuous_subtype_val.comp
        continuous_subtype_val)).const_smul R⁻¹).subtype_mk am
      continuous_invFun := (((continuous_subtype_val.const_smul R).subtype_mk su).subtype_mk
        fun s => (sn s).le).subtype_mk sn }
  have : CompactSpace A := eA.symm.compactSpace
  have cnorm : ∀ (a : A) (t : I),
      ‖(1 - (t : ℝ) / 4) • ((a.1.1 : U) : CutSpace m)‖ = (1 - (t : ℝ) / 4) * R := by
    intro a t
    have := t.2.2
    rw [norm_smul, Real.norm_of_nonneg (by linarith), a.2]
  have cmem : ∀ (a : A) (t : I), (1 - (t : ℝ) / 4) • ((a.1.1 : U) : CutSpace m) ∈ U := by
    intro a t
    refine hfar _ ?_
    rw [cnorm]
    nlinarith [t.2.2]
  have cle : ∀ (a : A) (t : I), ‖(1 - (t : ℝ) / 4) • ((a.1.1 : U) : CutSpace m)‖ ≤ R := by
    intro a t
    rw [cnorm]
    nlinarith [t.2.1]
  let col : A × I → Z := fun p =>
    ⟨⟨(1 - (p.2 : ℝ) / 4) • ((p.1.1.1 : U) : CutSpace m), cmem p.1 p.2⟩, cle p.1 p.2⟩
  have hcol : Continuous col := by
    refine (Continuous.subtype_mk ?_ _).subtype_mk _
    exact (continuous_const.sub ((continuous_subtype_val.comp continuous_snd).div_const 4)).smul
      (continuous_subtype_val.comp (continuous_subtype_val.comp
        (continuous_subtype_val.comp continuous_fst)))
  have val : ∀ p : A × I, (((col p : Z) : U) : CutSpace m) =
      (1 - (p.2 : ℝ) / 4) • ((p.1.1.1 : U) : CutSpace m) := fun _ => rfl
  have hinj : Injective col := by
    intro p q e
    have e1 := congrArg (fun z : Z => ((z : U) : CutSpace m)) e
    simp only [val] at e1
    have e2 := congrArg norm e1
    rw [cnorm, cnorm] at e2
    have e3 : (p.2 : ℝ) = q.2 := by
      have := mul_right_cancel₀ R0.ne' e2
      linarith
    have e4 : (1 - (p.2 : ℝ) / 4) ≠ 0 := by
      have := p.2.2.2
      exact (by linarith : (0 : ℝ) < 1 - (p.2 : ℝ) / 4).ne'
    rw [← e3] at e1
    exact Prod.ext (Subtype.ext (Subtype.ext (Subtype.ext (smul_right_injective _ e4 e1))))
      (Subtype.ext e3)
  have hopen : col '' {p | (p.2 : ℝ) < 1} = {z : Z | 3 * R / 4 < ‖((z : U) : CutSpace m)‖} := by
    ext z
    constructor
    · rintro ⟨p, hp : (p.2 : ℝ) < 1, rfl⟩
      change 3 * R / 4 < ‖(1 - (p.2 : ℝ) / 4) • ((p.1.1.1 : U) : CutSpace m)‖
      rw [cnorm]
      nlinarith
    · intro (hz : 3 * R / 4 < ‖((z : U) : CutSpace m)‖)
      set y : CutSpace m := ((z : U) : CutSpace m)
      have ny : 0 < ‖y‖ := lt_trans (by positivity) hz
      have le : ‖y‖ ≤ R := z.2
      have q1 : ‖y‖ / R ≤ 1 := (div_le_one R0).mpr le
      have q2 : 3 / 4 < ‖y‖ / R := by
        rw [lt_div_iff₀ R0]
        linarith
      have n1 : ‖y‖⁻¹ • y ∈ sphere (0 : CutSpace m) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ ny.ne']
      refine ⟨(eA.symm ⟨_, n1⟩, ⟨4 * (1 - ‖y‖ / R), by linarith, by linarith⟩),
        show 4 * (1 - ‖y‖ / R) < 1 by linarith, Subtype.ext (Subtype.ext ?_)⟩
      change (1 - 4 * (1 - ‖y‖ / R) / 4) • (R • (‖y‖⁻¹ • y)) = y
      have e : (1 - 4 * (1 - ‖y‖ / R) / 4) * (R * ‖y‖⁻¹) = 1 := by
        field_simp
        ring
      rw [smul_smul R, smul_smul, e, one_smul]
  have hX : IsCollaredManifold (m + 1) A := by
    refine ⟨⟨col, hcol.isClosedEmbedding hinj, fun a => ?_, ?_⟩, ?_, ?_⟩
    · refine Subtype.ext (Subtype.ext ?_)
      change (1 - ((0 : I) : ℝ) / 4) • ((a.1.1 : U) : CutSpace m) = _
      rw [Set.Icc.coe_zero, zero_div, sub_zero, one_smul]
    · rw [hopen]
      exact isOpen_lt continuous_const
        (continuous_norm.comp (continuous_subtype_val.comp continuous_subtype_val))
    · let O : TopologicalSpace.Opens (CutSpace m) := ⟨U ∩ ball 0 R, hU.inter isOpen_ball⟩
      let eI : (Aᶜ : Set Z) ≃ₜ O :=
        { toFun := fun z => ⟨((z.1 : U) : CutSpace m), z.1.1.2,
            mem_ball_zero_iff.mpr (lt_of_le_of_ne z.1.2 z.2)⟩
          invFun := fun y => ⟨⟨⟨y.1, y.2.1⟩, (mem_ball_zero_iff.mp y.2.2).le⟩,
            (mem_ball_zero_iff.mp y.2.2).ne⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          continuous_toFun := (continuous_subtype_val.comp (continuous_subtype_val.comp
            continuous_subtype_val)).subtype_mk _
          continuous_invFun := ((continuous_subtype_val.subtype_mk _).subtype_mk _).subtype_mk _ }
      exact ⟨chartedSpaceOfHomeomorph (d := m + 2) eI⟩
    · let eS : EuclideanSpace ℝ (Fin (m + 1)) ≃ₜ (Fin (m + 1) → ℝ) :=
        (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin (m + 1) => ℝ).toHomeomorph
      let := chartedSpaceOfHomeomorph (d := m + 1) eS
      have : Fact (Module.finrank ℝ (CutSpace m) = (m + 1) + 1) := ⟨finrank_euclideanSpace_fin⟩
      let : ChartedSpace (Fin (m + 1) → ℝ) (sphere (0 : CutSpace m) 1) :=
        ChartedSpace.comp (Fin (m + 1) → ℝ) (EuclideanSpace ℝ (Fin (m + 1))) _
      exact ⟨chartedSpaceOfHomeomorph (d := m + 1) eA⟩
  refine homologyBijective_inclusion_of_relative A fun p => ?_
  by_cases hp : p ≤ m + 2
  · obtain ⟨D, -⟩ := exists_absoluteDuality ℤ hX μ p (m + 2 - p) (by omega)
    have : Subsingleton (CompactCohomology ℤ (∅ : Set Z) (m + 2 - p)) := by
      refine subsingleton_of_forall_eq 0 fun x => ?_
      obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      exact (Submodule.Quotient.mk_eq_zero _).2 (hc _ φ.1 φ.2)
    exact D.symm.injective.subsingleton
  obtain ⟨k, rfl⟩ : ∃ k, p = k + 1 := ⟨p - 1, by omega⟩
  have hA : Subsingleton (Homology ℤ A k) := by
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have := Novikov.HomotopySphere.subsingleton_homology_sphere m j (by omega)
    exact (HomologyBijective.of_homeomorph eA (j + 1)).injective.subsingleton
  have hZ0 : Subsingleton (Homology ℤ Z (k + 1)) := by
    have hU0 : Subsingleton (Homology ℤ U (k + 1)) := by
      let := trivialDeck U
      have : ContinuousConstSMul PUnit.{1} U := ⟨fun _ => continuous_id⟩
      have hd : Dual ℤ (trivialDeck_covering U) ν univ := dual_univ
      refine ((singularComplex ℤ U).subsingleton_homology_iff (k + 1)).2 fun z hz => ?_
      obtain ⟨w, -, e⟩ := hd.vanHo (k + 1) (by omega) z (mem_supportedIn_univ _) hz
      exact ⟨w, e.symm⟩
    let i : C(Z, U) := ⟨Subtype.val, continuous_subtype_val⟩
    have hi : ρ.comp i = ContinuousMap.id Z :=
      ContinuousMap.ext fun z => Subtype.ext (Subtype.ext (fix _ z.2))
    refine subsingleton_of_forall_eq 0 fun a => ?_
    have h1 : Homology.map ℤ (ρ.comp i) (k + 1) a = a := by
      rw [hi, Homology.map_id, LinearMap.id_apply]
    rw [← h1, Homology.map_comp, LinearMap.comp_apply,
      Subsingleton.elim (Homology.map ℤ i (k + 1) a) 0, map_zero]
  have E := (Chains.supportedComplex ℤ A).shortExact
  have hS : Subsingleton ((Chains.supportedComplex ℤ A).complex.Homology k) :=
    (Relative.subspaceEquiv ℤ A k).symm.injective.subsingleton
  refine subsingleton_of_forall_eq 0 fun x => ?_
  obtain ⟨y, rfl⟩ := (E.exact_right k x).mp (Subsingleton.elim _ _)
  rw [Subsingleton.elim y 0, map_zero]

variable {m : ℕ} {W : Type u} [TopologicalSpace W] [ChartedSpace (Fin (m + 2) → ℝ) W]
  (h : W ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1 × ℝ)

def radialExp : C(W, CutSpace m) :=
  ⟨fun x => Real.exp (h x).2 • ((h x).1 : CutSpace m),
    (Real.continuous_exp.comp (continuous_snd.comp h.continuous)).smul
      (continuous_subtype_val.comp (continuous_fst.comp h.continuous))⟩

omit [ChartedSpace (Fin (m + 2) → ℝ) W] in
theorem norm_radialExp (x : W) : ‖radialExp h x‖ = Real.exp (h x).2 := by
  change ‖Real.exp (h x).2 • ((h x).1 : CutSpace m)‖ = _
  rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mem_sphere_zero_iff_norm.mp (h x).1.2,
    mul_one]

omit [ChartedSpace (Fin (m + 2) → ℝ) W] in
theorem isOpenEmbedding_radialExp : IsOpenEmbedding (radialExp h) ∧
    range (radialExp h) = {0}ᶜ := by
  let g : W ≃ₜ ({0}ᶜ : Set (CutSpace m)) :=
    (h.trans ((Homeomorph.refl _).prodCongr Real.expOrderIso.toHomeomorph)).trans
      (homeomorphUnitSphereProd (CutSpace m)).symm
  have e : ⇑(radialExp h) = Subtype.val ∘ g := by
    funext x
    exact (homeomorphUnitSphereProd_symm_apply_coe (CutSpace m)
      (((Homeomorph.refl _).prodCongr Real.expOrderIso.toHomeomorph) (h x))).symm
  refine ⟨?_, ?_⟩
  · rw [e]
    exact isClosed_singleton.isOpen_compl.isOpenEmbedding_subtypeVal.comp g.isOpenEmbedding
  · rw [e, range_comp, g.surjective.range_eq, image_univ, Subtype.range_coe]

theorem Cut.isHomotopyCut_of_acyclic (c : Cut m W) {r : ℝ}
    (hc : c.IsEnd (fun x => (h x).2) r) (hs : c.IsSimplyConnected)
    (hH : ∀ i, Subsingleton ((Relative.complex ℤ c.sideLevel).Homology i)) :
    c.IsHomotopyCut := by
  obtain ⟨sS, sside, scoside⟩ := hs
  obtain ⟨side_r, b, side_b⟩ := hc
  let E := CutSpace m
  let Φ := radialExp h
  obtain ⟨Φo, Φr⟩ := isOpenEmbedding_radialExp h
  have Φi : Injective Φ := Φo.injective
  have Φne : ∀ x, Φ x ≠ 0 := fun x => by
    have : Φ x ∈ range Φ := mem_range_self x
    rwa [Φr] at this
  have Φsur : ∀ y : E, y ≠ 0 → ∃ x, Φ x = y := fun y hy => by
    change y ∈ range Φ
    rw [Φr]
    exact hy
  have Φn : ∀ x, ‖Φ x‖ = Real.exp (h x).2 := norm_radialExp h
  let k : c.S × ℝ → E := fun q => Φ (c.map q)
  have ko : IsOpenEmbedding k := Φo.comp c.smooth.isOpenEmbedding
  let F : Set E := Φ '' c.side
  let G : Set E := Φ '' c.coside
  let L : Set E := range fun s => k (s, 0)
  have Lim : L = Φ '' c.level := by
    change range (fun s => Φ (c.map (s, 0))) = Φ '' range fun s => c.map (s, 0)
    rw [← range_comp]
    rfl
  have FG : F ∩ G = L := by
    rw [Lim, ← image_inter Φi]
    refine congrArg (Φ '' ·) (Subset.antisymm (fun x hx => c.mem_level hx.1 hx.2) ?_)
    exact subset_inter c.level_subset_side c.level_subset_coside
  have LF : L ⊆ F := FG ▸ inter_subset_left
  have LG : L ⊆ G := FG ▸ inter_subset_right
  have FuG : ∀ y : E, y ≠ 0 → y ∈ F ∨ y ∈ G := by
    intro y hy
    obtain ⟨x, rfl⟩ := Φsur y hy
    have : x ∈ c.side ∪ c.coside := c.side_union_coside ▸ mem_univ x
    exact this.imp (mem_image_of_mem _) (mem_image_of_mem _)
  have Fne : ∀ y ∈ F, y ≠ (0 : E) := by
    rintro _ ⟨x, -, rfl⟩
    exact Φne x
  have Gne : ∀ y ∈ G, y ≠ (0 : E) := by
    rintro _ ⟨x, -, rfl⟩
    exact Φne x
  have kF : ∀ (s : c.S) (t : ℝ), k (s, t) ∈ F ↔ 0 ≤ t := fun s t =>
    (Φi.mem_set_image).trans (c.mem_side s t)
  have levc : Continuous fun s => (h (c.map (s, 0))).2 :=
    continuous_snd.comp (h.continuous.comp c.continuous_level)
  obtain ⟨M1, hM1⟩ := (isCompact_range levc).bddAbove
  obtain ⟨M0, hM0⟩ := (isCompact_range levc).bddBelow
  let R : ℝ := 2 * Real.exp (max b M1 + 1)
  let ρ : ℝ := Real.exp (min r M0 - 1)
  have ρ0 : 0 < ρ := Real.exp_pos _
  have R0 : 0 < R := mul_pos two_pos (Real.exp_pos _)
  have R2 : R / 2 = Real.exp (max b M1 + 1) := by
    simp only [R]
    ring
  have farF : ∀ y : E, y ≠ 0 → R / 2 ≤ ‖y‖ → y ∈ F := by
    intro y hy n
    obtain ⟨x, rfl⟩ := Φsur y hy
    rw [R2, Φn, Real.exp_le_exp] at n
    refine mem_image_of_mem _ (side_b ?_)
    change b ≤ (h x).2
    linarith [le_max_left b M1]
  have Lsmall : ∀ y ∈ L, ‖y‖ < R / 2 := by
    rintro _ ⟨s, rfl⟩
    change ‖Φ (c.map (s, 0))‖ < R / 2
    rw [R2, Φn, Real.exp_lt_exp]
    have : (h (c.map (s, 0))).2 ≤ M1 := hM1 (mem_range_self s)
    linarith [le_max_right b M1]
  have Fbig : ∀ y ∈ F, ρ < ‖y‖ := by
    rintro _ ⟨x, hx, rfl⟩
    rw [Φn]
    refine Real.exp_lt_exp.mpr ?_
    have : r ≤ (h x).2 := side_r hx
    linarith [min_le_left r M0]
  have Lbig : ∀ y ∈ L, ρ < ‖y‖ := fun y hy => Fbig y (LF hy)
  have nearG : ∀ y : E, y ≠ 0 → ‖y‖ ≤ ρ → y ∈ G := by
    intro y hy n
    refine (FuG y hy).resolve_left fun hF => ?_
    exact (Fbig y hF).not_ge n
  have Gsmall : ∀ y ∈ G, ‖y‖ < R / 2 := by
    rintro _ ⟨x, hx, rfl⟩
    rw [R2, Φn, Real.exp_lt_exp]
    by_contra hn
    have far : x ∈ {x | b < (h x).2} := by
      change b < (h x).2
      linarith [le_max_left b M1, not_lt.mp hn]
    exact hx (interior_maximal (t := {x | b < (h x).2})
      (fun z (hz : b < (h z).2) => side_b (le_of_lt hz))
      (isOpen_lt continuous_const (continuous_snd.comp h.continuous)) far)
  have Fclosed : IsClosed F := by
    refine isClosed_of_closure_subset fun y hy => ?_
    have big : ρ ≤ ‖y‖ := closure_minimal (s := F) (t := {y : E | ρ ≤ ‖y‖})
      (fun z hz => (Fbig z hz).le) (isClosed_le continuous_const continuous_norm) hy
    obtain ⟨x, rfl⟩ := Φsur y (norm_pos_iff.mp (ρ0.trans_le big))
    have : x ∈ closure c.side := by
      rw [Φo.isEmbedding.closure_eq_preimage_closure_image]
      exact hy
    rw [c.isClosed.closure_eq] at this
    exact mem_image_of_mem _ this
  let K1 : Set E := F ∩ closedBall 0 R
  let K2 : Set E := G ∩ {y | ρ ≤ ‖y‖}
  have K2closed : IsClosed K2 := by
    refine isClosed_of_closure_subset fun y hy => ?_
    have big : ρ ≤ ‖y‖ := closure_minimal (s := K2) (t := {y : E | ρ ≤ ‖y‖})
      (fun z hz => hz.2) (isClosed_le continuous_const continuous_norm) hy
    obtain ⟨x, rfl⟩ := Φsur y (norm_pos_iff.mp (ρ0.trans_le big))
    have : x ∈ closure c.coside := by
      rw [Φo.isEmbedding.closure_eq_preimage_closure_image]
      exact closure_mono inter_subset_left hy
    rw [c.isClosed_coside.closure_eq] at this
    exact ⟨mem_image_of_mem _ this, big⟩
  have : CompactSpace K1 := isCompact_iff_compactSpace.mp
    ((isCompact_closedBall (0 : E) R).inter_left Fclosed)
  have : CompactSpace K2 := isCompact_iff_compactSpace.mp
    ((isCompact_closedBall (0 : E) R).of_isClosed_subset K2closed fun y hy =>
      mem_closedBall_zero_iff.mpr ((Gsmall y hy.1).le.trans (by linarith)))
  have Frad : ∀ y ∈ F, ∀ s : ℝ, min ‖y‖ R ≤ s → s ≤ ‖y‖ → radialScale s y ∈ F := by
    intro y hy s s1 s2
    rcases le_or_gt ‖y‖ R with n | n
    · rw [min_eq_left n] at s1
      rw [le_antisymm s2 s1, radialScale_norm (Fne y hy)]
      exact hy
    · rw [min_eq_right n.le] at s1
      have nv := norm_radialScale (m := m) (R0.le.trans s1) (Fne y hy)
      refine farF _ (norm_pos_iff.mp (by rw [nv]; exact R0.trans_le s1)) ?_
      rw [nv]
      linarith
  have Grad : ∀ y ∈ G, ∀ s : ℝ, ‖y‖ ≤ s → s ≤ max ‖y‖ ρ → radialScale s y ∈ G := by
    intro y hy s s1 s2
    rcases le_or_gt ρ ‖y‖ with n | n
    · rw [max_eq_left n] at s2
      rw [le_antisymm s2 s1, radialScale_norm (Gne y hy)]
      exact hy
    · rw [max_eq_right n.le] at s2
      have s0 : 0 < s := (norm_pos_iff.mpr (Gne y hy)).trans_le s1
      have nv := norm_radialScale (m := m) s0.le (Gne y hy)
      refine nearG _ (norm_pos_iff.mp (by rw [nv]; exact s0)) ?_
      rw [nv]
      exact s2
  have mix : ∀ (v : I) (a b : ℝ), a ≤ b →
      a ≤ (1 - (v : ℝ)) * a + v * b ∧ (1 - (v : ℝ)) * a + v * b ≤ b := by
    intro v a b ab
    have v0 := v.2.1
    have v1 := v.2.2
    constructor
    · nlinarith
    · nlinarith
  let retr1 : C(F, K1) :=
    ⟨fun y => ⟨radialScale (min ‖y.1‖ R) y.1,
      Frad y.1 y.2 _ le_rfl (min_le_left _ _), mem_closedBall_zero_iff.mpr (by
        rw [norm_radialScale (le_min (norm_nonneg _) R0.le) (Fne _ y.2)]
        exact min_le_right _ _)⟩,
      (continuous_radialScale ((continuous_norm.comp continuous_subtype_val).min continuous_const)
        continuous_subtype_val fun y => Fne y.1 y.2).subtype_mk _⟩
  let incl1 : C(K1, F) := ⟨inclusion inter_subset_left, continuous_inclusion inter_subset_left⟩
  have ri1 : retr1.comp incl1 = ContinuousMap.id _ := by
    refine ContinuousMap.ext fun y => Subtype.ext ?_
    change radialScale (min ‖y.1‖ R) y.1 = y.1
    rw [min_eq_left (mem_closedBall_zero_iff.mp y.2.2), radialScale_norm (Fne _ y.2.1)]
  have ir1 : (incl1.comp retr1).Homotopic (ContinuousMap.id F) := by
    have mem : ∀ q : I × F, radialScale ((1 - (q.1 : ℝ)) * min ‖q.2.1‖ R + q.1 * ‖q.2.1‖) q.2.1
        ∈ F := fun q =>
      Frad q.2.1 q.2.2 _ (mix q.1 _ _ (min_le_left _ _)).1 (mix q.1 _ _ (min_le_left _ _)).2
    have t : Continuous fun q : I × F => (q.1 : ℝ) := continuous_subtype_val.comp continuous_fst
    have y : Continuous fun q : I × F => q.2.1 := continuous_subtype_val.comp continuous_snd
    refine ⟨⟨⟨fun q => ⟨_, mem q⟩, (continuous_radialScale
      (((continuous_const.sub t).mul (y.norm.min continuous_const)).add (t.mul y.norm)) y
      fun q => Fne q.2.1 q.2.2).subtype_mk _⟩, fun z => Subtype.ext ?_,
      fun z => Subtype.ext ?_⟩⟩
    · change radialScale ((1 - ((0 : I) : ℝ)) * min ‖z.1‖ R + ((0 : I) : ℝ) * ‖z.1‖) z.1 =
        radialScale (min ‖z.1‖ R) z.1
      rw [Set.Icc.coe_zero, sub_zero, one_mul, zero_mul, add_zero]
    · change radialScale ((1 - ((1 : I) : ℝ)) * min ‖z.1‖ R + ((1 : I) : ℝ) * ‖z.1‖) z.1 = z.1
      rw [Set.Icc.coe_one, sub_self, zero_mul, one_mul, zero_add, radialScale_norm (Fne _ z.2)]
  let eqK1 : ContinuousMap.HomotopyEquiv K1 F := ⟨incl1, retr1, by rw [ri1], ir1⟩
  let retr2 : C(G, K2) :=
    ⟨fun y => ⟨radialScale (max ‖y.1‖ ρ) y.1,
      Grad y.1 y.2 _ (le_max_left _ _) le_rfl, by
        change ρ ≤ ‖radialScale (max ‖y.1‖ ρ) y.1‖
        rw [norm_radialScale (le_max_of_le_left (norm_nonneg _)) (Gne _ y.2)]
        exact le_max_right _ _⟩,
      (continuous_radialScale ((continuous_norm.comp continuous_subtype_val).max continuous_const)
        continuous_subtype_val fun y => Gne y.1 y.2).subtype_mk _⟩
  let incl2 : C(K2, G) := ⟨inclusion inter_subset_left, continuous_inclusion inter_subset_left⟩
  have ri2 : retr2.comp incl2 = ContinuousMap.id _ := by
    refine ContinuousMap.ext fun y => Subtype.ext ?_
    change radialScale (max ‖y.1‖ ρ) y.1 = y.1
    rw [max_eq_left (show ρ ≤ ‖y.1‖ from y.2.2), radialScale_norm (Gne _ y.2.1)]
  have ir2 : (incl2.comp retr2).Homotopic (ContinuousMap.id G) := by
    have mem : ∀ q : I × G, radialScale ((1 - (q.1 : ℝ)) * max ‖q.2.1‖ ρ + q.1 * ‖q.2.1‖) q.2.1
        ∈ G := by
      intro q
      have e : (1 - (q.1 : ℝ)) * max ‖q.2.1‖ ρ + q.1 * ‖q.2.1‖ =
          (1 - ((σ q.1 : I) : ℝ)) * ‖q.2.1‖ + ((σ q.1 : I) : ℝ) * max ‖q.2.1‖ ρ := by
        rw [unitInterval.coe_symm_eq]
        ring
      rw [e]
      exact Grad q.2.1 q.2.2 _ (mix _ _ _ (le_max_left _ _)).1 (mix _ _ _ (le_max_left _ _)).2
    have t : Continuous fun q : I × G => (q.1 : ℝ) := continuous_subtype_val.comp continuous_fst
    have y : Continuous fun q : I × G => q.2.1 := continuous_subtype_val.comp continuous_snd
    refine ⟨⟨⟨fun q => ⟨_, mem q⟩, (continuous_radialScale
      (((continuous_const.sub t).mul (y.norm.max continuous_const)).add (t.mul y.norm)) y
      fun q => Gne q.2.1 q.2.2).subtype_mk _⟩, fun z => Subtype.ext ?_,
      fun z => Subtype.ext ?_⟩⟩
    · change radialScale ((1 - ((0 : I) : ℝ)) * max ‖z.1‖ ρ + ((0 : I) : ℝ) * ‖z.1‖) z.1 =
        radialScale (max ‖z.1‖ ρ) z.1
      rw [Set.Icc.coe_zero, sub_zero, one_mul, zero_mul, add_zero]
    · change radialScale ((1 - ((1 : I) : ℝ)) * max ‖z.1‖ ρ + ((1 : I) : ℝ) * ‖z.1‖) z.1 = z.1
      rw [Set.Icc.coe_one, sub_self, zero_mul, one_mul, zero_add, radialScale_norm (Gne _ z.2)]
  let eqK2 : ContinuousMap.HomotopyEquiv K2 G := ⟨incl2, retr2, by rw [ri2], ir2⟩
  let φ (T : Set W) : T ≃ₜ Φ '' T := Φo.isEmbedding.homeomorphImage T
  have SL : IsEmbedding fun s => k (s, 0) :=
    ko.isEmbedding.comp (isEmbedding_prodMkLeft (0 : ℝ))
  let SLh : c.S ≃ₜ L := SL.toHomeomorph
  have : CompactSpace L := isCompact_iff_compactSpace.mp (isCompact_range SL.continuous)
  have : SimplyConnectedSpace c.S := sS
  have : SimplyConnectedSpace c.side := sside
  have : SimplyConnectedSpace c.coside := scoside
  have : SimplyConnectedSpace L := SLh.symm.toHomotopyEquiv.simplyConnectedSpace
  have : SimplyConnectedSpace F := (φ c.side).symm.toHomotopyEquiv.simplyConnectedSpace
  have : SimplyConnectedSpace G := (φ c.coside).symm.toHomotopyEquiv.simplyConnectedSpace
  have : SimplyConnectedSpace K1 := eqK1.simplyConnectedSpace
  have : SimplyConnectedSpace K2 := eqK2.simplyConnectedSpace
  have clopen : IsOpen (range c.map) := c.smooth.isOpenEmbedding.isOpen_range
  have sideD : c.side ⊆ interior c.side ∪ range c.map := by
    intro x hx
    by_cases hi : x ∈ interior c.side
    · exact Or.inl hi
    · have : x ∈ c.level := c.mem_level hx hi
      obtain ⟨s, rfl⟩ := this
      exact Or.inr (mem_range_self _)
  have cosideD : c.coside ⊆ c.sideᶜ ∪ range c.map := by
    intro x hx
    by_cases hi : x ∈ c.side
    · obtain ⟨s, rfl⟩ := c.mem_level hi hx
      exact Or.inr (mem_range_self _)
    · exact Or.inl hi
  have levelD : c.level ⊆ ∅ ∪ range c.map := by
    rintro x ⟨s, rfl⟩
    exact Or.inr (mem_range_self _)
  have param : Continuous fun q : I × ℝ => (q.1 : ℝ) := continuous_subtype_val.comp continuous_fst
  obtain ⟨ret1, ri1', ir1'⟩ := c.exists_slideDeformation isOpen_interior sideD
    (g := fun v t => t + v * max (-t) 0)
    (continuous_snd.add (param.mul (continuous_snd.neg.max continuous_const)))
    (fun t => by rw [Set.Icc.coe_zero, zero_mul, add_zero])
    (fun v x hx => c.slide_eq_self fun s t e => by
      have t0 := (c.mem_interior_side s t).1 (e ▸ hx)
      rw [max_eq_right (by linarith), mul_zero, add_zero])
    (fun v x hx => c.slide_eq_self fun s t e => by
      have t0 := (c.mem_side s t).1 (e ▸ hx)
      rw [max_eq_right (by linarith), mul_zero, add_zero])
    (fun x hx => by
      by_cases hr : x ∈ range c.map
      · obtain ⟨⟨s, t⟩, rfl⟩ := hr
        rw [Cut.slide_map]
        refine (c.mem_side s _).2 ?_
        rw [Set.Icc.coe_one, one_mul]
        linarith [le_max_left (-t) 0]
      · rw [c.slide_off _ hr]
        exact interior_subset (hx.resolve_right hr))
  obtain ⟨ret2, ri2', ir2'⟩ := c.exists_slideDeformation c.isClosed.isOpen_compl cosideD
    (g := fun v t => t - v * max t 0)
    (continuous_snd.sub (param.mul (continuous_snd.max continuous_const)))
    (fun t => by rw [Set.Icc.coe_zero, zero_mul, sub_zero])
    (fun v x hx => c.slide_eq_self fun s t e => by
      have t0 : t < 0 := lt_of_not_ge fun t0 => hx (e ▸ (c.mem_side s t).2 t0)
      rw [max_eq_right t0.le, mul_zero, sub_zero])
    (fun v x hx => c.slide_eq_self fun s t e => by
      have t0 := (c.mem_coside s t).1 (e ▸ hx)
      rw [max_eq_right t0, mul_zero, sub_zero])
    (fun x hx => by
      by_cases hr : x ∈ range c.map
      · obtain ⟨⟨s, t⟩, rfl⟩ := hr
        rw [Cut.slide_map]
        refine (c.mem_coside s _).2 ?_
        rw [Set.Icc.coe_one, one_mul]
        linarith [le_max_left t 0]
      · rw [c.slide_off _ hr]
        exact fun i => (hx.resolve_right hr) (interior_subset i))
  obtain ⟨ret3, ri3', ir3'⟩ := c.exists_slideDeformation isOpen_empty levelD
    (g := fun v t => (1 - (v : ℝ)) * t)
    ((continuous_const.sub param).mul continuous_snd)
    (fun t => by rw [Set.Icc.coe_zero, sub_zero, one_mul])
    (fun _ _ hx => absurd hx (notMem_empty _))
    (fun v x hx => c.slide_eq_self fun s t e => by
      obtain ⟨s', hs'⟩ := hx
      have : t = 0 := congrArg Prod.snd (c.smooth.isOpenEmbedding.injective (e.trans hs'.symm))
      rw [this, mul_zero])
    (fun x hx => by
      obtain ⟨⟨s, t⟩, rfl⟩ := hx.resolve_left (notMem_empty _)
      rw [Cut.slide_map, Set.Icc.coe_one, sub_self, zero_mul]
      exact mem_range_self s)
  have D1o : IsOpen (Φ '' (interior c.side ∪ range c.map)) :=
    Φo.isOpenMap _ (isOpen_interior.union clopen)
  have D2o : IsOpen (Φ '' (c.sideᶜ ∪ range c.map)) :=
    Φo.isOpenMap _ (c.isClosed.isOpen_compl.union clopen)
  have D3o : IsOpen (Φ '' (∅ ∪ range c.map)) := Φo.isOpenMap _ (isOpen_empty.union clopen)
  have K1enr : IsEuclideanNeighborhoodRetract K1 := by
    refine isEuclideanNeighborhoodRetract_of_retract_open ⟨Subtype.val, continuous_subtype_val⟩
      _ D1o (fun y => image_mono sideD y.2.1)
      (retr1.comp ((φ c.side : C(c.side, F)).comp (ret1.comp
        ((φ (interior c.side ∪ range c.map)).symm : C(_, _))))) fun y => ?_
    obtain ⟨x, hx, e⟩ := y.2.1
    have e1 : (φ (interior c.side ∪ range c.map)).symm ⟨y.1, image_mono sideD y.2.1⟩ =
        inclusion sideD ⟨x, hx⟩ :=
      (φ _).symm_apply_eq.mpr (Subtype.ext e.symm)
    have e2 : ret1 (inclusion sideD ⟨x, hx⟩) = ⟨x, hx⟩ := DFunLike.congr_fun ri1' ⟨x, hx⟩
    change retr1 (φ c.side (ret1 ((φ (interior c.side ∪ range c.map)).symm
      ⟨y.1, image_mono sideD y.2.1⟩))) = y
    rw [e1, e2, show φ c.side ⟨x, hx⟩ = ⟨y.1, y.2.1⟩ from Subtype.ext e]
    exact DFunLike.congr_fun ri1 y
  have K2enr : IsEuclideanNeighborhoodRetract K2 := by
    refine isEuclideanNeighborhoodRetract_of_retract_open ⟨Subtype.val, continuous_subtype_val⟩
      _ D2o (fun y => image_mono cosideD y.2.1)
      (retr2.comp ((φ c.coside : C(c.coside, G)).comp (ret2.comp
        ((φ (c.sideᶜ ∪ range c.map)).symm : C(_, _))))) fun y => ?_
    obtain ⟨x, hx, e⟩ := y.2.1
    have e1 : (φ (c.sideᶜ ∪ range c.map)).symm ⟨y.1, image_mono cosideD y.2.1⟩ =
        inclusion cosideD ⟨x, hx⟩ :=
      (φ _).symm_apply_eq.mpr (Subtype.ext e.symm)
    have e2 : ret2 (inclusion cosideD ⟨x, hx⟩) = ⟨x, hx⟩ := DFunLike.congr_fun ri2' ⟨x, hx⟩
    change retr2 (φ c.coside (ret2 ((φ (c.sideᶜ ∪ range c.map)).symm
      ⟨y.1, image_mono cosideD y.2.1⟩))) = y
    rw [e1, e2, show φ c.coside ⟨x, hx⟩ = ⟨y.1, y.2.1⟩ from Subtype.ext e]
    exact DFunLike.congr_fun ri2 y
  have Lenr : IsEuclideanNeighborhoodRetract L := by
    have LD : L ⊆ Φ '' (∅ ∪ range c.map) := Lim ▸ image_mono levelD
    let back : (Φ '' c.level : Set E) ≃ₜ L := Homeomorph.setCongr Lim.symm
    refine isEuclideanNeighborhoodRetract_of_retract_open ⟨Subtype.val, continuous_subtype_val⟩
      _ D3o (fun y => LD y.2)
      ((back : C((Φ '' c.level : Set E), L)).comp ((φ c.level : C(c.level, Φ '' c.level)).comp
        (ret3.comp ((φ (∅ ∪ range c.map)).symm : C(_, _))))) fun y => ?_
    have m : y.1 ∈ Φ '' c.level := Lim ▸ y.2
    obtain ⟨x, hx, e⟩ := m
    have e1 : (φ (∅ ∪ range c.map)).symm ⟨y.1, LD y.2⟩ = inclusion levelD ⟨x, hx⟩ :=
      (φ _).symm_apply_eq.mpr (Subtype.ext e.symm)
    have e2 : ret3 (inclusion levelD ⟨x, hx⟩) = ⟨x, hx⟩ := DFunLike.congr_fun ri3' ⟨x, hx⟩
    change back (φ c.level (ret3 ((φ (∅ ∪ range c.map)).symm ⟨y.1, LD y.2⟩))) = y
    rw [e1, e2]
    exact Subtype.ext e
  let A0 : Set F := {y | y.1 ∈ L}
  let a0 : c.sideLevel ≃ₜ A0 := (φ c.side).subtype fun x => by
    change x.1 ∈ c.level ↔ Φ x.1 ∈ L
    rw [Lim, Φi.mem_set_image]
  have hA0 : HomologyBijective (Chains.inclusion A0) :=
    homologyBijective_of_square a0 (φ c.side) (Chains.inclusion c.sideLevel) (Chains.inclusion A0)
      (fun _ => rfl) (homologyBijective_inclusion_of_relative c.sideLevel hH)
  let LA : A0 ≃ₜ L :=
    { toFun := fun y => ⟨y.1.1, y.2⟩
      invFun := fun y => ⟨⟨y.1, LF y.2⟩, y.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  let jLF : C(L, F) := ⟨inclusion LF, continuous_inclusion LF⟩
  have hjLF : HomologyBijective jLF :=
    HomologyBijective.of_comp_right (f := (LA : C(A0, L)))
      (show HomologyBijective (jLF.comp (LA : C(A0, L))) from hA0)
      (HomologyBijective.of_homeomorph LA)
  have LK1 : L ⊆ K1 := fun y hy => ⟨LF hy, mem_closedBall_zero_iff.mpr
    ((Lsmall y hy).le.trans (by linarith))⟩
  let i1 : C(L, K1) := ⟨inclusion LK1, continuous_inclusion LK1⟩
  have hi1 : HomologyBijective i1 :=
    HomologyBijective.of_comp_left (g := incl1)
      (show HomologyBijective (incl1.comp i1) from hjLF) (HomologyBijective.of_homotopyEquiv eqK1)
  obtain ⟨e1, he1⟩ := exists_homotopyEquiv_of_inclusion Lenr K1enr i1 hi1
  have side_equiv : ∃ e : ContinuousMap.HomotopyEquiv c.S c.side, e.toFun = c.toSide := by
    refine ⟨SLh.toHomotopyEquiv.trans (e1.trans (eqK1.trans
      (φ c.side).symm.toHomotopyEquiv)), ?_⟩
    refine ContinuousMap.ext fun s => ?_
    change (φ c.side).symm (incl1 (e1.toFun (SLh s))) = c.toSide s
    rw [he1, Homeomorph.symm_apply_eq]
    rfl
  refine ⟨side_equiv, ?_⟩
  let M : Set E := {0}ᶜ
  let jF : C(F, M) := ⟨inclusion fun y hy => Fne y hy, continuous_inclusion fun y hy => Fne y hy⟩
  let SR : Set E := sphere 0 R
  have SRn : ∀ y : SR, ‖y.1‖ = R := fun y => mem_sphere_zero_iff_norm.mp y.2
  have SRne : ∀ y : SR, y.1 ≠ 0 := fun y => norm_pos_iff.mp (by rw [SRn]; exact R0)
  have SRF : SR ⊆ F := fun y hy =>
    farF y (SRne ⟨y, hy⟩) (by rw [SRn ⟨y, hy⟩]; linarith)
  let jSF : C(SR, F) := ⟨inclusion SRF, continuous_inclusion SRF⟩
  have hjS : HomologyBijective (jF.comp jSF) := by
    let back : C(M, SR) := ⟨fun y => ⟨radialScale R y.1,
      mem_sphere_zero_iff_norm.mpr (norm_radialScale R0.le y.2)⟩,
      (continuous_radialScale continuous_const continuous_subtype_val fun y => y.2).subtype_mk _⟩
    have bj : back.comp (jF.comp jSF) = ContinuousMap.id _ := by
      refine ContinuousMap.ext fun y => Subtype.ext ?_
      change radialScale R y.1 = y.1
      rw [← SRn y, radialScale_norm (SRne y)]
    refine HomologyBijective.of_inverse _ back (by rw [bj]) ?_
    have pos : ∀ q : I × M, 0 < (1 - (q.1 : ℝ)) * R + q.1 * ‖q.2.1‖ := by
      intro q
      have n : 0 < ‖q.2.1‖ := norm_pos_iff.mpr q.2.2
      have v0 := q.1.2.1
      have v1 := q.1.2.2
      rcases eq_or_lt_of_le v0 with h0 | h0
      · rw [← h0, sub_zero, one_mul, zero_mul, add_zero]
        exact R0
      · have := mul_pos h0 n
        have := mul_nonneg (sub_nonneg.mpr v1) R0.le
        linarith
    have mem : ∀ q : I × M, radialScale ((1 - (q.1 : ℝ)) * R + q.1 * ‖q.2.1‖) q.2.1 ∈ M := by
      intro q
      refine norm_pos_iff.mp ?_
      rw [norm_radialScale (pos q).le q.2.2]
      exact pos q
    have t : Continuous fun q : I × M => (q.1 : ℝ) := continuous_subtype_val.comp continuous_fst
    have y : Continuous fun q : I × M => q.2.1 := continuous_subtype_val.comp continuous_snd
    refine ⟨⟨⟨fun q => ⟨_, mem q⟩, (continuous_radialScale
      (((continuous_const.sub t).mul continuous_const).add (t.mul y.norm)) y
      fun q => q.2.2).subtype_mk _⟩, fun z => Subtype.ext ?_, fun z => Subtype.ext ?_⟩⟩
    · change radialScale ((1 - ((0 : I) : ℝ)) * R + ((0 : I) : ℝ) * ‖z.1‖) z.1 =
        radialScale R z.1
      rw [Set.Icc.coe_zero, sub_zero, one_mul, zero_mul, add_zero]
    · change radialScale ((1 - ((1 : I) : ℝ)) * R + ((1 : I) : ℝ) * ‖z.1‖) z.1 = z.1
      rw [Set.Icc.coe_one, sub_self, zero_mul, one_mul, zero_add, radialScale_norm z.2]
  let U : Set E := Φ '' interior c.side
  have hU : IsOpen U := Φo.isOpenMap _ isOpen_interior
  have : T2Space W := h.symm.t2Space
  have : SimplyConnectedSpace (interior c.side) := c.simplyConnectedSpace_interior
  have : SimplyConnectedSpace U := (φ (interior c.side)).symm.toHomotopyEquiv.simplyConnectedSpace
  have Xint : ∀ y : E, y ∈ F → y ∉ L → y ∈ U := by
    rintro _ ⟨x, hx, rfl⟩ hL
    refine mem_image_of_mem _ ?_
    by_contra hi
    exact hL (Lim ▸ mem_image_of_mem _ (c.mem_level hx hi))
  have intF : U ⊆ F := image_mono interior_subset
  have intL : ∀ y ∈ U, y ∉ L := by
    rintro _ ⟨x, hx, rfl⟩ hL
    rw [Lim, Φi.mem_set_image] at hL
    obtain ⟨s, rfl⟩ := hL
    exact lt_irrefl 0 ((c.mem_interior_side s 0).1 hx)
  have hfar : ∀ y : E, R / 2 ≤ ‖y‖ → y ∈ U := by
    intro y n
    have y0 : y ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (half_pos R0) n)
    exact Xint y (farF y y0 n) fun hL => (Lsmall y hL).not_ge n
  let Z : Set U := {v : U | ‖(v : E)‖ ≤ R}
  have jmem : ∀ z : Z, ((z : U) : E) ∈ K1 := fun z =>
    ⟨intF z.1.2, mem_closedBall_zero_iff.mpr z.2⟩
  let j : C(Z, K1) := ⟨fun z => ⟨((z : U) : E), jmem z⟩,
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
  have jE : IsEmbedding j :=
    (IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal).codRestrict K1 jmem
  have jrange : ∀ y : K1, y.1 ∉ L → y ∈ range j := fun y hy =>
    ⟨⟨⟨y.1, Xint y.1 y.2.1 hy⟩, mem_closedBall_zero_iff.mp y.2.2⟩, rfl⟩
  have jo : IsOpenEmbedding j := by
    refine ⟨jE, ?_⟩
    have e : range j = (Subtype.val ⁻¹' L)ᶜ := by
      refine Subset.antisymm ?_ fun y hy => jrange y hy
      rintro _ ⟨z, rfl⟩
      exact intL _ z.1.2
    rw [e]
    exact ((isCompact_range SL.continuous).isClosed.preimage continuous_subtype_val).isOpen_compl
  have nbhd : ∀ D : Set E, IsClosed D → (∀ s, k (s, 0) ∉ D) →
      ∃ ε > (0 : ℝ), ∀ s, ∀ t ∈ Ico 0 ε, k (s, t) ∉ D := by
    intro D hD h0
    have hP : IsCompact (Prod.snd '' (k ⁻¹' D ∩ univ ×ˢ Icc (0 : ℝ) 1)) :=
      ((isCompact_univ.prod isCompact_Icc).inter_left (hD.preimage ko.continuous)).image
        continuous_snd
    have h00 : (0 : ℝ) ∉ Prod.snd '' (k ⁻¹' D ∩ univ ×ˢ Icc (0 : ℝ) 1) := by
      rintro ⟨⟨s, t⟩, ⟨h1, -⟩, h2⟩
      obtain rfl : t = 0 := h2
      exact h0 s h1
    obtain ⟨ε, ε0, hε⟩ := Metric.isOpen_iff.1 hP.isClosed.isOpen_compl 0 h00
    refine ⟨min ε 1, lt_min ε0 one_pos, fun s t ht hD' => ?_⟩
    refine hε (show t ∈ ball (0 : ℝ) ε from ?_)
      ⟨(s, t), ⟨hD', mem_univ _, ht.1, ht.2.le.trans (min_le_right _ _)⟩, rfl⟩
    rw [mem_ball_zero_iff, Real.norm_of_nonneg ht.1]
    exact ht.2.trans_le (min_le_left _ _)
  have excise : ∀ ε > (0 : ℝ), (∀ s, ∀ t ∈ Ico 0 ε, ‖k (s, t)‖ < R) →
      (∀ i, Subsingleton ((Relative.complex ℤ
        {z : Z | ((z : U) : E) ∈ k '' (univ ×ˢ Ico 0 ε)}).Homology i)) ∧
        HomologyBijective j := by
    intro ε ε0 hε
    set N : Set E := k '' (univ ×ˢ Ico 0 ε)
    set A : Set K1 := Subtype.val ⁻¹' N
    have NK : N ⊆ K1 := by
      rintro _ ⟨⟨s, t⟩, ⟨-, ht⟩, rfl⟩
      exact ⟨(kF s t).2 ht.1, mem_closedBall_zero_iff.mpr (hε s t ht).le⟩
    have Ao : IsOpen A := by
      have e : A = Subtype.val ⁻¹' (k '' (univ ×ˢ Ioo (-ε) ε)) := by
        ext y
        constructor
        · rintro ⟨q, ⟨-, hq⟩, e⟩
          exact ⟨q, ⟨mem_univ _, (neg_lt_zero.mpr ε0).trans_le hq.1, hq.2⟩, e⟩
        · rintro ⟨⟨s, t⟩, ⟨-, ht⟩, e⟩
          have t0 : 0 ≤ t := (kF s t).1 (e ▸ y.2.1)
          exact ⟨(s, t), ⟨mem_univ _, t0, ht.2⟩, e⟩
      rw [e]
      exact (ko.isOpenMap _ (isOpen_univ.prod isOpen_Ioo)).preimage continuous_subtype_val
    have cover : range j ∪ A = univ := by
      refine eq_univ_of_forall fun y => ?_
      by_cases hy : y.1 ∈ L
      · obtain ⟨s, hs⟩ := hy
        exact Or.inr ⟨(s, 0), ⟨mem_univ _, le_rfl, ε0⟩, hs⟩
      · exact Or.inl (jrange y hy)
    have L0 : L = k '' (univ ×ˢ {0}) := by
      ext y
      constructor
      · rintro ⟨s, rfl⟩
        exact ⟨(s, 0), ⟨mem_univ _, rfl⟩, rfl⟩
      · rintro ⟨⟨s, t⟩, ⟨-, ht⟩, rfl⟩
        obtain rfl : t = 0 := ht
        exact ⟨s, rfl⟩
    have J0 : ({0} : Set ℝ) ⊆ Ico 0 ε := singleton_subset_iff.mpr ⟨le_rfl, ε0⟩
    have r0 : HomologyBijective (⟨inclusion (image_mono (prod_mono Subset.rfl J0)),
        continuous_inclusion _⟩ : C(k '' (univ ×ˢ {0}), N)) :=
      homologyBijective_reparam ko J0 (ContinuousMap.const ℝ 0) (fun _ _ => rfl)
        (fun v t ht => by
          have v0 := v.2.1
          have v1 := v.2.2
          change (1 - (v : ℝ)) * t + v * 0 ∈ Ico 0 ε
          rw [mul_zero, add_zero]
          exact ⟨mul_nonneg (by linarith) ht.1,
            lt_of_le_of_lt (mul_le_of_le_one_left ht.1 (by linarith)) ht.2⟩)
        (fun v t ht => by
          obtain rfl : t = 0 := ht
          change (1 - (v : ℝ)) * 0 + v * 0 = 0
          rw [mul_zero, mul_zero, add_zero])
    let half : C(ℝ, ℝ) := ⟨fun t => (t + ε) / 2, (continuous_id.add continuous_const).div_const 2⟩
    have half_mem : ∀ t ∈ Ico 0 ε, half t ∈ Ioo 0 ε := fun t ht => by
      change 0 < (t + ε) / 2 ∧ (t + ε) / 2 < ε
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have r1 : HomologyBijective (⟨inclusion (image_mono (prod_mono Subset.rfl Ioo_subset_Ico_self)),
        continuous_inclusion _⟩ : C(k '' (univ ×ˢ Ioo 0 ε), N)) :=
      homologyBijective_reparam ko Ioo_subset_Ico_self half (fun t ht => half_mem t ht)
        (fun v t ht => by
          have m := (convex_Ico (0 : ℝ) ε) ht (Ioo_subset_Ico_self (half_mem t ht))
            (a := 1 - (v : ℝ)) (b := v) (by linarith [v.2.2]) v.2.1 (by ring)
          exact m)
        (fun v t ht => by
          have m := (convex_Ioo (0 : ℝ) ε) ht (half_mem t (Ioo_subset_Ico_self ht))
            (a := 1 - (v : ℝ)) (b := v) (by linarith [v.2.2]) v.2.1 (by ring)
          exact m)
    let NA : A ≃ₜ N :=
      { toFun := fun y => ⟨y.1.1, y.2⟩
        invFun := fun y => ⟨⟨y.1, NK y.2⟩, y.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
        continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
    let m : C(L, A) := (NA.symm : C(N, A)).comp
      ((⟨inclusion (image_mono (prod_mono Subset.rfl J0)), continuous_inclusion _⟩ :
        C(k '' (univ ×ˢ {0}), N)).comp (Homeomorph.setCongr L0 : C(L, k '' (univ ×ˢ {0}))))
    have hm : HomologyBijective m :=
      (HomologyBijective.of_homeomorph NA.symm).comp
        (r0.comp (HomologyBijective.of_homeomorph (Homeomorph.setCongr L0)))
    have hA : HomologyBijective (Chains.inclusion A) :=
      HomologyBijective.of_comp_right (f := m)
        (show HomologyBijective ((Chains.inclusion A).comp m) from hi1) hm
    have acyc : ∀ i, Subsingleton ((Relative.complex ℤ (j ⁻¹' A)).Homology i) := fun i => by
      have := relative_subsingleton_of_homologyBijective A hA i
      exact (Relative.excision ℤ j Ao jo cover i).injective.subsingleton
    refine ⟨acyc, ?_⟩
    have inN : ∀ z : (j ⁻¹' A : Set Z), ((z.1 : U) : E) ∈ k '' (univ ×ˢ Ioo 0 ε) := by
      intro z
      obtain ⟨⟨s, t⟩, ⟨-, ht⟩, e⟩ := z.2
      refine ⟨(s, t), ⟨mem_univ _, lt_of_le_of_ne ht.1 fun t0 => ?_, ht.2⟩, e⟩
      refine intL _ z.1.1.2 ⟨s, ?_⟩
      change k (s, 0) = ((z.1 : U) : E)
      rw [t0]
      exact e
    have outN : ∀ y : (k '' (univ ×ˢ Ioo 0 ε) : Set E), y.1 ∈ U ∧ ‖y.1‖ ≤ R := by
      rintro ⟨_, ⟨s, t⟩, ⟨-, ht⟩, rfl⟩
      exact ⟨mem_image_of_mem _ ((c.mem_interior_side s t).2 ht.1),
        (hε s t (Ioo_subset_Ico_self ht)).le⟩
    let NZ : (j ⁻¹' A : Set Z) ≃ₜ (k '' (univ ×ˢ Ioo 0 ε) : Set E) :=
      { toFun := fun z => ⟨((z.1 : U) : E), inN z⟩
        invFun := fun y => ⟨⟨⟨y.1, (outN y).1⟩, (outN y).2⟩,
          image_mono (prod_mono Subset.rfl Ioo_subset_Ico_self) y.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := (continuous_subtype_val.comp (continuous_subtype_val.comp
          continuous_subtype_val)).subtype_mk _
        continuous_invFun := ((continuous_subtype_val.subtype_mk _).subtype_mk _).subtype_mk _ }
    have comp : HomologyBijective (j.comp (Chains.inclusion (j ⁻¹' A))) := by
      have e : j.comp (Chains.inclusion (j ⁻¹' A)) =
          (Chains.inclusion A).comp ((NA.symm : C(N, A)).comp
            ((⟨inclusion (image_mono (prod_mono Subset.rfl Ioo_subset_Ico_self)),
              continuous_inclusion _⟩ : C(k '' (univ ×ˢ Ioo 0 ε), N)).comp
                (NZ : C((j ⁻¹' A : Set Z), (k '' (univ ×ˢ Ioo 0 ε) : Set E))))) :=
        ContinuousMap.ext fun _ => Subtype.ext rfl
      rw [e]
      exact hA.comp ((HomologyBijective.of_homeomorph NA.symm).comp
        (r1.comp (HomologyBijective.of_homeomorph NZ)))
    exact HomologyBijective.of_comp_right comp
      (homologyBijective_inclusion_of_relative (j ⁻¹' A) acyc)
  have val2 : Continuous fun z : Z => ((z : U) : E) :=
    continuous_subtype_val.comp continuous_subtype_val
  have level_small : ∀ s, k (s, 0) ∉ {y : E | R ≤ ‖y‖} := fun s (hs : R ≤ ‖k (s, 0)‖) =>
    (Lsmall _ (mem_range_self s)).not_ge (le_trans (by linarith) hs)
  have far_closed : IsClosed {y : E | R ≤ ‖y‖} := isClosed_le continuous_const continuous_norm
  obtain ⟨ε0, ε0p, hε0⟩ := nbhd _ far_closed level_small
  have hj : HomologyBijective j :=
    (excise ε0 ε0p fun s t ht => lt_of_not_ge (hε0 s t ht)).2
  have hcoh : ∀ q, ∀ ψ ∈ compactCocycles ℤ (∅ : Set Z) q,
      ψ ∈ compactCoboundaries ℤ (∅ : Set Z) q := by
    intro q ψ hψ
    obtain ⟨⟨-, C, hC, hψC⟩, hcy⟩ := hψ
    obtain ⟨ε, εp, hε⟩ := nbhd ((fun z : Z => ((z : U) : E)) '' C ∪ {y : E | R ≤ ‖y‖})
      ((hC.image val2).isClosed.union far_closed) fun s hs => by
        rcases hs with ⟨z, -, e⟩ | hs
        · refine (intL _ z.1.2 ?_).elim
          rw [show ((z : U) : E) = k (s, 0) from e]
          exact mem_range_self s
        · exact level_small s hs
    have small : ∀ s, ∀ t ∈ Ico 0 ε, ‖k (s, t)‖ < R := fun s t ht =>
      lt_of_not_ge fun n => hε s t ht (Or.inr n)
    set N : Set Z := {z : Z | ((z : U) : E) ∈ k '' (univ ×ˢ Ico 0 ε)}
    have acyc : ∀ i, Subsingleton ((Relative.complex ℤ N).Homology i) := (excise ε εp small).1
    have NC : N ⊆ Cᶜ := by
      rintro z ⟨⟨s, t⟩, ⟨-, ht⟩, e⟩ hz
      exact hε s t ht (Or.inl ⟨z, hz, e.symm⟩)
    have hψN : ∀ a ∈ supportedIn ℤ N q, ψ a = 0 := fun a ha =>
      hψC a (supportedComplex_mono NC q ha)
    have hcy' : ∀ a, ψ (Chains.boundary ℤ q a) = 0 := fun a =>
      LinearMap.congr_fun (LinearMap.mem_ker.mp hcy) a
    have Ncompact : IsCompact Nᶜ := by
      have e : j '' Nᶜ = (Subtype.val ⁻¹' (k '' (univ ×ˢ Ico 0 ε)) : Set K1)ᶜ := by
        refine Subset.antisymm ?_ fun y hy => ?_
        · rintro _ ⟨z, hz, rfl⟩
          exact hz
        · obtain ⟨z, rfl⟩ := jrange y fun ⟨s, hs⟩ =>
            hy ⟨(s, 0), ⟨mem_univ _, le_rfl, εp⟩, hs⟩
          exact ⟨z, hy, rfl⟩
      have o : IsOpen (Subtype.val ⁻¹' (k '' (univ ×ˢ Ico 0 ε)) : Set K1) := by
        have e' : (Subtype.val ⁻¹' (k '' (univ ×ˢ Ico 0 ε)) : Set K1) =
            Subtype.val ⁻¹' (k '' (univ ×ˢ Ioo (-ε) ε)) := by
          ext y
          constructor
          · rintro ⟨p, ⟨-, hp⟩, e⟩
            exact ⟨p, ⟨mem_univ _, (neg_lt_zero.mpr εp).trans_le hp.1, hp.2⟩, e⟩
          · rintro ⟨⟨s, t⟩, ⟨-, ht⟩, e⟩
            have t0 : 0 ≤ t := (kF s t).1 (e ▸ y.2.1)
            exact ⟨(s, t), ⟨mem_univ _, t0, ht.2⟩, e⟩
        rw [e']
        exact (ko.isOpenMap _ (isOpen_univ.prod isOpen_Ioo)).preimage continuous_subtype_val
      rw [jE.isCompact_iff, e]
      exact o.isClosed_compl.isCompact
    cases q with
    | zero =>
      have z := eq_zero_of_relative_acyclic N acyc ψ hψN hcy'
      rw [z]
      exact Submodule.zero_mem _
    | succ q =>
      obtain ⟨χ, hχN, hχ⟩ := exists_cochain_of_relative_acyclic N acyc q ψ hψN hcy'
      refine ⟨χ, ⟨fun a ha => hχN a (supportedComplex_mono (empty_subset N) q ha), Nᶜ, Ncompact,
        fun a ha => hχN a (by rwa [compl_compl] at ha)⟩, ?_⟩
      exact LinearMap.ext fun a => (hχ a).symm
  have hdual := homologyBijective_sphere_of_acyclic hU R0 hfar hcoh
  let Az : Set Z := {z : Z | ‖((z : U) : E)‖ = R}
  let eAS : Az ≃ₜ SR :=
    { toFun := fun z => ⟨((z.1 : U) : E), mem_sphere_zero_iff_norm.mpr z.2⟩
      invFun := fun y => ⟨⟨⟨y.1, hfar _ (by rw [SRn]; linarith)⟩, (SRn y).le⟩, SRn y⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (val2.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := ((continuous_subtype_val.subtype_mk _).subtype_mk _).subtype_mk _ }
  have hjF : HomologyBijective jF := by
    have e : (jF.comp (incl1.comp j)).comp (Chains.inclusion Az) =
        (jF.comp jSF).comp (eAS : C(Az, SR)) := ContinuousMap.ext fun _ => Subtype.ext rfl
    have both : HomologyBijective ((jF.comp (incl1.comp j)).comp (Chains.inclusion Az)) := by
      rw [e]
      exact hjS.comp (HomologyBijective.of_homeomorph eAS)
    have h1 : HomologyBijective (jF.comp (incl1.comp j)) :=
      HomologyBijective.of_comp_right both hdual
    exact HomologyBijective.of_comp_right h1 ((HomologyBijective.of_homotopyEquiv eqK1).comp hj)
  have into1 : HomologyBijective (⟨inclusion sideD, continuous_inclusion sideD⟩ :
      C(c.side, (interior c.side ∪ range c.map : Set W))) :=
    HomologyBijective.of_inverse _ ret1 (ri1' ▸ ContinuousMap.Homotopic.refl _) ir1'
  have into2 : HomologyBijective (⟨inclusion cosideD, continuous_inclusion cosideD⟩ :
      C(c.coside, (c.sideᶜ ∪ range c.map : Set W))) :=
    HomologyBijective.of_inverse _ ret2 (ri2' ▸ ContinuousMap.Homotopic.refl _) ir2'
  have into3 : HomologyBijective (⟨inclusion levelD, continuous_inclusion levelD⟩ :
      C(c.level, (∅ ∪ range c.map : Set W))) :=
    HomologyBijective.of_inverse _ ret3 (ri3' ▸ ContinuousMap.Homotopic.refl _) ir3'
  let F' : Set E := Φ '' (interior c.side ∪ range c.map)
  let G' : Set E := Φ '' (c.sideᶜ ∪ range c.map)
  let I1 : C(F, F') := ⟨inclusion (image_mono sideD), continuous_inclusion (image_mono sideD)⟩
  let I2 : C(G, G') := ⟨inclusion (image_mono cosideD), continuous_inclusion (image_mono cosideD)⟩
  let I3 : C((Φ '' c.level : Set E), (Φ '' (∅ ∪ range c.map) : Set E)) :=
    ⟨inclusion (image_mono levelD), continuous_inclusion (image_mono levelD)⟩
  have hI1 : HomologyBijective I1 :=
    homologyBijective_of_square (φ c.side) (φ (interior c.side ∪ range c.map)) _ I1
      (fun _ => rfl) into1
  have hI2 : HomologyBijective I2 :=
    homologyBijective_of_square (φ c.coside) (φ (c.sideᶜ ∪ range c.map)) _ I2
      (fun _ => rfl) into2
  have hI3 : HomologyBijective I3 :=
    homologyBijective_of_square (φ c.level) (φ (∅ ∪ range c.map)) _ I3 (fun _ => rfl) into3
  have F'M : F' ⊆ M := by
    rintro _ ⟨x, -, rfl⟩
    exact Φne x
  have G'M : G' ⊆ M := by
    rintro _ ⟨x, -, rfl⟩
    exact Φne x
  let jF' : C(F', M) := ⟨inclusion F'M, continuous_inclusion F'M⟩
  have hjF' : HomologyBijective jF' :=
    HomologyBijective.of_comp_right (f := I1) (show HomologyBijective (jF'.comp I1) from hjF) hI1
  let A2 : Set M := Subtype.val ⁻¹' F'
  let eA2 : A2 ≃ₜ F' :=
    { toFun := fun y => ⟨y.1.1, y.2⟩
      invFun := fun y => ⟨⟨y.1, F'M y.2⟩, y.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  have hA2 : HomologyBijective (Chains.inclusion A2) :=
    show HomologyBijective (jF'.comp (eA2 : C(A2, F'))) from
      hjF'.comp (HomologyBijective.of_homeomorph eA2)
  let j2 : C(G', M) := ⟨inclusion G'M, continuous_inclusion G'M⟩
  have j2o : IsOpenEmbedding j2 := by
    refine ⟨IsEmbedding.inclusion G'M, ?_⟩
    change IsOpen (range (inclusion G'M))
    rw [range_inclusion]
    exact D2o.preimage continuous_subtype_val
  have cover2 : range j2 ∪ A2 = univ := by
    refine eq_univ_of_forall fun y => ?_
    rcases FuG y.1 y.2 with hy | hy
    · exact Or.inr (image_mono sideD hy)
    · exact Or.inl ⟨⟨y.1, image_mono cosideD hy⟩, rfl⟩
  have acyc2 : ∀ i, Subsingleton ((Relative.complex ℤ (j2 ⁻¹' A2)).Homology i) := fun i => by
    have := relative_subsingleton_of_homologyBijective A2 hA2 i
    exact (Relative.excision ℤ j2 (D1o.preimage continuous_subtype_val) j2o cover2
      i).injective.subsingleton
  have hB : HomologyBijective (Chains.inclusion (j2 ⁻¹' A2)) :=
    homologyBijective_inclusion_of_relative _ acyc2
  have meet : ∀ g : (j2 ⁻¹' A2 : Set G'), (g.1 : E) ∈ Φ '' (∅ ∪ range c.map) := by
    intro g
    obtain ⟨x, hx, e⟩ := g.1.2
    have g2 : (g.1 : E) ∈ F' := g.2
    rw [← e] at g2
    have hx' : x ∈ interior c.side ∪ range c.map := Φi.mem_set_image.mp g2
    refine ⟨x, Or.inr ?_, e⟩
    rcases hx with hx | hx
    · rcases hx' with hx' | hx'
      · exact (hx (interior_subset hx')).elim
      · exact hx'
    · exact hx
  have meet1 : Φ '' (∅ ∪ range c.map) ⊆ G' :=
    image_mono (union_subset (empty_subset _) subset_union_right)
  have meet2 : Φ '' (∅ ∪ range c.map) ⊆ F' :=
    image_mono (union_subset (empty_subset _) subset_union_right)
  let e3 : (j2 ⁻¹' A2 : Set G') ≃ₜ (Φ '' (∅ ∪ range c.map) : Set E) :=
    { toFun := fun g => ⟨(g.1 : E), meet g⟩
      invFun := fun y => ⟨⟨y.1, meet1 y.2⟩, meet2 y.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  have levelG : Φ '' c.level ⊆ G := image_mono c.level_subset_coside
  let iLG : C((Φ '' c.level : Set E), G) := ⟨inclusion levelG, continuous_inclusion levelG⟩
  have hiLG : HomologyBijective iLG := by
    have e : I2.comp iLG =
        (Chains.inclusion (j2 ⁻¹' A2)).comp ((e3.symm : C(_, _)).comp I3) :=
      ContinuousMap.ext fun _ => Subtype.ext rfl
    have both : HomologyBijective (I2.comp iLG) := by
      rw [e]
      exact hB.comp ((HomologyBijective.of_homeomorph e3.symm).comp hI3)
    exact HomologyBijective.of_comp_left both hI2
  have LK2 : L ⊆ K2 := fun y hy => ⟨LG hy, (Lbig y hy).le⟩
  let i2 : C(L, K2) := ⟨inclusion LK2, continuous_inclusion LK2⟩
  have hi2 : HomologyBijective i2 := by
    have e : incl2.comp i2 = iLG.comp (Homeomorph.setCongr Lim : C(L, (Φ '' c.level : Set E))) :=
      ContinuousMap.ext fun _ => Subtype.ext rfl
    have both : HomologyBijective (incl2.comp i2) := by
      rw [e]
      exact hiLG.comp (HomologyBijective.of_homeomorph (Homeomorph.setCongr Lim))
    exact HomologyBijective.of_comp_left both (HomologyBijective.of_homotopyEquiv eqK2)
  obtain ⟨e2, he2⟩ := exists_homotopyEquiv_of_inclusion Lenr K2enr i2 hi2
  refine ⟨SLh.toHomotopyEquiv.trans (e2.trans (eqK2.trans (φ c.coside).symm.toHomotopyEquiv)), ?_⟩
  refine ContinuousMap.ext fun s => ?_
  change (φ c.coside).symm (incl2 (e2.toFun (SLh s))) = c.toCoside s
  rw [he2, Homeomorph.symm_apply_eq]
  rfl

end Novikov.EndCollar
