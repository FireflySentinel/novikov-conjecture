module

public import Novikov.TopologicalBordism.Classifying.Sphere
public import Novikov.TopologicalBordism.Classifying.Germ
public import Novikov.TopologicalBordism.ThomIsomorphism
public import Novikov.TopologicalBordism.RationalOrientation
public import Novikov.TopologicalBordism.Thom.Stabilize

@[expose] public section

noncomputable section

open CategoryTheory Opposite Set Function Topology Filter Convexity Metric
open scoped Simplicial

namespace Novikov

open TopologicalMicrobundle

variable {k : ℕ}

def FiberPositive (b : OrientedBase k)
    (s : (Fin k → ℝ) → (orientedUniversalTwist k).Total) : Prop :=
  ∀ (m : SimplexCategory) (y : (orientedBundleClassifyingSimplicialSet k).obj (op m))
    (t : Delta m), realizationModelMk (orientedBundleClassifyingSimplicialSet k) m y t = b →
    ∀ g : (Fin k → ℝ) → (Fin k → ℝ), (∀ v, (orientedUniversalTwist k).point m y t (g v) = s v) →
      germDegree g = 1

def IsOrientedChart (c : (orientedUniversalTwist k).Chart) : Prop :=
  ∀ (m : SimplexCategory) (y : (orientedBundleClassifyingSimplicialSet k).obj (op m))
    (t : Delta m), c.W m y t → germDegree (c.F m y t) = 1

theorem germDegree_of_preservesLocalOrientation (h : RealFiber k ≃ₜ RealFiber k) (h0 : h 0 = 0)
    (hh : PreservesLocalOrientation h h0) : germDegree h = 1 := by
  have hf : PunctureMap ⟨h, h.continuous⟩ := fun v hv e =>
    hv (h.injective (e.trans h0.symm))
  rw [germDegree_eq_localDegree ⟨h, h.continuous⟩ hf (f := h) (.of_forall fun _ => rfl)
    (IsEmbeddingGerm.of_injective h.continuous h.injective h0).isPunctureGerm]
  exact localDegree_eq_one_of_preservesLocalOrientation h h0 hh _ hf fun _ => rfl

theorem preservesLocalOrientation_of_germDegree (h : RealFiber k ≃ₜ RealFiber k) (h0 : h 0 = 0)
    (hd : germDegree h = 1) : PreservesLocalOrientation h h0 := by
  have hp : PunctureMap ⟨h, h.continuous⟩ := fun v hv e => hv (h.injective (e.trans h0.symm))
  refine preservesLocalOrientation_of_localDegree_eq_one h h0 _ hp (fun _ => rfl) ?_
  rw [← germDegree_eq_localDegree ⟨h, h.continuous⟩ hp (f := h) (.of_forall fun _ => rfl)
    (IsEmbeddingGerm.of_injective h.continuous h.injective h0).isPunctureGerm]
  exact hd

theorem germDegree_compression {ε : ℝ} (hε : 0 < ε) :
    germDegree (fun v : RealFiber k => compression ε 1 v) = 1 := by
  have h := germDegree_eq_of_homotopy (n := k) one_pos
    (fun w : unitInterval × RealFiber k => compression ε w.1 w.2)
    (continuous_compression hε (continuous_subtype_val.comp continuous_fst)
      continuous_snd).continuousOn
    (fun t => (injective_compression hε t.2).injOn) fun t => smul_zero _
  have h0 : (fun v : RealFiber k => compression ε ((0 : unitInterval) : ℝ) v) = id := by
    funext v
    simp [compression]
  change germDegree (fun v : RealFiber k => compression ε ((0 : unitInterval) : ℝ) v) =
    germDegree (fun v : RealFiber k => compression ε ((1 : unitInterval) : ℝ) v) at h
  rw [h0, germDegree_id] at h
  exact h.symm

structure IsPositiveFrameMap (h : RealFiber k ≃ₜ RealFiber k) : Prop where
  zero : h 0 = 0
  degree : germDegree h = 1

namespace IsPositiveFrameMap

variable {g h : RealFiber k ≃ₜ RealFiber k}

theorem germ (hh : IsPositiveFrameMap h) : IsEmbeddingGerm h :=
  IsEmbeddingGerm.of_injective h.continuous h.injective hh.zero

theorem refl : IsPositiveFrameMap (Homeomorph.refl (RealFiber k)) :=
  ⟨rfl, germDegree_id k⟩

theorem trans (hg : IsPositiveFrameMap g) (hh : IsPositiveFrameMap h) :
    IsPositiveFrameMap (g.trans h) := by
  refine ⟨by rw [Homeomorph.trans_apply, hg.zero, hh.zero], ?_⟩
  change germDegree (h ∘ g) = 1
  rw [hh.germ.degree_comp hg.germ, hg.degree, hh.degree, one_mul]

theorem symm (hh : IsPositiveFrameMap h) : IsPositiveFrameMap h.symm := by
  have h0 : h.symm 0 = 0 := h.symm_apply_eq.mpr hh.zero.symm
  have hs : IsEmbeddingGerm h.symm :=
    IsEmbeddingGerm.of_injective h.symm.continuous h.symm.injective h0
  refine ⟨h0, ?_⟩
  have e : h ∘ h.symm = id := funext h.apply_symm_apply
  have d := hh.germ.degree_comp hs
  rwa [e, germDegree_id, hh.degree, one_mul, eq_comm] at d

end IsPositiveFrameMap

theorem isPositiveFrameMap_transition {l m : SimplexCategory} (α : l ⟶ m)
    (y : (orientedBundleClassifyingSimplicialSet k).obj (op m)) (t : Delta l) :
    IsPositiveFrameMap ((orientedUniversalTwist k).transition α y t) :=
  ⟨(orientedUniversalTwist k).transition_zero α y t,
    germDegree_of_preservesLocalOrientation _ ((orientedUniversalTwist k).transition_zero α y t)
      (preservesLocalOrientation_transition α y t _)⟩

theorem isPositiveFrameMap_reducedFrame {n : SimplexCategory}
    {x : (orientedBundleClassifyingSimplicialSet k).obj (op n)} {t : Delta n}
    (r : SimplicialTwist.ReducedForm x t) :
    IsPositiveFrameMap (r.frame (orientedUniversalTwist k)) :=
  (isPositiveFrameMap_transition r.face x r.inner).trans
    (isPositiveFrameMap_transition r.deg r.core.1 r.inner).symm

theorem isPositiveFrameMap_chartValue
    (b : SimplicialTwist.CorePoint (orientedBundleClassifyingSimplicialSet k)) (q : ℕ)
    (z : (orientedBundleClassifyingSimplicialSet k).nonDegenerate q)
    (s : Delta (SimplexCategory.mk q)) :
    IsPositiveFrameMap ((orientedUniversalTwist k).chartValue b q z s).frame := by
  induction q using Nat.strong_induction_on with
  | _ q ih =>
    rw [SimplicialTwist.chartValue]
    split_ifs with hq hs
    · exact IsPositiveFrameMap.refl
    · exact (isPositiveFrameMap_reducedFrame _).trans
        (ih _ (SimplicialTwist.ReducedForm.q_lt_of_boundary _ (SimplicialTwist.radial_boundary s hs)) _ _)
    · exact IsPositiveFrameMap.refl

theorem exists_orientedChart (b : OrientedBase k) :
    ∃ c : (orientedUniversalTwist k).Chart, b ∈ c.baseSet ∧ IsOrientedChart c := by
  obtain ⟨⟨n, x, t⟩, rfl⟩ := Quot.mk_surjective b
  let τ := orientedUniversalTwist k
  let r := SimplicialTwist.reducedForm x t
  refine ⟨τ.chartAt r.point, ?_, fun m y u _ => ?_⟩
  · change τ.goodAt r.point x t
    rw [τ.goodAt_eq r.point x t r]
    change (τ.chartValue r.point r.q r.core (deltaMap r.deg r.inner)).good
    rw [SimplicialTwist.chartValue, ite_eq_left (show r.q ≤ r.point.1 from le_rfl)]
    refine ⟨rfl, fun i => ?_⟩
    have := r.deg_epi
    obtain ⟨j, hj⟩ := SimplexCategory.epi_iff_surjective.mp r.deg_epi i
    exact (deltaMap_weight_pos r.deg r.inner i).mpr ⟨j, hj, r.inner_pos j⟩
  · exact ((isPositiveFrameMap_reducedFrame _).trans
      (isPositiveFrameMap_chartValue _ _ _ _)).degree

structure IsZeroFrame (b : OrientedBase k)
    (s : RealFiber k → (orientedUniversalTwist k).Total) : Prop where
  continuous : Continuous s
  projection : ∀ v, (orientedUniversalTwist k).projection (s v) = b
  zero : s 0 = (orientedUniversalTwist k).zeroSection b
  injective : Function.Injective s

theorem fiberPositive_iff (c : (orientedUniversalTwist k).Chart) (hc : IsOrientedChart c)
    {b : OrientedBase k} (hb : b ∈ c.baseSet)
    {s : RealFiber k → (orientedUniversalTwist k).Total} (hs : IsZeroFrame b s) :
    FiberPositive b s ↔ germDegree (fun v => (c.coord (s v)).2) = 1 := by
  let τ := orientedUniversalTwist k
  set h : RealFiber k → RealFiber k := fun v => (c.coord (s v)).2 with hh
  have hrep (m : SimplexCategory) (y : (orientedBundleClassifyingSimplicialSet k).obj (op m))
      (t : Delta m) (e : realizationModelMk (orientedBundleClassifyingSimplicialSet k) m y t = b) :
      IsEmbeddingGerm h ∧ (∀ v, τ.point m y t ((c.F m y t).symm (h v)) = s v) ∧
        ∀ g : RealFiber k → RealFiber k, (∀ v, τ.point m y t (g v) = s v) →
          germDegree g = germDegree h := by
    have hW : c.W m y t := by
      change realizationModelMk (orientedBundleClassifyingSimplicialSet k) m y t ∈ c.baseSet
      rwa [e]
    have hw (v) : ∃ w, τ.point m y t w = s v ∧ h v = c.F m y t w := by
      obtain ⟨w, hw⟩ := exists_point_eq τ m y t (s v) ((hs.projection v).trans e.symm)
      refine ⟨w, hw, ?_⟩
      change (c.coord (s v)).2 = _
      rw [← hw, c.coord_point m y t w hW]
    have hF0 : c.F m y t 0 = 0 := c.F_zero _ _ _
    have hpos : IsPositiveFrameMap (c.F m y t) := ⟨hF0, hc m y t hW⟩
    have hsymm (v) : τ.point m y t ((c.F m y t).symm (h v)) = s v := by
      obtain ⟨w, hw1, hw2⟩ := hw v
      rw [hw2, Homeomorph.symm_apply_apply]
      exact hw1
    have hgerm : IsEmbeddingGerm h := by
      refine IsEmbeddingGerm.of_injective ?_ (fun v w e' => hs.injective ?_) ?_
      · refine continuous_snd.comp (c.continuousOn_coord.comp_continuous hs.continuous fun v => ?_)
        change τ.projection (s v) ∈ c.baseSet
        rw [hs.projection]
        exact hb
      · rw [← hsymm v, ← hsymm w, e']
      · obtain ⟨w, hw1, hw2⟩ := hw 0
        have : w = 0 := by
          refine injective_point τ m y t (hw1.trans (hs.zero.trans ?_))
          rw [← e]
          rfl
        rw [hw2, this, hF0]
    refine ⟨hgerm, hsymm, fun g hg => ?_⟩
    have eg : g = (c.F m y t).symm ∘ h := funext fun v =>
      injective_point τ m y t ((hg v).trans (hsymm v).symm)
    rw [eg, hpos.symm.germ.degree_comp hgerm, hpos.symm.degree, one_mul]
  constructor
  · intro hp
    obtain ⟨⟨m, y, t⟩, e⟩ := Quot.mk_surjective b
    obtain ⟨-, h2, h3⟩ := hrep m y t e
    rw [← h3 _ h2]
    exact hp m y t e _ h2
  · intro hd m y t e g hg
    obtain ⟨-, -, h3⟩ := hrep m y t e
    rw [h3 g hg, hd]

theorem IsZeroFrame.coordinate_germ (c : (orientedUniversalTwist k).Chart) {b : OrientedBase k}
    (hb : b ∈ c.baseSet) {s : RealFiber k → (orientedUniversalTwist k).Total}
    (hs : IsZeroFrame b s) : IsEmbeddingGerm fun v => (c.coord (s v)).2 := by
  have htot (v) : s v ∈ c.totalSet := by
    change (orientedUniversalTwist k).projection (s v) ∈ c.baseSet
    rw [hs.projection]
    exact hb
  refine IsEmbeddingGerm.of_injective
    (continuous_snd.comp (c.continuousOn_coord.comp_continuous hs.continuous htot))
    (fun v w e => hs.injective ?_) ?_
  · have e' : c.coord (s v) = c.coord (s w) :=
      Prod.ext (by rw [c.coord_fst, c.coord_fst, hs.projection, hs.projection]) e
    rw [← c.inverse_coord _ (htot v), ← c.inverse_coord _ (htot w), e']
  · rw [hs.zero, c.coord_zeroSection b hb]

theorem isZeroFrame_frame {A : Type*} [TopologicalSpace A]
    (F : MFrame (orientedUniversalTwist k).universalMicrobundle A) (a : A) :
    IsZeroFrame (F.base a) fun v => F.toFun (a, v) :=
  ⟨F.toFun.continuous.comp (continuous_const.prodMk continuous_id), F.projection a, F.zero a,
    F.injective a⟩

theorem fiberPositive_homotopy
    (H : MFrame (orientedUniversalTwist k).universalMicrobundle unitInterval)
    (h0 : FiberPositive (H.base 0) fun v => H.toFun (0, v)) (t : unitInterval) :
    FiberPositive (H.base t) fun v => H.toFun (t, v) := by
  have hloc : IsLocallyConstant fun t => FiberPositive (H.base t) fun v => H.toFun (t, v) := by
    refine (IsLocallyConstant.iff_eventually_eq _).mpr fun t₀ => ?_
    obtain ⟨c, hb, hc⟩ := exists_orientedChart (H.base t₀)
    obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.mp (c.isOpen_baseSet.preimage H.base.continuous) t₀ hb
    filter_upwards [ball_mem_nhds t₀ hδ] with t ht
    let path (u : unitInterval) : unitInterval :=
      ⟨(1 - u.1) * t₀.1 + u.1 * t.1,
        (convex_Icc (0 : ℝ) 1) t₀.2 t.2 (sub_nonneg.mpr u.2.2) u.2.1 (sub_add_cancel 1 u.1)⟩
    have hpath : Continuous path := Continuous.subtype_mk (by fun_prop) _
    have hmem (u) : H.base (path u) ∈ c.baseSet := by
      refine hsub ?_
      have h1 : |t.1 - t₀.1| < δ := by
        rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq] at ht
        exact ht
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
      have e : (path u).1 - t₀.1 = u.1 * (t.1 - t₀.1) := by
        change (1 - u.1) * t₀.1 + u.1 * t.1 - t₀.1 = _
        ring
      rw [e, abs_mul, abs_of_nonneg u.2.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) u.2.2).trans_lt h1
    have h0' : path 0 = t₀ := Subtype.ext (by simp [path])
    have h1' : path 1 = t := Subtype.ext (by simp [path])
    have hg (u) := (isZeroFrame_frame H (path u)).coordinate_germ c (hmem u)
    have hGc : Continuous fun w : unitInterval × RealFiber k =>
        (c.coord (H.toFun (path w.1, w.2))).2 := by
      refine continuous_snd.comp (c.continuousOn_coord.comp_continuous
        (H.toFun.continuous.comp ((hpath.comp continuous_fst).prodMk continuous_snd)) fun w => ?_)
      change (orientedUniversalTwist k).projection (H.toFun (path w.1, w.2)) ∈ c.baseSet
      have e : (orientedUniversalTwist k).projection (H.toFun (path w.1, w.2)) =
          H.base (path w.1) := H.projection _ _
      rw [e]
      exact hmem _
    have hinj (u) : Function.Injective fun v => (c.coord (H.toFun (path u, v))).2 := by
      intro v w e
      have htot (v) : H.toFun (path u, v) ∈ c.totalSet := by
        have e : (orientedUniversalTwist k).projection (H.toFun (path u, v)) = H.base (path u) :=
          H.projection _ _
        change (orientedUniversalTwist k).projection (H.toFun (path u, v)) ∈ c.baseSet
        rw [e]
        exact hmem _
      refine H.injective (path u) ?_
      change H.toFun (path u, v) = H.toFun (path u, w)
      have e' : c.coord (H.toFun (path u, v)) = c.coord (H.toFun (path u, w)) := by
        refine Prod.ext ?_ e
        rw [c.coord_fst, c.coord_fst]
        exact (H.projection _ _).trans (H.projection _ _).symm
      rw [← c.inverse_coord _ (htot v), ← c.inverse_coord _ (htot w), e']
    have hd := germDegree_eq_of_homotopy one_pos
      (fun w : unitInterval × RealFiber k => (c.coord (H.toFun (path w.1, w.2))).2)
      hGc.continuousOn (fun u => (hinj u).injOn) fun u => (hg u).zero
    change germDegree (fun v => (c.coord (H.toFun (path 0, v))).2) =
      germDegree (fun v => (c.coord (H.toFun (path 1, v))).2) at hd
    rw [h0', h1'] at hd
    refine propext ((fiberPositive_iff c hc (hsub (mem_ball_self hδ) |> fun _ => h1' ▸ hmem 1)
      (isZeroFrame_frame H t)).trans (Iff.trans ?_
        (fiberPositive_iff c hc hb (isZeroFrame_frame H t₀)).symm))
    rw [hd]
  exact (hloc.apply_eq_of_isPreconnected isPreconnected_univ (mem_univ t) (mem_univ 0)).symm ▸ h0

structure MicrobundleOrientation {X E : Type*} [TopologicalSpace X] [TopologicalSpace E]
    (ξ : TopologicalMicrobundle X E (RealFiber k)) where
  Index : Type
  chart : Index → OpenPartialHomeomorph E (X × RealFiber k)
  projection : ∀ i, ∀ z ∈ (chart i).source, (chart i z).1 = ξ.projection z
  zero : ∀ i x, ξ.sectionMap x ∈ (chart i).source → chart i (ξ.sectionMap x) = (x, 0)
  cover : ∀ x, ∃ i, ξ.sectionMap x ∈ (chart i).source
  compatible : ∀ i j x, ξ.sectionMap x ∈ (chart i).source → ξ.sectionMap x ∈ (chart j).source →
    germDegree (fun v => (chart j ((chart i).symm (x, v))).2) = 1

namespace MicrobundleOrientation

variable {X E : Type*} [TopologicalSpace X] [TopologicalSpace E]
  {ξ : TopologicalMicrobundle X E (RealFiber k)} (O : MicrobundleOrientation ξ)

def Positive (x : X) (s : RealFiber k → E) : Prop :=
  ∀ i, ξ.sectionMap x ∈ (O.chart i).source → germDegree (fun v => (O.chart i (s v)).2) = 1

theorem exists_ball (i : O.Index) {x : X} {s : RealFiber k → E} (hs : IsFiberFrame ξ x s)
    (hx : ξ.sectionMap x ∈ (O.chart i).source) :
    ∃ r : ℝ, 0 < r ∧ (∀ v ∈ closedBall (0 : RealFiber k) r, s v ∈ (O.chart i).source) ∧
      ContinuousOn (fun v => (O.chart i (s v)).2) (closedBall 0 r) ∧
      InjOn (fun v => (O.chart i (s v)).2) (closedBall 0 r) := by
  have h : s ⁻¹' (O.chart i).source ∈ 𝓝 0 :=
    ((O.chart i).open_source.preimage hs.continuous).mem_nhds (by
      rw [mem_preimage, hs.zero]
      exact hx)
  obtain ⟨r, hr, hsub⟩ := nhds_basis_closedBall.mem_iff.mp h
  refine ⟨r, hr, hsub, continuous_snd.comp_continuousOn
    ((O.chart i).continuousOn.comp hs.continuous.continuousOn hsub), fun v hv w hw e => ?_⟩
  have e' : O.chart i (s v) = O.chart i (s w) := by
    refine Prod.ext ?_ e
    rw [O.projection i _ (hsub hv), O.projection i _ (hsub hw), hs.projection, hs.projection]
  exact hs.injective ((O.chart i).injOn (hsub hv) (hsub hw) e')

theorem germ (i : O.Index) {x : X} {s : RealFiber k → E} (hs : IsFiberFrame ξ x s)
    (hx : ξ.sectionMap x ∈ (O.chart i).source) :
    IsEmbeddingGerm fun v => (O.chart i (s v)).2 := by
  obtain ⟨r, hr, -, hc, hi⟩ := O.exists_ball i hs hx
  refine ⟨?_, r, hr, hc, hi⟩
  change (O.chart i (s 0)).2 = 0
  rw [hs.zero, O.zero i x hx]

theorem positive_iff (i : O.Index) {x : X} {s : RealFiber k → E} (hs : IsFiberFrame ξ x s)
    (hx : ξ.sectionMap x ∈ (O.chart i).source) :
    O.Positive x s ↔ germDegree (fun v => (O.chart i (s v)).2) = 1 := by
  refine ⟨fun h => h i hx, fun h j hj => ?_⟩
  set T : RealFiber k → RealFiber k := fun v => (O.chart j ((O.chart i).symm (x, v))).2
  have hx0 : (x, (0 : RealFiber k)) ∈ (O.chart i).target := by
    rw [← O.zero i x hx]
    exact (O.chart i).map_source hx
  have hsymm : (O.chart i).symm (x, 0) = ξ.sectionMap x := by
    rw [← O.zero i x hx]
    exact (O.chart i).left_inv hx
  have hT : IsEmbeddingGerm T := by
    have hframe : ∀ᶠ v in 𝓝 (0 : RealFiber k), (x, v) ∈ (O.chart i).target ∧
        (O.chart i).symm (x, v) ∈ (O.chart j).source := by
      have hpair : Continuous fun v : RealFiber k => (x, v) :=
        continuous_const.prodMk continuous_id
      have h1 : ∀ᶠ v in 𝓝 (0 : RealFiber k), (x, v) ∈ (O.chart i).target :=
        hpair.continuousAt.preimage_mem_nhds ((O.chart i).open_target.mem_nhds hx0)
      have h2 : ContinuousAt (fun v : RealFiber k => (O.chart i).symm (x, v)) 0 :=
        ((O.chart i).continuousAt_symm hx0).comp hpair.continuousAt
      have h3 : ∀ᶠ v in 𝓝 (0 : RealFiber k), (O.chart i).symm (x, v) ∈ (O.chart j).source :=
        h2.preimage_mem_nhds ((O.chart j).open_source.mem_nhds (by rwa [hsymm]))
      exact h1.and h3
    obtain ⟨r, hr, hsub⟩ := nhds_basis_closedBall.eventually_iff.mp hframe
    have hproj (v) (hv : v ∈ closedBall (0 : RealFiber k) r) :
        ξ.projection ((O.chart i).symm (x, v)) = x := by
      rw [← O.projection i _ ((O.chart i).map_target (hsub hv).1),
        (O.chart i).right_inv (hsub hv).1]
    refine ⟨?_, r, hr, ?_, fun v hv w hw e => ?_⟩
    · change (O.chart j ((O.chart i).symm (x, 0))).2 = 0
      rw [hsymm, O.zero j x hj]
    · refine continuous_snd.comp_continuousOn ((O.chart j).continuousOn.comp
        ((O.chart i).continuousOn_symm.comp (continuous_const.prodMk continuous_id).continuousOn
          fun v hv => (hsub hv).1) fun v hv => (hsub hv).2)
    · have e' : O.chart j ((O.chart i).symm (x, v)) = O.chart j ((O.chart i).symm (x, w)) := by
        refine Prod.ext ?_ e
        rw [O.projection j _ (hsub hv).2, O.projection j _ (hsub hw).2, hproj v hv, hproj w hw]
      have e'' := (O.chart j).injOn (hsub hv).2 (hsub hw).2 e'
      have e3 := congrArg (O.chart i) e''
      rw [(O.chart i).right_inv (hsub hv).1, (O.chart i).right_inv (hsub hw).1] at e3
      exact congrArg Prod.snd e3
  have hi := O.germ i hs hx
  have he : (fun v => (O.chart j (s v)).2) =ᶠ[𝓝 0] T ∘ fun v => (O.chart i (s v)).2 := by
    obtain ⟨r, hr, hsub, -, -⟩ := O.exists_ball i hs hx
    filter_upwards [closedBall_mem_nhds (0 : RealFiber k) hr] with v hv
    have e : (x, (O.chart i (s v)).2) = O.chart i (s v) :=
      Prod.ext ((O.projection i _ (hsub v hv)).trans (hs.projection v)).symm rfl
    change _ = (O.chart j ((O.chart i).symm (x, (O.chart i (s v)).2))).2
    rw [e, (O.chart i).left_inv (hsub v hv)]
  rw [germDegree_congr (O.germ j hs hj).isPunctureGerm he, hT.degree_comp hi,
    O.compatible i j x hx hj, h, one_mul]

theorem positive_homotopy (x : unitInterval → X) (τ : C(unitInterval × RealFiber k, E))
    (hτ : ∀ t, IsFiberFrame ξ (x t) fun v => τ (t, v))
    (h0 : O.Positive (x 0) fun v => τ (0, v)) (t : unitInterval) :
    O.Positive (x t) fun v => τ (t, v) := by
  have hloc : IsLocallyConstant fun t => O.Positive (x t) fun v => τ (t, v) := by
    refine (IsLocallyConstant.iff_eventually_eq _).mpr fun t₀ => ?_
    obtain ⟨i, hi⟩ := O.cover (x t₀)
    have hopen : IsOpen (τ ⁻¹' (O.chart i).source) :=
      (O.chart i).open_source.preimage τ.continuous
    have h00 : (t₀, (0 : RealFiber k)) ∈ τ ⁻¹' (O.chart i).source := by
      have e : τ (t₀, 0) = ξ.sectionMap (x t₀) := (hτ t₀).zero
      rw [mem_preimage, e]
      exact hi
    obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.mp hopen _ h00
    have hr : 0 < δ / 2 := half_pos hδ
    have hmem (u : unitInterval) (hu : dist u t₀ < δ) (v : RealFiber k)
        (hv : v ∈ closedBall (0 : RealFiber k) (δ / 2)) : τ (u, v) ∈ (O.chart i).source := by
      refine hsub (a := (u, v)) ?_
      rw [Metric.mem_ball, Prod.dist_eq]
      exact max_lt hu (lt_of_le_of_lt hv (half_lt_self hδ))
    filter_upwards [ball_mem_nhds t₀ hδ] with t ht
    let path (u : unitInterval) : unitInterval :=
      ⟨(1 - u.1) * t₀.1 + u.1 * t.1,
        (convex_Icc (0 : ℝ) 1) t₀.2 t.2 (sub_nonneg.mpr u.2.2) u.2.1 (sub_add_cancel 1 u.1)⟩
    have hpath : Continuous path := Continuous.subtype_mk (by fun_prop) _
    have hdist (u) : dist (path u) t₀ < δ := by
      have h1 : |t.1 - t₀.1| < δ := by
        rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq] at ht
        exact ht
      rw [Subtype.dist_eq, Real.dist_eq]
      have e : (path u).1 - t₀.1 = u.1 * (t.1 - t₀.1) := by
        change (1 - u.1) * t₀.1 + u.1 * t.1 - t₀.1 = _
        ring
      rw [e, abs_mul, abs_of_nonneg u.2.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) u.2.2).trans_lt h1
    have h0' : path 0 = t₀ := Subtype.ext (by simp [path])
    have h1' : path 1 = t := Subtype.ext (by simp [path])
    have hsec (u) : ξ.sectionMap (x (path u)) ∈ (O.chart i).source := by
      have e : τ (path u, 0) = ξ.sectionMap (x (path u)) := (hτ _).zero
      rw [← e]
      exact hmem _ (hdist u) 0 (mem_closedBall_self hr.le)
    have hd := germDegree_eq_of_homotopy hr
      (fun w : unitInterval × RealFiber k => (O.chart i (τ (path w.1, w.2))).2)
      (by
        refine continuous_snd.comp_continuousOn ((O.chart i).continuousOn.comp
          (τ.continuous.comp ((hpath.comp continuous_fst).prodMk continuous_snd)).continuousOn
          fun w hw => hmem _ (hdist _) _ hw.2))
      (fun u v hv w hw e => by
        have e' : O.chart i (τ (path u, v)) = O.chart i (τ (path u, w)) := by
          refine Prod.ext ?_ e
          rw [O.projection i _ (hmem _ (hdist u) v hv), O.projection i _ (hmem _ (hdist u) w hw)]
          exact ((hτ _).projection v).trans ((hτ _).projection w).symm
        exact (hτ (path u)).injective
          ((O.chart i).injOn (hmem _ (hdist u) v hv) (hmem _ (hdist u) w hw) e'))
      (fun u => (O.germ i (hτ (path u)) (hsec u)).zero)
    change germDegree (fun v => (O.chart i (τ (path 0, v))).2) =
      germDegree (fun v => (O.chart i (τ (path 1, v))).2) at hd
    rw [h0', h1'] at hd
    refine propext ((O.positive_iff i (hτ t) (h1' ▸ hsec 1)).trans
      (Iff.trans ?_ (O.positive_iff i (hτ t₀) hi).symm))
    rw [hd]
  exact (hloc.apply_eq_of_isPreconnected isPreconnected_univ (mem_univ t) (mem_univ 0)).symm ▸ h0

theorem exists_adjust {x : X} {s : RealFiber k → E} (hs : IsFiberFrame ξ x s) :
    ∃ σ : RealFiber k ≃ₜ RealFiber k, σ 0 = 0 ∧ O.Positive x (s ∘ σ) := by
  obtain ⟨i, hi⟩ := O.cover x
  set g : RealFiber k → RealFiber k := fun v => (O.chart i (s v)).2 with hgdef
  have hg : IsEmbeddingGerm g := O.germ i hs hi
  obtain ⟨e, he0, he⟩ := hg.exists_openPartialHomeomorph
  have he00 : e 0 = 0 := by
    rw [he]
    exact hg.zero
  have h0t : (0 : RealFiber k) ∈ e.target := he00 ▸ e.map_source he0
  have hs0 : e.symm 0 = 0 := by
    conv_lhs => rw [← he00]
    exact e.left_inv he0
  obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.mp e.open_target 0 h0t
  have hmem (v : RealFiber k) : compression ε 1 v ∈ e.target := by
    refine hsub ?_
    rw [Metric.mem_ball, dist_zero_right]
    exact norm_compression_one_lt hε v
  have hcc : Continuous fun v : RealFiber k => compression ε 1 v :=
    continuous_compression hε continuous_const continuous_id
  have hci : Function.Injective fun v : RealFiber k => compression ε 1 v :=
    injective_compression hε ⟨zero_le_one, le_rfl⟩
  have hc0 : compression ε 1 (0 : RealFiber k) = 0 := smul_zero _
  let f : RealFiber k → RealFiber k := fun v => e.symm (compression ε 1 v)
  have hfc : Continuous f := e.continuousOn_symm.comp_continuous hcc hmem
  have hfi : Function.Injective f := fun v w h => hci (e.symm.injOn (hmem v) (hmem w) h)
  have hf0 : f 0 = 0 := by
    change e.symm (compression ε 1 0) = 0
    rw [hc0, hs0]
  obtain ⟨σ, hσ0, hσ⟩ := exists_homeomorph_eventuallyEq_of_injective hfc hfi hf0
  have hframe : IsFiberFrame ξ x (s ∘ σ) :=
    ⟨hs.continuous.comp σ.continuous, fun v => hs.projection _, by
      change s (σ 0) = _
      rw [hσ0]
      exact hs.zero, hs.injective.comp σ.injective⟩
  refine ⟨σ, hσ0, (O.positive_iff i hframe hi).mpr ?_⟩
  have hev : (fun v => (O.chart i ((s ∘ σ) v)).2) =ᶠ[𝓝 0] fun v => compression ε 1 v := by
    filter_upwards [hσ] with v hv
    change (O.chart i (s (σ v))).2 = _
    rw [hv]
    change g (e.symm (compression ε 1 v)) = _
    rw [← he]
    exact e.right_inv (hmem v)
  rw [germDegree_congr (O.germ i hframe hi).isPunctureGerm hev, germDegree_compression hε]

def frameOrientation : FrameOrientation (orientedUniversalTwist k).universalMicrobundle ξ where
  source := O.Positive
  target := FiberPositive
  target_homotopy := fiberPositive_homotopy
  source_homotopy x τ hτ h0 t := O.positive_homotopy x τ hτ h0 t
  source_adjust x s hs := O.exists_adjust hs
  transport x b s s' g hs hs' h h' hr hg hgp hg0 hgi hgt := by
    obtain ⟨i, hi⟩ := O.cover x
    have hpre (v) : ∃ w, s' w = s v := hr (mem_range_self v)
    choose φ hφ using hpre
    have hφ0 : φ 0 = 0 := hs'.injective ((hφ 0).trans (hs.zero.trans hs'.zero.symm))
    have hφi : Function.Injective φ := fun v w e => hs.injective (by rw [← hφ v, ← hφ w, e])
    set g₀ : RealFiber k → RealFiber k := fun v => (O.chart i (s v)).2
    set g₁ : RealFiber k → RealFiber k := fun v => (O.chart i (s' v)).2
    have hg₀ : IsEmbeddingGerm g₀ := O.germ i hs hi
    have hg₁ : IsEmbeddingGerm g₁ := O.germ i hs' hi
    obtain ⟨r, hr', hsub, hc₁, hi₁⟩ := O.exists_ball i hs' hi
    obtain ⟨r₀, hr₀, hsub₀, -, -⟩ := O.exists_ball i hs hi
    obtain ⟨e, he0, he⟩ := hg₁.exists_openPartialHomeomorph
    have he00 : e 0 = 0 := by
      rw [he]
      exact hg₁.zero
    let e' := e.restr (ball 0 r)
    have he' : e'.source = e.source ∩ ball 0 r := e.restr_source' _ isOpen_ball
    have he'0 : (0 : RealFiber k) ∈ e'.source := by
      rw [he']
      exact ⟨he0, mem_ball_self hr'⟩
    have h0t : (0 : RealFiber k) ∈ e'.target := by
      have h := e'.map_source he'0
      change e 0 ∈ e'.target at h
      rwa [he00] at h
    have hsymm0 : e'.symm 0 = 0 := by
      have h := e'.left_inv he'0
      change e'.symm (e 0) = 0 at h
      rwa [he00] at h
    have hev : φ =ᶠ[𝓝 0] e'.symm ∘ g₀ := by
      have h1 : ∀ᶠ v in 𝓝 (0 : RealFiber k), g₀ v ∈ e'.target :=
        hg₀.continuousAt.preimage_mem_nhds
          (e'.open_target.mem_nhds (by rwa [hg₀.zero]))
      filter_upwards [h1, closedBall_mem_nhds (0 : RealFiber k) hr₀] with v hv hv₀
      have hw := e'.map_target hv
      rw [he'] at hw
      set w := e'.symm (g₀ v) with hwdef
      have hgw : g₁ w = g₀ v := by
        rw [← he]
        exact e'.right_inv hv
      have hws : s' w ∈ (O.chart i).source := hsub w (ball_subset_closedBall hw.2)
      have e1 : O.chart i (s' w) = O.chart i (s v) := by
        refine Prod.ext ?_ hgw
        rw [O.projection i _ hws, O.projection i _ (hsub₀ v hv₀), hs.projection, hs'.projection]
      have e2 : s' w = s v := (O.chart i).injOn hws (hsub₀ v hv₀) e1
      exact hs'.injective ((hφ v).trans e2.symm)
    have hsymm : IsEmbeddingGerm e'.symm := by
      obtain ⟨δ, hδ, hδs⟩ := nhds_basis_closedBall.mem_iff.mp (e'.open_target.mem_nhds h0t)
      exact ⟨hsymm0, δ, hδ, e'.continuousOn_symm.mono hδs, e'.symm.injOn.mono hδs⟩
    have hφg : IsEmbeddingGerm φ := by
      refine ⟨hφ0, ?_⟩
      obtain ⟨ρ, hρ, hc⟩ := (hsymm.comp hg₀).exists_ball
      obtain ⟨δ, hδ, hsubev⟩ := nhds_basis_closedBall.eventually_iff.mp hev
      have h1 : closedBall (0 : RealFiber k) (min ρ δ) ⊆ closedBall 0 ρ :=
        closedBall_subset_closedBall (min_le_left _ _)
      have h2 : EqOn φ (e'.symm ∘ g₀) (closedBall 0 (min ρ δ)) := fun v hv =>
        hsubev (closedBall_subset_closedBall (min_le_right _ _) hv)
      exact ⟨min ρ δ, lt_min hρ hδ, (hc.1.mono h1).congr h2, hφi.injOn⟩
    have hφd : germDegree φ = 1 := by
      have e1 : g₀ = g₁ ∘ φ := funext fun v => by
        change (O.chart i (s v)).2 = (O.chart i (s' (φ v))).2
        rw [hφ]
      have d := hg₁.degree_comp hφg
      rw [← e1] at d
      have d0 : germDegree g₀ = 1 := h i hi
      have d1 : germDegree g₁ = 1 := h' i hi
      rwa [d0, d1, one_mul, eq_comm] at d
    have hcomp : g ∘ s = (g ∘ s') ∘ φ := funext fun v => (congrArg g (hφ v)).symm
    have hz' : IsZeroFrame b (g ∘ s') :=
      ⟨hg.comp_continuous hs'.continuous fun v => mem_range_self v, hgp, hg0, hgi⟩
    have hz : IsZeroFrame b (g ∘ s) := by
      refine ⟨hg.comp_continuous hs.continuous fun v => hr (mem_range_self v), fun v => ?_, ?_,
        hcomp ▸ hgi.comp hφi⟩
      · rw [hcomp]
        exact hz'.projection _
      · rw [hcomp, comp_apply, hφ0]
        exact hz'.zero
    obtain ⟨c, hb, hc⟩ := exists_orientedChart b
    rw [fiberPositive_iff c hc hb hz]
    rw [fiberPositive_iff c hc hb hz'] at hgt
    have e2 : (fun v => (c.coord ((g ∘ s) v)).2) = (fun v => (c.coord ((g ∘ s') v)).2) ∘ φ := by
      rw [hcomp]
      rfl
    rw [e2, (hz'.coordinate_germ c hb).degree_comp hφg, hgt, hφd, one_mul]

end MicrobundleOrientation

def orientedConstantFrame (k : ℕ) :
    MFrame (orientedUniversalTwist k).universalMicrobundle PUnit.{1} :=
  constantFrame (M := singularOrientedFiberHomeomorphisms k) (orientedUniversalTwist k)

theorem framePositive_constantFrame (k : ℕ) :
    FramePositive FiberPositive (orientedConstantFrame k) := by
  intro a
  obtain ⟨c, hb, hc⟩ := exists_orientedChart ((orientedConstantFrame k).base a)
  have hW : c.W ⦋0⦌ basePoint (StdSimplex.single 0) := hb
  rw [fiberPositive_iff c hc hb (isZeroFrame_frame (orientedConstantFrame k) a)]
  have e1 : (fun v => (c.coord ((orientedConstantFrame k).toFun (a, v))).2) =
      c.F ⦋0⦌ basePoint (StdSimplex.single 0) := by
    funext v
    exact congrArg Prod.snd (c.coord_point _ _ _ v hW)
  rw [e1]
  exact hc _ _ _ hW

theorem sphereTrivial_orientedUniversalMicrobundle (k : ℕ) :
    SphereTrivial (orientedUniversalTwist k).universalMicrobundle FiberPositive := by
  let ι : singularOrientedFiberHomeomorphisms k ⟶ singularFiberHomeomorphisms (RealFiber k) :=
    { app := fun n => MonCat.ofHom (orientationPreservingGroup (SimplexWeight n.unop) k).subtype
      naturality := fun _ _ _ => rfl }
  refine sphereTrivial_of_twist ι (orientedUniversalTwist k) (fun _ _ => rfl)
    (fun _ _ _ h => Subtype.val_injective h) (fun m a => ?_) _ fiberPositive_homotopy
    (framePositive_constantFrame k) fun m y f hf => ?_
  · exact Group.isUnit (show orientationPreservingGroup (SimplexWeight m.unop) k from a)
  · have hfg : f ∈ orientationPreservingGroup (SimplexWeight m) k := by
      intro t
      have hd : germDegree (fiberAt f t) = 1 :=
        hf t m y t rfl (fiberAt f t) fun _ => rfl
      exact preservesLocalOrientation_of_germDegree _ (fiberAt_zero f t) hd
    exact ⟨toUnits (G := orientationPreservingGroup (SimplexWeight m) k) ⟨f, hfg⟩, rfl⟩

theorem exists_classifyingMap_orientedUniversalTopologicalMicrobundle (k : ℕ) {X E : Type}
    [TopologicalSpace X] [TopologicalSpace E]
    (ξ : TopologicalMicrobundle X E (RealFiber k)) (O : MicrobundleOrientation ξ)
    (hX : IsEuclideanNeighborhoodRetract X)
    (C U : Set X) (hC : IsClosed C) (hU : IsOpen U) (hCU : C ⊆ U) (φ₀ : C(U, OrientedBase k))
    (f₀ : MicrobundleMap (ξ.restrict U) (orientedUniversalTwist k).universalMicrobundle φ₀)
    (hf₀ : ∀ (x : U) (s : RealFiber k → ξ.projection ⁻¹' U), (∀ v, s v ∈ f₀.domain) →
      IsFiberFrame ξ x.1 (fun v => (s v).1) → O.Positive x.1 (fun v => (s v).1) →
        FiberPositive (φ₀ x) (f₀.toFun ∘ s)) :
    ∃ (φ : C(X, OrientedBase k))
      (f : MicrobundleMap ξ (orientedUniversalTwist k).universalMicrobundle φ) (W : Set E),
      (IsOpen W ∧ ξ.sectionMap '' C ⊆ W ∧ ∀ z ∈ W, ∃ h : ξ.projection z ∈ U,
        z ∈ f.domain ∧ (⟨z, h⟩ : ξ.projection ⁻¹' U) ∈ f₀.domain ∧
          f.toFun z = f₀.toFun ⟨z, h⟩) ∧
      ∀ (x : X) (s : RealFiber k → E), (∀ v, s v ∈ f.domain) → IsFiberFrame ξ x s →
        O.Positive x s → FiberPositive (φ x) (f.toFun ∘ s) :=
  exists_classifyingMap_of_sphereTrivial
    (isFiberBundle_universalMicrobundle (orientedUniversalTwist k)) ξ O.frameOrientation
    (sphereTrivial_orientedUniversalMicrobundle k)
    ⟨orientedConstantFrame k, framePositive_constantFrame k⟩
    hX C U hC hU hCU φ₀ f₀ hf₀

end Novikov
