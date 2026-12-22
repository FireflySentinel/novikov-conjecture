module

public import Novikov.SmoothStructure.Handle.Inverse
public import Novikov.SmoothStructure.Product.Calculus
public import Novikov.SmoothStructure.Collar.Retraction
public import Novikov.SmoothStructure.Handle.Fibre
public import OAI.GeometricTopology.InvarianceOfDomain.Embeddings
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section

noncomputable section

open Set Function Topology TopologicalSpace Filter Metric
open scoped Manifold ContDiff

namespace Novikov

structure Faces (ι : Type*) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  coord : ι → E →L[ℝ] ℝ
  axis : ι → E
  self : ∀ i, coord i (axis i) = 1
  other : ∀ i j, i ≠ j → coord i (axis j) = 0

namespace Faces

variable {ι E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

def corner (A : Faces ι E) (S : Finset ι) : Set E := {v | ∀ i ∈ S, 0 ≤ A.coord i v}

def fold (A : Faces ι E) (S : Finset ι) (v : E) : E :=
  v + ∑ i ∈ S, (|A.coord i v| - A.coord i v) • A.axis i

theorem coord_sum (A : Faces ι E) (S : Finset ι) (c : ι → ℝ) {i : ι} (hi : i ∈ S) :
    A.coord i (∑ j ∈ S, c j • A.axis j) = c i := by
  rw [map_sum, Finset.sum_eq_single i]
  · rw [map_smul, A.self, smul_eq_mul, mul_one]
  · intro j _ hj
    rw [map_smul, A.other i j hj.symm, smul_zero]
  · exact fun h => (h hi).elim

theorem coord_fold (A : Faces ι E) (S : Finset ι) (v : E) {i : ι} (hi : i ∈ S) :
    A.coord i (A.fold S v) = |A.coord i v| := by
  rw [fold, map_add, A.coord_sum S _ hi]
  ring

theorem fold_mem (A : Faces ι E) (S : Finset ι) (v : E) : A.fold S v ∈ A.corner S :=
  fun i hi => by
    rw [A.coord_fold S v hi]
    exact abs_nonneg _

theorem fold_of_mem (A : Faces ι E) (S : Finset ι) {v : E} (h : v ∈ A.corner S) :
    A.fold S v = v := by
  rw [fold, Finset.sum_eq_zero, add_zero]
  intro i hi
  rw [abs_of_nonneg (h i hi), sub_self, zero_smul]

theorem continuous_fold (A : Faces ι E) (S : Finset ι) : Continuous (A.fold S) :=
  continuous_id.add (continuous_finsetSum _ fun i _ =>
    ((A.coord i).continuous.abs.sub (A.coord i).continuous).smul continuous_const)

theorem isOpen_fold_preimage (A : Faces ι E) (S : Finset ι) {O : Set E} (hO : IsOpen O) :
    IsOpen (A.fold S ⁻¹' O) := hO.preimage (A.continuous_fold S)

theorem image_mem_nhdsWithin [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] (A : Faces ι E)
    (B : Faces ι F) (d : Module.finrank ℝ E = Module.finrank ℝ F) (S : Finset ι)
    (f : E → F) {O : Set E} (hO : IsOpen O) {v₀ : E} (h0 : v₀ ∈ O)
    (z0 : ∀ i ∈ S, A.coord i v₀ = 0)
    (fc : ContinuousOn f (O ∩ A.corner S)) (fi : InjOn f (O ∩ A.corner S))
    (faces : ∀ v ∈ O ∩ A.corner S, ∀ i ∈ S, 0 ≤ B.coord i (f v) ∧
      (B.coord i (f v) = 0 ↔ A.coord i v = 0)) :
    f '' (O ∩ A.corner S) ∈ 𝓝[B.corner S] (f v₀) := by
  classical
  set W : Set E := O ∩ A.fold S ⁻¹' O with hW
  have Wo : IsOpen W := hO.inter (A.isOpen_fold_preimage S hO)
  have v0c : v₀ ∈ A.corner S := fun i hi => (z0 i hi).ge
  have v0W : v₀ ∈ W := ⟨h0, by rwa [mem_preimage, A.fold_of_mem S v0c]⟩
  have inO : ∀ v ∈ W, A.fold S v ∈ O ∩ A.corner S := fun v hv => ⟨hv.2, A.fold_mem S v⟩
  set sg : ι → E → ℝ := fun i v => if A.coord i v < 0 then
    -(B.coord i (f (A.fold S v))) else B.coord i (f (A.fold S v)) with hsg
  set g : E → F := fun v => f (A.fold S v)
    + ∑ i ∈ S, (sg i v - B.coord i (f (A.fold S v))) • B.axis i with hg
  have gc : ∀ v, ∀ i ∈ S, B.coord i (g v) = sg i v := by
    intro v i hi
    change B.coord i (f (A.fold S v) + _) = _
    rw [map_add, B.coord_sum S _ hi]
    ring
  have base : ContinuousOn (fun v => f (A.fold S v)) W :=
    fc.comp (A.continuous_fold S).continuousOn inO
  have sc : ∀ i ∈ S, ContinuousOn (sg i) W := by
    intro i hi
    have c : ContinuousOn (fun v => B.coord i (f (A.fold S v))) W :=
      (B.coord i).continuous.comp_continuousOn base
    refine ContinuousOn.if (fun v hv => ?_) (c.neg.mono inter_subset_left)
      (c.mono inter_subset_left)
    have zero : A.coord i v = 0 :=
      frontier_lt_subset_eq (A.coord i).continuous continuous_const hv.2
    have : B.coord i (f (A.fold S v)) = 0 := by
      refine ((faces _ (inO v hv.1) i hi).2).2 ?_
      rw [A.coord_fold S v hi, zero, abs_zero]
    simp only [this, neg_zero]
  have gcont : ContinuousOn g W := by
    refine base.add (continuousOn_finsetSum _ fun i hi => ?_)
    exact ((sc i hi).sub ((B.coord i).continuous.comp_continuousOn base)).smul continuousOn_const
  have recover : ∀ v ∈ W, f (A.fold S v) = B.fold S (g v) := by
    intro v hv
    have abs_sg : ∀ i ∈ S, |sg i v| = B.coord i (f (A.fold S v)) := by
      intro i hi
      have n := (faces _ (inO v hv) i hi).1
      simp only [hsg]
      split_ifs
      · rw [abs_neg, abs_of_nonneg n]
      · rw [abs_of_nonneg n]
    rw [show B.fold S (g v)
      = g v + ∑ i ∈ S, (|B.coord i (g v)| - B.coord i (g v)) • B.axis i from rfl]
    have : ∑ i ∈ S, (|B.coord i (g v)| - B.coord i (g v)) • B.axis i
        = -∑ i ∈ S, (sg i v - B.coord i (f (A.fold S v))) • B.axis i := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [gc v i hi, abs_sg i hi, ← neg_smul, neg_sub]
    rw [this]
    change _ = f (A.fold S v) + _ + _
    rw [add_neg_cancel_right]
  have neg_iff : ∀ v ∈ W, ∀ i ∈ S, (B.coord i (g v) < 0 ↔ A.coord i v < 0) := by
    intro v hv i hi
    have n := faces _ (inO v hv) i hi
    rw [gc v i hi]
    simp only [hsg]
    split_ifs with h
    · have : B.coord i (f (A.fold S v)) ≠ 0 := by
        rw [Ne, n.2, A.coord_fold S v hi, abs_eq_zero]
        exact h.ne
      exact ⟨fun _ => h, fun _ => neg_neg_of_pos (lt_of_le_of_ne n.1 this.symm)⟩
    · exact ⟨fun k => absurd n.1 (not_le.2 k), fun k => (h k).elim⟩
  have gi : InjOn g W := by
    intro v hv w hw e
    have e1 : f (A.fold S v) = f (A.fold S w) := by rw [recover v hv, recover w hw, e]
    have e2 := fi (inO v hv) (inO w hw) e1
    have e3 : ∀ i ∈ S, A.coord i v = A.coord i w := by
      intro i hi
      have a : |A.coord i v| = |A.coord i w| := by
        rw [← A.coord_fold S v hi, ← A.coord_fold S w hi, e2]
      have s : A.coord i v < 0 ↔ A.coord i w < 0 := by
        rw [← neg_iff v hv i hi, ← neg_iff w hw i hi, e]
      rcases lt_or_ge (A.coord i v) 0 with h | h
      · rw [abs_of_neg h, abs_of_neg (s.1 h), neg_inj] at a
        exact a
      · have h' : 0 ≤ A.coord i w := not_lt.1 fun k => absurd (s.2 k) (not_lt.2 h)
        rwa [abs_of_nonneg h, abs_of_nonneg h'] at a
    have k : ∑ i ∈ S, (|A.coord i v| - A.coord i v) • A.axis i
        = ∑ i ∈ S, (|A.coord i w| - A.coord i w) • A.axis i :=
      Finset.sum_congr rfl fun i hi => by rw [e3 i hi]
    rw [Faces.fold, Faces.fold, k] at e2
    exact add_right_cancel e2
  have o := OAI.GeometricTopology.InvarianceOfDomain.open_eqdim d gcont gi Wo
  have g0 : g v₀ = f v₀ := by
    have a : A.fold S v₀ = v₀ := A.fold_of_mem S v0c
    change f (A.fold S v₀) + _ = _
    rw [a, Finset.sum_eq_zero, add_zero]
    intro i hi
    have : B.coord i (f v₀) = 0 := (faces v₀ ⟨h0, v0c⟩ i hi).2.2 (z0 i hi)
    have s : sg i v₀ = 0 := by
      simp only [hsg, a, this, neg_zero, ite_self]
    rw [s, this, sub_zero, zero_smul]
  have m : g '' W ∈ 𝓝 (f v₀) := g0 ▸ o.mem_nhds (mem_image_of_mem _ v0W)
  refine mem_of_superset (inter_mem_nhdsWithin (B.corner S) m) ?_
  rintro y ⟨yc, v, hv, rfl⟩
  have vc : v ∈ A.corner S := fun i hi => by
    by_contra h
    exact absurd ((neg_iff v hv i hi).2 (not_le.1 h)) (not_lt.2 (yc i hi))
  have a : A.fold S v = v := A.fold_of_mem S vc
  have b : g v = f v := by
    have k := recover v hv
    rw [a, B.fold_of_mem S yc] at k
    exact k.symm
  exact ⟨v, ⟨hv.1, vc⟩, b.symm⟩

end Faces

theorem exists_injOn_of_fderivWithin {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {K : Set E}
    (hK : Convex ℝ K) (hu : UniqueDiffOn ℝ K) (hf : ContDiffOn ℝ ∞ f K) {v₀ : E} (h0 : v₀ ∈ K)
    (hd : Injective (fderivWithin ℝ f K v₀)) :
    ∃ r > 0, InjOn f (ball v₀ r ∩ K) := by
  set L := fderivWithin ℝ f K v₀ with hL
  obtain ⟨c, c0, hc⟩ := LinearMap.exists_antilipschitzWith (L : E →ₗ[ℝ] F)
    (LinearMap.ker_eq_bot.2 hd)
  have dc : ContinuousOn (fderivWithin ℝ f K) K := hf.continuousOn_fderivWithin hu (by simp)
  have half : (0 : ℝ) < (c : ℝ)⁻¹ / 2 := half_pos (inv_pos.2 c0)
  obtain ⟨r, r0, sub⟩ := Metric.continuousWithinAt_iff.1 (dc v₀ h0) _ half
  refine ⟨r, r0, fun a ha b hb e => ?_⟩
  have S : Convex ℝ (ball v₀ r ∩ K) := (convex_ball v₀ r).inter hK
  have lip : LipschitzOnWith (Real.toNNReal ((c : ℝ)⁻¹ / 2)) (fun x => f x - L x)
      (ball v₀ r ∩ K) := by
    refine S.lipschitzOnWith_of_nnnorm_hasFDerivWithin_le
      (f' := fun x => fderivWithin ℝ f K x - L) (fun x hx => ?_) fun x hx => ?_
    · exact (((hf x hx.2).differentiableWithinAt (by simp)).hasFDerivWithinAt.mono
        inter_subset_right).sub L.hasFDerivAt.hasFDerivWithinAt
    · rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal _ half.le, ← dist_eq_norm]
      exact (sub hx.2 (mem_ball.1 hx.1)).le
  have k := lip.dist_le_mul a ha b hb
  have k2 := hc.le_mul_dist a b
  rw [Real.coe_toNNReal _ half.le, dist_eq_norm] at k
  have e' : (f a - L a) - (f b - L b) = -(L a - L b) := by
    rw [e]
    abel
  rw [e', norm_neg, ← dist_eq_norm] at k
  change dist a b ≤ c * dist (L a) (L b) at k2
  have c0' : (0 : ℝ) < c := c0
  have k3 : dist a b ≤ c * ((c : ℝ)⁻¹ / 2 * dist a b) :=
    k2.trans (mul_le_mul_of_nonneg_left k c0'.le)
  have e2 : (c : ℝ) * ((c : ℝ)⁻¹ / 2 * dist a b) = dist a b / 2 := by
    have := c0'.ne'
    field_simp
  rw [e2] at k3
  have : dist a b ≤ 0 := by linarith
  exact dist_le_zero.1 this

namespace DiffStructure

theorem exists_collaring_of_retraction {E H H' : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace H']
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E H'} {X Y : Type*}
    [TopologicalSpace X] [MetricSpace Y] (Θ : DiffStructure I X)
    (η : DiffStructure J (Y × Collaring.Time)) (Φ : X → Y × Collaring.Time) (ζ : Y → X)
    (hζ : Continuous ζ) (h0 : ∀ y, Φ (ζ y) = (y, 0))
    (loc : ∀ y, ∃ V : Set X, IsOpen V ∧ ζ y ∈ V ∧ Θ.SmoothOn η Φ V ∧ InjOn Φ V ∧
      (∀ O ⊆ V, IsOpen O → IsOpen (Φ '' O)) ∧
      ∀ z ∈ V, letI := Θ.chartedSpace; letI := η.chartedSpace; Injective (mfderiv I J Φ z)) :
    ∃ (f : Y × Collaring.Time → X) (U : Set (Y × Collaring.Time)), IsOpen U ∧
      (∀ y, (y, 0) ∈ U) ∧ IsOpenEmbedding (U.domRestrict f) ∧ (∀ y, f (y, 0) = ζ y) ∧
      η.SmoothOn Θ f U ∧ Θ.SmoothOn η Φ (f '' U) ∧ (∀ p ∈ U, Φ (f p) = p) ∧
      IsOpen (f '' U) := by
  classical
  cases isEmpty_or_nonempty X with
  | inl hX =>
    have hY : IsEmpty Y := ⟨fun y => hX.false (ζ y)⟩
    refine ⟨fun p => (hY.false p.1).elim, ∅, isOpen_empty, fun y => (hY.false y).elim, ?_,
      fun y => (hY.false y).elim, ?_, ?_, fun p hp => hp.elim, ?_⟩
    · exact IsOpenEmbedding.of_continuous_injective_isOpenMap
        (continuous_of_const fun a _ => a.2.elim) (fun a _ _ => a.2.elim)
        (fun s _ => by
          have : s = ∅ := eq_empty_of_forall_notMem fun a _ => a.2.elim
          rw [this, image_empty]
          exact isOpen_empty)
    · let _ := η.chartedSpace
      let _ := Θ.chartedSpace
      exact fun x hx => hx.elim
    · let _ := η.chartedSpace
      let _ := Θ.chartedSpace
      exact fun x _ => (hX.false x).elim
    · rw [image_empty]
      exact isOpen_empty
  | inr hX =>
  choose V Vo ζV Vs Vi Vop Vd using loc
  set A : Set X := range ζ with hA
  have emb : IsEmbedding (A.domRestrict Φ) := by
    have c : Continuous (A.domRestrict Φ) := by
      refine continuous_iff_continuousAt.2 fun a => ?_
      obtain ⟨y, hy⟩ := a.2
      have : ContinuousOn Φ (V y) := by
        let _ := Θ.chartedSpace
        let _ := η.chartedSpace
        exact ContMDiffOn.continuousOn (I := I) (I' := J) (n := ∞) (Vs y)
      exact (this.continuousAt ((Vo y).mem_nhds (hy ▸ ζV y))).comp
        continuous_subtype_val.continuousAt
    have back : ∀ a : A, ζ (A.domRestrict Φ a).1 = a.1 := by
      intro a
      obtain ⟨y, hy⟩ := a.2
      change ζ (Φ a.1).1 = a.1
      rw [← hy, h0]
    refine IsEmbedding.of_leftInverse (f := fun p => (⟨ζ p.1, mem_range_self _⟩ : A))
      (g := A.domRestrict Φ) (fun a => Subtype.ext (back a))
      ((hζ.comp continuous_fst).subtype_mk _) c
  have local_open : ∀ a ∈ A, ∃ e : OpenPartialHomeomorph X (Y × Collaring.Time),
      a ∈ e.source ∧ EqOn Φ e e.source := by
    rintro _ ⟨y, rfl⟩
    have c : ContinuousOn Φ (V y) := by
      let _ := Θ.chartedSpace
      let _ := η.chartedSpace
      exact ContMDiffOn.continuousOn (I := I) (I' := J) (n := ∞) (Vs y)
    have : Nonempty X := hX
    refine ⟨OpenPartialHomeomorph.ofContinuousOpenRestrict ((Vi y).toPartialEquiv Φ (V y)) c
      (fun O hO => ?_) (Vo y), ζV y, fun _ _ => rfl⟩
    have e : (V y).domRestrict Φ '' O = Φ '' (Subtype.val '' O) := by
      rw [image_image]
      rfl
    change IsOpen ((V y).domRestrict Φ '' O)
    rw [e]
    refine Vop y _ ?_ ((Vo y).isOpenMap_subtype_val _ hO)
    rintro _ ⟨o, -, rfl⟩
    exact o.2
  let _ : MetricSpace Collaring.Time :=
    inferInstanceAs (MetricSpace {x : EuclideanSpace ℝ (Fin 1) // 0 ≤ x 0})
  obtain ⟨V', V'o, AV', emb'⟩ := Collaring.exists_isOpenEmbedding_nhds
    (Y := Y × Collaring.Time) emb local_open
  set W : Set X := V' ∩ ⋃ y, V y with hW
  have Wo : IsOpen W := V'o.inter (isOpen_iUnion Vo)
  have ζW : ∀ y, ζ y ∈ W := fun y => ⟨AV' (mem_range_self y), mem_iUnion.2 ⟨y, ζV y⟩⟩
  have inj : InjOn Φ W := fun a ha b hb e => by
    have := emb'.injective (a₁ := ⟨a, ha.1⟩) (a₂ := ⟨b, hb.1⟩) e
    exact congrArg Subtype.val this
  have opn : ∀ O ⊆ W, IsOpen O → IsOpen (Φ '' O) := by
    intro O OW Oo
    have e : Φ '' O = V'.domRestrict Φ '' (Subtype.val ⁻¹' O) := by
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨z, hz, rfl⟩
        exact ⟨⟨z, (OW hz).1⟩, hz, rfl⟩
      · rintro _ ⟨z, hz, rfl⟩
        exact ⟨z.1, hz, rfl⟩
    rw [e]
    exact emb'.isOpenMap _ (Oo.preimage continuous_subtype_val)
  set U : Set (Y × Collaring.Time) := Φ '' W with hU
  have Uo : IsOpen U := opn W Subset.rfl Wo
  set f : Y × Collaring.Time → X := invFunOn Φ W with hf
  have left : ∀ z ∈ W, f (Φ z) = z := fun z hz => inj.leftInvOn_invFunOn hz
  have right : ∀ p ∈ U, f p ∈ W ∧ Φ (f p) = p := fun p hp => ⟨invFunOn_mem hp, invFunOn_eq hp⟩
  have fc : ContinuousOn f U := by
    refine (continuousOn_open_iff Uo).2 fun O hO => ?_
    have e : U ∩ f ⁻¹' O = Φ '' (W ∩ O) := by
      refine Subset.antisymm (fun p hp => ?_) ?_
      · have r := right p hp.1
        exact ⟨f p, ⟨r.1, hp.2⟩, r.2⟩
      · rintro _ ⟨z, hz, rfl⟩
        refine ⟨mem_image_of_mem _ hz.1, ?_⟩
        rw [mem_preimage, left z hz.1]
        exact hz.2
    rw [e]
    exact opn _ inter_subset_left (Wo.inter hO)
  have image : f '' U = W := by
    refine Subset.antisymm ?_ fun z hz => ⟨Φ z, mem_image_of_mem _ hz, left z hz⟩
    rintro _ ⟨p, hp, rfl⟩
    exact (right p hp).1
  have Φs : Θ.SmoothOn η Φ W := by
    let _ := Θ.chartedSpace
    let _ := η.chartedSpace
    intro z hz
    obtain ⟨y, hy⟩ := mem_iUnion.1 hz.2
    have k : ContMDiffOn I J ∞ Φ (V y) := Vs y
    exact (k.contMDiffAt ((Vo y).mem_nhds hy)).contMDiffWithinAt
  have dinj : ∀ z ∈ W, letI := Θ.chartedSpace; letI := η.chartedSpace
      Injective (mfderiv I J Φ z) := by
    intro z hz
    obtain ⟨y, hy⟩ := mem_iUnion.1 hz.2
    exact Vd y z hy
  have fs : η.SmoothOn Θ f U := by
    have := Θ.isManifold
    have := η.isManifold
    let _ := Θ.chartedSpace
    let _ := η.chartedSpace
    refine contMDiffOn_of_rightInverse (I := I) (J := J) (f := Φ) (s := W) Wo Uo Φs fc
      (fun p hp => (right p hp).1) (fun p hp => (right p hp).2)
      (fun p hp => dinj _ (right p hp).1) fun p hp => ?_
    have d := dinj _ (right p hp).1
    have k : Injective (show E →L[ℝ] E from mfderiv I J Φ (f p)) := d
    exact LinearMap.surjective_of_injective
      (f := ((show E →L[ℝ] E from mfderiv I J Φ (f p)) : E →ₗ[ℝ] E)) k
  refine ⟨f, U, Uo, fun y => ⟨ζ y, ζW y, h0 y⟩, ?_, fun y => ?_, fs, image.symm ▸ Φs,
    fun p hp => (right p hp).2, image.symm ▸ Wo⟩
  · refine IsOpenEmbedding.of_continuous_injective_isOpenMap fc.domRestrict (fun a b e => ?_)
      fun O hO => ?_
    · refine Subtype.ext ?_
      rw [← (right _ a.2).2, ← (right _ b.2).2]
      exact congrArg Φ e
    · have e : U.domRestrict f '' O = W ∩ Φ ⁻¹' (Subtype.val '' O) := by
        refine Subset.antisymm ?_ fun z hz => ?_
        · rintro _ ⟨p, hp, rfl⟩
          have r := right _ p.2
          exact ⟨r.1, p, hp, r.2.symm⟩
        · obtain ⟨p, hp, e⟩ := hz.2
          exact ⟨p, hp, by
            change f p.1 = z
            rw [e, left z hz.1]⟩
      rw [e]
      have c : ContinuousOn Φ W := by
        let _ := Θ.chartedSpace
        let _ := η.chartedSpace
        exact ContMDiffOn.continuousOn (I := I) (I' := J) (n := ∞) Φs
      exact c.isOpen_inter_preimage Wo (Uo.isOpenMap_subtype_val _ hO)
  · rw [← h0 y, left _ (ζW y)]

end DiffStructure

end Novikov
