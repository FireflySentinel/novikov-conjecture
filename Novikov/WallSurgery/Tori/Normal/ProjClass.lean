module

public import Novikov.SerreClass.Element.PlaneClass

@[expose] public section

noncomputable section

open Matrix Set Function CategoryTheory Opposite Convexity Novikov.PontryaginDef
open scoped Simplicial Topology unitInterval Matrix.Norms.L2Operator

namespace Novikov.WallSurgery.Tori

structure IsProjField {X : Type} [TopologicalSpace X] {q : ℕ} (d : ℕ)
    (p : X → Matrix (Fin q) (Fin q) ℝ) : Prop where
  continuous : Continuous p
  symm : ∀ x, (p x)ᵀ = p x
  idem : ∀ x, p x * p x = p x
  trace : ∀ x, (p x).trace = d

theorem IsProjField.comp {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {q d : ℕ}
    {p : X → Matrix (Fin q) (Fin q) ℝ} (h : IsProjField d p) (f : C(Y, X)) :
    IsProjField d (p ∘ f) :=
  ⟨h.continuous.comp f.continuous, fun _ => h.symm _, fun _ => h.idem _, fun _ => h.trace _⟩

theorem mul_leftInverse_eq_of_trace {q d : ℕ} {F : Matrix (Fin q) (Fin d) ℝ}
    {p : Matrix (Fin q) (Fin q) ℝ} (hF : (Fᵀ * F).det ≠ 0) (hs : pᵀ = p) (hi : p * p = p)
    (ht : p.trace = d) (hpF : p * F = F) : F * leftInverse F = p := by
  have hu : IsUnit (Fᵀ * F).det := isUnit_iff_ne_zero.mpr hF
  set Q := F * leftInverse F with hQ
  have hQF : Q = F * ((Fᵀ * F)⁻¹ * Fᵀ) := rfl
  have hQs : Qᵀ = Q := by
    rw [hQF, transpose_mul, transpose_mul, transpose_transpose, transpose_nonsing_inv,
      transpose_mul, transpose_transpose, Matrix.mul_assoc]
  have hQi : Q * Q = Q := by
    rw [hQ, Matrix.mul_assoc, ← Matrix.mul_assoc (leftInverse F), leftInverse_mul hF,
      Matrix.one_mul]
  have hQt : Q.trace = d := by
    rw [hQ, trace_mul_comm, leftInverse_mul hF, trace_one, Fintype.card_fin]
  have hpQ : p * Q = Q := by rw [hQ, ← Matrix.mul_assoc, hpF]
  have hQp : Q * p = Q := by
    have h := congrArg transpose hpQ
    rwa [transpose_mul, hQs, hs] at h
  have e : (p - Q)ᵀ * (p - Q) = p - Q := by
    rw [transpose_sub, hs, hQs, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hi, hpQ, hQp, hQi,
      sub_self, sub_zero]
  have z : p - Q = 0 := by
    refine trace_conjTranspose_mul_self_eq_zero_iff.mp ?_
    rw [conjTranspose_eq_transpose_of_trivial, e, trace_sub, ht, hQt, sub_self]
  exact (sub_eq_zero.mp z).symm

theorem exists_frame_of_proj {q d : ℕ} {p : Matrix (Fin q) (Fin q) ℝ} (hi : p * p = p) (ht : p.trace = d) :
    ∃ B : Matrix (Fin q) (Fin d) ℝ, (Bᵀ * B).det ≠ 0 ∧ p * B = B := by
  set T := toLin' p with hT
  have idem : T.comp T = T := by rw [hT, ← toLin'_mul, hi]
  have proj : LinearMap.IsProj (LinearMap.range T) T :=
    ⟨fun v => LinearMap.mem_range_self _ v, fun v hv => by
      obtain ⟨u, rfl⟩ := hv
      exact LinearMap.congr_fun idem u⟩
  have dim : Module.finrank ℝ (LinearMap.range T) = d := by
    have h := proj.trace
    rw [hT, trace_toLin'_eq, ht] at h
    exact_mod_cast h.symm
  let b := Module.finBasisOfFinrankEq ℝ (LinearMap.range T) dim
  let B : Matrix (Fin q) (Fin d) ℝ := Matrix.of fun i j => (b j : Fin q → ℝ) i
  have inj : ∀ v, B *ᵥ v = 0 → v = 0 := by
    intro v hv
    have e : B *ᵥ v = ((∑ j, v j • b j : LinearMap.range T) : Fin q → ℝ) := by
      funext i
      rw [Submodule.coe_sum, Finset.sum_apply]
      change ∑ j, B i j * v j = ∑ j, v j * (b j : Fin q → ℝ) i
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    have z : ∑ j, v j • b j = 0 := Subtype.ext (e.symm.trans hv)
    exact funext fun j => Fintype.linearIndependent_iff.mp b.linearIndependent v z j
  refine ⟨B, det_gram_ne_zero B inj, ?_⟩
  refine ext_of_mulVec_single fun j => ?_
  rw [← mulVec_mulVec, mulVec_single_one]
  change p *ᵥ (b j : Fin q → ℝ) = (b j : Fin q → ℝ)
  exact proj.map_id _ (b j).2

theorem det_gram_proj_ne_zero {q d : ℕ} {p p' : Matrix (Fin q) (Fin q) ℝ}
    {B : Matrix (Fin q) (Fin d) ℝ} (hB : (Bᵀ * B).det ≠ 0) (hpB : p' * B = B)
    (h : ‖p - p'‖ < 1) : ((p * B)ᵀ * (p * B)).det ≠ 0 := by
  refine det_gram_ne_zero _ fun v hv => ?_
  set w := B *ᵥ v with hw
  have h1 : p *ᵥ w = 0 := by rw [hw, mulVec_mulVec]; exact hv
  have h2 : p' *ᵥ w = w := by rw [hw, mulVec_mulVec, hpB]
  have hw0 : w = 0 := by
    by_contra hne
    have n0 : 0 < ‖(WithLp.toLp 2 w : EuclideanSpace ℝ (Fin q))‖ :=
      norm_pos_iff.mpr fun e => hne (congrArg WithLp.ofLp e)
    have le := l2_opNorm_mulVec (p - p') (WithLp.toLp 2 w : EuclideanSpace ℝ (Fin q))
    have e : (EuclideanSpace.equiv (Fin q) ℝ).symm
        ((p - p') *ᵥ (WithLp.toLp 2 w : EuclideanSpace ℝ (Fin q)).ofLp) =
          -WithLp.toLp 2 w := by
      change WithLp.toLp 2 ((p - p') *ᵥ w) = -WithLp.toLp 2 w
      rw [sub_mulVec, h1, h2, zero_sub]
      rfl
    rw [e, norm_neg] at le
    exact (le.trans_lt (mul_lt_of_lt_one_left n0 h)).false
  have h3 := congrArg (Bᵀ *ᵥ ·) hw0
  simp only [hw, mulVec_mulVec, mulVec_zero] at h3
  exact eq_zero_of_mulVec_eq_zero hB h3

def IsFrameClass {X : Type} [TopologicalSpace X] {q d j : ℕ}
    (p : X → Matrix (Fin q) (Fin q) ℝ) (c : LinearStableCochain j)
    (a : rationalCohomology (TopCat.of X) j) : Prop :=
  ∃ (ι : Type) (U : ι → Set X), (∀ i, IsOpen (U i)) ∧ univ ⊆ ⋃ i, U i ∧
    ∃ φ : (smallSingularSubcomplex (TopCat.of X) U : SSet.{0}) ⟶ frameNerve q d,
      (∀ (n : SimplexCategoryᵒᵖ) (z : (smallSingularSubcomplex (TopCat.of X) U : SSet.{0}).obj n)
        (i : Fin (n.unop.len+1)) (x : Weight n.unop),
        (show FrameSimplex q d n.unop from φ.app n z).frame i x *
            leftInverse ((show FrameSimplex q d n.unop from φ.app n z).frame i x) =
          p ((TopCat.of X).toSSetObjEquiv n z.val x)) ∧
      simplicialClassPullback (smallSingularSubcomplex (TopCat.of X) U).ι j
          (Novikov.Serre.dualClass X j a) =
        simplicialClassPullback φ j (simplicialFreeCohomologyClass (frameCochain c))

theorem exists_isFrameClass {X : Type} [TopologicalSpace X] {q d j : ℕ}
    {p : X → Matrix (Fin q) (Fin q) ℝ} (hp : IsProjField d p) {c : LinearStableCochain j} :
    ∃ a : rationalCohomology (TopCat.of X) j, IsFrameClass (d := d) p c a := by
  choose B hB hpB using fun y => exists_frame_of_proj (hp.idem y) (hp.trace y)
  let U : X → Set X := fun w => {y | ‖p y - p w‖ < 1 / 2}
  have hU : ∀ w, IsOpen (U w) := fun w =>
    isOpen_lt (hp.continuous.sub continuous_const).norm continuous_const
  have hc : (univ : Set X) ⊆ ⋃ w, U w := fun w _ => mem_iUnion.mpr ⟨w, by
    change ‖p w - p w‖ < 1 / 2
    rw [sub_self, norm_zero]
    exact one_half_pos⟩
  have close : ∀ w y z, y ∈ U w → z ∈ U w → ‖p y - p z‖ < 1 := by
    intro w y z hy hz
    have h := norm_sub_le_norm_sub_add_norm_sub (p y) (p w) (p z)
    rw [norm_sub_rev (p w)] at h
    change ‖p y - p w‖ < 1 / 2 at hy
    change ‖p z - p w‖ < 1 / 2 at hz
    linarith
  let S := smallSingularSubcomplex (TopCat.of X) U
  let pt (n : SimplexCategoryᵒᵖ) (s : (S : SSet.{0}).obj n) : C(Weight n.unop, X) :=
    (TopCat.of X).toSSetObjEquiv n s.val
  have hind : ∀ (n : SimplexCategoryᵒᵖ) (s : (S : SSet.{0}).obj n) (i : Fin (n.unop.len+1))
      (x : Weight n.unop),
      ((p (pt n s x) * B (pt n s (StdSimplex.single i)))ᵀ *
        (p (pt n s x) * B (pt n s (StdSimplex.single i)))).det ≠ 0 := by
    intro n s i x
    have hs : ∃ w, range (pt n s) ⊆ U w := s.property
    obtain ⟨w, hw⟩ := hs
    exact det_gram_proj_ne_zero (hB _) (hpB _)
      (close w _ _ (hw (mem_range_self x)) (hw (mem_range_self _)))
  have hspan : ∀ (n : SimplexCategoryᵒᵖ) (s : (S : SSet.{0}).obj n) (i : Fin (n.unop.len+1))
      (x : Weight n.unop),
      (p (pt n s x) * B (pt n s (StdSimplex.single i))) *
        leftInverse (p (pt n s x) * B (pt n s (StdSimplex.single i))) = p (pt n s x) := by
    intro n s i x
    refine mul_leftInverse_eq_of_trace (hind n s i x) (hp.symm _) (hp.idem _) (hp.trace _) ?_
    rw [← Matrix.mul_assoc, hp.idem]
  let frames (n : SimplexCategoryᵒᵖ) (s : (S : SSet.{0}).obj n) : FrameSimplex q d n.unop :=
    { frame := fun i => ⟨fun x => p (pt n s x) * B (pt n s (StdSimplex.single i)),
        (hp.continuous.comp (pt n s).continuous).matrix_mul continuous_const⟩
      independent := hind n s
      spans := fun i k x => (hspan n s i x).trans (hspan n s k x).symm }
  let φ : (S : SSet.{0}) ⟶ frameNerve q d :=
    { app := fun n => TypeCat.ofHom (frames n)
      naturality := fun n l f => by
        apply ConcreteCategory.hom_ext
        intro s
        apply FrameSimplex.extensionality
        funext i
        ext1 x
        have e : ∀ y : Weight l.unop, pt l ((S : SSet.{0}).map f s) y =
            pt n s (weightMap f.unop y) := fun y =>
          TopCat.toSSetObjEquiv_naturality_apply f.unop s.val y
        change p (pt l ((S : SSet.{0}).map f s) x) *
            B (pt l ((S : SSet.{0}).map f s) (StdSimplex.single i)) =
          p (pt n s (weightMap f.unop x)) * B (pt n s (StdSimplex.single (f.unop i)))
        rw [e, e]
        rw [show weightMap f.unop (StdSimplex.single i) = StdSimplex.single (f.unop i) from
          StdSimplex.map_single _ _] }
  let E := (smallSingularSubcomplexHomologyIso (T := TopCat.of X) U hU hc j).toLinearEquiv
  let F := (freeSingularHomologyIso (TopCat.of X) j).toLinearEquiv
  let θ := simplicialClassPullback φ j (simplicialFreeCohomologyClass (frameCochain c))
  refine ⟨θ.comp (E.symm.toLinearMap), X, U, hU, hc, φ, fun n s i x => hspan n s i x, ?_⟩
  refine LinearMap.ext fun z => ?_
  rw [simplicialClassPullback_apply_homology]
  change θ (E.symm (F (freeHomologyMap S.ι j z))) = θ z
  have h : F (freeHomologyMap S.ι j z) = E z := rfl
  rw [h, E.symm_apply_apply]

theorem IsFrameClass.unique {X : Type} [TopologicalSpace X] {q d j : ℕ}
    {p : X → Matrix (Fin q) (Fin q) ℝ} {c : LinearStableCochain j}
    {a b : rationalCohomology (TopCat.of X) j}
    (ha : IsFrameClass (d := d) p c a) (hb : IsFrameClass (d := d) p c b) : a = b := by
  obtain ⟨ι, U, hU, hUc, φ, hφ, ea⟩ := ha
  obtain ⟨κ, V, hV, hVc, ψ, hψ, eb⟩ := hb
  let W : ι × κ → Set X := fun i => U i.1 ∩ V i.2
  have hW : ∀ i, IsOpen (W i) := fun i => (hU i.1).inter (hV i.2)
  have hWc : (univ : Set X) ⊆ ⋃ i, W i := fun x _ => by
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hUc (mem_univ x))
    obtain ⟨k, hk⟩ := mem_iUnion.mp (hVc (mem_univ x))
    exact mem_iUnion.mpr ⟨(i, k), hi, hk⟩
  set r := smallSingularSubcomplex_map (A := TopCat.of X) (B := TopCat.of X)
    (TopCat.ofHom (ContinuousMap.id X)) W U (fun i => ⟨i.1, fun _ ⟨_, hx, e⟩ => e ▸ hx.1⟩) with hr
  set τ := smallSingularSubcomplex_map (A := TopCat.of X) (B := TopCat.of X)
    (TopCat.ofHom (ContinuousMap.id X)) W V (fun i => ⟨i.2, fun _ ⟨_, hx, e⟩ => e ▸ hx.2⟩) with hτ
  have s₁ : r ≫ (smallSingularSubcomplex (TopCat.of X) U).ι =
      (smallSingularSubcomplex (TopCat.of X) W).ι := rfl
  have s₂ : τ ≫ (smallSingularSubcomplex (TopCat.of X) V).ι =
      (smallSingularSubcomplex (TopCat.of X) W).ι := rfl
  have key : simplicialClassPullback (r ≫ φ) j (simplicialFreeCohomologyClass (frameCochain c)) =
      simplicialClassPullback (τ ≫ ψ) j (simplicialFreeCohomologyClass (frameCochain c)) := by
    refine LinearMap.ext fun z => ?_
    rw [simplicialClassPullback_apply_homology, simplicialClassPullback_apply_homology,
      freeSimplicialHomologyMap_homotopy (frameHomotopy (r ≫ φ) (τ ≫ ψ) fun n s i l x => ?_)]
    exact (hφ n (r.app n s) i x).trans (hψ n (τ.app n s) l x).symm
  have e : simplicialClassPullback (smallSingularSubcomplex (TopCat.of X) W).ι j
        (Novikov.Serre.dualClass X j a) =
      simplicialClassPullback (smallSingularSubcomplex (TopCat.of X) W).ι j
        (Novikov.Serre.dualClass X j b) := by
    conv_lhs => rw [← s₁, ← simplicialClassPullback_comp, ea, simplicialClassPullback_comp]
    conv_rhs => rw [← s₂, ← simplicialClassPullback_comp, eb, simplicialClassPullback_comp]
    exact key
  exact (freeSingularHomologyIso (TopCat.of X) j).toLinearEquiv.dualMap.injective
    (Novikov.Serre.restrict_injective W hW hWc j e)

theorem IsFrameClass.restrict {X : Type} [TopologicalSpace X] {q d j : ℕ}
    {p : X → Matrix (Fin q) (Fin q) ℝ} {c : LinearStableCochain j}
    {a : rationalCohomology (TopCat.of X) j} (ha : IsFrameClass (d := d) p c a)
    {ι : Type} (V : ι → Set X)
    (ψ : (smallSingularSubcomplex (TopCat.of X) V : SSet.{0}) ⟶ frameNerve q d)
    (hψ : ∀ (n : SimplexCategoryᵒᵖ)
      (z : (smallSingularSubcomplex (TopCat.of X) V : SSet.{0}).obj n)
      (i : Fin (n.unop.len+1)) (x : Weight n.unop),
      (show FrameSimplex q d n.unop from ψ.app n z).frame i x *
          leftInverse ((show FrameSimplex q d n.unop from ψ.app n z).frame i x) =
        p ((TopCat.of X).toSSetObjEquiv n z.val x))
    (hV : ∀ i, IsOpen (V i)) (hVc : univ ⊆ ⋃ i, V i) :
    simplicialClassPullback (smallSingularSubcomplex (TopCat.of X) V).ι j
        (Novikov.Serre.dualClass X j a) =
      simplicialClassPullback ψ j (simplicialFreeCohomologyClass (frameCochain c)) := by
  obtain ⟨b, hb⟩ : ∃ b : rationalCohomology (TopCat.of X) j,
      simplicialClassPullback (smallSingularSubcomplex (TopCat.of X) V).ι j
        (Novikov.Serre.dualClass X j b) =
      simplicialClassPullback ψ j (simplicialFreeCohomologyClass (frameCochain c)) := by
    let E := (smallSingularSubcomplexHomologyIso (T := TopCat.of X) V hV hVc j).toLinearEquiv
    let F := (freeSingularHomologyIso (TopCat.of X) j).toLinearEquiv
    let θ := simplicialClassPullback ψ j (simplicialFreeCohomologyClass (frameCochain c))
    refine ⟨θ.comp E.symm.toLinearMap, LinearMap.ext fun z => ?_⟩
    rw [simplicialClassPullback_apply_homology]
    change θ (E.symm (F (freeHomologyMap (smallSingularSubcomplex (TopCat.of X) V).ι j z))) = θ z
    have h : F (freeHomologyMap (smallSingularSubcomplex (TopCat.of X) V).ι j z) = E z := rfl
    rw [h, E.symm_apply_apply]
  have hab : a = b := ha.unique ⟨ι, V, hV, hVc, ψ, hψ, hb⟩
  rw [hab, hb]

theorem IsFrameClass.comp {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {q d j : ℕ}
    {p : X → Matrix (Fin q) (Fin q) ℝ} {c : LinearStableCochain j}
    {a : rationalCohomology (TopCat.of X) j} (ha : IsFrameClass (d := d) p c a) (f : C(Y, X)) :
    IsFrameClass (d := d) (p ∘ f) c (rationalCohomologyMap (TopCat.ofHom f) j a) := by
  obtain ⟨ι, U, hU, hUc, φ, hφ, ea⟩ := ha
  let V : ι → Set Y := fun i => f ⁻¹' U i
  set τ := smallSingularSubcomplex_map (A := TopCat.of Y) (B := TopCat.of X) (TopCat.ofHom f) V U
    (fun i => ⟨i, fun _ ⟨_, hx, e⟩ => e ▸ hx⟩) with hτ
  have square : τ ≫ (smallSingularSubcomplex (TopCat.of X) U).ι =
      (smallSingularSubcomplex (TopCat.of Y) V).ι ≫ TopCat.toSSet.map (TopCat.ofHom f) := rfl
  refine ⟨ι, V, fun i => (hU i).preimage f.continuous, fun y _ => ?_, τ ≫ φ,
    fun n s i x => hφ n (τ.app n s) i x, ?_⟩
  · obtain ⟨i, hi⟩ := mem_iUnion.mp (hUc (mem_univ (f y)))
    exact mem_iUnion.mpr ⟨i, hi⟩
  · rw [Novikov.Serre.dualClass_map, simplicialClassPullback_comp, ← square,
      ← simplicialClassPullback_comp, ea, simplicialClassPullback_comp]

theorem isFrameClass_plane {X : Type} [TopologicalSpace X] {q k d j : ℕ} (hq : q = k + d)
    (f : C(X, OrientedPlane q k)) (c : LinearStableCochain j) :
    IsFrameClass (d := d) (fun x => complementMatrix (f x)) c
      (rationalCohomologyMap (TopCat.ofHom f) j (planeTangentClass hq c)) := by
  let U : OrientedPlane q k → Set X := fun w => f ⁻¹' planeCover w
  set τ := smallSingularSubcomplex_map (A := TopCat.of X)
    (B := TopCat.of (OrientedPlane q k)) (TopCat.ofHom f) U planeCover
    (fun w => ⟨w, fun _ ⟨_, hx, e⟩ => e ▸ hx⟩) with hτ
  have proj : ∀ (n : SimplexCategoryᵒᵖ)
      (z : (smallSingularSubcomplex (TopCat.of X) U : SSet.{0}).obj n)
      (i : Fin (n.unop.len+1)) (x : Weight n.unop),
      (show FrameSimplex q d n.unop from (τ ≫ planeFrames hq).app n z).frame i x *
          leftInverse
            ((show FrameSimplex q d n.unop from (τ ≫ planeFrames hq).app n z).frame i x) =
        complementMatrix (f ((TopCat.of X).toSSetObjEquiv n z.val x)) :=
    fun n z i x => planeFrameSimplex_projector hq (n := n.unop) (τ.app n z) i x
  refine ⟨_, U, fun w => (isOpen_planeCover w).preimage f.continuous,
    fun x _ => mem_iUnion.mpr ⟨f x, mem_planeCover _⟩, τ ≫ planeFrames hq, proj, ?_⟩
  exact Novikov.Serre.frames_class hq f U (fun w => ⟨w, image_subset_iff.mpr Subset.rfl⟩)
    (τ ≫ planeFrames hq) proj c

theorem IsFrameClass.homotopy {X : Type} [TopologicalSpace X] {q d j : ℕ}
    {p : unitInterval × X → Matrix (Fin q) (Fin q) ℝ} (hp : IsProjField d p)
    {c : LinearStableCochain j} {a b : rationalCohomology (TopCat.of X) j}
    (ha : IsFrameClass (d := d) (fun x => p (0, x)) c a)
    (hb : IsFrameClass (d := d) (fun x => p (1, x)) c b) : a = b := by
  obtain ⟨A, hA⟩ := exists_isFrameClass (c := c) hp
  let i (t : unitInterval) : C(X, unitInterval × X) := (ContinuousMap.const X t).prodMk
    (ContinuousMap.id X)
  have h : (i 0).Homotopic (i 1) :=
    ⟨⟨⟨fun z => (z.1, z.2), by fun_prop⟩, fun _ => rfl, fun _ => rfl⟩⟩
  rw [ha.unique (hA.comp (i 0)), hb.unique (hA.comp (i 1))]
  exact Novikov.Serre.cohomologyMap_homotopic h j A

end Novikov.WallSurgery.Tori
