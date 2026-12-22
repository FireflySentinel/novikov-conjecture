module

public import Novikov.HomotopySphere.Framed.Additive.Restrict
public import Novikov.HomotopySphere.Framed.Additive.Sphere
public import Novikov.HomotopySphere.Framed.Obstruction.Normal

@[expose] public section

noncomputable section

open Set Function Metric Topology Filter
open scoped Manifold ContDiff unitInterval

namespace Novikov.HomotopySphere

universe u

variable {n : ℕ}

theorem isSmoothOpenEmbedding_val {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {J : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold J ∞ M] {U : TopologicalSpace.Opens M} (x : U) :
    SmoothCobordism.IsSmoothOpenEmbedding J J (Subtype.val : U → M) := by
  have : Nonempty U := ⟨x⟩
  classical
  set g : M → U := fun y => if h : y ∈ U then ⟨y, h⟩ else x with hg
  have hgv : ∀ a : U, g a.1 = a := fun a => dite_eq_left a.2
  refine isSmoothOpenEmbedding_of_inverse U.isOpen.isOpenEmbedding_subtypeVal
    contMDiff_subtype_val g hgv fun a => contMDiffAt_opens ?_
  refine contMDiffAt_id.congr_of_eventuallyEq ?_
  filter_upwards [U.isOpen.mem_nhds a.2] with y hy
  exact congrArg Subtype.val (dite_eq_left hy)

theorem simplyConnectedSpace_sidePuncture (hn : 2 ≤ n) (N : OrientedHomotopySphere.{u} n)
    (d : SmoothCobordism.openUnitBall n → N.space) :
    SimplyConnectedSpace (sidePuncture N d) := by
  have : SimplyConnectedSpace (Model N) := simplyConnectedSpace_model N hn
  have : SimplyConnectedSpace N.space :=
    (modelHomeomorph N).toHomotopyEquiv.simplyConnectedSpace
  have ne : ∀ (x : N.space) (t : I), t ≠ 1 → ((x, t) : N.space × I) ≠ halfDisc d (halfCenter n) :=
    fun x t ht e => ht (by
      have h := congrArg Prod.snd e
      change t = halfTime (halfCenter n) at h
      rwa [halfTime_center] at h)
  set r : C(sidePuncture N d, N.space) :=
    ⟨fun p => p.1.1, continuous_fst.comp (continuous_subtype_val (X := N.space × I))⟩ with hr
  set s : C(N.space, sidePuncture N d) :=
    ⟨fun x => ⟨(x, 0), ne x 0 zero_ne_one⟩,
      (continuous_id.prodMk continuous_const : Continuous fun x : N.space =>
        (x, (0 : I))).subtype_mk _⟩ with hs
  have hrs : (r.comp s).Homotopic (ContinuousMap.id N.space) :=
    ContinuousMap.Homotopic.refl _
  set G : I × sidePuncture N d → N.space × I := fun q =>
    ((q.2.1 : N.space × I).1, q.1 * (q.2.1 : N.space × I).2) with hG
  have hGne : ∀ q, G q ≠ halfDisc d (halfCenter n) := by
    rintro ⟨l, p⟩ e
    obtain ⟨e1, e2⟩ := Prod.mk.inj (show G (l, p) = ((halfDisc d (halfCenter n)).1,
      (halfDisc d (halfCenter n)).2) from e)
    change l * (p.1 : N.space × I).2 = halfTime (halfCenter n) at e2
    rw [halfTime_center] at e2
    have h1 := congrArg Subtype.val e2
    change (l : ℝ) * ((p.1 : N.space × I).2 : ℝ) = 1 at h1
    have h2 : ((p.1 : N.space × I).2 : ℝ) = 1 := by
      have h3 := mul_le_of_le_one_left (p.1 : N.space × I).2.2.1 l.2.2
      exact le_antisymm (p.1 : N.space × I).2.2.2 (h1.symm.le.trans h3)
    refine p.2 (Prod.ext e1 ?_)
    change (p.1 : N.space × I).2 = halfTime (halfCenter n)
    rw [halfTime_center]
    exact Subtype.ext h2
  have hsr : (s.comp r).Homotopic (ContinuousMap.id (sidePuncture N d)) := by
    have hp : Continuous fun q : I × sidePuncture N d => (q.2.1 : N.space × I) :=
      (continuous_subtype_val.comp continuous_snd :
        Continuous fun q : I × sidePuncture N d => q.2.1)
    have hGc : Continuous G := (continuous_fst.comp hp).prodMk
      (continuous_fst.mul (continuous_snd.comp hp))
    refine ⟨⟨⟨fun q => ⟨G q, hGne q⟩, hGc.subtype_mk _⟩, fun p => ?_, fun p => ?_⟩⟩
    · exact Subtype.ext (Prod.ext rfl (zero_mul _))
    · exact Subtype.ext (Prod.ext rfl (one_mul _))
  exact (ContinuousMap.HomotopyEquiv.mk r s hsr hrs).simplyConnectedSpace

theorem isPathConnected_punctured_halfBall (n : ℕ) :
    IsPathConnected ({halfCenter n}ᶜ : Set (halfBall n)) := by
  set h : ℝ := 1 / 2 with hh
  have hb : euclideanNorm (Pi.single 0 h : Fin (n + 1) → ℝ) = 1 / 2 := by
    rw [euclideanNorm, PiLp.toLp_single, PiLp.norm_single]
    norm_num [hh]
  set b : halfBall n := ⟨⟨Pi.single 0 h, fun i hi => by
      obtain rfl : i = 0 := Fin.ext hi
      rw [Pi.single_eq_same]
      norm_num [hh]⟩,
    show euclideanNorm (Pi.single 0 h : Fin (n + 1) → ℝ) < 1 by rw [hb]; norm_num⟩ with hbd
  have hbc : b ≠ halfCenter n := fun e => by
    have h' := halfRadius_eq_zero.2 e
    change euclideanNorm (Pi.single 0 h : Fin (n + 1) → ℝ) = 0 at h'
    rw [hb] at h'
    norm_num at h'
  refine ⟨b, hbc, fun {z} hz => ?_⟩
  set w : I → Fin (n + 1) → ℝ := fun t => (1 - (t : ℝ)) • b.1.1 + (t : ℝ) • z.1.1 with hw
  have hwc : Continuous w :=
    ((continuous_const.sub continuous_subtype_val).smul continuous_const).add
      (continuous_subtype_val.smul continuous_const)
  have hpos : ∀ t i, i.val = 0 → 0 ≤ w t i := fun t i hi =>
    add_nonneg (mul_nonneg (sub_nonneg.2 t.2.2) (b.1.2 i hi)) (mul_nonneg t.2.1 (z.1.2 i hi))
  have hlt : ∀ t, euclideanNorm (w t) < 1 := fun t => by
    refine lt_of_le_of_lt (euclideanNorm_add_le _ _) ?_
    rw [euclideanNorm_smul, euclideanNorm_smul, abs_of_nonneg (sub_nonneg.2 t.2.2),
      abs_of_nonneg t.2.1]
    have h := convex_Iio (1 : ℝ) (x := euclideanNorm b.1.1) b.2 (y := euclideanNorm z.1.1) z.2
      (a := 1 - (t : ℝ)) (b := (t : ℝ)) (sub_nonneg.2 t.2.2) t.2.1 (by ring)
    exact h
  have hne : ∀ t, w t ≠ 0 := by
    intro t e
    have h0 := congrFun e 0
    change (1 - (t : ℝ)) * b.1.1 0 + (t : ℝ) * z.1.1 0 = 0 at h0
    have hb0 : b.1.1 0 = 1 / 2 := by
      change (Pi.single 0 h : Fin (n + 1) → ℝ) 0 = 1 / 2
      rw [Pi.single_eq_same, hh]
    rw [hb0] at h0
    have h1 := mul_nonneg t.2.1 (z.1.2 0 rfl)
    have ht : (t : ℝ) = 1 := by
      have := t.2.2
      linarith
    refine hz (halfRadius_eq_zero.1 ?_)
    change euclideanNorm z.1.1 = 0
    rw [euclideanNorm_eq_zero]
    have e' : w t = z.1.1 := by
      simp only [hw, ht, sub_self, zero_smul, one_smul, zero_add]
    rw [← e', e]
  refine ⟨⟨⟨fun t => ⟨⟨w t, hpos t⟩, hlt t⟩, (hwc.subtype_mk _).subtype_mk _⟩, ?_, ?_⟩,
    fun t => fun e => hne t ?_⟩
  · refine Subtype.ext (Subtype.ext ?_)
    change w 0 = b.1.1
    simp [hw]
  · refine Subtype.ext (Subtype.ext ?_)
    change w 1 = z.1.1
    simp [hw]
  · exact congrArg (fun q : halfBall n => q.1.1) e

namespace SumCobordism

variable {M₁ M₂ M : OrientedHomotopySphere.{u} n} {S : ConnectedSum M₁ M₂ M}
  (C : SumCobordism S)

theorem simplyConnectedSpace_total (hn : 2 ≤ n) : SimplyConnectedSpace C.total := by
  have : Small.{0} C.total := small_of_secondCountable C.total
  set e : C.total ≃ₜ Shrink.{0} C.total := Shrink.homeomorph C.total with he
  have h₁ := (e.isOpenEmbedding.comp C.side₁_isSmoothOpenEmbedding.isOpenEmbedding)
  have h₂ := (e.isOpenEmbedding.comp C.side₂_isSmoothOpenEmbedding.isOpenEmbedding)
  have s₁ : SimplyConnectedSpace (range (e ∘ C.side₁)) := by
    have := simplyConnectedSpace_sidePuncture hn M₁ S.disc₁
    exact h₁.isEmbedding.toHomeomorph.symm.toHomotopyEquiv.simplyConnectedSpace
  have s₂ : SimplyConnectedSpace (range (e ∘ C.side₂)) := by
    have := simplyConnectedSpace_sidePuncture hn M₂ S.disc₂
    exact h₂.isEmbedding.toHomeomorph.symm.toHomotopyEquiv.simplyConnectedSpace
  have mem : ∀ z : halfBall n, z ≠ halfCenter n →
      halfDisc S.disc₁ z ≠ halfDisc S.disc₁ (halfCenter n) := fun z hz c =>
    hz ((isSmoothOpenEmbedding_halfDisc (M := M₁.space) S.disc₁
      S.disc₁_isSmoothOpenEmbedding).isOpenEmbedding.injective c)
  set f : ({halfCenter n}ᶜ : Set (halfBall n)) → Shrink.{0} C.total :=
    fun z => e (C.side₁ ⟨halfDisc S.disc₁ z.1, mem z.1 z.2⟩) with hf
  have hfc : Continuous f := e.continuous.comp
    (C.side₁_isSmoothOpenEmbedding.isOpenEmbedding.continuous.comp
      (((isSmoothOpenEmbedding_halfDisc (M := M₁.space) S.disc₁
        S.disc₁_isSmoothOpenEmbedding).isOpenEmbedding.continuous.comp
          continuous_subtype_val).subtype_mk _))
  have hinter : range (e ∘ C.side₁) ∩ range (e ∘ C.side₂) = range f := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨a, rfl⟩, b, hb⟩
      obtain ⟨z, hz, h1, -⟩ := (C.side_eq_side a b).1 (e.injective hb).symm
      refine ⟨⟨z, hz⟩, congrArg (fun q => e (C.side₁ q)) (Subtype.ext h1)⟩
    · rintro _ ⟨⟨z, hz⟩, rfl⟩
      refine ⟨⟨_, rfl⟩, ?_⟩
      have mem₂ : halfDisc S.disc₂ (halfFlip z) ≠ halfDisc S.disc₂ (halfCenter n) := fun c =>
        halfFlip_ne_center hz ((isSmoothOpenEmbedding_halfDisc (M := M₂.space) S.disc₂
          S.disc₂_isSmoothOpenEmbedding).isOpenEmbedding.injective c)
      refine ⟨⟨halfDisc S.disc₂ (halfFlip z), mem₂⟩, congrArg e ?_⟩
      exact ((C.side_eq_side ⟨_, mem z hz⟩ ⟨_, mem₂⟩).2 ⟨z, hz, rfl, rfl⟩).symm
  have : PathConnectedSpace ({halfCenter n}ᶜ : Set (halfBall n)) :=
    isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_punctured_halfBall n)
  have hp : PathConnectedSpace (range (e ∘ C.side₁) ∩ range (e ∘ C.side₂) : Set _) := by
    refine isPathConnected_iff_pathConnectedSpace.1 ?_
    rw [hinter]
    exact isPathConnected_range hfc
  have hu : range (e ∘ C.side₁) ∪ range (e ∘ C.side₂) = univ := by
    rw [range_comp, range_comp, ← image_union, C.covers, image_univ, e.surjective.range_eq]
  have : SimplyConnectedSpace (Shrink.{0} C.total) :=
    OAI.Topology.HomologySphere.simplyConnected_union h₁.isOpen_range h₂.isOpen_range hu
  exact e.toHomotopyEquiv.simplyConnectedSpace

theorem freeClass_eq_obstructionClass [NeZero n]
    (D : GaussDatum (manifoldModel (n + 1)) C.total 2 (2 * n + 6))
    [SimplyConnectedSpace C.total] (γ : C(C.total, ObstructionPlane n))
    (hγ : IsNormalGaussMap (D.stabilize (2 * n + 6)) γ) {N : OrientedHomotopySphere.{u} n}
    (ι : C(N.space, C.total))
    (h : ∀ x, ContMDiffAt (SmoothCobordism.closedModel n) (manifoldModel (n + 1)) ∞ ι x ∧
      Injective (mfderiv (SmoothCobordism.closedModel n) (manifoldModel (n + 1)) ι x) ∧
        ι x ∈ (manifoldModel (n + 1)).boundary C.total)
    (a : C(OnePoint (Fin n → ℝ), N.space)) :
    freeClass (gaussBase n) (γ.comp (ι.comp a)) = obstructionClass N a := by
  obtain ⟨D', h'⟩ := exists_boundaryDatum_isNormal D ι (fun x => (h x).1) (fun x => (h x).2.1)
    (fun x => (h x).2.2) γ hγ
  have h1 := homotopic_stableGaussMap_of_isNormal D' (γ.comp ι) h'
  have h2 : (stableGaussMap D').Homotopic
      (stableGaussMap (Classical.choice (nonempty_sphereGaussDatum N))) :=
    homotopic_gaussMap_stabilize D' _ NeZero.one_le (by omega) (by omega)
  exact freeClass_eq_of_homotopic ((h1.trans h2).comp (ContinuousMap.Homotopic.refl a))

theorem top_properties (y : M.space) :
    ContMDiffAt (SmoothCobordism.closedModel n) (manifoldModel (n + 1)) ∞ C.topMap y ∧
      Injective (mfderiv (SmoothCobordism.closedModel n) (manifoldModel (n + 1)) C.topMap y) ∧
        C.topMap y ∈ (manifoldModel (n + 1)).boundary C.total := by
  have hc : y ∈ range S.old₁ ∪ range S.old₂ := by
    rw [S.covers]
    exact mem_univ y
  rcases hc with ⟨a, rfl⟩ | ⟨b, rfl⟩
  · exact end_properties (d := S.disc₁) C.side₁_isSmoothOpenEmbedding (f := C.topMap)
      S.old₁_isSmoothOpenEmbedding 1 (Or.inr rfl) end₁ (fun _ => rfl) C.top_old₁ a
  · exact end_properties (d := S.disc₂) C.side₂_isSmoothOpenEmbedding (f := C.topMap)
      S.old₂_isSmoothOpenEmbedding 1 (Or.inr rfl) end₂ (fun _ => rfl) C.top_old₂ b

theorem bottom_properties {N : OrientedHomotopySphere.{u} n}
    {d : SmoothCobordism.openUnitBall n → N.space} {o : sidePuncture N d → C.total}
    (ho : SmoothCobordism.IsSmoothOpenEmbedding (manifoldModel (n + 1)) (manifoldModel (n + 1)) o)
    (f : N.space → C.total)
    (hf : ∀ x, f x = o ⟨(x, 0), ne_center_of_zero d x⟩) (x : N.space) :
    ContMDiffAt (SmoothCobordism.closedModel n) (manifoldModel (n + 1)) ∞ f x ∧
      Injective (mfderiv (SmoothCobordism.closedModel n) (manifoldModel (n + 1)) f x) ∧
        f x ∈ (manifoldModel (n + 1)).boundary C.total :=
  end_properties (d := d) ho (f := f) (U := ⊤) (h := Subtype.val)
    (isSmoothOpenEmbedding_val ⟨x, trivial⟩) 0 (Or.inl rfl)
    (fun a => ⟨(a.1, 0), ne_center_of_zero d a.1⟩) (fun _ => rfl) (fun a => hf a.1) ⟨x, trivial⟩

end SumCobordism

theorem exists_good_obstructionClass_eq_mul [NeZero n] (hn : 5 ≤ n)
    {M₁ M₂ M : OrientedHomotopySphere.{u} n} (S : ConnectedSum M₁ M₂ M)
    {a₁ : C(OnePoint (Fin n → ℝ), M₁.space)} {a₂ : C(OnePoint (Fin n → ℝ), M₂.space)}
    (h₁ : Good M₁ a₁) (h₂ : Good M₂ a₂) :
    ∃ a, Good M a ∧ obstructionClass M a = obstructionClass M₁ a₁ * obstructionClass M₂ a₂ := by
  obtain ⟨C⟩ := nonempty_sumCobordism S
  have : SimplyConnectedSpace C.total := C.simplyConnectedSpace_total (by omega)
  obtain ⟨D⟩ : Nonempty (GaussDatum (manifoldModel (n + 1)) C.total 2 (2 * n + 6)) :=
    exists_gaussDatum (by omega)
  obtain ⟨γ, hγ⟩ := exists_isNormalGaussMap (D.stabilize (2 * n + 6)) (k := 3 * n + 9)
    (by omega) (by omega)
  obtain ⟨a, ha, e⟩ := C.exists_freeClass_eq_mul hn γ (gaussBase n) h₁ h₂
  refine ⟨a, ha, ?_⟩
  rw [C.freeClass_eq_obstructionClass D γ hγ C.topMap C.top_properties,
    C.freeClass_eq_obstructionClass D γ hγ C.bottomMap₁
      (C.bottom_properties C.side₁_isSmoothOpenEmbedding C.bottomMap₁ fun _ => rfl),
    C.freeClass_eq_obstructionClass D γ hγ C.bottomMap₂
      (C.bottom_properties C.side₂_isSmoothOpenEmbedding C.bottomMap₂ fun _ => rfl)] at e
  exact e

end Novikov.HomotopySphere
