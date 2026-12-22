module

public import Novikov.WallSurgery.Tori.CobordismOfEquivSpace

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace Filter
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Tori

open SmoothCobordism (HandleSphere CompactManifold closedModel)
open SmoothCobordism.Slide (ManifoldInterior)
open _root_.Novikov.WallSurgery.Normal
  (ProjectionBundle StableFraming appendStab liftTo contMDiffAt_liftTo ModelEmbedding Recharted
    toRecharted ofRecharted injective_mfderiv_of_eventually contMDiffAt_interval)

variable {k n : ℕ} (y : StructureRep k n)

def rechartedDiffeo {E₀ H₀ E H : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
    [TopologicalSpace H₀] [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I₀ : ModelWithCorners ℝ E₀ H₀} {I : ModelWithCorners ℝ E H} (κ : ModelEmbedding I₀ I)
    (N : Type) [TopologicalSpace N] [ChartedSpace H₀ N] [IsManifold I₀ ∞ N] :
    Diffeomorph I₀ I N (Recharted κ N) ∞ where
  toFun := toRecharted κ N
  invFun := ofRecharted κ N
  left_inv _ := rfl
  right_inv _ := rfl
  contMDiff_toFun := Novikov.WallSurgery.Normal.contMDiff_toRecharted κ N
  contMDiff_invFun := Novikov.WallSurgery.Normal.contMDiff_ofRecharted κ N

theorem isLocalDiffeomorph_interiorEmbed :
    IsLocalDiffeomorph ((closedModel (k + n)).prod (𝓡∂ 1)) (manifoldModel (k + 1 + n)) ∞
      (interiorEmbed y) := fun x =>
  IsLocalDiffeomorphAt.comp (K := manifoldModel (k + 1 + n)) (P := FaceProduct y)
    ((rechartedDiffeo (interiorModel k n) (FaceInterior y)).isLocalDiffeomorph x)
    ((exists_isManifold_faceProduct y).choose_spec.choose_spec (.inl ()) _)

theorem isLocalDiffeomorph_faceEmbed :
    IsLocalDiffeomorph (collarModel (k + 1) n) (manifoldModel (k + 1 + n)) ∞ (faceEmbed y) := by
  intro a
  have hm : a ∈ faceWindow k a.1.2.1 := by
    refine mem_iInter.2 fun i => ?_
    change |a.1.2.1 i - a.1.2.1 i| < 1 / 2
    rw [sub_self, abs_zero]
    norm_num
  set c := a.1.2.1 with hc
  set w : faceWindow k c := ⟨a, hm⟩ with hw
  have h1 : IsLocalDiffeomorphAt (collarModel (k + 1) n) (manifoldModel (k + 1 + n)) ∞
      (fun z : faceWindow k c => faceEmbed y z.1) w :=
    IsLocalDiffeomorphAt.comp (K := manifoldModel (k + 1 + n)) (P := FaceProduct y)
      ((rechartedDiffeo (bandModel k n) (faceWindow k c)).isLocalDiffeomorph w)
      ((exists_isManifold_faceProduct y).choose_spec.choose_spec (.inr c) _)
  have hv := isLocalDiffeomorphAt_opensVal (I := collarModel (k + 1) n) (faceWindow k c) w
  have hinv : hv.localInverse a = w := hv.localInverse_left_inv hv.localInverse_mem_target
  have h2 : IsLocalDiffeomorphAt (collarModel (k + 1) n) (manifoldModel (k + 1 + n)) ∞
      ((fun z : faceWindow k c => faceEmbed y z.1) ∘ hv.localInverse) a :=
    IsLocalDiffeomorphAt.comp (K := manifoldModel (k + 1 + n)) (P := FaceProduct y)
      hv.localInverse_isLocalDiffeomorphAt (hinv.symm ▸ h1 :)
  refine isLocalDiffeomorphAt_congr h2 ?_
  filter_upwards [hv.localInverse_eventuallyEq_right] with z hz
  change (hv.localInverse z).1 = z at hz
  change faceEmbed y z = faceEmbed y (hv.localInverse z).1
  rw [hz]

theorem contMDiffAt_of_comp_localDiffeo {E H E' H' E'' H'' : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] [NormedAddCommGroup E''] [NormedSpace ℝ E''] [TopologicalSpace H'']
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'} {K : ModelWithCorners ℝ E'' H''}
    {A B C : Type*} [TopologicalSpace A] [ChartedSpace H A] [TopologicalSpace B]
    [ChartedSpace H' B] [TopologicalSpace C] [ChartedSpace H'' C] {φ : A → B} {f : B → C}
    {a : A} (hφ : IsLocalDiffeomorphAt I J ∞ φ a) (hf : ContMDiffAt I K ∞ (fun z => f (φ z)) a) :
    ContMDiffAt J K ∞ f (φ a) := by
  have h1 : hφ.localInverse (φ a) = a := hφ.localInverse_left_inv hφ.localInverse_mem_target
  have h2 : ContMDiffAt J K ∞ (fun z => f (φ (hφ.localInverse z))) (φ a) :=
    ContMDiffAt.comp (φ a) (g := fun z => f (φ z)) (h1.symm ▸ hf :)
      hφ.contMDiffAt_localInverse
  refine h2.congr_of_eventuallyEq ?_
  filter_upwards [hφ.localInverse_eventuallyEq_right] with z hz
  change φ (hφ.localInverse z) = z at hz
  rw [hz]

theorem exists_eq_faceEmbed_of_not_pos (p : FaceProduct y)
    (h : ¬0 < faceHeight y (p.val y).1) : ∃ a : BandDomain k n, faceEmbed y a = p := by
  obtain ⟨i, x, hx⟩ := exists_mem_range_faceChartMap y p
  rcases i with u | c
  · have h1 : (p.val y).1 = (ofRecharted (interiorModel k n) (FaceInterior y) x).1.val :=
      (congrArg (fun z => (z.val y).1) hx).symm
    exact absurd (h1 ▸ faceHeight_pos_of_interior y _) h
  · exact ⟨_, hx⟩

theorem contMDiff_faceProduct_val :
    ContMDiff (manifoldModel (k + 1 + n)) ((manifoldModel (k + n)).prod 𝓘(ℝ)) ∞
      (FaceProduct.val y) := by
  intro p
  by_cases h : 0 < faceHeight y (p.val y).1
  · rw [← interiorEmbed_of y p h]
    refine contMDiffAt_of_comp_localDiffeo (isLocalDiffeomorph_interiorEmbed y _) ?_
    set q : FaceInterior y := (ManifoldInterior.mk (p.val y).1
      (mem_interior_of_faceHeight_pos y h), projIcc 0 1 zero_le_one
        (((p.val y).2 / Real.sqrt (faceHeight y (p.val y).1) + 1) / 2)) with hq
    have h1 : ContMDiffAt ((closedModel (k + n)).prod (𝓡∂ 1)) (manifoldModel (k + n)) ∞
        (fun w : FaceInterior y => w.1.val) q :=
      (ManifoldInterior.contMDiff_val.comp contMDiff_fst).contMDiffAt
    have h2 : ContMDiffAt ((closedModel (k + n)).prod (𝓡∂ 1)) 𝓘(ℝ) ∞
        (fun w : FaceInterior y => (2 * (w.2 : ℝ) - 1) * Real.sqrt (faceHeight y w.1.val)) q := by
      have h5 : ContDiff ℝ ∞ (fun q : ℝ => 2 * q - 1) :=
        (contDiff_const.mul contDiff_id).sub contDiff_const
      exact (h5.contMDiff.contMDiffAt.comp q
        (contMDiff_subtypeVal_Icc.comp contMDiff_snd).contMDiffAt).mul
        (((Real.contDiffAt_sqrt (faceHeight_pos_of_interior y q.1).ne').contMDiffAt).comp q
          ((contMDiff_faceHeight y).contMDiffAt.comp q h1))
    exact h1.prodMk h2
  · obtain ⟨a, rfl⟩ := exists_eq_faceEmbed_of_not_pos y p h
    refine contMDiffAt_of_comp_localDiffeo (isLocalDiffeomorph_faceEmbed y a) ?_
    exact ((y.collar.isLocalDiffeomorph.contMDiff.comp contMDiff_faceArg).contMDiffAt).prodMk
      (contMDiffAt_sig a)

theorem mem_boundary_faceProduct (p : FaceProduct y) :
    p ∈ (manifoldModel (k + 1 + n)).boundary (FaceProduct y) ↔
      (p.val y).2 ^ 2 = faceHeight y (p.val y).1 := by
  change (manifoldModel (k + 1 + n)).IsBoundaryPoint p ↔ _
  rw [ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint]
  by_cases h : 0 < faceHeight y (p.val y).1
  · rw [← interiorEmbed_of y p h]
    set q : FaceInterior y := (ManifoldInterior.mk (p.val y).1
      (mem_interior_of_faceHeight_pos y h), projIcc 0 1 zero_le_one
        (((p.val y).2 / Real.sqrt (faceHeight y (p.val y).1) + 1) / 2)) with hq
    rw [← (isLocalDiffeomorph_interiorEmbed y q).isInteriorPoint_iff (by simp),
      ← ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint]
    change q ∈ ((closedModel (k + n)).prod (𝓡∂ 1)).boundary (FaceInterior y) ↔
      ((2 * (q.2 : ℝ) - 1) * Real.sqrt (faceHeight y q.1.val)) ^ 2 = faceHeight y q.1.val
    have hp := faceHeight_pos_of_interior y q.1
    rw [ModelWithCorners.boundary_prod, boundary_Icc,
      ModelWithCorners.Boundaryless.boundary_eq_empty, mul_pow, Real.sq_sqrt hp.le]
    have e : (2 * (q.2 : ℝ) - 1) ^ 2 * faceHeight y q.1.val = faceHeight y q.1.val ↔
        (q.2 : ℝ) = 0 ∨ (q.2 : ℝ) = 1 := by
      rw [mul_left_eq_self₀, sq_eq_one_iff]
      constructor
      · rintro ((h | h) | h)
        · exact Or.inr (by linarith)
        · exact Or.inl (by linarith)
        · exact absurd h hp.ne'
      · rintro (h | h)
        · exact Or.inl (Or.inr (by rw [h]; norm_num))
        · exact Or.inl (Or.inl (by rw [h]; norm_num))
    rw [e]
    change q ∈ (univ ×ˢ {⊥, ⊤} ∪ ∅ ×ˢ univ : Set (FaceInterior y)) ↔ _
    simp only [mem_union, mem_prod, mem_univ, true_and, mem_empty_iff_false, false_and, or_false,
      mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro (h | h)
      · exact Or.inl (congrArg Subtype.val h)
      · exact Or.inr (congrArg Subtype.val h)
    · rintro (h | h)
      · exact Or.inl (Subtype.ext h)
      · exact Or.inr (Subtype.ext h)
  · obtain ⟨a, rfl⟩ := exists_eq_faceEmbed_of_not_pos y p h
    have h2 := (isLocalDiffeomorphAt_opensVal (I := collarModel (k + 1) n)
      (collarDomain (k + 1) n (equatorBand k)) a).isInteriorPoint_iff (by simp)
    rw [← (isLocalDiffeomorph_faceEmbed y a).isInteriorPoint_iff (by simp), h2,
      ← ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint]
    change a.1 ∈ (collarModel (k + 1) n).boundary _ ↔
      sig a ^ 2 = faceHeight y (y.collar.toFun (faceArg a))
    rw [faceHeight_faceArg, ModelWithCorners.boundary_prod, ModelWithCorners.boundary_prod,
      boundary_Icc, ModelWithCorners.Boundaryless.boundary_eq_empty,
      ModelWithCorners.Boundaryless.boundary_eq_empty]
    have htop : a.1.2.2 ≠ ⊤ := fun h => by
      have h1 : (a.1.2.2 : ℝ) < 1 := a.2.2
      rw [h] at h1
      exact lt_irrefl (1 : ℝ) h1
    change a.1 ∈ univ ×ˢ (univ ×ˢ {⊥, ⊤} ∪ ∅ ×ˢ univ) ∪ ∅ ×ˢ univ ↔ _
    simp only [mem_union, mem_prod, mem_univ, mem_empty_iff_false, true_and, false_and,
      or_false, mem_insert_iff, mem_singleton_iff, htop]
    constructor
    · intro h
      have h1 : dep a = 0 := by
        unfold dep
        rw [h]
        rfl
      rw [h1, zero_div, add_zero]
    · intro h
      have h1 : dep a = 0 := by linarith [dep_nonneg a]
      exact Subtype.ext h1

end Novikov.WallSurgery.Tori
