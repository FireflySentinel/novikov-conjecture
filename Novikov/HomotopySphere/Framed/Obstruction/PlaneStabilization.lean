module

public import Novikov.GaussMapStabilization

@[expose] public section

noncomputable section

open CategoryTheory Opposite Matrix Function Set HomologicalComplex Convexity
open scoped Simplicial

namespace Novikov

open PontryaginDef

variable {q k d : ℕ}

def padRows (q : ℕ) : Matrix (Fin (q+1)) (Fin q) ℝ :=
  (fromRows (1 : Matrix (Fin q) (Fin q) ℝ) (0 : Matrix (Fin 1) (Fin q) ℝ)).submatrix
    finSumFinEquiv.symm id

theorem padRows_transpose_mul (q : ℕ) : (padRows q).transpose * padRows q = 1 := by
  rw [padRows, transpose_submatrix, submatrix_mul_equiv, transpose_fromRows,
    fromCols_mul_fromRows, transpose_one, transpose_zero, Matrix.one_mul, Matrix.zero_mul,
    add_zero, submatrix_id_id]

theorem planeInclusionFrame_eq_padRows (A : Frame q k) : (planeInclusionFrame A).1 = padRows q * A.1 := by
  change (fromRows A.1 0).submatrix finSumFinEquiv.symm id = padRows q * A.1
  rw [padRows, show (fromRows A.1 (0 : Matrix (Fin 1) (Fin k) ℝ)) =
    fromRows (1 : Matrix (Fin q) (Fin q) ℝ) (0 : Matrix (Fin 1) (Fin q) ℝ) * A.1 by
      rw [fromRows_mul, Matrix.one_mul, Matrix.zero_mul]]
  rfl

theorem one_sub_extendBlock (m : Matrix (Fin q) (Fin q) ℝ) :
    1 - extendBlock m = padRows q * (1 - m) * (padRows q).transpose := by
  ext i j
  obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
  rcases i with i | i <;> rcases j with j | j <;>
    simp [padRows, extendBlock, Matrix.mul_apply, Matrix.one_apply,
      -finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right]

namespace FrameSimplex

variable {n : SimplexCategory}

def pad (s : FrameSimplex q d n) : FrameSimplex (q+1) d n where
  frame i := ⟨fun x => padRows q * s.frame i x, continuous_const.matrix_mul (s.frame i).continuous⟩
  independent i x := by
    change ((padRows q * s.frame i x).transpose * (padRows q * s.frame i x)).det ≠ 0
    rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (padRows q).transpose,
      padRows_transpose_mul, Matrix.one_mul]
    exact s.independent i x
  spans i j x := by
    have h : ∀ F : Matrix (Fin q) (Fin d) ℝ, (padRows q * F) * Novikov.leftInverse (padRows q * F) =
        padRows q * (F * Novikov.leftInverse F) * (padRows q).transpose := by
      intro F
      have e : (padRows q * F).transpose * (padRows q * F) = F.transpose * F := by
        rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (padRows q).transpose,
          padRows_transpose_mul, Matrix.one_mul]
      unfold Novikov.leftInverse
      rw [e, transpose_mul]
      simp only [Matrix.mul_assoc]
    change (padRows q * s.frame i x) * Novikov.leftInverse (padRows q * s.frame i x) =
      (padRows q * s.frame j x) * Novikov.leftInverse (padRows q * s.frame j x)
    rw [h, h, s.spans i j x]

theorem cocycle_pad (s : FrameSimplex q d n) : s.pad.cocycle = s.cocycle := by
  funext i j
  refine ContinuousMap.ext fun x => ?_
  change Novikov.leftInverse (padRows q * s.frame j x) * (padRows q * s.frame i x) =
    Novikov.leftInverse (s.frame j x) * s.frame i x
  have e : (padRows q * s.frame j x).transpose * (padRows q * s.frame j x) =
      (s.frame j x).transpose * s.frame j x := by
    rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (padRows q).transpose,
      padRows_transpose_mul, Matrix.one_mul]
  have e' : (padRows q * s.frame j x).transpose * (padRows q * s.frame i x) =
      (s.frame j x).transpose * s.frame i x := by
    rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (padRows q).transpose,
      padRows_transpose_mul, Matrix.one_mul]
  unfold Novikov.leftInverse
  rw [e, Matrix.mul_assoc, e', ← Matrix.mul_assoc]

end FrameSimplex

def framePad : frameNerve q d ⟶ frameNerve (q+1) d where
  app n := TypeCat.ofHom fun s => FrameSimplex.pad (n := n.unop) s
  naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun _ => FrameSimplex.extensionality rfl

theorem cochainPullback_framePad {j : ℕ} (c : LinearStableCochain j) :
    cochainPullback framePad (frameCochain (q := q+1) (d := d) c) = frameCochain c := by
  funext s
  let p : FrameSimplex q d ⦋j⦌ := s
  exact congrArg (c d) p.cocycle_pad

def planeStabFrame (A : Frame q k) : Frame (q+1) (k+1) :=
  ⟨extendBlock A.1, by rw [extendBlock_transpose, extendBlock_mul, A.2, extendBlock_one]⟩

def planeStab : C(OrientedPlane q k, OrientedPlane (q+1) (k+1)) :=
  ⟨Quotient.map planeStabFrame (fun A B h => by
    obtain ⟨g, hg, h⟩ := h
    obtain ⟨hg1, hg2⟩ := mem_specialOrthogonalGroup_iff.mp hg
    refine ⟨extendBlock g, mem_specialOrthogonalGroup_iff.mpr ⟨?_, ?_⟩, ?_⟩
    · rw [mem_orthogonalGroup_iff']
      have h1 := (mem_orthogonalGroup_iff' (Fin k) ℝ).mp hg1
      change (extendBlock g).transpose * extendBlock g = 1
      change g.transpose * g = 1 at h1
      rw [extendBlock_transpose, extendBlock_mul, h1, extendBlock_one]
    · rw [det_extendBlock, hg2]
    · change extendBlock B.1 = extendBlock A.1 * extendBlock g
      rw [h, extendBlock_mul]),
  Continuous.quotient_map' (Continuous.subtype_mk
    (continuous_extendBlock.comp continuous_subtype_val) _) _⟩

theorem complementMatrix_planeStab (P : OrientedPlane q k) :
    complementMatrix (planeStab P) = padRows q * complementMatrix P * (padRows q).transpose := by
  induction P using Quotient.inductionOn with
  | h A =>
    change 1 - extendBlock A.1 * (extendBlock A.1).transpose =
      padRows q * (1 - A.1 * A.1.transpose) * (padRows q).transpose
    rw [extendBlock_transpose, extendBlock_mul, one_sub_extendBlock]

theorem planeTangentClass_stabilize (hq : q = k + d) {j : ℕ} {c : LinearStableCochain j}
    (hc : IsLinearStableCocycle c) (hq' : q+1 = (k+1) + d) :
    rationalCohomologyMap (TopCat.ofHom planeStab :
        TopCat.of (OrientedPlane q k) ⟶ TopCat.of (OrientedPlane (q+1) (k+1))) j
      (planeTangentClass hq' c) = planeTangentClass hq c := by
  have hU : ∀ w : OrientedPlane q k,
      IsOpen (planeCover w ∩ planeStab ⁻¹' planeCover (planeStab w)) := fun w =>
    (isOpen_planeCover _).inter ((isOpen_planeCover _).preimage planeStab.continuous)
  have hcU : (univ : Set (OrientedPlane q k)) ⊆
      ⋃ w, planeCover w ∩ planeStab ⁻¹' planeCover (planeStab w) :=
    fun w _ => mem_iUnion.mpr ⟨w, mem_planeCover _, mem_planeCover _⟩
  have hR : smallSingularSubcomplex (TopCat.of (OrientedPlane q k))
      (fun w => planeCover w ∩ planeStab ⁻¹' planeCover (planeStab w)) ≤
      planeSmall q k := by
    intro n s hs
    obtain ⟨w, hw⟩ := hs
    exact ⟨w, hw.trans inter_subset_left⟩
  have hmap : ∀ w : OrientedPlane q k, ∃ w',
      (TopCat.ofHom planeStab :
        TopCat.of (OrientedPlane q k) ⟶ TopCat.of (OrientedPlane (q+1) (k+1))) ''
        (planeCover w ∩ planeStab ⁻¹' planeCover (planeStab w)) ⊆ planeCover w' :=
    fun w => ⟨planeStab w, image_subset_iff.mpr inter_subset_right⟩
  apply LinearMap.ext
  intro z
  obtain ⟨w, rfl⟩ := (smallSingularSubcomplexHomologyIso (T := TopCat.of (OrientedPlane q k))
    _ hU hcU j).toLinearEquiv.surjective z
  have h1 := (ConcreteCategory.congr_hom (smallSingularSubcomplexHomologyIso_map
    (TopCat.ofHom planeStab :
      TopCat.of (OrientedPlane q k) ⟶ TopCat.of (OrientedPlane (q+1) (k+1)))
    _ planeCover hU hcU isOpen_planeCover univ_subset_iUnion_planeCover hmap j) w).symm
  have h2 := (ConcreteCategory.congr_hom (smallSingularSubcomplexHomologyIso_natural planeCover
    _ isOpen_planeCover univ_subset_iUnion_planeCover hU hcU hR j) w).symm
  refine (congrArg (planeTangentClass hq' c) h1).trans ?_
  refine Eq.trans ?_ (congrArg (planeTangentClass hq c) h2).symm
  refine (planeTangentClass_homologyIso hq' c _).trans ?_
  refine Eq.trans ?_ (planeTangentClass_homologyIso hq c _).symm
  have hst : simplicialFreeCohomologyClass (frameCochain (q := q) (d := d) c) =
      simplicialClassPullback framePad j
        (simplicialFreeCohomologyClass (frameCochain (q := q+1) (d := d) c)) := by
    rw [simplicialClassPullback_classes _ _ (frameCochain_closed hc), cochainPullback_framePad]
  rw [hst, simplicialClassPullback_apply_homology]
  refine congrArg _ ?_
  let hmapS := smallSingularSubcomplex_map (TopCat.ofHom planeStab :
    TopCat.of (OrientedPlane q k) ⟶ TopCat.of (OrientedPlane (q+1) (k+1))) _ planeCover hmap
  have hH : SSet.Homotopy (SSet.Subcomplex.homOfLE hR ≫ planeFrames hq ≫ framePad)
      (hmapS ≫ planeFrames hq') := by
    refine frameHomotopy _ _ fun n s i l x => ?_
    have h1 : (planeFrameSimplex hq (n := n.unop) ((SSet.Subcomplex.homOfLE hR).app n s)).pad.frame
          i x * Novikov.leftInverse
          ((planeFrameSimplex hq (n := n.unop) ((SSet.Subcomplex.homOfLE hR).app n s)).pad.frame
            i x) =
        padRows q * complementMatrix ((TopCat.of (OrientedPlane q k)).toSSetObjEquiv n
          ((SSet.Subcomplex.homOfLE hR).app n s).val x) * (padRows q).transpose := by
      set t := planeFrameSimplex hq (n := n.unop) ((SSet.Subcomplex.homOfLE hR).app n s) with ht
      have e : (padRows q * t.frame i x).transpose * (padRows q * t.frame i x) =
          (t.frame i x).transpose * t.frame i x := by
        rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (padRows q).transpose,
          padRows_transpose_mul, Matrix.one_mul]
      change (padRows q * t.frame i x) * Novikov.leftInverse (padRows q * t.frame i x) = _
      rw [← planeFrameSimplex_projector hq ((SSet.Subcomplex.homOfLE hR).app n s) i x, ← ht]
      unfold Novikov.leftInverse
      rw [e, transpose_mul]
      simp only [Matrix.mul_assoc]
    have h2 : (planeFrameSimplex hq' (n := n.unop) (hmapS.app n s)).frame l x *
          Novikov.leftInverse ((planeFrameSimplex hq' (n := n.unop) (hmapS.app n s)).frame l x) =
        padRows q * complementMatrix ((TopCat.of (OrientedPlane q k)).toSSetObjEquiv n
          ((SSet.Subcomplex.homOfLE hR).app n s).val x) * (padRows q).transpose := by
      rw [planeFrameSimplex_projector, ← complementMatrix_planeStab]
      rfl
    exact h1.trans h2.symm
  have hH' := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    (freeSimplicialHomologyMap_homotopy hH j)) w
  exact ((freeSimplicialHomologyMap_comp_apply _ (planeFrames hq') j w).symm.trans hH'.symm).trans
    ((freeSimplicialHomologyMap_comp_apply (SSet.Subcomplex.homOfLE hR)
      (planeFrames hq ≫ framePad) j w).trans
        (freeSimplicialHomologyMap_comp_apply (planeFrames hq) framePad j _))

end Novikov
