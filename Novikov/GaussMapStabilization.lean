module

public import Novikov.GaussMapClasses

@[expose] public section

noncomputable section

open CategoryTheory Opposite Matrix Function Set HomologicalComplex Convexity
open scoped Simplicial

namespace Novikov

open PontryaginDef

variable {q k d : ℕ}

def extendBlock {a b : ℕ} (m : Matrix (Fin a) (Fin b) ℝ) : Matrix (Fin (a+1)) (Fin (b+1)) ℝ :=
  (fromBlocks m 0 0 (1 : Matrix (Fin 1) (Fin 1) ℝ)).submatrix finSumFinEquiv.symm
    finSumFinEquiv.symm

theorem extendBlock_mul {a b c : ℕ} (m : Matrix (Fin a) (Fin b) ℝ) (n : Matrix (Fin b) (Fin c) ℝ) :
    extendBlock m * extendBlock n = extendBlock (m * n) := by
  rw [extendBlock, extendBlock, submatrix_mul_equiv, fromBlocks_multiply]
  simp [extendBlock]

theorem extendBlock_transpose {a b : ℕ} (m : Matrix (Fin a) (Fin b) ℝ) :
    (extendBlock m).transpose = extendBlock m.transpose := by
  rw [extendBlock, extendBlock, transpose_submatrix, fromBlocks_transpose]
  simp

theorem extendBlock_one (a : ℕ) : extendBlock (1 : Matrix (Fin a) (Fin a) ℝ) = 1 := by
  rw [extendBlock, fromBlocks_one, submatrix_one_equiv]

theorem det_extendBlock {a : ℕ} (m : Matrix (Fin a) (Fin a) ℝ) : (extendBlock m).det = m.det := by
  rw [extendBlock, det_submatrix_equiv_self, det_fromBlocks_zero₂₁, det_one, mul_one]

theorem continuous_extendBlock {a b : ℕ} :
    Continuous (extendBlock : Matrix (Fin a) (Fin b) ℝ → _) :=
  (continuous_id.matrix_fromBlocks continuous_const continuous_const
    continuous_const).matrix_submatrix _ _

theorem leftInverse_extendBlock {F : Matrix (Fin q) (Fin d) ℝ}
    (h : (F.transpose * F).det ≠ 0) : leftInverse (extendBlock F) = extendBlock (leftInverse F) := by
  have e : (extendBlock (F.transpose * F))⁻¹ = extendBlock (F.transpose * F)⁻¹ := by
    refine inv_eq_right_inv ?_
    rw [extendBlock_mul, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h), extendBlock_one]
  rw [leftInverse, leftInverse, extendBlock_transpose, extendBlock_mul, e, extendBlock_mul]

theorem extendBlock_mulVec (m : Matrix (Fin d) (Fin d) ℝ) (v : Fin (d+1) → ℝ) :
    extendBlock m *ᵥ v = Fin.snoc (m *ᵥ Fin.init v) (v (Fin.last d)) := by
  funext l
  refine Fin.lastCases ?_ (fun a => ?_) l
  · simp [extendBlock, mulVec, dotProduct, Fin.sum_univ_castSucc]
  · simp [extendBlock, mulVec, dotProduct, Fin.sum_univ_castSucc, Fin.init]

namespace FrameSimplex

variable {n : SimplexCategory}

def stabilize (s : FrameSimplex q d n) : FrameSimplex (q+1) (d+1) n where
  frame i := ⟨fun x => extendBlock (s.frame i x), continuous_extendBlock.comp (s.frame i).continuous⟩
  independent i x := by
    change ((extendBlock (s.frame i x)).transpose * extendBlock (s.frame i x)).det ≠ 0
    rw [extendBlock_transpose, extendBlock_mul, det_extendBlock]
    exact s.independent i x
  spans i j x := by
    change extendBlock (s.frame i x) * leftInverse (extendBlock (s.frame i x)) =
      extendBlock (s.frame j x) * leftInverse (extendBlock (s.frame j x))
    rw [leftInverse_extendBlock (s.independent i x), leftInverse_extendBlock (s.independent j x),
      extendBlock_mul, extendBlock_mul, s.spans i j x]

theorem linearStabilizes_cocycle (s : FrameSimplex q d n) :
    LinearStabilizes s.cocycle s.stabilize.cocycle := by
  intro i j x v
  have e : s.stabilize.cocycle i j x = extendBlock (s.cocycle i j x) := by
    change leftInverse (extendBlock (s.frame j x)) * extendBlock (s.frame i x) =
      extendBlock (leftInverse (s.frame j x) * s.frame i x)
    rw [leftInverse_extendBlock (s.independent j x), extendBlock_mul]
  rw [e, extendBlock_mulVec]

end FrameSimplex

def frameStabilize : frameNerve q d ⟶ frameNerve (q+1) (d+1) where
  app n := TypeCat.ofHom fun s => FrameSimplex.stabilize (n := n.unop) s
  naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun _ => FrameSimplex.extensionality rfl

theorem cochainPullback_frameStabilize {j : ℕ} {c : LinearStableCochain j}
    (hc : IsLinearStableCocycle c) :
    cochainPullback frameStabilize (frameCochain (q := q+1) (d := d+1) c) = frameCochain c := by
  funext s
  let p : FrameSimplex q d ⦋j⦌ := s
  exact (hc.1 d p.cocycle p.stabilize.cocycle p.isLinearBarSimplex_cocycle
    p.stabilize.isLinearBarSimplex_cocycle p.linearStabilizes_cocycle).symm

def planeInclusionFrame (A : Frame q k) : Frame (q+1) k :=
  ⟨(fromRows A.1 (0 : Matrix (Fin 1) (Fin k) ℝ)).submatrix finSumFinEquiv.symm id, by
    rw [transpose_submatrix, submatrix_mul_equiv, transpose_fromRows, fromCols_mul_fromRows,
      A.2, transpose_zero, Matrix.zero_mul, add_zero, submatrix_id_id]⟩

def planeInclusion : C(OrientedPlane q k, OrientedPlane (q+1) k) :=
  ⟨Quotient.map planeInclusionFrame (fun A B h => by
    obtain ⟨g, hg, h⟩ := h
    refine ⟨g, hg, ?_⟩
    change (fromRows B.1 0).submatrix finSumFinEquiv.symm id =
      (fromRows A.1 0).submatrix finSumFinEquiv.symm id * g
    rw [h, show (fromRows (A.1 * g) (0 : Matrix (Fin 1) (Fin k) ℝ)) = fromRows A.1 0 * g by
      rw [fromRows_mul, Matrix.zero_mul]]
    rfl),
  Continuous.quotient_map' (Continuous.subtype_mk (continuous_matrix fun i j => by
    change Continuous fun A : Frame q k =>
      fromRows A.1 (0 : Matrix (Fin 1) (Fin k) ℝ) (finSumFinEquiv.symm i) j
    rcases finSumFinEquiv.symm i with i | i
    · exact (continuous_apply_apply i j).comp continuous_subtype_val
    · exact continuous_const) _) _⟩

theorem complementMatrix_planeInclusion (P : OrientedPlane q k) :
    complementMatrix (planeInclusion P) = extendBlock (complementMatrix P) := by
  induction P using Quotient.inductionOn with
  | h A =>
    change 1 - (planeInclusionFrame A).1 * (planeInclusionFrame A).1.transpose =
      extendBlock (1 - A.1 * A.1.transpose)
    ext i j
    obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
    obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
    rcases i with i | i <;> rcases j with j | j <;>
      simp [planeInclusionFrame, extendBlock, Matrix.mul_apply, Matrix.one_apply,
        -finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right]

theorem planeTangentClass_homologyIso (hq : q = k + d) {j : ℕ} (c : LinearStableCochain j)
    (v : (freeSimplicialComplex (planeSmall q k : SSet.{0})).homology j) :
    planeTangentClass hq c ((smallSingularSubcomplexHomologyIso
      (T := TopCat.of (OrientedPlane q k)) planeCover isOpen_planeCover
        univ_subset_iUnion_planeCover j).toLinearEquiv v) =
      simplicialFreeCohomologyClass (frameCochain (q := q) (d := d) c)
        (homologyMap (freeSimplicialComplexMap (planeFrames hq)) j v) := by
  change simplicialClassPullback (planeFrames hq) j _
    ((smallSingularSubcomplexHomologyIso (T := TopCat.of (OrientedPlane q k)) planeCover
        isOpen_planeCover univ_subset_iUnion_planeCover j).toLinearEquiv.symm
      ((smallSingularSubcomplexHomologyIso (T := TopCat.of (OrientedPlane q k)) planeCover
        isOpen_planeCover univ_subset_iUnion_planeCover j).toLinearEquiv v)) = _
  rw [LinearEquiv.symm_apply_apply, simplicialClassPullback_apply_homology]

theorem freeSimplicialHomologyMap_comp_apply {T T' T'' : SSet.{0}} (u : T ⟶ T') (v : T' ⟶ T'')
    (j : ℕ) (y : (freeSimplicialComplex T).homology j) :
    homologyMap (freeSimplicialComplexMap (u ≫ v)) j y =
      homologyMap (freeSimplicialComplexMap v) j (homologyMap (freeSimplicialComplexMap u) j y) := by
  rw [freeSimplicialComplexMap_comp_exact, homologyMap_comp]
  rfl

def planeHomotopy (hq : q = k + d) (hq' : q+1 = k + (d+1)) {R : SSet.{0}}
    (a : R ⟶ planeSmall q k) (b : R ⟶ planeSmall (q+1) k)
    (h : ∀ (n : SimplexCategoryᵒᵖ) (s : R.obj n) (x : Weight n.unop),
      (TopCat.of (OrientedPlane (q+1) k)).toSSetObjEquiv n (b.app n s).val x =
        planeInclusion ((TopCat.of (OrientedPlane q k)).toSSetObjEquiv n (a.app n s).val x)) :
    SSet.Homotopy (a ≫ planeFrames hq ≫ frameStabilize) (b ≫ planeFrames hq') := by
  refine frameHomotopy _ _ fun n s i l x => ?_
  have h1 : (planeFrameSimplex hq (n := n.unop) (a.app n s)).stabilize.frame i x *
      leftInverse ((planeFrameSimplex hq (n := n.unop) (a.app n s)).stabilize.frame i x) =
      extendBlock (complementMatrix
        ((TopCat.of (OrientedPlane q k)).toSSetObjEquiv n (a.app n s).val x)) := by
    change extendBlock ((planeFrameSimplex hq (n := n.unop) (a.app n s)).frame i x) *
      leftInverse (extendBlock ((planeFrameSimplex hq (n := n.unop) (a.app n s)).frame i x)) = _
    rw [leftInverse_extendBlock
        ((planeFrameSimplex hq (n := n.unop) (a.app n s)).independent i x), extendBlock_mul,
      planeFrameSimplex_projector]
  have h2 : (planeFrameSimplex hq' (n := n.unop) (b.app n s)).frame l x *
      leftInverse ((planeFrameSimplex hq' (n := n.unop) (b.app n s)).frame l x) =
      extendBlock (complementMatrix
        ((TopCat.of (OrientedPlane q k)).toSSetObjEquiv n (a.app n s).val x)) := by
    rw [planeFrameSimplex_projector, ← complementMatrix_planeInclusion]
    exact congrArg complementMatrix (h n s x)
  exact h1.trans h2.symm

theorem planeTangentClass_inclusion (hq : q = k + d) {j : ℕ} {c : LinearStableCochain j}
    (hc : IsLinearStableCocycle c) (hq' : q+1 = k + (d+1)) :
    rationalCohomologyMap (TopCat.ofHom planeInclusion :
        TopCat.of (OrientedPlane q k) ⟶ TopCat.of (OrientedPlane (q+1) k)) j
      (planeTangentClass hq' c) = planeTangentClass hq c := by
  have hU : ∀ w : OrientedPlane q k,
      IsOpen (planeCover w ∩ planeInclusion ⁻¹' planeCover (planeInclusion w)) := fun w =>
    (isOpen_planeCover _).inter ((isOpen_planeCover _).preimage planeInclusion.continuous)
  have hcU : (univ : Set (OrientedPlane q k)) ⊆
      ⋃ w, planeCover w ∩ planeInclusion ⁻¹' planeCover (planeInclusion w) :=
    fun w _ => mem_iUnion.mpr ⟨w, mem_planeCover _, mem_planeCover _⟩
  have hR : smallSingularSubcomplex (TopCat.of (OrientedPlane q k))
      (fun w => planeCover w ∩ planeInclusion ⁻¹' planeCover (planeInclusion w)) ≤
      planeSmall q k := by
    intro n s hs
    obtain ⟨w, hw⟩ := hs
    exact ⟨w, hw.trans inter_subset_left⟩
  have hmap : ∀ w : OrientedPlane q k, ∃ w',
      (TopCat.ofHom planeInclusion :
        TopCat.of (OrientedPlane q k) ⟶ TopCat.of (OrientedPlane (q+1) k)) ''
        (planeCover w ∩ planeInclusion ⁻¹' planeCover (planeInclusion w)) ⊆ planeCover w' :=
    fun w => ⟨planeInclusion w, image_subset_iff.mpr inter_subset_right⟩
  apply LinearMap.ext
  intro z
  obtain ⟨w, rfl⟩ := (smallSingularSubcomplexHomologyIso (T := TopCat.of (OrientedPlane q k))
    _ hU hcU j).toLinearEquiv.surjective z
  have h1 := (ConcreteCategory.congr_hom (smallSingularSubcomplexHomologyIso_map
    (TopCat.ofHom planeInclusion :
      TopCat.of (OrientedPlane q k) ⟶ TopCat.of (OrientedPlane (q+1) k))
    _ planeCover hU hcU isOpen_planeCover univ_subset_iUnion_planeCover hmap j) w).symm
  have h2 := (ConcreteCategory.congr_hom (smallSingularSubcomplexHomologyIso_natural planeCover
    _ isOpen_planeCover univ_subset_iUnion_planeCover hU hcU hR j) w).symm
  refine (congrArg (planeTangentClass hq' c) h1).trans ?_
  refine Eq.trans ?_ (congrArg (planeTangentClass hq c) h2).symm
  refine (planeTangentClass_homologyIso hq' c _).trans ?_
  refine Eq.trans ?_ (planeTangentClass_homologyIso hq c _).symm
  have hst : simplicialFreeCohomologyClass (frameCochain (q := q) (d := d) c) =
      simplicialClassPullback frameStabilize j
        (simplicialFreeCohomologyClass (frameCochain (q := q+1) (d := d+1) c)) := by
    rw [simplicialClassPullback_classes _ _ (frameCochain_closed hc),
      cochainPullback_frameStabilize hc]
  rw [hst, simplicialClassPullback_apply_homology]
  refine congrArg _ ?_
  have hH := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (freeSimplicialHomologyMap_homotopy
    (planeHomotopy hq hq' (SSet.Subcomplex.homOfLE hR)
      (smallSingularSubcomplex_map (TopCat.ofHom planeInclusion :
        TopCat.of (OrientedPlane q k) ⟶ TopCat.of (OrientedPlane (q+1) k)) _ planeCover hmap)
      (fun _ _ _ => rfl)) j)) w
  exact ((freeSimplicialHomologyMap_comp_apply _ (planeFrames hq') j w).symm.trans hH.symm).trans
    ((freeSimplicialHomologyMap_comp_apply (SSet.Subcomplex.homOfLE hR)
      (planeFrames hq ≫ frameStabilize) j w).trans
        (freeSimplicialHomologyMap_comp_apply (planeFrames hq) frameStabilize j _))

theorem characteristicClassOfPolynomial_pullback {X Y : TopCat.{0}} (f : X ⟶ Y) (n i : ℕ)
    (P : MvPolynomial (Fin n) ℚ) (hP : P.IsWeightedHomogeneous (fun j => j.val+1) i)
    (p : ∀ j : Fin n, rationalCohomology Y (4*(j.val+1))) :
    rationalCohomologyMap f (4*i) (characteristicClassOfPolynomial Y n i P hP p) =
      characteristicClassOfPolynomial X n i P hP (fun j => rationalCohomologyMap f _ (p j)) := by
  unfold characteristicClassOfPolynomial
  rw [map_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [map_smul, rationalCohomologyMap_cast, characteristicCupMonomial_pullback]

theorem span_gaussClasses (hq : q = k + d) (i : ℕ)
    (c : ∀ j : Fin i, LinearStableCochain (4*(j.val+1)))
    (hgen : ∀ a : rationalCohomology (TopCat.of (OrientedPlane q k)) (4*i),
      ∃ (P : MvPolynomial (Fin i) ℚ) (hP : P.IsWeightedHomogeneous (fun j : Fin i => j.val+1) i),
        a = characteristicClassOfPolynomial (TopCat.of (OrientedPlane q k)) i i P hP
          (fun j => planeTangentClass hq (c j)))
    {ι : Type} (N : ι → ClosedOrientedManifold.{0} (4*i))
    (γ : ∀ I, (N I).space ⟶ TopCat.of (OrientedPlane q k))
    (hnum : ∀ (P : MvPolynomial (Fin i) ℚ)
      (hP : P.IsWeightedHomogeneous (fun j : Fin i => j.val+1) i),
      (∀ I, characteristicClassOfPolynomial (N I).space i i P hP
        (fun j => rationalCohomologyMap (γ I) _ (planeTangentClass hq (c j)))
          (N I).rationalFundamentalClass = 0) → P = 0) :
    Submodule.span ℚ (range fun I =>
      rationalHomologyMap (γ I) (4*i) (N I).rationalFundamentalClass) = ⊤ := by
  by_contra h
  obtain ⟨σ, hσ, h0⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top (lt_top_iff_ne_top.mpr h)
    inferInstance
  obtain ⟨P, hP, e⟩ := hgen σ
  have hP0 : P = 0 := hnum P hP fun I => by
    rw [← characteristicClassOfPolynomial_pullback, ← e]
    have hm : σ (rationalHomologyMap (γ I) (4*i) (N I).rationalFundamentalClass) ∈
        (Submodule.span ℚ (range fun I =>
          rationalHomologyMap (γ I) (4*i) (N I).rationalFundamentalClass)).map σ :=
      Submodule.mem_map_of_mem (Submodule.subset_span (mem_range_self I))
    rwa [h0, Submodule.mem_bot] at hm
  subst P
  apply hσ
  rw [e]
  unfold characteristicClassOfPolynomial
  exact Finset.sum_eq_zero fun x _ => zero_smul ℚ _

end Novikov
