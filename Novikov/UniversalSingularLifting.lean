module

public import Novikov.UniversalCovering
public import Mathlib.Topology.Homotopy.Lifting

@[expose] public section

noncomputable section

open CategoryTheory Opposite Convexity Topology
open scoped Classical Simplicial unitInterval

namespace Novikov

universe u

variable {G : Type u} [Group G]

def universalProjectionMap (G : Type u) [Group G] :
    C(UniversalGroupSpace G, RealizationModel (groupNerve G)) :=
  ⟨universalGroupProjection G,(universalGroupProjection_quotientMap G).continuous⟩

abbrev simplexContinuous (X : Type u) [TopologicalSpace X] (n : ℕ) := C(SimplexWeight ⦋n⦌,X)

def simplexContraction (n : ℕ) : C(unitInterval × SimplexWeight ⦋n⦌, SimplexWeight ⦋n⦌) where
  toFun p := convexCombPair (1-p.1.val) p.1.val (sub_nonneg.mpr p.1.property.2) p.1.property.1 (by ring)
    (StdSimplex.single 0) p.2
  continuous_toFun := by
    apply (StdSimplex.isEmbedding_toFun_comp_weights ℝ _).continuous_iff.mpr
    apply continuous_pi
    intro i
    change Continuous fun p : unitInterval × SimplexWeight ⦋n⦌ => (convexCombPair (1-p.1.val) p.1.val
      (sub_nonneg.mpr p.1.property.2) p.1.property.1 (by ring) (StdSimplex.single 0) p.2).weights i
    simp only [StdSimplex.weights_convexCombPair,Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul]
    exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul continuous_const).add
      ((continuous_subtype_val.comp continuous_fst).mul ((StdSimplex.continuous_weights_apply ℝ i).comp continuous_snd))

@[simp] lemma simplexContraction_zero (n : ℕ) (t : SimplexWeight ⦋n⦌) :
    simplexContraction n (0,t) = StdSimplex.single 0 := by
  apply StdSimplex.ext
  simp [simplexContraction]

@[simp] lemma simplexContraction_one (n : ℕ) (t : SimplexWeight ⦋n⦌) :
    simplexContraction n (1,t) = t := by
  apply StdSimplex.ext
  simp [simplexContraction]

theorem universalSingularSimplex_exists_lift (n : ℕ) (s : simplexContinuous (RealizationModel (groupNerve G)) n) :
    ∃ t : simplexContinuous (UniversalGroupSpace G) n, (universalProjectionMap G).comp t = s := by
  let v : SimplexWeight ⦋n⦌ := StdSimplex.single 0
  obtain ⟨e,he⟩ := (universalGroupProjection_quotientMap G).surjective (s v)
  let H := s.comp (simplexContraction n)
  let init := ContinuousMap.const (SimplexWeight ⦋n⦌) e
  have h0 (a : SimplexWeight ⦋n⦌) : H (0,a) = universalGroupProjection G (init a) := by
    change s (simplexContraction n (0,a)) = universalGroupProjection G e
    rw [simplexContraction_zero]
    exact he.symm
  let L := (universalGroupProjection_isCoveringMap G).liftHomotopy H init h0
  let t := L.comp ((ContinuousMap.const (SimplexWeight ⦋n⦌) (1 : unitInterval)).prodMk (ContinuousMap.id _))
  refine ⟨t,?_⟩
  ext a
  have h := congrFun ((universalGroupProjection_isCoveringMap G).liftHomotopy_lifts H init h0) (1,a)
  change universalGroupProjection G (L (1,a)) = s (simplexContraction n (1,a)) at h
  rw [simplexContraction_one] at h
  exact h

def universalTranslateMap (g : G) : C(UniversalGroupSpace G,UniversalGroupSpace G) :=
  ⟨(g • ·),continuous_const_smul g⟩

theorem universalSingularSimplex_lift_unique_translate (n : ℕ) (s t : simplexContinuous (UniversalGroupSpace G) n)
    (h : (universalProjectionMap G).comp s = (universalProjectionMap G).comp t) :
    ∃ g : G, s = (universalTranslateMap g).comp t := by
  let v : SimplexWeight ⦋n⦌ := StdSimplex.single 0
  have he : universalGroupProjection G (s v) = universalGroupProjection G (t v) :=
    ContinuousMap.congr_fun h v
  obtain ⟨g,hg⟩ := (universalGroupProjection_fiber _ _).mp he
  refine ⟨g,?_⟩
  ext a
  let path : C(unitInterval,SimplexWeight ⦋n⦌) :=
    (simplexContraction n).comp ((ContinuousMap.id _).prodMk (ContinuousMap.const _ a))
  let γ := (universalProjectionMap G).comp (s.comp path)
  let cov := universalGroupProjection_isCoveringMap G
  have hγ : γ 0 = universalGroupProjection G (s v) := by
    change universalGroupProjection G (s (simplexContraction n (0,a))) = _
    rw [simplexContraction_zero]
  have hsp : s.comp path = cov.liftPath γ (s v) hγ := by
    apply (cov.eq_liftPath_iff' _).mpr
    refine ⟨rfl,?_⟩
    change s (simplexContraction n (0,a)) = s v
    rw [simplexContraction_zero]
  have htp : ((universalTranslateMap g).comp t).comp path = cov.liftPath γ (s v) hγ := by
    apply (cov.eq_liftPath_iff' _).mpr
    refine ⟨?_,?_⟩
    · ext r
      change universalGroupProjection G (g • t (path r)) = universalGroupProjection G (s (path r))
      rw [universalGroupProjection_smul]
      exact (ContinuousMap.congr_fun h (path r)).symm
    · change g • t (simplexContraction n (0,a)) = s v
      rw [simplexContraction_zero]
      exact hg
  have hv := ContinuousMap.congr_fun (hsp.trans htp.symm) 1
  change s (simplexContraction n (1,a)) = g • t (simplexContraction n (1,a)) at hv
  rw [simplexContraction_one] at hv
  exact hv

end Novikov
