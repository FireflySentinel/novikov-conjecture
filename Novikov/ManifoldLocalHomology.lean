module

public import Novikov.RelativePairMap
public import Novikov.EuclideanLocalHomology

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex
open scoped Classical Simplicial BigOperators Topology

namespace Novikov

universe u

abbrev rationalLocalHomology (X : TopCat.{u}) (x : X) (n : ℕ) := (relativeSingularComplex ({x}ᶜ : Set X)).homology n

def rationalLocalHomeomorphIso {X Y : TopCat.{u}} (e : X ≃ₜ Y) (x : X) (n : ℕ) :
    rationalLocalHomology X x n ≅ rationalLocalHomology Y (e x) n :=
  (homologyFunctor (ModuleCat.{u} ℚ) (ComplexShape.down ℕ) n).mapIso (puncturedPairHomeomorphIso e x)

lemma puncture_preimage {X : TopCat.{u}} {U : Set X} {x : X} (hx : x ∈ U) :
    (Subtype.val : U → X) ⁻¹' ({x}ᶜ : Set X) = ({⟨x,hx⟩}ᶜ : Set U) := by
  ext y
  change y.1 ≠ x ↔ y ≠ ⟨x,hx⟩
  exact ⟨fun h he => h (congrArg Subtype.val he),fun h he => h (Subtype.ext he)⟩

def localOpenNeighborhoodIso (X : TopCat.{u}) [T2Space X] (U : Set X) (hU : IsOpen U) (x : X) (hx : x ∈ U) (n : ℕ) :
    rationalLocalHomology (TopCat.of U) ⟨x,hx⟩ n ≅ rationalLocalHomology X x n := by
  let A : Set X := {x}ᶜ
  have hz : closure Uᶜ ⊆ interior A := by
    rw [hU.isClosed_compl.closure_eq,isOpen_compl_singleton.interior_eq]
    intro y hy
    exact fun he => hy (Set.mem_singleton_iff.mp he ▸ hx)
  have h := relativeSingularExcision A Uᶜ hz
  rw [compl_compl] at h
  let e := asIso (homologyMap (relativeSubspaceComplexMap A U) n)
  have he : (Subtype.val : U → X) ⁻¹' A = ({⟨x,hx⟩}ᶜ : Set U) := puncture_preimage hx
  exact eqToIso (congrArg (fun V : Set U => (relativeSingularComplex (X := TopCat.of U) V).homology n) he.symm) ≪≫ e

def euclideanLocalTranslateIso (d : ℕ) (x : euclideanSpace d) (n : ℕ) : rationalLocalHomology (euclideanSpace d) x n ≅
    (relativeSingularComplex (euclideanPuncture d)).homology n := by
  let e := Homeomorph.addRight (-x)
  have he : e x = 0 := add_neg_cancel x
  exact rationalLocalHomeomorphIso (X := euclideanSpace d) (Y := euclideanSpace d) e x n ≪≫
    eqToIso (by simp only [rationalLocalHomology,he]; rfl)

def manifoldLocalEuclideanIso {d : ℕ} (M : ClosedOrientedManifold.{0} d) (x : M.space) (n : ℕ) :
    rationalLocalHomology M.space x n ≅ (relativeSingularComplex (euclideanPuncture d)).homology n := by
  letI : T2Space M.space := M.hausdorff
  letI : ChartedSpace (Fin d → ℝ) M.space := M.charts
  let e := chartAt (Fin d → ℝ) x
  have hx : x ∈ e.source := mem_chart_source _ _
  have hy : e x ∈ e.target := e.map_source hx
  let α := localOpenNeighborhoodIso M.space e.source e.open_source x hx n
  let β := rationalLocalHomeomorphIso (X := TopCat.of e.source) (Y := TopCat.of e.target) e.toHomeomorphSourceTarget ⟨x,hx⟩ n
  let γ := localOpenNeighborhoodIso (euclideanSpace d) e.target e.open_target (e x) hy n
  exact α.symm ≪≫ β ≪≫ γ ≪≫ euclideanLocalTranslateIso d (e x) n

def manifoldLocalHomologyTopEquiv {d : ℕ} (M : ClosedOrientedManifold.{0} d) (x : M.space) : rationalLocalHomology M.space x d ≃ₗ[ℚ] ℚ :=
  (manifoldLocalEuclideanIso M x d).toLinearEquiv.trans (euclideanLocalHomologyTopEquiv d)

theorem manifoldLocalHomologyOffTop {d : ℕ} (M : ClosedOrientedManifold.{0} d) (x : M.space) (n : ℕ) (hne : n ≠ d) :
    IsZero (rationalLocalHomology M.space x n) :=
  IsZero.of_iso (euclideanLocalHomologyOffTop d n hne) (manifoldLocalEuclideanIso M x n)

end Novikov
