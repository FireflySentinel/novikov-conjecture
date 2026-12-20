module

public import Novikov.ProjectiveStableComparison
public import Novikov.OrbitProjectiveSpectrum
public import Novikov.RelativeAssemblyBar
public import Novikov.RelativeAssemblyCharacter

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents HomologicalComplex

namespace Novikov

open AdditiveAdjoint

variable {G S : Type} [Group G] [MulAction G S]

def algebraicTransportImaginary (G S : Type) [Group G] [MulAction G S] :
    (algebraicAdjointData G S).matrixAdjointData.ProjectiveImaginary := by
  apply projectiveImaginaryOfLinear
  intro P Q f
  apply Mat_.hom_ext
  intro i j
  apply Subtype.ext
  change star (Complex.I • (f j i).val) = -(Complex.I • star (f j i).val)
  rw [star_smul, Complex.star_def, Complex.conj_I, neg_smul]

variable [MulAction.IsPretransitive G S]

private theorem regularOrbitChainMap_surjective (valid : StrictProjectiveAdTransport)
    (s : S) (hfree : ∀ (a b : G) (x : S), a • x = b • x → a = b) (q : ℤ) :
    Function.Surjective (homologyMap
      (algebraicTransportProjectiveChainMap valid (regularOrbitMap (G:=G) s)) q) := by
  let p : S →[G] G := {
    toFun := chosenOrbitLabel (G:=G) s
    map_smul' := by
      intro a x
      apply hfree _ _ s
      change chosenOrbitLabel (G:=G) s (a • x) • s = (a * chosenOrbitLabel (G:=G) s x) • s
      rw [chosenOrbitLabel_smul, mul_smul, chosenOrbitLabel_smul] }
  have hp : (regularOrbitMap (G:=G) s).comp p = MulActionHom.id G := by
    ext x
    exact chosenOrbitLabel_smul (G:=G) s x
  intro x
  refine ⟨homologyMap (algebraicTransportProjectiveChainMap valid p) q x, ?_⟩
  rw [← ConcreteCategory.comp_apply, ← homologyMap_comp,
    ← algebraicTransportProjectiveChainMap_comp, hp, algebraicTransportProjectiveChainMap_id,
    homologyMap_id, ConcreteCategory.id_apply]

theorem freeOrbitStableAugmentation_quasiIso_of_span (valid : StrictProjectiveAdTransport) (s : S)
    (hfree : ∀ (a b : G) (x : S), a • x = b • x → a = b)
    (hG : ∀ k, stableVertexSpan (algebraicAdjointData G G) k = ⊤) :
    QuasiIso (projectiveStableMap valid (algebraicAugmentFree (G:=G) (S:=S))
      (algebraicAdjointData G S) (algebraicAdjointData G G) algebraicAugmentFree_adjoint) := by
  let f := projectiveStableMap valid (algebraicAugmentFree (G:=G) (S:=S))
    (algebraicAdjointData G S) (algebraicAdjointData G G) algebraicAugmentFree_adjoint
  let m := regularOrbitMap (G:=G) s
  let g := algebraicTransportProjectiveChainMap valid m
  have hf := projectiveStableMapOfValidity_spec (algebraicAugmentFree (G:=G) (S:=S))
    (algebraicAdjointData G S) (algebraicAdjointData G G) algebraicAugmentFree_adjoint
    (valid _ _ _ _)
  have hg := projectiveStableMapOfValidity_spec (AlgebraicTransport.mapObjects m)
    (algebraicAdjointData G G) (algebraicAdjointData G S) (algebraicTransportObjectsAdjoint m)
    (valid _ _ _ _)
  change QuasiIso f
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap, ← neg_neg n]
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  have hr : Function.RightInverse (homologyMap g (- -n)) (homologyMap f (- -n)) := by
    intro x
    exact homologyMap_inverse_on_vertices _ _ _ _ g hg karoubiComplexUniqueHalf
      (algebraicTransportImaginary G G) _ _ f hf (-n) (freeAugmentationL_rightInv s (- -n)) x
      (by rw [hG]; exact Submodule.mem_top)
  have hs : Function.Surjective (homologyMap g (- -n)) :=
    regularOrbitChainMap_surjective valid s hfree (- -n)
  refine ⟨?_, hr.surjective⟩
  intro x y hxy
  obtain ⟨a,rfl⟩ := hs x
  obtain ⟨b,rfl⟩ := hs y
  rw [hr,hr] at hxy
  exact congrArg (homologyMap g (- -n)) hxy

end Novikov
