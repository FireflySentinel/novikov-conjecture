module

public import Novikov.ChainIdempotentSplit
public import Novikov.CoverCapQuasiIso
public import Mathlib.Algebra.Homology.Embedding.ExtendHomotopy

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex Preadditive

namespace Novikov

universe u v

variable {A : Type u} [Category.{v} A] [Preadditive A]
    {C F : ChainComplex A ℕ} (g : C ⟶ F) (i : F ⟶ C)
    (h : Homotopy (𝟙 C) (g ≫ i)) (n : ℕ)

def highHomotopyComponent (p q : ℕ) : C.X p ⟶ C.X q :=
  if n≤p then h.hom p q else 0

def highHomotopyProjection : C ⟶ C :=
  Homotopy.nullHomotopicMap (highHomotopyComponent g i h n)

theorem highHomotopyProjection_low (q : ℕ) (hq : q<n) :
    (highHomotopyProjection g i h n).f q=0 := by
  cases q with
  | zero =>
    rw [highHomotopyProjection,ChainComplex.nullHomotopicMap_f_zero]
    simp [highHomotopyComponent,show ¬n≤0 by omega]
  | succ q =>
    rw [highHomotopyProjection,ChainComplex.nullHomotopicMap_f_succ]
    simp [highHomotopyComponent,show ¬n≤q by omega,show ¬n≤q+1 by omega]

theorem highHomotopyProjection_boundary :
    (highHomotopyProjection g i h n).f n = h.hom n (n+1) ≫ C.d (n+1) n := by
  cases n with
  | zero => simp [highHomotopyProjection,ChainComplex.nullHomotopicMap_f_zero,highHomotopyComponent]
  | succ q =>
    rw [highHomotopyProjection,ChainComplex.nullHomotopicMap_f_succ]
    simp [highHomotopyComponent,show ¬q+1≤q by omega]

variable (hF : ∀ q, n<q → IsZero (F.X q))

include hF in
theorem highHomotopyProjection_high (q : ℕ) (hq : n<q) :
    (highHomotopyProjection g i h n).f q=𝟙 _ := by
  obtain ⟨q,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q≠0)
  have hh := h.comm (q+1)
  have hzero : (g ≫ i).f (q+1)=0 := by
    change g.f (q+1) ≫ i.f (q+1)=0
    rw [show g.f (q+1)=0 from (hF (q+1) hq).eq_of_tgt _ _,zero_comp]
  have hh' : 𝟙 (C.X (q+1)) = (Homotopy.nullHomotopicMap h.hom).f (q+1) := by
    rw [hzero,add_zero] at hh
    exact hh
  rw [hh',highHomotopyProjection,ChainComplex.nullHomotopicMap_f_succ,ChainComplex.nullHomotopicMap_f_succ]
  simp [highHomotopyComponent,show n≤q by omega,show n≤q+1 by omega]

include hF in
theorem highHomotopyProjection_idempotent :
    highHomotopyProjection g i h n ≫ highHomotopyProjection g i h n=highHomotopyProjection g i h n := by
  apply HomologicalComplex.Hom.ext
  funext q
  change (highHomotopyProjection g i h n).f q ≫ (highHomotopyProjection g i h n).f q=_
  rcases lt_trichotomy q n with hq|rfl|hq
  · rw [highHomotopyProjection_low g i h n q hq,zero_comp]
  · have he := (highHomotopyProjection g i h q).comm (q+1) q
    rw [highHomotopyProjection_high g i h q hF _ (by omega),Category.id_comp] at he
    rw [highHomotopyProjection_boundary g i h q]
    have hh := congrArg (fun a=>h.hom q (q+1) ≫ a) he
    rw [highHomotopyProjection_boundary g i h q] at hh
    simpa only [Category.assoc] using hh.symm
  · rw [highHomotopyProjection_high g i h n hF q hq,Category.id_comp]

def highHomotopyProjection_null :
    Homotopy (highHomotopyProjection g i h n) 0 :=
  Homotopy.nullHomotopy _ (by
    intro p q hpq
    simp [highHomotopyComponent,h.zero p q hpq])

variable [HasKernels A]

def boundedDominatedChain : ChainComplex A ℕ :=
  chainIdempotentKernel C (highHomotopyProjection g i h n)

def boundedDominatedChainEquiv : HomotopyEquiv (boundedDominatedChain g i h n) C :=
  chainIdempotentKernelHomotopyEquiv C (highHomotopyProjection g i h n)
    (highHomotopyProjection_idempotent g i h n hF) (highHomotopyProjection_null g i h n)

include hF in
theorem boundedDominatedChain_projective (hC : ∀ q, Projective (C.X q)) (q : ℕ) :
    Projective ((boundedDominatedChain g i h n).X q) := by
  have := hC q
  exact (chainIdempotentKernelDegreeRetract C (highHomotopyProjection g i h n)
    (highHomotopyProjection_idempotent g i h n hF) q).projective

include hF in
theorem boundedDominatedChain_zero (q : ℕ) (hq : n<q) :
    IsZero ((boundedDominatedChain g i h n).X q) := by
  change IsZero (kernel ((highHomotopyProjection g i h n).f q))
  rw [highHomotopyProjection_high g i h n hF q hq]
  apply (IsZero.iff_id_eq_zero _).mpr
  apply (cancel_mono (kernel.ι (𝟙 (C.X q)))).mp
  rw [Category.id_comp,zero_comp]
  simpa only [Category.comp_id] using kernel.condition (𝟙 (C.X q))

theorem chainFiniteDomination_cover {G : Type} [Group G] {n : ℕ}
    (M : ClosedOrientedManifold n) (f : M.space ⟶ classifyingSpace G) :
    ∃ g : equivariantSimplicialComplex (classifyingCoverSingularAction f) ⟶
      faceSupportCoverChain (classifyingCoverSingularFreeOrbit f) n M.fundamentalFreeCycle,
      Nonempty (Homotopy (g ≫ faceSupportCoverInclusion (classifyingCoverSingularFreeOrbit f) n M.fundamentalFreeCycle) (𝟙 _)) := by
  obtain ⟨g,⟨hg⟩⟩ := coverFundamentalFiniteDomination M f
  let e := ComplexShape.embeddingUpIntLE n
  obtain ⟨g',hg'⟩ := (e.extendFunctor _).map_surjective g
  refine ⟨g',?_⟩
  have hh : Homotopy (extendMap (g' ≫ faceSupportCoverInclusion
      (classifyingCoverSingularFreeOrbit f) n M.fundamentalFreeCycle) e)
      (extendMap (𝟙 (equivariantSimplicialComplex (classifyingCoverSingularAction f))) e) := by
    rw [extendMap_comp,extendMap_id]
    change extendMap g' e = g at hg'
    rw [hg']
    exact hg
  exact ⟨Homotopy.ofExtend hh⟩

end Novikov
