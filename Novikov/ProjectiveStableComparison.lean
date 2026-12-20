module

public import Novikov.ProjectiveCobordismGroups
public import Novikov.ProjectiveCobordismFunctorGroups
public import Novikov.ProjectiveStableHurewicz
public import NovikovDefinitions.OrbitProjectiveSpectrum

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents HomologicalComplex Opposite
open scoped Simplicial

namespace Novikov

open AdditiveAdjoint

variable {C D : Type} [Category.{0} C] [Category.{0} D] [Preadditive C] [Preadditive D]

def stableVertexSpan (d : AdditiveAdjoint C) (k : ℤ) :
    Submodule ℚ ((canonicalProjectiveStableChains d).homology (-k)) :=
  Submodule.span ℚ (Set.range ((canonicalProjectiveStableData d).stableVertexHurewicz k))

variable (F : C ⥤ D) [F.Additive] (d : AdditiveAdjoint C) (e : AdditiveAdjoint D)
    (a : ∀ {X Y : C} (f : X ⟶ Y), F.map (d.adj X Y f) = e.adj (F.obj X) (F.obj Y) (F.map f))
    (f : canonicalProjectiveStableChains d ⟶ canonicalProjectiveStableChains e)
    (hf : IsCanonicalProjectiveStableMap F d e a f)

include hf in
theorem canonicalStableVertexImage (k : ℤ) (A : d.matrixAdjointData.ProjectiveAd k ⦋0⦌ₛ) :
    ∃ B : e.matrixAdjointData.ProjectiveAd k ⦋0⦌ₛ,
      projectiveAdVertexClass e.matrixAdjointData k B =
        projectiveSymmetricLMap F d e a (-k) (projectiveAdVertexClass d.matrixAdjointData k A) ∧
      homologyMap f (-k) ((canonicalProjectiveStableData d).stableVertexHurewicz k A) =
        (canonicalProjectiveStableData e).stableVertexHurewicz k B := by
  obtain ⟨B,hB,hmap⟩ := hf k 0 A
  refine ⟨B,?_,?_⟩
  · have hp := B.property
    rw [hB] at hp
    have he : B = ⟨_,hp⟩ := Subtype.ext hB
    rw [he]
    exact mapProjectiveAdVertexClass F d e a A hp
  · apply (canonicalProjectiveStableData d).stableVertexHurewicz_natural
    have hx (j : ℤ) (h : (0:ℤ)-k=j) :
        f.f j ((canonicalProjectiveStableData d).stableGenerator k 0 j h A) =
          (canonicalProjectiveStableData e).stableGenerator k 0 j h B := by
      subst j
      exact hmap
    exact hx (-k) (zero_sub k)

include hf in
theorem homologyMap_inverse_on_vertices
    (H : ProjectiveHomUniqueHalf (C := Mat_ C)) (J : d.matrixAdjointData.ProjectiveImaginary)
    (K : D ⥤ C) [K.Additive]
    (b : ∀ {X Y : D} (t : X ⟶ Y), K.map (e.adj X Y t) = d.adj (K.obj X) (K.obj Y) (K.map t))
    (g : canonicalProjectiveStableChains e ⟶ canonicalProjectiveStableChains d)
    (hg : IsCanonicalProjectiveStableMap K e d b g) (k : ℤ)
    (hinv : (projectiveSymmetricLMap K e d b (-k)).comp (projectiveSymmetricLMap F d e a (-k)) =
      AddMonoidHom.id _) (x : (canonicalProjectiveStableChains d).homology (-k))
    (hx : x ∈ stableVertexSpan d k) :
    homologyMap g (-k) (homologyMap f (-k) x) = x := by
  unfold stableVertexSpan at hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨A,rfl⟩ := hy
    obtain ⟨B,hB,hfA⟩ := canonicalStableVertexImage F d e a f hf k A
    obtain ⟨U,hU,hgB⟩ := canonicalStableVertexImage K e d b g hg k B
    rw [hfA,hgB]
    have hu := hU.trans ((congrArg (projectiveSymmetricLMap K e d b (-k)) hB).trans
      (DFunLike.congr_fun hinv (projectiveAdVertexClass d.matrixAdjointData k A)))
    obtain ⟨E,h₁,h₂⟩ := projectiveAdPath_of_class_eq d.matrixAdjointData H J U A hu
    exact (canonicalProjectiveStableData d).stableVertexHurewicz_edge k E U A
      (Subtype.ext h₁) (Subtype.ext h₂)
  | zero => rw [map_zero,map_zero]
  | add x y _ _ hx hy => rw [map_add,map_add,hx,hy]
  | smul r x _ hx => rw [map_smul,map_smul,hx]

def adVanishingBelow (d : AdditiveAdjoint C) (r : ℕ)
    {k : ℤ} {S : SemiSimplexCategory} (A : d.matrixAdjointData.ProjectiveAd k S) : Prop :=
  ∀ (T : SemiSimplexCategory) (f : T ⟶ S), T.len < r →
    projectiveAdRestriction d.matrixAdjointData f A =
      zeroProjectiveAdAt d.matrixAdjointData (canonicalZeroProjectiveChain C)
        (canonicalZeroProjectiveChain_isZero C) k T

theorem adVanishingBelow_cone (d : AdditiveAdjoint C) (r : ℕ)
    {k : ℤ} {S : SemiSimplexCategory} (A : d.matrixAdjointData.ProjectiveAd k S)
    (hA : adVanishingBelow d r A) :
    adVanishingBelow d (r + 1) (coneProjectiveAdAt d.matrixAdjointData (canonicalZeroProjectiveChain C)
      (canonicalZeroProjectiveChain_isZero C) A) := by
  intro T f hT
  by_cases hf : coneFaceProperty S (Over.mk f)
  · obtain ⟨U, u, rfl, hu⟩ := coneAdFace_as_cone f hf
    rw [eqToHom_refl, Category.id_comp] at hu
    rw [hu, coneProjectiveAdAt_restrict_cone]
    have hU : U.len < r := by
      change U.len + 1 < r + 1 at hT
      omega
    rw [hA U u hU, coneProjectiveAdAt_zero]
  · exact coneProjectiveAdAt_restrict_zero d.matrixAdjointData (canonicalZeroProjectiveChain C)
      (canonicalZeroProjectiveChain_isZero C) A f hf

def stableChainStageSpan (d : AdditiveAdjoint C) (r : ℕ) (j k : ℤ) :
    Submodule ℚ ((canonicalProjectiveStableChains d).X j) :=
  Submodule.span ℚ {x | ∃ (m : ℕ) (h : (m : ℤ) - k = j)
    (A : d.matrixAdjointData.ProjectiveAd k ⦋m⦌ₛ),
    adVanishingBelow d r A ∧ x = (canonicalProjectiveStableData d).stableGenerator k m j h A}

private theorem stableChainStageSpan_step (d : AdditiveAdjoint C) (r t : ℕ) (ht : t ≤ r+1)
    (j k : ℤ) :
    stableChainStageSpan d r j k ≤ stableChainStageSpan d t j (k+1) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨m, h, A, hA, rfl⟩
  let P := canonicalProjectiveStableData d
  let B := coneProjectiveAdAt d.matrixAdjointData (canonicalZeroProjectiveChain C)
    (canonicalZeroProjectiveChain_isZero C) A
  have hB : adVanishingBelow d (r + 1) B := adVanishingBelow_cone d r A hA
  exact Submodule.subset_span ⟨m + 1, by omega, B,
    fun T f hT => hB T f (by omega),
    (P.stableGenerator_suspension k m j h A B rfl).symm⟩

theorem canonicalStableChain_exists_stage (d : AdditiveAdjoint C) (j k₀ : ℤ)
    (x : (canonicalProjectiveStableChains d).X j) :
    ∃ k ≥ k₀, ∃ r : ℕ, j+k+2 < 2*(r:ℤ) ∧ x ∈ stableChainStageSpan d r j k := by
  let P := canonicalProjectiveStableData d
  let M := ⨆ k : ℤ, stableChainStageSpan d 0 j k
  have hm : ModuleCat.ofHom M.mkQ = 0 := by
    apply P.stableDegree_hom_ext j
    intro k m h A
    change M.mkQ (P.stableGenerator k m j h A) = 0
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    exact Submodule.mem_iSup_of_mem k (Submodule.subset_span ⟨m, h, A,
      fun T _ hT => (Nat.not_lt_zero T.len hT).elim, rfl⟩)
  have hx : x ∈ M := (Submodule.Quotient.mk_eq_zero _).mp (ConcreteCategory.congr_hom hm x)
  have mono : Monotone (stableChainStageSpan d 0 j) :=
    monotone_int_of_le_succ (stableChainStageSpan_step d 0 0 (by omega) j)
  obtain ⟨k,hk⟩ := (Submodule.mem_iSup_of_directed (stableChainStageSpan d 0 j)
    mono.directed_le).mp hx
  have hs (r : ℕ) : x ∈ stableChainStageSpan d r j (k+(r:ℤ)) := by
    induction r with
    | zero => simpa using hk
    | succ r ih =>
      rw [Nat.cast_succ,← add_assoc]
      exact stableChainStageSpan_step d r (r+1) le_rfl j _ ih
  let r := (max (k₀-k) (j+k+3)).toNat
  exact ⟨k+(r:ℤ), by unfold r; omega, r, by unfold r; omega, hs r⟩

end Novikov
