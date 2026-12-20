module

public import Novikov.ProjectiveStableComparison
public import Novikov.ProjectiveStableHurewiczAdditivity
public import Novikov.OrbitProjectiveSpectrum
public import NovikovDefinitions.ReducedProjectiveL

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents HomologicalComplex
open scoped Simplicial TensorProduct

namespace Novikov

open AdditiveAdjoint

variable {C D : Type} [Category.{0} C] [Category.{0} D] [Preadditive C] [Preadditive D]

def canonicalStableRationalHurewicz (d : AdditiveAdjoint C)
    (H : ProjectiveHomUniqueHalf (C := Mat_ C)) (J : d.matrixAdjointData.ProjectiveImaginary)
    (k : ℤ) : (ℚ ⊗[ℤ] d.matrixAdjointData.ProjectiveSymmetricL (-k)) →ₗ[ℚ]
      (canonicalProjectiveStableChains d).homology (-k) :=
  projectiveStableRationalHurewicz d.matrixAdjointData H J (canonicalZeroProjectiveChain C)
    (canonicalZeroProjectiveChain_isZero C) k

theorem canonicalStableRationalHurewicz_tmul_vertex (d : AdditiveAdjoint C)
    (H : ProjectiveHomUniqueHalf (C := Mat_ C)) (J : d.matrixAdjointData.ProjectiveImaginary)
    (k : ℤ) (r : ℚ) (A : d.matrixAdjointData.ProjectiveAd k ⦋0⦌ₛ) :
    canonicalStableRationalHurewicz d H J k
      (r ⊗ₜ[ℤ] projectiveAdVertexClass d.matrixAdjointData k A) =
      r • (canonicalProjectiveStableData d).stableVertexHurewicz k A := by
  let e := projectiveCobordismPiZeroEquiv d.matrixAdjointData H J k
  have he : e.symm (projectiveAdVertexClass d.matrixAdjointData k A) = Quot.mk _ A :=
    e.symm_apply_apply (Quot.mk _ A)
  let z := canonicalZeroProjectiveChain C
  let hz := canonicalZeroProjectiveChain_isZero C
  calc
    _ = r • projectiveStableHurewiczL d.matrixAdjointData H J z hz k
        (projectiveAdVertexClass d.matrixAdjointData k A) :=
      projectiveStableRationalHurewicz_tmul d.matrixAdjointData H J z hz k r _
    _ = _ := congrArg (fun q => r • projectiveStableHurewiczAt d.matrixAdjointData z hz k q) he

theorem canonicalStableRationalHurewicz_range (d : AdditiveAdjoint C)
    (H : ProjectiveHomUniqueHalf (C := Mat_ C)) (J : d.matrixAdjointData.ProjectiveImaginary)
    (k : ℤ) : LinearMap.range (canonicalStableRationalHurewicz d H J k) = stableVertexSpan d k := by
  apply le_antisymm
  · rintro y ⟨x, rfl⟩
    induction x using TensorProduct.inductionOn with
    | tmul r x =>
      obtain ⟨q, rfl⟩ := projectiveCobordismPiZeroToL_surj d.matrixAdjointData k x
      obtain ⟨A, rfl⟩ := Quot.exists_rep q
      change canonicalStableRationalHurewicz d H J k
        (r ⊗ₜ[ℤ] projectiveAdVertexClass d.matrixAdjointData k A) ∈ _
      rw [canonicalStableRationalHurewicz_tmul_vertex]
      exact Submodule.smul_mem _ r (Submodule.subset_span ⟨A, rfl⟩)
    | add x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  · apply Submodule.span_le.mpr
    rintro _ ⟨A, rfl⟩
    refine ⟨1 ⊗ₜ[ℤ] projectiveAdVertexClass d.matrixAdjointData k A, ?_⟩
    exact (canonicalStableRationalHurewicz_tmul_vertex d H J k 1 A).trans (one_smul ℚ _)

theorem canonicalStableRationalHurewicz_spherical (d : AdditiveAdjoint C)
    (H : ProjectiveHomUniqueHalf (C := Mat_ C)) (J : d.matrixAdjointData.ProjectiveImaginary)
    (m : ℕ) (l k : ℤ) (h : (m : ℤ) - l = -k)
    (A : d.matrixAdjointData.ProjectiveAd l ⦋m⦌ₛ)
    (hA : projectiveSphericalSimplexAt d.matrixAdjointData (canonicalZeroProjectiveChain C)
      (canonicalZeroProjectiveChain_isZero C) l m A) :
    let P := canonicalProjectiveStableData d
    let S := P.stableVertexShortComplex k
    ∃ hc : S.g (P.stableGenerator l m (-k) h A) = 0,
      (P.stableVertexDegreeHomologyIso k).inv
        (ShortComplex.cycleClass S (P.stableGenerator l m (-k) h A) hc) ∈
        LinearMap.range (canonicalStableRationalHurewicz d H J k) := by
  intro P S
  obtain ⟨B, hB, -, -⟩ := projectiveSphericalSimplexAt_stable_vertex d.matrixAdjointData
    (canonicalZeroProjectiveChain C) (canonicalZeroProjectiveChain_isZero C) m l k h A hA
  let a := P.stableGenerator l m (-k) h A
  let b := P.stableGenerator k 0 (-k) (zero_sub k) B
  have hab : a = b := hB
  have hb : S.g b = 0 := P.stableGenerator_boundary_vertex k (-k) (zero_sub k) B
  have hc : S.g a = 0 := (congrArg (fun t : S.X₂ => S.g t) hab).trans hb
  refine ⟨hc, ?_⟩
  rw [canonicalStableRationalHurewicz_range]
  apply Submodule.subset_span
  refine ⟨B, ?_⟩
  have hl : ShortComplex.cycleClass S b hb = ShortComplex.cycleClass S a hc :=
    (ShortComplex.cycleClass_eq_iff S b a hb hc).mpr
      ⟨0, (map_zero S.f.hom).trans (sub_eq_zero.mpr hab.symm).symm⟩
  exact congrArg (fun t : S.homology => (P.stableVertexDegreeHomologyIso k).inv t) hl

variable (F : C ⥤ D) [F.Additive] (d : AdditiveAdjoint C) (e : AdditiveAdjoint D)
    (a : ∀ {X Y : C} (f : X ⟶ Y), F.map (d.adj X Y f) = e.adj (F.obj X) (F.obj Y) (F.map f))
    (f : canonicalProjectiveStableChains d ⟶ canonicalProjectiveStableChains e)

theorem canonicalStableRationalHurewicz_natural
    (hf : IsCanonicalProjectiveStableMap F d e a f)
    (Hd : ProjectiveHomUniqueHalf (C := Mat_ C)) (Jd : d.matrixAdjointData.ProjectiveImaginary)
    (He : ProjectiveHomUniqueHalf (C := Mat_ D)) (Je : e.matrixAdjointData.ProjectiveImaginary)
    (k : ℤ) (x : ℚ ⊗[ℤ] d.matrixAdjointData.ProjectiveSymmetricL (-k)) :
    homologyMap f (-k) (canonicalStableRationalHurewicz d Hd Jd k x) =
      canonicalStableRationalHurewicz e He Je k
        (TensorProduct.map LinearMap.id (projectiveSymmetricLMap F d e a (-k)).toIntLinearMap x) := by
  induction x using TensorProduct.inductionOn with
  | tmul r x =>
    obtain ⟨q, rfl⟩ := projectiveCobordismPiZeroToL_surj d.matrixAdjointData k x
    obtain ⟨A, rfl⟩ := Quot.exists_rep q
    change homologyMap f (-k) (canonicalStableRationalHurewicz d Hd Jd k
      (r ⊗ₜ[ℤ] projectiveAdVertexClass d.matrixAdjointData k A)) =
      canonicalStableRationalHurewicz e He Je k
        (TensorProduct.map LinearMap.id (projectiveSymmetricLMap F d e a (-k)).toIntLinearMap
          (r ⊗ₜ[ℤ] projectiveAdVertexClass d.matrixAdjointData k A))
    obtain ⟨B, hB, hmap⟩ := canonicalStableVertexImage F d e a f hf k A
    rw [TensorProduct.map_tmul, LinearMap.id_apply, AddMonoidHom.coe_toIntLinearMap, ← hB,
      canonicalStableRationalHurewicz_tmul_vertex, canonicalStableRationalHurewicz_tmul_vertex,
      map_smul, hmap]
  | add x y hx hy => simp only [map_add, hx, hy]

section Rings

variable {R S : Type} [Ring R] [StarRing R] [Ring S] [StarRing S]

def stableRingRationalHurewiczAt
    (H : ProjectiveHomUniqueHalf (C := Mat_ (SingleObj R)))
    (J : (singleObjAdjointData R).matrixAdjointData.ProjectiveImaginary)
    (n k : ℤ) (h : -k = n) :
    (ℚ ⊗[ℤ] RingProjectiveL R n) →ₗ[ℚ]
      (canonicalProjectiveStableChains (singleObjAdjointData R)).homology n := by
  subst n
  exact canonicalStableRationalHurewicz (singleObjAdjointData R) H J k

def stableRingRationalHurewicz
    (H : ProjectiveHomUniqueHalf (C := Mat_ (SingleObj R)))
    (J : (singleObjAdjointData R).matrixAdjointData.ProjectiveImaginary) (n : ℤ) :
    (ℚ ⊗[ℤ] RingProjectiveL R n) →ₗ[ℚ]
      (canonicalProjectiveStableChains (singleObjAdjointData R)).homology n :=
  stableRingRationalHurewiczAt H J n (-n) (neg_neg n)

private theorem stableRingRationalHurewiczAt_natural
    (HR : ProjectiveHomUniqueHalf (C := Mat_ (SingleObj R)))
    (JR : (singleObjAdjointData R).matrixAdjointData.ProjectiveImaginary)
    (HS : ProjectiveHomUniqueHalf (C := Mat_ (SingleObj S)))
    (JS : (singleObjAdjointData S).matrixAdjointData.ProjectiveImaginary)
    (g : R →+* S) (hg : ∀ x, g (star x) = star (g x))
    (n k : ℤ) (h : -k = n) (x : rationalProjectiveRingL R n) :
    homologyMap (projectiveStableMap strictProjectiveAdTransport (ringFunctor g)
      (singleObjAdjointData R) (singleObjAdjointData S) (fun t => hg t)) n
      (stableRingRationalHurewiczAt HR JR n k h x) =
    stableRingRationalHurewiczAt HS JS n k h (rationalProjectiveRingLMap g hg n x) := by
  subst n
  let F := ringFunctor g
  let d := singleObjAdjointData R
  let e := singleObjAdjointData S
  let a : ∀ {X Y : SingleObj R} (t : X ⟶ Y), F.map (d.adj X Y t) = e.adj (F.obj X) (F.obj Y) (F.map t) :=
    fun t => hg t
  let v {q : ℤ} {T : SemiSimplexCategory} (A : d.matrixAdjointData.ProjectiveAd q T) :=
    strictProjectiveAdTransport F d e a A
  exact canonicalStableRationalHurewicz_natural F d e a (projectiveStableMapOfValidity F d e a v)
    (projectiveStableMapOfValidity_spec F d e a v) HR JR HS JS k x

theorem stableRingRationalHurewicz_natural
    (HR : ProjectiveHomUniqueHalf (C := Mat_ (SingleObj R)))
    (JR : (singleObjAdjointData R).matrixAdjointData.ProjectiveImaginary)
    (HS : ProjectiveHomUniqueHalf (C := Mat_ (SingleObj S)))
    (JS : (singleObjAdjointData S).matrixAdjointData.ProjectiveImaginary)
    (g : R →+* S) (hg : ∀ x, g (star x) = star (g x)) (n : ℤ) (x : rationalProjectiveRingL R n) :
    homologyMap (projectiveStableMap strictProjectiveAdTransport (ringFunctor g)
      (singleObjAdjointData R) (singleObjAdjointData S) (fun t => hg t)) n
      (stableRingRationalHurewicz HR JR n x) =
    stableRingRationalHurewicz HS JS n (rationalProjectiveRingLMap g hg n x) :=
  stableRingRationalHurewiczAt_natural HR JR HS JS g hg n (-n) (neg_neg n) x

end Rings

end Novikov
