module

public import Novikov.WallSurgery.LGroup.OddGroup

@[expose] public section

noncomputable section

namespace Novikov.Wall

open Matrix
open scoped Matrix

variable {π π' π'' : Type*} [Group π] [Group π'] [Group π''] {w : π →* ℤˣ} {w' : π' →* ℤˣ}
  {w'' : π'' →* ℤˣ} {k : ℕ} {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
  [DecidableEq κ]

structure OrientedHom (w : π →* ℤˣ) (w' : π' →* ℤˣ) where
  toMonoidHom : π →* π'
  comp_eq : w'.comp toMonoidHom = w

namespace OrientedHom

def id (w : π →* ℤˣ) : OrientedHom w w := ⟨MonoidHom.id π, rfl⟩

def comp (g : OrientedHom w' w'') (f : OrientedHom w w') : OrientedHom w w'' :=
  ⟨g.toMonoidHom.comp f.toMonoidHom, by
    rw [← MonoidHom.comp_assoc, g.comp_eq, f.comp_eq]⟩

variable (f : OrientedHom w w')

def ringHom : OrientedGroupRing w →+* OrientedGroupRing w' :=
  (OrientedGroupRing.toGroupRing (w := w')).symm.toRingHom.comp
    ((MonoidAlgebra.mapDomainRingHom ℤ f.toMonoidHom).comp
      (OrientedGroupRing.toGroupRing (w := w)).toRingHom)

theorem ringHom_star (x : OrientedGroupRing w) : f.ringHom (star x) = star (f.ringHom x) := by
  change MonoidAlgebra.mapDomainRingHom ℤ f.toMonoidHom
      (OrientedGroupRing.bar w x).unop =
    (OrientedGroupRing.bar w'
      (MonoidAlgebra.mapDomainRingHom ℤ f.toMonoidHom x)).unop
  change MonoidAlgebra ℤ π at x
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, MulOpposite.unop_add, hx, hy]
  | single g n =>
    have hw : w' (f.toMonoidHom g) = w g := DFunLike.congr_fun f.comp_eq g
    have hmap (h : π) (m : ℤ) : MonoidAlgebra.mapDomainRingHom ℤ f.toMonoidHom
        (MonoidAlgebra.single h m) = MonoidAlgebra.single (f.toMonoidHom h) m :=
      MonoidAlgebra.mapDomain_single
    rw [OrientedGroupRing.bar_single, hmap, OrientedGroupRing.bar_single, MulOpposite.unop_op,
      MulOpposite.unop_op, hmap, map_inv, hw]

theorem map_conjTranspose {α β : Type*} (M : Matrix α β (OrientedGroupRing w)) :
    (Mᴴ).map f.ringHom = (M.map f.ringHom)ᴴ :=
  conjTranspose_map _ fun x => f.ringHom_star x

def mapGL (ι : Type*) [Fintype ι] [DecidableEq ι] :
    GL ι (OrientedGroupRing w) →* GL ι (OrientedGroupRing w') :=
  Units.map f.ringHom.mapMatrix.toMonoidHom

theorem mapGL_mem_simpleGL {A : GL ι (OrientedGroupRing w)} (hA : A ∈ simpleGL ι) :
    f.mapGL ι A ∈ simpleGL ι := by
  set e := Fintype.equivFin ι
  rw [mem_simpleGL_iff_mk e] at hA ⊢
  have h : toGroupRingGL e (f.mapGL ι A) =
      glMap (MonoidAlgebra.mapDomainRingHom ℤ f.toMonoidHom) _ (toGroupRingGL e A) :=
    Units.ext rfl
  rw [h, ← WhiteheadGroup.map_mk, hA, map_zero]

end OrientedHom

namespace HermitianForm

variable (f : OrientedHom w w')

def map (a : HermitianForm w k ι) : HermitianForm w' k ι :=
  ofMatrix k (a.exists_ofMatrix.choose.map f.ringHom)

theorem map_ofMatrix (ψ : Matrix ι ι (OrientedGroupRing w)) :
    (ofMatrix k ψ).map f = ofMatrix k (ψ.map f.ringHom) := by
  have h := (ofMatrix (w := w) k ψ).exists_ofMatrix.choose_spec
  obtain ⟨χ, hχ⟩ := ofMatrix_eq_ofMatrix_iff.1 h.symm
  refine ofMatrix_eq_ofMatrix_iff.2 ⟨χ.map f.ringHom, ?_⟩
  rw [hχ, Matrix.map_add _ (map_add _), Matrix.map_sub _ (map_sub _),
    Matrix.map_smul _ _ (map_zsmul _ _), f.map_conjTranspose]

theorem map_comp_matrix (a : HermitianForm w k ι) (P : Matrix ι κ (OrientedGroupRing w)) :
    (a.comp P).map f = (a.map f).comp (P.map f.ringHom) := by
  obtain ⟨ψ, rfl⟩ := a.exists_ofMatrix
  rw [ofMatrix_comp, map_ofMatrix, map_ofMatrix, ofMatrix_comp, Matrix.map_mul, Matrix.map_mul,
    f.map_conjTranspose]

theorem map_reindex (a : HermitianForm w k ι) (e : ι ≃ κ) :
    (a.reindex e).map f = (a.map f).reindex e := by
  obtain ⟨ψ, rfl⟩ := a.exists_ofMatrix
  rw [ofMatrix_reindex, map_ofMatrix, map_ofMatrix, ofMatrix_reindex, submatrix_map]

theorem map_sum (a : HermitianForm w k ι) (b : HermitianForm w k κ) :
    (a.sum b).map f = (a.map f).sum (b.map f) := by
  obtain ⟨ψ, rfl⟩ := a.exists_ofMatrix
  obtain ⟨φ, rfl⟩ := b.exists_ofMatrix
  rw [ofMatrix_sum, map_ofMatrix, map_ofMatrix, map_ofMatrix, ofMatrix_sum, fromBlocks_map,
    Matrix.map_zero _ (map_zero _), Matrix.map_zero _ (map_zero _)]

omit [DecidableEq ι] in
theorem neg_ofMatrix (ψ : Matrix ι ι (OrientedGroupRing w)) :
    (ofMatrix (w := w) k ψ).neg = ofMatrix k (-ψ) := by
  refine ext' (fun x y => ?_) fun x => ?_
  · change -(star x ⬝ᵥ (ψ + sign k • ψᴴ) *ᵥ y) = star x ⬝ᵥ (-ψ + sign k • (-ψ)ᴴ) *ᵥ y
    rw [conjTranspose_neg, smul_neg, ← neg_add, neg_mulVec, dotProduct_neg]
  · change -QuadraticQuotient.mk (star x ⬝ᵥ ψ *ᵥ x) =
      QuadraticQuotient.mk (star x ⬝ᵥ (-ψ) *ᵥ x)
    rw [neg_mulVec, dotProduct_neg, map_neg]

theorem map_neg (a : HermitianForm w k ι) : a.neg.map f = (a.map f).neg := by
  obtain ⟨ψ, rfl⟩ := a.exists_ofMatrix
  rw [neg_ofMatrix, map_ofMatrix, map_ofMatrix, neg_ofMatrix]
  exact congrArg _ (Matrix.ext fun i j => _root_.map_neg f.ringHom _)

theorem map_hyperbolic (r : ℕ) : (hyperbolic w k r).map f = hyperbolic w' k r := by
  rw [hyperbolic, map_ofMatrix, hyperbolic, fromBlocks_map, Matrix.map_zero _ (map_zero _),
    Matrix.map_one _ (map_zero _) (map_one _)]

theorem gram_ofMatrix (ψ : Matrix ι ι (OrientedGroupRing w)) :
    (ofMatrix (w := w) k ψ).gram = ψ + sign k • ψᴴ := by
  refine Matrix.ext fun i j => ?_
  change star (Pi.single i 1) ⬝ᵥ _ *ᵥ Pi.single j 1 = _
  rw [mulVec_single_one, ← Pi.single_star, star_one, single_one_dotProduct, col_apply]

theorem gram_map (a : HermitianForm w k ι) : (a.map f).gram = a.gram.map f.ringHom := by
  obtain ⟨ψ, rfl⟩ := a.exists_ofMatrix
  rw [map_ofMatrix, gram_ofMatrix, gram_ofMatrix, Matrix.map_add _ (_root_.map_add _),
    Matrix.map_smul _ _ (map_zsmul _ _), f.map_conjTranspose]

theorem IsNonsingular.map {a : HermitianForm w k ι} (ha : a.IsNonsingular) :
    (a.map f).IsNonsingular := by
  obtain ⟨P, hP, hPa⟩ := ha
  refine ⟨f.mapGL ι P, f.mapGL_mem_simpleGL hP, ?_⟩
  rw [gram_map, ← hPa]
  rfl

omit [Fintype ι] [DecidableEq ι] in
theorem isIsometric_iff (a : HermitianForm w k ι) (b : HermitianForm w k κ) :
    a.IsIsometric b ↔ ∃ e : ι ≃ κ, ∃ P ∈ simpleGL (w := w) κ,
      b.comp P.val = a.reindex e := by
  constructor
  · rintro ⟨e, P, hP, hp, hs⟩
    refine ⟨e, P, hP, ext' (fun x y => ?_) fun x => ?_⟩
    · have h := hp (x ∘ e) (y ∘ e)
      simp only [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id] at h
      exact h
    · have h := hs (x ∘ e)
      simp only [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id] at h
      exact h
  · rintro ⟨e, P, hP, h⟩
    have key (x : ι → OrientedGroupRing w) : (x ∘ e.symm) ∘ e = x := by
      rw [Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id]
    refine ⟨e, P, hP, fun x y => ?_, fun x => ?_⟩
    · have h' := congrArg (fun c : HermitianForm w k κ => c.pairing (x ∘ e.symm) (y ∘ e.symm)) h
      change _ = a.pairing ((x ∘ e.symm) ∘ e) ((y ∘ e.symm) ∘ e) at h'
      rwa [key, key] at h'
    · have h' := congrArg (fun c : HermitianForm w k κ => c.selfInt (x ∘ e.symm)) h
      change _ = a.selfInt ((x ∘ e.symm) ∘ e) at h'
      rwa [key] at h'

theorem IsIsometric.map {a : HermitianForm w k ι} {b : HermitianForm w k κ}
    (h : a.IsIsometric b) : (a.map f).IsIsometric (b.map f) := by
  obtain ⟨e, P, hP, h⟩ := (isIsometric_iff a b).1 h
  refine (isIsometric_iff _ _).2 ⟨e, f.mapGL κ P, f.mapGL_mem_simpleGL hP, ?_⟩
  change (b.map f).comp (P.val.map f.ringHom) = _
  rw [← map_comp_matrix, h, map_reindex]

theorem map_id (a : HermitianForm w k ι) : a.map (OrientedHom.id w) = a := by
  obtain ⟨ψ, rfl⟩ := a.exists_ofMatrix
  rw [map_ofMatrix]
  refine congrArg _ (Matrix.ext fun i j => ?_)
  exact RingHom.congr_fun MonoidAlgebra.mapDomainRingHom_id (ψ i j)

theorem map_map (g : OrientedHom w' w'') (a : HermitianForm w k ι) :
    (a.map f).map g = a.map (g.comp f) := by
  obtain ⟨ψ, rfl⟩ := a.exists_ofMatrix
  rw [map_ofMatrix, map_ofMatrix, map_ofMatrix]
  refine congrArg _ (Matrix.ext fun i j => ?_)
  exact (RingHom.congr_fun (MonoidAlgebra.mapDomainRingHom_comp (R := ℤ) g.toMonoidHom
    f.toMonoidHom) (ψ i j)).symm

end HermitianForm

namespace SimpleHermitianForm

variable (f : OrientedHom w w')

def map (a : SimpleHermitianForm w k) : SimpleHermitianForm w' k :=
  ⟨a.rank, a.form.map f, a.isNonsingular.map f⟩

theorem map_congr {a b : SimpleHermitianForm w k} (h : IsStablyIsometric a b) :
    IsStablyIsometric (a.map f) (b.map f) := by
  obtain ⟨r, s, h⟩ := h
  have h := h.map f
  rw [HermitianForm.map_sum, HermitianForm.map_sum, HermitianForm.map_hyperbolic,
    HermitianForm.map_hyperbolic] at h
  exact ⟨r, s, h⟩

end SimpleHermitianForm

namespace EvenLGroup

variable (f : OrientedHom w w')

def map : EvenLGroup w k →+ EvenLGroup w' k :=
  AddMonoidHom.mk' (Quotient.map (SimpleHermitianForm.map f) fun _ _ h =>
    SimpleHermitianForm.map_congr f h) fun x y => by
    induction x using Quot.ind with | _ a =>
    induction y using Quot.ind with | _ b =>
    refine mk_eq_mk (SimpleHermitianForm.isStablyIsometric_of_isIsometric ?_)
    have h : ((a.add b).map f).form = ((a.map f).add (b.map f)).form := by
      change ((a.form.sum b.form).reindex finSumFinEquiv).map f =
        ((a.form.map f).sum (b.form.map f)).reindex finSumFinEquiv
      rw [HermitianForm.map_reindex, HermitianForm.map_sum]
    change ((a.add b).map f).form.IsIsometric ((a.map f).add (b.map f)).form
    rw [h]
    exact HermitianForm.IsIsometric.refl _

theorem map_mk (a : SimpleHermitianForm w k) : map f (mk a) = mk (a.map f) := rfl

theorem map_id (x : EvenLGroup w k) : map (OrientedHom.id w) x = x := by
  induction x using Quot.ind with | _ a =>
  refine mk_eq_mk (SimpleHermitianForm.isStablyIsometric_of_isIsometric ?_)
  change (a.form.map (OrientedHom.id w)).IsIsometric a.form
  rw [HermitianForm.map_id]
  exact HermitianForm.IsIsometric.refl _

theorem map_map (g : OrientedHom w' w'') (x : EvenLGroup w k) :
    map g (map f x) = map (g.comp f) x := by
  induction x using Quot.ind with | _ a =>
  refine mk_eq_mk (SimpleHermitianForm.isStablyIsometric_of_isIsometric ?_)
  change ((a.form.map f).map g).IsIsometric (a.form.map (g.comp f))
  rw [HermitianForm.map_map]
  exact HermitianForm.IsIsometric.refl _

end EvenLGroup

theorem extendMatrix_map {R S : Type*} [Ring R] [Ring S] (g : R →+* S) (e : ι ↪ κ)
    (A : Matrix ι ι R) : (extendMatrix e A).map g = extendMatrix e (A.map g) := by
  change ((fromBlocks A 0 0 1).submatrix (extendEquiv e).symm (extendEquiv e).symm).map g =
    (fromBlocks (A.map g) 0 0 1).submatrix (extendEquiv e).symm (extendEquiv e).symm
  rw [← submatrix_map, fromBlocks_map, Matrix.map_zero _ (map_zero _),
    Matrix.map_zero _ (map_zero _), Matrix.map_one _ (map_zero _) (map_one _)]

def suMap (f : OrientedHom w w') (k r : ℕ) : SU w k r →* SU w' k r :=
  ((f.mapGL (Fin r ⊕ Fin r)).comp (SU w k r).subtype).codRestrict (SU w' k r) fun U => by
    refine ⟨?_, f.mapGL_mem_simpleGL U.2.2⟩
    have h := congrArg (HermitianForm.map f) ((mem_unitaryGroup_iff_comp _ _).1 U.2.1)
    rw [HermitianForm.map_comp_matrix, HermitianForm.map_hyperbolic] at h
    exact (mem_unitaryGroup_iff_comp _ _).2 h

theorem suMap_suInclusion (f : OrientedHom w w') {r s : ℕ} (h : r ≤ s) (U : SU w k r) :
    suMap f k s (suInclusion w k h U) = suInclusion w' k h (suMap f k r U) :=
  Subtype.ext (Units.ext (extendMatrix_map f.ringHom _ U.1.val))

theorem suMap_mem_TU (f : OrientedHom w w') {r : ℕ} {U : SU w k r} (hU : U ∈ TU w k r) :
    suMap f k r U ∈ TU w' k r := by
  obtain ⟨h0, A, hA, hAU⟩ := hU
  refine ⟨?_, f.mapGL (Fin r) A, f.mapGL_mem_simpleGL hA, ?_⟩
  · change ((blockMatrix U.1).map f.ringHom).toBlocks₂₁ = 0
    refine Matrix.ext fun i j => ?_
    change f.ringHom ((blockMatrix U.1).toBlocks₂₁ i j) = 0
    rw [h0, Matrix.zero_apply, map_zero]
  · change A.val.map f.ringHom = ((blockMatrix U.1).map f.ringHom).toBlocks₁₁
    rw [hAU]
    rfl

theorem suMap_sigma (f : OrientedHom w w') : suMap f k 1 (sigma w k) = sigma w' k := by
  refine Subtype.ext (Units.ext ?_)
  change (fromBlocks 0 1 (sign k • 1) 0).map f.ringHom = fromBlocks 0 1 (sign k • 1) 0
  rw [fromBlocks_map, Matrix.map_zero _ (map_zero _),
    Matrix.map_one _ (map_zero _) (map_one _), Matrix.map_smul _ _ (map_zsmul _ _),
    Matrix.map_one _ (map_zero _) (map_one _)]

def stableMap (f : OrientedHom w w') (k : ℕ) : StableSU w k →* StableSU w' k where
  toFun := DirectLimit.lift (fun _ _ h => suInclusion w k h)
    (fun r U => StableSU.of w' k r (suMap f k r U)) fun r s h U => by
      change StableSU.of w' k r (suMap f k r U) =
        StableSU.of w' k s (suMap f k s (suInclusion w k h U))
      rw [suMap_suInclusion, StableSU.of_suInclusion]
  map_one' := by
    rw [← map_one (StableSU.of w k 0)]
    change StableSU.of w' k 0 (suMap f k 0 1) = 1
    rw [map_one, map_one]
  map_mul' x y := by
    obtain ⟨r, U, V, rfl, rfl⟩ := StableSU.exists_of₂ x y
    rw [← map_mul]
    change StableSU.of w' k r (suMap f k r (U * V)) =
      StableSU.of w' k r (suMap f k r U) * StableSU.of w' k r (suMap f k r V)
    rw [map_mul, map_mul]

theorem stableMap_of (f : OrientedHom w w') {r : ℕ} (U : SU w k r) :
    stableMap f k (StableSU.of w k r U) = StableSU.of w' k r (suMap f k r U) := rfl

theorem RU_le_comap (f : OrientedHom w w') : RU w k ≤ (RU w' k).comap (stableMap f k) := by
  refine (Subgroup.closure_le _).2 ?_
  rintro x (hx | hx)
  · obtain ⟨r, U, hU, rfl⟩ := Set.mem_iUnion.1 hx
    change stableMap f k (StableSU.of w k r U) ∈ RU w' k
    rw [stableMap_of]
    exact StableSU.of_TU_mem_RU (suMap_mem_TU f hU)
  · obtain rfl := hx
    change stableMap f k (StableSU.of w k 1 (sigma w k)) ∈ RU w' k
    rw [stableMap_of, suMap_sigma]
    exact StableSU.of_sigma_mem_RU

namespace OddLGroup

variable (f : OrientedHom w w')

def map : OddLGroup w k →+ OddLGroup w' k :=
  MonoidHom.toAdditive (QuotientGroup.map (RU w k) (RU w' k) (stableMap f k) (RU_le_comap f))

theorem map_mk {r : ℕ} (U : SU w k r) : map f (mk U) = mk (suMap f k r U) := rfl

theorem exists_mk (x : OddLGroup w k) : ∃ r, ∃ U : SU w k r, x = mk U := by
  obtain ⟨y, hy⟩ := QuotientGroup.mk_surjective (Additive.toMul x)
  obtain ⟨r, U, rfl⟩ := StableSU.exists_of y
  exact ⟨r, U, congrArg Additive.ofMul hy.symm⟩

theorem map_id (x : OddLGroup w k) : map (OrientedHom.id w) x = x := by
  obtain ⟨r, U, rfl⟩ := exists_mk x
  rw [map_mk]
  refine congrArg mk (Subtype.ext (Units.ext (Matrix.ext fun i j => ?_)))
  exact RingHom.congr_fun MonoidAlgebra.mapDomainRingHom_id (U.1.val i j)

theorem map_map (g : OrientedHom w' w'') (x : OddLGroup w k) :
    map g (map f x) = map (g.comp f) x := by
  obtain ⟨r, U, rfl⟩ := exists_mk x
  rw [map_mk, map_mk, map_mk]
  refine congrArg mk (Subtype.ext (Units.ext (Matrix.ext fun i j => ?_)))
  exact (RingHom.congr_fun (MonoidAlgebra.mapDomainRingHom_comp (R := ℤ) g.toMonoidHom
    f.toMonoidHom) (U.1.val i j)).symm

end OddLGroup

end Novikov.Wall
