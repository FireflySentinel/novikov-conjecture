module

public import NovikovDefinitions.Witt

@[expose] public section

noncomputable section

open Matrix
open scoped Matrix TensorProduct

namespace Novikov

universe u v w

namespace Witt

variable {R : Type u} [Ring R] [StarRing R]

theorem of_isometry (a b : HermitianForm R) (h : a.data.Isometry b.data) : of a = of b := by
  apply sub_eq_zero.mp
  rw [of, of, ← map_sub]
  exact (QuotientAddGroup.eq_zero_iff _).mpr (AddSubgroup.subset_closure (.isometry a b h))

theorem of_sum (a b c : HermitianForm R) (h : (a.data.orthogonalSum b.data).Isometry c.data) :
    of c = of a + of b := by
  apply sub_eq_zero.mp
  rw [← sub_sub, of, of, of, ← map_sub, ← map_sub]
  exact (QuotientAddGroup.eq_zero_iff _).mpr (AddSubgroup.subset_closure (.sum a b c h))

theorem of_hyperbolic (b : HermitianForm R) (n : ℕ) (p : Matrix (Fin n) (Fin n) R)
    (hp : p * p = p) (h : (HermitianFormData.hyperbolic p hp).Isometry b.data) : of b = 0 :=
  (QuotientAddGroup.eq_zero_iff _).mpr (AddSubgroup.subset_closure (.hyperbolic b n p hp h))

end Witt

namespace HermitianFormData

variable {R : Type u} [Ring R] [StarRing R]
    {S : Type v} [Ring S] [StarRing S] {ι : Type w} [Fintype ι]

omit [Fintype ι] in
@[simp] theorem map_conjTranspose (f : R →⋆ₙ+* S) {κ : Type*} (p : Matrix ι κ R) :
    pᴴ.map f = (p.map f)ᴴ := by ext; simp [conjTranspose_apply, map_star]

@[ext] theorem ext' {a b : HermitianFormData R ι} (hp : a.projection = b.projection)
    (hg : a.gram = b.gram) (hi : a.inverse = b.inverse) : a = b := by cases a; cases b; simp_all

@[simp] theorem map_orthogonalSum {κ : Type*} [Fintype κ] (a : HermitianFormData R ι)
    (b : HermitianFormData R κ) (f : R →⋆ₙ+* S) :
    (a.orthogonalSum b).map f = (a.map f).orthogonalSum (b.map f) := by
  ext <;> simp [map, orthogonalSum, fromBlocks_map, Matrix.map_zero]

@[simp] theorem map_hyperbolic (f : R →⋆ₙ+* S) (p : Matrix ι ι R) (hp : p * p = p) :
    (hyperbolic p hp).map f = hyperbolic (p.map f)
      (by simpa only [Matrix.map_mul] using congrArg (fun p => Matrix.map p f) hp) := by
  ext <;> simp [map, hyperbolic, fromBlocks_map, Matrix.map_zero]

end HermitianFormData

namespace Witt

variable {R : Type u} [Ring R] [StarRing R] {S : Type v} [Ring S] [StarRing S]

theorem mapAux_relations (f : R →⋆ₙ+* S) : HermitianForm.relations R ≤ (mapAux f).ker := by
  intro x hx
  change mapAux f x = 0
  change map f (QuotientAddGroup.mk' (HermitianForm.relations R) x) = 0
  have hz : QuotientAddGroup.mk' (HermitianForm.relations R) x = 0 :=
    (QuotientAddGroup.eq_zero_iff _).mpr hx
  rw [hz, map_zero]

@[simp] theorem map_of (f : R →⋆ₙ+* S) (b : HermitianForm R) : map f (of b) = of (b.map f) := by
  change mapAux f b.generator = _
  exact FreeAbelianGroup.lift_apply_of _ _

end Witt

namespace HermitianForm

variable {R : Type u} [Ring R] [StarRing R] {S : Type v} [Ring S] [StarRing S]
    {T : Type w} [Ring T] [StarRing T]

@[simp] theorem map_id (a : HermitianForm R) : a.map (NonUnitalStarRingHom.id R) = a := by
  cases a with
  | mk n a =>
    rfl

@[simp] theorem map_comp (a : HermitianForm R) (f : R →⋆ₙ+* S) (g : S →⋆ₙ+* T) :
    a.map (g.comp f) = (a.map f).map g := by
  cases a with
  | mk n a =>
    rfl

end HermitianForm

namespace Witt

variable {R : Type u} [Ring R] [StarRing R] {S : Type v} [Ring S] [StarRing S]
    {T : Type w} [Ring T] [StarRing T]

theorem hom_ext {D : Type*} [AddCommGroup D] {f g : Witt R →+ D}
    (h : ∀ b, f (of b) = g (of b)) : f = g := by
  let q := QuotientAddGroup.mk' (HermitianForm.relations R)
  have heq : f.comp q = g.comp q := FreeAbelianGroup.lift_ext _ _ h
  apply AddMonoidHom.ext
  intro x
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk'_surjective (HermitianForm.relations R) x
  exact DFunLike.congr_fun heq y

@[simp] theorem map_id : map (NonUnitalStarRingHom.id R) = AddMonoidHom.id (Witt R) := by
  apply hom_ext
  intro b
  simp

@[simp] theorem map_comp (f : R →⋆ₙ+* S) (g : S →⋆ₙ+* T) :
    map (g.comp f) = (map g).comp (map f) := by
  apply hom_ext
  intro b
  simp

end Witt

namespace RationalWitt

variable {R : Type u} [Ring R] [StarRing R] {S : Type v} [Ring S] [StarRing S]

@[simp] theorem map_tmul (f : R →⋆ₙ+* S) (q : ℚ) (x : Witt R) :
    map f (q ⊗ₜ[ℤ] x) = q ⊗ₜ[ℤ] Witt.map f x := TensorProduct.map_tmul _ _ _ _

@[simp] theorem map_of (f : R →⋆ₙ+* S) (b : HermitianForm R) :
    map f (of b) = of (b.map f) := by simp [of]

@[simp] theorem map_id : map (NonUnitalStarRingHom.id R) = LinearMap.id := by
  apply TensorProduct.ext'
  intro q x
  change map (NonUnitalStarRingHom.id R) (q ⊗ₜ[ℤ] x) = q ⊗ₜ[ℤ] x
  rw [map_tmul, Witt.map_id, AddMonoidHom.id_apply]

@[simp] theorem map_comp {T : Type w} [Ring T] [StarRing T]
    (f : R →⋆ₙ+* S) (g : S →⋆ₙ+* T) : map (g.comp f) = (map g).comp (map f) := by
  apply TensorProduct.ext'
  intro q x
  change map (g.comp f) (q ⊗ₜ[ℤ] x) = map g (map f (q ⊗ₜ[ℤ] x))
  simp only [map_tmul, Witt.map_comp, AddMonoidHom.comp_apply]

theorem hom_ext {T : Type*} [AddCommGroup T] [Module ℤ T] {f g : RationalWitt R →ₗ[ℤ] T}
    (h : ∀ q b, f (q ⊗ₜ[ℤ] Witt.of b) = g (q ⊗ₜ[ℤ] Witt.of b)) : f = g := by
  apply TensorProduct.ext'
  intro q x
  let qmap := (TensorProduct.mk ℤ ℚ (Witt R) q).toAddMonoidHom
  have hh : f.toAddMonoidHom.comp qmap = g.toAddMonoidHom.comp qmap := Witt.hom_ext (h q)
  exact DFunLike.congr_fun hh x

end RationalWitt

section Unitization

variable (A : Type u) [NonUnitalRing A] [StarRing A] [Module ℂ A]
    [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [StarModule ℂ A]

omit [StarModule ℂ A] in
@[simp] theorem augmentation_scalarSection : (augmentation A).comp (scalarSection A) =
    NonUnitalStarRingHom.id ℂ := by ext; rfl

theorem reducedClass_zero_of_vanishing (h : Subsingleton (ReducedRationalWitt A))
    (x : RationalWitt (Unitization ℂ A)) :
    x = RationalWitt.map (scalarSection A) (RationalWitt.map (augmentation A) x) := by
  let aug := RationalWitt.map (augmentation A)
  let inc := RationalWitt.map (scalarSection A)
  have hsplit : aug.comp inc = LinearMap.id := by
    rw [← RationalWitt.map_comp, augmentation_scalarSection, RationalWitt.map_id]
  let y := x - inc (aug x)
  have hy : y ∈ aug.ker := by
    change aug (x - inc (aug x)) = 0
    rw [map_sub, ← LinearMap.comp_apply, hsplit, LinearMap.id_apply, sub_self]
  have hz : (⟨y, hy⟩ : ReducedRationalWitt A) = 0 := Subsingleton.elim _ _
  exact sub_eq_zero.mp (congrArg Subtype.val hz)

theorem reducedRationalWitt_subsingleton_iff : Subsingleton (ReducedRationalWitt A) ↔
    ∀ x : RationalWitt (Unitization ℂ A),
      x = RationalWitt.map (scalarSection A) (RationalWitt.map (augmentation A) x) := by
  constructor
  · exact reducedClass_zero_of_vanishing A
  · intro h
    apply subsingleton_of_forall_eq 0
    intro x
    apply Subtype.ext
    have hx := h x.val
    replace hx : x.val = 0 := by rwa [LinearMap.mem_ker.mp x.property, map_zero] at hx
    exact hx

end Unitization

end Novikov
