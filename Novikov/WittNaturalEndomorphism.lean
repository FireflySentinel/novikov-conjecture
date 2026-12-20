module

public import Novikov.WittProjection
public import Novikov.WittPositiveProjectionTrace
public import Novikov.WittEquiv
public import Novikov.WittMorita
public import Novikov.ReducedWittContinuity
public import Novikov.CoefficientSignature
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Topology.UniformSpace.Matrix

@[expose] public section

noncomputable section

open scoped Matrix TensorProduct
open Matrix

attribute [local instance] Matrix.linftyOpNonUnitalNormedRing Matrix.linftyOpNormedSpace

namespace Novikov

theorem Witt.map_orthogonal_add {R S : Type*} [Ring R] [StarRing R] [Ring S] [StarRing S]
    (f g h : R →⋆ₙ+* S) (hs : ∀ a, h a = f a + g a) (ho : ∀ a b, f a * g b = 0) :
    Witt.map h = Witt.map f + Witt.map g := by
  have ho' (a b : R) : g a * f b = 0 := by
    have e := congrArg star (ho (star b) (star a))
    rwa [star_mul, ← map_star, ← map_star, star_star, star_star, star_zero] at e
  apply Witt.hom_ext
  intro b
  rw [AddMonoidHom.add_apply, ← Witt.ofData_fin b, Witt.map_ofData, Witt.map_ofData,
    Witt.map_ofData, ← Witt.ofData_sum]
  have hm (M : Matrix (Fin b.size) (Fin b.size) R) : M.map h = M.map f + M.map g := by
    ext i j
    exact hs _
  have h₁ (M N : Matrix (Fin b.size) (Fin b.size) R) : M.map f * N.map g = 0 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.map_apply, ho, Finset.sum_const_zero, Matrix.zero_apply]
  have h₂ (M N : Matrix (Fin b.size) (Fin b.size) R) : M.map g * N.map f = 0 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.map_apply, ho', Finset.sum_const_zero, Matrix.zero_apply]
  have hf (M N : Matrix (Fin b.size) (Fin b.size) R) : M.map f * N.map f = (M * N).map f :=
    Matrix.map_mul.symm
  have hg (M N : Matrix (Fin b.size) (Fin b.size) R) : M.map g * N.map g = (M * N).map g :=
    Matrix.map_mul.symm
  apply Witt.ofData_isometry
  refine
    { forward := fromRows (b.data.projection.map f) (b.data.projection.map g)
      backward := fromCols (b.data.projection.map f) (b.data.projection.map g)
      forward_corner := ?_
      backward_corner := ?_
      backward_forward := ?_
      forward_backward := ?_
      preserves_gram := ?_ }
  · change fromBlocks (b.data.projection.map f) 0 0 (b.data.projection.map g) *
      fromRows (b.data.projection.map f) (b.data.projection.map g) * b.data.projection.map h = _
    rw [fromBlocks_mul_fromRows, fromRows_mul]
    simp only [Matrix.zero_mul, add_zero, zero_add, hf, hg, hm, Matrix.mul_add, h₁, h₂,
      b.data.projection_sq]
  · change b.data.projection.map h * fromCols (b.data.projection.map f) (b.data.projection.map g) *
      fromBlocks (b.data.projection.map f) 0 0 (b.data.projection.map g) = _
    rw [mul_fromCols, fromCols_mul_fromBlocks]
    simp only [Matrix.mul_zero, add_zero, zero_add, hf, hg, hm, Matrix.add_mul, h₁, h₂,
      b.data.projection_sq]
  · change fromCols (b.data.projection.map f) (b.data.projection.map g) *
      fromRows (b.data.projection.map f) (b.data.projection.map g) = b.data.projection.map h
    rw [fromCols_mul_fromRows, hf, hg, b.data.projection_sq, hm]
  · change fromRows (b.data.projection.map f) (b.data.projection.map g) *
      fromCols (b.data.projection.map f) (b.data.projection.map g) =
      fromBlocks (b.data.projection.map f) 0 0 (b.data.projection.map g)
    rw [fromRows_mul_fromCols, hf, hg, h₁, h₂, b.data.projection_sq]
  · change (fromRows (b.data.projection.map f) (b.data.projection.map g))ᴴ *
      fromBlocks (b.data.gram.map f) 0 0 (b.data.gram.map g) *
      fromRows (b.data.projection.map f) (b.data.projection.map g) = b.data.gram.map h
    rw [conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromBlocks,
      fromCols_mul_fromRows]
    simp only [Matrix.mul_zero, add_zero, zero_add,
      ← Matrix.conjTranspose_map f (map_star f), ← Matrix.conjTranspose_map g (map_star g),
      hf, hg, b.data.gram_corner, hm]

def wittInrHom (E : Type) [Ring E] [StarRing E] [Algebra ℂ E] [StarModule ℂ E] :
    E →⋆ₙ+* Unitization ℂ E where
  toFun a := (a : Unitization ℂ E)
  map_mul' a b := Unitization.inr_mul ℂ a b
  map_zero' := Unitization.inr_zero ℂ
  map_add' a b := Unitization.inr_add ℂ a b
  map_star' a := Unitization.inr_star a

theorem RationalWitt.map_rat_smul_eq {R S : Type} [Ring R] [StarRing R] [Ring S] [StarRing S]
    (f : R →⋆ₙ+* S) (μ : ℚ) (z : RationalWitt R) :
    RationalWitt.map f (μ • z) = μ • RationalWitt.map f z := by
  induction z using TensorProduct.inductionOn with
  | tmul q w => rfl
  | add x y hx hy => rw [smul_add, map_add, map_add, hx, hy, smul_add]

section Reduced

variable (E : Type) [Ring E] [StarRing E] [Algebra ℂ E] [StarModule ℂ E]

def reducedRationalWittOfRational : RationalWitt E →+ ReducedRationalWitt E where
  toFun z := ⟨RationalWitt.map (wittInrHom E) z, by
    apply LinearMap.mem_ker.mpr
    have h : (augmentation E).comp (wittInrHom E) = 0 := by
      apply NonUnitalStarRingHom.ext
      intro a
      rfl
    have h0 : Witt.map (0 : E →⋆ₙ+* ℂ) = 0 := by
      have h := Witt.map_orthogonal_add (0 : E →⋆ₙ+* ℂ) 0 0 (fun _ => (add_zero _).symm)
        (fun _ _ => mul_zero _)
      exact left_eq_add.mp h
    have e := DFunLike.congr_fun (RationalWitt.map_comp (wittInrHom E) (augmentation E)) z
    rw [h] at e
    refine e.symm.trans ?_
    clear e
    induction z using TensorProduct.inductionOn with
    | tmul q w =>
      change q ⊗ₜ[ℤ] (Witt.map (0 : E →⋆ₙ+* ℂ) w) = 0
      rw [h0, AddMonoidHom.zero_apply, TensorProduct.tmul_zero]
    | add x y hx hy => rw [map_add, hx, hy, add_zero]⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' x y := Subtype.ext (map_add _ x y)

end Reduced

theorem reducedRationalWittOfRational_natural {D E : Type} [Ring D] [StarRing D] [Algebra ℂ D]
    [StarModule ℂ D] [Ring E] [StarRing E] [Algebra ℂ E] [StarModule ℂ E] (f : D →⋆ₙₐ[ℂ] E) (z : RationalWitt D) :
    reducedRationalWittMap f (reducedRationalWittOfRational D z) =
      reducedRationalWittOfRational E (RationalWitt.map (NonUnitalStarRingHom.ofClass f) z) := by
  apply Subtype.ext
  change RationalWitt.map (unitizationStarMap f) (RationalWitt.map (wittInrHom D) z) =
    RationalWitt.map (wittInrHom E) (RationalWitt.map (NonUnitalStarRingHom.ofClass f) z)
  have h : (unitizationStarMap f).comp (wittInrHom D) =
      (wittInrHom E).comp (NonUnitalStarRingHom.ofClass f) := by
    apply NonUnitalStarRingHom.ext
    intro a
    change Unitization.starMap f (a : Unitization ℂ D) = (f a : Unitization ℂ E)
    exact Unitization.starMap_inr f a
  have e₁ := DFunLike.congr_fun (RationalWitt.map_comp (wittInrHom D) (unitizationStarMap f)) z
  have e₂ := DFunLike.congr_fun
    (RationalWitt.map_comp (NonUnitalStarRingHom.ofClass f) (wittInrHom E)) z
  rw [h] at e₁
  exact e₁.symm.trans e₂

theorem reducedRationalWittOfRational_surjective_unital (E : Type) [Ring E] [StarRing E]
    [Algebra ℂ E] [StarModule ℂ E]
    (y : ReducedRationalWitt E) :
    reducedRationalWittOfRational E (RationalWitt.map (NonUnitalStarRingHom.ofClass
      (Unitization.starLift (NonUnitalStarAlgHom.id ℂ E))) y.val) = y := by
  let π : Unitization ℂ E →⋆ₙ+* E :=
    NonUnitalStarRingHom.ofClass (Unitization.starLift (NonUnitalStarAlgHom.id ℂ E))
  let s : ℂ →⋆ₙ+* Unitization ℂ E :=
    { toFun := fun c => c • (1 - (1 : E))
      map_zero' := zero_smul _ _
      map_add' := fun a b => add_smul _ _ _
      map_mul' := fun a b => by
        have h : (1 - (1 : E) : Unitization ℂ E) * (1 - (1 : E)) = 1 - (1 : E) := by
          rw [sub_mul, one_mul, mul_sub, mul_one, ← Unitization.inr_mul, mul_one, sub_self,
            sub_zero]
        rw [smul_mul_smul_comm, h]
      map_star' := fun a => by
        rw [star_smul, star_sub, star_one, ← Unitization.inr_star, star_one] }
  have hπ (x : Unitization ℂ E) : π x = algebraMap ℂ E x.fst + x.snd := rfl
  have hsum (x : Unitization ℂ E) : (NonUnitalStarRingHom.id (Unitization ℂ E)) x =
      (wittInrHom E).comp π x + s.comp (augmentation E) x := by
    change x = ((π x : E) : Unitization ℂ E) + x.fst • (1 - (1 : E))
    rw [hπ, Algebra.algebraMap_eq_smul_one, Unitization.inr_add, Unitization.inr_smul, smul_sub]
    conv_lhs => rw [← Unitization.inl_fst_add_inr_snd_eq x]
    rw [← Unitization.algebraMap_eq_inl, Algebra.algebraMap_eq_smul_one]
    abel
  have horth (a b : Unitization ℂ E) :
      (wittInrHom E).comp π a * s.comp (augmentation E) b = 0 := by
    change ((π a : E) : Unitization ℂ E) * (b.fst • (1 - (1 : E))) = 0
    rw [mul_smul_comm, mul_sub, mul_one, ← Unitization.inr_mul, mul_one, sub_self, smul_zero]
  have h := Witt.map_orthogonal_add _ _ _ hsum horth
  have h' : RationalWitt.map (NonUnitalStarRingHom.id (Unitization ℂ E)) y.val =
      RationalWitt.map ((wittInrHom E).comp π) y.val +
        RationalWitt.map (s.comp (augmentation E)) y.val := by
    induction y.val using TensorProduct.inductionOn with
    | tmul q w =>
      change q ⊗ₜ[ℤ] (Witt.map (NonUnitalStarRingHom.id (Unitization ℂ E)) w) =
        q ⊗ₜ[ℤ] (Witt.map ((wittInrHom E).comp π) w) +
          q ⊗ₜ[ℤ] (Witt.map (s.comp (augmentation E)) w)
      rw [h, AddMonoidHom.add_apply, TensorProduct.tmul_add]
    | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]; abel
  have hz : RationalWitt.map (s.comp (augmentation E)) y.val = 0 := by
    rw [RationalWitt.map_comp, LinearMap.comp_apply]
    have hy : RationalWitt.map (augmentation E) y.val = 0 := y.property
    rw [hy, map_zero]
  rw [RationalWitt.map_id, LinearMap.id_apply, hz, add_zero, RationalWitt.map_comp] at h'
  exact Subtype.ext h'.symm

section TwistedCorner

variable {R : Type} [Ring R] [StarRing R] [Algebra ℂ R] [StarModule ℂ R]
  {d : Type} [Fintype d] [DecidableEq d] (b : HermitianFormData R d)

omit [Algebra ℂ R] [StarModule ℂ R] [DecidableEq d] in
theorem HermitianFormData.inverse_projection : b.inverse * b.projectionᴴ = b.inverse := by
  conv_rhs => rw [← b.inverse_corner]
  conv_lhs => rw [← b.inverse_corner]
  rw [Matrix.mul_assoc, ← conjTranspose_mul, b.projection_sq]

omit [Algebra ℂ R] [StarModule ℂ R] [DecidableEq d] in
theorem HermitianFormData.projection_gram : b.projectionᴴ * b.gram = b.gram := by
  conv_rhs => rw [← b.gram_corner]
  conv_lhs => rw [← b.gram_corner]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← conjTranspose_mul, b.projection_sq]

def cornerSubalgebra : NonUnitalSubalgebra ℂ (Matrix d d R) where
  carrier := {m | b.projection * m = m ∧ m * b.projection = m}
  add_mem' ha hb := ⟨by rw [Matrix.mul_add, ha.1, hb.1], by rw [Matrix.add_mul, ha.2, hb.2]⟩
  zero_mem' := ⟨Matrix.mul_zero _, Matrix.zero_mul _⟩
  mul_mem' {m n} ha hb := ⟨by rw [← Matrix.mul_assoc, ha.1], by rw [Matrix.mul_assoc, hb.2]⟩
  smul_mem' c m hm := ⟨by rw [Matrix.mul_smul, hm.1], by rw [Matrix.smul_mul, hm.2]⟩

instance : Ring (cornerSubalgebra b) :=
  { (inferInstance : NonUnitalRing (cornerSubalgebra b)) with
    one := ⟨b.projection, b.projection_sq, b.projection_sq⟩
    one_mul := fun m => Subtype.ext m.property.1
    mul_one := fun m => Subtype.ext m.property.2 }

instance : Algebra ℂ (cornerSubalgebra b) :=
  Algebra.ofModule (fun c x y => smul_mul_assoc c x y) (fun c x y => mul_smul_comm c x y)

omit [StarModule ℂ R] [DecidableEq d] in
theorem cornerSubalgebra_star_mem (m : cornerSubalgebra b) :
    b.inverse * m.valᴴ * b.gram ∈ cornerSubalgebra b :=
  ⟨by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, b.projection_inverse],
    by rw [Matrix.mul_assoc, b.gram_projection]⟩

instance : StarRing (cornerSubalgebra b) where
  star m := ⟨b.inverse * m.valᴴ * b.gram, cornerSubalgebra_star_mem b m⟩
  star_involutive m := by
    apply Subtype.ext
    change b.inverse * (b.inverse * m.valᴴ * b.gram)ᴴ * b.gram = m.val
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, b.gram_selfAdjoint,
      b.inverse_selfAdjoint]
    calc
      _ = (b.inverse * b.gram) * m.val * (b.inverse * b.gram) := by
        simp only [Matrix.mul_assoc]
      _ = m.val := by rw [b.inverse_gram, m.property.1, m.property.2]
  star_mul m n := by
    apply Subtype.ext
    change b.inverse * (m.val * n.val)ᴴ * b.gram =
      (b.inverse * n.valᴴ * b.gram) * (b.inverse * m.valᴴ * b.gram)
    have h : b.projectionᴴ * m.valᴴ = m.valᴴ := by rw [← conjTranspose_mul, m.property.2]
    calc
      _ = b.inverse * n.valᴴ * (b.projectionᴴ * m.valᴴ) * b.gram := by
        rw [h, conjTranspose_mul]
        simp only [Matrix.mul_assoc]
      _ = _ := by
        rw [← b.gram_inverse]
        simp only [Matrix.mul_assoc]
  star_add m n := by
    apply Subtype.ext
    change b.inverse * (m.val + n.val)ᴴ * b.gram =
      b.inverse * m.valᴴ * b.gram + b.inverse * n.valᴴ * b.gram
    rw [conjTranspose_add, Matrix.mul_add, Matrix.add_mul]

instance : StarModule ℂ (cornerSubalgebra b) where
  star_smul c m := by
    apply Subtype.ext
    change b.inverse * (c • m.val)ᴴ * b.gram = star c • (b.inverse * m.valᴴ * b.gram)
    rw [conjTranspose_smul, Matrix.mul_smul, Matrix.smul_mul]

def cornerVal {ι κ : Type} (M : Matrix ι κ (cornerSubalgebra b)) : Matrix ι κ (Matrix d d R) :=
  M.map Subtype.val

omit [StarModule ℂ R] [DecidableEq d] in
theorem cornerVal_mul {ι κ μ : Type} [Fintype κ] (M : Matrix ι κ (cornerSubalgebra b))
    (N : Matrix κ μ (cornerSubalgebra b)) :
    cornerVal b (M * N) = cornerVal b M * cornerVal b N := by
  ext1 i j
  change ((∑ k, M i k * N k j : cornerSubalgebra b) : Matrix d d R) = ∑ k, (M i k).val * (N k j).val
  rw [AddSubmonoidClass.coe_finsetSum]
  rfl

section

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

omit [StarModule ℂ R] [DecidableEq d] in
theorem cornerVal_conjTranspose (M : Matrix ι κ (cornerSubalgebra b)) :
    cornerVal b Mᴴ = diagonal (fun _ : κ => b.inverse) * (cornerVal b M)ᴴ *
      diagonal (fun _ : ι => b.gram) := by
  ext1 i j
  rw [mul_diagonal, diagonal_mul]
  rfl

omit [StarModule ℂ R] [DecidableEq d] [Fintype κ] [DecidableEq κ] in
theorem cornerVal_left (M : Matrix ι κ (cornerSubalgebra b)) :
    diagonal (fun _ : ι => b.projection) * cornerVal b M = cornerVal b M := by
  ext1 i j
  rw [diagonal_mul]
  exact (M i j).property.1

omit [StarModule ℂ R] [DecidableEq d] [Fintype ι] [DecidableEq ι] in
theorem cornerVal_right (M : Matrix ι κ (cornerSubalgebra b)) :
    cornerVal b M * diagonal (fun _ : κ => b.projection) = cornerVal b M := by
  ext1 i j
  rw [mul_diagonal]
  exact (M i j).property.2

omit [StarModule ℂ R] [DecidableEq d] [Fintype ι] [DecidableEq ι] in
theorem cornerVal_adjoint_left (M : Matrix ι κ (cornerSubalgebra b)) :
    diagonal (fun _ : κ => b.projectionᴴ) * (cornerVal b M)ᴴ = (cornerVal b M)ᴴ := by
  have h := congrArg conjTranspose (cornerVal_right b M)
  rwa [conjTranspose_mul, diagonal_conjTranspose] at h

omit [StarModule ℂ R] [DecidableEq d] [Fintype κ] [DecidableEq κ] in
theorem cornerVal_adjoint_right (M : Matrix ι κ (cornerSubalgebra b)) :
    (cornerVal b M)ᴴ * diagonal (fun _ : ι => b.projectionᴴ) = (cornerVal b M)ᴴ := by
  have h := congrArg conjTranspose (cornerVal_left b M)
  rwa [conjTranspose_mul, diagonal_conjTranspose] at h

omit [Algebra ℂ R] [StarModule ℂ R] [DecidableEq d] [Fintype κ] [DecidableEq κ] in
theorem diagonal_gram_mul_inverse :
    diagonal (fun _ : ι => b.gram) * diagonal (fun _ : ι => b.inverse) =
      diagonal (fun _ : ι => b.projectionᴴ) := by
  rw [diagonal_mul_diagonal, b.gram_inverse]

omit [Algebra ℂ R] [StarModule ℂ R] [DecidableEq d] [Fintype κ] [DecidableEq κ] in
theorem diagonal_inverse_mul_gram :
    diagonal (fun _ : ι => b.inverse) * diagonal (fun _ : ι => b.gram) =
      diagonal (fun _ : ι => b.projection) := by
  rw [diagonal_mul_diagonal, b.inverse_gram]

omit [Algebra ℂ R] [StarModule ℂ R] [DecidableEq d] [Fintype ι] [Fintype κ] [DecidableEq κ] in
theorem diagonal_gram_adjoint :
    (diagonal (fun _ : ι => b.gram))ᴴ = diagonal (fun _ : ι => b.gram) := by
  rw [diagonal_conjTranspose]
  congr 1
  funext _
  exact b.gram_selfAdjoint

omit [StarModule ℂ R] [DecidableEq d] [Fintype κ] [DecidableEq κ] in
theorem diagonal_gram_twisted (M : Matrix ι ι (cornerSubalgebra b)) :
    diagonal (fun _ : ι => b.gram) * cornerVal b Mᴴ =
      (cornerVal b M)ᴴ * diagonal (fun _ : ι => b.gram) := by
  rw [cornerVal_conjTranspose, ← Matrix.mul_assoc, ← Matrix.mul_assoc, diagonal_gram_mul_inverse,
    cornerVal_adjoint_left]

end

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

def HermitianFormData.untwist (A : HermitianFormData (cornerSubalgebra b) ι) :
    HermitianFormData (Matrix d d R) ι where
  projection := cornerVal b A.projection
  gram := diagonal (fun _ => b.gram) * cornerVal b A.gram
  inverse := cornerVal b A.inverse * diagonal (fun _ => b.inverse)
  projection_sq := by rw [← cornerVal_mul, A.projection_sq]
  gram_corner := by
    have h := congrArg (fun M => diagonal (fun _ : ι => b.gram) * cornerVal b M) A.gram_corner
    simp only [cornerVal_mul] at h
    rwa [← Matrix.mul_assoc, ← Matrix.mul_assoc, diagonal_gram_twisted, Matrix.mul_assoc
      (cornerVal b A.projection)ᴴ] at h
  gram_selfAdjoint := by
    rw [conjTranspose_mul, diagonal_gram_adjoint, ← diagonal_gram_twisted, A.gram_selfAdjoint]
  inverse_corner := by
    have h := congrArg (fun M => cornerVal b M * diagonal (fun _ : ι => b.inverse)) A.inverse_corner
    simp only [cornerVal_mul, cornerVal_conjTranspose] at h
    have k : diagonal (fun _ : ι => b.gram) * diagonal (fun _ : ι => b.inverse) =
        diagonal (fun _ : ι => b.projectionᴴ) := diagonal_gram_mul_inverse b
    have l : diagonal (fun _ : ι => b.inverse) * diagonal (fun _ : ι => b.projectionᴴ) =
        diagonal (fun _ : ι => b.inverse) := by
      rw [diagonal_mul_diagonal, b.inverse_projection]
    simp only [Matrix.mul_assoc] at h ⊢
    rwa [k, cornerVal_adjoint_right] at h
  inverse_gram := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (diagonal _) (diagonal _), diagonal_inverse_mul_gram,
      cornerVal_left, ← cornerVal_mul, A.inverse_gram]
  gram_inverse := by
    have h := congrArg (cornerVal b) A.gram_inverse
    rw [cornerVal_mul, cornerVal_conjTranspose] at h
    calc
      _ = diagonal (fun _ : ι => b.gram) * (cornerVal b A.gram * cornerVal b A.inverse) *
          diagonal (fun _ : ι => b.inverse) := by simp only [Matrix.mul_assoc]
      _ = (diagonal (fun _ : ι => b.gram) * diagonal (fun _ : ι => b.inverse)) *
          (cornerVal b A.projection)ᴴ *
          (diagonal (fun _ : ι => b.gram) * diagonal (fun _ : ι => b.inverse)) := by
        rw [h]
        simp only [Matrix.mul_assoc]
      _ = (cornerVal b A.projection)ᴴ := by
        rw [diagonal_gram_mul_inverse, cornerVal_adjoint_left, cornerVal_adjoint_right]

def HermitianFormData.Isometry.untwist {A : HermitianFormData (cornerSubalgebra b) ι}
    {B : HermitianFormData (cornerSubalgebra b) κ} (h : A.Isometry B) :
    (HermitianFormData.untwist b A).Isometry (HermitianFormData.untwist b B) where
  forward := cornerVal b h.forward
  backward := cornerVal b h.backward
  forward_corner := by
    change cornerVal b B.projection * cornerVal b h.forward * cornerVal b A.projection = _
    rw [← cornerVal_mul, ← cornerVal_mul, h.forward_corner]
  backward_corner := by
    change cornerVal b A.projection * cornerVal b h.backward * cornerVal b B.projection = _
    rw [← cornerVal_mul, ← cornerVal_mul, h.backward_corner]
  backward_forward := by
    change _ = cornerVal b A.projection
    rw [← cornerVal_mul, h.backward_forward]
  forward_backward := by
    change _ = cornerVal b B.projection
    rw [← cornerVal_mul, h.forward_backward]
  preserves_gram := by
    change (cornerVal b h.forward)ᴴ * (diagonal (fun _ : κ => b.gram) * cornerVal b B.gram) *
      cornerVal b h.forward = diagonal (fun _ : ι => b.gram) * cornerVal b A.gram
    have e := congrArg (fun M => diagonal (fun _ : ι => b.gram) * cornerVal b M) h.preserves_gram
    simp only [cornerVal_mul, cornerVal_conjTranspose] at e
    have k : diagonal (fun _ : ι => b.gram) * diagonal (fun _ : ι => b.inverse) =
        diagonal (fun _ : ι => b.projectionᴴ) := diagonal_gram_mul_inverse b
    simp only [Matrix.mul_assoc] at e ⊢
    rwa [← Matrix.mul_assoc (diagonal fun _ : ι => b.gram), k,
      ← Matrix.mul_assoc (diagonal fun _ : ι => b.projectionᴴ), cornerVal_adjoint_left] at e

omit [StarModule ℂ R] [Fintype κ] [DecidableEq κ] in
theorem Witt.ofData_untwist_hyperbolic (p : Matrix ι ι (cornerSubalgebra b)) (hp : p * p = p) :
    Witt.ofData (HermitianFormData.untwist b (HermitianFormData.hyperbolic p hp)) = 0 := by
  let Q := cornerVal b p
  let G := diagonal (fun _ : ι => b.gram)
  let H := diagonal (fun _ : ι => b.inverse)
  have hQ : Q * Q = Q := by rw [← cornerVal_mul, hp]
  have hQs : Qᴴ * Qᴴ = Qᴴ := by rw [← conjTranspose_mul, hQ]
  have hS : cornerVal b pᴴ = H * Qᴴ * G := cornerVal_conjTranspose b p
  have hGH : G * H = diagonal (fun _ : ι => b.projectionᴴ) := diagonal_gram_mul_inverse b
  have hGS : G * cornerVal b pᴴ = Qᴴ * G := diagonal_gram_twisted b p
  have hGHQ : G * H * Qᴴ = Qᴴ := by rw [hGH, cornerVal_adjoint_left]
  have hQGH : Qᴴ * (G * H) = Qᴴ := by rw [hGH, cornerVal_adjoint_right]
  have h₁ : Qᴴ * G * (H * Qᴴ * G) = Qᴴ * G := by
    calc
      _ = Qᴴ * (G * H * Qᴴ) * G := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hGHQ, hQs]
  have h₂ : H * Qᴴ * G * (H * Qᴴ) = H * Qᴴ := by
    calc
      _ = H * Qᴴ * (G * H * Qᴴ) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hGHQ, Matrix.mul_assoc, hQs]
  have h₃ : H * Qᴴ * (Qᴴ * G) = H * Qᴴ * G := by
    rw [← Matrix.mul_assoc, Matrix.mul_assoc H, hQs]
  have h₄ : Qᴴ * G * (H * Qᴴ) = Qᴴ := by
    calc
      _ = Qᴴ * (G * H * Qᴴ) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hGHQ, hQs]
  have i : (HermitianFormData.untwist b (HermitianFormData.hyperbolic p hp)).Isometry
      (HermitianFormData.hyperbolic Q hQ) := by
    have proj : (HermitianFormData.untwist b (HermitianFormData.hyperbolic p hp)).projection =
        fromBlocks Q 0 0 (H * Qᴴ * G) := by
      change cornerVal b (fromBlocks p 0 0 pᴴ) = _
      rw [← hS]
      exact fromBlocks_map _ _ _ _ _
    have gram : (HermitianFormData.untwist b (HermitianFormData.hyperbolic p hp)).gram =
        fromBlocks 0 (Qᴴ * G) (G * Q) 0 := by
      change diagonal (fun _ : ι ⊕ ι => b.gram) * cornerVal b (fromBlocks 0 pᴴ p 0) = _
      have d : diagonal (fun _ : ι ⊕ ι => b.gram) = fromBlocks G 0 0 G := by
        rw [fromBlocks_diagonal]
        congr 1
        funext x
        cases x <;> rfl
      have v : cornerVal b (fromBlocks 0 pᴴ p 0) = fromBlocks 0 (cornerVal b pᴴ) Q 0 :=
        fromBlocks_map _ _ _ _ _
      rw [d, v, fromBlocks_multiply]
      simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, hGS]
    refine
      { forward := fromBlocks Q 0 0 (Qᴴ * G)
        backward := fromBlocks Q 0 0 (H * Qᴴ)
        forward_corner := ?_
        backward_corner := ?_
        backward_forward := ?_
        forward_backward := ?_
        preserves_gram := ?_ }
    · rw [proj]
      change fromBlocks Q 0 0 Qᴴ * _ * _ = _
      simp only [fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
      rw [hQ, hQ, ← Matrix.mul_assoc Qᴴ, hQs, h₁]
    · rw [proj]
      change _ * _ * fromBlocks Q 0 0 Qᴴ = _
      simp only [fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
      rw [hQ, hQ, h₂, Matrix.mul_assoc, hQs]
    · rw [proj]
      simp only [fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
      rw [hQ, h₃]
    · change _ = fromBlocks Q 0 0 Qᴴ
      simp only [fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
      rw [hQ, h₄]
    · rw [gram]
      change (fromBlocks Q 0 0 (Qᴴ * G))ᴴ * fromBlocks 0 Qᴴ Q 0 * _ = _
      have s : (Qᴴ * G)ᴴ = G * Q := by
        rw [conjTranspose_mul, conjTranspose_conjTranspose, diagonal_gram_adjoint]
      simp only [fromBlocks_conjTranspose, conjTranspose_zero, fromBlocks_multiply, s,
        Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
      rw [← Matrix.mul_assoc (Qᴴ * Qᴴ), hQs, hQs, Matrix.mul_assoc G Q Q, hQ,
        Matrix.mul_assoc G Q Q, hQ]
  rw [Witt.ofData_isometry _ _ i, Witt.ofData_hyperbolic]

omit [StarModule ℂ R] in
theorem HermitianFormData.untwist_sum (A : HermitianFormData (cornerSubalgebra b) ι)
    (B : HermitianFormData (cornerSubalgebra b) κ) :
    HermitianFormData.untwist b (A.orthogonalSum B) =
      (HermitianFormData.untwist b A).orthogonalSum (HermitianFormData.untwist b B) := by
  have d : diagonal (fun _ : ι ⊕ κ => b.gram) =
      fromBlocks (diagonal fun _ : ι => b.gram) 0 0 (diagonal fun _ : κ => b.gram) := by
    rw [fromBlocks_diagonal]
    congr 1
    funext x
    cases x <;> rfl
  have d' : diagonal (fun _ : ι ⊕ κ => b.inverse) =
      fromBlocks (diagonal fun _ : ι => b.inverse) 0 0 (diagonal fun _ : κ => b.inverse) := by
    rw [fromBlocks_diagonal]
    congr 1
    funext x
    cases x <;> rfl
  have v (M : Matrix ι ι (cornerSubalgebra b)) (N : Matrix κ κ (cornerSubalgebra b)) :
      cornerVal b (fromBlocks M 0 0 N) = fromBlocks (cornerVal b M) 0 0 (cornerVal b N) :=
    fromBlocks_map _ _ _ _ _
  apply HermitianFormData.ext'
  · exact v _ _
  · change diagonal (fun _ : ι ⊕ κ => b.gram) * cornerVal b (fromBlocks A.gram 0 0 B.gram) = _
    rw [d, v, fromBlocks_multiply]
    simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
    rfl
  · change cornerVal b (fromBlocks A.inverse 0 0 B.inverse) *
      diagonal (fun _ : ι ⊕ κ => b.inverse) = _
    rw [d', v, fromBlocks_multiply]
    simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
    rfl

def Witt.untwistAux : FreeAbelianGroup (HermitianForm (cornerSubalgebra b)) →+
    Witt (Matrix d d R) :=
  FreeAbelianGroup.lift fun c => Witt.ofData (HermitianFormData.untwist b c.data)

omit [StarModule ℂ R] in
theorem Witt.untwistAux_relations :
    HermitianForm.relations (cornerSubalgebra b) ≤ (Witt.untwistAux b).ker := by
  apply (AddSubgroup.closure_le _).mpr
  intro x hx
  change HermitianForm.WittRelation (cornerSubalgebra b) x at hx
  change Witt.untwistAux b x = 0
  cases hx with
  | isometry a c h =>
    simp only [map_sub, Witt.untwistAux, HermitianForm.generator, FreeAbelianGroup.lift_apply_of]
    exact sub_eq_zero.mpr (Witt.ofData_isometry _ _ (h.untwist b))
  | sum a c e h =>
    simp only [map_sub, Witt.untwistAux, HermitianForm.generator, FreeAbelianGroup.lift_apply_of]
    rw [← Witt.ofData_isometry _ _ (h.untwist b), HermitianFormData.untwist_sum, Witt.ofData_sum]
    abel
  | hyperbolic c n p hp h =>
    simp only [Witt.untwistAux, HermitianForm.generator, FreeAbelianGroup.lift_apply_of]
    rw [← Witt.ofData_isometry _ _ (h.untwist b), Witt.ofData_untwist_hyperbolic]

def Witt.cornerRetraction : Witt (cornerSubalgebra b) →+ Witt R :=
  (Witt.flatten R d).comp (QuotientAddGroup.lift _ (Witt.untwistAux b)
    (Witt.untwistAux_relations b))

omit [StarModule ℂ R] in
theorem Witt.cornerRetraction_of (c : HermitianForm (cornerSubalgebra b)) :
    Witt.cornerRetraction b (Witt.of c) = Witt.flatten R d (Witt.ofData (HermitianFormData.untwist b c.data)) := by
  change Witt.flatten R d (Witt.untwistAux b c.generator) = _
  exact congrArg (Witt.flatten R d) (FreeAbelianGroup.lift_apply_of _ _)

omit [StarModule ℂ R] in
theorem Witt.cornerRetraction_ofData (A : HermitianFormData (cornerSubalgebra b) ι) :
    Witt.cornerRetraction b (Witt.ofData A) = Witt.flatten R d (Witt.ofData (HermitianFormData.untwist b A)) := by
  rw [Witt.ofData, Witt.cornerRetraction_of]
  have h := (A.reindexIsometry (Fintype.equivFin ι)).untwist b
  exact congrArg (Witt.flatten R d) (Witt.ofData_isometry _ _ h).symm

end TwistedCorner

section Embedding

variable {R : Type} [NormedRing R] [NormedAlgebra ℂ R] [StarRing R] [StarModule ℂ R]
  [ContinuousStar R] [CompleteSpace R] {d : Type} [Fintype d] [DecidableEq d]
  (b : HermitianFormData R d)

instance : @ContinuousStar (cornerSubalgebra b)
    (@PseudoMetricSpace.toUniformSpace (cornerSubalgebra b) inferInstance).toTopologicalSpace _ := by
  have h : Continuous fun m : cornerSubalgebra b => star m :=
    Continuous.subtype_mk ((continuous_const.mul
      continuous_subtype_val.matrix_conjTranspose).mul continuous_const) _
  exact ⟨h⟩

instance : @CompleteSpace (cornerSubalgebra b)
    (@PseudoMetricSpace.toUniformSpace (cornerSubalgebra b) inferInstance) := by
  have h : IsClosed (cornerSubalgebra b : Set (Matrix d d R)) :=
    (isClosed_eq (continuous_const.mul continuous_id) continuous_id).inter
      (isClosed_eq (continuous_id.mul continuous_const) continuous_id)
  exact h.completeSpace_coe

end Embedding

def complexPointClass : Witt ℂ :=
  Witt.ofData (HermitianFormData.positiveProjection (1 : Matrix (Fin 1) (Fin 1) ℂ) (one_mul 1)
    conjTranspose_one)

def formCorner {R : Type} [Ring R] [StarRing R] (a : HermitianForm R) :
    HermitianFormData R (Fin a.size ⊕ Unit) :=
  a.data.orthogonalSum (HermitianFormData.positiveProjection (1 : Matrix Unit Unit R) (one_mul 1)
    conjTranspose_one)

theorem exists_cornerRealization (R : Type) [NormedRing R] [NormedAlgebra ℂ R] [StarRing R]
    [StarModule ℂ R] [ContinuousStar R] [CompleteSpace R] (a : HermitianForm R) :
    ∃ (ι : R →⋆ₙₐ[ℂ] cornerSubalgebra (formCorner a))
      (f : ℂ →⋆ₙₐ[ℂ] cornerSubalgebra (formCorner a)), Continuous ι ∧ Continuous f ∧
      Witt.map (NonUnitalStarRingHom.ofClass ι) (Witt.of a) =
        Witt.map (NonUnitalStarRingHom.ofClass f) complexPointClass ∧
      ∀ w : ReducedRationalWitt R, reducedRationalWittMap ι w = 0 → w = 0 := by
  let p := a.data.projection
  let b := formCorner a
  have hp : p * p = p := a.data.projection_sq
  let e₁ : cornerSubalgebra b := ⟨fromBlocks p 0 0 0, by
    change fromBlocks p 0 0 1 * fromBlocks p 0 0 0 = fromBlocks p 0 0 0
    simp [fromBlocks_multiply, hp], by
    change fromBlocks p 0 0 0 * fromBlocks p 0 0 1 = fromBlocks p 0 0 0
    simp [fromBlocks_multiply, hp]⟩
  have he : e₁ * e₁ = e₁ := by
    apply Subtype.ext
    change fromBlocks p 0 0 0 * fromBlocks p 0 0 0 = fromBlocks p 0 0 0
    simp [fromBlocks_multiply, hp]
  have hes : star e₁ = e₁ := by
    apply Subtype.ext
    change b.inverse * (fromBlocks p 0 0 0)ᴴ * b.gram = fromBlocks p 0 0 0
    change fromBlocks a.data.inverse 0 0 1 * (fromBlocks p 0 0 0)ᴴ *
      fromBlocks a.data.gram 0 0 1 = fromBlocks p 0 0 0
    simp only [fromBlocks_conjTranspose, conjTranspose_zero, fromBlocks_multiply,
      Matrix.mul_zero, Matrix.zero_mul, add_zero]
    rw [a.data.inverse_projection, a.data.inverse_gram]
  let ι : R →⋆ₙₐ[ℂ] cornerSubalgebra b :=
    { toFun := fun r => ⟨fromBlocks 0 0 0 (Matrix.of fun _ _ => r), by
        change fromBlocks p 0 0 1 * fromBlocks 0 0 0 (Matrix.of fun _ _ => r) = _
        simp [fromBlocks_multiply], by
        change fromBlocks 0 0 0 (Matrix.of fun _ _ => r) * fromBlocks p 0 0 1 = _
        simp [fromBlocks_multiply]⟩
      map_smul' := fun z r => by
        apply Subtype.ext
        change fromBlocks 0 0 0 (Matrix.of fun _ _ => z • r) =
          z • fromBlocks 0 0 0 (Matrix.of fun _ _ => r)
        rw [fromBlocks_smul, smul_zero, smul_zero, smul_zero]
        rfl
      map_zero' := by
        apply Subtype.ext
        change fromBlocks 0 0 0 (Matrix.of fun _ _ : Unit => (0 : R)) = 0
        exact fromBlocks_zero
      map_add' := fun r s => by
        apply Subtype.ext
        change fromBlocks 0 0 0 (Matrix.of fun _ _ => r + s) =
          fromBlocks 0 0 0 (Matrix.of fun _ _ => r) + fromBlocks 0 0 0 (Matrix.of fun _ _ => s)
        rw [fromBlocks_add, add_zero, add_zero, add_zero]
        rfl
      map_mul' := fun r s => by
        apply Subtype.ext
        change fromBlocks 0 0 0 (Matrix.of fun _ _ => r * s) =
          fromBlocks 0 0 0 (Matrix.of fun _ _ => r) * fromBlocks 0 0 0 (Matrix.of fun _ _ => s)
        have h : (Matrix.of fun _ _ : Unit => r * s) =
            (Matrix.of fun _ _ : Unit => r) * (Matrix.of fun _ _ : Unit => s) := by
          ext i j
          simp [Matrix.mul_apply]
        simp [fromBlocks_multiply, h]
      map_star' := fun r => by
        apply Subtype.ext
        change fromBlocks 0 0 0 (Matrix.of fun _ _ => star r) =
          fromBlocks a.data.inverse 0 0 1 * (fromBlocks 0 0 0 (Matrix.of fun _ _ => r))ᴴ *
            fromBlocks a.data.gram 0 0 1
        simp only [fromBlocks_conjTranspose, conjTranspose_zero, fromBlocks_multiply,
          Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.one_mul, Matrix.mul_one]
        rfl }
  have hι : Continuous ι := Continuous.subtype_mk (continuous_const.matrix_fromBlocks
    continuous_const continuous_const (continuous_matrix fun _ _ => continuous_id)) _
  let f : ℂ →⋆ₙₐ[ℂ] cornerSubalgebra b :=
    { toFun := fun z => z • e₁
      map_smul' := fun z w => mul_smul z w e₁
      map_zero' := zero_smul _ _
      map_add' := fun z w => add_smul _ _ _
      map_mul' := fun z w => by
        change (z * w) • e₁ = (z • e₁) * (w • e₁)
        rw [smul_mul_smul_comm, he]
      map_star' := fun z => by
        rw [star_smul, hes] }
  have hf : Continuous f := continuous_id.smul continuous_const
  have key : Witt.map (NonUnitalStarRingHom.ofClass ι) (Witt.of a) =
      Witt.map (NonUnitalStarRingHom.ofClass f) complexPointClass := by
    rw [complexPointClass, ← Witt.ofData_fin a, Witt.map_ofData, Witt.map_ofData]
    symm
    apply Witt.ofData_isometry
    let F : Matrix (Fin a.size) (Fin 1) (cornerSubalgebra b) := Matrix.of fun i _ =>
      ⟨fromBlocks 0 0 (Matrix.of fun _ j => p i j) 0, by
        change fromBlocks p 0 0 1 * fromBlocks 0 0 (Matrix.of fun _ j => p i j) 0 = _
        simp [fromBlocks_multiply], by
        change fromBlocks 0 0 (Matrix.of fun _ j => p i j) 0 * fromBlocks p 0 0 1 = _
        have h : (Matrix.of fun (_ : Unit) j => p i j) * p =
            Matrix.of fun (_ : Unit) j => p i j := by
          ext x j
          exact congrFun (congrFun hp i) j
        simp [fromBlocks_multiply, h]⟩
    let B : Matrix (Fin 1) (Fin a.size) (cornerSubalgebra b) := Matrix.of fun _ j =>
      ⟨fromBlocks 0 (Matrix.of fun i _ => p i j) 0 0, by
        change fromBlocks p 0 0 1 * fromBlocks 0 (Matrix.of fun i _ => p i j) 0 0 = _
        have h : p * (Matrix.of fun i (_ : Unit) => p i j) =
            Matrix.of fun i (_ : Unit) => p i j := by
          ext i x
          exact congrFun (congrFun hp i) j
        simp [fromBlocks_multiply, h], by
        change fromBlocks 0 (Matrix.of fun i _ => p i j) 0 0 * fromBlocks p 0 0 1 = _
        simp [fromBlocks_multiply]⟩
    have hFB (i j : Fin a.size) : F i 0 * B 0 j = ι (p i j) := by
      apply Subtype.ext
      change fromBlocks 0 0 (Matrix.of fun _ k => p i k) 0 *
        fromBlocks 0 (Matrix.of fun k _ => p k j) 0 0 =
          fromBlocks 0 0 0 (Matrix.of fun _ _ => p i j)
      have h : (Matrix.of fun (_ : Unit) k => p i k) * (Matrix.of fun k (_ : Unit) => p k j) =
          Matrix.of fun (_ _ : Unit) => p i j := by
        ext x y
        exact congrFun (congrFun hp i) j
      simp [fromBlocks_multiply, h]
    have hBF : ∑ i, B 0 i * F i 0 = e₁ := by
      apply Subtype.ext
      rw [AddSubmonoidClass.coe_finsetSum]
      have h (i : Fin a.size) : (B 0 i * F i 0 : cornerSubalgebra b).val =
          fromBlocks ((Matrix.of fun k (_ : Unit) => p k i) *
            (Matrix.of fun (_ : Unit) j => p i j)) 0 0 0 := by
        change fromBlocks 0 (Matrix.of fun k _ => p k i) 0 0 *
          fromBlocks 0 0 (Matrix.of fun _ j => p i j) 0 = _
        simp [fromBlocks_multiply]
      simp only [h]
      change _ = fromBlocks p 0 0 0
      ext (k | k) (l | l)
      · simp only [Matrix.sum_apply, fromBlocks_apply₁₁, Matrix.mul_apply, Matrix.of_apply,
          Finset.univ_unique, Finset.sum_const, Finset.card_singleton, one_smul]
        exact congrFun (congrFun hp k) l
      · simp [Matrix.sum_apply]
      · simp [Matrix.sum_apply]
      · simp [Matrix.sum_apply]
    have hBFm : B * F = Matrix.of fun _ _ => e₁ := by
      ext1 x y
      rw [Subsingleton.elim x 0, Subsingleton.elim y 0]
      exact hBF
    have hFBm : F * B = a.data.projection.map ι := by
      ext1 i j
      rw [Matrix.mul_apply, Fin.sum_univ_one]
      exact hFB i j
    have hFp : a.data.projection.map ι * F = F := by
      rw [← hFBm, Matrix.mul_assoc, hBFm]
      ext1 i x
      rw [Matrix.mul_apply, Fin.sum_univ_one, Subsingleton.elim x 0]
      apply Subtype.ext
      change fromBlocks 0 0 (Matrix.of fun _ j => p i j) 0 * fromBlocks p 0 0 0 =
        fromBlocks 0 0 (Matrix.of fun _ j => p i j) 0
      have h : (Matrix.of fun (_ : Unit) j => p i j) * p =
          Matrix.of fun (_ : Unit) j => p i j := by
        ext x j
        exact congrFun (congrFun hp i) j
      simp [fromBlocks_multiply, h]
    have hFe : F * Matrix.of (fun _ _ : Fin 1 => e₁) = F := by
      rw [← hBFm, ← Matrix.mul_assoc, hFBm, hFp]
    have heB : Matrix.of (fun _ _ : Fin 1 => e₁) * B = B := by
      ext1 x j
      rw [Matrix.mul_apply, Fin.sum_univ_one]
      apply Subtype.ext
      change fromBlocks p 0 0 0 * fromBlocks 0 (Matrix.of fun i _ => p i j) 0 0 =
        fromBlocks 0 (Matrix.of fun i _ => p i j) 0 0
      have h : p * (Matrix.of fun i (_ : Unit) => p i j) =
          Matrix.of fun i (_ : Unit) => p i j := by
        ext i x
        exact congrFun (congrFun hp i) j
      simp [fromBlocks_multiply, h]
    have hBp : B * a.data.projection.map ι = B := by
      rw [← hFBm, ← Matrix.mul_assoc, hBFm, heB]
    have hFs : Fᴴ * a.data.gram.map ι = B := by
      ext1 x j
      rw [Matrix.mul_apply]
      apply Subtype.ext
      rw [AddSubmonoidClass.coe_finsetSum]
      have h (i : Fin a.size) : (Fᴴ x i * a.data.gram.map ι i j : cornerSubalgebra b).val =
          fromBlocks 0 (a.data.inverse * (Matrix.of fun (_ : Unit) k => p i k)ᴴ *
            (Matrix.of fun _ _ : Unit => a.data.gram i j)) 0 0 := by
        change (fromBlocks a.data.inverse 0 0 1 *
          (fromBlocks 0 0 (Matrix.of fun _ k => p i k) 0)ᴴ * fromBlocks a.data.gram 0 0 1) *
            fromBlocks 0 0 0 (Matrix.of fun _ _ => a.data.gram i j) = _
        simp only [fromBlocks_conjTranspose, conjTranspose_zero, fromBlocks_multiply,
          Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_one]
      simp only [h]
      change _ = fromBlocks 0 (Matrix.of fun i _ => p i j) 0 0
      have total : a.data.inverse * (pᴴ * a.data.gram) = p := by
        rw [a.data.projection_gram, a.data.inverse_gram]
      ext (k | k) (l | l)
      · simp [Matrix.sum_apply]
      · simp only [Matrix.sum_apply, fromBlocks_apply₁₂, Matrix.of_apply]
        conv_rhs => rw [← total]
        simp only [Matrix.mul_apply, Matrix.of_apply, conjTranspose_apply,
          Finset.univ_unique, Finset.sum_const, Finset.card_singleton, one_smul,
          Finset.sum_mul, Finset.mul_sum, mul_assoc]
        exact Finset.sum_comm
      · simp [Matrix.sum_apply]
      · simp [Matrix.sum_apply]
    let E : Matrix (Fin 1) (Fin 1) (cornerSubalgebra b) := Matrix.of fun _ _ => e₁
    have hE : (1 : Matrix (Fin 1) (Fin 1) ℂ).map (NonUnitalStarRingHom.ofClass f) = E := by
      ext1 i j
      rw [Subsingleton.elim i j, Matrix.map_apply, Matrix.one_apply_eq]
      exact one_smul ℂ e₁
    exact
      { forward := F
        backward := B
        forward_corner := by
          change a.data.projection.map ι * F *
            (1 : Matrix (Fin 1) (Fin 1) ℂ).map (NonUnitalStarRingHom.ofClass f) = F
          rw [hE, hFp, hFe]
        backward_corner := by
          change (1 : Matrix (Fin 1) (Fin 1) ℂ).map (NonUnitalStarRingHom.ofClass f) * B *
            a.data.projection.map ι = B
          rw [hE, heB, hBp]
        backward_forward := by
          change B * F = (1 : Matrix (Fin 1) (Fin 1) ℂ).map (NonUnitalStarRingHom.ofClass f)
          rw [hE]
          exact hBFm
        forward_backward := hFBm
        preserves_gram := by
          change Fᴴ * a.data.gram.map ι * F =
            (1 : Matrix (Fin 1) (Fin 1) ℂ).map (NonUnitalStarRingHom.ofClass f)
          rw [hE, hFs, hBFm] }
  have l : (Witt.cornerRetraction b).comp (Witt.map (NonUnitalStarRingHom.ofClass ι)) =
      AddMonoidHom.id (Witt R) := by
    apply Witt.hom_ext
    intro c'
    rw [AddMonoidHom.comp_apply, AddMonoidHom.id_apply, ← Witt.ofData_fin c',
      Witt.map_ofData, Witt.cornerRetraction_ofData]
    have h : HermitianFormData.untwist b (c'.data.map (NonUnitalStarRingHom.ofClass ι)) =
        c'.data.map (cornerHom (R := R) (Sum.inr () : Fin a.size ⊕ Unit)) := by
      have q (r : R) : (ι r).val =
          cornerHom (R := R) (Sum.inr () : Fin a.size ⊕ Unit) r := by
        ext i j
        change _ = Matrix.single (Sum.inr () : Fin a.size ⊕ Unit) (Sum.inr ()) r i j
        rcases i with k | k <;> rcases j with l | l <;> simp [ι]
      have gl (r : R) : b.gram * (ι r).val = (ι r).val := by
        change fromBlocks a.data.gram 0 0 1 * fromBlocks 0 0 0 (Matrix.of fun _ _ => r) =
          fromBlocks 0 0 0 (Matrix.of fun _ _ => r)
        simp [fromBlocks_multiply]
      have gr (r : R) : (ι r).val * b.inverse = (ι r).val := by
        change fromBlocks 0 0 0 (Matrix.of fun _ _ => r) * fromBlocks a.data.inverse 0 0 1 =
          fromBlocks 0 0 0 (Matrix.of fun _ _ => r)
        simp [fromBlocks_multiply]
      apply HermitianFormData.ext'
      · ext1 i j
        exact q _
      · ext1 i j
        refine (diagonal_mul (fun _ => b.gram) _ i j).trans ?_
        exact (gl _).trans (q _)
      · ext1 i j
        refine (mul_diagonal (fun _ => b.inverse) _ i j).trans ?_
        exact (gr _).trans (q _)
    rw [h]
    have e := Witt.ofData_isometry _ _
      (c'.data.flattenCornerIsometry (Sum.inr () : Fin a.size ⊕ Unit))
    have m : Witt.flatten R (Fin a.size ⊕ Unit) (Witt.ofData
        (c'.data.map (cornerHom (R := R) (Sum.inr () : Fin a.size ⊕ Unit)))) =
        Witt.ofData (c'.data.map (cornerHom (R := R)
          (Sum.inr () : Fin a.size ⊕ Unit))).flatten := Witt.flatten_ofData _
    rw [m, ← e, Witt.ofData_fin]
  have hinj : Function.Injective (RationalWitt.map (NonUnitalStarRingHom.ofClass ι)) := by
    apply Function.LeftInverse.injective (g := TensorProduct.map (LinearMap.id : ℚ →ₗ[ℤ] ℚ)
      (Witt.cornerRetraction b).toIntLinearMap)
    intro t
    induction t using TensorProduct.inductionOn with
    | tmul q v => exact congrArg (q ⊗ₜ[ℤ] ·) (DFunLike.congr_fun l v)
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  refine ⟨ι, f, hι, hf, key, fun w hw => ?_⟩
  let v := RationalWitt.map (NonUnitalStarRingHom.ofClass
    (Unitization.starLift (NonUnitalStarAlgHom.id ℂ R))) w.val
  have hv : reducedRationalWittOfRational R v = w :=
    reducedRationalWittOfRational_surjective_unital R w
  have hιv : RationalWitt.map (NonUnitalStarRingHom.ofClass ι) v = 0 := by
    have a₁ : reducedRationalWittOfRational (cornerSubalgebra (formCorner a))
        (RationalWitt.map (NonUnitalStarRingHom.ofClass ι) v) = 0 := by
      rw [← reducedRationalWittOfRational_natural, hv, hw]
    have a₂ := congrArg (fun t => RationalWitt.map (NonUnitalStarRingHom.ofClass
      (Unitization.starLift (NonUnitalStarAlgHom.id ℂ (cornerSubalgebra (formCorner a))))) t.val) a₁
    have r : (NonUnitalStarRingHom.ofClass (Unitization.starLift
        (NonUnitalStarAlgHom.id ℂ (cornerSubalgebra (formCorner a))))).comp
        (wittInrHom (cornerSubalgebra (formCorner a))) = NonUnitalStarRingHom.id _ := by
      apply NonUnitalStarRingHom.ext
      intro t
      change algebraMap ℂ (cornerSubalgebra (formCorner a)) (t : Unitization ℂ (cornerSubalgebra (formCorner a))).fst +
        (t : Unitization ℂ (cornerSubalgebra (formCorner a))).snd = t
      rw [Unitization.fst_inr, Unitization.snd_inr, map_zero, zero_add]
    have s := DFunLike.congr_fun (RationalWitt.map_comp
      (wittInrHom (cornerSubalgebra (formCorner a))) (NonUnitalStarRingHom.ofClass
        (Unitization.starLift (NonUnitalStarAlgHom.id ℂ (cornerSubalgebra (formCorner a))))))
      (RationalWitt.map (NonUnitalStarRingHom.ofClass ι) v)
    rw [r, RationalWitt.map_id, LinearMap.id_apply] at s
    rw [s]
    refine a₂.trans ?_
    rw [ZeroMemClass.coe_zero, map_zero]
  rw [← hv, hinj (hιv.trans (map_zero _).symm), map_zero]

theorem reducedRationalWitt_natural_transfer
    (T : ∀ (D : Type) [NonUnitalNormedRing D] [NormedSpace ℂ D] [IsScalarTower ℂ D D]
      [SMulCommClass ℂ D D] [StarRing D] [StarModule ℂ D] [ContinuousStar D] [CompleteSpace D],
      ReducedRationalWitt D →+ ReducedRationalWitt D)
    (natural : ∀ (D E : Type) [NonUnitalNormedRing D] [NormedSpace ℂ D] [IsScalarTower ℂ D D]
      [SMulCommClass ℂ D D] [StarRing D] [StarModule ℂ D] [ContinuousStar D] [CompleteSpace D]
      [NonUnitalNormedRing E] [NormedSpace ℂ E] [IsScalarTower ℂ E E] [SMulCommClass ℂ E E]
      [StarRing E] [StarModule ℂ E] [ContinuousStar E] [CompleteSpace E]
      (f : D →⋆ₙₐ[ℂ] E), Continuous f → ∀ x : ReducedRationalWitt D,
      T E (reducedRationalWittMap f x) = reducedRationalWittMap f (T D x))
    {A R E : Type} [NonUnitalNormedRing A] [NormedSpace ℂ A] [IsScalarTower ℂ A A]
    [SMulCommClass ℂ A A] [StarRing A] [StarModule ℂ A] [ContinuousStar A] [CompleteSpace A]
    [NonUnitalNormedRing R] [NormedSpace ℂ R] [IsScalarTower ℂ R R]
    [SMulCommClass ℂ R R] [StarRing R] [StarModule ℂ R] [ContinuousStar R] [CompleteSpace R]
    [NonUnitalNormedRing E] [NormedSpace ℂ E] [IsScalarTower ℂ E E]
    [SMulCommClass ℂ E E] [StarRing E] [StarModule ℂ E] [ContinuousStar E] [CompleteSpace E]
    (ι : R →⋆ₙₐ[ℂ] E) (f : A →⋆ₙₐ[ℂ] E) (hι : Continuous ι) (hf : Continuous f)
    (g : ReducedRationalWitt A) (μ : ℚ) (hμ : (T A g).val = μ • g.val)
    (z : ReducedRationalWitt R) (hz : reducedRationalWittMap ι z = reducedRationalWittMap f g)
    (hinj : ∀ w : ReducedRationalWitt R, reducedRationalWittMap ι w = 0 → w = 0) :
    (T R z).val = μ • z.val := by
  have h₂ : (reducedRationalWittMap ι (T R z)).val = μ • (reducedRationalWittMap ι z).val := by
    rw [← natural _ _ ι hι, hz, natural _ _ f hf]
    change RationalWitt.map (unitizationStarMap f) (T A g).val = _
    rw [hμ, RationalWitt.map_rat_smul_eq]
    rfl
  let w : ReducedRationalWitt R := ⟨(T R z).val - μ • z.val, by
    apply LinearMap.mem_ker.mpr
    have a₁ : RationalWitt.map (augmentation R) (T R z).val = 0 := (T R z).property
    have a₂ : RationalWitt.map (augmentation R) z.val = 0 := z.property
    rw [map_sub, RationalWitt.map_rat_smul_eq, a₁, a₂, smul_zero, sub_zero]⟩
  have hw : reducedRationalWittMap ι w = 0 := by
    apply Subtype.ext
    change RationalWitt.map (unitizationStarMap ι) ((T R z).val - μ • z.val) = 0
    rw [map_sub, RationalWitt.map_rat_smul_eq]
    exact sub_eq_zero.mpr h₂
  exact sub_eq_zero.mp (congrArg Subtype.val (hinj w hw))

theorem reducedRationalWitt_natural_form
    (T : ∀ (D : Type) [NonUnitalNormedRing D] [NormedSpace ℂ D] [IsScalarTower ℂ D D]
      [SMulCommClass ℂ D D] [StarRing D] [StarModule ℂ D] [ContinuousStar D] [CompleteSpace D],
      ReducedRationalWitt D →+ ReducedRationalWitt D)
    (natural : ∀ (D E : Type) [NonUnitalNormedRing D] [NormedSpace ℂ D] [IsScalarTower ℂ D D]
      [SMulCommClass ℂ D D] [StarRing D] [StarModule ℂ D] [ContinuousStar D] [CompleteSpace D]
      [NonUnitalNormedRing E] [NormedSpace ℂ E] [IsScalarTower ℂ E E] [SMulCommClass ℂ E E]
      [StarRing E] [StarModule ℂ E] [ContinuousStar E] [CompleteSpace E]
      (f : D →⋆ₙₐ[ℂ] E), Continuous f → ∀ x : ReducedRationalWitt D,
      T E (reducedRationalWittMap f x) = reducedRationalWittMap f (T D x))
    (g : ReducedRationalWitt ℂ) (μ : ℚ) (hμ : (T ℂ g).val = μ • g.val)
    (hg : g = reducedRationalWittOfRational ℂ ((1 : ℚ) ⊗ₜ[ℤ] complexPointClass))
    (R : Type) [NormedRing R] [NormedAlgebra ℂ R] [StarRing R] [StarModule ℂ R] [ContinuousStar R]
    [CompleteSpace R] (a : HermitianForm R) :
    (T R (reducedRationalWittOfRational R ((1 : ℚ) ⊗ₜ[ℤ] Witt.of a))).val =
      μ • (reducedRationalWittOfRational R ((1 : ℚ) ⊗ₜ[ℤ] Witt.of a)).val := by
  obtain ⟨ι, f, hι, hf, key, hinj⟩ := exists_cornerRealization R a
  have hz : reducedRationalWittMap ι (reducedRationalWittOfRational R ((1 : ℚ) ⊗ₜ[ℤ] Witt.of a)) =
      reducedRationalWittMap f g := by
    rw [hg, reducedRationalWittOfRational_natural, reducedRationalWittOfRational_natural]
    exact congrArg (fun t => reducedRationalWittOfRational _ ((1 : ℚ) ⊗ₜ[ℤ] t)) key
  generalize formCorner a = b at ι f hι hf key hinj hz
  exact reducedRationalWitt_natural_transfer T natural ι f hι hf g μ hμ _ hz hinj

theorem rationalTensor_addMonoidHom_ext {M W : Type*} [AddCommGroup M] [AddCommGroup W]
    [Module ℚ W] (Φ Ψ : ℚ ⊗[ℤ] M →+ W) (h : ∀ w : M, Φ ((1 : ℚ) ⊗ₜ[ℤ] w) = Ψ ((1 : ℚ) ⊗ₜ[ℤ] w)) :
    Φ = Ψ := by
  apply AddMonoidHom.ext
  intro z
  induction z using TensorProduct.inductionOn with
  | add a b ha hb => rw [map_add, map_add, ha, hb]
  | tmul q w =>
    have e : (q.den : ℕ) • (q ⊗ₜ[ℤ] w) = q.num • ((1 : ℚ) ⊗ₜ[ℤ] w) := by
      rw [← Nat.cast_smul_eq_nsmul ℚ, TensorProduct.smul_tmul', smul_eq_mul,
        TensorProduct.smul_tmul', zsmul_one, mul_comm, Rat.mul_den_eq_num]
    have k : (q.den : ℕ) • Φ (q ⊗ₜ[ℤ] w) = (q.den : ℕ) • Ψ (q ⊗ₜ[ℤ] w) := by
      rw [← map_nsmul, ← map_nsmul, e, map_zsmul, map_zsmul, h]
    rw [← Nat.cast_smul_eq_nsmul ℚ, ← Nat.cast_smul_eq_nsmul ℚ] at k
    exact (smul_right_injective W (Nat.cast_ne_zero.mpr q.den_nz : (q.den : ℚ) ≠ 0)) k

theorem reducedRationalWitt_multiplier_of_forms (S : Type) [Ring S] [StarRing S] [Algebra ℂ S]
    [StarModule ℂ S] (E : ReducedRationalWitt S →+ ReducedRationalWitt S) (μ : ℚ)
    (form : ∀ a : HermitianForm S,
      (E (reducedRationalWittOfRational S ((1 : ℚ) ⊗ₜ[ℤ] Witt.of a))).val =
        μ • (reducedRationalWittOfRational S ((1 : ℚ) ⊗ₜ[ℤ] Witt.of a)).val)
    (y : ReducedRationalWitt S) : (E y).val = μ • y.val := by
  let j : ReducedRationalWitt S →+ RationalWitt (Unitization ℂ S) :=
    (ReducedRationalWitt S).subtype.toAddMonoidHom
  let Φ : RationalWitt S →+ RationalWitt (Unitization ℂ S) :=
    j.comp (E.comp (reducedRationalWittOfRational S))
  let Ψ : RationalWitt S →+ RationalWitt (Unitization ℂ S) :=
    (DistribSMul.toAddMonoidHom (RationalWitt (Unitization ℂ S)) μ).comp
      (j.comp (reducedRationalWittOfRational S))
  let one : Witt S →+ RationalWitt S := (TensorProduct.mk ℤ ℚ (Witt S) 1).toAddMonoidHom
  have h : Φ.comp one = Ψ.comp one := Witt.hom_ext fun a => form a
  have all : Φ = Ψ := rationalTensor_addMonoidHom_ext Φ Ψ fun w => DFunLike.congr_fun h w
  have k := DFunLike.congr_fun all (RationalWitt.map (NonUnitalStarRingHom.ofClass
    (Unitization.starLift (NonUnitalStarAlgHom.id ℂ S))) y.val)
  change (E (reducedRationalWittOfRational S _)).val =
    μ • (reducedRationalWittOfRational S _).val at k
  rwa [reducedRationalWittOfRational_surjective_unital] at k

theorem reducedRationalWitt_natural_unital
    (T : ∀ (D : Type) [NonUnitalNormedRing D] [NormedSpace ℂ D] [IsScalarTower ℂ D D]
      [SMulCommClass ℂ D D] [StarRing D] [StarModule ℂ D] [ContinuousStar D] [CompleteSpace D],
      ReducedRationalWitt D →+ ReducedRationalWitt D)
    (natural : ∀ (D E : Type) [NonUnitalNormedRing D] [NormedSpace ℂ D] [IsScalarTower ℂ D D]
      [SMulCommClass ℂ D D] [StarRing D] [StarModule ℂ D] [ContinuousStar D] [CompleteSpace D]
      [NonUnitalNormedRing E] [NormedSpace ℂ E] [IsScalarTower ℂ E E] [SMulCommClass ℂ E E]
      [StarRing E] [StarModule ℂ E] [ContinuousStar E] [CompleteSpace E]
      (f : D →⋆ₙₐ[ℂ] E), Continuous f → ∀ x : ReducedRationalWitt D,
      T E (reducedRationalWittMap f x) = reducedRationalWittMap f (T D x))
    (g : ReducedRationalWitt ℂ) (μ : ℚ) (hμ : (T ℂ g).val = μ • g.val)
    (hg : g = reducedRationalWittOfRational ℂ ((1 : ℚ) ⊗ₜ[ℤ] complexPointClass))
    (R : Type) [NormedRing R] [NormedAlgebra ℂ R] [StarRing R] [StarModule ℂ R] [ContinuousStar R]
    [CompleteSpace R] (y : ReducedRationalWitt R) :
    (T R y).val = μ • y.val := by
  exact reducedRationalWitt_multiplier_of_forms R (T R) μ
    (reducedRationalWitt_natural_form T natural g μ hμ hg R) y

theorem reducedRationalWitt_natural_multiplier
    (T : ∀ (D : Type) [NonUnitalNormedRing D] [NormedSpace ℂ D] [IsScalarTower ℂ D D]
      [SMulCommClass ℂ D D] [StarRing D] [StarModule ℂ D] [ContinuousStar D] [CompleteSpace D],
      ReducedRationalWitt D →+ ReducedRationalWitt D)
    (natural : ∀ (D E : Type) [NonUnitalNormedRing D] [NormedSpace ℂ D] [IsScalarTower ℂ D D]
      [SMulCommClass ℂ D D] [StarRing D] [StarModule ℂ D] [ContinuousStar D] [CompleteSpace D]
      [NonUnitalNormedRing E] [NormedSpace ℂ E] [IsScalarTower ℂ E E] [SMulCommClass ℂ E E]
      [StarRing E] [StarModule ℂ E] [ContinuousStar E] [CompleteSpace E]
      (f : D →⋆ₙₐ[ℂ] E), Continuous f → ∀ x : ReducedRationalWitt D,
      T E (reducedRationalWittMap f x) = reducedRationalWittMap f (T D x)) :
    ∃ μ : ℚ, ∀ (D : Type) [NonUnitalNormedRing D] [NormedSpace ℂ D] [IsScalarTower ℂ D D]
      [SMulCommClass ℂ D D] [StarRing D] [StarModule ℂ D] [ContinuousStar D] [CompleteSpace D]
      (x : ReducedRationalWitt D), (T D x).val = μ • x.val := by
  let u := complexPointClass
  let g := reducedRationalWittOfRational ℂ ((1 : ℚ) ⊗ₜ[ℤ] u)
  have hu : complexWittSignature u = 1 := by
    have h : u = complexWittUnit := by
      change Witt.ofData (HermitianFormData.positiveProjection (1 : Matrix (Fin 1) (Fin 1) ℂ)
        (one_mul 1) conjTranspose_one) =
          Witt.ofData (complexDiagonalForm (fun _ : Fin 1 => 1))
      congr 1
      apply HermitianFormData.ext' <;>
      · ext i j
        rw [Subsingleton.elim i j]
        simp [HermitianFormData.positiveProjection, complexDiagonalForm, diagonalHermitianForm]
    rw [h, complexWittSignature_unit]
  have h₁ : rationalComplexWittEquivRat ((1 : ℚ) ⊗ₜ[ℤ] u) = 1 := by
    change complexWittSignature u • (1 : ℚ) = 1
    rw [hu, one_zsmul]
  let π : Unitization ℂ ℂ →⋆ₙ+* ℂ :=
    NonUnitalStarRingHom.ofClass (Unitization.starLift (NonUnitalStarAlgHom.id ℂ ℂ))
  let y := T ℂ g
  let μ := rationalComplexWittEquivRat (RationalWitt.map π y.val)
  have hz : RationalWitt.map π y.val = μ • ((1 : ℚ) ⊗ₜ[ℤ] u) := by
    apply rationalComplexWittEquivRat.injective
    have h := map_rat_smul rationalComplexWittEquivRat.toLinearMap.toAddMonoidHom μ
      ((1 : ℚ) ⊗ₜ[ℤ] u)
    change rationalComplexWittEquivRat (μ • ((1 : ℚ) ⊗ₜ[ℤ] u)) =
      μ • rationalComplexWittEquivRat ((1 : ℚ) ⊗ₜ[ℤ] u) at h
    rw [h, h₁, smul_eq_mul, mul_one]
  have hμ : (T ℂ g).val = μ • g.val := by
    have h := congrArg Subtype.val (reducedRationalWittOfRational_surjective_unital ℂ y)
    change (y : ReducedRationalWitt ℂ).val = _
    rw [← h]
    change RationalWitt.map (wittInrHom ℂ) (RationalWitt.map π y.val) =
      μ • RationalWitt.map (wittInrHom ℂ) ((1 : ℚ) ⊗ₜ[ℤ] u)
    rw [hz, RationalWitt.map_rat_smul_eq]
  refine ⟨μ, fun D _ _ _ _ _ _ _ _ x => ?_⟩
  have unital := reducedRationalWitt_natural_unital T natural g μ hμ rfl
  let U := BanachUnitization D
  let j : D →⋆ₙₐ[ℂ] U :=
    { toFun := fun a => WithLp.toLp 1 (a : Unitization ℂ D)
      map_smul' := fun z a => congrArg (WithLp.toLp 1) (Unitization.inr_smul ℂ z a)
      map_zero' := congrArg (WithLp.toLp 1) (Unitization.inr_zero ℂ)
      map_add' := fun a b => congrArg (WithLp.toLp 1) (Unitization.inr_add ℂ a b)
      map_mul' := fun a b => congrArg (WithLp.toLp 1) (Unitization.inr_mul ℂ a b)
      map_star' := fun a => congrArg (WithLp.toLp 1) (Unitization.inr_star a) }
  have hj : Continuous j := by
    apply AddMonoidHomClass.continuous_of_bound j 1
    intro a
    rw [one_mul, WithLp.unitization_norm_def]
    change ‖(0 : ℂ)‖ + ‖a‖ ≤ ‖a‖
    rw [norm_zero, zero_add]
  have h := unital U (reducedRationalWittMap j x)
  rw [natural _ _ j hj] at h
  change RationalWitt.map (unitizationStarMap j) (T D x).val =
    μ • RationalWitt.map (unitizationStarMap j) x.val at h
  let e : U →⋆ₙₐ[ℂ] Unitization ℂ D :=
    { toFun := fun a => WithLp.ofLp a
      map_smul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      map_mul' := fun _ _ => rfl
      map_star' := fun _ => rfl }
  let ρ : Unitization ℂ U →⋆ₙ+* Unitization ℂ D :=
    NonUnitalStarRingHom.ofClass (Unitization.starLift e)
  have r : ρ.comp (unitizationStarMap j) = NonUnitalStarRingHom.id _ := by
    apply NonUnitalStarRingHom.ext
    intro a
    change Unitization.starLift e (Unitization.starMap j a) = a
    induction a using Unitization.ind with
    | inl_add_inr c d =>
      rw [← Unitization.algebraMap_eq_inl, map_add, map_add, AlgHomClass.commutes,
        AlgHomClass.commutes, Unitization.starMap_inr]
      change _ + (algebraMap ℂ (Unitization ℂ D) (j d : Unitization ℂ U).fst +
        e (j d : Unitization ℂ U).snd) = _
      rw [Unitization.fst_inr, Unitization.snd_inr, map_zero, zero_add]
      rfl
  have back (z : RationalWitt (Unitization ℂ D)) :
      RationalWitt.map ρ (RationalWitt.map (unitizationStarMap j) z) = z := by
    have s := DFunLike.congr_fun (RationalWitt.map_comp (unitizationStarMap j) ρ) z
    rw [r, RationalWitt.map_id] at s
    exact s.symm
  have h' := congrArg (RationalWitt.map ρ) h
  rwa [RationalWitt.map_rat_smul_eq, back, back] at h'

end Novikov
