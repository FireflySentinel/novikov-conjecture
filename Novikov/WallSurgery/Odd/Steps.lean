module

public import Novikov.WallSurgery.Odd.Lagrangians
public import Novikov.WallSurgery.Odd.LagrangianMain
public import Novikov.WallSurgery.Odd.TrivialTube
public import Novikov.WallSurgery.Odd.Reversal
public import Novikov.WallSurgery.Odd.HandleExistence
public import Novikov.WallSurgery.Odd.HandleRelations
public import Novikov.WallSurgery.Odd.RepresentingTubes
public import Novikov.WallSurgery.Odd.SurgeryResult
public import Novikov.WallSurgery.Odd.Independence
public import Novikov.WallSurgery.Odd.FingerMove
public import Mathlib.LinearAlgebra.Matrix.Transvection

@[expose] public section

noncomputable section

open Set Function Topology Matrix MulOpposite
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open scoped Manifold ContDiff Matrix

namespace Novikov.WallSurgery.Odd

open Novikov.Wall Novikov.LefschetzDuality
open Novikov.WallSurgery.Normal
open Novikov.WallSurgery.Even (UniversalCover Cover surgeryKernel IsPoincarePair)

universe u

section Matrices

variable {R : Type*} [CommRing R] {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

def transvectionGL (i j : ι) (h : i ≠ j) (c : R) : GL ι R where
  val := transvection i j c
  inv := transvection i j (-c)
  val_inv := by rw [transvection_mul_transvection_same _ _ h, add_neg_cancel, transvection_zero]
  inv_val := by rw [transvection_mul_transvection_same _ _ h, neg_add_cancel, transvection_zero]

end Matrices

section Steps

variable {d k : ℕ} {Y : Type u} [TopologicalSpace Y]
  [T2Space Y] [CWComplex (univ : Set Y)] [RelCWComplex.Finite (univ : Set Y)]
  {A : RelCWComplex.Subcomplex (univ : Set Y)} {U : UniversalCover (Multiplicative (Fin d → ℤ)) Y}
  {z : Chains ℤ U.space (2 * k + 1)} {ξ : ProjectionBundle Y} {ι : Type} [Fintype ι]
  [DecidableEq ι]

local notation "w" => (1 : Multiplicative (Fin d → ℤ) →* ℤˣ)

local notation "Λ" => OrientedGroupRing w

def Changes (P : DegreeOneNormalMap.{u} w U (A : Set Y) ξ k z) (E : GL ι Λ) : Prop :=
  ∀ (f : ι → FramedTube U P.map k) (hf : P.IsTubeSystem f),
    ∃ (g : ι → FramedTube U P.map k) (hg : P.IsTubeSystem g),
      coreClass g = (fun i => combination (coreClass f) fun j => E.val j i) ∧
        hg.relations = hf.relations.comap (mulVecRight (hyperbolicGL (star E)⁻¹).val)

omit [DecidableEq ι] in
theorem exists_tubeSystem (hk : 2 ≤ k)
    (P : DegreeOneNormalMap.{u} w U (A : Set Y) ξ k z) (hP : IsConnectedMap k P.map)
    (v : ι → Homology ℤ (Cover U P.map) k) (hv : ∀ i, v i ∈ surgeryKernel w U P.map k) :
    ∃ f : ι → FramedTube U P.map k, P.IsTubeSystem f ∧ coreClass f = v := by
  have := small_of_finite_cwComplex Y
  exact exists_tubeSystem_of_mem_surgeryKernel hk P hP v hv

omit [T2Space Y] [RelCWComplex.Finite (univ : Set Y)] in
theorem exists_adjoin_trivial (hk : 2 ≤ k)
    (P : DegreeOneNormalMap.{u} w U (A : Set Y) ξ k z) (hP : IsConnectedMap k P.map)
    (f : ι → FramedTube U P.map k) (hf : P.IsTubeSystem f) (s : ℕ) :
    ∃ (g : ι ⊕ Fin s → FramedTube U P.map k) (hg : P.IsTubeSystem g),
      coreClass g = Sum.elim (coreClass f) 0 ∧
        hg.relations = adjoinPlanes (Fin s) hf.relations :=
  exists_adjoin_trivial_tubes hk hP hf s

theorem relations_isLagrangian (hk : 2 ≤ k) (hX : IsPoincarePair w U (A : Set Y) (2 * k) z)
    (P : DegreeOneNormalMap.{u} w U (A : Set Y) ξ k z) (hP : IsConnectedMap k P.map)
    (f : ι → FramedTube U P.map k) (hf : P.IsTubeSystem f)
    (hs : surgeryKernel w U P.map k =
      Submodule.span (OrientedGroupRing w)ᵐᵒᵖ (range (coreClass f))) :
    (∀ x ∈ hf.relations, ∀ y ∈ hf.relations, (planes w k ι).pairing x y = 0) ∧
      (∀ x ∈ hf.relations, (planes w k ι).selfInt x = 0) ∧
      (∀ y, (∀ x ∈ hf.relations, (planes w k ι).pairing x y = 0) → y ∈ hf.relations) ∧
      (∃ p q : ℕ, Nonempty ((hf.relations × (Fin p → Λ)) ≃ₗ[Λᵐᵒᵖ] (Fin q → Λ))) ∧
      ∃ p q : ℕ,
        Nonempty ((((ι ⊕ ι → Λ) ⧸ hf.relations) × (Fin p → Λ)) ≃ₗ[Λᵐᵒᵖ] (Fin q → Λ)) :=
  relations_isLagrangian_of_tubes P f hk hX hP hf hs

theorem isClassOf_of_coreClass_eq (hk : 2 ≤ k)
    (hX : IsPoincarePair w U (A : Set Y) (2 * k) z)
    (P : DegreeOneNormalMap.{u} w U (A : Set Y) ξ k z) (hP : IsConnectedMap k P.map)
    (f g : ι → FramedTube U P.map k) (hf : P.IsTubeSystem f) (hg : P.IsTubeSystem g)
    (h : coreClass f = coreClass g) {θ : OddLGroup w k} (hθ : IsClassOf k hf.relations θ) :
    IsClassOf k hg.relations θ := by
  have H := fun i => exists_regularHomotopy_of_sphereImage_eq hk hX P hP (f i) (g i)
    (hf.framed i) (hg.framed i) (congrFun h i)
  choose c G h0 h1 hd hc using H
  obtain ⟨D, hD⟩ := exists_relations_of_regularHomotopy hk P f
    (fun i => (translate _ (c i)).comp (g i)) hf (hg.translate c) G h0 h1 hd hc
  exact IsClassOf.of_translate hg c (hD ▸ hθ.comap_upperGL D)

omit [T2Space Y] [RelCWComplex.Finite (univ : Set Y)] in
theorem changes_handleAddition (hk : 2 ≤ k)
    (P : DegreeOneNormalMap.{u} w U (A : Set Y) ξ k z) (hP : IsConnectedMap k P.map)
    (i j : ι) (h : i ≠ j) : Changes P (transvectionGL i j h 1) := by
  intro f hf
  obtain ⟨f', hf', hc, hr, ⟨c⟩⟩ := exists_handleChart hk P hP f hf i j h
  have hg := c.isTubeSystem_sum hk hf' h
  set E : GL ι Λ := transvectionGL i j h 1
  have hstar : ((star E)⁻¹).val = transvection j i (-1) := by
    change (transvection i j (-1 : Λ))ᴴ = transvection j i (-1)
    rw [transvection, conjTranspose_add, conjTranspose_one, conjTranspose_single, star_neg,
      star_one]
    rfl
  have hH : (hyperbolicGL (star E)⁻¹).val =
      fromBlocks (transvection j i (-1)) 0 0 (transvection i j 1) := by
    have h₂ : (star (star E)⁻¹)⁻¹ = E := by rw [star_inv, star_star, inv_inv]
    rw [hyperbolicGL, val_blockGL, h₂, hstar]
    rfl
  have hmul : ∀ (a b : ι) (d : Λ) (v : ι → Λ),
      transvection a b d *ᵥ v = update v a (v a + d * v b) := by
    intro a b d v
    rw [transvection, add_mulVec, one_mulVec, single_mulVec]
    funext l
    by_cases hl : l = a
    · subst hl
      simp
    · simp [hl]
  refine ⟨c.sum, hg, ?_, Submodule.ext fun x => ?_⟩
  · rw [c.coreClass_sum hk, hc]
    funext l
    change _ = combination (coreClass f) fun m => E.val m l
    have h₁ : (fun m => E.val m l) =
        Pi.single l 1 + if l = j then Pi.single i 1 else 0 := by
      funext m
      change transvection i j (1 : Λ) m l = _
      rw [transvection, Matrix.add_apply, one_apply, Pi.add_apply, Pi.single_apply]
      congr 1
      by_cases hl : l = j
      · subst hl
        rw [ite_eq_left rfl, Pi.single_apply, single_apply]
        simp [eq_comm]
      · rw [ite_eq_right hl, Pi.zero_apply, single_apply_of_col_ne _ _ (Ne.symm hl)]
    have h₂ : ∀ a, combination (coreClass f) (Pi.single a (1 : Λ)) = coreClass f a := by
      intro a
      rw [combination_apply, Finset.sum_eq_single a]
      · rw [Pi.single_eq_same, op_one, one_smul]
      · intro b _ hb
        rw [Pi.single_eq_of_ne hb, op_zero, zero_smul]
      · exact fun ha => absurd (Finset.mem_univ a) ha
    rw [h₁, map_add, h₂]
    by_cases hl : l = j
    · subst hl
      rw [update_self, ite_eq_left rfl, h₂]
    · rw [update_of_ne hl, ite_eq_right hl, map_zero, add_zero]
  · rw [c.mem_relations_sum hk hf' hg h, hr, Submodule.mem_comap, mulVecRight_apply, hH,
      fromBlocks_mulVec, zero_mulVec, zero_mulVec, add_zero, zero_add, hmul, hmul, neg_one_mul,
      one_mul, ← sub_eq_add_neg]
    rfl

omit [T2Space Y] [RelCWComplex.Finite (univ : Set Y)] in
theorem changes_reversal (hk : 2 ≤ k) (P : DegreeOneNormalMap.{u} w U (A : Set Y) ξ k z) (i : ι) :
    Changes P (diagonalSignGL (Pi.mulSingle i (-1))) := by
  intro f hf
  set c : ι → ℤˣ := Pi.mulSingle i (-1)
  obtain ⟨g, hg, hc, hr⟩ := exists_reverse_tubes (by omega : 1 ≤ k) c f hf
  set E : GL ι Λ := diagonalSignGL c
  have hE : E.val = diagonal fun j => ((c j : ℤ) : Λ) := rfl
  have hEE : E * E = 1 := Units.ext E.val_inv
  have hstar : star E = E := Units.ext (by
    change (E.val)ᴴ = E.val
    rw [hE, diagonal_conjTranspose]
    exact congrArg diagonal (funext fun j => star_intCast _))
  have hinv : E⁻¹ = E := inv_eq_of_mul_eq_one_right hEE
  have hH : (hyperbolicGL (star E)⁻¹).val =
      diagonal (Sum.elim (fun j => ((c j : ℤ) : Λ)) fun j => ((c j : ℤ) : Λ)) := by
    rw [hstar, hinv, hyperbolicGL, val_blockGL, hstar, hinv, hE, fromBlocks_diagonal]
  refine ⟨g, hg, funext fun j => ?_, Submodule.ext fun x => ?_⟩
  · change _ = combination (coreClass f) fun l => E.val l j
    have h : combination (coreClass f) (fun l => E.val l j) =
        op ((c j : ℤ) : Λ) • coreClass f j := by
      rw [combination_apply, Finset.sum_eq_single j]
      · rw [hE, diagonal_apply_eq]
      · intro l _ hl
        rw [hE, diagonal_apply_ne _ hl, op_zero, zero_smul]
      · exact fun h => absurd (Finset.mem_univ j) h
    rw [h, hc, op_intCast, Int.cast_smul_eq_zsmul]
  · rw [hr, Submodule.mem_comap, mulVecRight_apply, hH]
    have h : (fun t => (((Sum.elim c c t : ℤˣ) : ℤ) : Λ) * x t) =
        diagonal (Sum.elim (fun j => ((c j : ℤ) : Λ)) fun j => ((c j : ℤ) : Λ)) *ᵥ x := by
      funext t
      rw [mulVec_diagonal]
      rcases t with j | j <;> rfl
    rw [h]

omit [RelCWComplex.Finite (univ : Set Y)] in
theorem exists_fingerMove (hk : 2 ≤ k)
    (P : DegreeOneNormalMap.{u} w U (A : Set Y) ξ k z) (hP : IsConnectedMap k P.map)
    (f : ι → FramedTube U P.map k) (hf : P.IsTubeSystem f) (i j : ι)
    (a : Multiplicative (Fin d → ℤ)) (ε : ℤˣ) :
    ∃ (g : ι → FramedTube U P.map k) (hg : P.IsTubeSystem g), coreClass g = coreClass f ∧
      hg.relations = hf.relations.comap (mulVecRight
        (upperGL (single i j (OrientedGroupRing.toGroupRing.symm (MonoidAlgebra.single a (ε : ℤ)) : Λ)
          - sign k • (single i j
            (OrientedGroupRing.toGroupRing.symm (MonoidAlgebra.single a (ε : ℤ)) : Λ))ᴴ)).val) :=
  exists_fingerMove_tubes hk P hP f hf i j a ε

omit [RelCWComplex.Finite (univ : Set Y)] in
theorem exists_regularHomotopy (hk : 2 ≤ k)
    (P : DegreeOneNormalMap.{u} w U (A : Set Y) ξ k z) (hP : IsConnectedMap k P.map)
    (f : ι → FramedTube U P.map k) (hf : P.IsTubeSystem f) (D : Matrix ι ι Λ) :
    ∃ (g : ι → FramedTube U P.map k) (hg : P.IsTubeSystem g), coreClass g = coreClass f ∧
      hg.relations =
        hf.relations.comap (mulVecRight (upperGL (D - sign k • Dᴴ)).val) := by
  let Moves (D : Matrix ι ι Λ) : Prop :=
    ∀ (f : ι → FramedTube U P.map k) (hf : P.IsTubeSystem f),
      ∃ (g : ι → FramedTube U P.map k) (hg : P.IsTubeSystem g), coreClass g = coreClass f ∧
        hg.relations =
          hf.relations.comap (mulVecRight (upperGL (D - sign k • Dᴴ)).val)
  have zero : Moves 0 := by
    intro f hf
    refine ⟨f, hf, rfl, Submodule.ext fun x => ?_⟩
    have h : (upperGL ((0 : Matrix ι ι Λ) - sign k • (0 : Matrix ι ι Λ)ᴴ)).val = 1 := by
      rw [conjTranspose_zero, smul_zero, sub_zero]
      exact fromBlocks_one
    rw [Submodule.mem_comap, mulVecRight_apply, h, one_mulVec]
  have add : ∀ D₁ D₂ : Matrix ι ι Λ, Moves D₁ → Moves D₂ → Moves (D₁ + D₂) := by
    intro D₁ D₂ h₁ h₂ f hf
    obtain ⟨g, hg, hgc, hgr⟩ := h₁ f hf
    obtain ⟨g', hg', hc', hr'⟩ := h₂ g hg
    refine ⟨g', hg', hc'.trans hgc, Submodule.ext fun x => ?_⟩
    have h : (upperGL (D₁ - sign k • D₁ᴴ)).val * (upperGL (D₂ - sign k • D₂ᴴ)).val =
        (upperGL ((D₁ + D₂) - sign k • (D₁ + D₂)ᴴ)).val := by
      change fromBlocks 1 (D₁ - sign k • D₁ᴴ) 0 1 * fromBlocks 1 (D₂ - sign k • D₂ᴴ) 0 1 =
        fromBlocks 1 ((D₁ + D₂) - sign k • (D₁ + D₂)ᴴ) 0 1
      rw [fromBlocks_multiply, conjTranspose_add, smul_add]
      simp only [Matrix.mul_one, Matrix.one_mul, Matrix.mul_zero, Matrix.zero_mul, add_zero,
        zero_add]
      congr 1
      abel
    rw [hr', hgr, Submodule.mem_comap, Submodule.mem_comap, Submodule.mem_comap,
      mulVecRight_apply, mulVecRight_apply, mulVecRight_apply, mulVec_mulVec, h]
  have key : ∀ D : Matrix ι ι Λ, Moves D := by
    intro D
    induction D using Matrix.induction_on' with
    | h_zero => exact zero
    | h_add p q hp hq => exact add p q hp hq
    | h_std_basis i j x =>
      have main : ∀ b : MonoidAlgebra ℤ (Multiplicative (Fin d → ℤ)),
          Moves (single i j (OrientedGroupRing.toGroupRing.symm b : Λ)) := by
        intro b
        induction b using MonoidAlgebra.induction_linear with
        | zero =>
          rw [map_zero, single_zero]
          exact zero
        | add a b ha hb =>
          rw [map_add, single_add]
          exact add _ _ ha hb
        | single a n =>
          have unit : ∀ ε : ℤˣ, Moves (single i j
              (OrientedGroupRing.toGroupRing.symm (MonoidAlgebra.single a (ε : ℤ)) : Λ)) :=
            fun ε f hf => exists_fingerMove hk P hP f hf i j a ε
          have step : ∀ (m : ℤ) (ε : ℤˣ),
              Moves (single i j
                (OrientedGroupRing.toGroupRing.symm (MonoidAlgebra.single a m) : Λ)) →
              Moves (single i j (OrientedGroupRing.toGroupRing.symm
                (MonoidAlgebra.single a (m + (ε : ℤ))) : Λ)) := by
            intro m ε hm
            rw [MonoidAlgebra.single_add, map_add, single_add]
            exact add _ _ hm (unit ε)
          induction n using Int.induction_on with
          | zero =>
            rw [MonoidAlgebra.single_zero, map_zero, single_zero]
            exact zero
          | succ m ih => exact step _ 1 ih
          | pred m ih =>
            rw [sub_eq_add_neg]
            exact step _ (-1) ih
      exact main (OrientedGroupRing.toGroupRing x)
  exact key D f hf

theorem exists_homotopyEquiv_of_surgery (hk : 2 ≤ k)
    (hX : IsPoincarePair w U (A : Set Y) (2 * k) z)
    (P : DegreeOneNormalMap.{u} w U (A : Set Y) ξ k z) (hP : IsConnectedMap k P.map)
    (f : ι → FramedTube U P.map k) (hf : P.IsTubeSystem f)
    (hs : surgeryKernel w U P.map k =
      Submodule.span (OrientedGroupRing w)ᵐᵒᵖ (range (coreClass f)))
    (h : ∀ x : ι → Λ, ∃ y ∈ hf.relations, y ∘ Sum.inl = x) :
    ∃ Q : DegreeOneNormalMap.{u} w U (A : Set Y) ξ k z,
      NormalBordant P.toNormalMap Q.toNormalMap ∧
        ∃ e : ContinuousMap.HomotopyEquiv Q.manifold Y, ⇑e.toFun = Q.map :=
  exists_homotopyEquiv_of_tube_surgery hk hX P hP f hf hs h

end Steps

end Novikov.WallSurgery.Odd
