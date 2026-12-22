module

public import Novikov.SmoothCobordism.Fundamental.Represents
public import Novikov.SmoothCobordism.Fundamental.RepresentsMoves
public import Novikov.SmoothCobordism.Fundamental.Final
public import Novikov.SmoothCobordism.Slide.InverseBasic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section

noncomputable section

open Set Function Matrix OAI.Topology.SingularHomology

namespace Novikov.WallSurgery.Odd

open Novikov.SmoothCobordism (CompactManifold closedModel RelativeCobordism)
open Novikov.SmoothCobordism.Slide (coverCombination coverAct coverAct_one coverAct_mul)
open Novikov.SmoothCobordism.Slide.Inverse (coverProj bijective_sum_lift)

universe u

variable {k : ℕ} {V V' : CompactManifold.{u} (manifoldModel (k + 1))}
  {B : CompactManifold.{u} (closedModel k)} {c : RelativeCobordism V V' B} {x : c.total}

theorem coverCombination_add (A : Set c.total) (n : ℕ) {ι : Type*} [Fintype ι]
    (a b : ι → MonoidAlgebra ℤ (FundamentalGroup c.total x))
    (e : ι → Relative.Homology ℤ (coverProj c x ⁻¹' A) n) :
    coverCombination A n (a + b) e = coverCombination A n a e + coverCombination A n b e := by
  unfold coverCombination
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.add_apply, MonoidAlgebra.coeff_add]
  exact Finsupp.sum_add_index' (fun _ => zero_smul ℤ _) fun _ _ _ => add_smul _ _ _

theorem coverCombination_vecMul (A : Set c.total) (n : ℕ) {ι κ : Type} [Fintype ι] [Fintype κ]
    (a : ι → MonoidAlgebra ℤ (FundamentalGroup c.total x))
    (F : Matrix ι κ (MonoidAlgebra ℤ (FundamentalGroup c.total x)))
    (e : κ → Relative.Homology ℤ (coverProj c x ⁻¹' A) n) :
    coverCombination A n (a ᵥ* F) e =
      coverCombination A n a fun i => coverCombination A n (F i) e := by
  let ρ := MonoidAlgebra.lift ℤ (Module.End ℤ (Relative.Homology ℤ (coverProj c x ⁻¹' A) n))
    (FundamentalGroup c.total x)
    { toFun := coverAct A n
      map_one' := LinearMap.ext fun w => coverAct_one A n w
      map_mul' := fun g h => LinearMap.ext fun w => (coverAct_mul A n g h w).symm }
  have hρ : ∀ {μ : Type} [Fintype μ] (u : μ → MonoidAlgebra ℤ (FundamentalGroup c.total x))
      (w : μ → Relative.Homology ℤ (coverProj c x ⁻¹' A) n),
      coverCombination A n u w = ∑ i, ρ (u i) (w i) := by
    intro μ _ u w
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [MonoidAlgebra.lift_apply, Finsupp.sum, Finsupp.sum, LinearMap.sum_apply]
    rfl
  simp only [hρ, vecMul, dotProduct, map_sum, LinearMap.sum_apply, map_mul, Module.End.mul_apply]
  exact Finset.sum_comm

theorem exists_bijective_coverCombination (A : Set c.total) (n : ℕ) {α β : ℕ}
    (M : Matrix (Fin α) (Fin β) (MonoidAlgebra ℤ (FundamentalGroup c.total x)))
    (N : Matrix (Fin β) (Fin α) (MonoidAlgebra ℤ (FundamentalGroup c.total x))) (h : M * N = 1)
    (e : Fin β → Relative.Homology ℤ (coverProj c x ⁻¹' A) n)
    (hsurj : Surjective fun a => coverCombination A n a e)
    (hker : ∀ a, coverCombination A n a e = 0 ↔ a ∈ range fun b => b ᵥ* M) :
    ∃ (r : ℕ) (e' : Fin r → Relative.Homology ℤ (coverProj c x ⁻¹' A) n)
      (v : Fin r → Fin (2 * α) → MonoidAlgebra ℤ (FundamentalGroup c.total x)),
      Bijective fun a : Fin r → MonoidAlgebra ℤ (FundamentalGroup c.total x) =>
        (coverCombination A n a e', ∑ i, a i • v i) := by
  set f : (Fin β → MonoidAlgebra ℤ (FundamentalGroup c.total x)) →+
      Relative.Homology ℤ (coverProj c x ⁻¹' A) n :=
    AddMonoidHom.mk' (fun a => coverCombination A n a e) fun a b => coverCombination_add A n a b e
    with hf
  have hMv (b : Fin α → MonoidAlgebra ℤ (FundamentalGroup c.total x)) : f (b ᵥ* M) = 0 :=
    (hker _).2 ⟨b, rfl⟩
  have split : Bijective fun a : (Fin β → MonoidAlgebra ℤ (FundamentalGroup c.total x)) ×
      (Fin α → MonoidAlgebra ℤ (FundamentalGroup c.total x)) =>
        (f a.1, a.1 ᵥ* N, a.2) := by
    refine ⟨fun a b hab => ?_, fun y => ?_⟩
    · obtain ⟨h₁, h₂, h₃⟩ : f a.1 = f b.1 ∧ a.1 ᵥ* N = b.1 ᵥ* N ∧ a.2 = b.2 := by
        simpa only [Prod.ext_iff] using hab
      obtain ⟨d, hd⟩ := (hker (a.1 - b.1)).1 (by
        change f (a.1 - b.1) = 0
        rw [map_sub, h₁, sub_self])
      have hd0 : d = 0 := by
        have := congrArg (· ᵥ* N) hd
        simpa only [vecMul_vecMul, h, vecMul_one, sub_vecMul, h₂, sub_self] using this
      exact Prod.ext (sub_eq_zero.1 (by rw [← hd]; change d ᵥ* M = 0; rw [hd0, zero_vecMul])) h₃
    · obtain ⟨z, w₁, w₂⟩ := y
      obtain ⟨d, hd⟩ := hsurj z
      replace hd : f d = z := hd
      refine ⟨(d - (d ᵥ* N) ᵥ* M + w₁ ᵥ* M, w₂), Prod.ext ?_ (Prod.ext ?_ rfl)⟩
      · change f (d - (d ᵥ* N) ᵥ* M + w₁ ᵥ* M) = z
        rw [map_add, map_sub, hMv, hMv, sub_zero, add_zero, hd]
      · change (d - (d ᵥ* N) ᵥ* M + w₁ ᵥ* M) ᵥ* N = w₁
        rw [add_vecMul, sub_vecMul, vecMul_vecMul (w₁), h, vecMul_one,
          vecMul_vecMul (d ᵥ* N), h, vecMul_one, sub_self, zero_add]
  refine ⟨β + α, Fin.append e 0,
    Fin.append (fun j t => Fin.append (N j) 0 (Fin.cast (two_mul α) t))
      (fun i t => Fin.append 0 (Pi.single i 1) (Fin.cast (two_mul α) t)), ?_⟩
  let J := (Fin.appendEquiv (α := MonoidAlgebra ℤ (FundamentalGroup c.total x)) α α).trans
    (Equiv.arrowCongr (finCongr (two_mul α)).symm (Equiv.refl _))
  have key : (fun a : Fin (β + α) → MonoidAlgebra ℤ (FundamentalGroup c.total x) =>
      (coverCombination A n a (Fin.append e 0), ∑ i, a i •
        Fin.append (fun j t => Fin.append (N j) 0 (Fin.cast (two_mul α) t))
          (fun i t => Fin.append 0 (Pi.single i 1) (Fin.cast (two_mul α) t)) i)) =
      Prod.map id J ∘ (fun p => (f p.1, p.1 ᵥ* N, p.2)) ∘ (Fin.appendEquiv β α).symm := by
    funext a
    refine Prod.ext ?_ (funext fun t => ?_)
    · change coverCombination A n a (Fin.append e 0) =
        coverCombination A n (fun j => a (Fin.castAdd α j)) e
      unfold coverCombination
      rw [Fin.sum_univ_add]
      simp only [Fin.append_left, Fin.append_right, Pi.zero_apply, map_zero, zsmul_zero,
        Finsupp.sum, Finset.sum_const_zero, add_zero]
    · change (∑ i, a i • Fin.append (fun j t => Fin.append (N j) 0 (Fin.cast (two_mul α) t))
          (fun i t => Fin.append 0 (Pi.single i 1) (Fin.cast (two_mul α) t)) i) t =
        Fin.append ((fun j => a (Fin.castAdd α j)) ᵥ* N) (fun i => a (Fin.natAdd β i))
          (Fin.cast (two_mul α) t)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_add, Fin.append_left,
        Fin.append_right]
      induction Fin.cast (two_mul α) t using Fin.addCases with
      | left l =>
        simp only [Fin.append_left, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero]
        rfl
      | right l =>
        simp only [Fin.append_right, Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add,
          Pi.single_apply, mul_ite, mul_one, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [key]
  exact (bijective_id.prodMap J.bijective).comp
    (split.comp (Fin.appendEquiv β α).symm.bijective)

theorem exists_coverPresentation (n : ℕ) {α β : ℕ} {H : Type*} [AddCommGroup H]
    (T : FundamentalGroup c.total x →* Module.End ℤ H) (b : Fin β → H) (t : Fin α → H)
    (hb : Bijective (Finsupp.linearCombination ℤ fun y : FundamentalGroup c.total x × Fin β =>
      T y.1 (b y.2)))
    (M : Matrix (Fin α) (Fin β) (MonoidAlgebra ℤ (FundamentalGroup c.total x)))
    (ht : ∀ i, t i = ∑ j, MonoidAlgebra.lift ℤ (Module.End ℤ H) _ T (M i j) (b j))
    (ψ : H →+ Relative.Homology ℤ (coverProj c x ⁻¹' range c.lower) n)
    (hψT : ∀ g h, ψ (T g h) = coverAct (range c.lower) n g (ψ h)) (hψ : Surjective ψ)
    (hψker : ∀ h, ψ h = 0 ↔
      h ∈ Submodule.span ℤ (range fun y : FundamentalGroup c.total x × Fin α => T y.1 (t y.2))) :
    ∃ e : Fin β → Relative.Homology ℤ (coverProj c x ⁻¹' range c.lower) n,
      (Surjective fun a => coverCombination (range c.lower) n a e) ∧
        ∀ a, coverCombination (range c.lower) n a e = 0 ↔ a ∈ range fun b => b ᵥ* M := by
  set A := MonoidAlgebra.lift ℤ (Module.End ℤ H) (FundamentalGroup c.total x) T with hA
  let φ : (Fin β → MonoidAlgebra ℤ (FundamentalGroup c.total x)) →+ H :=
    AddMonoidHom.mk' (fun a => ∑ j, A (a j) (b j)) fun a a' => by
      simp only [Pi.add_apply, map_add, LinearMap.add_apply, Finset.sum_add_distrib]
  let τ : (Fin α → MonoidAlgebra ℤ (FundamentalGroup c.total x)) →+ H :=
    AddMonoidHom.mk' (fun d => ∑ i, A (d i) (t i)) fun d d' => by
      simp only [Pi.add_apply, map_add, LinearMap.add_apply, Finset.sum_add_distrib]
  have hφ : Bijective φ := bijective_sum_lift T b hb
  have hτ (d : Fin α → MonoidAlgebra ℤ (FundamentalGroup c.total x)) : τ d = φ (d ᵥ* M) := by
    change ∑ i, A (d i) (t i) = ∑ j, A ((d ᵥ* M) j) (b j)
    simp only [vecMul, dotProduct, map_sum, LinearMap.sum_apply, map_mul, Module.End.mul_apply,
      ht]
    exact Finset.sum_comm
  have hcomb (a : Fin β → MonoidAlgebra ℤ (FundamentalGroup c.total x)) :
      coverCombination (range c.lower) n a (ψ ∘ b) = ψ (φ a) := by
    change _ = ψ (∑ j, A (a j) (b j))
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hA, MonoidAlgebra.lift_apply, Finsupp.sum, Finsupp.sum, LinearMap.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [LinearMap.smul_apply, map_zsmul, hψT]
    rfl
  have hspan : AddSubgroup.closure
      (range fun y : FundamentalGroup c.total x × Fin α => T y.1 (t y.2)) = τ.range := by
    refine le_antisymm ((AddSubgroup.closure_le _).2 ?_) ?_
    · rintro _ ⟨y, rfl⟩
      refine ⟨Pi.single y.2 (MonoidAlgebra.single y.1 1), ?_⟩
      change ∑ i, A (Pi.single (M := fun _ => MonoidAlgebra ℤ (FundamentalGroup c.total x)) y.2
        (MonoidAlgebra.single y.1 1) i) (t i) = _
      rw [Finset.sum_eq_single y.2]
      · rw [Pi.single_eq_same, hA, MonoidAlgebra.lift_single, one_smul]
      · intro i _ hi
        rw [Pi.single_eq_of_ne hi, map_zero, LinearMap.zero_apply]
      · exact fun h => (h (Finset.mem_univ _)).elim
    · rintro _ ⟨d, rfl⟩
      change ∑ i, A (d i) (t i) ∈ AddSubgroup.closure
        (range fun y : FundamentalGroup c.total x × Fin α => T y.1 (t y.2))
      refine sum_mem fun i _ => ?_
      rw [hA, MonoidAlgebra.lift_apply, Finsupp.sum, LinearMap.sum_apply]
      refine sum_mem fun g _ => ?_
      rw [LinearMap.smul_apply]
      exact zsmul_mem (AddSubgroup.subset_closure (mem_range_self (g, i))) _
  refine ⟨ψ ∘ b, fun z => ?_, fun a => ?_⟩
  · obtain ⟨h, rfl⟩ := hψ z
    obtain ⟨a, rfl⟩ := hφ.2 h
    exact ⟨a, hcomb a⟩
  · rw [hcomb, hψker, ← Submodule.mem_toAddSubgroup, Submodule.span_int_eq_addSubgroupClosure,
      hspan]
    constructor
    · rintro ⟨d, hd⟩
      exact ⟨d, hφ.1 ((hτ d).symm.trans hd)⟩
    · rintro ⟨d, rfl⟩
      exact ⟨d, hτ d⟩

end Novikov.WallSurgery.Odd
