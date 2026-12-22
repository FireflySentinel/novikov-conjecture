module

public import Novikov.LefschetzDuality.Basic
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Topology.Algebra.Module.LocallyConvex

@[expose] public section

noncomputable section

open Set Function Topology OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open OAI.Analysis

namespace Novikov.LefschetzDuality

universe u v w

section Faces

lemma vertexMap_comp {a b c : ℕ} (g : Fin (b + 1) → Fin (c + 1)) (f : Fin (a + 1) → Fin (b + 1)) :
    (vertexMap g).comp (vertexMap f) = vertexMap (g ∘ f) := by
  ext1 x
  exact FunctionSimplex.stdSimplex.map_comp_apply f g x

lemma vertexMap_square {a b b' c : ℕ} {g : Fin (b + 1) → Fin (c + 1)}
    {f : Fin (a + 1) → Fin (b + 1)} {k : Fin (b' + 1) → Fin (c + 1)}
    {l : Fin (a + 1) → Fin (b' + 1)} (h : ∀ x, (g (f x)).val = (k (l x)).val) :
    (vertexMap g).comp (vertexMap f) = (vertexMap k).comp (vertexMap l) := by
  rw [vertexMap_comp, vertexMap_comp]
  congr 1
  funext x
  exact Fin.ext (h x)

lemma val_succAbove {n : ℕ} (i : Fin (n + 1)) (x : Fin n) :
    (i.succAbove x).val = if x.val < i.val then x.val else x.val + 1 := by
  unfold Fin.succAbove
  split_ifs with h h' h'
  · rfl
  · exact absurd h h'
  · exact absurd h' h
  · rfl

variable {p q n : ℕ}

lemma facet_frontFace_low (h : p + q = n) (i : Fin (n + 2)) (hi : i.val ≤ p) :
    (facet i).comp (frontFace p n (by omega)) =
      (frontFace (p + 1) (n + 1) (by omega)).comp
        (facet (⟨i.val, by omega⟩ : Fin (p + 2))) := by
  refine vertexMap_square fun x => ?_
  simp only [val_succAbove, Fin.val_castLE]

lemma facet_backFace_low (h : p + q = n) (i : Fin (n + 2)) (hi : i.val ≤ p) :
    (facet i).comp (backFace q n (by omega)) = backFace q (n + 1) (by omega) := by
  change (vertexMap i.succAbove).comp (vertexMap _) = vertexMap _
  rw [vertexMap_comp]
  congr 1
  funext x
  refine Fin.ext ?_
  have hx := x.isLt
  simp only [comp_apply, val_succAbove]
  split_ifs with h1
  · omega
  · omega

lemma facet_frontFace_high (h : p + q = n) (i : Fin (n + 2)) (hi : p < i.val) :
    (facet i).comp (frontFace p n (by omega)) = frontFace p (n + 1) (by omega) := by
  change (vertexMap i.succAbove).comp (vertexMap _) = vertexMap _
  rw [vertexMap_comp]
  congr 1
  funext x
  refine Fin.ext ?_
  have hx := x.isLt
  simp only [comp_apply, val_succAbove, Fin.val_castLE]
  split_ifs with h1
  · rfl
  · omega

lemma facet_backFace_high (h : p + q = n) (j : Fin (q + 2)) (i : Fin (n + 2))
    (hij : i.val = p + j.val) :
    (facet i).comp (backFace q n (by omega)) =
      (backFace (q + 1) (n + 1) (by omega)).comp (facet j) := by
  refine vertexMap_square fun x => ?_
  have hx := x.isLt
  simp only [val_succAbove]
  split_ifs <;> omega

lemma backFace_facet_zero (h : p + q = n) :
    (backFace (q + 1) (n + 1) (by omega)).comp (facet (0 : Fin (q + 2))) =
      backFace q (n + 1) (by omega) := by
  change (vertexMap _).comp (vertexMap (0 : Fin (q + 2)).succAbove) = vertexMap _
  rw [vertexMap_comp]
  congr 1
  funext x
  refine Fin.ext ?_
  have hx := x.isLt
  simp only [comp_apply, Fin.succAbove_zero, Fin.val_succ]
  omega

lemma frontFace_facet_last (h : p + q = n) :
    (frontFace (p + 1) (n + 1) (by omega)).comp (facet (Fin.last (p + 1))) =
      frontFace p (n + 1) (by omega) := by
  change (vertexMap _).comp (vertexMap (Fin.last (p + 1)).succAbove) = vertexMap _
  rw [vertexMap_comp]
  congr 1
  funext x
  refine Fin.ext ?_
  simp only [comp_apply, Fin.succAbove_last, Fin.val_castLE, Fin.val_castSucc]

end Faces

section DeckSum

variable (R : Type v) [CommRing R] (π : Type w) [Group π] {E : Type u} [TopologicalSpace E]
  [MulAction π E] [ContinuousConstSMul π E]

lemma translate_comp (g h : π) : (translate (E := E) π g).comp (translate π h) =
    translate π (g * h) := by
  ext x
  exact (mul_smul g h x).symm

lemma deckSum_single (n : ℕ) (g : π) (r : R) (c : Chains R E n) :
    deckSum R π n (MonoidAlgebra.single g r) c = r • push R (translate π g⁻¹) n c := by
  unfold deckSum
  rw [LinearMap.comp_apply]
  change Finsupp.linearCombination R (fun g : π => push R (translate (E := E) π g⁻¹) n)
    (Finsupp.single g r) c = _
  rw [Finsupp.linearCombination_single]
  rfl

lemma push_translate_push (n : ℕ) (g h : π) (c : Chains R E n) :
    push R (translate π g) n (push R (translate π h) n c) =
      push R (translate π (g * h)) n c := by
  rw [push_comp, translate_comp]

lemma deckSum_translate (n : ℕ) (g : π) (a : MonoidAlgebra R π) (c : Chains R E n) :
    deckSum R π n (MonoidAlgebra.single g 1 * a) (push R (translate π g) n c) =
      deckSum R π n a c := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb =>
    rw [mul_add, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, ha, hb]
  | single h r =>
    rw [MonoidAlgebra.single_mul_single, one_mul, deckSum_single, deckSum_single,
      push_translate_push, show (g * h)⁻¹ * g = h⁻¹ by group]

lemma deckSum_boundary (n : ℕ) (a : MonoidAlgebra R π) (c : Chains R E (n + 1)) :
    boundary R n (deckSum R π (n + 1) a c) = deckSum R π n a (boundary R n c) := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb =>
    rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, map_add, ha, hb]
  | single g r => rw [deckSum_single, deckSum_single, map_smul, push_boundary]

lemma deckSum_supported {n : ℕ} {S : Set E} (hS : ∀ g : π, MapsTo (translate π g) S S)
    (a : MonoidAlgebra R π) {c : Chains R E n} (hc : c ∈ supportedIn R S n) :
    deckSum R π n a c ∈ supportedIn R S n := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb =>
    rw [map_add, LinearMap.add_apply]
    exact add_mem ha hb
  | single g r =>
    rw [deckSum_single]
    exact Submodule.smul_mem _ _ (push_supportedIn R _ (hS g⁻¹) n hc)

end DeckSum

section GroupCap

variable {R : Type v} [CommRing R] {π : Type w} [Group π] {E : Type u} [TopologicalSpace E]
  [MulAction π E] [ContinuousConstSMul π E] {p q n : ℕ}

def IsEquivariantCochain {q : ℕ} (ψ : Chains R E q →ₗ[R] MonoidAlgebra R π) : Prop :=
  ∀ (g : π) (c : Chains R E q), ψ (push R (translate π g) q c) = MonoidAlgebra.single g 1 * ψ c

lemma groupCapAt_generator (h : p + q = n) (ψ : Chains R E q →ₗ[R] MonoidAlgebra R π)
    (σ : SingularSimplex E n) :
    groupCapAt R π p q n h ψ (generator σ) =
      deckSum R π p (ψ (generator (σ.comp (backFace q n (by omega)))))
        (generator (σ.comp (frontFace p n (by omega)))) :=
  linearExtend_generator _ _

lemma groupCapAt_add (h : p + q = n) (ψ χ : Chains R E q →ₗ[R] MonoidAlgebra R π)
    (c : Chains R E n) :
    groupCapAt R π p q n h (ψ + χ) c = groupCapAt R π p q n h ψ c + groupCapAt R π p q n h χ c := by
  refine DFunLike.congr_fun (show groupCapAt R π p q n h (ψ + χ) =
    groupCapAt R π p q n h ψ + groupCapAt R π p q n h χ from hom_ext fun σ => ?_) c
  simp only [LinearMap.add_apply, groupCapAt_generator, map_add]

lemma groupCapAt_smul (h : p + q = n) (r : R) (ψ : Chains R E q →ₗ[R] MonoidAlgebra R π)
    (c : Chains R E n) :
    groupCapAt R π p q n h (r • ψ) c = r • groupCapAt R π p q n h ψ c := by
  refine DFunLike.congr_fun (show groupCapAt R π p q n h (r • ψ) =
    r • groupCapAt R π p q n h ψ from hom_ext fun σ => ?_) c
  simp only [LinearMap.smul_apply, groupCapAt_generator, map_smul]

lemma groupCapAt_translate (h : p + q = n) {ψ : Chains R E q →ₗ[R] MonoidAlgebra R π}
    (hψ : IsEquivariantCochain ψ) (g : π) (σ : SingularSimplex E n) :
    groupCapAt R π p q n h ψ (generator ((translate π g).comp σ)) =
      groupCapAt R π p q n h ψ (generator σ) := by
  rw [groupCapAt_generator, groupCapAt_generator, ContinuousMap.comp_assoc,
    ContinuousMap.comp_assoc, ← push_generator R (translate π g), hψ,
    ← push_generator R (translate π g), deckSum_translate]

lemma groupCapAt_boundary_succ (h : p + q = n) (ψ : Chains R E q →ₗ[R] MonoidAlgebra R π)
    (c : Chains R E (n + 1)) :
    boundary R p (groupCapAt R π (p + 1) q (n + 1) (by omega) ψ c) =
      groupCapAt R π p q n h ψ (boundary R n c) +
        (-1 : R) ^ (p + 1) •
          groupCapAt R π p (q + 1) (n + 1) (by omega) (ψ.comp (boundary R q)) c := by
  refine DFunLike.congr_fun (show
    (boundary R p).comp (groupCapAt R π (p + 1) q (n + 1) (by omega) ψ) =
      (groupCapAt R π p q n h ψ).comp (boundary R n) +
        (-1 : R) ^ (p + 1) •
          groupCapAt R π p (q + 1) (n + 1) (by omega) (ψ.comp (boundary R q))
    from hom_ext fun σ => ?_) c
  set A := fun j : Fin (q + 2) => deckSum (E := E) R π p
    (ψ (generator ((σ.comp (backFace (q + 1) (n + 1) (by omega))).comp (facet j)))) with hA
  set F : Chains R E p := generator (σ.comp (frontFace p (n + 1) (by omega))) with hF
  set B := deckSum (E := E) R π p (ψ (generator (σ.comp (backFace q (n + 1) (by omega))))) with hB
  set G := fun i : Fin (p + 2) => (generator ((σ.comp (frontFace (p + 1) (n + 1) (by omega))).comp
    (facet i)) : Chains R E p) with hG
  have hA0 : A 0 = B := by
    simp only [hA, hB, ContinuousMap.comp_assoc, backFace_facet_zero h]
  have hGlast : G (Fin.last (p + 1)) = F := by
    simp only [hG, hF, ContinuousMap.comp_assoc, frontFace_facet_last h]
  have hleft : boundary R p (groupCapAt R π (p + 1) q (n + 1) (by omega) ψ (generator σ)) =
      (∑ i : Fin (p + 1), (-1 : R) ^ i.val • B (G i.castSucc)) + (-1 : R) ^ (p + 1) • B F := by
    rw [groupCapAt_generator, deckSum_boundary, boundary_generator, map_sum]
    simp only [map_smul]
    rw [Fin.sum_univ_castSucc, ← hGlast]
    rfl
  have hright : groupCapAt R π p q n h ψ (boundary R n (generator σ)) =
      (∑ i : Fin (p + 1), (-1 : R) ^ i.val • B (G i.castSucc)) +
        ∑ j : Fin (q + 1), (-1 : R) ^ (p + 1 + j.val) • A j.succ F := by
    rw [boundary_generator, map_sum]
    simp only [map_smul]
    have hsize : n + 2 = (p + 1) + (q + 1) := by omega
    rw [← Fin.sum_congr' _ hsize.symm, Fin.sum_univ_add]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      have hi : (Fin.cast hsize.symm (Fin.castAdd (q + 1) i)).val ≤ p := by
        simp only [Fin.val_cast, Fin.val_castAdd]
        omega
      rw [groupCapAt_generator]
      simp only [ContinuousMap.comp_assoc, facet_frontFace_low h _ hi,
        facet_backFace_low h _ hi]
      simp only [hB, hG, ContinuousMap.comp_assoc, Fin.val_cast, Fin.val_castAdd]
      rfl
    · refine Finset.sum_congr rfl fun j _ => ?_
      have hj : (Fin.cast hsize.symm (Fin.natAdd (p + 1) j)).val = p + j.succ.val := by
        simp only [Fin.val_cast, Fin.val_natAdd, Fin.val_succ]
        omega
      have hp : p < (Fin.cast hsize.symm (Fin.natAdd (p + 1) j)).val := by
        rw [hj, Fin.val_succ]
        omega
      rw [groupCapAt_generator]
      simp only [ContinuousMap.comp_assoc, facet_frontFace_high h _ hp,
        facet_backFace_high h j.succ _ hj]
      simp only [hA, hF, ContinuousMap.comp_assoc, Fin.val_cast, Fin.val_natAdd]
  have hco : groupCapAt R π p (q + 1) (n + 1) (by omega) (ψ.comp (boundary R q)) (generator σ) =
      B F + ∑ j : Fin (q + 1), (-1 : R) ^ j.succ.val • A j.succ F := by
    rw [groupCapAt_generator, LinearMap.comp_apply, boundary_generator, map_sum, map_sum,
      LinearMap.sum_apply]
    simp only [map_smul, LinearMap.smul_apply]
    rw [Fin.sum_univ_succ, ← hA0]
    simp only [Fin.val_zero, pow_zero, one_smul]
    rfl
  simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply]
  rw [hleft, hright, hco, smul_add, Finset.smul_sum, add_assoc]
  congr 1
  rw [add_left_comm, ← Finset.sum_add_distrib, Finset.sum_eq_zero, add_zero]
  intro j _
  rw [smul_smul, ← add_smul, ← pow_add, Fin.val_succ,
    show p + 1 + (j.val + 1) = p + 1 + j.val + 1 from by omega, pow_succ, mul_neg_one,
    add_neg_cancel, zero_smul]

end GroupCap

section BaseCap

variable {R : Type v} [CommRing R] {π : Type w} [Group π] {E M : Type u} [TopologicalSpace E]
  [TopologicalSpace M] [MulAction π E] [ContinuousConstSMul π E] {f : C(E, M)}
  {p q n : ℕ}

omit [ContinuousConstSMul π E] in
lemma exists_lift_simplex (hf : IsQuotientCoveringMap f π) (σ : SingularSimplex M n) :
    ∃ τ : SingularSimplex E n, f.comp τ = σ := by
  have : ContractibleSpace (Simplex n) :=
    (FunctionSimplex.convex_stdSimplex ℝ (Fin (n + 1))).contractibleSpace ⟨_, (vertex (n := n) 0).2⟩
  have : LocallyPathConnectedSpace (Simplex n) :=
    (FunctionSimplex.convex_stdSimplex ℝ (Fin (n + 1))).locallyPathConnectedSpace
  obtain ⟨e, he⟩ := hf.surjective (σ (vertex 0))
  obtain ⟨F, ⟨-, hF⟩, -⟩ := hf.isCoveringMap.existsUnique_continuousMap_lifts σ (vertex 0) e he
  exact ⟨F, ContinuousMap.ext fun x => congrFun hF x⟩

lemma comp_eq_iff_translate (hf : IsQuotientCoveringMap f π) {τ τ' : SingularSimplex E n}
    (h : f.comp τ = f.comp τ') : ∃ g : π, τ = (translate π g).comp τ' := by
  have : ContractibleSpace (Simplex n) :=
    (FunctionSimplex.convex_stdSimplex ℝ (Fin (n + 1))).contractibleSpace ⟨_, (vertex (n := n) 0).2⟩
  obtain ⟨g, hg⟩ := hf.apply_eq_iff_mem_orbit.mp (DFunLike.congr_fun h (vertex 0))
  refine ⟨g, ContinuousMap.ext fun x => ?_⟩
  have := hf.isCoveringMap.eq_of_comp_eq τ.continuous
    ((translate π g).comp τ').continuous (funext fun y => by
      change f (τ y) = f (g • τ' y)
      rw [hf.apply_eq_iff_mem_orbit.mpr ⟨g, rfl⟩]
      exact DFunLike.congr_fun h y) (vertex 0) hg.symm
  exact congrFun this x

omit [ContinuousConstSMul π E] in
lemma push_surjective (hf : IsQuotientCoveringMap f π) (n : ℕ) :
    Surjective (push R f n) := by
  intro c
  induction c using Chains.induction with
  | z => exact ⟨0, map_zero _⟩
  | add x y hx hy =>
    obtain ⟨x', rfl⟩ := hx
    obtain ⟨y', rfl⟩ := hy
    exact ⟨x' + y', map_add _ _ _⟩
  | unit σ r =>
    obtain ⟨τ, rfl⟩ := exists_lift_simplex hf σ
    exact ⟨r • generator τ, by rw [map_smul, push_generator]⟩

def baseCap (hf : IsQuotientCoveringMap f π) (p q n : ℕ) (h : p + q = n)
    (ψ : Chains R E q →ₗ[R] MonoidAlgebra R π) : Chains R M n →ₗ[R] Chains R E p :=
  linearExtend fun σ => groupCapAt R π p q n h ψ (generator (exists_lift_simplex hf σ).choose)

variable (hf : IsQuotientCoveringMap f π)

lemma baseCap_push (h : p + q = n) {ψ : Chains R E q →ₗ[R] MonoidAlgebra R π}
    (hψ : IsEquivariantCochain ψ) (c : Chains R E n) :
    baseCap hf p q n h ψ (push R f n c) = groupCapAt R π p q n h ψ c := by
  refine DFunLike.congr_fun (show (baseCap hf p q n h ψ).comp (push R f n) =
    groupCapAt R π p q n h ψ from hom_ext fun τ => ?_) c
  rw [LinearMap.comp_apply, push_generator, baseCap, linearExtend_generator]
  obtain ⟨g, hg⟩ := comp_eq_iff_translate hf (exists_lift_simplex hf (f.comp τ)).choose_spec
  rw [hg, groupCapAt_translate h hψ]

lemma baseCap_add (h : p + q = n) (ψ χ : Chains R E q →ₗ[R] MonoidAlgebra R π)
    (c : Chains R M n) :
    baseCap hf p q n h (ψ + χ) c = baseCap hf p q n h ψ c + baseCap hf p q n h χ c := by
  refine DFunLike.congr_fun (show baseCap hf p q n h (ψ + χ) =
    baseCap hf p q n h ψ + baseCap hf p q n h χ from hom_ext fun σ => ?_) c
  simp only [baseCap, LinearMap.add_apply, linearExtend_generator, groupCapAt_add]

lemma baseCap_smul (h : p + q = n) (r : R) (ψ : Chains R E q →ₗ[R] MonoidAlgebra R π)
    (c : Chains R M n) :
    baseCap hf p q n h (r • ψ) c = r • baseCap hf p q n h ψ c := by
  refine DFunLike.congr_fun (show baseCap hf p q n h (r • ψ) =
    r • baseCap hf p q n h ψ from hom_ext fun σ => ?_) c
  simp only [baseCap, LinearMap.smul_apply, linearExtend_generator, groupCapAt_smul]

lemma baseCap_zero (h : p + q = n) (c : Chains R M n) :
    baseCap hf p q n h (0 : Chains R E q →ₗ[R] MonoidAlgebra R π) c = 0 := by
  simpa using baseCap_smul hf h (0 : R) (0 : Chains R E q →ₗ[R] MonoidAlgebra R π) c

include hf in
lemma baseCap_boundary_succ (h : p + q = n) {ψ : Chains R E q →ₗ[R] MonoidAlgebra R π}
    (hψ : IsEquivariantCochain ψ) (c : Chains R M (n + 1)) :
    boundary R p (baseCap hf (p + 1) q (n + 1) (by omega) ψ c) =
      baseCap hf p q n h ψ (boundary R n c) +
        (-1 : R) ^ (p + 1) •
          baseCap hf p (q + 1) (n + 1) (by omega) (ψ.comp (boundary R q)) c := by
  have hδ : IsEquivariantCochain (ψ.comp (boundary R q)) := fun g x => by
    simp only [LinearMap.comp_apply, ← push_boundary, hψ g]
  obtain ⟨c', rfl⟩ := push_surjective (R := R) hf (n + 1) c
  rw [baseCap_push hf _ hψ, ← push_boundary, baseCap_push hf _ hψ, baseCap_push hf _ hδ]
  exact groupCapAt_boundary_succ h ψ c'

lemma baseCap_supported (h : p + q = n) (ψ : Chains R E q →ₗ[R] MonoidAlgebra R π)
    {S : Set M} {c : Chains R M n} (hc : c ∈ supportedIn R S n) :
    baseCap hf p q n h ψ c ∈ supportedIn R (f ⁻¹' S) p := by
  have hS : ∀ g : π, MapsTo (translate π g) (f ⁻¹' S) (f ⁻¹' S) := fun g x hx => by
    change f (g • x) ∈ S
    rw [hf.apply_eq_iff_mem_orbit.mpr ⟨g, rfl⟩]
    exact hx
  have key : supportedIn R S n ≤
      (supportedIn R (f ⁻¹' S) p).comap (baseCap hf p q n h ψ) := by
    refine supported_le fun σ hσ => ?_
    rw [Submodule.mem_comap, baseCap, linearExtend_generator, groupCapAt_generator]
    refine deckSum_supported R π hS _ (generator_mem_supported fun t => ?_)
    have hτ := (exists_lift_simplex hf σ).choose_spec
    change f ((exists_lift_simplex hf σ).choose (frontFace p n (by omega) t)) ∈ S
    have ht := DFunLike.congr_fun hτ (frontFace p n (by omega) t)
    rw [ContinuousMap.comp_apply] at ht
    rw [ht]
    exact hσ _
  exact key hc

lemma baseCap_eq_zero (h : p + q = n) {ψ : Chains R E q →ₗ[R] MonoidAlgebra R π}
    {S : Set M} (hψ : ∀ c ∈ supportedIn R (f ⁻¹' S) q, ψ c = 0) {c : Chains R M n}
    (hc : c ∈ supportedIn R S n) : baseCap hf p q n h ψ c = 0 := by
  have key : supportedIn R S n ≤ LinearMap.ker (baseCap hf p q n h ψ) := by
    refine supported_le fun σ hσ => ?_
    rw [LinearMap.mem_ker, baseCap, linearExtend_generator, groupCapAt_generator]
    have h0 : ψ (generator ((exists_lift_simplex hf σ).choose.comp
        (backFace q n (by omega)))) = 0 := by
      refine hψ _ (generator_mem_supported fun t => ?_)
      have ht := DFunLike.congr_fun (exists_lift_simplex hf σ).choose_spec
        (backFace q n (by omega) t)
      rw [ContinuousMap.comp_apply] at ht
      change f ((exists_lift_simplex hf σ).choose (backFace q n (by omega) t)) ∈ S
      rw [ht]
      exact hσ _
    rw [h0, map_zero, LinearMap.zero_apply]
  exact key hc

end BaseCap

end Novikov.LefschetzDuality
