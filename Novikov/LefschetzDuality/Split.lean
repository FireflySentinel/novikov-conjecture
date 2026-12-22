module

public import Novikov.LefschetzDuality.Cap

@[expose] public section

noncomputable section

open Set Function Topology OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains

namespace Novikov.LefschetzDuality

universe u v w

variable {R : Type v} [CommRing R] {π : Type w} [Group π] {E : Type u} [TopologicalSpace E]
  [MulAction π E] [ContinuousConstSMul π E]

section Bar

def bar : MonoidAlgebra R π →ₗ[R] MonoidAlgebra R π :=
  (Finsupp.linearCombination R fun g : π => MonoidAlgebra.single g⁻¹ (1 : R)).comp
    (MonoidAlgebra.coeffLinearEquiv R).toLinearMap

lemma bar_single (g : π) (r : R) :
    bar (MonoidAlgebra.single g r) = MonoidAlgebra.single g⁻¹ r := by
  change Finsupp.linearCombination R (fun g : π => MonoidAlgebra.single g⁻¹ (1 : R))
    (Finsupp.single g r) = _
  rw [Finsupp.linearCombination_single, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]

lemma bar_one : bar (1 : MonoidAlgebra R π) = 1 := by
  rw [MonoidAlgebra.one_def, bar_single, inv_one]

lemma bar_mul_single_inv (a : MonoidAlgebra R π) (g : π) :
    bar (a * MonoidAlgebra.single g⁻¹ 1) = MonoidAlgebra.single g 1 * bar a := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => rw [add_mul, map_add, map_add, mul_add, ha, hb]
  | single h r =>
    rw [MonoidAlgebra.single_mul_single, bar_single, bar_single, MonoidAlgebra.single_mul_single,
      mul_one, one_mul, _root_.mul_inv_rev, inv_inv]

end Bar

lemma cochain_deckSum {q : ℕ} {ψ : Chains R E q →ₗ[R] MonoidAlgebra R π}
    (hψ : IsEquivariantCochain ψ) (a : MonoidAlgebra R π) (c : Chains R E q) :
    ψ (deckSum R π q a c) = bar a * ψ c := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, LinearMap.add_apply, map_add, ha, hb, map_add, add_mul]
  | single g r =>
    rw [deckSum_single, map_smul, hψ, bar_single, ← smul_mul_assoc,
      MonoidAlgebra.smul_single, smul_eq_mul, mul_one]

lemma push_deckSum (q : ℕ) (g : π) (a : MonoidAlgebra R π) (c : Chains R E q) :
    push R (translate π g) q (deckSum R π q a c) =
      deckSum R π q (a * MonoidAlgebra.single g⁻¹ 1) c := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb =>
    rw [add_mul, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, map_add, ha, hb]
  | single h r =>
    rw [MonoidAlgebra.single_mul_single, mul_one, deckSum_single, deckSum_single, map_smul,
      push_translate_push, _root_.mul_inv_rev, inv_inv]

lemma deckSum_one (q : ℕ) (c : Chains R E q) : deckSum R π q 1 c = c := by
  rw [MonoidAlgebra.one_def, deckSum_single, one_smul, inv_one]
  have h : translate (E := E) π (1 : π) = ContinuousMap.id E := by
    ext x
    exact one_smul π x
  rw [h, push_id]

structure SplitData (R : Type v) [CommRing R] (π : Type w) [Group π] (E : Type u)
    [TopologicalSpace E] [MulAction π E] [ContinuousConstSMul π E] where
  total : Set E
  left : Set E
  right : Set E
  total_invariant : ∀ (g : π) (x : E), x ∈ total → g • x ∈ total
  left_invariant : ∀ (g : π) (x : E), x ∈ left → g • x ∈ left
  right_invariant : ∀ (g : π) (x : E), x ∈ right → g • x ∈ right
  free : ∀ (g : π) (x : E), g • x = x → g = 1
  degree : ℕ
  fundamental : Chains R E degree
  fundamental_mem : fundamental ∈ supportedIn R total degree

namespace SplitData

variable (D : SplitData R π E)

def small (q : ℕ) : Submodule R (Chains R E q) :=
  supportedIn R D.left q ⊔ supportedIn R D.right q

def span (q : ℕ) : Submodule R (Chains R E q) :=
  if h : D.degree = q then LinearMap.range ((deckSum R π q).flip (h ▸ D.fundamental)) else ⊥

def IsRelativeCycle : (q : ℕ) → Chains R E q → Prop
  | 0, _ => True
  | k + 1, x => boundary R k x ∈ D.small k

structure IsSplit : Prop where
  boundary_generator : D.IsRelativeCycle D.degree D.fundamental
  free_generator : ∀ a : MonoidAlgebra R π,
    deckSum R π D.degree a D.fundamental ∈
      (supportedIn R D.total (D.degree + 1)).map (boundary R D.degree) ⊔ D.small D.degree →
        deckSum R π D.degree a D.fundamental = 0
  generates : ∀ (q : ℕ) (x : Chains R E q), x ∈ supportedIn R D.total q →
    D.IsRelativeCycle q x →
      ∃ y ∈ supportedIn R D.total (q + 1), x - boundary R q y ∈ D.small q ⊔ D.span q

def IsIn (q : ℕ) (σ : SingularSimplex E q) : Prop :=
  (∀ t, σ t ∈ D.total) ∧ ¬((∀ t, σ t ∈ D.left) ∨ ∀ t, σ t ∈ D.right)

def orbit (q : ℕ) : Setoid (SingularSimplex E q) where
  r σ τ := ∃ g : π, σ = (translate π g).comp τ
  iseqv := by
    refine ⟨fun σ => ⟨1, ?_⟩, ?_, ?_⟩
    · ext t
      exact (one_smul π (σ t)).symm
    · rintro σ τ ⟨g, rfl⟩
      refine ⟨g⁻¹, ?_⟩
      ext t
      exact (inv_smul_smul g (τ t)).symm
    · rintro σ τ ρ ⟨g, rfl⟩ ⟨k, rfl⟩
      exact ⟨g * k, by rw [← ContinuousMap.comp_assoc, translate_comp]⟩

def rep (q : ℕ) (σ : SingularSimplex E q) : SingularSimplex E q :=
  (Quotient.mk (orbit (π := π) (E := E) q) σ).out

lemma exists_rep (q : ℕ) (σ : SingularSimplex E q) :
    ∃ g : π, σ = (translate π g).comp (rep (π := π) q σ) :=
  (orbit (π := π) q).iseqv.symm (Quotient.mk_out (s := orbit (π := π) q) σ)

def elt (q : ℕ) (σ : SingularSimplex E q) : π := (exists_rep (π := π) q σ).choose

lemma elt_spec (q : ℕ) (σ : SingularSimplex E q) :
    σ = (translate π (elt (π := π) q σ)).comp (rep (π := π) q σ) :=
  (exists_rep q σ).choose_spec

lemma rep_translate (q : ℕ) (g : π) (σ : SingularSimplex E q) :
    rep (π := π) q ((translate π g).comp σ) = rep (π := π) q σ := by
  unfold rep
  rw [Quotient.sound (s := orbit (π := π) q) (show (orbit (π := π) q).r
    ((translate π g).comp σ) σ from ⟨g, rfl⟩)]

lemma elt_translate_of_free (hfree : ∀ (g : π) (x : E), g • x = x → g = 1) (q : ℕ) (g : π)
    (σ : SingularSimplex E q) :
    elt (π := π) q ((translate π g).comp σ) = g * elt (π := π) q σ := by
  have h₁ := elt_spec (π := π) q ((translate π g).comp σ)
  rw [rep_translate] at h₁
  have h₂ : (translate π g).comp σ =
      (translate π (g * elt (π := π) q σ)).comp (rep (π := π) q σ) := by
    conv_lhs => rw [elt_spec (π := π) q σ]
    rw [← ContinuousMap.comp_assoc, translate_comp]
  have h := DFunLike.congr_fun (h₁.symm.trans h₂) (vertex 0)
  set x := rep (π := π) q σ (vertex 0)
  change elt (π := π) q ((translate π g).comp σ) • x = (g * elt (π := π) q σ) • x at h
  have := hfree ((g * elt (π := π) q σ)⁻¹ * elt (π := π) q ((translate π g).comp σ)) x
    (by rw [mul_smul, h, inv_smul_smul])
  exact (inv_mul_eq_one.mp this).symm

include D in
lemma elt_translate (q : ℕ) (g : π) (σ : SingularSimplex E q) :
    elt (π := π) q ((translate π g).comp σ) = g * elt (π := π) q σ :=
  elt_translate_of_free D.free q g σ

lemma mem_translate {S : Set E} (hS : ∀ (g : π) (x : E), x ∈ S → g • x ∈ S) (q : ℕ) (g : π)
    (σ : SingularSimplex E q) :
    (∀ t, (translate π g).comp σ t ∈ S) ↔ ∀ t, σ t ∈ S := by
  refine ⟨fun h t => ?_, fun h t => hS g _ (h t)⟩
  have := hS g⁻¹ _ (h t)
  change g⁻¹ • g • σ t ∈ S at this
  rwa [inv_smul_smul] at this

lemma isIn_translate (q : ℕ) (g : π) (σ : SingularSimplex E q) :
    D.IsIn q ((translate π g).comp σ) ↔ D.IsIn q σ := by
  unfold IsIn
  rw [mem_translate D.total_invariant, mem_translate D.left_invariant,
    mem_translate D.right_invariant]

lemma isIn_rep {q : ℕ} {σ : SingularSimplex E q} (h : D.IsIn q σ) :
    D.IsIn q (rep (π := π) q σ) := by
  rw [elt_spec (π := π) q σ, D.isIn_translate] at h
  exact h

open Classical in
def lift (q : ℕ) (x : Chains R E q) : Chains R E (q + 1) :=
  if h : ∃ y ∈ supportedIn R D.total (q + 1), x - boundary R q y ∈ D.small q ⊔ D.span q
    then h.choose else 0

lemma lift_mem (q : ℕ) (x : Chains R E q) : D.lift q x ∈ supportedIn R D.total (q + 1) := by
  unfold lift
  split_ifs with h
  exacts [h.choose_spec.1, Submodule.zero_mem _]

lemma lift_spec {q : ℕ} {x : Chains R E q}
    (h : ∃ y ∈ supportedIn R D.total (q + 1), x - boundary R q y ∈ D.small q ⊔ D.span q) :
    x - boundary R q (D.lift q x) ∈ D.small q ⊔ D.span q := by
  unfold lift
  rw [dite_eq_left h]
  exact h.choose_spec.2

open Classical in
def step (q : ℕ) (r : Chains R E q →ₗ[R] Chains R E q) : Chains R E q →ₗ[R] Chains R E (q + 1) :=
  linearExtend fun σ => if D.IsIn q σ then
    push R (translate π (elt (π := π) q σ)) (q + 1)
      (D.lift q (r (generator (rep (π := π) q σ)))) else 0

lemma step_generator_of_not (q : ℕ) (r : Chains R E q →ₗ[R] Chains R E q)
    {σ : SingularSimplex E q} (h : ¬D.IsIn q σ) : D.step q r (generator σ) = 0 := by
  classical
  unfold step
  rw [linearExtend_generator, ite_eq_right h]

lemma step_generator (q : ℕ) (r : Chains R E q →ₗ[R] Chains R E q)
    {σ : SingularSimplex E q} (h : D.IsIn q σ) :
    D.step q r (generator σ) = push R (translate π (elt (π := π) q σ)) (q + 1)
      (D.lift q (r (generator (rep (π := π) q σ)))) := by
  classical
  unfold step
  rw [linearExtend_generator, ite_eq_left h]

lemma step_translate (q : ℕ) (r : Chains R E q →ₗ[R] Chains R E q) (g : π)
    (c : Chains R E q) :
    D.step q r (push R (translate π g) q c) = push R (translate π g) (q + 1) (D.step q r c) := by
  classical
  refine DFunLike.congr_fun (show (D.step q r).comp (push R (translate π g) q) =
    (push R (translate π g) (q + 1)).comp (D.step q r) from hom_ext fun σ => ?_) c
  simp only [LinearMap.comp_apply, push_generator]
  by_cases h : D.IsIn q σ
  · rw [D.step_generator q r ((D.isIn_translate q g σ).mpr h), D.step_generator q r h,
      rep_translate, D.elt_translate, push_translate_push]
  · rw [D.step_generator_of_not q r (fun h' => h ((D.isIn_translate q g σ).mp h')),
      D.step_generator_of_not q r h, map_zero]

lemma step_mem (q : ℕ) (r : Chains R E q →ₗ[R] Chains R E q) (c : Chains R E q) :
    D.step q r c ∈ supportedIn R D.total (q + 1) := by
  have h : (⊤ : Submodule R (Chains R E q)) ≤
      (supportedIn R D.total (q + 1)).comap (D.step q r) := by
    intro c _
    induction c using Chains.induction with
    | z => exact Submodule.zero_mem _
    | add x y hx hy => exact add_mem (hx trivial) (hy trivial)
    | unit σ a =>
      refine Submodule.smul_mem _ _ ?_
      rw [Submodule.mem_comap]
      by_cases hσ : D.IsIn q σ
      · rw [D.step_generator q r hσ]
        exact push_supportedIn R _ (fun x hx => D.total_invariant _ x hx) _ (D.lift_mem q _)
      · rw [D.step_generator_of_not q r hσ]
        exact Submodule.zero_mem _
  exact h trivial

lemma step_small (q : ℕ) (r : Chains R E q →ₗ[R] Chains R E q) {c : Chains R E q}
    (hc : c ∈ D.small q) : D.step q r c = 0 := by
  have h : D.small q ≤ LinearMap.ker (D.step q r) := by
    refine sup_le (supported_le fun σ hσ => ?_) (supported_le fun σ hσ => ?_)
    · exact D.step_generator_of_not q r fun h => h.2 (Or.inl hσ)
    · exact D.step_generator_of_not q r fun h => h.2 (Or.inr hσ)
  exact h hc

def contraction : (q : ℕ) → Chains R E q →ₗ[R] Chains R E (q + 1)
  | 0 => D.step 0 LinearMap.id
  | k + 1 => D.step (k + 1) (LinearMap.id - (contraction k).comp (boundary R k))

def residual : (q : ℕ) → Chains R E q →ₗ[R] Chains R E q
  | 0 => LinearMap.id
  | k + 1 => LinearMap.id - (D.contraction k).comp (boundary R k)

lemma contraction_eq (q : ℕ) : D.contraction q = D.step q (D.residual q) := by
  cases q <;> rfl

lemma contraction_translate (q : ℕ) (g : π) (c : Chains R E q) :
    D.contraction q (push R (translate π g) q c) =
      push R (translate π g) (q + 1) (D.contraction q c) := by
  rw [D.contraction_eq, D.step_translate]

lemma contraction_mem (q : ℕ) (c : Chains R E q) :
    D.contraction q c ∈ supportedIn R D.total (q + 1) := by
  rw [D.contraction_eq]
  exact D.step_mem _ _ _

lemma contraction_small (q : ℕ) {c : Chains R E q} (hc : c ∈ D.small q) :
    D.contraction q c = 0 := by
  rw [D.contraction_eq]
  exact D.step_small _ _ hc

lemma contraction_of_not (q : ℕ) {σ : SingularSimplex E q} (h : ¬D.IsIn q σ) :
    D.contraction q (generator σ) = 0 := by
  rw [D.contraction_eq]
  exact D.step_generator_of_not _ _ h

lemma residual_translate (q : ℕ) (g : π) (c : Chains R E q) :
    D.residual q (push R (translate π g) q c) =
      push R (translate π g) q (D.residual q c) := by
  cases q with
  | zero => rfl
  | succ k =>
    change push R (translate π g) (k + 1) c -
        D.contraction k (boundary R k (push R (translate π g) (k + 1) c)) =
      push R (translate π g) (k + 1) (c - D.contraction k (boundary R k c))
    rw [← push_boundary, D.contraction_translate, map_sub]

lemma small_translate (q : ℕ) (g : π) {c : Chains R E q} (hc : c ∈ D.small q) :
    push R (translate π g) q c ∈ D.small q := by
  have h : D.small q ≤ (D.small q).comap (push R (translate π g) q) := by
    refine sup_le (fun c hc => ?_) (fun c hc => ?_)
    · exact Submodule.mem_sup_left
        (push_supportedIn R _ (fun x hx => D.left_invariant g x hx) q hc)
    · exact Submodule.mem_sup_right
        (push_supportedIn R _ (fun x hx => D.right_invariant g x hx) q hc)
  exact h hc

lemma small_sup_span_translate (q : ℕ) (g : π) {c : Chains R E q}
    (hc : c ∈ D.small q ⊔ D.span q) : push R (translate π g) q c ∈ D.small q ⊔ D.span q := by
  obtain ⟨t, ht, s, hs, rfl⟩ := Submodule.mem_sup.mp hc
  rw [map_add]
  refine add_mem (Submodule.mem_sup_left (D.small_translate q g ht)) (Submodule.mem_sup_right ?_)
  unfold span at hs ⊢
  split_ifs at hs ⊢ with h
  · obtain ⟨a, rfl⟩ := hs
    exact ⟨a * MonoidAlgebra.single g⁻¹ 1, (push_deckSum q g a _).symm⟩
  · rw [Submodule.mem_bot] at hs
    rw [hs, map_zero]
    exact Submodule.zero_mem _

lemma residual_generator_small (q : ℕ) {σ : SingularSimplex E q}
    (h : (∀ t, σ t ∈ D.left) ∨ ∀ t, σ t ∈ D.right) :
    D.residual q (generator σ) = generator σ ∧ generator σ ∈ D.small q := by
  have hs : (generator σ : Chains R E q) ∈ D.small q := by
    rcases h with h | h
    · exact Submodule.mem_sup_left (generator_mem_supported h)
    · exact Submodule.mem_sup_right (generator_mem_supported h)
  refine ⟨?_, hs⟩
  cases q with
  | zero => rfl
  | succ k =>
    have hb : boundary R k (generator σ) ∈ D.small k := by
      rw [boundary_generator]
      refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
      rcases h with h | h
      · exact Submodule.mem_sup_left (generator_mem_supported fun t => h _)
      · exact Submodule.mem_sup_right (generator_mem_supported fun t => h _)
    change generator σ - D.contraction k (boundary R k (generator σ)) = generator σ
    rw [D.contraction_small k hb, sub_zero]

theorem split (hD : D.IsSplit) (q : ℕ) (x : Chains R E q) (hx : x ∈ supportedIn R D.total q) :
    D.residual q x - boundary R q (D.contraction q x) ∈ D.small q ⊔ D.span q := by
  induction q with
  | zero =>
    refine (supported_le (M := (D.small 0 ⊔ D.span 0).comap
      (D.residual 0 - (boundary R 0).comp (D.contraction 0))) fun σ hσ => ?_) hx
    rw [Submodule.mem_comap, LinearMap.sub_apply, LinearMap.comp_apply]
    exact step 0 σ hσ (fun _ _ => trivial)
  | succ k ih =>
    refine (supported_le (M := (D.small (k + 1) ⊔ D.span (k + 1)).comap
      (D.residual (k + 1) - (boundary R (k + 1)).comp (D.contraction (k + 1)))) fun σ hσ => ?_) hx
    rw [Submodule.mem_comap, LinearMap.sub_apply, LinearMap.comp_apply]
    refine step (k + 1) σ hσ fun ρ hρ => ?_
    set w := boundary R k (generator ρ) with hw
    have hwm : w ∈ supportedIn R D.total k :=
      (supportedComplex R D.total).d_mem (generator_mem_supported hρ)
    have hrw : D.residual k w = w := by
      cases k with
      | zero => rfl
      | succ j =>
        change w - D.contraction j (boundary R j w) = w
        rw [show boundary R j w = 0 from (singularComplex R E).d_sq j (generator ρ), map_zero,
          sub_zero]
    have h1 := ih w hwm
    rw [hrw] at h1
    change boundary R k (generator ρ - D.contraction k w) ∈ D.small k
    rw [map_sub, ← hw]
    obtain ⟨t, ht, s, hs, he⟩ := Submodule.mem_sup.mp h1
    suffices s = 0 by
      rw [this, add_zero] at he
      rwa [← he]
    unfold span at hs
    split_ifs at hs with hk
    · subst hk
      obtain ⟨a, rfl⟩ := hs
      change deckSum R π D.degree a D.fundamental = 0
      refine hD.free_generator a ?_
      have he' : deckSum R π D.degree a D.fundamental =
          boundary R D.degree (generator ρ - D.contraction D.degree w) - t := by
        rw [map_sub, ← hw]
        exact eq_sub_of_add_eq' he
      rw [he']
      refine sub_mem (Submodule.mem_sup_left ⟨_, ?_, rfl⟩) (Submodule.mem_sup_right ht)
      exact sub_mem (generator_mem_supported hρ) (D.contraction_mem _ _)
    · exact (Submodule.mem_bot R).mp hs
where
  step (q : ℕ) (σ : SingularSimplex E q) (hσ : σ ∈ simplicesIn D.total q)
      (hc : ∀ ρ : SingularSimplex E q, (∀ t, ρ t ∈ D.total) →
        D.IsRelativeCycle q (D.residual q (generator ρ))) :
      D.residual q (generator σ) - boundary R q (D.contraction q (generator σ)) ∈
        D.small q ⊔ D.span q := by
    by_cases h : D.IsIn q σ
    · have hr := D.isIn_rep h
      have hm : D.residual q (generator (rep (π := π) q σ)) ∈ supportedIn R D.total q := by
        cases q with
        | zero => exact generator_mem_supported hr.1
        | succ k =>
          exact sub_mem (generator_mem_supported hr.1) (D.contraction_mem _ _)
      have hl := D.lift_spec (hD.generates q _ hm (hc _ hr.1))
      have hg : (generator σ : Chains R E q) = push R (translate π (elt (π := π) q σ)) q
          (generator (rep (π := π) q σ)) := by
        rw [push_generator, ← elt_spec]
      have h1 : D.contraction q (generator σ) =
          push R (translate π (elt (π := π) q σ)) (q + 1)
            (D.lift q (D.residual q (generator (rep (π := π) q σ)))) := by
        rw [D.contraction_eq, D.step_generator _ _ h]
      have h2 : D.residual q (generator σ) =
          push R (translate π (elt (π := π) q σ)) q
            (D.residual q (generator (rep (π := π) q σ))) := by
        conv_lhs => rw [hg]
        exact D.residual_translate _ _ _
      rw [h1, h2, ← push_boundary, ← map_sub]
      exact D.small_sup_span_translate _ _ hl
    · have h' : (∀ t, σ t ∈ D.left) ∨ ∀ t, σ t ∈ D.right :=
        not_not.mp fun h' => h ⟨hσ, h'⟩
      obtain ⟨h1, h2⟩ := D.residual_generator_small q h'
      rw [D.contraction_of_not q h, map_zero, sub_zero, h1]
      exact Submodule.mem_sup_left h2

variable {D}

theorem vanishing_zero (hD : D.IsSplit) {ψ : Chains R E 0 →ₗ[R] MonoidAlgebra R π}
    (hψ : IsEquivariantCochain ψ) (hs : ∀ c ∈ D.small 0, ψ c = 0)
    (hc : ∀ y ∈ supportedIn R D.total 1, ψ (boundary R 0 y) = 0)
    (hg : ∀ h : D.degree = 0, ψ (h ▸ D.fundamental) = 0)
    (x : Chains R E 0) (hx : x ∈ supportedIn R D.total 0) : ψ x = 0 := by
  have h := D.split hD 0 x hx
  obtain ⟨t, ht, s, hs', he⟩ := Submodule.mem_sup.mp h
  have hψs : ψ s = 0 := by
    unfold span at hs'
    split_ifs at hs' with h0
    · obtain ⟨a, rfl⟩ := hs'
      change ψ (deckSum R π 0 a (h0 ▸ D.fundamental)) = 0
      rw [cochain_deckSum hψ, hg h0, mul_zero]
    · rw [(Submodule.mem_bot R).mp hs', map_zero]
  have he' := congrArg ψ he
  rw [map_add, hs t ht, hψs, add_zero, map_sub, hc _ (D.contraction_mem 0 x), sub_zero] at he'
  exact he'.symm

theorem vanishing_succ (hD : D.IsSplit) {k : ℕ}
    {ψ : Chains R E (k + 1) →ₗ[R] MonoidAlgebra R π}
    (hψ : IsEquivariantCochain ψ) (hs : ∀ c ∈ D.small (k + 1), ψ c = 0)
    (hc : ∀ y ∈ supportedIn R D.total (k + 2), ψ (boundary R (k + 1) y) = 0)
    (hg : ∀ h : D.degree = k + 1, ψ (h ▸ D.fundamental) = 0)
    (x : Chains R E (k + 1)) (hx : x ∈ supportedIn R D.total (k + 1)) :
    ψ x = ψ (D.contraction k (boundary R k x)) := by
  have h := D.split hD (k + 1) x hx
  obtain ⟨t, ht, s, hs', he⟩ := Submodule.mem_sup.mp h
  have hψs : ψ s = 0 := by
    unfold span at hs'
    split_ifs at hs' with h0
    · obtain ⟨a, rfl⟩ := hs'
      change ψ (deckSum R π (k + 1) a (h0 ▸ D.fundamental)) = 0
      rw [cochain_deckSum hψ, hg h0, mul_zero]
    · rw [(Submodule.mem_bot R).mp hs', map_zero]
  have he' := congrArg ψ he
  rw [map_add, hs t ht, hψs, add_zero, map_sub, hc _ (D.contraction_mem (k + 1) x),
    sub_zero] at he'
  change 0 = ψ (x - D.contraction k (boundary R k x)) at he'
  rw [map_sub] at he'
  exact sub_eq_zero.mp he'.symm

set_option maxSynthPendingDepth 3 in
theorem exists_cocycle (hD : D.IsSplit)
    (hfree : ∀ a : MonoidAlgebra R π, deckSum R π D.degree a D.fundamental = 0 → a = 0)
    (b : MonoidAlgebra R π) :
    ∃ ψ : Chains R E D.degree →ₗ[R] MonoidAlgebra R π, IsEquivariantCochain ψ ∧
      (∀ c ∈ D.small D.degree, ψ c = 0) ∧
      (∀ y ∈ supportedIn R D.total (D.degree + 1), ψ (boundary R D.degree y) = 0) ∧
      ψ D.fundamental = b := by
  classical
  set N := D.degree with hN
  let P : Chains R E N →ₗ[R] Chains R E N :=
    linearExtend fun σ => if (∀ t, σ t ∈ D.total) then generator σ else 0
  have hPmem : ∀ c ∈ supportedIn R D.total N, P c = c := by
    intro c hc
    have h : supportedIn R D.total N ≤ LinearMap.eqLocus P LinearMap.id := by
      refine supported_le fun σ hσ => ?_
      change P (generator σ) = generator σ
      simp only [P, linearExtend_generator]
      exact ite_eq_left hσ
    exact h hc
  have hPm : ∀ c, P c ∈ supportedIn R D.total N := by
    intro c
    induction c using Chains.induction with
    | z => rw [map_zero]; exact Submodule.zero_mem _
    | add x y hx hy => rw [map_add]; exact add_mem hx hy
    | unit σ a =>
      rw [map_smul]
      refine Submodule.smul_mem _ _ ?_
      simp only [P, linearExtend_generator]
      split_ifs with h
      exacts [generator_mem_supported h, Submodule.zero_mem _]
  have hPt : ∀ (g : π) c, P (push R (translate π g) N c) =
      push R (translate π g) N (P c) := by
    intro g c
    refine DFunLike.congr_fun (show P.comp (push R (translate π g) N) =
      (push R (translate π g) N).comp P from hom_ext fun σ => ?_) c
    simp only [LinearMap.comp_apply, push_generator, P, linearExtend_generator]
    simp only [mem_translate D.total_invariant]
    split_ifs
    exacts [(push_generator R _ σ).symm, (map_zero _).symm]
  let F : Chains R E N →ₗ[R] Chains R E N :=
    (D.residual N - (boundary R N).comp (D.contraction N)).comp P
  have hF : ∀ c, F c ∈ D.small N ⊔ D.span N := fun c => D.split hD N _ (hPm c)
  have hspan : D.span N = LinearMap.range ((deckSum R π N).flip D.fundamental) := by
    unfold span
    rw [dite_eq_left hN.symm]
  let j : MonoidAlgebra R π × D.small N →ₗ[R] Chains R E N :=
    ((deckSum R π N).flip D.fundamental).coprod (D.small N).subtype
  have hj : Injective j := by
    intro x y hxy
    rw [← sub_eq_zero]
    have h : j (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    generalize x - y = z at h ⊢
    obtain ⟨a, t⟩ := z
    change deckSum R π N a D.fundamental + t.1 = 0 at h
    have ha : a = 0 := by
      refine hfree a (hD.free_generator a (Submodule.mem_sup_right ?_))
      change deckSum R π N a D.fundamental ∈ D.small N
      rw [eq_neg_of_add_eq_zero_left h]
      exact neg_mem t.2
    rw [ha, map_zero, LinearMap.zero_apply, zero_add] at h
    exact Prod.ext ha (Subtype.ext h)
  have hrange : LinearMap.range j = D.small N ⊔ D.span N := by
    rw [LinearMap.range_coprod, Submodule.range_subtype, sup_comm, hspan]
  let e := LinearEquiv.ofInjective j hj
  let G : Chains R E N →ₗ[R] LinearMap.range j :=
    F.codRestrict _ fun c => hrange ▸ hF c
  let A : Chains R E N →ₗ[R] MonoidAlgebra R π :=
    (LinearMap.fst R _ _).comp (e.symm.toLinearMap.comp G)
  have hA : ∀ c (a : MonoidAlgebra R π) (t : D.small N),
      F c = deckSum R π N a D.fundamental + t.1 → A c = a := by
    intro c a t h
    have : e (a, t) = G c := Subtype.ext h.symm
    change (e.symm (G c)).1 = a
    rw [← this, e.symm_apply_apply]
  have hA' : ∀ c, ∃ t : D.small N, F c = deckSum R π N (A c) D.fundamental + t.1 := by
    intro c
    refine ⟨(e.symm (G c)).2, ?_⟩
    have := congrArg Subtype.val (e.apply_symm_apply (G c))
    exact this.symm
  refine ⟨(LinearMap.mulRight R b).comp (bar.comp A), ?_, ?_, ?_, ?_⟩
  · intro g c
    obtain ⟨t, ht⟩ := hA' c
    have hF' : F (push R (translate π g) N c) = push R (translate π g) N (F c) := by
      change D.residual N (P (push R (translate π g) N c)) -
          boundary R N (D.contraction N (P (push R (translate π g) N c))) =
        push R (translate π g) N (D.residual N (P c) - boundary R N (D.contraction N (P c)))
      rw [hPt, D.residual_translate, D.contraction_translate, ← push_boundary, map_sub]
    have h := hA (push R (translate π g) N c) (A c * MonoidAlgebra.single g⁻¹ 1)
      ⟨_, D.small_translate N g t.2⟩ (by rw [hF', ht, map_add, push_deckSum])
    change bar (A (push R (translate π g) N c)) * b =
      MonoidAlgebra.single g 1 * (bar (A c) * b)
    rw [h, bar_mul_single_inv, mul_assoc]
  · intro c hc
    have hPc : P c ∈ D.small N ∧ D.residual N (P c) - boundary R N (D.contraction N (P c)) = P c := by
      have hm : D.small N ≤ (D.small N).comap P := by
        have h₁ : ∀ S : Set E, supportedIn R S N ≤ (supportedIn R S N).comap P := by
          intro S
          refine supported_le fun σ hσ => ?_
          rw [Submodule.mem_comap]
          simp only [P, linearExtend_generator]
          split_ifs
          exacts [generator_mem_supported hσ, Submodule.zero_mem _]
        exact sup_le (fun c hc => Submodule.mem_sup_left (h₁ _ hc))
          (fun c hc => Submodule.mem_sup_right (h₁ _ hc))
      have h1 : P c ∈ D.small N := hm hc
      refine ⟨h1, ?_⟩
      rw [D.contraction_small N h1, map_zero, sub_zero]
      have h2 : D.small N ≤ LinearMap.eqLocus (D.residual N) LinearMap.id :=
        sup_le (supported_le fun σ hσ => (D.residual_generator_small N (Or.inl hσ)).1)
          (supported_le fun σ hσ => (D.residual_generator_small N (Or.inr hσ)).1)
      exact h2 h1
    have h := hA c 0 ⟨P c, hPc.1⟩ (by
      rw [map_zero, LinearMap.zero_apply, zero_add]
      exact hPc.2)
    change bar (A c) * b = 0
    rw [h, map_zero, zero_mul]
  · intro y hy
    have hb : boundary R N y ∈ supportedIn R D.total N :=
      (supportedComplex R D.total).d_mem hy
    have hr : D.residual N (boundary R N y) = boundary R N y := by
      have key : ∀ (m : ℕ) (z : Chains R E (m + 1)),
          D.residual m (boundary R m z) = boundary R m z := by
        intro m z
        cases m with
        | zero => rfl
        | succ i =>
          change boundary R (i + 1) z -
            D.contraction i (boundary R i (boundary R (i + 1) z)) = boundary R (i + 1) z
          rw [show boundary R i (boundary R (i + 1) z) = 0 from (singularComplex R E).d_sq i z,
            map_zero, sub_zero]
      exact key N y
    obtain ⟨t, ht⟩ := hA' (boundary R N y)
    have hF' : F (boundary R N y) =
        boundary R N (y - D.contraction N (boundary R N y)) := by
      change D.residual N (P (boundary R N y)) -
          boundary R N (D.contraction N (P (boundary R N y))) = _
      rw [hPmem _ hb, hr, map_sub]
    have ha : A (boundary R N y) = 0 := by
      refine hfree _ (hD.free_generator _ ?_)
      have he : deckSum R π N (A (boundary R N y)) D.fundamental =
          boundary R N (y - D.contraction N (boundary R N y)) - t.1 := by
        rw [← hF', ht, add_sub_cancel_right]
      change deckSum R π N (A (boundary R N y)) D.fundamental ∈ _
      rw [he]
      exact sub_mem (Submodule.mem_sup_left ⟨_, sub_mem hy (D.contraction_mem _ _), rfl⟩)
        (Submodule.mem_sup_right t.2)
    change bar (A (boundary R N y)) * b = 0
    rw [ha, map_zero, zero_mul]
  · have hr : D.residual N D.fundamental = D.fundamental := by
      have key : ∀ (m : ℕ) (z : Chains R E m), D.IsRelativeCycle m z → D.residual m z = z := by
        intro m z hz
        cases m with
        | zero => rfl
        | succ i =>
          change z - D.contraction i (boundary R i z) = z
          rw [D.contraction_small i hz, sub_zero]
      exact key N _ hD.boundary_generator
    have hF' : F D.fundamental =
        D.fundamental - boundary R N (D.contraction N D.fundamental) := by
      change D.residual N (P D.fundamental) -
          boundary R N (D.contraction N (P D.fundamental)) = _
      rw [hPmem _ D.fundamental_mem, hr]
    obtain ⟨t, ht⟩ := hA' D.fundamental
    have ha : A D.fundamental - 1 = 0 := by
      refine hfree _ (hD.free_generator _ ?_)
      have he : deckSum R π N (A D.fundamental - 1) D.fundamental =
          boundary R N (-D.contraction N D.fundamental) - t.1 := by
        rw [map_sub, LinearMap.sub_apply, deckSum_one, map_neg, ← sub_eq_zero]
        rw [hF'] at ht
        have := sub_eq_zero.mpr ht
        rw [← neg_eq_zero]
        rw [← this]
        abel
      change deckSum R π N (A D.fundamental - 1) D.fundamental ∈ _
      rw [he]
      exact sub_mem (Submodule.mem_sup_left ⟨_, neg_mem (D.contraction_mem _ _), rfl⟩)
        (Submodule.mem_sup_right t.2)
    change bar (A D.fundamental) * b = b
    rw [sub_eq_zero.mp ha, bar_one, one_mul]

end SplitData

end Novikov.LefschetzDuality
