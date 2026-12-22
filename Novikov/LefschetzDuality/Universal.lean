module

public import Novikov.LefschetzDuality.Split
public import Novikov.LefschetzDuality.Base

@[expose] public section

noncomputable section

open Set Function Topology OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains

namespace Novikov.LefschetzDuality

universe u v w

variable {R : Type v} [CommRing R] {π : Type w} [Group π] {E : Type u} [TopologicalSpace E]
  [MulAction π E] [ContinuousConstSMul π E] {A B : Set E} {n : ℕ}

variable (R) in
def relCycles (A B : Set E) (q : ℕ) : Submodule R (Chains R E q) where
  carrier := {z | z ∈ supportedIn R B q ∧ IsRelCycle R A q z}
  zero_mem' := ⟨Submodule.zero_mem _, by
    cases q with
    | zero => trivial
    | succ k =>
      change boundary R k 0 ∈ _
      rw [map_zero]
      exact Submodule.zero_mem _⟩
  add_mem' := fun {a b} ha hb => ⟨add_mem ha.1 hb.1, by
    cases q with
    | zero => trivial
    | succ k =>
      change boundary R k (a + b) ∈ _
      rw [map_add]
      exact add_mem ha.2 hb.2⟩
  smul_mem' := fun r a ha => ⟨Submodule.smul_mem _ r ha.1, by
    cases q with
    | zero => trivial
    | succ k =>
      change boundary R k (r • a) ∈ _
      rw [map_smul]
      exact Submodule.smul_mem _ r ha.2⟩

variable (R) in
def RelAcyclic (A B : Set E) (q : ℕ) : Prop :=
  ∀ z ∈ relCycles R A B q, ∃ w ∈ supportedIn R B (q + 1), z - boundary R q w ∈ supportedIn R A q

lemma mapsTo_of_invariant {S : Set E} (hS : ∀ (g : π) (x : E), x ∈ S → g • x ∈ S) (g : π) :
    MapsTo (translate π g) S S := fun x hx => hS g x hx

lemma push_translate_supported {S : Set E} (hS : ∀ (g : π) (x : E), x ∈ S → g • x ∈ S) (g : π)
    {q : ℕ} {c : Chains R E q} (hc : c ∈ supportedIn R S q) :
    push R (translate π g) q c ∈ supportedIn R S q :=
  push_supportedIn R _ (mapsTo_of_invariant hS g) q hc

open Classical in
def filling (A B : Set E) (q : ℕ) (z : Chains R E q) : Chains R E (q + 1) :=
  if h : ∃ w ∈ supportedIn R B (q + 1), z - boundary R q w ∈ supportedIn R A q then h.choose else 0

lemma filling_mem (q : ℕ) (z : Chains R E q) : filling A B q z ∈ supportedIn R B (q + 1) := by
  unfold filling
  split_ifs with h
  exacts [h.choose_spec.1, Submodule.zero_mem _]

lemma filling_spec {q : ℕ} {z : Chains R E q}
    (h : ∃ w ∈ supportedIn R B (q + 1), z - boundary R q w ∈ supportedIn R A q) :
    z - boundary R q (filling A B q z) ∈ supportedIn R A q := by
  unfold filling
  rw [dite_eq_left h]
  exact h.choose_spec.2

open Classical in
def contractionStep (A B : Set E) (q : ℕ) (t : Chains R E q →ₗ[R] Chains R E q) :
    Chains R E q →ₗ[R] Chains R E (q + 1) :=
  linearExtend fun σ => if (∀ x, σ x ∈ B) ∧ ¬∀ x, σ x ∈ A then
    push R (translate π (SplitData.elt (π := π) q σ)) (q + 1)
      (filling A B q (t (generator (SplitData.rep (π := π) q σ)))) else 0

variable (R π) in
def contraction (A B : Set E) : (q : ℕ) → Chains R E q →ₗ[R] Chains R E (q + 1)
  | 0 => contractionStep (π := π) A B 0 LinearMap.id
  | k + 1 => contractionStep (π := π) A B (k + 1)
      (LinearMap.id - (contraction A B k).comp (boundary R k))

variable (R π) in
def reduced (A B : Set E) : (q : ℕ) → Chains R E q →ₗ[R] Chains R E q
  | 0 => LinearMap.id
  | k + 1 => LinearMap.id - (contraction R π A B k).comp (boundary R k)

lemma contraction_eq (q : ℕ) :
    contraction R π A B q = contractionStep (π := π) A B q (reduced R π A B q) := by
  cases q <;> rfl

variable (hA : ∀ (g : π) (x : E), x ∈ A → g • x ∈ A)
  (hB : ∀ (g : π) (x : E), x ∈ B → g • x ∈ B) (hfree : ∀ (g : π) (x : E), g • x = x → g = 1)

lemma contraction_generator (q : ℕ) (σ : SingularSimplex E q)
    (h : (∀ x, σ x ∈ B) ∧ ¬∀ x, σ x ∈ A) :
    contraction R π A B q (generator σ) =
      push R (translate π (SplitData.elt (π := π) q σ)) (q + 1)
        (filling A B q (reduced R π A B q (generator (SplitData.rep (π := π) q σ)))) := by
  classical
  rw [contraction_eq, contractionStep, linearExtend_generator]
  exact ite_eq_left h

lemma contraction_generator_zero (q : ℕ) (σ : SingularSimplex E q)
    (h : ¬((∀ x, σ x ∈ B) ∧ ¬∀ x, σ x ∈ A)) : contraction R π A B q (generator σ) = 0 := by
  classical
  rw [contraction_eq, contractionStep, linearExtend_generator]
  exact ite_eq_right h

lemma contraction_supported (q : ℕ) (c : Chains R E q) (hc : c ∈ supportedIn R A q) :
    contraction R π A B q c = 0 := by
  have h : supportedIn R A q ≤ LinearMap.ker (contraction R π A B q) :=
    supported_le fun σ hσ => contraction_generator_zero q σ fun h => h.2 hσ
  exact h hc

include hB in
lemma contraction_mem (q : ℕ) (c : Chains R E q) :
    contraction R π A B q c ∈ supportedIn R B (q + 1) := by
  have h : (⊤ : Submodule R (Chains R E q)) ≤
      (supportedIn R B (q + 1)).comap (contraction R π A B q) := by
    intro c _
    induction c using Finsupp.induction_linear with
    | zero => exact Submodule.zero_mem _
    | add a b ha hb => exact Submodule.add_mem _ (ha trivial) (hb trivial)
    | single σ r =>
      have e : (Finsupp.single σ r : Chains R E q) = r • generator σ :=
        (Finsupp.smul_single_one σ r).symm
      rw [e]
      refine Submodule.smul_mem _ r ?_
      change contraction R π A B q (generator σ) ∈ supportedIn R B (q + 1)
      by_cases h : (∀ x, σ x ∈ B) ∧ ¬∀ x, σ x ∈ A
      · rw [contraction_generator q σ h]
        exact push_translate_supported hB _ (filling_mem _ _)
      · rw [contraction_generator_zero q σ h]
        exact Submodule.zero_mem _
  exact h Submodule.mem_top

include hA hB hfree in
lemma contraction_translate (q : ℕ) (g : π) (c : Chains R E q) :
    contraction R π A B q (push R (translate π g) q c) =
      push R (translate π g) (q + 1) (contraction R π A B q c) := by
  refine DFunLike.congr_fun (show (contraction R π A B q).comp (push R (translate π g) q) =
    (push R (translate π g) (q + 1)).comp (contraction R π A B q) from
      hom_ext fun σ => ?_) c
  rw [LinearMap.comp_apply, LinearMap.comp_apply, push_generator]
  have hiff : ((∀ x, (translate π g).comp σ x ∈ B) ∧ ¬∀ x, (translate π g).comp σ x ∈ A) ↔
      (∀ x, σ x ∈ B) ∧ ¬∀ x, σ x ∈ A := by
    rw [SplitData.mem_translate hB, SplitData.mem_translate hA]
  by_cases h : (∀ x, σ x ∈ B) ∧ ¬∀ x, σ x ∈ A
  · rw [contraction_generator q σ h, contraction_generator q _ (hiff.mpr h),
      SplitData.rep_translate, SplitData.elt_translate_of_free hfree]
    rw [push_translate_push]
  · rw [contraction_generator_zero q σ h, contraction_generator_zero q _ (mt hiff.mp h),
      map_zero]

include hA hB hfree in
lemma reduced_translate (q : ℕ) (g : π) (c : Chains R E q) :
    reduced R π A B q (push R (translate π g) q c) =
      push R (translate π g) q (reduced R π A B q c) := by
  cases q with
  | zero => rfl
  | succ k =>
    change push R (translate π g) (k + 1) c -
        contraction R π A B k (boundary R k (push R (translate π g) (k + 1) c)) =
      push R (translate π g) (k + 1) (c - contraction R π A B k (boundary R k c))
    rw [← push_boundary, contraction_translate hA hB hfree, map_sub]

include hA hB hfree in
lemma contraction_spec (hH : ∀ q < n, RelAcyclic R A B q) :
    ∀ q < n, ∀ c ∈ supportedIn R B q,
      reduced R π A B q c - boundary R q (contraction R π A B q c) ∈ supportedIn R A q := by
  intro q
  induction q using Nat.strong_induction_on with
  | _ q ih =>
    intro hq c hc
    have key : supportedIn R B q ≤ (supportedIn R A q).comap
        (reduced R π A B q - (boundary R q).comp (contraction R π A B q)) := by
      refine supported_le fun σ hσ => ?_
      change reduced R π A B q (generator σ) -
        boundary R q (contraction R π A B q (generator σ)) ∈ supportedIn R A q
      by_cases hσA : ∀ x, σ x ∈ A
      · have hg : (generator σ : Chains R E q) ∈ supportedIn R A q := generator_mem_supported hσA
        rw [contraction_supported q _ hg, map_zero, sub_zero]
        cases q with
        | zero => exact hg
        | succ k =>
          change generator σ - contraction R π A B k (boundary R k (generator σ)) ∈ _
          have hb : boundary R k (generator σ) ∈ supportedIn R A k :=
            (supportedComplex R A).d_mem hg
          rw [contraction_supported k _ hb, sub_zero]
          exact hg
      · set τ := SplitData.rep (π := π) q σ with hτ
        set g := SplitData.elt (π := π) q σ with hg
        have hστ : σ = (translate π g).comp τ := SplitData.elt_spec q σ
        have hτB : ∀ x, τ x ∈ B :=
          (SplitData.mem_translate hB q g τ).mp (hστ ▸ hσ)
        have hτg : (generator τ : Chains R E q) ∈ supportedIn R B q := generator_mem_supported hτB
        have hz : reduced R π A B q (generator τ) ∈ relCycles R A B q := by
          cases q with
          | zero => exact ⟨hτg, trivial⟩
          | succ k =>
            have hb : boundary R k (generator τ) ∈ supportedIn R B k :=
              (supportedComplex R B).d_mem hτg
            refine ⟨sub_mem hτg (contraction_mem hB _ _), ?_⟩
            have h1 := ih k (Nat.lt_succ_self k) (Nat.lt_of_succ_lt hq) _ hb
            have h2 : reduced R π A B k (boundary R k (generator τ)) =
                boundary R k (generator τ) := by
              cases k with
              | zero => rfl
              | succ j =>
                change boundary R (j + 1) (generator τ) -
                  contraction R π A B j (boundary R j (boundary R (j + 1) (generator τ))) = _
                rw [show boundary R j (boundary R (j + 1) (generator τ)) = 0 from
                  (singularComplex R E).d_sq j _, map_zero, sub_zero]
            rw [h2] at h1
            change boundary R k (generator τ -
              contraction R π A B k (boundary R k (generator τ))) ∈ _
            rwa [map_sub]
        have h1 := filling_spec (hH q hq _ hz)
        have h2 := push_translate_supported hA g h1
        have e : (generator σ : Chains R E q) = push R (translate π g) q (generator τ) := by
          rw [push_generator, ← hστ]
        rw [contraction_generator q σ ⟨hσ, hσA⟩, e, reduced_translate hA hB hfree, ← push_boundary,
          ← map_sub]
        exact h2
    exact key hc

include hA hB hfree in
lemma reduced_mem_relCycles (hH : ∀ q < n, RelAcyclic R A B q) {c : Chains R E n}
    (hc : c ∈ supportedIn R B n) : reduced R π A B n c ∈ relCycles R A B n := by
  cases n with
  | zero => exact ⟨hc, trivial⟩
  | succ k =>
    have hb : boundary R k c ∈ supportedIn R B k := (supportedComplex R B).d_mem hc
    refine ⟨sub_mem hc (contraction_mem hB _ _), ?_⟩
    have h1 := contraction_spec hA hB hfree hH k (Nat.lt_succ_self k) _ hb
    have h2 : reduced R π A B k (boundary R k c) = boundary R k c := by
      cases k with
      | zero => rfl
      | succ j =>
        change boundary R (j + 1) c -
          contraction R π A B j (boundary R j (boundary R (j + 1) c)) = _
        rw [show boundary R j (boundary R (j + 1) c) = 0 from (singularComplex R E).d_sq j _,
          map_zero, sub_zero]
    rw [h2] at h1
    change boundary R k (c - contraction R π A B k (boundary R k c)) ∈ _
    rwa [map_sub]

lemma reduced_of_relCycle {c : Chains R E n} (hc : IsRelCycle R A n c) :
    reduced R π A B n c = c := by
  cases n with
  | zero => rfl
  | succ k =>
    change c - contraction R π A B k (boundary R k c) = c
    rw [contraction_supported k _ hc, sub_zero]

include hA hB hfree in
theorem exists_cochain_of_hom (hH : ∀ q < n, RelAcyclic R A B q)
    (F : relCycles R A B n →ₗ[R] MonoidAlgebra R π)
    (hF : ∀ (z : relCycles R A B n) (w : Chains R E (n + 1)) (a : Chains R E n),
      w ∈ supportedIn R B (n + 1) → a ∈ supportedIn R A n → z.1 = boundary R n w + a → F z = 0)
    (hFe : ∀ (g : π) (z z' : relCycles R A B n),
      z'.1 = push R (translate π g) n z.1 → F z' = MonoidAlgebra.single g 1 * F z) :
    ∃ α : Chains R E n →ₗ[R] MonoidAlgebra R π, IsEquivariantCochain α ∧
      (∀ c ∈ supportedIn R A n, α c = 0) ∧
        (∀ c ∈ supportedIn R B (n + 1), α (boundary R n c) = 0) ∧
          ∀ z : relCycles R A B n, α z.1 = F z := by
  classical
  let P : Chains R E n →ₗ[R] Chains R E n :=
    linearExtend fun σ => if ∀ x, σ x ∈ B then generator σ else 0
  have hPg (σ : SingularSimplex E n) (h : ∀ x, σ x ∈ B) : P (generator σ) = generator σ := by
    change linearExtend _ (generator σ) = _
    rw [linearExtend_generator]
    exact ite_eq_left h
  have hPg' (σ : SingularSimplex E n) (h : ¬∀ x, σ x ∈ B) : P (generator σ) = 0 := by
    change linearExtend _ (generator σ) = _
    rw [linearExtend_generator]
    exact ite_eq_right h
  have hPB (c : Chains R E n) : P c ∈ supportedIn R B n := by
    refine DFunLike.congr_fun (show (supportedIn R B n).mkQ.comp P = 0 from
      hom_ext fun σ => ?_) c |> (Submodule.Quotient.mk_eq_zero _).mp
    rw [LinearMap.comp_apply, LinearMap.zero_apply]
    refine (Submodule.Quotient.mk_eq_zero _).mpr ?_
    by_cases h : ∀ x, σ x ∈ B
    · rw [hPg σ h]
      exact generator_mem_supported h
    · rw [hPg' σ h]
      exact Submodule.zero_mem _
  have hPid (c : Chains R E n) (hc : c ∈ supportedIn R B n) : P c = c := by
    have h : supportedIn R B n ≤ LinearMap.ker (P - LinearMap.id) := by
      refine supported_le fun σ hσ => ?_
      rw [LinearMap.mem_ker, LinearMap.sub_apply, hPg σ hσ, LinearMap.id_apply, sub_self]
    exact sub_eq_zero.mp (h hc)
  have hPe (g : π) (c : Chains R E n) :
      P (push R (translate π g) n c) = push R (translate π g) n (P c) := by
    refine DFunLike.congr_fun (show P.comp (push R (translate π g) n) =
      (push R (translate π g) n).comp P from hom_ext fun σ => ?_) c
    rw [LinearMap.comp_apply, LinearMap.comp_apply, push_generator]
    by_cases h : ∀ x, σ x ∈ B
    · rw [hPg σ h, hPg _ ((SplitData.mem_translate hB n g σ).mpr h), push_generator]
    · rw [hPg' σ h, hPg' _ (mt (SplitData.mem_translate hB n g σ).mp h), map_zero]
  let Q : Chains R E n →ₗ[R] relCycles R A B n :=
    LinearMap.codRestrict (relCycles R A B n) ((reduced R π A B n).comp P)
      fun c => reduced_mem_relCycles hA hB hfree hH (hPB c)
  let α : Chains R E n →ₗ[R] MonoidAlgebra R π := F.comp Q
  have key : ∀ c ∈ supportedIn R B n, ∀ z : relCycles R A B n,
      z.1 = reduced R π A B n c → α c = F z := by
    intro c hc z hz
    refine congrArg F (Subtype.ext ?_)
    change reduced R π A B n (P c) = z.1
    rw [hPid c hc, hz]
  have hαe : IsEquivariantCochain α := by
    intro g c
    refine hFe g (Q c) (Q (push R (translate π g) n c)) ?_
    change reduced R π A B n (P (push R (translate π g) n c)) =
      push R (translate π g) n (reduced R π A B n (P c))
    rw [hPe, reduced_translate hA hB hfree]
  refine ⟨α, hαe, fun c hc => ?_, fun c hc => ?_, fun z => ?_⟩
  · have hr : IsRelCycle R A n (P c) ∧ P c ∈ supportedIn R A n := by
      have h : supportedIn R A n ≤ (supportedIn R A n).comap P := by
        refine supported_le fun σ hσ => ?_
        change P (generator σ) ∈ supportedIn R A n
        by_cases h : ∀ x, σ x ∈ B
        · rw [hPg σ h]
          exact generator_mem_supported hσ
        · rw [hPg' σ h]
          exact Submodule.zero_mem _
      have h1 : P c ∈ supportedIn R A n := h hc
      refine ⟨?_, h1⟩
      cases n with
      | zero => trivial
      | succ k => exact (supportedComplex R A).d_mem h1
    refine hF (Q c) 0 (P c) (Submodule.zero_mem _) hr.2 ?_
    change reduced R π A B n (P c) = boundary R n 0 + P c
    rw [reduced_of_relCycle hr.1, map_zero, zero_add]
  · have hb : boundary R n c ∈ supportedIn R B n := (supportedComplex R B).d_mem hc
    have hr : IsRelCycle R A n (boundary R n c) := by
      cases n with
      | zero => trivial
      | succ k =>
        change boundary R k (boundary R (k + 1) c) ∈ _
        rw [show boundary R k (boundary R (k + 1) c) = 0 from (singularComplex R E).d_sq k c]
        exact Submodule.zero_mem _
    refine hF (Q (boundary R n c)) c 0 hc (Submodule.zero_mem _) ?_
    change reduced R π A B n (P (boundary R n c)) = boundary R n c + 0
    rw [hPid _ hb, reduced_of_relCycle hr, add_zero]
  · refine key _ z.2.1 z ?_
    exact (reduced_of_relCycle z.2.2).symm

include hA hB hfree in
theorem exists_eq_comp_boundary_of_vanishes {k : ℕ} (hH : ∀ q < k + 1, RelAcyclic R A B q)
    {α : Chains R E (k + 1) →ₗ[R] MonoidAlgebra R π} (hα : IsEquivariantCochain α)
    (h : ∀ z ∈ relCycles R A B (k + 1), α z = 0) :
    ∃ β : Chains R E k →ₗ[R] MonoidAlgebra R π, IsEquivariantCochain β ∧
      (∀ c ∈ supportedIn R A k, β c = 0) ∧
        ∀ c ∈ supportedIn R B (k + 1), α c = β (boundary R k c) := by
  refine ⟨α.comp (contraction R π A B k), fun g c => ?_, fun c hc => ?_, fun c hc => ?_⟩
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, contraction_translate hA hB hfree, hα]
  · rw [LinearMap.comp_apply, contraction_supported k c hc, map_zero]
  · have h1 := h _ (reduced_mem_relCycles hA hB hfree hH hc)
    change α (c - contraction R π A B k (boundary R k c)) = 0 at h1
    rwa [map_sub, sub_eq_zero] at h1

end Novikov.LefschetzDuality
