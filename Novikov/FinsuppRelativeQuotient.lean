module

public import Novikov.SmallChainComplex
public import Mathlib.LinearAlgebra.Isomorphisms

@[expose] public section

noncomputable section

open scoped Classical BigOperators

namespace Novikov

universe u

abbrev basisOutside {S : Type u} (P : Set S) : Submodule ℚ (S →₀ ℚ) :=
  Finsupp.supported ℚ ℚ Pᶜ

def basisProjection {S : Type u} (P : Set S) : (S →₀ ℚ) →ₗ[ℚ] basisOutside P where
  toFun c := ⟨c.filter (fun x => x ∉ P),by
    rw [Finsupp.mem_supported,Finsupp.support_filter]
    intro x hx
    exact (Finset.mem_filter.mp hx).2⟩
  map_add' x y := by
    apply Subtype.ext
    exact Finsupp.filter_add
  map_smul' a x := by
    apply Subtype.ext
    exact (Finsupp.filter_smul (p := fun x : S => x ∉ P) (b := a) (v := x))

lemma basisProjection_apply {S : Type u} (P : Set S) (c : S →₀ ℚ) :
    (basisProjection P c).1 = c.filter (fun x => x ∉ P) := rfl

lemma basisProjection_retract {S : Type u} (P : Set S) (c : basisOutside P) :
    basisProjection P c.1 = c := by
  apply Subtype.ext
  ext x
  by_cases hx : x ∈ P
  · have h := (Finsupp.mem_supported' ℚ c.1).mp c.2 x (fun hh => hh hx)
    rw [basisProjection_apply,Finsupp.filter_apply_neg (fun x : S => x ∉ P) c.1 (fun hn => hn hx),h]
  · rw [basisProjection_apply,Finsupp.filter_apply_pos (fun x : S => x ∉ P) c.1 hx]

lemma basisProjection_eq_zero_iff {S : Type u} (P : Set S) (c : S →₀ ℚ) :
    basisProjection P c = 0 ↔ c ∈ Finsupp.supported ℚ ℚ P := by
  constructor
  · intro h
    apply (Finsupp.mem_supported' ℚ c).mpr
    intro x hx
    have he := congrArg (fun z : basisOutside P => z.1 x) h
    rw [basisProjection_apply] at he
    change c.filter (fun x => x ∉ P) x = 0 at he
    rwa [Finsupp.filter_apply_pos (fun x : S => x ∉ P) c hx] at he
  · intro h
    apply Subtype.ext
    ext x
    by_cases hx : x ∈ P
    · rw [basisProjection_apply]
      exact Finsupp.filter_apply_neg (fun x : S => x ∉ P) c (fun hn => hn hx)
    · rw [basisProjection_apply,Finsupp.filter_apply_pos (fun x : S => x ∉ P) c hx]
      exact (Finsupp.mem_supported' ℚ c).mp h x hx

lemma basisProjection_ker {S : Type u} (P : Set S) :
    LinearMap.ker (basisProjection P) = Finsupp.supported ℚ ℚ P := by
  ext c
  exact basisProjection_eq_zero_iff P c

def basisQuotientEquiv {S : Type u} (P : Set S) :
    ((S →₀ ℚ) ⧸ Finsupp.supported ℚ ℚ P) ≃ₗ[ℚ] basisOutside P :=
  (Submodule.quotEquivOfEq _ _ (basisProjection_ker P).symm).trans
    ((basisProjection P).quotKerEquivOfSurjective (fun c => ⟨c.1,basisProjection_retract P c⟩))

lemma basisProjection_difference_inside {S : Type u} (P : Set S) (c : S →₀ ℚ) :
    c - (basisProjection P c).1 ∈ Finsupp.supported ℚ ℚ P := by
  rw [←basisProjection_eq_zero_iff,map_sub,basisProjection_retract,sub_self]

def basisQuotientMap {S T : Type u} (P : Set S) (Q : Set T) (L : (S→₀ℚ) →ₗ[ℚ] T→₀ℚ) :
    basisOutside P →ₗ[ℚ] basisOutside Q :=
  (basisProjection Q).comp (L.comp (basisOutside P).subtype)

lemma basisQuotientMap_apply {S T : Type u} (P : Set S) (Q : Set T) (L : (S→₀ℚ) →ₗ[ℚ] T→₀ℚ)
    (c : basisOutside P) : basisQuotientMap P Q L c = basisProjection Q (L c.1) := rfl

lemma basisQuotientMap_project {S T : Type u} (P : Set S) (Q : Set T) (L : (S→₀ℚ) →ₗ[ℚ] T→₀ℚ)
    (h : ∀ c ∈ Finsupp.supported ℚ ℚ P, L c ∈ Finsupp.supported ℚ ℚ Q)
    (c : S→₀ℚ) :
    basisQuotientMap P Q L (basisProjection P c) = basisProjection Q (L c) := by
  have h₁ := (basisProjection_eq_zero_iff Q (L (c-(basisProjection P c).1))).mpr
    (h _ (basisProjection_difference_inside P c))
  rw [map_sub,map_sub] at h₁
  exact (sub_eq_zero.mp h₁).symm

lemma basisQuotientMap_preserve_supported {S T : Type u} (P : Set S) (Q : Set T)
    (P' : Set S) (Q' : Set T) (L : (S→₀ℚ) →ₗ[ℚ] T→₀ℚ)
    (h : ∀ c ∈ Finsupp.supported ℚ ℚ P', L c ∈ Finsupp.supported ℚ ℚ Q')
    (c : basisOutside P) (hc : c.1 ∈ Finsupp.supported ℚ ℚ P') :
    (basisQuotientMap P Q L c).1 ∈ Finsupp.supported ℚ ℚ Q' := by
  rw [Finsupp.mem_supported,basisQuotientMap_apply,basisProjection_apply,Finsupp.support_filter]
  exact fun _ hx => (Finsupp.mem_supported ℚ _).mp (h _ hc) (Finset.mem_filter.mp hx).1

end Novikov
