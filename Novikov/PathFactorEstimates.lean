module

public import Novikov.PathEstimates
public import Novikov.PathDegree

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open Gr
open scoped BigOperators

inductive CoefficientFactor where
  | scalar (r : ℝ)
  | oneForm (c : ℤ → ℝ)
  | twoForm (B : ℤ → ℤ → ℝ)

def CoefficientFactor.form : CoefficientFactor → Gr ℝ
  | .scalar r => Gr.scalar r
  | .oneForm c => Gr.oneForm c
  | .twoForm B => Gr.twoForm B

def CoefficientFactor.degree : CoefficientFactor → ℕ
  | .scalar _ => 0
  | .oneForm _ => 1
  | .twoForm _ => 2

def CoefficientFactor.bound (D : ℝ) (f : CoefficientFactor) : Prop :=
  match f with
  | .scalar _ => True
  | .oneForm c => ∀ i, |c i|≤D
  | .twoForm B => ∀ i j, i<j → |B i j|≤D

def CoefficientFactor.scalarPart : CoefficientFactor → ℝ
  | .scalar r => r
  | _ => 1

def coefficientOnes : List CoefficientFactor → List (ℤ → ℝ)
  | [] => []
  | .oneForm c :: l => c::coefficientOnes l
  | _::l => coefficientOnes l

def coefficientTwos : List CoefficientFactor → List (ℤ → ℤ → ℝ)
  | [] => []
  | .twoForm B :: l => B::coefficientTwos l
  | _::l => coefficientTwos l

def coefficientDegree (l : List CoefficientFactor) : ℕ := (l.map CoefficientFactor.degree).sum

theorem coefficientDegree_eq (l : List CoefficientFactor) :
    coefficientDegree l = (coefficientOnes l).length + 2*(coefficientTwos l).length := by
  induction l with
  | nil => rfl
  | cons a l ih => cases a <;> simp [coefficientDegree,coefficientOnes,coefficientTwos,CoefficientFactor.degree] at * <;> omega

theorem CoefficientFactor.form_degree (f : CoefficientFactor) : FormDegree f.degree f.form := by
  cases f with
  | scalar r => exact FormDegree.scalar _
  | oneForm c => exact FormDegree.oneForm _
  | twoForm B =>
    intro I h
    exact Gr.twoForm_of_card_ne _ (fun e => h (by simp [CoefficientFactor.degree,e]))

theorem coefficientFactors_degree (l : List CoefficientFactor) :
    FormDegree (coefficientDegree l) ((l.map CoefficientFactor.form).prod) := by
  induction l with
  | nil => simpa [coefficientDegree,Gr.one_eq_scalar] using FormDegree.scalar 1
  | cons a l ih =>
    simp only [List.map_cons,List.prod_cons,coefficientDegree,List.sum_cons,Nat.cast_add] at *
    exact a.form_degree.mul ih

theorem coefficientFactors_product (l : List CoefficientFactor) :
    (l.map CoefficientFactor.form).prod =
      (l.map CoefficientFactor.scalarPart).prod •
      ((coefficientOnes l).map Gr.oneForm).prod * ((coefficientTwos l).map Gr.twoForm).prod := by
  induction l with
  | nil => simp [coefficientOnes,coefficientTwos]
  | cons a l ih =>
    rw [List.map_cons,List.prod_cons,ih]
    cases a with
    | scalar r =>
      simp only [CoefficientFactor.form,coefficientOnes,coefficientTwos,List.map_cons,List.prod_cons,CoefficientFactor.scalarPart]
      have hs (g : Gr ℝ) : Gr.scalar r * g = r • g := by
        ext I; rw [Gr.scalar_mul_apply,Gr.smul_apply,smul_eq_mul]
      rw [hs,← smul_mul_assoc,smul_smul,smul_mul_assoc]
    | oneForm c =>
      simp only [CoefficientFactor.form,coefficientOnes,coefficientTwos,List.map_cons,List.prod_cons,CoefficientFactor.scalarPart,one_mul]
      rw [← mul_assoc,mul_smul_comm,← smul_mul_assoc]
    | twoForm B =>
      simp only [CoefficientFactor.form,coefficientOnes,coefficientTwos,List.map_cons,List.prod_cons,CoefficientFactor.scalarPart,one_mul]
      have h := Gr.even_commute (Gr.Central.of_comm (Gr.twoForm B)) (Gr.bar_twoForm B)
        (((coefficientOnes l).map Gr.oneForm).prod : Gr ℝ)
      rw [smul_mul_assoc,mul_smul_comm,smul_mul_assoc]
      congr 1
      rw [← mul_assoc,h.eq,mul_assoc]

theorem coefficientOnes_mem (l : List CoefficientFactor) (c : ℤ→ℝ) (hc : c∈coefficientOnes l) :
    CoefficientFactor.oneForm c∈l := by
  induction l with
  | nil => simp [coefficientOnes] at hc
  | cons a l ih =>
    cases a <;> simp [coefficientOnes] at hc
    · exact List.mem_cons_of_mem _ (ih hc)
    · rcases hc with rfl|h
      · simp
      · exact List.mem_cons_of_mem _ (ih h)
    · exact List.mem_cons_of_mem _ (ih hc)

theorem coefficientTwos_mem (l : List CoefficientFactor) (B : ℤ→ℤ→ℝ) (hB : B∈coefficientTwos l) :
    CoefficientFactor.twoForm B∈l := by
  induction l with
  | nil => simp [coefficientTwos] at hB
  | cons a l ih =>
    cases a <;> simp [coefficientTwos] at hB
    · exact List.mem_cons_of_mem _ (ih hB)
    · exact List.mem_cons_of_mem _ (ih hB)
    · rcases hB with rfl|h
      · simp
      · exact List.mem_cons_of_mem _ (ih h)

theorem coefficientFactors_bound (l : List CoefficientFactor) (I : Finset ℤ) (D : ℝ) (hD : 1 ≤ D)
    (hb : ∀ f ∈ l, f.bound D) :
    |((l.map CoefficientFactor.form).prod : Gr ℝ) I| ≤
      |(l.map CoefficientFactor.scalarPart).prod| *
      D ^ I.card * (I.card : ℝ)^((3/4:ℝ)*I.card) := by
  by_cases hi : I.card=coefficientDegree l
  · rw [coefficientFactors_product,smul_mul_assoc,Gr.smul_apply,smul_eq_mul,abs_mul,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    apply mixed_form_coefficient_bound (coefficientOnes l) (coefficientTwos l) I
      (hi.trans (coefficientDegree_eq l)) D hD id id
    · intro c hc i _
      exact hb (.oneForm c) (coefficientOnes_mem l c hc) i
    · intro B hB i _ j _ hij
      exact hb (.twoForm B) (coefficientTwos_mem l B hB) i j hij
  · have hz := coefficientFactors_degree l I (by exact_mod_cast hi)
    rw [hz,abs_zero]
    positivity

theorem FormDegree.scalar_repr {f : Gr ℝ} (h : FormDegree 0 f) :
    f = Gr.scalar (f ∅) := by
  ext I
  by_cases hi : I=∅
  · subst I; simp [Gr.scalar_apply]
  · rw [Gr.scalar_apply,ite_eq_right hi,h I (by exact_mod_cast Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr hi))]

theorem FormDegree.oneForm_repr {f : Gr ℝ} (h : FormDegree 1 f) :
    f = Gr.oneForm (fun i => f {i}) := by
  ext I
  by_cases hi : I.card=1
  · obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp hi; simp
  · rw [Gr.oneForm_of_card_ne _ hi,h I (by exact_mod_cast hi)]

theorem FormDegree.twoForm_repr {f : Gr ℝ} (h : FormDegree 2 f) :
    f = Gr.twoForm (fun i j => f {i,j}) := by
  ext I
  by_cases hi : I.card=2
  · obtain ⟨i,j,hij,rfl⟩ := Finset.card_eq_two.mp hi
    rcases lt_or_gt_of_ne hij with hij|hij
    · rw [Gr.twoForm_pair _ hij]
    · rw [Finset.pair_comm,Gr.twoForm_pair _ hij]
  · rw [Gr.twoForm_of_card_ne _ hi,h I (by exact_mod_cast hi)]

def factorOfForm (k : ℕ) (f : Gr ℝ) : CoefficientFactor :=
  match k with
  | 0 => .scalar (f ∅)
  | 1 => .oneForm (fun i => f {i})
  | _ => .twoForm (fun i j => f {i,j})

theorem factorOfForm_form {k : ℕ} {f : Gr ℝ} (h : FormDegree k f) (hk : k ≤ 2) :
    (factorOfForm k f).form = f := by
  have hcases : k=0 ∨ k=1 ∨ k=2 := by omega
  rcases hcases with rfl|rfl|rfl
  · exact (h.scalar_repr).symm
  · exact (h.oneForm_repr).symm
  · exact (h.twoForm_repr).symm

theorem factorOfForm_bound (k : ℕ) (f : Gr ℝ) (D : ℝ) (h : ∀ I, |f I| ≤ D) :
    (factorOfForm k f).bound D := by
  cases k with
  | zero => trivial
  | succ k => cases k <;> simp only [factorOfForm,CoefficientFactor.bound] <;> intros <;> apply h

theorem factorOfForm_scalarBound (k : ℕ) (f : Gr ℝ) (D : ℝ) (hD : 1 ≤ D) (h : ∀ I, |f I| ≤ D) :
    |(factorOfForm k f).scalarPart| ≤ D := by
  cases k with
  | zero => exact h ∅
  | succ k => cases k <;> simp [factorOfForm,CoefficientFactor.scalarPart,hD]

theorem actualCoefficientProduct_bound (l : List (ℕ × Gr ℝ)) (I : Finset ℤ) (D : ℝ) (hD : 1 ≤ D)
    (h : ∀ x∈l, x.1 ≤ 2 ∧ FormDegree x.1 x.2 ∧ ∀ J, |x.2 J| ≤ D) :
    |((l.map Prod.snd).prod : Gr ℝ) I| ≤ D^(l.length+I.card) * (I.card:ℝ)^((3/4:ℝ)*I.card) := by
  let L := l.map (fun x => factorOfForm x.1 x.2)
  have he : (L.map CoefficientFactor.form).prod = (l.map Prod.snd).prod := by
    simp only [L,List.map_map,Function.comp_def]
    congr 1
    induction l with
    | nil => rfl
    | cons a l ih =>
      simp only [List.map_cons,List.cons.injEq]
      exact ⟨factorOfForm_form (h a (by simp)).2.1 (h a (by simp)).1,ih (fun x hx => h x (by simp [hx]))⟩
  rw [← he]
  have hb : ∀ x ∈ L, x.bound D := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    exact factorOfForm_bound _ _ _ (h y hy).2.2
  refine (coefficientFactors_bound L I D hD hb).trans ?_
  have hh : |(L.map CoefficientFactor.scalarPart).prod| ≤ D^l.length := by
    have hh' : ∀ r ∈ L.map CoefficientFactor.scalarPart, |r| ≤ D := by
      intro r hr
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hr
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
      exact factorOfForm_scalarBound _ _ _ hD (h y hy).2.2
    have hprod (q : List ℝ) (hq : ∀ r ∈ q, |r| ≤ D) : |q.prod| ≤ D^q.length := by
      induction q with
      | nil => simp
      | cons r q ih =>
        simp only [List.prod_cons,abs_mul,List.length_cons,pow_succ']
        exact mul_le_mul (hq r (by simp)) (ih fun x hx => hq x (by simp [hx])) (abs_nonneg _) (by linarith)
    simpa [L] using hprod _ hh'
  rw [pow_add]
  gcongr

end Novikov.PathCalculus
