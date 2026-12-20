module

public import Novikov.PathTests
public import Novikov.PathDegree

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open Gr Function
open scoped BigOperators ContDiff

def differentiateFactors (i : ℤ) : List LocalForm → List (List LocalForm)
  | [] => []
  | a::l => (Gr.gpd i a :: l) :: ((differentiateFactors i l).map fun q => a::q)

theorem differentiateFactors_count (i : ℤ) (l : List LocalForm) :
    (differentiateFactors i l).length = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [differentiateFactors,ih]

theorem differentiateFactors_length (i : ℤ) (l q : List LocalForm) (hq : q∈differentiateFactors i l) :
    q.length=l.length := by
  induction l generalizing q with
  | nil => simp [differentiateFactors] at hq
  | cons a l ih =>
    simp only [differentiateFactors,List.mem_cons,List.mem_map] at hq
    rcases hq with rfl|⟨r,hr,rfl⟩
    · rfl
    · simp [ih r hr]

theorem differentiateFactors_smooth (i : ℤ) (l q : List LocalForm)
    (hl : ∀ f∈l, Gr.GCD ∞ f) (hq : q∈differentiateFactors i l) : ∀ f∈q, Gr.GCD ∞ f := by
  induction l generalizing q with
  | nil => simp [differentiateFactors] at hq
  | cons a l ih =>
    simp only [differentiateFactors,List.mem_cons,List.mem_map] at hq
    rcases hq with rfl|⟨r,hr,rfl⟩
    · intro f hf
      rcases List.mem_cons.mp hf with rfl|hf
      · exact gcd_gpd i (hl a (by simp))
      · exact hl f (by simp [hf])
    · intro f hf
      rcases List.mem_cons.mp hf with rfl|hf
      · exact hl f (by simp)
      · exact ih r (fun x hx => hl x (by simp [hx])) hr f hf

theorem listProd_smooth (l : List LocalForm) (h : ∀ f∈l, Gr.GCD ∞ f) : Gr.GCD ∞ l.prod := by
  induction l with
  | nil => exact Gr.GCD.const _
  | cons a l ih => exact (h a (by simp)).mul (ih (fun x hx => h x (by simp [hx])))

theorem listSum_smooth (l : List LocalForm) (h : ∀ f∈l, Gr.GCD ∞ f) : Gr.GCD ∞ l.sum := by
  induction l with
  | nil => exact Gr.GCD.const _
  | cons a l ih => exact (h a (by simp)).add (ih (fun x hx => h x (by simp [hx])))

theorem gpd_listSum (i : ℤ) (l : List LocalForm) (h : ∀ f∈l, Gr.GCD ∞ f) :
    Gr.gpd i l.sum = (l.map (Gr.gpd i)).sum := by
  induction l with
  | nil =>
    funext v; ext I
    simp [Gr.gpd_apply,Gr.pd_const]
  | cons a l ih =>
    simp only [List.sum_cons,List.map_cons]
    have he : Gr.gpd i (a+l.sum) = Gr.gpd i a + Gr.gpd i l.sum :=
      funext fun v => gpd_add i ((h a (by simp)).of_le (by simp)) ((listSum_smooth l (fun x hx => h x (by simp [hx]))).of_le (by simp)) v
    rw [he,ih (fun x hx => h x (by simp [hx]))]

theorem gpd_listProd (i : ℤ) (l : List LocalForm) (h : ∀ f∈l, Gr.GCD ∞ f) :
    Gr.gpd i l.prod = ((differentiateFactors i l).map List.prod).sum := by
  induction l with
  | nil =>
    funext v; ext I
    simp [differentiateFactors,Gr.gpd_apply,Gr.pd_const]
  | cons a l ih =>
    have hl : ∀ f∈l, Gr.GCD ∞ f := fun x hx => h x (by simp [hx])
    have hp : Gr.gpd i (a*l.prod) = Gr.gpd i a*l.prod + a*Gr.gpd i l.prod := by
      funext v
      exact Gr.gpd_mul ((h a (by simp)).of_le (by simp)) ((listProd_smooth l hl).of_le (by simp)) i v
    rw [List.prod_cons,hp,ih hl]
    simp only [differentiateFactors,List.map_cons,List.map_map,Function.comp_def,List.sum_cons,List.prod_cons]
    congr 1
    induction differentiateFactors i l with
    | nil => simp
    | cons q r ih =>
      simp only [List.map_cons,List.sum_cons,mul_add]
      rw [ih]

def iteratedFactorDerivatives : List ℤ → List LocalForm → List (List LocalForm)
  | [],l => [l]
  | i::r,l => (iteratedFactorDerivatives r l).flatMap (differentiateFactors i)

theorem iteratedFactorDerivatives_length (r : List ℤ) (l q : List LocalForm) (hq : q∈iteratedFactorDerivatives r l) :
    q.length=l.length := by
  induction r generalizing q with
  | nil => simpa [iteratedFactorDerivatives] using congrArg List.length (List.mem_singleton.mp hq)
  | cons i r ih =>
    obtain ⟨s,hs,hq'⟩ := List.mem_flatMap.mp hq
    exact (differentiateFactors_length i s q hq').trans (ih s hs)

theorem iteratedFactorDerivatives_count (r : List ℤ) (l : List LocalForm) :
    (iteratedFactorDerivatives r l).length = l.length^r.length := by
  induction r with
  | nil => simp [iteratedFactorDerivatives]
  | cons i r ih =>
    unfold iteratedFactorDerivatives
    rw [List.length_flatMap]
    have he (q : List (List LocalForm)) (hh : ∀ x∈q, (differentiateFactors i x).length=l.length) :
        (q.map fun x => (differentiateFactors i x).length) = List.replicate q.length l.length := by
      induction q with
      | nil => rfl
      | cons a q ih =>
        simp only [List.map_cons,List.length_cons,List.replicate_succ,List.cons.injEq]
        exact ⟨hh a (by simp),ih (fun x hx => hh x (by simp [hx]))⟩
    rw [he _ (fun q hq => (differentiateFactors_count i q).trans (iteratedFactorDerivatives_length r l q hq)),
      List.sum_replicate,ih,List.length_cons,pow_succ,nsmul_eq_mul]
    rfl

theorem iteratedFactorDerivatives_smooth (r : List ℤ) (l q : List LocalForm)
    (hl : ∀ f∈l, Gr.GCD ∞ f) (hq : q∈iteratedFactorDerivatives r l) :
    ∀ f∈q, Gr.GCD ∞ f := by
  induction r generalizing q with
  | nil =>
    have he := List.mem_singleton.mp hq
    subst q
    exact hl
  | cons i r ih =>
    obtain ⟨s,hs,hq'⟩ := List.mem_flatMap.mp hq
    exact differentiateFactors_smooth i s q (ih s hs) hq'

def localDerivs : List ℤ → LocalForm → LocalForm
  | [],f => f
  | i::r,f => Gr.gpd i (localDerivs r f)

theorem localDerivs_coeff (r : List ℤ) (f : LocalForm) (v : ℤ → ℝ) (I : Finset ℤ) :
    localDerivs r f v I = formCoordinateDerivs r (fun w => f w I) v := by
  induction r generalizing v with
  | nil => rfl
  | cons i r ih =>
    simp only [localDerivs,Gr.gpd_apply,formCoordinateDerivs]
    exact congrArg (fun g => Gr.pd i g v) (funext ih)

theorem localDerivs_product (r : List ℤ) (l : List LocalForm) (hl : ∀ f∈l, Gr.GCD ∞ f) :
    localDerivs r l.prod = ((iteratedFactorDerivatives r l).map List.prod).sum := by
  induction r with
  | nil => simp [localDerivs,iteratedFactorDerivatives]
  | cons i r ih =>
    rw [localDerivs,ih,gpd_listSum]
    · have hsum (q : List (List LocalForm)) :
          ((q.flatMap (differentiateFactors i)).map List.prod).sum =
            (q.map fun s => ((differentiateFactors i s).map List.prod).sum).sum := by
        induction q with
        | nil => rfl
        | cons a q ih => simp [List.flatMap_cons,List.map_append,List.sum_append,ih]
      rw [iteratedFactorDerivatives,hsum,List.map_map]
      congr 1
      have hh (q : List (List LocalForm)) (hq : ∀ s∈q, ∀ f∈s, Gr.GCD ∞ f) :
          q.map (Gr.gpd i ∘ List.prod) =
            q.map (fun s => ((differentiateFactors i s).map List.prod).sum) := by
        induction q with
        | nil => rfl
        | cons a q ih =>
          simp only [List.map_cons,List.cons.injEq,Function.comp_apply]
          exact ⟨gpd_listProd i a (hq a (by simp)),ih (fun x hx => hq x (by simp [hx]))⟩
      exact hh _ (fun s hs => iteratedFactorDerivatives_smooth r l s hl hs)
    · intro f hf
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hf
      exact listProd_smooth q (iteratedFactorDerivatives_smooth r l q hl hq)

abbrev DerivativeFactor := List ℤ × LocalForm

def DerivativeFactor.evaluate (x : DerivativeFactor) : LocalForm := localDerivs x.1 x.2

def differentiateTags (i : ℤ) : List DerivativeFactor → List (List DerivativeFactor)
  | [] => []
  | a::l => ((i::a.1,a.2)::l) :: (differentiateTags i l).map (fun q => a::q)

theorem differentiateTags_evaluate (i : ℤ) (l : List DerivativeFactor) :
    (differentiateTags i l).map (List.map DerivativeFactor.evaluate) =
      differentiateFactors i (l.map DerivativeFactor.evaluate) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [differentiateTags,List.map_cons,differentiateFactors,DerivativeFactor.evaluate,localDerivs]
    congr 1
    rw [List.map_map,← ih,List.map_map]
    rfl

theorem differentiateTags_originals (i : ℤ) (l q : List DerivativeFactor) (hq : q∈differentiateTags i l) :
    q.map Prod.snd = l.map Prod.snd := by
  induction l generalizing q with
  | nil => simp [differentiateTags] at hq
  | cons a l ih =>
    simp only [differentiateTags,List.mem_cons,List.mem_map] at hq
    rcases hq with rfl|⟨r,hr,rfl⟩
    · rfl
    · simp only [List.map_cons,List.cons.injEq,true_and]
      exact ih r hr

def totalDerivativeOrders (l : List DerivativeFactor) : ℕ := (l.map fun x => x.1.length).sum

theorem differentiateTags_orders (i : ℤ) (l q : List DerivativeFactor) (hq : q∈differentiateTags i l) :
    totalDerivativeOrders q = totalDerivativeOrders l + 1 := by
  induction l generalizing q with
  | nil => simp [differentiateTags] at hq
  | cons a l ih =>
    simp only [differentiateTags,List.mem_cons,List.mem_map] at hq
    rcases hq with rfl|⟨r,hr,rfl⟩
    · simp [totalDerivativeOrders,List.length_cons]; omega
    · simp only [totalDerivativeOrders,List.map_cons,List.sum_cons]
      have h := ih r hr
      unfold totalDerivativeOrders at h
      omega

def derivativeTags : List ℤ → List LocalForm → List (List DerivativeFactor)
  | [],l => [l.map fun f => ([],f)]
  | i::r,l => (derivativeTags r l).flatMap (differentiateTags i)

theorem derivativeTags_evaluate (r : List ℤ) (l : List LocalForm) :
    (derivativeTags r l).map (List.map DerivativeFactor.evaluate) = iteratedFactorDerivatives r l := by
  induction r with
  | nil => simp [derivativeTags,iteratedFactorDerivatives,List.map_map,Function.comp_def,DerivativeFactor.evaluate,localDerivs]
  | cons i r ih =>
    rw [derivativeTags,iteratedFactorDerivatives,← ih,List.map_flatMap,List.flatMap_map]
    congr 1
    funext q
    exact differentiateTags_evaluate i q

theorem derivativeTags_originals (r : List ℤ) (l : List LocalForm) (q : List DerivativeFactor) (hq : q∈derivativeTags r l) :
    q.map Prod.snd = l := by
  induction r generalizing q with
  | nil =>
    simp only [derivativeTags,List.mem_singleton] at hq
    subst q
    simp [List.map_map,Function.comp_def]
  | cons i r ih =>
    obtain ⟨s,hs,hq'⟩ := List.mem_flatMap.mp hq
    exact (differentiateTags_originals i s q hq').trans (ih s hs)

theorem derivativeTags_totalOrders (r : List ℤ) (l : List LocalForm) (q : List DerivativeFactor) (hq : q∈derivativeTags r l) :
    totalDerivativeOrders q = r.length := by
  induction r generalizing q with
  | nil =>
    simp only [derivativeTags,List.mem_singleton] at hq
    subst q
    simp [totalDerivativeOrders,List.map_map,Function.comp_def]
  | cons i r ih =>
    obtain ⟨s,hs,hq'⟩ := List.mem_flatMap.mp hq
    rw [differentiateTags_orders i s q hq',ih s hs,List.length_cons]

theorem derivativeTags_nontrivial_count (r : List ℤ) (l : List LocalForm) (q : List DerivativeFactor) (hq : q∈derivativeTags r l) :
    (q.filter (fun x => !x.1.isEmpty)).length ≤ r.length := by
  rw [← derivativeTags_totalOrders r l q hq]
  have hh (q : List DerivativeFactor) : (q.filter (fun x => !x.1.isEmpty)).length ≤ totalDerivativeOrders q := by
    induction q with
    | nil => simp [totalDerivativeOrders]
    | cons a q ih =>
      rcases a with ⟨r,f⟩
      cases r with
      | nil => simpa [totalDerivativeOrders] using ih
      | cons i r => simp [totalDerivativeOrders]; unfold totalDerivativeOrders at ih; omega
  exact hh q

end Novikov.PathCalculus
