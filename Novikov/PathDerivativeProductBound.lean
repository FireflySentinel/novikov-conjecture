module

public import Novikov.PathDerivativeFactors

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open Gr Function
open scoped ContDiff BigOperators

theorem listFormSum_bound {ι : Type*} (L : List ι) (f : ι→LocalForm) (v : ℤ→ℝ) (I : Finset ℤ) (B : ℝ)
    (hb : ∀ x∈L, |f x v I| ≤ B) : |(L.map f).sum v I| ≤ (L.length:ℝ)*B := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons,List.sum_cons,Pi.add_apply,Gr.add_apply,List.length_cons,Nat.cast_add,Nat.cast_one]
    calc
      _ ≤ |f a v I|+|(L.map f).sum v I| := abs_add_le _ _
      _ ≤ B+(L.length:ℝ)*B := add_le_add (hb a (by simp)) (ih (fun x hx=>hb x (by simp [hx])))
      _ = _ := by ring

theorem localProduct_eval (Q : List LocalForm) (v : ℤ→ℝ) :
    Q.prod v = (Q.map fun f=>f v).prod := by
  induction Q with
  | nil => rfl
  | cons a Q ih => simp [List.prod_cons,Pi.mul_apply,ih]

theorem gradedDerivativeProduct_bound (L : List (ℕ×LocalForm)) (r : List ℤ) (v : ℤ→ℝ) (I : Finset ℤ)
    (D N : ℝ) (hD : 1 ≤ D) (hN : 1 ≤ N)
    (hs : ∀ x∈L, Gr.GCD ∞ x.2) (hg : ∀ x∈L, x.1 ≤ 2 ∧ ∀ w, FormDegree x.1 (x.2 w))
    (hb : ∀ x∈L, ∀ l : List ℤ, l.length ≤ r.length → ∀ J,
      |localDerivs l x.2 v J| ≤ D*N^derivativeFactorPower (l,x.2)) :
    let k := (L.map Prod.fst).sum
    |localDerivs r (L.map Prod.snd).prod v I| ≤
      (L.length:ℝ)^r.length * N^(2*r.length) * (D^(L.length+k)*(1+(k:ℝ))^((3/4:ℝ)*k)) := by
  intro k
  let fs := L.map Prod.snd
  have hS : ∀ f∈fs, Gr.GCD ∞ f := by
    intro f hf
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hf
    exact hs x hx
  change |localDerivs r fs.prod v I| ≤ _
  rw [localDerivs_product r fs hS,← derivativeTags_evaluate]
  simp only [List.map_map,Function.comp_def]
  let B := N^(2*r.length)*(D^(L.length+k)*(1+(k:ℝ))^((3/4:ℝ)*k))
  have hbound (q : List DerivativeFactor) (hq : q∈derivativeTags r fs) :
      |((q.map fun x=>localDerivs x.1 x.2).prod) v I| ≤ B := by
    have hmatch := derivativeTags_originals r fs q hq
    have h := derivative_factors_product_bound L q hmatch v D N hD hN hg (by
      intro x hx J
      have hx' : x.2∈fs := by rw [← hmatch]; exact List.mem_map.mpr ⟨x,hx,rfl⟩
      obtain ⟨y,hy,he⟩ := List.mem_map.mp hx'
      rw [← he]
      exact hb y hy x.1 (derivativeTags_order_le r fs q hq x hx) J) I
    have hp := (derivativeFactorPowerSum_le q).trans_eq (by rw [derivativeTags_totalOrders r fs q hq])
    calc
      _ = |(q.map fun x=>localDerivs x.1 x.2 v).prod I| := by rw [localProduct_eval,List.map_map]; rfl
      _ ≤ _ := h
      _ ≤ B := by unfold B k; gcongr
  have H := listFormSum_bound (derivativeTags r fs) (fun q => (q.map fun x=>localDerivs x.1 x.2).prod) v I B hbound
  have hcount : (derivativeTags r fs).length = L.length^r.length := by
    have he := congrArg List.length (derivativeTags_evaluate r fs)
    simpa [iteratedFactorDerivatives_count,fs] using he
  rw [hcount,Nat.cast_pow] at H
  exact H.trans_eq (by unfold B; ring)

variable {G : Type*} [Group G]

theorem regular_traceProduct_absolute_derivative_bound (R : RegularPathConnection G) (T : ℝ) (hT : 0 ≤ T) (s : ℕ) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ τ (p : TraceChart G) (l : List (SingleLetter G)) (v : ℤ→ℝ),
      absoluteChronological p.n (intervalNumber l) v → AbsoluteTimeLimit p.n (intervalNumber l) v T →
      ∀ I (q : List ℤ), q.length ≤ s →
        |localDerivs q (absoluteTimeForm p.n (intervalNumber l) (bodyFactors (deferredBodies (compileTrace (R.connection τ) p l))).prod) v I| ≤
          (l.length:ℝ)^q.length*(1+((p.n+intervalNumber l:ℕ):ℝ))^(2*q.length)*
          (D^(l.length+traceFactorWeight l)*(1+(traceFactorWeight l:ℝ))^((3/4:ℝ)*traceFactorWeight l)) := by
  obtain ⟨D₀,hD₀,h₀⟩ := regular_trace_absolute_factors_bound R T hT
  obtain ⟨D₁,hD₁,h₁⟩ := regular_trace_absolute_derivative_bound R T hT s
  let D := max D₀ D₁
  refine ⟨D,hD₀.trans (le_max_left _ _),?_⟩
  intro τ p l v hv ht I q hq
  let C := R.connection τ
  let L := traceGradedFactors C p l
  let A := L.map (fun x=>(x.1,absoluteTimeForm p.n (intervalNumber l) x.2))
  let N := 1+((p.n+intervalNumber l:ℕ):ℝ)
  have hN : 1 ≤ N := by unfold N; linarith [Nat.cast_nonneg (α:=ℝ) (p.n+intervalNumber l)]
  have he : (A.map Prod.snd).prod = absoluteTimeForm p.n (intervalNumber l) (bodyFactors (deferredBodies (compileTrace C p l))).prod := by
    funext w
    rw [← traceGradedFactors_forms C p l,absoluteTimeForm_listProd]
    simp [A,L,List.map_map,Function.comp_def,localProduct_eval]
  rw [← he]
  have hSmooth (x : ℕ×LocalForm) (hx : x∈A) : Gr.GCD ∞ x.2 := by
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    exact regular_trace_absolute_smooth R τ p l y hy
  have hDegree (x : ℕ×LocalForm) (hx : x∈A) : x.1 ≤ 2 ∧ ∀ w, FormDegree x.1 (x.2 w) := by
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    have h := traceGradedFactors_degrees C p l y hy
    exact ⟨h.1,absoluteTimeForm_degree _ _ h.2⟩
  have hBound (x : ℕ×LocalForm) (hx : x∈A) (r : List ℤ) (hr : r.length ≤ q.length) (J : Finset ℤ) :
      |localDerivs r x.2 v J| ≤ D*N^derivativeFactorPower (r,x.2) := by
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    by_cases h : r=[]
    · subst r
      simp only [localDerivs,derivativeFactorPower,ite_true,pow_zero,mul_one]
      exact (h₀ τ p l v hv ht y hy J).trans (le_max_left _ _)
    · rw [localDerivs_coeff,derivativeFactorPower,ite_eq_right h]
      exact (h₁ τ p l v hv ht y hy J r (hr.trans hq)).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  have H := gradedDerivativeProduct_bound A q v I D N (hD₀.trans (le_max_left _ _)) hN hSmooth hDegree hBound
  have hsum : (A.map Prod.fst).sum=traceFactorWeight l := by
    simpa [A,L,List.map_map,Function.comp_def] using traceGradedFactors_weight C p l
  have hlen : A.length ≤ l.length := by simpa [A,L] using traceGradedFactors_length_le C p l
  dsimp only at H
  rw [hsum] at H
  exact H.trans (by unfold N; gcongr; exact hD₀.trans (le_max_left _ _))

end Novikov.PathCalculus
