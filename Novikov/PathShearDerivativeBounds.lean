module

public import Novikov.PathShearDerivatives
public import Novikov.PathAffineDerivatives

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open Gr Function
open scoped ContDiff BigOperators

def cumulativeAxisRow (n m : ℕ) (i : ℤ) : Finset ℤ :=
  if (n:ℤ) ≤ i ∧ i < (n:ℤ)+(m:ℤ) then
    (Finset.range ((i-(n:ℤ)).toNat+1)).image fun r : ℕ => (n:ℤ)+(r:ℤ)
  else {i}

def cumulativeLinearEntry (n m : ℕ) (i k : ℤ) : ℝ :=
  if k ∈ cumulativeAxisRow n m i then 1 else 0

theorem cumulativeAxisRow_subset (n m : ℕ) (i : ℤ) (hi : i ∈ chartAxes (n+m)) :
    cumulativeAxisRow n m i ⊆ chartAxes (n+m) := by
  unfold cumulativeAxisRow
  split_ifs with h
  · intro j hj
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hj
    have hr' := Finset.mem_range.mp hr
    apply Finset.mem_Ico.mpr
    constructor <;> omega
  · simpa using hi

theorem cumulativeLinearEntry_bound (n m : ℕ) (i k : ℤ) :
    |cumulativeLinearEntry n m i k| ≤ 1 := by
  unfold cumulativeLinearEntry
  split_ifs <;> norm_num

theorem cumulativeShears_linearCoordinates (n m : ℕ) (v : ℤ→ℝ) (i : ℤ)
    (hi : i ∈ chartAxes (n+m)) :
    shearCoordinates (cumulativeShears n m) v i =
      linearCoordinates (chartAxes (n+m)) (cumulativeLinearEntry n m) v i := by
  rw [cumulativeShears_coordinates]
  unfold linearCoordinates cumulativeLinearEntry
  simp only [ite_mul,one_mul,zero_mul]
  rw [← Finset.sum_filter]
  have hFilter : (chartAxes (n+m)).filter (fun k=>k∈cumulativeAxisRow n m i) =
      cumulativeAxisRow n m i := by
    ext k
    simp only [Finset.mem_filter]
    exact ⟨And.right,fun hk=>⟨cumulativeAxisRow_subset n m i hi hk,hk⟩⟩
  rw [hFilter]
  unfold cumulativeAxisRow
  split_ifs with h
  · rw [Finset.sum_image]
    intro a ha b hb hab
    change (n:ℤ)+(a:ℤ)=(n:ℤ)+(b:ℤ) at hab
    omega
  · simp

theorem shearFormHom_smooth (i j : ℤ) (c : ℝ) {f : LocalForm} (hf : Gr.GCD ∞ f) :
    Gr.GCD ∞ (fun v=>shearFormHom i j c (f v)) := by
  change Gr.GCD ∞ (f+fun v=>c • (Gr.dv j*Gr.ins i (f v)))
  exact hf.add (Gr.GCD.smul (Gr.CD.const c) ((Gr.GCD.const (Gr.dv j)).mul (gcd_ins i hf)))

theorem gpd_shearFormHom (i j k : ℤ) (c : ℝ) (f : LocalForm) (hf : Gr.GCD ∞ f) :
    Gr.gpd k (fun v=>shearFormHom i j c (f v)) =
      fun v=>shearFormHom i j c (Gr.gpd k f v) := by
  let h : LocalForm := fun v=>Gr.dv j*Gr.ins i (f v)
  have hh : Gr.GCD ∞ h := (Gr.GCD.const (Gr.dv j)).mul (gcd_ins i hf)
  funext v
  change Gr.gpd k (f+fun w=>c • h w) v=_
  rw [gpd_add k (hf.of_le (by simp)) ((Gr.GCD.smul (Gr.CD.const c) hh).of_le (by simp))]
  have he : Gr.gpd k (fun w=>c • h w) v=c • Gr.gpd k h v := by
    ext I
    simp only [Gr.gpd_apply,Gr.smul_apply,smul_eq_mul]
    unfold Gr.pd
    rw [deriv_const_mul_field]
  rw [he]
  have hD : Gr.gpd k (fun _=>(Gr.dv j : Gr ℝ)) v=0 := by
    ext I
    simp [Gr.gpd_apply,Gr.pd_const]
  have hD' : Gr.gpd k h v=Gr.dv j*Gr.ins i (Gr.gpd k f v) := by
    unfold h
    rw [Gr.gpd_mul (Gr.GCD.const _) ((gcd_ins i hf).of_le (by simp)),hD,zero_mul,zero_add,gpd_ins_eq]
  rw [hD']
  rfl

theorem shearSequenceHom_smooth (l : List (ℤ×ℤ×ℝ)) {f : LocalForm} (hf : Gr.GCD ∞ f) :
    Gr.GCD ∞ (fun v=>shearSequenceHom l (f v)) := by
  induction l with
  | nil => exact hf
  | cons a l ih => exact shearFormHom_smooth a.1 a.2.1 a.2.2 ih

theorem gpd_shearSequenceHom (l : List (ℤ×ℤ×ℝ)) (k : ℤ) (f : LocalForm) (hf : Gr.GCD ∞ f) :
    Gr.gpd k (fun v=>shearSequenceHom l (f v)) = fun v=>shearSequenceHom l (Gr.gpd k f v) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change Gr.gpd k (fun v=>shearFormHom a.1 a.2.1 a.2.2 (shearSequenceHom l (f v))) =
      fun v=>shearFormHom a.1 a.2.1 a.2.2 (shearSequenceHom l (Gr.gpd k f v))
    rw [gpd_shearFormHom _ _ _ _ _ (shearSequenceHom_smooth l hf),ih]

theorem localDerivs_shearSequenceHom (r : List ℤ) (l : List (ℤ×ℤ×ℝ)) (f : LocalForm) (hf : Gr.GCD ∞ f) :
    localDerivs r (fun v=>shearSequenceHom l (f v)) =
      fun v=>shearSequenceHom l (localDerivs r f v) := by
  induction r with
  | nil => rfl
  | cons k r ih =>
    rw [localDerivs,ih,gpd_shearSequenceHom _ _ _ (localDerivs_smooth r f hf)]
    rfl

theorem shearSequenceHom_coefficient_bound (l : List (ℤ×ℤ×ℝ)) (f : Gr ℝ) (k : ℕ) (D : ℝ)
    (hD : 0≤D) (h : monomialSupBound f k D) :
    monomialSupBound (shearSequenceHom l f) k ((l.map fun a=>1+|a.2.2|).prod*D) := by
  have hb := shearSequence_coefficient_bound l (fun _=>f) 0 k D hD h
  rwa [shearSequence_eval] at hb

theorem cumulativeShears_derivs_coefficient_bound (n m : ℕ) (r : List ℤ) (f : LocalForm)
    (hf : Gr.GCD ∞ f) (hdep : DependsOnAxes (chartAxes (n+m)) f)
    (v : ℤ→ℝ) (k : ℕ) (D : ℝ) (hD : 0≤D)
    (h : ∀ q : List ℤ, q.length=r.length →
      monomialSupBound (localDerivs q f (shearCoordinates (cumulativeShears n m) v)) k D) :
    monomialSupBound (localDerivs r (shearSequence (cumulativeShears n m) f) v) k
      ((2:ℝ)^(m-1)*((n+m:ℕ):ℝ)^r.length*D) := by
  let S := chartAxes (n+m)
  let l := cumulativeShears (n:ℤ) m
  let a := cumulativeLinearEntry n m
  let g : LocalForm := f ∘ linearCoordinates S a
  have hg : Gr.GCD ∞ g := fun I=>linearCoordinates_smooth S S a _ (hf I)
    (fun x y hxy=>congrArg (fun F : Gr ℝ=>F I) (hdep x y hxy))
  have he : shearSequence l f=fun w=>shearSequenceHom l (g w) := by
    funext w
    rw [shearSequence_eval]
    congr 1
    apply hdep
    intro i hi
    exact cumulativeShears_linearCoordinates n m w i hi
  change monomialSupBound (localDerivs r (shearSequence l f) v) k _
  rw [he,localDerivs_shearSequenceHom r l g hg]
  have hb : monomialSupBound (localDerivs r g v) k ((S.card:ℝ)^r.length*D) := by
    intro I hI
    rw [localDerivs_coeff]
    change |formCoordinateDerivs r ((fun w=>f w I) ∘ linearCoordinates S a) v|≤_
    apply linearCoordinates_derivs_bound S S a (fun i _ j _=>cumulativeLinearEntry_bound n m i j) _
      (hf I) (fun x y hxy=>congrArg (fun F : Gr ℝ=>F I) (hdep x y hxy)) v r D hD
    intro q hq
    have hd : DependsOnAxes S (formCoordinateDerivs q (fun w=>f w I)) :=
      formCoordinateDerivs_dependsOn S q _ (fun x y hxy=>congrArg (fun F : Gr ℝ=>F I) (hdep x y hxy))
    rw [hd _ (shearCoordinates l v) (fun i hi=>(cumulativeShears_linearCoordinates n m v i hi).symm),← localDerivs_coeff]
    exact h q hq I hI
  have hbound := shearSequenceHom_coefficient_bound l (localDerivs r g v) k _ (mul_nonneg (pow_nonneg (by positivity) _) hD) hb
  change monomialSupBound _ k (((cumulativeShears n m).map fun a=>1+|a.2.2|).prod*((S.card:ℝ)^r.length*D)) at hbound
  rw [cumulativeShears_factor,show S.card=n+m from chartAxes_card _,← mul_assoc] at hbound
  exact hbound

end Novikov.PathCalculus

namespace Novikov.PathCalculus

open Gr Function
open scoped ContDiff BigOperators

theorem linearCoordinates_derivs_column_bound (S T : Finset ℤ) (a : ℤ→ℤ→ℝ)
    (C : ℝ) (hC : 0 ≤ C) (ha : ∀ j∈T,∑ i ∈ S,|a i j| ≤ C)
    (f : (ℤ→ℝ)→ℝ) (hf : Gr.CD ∞ f) (hdep : DependsOnAxes S f)
    (v : ℤ→ℝ) (l : List ℤ) (B : ℝ) (hB : 0 ≤ B)
    (h : ∀ r : List ℤ, r.length=l.length → |formCoordinateDerivs r f (linearCoordinates T a v)| ≤ B) :
    |formCoordinateDerivs l (f ∘ linearCoordinates T a) v| ≤ C^l.length*B := by
  induction l using List.reverseRecOn generalizing f with
  | nil => simpa [formCoordinateDerivs] using h [] rfl
  | append_singleton l k ih =>
    rw [coordinateDerivatives_append]
    have he : formCoordinateDerivs [k] (f ∘ linearCoordinates T a) =
        fun w=>∑ i ∈ S,(if k ∈ T then a i k else 0) * (Gr.pd i f ∘ linearCoordinates T a) w :=
      funext fun w=>pd_linearCoordinates S T a f (hf.of_le (by simp)) hdep w k
    rw [he,coordinateDerivatives_sum]
    · simp_rw [coordinateDerivatives_const_mul]
      calc
        _ ≤ ∑ i ∈ S, |(if k ∈ T then a i k else 0) * formCoordinateDerivs l (Gr.pd i f ∘ linearCoordinates T a) v| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i ∈ S, |(if k ∈ T then a i k else 0)| * (C^l.length*B) := by
          apply Finset.sum_le_sum
          intro i hi
          rw [abs_mul]
          apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
          apply ih (Gr.pd i f) (hf.pd (by simp) i) (hdep.pd i)
          intro r hr
          have h' := h (r++[i]) (by simp [hr])
          simpa [coordinateDerivatives_append,formCoordinateDerivs] using h'
        _ = (∑ i ∈ S,|(if k ∈ T then a i k else 0)|)*(C^l.length*B) := by rw [Finset.sum_mul]
        _ ≤ C*(C^l.length*B) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          by_cases hk : k ∈ T
          · simpa [hk] using ha k hk
          · simp [hk,hC]
        _ = _ := by simp [List.length_append,pow_succ]; ring
    · intro i hi
      exact (Gr.CD.const _).mul (linearCoordinates_smooth S T a _ (hf.pd (by simp) i) (hdep.pd i))

end Novikov.PathCalculus

namespace Novikov.PathCalculus

open Gr Function
open scoped ContDiff BigOperators

theorem cumulativeLinearEntry_column_bound (n m : ℕ) (k : ℤ)
    (hk : k ∈ chartAxes (n+m)) :
    ∑ i ∈ chartAxes (n+m),|cumulativeLinearEntry n m i k| ≤ 1+(m:ℝ) := by
  by_cases hkn : k < (n:ℤ)
  · have hzero (i : ℤ) (_hi : i ∈ chartAxes (n+m)) : cumulativeLinearEntry n m i k = if i=k then 1 else 0 := by
      unfold cumulativeLinearEntry cumulativeAxisRow
      by_cases hh : (n:ℤ) ≤ i ∧ i < (n:ℤ)+(m:ℤ)
      · rw [ite_eq_left hh]
        have hnot : k ∉ (Finset.range ((i-(n:ℤ)).toNat+1)).image (fun r : ℕ=>(n:ℤ)+(r:ℤ)) := by
          intro he; obtain ⟨r,hr,he⟩ := Finset.mem_image.mp he; omega
        rw [ite_eq_right hnot,ite_eq_right (show i≠k by omega)]
      · rw [ite_eq_right hh]
        simp [eq_comm]
    have he : (∑ i ∈ chartAxes (n+m),|cumulativeLinearEntry n m i k|) = ∑ i ∈ chartAxes (n+m),if i=k then (1:ℝ) else 0 := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [hzero i hi]
      split_ifs <;> simp
    rw [he]
    simp [hk]
  · calc
      _ ≤ ∑ i ∈ chartAxes (n+m), if i ∈ Finset.Ico (n:ℤ) ((n+m:ℕ):ℤ) then (1:ℝ) else 0 := by
        apply Finset.sum_le_sum
        intro i hi
        by_cases h : (n:ℤ) ≤ i ∧ i < ((n+m:ℕ):ℤ)
        · rw [ite_eq_left (Finset.mem_Ico.mpr h)]
          exact cumulativeLinearEntry_bound n m i k
        · have hni : i < (n:ℤ) := by have hh := Finset.mem_Ico.mp hi; omega
          have hki : k≠i := by omega
          simp [cumulativeLinearEntry,cumulativeAxisRow,Finset.mem_Ico,show ¬((n:ℤ) ≤ i) by omega,hki]
      _ = m := by
        rw [← Finset.sum_filter]
        have he : (chartAxes (n+m)).filter (fun i=>i ∈ Finset.Ico (n:ℤ) ((n+m:ℕ):ℤ)) =
            Finset.Ico (n:ℤ) ((n+m:ℕ):ℤ) := by
          ext i; simp [chartAxes,Finset.mem_Ico]; omega
        rw [he]
        simp [Int.card_Ico]
      _ ≤ _ := by linarith

end Novikov.PathCalculus

namespace Novikov.PathCalculus

open Gr Function
open scoped ContDiff BigOperators

theorem cumulativeShears_derivs_sparse_bound (n m : ℕ) (r : List ℤ) (f : LocalForm)
    (hf : Gr.GCD ∞ f) (hdep : DependsOnAxes (chartAxes (n+m)) f)
    (v : ℤ→ℝ) (k : ℕ) (D : ℝ) (hD : 0 ≤ D)
    (h : ∀ q : List ℤ, q.length=r.length →
      monomialSupBound (localDerivs q f (shearCoordinates (cumulativeShears n m) v)) k D) :
    monomialSupBound (localDerivs r (shearSequence (cumulativeShears n m) f) v) k
      ((2:ℝ)^(m-1)*(1+(m:ℝ))^r.length*D) := by
  let S := chartAxes (n+m)
  let l := cumulativeShears (n:ℤ) m
  let a := cumulativeLinearEntry n m
  let g : LocalForm := f ∘ linearCoordinates S a
  have hg : Gr.GCD ∞ g := fun I=>linearCoordinates_smooth S S a _ (hf I)
    (fun x y hxy=>congrArg (fun F : Gr ℝ=>F I) (hdep x y hxy))
  have he : shearSequence l f=fun w=>shearSequenceHom l (g w) := by
    funext w
    rw [shearSequence_eval]
    congr 1
    apply hdep
    intro i hi
    exact cumulativeShears_linearCoordinates n m w i hi
  change monomialSupBound (localDerivs r (shearSequence l f) v) k _
  rw [he,localDerivs_shearSequenceHom r l g hg]
  have hb : monomialSupBound (localDerivs r g v) k ((1+(m:ℝ))^r.length*D) := by
    intro I hI
    rw [localDerivs_coeff]
    change |formCoordinateDerivs r ((fun w=>f w I) ∘ linearCoordinates S a) v|≤_
    apply linearCoordinates_derivs_column_bound S S a (1+(m:ℝ)) (by positivity) (fun j hj=>cumulativeLinearEntry_column_bound n m j hj) _
      (hf I) (fun x y hxy=>congrArg (fun F : Gr ℝ=>F I) (hdep x y hxy)) v r D hD
    intro q hq
    have hd : DependsOnAxes S (formCoordinateDerivs q (fun w=>f w I)) :=
      formCoordinateDerivs_dependsOn S q _ (fun x y hxy=>congrArg (fun F : Gr ℝ=>F I) (hdep x y hxy))
    rw [hd _ (shearCoordinates l v) (fun i hi=>(cumulativeShears_linearCoordinates n m v i hi).symm),← localDerivs_coeff]
    exact h q hq I hI
  have hbound := shearSequenceHom_coefficient_bound l (localDerivs r g v) k _ (mul_nonneg (pow_nonneg (by positivity) _) hD) hb
  change monomialSupBound _ k (((cumulativeShears n m).map fun a=>1+|a.2.2|).prod*((1+(m:ℝ))^r.length*D)) at hbound
  rw [cumulativeShears_factor,← mul_assoc] at hbound
  exact hbound

end Novikov.PathCalculus
