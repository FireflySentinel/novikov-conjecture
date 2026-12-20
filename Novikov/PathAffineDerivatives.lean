module

public import Novikov.PathBodyBound
public import Novikov.PathIntegralDerivatives

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open Gr Function
open scoped ContDiff BigOperators

def linearCoordinates (T : Finset ℤ) (a : ℤ→ℤ→ℝ) (v : ℤ→ℝ) (i : ℤ) : ℝ :=
  ∑ k∈T,a i k * v k

theorem linearCoordinates_update (T : Finset ℤ) (a : ℤ→ℤ→ℝ) (v : ℤ→ℝ) (i k : ℤ) (x : ℝ) :
    linearCoordinates T a (update v k x) i = linearCoordinates T a v i + (if k∈T then a i k else 0)*(x-v k) := by
  unfold linearCoordinates
  by_cases hk : k∈T
  · rw [← Finset.sum_erase_add _ _ hk,← Finset.sum_erase_add _ _ hk,update_self,ite_eq_left hk]
    have h : (∑ j∈T.erase k,a i j*update v k x j) = ∑ j∈T.erase k,a i j*v j := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [update_of_ne (Finset.mem_erase.mp hj).1]
    rw [h]; ring
  · have h : (∑ j∈T,a i j*update v k x j) = ∑ j∈T,a i j*v j := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [update_of_ne (show j≠k from fun e => hk (e ▸ hj))]
    simp [h,hk]

theorem linearCoordinates_smooth (S T : Finset ℤ) (a : ℤ→ℤ→ℝ) (f : (ℤ→ℝ)→ℝ)
    (hf : Gr.CD ∞ f) (hdep : DependsOnAxes S f) : Gr.CD ∞ (f ∘ linearCoordinates T a) := by
  intro U v
  let q : (U→ℝ)→ℤ→ℝ := fun x=>linearCoordinates T a (updateFinset v U x)
  have he (x : U→ℝ) : f (q x) = f (updateFinset 0 S (fun i=>q x i)) := by
    apply hdep; intro i hi; simp [updateFinset,hi]
  simp only [Function.comp_apply]
  change ContDiff ℝ ∞ (fun x : U→ℝ => f (q x))
  simp_rw [he]
  apply hf.contDiff_comp S 0
  · intro x i hi; simp [updateFinset,hi]
  · intro i hi
    simp only [updateFinset,hi,dite_true]
    unfold q linearCoordinates
    exact ContDiff.sum fun k _ => contDiff_const.mul (Gr.contDiff_updateFinset_apply U v k)

theorem pd_linearCoordinates (S T : Finset ℤ) (a : ℤ→ℤ→ℝ) (f : (ℤ→ℝ)→ℝ)
    (hf : Gr.CD 1 f) (hdep : DependsOnAxes S f) (v : ℤ→ℝ) (k : ℤ) :
    Gr.pd k (f ∘ linearCoordinates T a) v =
      ∑ i∈S,(if k∈T then a i k else 0) * Gr.pd i f (linearCoordinates T a v) := by
  let b := linearCoordinates T a v
  let c : S→ℝ := fun i => if k∈T then a i k else 0
  let x : ℝ→S→ℝ := fun t i=>b i+c i*(t-v k)
  have hx : HasDerivAt x c (v k) := by
    refine hasDerivAt_pi.mpr fun i => ?_
    simpa [x] using (((hasDerivAt_id' (v k)).sub_const (v k)).const_mul (c i)).const_add (b i)
  have hbase : updateFinset b S (x (v k))=b := by simpa [x] using Gr.updateFinset_self S b
  have hd := ((hf S b).differentiable one_ne_zero (x (v k))).hasFDerivAt.comp_hasDerivAt (v k) hx
  have hc : c = ∑ i : S, c i • Pi.single i 1 := by
    funext i; simp [Finset.sum_apply,Pi.single_apply]
  rw [hc,map_sum] at hd
  simp only [map_smul] at hd
  have he : (fun z : S→ℝ => f (updateFinset b S z)) ∘ x = fun t=>f (linearCoordinates T a (update v k t)) := by
    funext t
    apply hdep
    intro i hi
    simp [updateFinset,hi,x,c,b,linearCoordinates_update]
  rw [he] at hd
  have hsum (i : S) : fderiv ℝ (fun z : S→ℝ => f (updateFinset b S z)) (x (v k)) (Pi.single i 1) = Gr.pd i f b := by
    have h := hf.pd_eq_fderiv le_rfl i.2 b (x (v k))
    rw [hbase] at h
    exact h.symm
  simp_rw [hsum,smul_eq_mul] at hd
  rw [← Finset.sum_coe_sort S (fun i => (if k∈T then a i k else 0) * Gr.pd i f b)]
  exact hd.deriv

theorem coordinateDerivatives_append (l r : List ℤ) (f : (ℤ→ℝ)→ℝ) :
    formCoordinateDerivs (l++r) f = formCoordinateDerivs l (formCoordinateDerivs r f) := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [List.cons_append,formCoordinateDerivs,ih]

theorem coordinateDerivatives_const_mul (l : List ℤ) (c : ℝ) (f : (ℤ→ℝ)→ℝ) :
    formCoordinateDerivs l (fun v=>c*f v) = fun v=>c*formCoordinateDerivs l f v := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [formCoordinateDerivs,ih]
    funext v; unfold Gr.pd; rw [deriv_const_mul_field]

theorem coordinateDerivatives_sum {ι : Type*} (s : Finset ι) (l : List ℤ) (f : ι→(ℤ→ℝ)→ℝ)
    (hf : ∀ i∈s, Gr.CD ∞ (f i)) :
    formCoordinateDerivs l (fun v=>∑ i∈s,f i v) = fun v=>∑ i∈s,formCoordinateDerivs l (f i) v := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [formCoordinateDerivs,ih]
    funext v
    exact Gr.pd_sum (fun k hk => (form_coordinate_derivs_smooth l _ (hf k hk)).of_le (by simp)) i v

theorem linearCoordinates_derivs_bound (S T : Finset ℤ) (a : ℤ→ℤ→ℝ)
    (ha : ∀ i∈S, ∀ j∈T, |a i j|≤1) (f : (ℤ→ℝ)→ℝ) (hf : Gr.CD ∞ f)
    (hdep : DependsOnAxes S f) (v : ℤ→ℝ) (l : List ℤ) (B : ℝ) (_hB : 0≤B)
    (h : ∀ r : List ℤ, r.length=l.length → |formCoordinateDerivs r f (linearCoordinates T a v)|≤B) :
    |formCoordinateDerivs l (f ∘ linearCoordinates T a) v|≤(S.card:ℝ)^l.length*B := by
  induction l using List.reverseRecOn generalizing f with
  | nil => simpa [formCoordinateDerivs] using h [] rfl
  | append_singleton l k ih =>
    rw [coordinateDerivatives_append]
    have he : formCoordinateDerivs [k] (f ∘ linearCoordinates T a) =
        fun w=>∑ i∈S,(if k∈T then a i k else 0) * (Gr.pd i f ∘ linearCoordinates T a) w :=
      funext fun w=>pd_linearCoordinates S T a f (hf.of_le (by simp)) hdep w k
    rw [he,coordinateDerivatives_sum]
    · simp_rw [coordinateDerivatives_const_mul]
      calc
        _ ≤ ∑ i∈S, |(if k∈T then a i k else 0) * formCoordinateDerivs l (Gr.pd i f ∘ linearCoordinates T a) v| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i∈S, (S.card:ℝ)^l.length*B := by
          apply Finset.sum_le_sum
          intro i hi
          rw [abs_mul]
          have hh : |(if k∈T then a i k else 0)|≤1 := by
            split_ifs with hk
            · exact ha i hi k hk
            · simp
          have hb := ih (Gr.pd i f) (hf.pd (by simp) i) (hdep.pd i) (by
            intro r hr
            have h' := h (r++[i]) (by simp [hr])
            simpa [coordinateDerivatives_append,formCoordinateDerivs] using h')
          exact (mul_le_mul hh hb (abs_nonneg _) (by norm_num)).trans_eq (one_mul _)
        _ = _ := by simp [List.length_append,pow_succ,nsmul_eq_mul]; ring
    · intro i hi
      exact (Gr.CD.const _).mul (linearCoordinates_smooth S T a _ (hf.pd (by simp) i) (hdep.pd i))

end Novikov.PathCalculus
