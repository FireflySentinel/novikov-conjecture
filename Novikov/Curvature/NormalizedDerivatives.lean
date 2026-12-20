module

public import Novikov.WeightedCoefficient
public import Novikov.Curvature.DerivativeFactors
public import Novikov.PathTerminalDerivatives

@[expose] public section

open MeasureTheory Set Filter Finset Novikov.PathCalculus
open scoped BigOperators ContDiff

namespace Novikov

noncomputable section

namespace PathCalculus

open Function

theorem physicalCuts_update_initial (n : ℕ) (w : ℤ→ℝ) (i : ℤ) (hi : i∈chartAxes n) (t : ℝ) (j : ℤ) :
    physicalCuts n (update w i t) j = (update (physicalCuts n w) i t) j := by
  have hi' := Finset.mem_Ico.mp hi
  by_cases hj : j=i
  · subst j
    simp [physicalCuts,hi'.2,update_self]
  · rw [update_of_ne hj]
    unfold physicalCuts
    split_ifs with hjn hje
    · rw [update_of_ne hj]
    · rfl
    · rw [update_of_ne (by omega : j-1≠i)]

theorem prefixTime_update_initial (n r : ℕ) (w : ℤ→ℝ) (i : ℤ) (hi : i∈chartAxes n) (t : ℝ) :
    prefixTime n r (update w i t)=prefixTime n r w := by
  have hi' := Finset.mem_Ico.mp hi
  unfold prefixTime
  split_ifs with hr
  · rfl
  · rw [update_of_ne (by omega : ((n+r:ℕ):ℤ)-1≠i)]

def absoluteShiftCoordinates (n d : ℕ) (σ : (ℤ→ℝ)→ℝ) (w : ℤ→ℝ) : Fin d→ℝ :=
  fun j=>physicalCuts n w j.val-σ w

theorem absoluteShiftCoordinates_update (n d : ℕ) (hnd : n  ≤  d) (σ : (ℤ→ℝ)→ℝ)
    (hσ : ∀ i∈chartAxes n,∀ w t,σ (update w i t)=σ w)
    (i : ℤ) (hi : i∈chartAxes n) (w : ℤ→ℝ) (t : ℝ) :
    absoluteShiftCoordinates n d σ (update w i t)=absoluteShiftCoordinates n d σ w+(t-w i)•chartAxisDirection d i := by
  have hi' := Finset.mem_Ico.mp hi
  have hd : 0  ≤  i ∧ i < (d:ℤ) := ⟨hi'.1,by omega⟩
  let k : Fin d := ⟨i.toNat,by omega⟩
  have hk : (k.val:ℤ)=i := by dsimp [k]; omega
  rw [show chartAxisDirection d i=cutBasis k by simp [chartAxisDirection,hd,k]]
  funext j
  simp only [absoluteShiftCoordinates,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  rw [hσ i hi,physicalCuts_update_initial n w i hi t]
  by_cases hj : j=k
  · subst j
    rw [hk,update_self]
    simp [cutBasis,physicalCuts,hi'.2]
  · have hj' : (j.val:ℤ)≠i := by rw [←hk]; intro h; exact hj (Fin.ext (by exact_mod_cast h))
    rw [update_of_ne hj']
    simp [cutBasis,Pi.single_eq_of_ne hj]

theorem absoluteShiftCoordinates_derivs (n d : ℕ) (hnd : n  ≤  d) (σ : (ℤ→ℝ)→ℝ)
    (hσ : ∀ i∈chartAxes n,∀ w t,σ (Function.update w i t)=σ w)
    (F : (Fin d→ℝ)→ℝ) (hf : ContDiff ℝ ∞ F) (l : List ℤ) (hl : ∀ i∈l,i∈chartAxes n) (w : ℤ→ℝ) :
    formCoordinateDerivs l (F ∘ absoluteShiftCoordinates n d σ) w =
      directionalJets (l.reverse.map (chartAxisDirection d)) F (absoluteShiftCoordinates n d σ w) :=
  formCoordinateDerivs_affineCutMap _ _ (chartAxes n) (absoluteShiftCoordinates_update n d hnd σ hσ) F hf l hl w

theorem absoluteShiftDirections_valid (n d : ℕ) (hnd : n  ≤  d) (l : List ℤ) (hl : ∀ i∈l,i∈chartAxes n) :
    ∀ x∈l.reverse.map (chartAxisDirection d),x∈Set.range (@chartMotionDirection d) := by
  intro x hx
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
  have hi' := Finset.mem_Ico.mp (hl i (by simpa using hi))
  have h : 0  ≤  i ∧ i < (d:ℤ) := ⟨hi'.1,by omega⟩
  unfold chartAxisDirection
  rw [dite_eq_left h]
  exact ⟨Sum.inl _,rfl⟩

end PathCalculus

namespace CurvatureParameters

variable {G : Type*} [Group G] [PseudoMetricSpace G] [DecidableEq G]

theorem absoluteOmega_shift_eq (p : CurvatureParameters G) (τ : Set.Icc (0:ℝ) 1)
    {d : ℕ} (labels : Fin (d+1)→G) (n : ℕ) (σ : (ℤ→ℝ)→ℝ) (w : ℤ→ℝ) :
    p.absoluteOmega labels (fun j=>physicalCuts n w j.val) τ (σ w) =
      Gr.d ((p.connection τ).form d labels) (cutCoordinates (absoluteShiftCoordinates n d σ w)) := by
  apply chartFiniteDependence_d (p.connection_finiteDependence τ)
  intro i hi
  have hi' := Finset.mem_Ico.mp hi
  let k : Fin d := ⟨i.toNat,by omega⟩
  have hk : (k.val:ℤ)=i := by dsimp [k]; omega
  rw [←hk,cutCoordinates_axis,cutCoordinates_axis]
  rfl

theorem absoluteOmega_shift_derivs (p : CurvatureParameters G) (τ : Set.Icc (0:ℝ) 1)
    {d : ℕ} (labels : Fin (d+1)→G) (n : ℕ) (hnd : n  ≤  d) (σ : (ℤ→ℝ)→ℝ)
    (hσ : ∀ i∈chartAxes n,∀ w t,σ (Function.update w i t)=σ w)
    (w : ℤ→ℝ) (I : Finset ℤ) (l : List ℤ) (hl : ∀ i∈l,i∈chartAxes n) :
    formCoordinateDerivs l (fun z=>p.absoluteOmega labels (fun j=>physicalCuts n z j.val) τ (σ z) I) w =
      directionalJets (l.reverse.map (chartAxisDirection d))
        (fun v=>Gr.d ((p.connection τ).form d labels) (cutCoordinates v) I) (absoluteShiftCoordinates n d σ w) := by
  let F (v : ℤ→ℝ) := Gr.d ((p.connection τ).form d labels) v I
  have hF : Gr.CD ∞ F := (Gr.GCD.d (fun J=>p.form_coefficient_smooth τ d labels J) (by simp)) I
  have hG : ContDiff ℝ ∞ (fun v : Fin d→ℝ=>F (cutCoordinates v)) :=
    formCoordinateDerivs_cut_smooth [] _ hF
  simp_rw [p.absoluteOmega_shift_eq τ labels n σ]
  exact absoluteShiftCoordinates_derivs n d hnd σ hσ _ hG l hl w

theorem absoluteBeta_shift_derivs (p : CurvatureParameters G) (τ : Set.Icc (0:ℝ) 1)
    {d : ℕ} (labels : Fin (d+1)→G) (n : ℕ) (hnd : n  ≤  d) (σ : (ℤ→ℝ)→ℝ)
    (hσ : ∀ i∈chartAxes n,∀ w t,σ (Function.update w i t)=σ w)
    (w : ℤ→ℝ) (i : ℤ) (l : List ℤ) (hl : ∀ j∈l,j∈chartAxes n) :
    formCoordinateDerivs l (fun z=>p.absoluteBeta labels (fun j=>physicalCuts n z j.val) τ (σ z) i) w =
      directionalJets (l.reverse.map (chartAxisDirection d))
        (fun v=>-(Gr.interior (chartAxes d) (Gr.d ((p.connection τ).form d labels) (cutCoordinates v))) {i}) (absoluteShiftCoordinates n d σ w) := by
  let F (v : ℤ→ℝ) := -(Gr.interior (chartAxes d) (Gr.d ((p.connection τ).form d labels) v)) {i}
  have hF : Gr.CD ∞ F := localForm_interior_smooth _ _ (Gr.GCD.d (fun J=>p.form_coefficient_smooth τ d labels J) (by simp)) _
  have hG : ContDiff ℝ ∞ (fun v : Fin d→ℝ=>F (cutCoordinates v)) :=
    formCoordinateDerivs_cut_smooth [] _ hF
  unfold absoluteBeta
  simp_rw [p.absoluteOmega_shift_eq τ labels n σ]
  exact absoluteShiftCoordinates_derivs n d hnd σ hσ _ hG l hl w

end CurvatureParameters

namespace PathCalculus

open Function

theorem physicalCuts_update_minus_one (n : ℕ) (w : ℤ→ℝ) (t : ℝ) (i : ℤ) (hi : 0  ≤  i) :
    physicalCuts n (update w (-1) t) i=physicalCuts n w i := by
  unfold physicalCuts
  split_ifs with hn he
  · rw [update_of_ne (by omega : i≠(-1:ℤ))]
  · rfl
  · rw [update_of_ne (by omega : i-1≠(-1:ℤ))]

theorem prefixTime_update_minus_one (n r : ℕ) (w : ℤ→ℝ) (t : ℝ) :
    prefixTime n r (update w (-1) t)=prefixTime n r w := by
  unfold prefixTime
  split_ifs with hr
  · rfl
  · rw [update_of_ne (by omega : ((n+r:ℕ):ℤ)-1≠(-1:ℤ))]

theorem formCoordinateDerivs_update_prescribed (j : ℤ) (S : Finset ℤ) (hj : j∉S)
    (σ : (ℤ→ℝ)→ℝ) (hσ : ∀ i∈S,∀ w t,σ (update w i t)=σ w) (f : (ℤ→ℝ)→ℝ)
    (l : List ℤ) (hl : ∀ i∈l,i∈S) (w : ℤ→ℝ) :
    formCoordinateDerivs l (fun z=>f (update z j (σ z))) w =
      formCoordinateDerivs l f (update w j (σ w)) := by
  induction l generalizing w with
  | nil => rfl
  | cons i l ih =>
    rw [formCoordinateDerivs,show formCoordinateDerivs l (fun z=>f (update z j (σ z))) =
        fun z=>formCoordinateDerivs l f (update z j (σ z)) from funext (ih (fun k hk=>hl k (by simp [hk])))]
    change Gr.pd i (fun z=>formCoordinateDerivs l f (update z j (σ z))) w =
      Gr.pd i (formCoordinateDerivs l f) (update w j (σ w))
    have hi : i≠j := fun e=>hj (e ▸ hl i (by simp))
    unfold Gr.pd
    simp only [update_of_ne hi]
    congr 1
    funext t
    rw [hσ i (hl i (by simp)),update_comm hi]

theorem absoluteShiftCoordinates_time_smooth (n d r : ℕ) (F : (Fin d→ℝ)→ℝ) (hf : ContDiff ℝ ∞ F) :
    Gr.CD ∞ (F ∘ absoluteShiftCoordinates n d (fun w=>prefixTime n r w+w (-1))) := by
  intro S w
  have htime : ContDiff ℝ ∞ (fun z : S→ℝ=>prefixTime n r (updateFinset w S z)) := by
    unfold prefixTime
    split_ifs
    · exact contDiff_const
    · exact Gr.contDiff_updateFinset_apply _ _ _
  have hcut (i : Fin d) : ContDiff ℝ ∞ (fun z : S→ℝ=>physicalCuts n (updateFinset w S z) i.val) := by
    unfold physicalCuts
    split_ifs
    · exact Gr.contDiff_updateFinset_apply _ _ _
    · exact contDiff_const
    · exact Gr.contDiff_updateFinset_apply _ _ _
  apply hf.comp
  apply contDiff_pi.mpr
  intro i
  exact (hcut i).sub (htime.add (Gr.contDiff_updateFinset_apply _ _ _))

end PathCalculus

namespace CurvatureParameters

variable {G : Type*} [Group G] [PseudoMetricSpace G] [DecidableEq G]

theorem absoluteIntegratedBeta_initial_derivs (p : CurvatureParameters G) (τ : Set.Icc (0:ℝ) 1)
    {d : ℕ} (labels : Fin (d+1)→G) (n r : ℕ) (hnd : n  ≤  d)
    (w : ℤ→ℝ) (i : ℤ) (l : List ℤ) (hl : ∀ k∈l,k∈chartAxes n) :
    let a := prefixTime n r w
    let b := prefixTime n (r+1) w
    formCoordinateDerivs l (fun z=>∫ s in prefixTime n r z..prefixTime n (r+1) z,
      p.absoluteBeta labels (fun j=>physicalCuts n z j.val) τ s i) w =
    ∫ t in (0:ℝ)..b-a,
      directionalJets (l.reverse.map (chartAxisDirection d))
        (fun v=>-(Gr.interior (chartAxes d) (Gr.d ((p.connection τ).form d labels) (cutCoordinates v))) {i})
        (fun j=>physicalCuts n w j.val-(a+t)) := by
  let j : ℤ := -1
  let a (z : ℤ→ℝ) := prefixTime n r z
  let b (z : ℤ→ℝ) := prefixTime n (r+1) z
  let u (z : ℤ→ℝ) := b z-a z
  let σ (z : ℤ→ℝ) := a z+z j
  let f (z : ℤ→ℝ) := p.absoluteBeta labels (fun k=>physicalCuts n z k.val) τ (σ z) i
  let F (v : ℤ→ℝ) := -(Gr.interior (chartAxes d) (Gr.d ((p.connection τ).form d labels) v)) {i}
  have hF : Gr.CD ∞ F := localForm_interior_smooth _ _ (Gr.GCD.d (fun J=>p.form_coefficient_smooth τ d labels J) (by simp)) _
  have hG : ContDiff ℝ ∞ (fun v : Fin d→ℝ=>F (cutCoordinates v)) := formCoordinateDerivs_cut_smooth [] _ hF
  have hf : Gr.CD ∞ f := by
    unfold f absoluteBeta
    simp_rw [p.absoluteOmega_shift_eq τ labels n σ]
    exact absoluteShiftCoordinates_time_smooth n d r _ hG
  have hj : j∉chartAxes n := by simp [j,chartAxes]
  have hu (k : ℤ) (hk : k∈chartAxes n) (z : ℤ→ℝ) (t : ℝ) :
      u (Function.update z k t)=u z := by
    unfold u a b
    rw [prefixTime_update_initial n r z k hk t,prefixTime_update_initial n (r+1) z k hk t]
  have hσ (k : ℤ) (hk : k∈chartAxes n) (z : ℤ→ℝ) (t : ℝ) :
      σ (Function.update z k t)=σ z := by
    unfold σ a
    rw [prefixTime_update_initial n r z k hk t,Function.update_of_ne (show j≠k from fun he=>hj (he.symm ▸ hk))]
  have he : (fun z=>∫ s in a z..b z,p.absoluteBeta labels (fun k=>physicalCuts n z k.val) τ s i) =
      fun z=>timeIntegral j f (Function.update z j (u z)) := by
    funext z
    unfold timeIntegral
    rw [Function.update_self]
    have hpoint (t : ℝ) : f (Function.update (Function.update z j (u z)) j t) =
        p.absoluteBeta labels (fun k=>physicalCuts n z k.val) τ (a z+t) i := by
      rw [Function.update_idem]
      unfold f σ a
      rw [show j=(-1:ℤ) from rfl,prefixTime_update_minus_one,Function.update_self]
      congr 2
      funext k
      exact physicalCuts_update_minus_one n z t _ (by positivity)
    simp_rw [hpoint]
    have hshift := intervalIntegral.integral_comp_add_left
      (f:=fun s=>p.absoluteBeta labels (fun k=>physicalCuts n z k.val) τ s i) (a:=0) (b:=u z) (a z)
    simpa only [add_zero,zero_add,u,sub_add_cancel,add_sub_cancel] using hshift.symm
  change formCoordinateDerivs l (fun z=>∫ s in a z..b z,p.absoluteBeta labels (fun k=>physicalCuts n z k.val) τ s i) w =
    ∫ t in (0:ℝ)..u w,directionalJets (l.reverse.map (chartAxisDirection d)) (fun v=>F (cutCoordinates v))
      (fun k=>physicalCuts n w k.val-(a w+t))
  rw [he,formCoordinateDerivs_update_prescribed j (chartAxes n) hj u hu _ l hl,
    formCoordinateDerivs_timeIntegral_other j l (fun k hk he=>hj (he ▸ hl k hk)) f hf]
  unfold timeIntegral
  rw [Function.update_self]
  apply intervalIntegral.integral_congr
  intro t ht
  change formCoordinateDerivs l f (Function.update (Function.update w j (u w)) j t)=_
  rw [Function.update_idem]
  unfold f
  rw [p.absoluteBeta_shift_derivs τ labels n hnd σ hσ _ i l hl]
  congr 1
  funext k
  unfold absoluteShiftCoordinates σ a
  rw [show j=(-1:ℤ) from rfl,physicalCuts_update_minus_one n w t _ (by positivity),prefixTime_update_minus_one,Function.update_self]

end CurvatureParameters

namespace PathCalculus

open Function

theorem absoluteShiftCoordinates_prefix_smooth (n d r : ℕ) (F : (Fin d→ℝ)→ℝ) (hf : ContDiff ℝ ∞ F) :
    Gr.CD ∞ (F ∘ absoluteShiftCoordinates n d (prefixTime n r)) := by
  intro S w
  have htime : ContDiff ℝ ∞ (fun z : S→ℝ=>prefixTime n r (updateFinset w S z)) := by
    unfold prefixTime
    split_ifs
    · exact contDiff_const
    · exact Gr.contDiff_updateFinset_apply _ _ _
  have hcut (i : Fin d) : ContDiff ℝ ∞ (fun z : S→ℝ=>physicalCuts n (updateFinset w S z) i.val) := by
    unfold physicalCuts
    split_ifs
    · exact Gr.contDiff_updateFinset_apply _ _ _
    · exact contDiff_const
    · exact Gr.contDiff_updateFinset_apply _ _ _
  apply hf.comp
  apply contDiff_pi.mpr
  intro i
  exact (hcut i).sub htime

theorem normalizedPhysicalCuts_mono (n m d : ℕ) (hd : d  ≤  n+m+1) (w : ℤ→ℝ)
    (hw : absoluteChronological n m w) :
    Monotone (fun i : Fin d=>physicalCuts n w i.val) := by
  intro i j hij
  unfold physicalCuts
  dsimp only
  by_cases hi : (i.val:ℤ) < (n:ℤ)
  · rw [ite_eq_left hi]
    by_cases hj : (j.val:ℤ) < (n:ℤ)
    · rw [ite_eq_left hj]
      exact hw.1 _ _ (by omega) (by exact_mod_cast hij) hj
    · rw [ite_eq_right hj]
      by_cases he : (j.val:ℤ)=(n:ℤ)
      · rw [ite_eq_left he]
        exact hw.2.1 _ (by omega) hi
      · rw [ite_eq_right he]
        exact (hw.2.1 _ (by omega) hi).trans (hw.2.2.1 _ (by omega) (by omega))
  · rw [ite_eq_right hi,ite_eq_right (show ¬(j.val:ℤ) < (n:ℤ) by omega)]
    by_cases h0 : (i.val:ℤ)=(n:ℤ)
    · rw [ite_eq_left h0]
      by_cases h1 : (j.val:ℤ)=(n:ℤ)
      · simp [h1]
      · rw [ite_eq_right h1]
        exact hw.2.2.1 _ (by omega) (by omega)
    · rw [ite_eq_right h0,ite_eq_right (show (j.val:ℤ)≠(n:ℤ) by omega)]
      exact hw.2.2.2 _ _ (by omega) (by omega) (by omega)

theorem normalizedPrefixTime_nonneg (n m r : ℕ) (hr : r  ≤  m) (w : ℤ→ℝ)
    (hw : absoluteChronological n m w) : 0  ≤  prefixTime n r w := by
  unfold prefixTime
  split_ifs with h
  · exact le_rfl
  · exact hw.2.2.1 _ (by omega) (by omega)

theorem normalizedPrefixTime_le (n m r : ℕ) (hr : r  ≤  m) (w : ℤ→ℝ) (T : ℝ)
    (hT : 0  ≤  T) (ht : AbsoluteTimeLimit n m w T) : prefixTime n r w  ≤  T := by
  unfold prefixTime
  split_ifs with h
  · exact hT
  · exact ht _ (by omega) (by omega)

end PathCalculus

namespace CurvatureParameters

variable {G : Type*} [Group G] [PseudoMetricSpace G] [DecidableEq G]

def PrefixJetBound (p : CurvatureParameters G) (τ : Set.Icc (0:ℝ) 1)
    (q : TraceChart G) (l : List ℤ) (B : ℝ) : Prop :=
  ∀ v : Fin q.n→ℝ, Monotone v → ∀ I : Finset ℤ,
    |directionalJets (l.reverse.map (chartAxisDirection q.n))
      (fun z=>Gr.d ((p.connection τ).form q.n q.labels) (cutCoordinates z) I) v|  ≤  B ∧
    |directionalJets (l.reverse.map (chartAxisDirection q.n))
      (fun z=>-(Gr.interior (chartAxes q.n) (Gr.d ((p.connection τ).form q.n q.labels) (cutCoordinates z))) I) v|  ≤  B

theorem prefixOmegaBeta_initial_derivs (p : CurvatureParameters G) (τ : Set.Icc (0:ℝ) 1)
    (q : TraceChart G) (n m : ℕ) (hq : q.n=n+m) (w : ℤ→ℝ) (hw : absoluteChronological n m w)
    (B : ℝ) (_hB : 0  ≤  B) (l : List ℤ) (hl : ∀ i∈l,i∈chartAxes n)
    (hjet : p.PrefixJetBound τ q l B) (r : ℕ) :
    (∀ I : Finset ℤ, Gr.CD ∞ (fun z=>p.absoluteOmega q.labels (fun j=>physicalCuts n z j.val) τ (prefixTime n r z) I) ∧
      |formCoordinateDerivs l (fun z=>p.absoluteOmega q.labels (fun j=>physicalCuts n z j.val) τ (prefixTime n r z) I) w|  ≤  B) ∧
    (∀ i : ℤ, Gr.CD ∞ (fun z=>p.absoluteBeta q.labels (fun j=>physicalCuts n z j.val) τ (prefixTime n r z) i) ∧
      |formCoordinateDerivs l (fun z=>p.absoluteBeta q.labels (fun j=>physicalCuts n z j.val) τ (prefixTime n r z) i) w|  ≤  B) := by
  let d := q.n
  have hnd : n  ≤  d := by dsimp [d]; omega
  have hmono : Monotone (fun j : Fin d=>physicalCuts n w j.val) :=
    normalizedPhysicalCuts_mono n m d (by dsimp [d]; omega) w hw
  have hshift (s : ℝ) : Monotone (fun j : Fin d=>physicalCuts n w j.val-s) :=
    fun i j hij=>sub_le_sub_right (hmono hij) _
  constructor
  · intro I
    constructor
    · let F (v : ℤ→ℝ) := Gr.d ((p.connection τ).form d q.labels) v I
      have hf : Gr.CD ∞ F := (Gr.GCD.d (fun K=>p.form_coefficient_smooth τ d q.labels K) (by simp)) I
      simp_rw [p.absoluteOmega_shift_eq τ q.labels n (prefixTime n r)]
      exact absoluteShiftCoordinates_prefix_smooth n d r _ (formCoordinateDerivs_cut_smooth [] _ hf)
    · rw [p.absoluteOmega_shift_derivs τ q.labels n hnd _ (fun i hi w t=>prefixTime_update_initial n r w i hi t) w I l hl]
      exact (hjet _ (hshift _) I).1
  · intro i
    constructor
    · let F (v : ℤ→ℝ) := -(Gr.interior (chartAxes d) (Gr.d ((p.connection τ).form d q.labels) v)) {i}
      have hf : Gr.CD ∞ F := localForm_interior_smooth _ _ (Gr.GCD.d (fun K=>p.form_coefficient_smooth τ d q.labels K) (by simp)) _
      unfold absoluteBeta
      simp_rw [p.absoluteOmega_shift_eq τ q.labels n (prefixTime n r)]
      exact absoluteShiftCoordinates_prefix_smooth n d r _ (formCoordinateDerivs_cut_smooth [] _ hf)
    · rw [p.absoluteBeta_shift_derivs τ q.labels n hnd _ (fun i hi w t=>prefixTime_update_initial n r w i hi t) w i l hl]
      exact (hjet _ (hshift _) {i}).2

theorem prefixCurvatureForm_initial_derivs_bound (p : CurvatureParameters G) (τ : Set.Icc (0:ℝ) 1)
    (q : TraceChart G) (n m : ℕ) (hq : q.n=n+m) (w : ℤ→ℝ) (hw : absoluteChronological n m w)
    (B : ℝ) (hB : 0  ≤  B) (l : List ℤ) (hl : ∀ i∈l,i∈chartAxes n)
    (hjet : p.PrefixJetBound τ q l B) (r : ℕ) (I : Finset ℤ) :
    |formCoordinateDerivs l (fun z=>p.prefixCurvatureForm q n r z τ I) w|  ≤  2*B := by
  let Ω (z : ℤ→ℝ) := p.absoluteOmega q.labels (fun j=>physicalCuts n z j.val) τ (prefixTime n r z)
  let β (z : ℤ→ℝ) (i : ℤ) := p.absoluteBeta q.labels (fun j=>physicalCuts n z j.val) τ (prefixTime n r z) i
  have hpair := p.prefixOmegaBeta_initial_derivs τ q n m hq w hw B hB l hl hjet r
  have hOmitΩ (J : Finset ℤ) :
      Gr.CD ∞ (fun z=>Gr.omitAxis n (Ω z) J) ∧ |formCoordinateDerivs l (fun z=>Gr.omitAxis n (Ω z) J) w|  ≤  B := by
    by_cases hJ : (n:ℤ)∈J
    · simp only [Gr.omitAxis_apply,hJ,ite_true,formCoordinateDerivs_zero,abs_zero]
      exact ⟨Gr.CD.const 0,hB⟩
    · simpa only [Gr.omitAxis_apply,hJ,ite_false,Ω] using hpair.1 J
  have hOmitβ (J : Finset ℤ) :
      Gr.CD ∞ (fun z=>Gr.omitAxis n (Gr.oneForm (β z)) J) ∧
        |formCoordinateDerivs l (fun z=>Gr.omitAxis n (Gr.oneForm (β z)) J) w|  ≤  B := by
    by_cases hn : (n:ℤ)∈J
    · simp only [Gr.omitAxis_apply,hn,ite_true,formCoordinateDerivs_zero,abs_zero]
      exact ⟨Gr.CD.const 0,hB⟩
    · simp only [Gr.omitAxis_apply,hn,ite_false]
      by_cases hJ : J.card=1
      · obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp hJ
        simpa only [Gr.oneForm_singleton,β] using hpair.2 i
      · simp only [Gr.oneForm_of_card_ne _ hJ,formCoordinateDerivs_zero,abs_zero]
        exact ⟨Gr.CD.const 0,hB⟩
  have htimed : Gr.CD ∞ (fun z=>(if r=0 then (0:Gr ℝ) else Gr.dv ((n+r:ℕ):ℤ)*Gr.omitAxis n (Gr.oneForm (β z))) I) ∧
      |formCoordinateDerivs l (fun z=>(if r=0 then (0:Gr ℝ) else Gr.dv ((n+r:ℕ):ℤ)*Gr.omitAxis n (Gr.oneForm (β z))) I) w|  ≤  B := by
    by_cases h0 : r=0
    · simp only [h0,ite_true,Gr.zero_apply,formCoordinateDerivs_zero,abs_zero]
      exact ⟨Gr.CD.const 0,hB⟩
    · simp only [h0,ite_false,Gr.dv_mul_apply]
      by_cases hi : ((n+r:ℕ):ℤ)∈I
      · simp only [hi,ite_true,zsmul_eq_mul]
        constructor
        · exact (Gr.CD.const _).mul (hOmitβ _).1
        · rw [coordinateDerivatives_const_mul,abs_mul]
          simpa using (hOmitβ (I.erase ((n+r:ℕ):ℤ))).2
      · simp only [hi,ite_false,formCoordinateDerivs_zero,abs_zero]
        exact ⟨Gr.CD.const 0,hB⟩
  change |formCoordinateDerivs l (fun z=>Gr.omitAxis n (Ω z) I+
    (if r=0 then (0:Gr ℝ) else Gr.dv ((n+r:ℕ):ℤ)*Gr.omitAxis n (Gr.oneForm (β z))) I) w|  ≤  _
  rw [coordinateDerivatives_add _ _ _ (hOmitΩ I).1 htimed.1]
  exact (abs_add_le _ _).trans ((add_le_add (hOmitΩ I).2 htimed.2).trans_eq (by ring))

end CurvatureParameters

namespace CurvatureParameters

variable {G : Type*} [Group G] [PseudoMetricSpace G] [DecidableEq G]

theorem prefixIntegratedForm_initial_derivs_bound (p : CurvatureParameters G) (τ : Set.Icc (0:ℝ) 1)
    (q : TraceChart G) (n m : ℕ) (hq : q.n=n+m) (w : ℤ→ℝ) (hw : absoluteChronological n m w)
    (T B : ℝ) (hT : 0  ≤  T) (hB : 0  ≤  B) (ht : AbsoluteTimeLimit n m w T)
    (l : List ℤ) (hl : ∀ i∈l,i∈chartAxes n)
    (hjet : p.PrefixJetBound τ q l B) (r : ℕ) (hr : r < m) (I : Finset ℤ) :
    |formCoordinateDerivs l (fun z=>p.prefixIntegratedForm q n r z τ I) w|  ≤  B*T := by
  let d := q.n
  have hnd : n  ≤  d := by dsimp [d]; omega
  have hmono : Monotone (fun j : Fin d=>physicalCuts n w j.val) :=
    normalizedPhysicalCuts_mono n m d (by dsimp [d]; omega) w hw
  have hshift (s : ℝ) : Monotone (fun j : Fin d=>physicalCuts n w j.val-s) :=
    fun i j hij=>sub_le_sub_right (hmono hij) _
  unfold prefixIntegratedForm
  simp only [Gr.omitAxis_apply]
  by_cases hI : (n:ℤ)∈I
  · simp only [hI,ite_true,formCoordinateDerivs_zero,abs_zero]
    positivity
  · simp only [hI,ite_false]
    by_cases hcard : I.card=1
    · obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp hcard
      simp only [absoluteIntegratedBeta,Gr.oneForm_singleton]
      rw [p.absoluteIntegratedBeta_initial_derivs τ q.labels n r hnd w i l hl]
      have hab : prefixTime n r w  ≤  prefixTime n (r+1) w :=
        prefixTime_step_le n r m hr w hw.2.2
      have hu : 0  ≤  prefixTime n (r+1) w-prefixTime n r w := sub_nonneg.mpr hab
      have huT : prefixTime n (r+1) w-prefixTime n r w  ≤  T :=
        (sub_le_self _ (normalizedPrefixTime_nonneg n m r hr.le w hw)).trans
          (normalizedPrefixTime_le n m (r+1) (by omega) w T hT ht)
      have hInt := intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=prefixTime n (r+1) w-prefixTime n r w) (C:=B)
        (f:=fun t=>directionalJets (l.reverse.map (chartAxisDirection d))
          (fun v=>-(Gr.interior (chartAxes d) (Gr.d ((p.connection τ).form d q.labels) (cutCoordinates v))) {i})
          (fun j=>physicalCuts n w j.val-(prefixTime n r w+t))) (by
            intro t ht'
            rw [Real.norm_eq_abs]
            exact (hjet _ (hshift _) {i}).2)
      rw [Real.norm_eq_abs,sub_zero,abs_of_nonneg hu] at hInt
      exact hInt.trans (mul_le_mul_of_nonneg_left huT hB)
    · simp only [absoluteIntegratedBeta,Gr.oneForm_of_card_ne _ hcard,formCoordinateDerivs_zero,abs_zero]
      positivity

end CurvatureParameters

namespace CurvatureParameters

variable {G : Type*} [Group G] [PseudoMetricSpace G] [DecidableEq G]

theorem normalizedPosition_initial_derivs_bound (p : CurvatureParameters G) (τ : Set.Icc (0:ℝ) 1)
    (q : TraceChart G) (n m : ℕ) (hq : q.n=n+m) (w : ℤ→ℝ) (hw : absoluteChronological n m w)
    (T B : ℝ) (hT : 0  ≤  T) (hB : 1  ≤  B) (ht : AbsoluteTimeLimit n m w T)
    (l : List ℤ) (hl : ∀ i∈l,i∈chartAxes n)
    (hjet : p.PrefixJetBound τ q l B) (r k : ℕ) (hr' : k=1 → r < m) (I : Finset ℤ) :
    |formCoordinateDerivs l (fun z=>p.normalizedPosition q n z τ (r,k) I) w|  ≤  2*B*max 1 T := by
  unfold normalizedPosition
  by_cases hk : k=2
  · simp only [hk,ite_true]
    exact (p.prefixCurvatureForm_initial_derivs_bound τ q n m hq w hw B (zero_le_one.trans hB) l hl hjet r I).trans
      (le_mul_of_one_le_right (by positivity) (le_max_left _ _))
  · simp only [hk,ite_false]
    by_cases hk1 : k=1
    · simp only [hk1,ite_true]
      exact (p.prefixIntegratedForm_initial_derivs_bound τ q n m hq w hw T B hT (zero_le_one.trans hB) ht l hl hjet r (hr' hk1) I).trans (by
        calc B*T  ≤  B*max 1 T := mul_le_mul_of_nonneg_left (le_max_right _ _) (zero_le_one.trans hB)
          _  ≤  2*(B*max 1 T) := le_mul_of_one_le_left (by positivity) (by norm_num)
          _=_ := by ring)
    · simp only [hk1,ite_false]
      cases l with
      | nil =>
        simp only [formCoordinateDerivs,Gr.one_apply]
        split_ifs <;> simp <;> nlinarith [le_max_left 1 T]
      | cons i l =>
        have hdep : DependsOnAxes ∅ (fun _ : ℤ→ℝ=>(1:Gr ℝ) I) := by intro v z he; rfl
        rw [formCoordinateDerivs_zero_outside _ _ _ hdep ⟨i,by simp,by simp⟩,abs_zero]
        positivity

end CurvatureParameters

namespace PathCalculus

theorem freezeOutside_timeChronological (n m : ℕ) (w z : ℤ→ℝ)
    (hw : absoluteTimeChronological n m w) :
    absoluteTimeChronological n m (freezeOutside (chartAxes n) w z) := by
  have he (i : ℤ) (hi : (n:ℤ)  ≤  i) : freezeOutside (chartAxes n) w z i=w i := by
    unfold freezeOutside
    apply ite_eq_right
    intro hn
    exact (not_lt_of_ge hi) (Finset.mem_Ico.mp hn).2
  constructor
  · intro i hi hm
    rw [he i hi]
    exact hw.1 i hi hm
  · intro i j hi hij hm
    rw [he i hi,he j (hi.trans hij)]
    exact hw.2 i j hi hij hm

theorem freezeOutside_dependsOn (S : Finset ℤ) (v : ℤ→ℝ) (f : (ℤ→ℝ)→ℝ) :
    DependsOnAxes S (f ∘ freezeOutside S v) := by
  intro w z hw
  change f (freezeOutside S v w)=f (freezeOutside S v z)
  congr 1
  funext i
  by_cases hi : i∈S
  · simp [freezeOutside,hi,hw i hi]
  · simp [freezeOutside,hi]

end PathCalculus

namespace CurvatureParameters

variable {G : Type*} [Group G] [PseudoMetricSpace G] [DecidableEq G]

theorem prefixScalar_frozen_normalized (s : ℕ) :
    ∃ K : ℝ,1  ≤  K ∧ ∀ (p : CurvatureParameters G) (_hdist : ∀ g x y : G,dist (g*x) (g*y)=dist x y)
    (τ : Set.Icc (0:ℝ) 1) (q : TraceChart G) (n m : ℕ) (_hq : q.n=n+m)
    (a : PrefixFactor) (_ha : a.futureOrigin (p.connection τ) n m q) (w : ℤ→ℝ)
    (_hw : absoluteChronological n m w) (T M : ℝ) (_hT : 0  ≤  T) (_hM : 1  ≤  M)
    (_ht : AbsoluteTimeLimit n m w T) (_h : ∀ k  ≤  s,p.connectionMotionDerivativeBound k M),
    let f := fun z=>p.prefixScalar q n (freezeOutside (chartAxes n) w z) τ a
    Gr.CD ∞ f ∧ ∀ l : List ℤ,l.length  ≤  s →
      |formCoordinateDerivs l f w|  ≤  f w*K*(2*(M*max 1 T))^s := by
  obtain ⟨K,hK,hExp⟩ := coordinateDerivatives_exp_normalized_bound s
  refine ⟨K,hK,?_⟩
  intro p hdist τ q n m hq a ha w hw T M hT hM ht h
  let S := chartAxes n
  let f := fun z=>p.prefixScalar q n (freezeOutside S w z) τ a
  have hA : 1  ≤  M*max 1 T := one_le_mul_of_one_le_of_one_le hM (le_max_left _ _)
  have hA2 : 1  ≤  2*(M*max 1 T) := by linarith
  have hA2' : M*max 1 T  ≤  2*(M*max 1 T) := by linarith
  obtain ⟨hr,labels,hcase⟩ := ha
  rcases hcase with ⟨hd,hs,suffix,hq'⟩|⟨hr',k,hd,hs,suffix,hq'⟩
  · have he : f=fun _=>1 := by funext z; simp [f,prefixScalar,hd]
    change Gr.CD ∞ f ∧ ∀ l : List ℤ,l.length  ≤  s → |formCoordinateDerivs l f w|  ≤  f w*K*(2*(M*max 1 T))^s
    rw [he]
    refine ⟨Gr.CD.const 1,?_⟩
    intro l hl
    cases l with
    | nil =>
      simp only [formCoordinateDerivs,abs_one,one_mul]
      exact one_le_mul_of_one_le_of_one_le hK (one_le_pow₀ hA2)
    | cons i l =>
      have hdep : DependsOnAxes ∅ (fun _ : ℤ→ℝ=>(1:ℝ)) := by intro x y hxy; rfl
      rw [formCoordinateDerivs_zero_outside _ _ _ hdep ⟨i,by simp,by simp⟩,abs_zero]
      positivity
  · have hd2 : a.degree≠2 := by rw [hd]; cases k <;> simp [SingleLetter.factorDegree]
    let g := p.absolutePrefixLog τ n a.motions m labels
    have he (z : ℤ→ℝ) : f z=Real.exp (g (freezeOutside S w z)) := by
      unfold f prefixScalar
      rw [ite_eq_right hd2,show q=terminalTrace ⟨n+a.motions+1,Fin.snoc labels 1⟩ suffix from hq'.symm,
        ←p.prefixWeight_eq hdist n a.motions m hr' labels suffix ((congrArg TraceChart.n hq').trans hq)
          (freezeOutside S w z) (freezeOutside_timeChronological n m w z hw.2.2) τ]
      unfold transportWeight
      rw [←p.absolutePrefixLog_eq_actual τ n a.motions m hr' labels (freezeOutside S w z)]
    let F := g ∘ freezeOutside S w
    have hF : Gr.CD ∞ F := freezeOutside_smooth S w _ (p.absolutePrefixLog_smooth τ n a.motions m labels)
    have hb (l : List ℤ) (hpos : 0 < l.length) (hl : l.length  ≤  s) : |formCoordinateDerivs l F w|  ≤  2*(M*max 1 T) := by
      by_cases hS : ∀ i∈l,i∈S
      · rw [show F=g ∘ freezeOutside S w from rfl,freezeOutside_derivs S w _ l hS,Function.comp_apply,freezeOutside_self]
        exact (p.absolutePrefixLog_initial_derivs_bound T M hT hM s h τ n a.motions m hr' labels w hw ht l hl hS).trans hA2'
      · have he' : ∃ i∈l,i∉S := by push Not at hS; exact hS
        rw [formCoordinateDerivs_zero_outside _ _ _ (freezeOutside_dependsOn S w g) he',abs_zero]
        exact zero_le_one.trans hA2
    have hfe : f=fun z=>Real.exp (F z) := funext he
    change Gr.CD ∞ f ∧ ∀ l : List ℤ,l.length  ≤  s → |formCoordinateDerivs l f w|  ≤  f w*K*(2*(M*max 1 T))^s
    rw [hfe]
    exact ⟨Gr.CD.comp Real.contDiff_exp hF,fun l hl=>hExp F hF w _ hA2 hb l hl⟩

end CurvatureParameters

namespace CurvatureParameters

variable {G : Type*} [Group G] [PseudoMetricSpace G] [DecidableEq G]

theorem rawPrefix_initial_derivs_bound (s : ℕ) :
    ∃ K : ℝ,1  ≤  K ∧ ∀ (p : CurvatureParameters G) (R : RegularPathConnection G)
    (_hR : R.connection=p.connection) (_hdist : ∀ g x y : G,dist (g*x) (g*y)=dist x y)
    (τ : Set.Icc (0:ℝ) 1) (q : TraceChart G) (n m : ℕ) (_hq : q.n=n+m)
    (a : PrefixFactor) (_ha : a.futureOrigin (p.connection τ) n m q) (w : ℤ→ℝ)
    (_hw : absoluteChronological n m w) (T M : ℝ) (_hT : 0  ≤  T) (_hM : 1  ≤  M)
    (_ht : AbsoluteTimeLimit n m w T) (_h : ∀ k  ≤  s,p.connectionMotionDerivativeBound k M)
    (_hjet : ∀ l : List ℤ,l.length  ≤  s → (∀ i∈l,i∈chartAxes n) → p.PrefixJetBound τ q l M),
    ∀ l : List ℤ,l.length  ≤  s → (∀ i∈l,i∈chartAxes n) → ∀ I : Finset ℤ,
      |localDerivs l (absoluteTimeForm n m (a.pullback n).2) w I|  ≤  
        p.prefixScalar q n w τ a*K*(M*max 1 T)^(s+1) := by
  obtain ⟨K,hK,hScalar⟩ := prefixScalar_frozen_normalized (G:=G) s
  let K' := (2:ℝ)^(2*s+1)*K
  have hK' : 1  ≤  K' := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hK
  refine ⟨K',hK',?_⟩
  intro p R hR hdist τ q n m hq a ha w hw T M hT hM ht h hjet l hl haxes I
  let S := chartAxes n
  let F (z : ℤ→ℝ) := absoluteTimeForm n m (a.pullback n).2 z I
  let f := F ∘ freezeOutside S w
  let ρ := fun z=>p.prefixScalar q n (freezeOutside S w z) τ a
  let H (z : ℤ→ℝ) := p.normalizedPosition q n z τ (a.motions,a.degree) (I.image (absoluteInsertReidx n))
  let g := H ∘ freezeOutside S w
  have hA : 1  ≤  M*max 1 T := one_le_mul_of_one_le_of_one_le hM (le_max_left _ _)
  have hr1 : a.degree=1→a.motions < m := by
    intro hd
    rcases ha.2 with ⟨labels,hcase⟩
    rcases hcase with ⟨hd2,_,_⟩|⟨hr',_,_⟩
    · omega
    · exact hr'
  have hOrigin : a.origin (R.connection τ) n m := by
    rw [hR]
    obtain ⟨hr,labels,hcase⟩ := ha
    refine ⟨hr,labels,?_⟩
    rcases hcase with ⟨hd,hs,suffix,hq'⟩|⟨hr',k,hd,hs,suffix,hq'⟩
    · exact Or.inl hs
    · exact Or.inr ⟨hr',k,hs⟩
  have hF : Gr.CD ∞ F := by
    unfold F
    exact regular_prefixFactor_absolute_smooth R τ n m a hOrigin I
  have hf : Gr.CD ∞ f := freezeOutside_smooth S w F hF
  have hρ := hScalar p hdist τ q n m hq a ha w hw T M hT hM ht h
  have hρcd : Gr.CD ∞ ρ := hρ.1
  have hρpos (z : ℤ→ℝ) : 0 < ρ z := p.prefixScalar_pos q n _ τ a
  have hsign : ∃ ε : ℝ, |ε|=1 ∧ f=fun z=>ε*(ρ z*g z) := by
    have he := p.prefixFactor_normalized_fixedSign hdist n m q hq a τ ha
    rcases he with hp|hn
    · refine ⟨1,abs_one,?_⟩
      funext z
      have hx := congrArg (fun G : Gr ℝ=>G (I.image (absoluteInsertReidx n)))
        (hp (freezeOutside S w z) (freezeOutside_timeChronological n m w z hw.2.2))
      rw [push_absoluteInsert_image,Gr.scalar_mul_apply] at hx
      simpa [f,F,ρ,g,H,normalizedPrefix,normalizedPosition] using hx
    · refine ⟨-1,by norm_num,?_⟩
      funext z
      have hx := congrArg (fun G : Gr ℝ=>G (I.image (absoluteInsertReidx n)))
        (hn (freezeOutside S w z) (freezeOutside_timeChronological n m w z hw.2.2))
      rw [push_absoluteInsert_image,Gr.neg_apply,Gr.scalar_mul_apply] at hx
      simpa [f,F,ρ,g,H,normalizedPrefix,normalizedPosition] using hx
  obtain ⟨ε,hε,he⟩ := hsign
  have hε0 : ε≠0 := by intro h; simp [h] at hε
  have hgEq : g=fun z=>ε⁻¹*f z/ρ z := by
    funext z
    rw [he]
    field_simp [hε0,(hρpos z).ne']
  have hg : Gr.CD ∞ g := by
    rw [hgEq]
    intro U v
    exact (((Gr.CD.const (ε⁻¹)).mul hf) U v).div (hρcd U v) (fun z=>(hρpos _).ne')
  let A := ρ w*K*(2*(M*max 1 T))^s
  let B := 2*M*max 1 T
  have hA0 : 0  ≤  A := by unfold A; have hρw := hρpos w; positivity
  have hB0 : 0  ≤  B := by unfold B; positivity
  have hbound (r : List ℤ) (hr : r.length  ≤  l.length) :
      |formCoordinateDerivs r ρ w|  ≤  A ∧ |formCoordinateDerivs r g w|  ≤  B := by
    refine ⟨hρ.2 r (hr.trans hl),?_⟩
    by_cases hS : ∀ i∈r,i∈S
    · rw [show g=H ∘ freezeOutside S w from rfl,freezeOutside_derivs S w H r hS,Function.comp_apply,freezeOutside_self]
      exact p.normalizedPosition_initial_derivs_bound τ q n m hq w hw T M hT hM ht r hS (hjet r (hr.trans hl) hS)
        a.motions a.degree hr1 (I.image (absoluteInsertReidx n))
    · have he' : ∃ i∈r,i∉S := by push Not at hS; exact hS
      rw [formCoordinateDerivs_zero_outside _ _ _ (freezeOutside_dependsOn S w H) he',abs_zero]
      exact hB0
  have hb := coordinateDerivatives_product_bound l ρ g hρcd hg w A B hA0 hB0 hbound
  rw [localDerivs_coeff]
  change |formCoordinateDerivs l F w|  ≤  _
  have hder := congrFun (freezeOutside_derivs S w F l haxes) w
  simp only [Function.comp_apply,freezeOutside_self] at hder
  rw [←hder,show F ∘ freezeOutside S w=f from rfl,he,coordinateDerivatives_const_mul,abs_mul,hε,one_mul]
  refine hb.trans ?_
  calc
    (2:ℝ)^l.length*A*B  ≤  (2:ℝ)^s*A*B := by gcongr; norm_num
    _ = p.prefixScalar q n w τ a*K'*(M*max 1 T)^(s+1) := by
      unfold A B K' ρ
      rw [freezeOutside_self,mul_pow,show 2*s+1=s+s+1 by omega,pow_succ ((2:ℝ)),pow_add,pow_succ (M*max 1 T)]
      ring

end CurvatureParameters

variable {G A : Type*} [Group G] [Fintype A] [DecidableEq G] [MeasurableSpace G] [MeasurableSingletonClass G]

theorem scoreConnection_normalizedTag_polynomial (P : Group.Generators G A) (c Tstar : ℝ) (hT : 0  ≤  Tstar) (s : ℕ) :
    ∃ e : ℕ, ∀ η : ℝ, ∀ hη0 : 0 < η, ∀ hη1 : η  ≤  1/1000, ∀ L : ℝ, ∀ hL : 1  ≤  L,
    (letI := P.normedGroup; ∀ (S : Finset G) (j : S),∑ i : S,scoreKernel (L^2) i j  ≤  Real.exp (c*(L^2))) →
    ∃ C : ℝ,1  ≤  C ∧ ∀ n : ℝ, ∀ hn : 1  ≤  n, ∀ J : ℕ, ∀ hJ : dyadicRadius L n J  ≤  1/32,
    letI := P.normedGroup
    let p := CurvatureParameters.ofScore P c L n hL (zero_lt_one.trans_le hn) η hη0 hη1 J hJ
    ∀ τ Q d m, Q.n=d+m → ∀ a : PrefixFactor, a.futureOrigin (p.connection τ) d m Q →
      ∀ w,absoluteChronological d m w → AbsoluteTimeLimit d m w Tstar →
      ∀ u : List ℤ,u.length  ≤  s → (∀ i∈u,i∈chartAxes d) → ∀ I,
        |p.normalizedTag Q d m w τ (u,a) I| ≤ C*n^e := by
  obtain ⟨e,h⟩ := scoreConnection_directionalPairJetAtMost_global P c s
  let := P.normedGroup
  obtain ⟨K,hK,hraw⟩ := CurvatureParameters.rawPrefix_initial_derivs_bound (G:=G) s
  refine ⟨e*(s+1),fun η hη0 hη1 L hL hrow=>?_⟩
  obtain ⟨D,hD,h⟩ := h η hη0 hη1 L hL hrow
  let C := K*(2*D*max 1 Tstar)^(s+1)
  have hC : 1 ≤ C := by
    unfold C
    exact one_le_mul_of_one_le_of_one_le hK (one_le_pow₀ (one_le_mul_of_one_le_of_one_le (by linarith) (le_max_left _ _)))
  refine ⟨C,hC,?_⟩
  intro n hn J hJ
  let p := CurvatureParameters.ofScore P c L n hL (zero_lt_one.trans_le hn) η hη0 hη1 J hJ
  let M := 2*(D*n^e)
  have hM : 1 ≤ M := one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_mul_of_one_le_of_one_le hD (one_le_pow₀ hn))
  have hbase : 0 ≤ D*n^e := by positivity
  have hb : ∀ k ≤ s,p.directionalJetBound k (D*n^e) := h n hn J hJ
  have hMotion : ∀ k ≤ s,p.connectionMotionDerivativeBound k M := by
    intro k hk
    exact p.connectionMotionDerivativeBound_ofPair k _ hbase (hb k hk)
  obtain ⟨R,hR⟩ := scoreConnection_regular_fixed P c L n hL (zero_lt_one.trans_le hn) η hη0 hη1 J hJ hrow
  change ∀ τ Q d m, Q.n=d+m → ∀ a : PrefixFactor, a.futureOrigin (p.connection τ) d m Q →
      ∀ w,absoluteChronological d m w → AbsoluteTimeLimit d m w Tstar →
      ∀ u : List ℤ,u.length  ≤  s → (∀ i∈u,i∈chartAxes d) → ∀ I,
        |p.normalizedTag Q d m w τ (u,a) I| ≤ C*n^(e*(s+1))
  intro τ Q d m hQ a ha w hw ht u hu haxes I
  have hjet (l : List ℤ) (hl : l.length ≤ s) (haxes : ∀ i∈l,i∈chartAxes d) :
      p.PrefixJetBound τ Q l M := by
    intro v hv I
    have hnd : d ≤ Q.n := by omega
    have hd := absoluteShiftDirections_valid d Q.n hnd l haxes
    have hpair := hb l.length hl Q.labels v hv τ (l.reverse.map (chartAxisDirection Q.n)) (by simp) hd
    exact ⟨p.directionalPair_curvatureJet_bound _ hbase Q.labels v τ _ hpair I,
      p.directionalPair_motionCurvatureJet_bound _ hbase Q.labels v τ _ hpair I⟩
  have hbound := hraw p R hR (fun g x y=>dist_mul_left g x y) τ Q d m hQ a ha w hw Tstar M hT hM ht hMotion hjet u hu haxes I
  have hpos := p.prefixScalar_pos Q d w τ a
  unfold CurvatureParameters.normalizedTag
  rw [Gr.smul_apply,smul_eq_mul,abs_mul,abs_inv,abs_of_nonneg hpos.le]
  change (p.prefixScalar Q d w τ a)⁻¹*|localDerivs u (absoluteTimeForm d m (a.pullback d).2) w I| ≤ _
  calc
    _ ≤ (p.prefixScalar Q d w τ a)⁻¹*(p.prefixScalar Q d w τ a*K*(M*max 1 Tstar)^(s+1)) :=
      mul_le_mul_of_nonneg_left hbound (by positivity)
    _=K*(M*max 1 Tstar)^(s+1) := by field_simp
    _=C*n^(e*(s+1)) := by
      rw [show M*max 1 Tstar=(2*D*max 1 Tstar)*n^e by unfold M; ring,mul_pow,←pow_mul]
      unfold C
      ring

end
end Novikov
