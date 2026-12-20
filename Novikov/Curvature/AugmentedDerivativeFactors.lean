module

public import Novikov.Curvature.NormalizedDerivatives
public import Novikov.PathShearDerivativeBounds

@[expose] public section

open MeasureTheory Set Filter Finset Novikov.PathCalculus
open scoped BigOperators ContDiff Topology

namespace Novikov

noncomputable section

namespace PathCalculus

open Function

def timeAxes (n m : ℕ) : Finset ℤ := Finset.Ico (n:ℤ) ((n+m:ℕ):ℤ)

def strictTimeChronological (n m : ℕ) (w : ℤ→ℝ) : Prop :=
  (∀ i∈timeAxes n m, 0 < w i) ∧
  (∀ i∈timeAxes n m, ∀ j∈timeAxes n m, i < j→w i < w j)

theorem strictTimeChronological.timeChronological {n m : ℕ} {w : ℤ→ℝ}
    (h : strictTimeChronological n m w) : absoluteTimeChronological n m w := by
  constructor
  · intro i hi hm
    exact (h.1 i (Finset.mem_Ico.mpr ⟨hi,hm⟩)).le
  · intro i j hi hij hj
    rcases lt_or_eq_of_le hij with hlt|rfl
    · exact (h.2 i (Finset.mem_Ico.mpr ⟨hi,hlt.trans hj⟩) j (Finset.mem_Ico.mpr ⟨hi.trans hij,hj⟩) hlt).le
    · exact le_rfl

theorem strictTime_update_eventually (n m : ℕ) (w : ℤ→ℝ) (hw : strictTimeChronological n m w) (k : ℤ) :
    ∀ᶠ t in 𝓝 (w k),strictTimeChronological n m (update w k t) := by
  have hc (i : ℤ) : Continuous (fun t : ℝ=>update w k t i) := by
    by_cases he : i=k
    · subst i; rw [show (fun t : ℝ=>update w k t k)=id from funext fun t=>update_self _ _ _]; exact continuous_id
    · simp only [update_of_ne he]; exact continuous_const
  have hp (i : ℤ) (hi : i∈timeAxes n m) : ∀ᶠ t in 𝓝 (w k),0 < update w k t i := by
    apply (isOpen_lt continuous_const (hc i)).mem_nhds
    simpa only [Set.mem_ofPred_eq,update_eq_self] using hw.1 i hi
  have hl (i j : ℤ) (hi : i∈timeAxes n m) (hj : j∈timeAxes n m) :
      ∀ᶠ t in 𝓝 (w k),i < j → update w k t i < update w k t j := by
    by_cases h : i < j
    · apply Filter.Eventually.mono _ (fun t ht _=>ht)
      apply (isOpen_lt (hc i) (hc j)).mem_nhds
      simpa only [Set.mem_ofPred_eq,update_eq_self] using hw.2 i hi j hj h
    · exact Filter.Eventually.of_forall fun _ he=>False.elim (h he)
  filter_upwards [(eventually_all_finset (timeAxes n m)).mpr hp,
    (eventually_all_finset (timeAxes n m)).mpr (fun i hi=>(eventually_all_finset (timeAxes n m)).mpr (fun j hj=>hl i j hi hj))] with t ht hu
  exact ⟨ht,hu⟩

theorem strictTime_derivs_congr (n m : ℕ) (f g : (ℤ→ℝ)→ℝ)
    (h : ∀ w,strictTimeChronological n m w → f w=g w) (l : List ℤ) :
    ∀ w,strictTimeChronological n m w → formCoordinateDerivs l f w=formCoordinateDerivs l g w := by
  induction l with
  | nil => exact h
  | cons i l ih =>
    intro w hw
    have he : (fun t=>formCoordinateDerivs l f (update w i t)) =ᶠ[𝓝 (w i)]
        (fun t=>formCoordinateDerivs l g (update w i t)) :=
      (strictTime_update_eventually n m w hw i).mono fun t ht=>ih _ ht
    exact he.deriv_eq

def perturbTime (n m : ℕ) (w : ℤ→ℝ) (ε : ℝ) (i : ℤ) : ℝ :=
  if i∈timeAxes n m then w i+ε*((i-(n:ℤ)+1:ℤ):ℝ) else w i

theorem perturbTime_zero (n m : ℕ) (w : ℤ→ℝ) : perturbTime n m w 0=w := by
  funext i; simp [perturbTime]

theorem perturbTime_strict (n m : ℕ) (w : ℤ→ℝ) (hw : absoluteTimeChronological n m w)
    (ε : ℝ) (hε : 0 < ε) : strictTimeChronological n m (perturbTime n m w ε) := by
  constructor
  · intro i hi
    have hi' := Finset.mem_Ico.mp hi
    have hpos : 0 < ((i-(n:ℤ)+1:ℤ):ℝ) := by exact_mod_cast (by omega : 0 < i-(n:ℤ)+1)
    simp only [perturbTime,hi,ite_true]
    exact add_pos_of_nonneg_of_pos (hw.1 _ hi'.1 hi'.2) (mul_pos hε hpos)
  · intro i hi j hj hij
    have hi' := Finset.mem_Ico.mp hi
    have hj' := Finset.mem_Ico.mp hj
    simp only [perturbTime,hi,hj,ite_true]
    exact add_lt_add_of_le_of_lt (hw.2 _ _ hi'.1 hij.le hj'.2)
      (mul_lt_mul_of_pos_left (by exact_mod_cast (by omega : i-(n:ℤ)+1 < j-(n:ℤ)+1)) hε)

theorem perturbTime_cd_continuous (n m : ℕ) (w : ℤ→ℝ) (f : (ℤ→ℝ)→ℝ) (hf : Gr.CD ∞ f) :
    Continuous (fun ε : ℝ=>f (perturbTime n m w ε)) := by
  apply (hf.contDiff_comp (γ:=perturbTime n m w) (timeAxes n m) w
    (fun ε i hi=>by simp [perturbTime,hi]) ?_).continuous
  intro i hi
  simp only [perturbTime,hi,ite_true]
  exact contDiff_const.add (contDiff_id.mul contDiff_const)

theorem timeChronological_derivs_congr (n m : ℕ) (f g : (ℤ→ℝ)→ℝ)
    (hf : Gr.CD ∞ f) (hg : Gr.CD ∞ g)
    (h : ∀ w,absoluteTimeChronological n m w → f w=g w) (l : List ℤ)
    (w : ℤ→ℝ) (hw : absoluteTimeChronological n m w) :
    formCoordinateDerivs l f w=formCoordinateDerivs l g w := by
  have hstrict := strictTime_derivs_congr n m f g (fun z hz=>h z hz.timeChronological) l
  have hfc := perturbTime_cd_continuous n m w _ (form_coordinate_derivs_smooth l f hf)
  have hgc := perturbTime_cd_continuous n m w _ (form_coordinate_derivs_smooth l g hg)
  have hpos : ∀ᶠ ε in 𝓝[>] (0:ℝ), 0 < ε := self_mem_nhdsWithin
  have heq : (fun ε=>formCoordinateDerivs l f (perturbTime n m w ε)) =ᶠ[𝓝[>] (0:ℝ)]
      (fun ε=>formCoordinateDerivs l g (perturbTime n m w ε)) :=
    hpos.mono (fun ε hε=>hstrict _ (perturbTime_strict n m w hw ε hε))
  have hlim := tendsto_nhds_unique_of_eventuallyEq (hfc.continuousAt.continuousWithinAt.tendsto)
    (hgc.continuousAt.continuousWithinAt.tendsto) heq
  simpa [perturbTime_zero] using hlim

end PathCalculus

namespace PathCalculus

open Function

theorem physicalCuts_update_absolute (n : ℕ) (w : ℤ→ℝ) (i j : ℤ) (t : ℝ) :
    physicalCuts n (update w i t) j = update (physicalCuts n w) (absoluteInsertReidx n i) t j := by
  change _ = update (physicalCuts n w) (if i < (n:ℤ) then i else i+1) t j
  by_cases hi : i < (n:ℤ)
  · rw [ite_eq_left hi]
    by_cases he : j=i
    · subst j; simp [physicalCuts,hi]
    · rw [update_of_ne he]
      by_cases hj : j < (n:ℤ)
      · simp [physicalCuts,hj,update_of_ne he]
      · by_cases hn : j=(n:ℤ)
        · simp [physicalCuts,hn]
        · simp [physicalCuts,hj,hn,update_of_ne (by omega : j-1≠i)]
  · rw [ite_eq_right hi]
    by_cases he : j=i+1
    · subst j
      simp [physicalCuts,show ¬(i+1 < (n:ℤ)) by omega,show i+1≠(n:ℤ) by omega]
    · rw [update_of_ne he]
      by_cases hj : j < (n:ℤ)
      · simp [physicalCuts,hj,update_of_ne (by omega : j≠i)]
      · by_cases hn : j=(n:ℤ)
        · simp [physicalCuts,hn]
        · simp [physicalCuts,hj,hn,update_of_ne (by omega : j-1≠i)]


def primitiveCutCoordinates (n d : ℕ) (w : ℤ→ℝ) : Fin d→ℝ :=
  absoluteShiftCoordinates n d (fun z=>z (-1)) w

def primitiveCutDirection (n d : ℕ) (i : ℤ) : Fin d→ℝ :=
  if i=(-1:ℤ) then cutMotion else chartAxisDirection d (absoluteInsertReidx n i)

theorem primitiveCutCoordinates_update (n d : ℕ) (i : ℤ) (w : ℤ→ℝ) (t : ℝ) :
    primitiveCutCoordinates n d (update w i t) =
      primitiveCutCoordinates n d w+(t-w i)•primitiveCutDirection n d i := by
  by_cases hi : i=(-1:ℤ)
  · subst i
    funext k
    simp only [primitiveCutCoordinates,absoluteShiftCoordinates,primitiveCutDirection,ite_true,Pi.add_apply,Pi.smul_apply,
      update_self,cutMotion,smul_eq_mul]
    rw [physicalCuts_update_minus_one n w t _ (by positivity)]
    ring
  · let j := absoluteInsertReidx n i
    have hproj : physicalCuts n w j=w i := by
      change physicalCuts n w (if i < (n:ℤ) then i else i+1)=w i
      by_cases h : i < (n:ℤ)
      · simp [h,physicalCuts]
      · rw [ite_eq_right h]
        simp [physicalCuts,show ¬(i+1 < (n:ℤ)) by omega,show i+1≠(n:ℤ) by omega]
    rw [show primitiveCutDirection n d i=chartAxisDirection d j from by simp [primitiveCutDirection,hi,j]]
    funext k
    simp only [primitiveCutCoordinates,absoluteShiftCoordinates,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    rw [physicalCuts_update_absolute,update_of_ne (Ne.symm hi)]
    by_cases hj : 0   ≤   j ∧ j < (d:ℤ)
    · let a : Fin d := ⟨j.toNat,by omega⟩
      have ha : (a.val:ℤ)=j := by dsimp [a]; omega
      rw [show chartAxisDirection d j=cutBasis a from by simp [chartAxisDirection,hj,a]]
      by_cases hk : k=a
      · subst k
        rw [ha,update_self,hproj]
        simp [cutBasis]
      · have hk' : (k.val:ℤ)≠j := by rw [←ha]; intro he; exact hk (Fin.ext (by exact_mod_cast he))
        rw [update_of_ne hk']
        simp [cutBasis,Pi.single_eq_of_ne hk]
    · rw [chartAxisDirection,dite_eq_right hj]
      have hk : (k.val:ℤ)≠j := fun he=>hj ⟨by rw [←he]; positivity,by rw [←he]; exact_mod_cast k.isLt⟩
      rw [update_of_ne hk]
      simp

theorem primitiveCutDirection_mem_or_zero (n d : ℕ) (i : ℤ) :
    primitiveCutDirection n d i ∈ Set.range (@chartMotionDirection d) ∨ primitiveCutDirection n d i=0 := by
  unfold primitiveCutDirection
  split_ifs with h
  · exact Or.inl ⟨Sum.inr (),rfl⟩
  · exact chartAxisDirection_mem_or_zero _ _

end PathCalculus

namespace PathCalculus

open Function

def primitiveAxes (n m : ℕ) : Finset ℤ := insert (-1) (chartAxes (n+m))

def primitiveEndpointMatrix (n r : ℕ) (i k : ℤ) : ℝ :=
  if i=(-1:ℤ) then if r=0 then 0 else prefixTimeDelta (((n+r:ℕ):ℤ)-1) k else prefixTimeDelta i k

theorem sum_prefixTimeDelta (S : Finset ℤ) (w : ℤ→ℝ) (i : ℤ) :
    (∑ k∈S,prefixTimeDelta i k*w k)=if i∈S then w i else 0 := by
  classical
  simp [prefixTimeDelta,ite_mul,Finset.sum_ite_eq]

theorem primitiveEndpointMatrix_coordinates (n r m : ℕ) (hr : r   ≤   m) (w : ℤ→ℝ) (i : ℤ)
    (hi : i∈primitiveAxes n m) :
    linearCoordinates (primitiveAxes n m) (primitiveEndpointMatrix n r) w i =
      update w (-1) (prefixTime n r w) i := by
  unfold linearCoordinates primitiveEndpointMatrix
  by_cases he : i=(-1:ℤ)
  · subst i
    simp only [ite_true,update_self]
    unfold prefixTime
    by_cases h : r=0
    · simp [h]
    · simp only [h,ite_false]
      rw [sum_prefixTimeDelta,ite_eq_left]
      exact Finset.mem_insert_of_mem (Finset.mem_Ico.mpr ⟨by omega,by omega⟩)
  · simp only [he,ite_false]
    rw [sum_prefixTimeDelta,ite_eq_left hi,update_of_ne he]

theorem primitiveEndpointMatrix_column_bound (n r m : ℕ) (j : ℤ) :
    ∑ i∈primitiveAxes n m,|primitiveEndpointMatrix n r i j|   ≤   2 := by
  have hnot : (-1:ℤ)∉chartAxes (n+m) := by simp [chartAxes]
  unfold primitiveAxes
  rw [Finset.sum_insert hnot]
  have h1 : |primitiveEndpointMatrix n r (-1) j|   ≤   1 := by
    unfold primitiveEndpointMatrix prefixTimeDelta
    split_ifs <;> norm_num
  have h2 : ∑ i∈chartAxes (n+m),|primitiveEndpointMatrix n r i j|   ≤   1 := by
    simp only [primitiveEndpointMatrix]
    calc
      _ = ∑ i∈chartAxes (n+m),|prefixTimeDelta i j| := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [ite_eq_right (show i≠(-1:ℤ) from fun he=>hnot (he ▸ hi))]
      _  ≤  _ := by
        simp only [prefixTimeDelta,abs_ite,abs_one,abs_zero]
        rw [Finset.sum_ite_eq']
        split_ifs <;> norm_num
  linarith

theorem primitiveCut_dependsOn (n m d : ℕ) (hd : d   ≤   n+m+1) (F : (Fin d→ℝ)→ℝ) :
    DependsOnAxes (primitiveAxes n m) (F ∘ primitiveCutCoordinates n d) := by
  intro v w hv
  change F (primitiveCutCoordinates n d v)=F (primitiveCutCoordinates n d w)
  congr 1
  funext i
  unfold primitiveCutCoordinates absoluteShiftCoordinates physicalCuts
  have h := hv (-1) (Finset.mem_insert_self _ _)
  dsimp only
  rw [h]
  split_ifs with hi he
  · rw [hv _ (Finset.mem_insert_of_mem (Finset.mem_Ico.mpr ⟨by omega,by omega⟩))]
  · rfl
  · rw [hv _ (Finset.mem_insert_of_mem (Finset.mem_Ico.mpr ⟨by omega,by omega⟩))]

theorem primitiveCut_smooth (n d : ℕ) (F : (Fin d→ℝ)→ℝ) (hf : ContDiff ℝ ∞ F) :
    Gr.CD ∞ (F ∘ primitiveCutCoordinates n d) := by
  intro S w
  have hcut (i : Fin d) : ContDiff ℝ ∞ (fun z : S→ℝ=>physicalCuts n (updateFinset w S z) i.val) := by
    unfold physicalCuts
    split_ifs
    · exact Gr.contDiff_updateFinset_apply _ _ _
    · exact contDiff_const
    · exact Gr.contDiff_updateFinset_apply _ _ _
  apply hf.comp
  apply contDiff_pi.mpr
  intro i
  exact (hcut i).sub (Gr.contDiff_updateFinset_apply _ _ _)

end PathCalculus

namespace PathCalculus

open Function

theorem primitiveCutCoordinates_at_time (n d : ℕ) (w : ℤ→ℝ) (t : ℝ) :
    primitiveCutCoordinates n d (update w (-1) t)=fun i=>physicalCuts n w i.val-t := by
  funext i
  unfold primitiveCutCoordinates absoluteShiftCoordinates
  dsimp only
  rw [physicalCuts_update_minus_one n w t _ (by positivity),update_self]

theorem primitiveCut_derivs_bound (n d : ℕ) (F : (Fin d→ℝ)→ℝ) (hf : ContDiff ℝ ∞ F)
    (s : ℕ) (B : ℝ) (hB : 0  ≤  B)
    (hjet : ∀ v : Fin d→ℝ,Monotone v→∀ l : List (Fin d→ℝ),l.length  ≤  s →
      (∀ x∈l,x∈Set.range (@chartMotionDirection d)) → |directionalJets l F v|  ≤  B)
    (w : ℤ→ℝ) (hw : Monotone (fun i : Fin d=>physicalCuts n w i.val))
    (l : List ℤ) (hl : l.length  ≤  s) :
    |formCoordinateDerivs l (F ∘ primitiveCutCoordinates n d) w|  ≤  B := by
  rw [formCoordinateDerivs_affineCutMap (primitiveCutCoordinates n d) (primitiveCutDirection n d)
    l.toFinset (fun i _=>primitiveCutCoordinates_update n d i) F hf l (fun i hi=>List.mem_toFinset.mpr hi)]
  have hlen : (l.reverse.map (primitiveCutDirection n d)).length  ≤  s := by simpa using hl
  have hmono : Monotone (primitiveCutCoordinates n d w) := by
    intro i j hij
    exact sub_le_sub_right (hw hij) _
  apply directionalJets_bound_or_zero _ _ _ B hB
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    exact primitiveCutDirection_mem_or_zero n d i
  · exact hjet _ hmono _ hlen

theorem primitiveEndpoint_evaluation (n m d r : ℕ) (hd : d  ≤  n+m+1) (hr : r  ≤  m) (F : (Fin d→ℝ)→ℝ)
    (w : ℤ→ℝ) :
    F (absoluteShiftCoordinates n d (prefixTime n r) w) =
      (F ∘ primitiveCutCoordinates n d) (linearCoordinates (primitiveAxes n m) (primitiveEndpointMatrix n r) w) := by
  rw [primitiveCut_dependsOn n m d hd F _ (update w (-1) (prefixTime n r w))
    (fun i hi=>primitiveEndpointMatrix_coordinates n r m hr w i hi)]
  rw [Function.comp_apply,primitiveCutCoordinates_at_time]
  rfl

theorem primitiveEndpoint_interval (n m d r : ℕ) (hd : d  ≤  n+m+1) (hr : r  ≤  m) (F : (Fin d→ℝ)→ℝ)
    (w : ℤ→ℝ) :
    (∫ t in (0:ℝ)..prefixTime n r w,F (fun i=>physicalCuts n w i.val-t)) =
      timeIntegral (-1) (F ∘ primitiveCutCoordinates n d)
        (linearCoordinates (primitiveAxes n m) (primitiveEndpointMatrix n r) w) := by
  have hdep := (primitiveCut_dependsOn n m d hd F).timeIntegral
    (show (-1:ℤ)∈primitiveAxes n m from Finset.mem_insert_self _ _)
  rw [hdep _ (update w (-1) (prefixTime n r w)) (fun i hi=>primitiveEndpointMatrix_coordinates n r m hr w i hi)]
  unfold timeIntegral
  rw [update_self]
  apply intervalIntegral.integral_congr
  intro t ht
  simp only [update_idem,Function.comp_apply,primitiveCutCoordinates_at_time]

theorem primitiveEndpoint_smooth (n m d r : ℕ) (hd : d  ≤  n+m+1) (hr : r  ≤  m)
    (F : (Fin d→ℝ)→ℝ) (hf : ContDiff ℝ ∞ F) :
    Gr.CD ∞ (fun w=>F (absoluteShiftCoordinates n d (prefixTime n r) w)) ∧
    Gr.CD ∞ (fun w=>∫ t in (0:ℝ)..prefixTime n r w,F (fun i=>physicalCuts n w i.val-t)) := by
  let f := F ∘ primitiveCutCoordinates n d
  have hcd : Gr.CD ∞ f := primitiveCut_smooth n d F hf
  have hdep : DependsOnAxes (primitiveAxes n m) f := primitiveCut_dependsOn n m d hd F
  constructor
  · simp_rw [primitiveEndpoint_evaluation n m d r hd hr F]
    exact linearCoordinates_smooth _ _ _ f hcd hdep
  · simp_rw [primitiveEndpoint_interval n m d r hd hr F]
    exact linearCoordinates_smooth _ _ _ _ (cd_timeIntegral _ hcd) (hdep.timeIntegral (Finset.mem_insert_self _ _))

end PathCalculus

namespace PathCalculus

open Function

theorem primitiveEndpoint_jetBounds (n m d r : ℕ) (hd : d  ≤  n+m+1) (hr : r  ≤  m)
    (F : (Fin d→ℝ)→ℝ) (hf : ContDiff ℝ ∞ F)
    (s : ℕ) (B : ℝ) (hB : 0  ≤  B)
    (hjet : ∀ v : Fin d→ℝ,Monotone v→∀ l : List (Fin d→ℝ),l.length  ≤  s →
      (∀ x∈l,x∈Set.range (@chartMotionDirection d)) → |directionalJets l F v|  ≤  B)
    (w : ℤ→ℝ) (hw : absoluteChronological n m w) (T : ℝ) (hT : 0  ≤  T)
    (ht : AbsoluteTimeLimit n m w T)
    (l : List ℤ) (hl : l.length  ≤  s) :
    |formCoordinateDerivs l (fun z=>F (absoluteShiftCoordinates n d (prefixTime n r) z)) w|  ≤  (2:ℝ)^l.length*B ∧
    |formCoordinateDerivs l (fun z=>∫ t in (0:ℝ)..prefixTime n r z,F (fun i=>physicalCuts n z i.val-t)) w|
       ≤  (2:ℝ)^l.length*(B*max 1 T) := by
  let S := primitiveAxes n m
  let a := primitiveEndpointMatrix n r
  let f := F ∘ primitiveCutCoordinates n d
  let z := update w (-1) (prefixTime n r w)
  have hcd : Gr.CD ∞ f := primitiveCut_smooth n d F hf
  have hdep : DependsOnAxes S f := primitiveCut_dependsOn n m d hd F
  have hj : (-1:ℤ)∈S := Finset.mem_insert_self _ _
  have hdepI := hdep.timeIntegral hj
  have he : ∀ i∈S,linearCoordinates S a w i=z i := fun i hi=>primitiveEndpointMatrix_coordinates n r m hr w i hi
  have hmono (t : ℝ) : Monotone (fun i : Fin d=>physicalCuts n (update w (-1) t) i.val) := by
    intro i j hij
    dsimp only
    rw [physicalCuts_update_minus_one n w t (i.val:ℤ) (by positivity),physicalCuts_update_minus_one n w t (j.val:ℤ) (by positivity)]
    exact normalizedPhysicalCuts_mono n m d hd w hw hij
  have hbase (q : List ℤ) (hq : q.length  ≤  s) (t : ℝ) :
      |formCoordinateDerivs q f (update w (-1) t)| ≤ B :=
    primitiveCut_derivs_bound n d F hf s B hB hjet (update w (-1) t) (hmono t) q hq
  constructor
  · simp_rw [primitiveEndpoint_evaluation n m d r hd hr F]
    apply linearCoordinates_derivs_column_bound S S a 2 (by norm_num)
      (fun j hj=>primitiveEndpointMatrix_column_bound n r m j) f hcd hdep w l B hB
    intro q hq
    rw [formCoordinateDerivs_dependsOn S q f hdep _ z he]
    exact hbase q (hq ▸ hl) _
  · simp_rw [primitiveEndpoint_interval n m d r hd hr F]
    apply linearCoordinates_derivs_column_bound S S a 2 (by norm_num)
      (fun j hj=>primitiveEndpointMatrix_column_bound n r m j) (timeIntegral (-1) f)
      (cd_timeIntegral _ hcd) hdepI w l _ (by positivity)
    intro q hq
    rw [formCoordinateDerivs_dependsOn S q (timeIntegral (-1) f) hdepI _ z he]
    have hz : z (-1)=prefixTime n r w := update_self _ _ _
    apply formCoordinateDerivs_timeIntegral_bound (-1) q f hcd z
      (by rw [hz]; exact normalizedPrefixTime_nonneg n m r hr w hw)
      T B (by rw [hz]; exact normalizedPrefixTime_le n m r hr w T hT ht) hB
    intro j hj t ht
    rw [show update z (-1) t=update w (-1) t by simp [z]]
    exact hbase j (hj.trans (hq ▸ hl)) t

theorem primitiveSegment_jetBounds (n m d r : ℕ) (hd : d  ≤  n+m+1) (hr : r < m)
    (F : (Fin d→ℝ)→ℝ) (hf : ContDiff ℝ ∞ F)
    (s : ℕ) (B : ℝ) (hB : 0  ≤  B)
    (hjet : ∀ v : Fin d→ℝ,Monotone v→∀ l : List (Fin d→ℝ),l.length  ≤  s →
      (∀ x∈l,x∈Set.range (@chartMotionDirection d)) → |directionalJets l F v|  ≤  B)
    (w : ℤ→ℝ) (hw : absoluteChronological n m w) (T : ℝ) (hT : 0  ≤  T)
    (ht : AbsoluteTimeLimit n m w T) (l : List ℤ) (hl : l.length  ≤  s) :
    Gr.CD ∞ (fun w=>∫ t in prefixTime n r w..prefixTime n (r+1) w,F (fun i=>physicalCuts n w i.val-t)) ∧
    |formCoordinateDerivs l (fun z=>∫ t in prefixTime n r z..prefixTime n (r+1) z,F (fun i=>physicalCuts n z i.val-t)) w|
       ≤  (2:ℝ)^(l.length+1)*(B*max 1 T) := by
  let a (z : ℤ→ℝ) := ∫ t in (0:ℝ)..prefixTime n r z,F (fun i=>physicalCuts n z i.val-t)
  let b (z : ℤ→ℝ) := ∫ t in (0:ℝ)..prefixTime n (r+1) z,F (fun i=>physicalCuts n z i.val-t)
  have hcdA : Gr.CD ∞ a := (primitiveEndpoint_smooth n m d r hd hr.le F hf).2
  have hcdB : Gr.CD ∞ b := (primitiveEndpoint_smooth n m d (r+1) hd (by omega) F hf).2
  have he : (fun z=>∫ t in prefixTime n r z..prefixTime n (r+1) z,F (fun i=>physicalCuts n z i.val-t))=fun z=>b z-a z := by
    funext z
    have hc : Continuous (fun t : ℝ=>F (fun i=>physicalCuts n z i.val-t)) :=
      hf.continuous.comp (continuous_pi fun _=>continuous_const.sub continuous_id)
    have hh := intervalIntegral.integral_add_adjacent_intervals (μ:=volume) (hc.intervalIntegrable 0 (prefixTime n r z))
      (hc.intervalIntegrable (prefixTime n r z) (prefixTime n (r+1) z))
    change a z+_=b z at hh
    linarith
  rw [he]
  refine ⟨hcdB.sub hcdA,?_⟩
  have ha := (primitiveEndpoint_jetBounds n m d r hd hr.le F hf s B hB hjet w hw T hT ht l hl).2
  have hb := (primitiveEndpoint_jetBounds n m d (r+1) hd (by omega) F hf s B hB hjet w hw T hT ht l hl).2
  rw [show (fun z=>b z-a z)=fun z=>b z+(-1:ℝ)*a z by funext z; ring,
    coordinateDerivatives_add _ _ _ hcdB ((Gr.CD.const _).mul hcdA),coordinateDerivatives_const_mul]
  have habs := abs_add_le (formCoordinateDerivs l b w) ((-1:ℝ)*formCoordinateDerivs l a w)
  rw [abs_mul,abs_neg,abs_one,one_mul] at habs
  exact habs.trans ((add_le_add hb ha).trans_eq (by rw [pow_succ]; ring))

end PathCalculus

namespace CurvatureParameters

variable {G : Type*} [Group G] [PseudoMetricSpace G] [DecidableEq G]

def AugmentedJetBound (p : CurvatureParameters G) (τ : Set.Icc (0:ℝ) 1) (q : TraceChart G) (s : ℕ) (B : ℝ) : Prop :=
  ∀ v : Fin q.n→ℝ,Monotone v → ∀ l : List (Fin q.n→ℝ),l.length ≤ s →
    (∀ x∈l,x∈Set.range (@chartMotionDirection q.n)) → ∀ I : Finset ℤ,
    |directionalJets l (fun z=>Gr.d ((p.connection τ).form q.n q.labels) (cutCoordinates z) I) v| ≤ B ∧
    |directionalJets l (fun z=>-(Gr.interior (chartAxes q.n) (Gr.d ((p.connection τ).form q.n q.labels) (cutCoordinates z))) I) v| ≤ B ∧
    |directionalJets l (fun z=>-(Gr.interior (chartAxes q.n) ((p.connection τ).form q.n q.labels (cutCoordinates z))) I) v| ≤ B

theorem motionRate_eq_interior (p : CurvatureParameters G) (τ : Set.Icc (0:ℝ) 1) {d : ℕ}
    (b : Fin (d+1)→G) (v : Fin d→ℝ) :
    p.motionRate b v τ=-(Gr.interior (chartAxes d) ((p.connection τ).form d b (cutCoordinates v))) ∅ := by
  unfold motionRate
  change -(∑ i,p.theta b v τ i)=-(Gr.interior (chartAxes d) (Gr.oneForm (p.coeff τ d b (cutCoordinates v)))) ∅
  rw [Gr.interior_oneForm,Gr.scalar_apply,ite_eq_left rfl,axes_range,
    Finset.sum_image (fun _ _ _ _ h=>Fin.ext (by exact_mod_cast h))]
  simp_rw [p.coeff_cutCoordinates τ b v]

end CurvatureParameters

namespace CurvatureParameters

variable {G : Type*} [Group G] [PseudoMetricSpace G] [DecidableEq G]

theorem augmentedOmegaBeta_derivs (p : CurvatureParameters G) (τ : Set.Icc (0:ℝ) 1)
    (q : TraceChart G) (n m : ℕ) (hq : q.n=n+m) (r : ℕ) (hr : r ≤ m) (w : ℤ→ℝ)
    (hw : absoluteChronological n m w) (T B : ℝ) (hT : 0 ≤ T) (hB : 0 ≤ B) (ht : AbsoluteTimeLimit n m w T)
    (s : ℕ) (hjet : p.AugmentedJetBound τ q s B) (l : List ℤ) (hl : l.length ≤ s) :
    (∀ I : Finset ℤ, Gr.CD ∞ (fun z=>p.absoluteOmega q.labels (fun j=>physicalCuts n z j.val) τ (prefixTime n r z) I) ∧
      |formCoordinateDerivs l (fun z=>p.absoluteOmega q.labels (fun j=>physicalCuts n z j.val) τ (prefixTime n r z) I) w| ≤ (2:ℝ)^l.length*B) ∧
    (∀ i : ℤ, Gr.CD ∞ (fun z=>p.absoluteBeta q.labels (fun j=>physicalCuts n z j.val) τ (prefixTime n r z) i) ∧
      |formCoordinateDerivs l (fun z=>p.absoluteBeta q.labels (fun j=>physicalCuts n z j.val) τ (prefixTime n r z) i) w| ≤ (2:ℝ)^l.length*B) := by
  let d := q.n
  have hd : d ≤ n+m+1 := by dsimp [d]; omega
  constructor
  · intro I
    let F (v : ℤ→ℝ) := Gr.d ((p.connection τ).form d q.labels) v I
    have hF : Gr.CD ∞ F := (Gr.GCD.d (fun J=>p.form_coefficient_smooth τ d q.labels J) (by simp)) I
    let f := fun v : Fin d→ℝ=>F (cutCoordinates v)
    have hf : ContDiff ℝ ∞ f := formCoordinateDerivs_cut_smooth [] _ hF
    simp_rw [p.absoluteOmega_shift_eq τ q.labels n (prefixTime n r)]
    exact ⟨(primitiveEndpoint_smooth n m d r hd hr f hf).1,
      (primitiveEndpoint_jetBounds n m d r hd hr f hf s B hB (fun v hv l hl hd=>(hjet v hv l hl hd I).1) w hw T hT ht l hl).1⟩
  · intro i
    let F (v : ℤ→ℝ) := -(Gr.interior (chartAxes d) (Gr.d ((p.connection τ).form d q.labels) v)) {i}
    have hF : Gr.CD ∞ F := localForm_interior_smooth _ _ (Gr.GCD.d (fun J=>p.form_coefficient_smooth τ d q.labels J) (by simp)) _
    let f := fun v : Fin d→ℝ=>F (cutCoordinates v)
    have hf : ContDiff ℝ ∞ f := formCoordinateDerivs_cut_smooth [] _ hF
    unfold absoluteBeta
    simp_rw [p.absoluteOmega_shift_eq τ q.labels n (prefixTime n r)]
    exact ⟨(primitiveEndpoint_smooth n m d r hd hr f hf).1,
      (primitiveEndpoint_jetBounds n m d r hd hr f hf s B hB (fun v hv l hl hd=>(hjet v hv l hl hd {i}).2.1) w hw T hT ht l hl).1⟩

end CurvatureParameters

namespace CurvatureParameters

variable {G : Type*} [Group G] [PseudoMetricSpace G] [DecidableEq G]

theorem augmentedCurvatureForm_derivs (p : CurvatureParameters G) (τ : Set.Icc (0:ℝ) 1)
    (q : TraceChart G) (n m : ℕ) (hq : q.n=n+m) (r : ℕ) (hr : r ≤ m) (w : ℤ→ℝ)
    (hw : absoluteChronological n m w) (T B : ℝ) (hT : 0 ≤ T) (hB : 0 ≤ B) (ht : AbsoluteTimeLimit n m w T)
    (s : ℕ) (hjet : p.AugmentedJetBound τ q s B) (l : List ℤ) (hl : l.length ≤ s) (I : Finset ℤ) :
    Gr.CD ∞ (fun z=>p.prefixCurvatureForm q n r z τ I) ∧
    |formCoordinateDerivs l (fun z=>p.prefixCurvatureForm q n r z τ I) w| ≤ (2:ℝ)^(l.length+1)*B := by
  let Ω (z : ℤ→ℝ) := p.absoluteOmega q.labels (fun j=>physicalCuts n z j.val) τ (prefixTime n r z)
  let β (z : ℤ→ℝ) (i : ℤ) := p.absoluteBeta q.labels (fun j=>physicalCuts n z j.val) τ (prefixTime n r z) i
  have hpair := p.augmentedOmegaBeta_derivs τ q n m hq r hr w hw T B hT hB ht s hjet l hl
  let D := (2:ℝ)^l.length*B
  have hD : 0 ≤ D := by unfold D; positivity
  have hOmitΩ (J : Finset ℤ) :
      Gr.CD ∞ (fun z=>Gr.omitAxis n (Ω z) J) ∧ |formCoordinateDerivs l (fun z=>Gr.omitAxis n (Ω z) J) w| ≤ D := by
    by_cases hJ : (n:ℤ)∈J
    · simp only [Gr.omitAxis_apply,hJ,ite_true,formCoordinateDerivs_zero,abs_zero]
      exact ⟨Gr.CD.const 0,hD⟩
    · simpa only [Gr.omitAxis_apply,hJ,ite_false,Ω] using hpair.1 J
  have hOmitβ (J : Finset ℤ) :
      Gr.CD ∞ (fun z=>Gr.omitAxis n (Gr.oneForm (β z)) J) ∧
        |formCoordinateDerivs l (fun z=>Gr.omitAxis n (Gr.oneForm (β z)) J) w| ≤ D := by
    by_cases hn : (n:ℤ)∈J
    · simp only [Gr.omitAxis_apply,hn,ite_true,formCoordinateDerivs_zero,abs_zero]
      exact ⟨Gr.CD.const 0,hD⟩
    · simp only [Gr.omitAxis_apply,hn,ite_false]
      by_cases hJ : J.card=1
      · obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp hJ
        simpa only [Gr.oneForm_singleton,β] using hpair.2 i
      · simp only [Gr.oneForm_of_card_ne _ hJ,formCoordinateDerivs_zero,abs_zero]
        exact ⟨Gr.CD.const 0,hD⟩
  have htimed : Gr.CD ∞ (fun z=>(if r=0 then (0:Gr ℝ) else Gr.dv ((n+r:ℕ):ℤ)*Gr.omitAxis n (Gr.oneForm (β z))) I) ∧
      |formCoordinateDerivs l (fun z=>(if r=0 then (0:Gr ℝ) else Gr.dv ((n+r:ℕ):ℤ)*Gr.omitAxis n (Gr.oneForm (β z))) I) w| ≤ D := by
    by_cases h0 : r=0
    · simp only [h0,ite_true,Gr.zero_apply,formCoordinateDerivs_zero,abs_zero]
      exact ⟨Gr.CD.const 0,hD⟩
    · simp only [h0,ite_false,Gr.dv_mul_apply]
      by_cases hi : ((n+r:ℕ):ℤ)∈I
      · simp only [hi,ite_true,zsmul_eq_mul]
        constructor
        · exact (Gr.CD.const _).mul (hOmitβ _).1
        · rw [coordinateDerivatives_const_mul,abs_mul]
          simpa using (hOmitβ (I.erase ((n+r:ℕ):ℤ))).2
      · simp only [hi,ite_false,formCoordinateDerivs_zero,abs_zero]
        exact ⟨Gr.CD.const 0,hD⟩
  constructor
  · change Gr.CD ∞ (fun z=>Gr.omitAxis n (Ω z) I+
      (if r=0 then (0:Gr ℝ) else Gr.dv ((n+r:ℕ):ℤ)*Gr.omitAxis n (Gr.oneForm (β z))) I)
    exact (hOmitΩ I).1.add htimed.1
  · change |formCoordinateDerivs l (fun z=>Gr.omitAxis n (Ω z) I+
    (if r=0 then (0:Gr ℝ) else Gr.dv ((n+r:ℕ):ℤ)*Gr.omitAxis n (Gr.oneForm (β z))) I) w| ≤ _
    rw [coordinateDerivatives_add _ _ _ (hOmitΩ I).1 htimed.1]
    exact (abs_add_le _ _).trans ((add_le_add (hOmitΩ I).2 htimed.2).trans_eq (by unfold D; rw [pow_succ]; ring))

end CurvatureParameters

namespace CurvatureParameters

variable {G : Type*} [Group G] [PseudoMetricSpace G] [DecidableEq G]

theorem augmentedIntegratedForm_derivs (p : CurvatureParameters G) (τ : Set.Icc (0:ℝ) 1)
    (q : TraceChart G) (n m : ℕ) (hq : q.n=n+m) (r : ℕ) (hr : r < m) (w : ℤ→ℝ)
    (hw : absoluteChronological n m w) (T B : ℝ) (hT : 0 ≤ T) (hB : 0 ≤ B) (ht : AbsoluteTimeLimit n m w T)
    (s : ℕ) (hjet : p.AugmentedJetBound τ q s B) (l : List ℤ) (hl : l.length ≤ s) (I : Finset ℤ) :
    Gr.CD ∞ (fun z=>p.prefixIntegratedForm q n r z τ I) ∧
    |formCoordinateDerivs l (fun z=>p.prefixIntegratedForm q n r z τ I) w| ≤ (2:ℝ)^(l.length+1)*(B*max 1 T) := by
  let d := q.n
  have hd : d ≤ n+m+1 := by dsimp [d]; omega
  unfold prefixIntegratedForm
  simp only [Gr.omitAxis_apply]
  by_cases hi : (n:ℤ)∈I
  · simp only [hi,ite_true,formCoordinateDerivs_zero,abs_zero]
    exact ⟨Gr.CD.const 0,by positivity⟩
  · simp only [hi,ite_false]
    by_cases hI : I.card=1
    · obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp hI
      simp only [absoluteIntegratedBeta,Gr.oneForm_singleton]
      let F (v : ℤ→ℝ) := -(Gr.interior (chartAxes d) (Gr.d ((p.connection τ).form d q.labels) v)) {i}
      have hF : Gr.CD ∞ F := localForm_interior_smooth _ _ (Gr.GCD.d (fun J=>p.form_coefficient_smooth τ d q.labels J) (by simp)) _
      let f := fun v : Fin d→ℝ=>F (cutCoordinates v)
      have hf : ContDiff ℝ ∞ f := formCoordinateDerivs_cut_smooth [] _ hF
      have he : (fun z=>∫ t in prefixTime n r z..prefixTime n (r+1) z,
        p.absoluteBeta q.labels (fun j=>physicalCuts n z j.val) τ t i)=
          fun z=>∫ t in prefixTime n r z..prefixTime n (r+1) z,f (fun j=>physicalCuts n z j.val-t) := by
        funext z
        apply intervalIntegral.integral_congr
        intro t ht'
        unfold absoluteBeta
        dsimp only
        rw [p.absoluteOmega_shift_eq τ q.labels n (fun _=>t) z]
        rfl
      rw [he]
      exact primitiveSegment_jetBounds n m d r hd hr f hf s B hB (fun v hv l hl hd=>(hjet v hv l hl hd {i}).2.1) w hw T hT ht l hl
    · simp only [absoluteIntegratedBeta,Gr.oneForm_of_card_ne _ hI,formCoordinateDerivs_zero,abs_zero]
      exact ⟨Gr.CD.const 0,by positivity⟩

theorem augmentedNormalizedPosition_derivs (p : CurvatureParameters G) (τ : Set.Icc (0:ℝ) 1)
    (q : TraceChart G) (n m : ℕ) (hq : q.n=n+m) (r k : ℕ) (hr : r ≤ m) (hr' : k=1 → r < m) (w : ℤ→ℝ)
    (hw : absoluteChronological n m w) (T B : ℝ) (hT : 0 ≤ T) (hB : 1 ≤ B) (ht : AbsoluteTimeLimit n m w T)
    (s : ℕ) (hjet : p.AugmentedJetBound τ q s B) (l : List ℤ) (hl : l.length ≤ s) (I : Finset ℤ) :
    Gr.CD ∞ (fun z=>p.normalizedPosition q n z τ (r,k) I) ∧
    |formCoordinateDerivs l (fun z=>p.normalizedPosition q n z τ (r,k) I) w| ≤ (2:ℝ)^(l.length+1)*(B*max 1 T) := by
  unfold normalizedPosition
  by_cases hk : k=2
  · simp only [hk,ite_true]
    obtain ⟨hs,hb⟩ := p.augmentedCurvatureForm_derivs τ q n m hq r hr w hw T B hT (zero_le_one.trans hB) ht s hjet l hl I
    exact ⟨hs,hb.trans (by rw [←mul_assoc]; exact le_mul_of_one_le_right (by positivity) (le_max_left _ _))⟩
  · simp only [hk,ite_false]
    by_cases hk1 : k=1
    · simp only [hk1,ite_true]
      exact p.augmentedIntegratedForm_derivs τ q n m hq r (hr' hk1) w hw T B hT (zero_le_one.trans hB) ht s hjet l hl I
    · simp only [hk1,ite_false]
      refine ⟨Gr.CD.const _,?_⟩
      cases l with
      | nil =>
        simp only [formCoordinateDerivs,Gr.one_apply,List.length_nil,zero_add,pow_one]
        split_ifs <;> simp <;> nlinarith [le_max_left 1 T]
      | cons i l =>
        have hdep : DependsOnAxes ∅ (fun _ : ℤ→ℝ=>(1:Gr ℝ) I) := by intro x y hxy; rfl
        rw [formCoordinateDerivs_zero_outside _ _ _ hdep ⟨i,by simp,by simp⟩,abs_zero]
        positivity

end CurvatureParameters

end
end Novikov
