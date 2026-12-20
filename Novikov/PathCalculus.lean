module

public import NovikovDefinitions.PathOperators

public import NovikovDefinitions.Curvature

public import NovikovDefinitions.GrCalculus

public import Novikov.PathCore
public import Novikov.Exterior

@[expose] public section

noncomputable section

open scoped NNReal

namespace Novikov.Gr
variable {A : Type*} [Ring A]

theorem ins_apply (i : ℤ) (f : Gr A) (I : Finset ℤ) :
    ins i f I = if i ∈ I then 0 else
      (-1:ℤ)^((insert i I).filter (· < i)).card • f (insert i I) := rfl

theorem omitAxis_apply (i : ℤ) (f : Gr A) (I : Finset ℤ) :
    omitAxis i f I = if i ∈ I then 0 else f I := rfl

theorem ins_dv_mul (i : ℤ) (f : Gr A) : ins i (dv i * f) = omitAxis i f := by
  ext I
  rw [ins_apply,omitAxis_apply]
  split
  · rfl
  next h =>
    rw [dv_mul_apply,ite_eq_left (Finset.mem_insert_self _ _),Finset.erase_insert h,
      smul_smul,← pow_add,Even.neg_one_pow ⟨_,rfl⟩,one_smul]

theorem dv_mul_ins (i : ℤ) (f : Gr A) : dv i * ins i f = f - omitAxis i f := by
  ext I
  rw [dv_mul_apply,sub_apply,omitAxis_apply]
  split
  next h =>
    rw [ins_apply,ite_eq_right (Finset.notMem_erase _ _),Finset.insert_erase h,smul_smul,
      ← pow_add,Even.neg_one_pow ⟨_,rfl⟩,one_smul,sub_zero]
  rw [sub_self]

theorem omitAxis_mul (i : ℤ) (f g : Gr A) :
    omitAxis i (f*g) = omitAxis i f * omitAxis i g := by
  ext I
  rw [omitAxis_apply]
  split
  next h =>
    rw [mul_apply]
    symm
    refine Finset.sum_eq_zero fun J _ => ?_
    by_cases hi : i ∈ J
    · rw [omitAxis_apply,ite_eq_left hi,zero_mul,smul_zero]
    rw [omitAxis_apply _ g,ite_eq_left (Finset.mem_sdiff.mpr ⟨h,hi⟩),mul_zero,smul_zero]
  next h =>
    exact mul_congr (fun J hj => (ite_eq_right (fun a => h (hj a))).symm)
      (fun J hj => (ite_eq_right (fun a => h (hj a))).symm)

theorem omitAxis_ins (i : ℤ) (f : Gr A) : omitAxis i (ins i f) = ins i f := by
  ext I
  simp only [omitAxis_apply,ins_apply]
  split <;> rfl

theorem omitAxis_bar (i : ℤ) (f : Gr A) : omitAxis i (bar f) = bar (omitAxis i f) := by
  ext I
  simp only [omitAxis_apply,bar_apply]
  split <;> simp

theorem ins_omitAxis (i : ℤ) (f : Gr A) : ins i (omitAxis i f) = 0 := by
  ext I
  simp [ins_apply,omitAxis_apply]

theorem ins_mul (i : ℤ) (f g : Gr A) : ins i (f*g) = ins i f * g + bar f * ins i g := by
  have h : f*g = omitAxis i (f*g) + dv i * (ins i f * g + bar (omitAxis i f) * ins i g) := by
    rw [omitAxis_mul,mul_add,← mul_assoc,dv_mul_ins,← mul_assoc (dv i) (bar _),dv_mul,
      bar_bar,mul_assoc,dv_mul_ins]
    noncomm_ring
  rw [h,map_add,ins_omitAxis,zero_add,ins_dv_mul]
  have he : omitAxis i f = f - dv i * ins i f := by rw [dv_mul_ins]; abel
  have hg : omitAxis i g = g - dv i * ins i g := by rw [dv_mul_ins]; abel
  have hx : omitAxis i (omitAxis i f) = omitAxis i f := by
    ext I; simp only [omitAxis_apply]; split <;> rfl
  have hadd (a b : Gr A) : omitAxis i (a+b) = omitAxis i a + omitAxis i b := by
    ext I; simp only [omitAxis_apply,add_apply]; split <;> simp
  rw [hadd,omitAxis_mul,omitAxis_mul,omitAxis_ins,omitAxis_ins,omitAxis_bar,hx,he,hg,
    map_sub,map_mul,bar_dv,neg_mul,dv_mul i (bar (ins i f)),bar_bar]
  noncomm_ring

end Novikov.Gr

namespace Novikov.Gr
variable {A : Type*} [Ring A]

theorem ins_scalar (i : ℤ) (a : A) : ins i (scalar a) = 0 := by
  ext I
  simp [ins_apply,scalar_apply]

theorem ins_dv (i j : ℤ) : ins i (dv j : Gr A) = if i = j then 1 else 0 := by
  ext I
  by_cases he : I = ∅
  · subst I; split <;> simp_all [ins_apply,dv_apply,one_apply,Finset.filter_singleton]
  have hz : insert i I ≠ {j} ∨ i ∈ I := by
    by_cases hi : i ∈ I
    · exact .inr hi
    left
    intro h
    have hc := congrArg Finset.card h
    rw [Finset.card_insert_of_notMem hi,Finset.card_singleton] at hc
    exact he (Finset.card_eq_zero.mp (by omega))
  rw [ins_apply,dv_apply]
  rcases hz with hz|hz
  · rw [ite_eq_right hz,smul_zero]
    split <;> split <;> simp [one_apply,he]
  rw [ite_eq_left hz]
  split <;> simp [one_apply,he]

theorem interior_apply (S : Finset ℤ) (f : Gr A) : interior S f = ∑ i ∈ S, ins i f := by
  simp [interior]

theorem interior_mul (S : Finset ℤ) (f g : Gr A) :
    interior S (f*g) = interior S f * g + bar f * interior S g := by
  simp only [interior_apply,ins_mul,Finset.sum_add_distrib,Finset.sum_mul,Finset.mul_sum]

@[simp] theorem interior_scalar (S : Finset ℤ) (a : A) : interior S (scalar a) = 0 := by
  simp [interior_apply,ins_scalar]

@[simp] theorem interior_one (S : Finset ℤ) : interior S (1:Gr A) = 0 := by
  rw [one_eq_scalar,interior_scalar]

theorem interior_dv (S : Finset ℤ) (i : ℤ) :
    interior S (dv i : Gr A) = if i ∈ S then 1 else 0 := by
  simp [interior_apply,ins_dv]

theorem interior_oneForm (S : Finset ℤ) (c : ℤ → A) :
    interior S (oneForm c) = scalar (∑ i ∈ S, c i) := by
  have h (i : ℤ) : ins i (oneForm c) = scalar (c i) := by
    ext I
    by_cases he : I = ∅
    · subst I; simp [ins_apply,oneForm_apply,scalar_apply,Finset.filter_singleton]
    rw [scalar_apply,ite_eq_right he,ins_apply]
    split
    · rfl
    next hi =>
      rw [oneForm_of_card_ne _ (by rw [Finset.card_insert_of_notMem hi]
                                   have := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr he)
                                   omega),smul_zero]
  rw [interior_apply]
  simp only [h]
  ext I
  simp only [sum_apply,scalar_apply]
  split <;> simp_all

end Novikov.Gr

namespace Novikov.Gr
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
variable {f : (ℤ → ℝ) → Gr A}

theorem gpd_interior (hf : GCD 1 f) (S : Finset ℤ) (i : ℤ) (v : ℤ → ℝ) :
    gpd i (fun w => interior S (f w)) v = interior S (gpd i f v) := by
  ext I
  simp only [interior_apply,gpd_apply,sum_apply]
  have hs (j : ℤ) (_ : j ∈ S) : CD 1 (fun x => ins j (f x) I) := by
    simp only [ins_apply]
    by_cases hj : j ∈ I
    · simp only [hj,ite_true]; exact CD.const _
    simp only [hj,ite_false]
    exact (hf _).zsmul _
  rw [pd_sum hs]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [ins_apply,gpd_apply]
  by_cases hj : j ∈ I
  · simp [hj,pd_const]
  simp only [hj,ite_false,pd_zsmul _ (hf _)]

theorem cartan (hf : GCD 1 f) (S : Finset ℤ) (v : ℤ → ℝ) :
    interior S (d f v) + d (fun w => interior S (f w)) v = ∑ i ∈ S, gpd i f v := by
  ext I
  let J := I ∪ S
  have he : interior S (d f v) I = interior S (∑ j ∈ J, dv j * gpd j f v) I := by
    simp only [interior_apply,sum_apply]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [ins_apply,ins_apply,d_eq_sum f v (show insert i I ⊆ J by
      exact Finset.insert_subset (Finset.mem_union_right _ hi) Finset.subset_union_left)]
  rw [add_apply,he,d_eq_sum _ v (show I ⊆ J from Finset.subset_union_left),← add_apply]
  simp only [map_sum,interior_mul,interior_dv,bar_dv,neg_mul,gpd_interior hf,
    Finset.sum_add_distrib,Finset.sum_neg_distrib,neg_add_cancel_right,ite_mul,one_mul,zero_mul]
  rw [← Finset.sum_filter,show J.filter (· ∈ S) = S by ext; simp [J]]

end Novikov.Gr

namespace Novikov.PathCalculus

open Gr



def horizontalCovariant (j : ℤ) (a f : LocalForm) : LocalForm :=
  fun v => horizontalD j f v + a v * f v

theorem omitAxis_add (j : ℤ) (f g : Gr ℝ) :
    Gr.omitAxis j (f+g) = Gr.omitAxis j f + Gr.omitAxis j g := by
  ext I; simp only [Gr.omitAxis_apply, Gr.add_apply]; split <;> simp

private theorem omitAxis_sub (j : ℤ) (f g : Gr ℝ) :
    Gr.omitAxis j (f-g) = Gr.omitAxis j f - Gr.omitAxis j g := by
  ext I; simp only [Gr.omitAxis_apply, Gr.sub_apply]; split <;> simp

private theorem omitAxis_smul (j : ℤ) (c : ℝ) (f : Gr ℝ) :
    Gr.omitAxis j (c • f) = c • Gr.omitAxis j f := by
  ext I; simp only [Gr.omitAxis_apply, Gr.smul_apply]; split <;> simp

@[simp] theorem horizontal_horizontal (j : ℤ) (f : LocalForm) (v : ℤ → ℝ) :
    horizontal j (horizontal j f) v = horizontal j f v := by
  ext I; simp only [horizontal, Gr.omitAxis_apply]; split <;> rfl

@[simp] theorem horizontal_vertical (j : ℤ) (f : LocalForm) (v : ℤ → ℝ) :
    horizontal j (vertical j f) v = vertical j f v := Gr.omitAxis_ins _ _

theorem localForm_split (j : ℤ) (f : LocalForm) (v : ℤ → ℝ) :
    f v = horizontal j f v + Gr.dv j * vertical j f v := by
  have h := Gr.dv_mul_ins j (f v)
  change Gr.dv j * vertical j f v = f v - horizontal j f v at h
  rw [h]; abel

theorem gpd_horizontal (j k : ℤ) (f : LocalForm) (v : ℤ → ℝ) :
    Gr.gpd k (horizontal j f) v = Gr.omitAxis j (Gr.gpd k f v) := by
  ext I
  simp only [Gr.gpd_apply, horizontal, Gr.omitAxis_apply]
  by_cases h : j ∈ I
  · simp [h, Gr.pd_const]
  · simp [h]

theorem horizontalD_horizontal (j : ℤ) (f : LocalForm) (v : ℤ → ℝ) :
    horizontalD j (horizontal j f) v = horizontalD j f v := by
  ext I
  simp only [horizontalD, horizontal, Gr.omitAxis_apply, Gr.d_apply]
  by_cases h : j ∈ I
  · simp [h]
  · simp only [h, ite_false]
    refine Finset.sum_congr rfl fun i hi => ?_
    simp [show j ∉ I.erase i from fun h' => h (Finset.mem_of_mem_erase h')]

theorem verticalD (j : ℤ) (f : LocalForm) (hf : Gr.GCD 1 f) (v : ℤ → ℝ) :
    vertical j (Gr.d f) v = Gr.gpd j (horizontal j f) v - horizontalD j (vertical j f) v := by
  have h := Gr.cartan hf {j} v
  simp only [Gr.interior_apply, Finset.sum_singleton] at h
  change vertical j (Gr.d f) v + Gr.d (vertical j f) v = Gr.gpd j f v at h
  have hh := congrArg (Gr.omitAxis j) h
  rw [omitAxis_add] at hh
  change horizontal j (vertical j (Gr.d f)) v + horizontalD j (vertical j f) v = _ at hh
  rw [horizontal_vertical, ← gpd_horizontal] at hh
  exact eq_sub_of_add_eq hh

theorem horizontal_covariant (j : ℤ) (a f : LocalForm) (v : ℤ → ℝ)
    (ha : horizontal j a v = a v) :
    horizontal j (covariant a f) v = horizontalCovariant j a (horizontal j f) v := by
  simp only [horizontal, covariant, horizontalCovariant] at *
  rw [omitAxis_add, Gr.omitAxis_mul, ha, horizontalD_horizontal]
  rfl

theorem vertical_covariant (j : ℤ) (a f : LocalForm) (hf : Gr.GCD 1 f) (v : ℤ → ℝ)
    (ha : horizontal j a v = a v) (ho : Gr.bar (a v) = -a v) :
    vertical j (covariant a f) v = Gr.gpd j (horizontal j f) v - horizontalCovariant j a (vertical j f) v := by
  have hi : Gr.ins j (a v) = 0 := by rw [← ha]; exact Gr.ins_omitAxis j _
  simp only [vertical, covariant, map_add, Gr.ins_mul, hi, zero_mul, zero_add, ho, neg_mul]
  change vertical j (Gr.d f) v - a v * vertical j f v = _
  rw [verticalD j f hf]
  simp [horizontalCovariant]
  abel

theorem covariant_square (a f : LocalForm) (ha : Gr.GCD 1 a)
    (ho : ∀ v, Gr.bar (a v) = -a v) (hf : Gr.GCD 2 f) (v : ℤ → ℝ) :
    covariant a (covariant a f) v = Gr.d a v * f v := by
  have hf' : Gr.GCD 1 f := hf.of_le (by norm_num)
  have hs : a v * a v = 0 := by
    have hc : Gr.Central (a v) := fun I b => mul_comm _ _
    have he : a v * a v = -(a v * a v) := by
      conv_lhs => rw [Gr.odd_mul hc (ho v), ho, neg_mul]
    have hz : (2 : ℝ) • (a v * a v) = 0 := by
      rw [two_smul]; nth_rw 1 [he]; exact neg_add_cancel _
    exact (smul_eq_zero.mp hz).resolve_left two_ne_zero
  unfold covariant
  rw [Gr.d_add (hf.d (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)) (ha.mul hf'),
    Gr.d_d hf, Gr.d_mul ha hf', ho, neg_mul, mul_add, ← mul_assoc, hs, zero_mul]
  abel

end Novikov.PathCalculus

namespace Novikov.PathCalculus

open Gr Function

private theorem moveCuts_update_other (S : Finset ℤ) {j k : ℤ} (h : k ≠ j)
    (v : ℤ → ℝ) (t : ℝ) :
    moveCuts S j (update v k t) = update (moveCuts S j v) k (if k ∈ S then t-v j else t) := by
  funext i
  by_cases hi : i=k
  · subst i; simp [moveCuts, h, h.symm]
  · simp [moveCuts, hi, h.symm]

private theorem moveCuts_update_time (S : Finset ℤ) (j : ℤ) (v : ℤ → ℝ) (t : ℝ) :
    moveCuts S j (update v j t) = Function.updateFinset (moveCuts S j v) (insert j S)
      (fun i => moveCuts S j v i + (v j - t)) := by
  funext i
  by_cases hi : i=j
  · subst i; simp [moveCuts, Function.updateFinset]; ring
  · by_cases hs : i ∈ S
    · simp [moveCuts, Function.updateFinset, hi, hs]
    · simp [moveCuts, Function.updateFinset, hi, hs]

theorem cd_moveCuts (S : Finset ℤ) (j : ℤ) {n : WithTop ℕ∞}
    {f : (ℤ → ℝ) → ℝ} (hf : Gr.CD n f) : Gr.CD n (f ∘ moveCuts S j) := by
  intro T v
  refine hf.contDiff_comp (γ := fun w : T → ℝ => moveCuts S j (Function.updateFinset v T w))
    (insert j (T ∪ S)) (moveCuts S j v) ?_ ?_
  · intro w i hi
    have h : i ≠ j ∧ i ∉ T ∧ i ∉ S := by simpa using hi
    simp [moveCuts, Function.updateFinset, h.1, h.2.1, h.2.2]
  · intro i _
    unfold moveCuts
    split_ifs
    · exact (Gr.contDiff_updateFinset_apply T v j).neg
    · exact (Gr.contDiff_updateFinset_apply T v i).sub (Gr.contDiff_updateFinset_apply T v j)
    · exact Gr.contDiff_updateFinset_apply T v i

theorem pd_moveCuts_other (S : Finset ℤ) {j k : ℤ} (hj : k ≠ j)
    {f : (ℤ → ℝ) → ℝ} (hf : Gr.CD 1 f) (v : ℤ → ℝ) :
    Gr.pd k (f ∘ moveCuts S j) v = Gr.pd k f (moveCuts S j v) := by
  unfold Gr.pd
  simp_rw [Function.comp_apply, moveCuts_update_other S hj]
  by_cases hs : k ∈ S
  · simp only [hs, ite_true]
    have hd := hf.hasDerivAt le_rfl k (moveCuts S j v)
    have hbase : moveCuts S j v k = v k - v j := by simp [moveCuts, hj, hs]
    rw [hbase] at hd
    simpa [Function.comp_def, Gr.pd] using (hd.comp (v k) ((hasDerivAt_id' (v k)).sub_const (v j))).deriv
  · simp only [hs, ite_false]
    have hbase : moveCuts S j v k = v k := by simp [moveCuts, hj, hs]
    rw [hbase]

private theorem pd_moveCuts_time (S : Finset ℤ) (j : ℤ)
    {f : (ℤ → ℝ) → ℝ} (hf : Gr.CD 1 f) (v : ℤ → ℝ) :
    Gr.pd j (f ∘ moveCuts S j) v = -∑ i ∈ insert j S, Gr.pd i f (moveCuts S j v) := by
  let T := insert j S
  let b := moveCuts S j v
  let x (t : ℝ) (i : T) := b i + (v j - t)
  have hx : HasDerivAt x (fun _ => -1) (v j) := by
    refine hasDerivAt_pi.mpr fun k => ?_
    simpa [x] using (((hasDerivAt_id' (v j)).const_sub (v j)).const_add (b k))
  have hbase : Function.updateFinset b T (x (v j)) = b := by
    simpa [x] using Gr.updateFinset_self T b
  have hd := ((hf T b).differentiable one_ne_zero (x (v j))).hasFDerivAt.comp_hasDerivAt (v j) hx
  have hsum : (fun _ : T => (-1 : ℝ)) = -(∑ k : T, Pi.single k 1) := by
    funext k; simp [Finset.sum_apply, Pi.single_apply]
  rw [hsum, map_neg, map_sum] at hd
  have he : (fun z : T → ℝ => f (Function.updateFinset b T z)) ∘ x =
      (fun t => f (moveCuts S j (update v j t))) := by
    funext t; simp only [Function.comp_apply, x, b, T, moveCuts_update_time]
  rw [he] at hd
  have hh : Gr.pd j (f ∘ moveCuts S j) v =
      -(∑ i : T, fderiv ℝ (fun z : T → ℝ => f (Function.updateFinset b T z)) (x (v j)) (Pi.single i 1)) := hd.deriv
  rw [hh]
  have hsum' : (∑ i : T, fderiv ℝ (fun z : T → ℝ => f (Function.updateFinset b T z)) (x (v j)) (Pi.single i 1)) =
      ∑ i : T, Gr.pd i f b := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have h := hf.pd_eq_fderiv le_rfl i.2 b (x (v j))
    rw [hbase] at h
    exact h.symm
  rw [hsum']
  change -(∑ i : T, Gr.pd i f b) = -(∑ i ∈ T, Gr.pd i f b)
  rw [Finset.sum_coe_sort T (fun i : ℤ => Gr.pd i f b)]



theorem motion_horizontal_d (S : Finset ℤ) (j : ℤ) (f : LocalForm) (hf : Gr.GCD 1 f)
    (v : ℤ → ℝ) : horizontalD j (motionHorizontal S j f) v = motionHorizontal S j (Gr.d f) v := by
  unfold motionHorizontal
  rw [horizontalD_horizontal]
  ext I
  simp only [horizontalD,horizontal,Gr.omitAxis_apply,Gr.d_apply,Function.comp_apply]
  by_cases h : j ∈ I
  · simp [h]
  · simp only [h, ite_false]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hij : i ≠ j := fun e => h (e ▸ hi)
    congr 1
    exact pd_moveCuts_other S hij (hf _) v

theorem motion_horizontal_time (S : Finset ℤ) (j : ℤ) (f : LocalForm) (hf : Gr.GCD 1 f)
    (v : ℤ → ℝ) : Gr.gpd j (motionHorizontal S j f) v =
      Gr.omitAxis j (-∑ i ∈ insert j S, Gr.gpd i f (moveCuts S j v)) := by
  unfold motionHorizontal
  rw [gpd_horizontal]
  congr 1
  ext I
  simp only [Gr.gpd_apply,Gr.neg_apply,Gr.sum_apply]
  exact pd_moveCuts_time S j (hf _) v

end Novikov.PathCalculus

namespace Novikov.PathCalculus

open Gr Function

theorem gcd_horizontal {n : WithTop ℕ∞} (j : ℤ) {f : LocalForm} (hf : Gr.GCD n f) :
    Gr.GCD n (horizontal j f) := by
  intro I
  by_cases h : j ∈ I
  · simpa only [horizontal, Gr.omitAxis_apply, h, ite_true] using (Gr.CD.const (n := n) (0 : ℝ))
  · simpa only [horizontal, Gr.omitAxis_apply, h, ite_false] using hf I

theorem gcd_ins {n : WithTop ℕ∞} (j : ℤ) {f : LocalForm} (hf : Gr.GCD n f) :
    Gr.GCD n (fun v => Gr.ins j (f v)) := by
  intro I
  by_cases h : j ∈ I
  · simpa only [Gr.ins_apply, h, ite_true] using (Gr.CD.const (n := n) (0 : ℝ))
  · simpa only [Gr.ins_apply, h, ite_false] using (hf (insert j I)).zsmul ((-1 : ℤ) ^ ((insert j I).filter (· < j)).card)

private theorem gcd_interior {n : WithTop ℕ∞} (S : Finset ℤ) {f : LocalForm} (hf : Gr.GCD n f) :
    Gr.GCD n (fun v => Gr.interior S (f v)) := by
  simp_rw [Gr.interior_apply]
  exact Gr.GCD.sum fun i _ => gcd_ins i hf

theorem motion_horizontal_smooth {n : WithTop ℕ∞} (S : Finset ℤ) (j : ℤ)
    {f : LocalForm} (hf : Gr.GCD n f) : Gr.GCD n (motionHorizontal S j f) := by
  apply gcd_horizontal
  intro I
  exact cd_moveCuts S j (hf I)

theorem motion_vertical_smooth {n : WithTop ℕ∞} (S : Finset ℤ) (j : ℤ)
    {f : LocalForm} (hf : Gr.GCD n f) : Gr.GCD n (motionVertical S j f) := by
  apply gcd_horizontal
  apply Gr.GCD.neg
  apply gcd_interior
  intro I
  exact cd_moveCuts S j (hf I)

theorem motion_pullback_smooth {n : WithTop ℕ∞} (S : Finset ℤ) (j : ℤ)
    {f : LocalForm} (hf : Gr.GCD n f) : Gr.GCD n (motionPullback S j f) := by
  apply Gr.GCD.add (motion_horizontal_smooth S j hf)
  exact (Gr.GCD.const _).mul (motion_vertical_smooth S j hf)

theorem motion_vertical_d (S : Finset ℤ) (j : ℤ) (f : LocalForm) (hf : Gr.GCD 1 f)
    (v : ℤ → ℝ) : horizontalD j (motionVertical S j f) v + motionVertical S j (Gr.d f) v =
      Gr.gpd j (motionHorizontal S j f) v := by
  unfold motionVertical
  change horizontalD j (motionHorizontal S j (fun w => -Gr.interior (insert j S) (f w))) v + _ = _
  rw [motion_horizontal_d S j _ ((gcd_interior (insert j S) hf).neg),motion_horizontal_time S j f hf]
  unfold motionHorizontal horizontal
  have h := Gr.cartan hf (insert j S) (moveCuts S j v)
  have hh := congrArg (fun x => Gr.omitAxis j (-x)) h
  have he : Gr.omitAxis j (-(Gr.d (fun w => Gr.interior (insert j S) (f w)) (moveCuts S j v) +
      Gr.interior (insert j S) (Gr.d f (moveCuts S j v)))) =
      Gr.omitAxis j (-∑ i ∈ insert j S, Gr.gpd i f (moveCuts S j v)) := by
    rw [add_comm]; exact hh
  rw [neg_add, omitAxis_add] at he
  simpa [Gr.d_neg] using he

@[simp] theorem horizontal_motionPullback (S : Finset ℤ) (j : ℤ) (f : LocalForm) (v : ℤ → ℝ) :
    horizontal j (motionPullback S j f) v = motionHorizontal S j f v := by
  simp only [horizontal, motionPullback, omitAxis_add, Gr.omitAxis_mul]
  have hd : Gr.omitAxis j (Gr.dv j : Gr ℝ) = 0 := by
    ext I; by_cases h : j ∈ I
    · simp [Gr.omitAxis_apply, h]
    · simp [Gr.omitAxis_apply, h, Gr.dv_apply, show I ≠ {j} from fun e => h (e ▸ Finset.mem_singleton_self _)]
  rw [hd, zero_mul, add_zero]
  exact horizontal_horizontal j _ v

@[simp] theorem vertical_motionPullback (S : Finset ℤ) (j : ℤ) (f : LocalForm) (v : ℤ → ℝ) :
    vertical j (motionPullback S j f) v = motionVertical S j f v := by
  simp only [vertical, motionPullback, map_add, Gr.ins_dv_mul]
  have hh : Gr.ins j (motionHorizontal S j f v) = 0 := Gr.ins_omitAxis _ _
  rw [hh, zero_add]
  exact horizontal_horizontal j _ v

theorem motion_pullback_d (S : Finset ℤ) (j : ℤ) (f : LocalForm) (hf : Gr.GCD 1 f)
    (v : ℤ → ℝ) : Gr.d (motionPullback S j f) v = motionPullback S j (Gr.d f) v := by
  rw [localForm_split j (Gr.d (motionPullback S j f)) v]
  have hh : horizontal j (Gr.d (motionPullback S j f)) v = motionHorizontal S j (Gr.d f) v := by
    change horizontalD j (motionPullback S j f) v = _
    rw [← horizontalD_horizontal j (motionPullback S j f)]
    simp only [show horizontal j (motionPullback S j f) = motionHorizontal S j f from funext (horizontal_motionPullback S j f)]
    exact motion_horizontal_d S j f hf v
  have hv : vertical j (Gr.d (motionPullback S j f)) v = motionVertical S j (Gr.d f) v := by
    rw [verticalD j _ (motion_pullback_smooth S j hf)]
    simp only [show horizontal j (motionPullback S j f) = motionHorizontal S j f from funext (horizontal_motionPullback S j f),
      show vertical j (motionPullback S j f) = motionVertical S j f from funext (vertical_motionPullback S j f)]
    exact (eq_sub_of_add_eq' (motion_vertical_d S j f hf v)).symm
  rw [hh,hv]; rfl

theorem motion_horizontal_mul (S : Finset ℤ) (j : ℤ) (f g : LocalForm) (v : ℤ → ℝ) :
    motionHorizontal S j (fun w => f w * g w) v = motionHorizontal S j f v * motionHorizontal S j g v := by
  exact Gr.omitAxis_mul _ _ _

private theorem omitAxis_neg (j : ℤ) (f : Gr ℝ) : Gr.omitAxis j (-f) = -Gr.omitAxis j f := by
  ext I; simp only [Gr.omitAxis_apply, Gr.neg_apply]; split <;> simp

theorem motion_vertical_mul (S : Finset ℤ) (j : ℤ) (f g : LocalForm) (v : ℤ → ℝ) :
    motionVertical S j (fun w => f w * g w) v = motionVertical S j f v * motionHorizontal S j g v +
      Gr.bar (motionHorizontal S j f v) * motionVertical S j g v := by
  simp only [motionVertical, motionHorizontal, horizontal, Function.comp_apply, Gr.interior_mul, neg_add,
    omitAxis_add, Gr.omitAxis_mul, omitAxis_neg, Gr.omitAxis_bar, neg_mul, mul_neg]

theorem motion_pullback_mul (S : Finset ℤ) (j : ℤ) (f g : LocalForm) (v : ℤ → ℝ) :
    motionPullback S j (fun w => f w * g w) v = motionPullback S j f v * motionPullback S j g v := by
  rw [motionPullback,motion_horizontal_mul,motion_vertical_mul]
  simp only [motionPullback, add_mul, mul_add, ← mul_assoc]
  rw [show (motionHorizontal S j f v) * Gr.dv j = Gr.dv j * Gr.bar (motionHorizontal S j f v) by
    rw [Gr.dv_mul, Gr.bar_bar]]
  have hz : Gr.dv j * motionVertical S j f v * Gr.dv j = 0 := by
    rw [mul_assoc, show motionVertical S j f v * Gr.dv j = Gr.dv j * Gr.bar (motionVertical S j f v) by
      rw [Gr.dv_mul, Gr.bar_bar], ← mul_assoc, Gr.dv_mul_self, zero_mul]
  rw [hz, zero_mul]
  noncomm_ring

end Novikov.PathCalculus

namespace Novikov.PathCalculus
namespace Parametric
open Set MeasureTheory Filter Topology Metric

variable {E P : Type} {G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [SecondCountableTopology P]
  [MeasurableSpace P] [BorelSpace P] [NormedAddCommGroup G] [NormedSpace ℝ G]
  [CompleteSpace G] {μ : Measure P} [IsLocallyFiniteMeasure μ]

omit [NormedSpace ℝ P] [CompleteSpace G] in
lemma hasFDerivAt_compact_integral {F : E × P → G} {D : E × P → E →L[ℝ] G}
    (hF : Continuous F) (hD : Continuous D)
    (hderiv : ∀ x p, HasFDerivAt (fun y => F (y,p)) (D (x,p)) x)
    {K : Set P} (hK : IsCompact K) (x : E) :
    HasFDerivAt (fun y => ∫ p in K, F (y,p) ∂μ) (∫ p in K, D (x,p) ∂μ) x := by
  obtain ⟨C,hC⟩ := ((isCompact_closedBall x 1).prod hK).exists_bound_of_continuousOn
    hD.continuousOn
  have hFd (y : E) : Continuous (fun p => F (y,p)) :=
    hF.comp (continuous_const.prodMk continuous_id)
  have hDd (y : E) : Continuous (fun p => D (y,p)) :=
    hD.comp (continuous_const.prodMk continuous_id)
  have hi : Integrable (fun _ : P => C) (μ.restrict K) :=
    ContinuousOn.integrableOn_compact hK continuous_const.continuousOn
  apply hasFDerivAt_integral_of_dominated_of_fderiv_le
    (μ := μ.restrict K) (s := closedBall x 1) (bound := fun _ => C)
    (closedBall_mem_nhds x (by norm_num))
    (Filter.Eventually.of_forall fun y => (hFd y).aestronglyMeasurable)
    (ContinuousOn.integrableOn_compact hK (hFd x).continuousOn)
    (hDd x).aestronglyMeasurable _ hi
  · exact Filter.Eventually.of_forall (fun p y _ => hderiv y p)
  · filter_upwards [ae_restrict_mem hK.measurableSet] with p hp
    intro y hy
    exact hC (y,p) ⟨hy,hp⟩

lemma contDiff_compact_integral_nat (n : ℕ) {F : E × P → G}
    (hF : ContDiff ℝ n F) {K : Set P} (hK : IsCompact K) :
    ContDiff ℝ n (fun x => ∫ p in K, F (x,p) ∂μ) := by
  induction n generalizing G with
  | zero =>
    exact contDiff_zero.mpr (continuous_parametric_integral_of_continuous (f := fun x p => F (x,p)) hF.continuous hK)
  | succ n ih =>
    let D : E × P → E →L[ℝ] G := fun z =>
      (fderiv ℝ F z).comp (ContinuousLinearMap.inl ℝ E P)
    have hD : ContDiff ℝ n D := by
      exact (hF.fderiv_right (by norm_cast)).clm_comp contDiff_const
    have hderiv : ∀ x p, HasFDerivAt (fun y => F (y,p)) (D (x,p)) x := by
      intro x p
      have hf := (hF.differentiable (by norm_cast)).differentiableAt.hasFDerivAt
        (x := (x,p))
      exact hf.comp x ((hasFDerivAt_id x).prodMk (hasFDerivAt_const p x))
    rw [Nat.cast_add, Nat.cast_one]
    apply contDiff_succ_iff_hasFDerivAt.mpr
    exact ⟨fun x => ∫ p in K, D (x,p) ∂μ, ih hD,
      hasFDerivAt_compact_integral hF.continuous hD.continuous hderiv hK⟩

lemma contDiff_compact_integral {F : E × P → G}
    (hF : ContDiff ℝ (↑(⊤ : ℕ∞)) F) {K : Set P} (hK : IsCompact K) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (fun x => ∫ p in K, F (x,p) ∂μ) := by
  apply contDiff_infty.mpr
  intro n
  exact contDiff_compact_integral_nat n (contDiff_infty.mp hF n) hK

end Parametric
end Novikov.PathCalculus

namespace Novikov.PathCalculus

open MeasureTheory Gr Function Filter Topology
open scoped ContDiff



theorem cd_timeIntegral (j : ℤ) {f : (ℤ → ℝ) → ℝ} (hf : Gr.CD ∞ f) : Gr.CD ∞ (timeIntegral j f) := by
  intro S v
  let w := fun x : S → ℝ => Function.updateFinset v S x
  let F := fun p : (S → ℝ) × ℝ => f (update (w p.1) j (w p.1 j * p.2))
  have hw (i : ℤ) : ContDiff ℝ ∞ fun x => w x i := Gr.contDiff_updateFinset_apply _ _ _
  have hF : ContDiff ℝ ∞ F := by
    refine hf.contDiff_comp (γ := fun p : (S → ℝ) × ℝ => update (w p.1) j (w p.1 j * p.2))
      (insert j S) v ?_ ?_
    · intro p i hi
      have hh : i ≠ j ∧ i ∉ S := by simpa using hi
      simp [w, Function.updateFinset, hh.1, hh.2]
    · intro i _
      by_cases hi : i = j
      · subst i; simp only [Function.update_self]
        exact ((hw j).comp contDiff_fst).mul contDiff_snd
      · simp only [Function.update_of_ne hi]
        exact (hw i).comp contDiff_fst
  have hi := Parametric.contDiff_compact_integral (μ := volume) hF (isCompact_Icc (a := (0:ℝ)) (b := 1))
  have he (x : S → ℝ) : timeIntegral j f (w x) =
      w x j * ∫ t in Set.Icc (0:ℝ) 1, F (x,t) := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    have h := intervalIntegral.smul_integral_comp_mul_left (f := fun t => f (update (w x) j t)) (a := 0) (b := 1) (w x j)
    simpa [timeIntegral,F,smul_eq_mul,mul_comm] using h.symm
  change ContDiff ℝ ∞ (fun x => timeIntegral j f (w x))
  simp_rw [he]
  exact (hw j).mul hi

theorem update_cont {f : (ℤ → ℝ) → ℝ} (hf : Gr.CD 0 f) (i : ℤ) (v : ℤ → ℝ) :
    Continuous fun t => f (update v i t) := by
  refine (hf.contDiff_comp (γ := fun t : ℝ => update v i t) {i} v ?_ ?_).continuous
  · intro x j hj; exact update_of_ne (by simpa using hj) _ _
  · intro j _
    by_cases h : j = i
    · subst j; simp only [update_self]; exact contDiff_id
    · simp only [update_of_ne h]; exact contDiff_const

private theorem pd_integral {f : (ℤ → ℝ) → ℝ} (hf : Gr.CD 1 f) (v : ℤ → ℝ)
    {i j : ℤ} (hij : i ≠ j) {a b : ℝ} (hab : a ≤ b) :
    HasDerivAt (fun x => ∫ t in a..b, f (update (update v i x) j t))
      (∫ t in a..b, Gr.pd i f (update v j t)) (v i) := by
  let F (x t : ℝ) := f (update (update v i x) j t)
  let G (x t : ℝ) := Gr.pd i f (update (update v i x) j t)
  have hd := hf.pd (m := 0) (by norm_num) i
  have hg : Continuous (Function.uncurry G) := by
    refine (hd.contDiff_comp (γ := fun z : ℝ × ℝ => update (update v i z.1) j z.2)
      {i,j} v ?_ ?_).continuous
    · intro x k hk
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      rw [update_of_ne hk.2, update_of_ne hk.1]
    · intro k _
      by_cases h : k = j
      · subst k; simp only [update_self]; exact contDiff_snd
      rw [show (fun x : ℝ × ℝ => update (update v i x.1) j x.2 k) = fun x => update v i x.1 k by
        funext; rw [update_of_ne h]]
      by_cases h' : k = i
      · subst k; simp only [update_self]; exact contDiff_fst
      simp only [update_of_ne h']; exact contDiff_const
  let s := Set.Icc (v i - 1) (v i + 1)
  have hs : s ∈ 𝓝 (v i) := Icc_mem_nhds (by linarith) (by linarith)
  obtain ⟨M,hM⟩ := (isCompact_Icc.prod (isCompact_Icc (a := a) (b := b)) :
    IsCompact (s ×ˢ Set.Icc a b)).exists_bound_of_continuousOn hg.continuousOn
  have hF (x : ℝ) : Continuous (F x) := update_cont (hf.of_le (by norm_num)) j _
  have hG (x : ℝ) : Continuous (G x) := update_cont hd j _
  have hp := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Set.Ioc a b)) (F := F) (F' := G) (bound := fun _ => M) hs
    (Eventually.of_forall fun x => (hF x).aestronglyMeasurable)
    ((hF _).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
    (hG _).aestronglyMeasurable
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      intro x hx
      exact hM (x,t) ⟨hx, Set.Ioc_subset_Icc_self ht⟩)
    (integrable_const M)
    (Eventually.of_forall fun t x _ => by
      unfold F G
      simp_rw [update_comm hij]
      exact hf.hasDerivAt_update le_rfl i (update v j t) x)).2
  simpa [F,G, intervalIntegral.integral_of_le hab] using hp

theorem pd_timeIntegral_other (j : ℤ) {i : ℤ} (hij : i ≠ j)
    {f : (ℤ → ℝ) → ℝ} (hf : Gr.CD 1 f) (v : ℤ → ℝ) :
    Gr.pd i (timeIntegral j f) v = timeIntegral j (Gr.pd i f) v := by
  unfold Gr.pd timeIntegral
  simp_rw [Function.update_of_ne hij.symm]
  by_cases hu : 0 ≤ v j
  · exact (pd_integral hf v hij hu).deriv
  · have h := (pd_integral hf v hij (a:=v j) (b:=0) (le_of_not_ge hu)).neg
    have he : (-(fun x => ∫ t in v j..0, f (update (update v i x) j t))) =
        (fun x => ∫ t in 0..v j, f (update (update v i x) j t)) := by
      funext x; exact (intervalIntegral.integral_symm (v j) 0).symm
    rw [he, ← intervalIntegral.integral_symm] at h
    exact h.deriv

theorem pd_timeIntegral_time (j : ℤ) {f : (ℤ → ℝ) → ℝ} (hf : Gr.CD 0 f) (v : ℤ → ℝ) :
    Gr.pd j (timeIntegral j f) v = f v := by
  unfold Gr.pd timeIntegral
  simp_rw [Function.update_self, Function.update_idem]
  have hc := update_cont hf j v
  have hh := intervalIntegral.integral_hasDerivAt_right (a := 0) (b := v j)
    (f := fun t => f (update v j t)) (hc.intervalIntegrable _ _) hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  simpa using hh.deriv

end Novikov.PathCalculus

namespace Novikov.PathCalculus

open Gr MeasureTheory Function
open scoped ContDiff

theorem omitAxis_oneForm (j : ℤ) (c : ℤ → ℝ) :
    Gr.omitAxis j (Gr.oneForm c) = Gr.oneForm (fun i => if i = j then 0 else c i) := by
  ext I
  by_cases h : I.card = 1
  · obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp h
    simp [Gr.omitAxis_apply, eq_comm]
  · simp [Gr.omitAxis_apply, Gr.oneForm_of_card_ne _ h]

private theorem ins_oneForm (j : ℤ) (c : ℤ → ℝ) : Gr.ins j (Gr.oneForm c) = Gr.scalar (c j) := by
  simpa [Gr.interior_apply] using Gr.interior_oneForm {j} c

private theorem gpd_oneForm (j : ℤ) (c : (ℤ → ℝ) → ℤ → ℝ) (v : ℤ → ℝ) :
    Gr.gpd j (fun w => Gr.oneForm (c w)) v = Gr.oneForm (fun i => Gr.pd j (fun w => c w i) v) := by
  ext I
  by_cases h : I.card = 1
  · obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp h
    simp [Gr.gpd_apply]
  · simp [Gr.gpd_apply, Gr.oneForm_of_card_ne _ h, Gr.pd_const]



theorem motion_pullback_oneForm (S : Finset ℤ) (j : ℤ) (c : (ℤ → ℝ) → ℤ → ℝ) (v : ℤ → ℝ) :
    motionPullback S j (fun w => Gr.oneForm (c w)) v = Gr.oneForm (pulledConnectionCoeff S j c v) := by
  unfold motionPullback motionHorizontal motionVertical horizontal
  simp only [Function.comp_apply, omitAxis_oneForm, Gr.interior_oneForm]
  have h (z : ℝ) : Gr.omitAxis j (Gr.scalar z) = Gr.scalar z := by
    ext I; by_cases hi : j ∈ I
    · simp [Gr.omitAxis_apply, hi, Gr.scalar_apply, show I ≠ ∅ from Finset.ne_empty_of_mem hi]
    · simp [Gr.omitAxis_apply, hi]
  rw [omitAxis_neg, h, mul_neg]
  ext I
  rw [Gr.add_apply, Gr.neg_apply, Gr.mul_scalar_apply, Gr.dv_apply]
  by_cases hI : I.card = 1
  · obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp hI
    by_cases hi : i=j
    · subst i; simp [pulledConnectionCoeff]
    · simp [hi, pulledConnectionCoeff]
  · have hJ : I ≠ {j} := fun hh => hI (hh ▸ Finset.card_singleton j)
    simp [Gr.oneForm_of_card_ne _ hI, hJ]

theorem pulledConnectionCoeff_smooth (S : Finset ℤ) (j : ℤ) (c : (ℤ → ℝ) → ℤ → ℝ)
    (hc : ∀ i, Gr.CD ∞ (fun v => c v i)) (i : ℤ) :
    Gr.CD ∞ (fun v => pulledConnectionCoeff S j c v i) := by
  unfold pulledConnectionCoeff
  split_ifs
  · exact (Gr.CD.sum fun k _ => cd_moveCuts S j (hc k)).neg
  · exact cd_moveCuts S j (hc i)











theorem curvatureIntegral_eq (j : ℤ) (c : (ℤ → ℝ) → ℤ → ℝ) (hc : ∀ i, Gr.CD 1 (fun v => c v i)) :
    curvatureIntegral j c = integrateForm j (vertical j (Gr.d (fun w => Gr.oneForm (c w)))) := by
  have h (v : ℤ → ℝ) : vertical j (Gr.d (fun w => Gr.oneForm (c w))) v =
      Gr.oneForm (fun i => if i=j then 0 else Gr.pd j (fun w => c w i) v - Gr.pd i (fun w => c w j) v) := by
    rw [verticalD j _ (Gr.GCD.oneForm hc)]
    rw [show horizontal j (fun w => Gr.oneForm (c w)) = fun w => Gr.oneForm (fun i => if i=j then 0 else c w i) from
      funext fun w => omitAxis_oneForm j _]
    rw [gpd_oneForm]
    have hv : vertical j (fun w => Gr.oneForm (c w)) = fun w => Gr.scalar (c w j) := funext fun w => ins_oneForm j _
    rw [hv]
    unfold horizontalD horizontal
    rw [Gr.d_scalar, omitAxis_oneForm, ← Gr.oneForm_sub]
    congr 1
    funext i
    split_ifs with hi
    · simp [Gr.pd_const]
    · rfl
  funext v
  ext I
  change curvatureIntegral j c v I = timeIntegral j (fun w => (vertical j (Gr.d (fun z => Gr.oneForm (c z)))) w I) v
  simp_rw [h]
  unfold curvatureIntegral
  by_cases hI : I.card = 1
  · obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp hI
    simp only [Gr.oneForm_singleton]
    split_ifs with hi
    · simp [timeIntegral]
    · rfl
  · simp [Gr.oneForm_of_card_ne _ hI, timeIntegral]

private theorem timeIntegral_pd (j : ℤ) {f : (ℤ → ℝ) → ℝ} (hf : Gr.CD 1 f) (v : ℤ → ℝ) :
    timeIntegral j (Gr.pd j f) v = f v - f (update v j 0) := by
  unfold timeIntegral
  have hh : ∀ t : ℝ, HasDerivAt (fun x => f (update v j x)) (Gr.pd j f (update v j t)) t :=
    fun t => hf.hasDerivAt_update le_rfl j v t
  have hc := update_cont (hf.pd (m:=0) (by norm_num) j) j v
  simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=v j) (fun x _ => hh x) (hc.intervalIntegrable _ _)

private theorem timeIntegral_sub (j : ℤ) {f g : (ℤ → ℝ) → ℝ} (hf : Gr.CD 0 f) (hg : Gr.CD 0 g) (v : ℤ → ℝ) :
    timeIntegral j (fun w => f w - g w) v = timeIntegral j f v - timeIntegral j g v := by
  unfold timeIntegral
  rw [intervalIntegral.integral_sub ((update_cont hf j v).intervalIntegrable _ _) ((update_cont hg j v).intervalIntegrable _ _)]

theorem transport_logarithmic_derivative (j : ℤ) (c : (ℤ → ℝ) → ℤ → ℝ) (hc : ∀ i, Gr.CD 1 (fun v => c v i))
    (v : ℤ → ℝ) : Gr.d (fun w => Gr.scalar (logarithmicTransport j c w)) v =
      Gr.oneForm (c v) - initialConnection j c v - curvatureIntegral j c v := by
  rw [Gr.d_scalar]
  unfold initialConnection curvatureIntegral
  rw [← Gr.oneForm_sub, ← Gr.oneForm_sub]
  congr 1
  funext i
  by_cases hi : i=j
  · subst i
    simp only [ite_true, sub_zero, logarithmicTransport]
    exact pd_timeIntegral_time j ((hc j).of_le (by norm_num)) v
  · simp only [hi, ite_false, logarithmicTransport]
    rw [pd_timeIntegral_other j hi (hc j) v,
      timeIntegral_sub j ((hc i).pd (by norm_num : (0 : WithTop ℕ∞)+1≤1) j)
        ((hc j).pd (by norm_num : (0 : WithTop ℕ∞)+1≤1) i), timeIntegral_pd j (hc i) v]
    abel

end Novikov.PathCalculus

namespace Novikov.PathCalculus

open Gr
open scoped ContDiff







theorem weightedPullback_smooth (S : Finset ℤ) (j : ℤ) (c : (ℤ → ℝ) → ℤ → ℝ)
    (hc : ∀ i, Gr.CD ∞ (fun v => c v i)) {f : LocalForm} (hf : Gr.GCD ∞ f) : Gr.GCD ∞ (weightedPullback S j c f) := by
  apply Gr.GCD.smul _ (motion_pullback_smooth S j hf)
  change Gr.CD ∞ (fun v => Real.exp (timeIntegral j (fun w => pulledConnectionCoeff S j c w j) v))
  exact Gr.CD.comp Real.contDiff_exp (cd_timeIntegral j (pulledConnectionCoeff_smooth S j c hc j))

private theorem transportWeight_derivative (j : ℤ) (c : (ℤ → ℝ) → ℤ → ℝ)
    (hc : ∀ i, Gr.CD ∞ (fun v => c v i)) (v : ℤ → ℝ) :
    Gr.d (fun w => Gr.scalar (transportWeight j c w)) v =
    transportWeight j c v • Gr.d (fun w => Gr.scalar (logarithmicTransport j c w)) v := by
  rw [Gr.d_scalar, Gr.d_scalar, ← Gr.oneForm_smul]
  congr 1
  funext i
  have h := ((cd_timeIntegral j (hc j)).of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).hasDerivAt le_rfl i v
  have hh := h.exp.deriv
  simpa [transportWeight, logarithmicTransport, Gr.pd, Real.exp] using hh

private theorem pullback_covariant (S : Finset ℤ) (j : ℤ) (c : (ℤ → ℝ) → ℤ → ℝ)
    (f : LocalForm) (hf : Gr.GCD 1 f) (v : ℤ → ℝ) :
    motionPullback S j (covariant (fun w => Gr.oneForm (c w)) f) v =
      covariant (fun w => Gr.oneForm (pulledConnectionCoeff S j c w)) (motionPullback S j f) v := by
  unfold covariant
  have hadd (f g : LocalForm) : motionPullback S j (fun w => f w + g w) v = motionPullback S j f v + motionPullback S j g v := by
    simp [motionPullback, motionHorizontal, motionVertical, horizontal, omitAxis_add, mul_add]
    abel
  rw [hadd, motion_pullback_mul, motion_pullback_oneForm, motion_pullback_d S j f hf]

theorem weighted_covariant_identity (S : Finset ℤ) (j : ℤ) (c : (ℤ → ℝ) → ℤ → ℝ)
    (hc : ∀ i, Gr.CD ∞ (fun v => c v i)) (f : LocalForm) (hf : Gr.GCD ∞ f)
    (v : ℤ → ℝ) :
    weightedPullback S j c (covariant (fun w => Gr.oneForm (c w)) f) v -
      covariant (initialConnection j (pulledConnectionCoeff S j c)) (weightedPullback S j c f) v =
      curvatureIntegral j (pulledConnectionCoeff S j c) v * weightedPullback S j c f v := by
  let b := pulledConnectionCoeff S j c
  have hb : ∀ i, Gr.CD ∞ (fun v => b v i) := pulledConnectionCoeff_smooth S j c hc
  have hρ : Gr.CD 1 (transportWeight j b) := ((cd_timeIntegral j (hb j)).comp Real.contDiff_exp).of_le (by simp)
  have hθ := transport_logarithmic_derivative j b (fun i => (hb i).of_le (by simp)) v
  have hρ' : Gr.oneForm (fun i => Gr.pd i (transportWeight j b) v) =
      transportWeight j b v • (Gr.oneForm (b v) - initialConnection j b v - curvatureIntegral j b v) := by
    rw [← Gr.d_scalar, transportWeight_derivative j b hb, hθ]
  unfold weightedPullback
  change transportWeight j b v • motionPullback S j (covariant (fun w => Gr.oneForm (c w)) f) v -
      covariant (initialConnection j b) (fun w => transportWeight j b w • motionPullback S j f w) v =
      curvatureIntegral j b v * (transportWeight j b v • motionPullback S j f v)
  rw [pullback_covariant S j c f (hf.of_le (by simp)), covariant, covariant, Gr.d_smul hρ (motion_pullback_smooth S j (hf.of_le (by simp)))]
  simp only [Algebra.algebraMap_self, RingHom.id_apply]
  rw [hρ']
  simp only [smul_add, smul_sub, sub_mul, mul_smul_comm, smul_mul_assoc]
  abel

theorem weighted_K_commutator (S : Finset ℤ) (j : ℤ) (c : (ℤ → ℝ) → ℤ → ℝ)
    (hc : ∀ i, Gr.CD ∞ (fun v => c v i)) (f : LocalForm) (hf : Gr.GCD ∞ f)
    (v : ℤ → ℝ) :
    horizontalCovariant j (initialConnection j (pulledConnectionCoeff S j c)) (weightedK S j c f) v -
      weightedK S j c (covariant (fun w => Gr.oneForm (c w)) f) v =
      -(curvatureIntegral j (pulledConnectionCoeff S j c) v * weightedK S j c f v) := by
  let b := pulledConnectionCoeff S j c
  have h := weighted_covariant_identity S j c hc f hf v
  have hh := congrArg (Gr.omitAxis j) h
  rw [omitAxis_sub, Gr.omitAxis_mul] at hh
  have ha : horizontal j (initialConnection j b) v = initialConnection j b v := by
    simp [horizontal, initialConnection, omitAxis_oneForm]
    congr 1; funext i; split_ifs <;> rfl
  have hy : Gr.omitAxis j (curvatureIntegral j b v) = curvatureIntegral j b v := by
    simp [curvatureIntegral, omitAxis_oneForm]
    congr 1; funext i; split_ifs <;> rfl
  change weightedK S j c (covariant (fun w => Gr.oneForm (c w)) f) v -
    horizontal j (covariant (initialConnection j b) (weightedPullback S j c f)) v =
    Gr.omitAxis j (curvatureIntegral j b v) * weightedK S j c f v at hh
  rw [horizontal_covariant j _ _ v ha, hy] at hh
  change weightedK S j c (covariant (fun w => Gr.oneForm (c w)) f) v -
      horizontalCovariant j (initialConnection j b) (weightedK S j c f) v = _ at hh
  rw [← hh]
  abel

theorem weighted_H_commutator (S : Finset ℤ) (j : ℤ) (c : (ℤ → ℝ) → ℤ → ℝ)
    (hc : ∀ i, Gr.CD ∞ (fun v => c v i)) (f : LocalForm) (hf : Gr.GCD ∞ f)
    (v : ℤ → ℝ) :
    horizontalCovariant j (initialConnection j (pulledConnectionCoeff S j c)) (weightedH S j c f) v +
      weightedH S j c (covariant (fun w => Gr.oneForm (c w)) f) v =
      Gr.gpd j (weightedK S j c f) v - curvatureIntegral j (pulledConnectionCoeff S j c) v * weightedH S j c f v := by
  let b := pulledConnectionCoeff S j c
  have h := weighted_covariant_identity S j c hc f hf v
  have hh := congrArg (Gr.ins j) h
  rw [map_sub, Gr.ins_mul] at hh
  have ha : horizontal j (initialConnection j b) v = initialConnection j b v := by
    simp [horizontal, initialConnection, omitAxis_oneForm]
    congr 1; funext i; split_ifs <;> rfl
  have hay : Gr.bar (initialConnection j b v) = -initialConnection j b v := Gr.bar_oneForm _
  have hy : Gr.ins j (curvatureIntegral j b v) = 0 := by
    simp [curvatureIntegral, ins_oneForm]
    ext I; simp [Gr.scalar_apply]
  have hby : Gr.bar (curvatureIntegral j b v) = -curvatureIntegral j b v := Gr.bar_oneForm _
  rw [hy, hby, zero_mul, zero_add, neg_mul] at hh
  change weightedH S j c (covariant (fun w => Gr.oneForm (c w)) f) v -
      vertical j (covariant (initialConnection j b) (weightedPullback S j c f)) v =
      -(curvatureIntegral j b v * weightedH S j c f v) at hh
  rw [vertical_covariant j _ _ ((weightedPullback_smooth S j c hc hf).of_le (by simp)) v ha hay] at hh
  change weightedH S j c (covariant (fun w => Gr.oneForm (c w)) f) v -
      (Gr.gpd j (weightedK S j c f) v - horizontalCovariant j (initialConnection j b) (weightedH S j c f) v) = _ at hh
  have hh' := congrArg (fun x => x + Gr.gpd j (weightedK S j c f) v) hh
  convert hh' using 1 <;> abel

end Novikov.PathCalculus

namespace Novikov.PathCalculus

open Gr Function
open scoped ContDiff

theorem gcd_gpd (j : ℤ) {f : LocalForm} (hf : Gr.GCD ∞ f) : Gr.GCD ∞ (Gr.gpd j f) := by
  intro I
  exact (hf I).pd (by simp) j

theorem gpd_add (j : ℤ) {f g : LocalForm} (hf : Gr.GCD 1 f) (hg : Gr.GCD 1 g) (v : ℤ → ℝ) :
    Gr.gpd j (f+g) v = Gr.gpd j f v + Gr.gpd j g v := by
  ext I
  exact Gr.pd_add (hf I) (hg I) j v

theorem gpd_sub (j : ℤ) {f g : LocalForm} (hf : Gr.GCD 1 f) (hg : Gr.GCD 1 g) (v : ℤ → ℝ) :
    Gr.gpd j (f-g) v = Gr.gpd j f v - Gr.gpd j g v := by
  ext I
  exact Gr.pd_sub (hf I) (hg I) j v

theorem gpd_neg (j : ℤ) (f : LocalForm) (v : ℤ → ℝ) :
    Gr.gpd j (-f) v = -Gr.gpd j f v := by
  ext I; exact Gr.pd_neg (fun w => f w I) j v

theorem initialConnection_smooth (j : ℤ) (c : (ℤ → ℝ) → ℤ → ℝ)
    (hc : ∀ i, Gr.CD ∞ (fun v => c v i)) : Gr.GCD ∞ (initialConnection j c) := by
  apply Gr.GCD.oneForm
  intro i
  by_cases h : i=j
  · simp [h, Gr.CD.const]
  · simp only [h, ite_false]
    intro S v
    refine (hc i).contDiff_comp (γ := fun w : S → ℝ => update (Function.updateFinset v S w) j 0) (insert j S) v ?_ ?_
    · intro w k hk
      have hh : k ≠ j ∧ k ∉ S := by simpa using hk
      simp [Function.updateFinset, hh.1, hh.2]
    · intro k _
      by_cases hk : k=j
      · subst k; simp only [Function.update_self]; exact contDiff_const
      · simp only [Function.update_of_ne hk]; exact Gr.contDiff_updateFinset_apply _ _ _

theorem initialConnection_time (j : ℤ) (c : (ℤ → ℝ) → ℤ → ℝ) (v : ℤ → ℝ) :
    Gr.gpd j (initialConnection j c) v = 0 := by
  ext I
  simp only [Gr.gpd_apply, Gr.pd, initialConnection, Function.update_idem, deriv_const, Gr.zero_apply]

theorem curvatureIntegral_smooth (j : ℤ) (c : (ℤ → ℝ) → ℤ → ℝ)
    (hc : ∀ i, Gr.CD ∞ (fun v => c v i)) : Gr.GCD ∞ (curvatureIntegral j c) := by
  apply Gr.GCD.oneForm
  intro i
  by_cases hi : i=j
  · simp [hi, Gr.CD.const]
  · simp only [hi, ite_false]
    exact cd_timeIntegral j (((hc i).pd (by simp) j).sub ((hc j).pd (by simp) i))





theorem horizontalCovariant_smooth (j : ℤ) {a f : LocalForm} (ha : Gr.GCD ∞ a) (hf : Gr.GCD ∞ f) :
    Gr.GCD ∞ (horizontalCovariant j a f) :=
  (gcd_horizontal j (hf.d (by simp))).add (ha.mul hf)

theorem covariant_smooth {a f : LocalForm} (ha : Gr.GCD ∞ a) (hf : Gr.GCD ∞ f) : Gr.GCD ∞ (covariant a f) :=
  (hf.d (by simp)).add (ha.mul hf)

private theorem horizontalCovariant_add (j : ℤ) (a : LocalForm) {f g : LocalForm}
    (hf : Gr.GCD 1 f) (hg : Gr.GCD 1 g) (v : ℤ → ℝ) :
    horizontalCovariant j a (f+g) v = horizontalCovariant j a f v + horizontalCovariant j a g v := by
  unfold horizontalCovariant horizontalD horizontal
  rw [show f+g = fun v => f v + g v from rfl, Gr.d_add hf hg, omitAxis_add, mul_add]
  abel

private theorem horizontalCovariant_sub (j : ℤ) (a : LocalForm) {f g : LocalForm}
    (hf : Gr.GCD 1 f) (hg : Gr.GCD 1 g) (v : ℤ → ℝ) :
    horizontalCovariant j a (f-g) v = horizontalCovariant j a f v - horizontalCovariant j a g v := by
  unfold horizontalCovariant horizontalD horizontal
  rw [show f-g = fun v => f v - g v from rfl, Gr.d_sub hf hg, omitAxis_sub, mul_sub]
  abel

private theorem horizontalCovariant_neg (j : ℤ) (a f : LocalForm) (v : ℤ → ℝ) :
    horizontalCovariant j a (-f) v = -horizontalCovariant j a f v := by
  unfold horizontalCovariant horizontalD horizontal
  rw [show -f = fun v => -f v from rfl, Gr.d_neg, omitAxis_neg, mul_neg, neg_add]

theorem gpd_horizontalD (j : ℤ) {f : LocalForm} (hf : Gr.GCD 2 f) (v : ℤ → ℝ) :
    Gr.gpd j (horizontalD j f) v = horizontalD j (Gr.gpd j f) v := by
  rw [horizontalD,gpd_horizontal]
  unfold horizontalD horizontal
  congr 1
  ext I
  simp only [Gr.gpd_apply, Gr.d_apply]
  rw [Gr.pd_sum fun i _ => ((hf (I.erase i)).pd (by norm_num : (1 : WithTop ℕ∞)+1≤2) i).zsmul _]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Gr.pd_zsmul _ ((hf (I.erase i)).pd (by norm_num : (1 : WithTop ℕ∞)+1≤2) i), Gr.pd_comm (hf _)]

theorem gpd_horizontalCovariant (j : ℤ) {a f : LocalForm} (ha : Gr.GCD 1 a) (hf : Gr.GCD 2 f)
    (v : ℤ → ℝ) (hat : Gr.gpd j a v = 0) :
    Gr.gpd j (horizontalCovariant j a f) v = horizontalCovariant j a (Gr.gpd j f) v := by
  have hf' := hf.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  unfold horizontalCovariant
  change Gr.gpd j (horizontalD j f + fun w => a w * f w) v = _
  have hh : Gr.GCD 1 (horizontalD j f) := gcd_horizontal j (hf.d (by norm_num : (1 : WithTop ℕ∞)+1≤2))
  rw [gpd_add j hh (ha.mul hf') v,
    gpd_horizontalD j hf, Gr.gpd_mul ha hf', hat, zero_mul, zero_add]

private theorem horizontalCovariant_square (j : ℤ) {a f : LocalForm}
    (ha : Gr.GCD 1 a) (hf : Gr.GCD 2 f) (ho : ∀ v, Gr.bar (a v) = -a v)
    (ha' : horizontal j a = a) (hf' : horizontal j f = f) (v : ℤ → ℝ) :
    horizontalCovariant j a (horizontalCovariant j a f) v = horizontalD j a v * f v := by
  have h (g : LocalForm) (w : ℤ → ℝ) := horizontal_covariant j a g w (congrFun ha' w)
  have h₁ : horizontalCovariant j a f = horizontal j (covariant a f) := by
    funext w; rw [h, hf']
  rw [h₁, ← h]
  unfold horizontal horizontalD
  rw [covariant_square a f ha ho hf]
  rw [Gr.omitAxis_mul]
  congr 1
  exact congrFun hf' v

end Novikov.PathCalculus

namespace Novikov.PathCalculus

open Gr
open scoped ContDiff

theorem weighted_L_commutator (S : Finset ℤ) (j : ℤ) (c : (ℤ → ℝ) → ℤ → ℝ)
    (hc : ∀ i, Gr.CD ∞ (fun v => c v i)) (f : LocalForm) (hf : Gr.GCD ∞ f) (v : ℤ → ℝ) :
    let a := fun w => Gr.oneForm (c w)
    let b := initialConnection j (pulledConnectionCoeff S j c)
    horizontalCovariant j b (weightedL S j c f) v + weightedL S j c (covariant a f) v =
      -(horizontalD j b v * weightedK S j c f v -
        weightedK S j c (fun w => Gr.d a w * f w) v) := by
  intro a b
  let Ds := covariant a
  let Dt := horizontalCovariant j b
  let K := weightedK S j c
  let L := weightedL S j c
  have ha : Gr.GCD ∞ a := Gr.GCD.oneForm hc
  have hb : Gr.GCD ∞ b := initialConnection_smooth j _ (pulledConnectionCoeff_smooth S j c hc)
  have hDs (g : LocalForm) (hg : Gr.GCD ∞ g) : Gr.GCD ∞ (Ds g) := covariant_smooth ha hg
  have hDt (g : LocalForm) (hg : Gr.GCD ∞ g) : Gr.GCD ∞ (Dt g) := horizontalCovariant_smooth j hb hg
  have hK (g : LocalForm) (hg : Gr.GCD ∞ g) : Gr.GCD ∞ (K g) := gcd_horizontal j (weightedPullback_smooth S j c hc hg)
  have hcomm (g : LocalForm) (hg : Gr.GCD ∞ g) : Dt (K g) - K (Ds g) = -L g := by
    funext w
    exact weighted_K_commutator S j c hc g hg w
  have h₁ := congrArg (fun g => Dt g v) (hcomm f hf)
  change horizontalCovariant j b (Dt (K f) - K (Ds f)) v = horizontalCovariant j b (-L f) v at h₁
  rw [horizontalCovariant_sub j b ((hDt _ (hK f hf)).of_le (by simp)) ((hK _ (hDs f hf)).of_le (by simp)), horizontalCovariant_neg] at h₁
  change Dt (Dt (K f)) v - Dt (K (Ds f)) v = -Dt (L f) v at h₁
  have h₂ := congrFun (hcomm (Ds f) (hDs f hf)) v
  change Dt (K (Ds f)) v - K (Ds (Ds f)) v = -L (Ds f) v at h₂
  have hb' : horizontal j b = b := by
    funext w; simp [b, horizontal, initialConnection, omitAxis_oneForm]
    congr 1; funext i; split_ifs <;> rfl
  have hKh : horizontal j (K f) = K f := funext fun w => horizontal_horizontal j _ w
  have hts : Dt (Dt (K f)) v = horizontalD j b v * K f v :=
    horizontalCovariant_square j (hb.of_le (by simp)) ((hK f hf).of_le (by simp)) (fun _ => Gr.bar_oneForm _) hb' hKh v
  have hss : Ds (Ds f) = fun w => Gr.d a w * f w :=
    funext fun w => covariant_square a f (ha.of_le (by simp)) (fun _ => Gr.bar_oneForm _) (hf.of_le (by simp)) w
  change Dt (L f) v + L (Ds f) v = -(horizontalD j b v * K f v - K (fun w => Gr.d a w * f w) v)
  calc
    Dt (L f) v + L (Ds f) v = -((Dt (Dt (K f)) v - Dt (K (Ds f)) v) + (Dt (K (Ds f)) v - K (Ds (Ds f)) v)) := by rw [h₁,h₂]; abel
    _ = _ := by rw [hts,hss]; abel

theorem weighted_Y_commutator (S : Finset ℤ) (j : ℤ) (c : (ℤ → ℝ) → ℤ → ℝ)
    (hc : ∀ i, Gr.CD ∞ (fun v => c v i)) (f : LocalForm) (hf : Gr.GCD ∞ f) (v : ℤ → ℝ) :
    let a := fun w => Gr.oneForm (c w)
    let b := initialConnection j (pulledConnectionCoeff S j c)
    horizontalCovariant j b (weightedY S j c f) v - weightedY S j c (covariant a f) v =
      horizontalD j b v * weightedH S j c f v -
        weightedH S j c (fun w => Gr.d a w * f w) v + Gr.gpd j (weightedL S j c f) v := by
  intro a b
  let Ds := covariant a
  let Dt := horizontalCovariant j b
  let K := weightedK S j c
  let H := weightedH S j c
  let L := weightedL S j c
  let Y := weightedY S j c
  let dt := Gr.gpd (A := ℝ) j
  have ha : Gr.GCD ∞ a := Gr.GCD.oneForm hc
  have hb : Gr.GCD ∞ b := initialConnection_smooth j _ (pulledConnectionCoeff_smooth S j c hc)
  have hy : Gr.GCD ∞ (curvatureIntegral j (pulledConnectionCoeff S j c)) := curvatureIntegral_smooth j _ (pulledConnectionCoeff_smooth S j c hc)
  have hDs (g : LocalForm) (hg : Gr.GCD ∞ g) : Gr.GCD ∞ (Ds g) := covariant_smooth ha hg
  have hd (g : LocalForm) (hg : Gr.GCD ∞ g) : Gr.GCD ∞ (Dt g) := horizontalCovariant_smooth j hb hg
  have hK (g : LocalForm) (hg : Gr.GCD ∞ g) : Gr.GCD ∞ (K g) := gcd_horizontal j (weightedPullback_smooth S j c hc hg)
  have hH (g : LocalForm) (hg : Gr.GCD ∞ g) : Gr.GCD ∞ (H g) := gcd_ins j (weightedPullback_smooth S j c hc hg)
  have hY (g : LocalForm) (hg : Gr.GCD ∞ g) : Gr.GCD ∞ (Y g) := (hy.mul (hH g hg)).neg
  have hcommK (g : LocalForm) (hg : Gr.GCD ∞ g) : Dt (K g) - K (Ds g) = -L g := by
    funext w; exact weighted_K_commutator S j c hc g hg w
  have hcommH (g : LocalForm) (hg : Gr.GCD ∞ g) : Dt (H g) + H (Ds g) = dt (K g) + Y g := by
    funext w
    have h := weighted_H_commutator S j c hc g hg w
    change Dt (H g) w + H (Ds g) w = dt (K g) w - curvatureIntegral j (pulledConnectionCoeff S j c) w * H g w at h
    simpa [Y, weightedY, sub_eq_add_neg, dt] using h
  have h₁ := congrArg (fun g => Dt g v) (hcommH f hf)
  change horizontalCovariant j b (Dt (H f) + H (Ds f)) v = horizontalCovariant j b (dt (K f) + Y f) v at h₁
  rw [horizontalCovariant_add j b ((hd _ (hH f hf)).of_le (by simp)) ((hH _ (hDs f hf)).of_le (by simp)),
    horizontalCovariant_add j b ((gcd_gpd j (hK f hf)).of_le (by simp)) ((hY f hf).of_le (by simp))] at h₁
  change Dt (Dt (H f)) v + Dt (H (Ds f)) v = Dt (dt (K f)) v + Dt (Y f) v at h₁
  have h₂ := congrFun (hcommH (Ds f) (hDs f hf)) v
  change Dt (H (Ds f)) v + H (Ds (Ds f)) v = dt (K (Ds f)) v + Y (Ds f) v at h₂
  have h₃ := congrArg (fun g => dt g v) (hcommK f hf)
  change Gr.gpd j (Dt (K f) - K (Ds f)) v = Gr.gpd j (-L f) v at h₃
  rw [gpd_sub j ((hd _ (hK f hf)).of_le (by simp)) ((hK _ (hDs f hf)).of_le (by simp)),gpd_neg] at h₃
  change dt (Dt (K f)) v - dt (K (Ds f)) v = -dt (L f) v at h₃
  have hb' : horizontal j b = b := by
    funext w; simp [b, horizontal, initialConnection, omitAxis_oneForm]
    congr 1; funext i; split_ifs <;> rfl
  have hHh : horizontal j (H f) = H f := funext fun w => horizontal_vertical j _ w
  have hts : Dt (Dt (H f)) v = horizontalD j b v * H f v :=
    horizontalCovariant_square j (hb.of_le (by simp)) ((hH f hf).of_le (by simp)) (fun _ => Gr.bar_oneForm _) hb' hHh v
  have hss : Ds (Ds f) = fun w => Gr.d a w * f w :=
    funext fun w => covariant_square a f (ha.of_le (by simp)) (fun _ => Gr.bar_oneForm _) (hf.of_le (by simp)) w
  have ht : dt (Dt (K f)) v = Dt (dt (K f)) v :=
    gpd_horizontalCovariant j (hb.of_le (by simp)) ((hK f hf).of_le (by simp)) v (initialConnection_time j _ v)
  change Dt (Y f) v - Y (Ds f) v = horizontalD j b v * H f v - H (fun w => Gr.d a w * f w) v + dt (L f) v
  calc
    Dt (Y f) v - Y (Ds f) v = (Dt (Dt (H f)) v + Dt (H (Ds f)) v - Dt (dt (K f)) v) -
      (Dt (H (Ds f)) v + H (Ds (Ds f)) v - dt (K (Ds f)) v) := by rw [h₁,h₂]; abel
    _ = Dt (Dt (H f)) v - H (Ds (Ds f)) v - (dt (Dt (K f)) v - dt (K (Ds f)) v) := by rw [ht]; abel
    _ = _ := by rw [hts,hss,h₃]; abel

end Novikov.PathCalculus
