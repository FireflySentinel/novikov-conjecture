module

public import Novikov.PathAffine

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open Gr Function
open scoped BigOperators

def omitAxisHom (n : ℤ) : Gr ℝ →+* Gr ℝ where
  toFun := Gr.omitAxis n
  map_zero' := by ext I; simp [Gr.omitAxis_apply]
  map_one' := by
    ext I
    by_cases h : n ∈ I
    · simp [Gr.omitAxis_apply,Gr.one_apply,h,show I≠∅ from Finset.ne_empty_of_mem h]
    · simp [Gr.omitAxis_apply,h]
  map_add' := omitAxis_add n
  map_mul' := Gr.omitAxis_mul n

def absoluteHorizontalHom (n : ℤ) : Gr ℝ →+* Gr ℝ :=
  (Gr.push (Gr.Reidx.degen n)).comp (omitAxisHom n)

theorem absoluteHorizontalHom_dv (n i : ℤ) :
    absoluteHorizontalHom n (Gr.dv i) =
      if i < n then Gr.dv i else if i=n then 0 else Gr.dv (i-1) := by
  have hom : omitAxisHom n (Gr.dv i) = if i=n then 0 else Gr.dv i := by
    ext I
    change Gr.omitAxis n (Gr.dv i) I = _
    by_cases hi : i=n
    · subst i
      by_cases h : n ∈ I
      · simp [Gr.omitAxis_apply,h]
      · simp [Gr.omitAxis_apply,h,Gr.dv_apply,show I≠{n} from fun e => h (by simp [e])]
    · by_cases h : n ∈ I
      · simp [Gr.omitAxis_apply,h,Gr.dv_apply,hi,show I≠{i} from fun e => hi (show n=i from by simpa [e] using h).symm]
      · simp [Gr.omitAxis_apply,h,hi]
  unfold absoluteHorizontalHom
  rw [RingHom.comp_apply,hom]
  by_cases hi : i=n
  · subst i; simp
  · rw [ite_eq_right hi,Gr.push_dv]
    change Gr.dv (if i < n then i else i-1) = _
    by_cases h : i < n <;> simp [h,hi]

theorem absoluteHorizontalHom_scalar (n : ℤ) (a : ℝ) :
    absoluteHorizontalHom n (Gr.scalar a) = Gr.scalar a := by
  have h : omitAxisHom n (Gr.scalar a) = Gr.scalar a := by
    ext I
    change Gr.omitAxis n (Gr.scalar a) I = _
    by_cases hi : n ∈ I
    · simp [Gr.omitAxis_apply,hi,Gr.scalar_apply,show I≠∅ from Finset.ne_empty_of_mem hi]
    · simp [Gr.omitAxis_apply,hi]
  simp [absoluteHorizontalHom,h]

theorem absoluteHorizontalHom_bar (n : ℤ) (f : Gr ℝ) :
    absoluteHorizontalHom n (Gr.bar f) = Gr.bar (absoluteHorizontalHom n f) := by
  change Gr.push (Gr.Reidx.degen n) (Gr.omitAxis n (Gr.bar f)) =
    Gr.bar (Gr.push (Gr.Reidx.degen n) (Gr.omitAxis n f))
  rw [Gr.omitAxis_bar,Gr.bar_push]

def absoluteClosedHom (n m : ℕ) : Gr ℝ →+* Gr ℝ where
  toFun f := absoluteHorizontalHom n f + Gr.dv (((n+m:ℕ):ℤ)-1) *
    absoluteHorizontalHom n (-Gr.interior (chartAxes (n+m)) f)
  map_zero' := by simp
  map_one' := by simp
  map_add' f g := by simp [map_add,mul_add]; abel
  map_mul' f g := by
    let φ := absoluteHorizontalHom (n:ℤ)
    let a := Gr.dv (((n+m:ℕ):ℤ)-1) (A := ℝ)
    let δ := fun f : Gr ℝ => φ (-Gr.interior (chartAxes (n+m)) f)
    change φ (f*g) + a*δ (f*g) = (φ f+a*δ f)*(φ g+a*δ g)
    have hd : δ (f*g) = δ f*φ g + Gr.bar (φ f)*δ g := by
      unfold δ
      rw [Gr.interior_mul,neg_add,map_add,← neg_mul,← mul_neg (Gr.bar f),map_mul,map_mul,absoluteHorizontalHom_bar]
    rw [map_mul,hd,mul_add,add_mul,mul_add,mul_add]
    have hcomm : φ f*a = a*Gr.bar (φ f) := by
      dsimp [a]
      rw [Gr.dv_mul,Gr.bar_bar]
    have hzero : a*δ f*a = 0 := by
      rw [mul_assoc,show δ f*a = a*Gr.bar (δ f) by dsimp [a]; rw [Gr.dv_mul,Gr.bar_bar],← mul_assoc]
      change Gr.dv _ * Gr.dv _ * Gr.bar (δ f) = _
      rw [Gr.dv_mul_self,zero_mul]
    rw [← mul_assoc (φ f),hcomm,← mul_assoc (a*δ f) a (δ g),hzero,zero_mul]
    simp only [mul_assoc,add_zero]
    abel

theorem absoluteMotionHom_eq_closed (n m : ℕ) (hm : 0 < m) (f : Gr ℝ) (hf : supportedOn (chartAxes (n+m)) f) :
    absoluteMotionHom n m f = absoluteClosedHom n m f := by
  apply ringHom_ext_supported _ _ _ _ _ f hf
  · intro a
    change absoluteMotionHom n m (Gr.scalar a) = absoluteHorizontalHom n (Gr.scalar a) + _ * absoluteHorizontalHom n (-Gr.interior _ (Gr.scalar a))
    rw [absoluteMotionHom_scalar,absoluteHorizontalHom_scalar,Gr.interior_scalar,neg_zero,map_zero,mul_zero,add_zero]
  · intro i hi
    rw [absoluteMotionHom_dv n m i hm hi]
    change _ = absoluteHorizontalHom n (Gr.dv i) + _ * absoluteHorizontalHom n (-Gr.interior _ (Gr.dv i))
    rw [absoluteHorizontalHom_dv,Gr.interior_dv,ite_eq_left hi,map_neg,map_one]
    simp [sub_eq_add_neg]

private theorem degen_inj_except (n : ℤ) : Set.InjOn (Gr.Reidx.degen n) {i : ℤ | i≠n} := by
  intro i hi j hj h
  simp only [Set.mem_ofPred_eq] at hi hj
  change (if i < n then i else i-1) = (if j < n then j else j-1) at h
  split_ifs at h <;> omega

theorem absoluteHorizontalHom_coeff_bound (n : ℤ) (f : Gr ℝ) (D : ℝ) (hD : 0 ≤ D)
    (h : ∀ I, |f I| ≤ D) (K : Finset ℤ) :
    |absoluteHorizontalHom n f K| ≤ D := by
  change |Gr.push (Gr.Reidx.degen n) (Gr.omitAxis n f) K| ≤ D
  rw [Gr.push_apply]
  let S := (Gr.Reidx.degen n).lifts K
  have unique : ∀ I∈S, ∀ J∈S, n∉I → n∉J → I=J := by
    intro I hI J hJ hi hj
    have he := (Gr.Reidx.mem_lifts.mp hI).2.trans (Gr.Reidx.mem_lifts.mp hJ).2.symm
    ext i
    constructor
    · intro hmem
      have hz := Finset.mem_image_of_mem (Gr.Reidx.degen n) hmem
      rw [he] at hz
      obtain ⟨j,hj',hij⟩ := Finset.mem_image.mp hz
      have eq := degen_inj_except n (show j≠n from fun e => hj (e ▸ hj')) (show i≠n from fun e => hi (e ▸ hmem)) hij
      simpa [eq] using hj'
    · intro hmem
      have hz := Finset.mem_image_of_mem (Gr.Reidx.degen n) hmem
      rw [← he] at hz
      obtain ⟨j,hj',hij⟩ := Finset.mem_image.mp hz
      have eq := degen_inj_except n (show j≠n from fun e => hi (e ▸ hj')) (show i≠n from fun e => hj (e ▸ hmem)) hij
      simpa [eq] using hj'
  by_cases he : ∃ I∈S, n∉I
  · obtain ⟨I,hI,hi⟩ := he
    rw [Finset.sum_eq_single I]
    · simpa [Gr.omitAxis_apply,hi] using h I
    · intro J hJ hne
      have hmem : n∈J := by by_contra hn; exact hne (unique J hJ I hI hn hi)
      simp [Gr.omitAxis_apply,hmem]
    · intro hn; exact (hn hI).elim
  · have hz : (∑ I ∈ S, Gr.omitAxis n f I) = 0 := by
      apply Finset.sum_eq_zero
      intro I hI
      have hm : n∈I := by by_contra hn; exact he ⟨I,hI,hn⟩
      simp [Gr.omitAxis_apply,hm]
    rw [show (Gr.Reidx.degen n).lifts K = S from rfl,hz,abs_zero]
    exact hD

theorem absoluteMotionHom_coeff_bound (n m : ℕ) (hm : 0 < m) (f : Gr ℝ) (hf : supportedOn (chartAxes (n+m)) f)
    (D E : ℝ) (hD : 0 ≤ D) (hE : 0 ≤ E)
    (hd : ∀ I, |f I| ≤ D) (he : ∀ I, |Gr.interior (chartAxes (n+m)) f I| ≤ E) (K : Finset ℤ) :
    |absoluteMotionHom n m f K| ≤ D+E := by
  rw [absoluteMotionHom_eq_closed n m hm f hf]
  change |(absoluteHorizontalHom n f + Gr.dv (((n+m:ℕ):ℤ)-1) * absoluteHorizontalHom n (-Gr.interior (chartAxes (n+m)) f) : Gr ℝ) K| ≤ _
  rw [Gr.add_apply]
  refine (abs_add_le _ _).trans (add_le_add (absoluteHorizontalHom_coeff_bound n f D hD hd K) ?_)
  rw [Gr.dv_mul_apply]
  by_cases h : (((n+m:ℕ):ℤ)-1)∈K
  · rw [ite_eq_left h,abs_zsmul]
    simp only [Int.reduceNeg,abs_pow,abs_neg,abs_one,one_pow,one_smul]
    apply absoluteHorizontalHom_coeff_bound n _ E hE
    intro I
    simpa [Gr.neg_apply] using he I
  · rw [ite_eq_right h,abs_zero]
    exact hE

end Novikov.PathCalculus
