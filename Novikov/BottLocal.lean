module

public import Novikov.Bott

@[expose] public section

noncomputable section

open scoped Classical Matrix
open Matrix Bost WithLp

namespace Novikov.Cut

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [Ring R] [Algebra ℝ R]

def Banded (f : ι → ℝ) (r : ℝ) (M : Matrix ι ι R) : Prop :=
  ∀ i k, r < |f i - f k| → M i k = 0

def LocalEq (f : ι → ℝ) (c r : ℝ) (M N : Matrix ι ι R) : Prop :=
  ∀ i k, |f i-c| ≤ r ∨ |f k-c| ≤ r → M i k = N i k

variable {f : ι → ℝ} {r s c : ℝ} {M N M' N' : Matrix ι ι R}

omit [Fintype ι] [DecidableEq ι] [Algebra ℝ R] in
theorem banded_mono (h : r ≤ s) (hM : Banded f r M) : Banded f s M :=
  fun i k hk => hM i k (h.trans_lt hk)

omit [Fintype ι] [Algebra ℝ R] in
theorem banded_one (f : ι → ℝ) : Banded f 0 (1 : Matrix ι ι R) := by
  intro i k h
  rw [Matrix.one_apply]
  split
  · subst k
    simp at h
  · rfl

omit [Fintype ι] [DecidableEq ι] [Algebra ℝ R] in
theorem banded_add (hM : Banded f r M) (hN : Banded f r N) : Banded f r (M+N) := by
  intro i k h
  simp [hM i k h,hN i k h]

omit [Fintype ι] [DecidableEq ι] [Algebra ℝ R] in
theorem banded_sub (hM : Banded f r M) (hN : Banded f r N) : Banded f r (M-N) := by
  intro i k h
  simp [hM i k h,hN i k h]

omit [Fintype ι] [DecidableEq ι] [Algebra ℝ R] in
theorem banded_neg (hM : Banded f r M) : Banded f r (-M) := by
  intro i k h
  simp [hM i k h]

omit [Fintype ι] [DecidableEq ι] in
theorem banded_smul (a : ℝ) (hM : Banded f r M) : Banded f r (a•M) := by
  intro i k h
  simp [hM i k h]

omit [DecidableEq ι] [Algebra ℝ R] in
theorem banded_mul (hM : Banded f r M) (hN : Banded f s N) : Banded f (r+s) (M*N) := by
  intro i k h
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro l _
  by_cases h' : r < |f i-f l|
  · rw [hM i l h',zero_mul]
  · have h'' : s < |f l-f k| := by
      have htri := abs_sub_le (f i) (f l) (f k)
      linarith [not_lt.mp h']
    rw [hN l k h'',mul_zero]

omit [Fintype ι] [DecidableEq ι] [Ring R] [Algebra ℝ R] in
theorem localEq_refl (f : ι → ℝ) (c r : ℝ) (M : Matrix ι ι R) : LocalEq f c r M M :=
  fun _ _ _ => rfl

omit [Fintype ι] [DecidableEq ι] [Ring R] [Algebra ℝ R] in
theorem localEq_mono (h : s ≤ r) (hM : LocalEq f c r M M') : LocalEq f c s M M' :=
  fun i k hk => hM i k (hk.imp (fun hi => hi.trans h) (fun hk => hk.trans h))

omit [Fintype ι] [DecidableEq ι] [Algebra ℝ R] in
theorem localEq_add (hM : LocalEq f c r M M') (hN : LocalEq f c r N N') :
    LocalEq f c r (M+N) (M'+N') := by
  intro i k h
  rw [Matrix.add_apply,Matrix.add_apply,hM i k h,hN i k h]

omit [Fintype ι] [DecidableEq ι] [Algebra ℝ R] in
theorem localEq_sub (hM : LocalEq f c r M M') (hN : LocalEq f c r N N') :
    LocalEq f c r (M-N) (M'-N') := by
  intro i k h
  rw [Matrix.sub_apply,Matrix.sub_apply,hM i k h,hN i k h]

omit [Fintype ι] [DecidableEq ι] [Algebra ℝ R] in
theorem localEq_neg (hM : LocalEq f c r M M') : LocalEq f c r (-M) (-M') := by
  intro i k h
  rw [Matrix.neg_apply,Matrix.neg_apply,hM i k h]

omit [Fintype ι] [DecidableEq ι] in
theorem localEq_smul (a : ℝ) (hM : LocalEq f c r M M') : LocalEq f c r (a•M) (a•M') := by
  intro i k h
  rw [Matrix.smul_apply,Matrix.smul_apply,hM i k h]

omit [DecidableEq ι] [Algebra ℝ R] in
theorem localEq_mul {d : ℝ} (hd : 0 ≤ d)
    (hM : Banded f d M) (hN : Banded f d N)
    (hM' : LocalEq f c (r+d) M M') (hN' : LocalEq f c (r+d) N N') :
    LocalEq f c r (M*N) (M'*N') := by
  intro i k h
  simp only [Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro l _
  rcases h with hi | hk
  · have hMi := hM' i l (Or.inl (by linarith))
    rw [← hMi]
    by_cases hb : d < |f i-f l|
    · rw [hM i l hb,zero_mul,zero_mul]
    · have hl : |f l-c| ≤ r+d := by
        have htri := abs_sub_le (f l) (f i) c
        rw [abs_sub_comm (f l) (f i)] at htri
        linarith [not_lt.mp hb]
      rw [hN' l k (Or.inl hl)]
  · have hNk := hN' l k (Or.inr (by linarith))
    rw [← hNk]
    by_cases hb : d < |f l-f k|
    · rw [hN l k hb,mul_zero,mul_zero]
    · have hl : |f l-c| ≤ r+d := by
        have htri := abs_sub_le (f l) (f k) c
        linarith [not_lt.mp hb]
      rw [hM' i l (Or.inr hl)]

theorem banded_column {r : ℝ} (hr : 0 ≤ r) {a d : Matrix ι ι R}
    (ha : Banded f r a) (hd : Banded f r d) (i : Fin 3) :
    Banded f (3*r) (Column.col a d i) := by
  have hres := banded_sub (banded_mono (by linarith : 0 ≤ r+r) (banded_one (R := R) f))
    (banded_mul hd ha)
  have hhalf := banded_smul (1/2) (banded_mul ha hres)
  have hhalf' : Banded f (3*r) ((1/2:ℝ) • (a*(1-d*a))) :=
    banded_mono (by linarith) hhalf
  fin_cases i
  · exact banded_mono (by linarith) hres
  · exact hhalf'
  · exact banded_add (banded_mono (by linarith) ha) hhalf'

theorem banded_row {r : ℝ} (hr : 0 ≤ r) {a d : Matrix ι ι R}
    (ha : Banded f r a) (hd : Banded f r d) (i : Fin 3) :
    Banded f (3*r) (Column.row a d i) := by
  have hres := banded_sub (banded_mono (by linarith : 0 ≤ r+r) (banded_one (R := R) f))
    (banded_mul hd ha)
  have hhalf := banded_smul (1/2) (banded_mul hres hd)
  have hhalf' : Banded f (3*r) ((1/2:ℝ) • ((1-d*a)*d)) :=
    banded_mono (by linarith) hhalf
  fin_cases i
  · exact banded_mono (by linarith) hres
  · exact banded_neg hhalf'
  · exact banded_add (banded_mono (by linarith) hd) hhalf'

theorem localEq_column {r : ℝ} (hr : 0 ≤ r) {a d a' d' : Matrix ι ι R}
    (ha : Banded f r a) (hd : Banded f r d)
    (ha' : LocalEq f c (s+3*r) a a') (hd' : LocalEq f c (s+3*r) d d') (i : Fin 3) :
    LocalEq f c s (Column.col a d i) (Column.col a' d' i) := by
  have hres : LocalEq f c (s+2*r) (1-d*a) (1-d'*a') := by
    refine localEq_sub (localEq_refl _ _ _ _) (localEq_mul hr hd ha ?_ ?_)
    · exact localEq_mono (by linarith) hd'
    · exact localEq_mono (by linarith) ha'
  have hresBand := banded_sub (banded_mono (by linarith : 0 ≤ r+r) (banded_one (R := R) f))
    (banded_mul hd ha)
  have hprod : LocalEq f c s (a*(1-d*a)) (a'*(1-d'*a')) :=
    localEq_mul (by linarith : 0 ≤ 2*r) (banded_mono (by linarith) ha)
      (banded_mono (by linarith) hresBand) (localEq_mono (by linarith) ha') hres
  have hhalf := localEq_smul (1/2) hprod
  fin_cases i
  · exact localEq_mono (by linarith) hres
  · exact hhalf
  · exact localEq_add (localEq_mono (by linarith) ha') hhalf

theorem localEq_row {r : ℝ} (hr : 0 ≤ r) {a d a' d' : Matrix ι ι R}
    (ha : Banded f r a) (hd : Banded f r d)
    (ha' : LocalEq f c (s+3*r) a a') (hd' : LocalEq f c (s+3*r) d d') (i : Fin 3) :
    LocalEq f c s (Column.row a d i) (Column.row a' d' i) := by
  have hres : LocalEq f c (s+2*r) (1-d*a) (1-d'*a') := by
    refine localEq_sub (localEq_refl _ _ _ _) (localEq_mul hr hd ha ?_ ?_)
    · exact localEq_mono (by linarith) hd'
    · exact localEq_mono (by linarith) ha'
  have hresBand := banded_sub (banded_mono (by linarith : 0 ≤ r+r) (banded_one (R := R) f))
    (banded_mul hd ha)
  have hprod : LocalEq f c s ((1-d*a)*d) ((1-d'*a')*d') :=
    localEq_mul (by linarith : 0 ≤ 2*r) (banded_mono (by linarith) hresBand)
      (banded_mono (by linarith) hd) hres (localEq_mono (by linarith) hd')
  have hhalf := localEq_smul (1/2) hprod
  fin_cases i
  · exact localEq_mono (by linarith) hres
  · exact localEq_neg hhalf
  · exact localEq_add (localEq_mono (by linarith) hd') hhalf

theorem localEq_columnProj {r : ℝ} (hr : 0 ≤ r) {a d a' d' : Matrix ι ι R}
    (ha : Banded f r a) (hd : Banded f r d)
    (ha' : LocalEq f c (s+6*r) a a') (hd' : LocalEq f c (s+6*r) d d')
    (i j : Fin 3) : LocalEq f c s (Column.proj a d i j) (Column.proj a' d' i j) := by
  exact localEq_mul (by positivity) (banded_column hr ha hd i) (banded_row hr ha hd j)
    (localEq_column hr ha hd (localEq_mono (by linarith) ha') (localEq_mono (by linarith) hd') i)
    (localEq_row hr ha hd (localEq_mono (by linarith) ha') (localEq_mono (by linarith) hd') j)


section Crossed

variable {G A : Type*} [Group G] [NonUnitalNormedRing A] [NormedSpace ℂ A]
  [CompleteSpace A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
  {α : IsometricAction ℂ G A} [StarRing A] [CStarRing A] [StarModule ℂ A] [α.PreservesStar]

local notation "B" => CutAlgebra α

omit [Fintype ι] [DecidableEq ι] [StarRing A] [CStarRing A] [StarModule ℂ A] [α.PreservesStar] in
theorem propagates_banded {z : ι → EFin G} {r : ℝ} (j : ℕ) {M : Matrix ι ι B}
    (h : Propagates z r M) : Banded (fun i => gap (z i) j) (2*j*r) M := by
  intro i k hgap
  have hc (g : G) : g ∉ PropagationSet z r i k := by
    intro hg
    have hgap' := abs_gap_sub_le (z i) (translate g (z k)) j
    rw [gap_translate] at hgap'
    change dist1 (z i) (translate g (z k)) ≤ r at hg
    have hnon : 0 ≤ (2:ℝ)*j := by positivity
    exact hgap.not_ge (hgap'.trans (mul_le_mul_of_nonneg_left hg hnon))
  apply ofLp_injective 1
  apply Unitization.ext
  · by_contra hn
    exact hc 1 ((h i k).1 hn)
  · apply CrossedProduct.ext
    intro g
    exact (h i k).2 g (hc g)

omit [Fintype ι] [DecidableEq ι] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [StarRing A] [CStarRing A] [StarModule ℂ A] [α.PreservesStar] in
theorem localEq_complex_smul {f : ι → ℝ} {c r : ℝ} (a : ℂ) {M N : Matrix ι ι B}
    (h : LocalEq f c r M N) : LocalEq f c r (a•M) (a•N) := by
  intro i k h'
  simp [h i k h']

omit [StarRing A] [CStarRing A] [StarModule ℂ A] [α.PreservesStar] in
theorem localEq_clutchArgument {f : ι → ℝ} {c r s : ℝ} {v : Matrix ι ι B}
    (hr : 0 ≤ r) (hv : Banded f r v) (D : ι → ℝ) (d : ℝ) (ξ : ℝ)
    (hD : ∀ i, |f i-c| ≤ s+r → D i=d) :
    LocalEq f c s (clutchArgument v D ξ) (clutchArgument v (fun _ => d) ξ) := by
  apply localEq_add (localEq_refl _ _ _ _)
  apply localEq_complex_smul
  intro i k h
  rw [realDiagonal,realDiagonal,Matrix.diagonal_mul,Matrix.diagonal_mul]
  by_cases h' : r < |f i-f k|
  · rw [hv i k h',mul_zero,mul_zero]
  · have hi : |f i-c| ≤ s+r := by
      rcases h with hi | hk
      · linarith
      · have ht := abs_sub_le (f i) (f k) c
        linarith [not_lt.mp h']
    rw [hD i hi]

omit [Fintype ι] [DecidableEq ι] in
theorem localEq_conjTranspose {f : ι → ℝ} {c s : ℝ} {v w : Matrix ι ι B}
    (h : LocalEq f c s v w) : LocalEq f c s vᴴ wᴴ := by
  intro i k h'
  rw [Matrix.conjTranspose_apply,Matrix.conjTranspose_apply,h k i h'.symm]

omit [DecidableEq ι] [StarRing A] [CStarRing A] [StarModule ℂ A] [α.PreservesStar] in
theorem localEq_mul_left_same {f : ι → ℝ} {c s : ℝ} {J v w : Matrix ι ι B}
    (hJ : Banded f 0 J) (h : LocalEq f c s v w) : LocalEq f c s (J*v) (J*w) := by
  intro i k h'
  rw [Matrix.mul_apply,Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro l _
  by_cases hz : 0 < |f i-f l|
  · rw [hJ i l hz,zero_mul,zero_mul]
  · have he : f i=f l := sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm (not_lt.mp hz) (abs_nonneg _)))
    rw [h l k (h'.imp_left fun h => he ▸ h)]

omit [DecidableEq ι] [StarRing A] [CStarRing A] [StarModule ℂ A] [α.PreservesStar] in
theorem localEq_mul_right_same {f : ι → ℝ} {c s : ℝ} {J v w : Matrix ι ι B}
    (hJ : Banded f 0 J) (h : LocalEq f c s v w) : LocalEq f c s (v*J) (w*J) := by
  intro i k h'
  rw [Matrix.mul_apply,Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro l _
  by_cases hz : 0 < |f l-f k|
  · rw [hJ l k hz,mul_zero,mul_zero]
  · have he : f l=f k := sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm (not_lt.mp hz) (abs_nonneg _)))
    rw [h i l (h'.imp_right fun h => he.symm ▸ h)]

omit [DecidableEq ι] in
theorem localEq_sharp {f : ι → ℝ} {c s : ℝ} {J v w : Matrix ι ι B}
    (hJ : Banded f 0 J) (h : LocalEq f c s v w) :
    LocalEq f c s (sharp J v) (sharp J w) :=
  localEq_mul_right_same hJ (localEq_mul_left_same hJ (localEq_conjTranspose h))

theorem cutoffProjection_local {z : ι → EFin G} {r s c : ℝ} {J v : Matrix ι ι B}
    (hr : 0 ≤ r) (hJ : Propagates z 0 J) (hv : Propagates z r v) (j : ℕ)
    (D : ι → ℝ) (d : ℝ) (ξ : ℝ)
    (hD : ∀ i, |gap (z i) j-c| ≤ s+7*(2*j*r) → D i=d)
    (i k : Fin 3) :
    LocalEq (fun i => gap (z i) j) c s
      (cutProjection J v D ξ i k) (cutProjection J v (fun _ => d) ξ i k) := by
  let e := 2*(j:ℝ)*r
  have he : 0 ≤ e := by positivity
  let f := fun i => gap (z i) j
  have hJ' : Banded f 0 J := by simpa [f] using propagates_banded j hJ
  have hv' : Banded f e v := propagates_banded j hv
  have ha : Banded f e (clutchArgument v D ξ) :=
    propagates_banded j (propagates_clutchArgument hr hv D ξ)
  have hd : Banded f e (sharp J (clutchArgument v D ξ)) :=
    propagates_banded j (propagates_sharp (propagates_clutchArgument hr hv D ξ) hJ)
  have haloc : LocalEq f c (s+6*e) (clutchArgument v D ξ) (clutchArgument v (fun _ => d) ξ) :=
    localEq_clutchArgument he hv' D d ξ (fun i hi => hD i (by change _ ≤ _ at hi ⊢; linarith))
  exact localEq_columnProj he ha hd haloc (localEq_sharp hJ' haloc) i k

theorem cutProjection_zeroCut (J v : Matrix ι ι B) (hJJ : J*J=1) (ξ : ℝ) :
    cutProjection J v (fun _ => 0) ξ = Column.third (Matrix ι ι B) := by
  have hD : realDiagonal (R := B) (fun _ : ι => 0) = 0 := by ext; simp [realDiagonal]
  have ha : clutchArgument v (fun _ => 0) ξ = 1 := by simp [clutchArgument,hD]
  have hd : sharp J (1 : Matrix ι ι B) = 1 := by simp [sharp,hJJ]
  rw [cutProjection,ha,hd]
  exact columnProj_of_inverse _ _ (by simp) (by simp)

def cutCenter (z : ι → EFin G) (j : ℕ) (shift t : ℝ) (i : ι) : ℝ :=
  t-shift*gap (z i) j

def cutoffChi (z : ι → EFin G) (j : ℕ) (δ shift t : ℝ) (i : ι) : ℝ :=
  chi δ (cutCenter z j shift t i)

def cutoffEta (z : ι → EFin G) (j : ℕ) (δ shift t : ℝ) (i : ι) : ℝ :=
  eta δ (cutCenter z j shift t i)

def negativeBranchMask (z : ι → EFin G) (j : ℕ) (δ shift t : ℝ) (i : ι) : ℝ :=
  if cutCenter z j shift t i < 0 then 1-cutoffEta z j δ shift t i else 0

omit [Fintype ι] [DecidableEq ι] [Group G] in
theorem negativeBranchMask_nonneg (z : ι → EFin G) (j : ℕ) (δ shift t : ℝ) (i : ι) :
    0 ≤ negativeBranchMask z j δ shift t i := by
  unfold negativeBranchMask cutoffEta eta
  split
  · exact sub_nonneg.mpr (ramp_le_one _)
  · exact le_rfl

omit [Fintype ι] [DecidableEq ι] [Group G] in
theorem negativeBranchMask_le_one (z : ι → EFin G) (j : ℕ) (δ shift t : ℝ) (i : ι) :
    negativeBranchMask z j δ shift t i ≤ 1 := by
  unfold negativeBranchMask cutoffEta eta
  split
  · linarith [ramp_nonneg ((3*δ - |cutCenter z j shift t i|)/δ)]
  · norm_num

omit [Fintype ι] [DecidableEq ι] [Group G] in
theorem inactive_cutoff_branch {z : ι → EFin G} {j : ℕ} {r δ shift t : ℝ}
    (hr : 0 ≤ r) (hsmall : 7*(2*(j:ℝ)*r) < δ) (hs : 0 ≤ shift) (hs' : shift ≤ 1)
    (i k : ι) (hnear : |gap (z k) j - gap (z i) j| ≤ 7*(2*(j:ℝ)*r))
    (hη : cutoffEta z j δ shift t i ≠ 1) :
    cutoffChi z j δ shift t k = if cutCenter z j shift t i < 0 then 1 else 0 := by
  have hδ : 0 < δ := lt_of_le_of_lt (by positivity) hsmall
  have hh : 2*δ < |cutCenter z j shift t i| := by
    by_contra! h
    exact hη (eta_of_le hδ h)
  have hdiff : |cutCenter z j shift t k - cutCenter z j shift t i| < δ := by
    have he : cutCenter z j shift t k - cutCenter z j shift t i =
        -shift*(gap (z k) j-gap (z i) j) := by unfold cutCenter; ring
    rw [he,abs_mul,abs_neg,abs_of_nonneg hs]
    exact ((mul_le_of_le_one_left (abs_nonneg _) hs').trans hnear).trans_lt hsmall
  by_cases h : cutCenter z j shift t i < 0
  · rw [ite_eq_left h]
    unfold cutoffChi
    apply chi_of_le hδ
    rw [abs_of_neg h] at hh
    linarith [(abs_lt.mp hdiff).2]
  · rw [ite_eq_right h]
    unfold cutoffChi
    apply chi_of_ge hδ
    rw [abs_of_nonneg (not_lt.mp h)] at hh
    linarith [(abs_lt.mp hdiff).1]

theorem cutoffProjection_inactive {z : ι → EFin G} {J v : Matrix ι ι B}
    {r δ shift t : ℝ} (hr : 0 ≤ r) (hJ : Propagates z 0 J) (hv : Propagates z r v)
    (j : ℕ) (hsmall : 7*(2*(j:ℝ)*r) < δ) (hs : 0 ≤ shift) (hs' : shift ≤ 1)
    (ξ : ℝ) (s q : Fin 3) (i k l : ι) (hil : i=l ∨ k=l)
    (hη : cutoffEta z j δ shift t l ≠ 1) :
    cutProjection J v (cutoffChi z j δ shift t) ξ s q i k =
      cutProjection J v (fun _ => if cutCenter z j shift t l < 0 then 1 else 0) ξ s q i k := by
  apply cutoffProjection_local (r := r) (s := 0) (c := gap (z l) j) hr hJ hv j
  · intro k hk
    exact inactive_cutoff_branch hr hsmall hs hs' l k (by linarith) hη
  · rcases hil with h | h
    · exact Or.inl (by subst i; simp)
    · exact Or.inr (by subst k; simp)

theorem cutoffProjection_difference_left {z : ι → EFin G} {J v : Matrix ι ι B}
    {r δ shift t : ℝ} (hr : 0 ≤ r) (hJ : Propagates z 0 J) (hJJ : J*J=1) (hv : Propagates z r v)
    (j : ℕ) (hsmall : 7*(2*(j:ℝ)*r) < δ) (hs : 0 ≤ shift) (hs' : shift ≤ 1)
    (ξ : ℝ) (s q : Fin 3) :
    realDiagonal (fun i => 1-cutoffEta z j δ shift t i) *
      (cutProjection J v (cutoffChi z j δ shift t) ξ s q - Column.third (Matrix ι ι B) s q) =
    realDiagonal (negativeBranchMask z j δ shift t) *
      (cutProjection J v (fun _ => 1) ξ s q - Column.third (Matrix ι ι B) s q) := by
  ext i k
  simp only [realDiagonal,Matrix.diagonal_mul,Matrix.sub_apply]
  by_cases he : cutoffEta z j δ shift t i = 1
  · simp [he,negativeBranchMask]
  · have hc := cutoffProjection_inactive hr hJ hv j hsmall hs hs' ξ s q i k i (Or.inl rfl) he
    by_cases hn : cutCenter z j shift t i < 0
    · simpa [negativeBranchMask,hn] using congrArg (fun x => algebraMap ℂ B ((1-cutoffEta z j δ shift t i : ℝ) : ℂ) * (x-Column.third (Matrix ι ι B) s q i k)) (by simpa [hn] using hc)
    · rw [ite_eq_right hn,cutProjection_zeroCut J v hJJ] at hc
      simp [negativeBranchMask,hn,hc]

theorem cutoffProjection_difference_right {z : ι → EFin G} {J v : Matrix ι ι B}
    {r δ shift t : ℝ} (hr : 0 ≤ r) (hJ : Propagates z 0 J) (hJJ : J*J=1) (hv : Propagates z r v)
    (j : ℕ) (hsmall : 7*(2*(j:ℝ)*r) < δ) (hs : 0 ≤ shift) (hs' : shift ≤ 1)
    (ξ : ℝ) (s q : Fin 3) :
    (cutProjection J v (cutoffChi z j δ shift t) ξ s q - Column.third (Matrix ι ι B) s q) *
      realDiagonal (fun i => 1-cutoffEta z j δ shift t i) =
    (cutProjection J v (fun _ => 1) ξ s q - Column.third (Matrix ι ι B) s q) *
      realDiagonal (negativeBranchMask z j δ shift t) := by
  ext i k
  simp only [realDiagonal,Matrix.mul_diagonal,Matrix.sub_apply]
  by_cases he : cutoffEta z j δ shift t k = 1
  · simp [he,negativeBranchMask]
  · have hc := cutoffProjection_inactive hr hJ hv j hsmall hs hs' ξ s q i k k (Or.inr rfl) he
    by_cases hn : cutCenter z j shift t k < 0
    · simpa [negativeBranchMask,hn] using congrArg (fun x => (x-Column.third (Matrix ι ι B) s q i k) * algebraMap ℂ B ((1-cutoffEta z j δ shift t k : ℝ) : ℂ)) (by simpa [hn] using hc)
    · rw [ite_eq_right hn,cutProjection_zeroCut J v hJJ] at hc
      simp [negativeBranchMask,hn,hc]

end Crossed

end Novikov.Cut
