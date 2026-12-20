module

public import NovikovDefinitions.ScalarPairing

public import NovikovDefinitions.KernelEstimates

public import Novikov.BottSupport
public import Novikov.Correction
public import Novikov.WittHomotopy

@[expose] public section

noncomputable section

open scoped Matrix Matrix.Norms.Operator Topology Classical
open Filter Matrix Bost WithLp Novikov.Cut

namespace Novikov.Moment

variable {G A ι : Type*} [Group G] [NonUnitalNormedRing A] [NormedSpace ℂ A]
  [CompleteSpace A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
  {α : IsometricAction ℂ G A} [Fintype ι] [DecidableEq ι]

local notation "B" => CutAlgebra α
local notation "M" => Matrix ι ι B

def RadiusBound (L : G → ℝ) (r : ℝ) (a : M) : Prop :=
  MatrixSupported (fun _ _ => {g | L g ≤ r}) a

omit [DecidableEq ι] [CompleteSpace A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [Fintype ι] in
theorem radius_mono {L : G → ℝ} {r s : ℝ} {a : M} (hrs : r ≤ s) (ha : RadiusBound L r a) :
    RadiusBound L s a :=
  matrixSupported_mono (fun _ _ _ hg => hg.trans hrs) ha

omit [DecidableEq ι] [Fintype ι] in
theorem radius_add {L : G → ℝ} {r : ℝ} {a b : M} (ha : RadiusBound L r a) (hb : RadiusBound L r b) :
    RadiusBound L r (a+b) := matrixSupported_add ha hb

omit [DecidableEq ι] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [Fintype ι] in
theorem radius_neg {L : G → ℝ} {r : ℝ} {a : M} (ha : RadiusBound L r a) :
    RadiusBound L r (-a) := matrixSupported_neg ha

omit [Fintype ι] [DecidableEq ι] in
theorem radius_sub {L : G → ℝ} {r : ℝ} {a b : M} (ha : RadiusBound L r a) (hb : RadiusBound L r b) :
    RadiusBound L r (a-b) := by rw [sub_eq_add_neg]; exact radius_add ha (radius_neg hb)

omit [DecidableEq ι] in
theorem radius_mul {L : G → ℝ} {r s : ℝ} {a b : M} (hL : ∀ g h, L (g*h)≤L g+L h)
    (ha : RadiusBound L r a) (hb : RadiusBound L s b) :
    RadiusBound L (r+s) (a*b) :=
  matrixSupported_mul ha hb fun _ _ _ g hg h hh => (hL g h).trans (add_le_add hg hh)

omit [Fintype ι] in
theorem radius_one {L : G → ℝ} (hL : L 1=0) : RadiusBound L 0 (1 : M) :=
  matrixSupported_one fun _ => by simp [hL]

omit [DecidableEq ι] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [Fintype ι] in
theorem radius_smul {L : G → ℝ} {r : ℝ} (c : ℂ) {a : M} (ha : RadiusBound L r a) :
    RadiusBound L r (c • a) := matrixSupported_smul c ha

omit [Fintype ι] [DecidableEq ι] in
theorem radius_nsmul {L : G → ℝ} {r : ℝ} (c : ℕ) {a : M} (ha : RadiusBound L r a) :
    RadiusBound L r (c • a) := by
  induction c with
  | zero => simpa only [zero_nsmul,RadiusBound] using matrixSupported_zero (α := α) (ι := ι) (fun _ _ => {g | L g≤r})
  | succ c ih => rw [succ_nsmul]; exact radius_add ih ha

theorem radius_pow {L : G → ℝ} (hL1 : L 1=0) (hL : ∀ g h, L (g*h)≤L g+L h)
    {r : ℝ} {a : M} (ha : RadiusBound L r a) (n : ℕ) :
    RadiusBound L ((n:ℝ)*r) (a^n) := by
  induction n with
  | zero => simpa using radius_one (α := α) (ι := ι) hL1
  | succ n ih =>
    rw [pow_succ,Nat.cast_succ,add_mul,one_mul]
    exact radius_mul hL ih ha

omit [DecidableEq ι] [Fintype ι] in
theorem radius_star [StarRing A] [CStarRing A] [α.PreservesStar] [StarModule ℂ A]
    {L : G → ℝ} (hLinv : ∀ g, L g⁻¹=L g) {r : ℝ} {a : M} (ha : RadiusBound L r a) :
    RadiusBound L r aᴴ :=
  matrixSupported_star (fun _ _ g hg => by simpa only [Set.mem_ofPred_eq,hLinv] using hg) ha

theorem coefficient_norm_le (i j : ι) (g : G) (a : M) : ‖coefficient i j g a‖ ≤ ‖a‖ := by
  have h := CrossedProduct.norm_apply_le (ofLp (a i j)).snd g
  have he : ‖(ofLp (a i j)).snd‖ ≤ ‖a i j‖ := by
    rw [unitization_norm_def]; exact le_add_of_nonneg_left (norm_nonneg _)
  exact h.trans (he.trans (Ell1.matrix_norm_entry_le a i j))

def coefficientAdd (i j : ι) (g : G) : M →+ A where
  toFun := coefficient i j g
  map_zero' := by simp [coefficient]
  map_add' a b := by simp [coefficient,ofLp_add]

theorem continuous_coefficient (i j : ι) (g : G) : Continuous (coefficient i j g : M → A) :=
  AddMonoidHomClass.continuous_of_bound (coefficientAdd i j g) 1 fun a => by
    change ‖coefficient i j g a‖ ≤ 1*‖a‖
    simpa using coefficient_norm_le i j g a

omit [CompleteSpace A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [Fintype ι] [DecidableEq ι] in
theorem coefficient_summable (i j : ι) (a : M) : Summable fun g => ‖coefficient i j g a‖ :=
  CrossedProduct.summable_norm _

theorem coefficient_sum_le (i j : ι) (a : M) : ∑' g, ‖coefficient i j g a‖ ≤ ‖a‖ := by
  change ∑' g, ‖(ofLp (a i j)).snd g‖ ≤ ‖a‖
  rw [← CrossedProduct.norm_eq_tsum]
  refine le_trans ?_ (Ell1.matrix_norm_entry_le a i j)
  rw [unitization_norm_def]
  exact le_add_of_nonneg_left (norm_nonneg _)

theorem weighted_coefficient_bound {L : G → ℝ} {r κ : ℝ} (hκ : 0 ≤ κ)
    {a : M} (ha : RadiusBound L r a) (i j : ι) :
    Summable (fun g => Real.exp (κ*L g)*‖coefficient i j g a‖) ∧
    (∑' g, Real.exp (κ*L g)*‖coefficient i j g a‖) ≤ Real.exp (κ*r)*‖a‖ := by
  have hpoint (g : G) : Real.exp (κ*L g)*‖coefficient i j g a‖ ≤
      Real.exp (κ*r)*‖coefficient i j g a‖ := by
    by_cases hg : L g≤r
    · exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hg hκ)) (norm_nonneg _)
    · have hz : coefficient i j g a=0 := (ha i j).2 g hg
      simp [hz]
  have hsum : Summable (fun g => Real.exp (κ*L g)*‖coefficient i j g a‖) :=
    Summable.of_nonneg_of_le (fun _ => by positivity) hpoint ((coefficient_summable i j a).mul_left _)
  refine ⟨hsum,(hsum.tsum_le_tsum hpoint ((coefficient_summable i j a).mul_left _)).trans ?_⟩
  rw [(coefficient_summable i j a).tsum_mul_left]
  exact mul_le_mul_of_nonneg_left (coefficient_sum_le i j a) (Real.exp_pos _).le

theorem moment_of_series {L : G → ℝ} {κ : ℝ} (hκ : 0 ≤ κ)
    {T : ℕ → M} {a : M} {r : ℕ → ℝ}
    (hT : HasSum T a) (hr : ∀ n, 0 ≤ r n) (hbound : ∀ n, RadiusBound L (r n) (T n))
    (hmajor : Summable fun n => Real.exp (κ*r n)*‖T n‖) (i j : ι) :
    Summable fun g => Real.exp (κ*L g)*‖coefficient i j g a‖ := by
  have hnorm : Summable fun n => ‖T n‖ := Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun n => le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp (mul_nonneg hκ (hr n)))) hmajor
  have hnormg (g : G) : Summable fun n => ‖coefficient i j g (T n)‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => coefficient_norm_le i j g (T n)) hnorm
  have hcoeff (g : G) : HasSum (fun n => coefficient i j g (T n)) (coefficient i j g a) :=
    hT.map (coefficientAdd i j g) (continuous_coefficient i j g)
  let c (n : ℕ) (g : G) := Real.exp (κ*L g)*‖coefficient i j g (T n)‖
  have hc (n : ℕ) := weighted_coefficient_bound hκ (hbound n) i j
  have hpoint (g : G) : Real.exp (κ*L g)*‖coefficient i j g a‖ ≤ ∑' n, c n g := by
    rw [← (hcoeff g).tsum_eq]
    unfold c
    rw [(hnormg g).tsum_mul_left]
    exact mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm (hnormg g)) (Real.exp_pos _).le
  have hsum (g : G) : Summable fun n => c n g := (hnormg g).mul_left _
  apply summable_of_sum_le (c := ∑' n, Real.exp (κ*r n)*‖T n‖) (fun _ => by positivity)
  intro S
  calc
    _ ≤ ∑ g ∈ S, ∑' n, c n g := Finset.sum_le_sum fun g _ => hpoint g
    _ = ∑' n, ∑ g ∈ S, c n g := (Summable.tsum_finsetSum fun g _ => hsum g).symm
    _ ≤ _ := (summable_sum fun g _ => hsum g).tsum_le_tsum
      (fun n => ((hc n).1.sum_le_tsum S fun _ _ => by positivity).trans (hc n).2) hmajor

theorem moment_of_corrected {L : G → ℝ} (hL1 : L 1=0)
    (hL : ∀ g h, L (g*h)≤L g+L h) {r : ℝ} (hr : 0 ≤ r)
    (v : M) (hv : RadiusBound L r v) (hd : 4*‖v-v*v‖<1) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ i j,
      Summable fun g => Real.exp (κ*L g)*‖coefficient i j g (Novikov.idemFix v)‖ := by
  let y := v-v*v
  let b := v+v-1
  have hy : RadiusBound L (r+r) y :=
    radius_sub (radius_mono (by linarith) hv) (radius_mul hL hv hv)
  have hb : RadiusBound L r b :=
    radius_sub (radius_add hv hv) (radius_mono hr (radius_one hL1))
  have hcont : Continuous (fun κ : ℝ => Real.exp (κ*(r+r))*(4*‖y‖)) := by fun_prop
  have hzero : Real.exp ((0:ℝ)*(r+r))*(4*‖y‖)<1 := by simpa [y] using hd
  have hm : {κ : ℝ | Real.exp (κ*(r+r))*(4*‖y‖)<1} ∈ 𝓝 0 :=
    hcont.continuousAt.preimage_mem_nhds (Iio_mem_nhds hzero)
  obtain ⟨δ,hδ,hδsub⟩ := Metric.mem_nhds_iff.mp hm
  let κ := δ/2
  have hκ : 0 < κ := by unfold κ; positivity
  have hsmall : Real.exp (κ*(r+r))*(4*‖y‖)<1 := by
    apply hδsub
    simp only [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos hκ]
    unfold κ
    linarith
  let T (n : ℕ) : M := b*(Novikov.tc n • y^n)
  let R (n : ℕ) : ℝ := r+(n:ℝ)*(r+r)
  have hT : HasSum T (b*Novikov.hT y) :=
    ((Novikov.summable_norm_tc hd).of_norm.hasSum.mul_left b)
  have hR (n : ℕ) : 0 ≤ R n := by dsimp [R]; positivity
  have hTR (n : ℕ) : RadiusBound L (R n) (T n) :=
    radius_mul hL hb (radius_nsmul _ (radius_pow hL1 hL hy n))
  have hmajor : Summable fun n => Real.exp (κ*R n)*‖T n‖ := by
    have hgeo := summable_geometric_of_lt_one (by positivity : 0 ≤ Real.exp (κ*(r+r))*(4*‖y‖)) hsmall
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_)
      (hgeo.mul_left (Real.exp (κ*r)*‖b‖))
    calc
      _ ≤ Real.exp (κ*R n)*(‖b‖*(4*‖y‖)^n) :=
        mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans
          (mul_le_mul_of_nonneg_left (Novikov.norm_tc_term_le y n) (norm_nonneg _))) (Real.exp_pos _).le
      _ = _ := by
        unfold R
        rw [mul_add, Real.exp_add, show κ*((n:ℝ)*(r+r))=(n:ℝ)*(κ*(r+r)) by ring,
          Real.exp_nat_mul,mul_pow]
        ring
  refine ⟨κ,hκ,fun i j => ?_⟩
  have h₁ := (weighted_coefficient_bound hκ.le hv i j).1
  have h₂ := moment_of_series hκ.le hT hR hTR hmajor i j
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun g => ?_) (h₁.add h₂)
  change Real.exp (κ*L g)*‖coefficient i j g (v+b*Novikov.hT y)‖ ≤ _
  have hcoef : coefficient i j g (v+b*Novikov.hT y)=coefficient i j g v+coefficient i j g (b*Novikov.hT y) :=
    map_add (coefficientAdd i j g) _ _
  rw [hcoef,← mul_add]
  exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (Real.exp_pos _).le

theorem finite_radius_entry_approx (L : G → ℝ) (hL0 : ∀ g, 0 ≤ L g) (hL1 : L 1=0)
    (a : B) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ, 0 ≤ r ∧ ∃ b : B, EntrySupported {g | L g≤r} b ∧ ‖a-b‖<ε := by
  let x := (ofLp a).snd
  have hsum := CrossedProduct.hasSum_single x
  obtain ⟨S,hS⟩ := (Metric.tendsto_nhds.mp hsum ε hε).exists
  let r := ∑ g ∈ S, L g
  let b : B := toLp 1 ⟨(ofLp a).fst, ∑ g ∈ S, CrossedProduct.single (α := α) g (x g)⟩
  have hr : 0 ≤ r := Finset.sum_nonneg fun g _ => hL0 g
  refine ⟨r,hr,b,⟨fun _ => by simp [hL1,hr],?_⟩,?_⟩
  · intro g hg
    change (∑ h ∈ S, CrossedProduct.single (α := α) h (x h)) g=0
    rw [← CrossedProduct.eval_apply, map_sum]
    simp only [CrossedProduct.eval_apply]
    apply Finset.sum_eq_zero
    intro h hh
    apply CrossedProduct.single_apply_of_ne
    intro he
    subst h
    exact hg (Finset.single_le_sum (fun k _ => hL0 k) hh)
  · rw [unitization_norm_def]
    change ‖(ofLp a).fst-(ofLp a).fst‖ + ‖x-(∑ g∈S,CrossedProduct.single (α := α) g (x g))‖ < ε
    rw [sub_self,norm_zero,zero_add,← dist_eq_norm,dist_comm]
    exact hS

theorem finite_radius_matrix_approx (L : G → ℝ) (hL0 : ∀ g, 0 ≤ L g) (hL1 : L 1=0)
    (p : M) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ, 0 ≤ r ∧ ∃ q : M, RadiusBound L r q ∧ ‖p-q‖<ε := by
  let C : ℝ := Fintype.card ι * (Fintype.card ι : ℝ)
  let δ := ε/(C+1)
  have hC : 0 ≤ C := by positivity
  have hδ : 0 < δ := div_pos hε (by positivity)
  choose r hr q he hq using fun i j => finite_radius_entry_approx L hL0 hL1 (p i j) hδ
  let R := ∑ i, ∑ j, r i j
  have hR : 0 ≤ R := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hr i j
  refine ⟨R,hR,Matrix.of q,?_ ,?_⟩
  · intro i j
    have hij : r i j≤R := (Finset.single_le_sum (fun k _ => hr i k) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (fun k _ => Finset.sum_nonneg fun l _ => hr k l) (Finset.mem_univ i))
    exact entry_mono (fun _ hg => hg.trans hij) (he i j)
  · calc
      _ ≤ ∑ i, ∑ j, ‖(p-Matrix.of q) i j‖ := Ell1.matrix_norm_le_sum _
      _ ≤ ∑ _i : ι, ∑ _j : ι, δ := Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => (hq i j).le
      _ = C*δ := by simp [C]; ring
      _ < ε := by dsimp [δ]; rw [← mul_div_assoc,div_lt_iff₀ (by positivity)]; nlinarith

def coefficientMatrix (a : M) (g : G) : Matrix ι ι A := Matrix.of (fun i j => coefficient i j g a)

def scalarMatrix (a : M) : Matrix ι ι ℂ := Matrix.of (fun i j => (ofLp (a i j)).fst)

omit [CompleteSpace A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [DecidableEq ι] in
theorem coefficientMatrix_norm_le (a : M) (g : G) :
    ‖coefficientMatrix a g‖ ≤ ∑ i, ∑ j, ‖coefficient i j g a‖ := by
  let C : ℝ := ∑ i, ∑ j, ‖coefficient i j g a‖
  have hC : 0 ≤ C := by positivity
  have h : ‖(coefficientMatrix a g)‖₊ ≤ C.toNNReal := by
    rw [Matrix.linfty_opNNNorm_def]
    apply Finset.sup_le
    intro i hi
    apply NNReal.coe_le_coe.mp
    rw [Real.coe_toNNReal _ hC]
    simp only [NNReal.coe_sum,coe_nnnorm,coefficientMatrix,Matrix.of_apply]
    exact Finset.single_le_sum (f := fun k : ι => ∑ l : ι, ‖coefficient k l g a‖) (fun k _ => Finset.sum_nonneg fun l _ => norm_nonneg _) hi
  exact (NNReal.coe_le_coe.2 h).trans_eq (Real.coe_toNNReal C hC)

omit [CompleteSpace A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] in
theorem matrix_moment_of_entries (L : G → ℝ) (κ : ℝ) (a : M)
    (hm : ∀ i j, Summable (fun g => Real.exp (κ*L g)*‖coefficient i j g a‖)) :
    Summable (fun g => Real.exp (κ*L g) * (‖coefficientMatrix a g‖+
      if g=1 then ‖scalarMatrix a‖ else 0)) := by
  have hm₁ : Summable fun g => Real.exp (κ*L g)*‖coefficientMatrix a g‖ := by
    have hs : Summable fun g => ∑ i : ι, ∑ j : ι, Real.exp (κ*L g)*‖coefficient i j g a‖ :=
      summable_sum fun i _ => summable_sum fun j _ => hm i j
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun g => ?_) hs
    simp_rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (coefficientMatrix_norm_le a g) (Real.exp_pos _).le
  have hm₂ : Summable fun g : G => Real.exp (κ*L g)*(if g=1 then ‖scalarMatrix a‖ else 0) := by
    exact summable_of_ne_finset_zero (s := {1}) (fun g hg => by
      simp [show g≠1 from fun he => hg (by simp [he])])
  simpa only [mul_add] using hm₁.add hm₂

omit [Fintype ι] [DecidableEq ι] in
theorem coefficientExpansion (a : M) : HasSum (coefficientTerm a) a := by
  have entry (x : B) :
      HasSum (fun g : G => toLp 1 (⟨if g=1 then (ofLp x).fst else 0,
        CrossedProduct.single (α := α) g ((ofLp x).snd g)⟩ : Unitization ℂ (CrossedProduct α))) x := by
    let f : CrossedProduct α →+ B :=
      { toFun := fun y => toLp 1 (y : Unitization ℂ (CrossedProduct α))
        map_zero' := by apply ofLp_injective 1; simp
        map_add' := by intro y z; apply ofLp_injective 1; simp }
    have hf : Continuous f := unitization_isometry_inr.continuous
    have h₁ := (CrossedProduct.hasSum_single (ofLp x).snd).map f hf
    let s : B := toLp 1 (⟨(ofLp x).fst,0⟩ : Unitization ℂ (CrossedProduct α))
    have h₂ : HasSum (fun g : G => if g=1 then s else 0) s := by
      simpa using (hasSum_sum_of_ne_finset_zero (s := {1})
        (f := fun g : G => if g=1 then s else 0)
        (fun g hg => ite_eq_right (by simpa using hg)))
    have he : s+f (ofLp x).snd=x := by
      apply ofLp_injective 1
      apply Unitization.ext <;> simp [s,f,ofLp_add]
    rw [← he]
    refine (h₂.add h₁).congr_fun fun g => ?_
    apply ofLp_injective 1
    apply Unitization.ext <;> by_cases hg : g=1 <;> simp [hg,s,f,ofLp_add]
  unfold HasSum
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  simpa only [HasSum,coefficientTerm,Matrix.of_apply,coefficient,Matrix.sum_apply] using entry (a i j)

section SelfAdjoint

variable [StarRing A] [CStarRing A] [α.PreservesStar] [StarModule ℂ A]

local instance : StarModule ℂ B where
  star_smul c b := by
    apply ofLp_injective 1
    change star (c • ofLp b)=star c • star (ofLp b)
    exact star_smul c (ofLp b)

omit [Fintype ι] [DecidableEq ι] in
theorem scalarPairing_star (J : Matrix ι ι ℂ) (hJ : Jᴴ=J) :
    (scalarPairing (α := α) J)ᴴ=scalarPairing J := by
  ext i j
  change star (algebraMap ℂ B (J j i))=algebraMap ℂ B (J i j)
  rw [← algebraMap_star_comm]
  exact congrArg (algebraMap ℂ B) (congrFun (congrFun hJ i) j)

omit [StarRing A] [CStarRing A] [α.PreservesStar] [StarModule ℂ A] in
theorem scalarPairing_sq (J : Matrix ι ι ℂ) (hJ : J*J=1) :
    (scalarPairing (α := α) J)*scalarPairing J=1 := by
  change (algebraMap ℂ B).mapMatrix J*(algebraMap ℂ B).mapMatrix J=1
  rw [← map_mul,hJ,map_one]

omit [Fintype ι] [DecidableEq ι] [StarRing A] [CStarRing A] [α.PreservesStar] [StarModule ℂ A] in
theorem scalarPairing_radius (L : G → ℝ) (hL1 : L 1=0) (J : Matrix ι ι ℂ) :
    RadiusBound L 0 (scalarPairing (α := α) J) := by
  intro i j
  change EntrySupported {g | L g≤0} (algebraMap ℂ B (J i j))
  rw [Algebra.algebraMap_eq_smul_one]
  exact entry_smul _ (entry_one (by simp [hL1]))

def symmetrize (J a : M) : M := (1/2:ℂ) • (a+J*aᴴ*J)

theorem symmetrize_star (J a : M) (hJ : Jᴴ=J) (hJJ : J*J=1) :
    (symmetrize J a)ᴴ*J=J*symmetrize J a := by
  have hc : star (1/2:ℂ)=1/2 := by simp
  simp only [symmetrize,conjTranspose_smul,hc,conjTranspose_add,conjTranspose_mul,
    conjTranspose_conjTranspose,hJ,Matrix.smul_mul,Matrix.mul_smul,Matrix.add_mul,Matrix.mul_add]
  rw [Matrix.mul_assoc J (a*J) J,Matrix.mul_assoc a J J,hJJ,Matrix.mul_one]
  rw [← Matrix.mul_assoc J (J*aᴴ) J,← Matrix.mul_assoc J J aᴴ,hJJ,Matrix.one_mul,add_comm]

theorem symmetrize_fixed (J p : M) (hJJ : J*J=1) (hpJ : pᴴ*J=J*p) : symmetrize J p=p := by
  rw [symmetrize,Matrix.mul_assoc J pᴴ J,hpJ,← Matrix.mul_assoc,hJJ,Matrix.one_mul]
  module

omit [DecidableEq ι] in
theorem symmetrize_radius (L : G → ℝ) (hLinv : ∀ g, L g⁻¹=L g)
    (hL : ∀ g h, L (g*h)≤L g+L h) {r : ℝ} (J a : M)
    (hJ : RadiusBound L 0 J) (ha : RadiusBound L r a) :
    RadiusBound L r (symmetrize J a) := by
  have h := radius_mul hL (radius_mul hL hJ (radius_star hLinv ha)) hJ
  rw [zero_add,add_zero] at h
  exact radius_smul _ (radius_add ha h)

theorem exists_moment_projection (L : G → ℝ) (hL0 : ∀ g, 0 ≤ L g) (hL1 : L 1=0)
    (hLinv : ∀ g, L g⁻¹=L g) (hL : ∀ g h, L (g*h)≤L g+L h)
    (p : M) (Jc : Matrix ι ι ℂ)
    (hp : p*p=p) (hJc : Jcᴴ=Jc) (hJc2 : Jc*Jc=1)
    (hpJ : pᴴ*scalarPairing Jc=scalarPairing Jc*p) :
    ∃ (q : M) (κ : ℝ), 0 < κ ∧ q*q=q ∧
      qᴴ*scalarPairing Jc=scalarPairing Jc*q ∧ ‖p-q‖<1 ∧
      ∀ i j, Summable fun g => Real.exp (κ*L g)*‖coefficient i j g q‖ := by
  let J := scalarPairing (α := α) Jc
  have hJ : Jᴴ=J := scalarPairing_star Jc hJc
  have hJJ : J*J=1 := scalarPairing_sq Jc hJc2
  have hJR : RadiusBound L 0 J := scalarPairing_radius L hL1 Jc
  have hfix : symmetrize J p=p := symmetrize_fixed J p hJJ hpJ
  let : @ContinuousStar M (@UniformSpace.toTopologicalSpace _
      (@PseudoMetricSpace.toUniformSpace _
        (@SeminormedRing.toPseudoMetricSpace _ (@NormedRing.toSeminormedRing _ Matrix.linftyOpNormedRing)))) inferInstance :=
    inferInstanceAs (@ContinuousStar M instTopologicalSpaceMatrix inferInstance)
  have hct : Continuous (fun x : M => xᴴ) := continuous_star
  have hcs : Continuous (symmetrize J) := by
    unfold symmetrize
    exact (continuous_const : Continuous (fun _ : M => (1/2:ℂ))).smul (continuous_id.add ((continuous_const.mul hct).mul continuous_const))
  have hcf : ContinuousAt Novikov.idemFix (symmetrize J p) :=
    Novikov.continuousAt_idemFix (by rw [hfix,hp,sub_self,norm_zero,mul_zero]; norm_num)
  have hnear : ∀ᶠ a in 𝓝 p, ‖p-Novikov.idemFix (symmetrize J a)‖<1 := by
    have h := hcf.comp (hcs.continuousAt : ContinuousAt (symmetrize J) p)
    change Tendsto (fun a => Novikov.idemFix (symmetrize J a)) (𝓝 p)
      (𝓝 (Novikov.idemFix (symmetrize J p))) at h
    rw [hfix,Novikov.idemFix_of_idem hp] at h
    filter_upwards [Metric.tendsto_nhds.mp h 1 zero_lt_one] with a ha
    simpa only [dist_comm _ p,dist_eq_norm] using ha
  have herr : ∀ᶠ a in 𝓝 p, 4*‖symmetrize J a-symmetrize J a*symmetrize J a‖<1 := by
    have hc : Continuous (fun a => 4*‖symmetrize J a-symmetrize J a*symmetrize J a‖) :=
      continuous_const.mul ((hcs.sub (hcs.mul hcs)).norm)
    have h := hc.continuousAt (x := p)
    rw [ContinuousAt,hfix,hp,sub_self,norm_zero,mul_zero] at h
    exact h (Iio_mem_nhds zero_lt_one)
  obtain ⟨ε,hε,hεsub⟩ := Metric.mem_nhds_iff.mp (hnear.and herr)
  obtain ⟨r,hr,a,ha,hpa⟩ := finite_radius_matrix_approx L hL0 hL1 p hε
  obtain ⟨hn,he⟩ := hεsub (by simpa only [Metric.mem_ball,dist_comm _ p,dist_eq_norm] using hpa)
  let b := symmetrize J a
  have hb : RadiusBound L r b := symmetrize_radius L hLinv hL J a hJR ha
  obtain ⟨κ,hκ,hκb⟩ := moment_of_corrected hL1 hL hr b hb he
  exact ⟨Novikov.idemFix b,κ,hκ,Novikov.idemFix_mul_self he,
    Novikov.star_idemFix_intertwine (symmetrize_star J a hJ hJJ),hn,hκb⟩

theorem exponential_moment (L : G → ℝ) (hL0 : ∀ g, 0 ≤ L g) (hL1 : L 1=0)
    (hLinv : ∀ g, L g⁻¹=L g) (hL : ∀ g h, L (g*h)≤L g+L h)
    (p : M) (Jc : Matrix ι ι ℂ) (hp : p*p=p) (hJc : Jcᴴ=Jc)
    (hJc2 : Jc*Jc=1) (hpJ : pᴴ*scalarPairing Jc=scalarPairing Jc*p) :
    ∃ (q : M) (κ : ℝ), 0 < κ ∧ q*q=q ∧ qᴴ*scalarPairing Jc=scalarPairing Jc*q ∧
      HasSum (coefficientTerm q) q ∧
      (Summable (fun g => Real.exp (κ*L g)*(‖coefficientMatrix q g‖+
        if g=1 then ‖scalarMatrix q‖ else 0))) ∧
      ∃ u v : M, u*v=1 ∧ v*u=1 ∧ u*p=q*u ∧ uᴴ*scalarPairing Jc*u=scalarPairing Jc := by
  obtain ⟨q,κ,hκ,hq,hqJ,hn,hm⟩ := exists_moment_projection L hL0 hL1 hLinv hL p Jc hp hJc hJc2 hpJ
  let : NormedAlgebra ℝ M := NormedAlgebra.restrictScalars ℝ ℂ M
  let : StarModule ℝ M := ⟨fun r a => by
    change star ((r:ℂ) • a)=(↑(star r):ℂ) • star a
    simp⟩
  let : @ContinuousStar M (@UniformSpace.toTopologicalSpace _
      (@PseudoMetricSpace.toUniformSpace _
        (@SeminormedRing.toPseudoMetricSpace _ (@NormedRing.toSeminormedRing _ Matrix.linftyOpNormedRing)))) inferInstance :=
    inferInstanceAs (@ContinuousStar M instTopologicalSpaceMatrix inferInstance)
  exact ⟨q,κ,hκ,hq,hqJ,coefficientExpansion q,matrix_moment_of_entries L κ q hm,
    Novikov.close_projection_unitary hp hq hpJ hqJ hn⟩

end SelfAdjoint

end Novikov.Moment
