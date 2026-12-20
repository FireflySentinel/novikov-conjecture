module

public import Novikov.TorusChernDetection
public import Novikov.SimplicialCohomologyCross
public import Novikov.CupGradedCommutative
public import Novikov.CupNaturality
public import Mathlib.Algebra.DirectSum.Ring

@[expose] public section

noncomputable section

namespace Novikov

open CategoryTheory HomologicalComplex Opposite
open scoped Simplicial DirectSum

variable {S T : SSet.{0}}

def simplicialCochainOfLinear {n : ℕ} (f : freeSimplicialChain S n→ₗ[ℚ] ℚ) : simplicialCochains S n :=
  fun x => f (Finsupp.single x 1)

theorem simplicialCochainOfLinear_eval {n : ℕ} (f : freeSimplicialChain S n→ₗ[ℚ] ℚ) (z : freeSimplicialChain S n) :
    simplicialFreeEval (simplicialCochainOfLinear f) z=f z := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [map_add,ha,hb]
  | single x r =>
    rw [simplicialFreeEval_single]
    unfold simplicialCochainOfLinear
    rw [←Finsupp.smul_single_one x r]
    rw [map_smul,smul_eq_mul]

theorem simplicialFreeEval_add {n : ℕ} (a b : simplicialCochains S n) :
    simplicialFreeEval (a+b)=simplicialFreeEval a+simplicialFreeEval b := by
  apply LinearMap.ext
  intro z
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add z w hz hw =>
    change simplicialFreeEval (a+b) (z+w)=simplicialFreeEval a (z+w)+simplicialFreeEval b (z+w)
    rw [map_add,map_add,map_add]
    have hz' : simplicialFreeEval (a+b) z=simplicialFreeEval a z+simplicialFreeEval b z := hz
    have hw' : simplicialFreeEval (a+b) w=simplicialFreeEval a w+simplicialFreeEval b w := hw
    rw [hz',hw']
    abel
  | single x r => simp [simplicialFreeEval_single,mul_add]

theorem simplicialFreeEval_smul {n : ℕ} (r : ℚ) (a : simplicialCochains S n) :
    simplicialFreeEval (r • a)=r • simplicialFreeEval a := by
  apply LinearMap.ext
  intro z
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add z w hz hw => simp [map_add,hz,hw]
  | single x t => simp [simplicialFreeEval_single,mul_left_comm]

theorem simplicialFreeEval_zero (S : SSet.{0}) (n : ℕ) : simplicialFreeEval (0:simplicialCochains S n)=0 := by
  have h := simplicialFreeEval_smul (S:=S) (n:=n) 0 0
  simpa using h

theorem simplicialFreeEval_sub {n : ℕ} (a b : simplicialCochains S n) :
    simplicialFreeEval (a-b)=simplicialFreeEval a-simplicialFreeEval b := by
  rw [sub_eq_add_neg,←neg_one_smul ℚ b,simplicialFreeEval_add,simplicialFreeEval_smul,neg_one_smul,←sub_eq_add_neg]

theorem simplicialFreeEval_coboundary {n : ℕ} (a : simplicialCochains S n) (z : freeSimplicialChain S (n+1)) :
    simplicialFreeEval (simplicialCoboundary a) z=simplicialFreeEval a (freeSimplicialBoundary S n z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add,hx,hy]
  | single x r =>
    rw [simplicialFreeEval_single,freeSimplicialBoundary_single,map_sum]
    simp only [map_smul,simplicialFreeEval_single,smul_eq_mul,simplicialCoboundary,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring

theorem simplicialClass_add {n : ℕ} (a b : simplicialCochains S n) :
    simplicialFreeCohomologyClass (a+b)=simplicialFreeCohomologyClass a+simplicialFreeCohomologyClass b := by
  unfold simplicialFreeCohomologyClass
  rw [simplicialFreeEval_add]
  rfl

theorem simplicialClass_smul {n : ℕ} (r : ℚ) (a : simplicialCochains S n) :
    simplicialFreeCohomologyClass (r • a)=r • simplicialFreeCohomologyClass a := by
  unfold simplicialFreeCohomologyClass
  rw [simplicialFreeEval_smul]
  rfl

theorem simplicialClass_zero (S : SSet.{0}) (n : ℕ) : simplicialFreeCohomologyClass (0:simplicialCochains S n)=0 := by
  unfold simplicialFreeCohomologyClass
  rw [simplicialFreeEval_zero]
  rfl

theorem simplicialClass_sub {n : ℕ} (a b : simplicialCochains S n) :
    simplicialFreeCohomologyClass (a-b)=simplicialFreeCohomologyClass a-simplicialFreeCohomologyClass b := by
  unfold simplicialFreeCohomologyClass
  rw [simplicialFreeEval_sub]
  rfl

theorem simplicialClass_coboundary {n : ℕ} (a : simplicialCochains S n) :
    simplicialFreeCohomologyClass (simplicialCoboundary a)=0 := by
  apply LinearMap.ext
  intro x
  let C := freeSimplicialComplex S
  let z : freeSimplicialChain S (n+1) := chainSplitInclusion C (n+1) x
  change simplicialFreeEval (simplicialCoboundary a) z=0
  rw [simplicialFreeEval_coboundary]
  have h := chainSplitInclusion_boundary C n x
  change C.d (n+1) n (chainSplitInclusion C (n+1) x)=0 at h
  rw [freeSimplicialComplex_d] at h
  change freeSimplicialBoundary S n z=0 at h
  rw [h,map_zero]

theorem simplicialClass_eq_of_sub_coboundary {n : ℕ} {a b : simplicialCochains S (n+1)} (c : simplicialCochains S n)
    (h : a-b=simplicialCoboundary c) : simplicialFreeCohomologyClass a=simplicialFreeCohomologyClass b := by
  have he := congrArg simplicialFreeCohomologyClass h
  rw [simplicialClass_sub,simplicialClass_coboundary] at he
  exact sub_eq_zero.mp he

theorem simplicialRepresentative_difference {n : ℕ} (a : simplicialCochains S (n+1)) (ha : simplicialCoboundary a=0) :
    ∃ c : simplicialCochains S n, a-simplicialCohomologyRepresentative (simplicialFreeCohomologyClass a)=simplicialCoboundary c := by
  let C := freeSimplicialComplex S
  let F : C.X (n+1)→ₗ[ℚ] ℚ := simplicialFreeEval a
  let H : freeSimplicialChain S n →ₗ[ℚ] ℚ := F.comp (chainSplitHomotopy C n)
  refine ⟨simplicialCochainOfLinear H,?_⟩
  funext x
  let z : C.X (n+1) := Finsupp.single x 1
  have h := congrArg F (chainSplitHomotopy_contract_succ C n z)
  rw [map_add,map_sub] at h
  have hb : F (C.d (n+2) (n+1) (chainSplitHomotopy C (n+1) z))=0 := by
    change simplicialFreeEval a ((C.d (n+2) (n+1)) (chainSplitHomotopy C (n+1) z))=0
    rw [freeSimplicialComplex_d]
    exact simplicialFreeEval_boundary a ha _
  rw [hb,zero_add] at h
  have he := simplicialFreeEval_coboundary (simplicialCochainOfLinear H) z
  rw [simplicialCochainOfLinear_eval] at he
  rw [show z=Finsupp.single x 1 from rfl,simplicialFreeEval_single,one_mul] at he
  have hF : F z=a x := by
    change simplicialFreeEval a (Finsupp.single x 1)=a x
    rw [simplicialFreeEval_single,one_mul]
  rw [hF] at h
  change a x-F (chainSplitInclusion C (n+1) (chainSplitProjection C (n+1) z))=
    simplicialCoboundary (simplicialCochainOfLinear H) x
  rw [he,←h]
  change F (chainSplitHomotopy C n (C.d (n+1) n z))=H (freeSimplicialBoundary S n z)
  rw [freeSimplicialComplex_d]
  rfl

theorem simplicialRepresentative_zeroDegree (a : simplicialCochains S 0) (ha : simplicialCoboundary a=0) :
    a=simplicialCohomologyRepresentative (simplicialFreeCohomologyClass a) := by
  funext x
  let C := freeSimplicialComplex S
  let z : C.X 0 := Finsupp.single x 1
  let F : C.X 0→ₗ[ℚ] ℚ := simplicialFreeEval a
  have h := congrArg F (chainSplitHomotopy_contract_zero C z)
  rw [map_sub] at h
  have hb : F (C.d 1 0 (chainSplitHomotopy C 0 z))=0 := by
    change simplicialFreeEval a ((C.d 1 0) (chainSplitHomotopy C 0 z))=0
    rw [freeSimplicialComplex_d]
    exact simplicialFreeEval_boundary a ha _
  rw [hb] at h
  have hF : F z=a x := by
    change simplicialFreeEval a (Finsupp.single x 1)=a x
    rw [simplicialFreeEval_single,one_mul]
  rw [hF] at h
  exact sub_eq_zero.mp h.symm

def simplicialCupAt {p q r : ℕ} (h : p+q=r) (a : simplicialCochains S p) (b : simplicialCochains S q) :
    simplicialCochains S r := fun x => a (simplexRestriction S 0 p r (by omega) x)*b (simplexRestriction S p q r (by omega) x)

theorem simplicialCupAt_eq {p q r : ℕ} (h : p+q=r) (a : simplicialCochains S p) (b : simplicialCochains S q) :
    simplicialCupAt h a b=(show simplicialCochains S r from h ▸ simplicialCup a b) := by
  subst r
  rfl

theorem simplicialCupAt_cocycle {p q r : ℕ} (h : p+q=r) (a : simplicialCochains S p) (b : simplicialCochains S q)
    (ha : simplicialCoboundary a=0) (hb : simplicialCoboundary b=0) : simplicialCoboundary (simplicialCupAt h a b)=0 := by
  subst r
  exact simplicialCup_cocycle a b ha hb

theorem simplicialCupAt_sub_left {p q r : ℕ} (h : p+q=r) (a a' : simplicialCochains S p) (b : simplicialCochains S q) :
    simplicialCupAt h (a-a') b=simplicialCupAt h a b-simplicialCupAt h a' b := by
  funext x
  exact sub_mul _ _ _

theorem simplicialCupAt_sub_right {p q r : ℕ} (h : p+q=r) (a : simplicialCochains S p) (b b' : simplicialCochains S q) :
    simplicialCupAt h a (b-b')=simplicialCupAt h a b-simplicialCupAt h a b' := by
  funext x
  exact mul_sub _ _ _

theorem simplicialCupAt_boundary_left {p q r : ℕ} (h : p+q=r) (a : simplicialCochains S p) (b : simplicialCochains S q)
    (hb : simplicialCoboundary b=0) :
    simplicialCupAt (show p+1+q=r+1 from by omega) (simplicialCoboundary a) b=
      simplicialCoboundary (simplicialCupAt h a b) := by
  subst r
  funext x
  have he := simplicialCup_leibniz a b x
  rw [hb] at he
  change simplicialCoboundary a (simplexRestriction S 0 (p+1) (p+q+1) (by omega) x) *
    b (simplexRestriction S (p+1) q (p+q+1) (by omega) x)=simplicialCoboundary (simplicialCup a b) x
  simpa using he.symm

theorem simplicialCupAt_boundary_right {p q r : ℕ} (h : p+q=r) (a : simplicialCochains S p) (b : simplicialCochains S q)
    (ha : simplicialCoboundary a=0) :
    simplicialCupAt (show p+(q+1)=r+1 from by omega) a (simplicialCoboundary b)=
      ((-1:ℚ)^p) • simplicialCoboundary (simplicialCupAt h a b) := by
  subst r
  funext x
  have he := simplicialCup_leibniz a b x
  rw [ha] at he
  change _=((-1:ℚ)^p)*simplicialCoboundary (simplicialCup a b) x
  rw [he]
  simp only [Pi.zero_apply,zero_mul,zero_add,simplicialCupAt]
  have hsign : ((-1:ℚ)^p)*((-1:ℚ)^p)=1 := by rw [←mul_pow]; norm_num
  rw [←mul_assoc,←mul_assoc,hsign,one_mul]

theorem simplicialCupAt_replace_left {p q r : ℕ} (h : p+q=r) (a : simplicialCochains S p) (b : simplicialCochains S q)
    (ha : simplicialCoboundary a=0) (hb : simplicialCoboundary b=0) :
    simplicialFreeCohomologyClass (simplicialCupAt h a b)=
      simplicialFreeCohomologyClass (simplicialCupAt h (simplicialCohomologyRepresentative (simplicialFreeCohomologyClass a)) b) := by
  cases p with
  | zero => exact congrArg (fun c => simplicialFreeCohomologyClass (simplicialCupAt h c b)) (simplicialRepresentative_zeroDegree a ha)
  | succ p =>
    obtain ⟨c,hc⟩ := simplicialRepresentative_difference a ha
    have hr : r=p+q+1 := by omega
    cases hr
    have he := congrArg (fun d => simplicialCupAt h d b) hc
    rw [simplicialCupAt_sub_left,simplicialCupAt_boundary_left (rfl:p+q=p+q) c b hb] at he
    exact simplicialClass_eq_of_sub_coboundary _ he

theorem simplicialCupAt_replace_right {p q r : ℕ} (h : p+q=r) (a : simplicialCochains S p) (b : simplicialCochains S q)
    (ha : simplicialCoboundary a=0) (hb : simplicialCoboundary b=0) :
    simplicialFreeCohomologyClass (simplicialCupAt h a b)=
      simplicialFreeCohomologyClass (simplicialCupAt h a (simplicialCohomologyRepresentative (simplicialFreeCohomologyClass b))) := by
  cases q with
  | zero => exact congrArg (fun c => simplicialFreeCohomologyClass (simplicialCupAt h a c)) (simplicialRepresentative_zeroDegree b hb)
  | succ q =>
    obtain ⟨c,hc⟩ := simplicialRepresentative_difference b hb
    have hr : r=p+q+1 := by omega
    cases hr
    have he := congrArg (fun d => simplicialCupAt h a d) hc
    rw [simplicialCupAt_sub_right,simplicialCupAt_boundary_right (rfl:p+q=p+q) a c ha] at he
    have hclass := congrArg simplicialFreeCohomologyClass he
    rw [simplicialClass_sub,simplicialClass_smul,simplicialClass_coboundary,smul_zero] at hclass
    exact sub_eq_zero.mp hclass

def simplicialClassCupAt {p q r : ℕ} (h : p+q=r) (a : simplicialFreeCohomology S p) (b : simplicialFreeCohomology S q) :
    simplicialFreeCohomology S r :=
  simplicialFreeCohomologyClass (simplicialCupAt h (simplicialCohomologyRepresentative a) (simplicialCohomologyRepresentative b))

theorem simplicialClassCupAt_classes {p q r : ℕ} (h : p+q=r) (a : simplicialCochains S p) (b : simplicialCochains S q)
    (ha : simplicialCoboundary a=0) (hb : simplicialCoboundary b=0) :
    simplicialClassCupAt h (simplicialFreeCohomologyClass a) (simplicialFreeCohomologyClass b)=
      simplicialFreeCohomologyClass (simplicialCupAt h a b) :=
  (simplicialCupAt_replace_left h a b ha hb).trans
    (simplicialCupAt_replace_right h _ b (simplicialCohomologyRepresentative_cocycle _) hb) |>.symm

end Novikov
