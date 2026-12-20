module

public import Novikov.SimplicialEvenCohomology

@[expose] public section

noncomputable section

namespace Novikov

open CategoryTheory Opposite HomologicalComplex
open scoped Simplicial DirectSum

variable {S T : SSet.{0}}

theorem simplicialCupAt_assoc {p q r : ℕ} (a : simplicialCochains S p) (b : simplicialCochains S q) (c : simplicialCochains S r) :
    simplicialCupAt (rfl:p+q+r=p+q+r) (simplicialCupAt rfl a b) c=
      simplicialCupAt (show p+(q+r)=p+q+r from by omega) a (simplicialCupAt rfl b c) := by
  funext x
  simp only [simplicialCupAt,simplexRestriction_comp_interval,zero_add,add_zero]
  exact mul_assoc _ _ _

theorem simplicialCupAt_associative {p q r l m n : ℕ} (h₁ : p+q=l) (h₂ : q+r=m) (h₃ : l+r=n) (h₄ : p+m=n)
    (a : simplicialCochains S p) (b : simplicialCochains S q) (c : simplicialCochains S r) :
    simplicialCupAt h₃ (simplicialCupAt h₁ a b) c=simplicialCupAt h₄ a (simplicialCupAt h₂ b c) := by
  subst l m n
  exact simplicialCupAt_assoc a b c

theorem simplexRestriction_identity (S : SSet.{0}) (n : ℕ) (x : S _⦋n⦌) :
    simplexRestriction S 0 n n (by omega) x=x := by
  have h : simplexInterval 0 n n (by omega)=𝟙 ⦋n⦌ := by
    apply SimplexCategory.Hom.ext
    ext i
    change 0+i.val=i.val
    exact Nat.zero_add _
  unfold simplexRestriction
  rw [h,op_id,S.map_id]
  rfl

def simplicialUnitCochain (S : SSet.{0}) : simplicialCochains S 0 := fun _ => 1

theorem simplicialUnitCochain_closed (S : SSet.{0}) : simplicialCoboundary (simplicialUnitCochain S)=0 := by
  funext x
  change (∑ i : Fin 2,(-1:ℚ)^i.val*1)=0
  norm_num [Fin.sum_univ_two]

theorem simplicialCupAt_unit_left {p : ℕ} (a : simplicialCochains S p) :
    simplicialCupAt (Nat.zero_add p) (simplicialUnitCochain S) a=a := by
  funext x
  change 1*a (simplexRestriction S 0 p p (by omega) x)=a x
  rw [one_mul,simplexRestriction_identity]

theorem simplicialCupAt_unit_right {p : ℕ} (a : simplicialCochains S p) :
    simplicialCupAt (Nat.add_zero p) a (simplicialUnitCochain S)=a := by
  funext x
  change a (simplexRestriction S 0 p p (by omega) x)*1=a x
  rw [mul_one,simplexRestriction_identity]

theorem simplicialFreeEval_cupAt_pair {p q n : ℕ} (h : p+q=n) (a : simplicialCochains S p) (b : simplicialCochains S q)
    (z : freeSimplicialChain S n) :
    simplicialFreeEval (simplicialCupAt h a b) z=simplicialPairEval a b (alexanderWhitneyComponent S p q n h z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add z w hz hw => simp [hz,hw]
  | single x r =>
    rw [simplicialFreeEval_single]
    simp only [alexanderWhitneyComponent,Finsupp.lmapDomain_apply,Finsupp.mapDomain_single,simplicialPairEval_single,alexanderWhitneyPair]
    rfl

theorem simplicialClassCupAt_comm {p q n : ℕ} (h : p+q=n)
    (a : simplicialFreeCohomology S p) (b : simplicialFreeCohomology S q) :
    simplicialClassCupAt h a b=(-1:ℚ)^(p*q) • simplicialClassCupAt (show q+p=n from by omega) b a := by
  let φ := simplicialCohomologyRepresentative a
  let ψ := simplicialCohomologyRepresentative b
  apply LinearMap.ext
  intro x
  let z := chainHomologySection (freeSimplicialComplex S) n x
  have hz := chainHomologySection_apply (freeSimplicialComplex S) n x
  rw [←hz]
  change simplicialFreeCohomologyClass (simplicialCupAt h φ ψ) (chainClass _ n z)=
    (-1:ℚ)^(p*q)*simplicialFreeCohomologyClass (simplicialCupAt (show q+p=n from by omega) ψ φ) (chainClass _ n z)
  have hφ := simplicialCohomologyRepresentative_cocycle a
  have hψ := simplicialCohomologyRepresentative_cocycle b
  rw [simplicialFreeCohomologyClass_eval _ (simplicialCupAt_cocycle _ _ _ hφ hψ),
    simplicialFreeCohomologyClass_eval _ (simplicialCupAt_cocycle _ _ _ hψ hφ)]
  cases n with
  | zero =>
    have hp : p=0 := by omega
    have hq : q=0 := by omega
    subst p q
    have hc : simplicialCupAt (rfl:0+0=0) φ ψ=simplicialCupAt rfl ψ φ := by
      funext y
      exact mul_comm _ _
    rw [hc]
    norm_num
    rfl
  | succ n =>
    have hc : freeSimplicialBoundary S n z.val=0 := by
      have hh := z.property
      change (freeSimplicialComplex S).d (n+1) n z.val=0 at hh
      rw [freeSimplicialComplex_d] at hh
      exact hh
    let w : freeSimplicialChain S (n+1) := z.val
    change simplicialFreeEval (simplicialCupAt h φ ψ) w=
      (-1:ℚ)^(p*q)*simplicialFreeEval (simplicialCupAt (show q+p=n+1 from by omega) ψ φ) w
    rw [simplicialFreeEval_cupAt_pair,simplicialFreeEval_cupAt_pair]
    exact simplicialPairEval_gradedComm_succ h φ ψ hφ hψ w hc

theorem simplicialClassCupAt_assoc {p q r l m n : ℕ} (h₁ : p+q=l) (h₂ : q+r=m) (h₃ : l+r=n) (h₄ : p+m=n)
    (a : simplicialFreeCohomology S p) (b : simplicialFreeCohomology S q) (c : simplicialFreeCohomology S r) :
    simplicialClassCupAt h₃ (simplicialClassCupAt h₁ a b) c=
      simplicialClassCupAt h₄ a (simplicialClassCupAt h₂ b c) := by
  let φ := simplicialCohomologyRepresentative a
  let ψ := simplicialCohomologyRepresentative b
  let χ := simplicialCohomologyRepresentative c
  have hφ := simplicialCohomologyRepresentative_cocycle a
  have hψ := simplicialCohomologyRepresentative_cocycle b
  have hχ := simplicialCohomologyRepresentative_cocycle c
  rw [←simplicialFreeCohomologyClass_representative a,←simplicialFreeCohomologyClass_representative b,
    ←simplicialFreeCohomologyClass_representative c]
  rw [simplicialClassCupAt_classes h₁ _ _ hφ hψ,simplicialClassCupAt_classes h₂ _ _ hψ hχ,
    simplicialClassCupAt_classes h₃ _ _ (simplicialCupAt_cocycle _ _ _ hφ hψ) hχ,
    simplicialClassCupAt_classes h₄ _ _ hφ (simplicialCupAt_cocycle _ _ _ hψ hχ)]
  exact congrArg simplicialFreeCohomologyClass (simplicialCupAt_associative h₁ h₂ h₃ h₄ φ ψ χ)

theorem simplicialClassCupAt_add_left {p q r : ℕ} (h : p+q=r) (a a' : simplicialFreeCohomology S p) (b : simplicialFreeCohomology S q) :
    simplicialClassCupAt h (a+a') b=simplicialClassCupAt h a b+simplicialClassCupAt h a' b := by
  unfold simplicialClassCupAt
  rw [←simplicialClass_add]
  congr 1
  funext x
  exact add_mul _ _ _

theorem simplicialClassCupAt_add_right {p q r : ℕ} (h : p+q=r) (a : simplicialFreeCohomology S p) (b b' : simplicialFreeCohomology S q) :
    simplicialClassCupAt h a (b+b')=simplicialClassCupAt h a b+simplicialClassCupAt h a b' := by
  unfold simplicialClassCupAt
  rw [←simplicialClass_add]
  congr 1
  funext x
  exact mul_add _ _ _

theorem simplicialClassCupAt_zero_left {p q r : ℕ} (h : p+q=r) (b : simplicialFreeCohomology S q) :
    simplicialClassCupAt h (0:simplicialFreeCohomology S p) b=0 := by
  have he := simplicialClassCupAt_add_left h (0:simplicialFreeCohomology S p) 0 b
  rw [zero_add] at he
  exact add_left_cancel (show simplicialClassCupAt h 0 b+0=simplicialClassCupAt h 0 b+simplicialClassCupAt h 0 b by simpa only [add_zero] using he) |>.symm

theorem simplicialClassCupAt_zero_right {p q r : ℕ} (h : p+q=r) (a : simplicialFreeCohomology S p) :
    simplicialClassCupAt h a (0:simplicialFreeCohomology S q)=0 := by
  have he := simplicialClassCupAt_add_right h a (0:simplicialFreeCohomology S q) 0
  rw [zero_add] at he
  exact add_left_cancel (show simplicialClassCupAt h a 0+0=simplicialClassCupAt h a 0+simplicialClassCupAt h a 0 by simpa only [add_zero] using he) |>.symm

def simplicialClassUnit (S : SSet.{0}) : simplicialFreeCohomology S 0 :=
  simplicialFreeCohomologyClass (simplicialUnitCochain S)

theorem simplicialClassCupAt_unit_left {p : ℕ} (a : simplicialFreeCohomology S p) :
    simplicialClassCupAt (Nat.zero_add p) (simplicialClassUnit S) a=a := by
  unfold simplicialClassUnit
  rw [←simplicialFreeCohomologyClass_representative a,simplicialClassCupAt_classes _ _ _
    (simplicialUnitCochain_closed S) (simplicialCohomologyRepresentative_cocycle _),simplicialCupAt_unit_left]

theorem simplicialClassCupAt_unit_right {p : ℕ} (a : simplicialFreeCohomology S p) :
    simplicialClassCupAt (Nat.add_zero p) a (simplicialClassUnit S)=a := by
  unfold simplicialClassUnit
  rw [←simplicialFreeCohomologyClass_representative a,simplicialClassCupAt_classes _ _ _
    (simplicialCohomologyRepresentative_cocycle _) (simplicialUnitCochain_closed S),simplicialCupAt_unit_right]

abbrev simplicialEvenCohomology (S : SSet.{0}) (p : ℕ) := simplicialFreeCohomology S (2*p)

theorem simplicialEvenCohomology_sigma_cast {p q : ℕ} (h : p=q) (a : simplicialEvenCohomology S p) (b : simplicialEvenCohomology S q)
    (he : (show simplicialEvenCohomology S q from h ▸ a)=b) :
    (⟨p,a⟩ : GradedMonoid (simplicialEvenCohomology S))=⟨q,b⟩ := by
  subst q
  subst b
  rfl

theorem simplicialEvenCupAt_grade {p q r : ℕ} (h : p+q=r) (a : simplicialEvenCohomology S p) (b : simplicialEvenCohomology S q) :
    (⟨p+q,simplicialClassCupAt (show 2*p+2*q=2*(p+q) from by omega) a b⟩ : GradedMonoid (simplicialEvenCohomology S))=
      ⟨r,simplicialClassCupAt (show 2*p+2*q=2*r from by omega) a b⟩ := by
  subst r
  rfl

instance simplicialEvenCohomologyGOne (S : SSet.{0}) : GradedMonoid.GOne (simplicialEvenCohomology S) where
  one := simplicialClassUnit S

instance simplicialEvenCohomologyGMul (S : SSet.{0}) : GradedMonoid.GMul (simplicialEvenCohomology S) where
  mul {i j} := simplicialClassCupAt (show 2*i+2*j=2*(i+j) from by omega)

instance simplicialEvenCohomologyGradedSemiring (S : SSet.{0}) :
    DirectSum.GCommSemiring (simplicialEvenCohomology S) where
  mul {i j} := simplicialClassCupAt (show 2*i+2*j=2*(i+j) from by omega)
  one := simplicialClassUnit S
  mul_zero a := simplicialClassCupAt_zero_right _ a
  zero_mul a := simplicialClassCupAt_zero_left _ a
  mul_add a b c := simplicialClassCupAt_add_right _ a b c
  add_mul a b c := simplicialClassCupAt_add_left _ a b c
  one_mul a := by
    rcases a with ⟨i,a⟩
    change (⟨0+i,simplicialClassCupAt (by omega:2*0+2*i=2*(0+i)) (simplicialClassUnit S) a⟩ :
      GradedMonoid (simplicialEvenCohomology S))=⟨i,a⟩
    rw [simplicialEvenCupAt_grade (Nat.zero_add i)]
    exact congrArg (fun x => (⟨i,x⟩ : GradedMonoid (simplicialEvenCohomology S))) (simplicialClassCupAt_unit_left a)
  mul_one a := by
    rcases a with ⟨i,a⟩
    change (⟨i+0,simplicialClassCupAt (by omega:2*i+2*0=2*(i+0)) a (simplicialClassUnit S)⟩ :
      GradedMonoid (simplicialEvenCohomology S))=⟨i,a⟩
    exact congrArg (fun x => (⟨i,x⟩ : GradedMonoid (simplicialEvenCohomology S))) (simplicialClassCupAt_unit_right a)
  mul_assoc a b c := by
    rcases a with ⟨i,a⟩
    rcases b with ⟨j,b⟩
    rcases c with ⟨k,c⟩
    change (⟨i+j+k,simplicialClassCupAt (by omega:2*(i+j)+2*k=2*(i+j+k))
      (simplicialClassCupAt (by omega:2*i+2*j=2*(i+j)) a b) c⟩ : GradedMonoid (simplicialEvenCohomology S))=
      ⟨i+(j+k),simplicialClassCupAt (by omega:2*i+2*(j+k)=2*(i+(j+k))) a (simplicialClassCupAt (by omega:2*j+2*k=2*(j+k)) b c)⟩
    rw [simplicialEvenCupAt_grade (Nat.add_assoc i j k).symm]
    exact congrArg (fun x => (⟨i+j+k,x⟩ : GradedMonoid (simplicialEvenCohomology S)))
      (simplicialClassCupAt_assoc _ _ _ _ a b c)
  mul_comm a b := by
    rcases a with ⟨i,a⟩
    rcases b with ⟨j,b⟩
    change (⟨i+j,simplicialClassCupAt (by omega:2*i+2*j=2*(i+j)) a b⟩ : GradedMonoid (simplicialEvenCohomology S))=
      ⟨j+i,simplicialClassCupAt (by omega:2*j+2*i=2*(j+i)) b a⟩
    rw [simplicialEvenCupAt_grade (Nat.add_comm j i)]
    have h := simplicialClassCupAt_comm (show 2*i+2*j=2*(i+j) from by omega) a b
    have hs : (-1:ℚ)^(2*i*(2*j))=1 := by
      rw [Nat.mul_assoc,pow_mul]
      norm_num
    rw [hs,one_smul] at h
    exact congrArg (fun x => (⟨i+j,x⟩ : GradedMonoid (simplicialEvenCohomology S))) h
  natCast n := n • simplicialClassUnit S
  natCast_zero := zero_nsmul _
  natCast_succ n := by rw [add_nsmul,one_nsmul]

abbrev simplicialEvenCohomologyRing (S : SSet.{0}) := ⨁ p : ℕ, simplicialEvenCohomology S p

end Novikov
