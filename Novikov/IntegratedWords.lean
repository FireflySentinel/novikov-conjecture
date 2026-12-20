module

public import NovikovDefinitions.Substitution

public import NovikovDefinitions.IntegratedWords

public import Novikov.FormalSeries
public import Novikov.PathCore
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

@[expose] public section

noncomputable section

namespace Novikov.IntegratedWords

open Novikov.PathCalculus Novikov.Formal
open Novikov.Formal.Ser
open Set Filter
open scoped Topology BigOperators

theorem localChoices_length (l : Letter) : (localChoices l).length = 2 := by cases l <;> rfl

theorem substitute_length (u : List Letter) : (substitute u).length = 2^u.length := by
  induction u with
  | nil => simp [substitute]
  | cons l u ih =>
    cases l <;> simp [substitute,localChoices,ih,pow_succ,mul_two]

def lWeight (u : List Letter) : ℕ := u.count .y + 2*u.count .o

theorem substitute_spec (u : List Letter) (q : ℝ × OperatorWord) (hq : q ∈ substitute u) :
    wordIntervals q.2 = lLen u ∧ wordWeight q.2 = lWeight u ∧ wordExceptions q.2 = 0 ∧ |q.1| ≤ 1 := by
  induction u generalizing q with
  | nil =>
    simp [substitute] at hq
    subst q
    simp [wordIntervals,wordWeight,wordExceptions,lLen,lWeight]
  | cons l u ih =>
    obtain ⟨p,hp,hq⟩ := List.mem_flatMap.mp hq
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hq
    obtain ⟨hI,hW,hE,hC⟩ := ih r hr
    have hcp : |p.1| ≤ 1 := by
      cases l <;> simp [localChoices] at hp <;> rcases hp with rfl|rfl <;> norm_num
    have hc : |p.1*r.1| ≤ 1 := by rw [abs_mul]; nlinarith [abs_nonneg p.1, abs_nonneg r.1]
    refine ⟨?_,?_,?_,hc⟩ <;>
      cases l <;> simp [localChoices] at hp <;> rcases hp with rfl|rfl <;>
      simp [wordIntervals,wordWeight,wordExceptions,OperatorKind.intervalCount,OperatorKind.weight,
        OperatorKind.exceptional,lLen,lWeight] at * <;> omega

theorem substitute_bound {u : FreeMonoid Letter} {q : ℝ × OperatorWord} (hq : q ∈ substitute u.toList)
    (h : Ser.grade 2 u) : SyntaxBound 2 q.2 := by
  obtain ⟨hI,hW,hE,_⟩ := substitute_spec u.toList q hq
  unfold SyntaxBound
  refine ⟨by omega,?_⟩
  unfold Ser.grade weight len cnt at h
  simp only [lLen,lWeight] at hI hW
  omega

def Achi (a : Ser) (ha : SeriesBound a 2) : RawSeries := fun m =>
  ((layer a m).support.toList.attach).flatMap fun u =>
    (substitute u.1.toList).attach.map (substituteWord a m u.1 ((ha m).2 u.1 (Finset.mem_toList.mp u.2)).1)

theorem Achi_length_le (a : Ser) (ha : SeriesBound a 2) (m : ℕ) :
    (Achi a ha m).length ≤ 8^(2*m+2) := by
  classical
  unfold Achi
  let L := (layer a m).support.toList.attach
  have hword (u : {u // u ∈ (layer a m).support.toList}) :
      ((substitute u.1.toList).attach.map (substituteWord a m u.1 ((ha m).2 u.1 (Finset.mem_toList.mp u.2)).1)).length ≤ 2^(2*m+2) := by
    rw [List.length_map,List.length_attach,substitute_length]
    obtain ⟨hl,hg⟩ := (ha m).2 u.1 (Finset.mem_toList.mp u.2)
    exact Nat.pow_le_pow_right (by decide) (by simpa [hl] using word_length_bound hg)
  have h (S : List {u // u ∈ (layer a m).support.toList}) :
      (S.flatMap fun u => (substitute u.1.toList).attach.map (substituteWord a m u.1 ((ha m).2 u.1 (Finset.mem_toList.mp u.2)).1)).length ≤
        S.length * 2^(2*m+2) := by
    induction S with
    | nil => simp
    | cons u S ih =>
      rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.add_mul,one_mul]
      exact (add_le_add (hword u) ih).trans_eq (Nat.add_comm _ _)
  calc _ ≤ L.length * 2^(2*m+2) := h L
    _ ≤ 4^(2*m+2)*2^(2*m+2) := by
      apply Nat.mul_le_mul_right
      simpa [L] using support_card_bound ha le_rfl m
    _ = 8^(2*m+2) := by rw [← mul_pow]; norm_num

theorem mass_single_le (a : Ser) (m : ℕ) (u : FreeMonoid Letter) : |layer a m u| ≤ mass (layer a m) := by
  classical
  by_cases h : u ∈ (layer a m).support
  · exact Finset.single_le_sum (f:=fun v => |layer a m v|) (fun _ _ => abs_nonneg _) h
  · rw [Finsupp.notMem_support_iff.mp h,abs_zero]
    exact mass_nonneg _

theorem cutoff_deriv_bound (j : ℕ) : ∃ B : ℝ, 1 ≤ B ∧ ∀ t : ℝ, 0 ≤ t → |iteratedDeriv j cutoff t| ≤ B := by
  have hcont := cutoff_smooth.continuous_iteratedDeriv j (by simp)
  obtain ⟨B,hB⟩ := (isCompact_Icc (α := ℝ) (a:=0) (b:=7)).bddAbove_image hcont.abs.continuousOn
  refine ⟨max 1 B,le_max_left _ _,?_⟩
  intro t ht
  by_cases h : t ≤ 7
  · exact (hB (mem_image_of_mem _ ⟨ht,h⟩)).trans (le_max_right _ _)
  · have he : ∀ n : ℕ, ∀ s : ℝ, 7 < s → iteratedDeriv n cutoff s = 0 := by
      intro n
      induction n with
      | zero => intro s hs; simpa using cutoff_zero hs.le
      | succ n ih =>
        intro s hs
        rw [iteratedDeriv_succ]
        have heq : iteratedDeriv n cutoff =ᶠ[𝓝 s] (fun _ => (0:ℝ)) := by
          filter_upwards [Ioi_mem_nhds hs] with v hv using ih v hv
        rw [heq.deriv_eq,deriv_const]
    rw [he j t (by linarith),abs_zero]
    exact (zero_le_one' ℝ).trans (le_max_left _ _)

theorem totalTime_update {m : ℕ} (u : Times m) (i : Fin m) (t : ℝ) :
    totalTime (Function.update u i t) = totalTime u - u i + t := by
  classical
  unfold totalTime
  rw [Finset.sum_update_of_mem (Finset.mem_univ i)]
  rw [Finset.sum_sdiff_eq_sub (Finset.singleton_subset_iff.mpr (Finset.mem_univ i)), Finset.sum_singleton]
  ring

theorem coordDerivs_cutMultiplier {m : ℕ} (a : ℝ) (l : List (Fin m)) (u : Times m) (hu : u ∈ orthant m) :
    coordDerivs l (cutMultiplier a) u = a * iteratedDeriv l.length cutoff (totalTime u) := by
  induction l generalizing u with
  | nil => simp [coordDerivs,cutMultiplier]
  | cons i l ih =>
    unfold coordDerivs coordDeriv
    have hfun : ∀ t ∈ Ici (0:ℝ), coordDerivs l (cutMultiplier a) (Function.update u i t) =
        a * iteratedDeriv l.length cutoff (totalTime u - u i + t) := by
      intro t ht
      have horth : Function.update u i t ∈ orthant m := by
        intro k; by_cases hk : k = i
        · subst k; simpa using ht
        · simpa [Function.update_of_ne hk] using hu k
      rw [ih _ horth,totalTime_update]
    rw [derivWithin_congr hfun (by simpa using hfun (u i) (hu i))]
    have hdiff := cutoff_smooth.differentiable_iteratedDeriv l.length (by exact_mod_cast ENat.natCast_lt_top l.length)
    have hd : HasDerivAt (fun t => a * iteratedDeriv l.length cutoff (totalTime u - u i + t))
        (a * iteratedDeriv (l.length+1) cutoff (totalTime u)) (u i) := by
      have h := ((hdiff (totalTime u - u i + u i)).hasDerivAt.comp (u i)
        ((hasDerivAt_id (u i)).const_add (totalTime u - u i))).const_mul a
      simpa [Function.comp_def,iteratedDeriv_succ] using h
    exact hd.hasDerivWithinAt.derivWithin ((uniqueDiffWithinAt_Ici (u i)).mono (Ici_subset_Ici.mpr (hu i)))

theorem Achi_admissible (a : Ser) (ha : SeriesBound a 2) : IsAdmissible (Achi a ha) := by
  classical
  let B := fun j => Classical.choose (cutoff_deriv_bound j)
  have hB (j : ℕ) : 1 ≤ B j ∧ ∀ t : ℝ, 0 ≤ t → |iteratedDeriv j cutoff t| ≤ B j :=
    Classical.choose_spec (cutoff_deriv_bound j)
  let C := fun j => 64*B j
  refine ⟨7,2,C,by norm_num,fun j => by dsimp [C]; linarith [(hB j).1], ?_,?_⟩
  · intro m j
    calc ((Achi a ha m).length:ℝ) ≤ (8:ℝ)^(2*m+2) := by exact_mod_cast Achi_length_le a ha m
      _ ≤ 64^(m+1) := by
        calc (8:ℝ)^(2*m+2) ≤ 8^(2*(m+1)) := pow_le_pow_right₀ (by norm_num) (by omega)
          _ = 64^(m+1) := by rw [pow_mul]; norm_num
      _ ≤ C j^(m+1) := by apply pow_le_pow_left₀ (by norm_num); dsimp [C]; linarith [(hB j).1]
  · intro m w hw
    unfold Achi at hw
    obtain ⟨u,hu,hw⟩ := List.mem_flatMap.mp hw
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hw
    obtain ⟨hLen,hGrade⟩ := (ha m).2 u.1 (Finset.mem_toList.mp u.2)
    have hSub := substitute_spec u.1.toList q.1 q.2
    refine ⟨substitute_bound q.2 hGrade, ?_, ?_,?_⟩
    · apply ContDiff.contDiffOn
      unfold substituteWord cutMultiplier totalTime
      apply contDiff_const.mul
      exact cutoff_smooth.comp (ContDiff.sum fun i _ => contDiff_apply ℝ (fun _ : Fin m => ℝ) i)
    · intro t ht hT
      simp [substituteWord,cutMultiplier,cutoff_zero hT.le]
    · intro l t ht
      change |coordDerivs l (cutMultiplier (layer a m u.1*q.1.1)) t| ≤ C l.length^(m+1)
      rw [coordDerivs_cutMultiplier _ _ _ ht,abs_mul,abs_mul]
      have hCoeff := (mass_single_le a m u.1).trans (ha m).1
      have hTot : 0 ≤ totalTime t := Finset.sum_nonneg (fun i _ => ht i)
      have hprod : |layer a m u.1| * |q.1.1| ≤ (16:ℝ)^m := by nlinarith [abs_nonneg (layer a m u.1),abs_nonneg q.1.1,hSub.2.2.2]
      calc |layer a m u.1| * |q.1.1| * |iteratedDeriv l.length cutoff (totalTime t)| ≤ 16^m * B l.length :=
          mul_le_mul hprod ((hB l.length).2 _ hTot) (abs_nonneg _) (by positivity)
        _ ≤ (64*B l.length)^(m+1) := by
          rw [mul_pow,pow_succ' (B l.length)]
          have hb := (hB l.length).1
          have h1 : (16:ℝ)^m ≤ 64^(m+1) := by
            exact (pow_le_pow_left₀ (by norm_num : 0 ≤ (16:ℝ)) (by norm_num : (16:ℝ) ≤ 64) _).trans
              (pow_le_pow_right₀ (by norm_num) (by omega))
          have h2 : (1:ℝ) ≤ B l.length ^ m := one_le_pow₀ hb
          have h3 : B l.length ≤ B l.length * B l.length ^ m := by nlinarith
          exact mul_le_mul h1 h3 (by linarith) (by positivity)

def admissibleAchi (a : Ser) (ha : SeriesBound a 2) : AdmissibleSeries := ⟨Achi a ha,Achi_admissible a ha⟩

theorem SeriesBound_weaken {a : Ser} {d e : ℤ} (ha : SeriesBound a d) (h : d ≤ e) : SeriesBound a e := by
  intro n
  refine ⟨(ha n).1,?_⟩
  intro u hu
  obtain ⟨hLen,hGrade⟩ := (ha n).2 u hu
  exact ⟨hLen,by unfold Ser.grade at *; omega⟩

def AW : AdmissibleSeries := admissibleAchi W (SeriesBound_weaken W_bound (by decide))

def Ak : AdmissibleSeries := admissibleAchi k (SeriesBound_weaken k_bound (by decide))

theorem intervalSides_length (w : OperatorWord) : (intervalSides w).length = wordIntervals w := by
  induction w with
  | nil => rfl
  | cons q w ih =>
    rcases q with ⟨k,s⟩
    cases k <;> simp [intervalSides,wordIntervals,OperatorKind.intervalCount,ih] <;> omega

theorem sideTime_add {m : ℕ} (q : IntegratedWord m) (u : Times m) :
    sideTime q .x u + sideTime q .y u = totalTime u := by
  unfold sideTime totalTime
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases q.intervalSide i <;> simp

theorem sideTime_nonneg {m : ℕ} (q : IntegratedWord m) (s : Side) (u : Times m) (hu : u ∈ orthant m) : 0 ≤ sideTime q s u :=
  Finset.sum_nonneg fun i _ => by split_ifs <;> simp [hu i]

def splitWord {m : ℕ} (q : IntegratedWord m) (s : Side) : IntegratedWord m where
  word := q.word
  length_eq := q.length_eq
  multiplier := fun u => (if s = .x then sideCutoff (sideTime q .x u) else 1-sideCutoff (sideTime q .x u))*q.multiplier u

def splitSeries (s : RawSeries) (ξ : Side) : RawSeries := fun m => (s m).map fun q => splitWord q ξ

theorem splitWord_sum {m : ℕ} (q : IntegratedWord m) (u : Times m) :
    q.multiplier u = (splitWord q .x).multiplier u + (splitWord q .y).multiplier u := by
  simp [splitWord]; ring

theorem splitSeries_x_support (s : RawSeries) : HasSideSupport (splitSeries s .x) .x 2 := by
  intro m q hq u hu ht
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hq
  have ht' : sideTime r .x u < 2 := ht
  change sideCutoff (sideTime r .x u)*r.multiplier u = 0
  rw [sideCutoff_zero ht'.le,zero_mul]

theorem splitSeries_y_support (s : RawSeries) (hs : HasTotalSupport s 6) : HasSideSupport (splitSeries s .y) .y 2 := by
  intro m q hq u hu ht
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hq
  have ht' : sideTime r .y u < 2 := ht
  change (1-sideCutoff (sideTime r .x u))*r.multiplier u = 0
  by_cases hx : 4 ≤ sideTime r .x u
  · rw [sideCutoff_one hx,sub_self,zero_mul]
  · have hT := sideTime_add r u
    rw [hs m r hr u hu (by linarith),mul_zero]

theorem totalTime_concat {m n : ℕ} (u : Times (m+n)) : totalTime u = totalTime (frontTimes u) + totalTime (backTimes u) := by
  simp only [totalTime,frontTimes,backTimes]
  exact Fin.sum_univ_add u

def productErrorWord {m n : ℕ} (a : IntegratedWord m) (b : IntegratedWord n) : IntegratedWord (m+n) where
  word := a.word ++ b.word
  length_eq := by rw [wordIntervals_append,a.length_eq,b.length_eq]
  multiplier := fun u => a.multiplier 0 * b.multiplier 0 * productRemainder (totalTime (frontTimes u)) (totalTime (backTimes u))

def productErrors (a b : RawSeries) : RawSeries := fun m =>
  (Finset.HasAntidiagonal.antidiagonal m).toList.attach.flatMap fun p =>
    (a p.1.1).flatMap fun x => (b p.1.2).map fun y =>
      (productErrorWord x y).cast (Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_toList.mp p.2))

theorem productErrorWord_lower {m n : ℕ} (x : IntegratedWord m) (y : IntegratedWord n)
    (u : Times (m+n)) (hu : u ∈ orthant (m+n)) (ht : totalTime u < 6) : (productErrorWord x y).multiplier u = 0 := by
  have hx : 0 ≤ totalTime (frontTimes u) := Finset.sum_nonneg fun i _ => hu (Fin.castAdd n i)
  have hy : 0 ≤ totalTime (backTimes u) := Finset.sum_nonneg fun i _ => hu (Fin.natAdd m i)
  rw [totalTime_concat] at ht
  change x.multiplier 0 * y.multiplier 0 * productRemainder (totalTime (frontTimes u)) (totalTime (backTimes u)) = 0
  rw [productRemainder_lower hx hy ht,mul_zero]

theorem productErrorWord_cast_lower {m n l : ℕ} (he : m+n = l) (x : IntegratedWord m) (y : IntegratedWord n)
    (u : Times l) (hu : u ∈ orthant l) (ht : totalTime u < 6) : ((productErrorWord x y).cast he).multiplier u = 0 := by
  subst l
  exact productErrorWord_lower x y u hu ht

theorem productErrors_lower (a b : RawSeries) : HasTotalSupport (productErrors a b) 6 := by
  intro m q hq
  unfold productErrors at hq
  obtain ⟨p,hp,hq⟩ := List.mem_flatMap.mp hq
  obtain ⟨x,hx,hq⟩ := List.mem_flatMap.mp hq
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hq
  exact productErrorWord_cast_lower _ x y

def replacement (a : OperatorLetter) : List (ℝ × OperatorLetter) := match a.kind with
  | .H => [(-1,⟨.K,a.side⟩)]
  | .Y => [((if a.side = .x then -1 else 1),⟨.L,a.side⟩)]
  | _ => []

def paritySign (a : OperatorLetter) : ℝ := match a.kind with
  | .H | .L | .D => -1
  | _ => 1

def replacements : OperatorWord → List (ℝ × OperatorWord)
  | [] => []
  | a::w => (replacement a).map (fun q => (q.1,q.2::w)) ++
    (replacements w).map (fun q => (paritySign a*q.1,a::q.2))

theorem replacement_spec (a : OperatorLetter) (q : ℝ × OperatorLetter) (h : q ∈ replacement a) :
    q.2.kind.intervalCount = a.kind.intervalCount ∧ q.2.kind.weight = a.kind.weight ∧
    q.2.kind.exceptional = a.kind.exceptional+1 ∧ q.2.side = a.side ∧ |q.1| = 1 := by
  rcases a with ⟨k,s⟩
  cases k <;> cases s <;> simp [replacement] at h <;> subst q <;>
    simp [OperatorKind.intervalCount,OperatorKind.weight,OperatorKind.exceptional]

theorem replacements_spec (w : OperatorWord) (q : ℝ × OperatorWord) (hq : q ∈ replacements w) :
    wordIntervals q.2 = wordIntervals w ∧ wordWeight q.2 = wordWeight w ∧
    wordExceptions q.2 = wordExceptions w+1 ∧ |q.1| = 1 := by
  induction w generalizing q with
  | nil => simp [replacements] at hq
  | cons a w ih =>
    rcases List.mem_append.mp hq with hq|hq
    · obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hq
      obtain ⟨hI,hW,hE,hs,hC⟩ := replacement_spec a b hb
      simp [wordIntervals,wordWeight,wordExceptions,hI,hW,hE,hC]
      omega
    · obtain ⟨q,hq',rfl⟩ := List.mem_map.mp hq
      obtain ⟨hI,hW,hE,hC⟩ := ih q hq'
      have hS : |paritySign a| = 1 := by rcases a with ⟨k,s⟩; cases k <;> simp [paritySign]
      simp [wordIntervals,wordWeight,wordExceptions] at hI hW hE
      simp [wordIntervals,wordWeight,wordExceptions,hI,hW,hE,hC,abs_mul,hS,add_assoc]

def derivativeErrorWord {m : ℕ} (w : IntegratedWord m) (q : {q // q ∈ replacements w.word}) : IntegratedWord m where
  word := q.1.2
  length_eq := (replacements_spec w.word q.1 q.2).1.trans w.length_eq
  multiplier := fun u => w.multiplier 0 * q.1.1 * deriv cutoff (totalTime u)

def derivativeErrors (s : RawSeries) : RawSeries := fun m =>
  (s m).flatMap fun w => (replacements w.word).attach.map (derivativeErrorWord w)

theorem derivativeErrors_lower (s : RawSeries) : HasTotalSupport (derivativeErrors s) 6 := by
  intro m q hq u hu ht
  obtain ⟨w,hw,hq⟩ := List.mem_flatMap.mp hq
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hq
  simp [derivativeErrorWord,cutoff_deriv_zero_of_lt ht]

def AW_mulW : AdmissibleSeries := admissibleAchi (W*W) W_mul_W_bound

def AW_mulk : AdmissibleSeries := admissibleAchi (W*k) (SeriesBound_weaken W_mul_k_bound (by decide))

def Ak_mulW : AdmissibleSeries := admissibleAchi (k*W) (SeriesBound_weaken k_mul_W_bound (by decide))

def ADW : AdmissibleSeries := admissibleAchi (D W) DW_bound

def ADk : AdmissibleSeries := admissibleAchi (D k) (SeriesBound_weaken Dk_bound (by decide))

def maskSum {m : ℕ} (S : Finset (Fin m)) (u : Times m) : ℝ := ∑ i ∈ S, u i

theorem maskSum_update {m : ℕ} (S : Finset (Fin m)) (u : Times m) (i : Fin m) (t : ℝ) :
    maskSum S (Function.update u i t) = maskSum S u + (if i ∈ S then t-u i else 0) := by
  classical
  by_cases hi : i ∈ S
  · simp only [maskSum,hi,ite_true]
    rw [Finset.sum_update_of_mem hi,Finset.sum_sdiff_eq_sub (Finset.singleton_subset_iff.mpr hi),Finset.sum_singleton]
    ring
  · simp [maskSum,hi,Finset.sum_update_of_notMem]

inductive Profile | cutoff | side
  deriving DecidableEq

def Profile.fn : Profile → ℝ → ℝ
  | .cutoff => Formal.cutoff
  | .side => sideCutoff

theorem Profile.smooth (p : Profile) : ContDiff ℝ (⊤ : ℕ∞) p.fn := by cases p; exact cutoff_smooth; exact sideCutoff_smooth

theorem side_deriv_bound (j : ℕ) : ∃ B : ℝ, 1 ≤ B ∧ ∀ t : ℝ, 0 ≤ t → |iteratedDeriv j sideCutoff t| ≤ B := by
  have hcont := sideCutoff_smooth.continuous_iteratedDeriv j (by simp)
  obtain ⟨B,hB⟩ := (isCompact_Icc (α := ℝ) (a:=0) (b:=4)).bddAbove_image hcont.abs.continuousOn
  refine ⟨max 1 B,le_max_left _ _,?_⟩
  intro t ht
  by_cases h : t ≤ 4
  · exact (hB (mem_image_of_mem _ ⟨ht,h⟩)).trans (le_max_right _ _)
  · rcases j with _ | j
    · simp [sideCutoff_one (by linarith : 4 ≤ t)]
    · have he : ∀ n : ℕ, ∀ s : ℝ, 4 < s → iteratedDeriv (n+1) sideCutoff s = 0 := by
        intro n
        induction n with
        | zero =>
          intro s hs
          rw [iteratedDeriv_succ,iteratedDeriv_zero]
          have heq : sideCutoff =ᶠ[𝓝 s] (fun _ => (1:ℝ)) := by
            filter_upwards [Ioi_mem_nhds hs] with v hv using sideCutoff_one hv.le
          rw [heq.deriv_eq,deriv_const]
        | succ n ih =>
          intro s hs
          rw [iteratedDeriv_succ]
          have heq : iteratedDeriv (n+1) sideCutoff =ᶠ[𝓝 s] (fun _ => (0:ℝ)) := by
            filter_upwards [Ioi_mem_nhds hs] with v hv using ih v hv
          rw [heq.deriv_eq,deriv_const]
      rw [he j t (by linarith),abs_zero]
      exact (zero_le_one' ℝ).trans (le_max_left _ _)

theorem Profile.bound (p : Profile) (n : ℕ) : ∃ B : ℝ, 1 ≤ B ∧ ∀ t : ℝ, 0 ≤ t → |iteratedDeriv n p.fn t| ≤ B := by
  cases p
  · exact cutoff_deriv_bound n
  · exact side_deriv_bound n

def profileConstant (j : ℕ) : ℝ := ∑ n ∈ Finset.range (j+1),
  (Classical.choose (Profile.bound .cutoff n) + Classical.choose (Profile.bound .side n))

theorem profileConstant_spec (j : ℕ) : 1 ≤ profileConstant j ∧
    ∀ (p : Profile) n, n ≤ j → ∀ t : ℝ, 0 ≤ t → |iteratedDeriv n p.fn t| ≤ profileConstant j := by
  have hB (p : Profile) (n : ℕ) : 1 ≤ Classical.choose (Profile.bound p n) ∧ _ := Classical.choose_spec (Profile.bound p n)
  have hsum (n : ℕ) (hn : n ≤ j) : Classical.choose (Profile.bound .cutoff n) + Classical.choose (Profile.bound .side n) ≤ profileConstant j := by
    unfold profileConstant
    exact Finset.single_le_sum (f := fun i => Classical.choose (Profile.bound .cutoff i) + Classical.choose (Profile.bound .side i))
      (fun i _ => by linarith [(hB .cutoff i).1,(hB .side i).1]) (Finset.mem_range.mpr (by omega))
  refine ⟨by linarith [hsum 0 (by omega),(hB .cutoff 0).1,(hB .side 0).1],?_⟩
  intro p n hn t ht
  have h := (hB p n).2 t ht
  cases p <;> linarith [hsum n hn,(hB .cutoff n).1,(hB .side n).1]

structure Factor (m : ℕ) where
  profile : Profile
  mask : Finset (Fin m)
  order : ℕ

def Factor.eval {m : ℕ} (f : Factor m) (u : Times m) : ℝ := iteratedDeriv f.order f.profile.fn (maskSum f.mask u)

def Factor.next {m : ℕ} (f : Factor m) : Factor m := {f with order := f.order+1}

theorem Profile.iterated_smooth (p : Profile) (j : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (iteratedDeriv j p.fn) := by
  induction j with
  | zero => simpa using p.smooth
  | succ j ih => rw [iteratedDeriv_succ]; exact ContDiff.deriv' (by simpa using ih)

theorem Factor.smooth {m : ℕ} (f : Factor m) : ContDiff ℝ (⊤ : ℕ∞) f.eval :=
  (f.profile.iterated_smooth f.order).comp (ContDiff.sum fun i _ => contDiff_apply ℝ (fun _ : Fin m => ℝ) i)

theorem Factor.hasDeriv_update {m : ℕ} (f : Factor m) (u : Times m) (i : Fin m) :
    HasDerivAt (fun t => f.eval (Function.update u i t)) (if i ∈ f.mask then f.next.eval u else 0) (u i) := by
  classical
  unfold Factor.eval
  simp_rw [maskSum_update]
  by_cases hi : i ∈ f.mask
  · rw [ite_eq_left hi]
    simp only [hi,ite_true]
    have h := ((f.profile.iterated_smooth f.order).differentiable (by simp) (maskSum f.mask u + (u i-u i))).hasDerivAt.comp (u i)
      ((((hasDerivAt_id (u i)).sub_const (u i))).const_add (maskSum f.mask u))
    simpa [Factor.next,Factor.eval,Function.comp_def,iteratedDeriv_succ] using h
  · simp [hi,hasDerivAt_const]

abbrev PolyTerm (m : ℕ) := ℝ × List (Factor m)
abbrev Poly (m : ℕ) := List (PolyTerm m)

def evalFactors {m : ℕ} (l : List (Factor m)) (u : Times m) : ℝ := (l.map fun f => f.eval u).prod

def evalPoly {m : ℕ} (p : Poly m) (u : Times m) : ℝ := (p.map fun q => q.1*evalFactors q.2 u).sum

def diffFactors {m : ℕ} (i : Fin m) : List (Factor m) → List (List (Factor m))
  | [] => []
  | f::l => (if i ∈ f.mask then [f.next::l] else []) ++ (diffFactors i l).map (f::·)

def diffPoly {m : ℕ} (i : Fin m) (p : Poly m) : Poly m := p.flatMap fun q => (diffFactors i q.2).map fun l => (q.1,l)

def diffPolyList {m : ℕ} : List (Fin m) → Poly m → Poly m
  | [],p => p
  | i::l,p => diffPoly i (diffPolyList l p)

theorem evalFactors_smooth {m : ℕ} (l : List (Factor m)) : ContDiff ℝ (⊤ : ℕ∞) (evalFactors l) := by
  induction l with
  | nil => change ContDiff ℝ (⊤ : ℕ∞) (fun _ : Times m => (1:ℝ)); exact contDiff_const
  | cons f l ih => exact f.smooth.mul ih

theorem evalPoly_smooth {m : ℕ} (p : Poly m) : ContDiff ℝ (⊤ : ℕ∞) (evalPoly p) := by
  induction p with
  | nil => change ContDiff ℝ (⊤ : ℕ∞) (fun _ : Times m => (0:ℝ)); exact contDiff_const
  | cons q p ih => exact (contDiff_const.mul (evalFactors_smooth q.2)).add ih

theorem evalPoly_append {m : ℕ} (p q : Poly m) (u : Times m) : evalPoly (p++q) u = evalPoly p u + evalPoly q u := by simp [evalPoly]

theorem evalDiffFactors {m : ℕ} (i : Fin m) (l : List (Factor m)) (u : Times m) :
    HasDerivAt (fun t => evalFactors l (Function.update u i t))
      (((diffFactors i l).map fun a => evalFactors a u).sum) (u i) := by
  classical
  induction l with
  | nil => simp [evalFactors,diffFactors,hasDerivAt_const]
  | cons f l ih =>
    have h := (f.hasDeriv_update u i).mul ih
    have he : ((diffFactors i (f::l)).map fun a => evalFactors a u).sum =
        (if i ∈ f.mask then f.next.eval u else 0)*evalFactors l u + f.eval u * ((diffFactors i l).map fun a => evalFactors a u).sum := by
      simp only [diffFactors,List.map_append,List.sum_append]
      have h2 : (((diffFactors i l).map (f::·)).map fun a => evalFactors a u).sum =
           f.eval u * ((diffFactors i l).map fun a => evalFactors a u).sum := by
        simp [List.map_map,Function.comp_def,evalFactors,List.sum_map_mul_left]
      rw [h2]
      by_cases hi : i ∈ f.mask <;> simp [hi,evalFactors]
    rw [he]
    simpa [evalFactors,Pi.mul_def] using h

theorem evalDiffPoly {m : ℕ} (i : Fin m) (p : Poly m) (u : Times m) :
    HasDerivAt (fun t => evalPoly p (Function.update u i t)) (evalPoly (diffPoly i p) u) (u i) := by
  induction p with
  | nil => simp [evalPoly,diffPoly,hasDerivAt_const]
  | cons q p ih =>
    have h := ((evalDiffFactors i q.2 u).const_mul q.1).add ih
    have he : evalPoly (diffPoly i (q::p)) u = q.1 * ((diffFactors i q.2).map fun a => evalFactors a u).sum + evalPoly (diffPoly i p) u := by
      simp [diffPoly,evalPoly,List.map_map,Function.comp_def,List.sum_map_mul_left]
    rw [he]
    simpa [evalPoly,Pi.add_def] using h

theorem coordDerivs_poly {m : ℕ} (p : Poly m) (l : List (Fin m)) (u : Times m) (hu : u ∈ orthant m) :
    coordDerivs l (evalPoly p) u = evalPoly (diffPolyList l p) u := by
  induction l generalizing u with
  | nil => rfl
  | cons i l ih =>
    unfold coordDerivs coordDeriv diffPolyList
    have hfun : ∀ t ∈ Ici (0:ℝ), coordDerivs l (evalPoly p) (Function.update u i t) =
        evalPoly (diffPolyList l p) (Function.update u i t) := by
      intro t ht
      apply ih
      intro k; by_cases hk : k = i
      · subst k; simpa using ht
      · simpa [Function.update_of_ne hk] using hu k
    rw [derivWithin_congr hfun (by simpa using hfun (u i) (hu i))]
    exact (evalDiffPoly i (diffPolyList l p) u).hasDerivWithinAt.derivWithin ((uniqueDiffWithinAt_Ici (u i)).mono (Ici_subset_Ici.mpr (hu i)))

def polyCost {m : ℕ} (p : Poly m) : ℝ := (p.map fun q => |q.1|).sum

def PolyShape {m : ℕ} (p : Poly m) (K J : ℕ) : Prop := ∀ q ∈ p, q.2.length ≤ K ∧ ∀ f ∈ q.2, f.order ≤ J

theorem diffFactors_length {m : ℕ} (i : Fin m) (l : List (Factor m)) : (diffFactors i l).length ≤ l.length := by
  induction l with
  | nil => simp [diffFactors]
  | cons f l ih =>
    unfold diffFactors; simp only [List.length_append,List.length_map,List.length_cons]
    by_cases hi : i ∈ f.mask <;> simp [hi] <;> omega

theorem diffFactors_shape {m : ℕ} (i : Fin m) (l r : List (Factor m)) (hr : r ∈ diffFactors i l)
    (J : ℕ) (hl : ∀ f ∈ l, f.order ≤ J) : r.length = l.length ∧ ∀ f ∈ r, f.order ≤ J+1 := by
  induction l generalizing r with
  | nil => simp [diffFactors] at hr
  | cons f l ih =>
    rcases List.mem_append.mp hr with hr|hr
    · split_ifs at hr with hi
      · simp at hr; subst r
        refine ⟨rfl,?_⟩
        intro g hg; rcases List.mem_cons.mp hg with rfl|hg
        · exact Nat.add_le_add_right (hl f (List.mem_cons_self ..)) 1
        · exact (hl g (List.mem_cons_of_mem _ hg)).trans (by omega)
      · simp at hr
    · obtain ⟨r,hr',rfl⟩ := List.mem_map.mp hr
      obtain ⟨he,hbound⟩ := ih r hr' (fun g hg => hl g (List.mem_cons_of_mem _ hg))
      refine ⟨by simp [he],?_⟩
      intro g hg; rcases List.mem_cons.mp hg with rfl|hg
      · exact (hl g (List.mem_cons_self ..)).trans (by omega)
      · exact hbound g hg

theorem diffPoly_shape {m : ℕ} (i : Fin m) (p : Poly m) (K J : ℕ) (hp : PolyShape p K J) : PolyShape (diffPoly i p) K (J+1) := by
  intro q hq
  obtain ⟨r,hr,hq⟩ := List.mem_flatMap.mp hq
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hq
  obtain ⟨he,hbound⟩ := diffFactors_shape i r.2 l hl J (hp r hr).2
  exact ⟨he ▸ (hp r hr).1,hbound⟩

theorem diffPoly_cost {m : ℕ} (i : Fin m) (p : Poly m) (K J : ℕ) (hp : PolyShape p K J) :
    polyCost (diffPoly i p) ≤ K * polyCost p := by
  induction p with
  | nil => simp [polyCost,diffPoly]
  | cons q p ih =>
    have h := ih (fun r hr => hp r (List.mem_cons_of_mem _ hr))
    have hL : ((diffFactors i q.2).length : ℝ) ≤ K := by exact_mod_cast (diffFactors_length i q.2).trans (hp q (List.mem_cons_self ..)).1
    simp only [polyCost,diffPoly,List.flatMap_cons,List.map_append,List.sum_append,List.map_map,Function.comp_def,List.map_const',List.sum_replicate,nsmul_eq_mul,List.map_cons,List.sum_cons,mul_add] at *
    exact add_le_add (mul_le_mul_of_nonneg_right hL (abs_nonneg q.1)) h

theorem diffPolyList_bound {m : ℕ} (l : List (Fin m)) (p : Poly m) (K J : ℕ) (hp : PolyShape p K J) :
    PolyShape (diffPolyList l p) K (J+l.length) ∧ polyCost (diffPolyList l p) ≤ (K:ℝ)^l.length * polyCost p := by
  induction l with
  | nil => simp [diffPolyList,hp]
  | cons i l ih =>
    obtain ⟨hs,hc⟩ := ih
    refine ⟨by simpa [diffPolyList,add_assoc] using diffPoly_shape i _ K _ hs,?_⟩
    calc polyCost (diffPolyList (i::l) p) ≤ K * polyCost (diffPolyList l p) := diffPoly_cost i _ K _ hs
      _ ≤ K * ((K:ℝ)^l.length * polyCost p) := mul_le_mul_of_nonneg_left hc (by positivity)
      _ = _ := by simp [pow_succ']; ring

theorem evalFactors_bound {m : ℕ} (l : List (Factor m)) (u : Times m) (hu : u ∈ orthant m) (J : ℕ)
    (hl : ∀ f ∈ l, f.order ≤ J) : |evalFactors l u| ≤ profileConstant J ^ l.length := by
  induction l with
  | nil => simp [evalFactors]
  | cons f l ih =>
    have hf := (profileConstant_spec J).2 f.profile f.order (hl f (List.mem_cons_self ..)) (maskSum f.mask u) (Finset.sum_nonneg fun i _ => hu i)
    have ht := ih (fun g hg => hl g (List.mem_cons_of_mem _ hg))
    simp only [evalFactors,List.map_cons,List.prod_cons,abs_mul,List.length_cons,pow_succ'] at *
    exact mul_le_mul hf ht (abs_nonneg _) ((zero_le_one' ℝ).trans (profileConstant_spec J).1)

theorem evalPoly_bound {m : ℕ} (p : Poly m) (u : Times m) (hu : u ∈ orthant m) (K J : ℕ)
    (hp : PolyShape p K J) : |evalPoly p u| ≤ polyCost p * profileConstant J ^ K := by
  induction p with
  | nil => simp [evalPoly,polyCost]
  | cons q p ih =>
    have hq := hp q (List.mem_cons_self ..)
    have hf := (evalFactors_bound q.2 u hu J hq.2).trans (pow_le_pow_right₀ (profileConstant_spec J).1 hq.1)
    have ht := ih (fun r hr => hp r (List.mem_cons_of_mem _ hr))
    calc |evalPoly (q::p) u| = |q.1*evalFactors q.2 u+evalPoly p u| := rfl
      _ ≤ |q.1*evalFactors q.2 u| + |evalPoly p u| := abs_add_le _ _
      _ ≤ |q.1| * (profileConstant J)^K + polyCost p * (profileConstant J)^K := by
        rw [abs_mul]; exact add_le_add (mul_le_mul_of_nonneg_left hf (abs_nonneg _)) ht
      _ = _ := by simp [polyCost,add_mul]

theorem coordDerivs_poly_bound {m : ℕ} (p : Poly m) (l : List (Fin m)) (u : Times m) (hu : u ∈ orthant m)
    (K J : ℕ) (hp : PolyShape p K J) :
    |coordDerivs l (evalPoly p) u| ≤ (K:ℝ)^l.length * polyCost p * profileConstant (J+l.length)^K := by
  rw [coordDerivs_poly _ _ _ hu]
  obtain ⟨hs,hc⟩ := diffPolyList_bound l p K J hp
  exact (evalPoly_bound _ _ hu K _ hs).trans (mul_le_mul_of_nonneg_right hc (by have := (profileConstant_spec (J+l.length)).1; positivity))

def PolyCertificate (s : RawSeries) (T : ℝ) (c K J : ℕ) (C : ℝ) : Prop :=
  0 ≤ T ∧ 1 ≤ C ∧ (∀ m, ((s m).length:ℝ) ≤ C^(m+1)) ∧
  ∀ m q, q ∈ s m → SyntaxBound c q.word ∧
    (∀ u ∈ orthant m, T < totalTime u → q.multiplier u = 0) ∧
    ∃ p : Poly m, q.multiplier = evalPoly p ∧ PolyShape p K J ∧ polyCost p ≤ C^(m+1)

theorem PolyCertificate.admissible {s : RawSeries} {T C : ℝ} {c K J : ℕ} (hs : PolyCertificate s T c K J C) : IsAdmissible s := by
  obtain ⟨hT,hC,hcount,hword⟩ := hs
  let B := fun j => max 1 ((K:ℝ)^j * profileConstant (J+j)^K)
  let A := fun j => C*B j
  have hB (j : ℕ) : 1 ≤ B j := le_max_left _ _
  refine ⟨T,c,A,hT,fun j => mul_nonneg (by linarith) (by linarith [hB j]),?_,?_⟩
  · intro m j
    exact (hcount m).trans (pow_le_pow_left₀ (by linarith) (by dsimp [A]; nlinarith [hB j]) _)
  · intro m q hq
    obtain ⟨hshape,hupp,p,hp,hdeg,hcost⟩ := hword m q hq
    refine ⟨hshape,by rw [hp]; exact (evalPoly_smooth p).contDiffOn,hupp,?_⟩
    intro l u hu
    rw [hp]
    have hK : 0 ≤ (K:ℝ)^l.length := by positivity
    have hP : 0 ≤ profileConstant (J+l.length)^K := by have := (profileConstant_spec (J+l.length)).1; positivity
    calc |coordDerivs l (evalPoly p) u| ≤ (K:ℝ)^l.length * polyCost p * profileConstant (J+l.length)^K := coordDerivs_poly_bound p l u hu K J hdeg
      _ ≤ B l.length * C^(m+1) := by
        calc _ ≤ (K:ℝ)^l.length * C^(m+1) * profileConstant (J+l.length)^K :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcost hK) hP
        _ = ((K:ℝ)^l.length * profileConstant (J+l.length)^K) * C^(m+1) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
      _ ≤ A l.length ^ (m+1) := by
        unfold A; rw [mul_pow]
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left (by simpa using pow_le_pow_right₀ (hB l.length) (show 1 ≤ m+1 by omega)) (by positivity)

def mulFactor {m : ℕ} (f : Factor m) (p : Poly m) : Poly m := p.map fun q => (q.1,f::q.2)

def negPoly {m : ℕ} (p : Poly m) : Poly m := p.map fun q => (-q.1,q.2)

theorem eval_mulFactor {m : ℕ} (f : Factor m) (p : Poly m) (u : Times m) : evalPoly (mulFactor f p) u = f.eval u * evalPoly p u := by
  induction p with
  | nil => simp [evalPoly,mulFactor]
  | cons q p ih =>
    simp only [mulFactor,evalPoly,List.map_cons,List.sum_cons,evalFactors,List.prod_cons] at *
    rw [ih]; ring

theorem eval_negPoly {m : ℕ} (p : Poly m) (u : Times m) : evalPoly (negPoly p) u = -evalPoly p u := by
  induction p with
  | nil => simp [negPoly,evalPoly]
  | cons q p ih => simp [negPoly,evalPoly] at *; rw [ih]; ring

theorem mulFactor_shape {m : ℕ} (f : Factor m) (p : Poly m) (K J : ℕ) (hf : f.order ≤ J) (hp : PolyShape p K J) :
    PolyShape (mulFactor f p) (K+1) J := by
  intro q hq
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hq
  obtain ⟨hL,hR⟩ := hp r hr
  refine ⟨by simp; omega,?_⟩
  intro g hg; rcases List.mem_cons.mp hg with rfl|hg
  · exact hf
  · exact hR g hg

theorem negPoly_shape {m : ℕ} (p : Poly m) (K J : ℕ) (hp : PolyShape p K J) : PolyShape (negPoly p) K J := by
  intro q hq; obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hq; exact hp r hr

theorem polyCost_mulFactor {m : ℕ} (f : Factor m) (p : Poly m) : polyCost (mulFactor f p) = polyCost p := by simp [polyCost,mulFactor,List.map_map,Function.comp_def]

theorem polyCost_negPoly {m : ℕ} (p : Poly m) : polyCost (negPoly p) = polyCost p := by simp [polyCost,negPoly,List.map_map,Function.comp_def]

def sideFactor {m : ℕ} (q : IntegratedWord m) : Factor m := ⟨.side,Finset.univ.filter (fun i => q.intervalSide i = .x),0⟩

theorem sideFactor_eval {m : ℕ} (q : IntegratedWord m) (u : Times m) : (sideFactor q).eval u = sideCutoff (sideTime q .x u) := by
  classical
  simp [sideFactor,Factor.eval,Profile.fn,maskSum,sideTime,Finset.sum_filter]

theorem PolyCertificate.split {s : RawSeries} {T C : ℝ} {c K J : ℕ} (hs : PolyCertificate s T c K J C) (ξ : Side) :
    PolyCertificate (splitSeries s ξ) T c (K+1) J (2*C) := by
  obtain ⟨hT,hC,hcount,hword⟩ := hs
  have hC' : C ≤ 2*C := by linarith
  refine ⟨hT,by linarith,?_,?_⟩
  · intro m
    simp only [splitSeries,List.length_map]
    exact (hcount m).trans (pow_le_pow_left₀ (by linarith) hC' _)
  · intro m q hq
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hq
    obtain ⟨hshape,hupp,p,hp,hdeg,hcost⟩ := hword m r hr
    refine ⟨hshape,?_,?_⟩
    · intro u hu hT
      simp [splitWord,hupp u hu hT]
    · let f := sideFactor r
      have hs' := mulFactor_shape f p K J (Nat.zero_le _) hdeg
      have hc' : polyCost (mulFactor f p) ≤ C^(m+1) := by rw [polyCost_mulFactor]; exact hcost
      cases ξ
      · refine ⟨mulFactor f p,?_,hs',hc'.trans (pow_le_pow_left₀ (by linarith) hC' _)⟩
        funext u; simp [splitWord, hp,eval_mulFactor,f,sideFactor_eval]
      · refine ⟨p++negPoly (mulFactor f p),?_,?_,?_⟩
        · funext u; simp [splitWord,hp,evalPoly_append,eval_negPoly,eval_mulFactor,f,sideFactor_eval]; ring
        · intro q hq; rcases List.mem_append.mp hq with hq|hq
          · exact ⟨(hdeg q hq).1.trans (by omega),(hdeg q hq).2⟩
          · exact negPoly_shape _ _ _ hs' q hq
        · calc polyCost (p++negPoly (mulFactor f p)) = 2*polyCost p := by simp [polyCost,negPoly,mulFactor,List.map_map,Function.comp_def]; ring
            _ ≤ 2*C^(m+1) := by linarith
            _ ≤ (2*C)^(m+1) := by
              rw [mul_pow]
              apply mul_le_mul_of_nonneg_right _ (by positivity)
              simpa using pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) (show 1 ≤ m+1 by omega)

def Controlled (s : RawSeries) : Prop := (∀ m, (s m).length ≤ 64^(m+1)) ∧
  ∀ m q, q ∈ s m → SyntaxBound 2 q.word ∧ |q.multiplier 0| ≤ (16:ℝ)^m

theorem Achi_controlled (a : Ser) (ha : SeriesBound a 2) : Controlled (Achi a ha) := by
  constructor
  · intro m
    calc (Achi a ha m).length ≤ 8^(2*m+2) := Achi_length_le a ha m
      _ = 64^(m+1) := by rw [show 2*m+2 = 2*(m+1) by omega,pow_mul]; norm_num
  · intro m q hq
    obtain ⟨u,hu,hq⟩ := List.mem_flatMap.mp hq
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hq
    obtain ⟨_,hg⟩ := (ha m).2 u.1 (Finset.mem_toList.mp u.2)
    refine ⟨substitute_bound v.2 hg,?_⟩
    change |layer a m u.1*v.1.1*cutoff (totalTime (0:Times m))| ≤ _
    have hT : totalTime (0:Times m) = 0 := by simp [totalTime]
    rw [hT,cutoff_one (by norm_num : (0:ℝ) ≤ 6),mul_one,abs_mul]
    have hC := (substitute_spec _ _ v.2).2.2.2
    exact (mul_le_mul (mass_single_le a m u.1) hC (abs_nonneg _) (mass_nonneg _)).trans (by simpa using (ha m).1)

theorem List_flatMap_bound {α β : Type*} (l : List α) (f : α → List β) (N : ℕ) (h : ∀ x ∈ l, (f x).length ≤ N) :
    (l.flatMap f).length ≤ l.length*N := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.add_mul,one_mul]
    exact (add_le_add (h x (List.mem_cons_self ..)) (ih (fun y hy => h y (List.mem_cons_of_mem _ hy)))).trans_eq (Nat.add_comm _ _)

theorem productErrors_count (a b : RawSeries) (ha : Controlled a) (hb : Controlled b) (n : ℕ) :
    (productErrors a b n).length ≤ 8192^(n+1) := by
  unfold productErrors
  have h := List_flatMap_bound ((Finset.HasAntidiagonal.antidiagonal n).toList.attach)
    (fun p => (a p.1.1).flatMap fun x => (b p.1.2).map fun y =>
      (productErrorWord x y).cast (Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_toList.mp p.2))) (64^(n+2)) (by
      intro p hp
      have he : p.1.1+p.1.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_toList.mp p.2)
      calc _ ≤ (a p.1.1).length * (b p.1.2).length := List_flatMap_bound _ _ _ (by simp)
        _ ≤ 64^(p.1.1+1)*64^(p.1.2+1) := Nat.mul_le_mul (ha.1 _) (hb.1 _)
        _ = _ := by rw [← pow_add]; congr 1; omega)
  calc _ ≤ (n+1)*64^(n+2) := by simpa [Finset.Nat.card_antidiagonal] using h
    _ ≤ 2^(n+1)*4096^(n+1) := by
      apply Nat.mul_le_mul (Nat.lt_two_pow_self).le
      calc 64^(n+2) ≤ 64^(2*(n+1)) := Nat.pow_le_pow_right (by decide) (by omega)
        _ = 4096^(n+1) := by rw [pow_mul]; norm_num
    _ = _ := by rw [← mul_pow]; norm_num

theorem replacements_length (w : OperatorWord) : (replacements w).length ≤ w.length := by
  induction w with
  | nil => simp [replacements]
  | cons q w ih =>
    have h : (replacement q).length ≤ 1 := by rcases q with ⟨k,s⟩; cases k <;> simp [replacement]
    simp only [replacements,List.length_append,List.length_map,List.length_cons]
    omega

theorem derivativeErrors_count (a : RawSeries) (ha : Controlled a) (n : ℕ) : (derivativeErrors a n).length ≤ 256^(n+1) := by
  unfold derivativeErrors
  have h := List_flatMap_bound (a n) (fun w => (replacements w.word).attach.map (derivativeErrorWord w)) (2*n+2) (by
    intro w hw
    rw [List.length_map,List.length_attach]
    exact (replacements_length _).trans (by simpa [w.length_eq] using syntaxBound_length (ha.2 n w hw).1))
  calc _ ≤ (a n).length * (2*n+2) := h
    _ ≤ 64^(n+1)*4^(n+1) := by
      apply Nat.mul_le_mul (ha.1 n)
      calc 2*n+2 ≤ 2^(2*(n+1)) := by
            have h : 2*(n+1) < 2^(2*(n+1)) := Nat.lt_two_pow_self
            simpa [Nat.mul_add] using h.le
        _ = 4^(n+1) := by rw [pow_mul]; norm_num
    _ = _ := by rw [← mul_pow]; norm_num

def cutoffFactor {m : ℕ} (S : Finset (Fin m)) (j : ℕ) : Factor m := ⟨.cutoff,S,j⟩

def productErrorPoly {m n : ℕ} (x : IntegratedWord m) (y : IntegratedWord n) : Poly (m+n) :=
  let c := x.multiplier 0 * y.multiplier 0
  [(c,[cutoffFactor (Finset.univ.map (Fin.castAddEmb n)) 0,cutoffFactor (Finset.univ.map (Fin.natAddEmb m)) 0]),(-c,[cutoffFactor Finset.univ 0])]

theorem productErrorPoly_eval {m n : ℕ} (x : IntegratedWord m) (y : IntegratedWord n) :
    (productErrorWord x y).multiplier = evalPoly (productErrorPoly x y) := by
  funext u
  simp [productErrorWord,productErrorPoly,evalPoly,evalFactors,Factor.eval,cutoffFactor,Profile.fn,maskSum,totalTime,frontTimes,backTimes,productRemainder,Finset.sum_map]
  rw [Fin.sum_univ_add u]
  ring

theorem productErrorWord_certificate {m n : ℕ} (x : IntegratedWord m) (y : IntegratedWord n)
    (hx : SyntaxBound 2 x.word) (hy : SyntaxBound 2 y.word)
    (hcx : |x.multiplier 0| ≤ (16:ℝ)^m) (hcy : |y.multiplier 0| ≤ (16:ℝ)^n) :
    SyntaxBound 4 (productErrorWord x y).word ∧
    (∀ u ∈ orthant (m+n), 14 < totalTime u → (productErrorWord x y).multiplier u = 0) ∧
    ∃ p : Poly (m+n), (productErrorWord x y).multiplier = evalPoly p ∧ PolyShape p 2 0 ∧ polyCost p ≤ (8192:ℝ)^(m+n+1) := by
  refine ⟨syntaxBound_append hx hy,?_,productErrorPoly x y,productErrorPoly_eval x y,?_,?_⟩
  · intro u hu ht
    change x.multiplier 0*y.multiplier 0*productRemainder (totalTime (frontTimes u)) (totalTime (backTimes u)) = 0
    rw [productRemainder_upper (by rw [← totalTime_concat]; exact ht),mul_zero]
  · simp [PolyShape,productErrorPoly,cutoffFactor]
  · have h : |x.multiplier 0*y.multiplier 0| ≤ (16:ℝ)^(m+n) := by rw [abs_mul,pow_add]; exact mul_le_mul hcx hcy (abs_nonneg _) (by positivity)
    calc polyCost (productErrorPoly x y) = 2*|x.multiplier 0*y.multiplier 0| := by simp [polyCost,productErrorPoly]; ring
      _ ≤ 2*16^(m+n) := by linarith
      _ ≤ _ := by rw [pow_succ']; exact mul_le_mul (by norm_num : (2:ℝ) ≤ 8192) (pow_le_pow_left₀ (by norm_num) (by norm_num) _) (by positivity) (by positivity)

theorem productErrorWord_certificate_cast {m n l : ℕ} (h : m+n=l) (x : IntegratedWord m) (y : IntegratedWord n)
    (hx : SyntaxBound 2 x.word) (hy : SyntaxBound 2 y.word)
    (hcx : |x.multiplier 0| ≤ (16:ℝ)^m) (hcy : |y.multiplier 0| ≤ (16:ℝ)^n) :
    SyntaxBound 4 ((productErrorWord x y).cast h).word ∧
    (∀ u ∈ orthant l, 14 < totalTime u → ((productErrorWord x y).cast h).multiplier u = 0) ∧
    ∃ p : Poly l, ((productErrorWord x y).cast h).multiplier = evalPoly p ∧ PolyShape p 2 0 ∧ polyCost p ≤ (8192:ℝ)^(l+1) := by
  subst l
  exact productErrorWord_certificate x y hx hy hcx hcy

theorem productErrors_certificate (a b : RawSeries) (ha : Controlled a) (hb : Controlled b) : PolyCertificate (productErrors a b) 14 4 2 0 8192 := by
  refine ⟨by norm_num,by norm_num,fun m => by exact_mod_cast productErrors_count a b ha hb m,?_⟩
  intro m q hq
  obtain ⟨p,hp,hq⟩ := List.mem_flatMap.mp hq
  obtain ⟨x,hx,hq⟩ := List.mem_flatMap.mp hq
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hq
  exact productErrorWord_certificate_cast _ x y (ha.2 _ _ hx).1 (hb.2 _ _ hy).1 (ha.2 _ _ hx).2 (hb.2 _ _ hy).2

theorem derivativeErrorWord_certificate {m : ℕ} (w : IntegratedWord m) (q : {q // q ∈ replacements w.word})
    (hw : SyntaxBound 2 w.word) (hc : |w.multiplier 0| ≤ (16:ℝ)^m) :
    SyntaxBound 3 (derivativeErrorWord w q).word ∧
    (∀ u ∈ orthant m, 7 < totalTime u → (derivativeErrorWord w q).multiplier u = 0) ∧
    ∃ p : Poly m, (derivativeErrorWord w q).multiplier = evalPoly p ∧ PolyShape p 1 1 ∧ polyCost p ≤ (256:ℝ)^(m+1) := by
  obtain ⟨hI,hW,hE,hC⟩ := replacements_spec w.word q.1 q.2
  refine ⟨?_,?_,[(w.multiplier 0*q.1.1,[cutoffFactor Finset.univ 1])],?_,?_,?_⟩
  · unfold SyntaxBound at *; simp [derivativeErrorWord,hI,hW,hE]; omega
  · intro u hu ht; simp [derivativeErrorWord,cutoff_deriv_zero_of_gt ht]
  · funext u; simp [derivativeErrorWord,evalPoly,evalFactors,Factor.eval,cutoffFactor,Profile.fn,maskSum,totalTime,iteratedDeriv_succ]
  · simp [PolyShape,cutoffFactor]
  · simp [polyCost,abs_mul,hC]
    exact hc.trans (by calc (16:ℝ)^m ≤ 256^m := pow_le_pow_left₀ (by norm_num) (by norm_num) _
                           _ ≤ 256^(m+1) := pow_le_pow_right₀ (by norm_num) (by omega))

theorem derivativeErrors_certificate (a : RawSeries) (ha : Controlled a) : PolyCertificate (derivativeErrors a) 7 3 1 1 256 := by
  refine ⟨by norm_num,by norm_num,fun m => by exact_mod_cast derivativeErrors_count a ha m,?_⟩
  intro m q hq
  obtain ⟨w,hw,hq⟩ := List.mem_flatMap.mp hq
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hq
  exact derivativeErrorWord_certificate w r (ha.2 _ _ hw).1 (ha.2 _ _ hw).2

theorem productError_representatives (a b : RawSeries) (ha : Controlled a) (hb : Controlled b) :
    IsAdmissible (splitSeries (productErrors a b) .x) ∧ HasSideSupport (splitSeries (productErrors a b) .x) .x 2 ∧
    IsAdmissible (splitSeries (productErrors a b) .y) ∧ HasSideSupport (splitSeries (productErrors a b) .y) .y 2 :=
  ⟨((productErrors_certificate a b ha hb).split .x).admissible,splitSeries_x_support _,
   ((productErrors_certificate a b ha hb).split .y).admissible,splitSeries_y_support _ (productErrors_lower a b)⟩

theorem derivativeError_representatives (a : RawSeries) (ha : Controlled a) :
    IsAdmissible (splitSeries (derivativeErrors a) .x) ∧ HasSideSupport (splitSeries (derivativeErrors a) .x) .x 2 ∧
    IsAdmissible (splitSeries (derivativeErrors a) .y) ∧ HasSideSupport (splitSeries (derivativeErrors a) .y) .y 2 :=
  ⟨((derivativeErrors_certificate a ha).split .x).admissible,splitSeries_x_support _,
   ((derivativeErrors_certificate a ha).split .y).admissible,splitSeries_y_support _ (derivativeErrors_lower a)⟩

theorem constantFamily_admissible (B : Type*) [TopologicalSpace B] {s : RawSeries} (hs : IsAdmissible s) : IsAdmissibleFamily (constantFamily B s) := by
  obtain ⟨T,c,C,hT,hC,hCount,hWord⟩ := hs
  refine ⟨T,c,C,hT,hC,by simpa [constantFamily] using hCount,?_⟩
  intro m q hq
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hq
  obtain ⟨hshape,hsmooth,hsupport,hbound⟩ := hWord m r hr
  refine ⟨hshape,fun _ => hsmooth,fun _ => hsupport,fun _ => hbound,?_⟩
  intro l u hu
  change Continuous (fun _ : B => coordDerivs l r.multiplier u)
  exact continuous_const

theorem familyAt_admissible {B : Type*} [TopologicalSpace B] (s : RawFamily B) (hs : IsAdmissibleFamily s) (b : B) : IsAdmissible (familyAt s b) := by
  obtain ⟨T,c,C,hT,hC,hCount,hWord⟩ := hs
  refine ⟨T,c,C,hT,hC,by simpa [familyAt] using hCount,?_⟩
  intro m q hq
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hq
  obtain ⟨hshape,hsmooth,hsupport,hbound,hcont⟩ := hWord m r hr
  exact ⟨hshape,hsmooth b,hsupport b,hbound b⟩

theorem coordDerivs_neg {m : ℕ} (f : Times m→ℝ) (l : List (Fin m)) (u : Times m) :
    coordDerivs l (fun t => -f t) u = -coordDerivs l f u := by
  induction l generalizing u with
  | nil => rfl
  | cons i l ih =>
    unfold coordDerivs coordDeriv
    simp_rw [ih]
    exact derivWithin.fun_neg

theorem negRaw_admissible {a : RawSeries} (ha : IsAdmissible a) : IsAdmissible (negRaw a) := by
  obtain ⟨T,c,C,hT,hC,hcount,hword⟩ := ha
  refine ⟨T,c,C,hT,hC,by simpa [negRaw] using hcount,?_⟩
  intro m q hq
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hq
  obtain ⟨hshape,hsmooth,hsup,hbound⟩ := hword m r hr
  refine ⟨hshape,hsmooth.neg,?_,?_⟩
  · intro u hu ht; simp [hsup u hu ht]
  · intro l u hu; simpa [coordDerivs_neg] using hbound l u hu

theorem sumRaw_admissible {a b : RawSeries} (ha : IsAdmissible a) (hb : IsAdmissible b) : IsAdmissible (sumRaw a b) := by
  obtain ⟨Ta,ca,Ca,hta,hCa,hcountA,hwordA⟩ := ha
  obtain ⟨Tb,cb,Cb,htb,hCb,hcountB,hwordB⟩ := hb
  let C := fun j => 2*max (Ca j) (Cb j)
  have hC (j : ℕ) : 0 ≤ C j := by dsimp [C]; exact mul_nonneg (by norm_num) ((hCa j).trans (le_max_left _ _))
  have hA (j : ℕ) : Ca j ≤ C j := by dsimp [C]; linarith [le_max_left (Ca j) (Cb j), hCa j]
  have hB (j : ℕ) : Cb j ≤ C j := by dsimp [C]; linarith [le_max_right (Ca j) (Cb j), hCb j]
  refine ⟨max Ta Tb,max ca cb,C,hta.trans (le_max_left _ _),hC,?_,?_⟩
  · intro m j
    simp only [sumRaw,List.length_append,Nat.cast_add]
    calc _ ≤ Ca j^(m+1)+Cb j^(m+1) := add_le_add (hcountA m j) (hcountB m j)
      _ ≤ 2*(max (Ca j) (Cb j))^(m+1) := by
        linarith [pow_le_pow_left₀ (hCa j) (le_max_left (Ca j) (Cb j)) (m+1),pow_le_pow_left₀ (hCb j) (le_max_right (Ca j) (Cb j)) (m+1)]
      _ ≤ C j^(m+1) := by
        unfold C; rw [mul_pow]
        exact mul_le_mul_of_nonneg_right (by simpa using pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) (show 1 ≤ m+1 by omega)) (pow_nonneg ((hCa j).trans (le_max_left _ _)) _)
  · intro m q hq
    rcases List.mem_append.mp hq with hq|hq
    · obtain ⟨hshape,hsmooth,hsup,hbound⟩ := hwordA m q hq
      exact ⟨⟨hshape.1.trans (le_max_left _ _),by have := hshape.2; omega⟩,hsmooth,
        fun u hu ht => hsup u hu ((le_max_left _ _).trans_lt ht),
        fun l u hu => (hbound l u hu).trans (pow_le_pow_left₀ (hCa _) (hA _) _)⟩
    · obtain ⟨hshape,hsmooth,hsup,hbound⟩ := hwordB m q hq
      exact ⟨⟨hshape.1.trans (le_max_right _ _),by have := hshape.2; omega⟩,hsmooth,
        fun u hu ht => hsup u hu ((le_max_right _ _).trans_lt ht),
        fun l u hu => (hbound l u hu).trans (pow_le_pow_left₀ (hCb _) (hB _) _)⟩

def leftIndices {m n : ℕ} (l : List (Fin (m+n))) : List (Fin m) := l.filterMap (Fin.addCases some (fun _ => none))

def rightIndices {m n : ℕ} (l : List (Fin (m+n))) : List (Fin n) := l.filterMap (Fin.addCases (fun _ => none) some)

theorem frontTimes_update_left {m n : ℕ} (u : Times (m+n)) (i : Fin m) (t : ℝ) :
    frontTimes (Function.update u (Fin.castAdd n i) t) = Function.update (frontTimes u) i t := by
  funext j
  by_cases hj : j = i <;> simp [frontTimes,hj]

theorem backTimes_update_left {m n : ℕ} (u : Times (m+n)) (i : Fin m) (t : ℝ) :
    backTimes (Function.update u (Fin.castAdd n i) t) = backTimes u := by
  funext j
  have h : Fin.natAdd m j ≠ Fin.castAdd n i := by intro he; have hh := congrArg Fin.val he; simp at hh; omega
  simp [backTimes,Function.update_of_ne h]

theorem frontTimes_update_right {m n : ℕ} (u : Times (m+n)) (i : Fin n) (t : ℝ) :
    frontTimes (Function.update u (Fin.natAdd m i) t) = frontTimes u := by
  funext j
  have h : Fin.castAdd n j ≠ Fin.natAdd m i := by intro he; have hh := congrArg Fin.val he; simp at hh; omega
  simp [frontTimes,Function.update_of_ne h]

theorem backTimes_update_right {m n : ℕ} (u : Times (m+n)) (i : Fin n) (t : ℝ) :
    backTimes (Function.update u (Fin.natAdd m i) t) = Function.update (backTimes u) i t := by
  funext j
  by_cases hj : j = i <;> simp [backTimes,hj]

theorem coordDerivs_concat {m n : ℕ} (f : Times m→ℝ) (g : Times n→ℝ) (l : List (Fin (m+n))) (u : Times (m+n)) :
    coordDerivs l (fun u => f (frontTimes u)*g (backTimes u)) u =
    coordDerivs (leftIndices l) f (frontTimes u)*coordDerivs (rightIndices l) g (backTimes u) := by
  induction l generalizing u with
  | nil => rfl
  | cons i l ih =>
    induction i using Fin.addCases with
    | left i =>
      simp only [coordDerivs,coordDeriv,leftIndices,rightIndices,List.filterMap_cons,Fin.addCases_left]
      simp_rw [ih,frontTimes_update_left,backTimes_update_left]
      apply derivWithin_mul_const_field
    | right i =>
      simp only [coordDerivs,coordDeriv,leftIndices,rightIndices,List.filterMap_cons,Fin.addCases_right]
      simp_rw [ih,frontTimes_update_right,backTimes_update_right]
      apply derivWithin_const_mul_field

theorem concatWord_smooth {m n : ℕ} (x : IntegratedWord m) (y : IntegratedWord n)
    (hx : ContDiffOn ℝ (⊤:ℕ∞) x.multiplier (orthant m)) (hy : ContDiffOn ℝ (⊤:ℕ∞) y.multiplier (orthant n)) :
    ContDiffOn ℝ (⊤:ℕ∞) (concatWord x y).multiplier (orthant (m+n)) := by
  apply ContDiffOn.mul
  · apply hx.comp
    · exact (contDiff_pi.mpr fun i => contDiff_apply ℝ (fun _ : Fin (m+n) => ℝ) (Fin.castAdd n i)).contDiffOn
    · exact fun u hu i => hu (Fin.castAdd n i)
  · apply hy.comp
    · exact (contDiff_pi.mpr fun i => contDiff_apply ℝ (fun _ : Fin (m+n) => ℝ) (Fin.natAdd m i)).contDiffOn
    · exact fun u hu i => hu (Fin.natAdd m i)

theorem List_flatMap_bound_real {α β : Type*} (l : List α) (f : α → List β) (N : ℝ) (h : ∀ x ∈ l, ((f x).length:ℝ) ≤ N) :
    ((l.flatMap f).length:ℝ) ≤ (l.length:ℝ)*N := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    linarith [h x (List.mem_cons_self ..),ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

def majorantConstants (Ca Cb : ℕ→ℝ) (j : ℕ) : ℝ := 1+∑ i ∈ Finset.range (j+1), (Ca i+Cb i)

theorem majorantConstants_spec (Ca Cb : ℕ→ℝ) (ha : ∀ j, 0 ≤ Ca j) (hb : ∀ j, 0 ≤ Cb j) (j : ℕ) :
    1 ≤ majorantConstants Ca Cb j ∧ ∀ i ≤ j, Ca i ≤ majorantConstants Ca Cb j ∧ Cb i ≤ majorantConstants Ca Cb j := by
  unfold majorantConstants
  refine ⟨by have h := Finset.sum_nonneg (s := Finset.range (j+1)) (fun i _ => add_nonneg (ha i) (hb i)); linarith,?_⟩
  intro i hi
  have h := Finset.single_le_sum (f := fun i => Ca i+Cb i) (fun i _ => add_nonneg (ha i) (hb i)) (Finset.mem_range.mpr (show i < j+1 by omega))
  exact ⟨by linarith [hb i],by linarith [ha i]⟩

theorem mulRaw_count (a b : RawSeries) (Ca Cb : ℕ→ℝ) (ha : ∀ m j, ((a m).length:ℝ) ≤ Ca j^(m+1))
    (hb : ∀ m j, ((b m).length:ℝ) ≤ Cb j^(m+1)) (hCa : ∀ j, 0 ≤ Ca j) (hCb : ∀ j, 0 ≤ Cb j) (m j : ℕ) :
    ((mulRaw a b m).length:ℝ) ≤ (2*majorantConstants Ca Cb j ^2)^(m+1) := by
  let M := majorantConstants Ca Cb j
  have hM := (majorantConstants_spec Ca Cb hCa hCb j).1
  have hMa := ((majorantConstants_spec Ca Cb hCa hCb j).2 j le_rfl).1
  have hMb := ((majorantConstants_spec Ca Cb hCa hCb j).2 j le_rfl).2
  unfold mulRaw
  have h := List_flatMap_bound_real ((Finset.HasAntidiagonal.antidiagonal m).toList.attach)
    (fun p => (a p.1.1).flatMap fun x => (b p.1.2).map fun y =>
      (concatWord x y).cast (Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_toList.mp p.2))) (M^(m+2)) (by
      intro p hp
      have he : p.1.1+p.1.2 = m := Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_toList.mp p.2)
      calc _ ≤ ((a p.1.1).length:ℝ) * ((b p.1.2).length:ℝ) := List_flatMap_bound_real _ _ _ (by simp)
        _ ≤ M^(p.1.1+1)*M^(p.1.2+1) := mul_le_mul ((ha _ j).trans (pow_le_pow_left₀ (hCa j) hMa _)) ((hb _ j).trans (pow_le_pow_left₀ (hCb j) hMb _)) (by positivity) (by positivity)
        _ = _ := by rw [← pow_add]; congr 1; omega)
  calc _ ≤ ((m:ℝ)+1)*M^(m+2) := by simpa [Finset.Nat.card_antidiagonal] using h
    _ ≤ 2^(m+1)*M^(2*(m+1)) := by
      apply mul_le_mul
      · exact_mod_cast (show m+1 ≤ 2^(m+1) from Nat.lt_two_pow_self.le)
      · exact pow_le_pow_right₀ hM (by omega)
      · positivity
      · positivity
    _ = _ := by rw [pow_mul,← mul_pow]

theorem concatWord_bound_cast {m n l : ℕ} (he : m+n=l) (x : IntegratedWord m) (y : IntegratedWord n)
    (Ta Tb : ℝ) (ca cb : ℕ) (Ca Cb : ℕ→ℝ) (hCa : ∀ j, 0 ≤ Ca j) (hCb : ∀ j, 0 ≤ Cb j)
    (hshapeX : SyntaxBound ca x.word) (hshapeY : SyntaxBound cb y.word)
    (hsmoothX : ContDiffOn ℝ (⊤:ℕ∞) x.multiplier (orthant m)) (hsmoothY : ContDiffOn ℝ (⊤:ℕ∞) y.multiplier (orthant n))
    (hsupX : ∀ u ∈ orthant m, Ta < totalTime u → x.multiplier u = 0) (hsupY : ∀ u ∈ orthant n, Tb < totalTime u → y.multiplier u = 0)
    (hboundX : ∀ l u, u ∈ orthant m → |coordDerivs l x.multiplier u| ≤ Ca l.length^(m+1))
    (hboundY : ∀ l u, u ∈ orthant n → |coordDerivs l y.multiplier u| ≤ Cb l.length^(n+1)) :
    let q := (concatWord x y).cast he
    SyntaxBound (ca+cb) q.word ∧ ContDiffOn ℝ (⊤:ℕ∞) q.multiplier (orthant l) ∧
    (∀ u ∈ orthant l, Ta+Tb < totalTime u → q.multiplier u = 0) ∧
    ∀ L u, u ∈ orthant l → |coordDerivs L q.multiplier u| ≤ (2*majorantConstants Ca Cb L.length ^2)^(l+1) := by
  subst l
  refine ⟨syntaxBound_append hshapeX hshapeY,concatWord_smooth x y hsmoothX hsmoothY,?_,?_⟩
  · intro u hu ht
    have huX : frontTimes u ∈ orthant m := fun i => hu (Fin.castAdd n i)
    have huY : backTimes u ∈ orthant n := fun i => hu (Fin.natAdd m i)
    change x.multiplier (frontTimes u)*y.multiplier (backTimes u) = 0
    rw [totalTime_concat] at ht
    by_cases h : Ta < totalTime (frontTimes u)
    · rw [hsupX _ huX h,zero_mul]
    · rw [hsupY _ huY (by linarith),mul_zero]
  · intro L u hu
    let M := majorantConstants Ca Cb L.length
    have hM := (majorantConstants_spec Ca Cb hCa hCb L.length).1
    have hMx := ((majorantConstants_spec Ca Cb hCa hCb L.length).2 (leftIndices L).length (List.length_filterMap_le ..)).1
    have hMy := ((majorantConstants_spec Ca Cb hCa hCb L.length).2 (rightIndices L).length (List.length_filterMap_le ..)).2
    change |coordDerivs L (fun u => x.multiplier (frontTimes u)*y.multiplier (backTimes u)) u| ≤ _
    rw [coordDerivs_concat,abs_mul]
    have hx := (hboundX (leftIndices L) (frontTimes u) (fun i => hu (Fin.castAdd n i))).trans (pow_le_pow_left₀ (hCa _) hMx _)
    have hy := (hboundY (rightIndices L) (backTimes u) (fun i => hu (Fin.natAdd m i))).trans (pow_le_pow_left₀ (hCb _) hMy _)
    calc _ ≤ M^(m+1)*M^(n+1) := mul_le_mul hx hy (abs_nonneg _) (by positivity)
      _ = M^(m+n+2) := by rw [← pow_add]; congr 1; omega
      _ ≤ M^(2*(m+n+1)) := pow_le_pow_right₀ hM (by omega)
      _ ≤ _ := by rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) (by nlinarith [sq_nonneg M]) _

theorem mulRaw_admissible {a b : RawSeries} (ha : IsAdmissible a) (hb : IsAdmissible b) : IsAdmissible (mulRaw a b) := by
  obtain ⟨Ta,ca,Ca,hta,hCa,hCountA,hWordA⟩ := ha
  obtain ⟨Tb,cb,Cb,htb,hCb,hCountB,hWordB⟩ := hb
  refine ⟨Ta+Tb,ca+cb,fun j => 2*majorantConstants Ca Cb j ^2,by linarith,fun _ => by positivity,
    mulRaw_count a b Ca Cb hCountA hCountB hCa hCb,?_⟩
  intro m q hq
  obtain ⟨p,hp,hq⟩ := List.mem_flatMap.mp hq
  obtain ⟨x,hx,hq⟩ := List.mem_flatMap.mp hq
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hq
  obtain ⟨hSX,hDX,hUX,hBX⟩ := hWordA _ x hx
  obtain ⟨hSY,hDY,hUY,hBY⟩ := hWordB _ y hy
  exact concatWord_bound_cast _ x y Ta Tb ca cb Ca Cb hCa hCb hSX hSY hDX hDY hUX hUY hBX hBY

theorem totalTime_reverse {m : ℕ} (u : Times m) : totalTime (reverseTimes u) = totalTime u := by
  exact Equiv.sum_comp (Fin.revPerm) u

theorem reverseTimes_update {m : ℕ} (u : Times m) (i : Fin m) (t : ℝ) :
    reverseTimes (Function.update u i t) = Function.update (reverseTimes u) i.rev t := by
  funext j
  by_cases hj : j = i.rev
  · subst j; simp [reverseTimes]
  · have h : j.rev ≠ i := by intro he; apply hj; rw [← he,Fin.rev_rev]
    simp [reverseTimes,Function.update_of_ne h,Function.update_of_ne hj]

theorem coordDerivs_reverse {m : ℕ} (f : Times m→ℝ) (l : List (Fin m)) (u : Times m) :
    coordDerivs l (fun u => f (reverseTimes u)) u = coordDerivs (l.map Fin.rev) f (reverseTimes u) := by
  induction l generalizing u with
  | nil => rfl
  | cons i l ih =>
    simp only [coordDerivs,coordDeriv,List.map_cons]
    simp_rw [ih,reverseTimes_update]
    simp [reverseTimes]

theorem adjointWord_intervals (w : OperatorWord) : wordIntervals (adjointWord w) = wordIntervals w := by
  simp [adjointWord,wordIntervals,adjointLetter,List.map_map,Function.comp_def]

theorem adjointWord_weight (w : OperatorWord) : wordWeight (adjointWord w) = wordWeight w := by
  simp [adjointWord,wordWeight,adjointLetter,List.map_map,Function.comp_def]

theorem adjointWord_exceptional (w : OperatorWord) : wordExceptions (adjointWord w) = wordExceptions w := by
  simp [adjointWord,wordExceptions,adjointLetter,List.map_map,Function.comp_def]

theorem starRaw_admissible {a : RawSeries} (ha : IsAdmissible a) : IsAdmissible (starRaw a) := by
  obtain ⟨T,c,C,hT,hC,hcount,hword⟩ := ha
  refine ⟨T,c,C,hT,hC,by simpa [starRaw] using hcount,?_⟩
  intro m q hq
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hq
  obtain ⟨hshape,hsmooth,hsup,hbound⟩ := hword m r hr
  refine ⟨?_,?_,?_,?_⟩
  · simpa [starWord,SyntaxBound,adjointWord_weight,adjointWord_exceptional,adjointWord_intervals] using hshape
  · apply hsmooth.comp
    · exact (contDiff_pi.mpr fun (i : Fin m) => contDiff_apply ℝ (fun _ : Fin m => ℝ) i.rev).contDiffOn
    · exact fun u hu i => hu i.rev
  · intro u hu ht
    apply hsup (reverseTimes u) (fun i => hu i.rev)
    simpa [totalTime_reverse] using ht
  · intro l u hu
    change |coordDerivs l (fun u => r.multiplier (reverseTimes u)) u| ≤ _
    rw [coordDerivs_reverse]
    simpa using hbound (l.map Fin.rev) (reverseTimes u) (fun i => hu i.rev)

theorem intervalSides_append (w v : OperatorWord) : intervalSides (w++v) = intervalSides w++intervalSides v := by
  induction w with
  | nil => rfl
  | cons q w ih => by_cases h : q.kind.intervalCount = 1 <;> simp [intervalSides,h,ih]

theorem concatWord_intervalSide_left {m n : ℕ} (x : IntegratedWord m) (y : IntegratedWord n) (i : Fin m) :
    (concatWord x y).intervalSide (Fin.castAdd n i) = x.intervalSide i := by
  unfold IntegratedWord.intervalSide
  simp only [concatWord,intervalSides_append,Fin.val_castAdd]
  exact List.getElem_append_left (by rw [intervalSides_length,x.length_eq]; exact i.isLt)

theorem concatWord_intervalSide_right {m n : ℕ} (x : IntegratedWord m) (y : IntegratedWord n) (i : Fin n) :
    (concatWord x y).intervalSide (Fin.natAdd m i) = y.intervalSide i := by
  unfold IntegratedWord.intervalSide
  simp only [concatWord,intervalSides_append,Fin.val_natAdd]
  rw [List.getElem_append_right (by rw [intervalSides_length,x.length_eq]; omega)]
  congr 1
  rw [intervalSides_length,x.length_eq]
  omega

theorem concatWord_sideTime {m n : ℕ} (x : IntegratedWord m) (y : IntegratedWord n) (s : Side) (u : Times (m+n)) :
    sideTime (concatWord x y) s u = sideTime x s (frontTimes u) + sideTime y s (backTimes u) := by
  unfold sideTime
  rw [Fin.sum_univ_add]
  simp [concatWord_intervalSide_left,concatWord_intervalSide_right,frontTimes,backTimes]

theorem mulRaw_sideSupport_left (a b : RawSeries) (s : Side) (T : ℝ) (ha : HasSideSupport a s T) :
    HasSideSupport (mulRaw a b) s T := by
  intro m q hq
  obtain ⟨p,hp,hq⟩ := List.mem_flatMap.mp hq
  obtain ⟨x,hx,hq⟩ := List.mem_flatMap.mp hq
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hq
  have hgen {i j k : ℕ} (he : i+j=k) (x : IntegratedWord i) (y : IntegratedWord j)
      (hxs : ∀ u ∈ orthant i, sideTime x s u < T → x.multiplier u = 0)
      (u : Times k) (hu : u ∈ orthant k) (ht : sideTime ((concatWord x y).cast he) s u < T) :
      ((concatWord x y).cast he).multiplier u = 0 := by
    subst k
    change sideTime (concatWord x y) s u < T at ht
    rw [concatWord_sideTime] at ht
    have hY := sideTime_nonneg y s (backTimes u) (fun i => hu (Fin.natAdd _ i))
    change x.multiplier (frontTimes u)*y.multiplier (backTimes u) = 0
    rw [hxs (frontTimes u) (fun i => hu (Fin.castAdd _ i)) (by linarith),zero_mul]
  exact hgen _ x y (ha _ _ hx)

theorem mulRaw_sideSupport_right (a b : RawSeries) (s : Side) (T : ℝ) (hb : HasSideSupport b s T) :
    HasSideSupport (mulRaw a b) s T := by
  intro m q hq
  obtain ⟨p,hp,hq⟩ := List.mem_flatMap.mp hq
  obtain ⟨x,hx,hq⟩ := List.mem_flatMap.mp hq
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hq
  have hgen {i j k : ℕ} (he : i+j=k) (x : IntegratedWord i) (y : IntegratedWord j)
      (hys : ∀ u ∈ orthant j, sideTime y s u < T → y.multiplier u = 0)
      (u : Times k) (hu : u ∈ orthant k) (ht : sideTime ((concatWord x y).cast he) s u < T) :
      ((concatWord x y).cast he).multiplier u = 0 := by
    subst k
    change sideTime (concatWord x y) s u < T at ht
    rw [concatWord_sideTime] at ht
    have hX := sideTime_nonneg x s (frontTimes u) (fun i => hu (Fin.castAdd _ i))
    change x.multiplier (frontTimes u)*y.multiplier (backTimes u) = 0
    rw [hys (backTimes u) (fun i => hu (Fin.natAdd _ i)) (by linarith),mul_zero]
  exact hgen _ x y (hb _ _ hy)

theorem sumRaw_sideSupport (a b : RawSeries) (s : Side) (T : ℝ) (ha : HasSideSupport a s T) (hb : HasSideSupport b s T) : HasSideSupport (sumRaw a b) s T := by
  intro m q hq
  exact (List.mem_append.mp hq).elim (ha m q) (hb m q)

theorem negRaw_sideSupport (a : RawSeries) (s : Side) (T : ℝ) (ha : HasSideSupport a s T) : HasSideSupport (negRaw a) s T := by
  intro m q hq u hu ht
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hq
  change -r.multiplier u = 0
  rw [ha m r hr u hu ht,neg_zero]

theorem intervalSides_adjoint (w : OperatorWord) : intervalSides (adjointWord w) = (intervalSides w).reverse.map Side.other := by
  induction w with
  | nil => rfl
  | cons q w ih =>
    have h : adjointWord (q::w) = adjointWord w ++ [adjointLetter q] := by simp [adjointWord]
    rw [h,intervalSides_append,ih]
    by_cases hi : q.kind.intervalCount = 1 <;> simp [intervalSides,hi,adjointLetter]

theorem starWord_intervalSide {m : ℕ} (q : IntegratedWord m) (i : Fin m) :
    (starWord q).intervalSide i = (q.intervalSide i.rev).other := by
  unfold IntegratedWord.intervalSide
  simp only [starWord,intervalSides_adjoint,List.getElem_map,List.getElem_reverse,intervalSides_length,q.length_eq]
  congr 2
  simp [Fin.val_rev]; omega

theorem starWord_sideTime {m : ℕ} (q : IntegratedWord m) (s : Side) (u : Times m) :
    sideTime (starWord q) s u = sideTime q s.other (reverseTimes u) := by
  unfold sideTime
  simp only [starWord_intervalSide,reverseTimes]
  rw [← Equiv.sum_comp (Fin.revPerm) (fun i => if q.intervalSide i = s.other then u i.rev else 0)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : (q.intervalSide i.rev).other = s ↔ q.intervalSide i.rev = s.other := by cases q.intervalSide i.rev <;> cases s <;> decide
  simp [Fin.revPerm,h]

theorem starRaw_sideSupport (a : RawSeries) (s : Side) (T : ℝ) (ha : HasSideSupport a s T) : HasSideSupport (starRaw a) s.other T := by
  intro m q hq u hu ht
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hq
  change r.multiplier (reverseTimes u) = 0
  apply ha m r hr (reverseTimes u) (fun i => hu i.rev)
  rwa [starWord_sideTime,Side.other_other] at ht

theorem starWord_starWord {m : ℕ} (q : IntegratedWord m) : starWord (starWord q) = q := by
  cases q with
  | mk w hw f =>
    have h : adjointWord (adjointWord w) = w := by
      simp [adjointWord,List.map_reverse,List.map_map,Function.comp_def,adjointLetter]
    unfold starWord
    congr 1
    funext u
    change f (reverseTimes (reverseTimes u)) = f u
    rw [show reverseTimes (reverseTimes u) = u by funext i; simp [reverseTimes]]

theorem starRaw_starRaw (a : RawSeries) : starRaw (starRaw a) = a := by
  funext m
  unfold starRaw
  rw [List.map_map]
  have h : (starWord : IntegratedWord m → IntegratedWord m) ∘ starWord = id := funext starWord_starWord
  rw [h,List.map_id]

theorem zeroRaw_admissible : IsAdmissible zeroRaw := by
  refine ⟨0,0,fun _ => 1,by norm_num,by simp,by simp [zeroRaw],?_⟩
  intro m q hq; simp [zeroRaw] at hq

theorem oneRaw_admissible : IsAdmissible oneRaw := by
  refine ⟨0,0,fun _ => 1,by norm_num,by simp,?_,?_⟩
  · intro m j; by_cases h : m = 0 <;> simp [oneRaw,h]
  · intro m q hq
    by_cases h : m = 0
    · subst m
      simp only [oneRaw,dite_true,List.mem_singleton] at hq
      subst q
      refine ⟨by simp [SyntaxBound,wordIntervals,wordWeight,wordExceptions],contDiff_const.contDiffOn,?_,?_⟩
      · intro u hu ht; simp [totalTime] at ht
      · intro l u hu
        have he : l = [] := by cases l with | nil => rfl | cons i l => exact Fin.elim0 i
        simp [he,coordDerivs]
    · simp [oneRaw,h] at hq

def AdmissibleSeries.add (a b : AdmissibleSeries) : AdmissibleSeries := ⟨sumRaw a.1 b.1,sumRaw_admissible a.2 b.2⟩

def AdmissibleSeries.neg (a : AdmissibleSeries) : AdmissibleSeries := ⟨negRaw a.1,negRaw_admissible a.2⟩

def AdmissibleSeries.mul (a b : AdmissibleSeries) : AdmissibleSeries := ⟨mulRaw a.1 b.1,mulRaw_admissible a.2 b.2⟩

def AdmissibleSeries.star (a : AdmissibleSeries) : AdmissibleSeries := ⟨starRaw a.1,starRaw_admissible a.2⟩

def AdmissibleSeries.zero : AdmissibleSeries := ⟨zeroRaw,zeroRaw_admissible⟩

def AdmissibleSeries.one : AdmissibleSeries := ⟨oneRaw,oneRaw_admissible⟩

theorem AW_controlled : Controlled AW.1 := Achi_controlled W (SeriesBound_weaken W_bound (by decide))

theorem Ak_controlled : Controlled Ak.1 := Achi_controlled k (SeriesBound_weaken k_bound (by decide))

def squareError (s : Side) : RawSeries := sumRaw (splitSeries (derivativeErrors AW.1) s) (splitSeries (productErrors AW.1 AW.1) s)

def contractionError (s : Side) : RawSeries := sumRaw (sumRaw (splitSeries (derivativeErrors Ak.1) s) (splitSeries (productErrors AW.1 Ak.1) s))
  (splitSeries (productErrors Ak.1 AW.1) s)

theorem squareError_representative (s : Side) : IsAdmissible (squareError s) ∧ HasSideSupport (squareError s) s 2 := by
  obtain ⟨hDx,hSx,hDy,hSy⟩ := derivativeError_representatives AW.1 AW_controlled
  obtain ⟨hPx,hTx,hPy,hTy⟩ := productError_representatives AW.1 AW.1 AW_controlled AW_controlled
  cases s
  · exact ⟨sumRaw_admissible hDx hPx,sumRaw_sideSupport _ _ _ _ hSx hTx⟩
  · exact ⟨sumRaw_admissible hDy hPy,sumRaw_sideSupport _ _ _ _ hSy hTy⟩

theorem contractionError_representative (s : Side) : IsAdmissible (contractionError s) ∧ HasSideSupport (contractionError s) s 2 := by
  obtain ⟨hDx,hSx,hDy,hSy⟩ := derivativeError_representatives Ak.1 Ak_controlled
  obtain ⟨hPx,hTx,hPy,hTy⟩ := productError_representatives AW.1 Ak.1 AW_controlled Ak_controlled
  obtain ⟨hQx,hUx,hQy,hUy⟩ := productError_representatives Ak.1 AW.1 Ak_controlled AW_controlled
  cases s
  · exact ⟨sumRaw_admissible (sumRaw_admissible hDx hPx) hQx,sumRaw_sideSupport _ _ _ _ (sumRaw_sideSupport _ _ _ _ hSx hTx) hUx⟩
  · exact ⟨sumRaw_admissible (sumRaw_admissible hDy hPy) hQy,sumRaw_sideSupport _ _ _ _ (sumRaw_sideSupport _ _ _ _ hSy hTy) hUy⟩

theorem errorFamilies (s : Side) :
    IsAdmissibleFamily (constantFamily ℝ (squareError s)) ∧ HasSideSupport (squareError s) s 2 ∧
    IsAdmissibleFamily (constantFamily ℝ (contractionError s)) ∧ HasSideSupport (contractionError s) s 2 :=
  ⟨constantFamily_admissible ℝ (squareError_representative s).1,(squareError_representative s).2,
   constantFamily_admissible ℝ (contractionError_representative s).1,(contractionError_representative s).2⟩

end Novikov.IntegratedWords
