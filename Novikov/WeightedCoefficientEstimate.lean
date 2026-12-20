module

public import Novikov.WeightedCoefficient
public import Novikov.Curvature.AugmentedNormalizedTag
public import Novikov.Curvature.ScoreRegularConnection

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Finset Novikov.PathCalculus
open scoped BigOperators ContDiff

namespace Novikov

theorem prefixTime_limit (n m : ℕ) (w : ℤ→ℝ) (T : ℝ) (hT : 0 ≤ T)
    (hw : AbsoluteTimeLimit n m w T) : prefixTime n m w  ≤  T := by
  by_cases hm : m=0
  · simpa [hm,prefixTime] using hT
  · rw [prefixTime,ite_eq_right hm]
    exact hw _ (by omega) (by omega)

theorem derivative_polynomial_factor (s e d j : ℕ) (hj : j  ≤  s) (C n : ℝ) (hC : 1 ≤ C) (hn : 1 ≤ n) :
    (2:ℝ)^(2*j*j)*(C*n^e)^j*(d:ℝ)^j  ≤ 
      ((2:ℝ)^(2*s*s)*C^s)*(1+n+(d:ℝ))^(e*s+s) := by
  have hbase : 1  ≤  C*n^e := one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ hn)
  have hd : 1  ≤  1+n+(d:ℝ) := by linarith
  have h₂ : (2:ℝ)^(2*j*j)  ≤  2^(2*s*s) := pow_le_pow_right₀ (by norm_num) (by nlinarith)
  have hcn : (C*n^e)^j  ≤  (C*n^e)^s := pow_le_pow_right₀ hbase hj
  have hdj : (d:ℝ)^j  ≤  (1+n+d)^s := by
    exact (pow_le_pow_left₀ (by positivity) (by linarith) j).trans (pow_le_pow_right₀ hd hj)
  calc
    _  ≤  (2:ℝ)^(2*s*s)*(C*n^e)^s*(1+n+d)^s := by gcongr
    _ = ((2:ℝ)^(2*s*s)*C^s)*(n^(e*s)*(1+n+d)^s) := by rw [mul_pow,←pow_mul]; ring
    _  ≤  ((2:ℝ)^(2*s*s)*C^s)*((1+n+d)^(e*s)*(1+n+d)^s) := by
      gcongr
      linarith
    _ = _ := by rw [←pow_add]

theorem scoreConnection_traceDerivativeSharp_limit_of_polynomial {G A : Type*}
    [Group G] [Fintype A] [DecidableEq G] [MeasurableSpace G] [MeasurableSingletonClass G]
    (P : Group.Generators G A) (c Tstar : ℝ) (hT : 0 ≤ Tstar) (s : ℕ)
    (hrow : ∀ r : ℝ,1 ≤ r → ∀ (S : Finset G) (j : S),letI := P.normedGroup;
      ∑ i : S,scoreKernel r i j  ≤  Real.exp (c*r))
    (axes : ℕ→ℕ→Finset ℤ) (e : ℕ)
    (hpoly : ∀ η : ℝ, ∀ hη0 : 0 < η, ∀ hη1 : η ≤ 1/1000, ∀ L : ℝ, ∀ hL : 1 ≤ L,
      ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℝ, ∀ hn : 1 ≤ n, ∀ J : ℕ, ∀ hJ : dyadicRadius L n J ≤ 1/32,
      letI := P.normedGroup
      let p := CurvatureParameters.ofScore P c L n hL (zero_lt_one.trans_le hn) η hη0 hη1 J hJ
      ∀ τ Q d m, Q.n=d+m → ∀ a : PrefixFactor, a.futureOrigin (p.connection τ) d m Q →
      ∀ w, absoluteChronological d m w → AbsoluteTimeLimit d m w Tstar →
      ∀ u : List ℤ, u.length ≤ s → (∀ i∈u,i∈axes d m) → ∀ I, |p.normalizedTag Q d m w τ (u,a) I| ≤ C*n^e) :
    ∃ C₀ : ℝ,1 ≤ C₀ ∧ ∀ η : ℝ, ∀ hη0 : 0 < η, ∀ hη1 : η ≤ 1/1000,
      ∀ ζ ε : ℝ, 0 < ζ → 0 < ε →
      ∀ᶠ L : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
      ∃ hL : (1:ℝ) ≤ L,∃ hn : (0:ℝ) < n,∃ J : ℕ,∃ hJ : dyadicRadius L n J ≤ 1/32,
      0 < J ∧ (1/64:ℝ) < dyadicRadius L n J ∧ 1/32 < dyadicRadius L n (J+1) ∧ letI := P.normedGroup
      let p := CurvatureParameters.ofScore P c L n hL hn η hη0 hη1 J hJ
      ∀ (q : TraceChart G) (l : List (SingleLetter G)) (w : ℤ→ℝ),
      let m := intervalNumber l
      let Q := terminalTrace q l
      absoluteChronological q.n m w → AbsoluteTimeLimit q.n m w Tstar →
      ∀ (τ : Set.Icc (0:ℝ) 1) (r : List ℤ),r.length ≤ s → (∀ i∈r,i∈axes q.n m) →
      ∀ (I : Finset ℤ), I⊆chartAxes (q.n+m) →
      |localDerivs r (absoluteTimeForm q.n m (bodyFactors (deferredBodies (compileTrace (p.connection τ) q l))).prod) w I|  ≤ 
        Real.exp (∫ t in 0..prefixTime q.n m w,p.motionRate Q.labels (fun i=>physicalCuts q.n w i.val-t) τ) *
          (C₀^(l.length+I.card+1)*Real.exp (ε*n)*coefficientPower ζ n I.card*
            ∏ i ∈ I.image (absoluteInsertReidx q.n),extendedJump Q i) := by
  let b := e*s+s
  let C₀ : ℝ := 8*2^b
  have hC₀ : 1 ≤ C₀ := by unfold C₀; exact one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (by norm_num))
  refine ⟨C₀,hC₀,?_⟩
  intro η hη0 hη1 ζ ε hζ hε
  filter_upwards [scoreConnection_normalizedSublist_limit P c hrow η hη0 hη1 ζ hζ Tstar hT,eventually_ge_atTop 1] with L hL hL1
  have hL' : (1:ℝ) ≤ L := by exact_mod_cast hL1
  obtain ⟨D,hD,hL⟩ := hL
  obtain ⟨C,hC,hpoly'⟩ := hpoly η hη0 hη1 L hL'
  let Cpoly := (2:ℝ)^(2*s*s)*C^s
  have hCpoly : 0 ≤ Cpoly := by unfold Cpoly; positivity
  filter_upwards [hL,derivativeFactor_absorption b Cpoly D ε hCpoly hD hε,eventually_ge_atTop 1,
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop (1/ζ))] with n hn hAbs hn1 hζn
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn1
  have hζn' : 1 ≤ ζ*(n:ℝ) := by have := (div_le_iff₀ hζ).mp hζn; simpa [mul_comm] using this
  obtain ⟨hL'',hn'',J,hJ,hJpos,hJlo,hJhi,hSharp⟩ := hn
  refine ⟨hL'',hn'',J,hJ,hJpos,hJlo,hJhi,?_⟩
  let := P.normedGroup
  let p := CurvatureParameters.ofScore P c L n hL'' hn'' η hη0 hη1 J hJ
  have hrow' := hrow (L^2) (one_le_pow₀ hL'')
  obtain ⟨R,hR⟩ := scoreConnection_regular_fixed P c L n hL'' hn'' η hη0 hη1 J hJ hrow'
  dsimp only
  intro q l w hw htime τ r hr hra I hI
  let m := intervalNumber l
  let Q := terminalTrace q l
  let E := D*(n:ℝ)^(1/4:ℝ)
  let B := C*(n:ℝ)^e
  have hB : 1 ≤ B := one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ hn')
  have hjet (a : PrefixFactor) (ha : a∈prefixFactors 0 (deferredGradedBodies (compileTraceGraded (p.connection τ) q l)))
      (u : List ℤ) (_hu : u ≠ []) (hu' : u.length ≤ r.length) (hua : ∀ i∈u,i∈r) (K : Finset ℤ) :
      |p.normalizedTag Q q.n m w τ (u,a) K| ≤ B := by
    exact hpoly' n hn' J hJ τ Q q.n m (q.terminalTrace_count l) a
      (by simpa [m,Q] using tracePrefixFactors_futureOrigin (p.connection τ) q.n 0 q l (by simp) a ha)
      w hw htime u (hu'.trans hr) (fun i hi=>hra i (hua i hi)) K
  have h := p.traceSharp_derivative_bound (fun g x y=>dist_mul_left g x y) R hR q l w hw τ r ζ E B hζn' hB hjet
    (hSharp q l w hw (prefixTime_limit _ _ _ _ hT htime) τ) I hI
  have hPoly := derivative_polynomial_factor s e l.length r.length hr C n hC hn'
  have hAbs' := hAbs l.length
  have hBound : Real.exp E*((2:ℝ)^(2*r.length*r.length)*B^r.length*(l.length:ℝ)^r.length)  ≤ 
      Real.exp (ε*n)*(2^b)^l.length := by
    refine (mul_le_mul_of_nonneg_left hPoly (Real.exp_nonneg E)).trans ?_
    simpa [Cpoly,E,b,mul_comm,mul_left_comm,mul_assoc] using hAbs'
  have hBase : (2:ℝ)^l.length*(8:ℝ)^I.card*(2^b)^l.length ≤ C₀^(l.length+I.card+1) := by
    calc
      _ = (2*2^b)^l.length*8^I.card := by rw [mul_pow]; ring
      _  ≤  C₀^l.length*C₀^I.card := by
        gcongr  <;> unfold C₀  <;> nlinarith [one_le_pow₀ (show (1:ℝ) ≤ 2 by norm_num) (n:=b)]
      _  ≤  _ := by rw [←pow_add]; exact pow_le_pow_right₀ hC₀ (by omega)
  have hp : p.n=(n:ℝ) := rfl
  dsimp only [m,Q] at h
  rw [hp] at h
  refine h.trans ?_
  have hCP : 0 ≤ coefficientPower ζ n I.card := by unfold coefficientPower; positivity
  have hJprod : 0 ≤ ∏ i ∈ I.image (absoluteInsertReidx q.n),extendedJump Q i :=
    Finset.prod_nonneg fun i _=>extendedJump_nonneg Q i
  calc
    _ = Real.exp (∫ t in 0..prefixTime q.n m w,p.motionRate Q.labels (fun i=>physicalCuts q.n w i.val-t) τ) *
        (coefficientPower ζ n I.card*∏ i ∈ I.image (absoluteInsertReidx q.n),extendedJump Q i) *
        ((2:ℝ)^l.length*(8:ℝ)^I.card*(Real.exp E*((2:ℝ)^(2*r.length*r.length)*B^r.length*(l.length:ℝ)^r.length))) := by dsimp only [m,Q]; ring
    _  ≤  Real.exp (∫ t in 0..prefixTime q.n m w,p.motionRate Q.labels (fun i=>physicalCuts q.n w i.val-t) τ) *
        (coefficientPower ζ n I.card*∏ i ∈ I.image (absoluteInsertReidx q.n),extendedJump Q i) *
        ((2:ℝ)^l.length*(8:ℝ)^I.card*(Real.exp (ε*n)*(2^b)^l.length)) := by gcongr
    _  ≤  _ := by
      calc
        _ = Real.exp (∫ t in 0..prefixTime q.n m w,p.motionRate Q.labels (fun i=>physicalCuts q.n w i.val-t) τ) *
            (coefficientPower ζ n I.card*∏ i ∈ I.image (absoluteInsertReidx q.n),extendedJump Q i) *
            Real.exp (ε*n)*((2:ℝ)^l.length*(8:ℝ)^I.card*(2^b)^l.length) := by ring
        _  ≤  _ := by
          apply (mul_le_mul_of_nonneg_left hBase (by positivity)).trans_eq
          ring

open IntegratedWords ScalarStep

theorem kernelSides_uniformConstant_bound {G : Type*} [Group G] {m c k : ℕ}
    (q : IntegratedWord m) (u : Times m) (g : Fin (m+1)→G)
    (hu : u∈orthant m) (ht : ∀ s,2 ≤ IntegratedWords.sideTime q s u) (hsyntax : SyntaxBound c q.word)
    (hk : k ≤ m+c) (C₀ : ℝ) (hC₀ : 1 ≤ C₀) :
    C₀^((kernelSide q u g hu ht .x).letters.length+(kernelSide q u g hu ht .y).letters.length+k+2) ≤
      (C₀^(7+3*c))^(m+1) := by
  have hx := kernelSide_length_bound q u g hu ht hsyntax .x
  have hy := kernelSide_length_bound q u g hu ht hsyntax .y
  rw [←pow_mul]
  exact pow_le_pow_right₀ hC₀ (by nlinarith)

theorem twoCoefficient_uniform_bound (a b ρ₁ ρ₂ C₀ ζ n ε U₁ U₂ : ℝ)
    (hρ₁ : 0 ≤ ρ₁) (hρ₂ : 0 ≤ ρ₂) (hC₀ : 1 ≤ C₀) (hζ : 0 ≤ ζ) (hn : 0 < n)
    (hU₁ : 0 ≤ U₁) (hU₂ : 0 ≤ U₂) (k₁ k₂ m₁ m₂ : ℕ)
    (ha : |a| ≤ ρ₁*(C₀^(m₁+k₁+1)*Real.exp (ε/2*n)*coefficientPower ζ n k₁*U₁))
    (hb : |b| ≤ ρ₂*(C₀^(m₂+k₂+1)*Real.exp (ε/2*n)*coefficientPower ζ n k₂*U₂)) :
    |a*b| ≤ (ρ₁*ρ₂)*(C₀^(m₁+m₂+(k₁+k₂)+2)*Real.exp (ε*n)*
      coefficientPower ζ n (k₁+k₂)*(U₁*U₂)) := by
  rw [abs_mul]
  refine (mul_le_mul ha hb (abs_nonneg _) (by unfold coefficientPower; positivity)).trans ?_
  have he : C₀^(m₁+k₁+1)*C₀^(m₂+k₂+1)=C₀^(m₁+m₂+(k₁+k₂)+2) := by rw [←pow_add]; congr 1; omega
  have he' : Real.exp (ε/2*n)*Real.exp (ε/2*n)=Real.exp (ε*n) := by rw [←Real.exp_add]; congr 1; ring
  calc
    _ = ((ρ₁*ρ₂)*(C₀^(m₁+k₁+1)*C₀^(m₂+k₂+1))*(Real.exp (ε/2*n)*Real.exp (ε/2*n))*(U₁*U₂))*
      (coefficientPower ζ n k₁*coefficientPower ζ n k₂) := by ring
    _ ≤ ((ρ₁*ρ₂)*C₀^(m₁+m₂+(k₁+k₂)+2)*Real.exp (ε*n)*(U₁*U₂))*
      coefficientPower ζ n (k₁+k₂) := by rw [he,he']; exact mul_le_mul_of_nonneg_left (coefficientPower_mul ζ n hζ hn _ _) (by positivity)
    _ = _ := by ring


theorem scoreConnection_traceDerivativeSharp_limit {G A : Type*}
    [Group G] [Fintype A] [DecidableEq G] [MeasurableSpace G] [MeasurableSingletonClass G]
    (P : Group.Generators G A) (c Tstar : ℝ) (hT : 0 ≤ Tstar) (s : ℕ)
    (hrow : ∀ r : ℝ,1 ≤ r → ∀ (S : Finset G) (j : S),letI := P.normedGroup;
      ∑ i : S,scoreKernel r i j ≤ Real.exp (c*r)) :
    ∃ C₀ : ℝ,1 ≤ C₀ ∧ ∀ η : ℝ, ∀ hη0 : 0 < η, ∀ hη1 : η ≤ 1/1000,
      ∀ ζ ε : ℝ, 0 < ζ → 0 < ε →
      ∀ᶠ L : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
      ∃ hL : (1:ℝ) ≤ L,∃ hn : (0:ℝ) < n,∃ J : ℕ,∃ hJ : dyadicRadius L n J ≤ 1/32,
      0 < J ∧ (1/64:ℝ) < dyadicRadius L n J ∧ 1/32 < dyadicRadius L n (J+1) ∧ letI := P.normedGroup
      let p := CurvatureParameters.ofScore P c L n hL hn η hη0 hη1 J hJ
      ∀ (q : TraceChart G) (l : List (SingleLetter G)) (w : ℤ→ℝ),
      let m := intervalNumber l
      let Q := terminalTrace q l
      absoluteChronological q.n m w → AbsoluteTimeLimit q.n m w Tstar →
      ∀ (τ : Set.Icc (0:ℝ) 1) (r : List ℤ),r.length ≤ s → (∀ i∈r,i∈chartAxes q.n) →
      ∀ (I : Finset ℤ), I⊆chartAxes (q.n+m) →
      |localDerivs r (absoluteTimeForm q.n m (bodyFactors (deferredBodies (compileTrace (p.connection τ) q l))).prod) w I|  ≤ 
        Real.exp (∫ t in 0..prefixTime q.n m w,p.motionRate Q.labels (fun i=>physicalCuts q.n w i.val-t) τ) *
          (C₀^(l.length+I.card+1)*Real.exp (ε*n)*coefficientPower ζ n I.card*
            ∏ i ∈ I.image (absoluteInsertReidx q.n),extendedJump Q i) := by
  obtain ⟨e,he⟩ := scoreConnection_normalizedTag_polynomial P c Tstar hT s
  exact scoreConnection_traceDerivativeSharp_limit_of_polynomial P c Tstar hT s hrow
    (fun d _=>chartAxes d) e (fun η hη0 hη1 L hL=>he η hη0 hη1 L hL (hrow _ (one_le_pow₀ hL)))


theorem scoreConnection_pairTraceDerivativeSharp_limit_of_single {G A : Type*}
    [Group G] [Fintype A] [DecidableEq G] [MeasurableSpace G] [MeasurableSingletonClass G]
    (P : Group.Generators G A) (c Tstar : ℝ) (_hT : 0 ≤ Tstar) (s cSyntax : ℕ)
    (axes : ℕ→ℕ→Finset ℤ)
    (hSingle :
    ∃ C₀ : ℝ,1 ≤ C₀ ∧ ∀ η : ℝ, ∀ hη0 : 0 < η, ∀ hη1 : η ≤ 1/1000,
      ∀ ζ ε : ℝ, 0 < ζ → 0 < ε →
      ∀ᶠ L : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
      ∃ hL : (1:ℝ) ≤ L,∃ hn : (0:ℝ) < n,∃ J : ℕ,∃ hJ : dyadicRadius L n J ≤ 1/32,
      0 < J ∧ (1/64:ℝ) < dyadicRadius L n J ∧ 1/32 < dyadicRadius L n (J+1) ∧ letI := P.normedGroup
      let p := CurvatureParameters.ofScore P c L n hL hn η hη0 hη1 J hJ
      ∀ (q : TraceChart G) (l : List (SingleLetter G)) (w : ℤ→ℝ),
      let m := intervalNumber l
      let Q := terminalTrace q l
      absoluteChronological q.n m w → AbsoluteTimeLimit q.n m w Tstar →
      ∀ (τ : Set.Icc (0:ℝ) 1) (r : List ℤ),r.length ≤ s → (∀ i∈r,i∈axes q.n m) →
      ∀ (I : Finset ℤ), I⊆chartAxes (q.n+m) →
      |localDerivs r (absoluteTimeForm q.n m (bodyFactors (deferredBodies (compileTrace (p.connection τ) q l))).prod) w I|  ≤ 
        Real.exp (∫ t in 0..prefixTime q.n m w,p.motionRate Q.labels (fun i=>physicalCuts q.n w i.val-t) τ) *
          (C₀^(l.length+I.card+1)*Real.exp (ε*n)*coefficientPower ζ n I.card*
            ∏ i ∈ I.image (absoluteInsertReidx q.n),extendedJump Q i)) :
    ∃ C₀ : ℝ,1 ≤ C₀ ∧ ∀ η : ℝ, ∀ hη0 : 0 < η, ∀ hη1 : η ≤ 1/1000,
      ∀ ζ ε : ℝ, 0 < ζ → 0 < ε →
      ∀ᶠ L : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
      ∃ hL : (1:ℝ) ≤ L,∃ hn : (0:ℝ) < n,∃ J : ℕ,∃ hJ : dyadicRadius L n J ≤ 1/32,
      0 < J ∧ (1/64:ℝ) < dyadicRadius L n J ∧ 1/32 < dyadicRadius L n (J+1) ∧ letI := P.normedGroup
      let p := CurvatureParameters.ofScore P c L n hL hn η hη0 hη1 J hJ
      ∀ {m : ℕ} (v : IntegratedWord m) (u : Times m) (g : Fin (m+1)→G)
      (hu : u∈orthant m) (ht : ∀ t,2 ≤ IntegratedWords.sideTime v t u),
      SyntaxBound cSyntax v.word →
      ∀ (q : Side→TraceChart G) (w : Side→ℤ→ℝ),
      let l := fun t=>(kernelSide v u g hu ht t).letters
      let Q := fun t=>terminalTrace (q t) (l t)
      let d := fun t=>intervalNumber (l t)
      (∀ t, absoluteChronological (q t).n (d t) (w t)) →
      (∀ t, AbsoluteTimeLimit (q t).n (d t) (w t) Tstar) →
      ∀ (τ : Set.Icc (0:ℝ) 1) (r : Side→List ℤ),
      (∀ t,(r t).length ≤ s) → (∀ t i,i∈r t → i∈axes (q t).n (d t)) →
      ∀ (I : Side→Finset ℤ), (∀ t,I t⊆chartAxes ((q t).n+d t)) →
      let k := (I .x).card+(I .y).card
      let ρ := fun t=>Real.exp (∫ a in 0..prefixTime (q t).n (d t) (w t),
        p.motionRate (Q t).labels (fun i=>physicalCuts (q t).n (w t) i.val-a) τ)
      let F := fun t=>localDerivs (r t)
        (absoluteTimeForm (q t).n (d t) (bodyFactors (deferredBodies (compileTrace (p.connection τ) (q t) (l t)))).prod)
          (w t) (I t)
      let U := fun t=>∏ i ∈ (I t).image (absoluteInsertReidx (q t).n),extendedJump (Q t) i
      F .x*F .y ≠ 0 → k ≤ m+cSyntax ∧
        |F .x*F .y| ≤ (ρ .x*ρ .y)*(C₀^(m+1)*Real.exp (ε*n)*coefficientPower ζ n k*(U .x*U .y)) := by
  obtain ⟨C,hC,hSharp⟩ := hSingle
  let C₀ := C^(7+3*cSyntax)
  refine ⟨C₀,one_le_pow₀ hC,?_⟩
  intro η hη0 hη1 ζ ε hζ hε
  filter_upwards [hSharp η hη0 hη1 ζ (ε/2) hζ (by positivity)] with L hL
  filter_upwards [hL] with n hn
  obtain ⟨hL',hn',J,hJ,hJpos,hJlo,hJhi,hSharp'⟩ := hn
  refine ⟨hL',hn',J,hJ,hJpos,hJlo,hJhi,?_⟩
  let := P.normedGroup
  let p := CurvatureParameters.ofScore P c L n hL' hn' η hη0 hη1 J hJ
  dsimp only
  intro m v u g hu ht hsyntax q w hw htime τ r hr hra I hI hnonzero
  let l := fun t=>(kernelSide v u g hu ht t).letters
  let Q := fun t=>terminalTrace (q t) (l t)
  let d := fun t=>intervalNumber (l t)
  let k := (I .x).card+(I .y).card
  let ρ := fun t=>Real.exp (∫ a in 0..prefixTime (q t).n (d t) (w t),
        p.motionRate (Q t).labels (fun i=>physicalCuts (q t).n (w t) i.val-a) τ)
  let F := fun t=>localDerivs (r t)
        (absoluteTimeForm (q t).n (d t) (bodyFactors (deferredBodies (compileTrace (p.connection τ) (q t) (l t)))).prod)
          (w t) (I t)
  let U := fun t=>∏ i ∈ (I t).image (absoluteInsertReidx (q t).n),extendedJump (Q t) i
  have hF (t : Side) : |F t| ≤ ρ t*(C^((l t).length+(I t).card+1)*Real.exp (ε/2*n)*
      coefficientPower ζ n (I t).card*U t) :=
    hSharp' (q t) (l t) (w t) (hw t) (htime t) τ (r t) (hr t) (hra t) (I t) (hI t)
  have hk (t : Side) : (I t).card=traceFactorWeight (l t) := by
    by_contra h
    have hz := localDerivs_degree (traceGradedFactors_absolute_degree (p.connection τ) (q t) (l t)) (r t) (w t) (I t)
      (by exact_mod_cast h)
    change F t=0 at hz
    cases t with
    | x => exact hnonzero (by change F .x*F .y=0; rw [hz,zero_mul])
    | y => exact hnonzero (by change F .x*F .y=0; rw [hz,mul_zero])
  have hK : k ≤ m+cSyntax := by
    have hs := expandedWord_syntax v u g hsyntax
    change intervalNumber (l .x)+intervalNumber (l .y)=m ∧
      traceFactorWeight (l .x)+traceFactorWeight (l .y)+(kernelSide v u g hu ht .x).outer+
      (kernelSide v u g hu ht .y).outer ≤ m+cSyntax ∧ _ at hs
    unfold k
    rw [hk .x,hk .y]
    omega
  refine ⟨hK,?_⟩
  have hρ (t : Side) : 0≤ρ t := Real.exp_nonneg _
  have hU (t : Side) : 0≤U t := Finset.prod_nonneg fun i _=>extendedJump_nonneg (Q t) i
  have h := twoCoefficient_uniform_bound (F .x) (F .y) (ρ .x) (ρ .y) C ζ n ε (U .x) (U .y)
    (hρ .x) (hρ .y) hC hζ.le hn' (hU .x) (hU .y) (I .x).card (I .y).card (l .x).length (l .y).length (hF .x) (hF .y)
  refine h.trans ?_
  have hbase := kernelSides_uniformConstant_bound v u g hu ht hsyntax hK C hC
  change (ρ .x*ρ .y)*(C^((l .x).length+(l .y).length+k+2)*Real.exp (ε*n)*
      coefficientPower ζ n k*(U .x*U .y)) ≤ _
  have hCP : 0≤coefficientPower ζ n k := by unfold coefficientPower; positivity
  gcongr
  exact mul_nonneg (hU .x) (hU .y)

theorem scoreConnection_pairTraceDerivativeSharp_limit {G A : Type*}
    [Group G] [Fintype A] [DecidableEq G] [MeasurableSpace G] [MeasurableSingletonClass G]
    (P : Group.Generators G A) (c Tstar : ℝ) (hT : 0 ≤ Tstar) (s cSyntax : ℕ)
    (hrow : ∀ r : ℝ,1 ≤ r → ∀ (S : Finset G) (j : S),letI := P.normedGroup;
      ∑ i : S,scoreKernel r i j ≤ Real.exp (c*r)) :
    ∃ C₀ : ℝ,1 ≤ C₀ ∧ ∀ η : ℝ, ∀ hη0 : 0 < η, ∀ hη1 : η ≤ 1/1000,
      ∀ ζ ε : ℝ, 0 < ζ → 0 < ε →
      ∀ᶠ L : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
      ∃ hL : (1:ℝ) ≤ L,∃ hn : (0:ℝ) < n,∃ J : ℕ,∃ hJ : dyadicRadius L n J ≤ 1/32,
      0 < J ∧ (1/64:ℝ) < dyadicRadius L n J ∧ 1/32 < dyadicRadius L n (J+1) ∧ letI := P.normedGroup
      let p := CurvatureParameters.ofScore P c L n hL hn η hη0 hη1 J hJ
      ∀ {m : ℕ} (v : IntegratedWord m) (u : Times m) (g : Fin (m+1)→G)
      (hu : u∈orthant m) (ht : ∀ t,2 ≤ IntegratedWords.sideTime v t u),
      SyntaxBound cSyntax v.word →
      ∀ (q : Side→TraceChart G) (w : Side→ℤ→ℝ),
      let l := fun t=>(kernelSide v u g hu ht t).letters
      let Q := fun t=>terminalTrace (q t) (l t)
      let d := fun t=>intervalNumber (l t)
      (∀ t, absoluteChronological (q t).n (d t) (w t)) →
      (∀ t, AbsoluteTimeLimit (q t).n (d t) (w t) Tstar) →
      ∀ (τ : Set.Icc (0:ℝ) 1) (r : Side→List ℤ),
      (∀ t,(r t).length ≤ s) → (∀ t i,i∈r t → i∈chartAxes (q t).n) →
      ∀ (I : Side→Finset ℤ), (∀ t,I t⊆chartAxes ((q t).n+d t)) →
      let k := (I .x).card+(I .y).card
      let ρ := fun t=>Real.exp (∫ a in 0..prefixTime (q t).n (d t) (w t),
        p.motionRate (Q t).labels (fun i=>physicalCuts (q t).n (w t) i.val-a) τ)
      let F := fun t=>localDerivs (r t)
        (absoluteTimeForm (q t).n (d t) (bodyFactors (deferredBodies (compileTrace (p.connection τ) (q t) (l t)))).prod)
          (w t) (I t)
      let U := fun t=>∏ i ∈ (I t).image (absoluteInsertReidx (q t).n),extendedJump (Q t) i
      F .x*F .y ≠ 0 → k ≤ m+cSyntax ∧
        |F .x*F .y| ≤ (ρ .x*ρ .y)*(C₀^(m+1)*Real.exp (ε*n)*coefficientPower ζ n k*(U .x*U .y)) := by
  exact scoreConnection_pairTraceDerivativeSharp_limit_of_single P c Tstar hT s cSyntax
    (fun d _=>chartAxes d) (scoreConnection_traceDerivativeSharp_limit P c Tstar hT s hrow)


theorem scoreConnection_connectionAtMost_polynomial_global {G A : Type*}
    [Group G] [Fintype A] [DecidableEq G] [MeasurableSpace G] [MeasurableSingletonClass G]
    (P : Group.Generators G A) (c : ℝ) (s : ℕ) :
    ∃ e : ℕ, ∀ η : ℝ, ∀ hη0 : 0 < η, ∀ hη1 : η ≤ 1/1000, ∀ L : ℝ, ∀ hL : 1 ≤ L,
    (letI := P.normedGroup; ∀ (S : Finset G) (j : S),∑ i : S,scoreKernel (L^2) i j ≤ Real.exp (c*(L^2))) →
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℝ, ∀ hn : 1 ≤ n, ∀ J : ℕ, ∀ hJ : dyadicRadius L n J ≤ 1/32,
      letI := P.normedGroup
      let p := CurvatureParameters.ofScore P c L n hL (zero_lt_one.trans_le hn) η hη0 hη1 J hJ
      ∀ k ≤ s,p.connectionDerivativeBound k (C*n^e) ∧ p.connectionMotionDerivativeBound k (C*n^e) := by
  obtain ⟨e,he⟩ := scoreConnection_directionalPairJetAtMost_global P c s
  refine ⟨e,?_⟩
  intro η hη0 hη1 L hL hrow
  obtain ⟨D,hD,h⟩ := he η hη0 hη1 L hL hrow
  refine ⟨2*D,by linarith,?_⟩
  intro n hn J hJ
  let := P.normedGroup
  let p := CurvatureParameters.ofScore P c L n hL (zero_lt_one.trans_le hn) η hη0 hη1 J hJ
  change ∀ k ≤ s,p.connectionDerivativeBound k ((2*D)*n^e) ∧ p.connectionMotionDerivativeBound k ((2*D)*n^e)
  intro k hk
  have hD' : 0 ≤ D*n^e := by positivity
  rw [mul_assoc]
  exact ⟨p.connectionDerivativeBound_ofPair k _ hD' (h n hn J hJ k hk),
    p.connectionMotionDerivativeBound_ofPair k _ hD' (h n hn J hJ k hk)⟩


theorem scoreConnection_pairTraceDerivativeSharp_exists {G A : Type*}
    [Group G] [Fintype A] [DecidableEq G] [MeasurableSpace G] [MeasurableSingletonClass G]
    (P : Group.Generators G A) (Tstar : ℝ) (hT : 0 ≤ Tstar) (s cSyntax : ℕ) :
    ∃ c : ℝ, 0 < c ∧
    ∃ C₀ : ℝ,1 ≤ C₀ ∧ ∀ η : ℝ, ∀ hη0 : 0 < η, ∀ hη1 : η ≤ 1/1000,
      ∀ ζ ε : ℝ, 0 < ζ → 0 < ε →
      ∀ᶠ L : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
      ∃ hL : (1:ℝ) ≤ L,∃ hn : (0:ℝ) < n,∃ J : ℕ,∃ hJ : dyadicRadius L n J ≤ 1/32,
      0 < J ∧ (1/64:ℝ) < dyadicRadius L n J ∧ 1/32 < dyadicRadius L n (J+1) ∧ letI := P.normedGroup
      let p := CurvatureParameters.ofScore P c L n hL hn η hη0 hη1 J hJ
      ∀ {m : ℕ} (v : IntegratedWord m) (u : Times m) (g : Fin (m+1)→G)
      (hu : u∈orthant m) (ht : ∀ t,2 ≤ IntegratedWords.sideTime v t u),
      SyntaxBound cSyntax v.word →
      ∀ (q : Side→TraceChart G) (w : Side→ℤ→ℝ),
      let l := fun t=>(kernelSide v u g hu ht t).letters
      let Q := fun t=>terminalTrace (q t) (l t)
      let d := fun t=>intervalNumber (l t)
      (∀ t, absoluteChronological (q t).n (d t) (w t)) →
      (∀ t, AbsoluteTimeLimit (q t).n (d t) (w t) Tstar) →
      ∀ (τ : Set.Icc (0:ℝ) 1) (r : Side→List ℤ),
      (∀ t,(r t).length ≤ s) → (∀ t i,i∈r t → i∈chartAxes (q t).n) →
      ∀ (I : Side→Finset ℤ), (∀ t,I t⊆chartAxes ((q t).n+d t)) →
      let k := (I .x).card+(I .y).card
      let ρ := fun t=>Real.exp (∫ a in 0..prefixTime (q t).n (d t) (w t),
        p.motionRate (Q t).labels (fun i=>physicalCuts (q t).n (w t) i.val-a) τ)
      let F := fun t=>localDerivs (r t)
        (absoluteTimeForm (q t).n (d t) (bodyFactors (deferredBodies (compileTrace (p.connection τ) (q t) (l t)))).prod)
          (w t) (I t)
      let U := fun t=>∏ i ∈ (I t).image (absoluteInsertReidx (q t).n),extendedJump (Q t) i
      F .x*F .y ≠ 0 → k ≤ m+cSyntax ∧
        |F .x*F .y| ≤ (ρ .x*ρ .y)*(C₀^(m+1)*Real.exp (ε*n)*coefficientPower ζ n k*(U .x*U .y)) := by
  obtain ⟨c,hc,hrow⟩ := scoreWordMetric_row_bound P
  exact ⟨c,hc,scoreConnection_pairTraceDerivativeSharp_limit P c Tstar hT s cSyntax hrow⟩


theorem scoreConnection_augmentedTraceDerivativeSharp_limit {G A : Type*}
    [Group G] [Fintype A] [DecidableEq G] [MeasurableSpace G] [MeasurableSingletonClass G]
    (P : Group.Generators G A) (c Tstar : ℝ) (hT : 0 ≤ Tstar) (s : ℕ)
    (hrow : ∀ r : ℝ,1 ≤ r → ∀ (S : Finset G) (j : S),letI := P.normedGroup;
      ∑ i : S,scoreKernel r i j ≤ Real.exp (c*r)) :
    ∃ C₀ : ℝ,1 ≤ C₀ ∧ ∀ η : ℝ, ∀ hη0 : 0 < η, ∀ hη1 : η ≤ 1/1000,
      ∀ ζ ε : ℝ, 0 < ζ → 0 < ε →
      ∀ᶠ L : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
      ∃ hL : (1:ℝ) ≤ L,∃ hn : (0:ℝ) < n,∃ J : ℕ,∃ hJ : dyadicRadius L n J ≤ 1/32,
      0 < J ∧ (1/64:ℝ) < dyadicRadius L n J ∧ 1/32 < dyadicRadius L n (J+1) ∧ letI := P.normedGroup
      let p := CurvatureParameters.ofScore P c L n hL hn η hη0 hη1 J hJ
      ∀ (q : TraceChart G) (l : List (SingleLetter G)) (w : ℤ→ℝ),
      let m := intervalNumber l
      let Q := terminalTrace q l
      absoluteChronological q.n m w → AbsoluteTimeLimit q.n m w Tstar →
      ∀ (τ : Set.Icc (0:ℝ) 1) (r : List ℤ),r.length ≤ s → (∀ i∈r,i∈chartAxes (q.n+m)) →
      ∀ (I : Finset ℤ), I⊆chartAxes (q.n+m) →
      |localDerivs r (absoluteTimeForm q.n m (bodyFactors (deferredBodies (compileTrace (p.connection τ) q l))).prod) w I|  ≤ 
        Real.exp (∫ t in 0..prefixTime q.n m w,p.motionRate Q.labels (fun i=>physicalCuts q.n w i.val-t) τ) *
          (C₀^(l.length+I.card+1)*Real.exp (ε*n)*coefficientPower ζ n I.card*
            ∏ i ∈ I.image (absoluteInsertReidx q.n),extendedJump Q i) := by
  obtain ⟨e,he⟩ := scoreConnection_normalizedTag_augmented_polynomial P c Tstar hT s
  exact scoreConnection_traceDerivativeSharp_limit_of_polynomial P c Tstar hT s hrow
    (fun d m=>chartAxes (d+m)) e (by
      intro η hη0 hη1 L hL
      obtain ⟨C,hC,h⟩ := he η hη0 hη1 L hL (hrow _ (one_le_pow₀ hL))
      refine ⟨C,hC,?_⟩
      intro n hn J hJ
      dsimp only
      intro τ Q d m hQ a ha w hw ht u hu _ I
      exact h n hn J hJ τ Q d m hQ a ha w hw ht u hu I)


theorem scoreConnection_pairAugmentedTraceDerivativeSharp_limit {G A : Type*}
    [Group G] [Fintype A] [DecidableEq G] [MeasurableSpace G] [MeasurableSingletonClass G]
    (P : Group.Generators G A) (c Tstar : ℝ) (hT : 0 ≤ Tstar) (s cSyntax : ℕ)
    (hrow : ∀ r : ℝ,1 ≤ r → ∀ (S : Finset G) (j : S),letI := P.normedGroup;
      ∑ i : S,scoreKernel r i j ≤ Real.exp (c*r)) :
    ∃ C₀ : ℝ,1 ≤ C₀ ∧ ∀ η : ℝ, ∀ hη0 : 0 < η, ∀ hη1 : η ≤ 1/1000,
      ∀ ζ ε : ℝ, 0 < ζ → 0 < ε →
      ∀ᶠ L : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
      ∃ hL : (1:ℝ) ≤ L,∃ hn : (0:ℝ) < n,∃ J : ℕ,∃ hJ : dyadicRadius L n J ≤ 1/32,
      0 < J ∧ (1/64:ℝ) < dyadicRadius L n J ∧ 1/32 < dyadicRadius L n (J+1) ∧ letI := P.normedGroup
      let p := CurvatureParameters.ofScore P c L n hL hn η hη0 hη1 J hJ
      ∀ {m : ℕ} (v : IntegratedWord m) (u : Times m) (g : Fin (m+1)→G)
      (hu : u∈orthant m) (ht : ∀ t,2 ≤ IntegratedWords.sideTime v t u),
      SyntaxBound cSyntax v.word →
      ∀ (q : Side→TraceChart G) (w : Side→ℤ→ℝ),
      let l := fun t=>(kernelSide v u g hu ht t).letters
      let Q := fun t=>terminalTrace (q t) (l t)
      let d := fun t=>intervalNumber (l t)
      (∀ t, absoluteChronological (q t).n (d t) (w t)) →
      (∀ t, AbsoluteTimeLimit (q t).n (d t) (w t) Tstar) →
      ∀ (τ : Set.Icc (0:ℝ) 1) (r : Side→List ℤ),
      (∀ t,(r t).length ≤ s) → (∀ t i,i∈r t → i∈chartAxes ((q t).n+d t)) →
      ∀ (I : Side→Finset ℤ), (∀ t,I t⊆chartAxes ((q t).n+d t)) →
      let k := (I .x).card+(I .y).card
      let ρ := fun t=>Real.exp (∫ a in 0..prefixTime (q t).n (d t) (w t),
        p.motionRate (Q t).labels (fun i=>physicalCuts (q t).n (w t) i.val-a) τ)
      let F := fun t=>localDerivs (r t)
        (absoluteTimeForm (q t).n (d t) (bodyFactors (deferredBodies (compileTrace (p.connection τ) (q t) (l t)))).prod)
          (w t) (I t)
      let U := fun t=>∏ i ∈ (I t).image (absoluteInsertReidx (q t).n),extendedJump (Q t) i
      F .x*F .y ≠ 0 → k ≤ m+cSyntax ∧
        |F .x*F .y| ≤ (ρ .x*ρ .y)*(C₀^(m+1)*Real.exp (ε*n)*coefficientPower ζ n k*(U .x*U .y)) := by
  exact scoreConnection_pairTraceDerivativeSharp_limit_of_single P c Tstar hT s cSyntax
    (fun d m=>chartAxes (d+m)) (scoreConnection_augmentedTraceDerivativeSharp_limit P c Tstar hT s hrow)


end Novikov
end
