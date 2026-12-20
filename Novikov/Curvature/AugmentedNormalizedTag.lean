module

public import Novikov.Curvature.AugmentedDerivativeFactors
public import Novikov.Curvature.AugmentedScalarDerivatives

@[expose] public section

open MeasureTheory Set Filter Finset Novikov.PathCalculus
open scoped BigOperators ContDiff

namespace Novikov

noncomputable section

namespace CurvatureParameters

variable {G : Type*} [Group G] [PseudoMetricSpace G] [DecidableEq G]

theorem rawPrefix_augmented_derivs_bound (s : ℕ) :
    ∃ K : ℝ,1 ≤ K ∧ ∀ (p : CurvatureParameters G) (R : RegularPathConnection G)
    (_hR : R.connection=p.connection) (_hdist : ∀ g x y : G,dist (g*x) (g*y)=dist x y)
    (τ : Set.Icc (0:ℝ) 1) (q : TraceChart G) (n m : ℕ) (_hq : q.n=n+m)
    (a : PrefixFactor) (_ha : a.futureOrigin (p.connection τ) n m q) (w : ℤ→ℝ)
    (_hw : absoluteChronological n m w) (T M : ℝ) (_hT : 0 ≤ T) (_hM : 1 ≤ M)
    (_ht : AbsoluteTimeLimit n m w T) (_hjet : p.AugmentedJetBound τ q s M),
    ∀ l : List ℤ,l.length ≤ s → ∀ I : Finset ℤ,
      |localDerivs l (absoluteTimeForm n m (a.pullback n).2) w I| ≤ 
        p.prefixScalar q n w τ a*K*(M*max 1 T)^(s+1) := by
  obtain ⟨K,hK,hScalar⟩ := prefixScalar_augmented_derivs_bound (G:=G) s
  let K' := (2:ℝ)^(2*s+1)*K
  have hK' : 1 ≤ K' := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hK
  refine ⟨K',hK',?_⟩
  intro p R hR hdist τ q n m hq a ha w hw T M hT hM ht hjet l hl I
  let f (z : ℤ→ℝ) := absoluteTimeForm n m (a.pullback n).2 z I
  let ρ (z : ℤ→ℝ) := p.prefixScalar q n z τ a
  let g (z : ℤ→ℝ) := p.normalizedPosition q n z τ (a.motions,a.degree) (I.image (absoluteInsertReidx n))
  have hr2 : a.degree≠2→a.motions < m := by
    intro hd
    rcases ha.2 with ⟨labels,hcase⟩
    rcases hcase with ⟨hd2,_,_⟩|⟨hr',_,_⟩
    · contradiction
    · exact hr'
  have hr1 : a.degree=1→a.motions < m := fun hd=>hr2 (by omega)
  have hOrigin : a.origin (R.connection τ) n m := by
    rw [hR]
    obtain ⟨hr,labels,hcase⟩ := ha
    refine ⟨hr,labels,?_⟩
    rcases hcase with ⟨hd,hs,suffix,hq'⟩|⟨hr',k,hd,hs,suffix,hq'⟩
    · exact Or.inl hs
    · exact Or.inr ⟨hr',k,hs⟩
  have hf : Gr.CD ∞ f := regular_prefixFactor_absolute_smooth R τ n m a hOrigin I
  have hρ := hScalar p τ q n m hq a hr2 w hw T M hT hM ht hjet
  have hρcd : Gr.CD ∞ ρ := hρ.1
  have hg : Gr.CD ∞ g :=
    (p.augmentedNormalizedPosition_derivs τ q n m hq a.motions a.degree ha.1 hr1 w hw T M hT hM ht s hjet l hl _).1
  have hsign : ∃ ε : ℝ, |ε|=1 ∧ ∀ z,absoluteTimeChronological n m z→f z=ε*(ρ z*g z) := by
    have he := p.prefixFactor_normalized_fixedSign hdist n m q hq a τ ha
    rcases he with hp|hn
    · refine ⟨1,abs_one,?_⟩
      intro z hz
      have hx := congrArg (fun F : Gr ℝ=>F (I.image (absoluteInsertReidx n))) (hp z hz)
      rw [push_absoluteInsert_image,Gr.scalar_mul_apply] at hx
      simpa [f,ρ,g,normalizedPrefix,normalizedPosition] using hx
    · refine ⟨-1,by norm_num,?_⟩
      intro z hz
      have hx := congrArg (fun F : Gr ℝ=>F (I.image (absoluteInsertReidx n))) (hn z hz)
      rw [push_absoluteInsert_image,Gr.neg_apply,Gr.scalar_mul_apply] at hx
      simpa [f,ρ,g,normalizedPrefix,normalizedPosition] using hx
  obtain ⟨ε,hε,he⟩ := hsign
  have hder := timeChronological_derivs_congr n m f (fun z=>ε*(ρ z*g z)) hf
    ((Gr.CD.const ε).mul (hρcd.mul hg)) he l w hw.2.2
  let A := ρ w*K*(M*max 1 T)^s
  let B := (2:ℝ)^(s+1)*(M*max 1 T)
  have hA0 : 0 ≤ A := by unfold A; have hpos := p.prefixScalar_pos q n w τ a; change 0 ≤ p.prefixScalar q n w τ a*K*_ ; positivity
  have hB0 : 0 ≤ B := by unfold B; positivity
  have hbound (r : List ℤ) (hr : r.length ≤ l.length) :
      |formCoordinateDerivs r ρ w| ≤ A ∧ |formCoordinateDerivs r g w| ≤ B := by
    refine ⟨hρ.2 r (hr.trans hl),?_⟩
    have hb := (p.augmentedNormalizedPosition_derivs τ q n m hq a.motions a.degree ha.1 hr1 w hw T M hT hM ht s hjet r (hr.trans hl) (I.image (absoluteInsertReidx n))).2
    apply hb.trans
    unfold B
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by omega)) (by positivity)
  have hb := coordinateDerivatives_product_bound l ρ g hρcd hg w A B hA0 hB0 hbound
  rw [localDerivs_coeff]
  change |formCoordinateDerivs l f w| ≤ _
  rw [hder,coordinateDerivatives_const_mul,abs_mul,hε,one_mul]
  refine hb.trans ?_
  calc
    (2:ℝ)^l.length*A*B ≤ (2:ℝ)^s*A*B := by gcongr; norm_num
    _ = p.prefixScalar q n w τ a*K'*(M*max 1 T)^(s+1) := by
      unfold A B K' ρ
      rw [show 2*s+1=s+(s+1) by omega,pow_add,pow_succ (M*max 1 T)]
      ring

end CurvatureParameters

variable {G A : Type*} [Group G] [Fintype A] [DecidableEq G] [MeasurableSpace G] [MeasurableSingletonClass G]

theorem scoreConnection_normalizedTag_augmented_polynomial (P : Group.Generators G A) (c Tstar : ℝ) (hT : 0 ≤ Tstar) (s : ℕ) :
    ∃ e : ℕ, ∀ η : ℝ, ∀ hη0 : 0 < η, ∀ hη1 : η ≤ 1/1000, ∀ L : ℝ, ∀ hL : 1 ≤ L,
    (letI := P.normedGroup; ∀ (S : Finset G) (j : S),∑ i : S,scoreKernel (L^2) i j ≤ Real.exp (c*(L^2))) →
    ∃ C : ℝ,1 ≤ C ∧ ∀ n : ℝ, ∀ hn : 1 ≤ n, ∀ J : ℕ, ∀ hJ : dyadicRadius L n J ≤ 1/32,
    letI := P.normedGroup
    let p := CurvatureParameters.ofScore P c L n hL (zero_lt_one.trans_le hn) η hη0 hη1 J hJ
    ∀ τ Q d m, Q.n=d+m → ∀ a : PrefixFactor, a.futureOrigin (p.connection τ) d m Q →
      ∀ w,absoluteChronological d m w → AbsoluteTimeLimit d m w Tstar →
      ∀ u : List ℤ,u.length ≤ s → ∀ I,
        |p.normalizedTag Q d m w τ (u,a) I| ≤ C*n^e := by
  obtain ⟨e,h⟩ := scoreConnection_directionalPairJetAtMost_global P c s
  let := P.normedGroup
  obtain ⟨K,hK,hraw⟩ := CurvatureParameters.rawPrefix_augmented_derivs_bound (G:=G) s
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
  obtain ⟨R,hR⟩ := scoreConnection_regular_fixed P c L n hL (zero_lt_one.trans_le hn) η hη0 hη1 J hJ hrow
  change ∀ τ Q d m, Q.n=d+m → ∀ a : PrefixFactor, a.futureOrigin (p.connection τ) d m Q →
      ∀ w,absoluteChronological d m w → AbsoluteTimeLimit d m w Tstar →
      ∀ u : List ℤ,u.length ≤ s → ∀ I,
        |p.normalizedTag Q d m w τ (u,a) I| ≤ C*n^(e*(s+1))
  intro τ Q d m hQ a ha w hw ht u hu I
  have hjet : p.AugmentedJetBound τ Q s M := by
    intro v hv l hl hd I
    have hpair := hb l.length hl Q.labels v hv τ l rfl hd
    exact ⟨p.directionalPair_curvatureJet_bound _ hbase Q.labels v τ l hpair I,
      p.directionalPair_motionCurvatureJet_bound _ hbase Q.labels v τ l hpair I,
      p.directionalPair_motionThetaJet_bound _ hbase Q.labels v τ l hpair I⟩
  have hbound := hraw p R hR (fun g x y=>dist_mul_left g x y) τ Q d m hQ a ha w hw Tstar M hT hM ht hjet u hu I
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
