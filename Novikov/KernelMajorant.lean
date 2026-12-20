module

public import NovikovDefinitions.KernelControl
public import Novikov.KernelProduct

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open Bost Cut IntegratedWords MeasureTheory Set Filter
open scoped ENNReal Topology Classical Matrix.Norms.Operator

variable {G : Type*} [SeminormedGroup G]
    {A : Type*} [NonUnitalCStarAlgebra A] {α : IsometricAction ℂ G A}
    {d : Type} [Fintype d] [DecidableEq d] (p : Matrix d d (CutAlgebra α))
    {a K T ζ t D M γ loss : ℝ} {l : RawSeries} {m n : ℕ}

theorem wordMajorant_nonneg (hK : 0 ≤ K) (hζ : 0 ≤ ζ) (x : WordPoint G l) :
    0 ≤ wordMajorant p a K T ζ n t x := by
  have h := lengthFactor_nonneg hζ (Nat.cast_nonneg (α:=ℝ) n) x.1.1
  have hw := weightedBlock_nonneg p a x.1.2.2
  unfold wordMajorant
  split <;> positivity

theorem wordMajorant_measurable [Countable G] :
    AEStronglyMeasurable (wordMajorant (l:=l) p a K T ζ n t) (wordMeasure G l) := by
  rw [aestronglyMeasurable_wordMeasure_iff]
  intro i
  apply Measurable.aestronglyMeasurable
  change Measurable fun u : Times i.1 => if u ∈ timeSimplex i.1 T then
    K^(i.1+1) * Real.exp t * lengthFactor ζ n i.1 * weightedBlock p a i.2.2 else 0
  exact Measurable.ite (measurableSet_timeSimplex i.1 T) measurable_const measurable_const

theorem wordMajorant_moment (hK : 0 ≤ K) (hT : 0 ≤ T)
    (hζ : 0 ≤ ζ) (hD : 0 ≤ D) (hM₀ : 0 ≤ M)
    (hM : (∑' g : Fin (m+1) → G, ENNReal.ofReal (weightedBlock p (2*a) g)) ≤
        ENNReal.ofReal (M^(m+1)))
    (hl : ((l m).length : ℝ) ≤ D^(m+1)) (he : D*K*M ≤ Real.exp (γ/4*n)) :
    massAtLength l (wordMoment a fun x => ENNReal.ofReal
      (wordMajorant p a K T ζ n (γ/4*n-loss) x)) m ≤
      lengthBound (D*K*M*T) ζ n (γ/2*n-loss) m := by
  refine (massAtLength_exponential p hT (Real.exp_pos (γ/4*n-loss)).le
    (Nat.cast_nonneg n) hζ hK hM hM₀ hl ?_).trans ?_
  case refine_2 =>
    unfold lengthBound
    apply ENNReal.ofReal_le_ofReal
    refine mul_le_mul_of_nonneg_right ?_ (kernelLengthTerm_nonneg (by positivity) hζ n m)
    refine (mul_le_mul_of_nonneg_right he (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add]
    congr 1
    ring
  intro j g u _ hu
  simp only [wordMoment,wordMajorant] at hu ⊢
  by_cases ht : u ∈ timeSimplex m T
  · refine ⟨ht.2,?_⟩
    rw [ite_eq_left ht,← ENNReal.ofReal_mul (Real.exp_pos _).le]
    apply le_of_eq
    congr 1
    unfold weightedBlock
    rw [show 2*a*totalLength g = a*totalLength g+a*totalLength g by ring,Real.exp_add]
    ring
  simp [ht] at hu

theorem wordMajorant_integrable [Countable G] (ha : 0 ≤ a) (hK : 0 ≤ K) (hζ : 0 ≤ ζ)
    {B : ℕ → ℝ≥0∞} (hB : ∑' m, B m ≠ ∞)
    (h : ∀ m, massAtLength l (wordMoment a fun x => ENNReal.ofReal
      (wordMajorant p a K T ζ n t x)) m ≤ B m) :
    Integrable (wordMajorant p a K T ζ n t) (wordMeasure G l) := by
  refine ⟨wordMajorant_measurable p,?_⟩
  rw [hasFiniteIntegral_iff_norm]
  simp only [Real.norm_eq_abs, abs_of_nonneg (wordMajorant_nonneg p hK hζ _)]
  exact lt_of_le_of_lt (mass_total_le ha h) (lt_top_iff_ne_top.mpr hB)

variable {c : ℕ}

theorem KernelSyntax.mono (h : KernelSyntax D T c l) {D' T' : ℝ} {c' : ℕ}
    (hD : 0 ≤ D) (hd : D ≤ D') (ht : T ≤ T') (hc : c ≤ c') :
    KernelSyntax D' T' c' l where
  count m := (h.count m).trans (pow_le_pow_left₀ hD hd _)
  words m q hq := by
    obtain ⟨he,hw⟩ := h.words m q hq
    exact ⟨he.trans hc,hw.trans (Nat.add_le_add_left hc _)⟩
  support m q hq u hu hu' := h.support m q hq u hu (lt_of_le_of_lt ht hu')
  size m q hq u hu := (h.size m q hq u hu).trans (pow_le_pow_left₀ hD hd _)

theorem kernelSyntax_of_family {B : Type*} [TopologicalSpace B] {S : RawFamily B}
    (h : IsAdmissibleFamily S) :
    ∃ D T c, 1 ≤ D ∧ 1 ≤ T ∧ ∀ b : B, KernelSyntax D T c (familyAt S b) := by
  obtain ⟨T,c,C,_,hC,hcount,hs⟩ := h
  refine ⟨max (C 0) 1,max T 1,c,le_max_right _ _,le_max_right _ _,fun b =>
    KernelSyntax.mono (D:=C 0) (T:=T) ?_ (hC 0) (le_max_left _ _) (le_max_left _ _) le_rfl⟩
  constructor
  · intro m
    simpa only [familyAt,List.length_map] using hcount m 0
  · intro m q hq
    obtain ⟨q,hmem,rfl⟩ := List.mem_map.mp hq
    exact (hs m q hmem).1
  · intro m q hq
    obtain ⟨q,hmem,rfl⟩ := List.mem_map.mp hq
    exact (hs m q hmem).2.2.1 b
  · intro m q hq
    obtain ⟨q,hmem,rfl⟩ := List.mem_map.mp hq
    exact (hs m q hmem).2.2.2.1 b []

theorem kernelSyntax_finite {ι : Type*} [Finite ι] {B : ι → Type*}
    [∀ i, TopologicalSpace (B i)] (S : ∀ i, RawFamily (B i))
    (h : ∀ i, IsAdmissibleFamily (S i)) :
    ∃ D T c, 1 ≤ D ∧ 1 ≤ T ∧ ∀ i (b : B i), KernelSyntax D T c (familyAt (S i) b) := by
  choose D T c hD hT hf using fun i => kernelSyntax_of_family (h i)
  obtain ⟨d₀,hd⟩ := (Set.finite_range D).bddAbove
  obtain ⟨t₀,ht⟩ := (Set.finite_range T).bddAbove
  obtain ⟨c₀,hc⟩ := (Set.finite_range c).bddAbove
  refine ⟨max d₀ 1,max t₀ 1,c₀,le_max_right _ _,le_max_right _ _,fun i b => ?_⟩
  exact (hf i b).mono (zero_le_one.trans (hD i))
    ((hd (mem_range_self i)).trans (le_max_left _ _))
    ((ht (mem_range_self i)).trans (le_max_left _ _)) (hc (mem_range_self i))

variable [Countable G] {N : ℕ} (C : ChartConnection G) (weight : RowIndex G → ℝ)
    (s : PositionField G N) (r : ℝ) (b : Option Side) {H : ℝ}

theorem absoluteTerm_le_majorant (hD : 0 ≤ D) (hH : 0 ≤ H) (hζ : 0 ≤ ζ)
    (hl : KernelSyntax D T c l) (x : WordPoint G l)
    (h : x.2 ∈ timeSimplex x.1.1 T →
      PairEntryBound C weight s r b x (pairMajorant a H ζ n t x)) :
    absoluteTerm x C weight p s r b ≤
      ENNReal.ofReal (wordMajorant p a (4*D*H) T ζ n t x) := by
  by_cases ht : x.2 ∈ timeSimplex x.1.1 T
  · have hf := lengthFactor_nonneg hζ (Nat.cast_nonneg (α:=ℝ) n) x.1.1
    have hp : 0 ≤ pairMajorant a H ζ n t x := by unfold pairMajorant; positivity
    refine (absoluteTerm_le_product C weight s r b x p hp (h ht)).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [wordMajorant,ite_eq_left ht]
    have hn := blockNorm_nonneg (wordBlock p x.increments)
    have h₁ := hl.size _ _ x.1.term_mem x.2 ht.1
    have h₂ : (4:ℝ)^x.1.1 ≤ 4^(x.1.1+1) := pow_le_pow_right₀ (by norm_num) (by omega)
    refine le_trans (b := D^(x.1.1+1) * (4^(x.1.1+1) * pairMajorant a H ζ n t x) *
        blockNorm (wordBlock p x.increments)) ?_ ?_
    · gcongr
    · unfold pairMajorant weightedBlock WordPoint.increments
      simp only [mul_pow]
      exact le_of_eq (by ring)
  by_cases hx : x.active
  · have hm := hl.support _ _ x.1.term_mem x.2 hx.1
      (lt_of_not_ge fun hu => ht ⟨hx.1,hu⟩)
    simp [absoluteTerm,hx,rowProduct,hm]
  simp [absoluteTerm,hx]

end Novikov.PathCalculus
