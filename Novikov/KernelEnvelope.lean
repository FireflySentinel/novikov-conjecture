module

public import NovikovDefinitions.KernelControl
public import NovikovDefinitions.KernelEstimates

public import Novikov.KernelMajorant

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open Bost Cut IntegratedWords MeasureTheory Set Filter
open scoped ENNReal Topology Classical Matrix.Norms.Operator

variable {G : Type*} [SeminormedGroup G]
    {A : Type*} [NonUnitalCStarAlgebra A] {α : IsometricAction ℂ G A}
    {d : Type} [Fintype d] [DecidableEq d] (p : Matrix d d (CutAlgebra α))
    {a H T ζ D γ c₀ c : ℝ} {l : RawSeries} {n N k : ℕ}

theorem envelope_eventually (ha : 0 < a)
    (hp : Summable fun g => Real.exp (2*a*‖g‖) * pointWeight p g)
    (hD : 1 ≤ D) (hH : 1 ≤ H) (hT : 1 ≤ T) (hγ : 0 < γ) (hc₀ : 101*γ ≤ c₀) :
    ∃ ζ₀ c : ℝ, 0 < ζ₀ ∧ 0 < c ∧ ∀ ζ, 0 < ζ → ζ ≤ ζ₀ →
      ∀ᶠ n : ℕ in atTop, EnvelopeAt p a D H T ζ γ c₀ c n := by
  obtain ⟨M,hM,hs⟩ := weightedBlock_sum p hp
  let K := 4*D*H
  have hK : 1 ≤ K := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num) hD) hH
  have hx := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hD hK) hM) hT
  obtain ⟨ζ₀,c,hζ₀,hc,he⟩ := lengthEstimates_eventually ha hx hγ hc₀
  refine ⟨ζ₀,c,hζ₀,hc,fun ζ hζ hζ' => ?_⟩
  filter_upwards [he ζ hζ hζ',exp_eventually_ge (show 0 < γ/4 by positivity) (D*K*M)]
    with n hn hbound
  exact ⟨D*K*M*T,hn,fun l hl loss m => wordMajorant_moment p
    (zero_le_one.trans hK) (zero_le_one.trans hT) hζ.le (zero_le_one.trans hD)
    (zero_le_one.trans hM) (hs m) (hl m) hbound⟩

variable [Countable G] {C : ChartConnection G} {weight : RowIndex G → ℝ}
    {s : PositionField G N} {r : ℝ} {b : Option Side} {t : ℝ}

theorem absoluteTerm_moment_le (hD : 0 ≤ D) (hH : 0 ≤ H) (hζ : 0 ≤ ζ)
    (hl : KernelSyntax D T k l)
    (h : PairEntryEstimate C weight s r b a H T ζ n t l) (m : ℕ) :
    massAtLength l (wordMoment a fun x => absoluteTerm x C weight p s r b) m ≤
      massAtLength l (wordMoment a fun x => ENNReal.ofReal
        (wordMajorant p a (4*D*H) T ζ n t x)) m := by
  refine Finset.sum_le_sum fun j _ => ENNReal.tsum_le_tsum fun g => lintegral_mono_ae ?_
  filter_upwards [regularTimes_ae m] with u hu
  let x : WordPoint G l := ⟨⟨m,j,g⟩,u⟩
  exact mul_le_mul_right (absoluteTerm_le_majorant p C weight s r b hD hH hζ hl x (h x hu)) _

theorem envelope_integrable (ha : 0 ≤ a) (hD : 0 ≤ D) (hH : 0 ≤ H)
    (hζ : 0 ≤ ζ) (hl : KernelSyntax D T k l)
    (he : EnvelopeAt p a D H T ζ γ c₀ c n) :
    Integrable (wordMajorant p a (4*D*H) T ζ n (γ/4*n)) (wordMeasure G l) := by
  obtain ⟨K,hK,hm⟩ := he
  have h := hm l hl.count 0
  simp only [sub_zero] at h
  exact wordMajorant_integrable p ha (by positivity) hζ
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hK.1) h



theorem envelope_absolute (ha : 0 ≤ a) (hD : 0 ≤ D) (hH : 0 ≤ H)
    (hζ : 0 ≤ ζ) (hl : KernelSyntax D T k l) (he : EnvelopeAt p a D H T ζ γ c₀ c n)
    (h : PairEntryEstimate C weight s r none a H T ζ n (γ/4*n) l) :
    AbsoluteBounds p C weight s r γ c n l := by
  obtain ⟨K,hK,hm⟩ := he
  have hx := hm l hl.count 0
  simp only [sub_zero] at hx
  have hb := fun m => (absoluteTerm_moment_le p hD hH hζ hl h m).trans (hx m)
  exact ⟨(mass_total_le ha hb).trans hK.1,(tailMass_le ha hb (n^2)).trans hK.2.1⟩

theorem envelope_bad (ha : 0 ≤ a) (hD : 0 ≤ D) (hH : 0 ≤ H)
    (hζ : 0 ≤ ζ) (hl : KernelSyntax D T k l) (he : EnvelopeAt p a D H T ζ γ c₀ c n)
    (h : PairEntryEstimate C weight s r b a H T ζ n (γ/4*n-c₀*n) l) :
    absoluteSum C weight p s r b l ≤ ENNReal.ofReal (Real.exp (-100*(γ*n))) := by
  obtain ⟨K,hK,hm⟩ := he
  exact (mass_total_le ha fun m =>
    (absoluteTerm_moment_le p hD hH hζ hl h m).trans (hm l hl.count (c₀*n) m)).trans hK.2.2

end Novikov.PathCalculus
