module

public import NovikovDefinitions.Scores
public import NovikovDefinitions.TestForms

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Finset
open scoped BigOperators Matrix ContDiff Convolution ENNReal Topology Classical

namespace Novikov.Cdf

def muB : ContDiffBump (0:ℝ) := ⟨1/2,1,by norm_num,by norm_num⟩

def bump (x : ℝ) : ℝ := muB x

def bumpSquareMass : ℝ := ∫ x, (bump x)^2

def mu (x : ℝ) : ℝ := bump x^2 / bumpSquareMass

def mo (d t : ℝ) : ℝ := d⁻¹ * mu (t/d)

def heav (t : ℝ) : ℝ := if 0 < t then 1 else 0

def cdf (δ : ℕ → ℝ) : ℕ → ℝ → ℝ
  | 0 => fun t => ∫ w, mo (δ 0) w * heav (t - w)
  | j+1 => fun t => ∫ w, mo (δ (j+1)) w * cdf δ j (t-w)

end Novikov.Cdf

namespace Novikov

def scoreF (χ : ℝ → ℝ) (η lam : ℝ) (t : ℝ) : ℝ :=
  χ (t / η) * Real.exp (lam * (t - η))

def scoreFOdd (f : ℝ → ℝ) (t : ℝ) : ℝ := f t - f (-t)

def scoreCutoff (t : ℝ) : ℝ := Real.smoothTransition (4*t-2)

def scoreFunction (η lam : ℝ) : ℝ → ℝ := scoreF scoreCutoff η lam

def scorePathJumps {G : Type*} [PseudoMetricSpace G] (x : G) : List (ℝ × G) → List (ℝ × ℝ)
  | [] => []
  | (c,g)::l => (c,dist x g)::scorePathJumps g l

def scorePathTotalJump {G : Type*} [PseudoMetricSpace G] (x : G) (l : List (ℝ × G)) : ℝ :=
  ∑ i : Fin (scorePathJumps x l).length, ((scorePathJumps x l).get i).2

def scoreDensityVariation (ψ : ℝ→ℝ) : ℝ := ∫ t, |2*ψ t*deriv ψ t|

def scoreWordBall {G A : Type*} [Group G] [DecidableEq G] [Fintype A]
    (P : Group.Generators G A) (n : ℕ) : Finset G :=
  (range (n+1)).biUnion fun k => (Finset.univ : Finset (Fin k→A×Bool)).image
    (fun f=>P.wordProd (List.ofFn f))

def scoreScaleSquareRoot (ψ : ℝ→ℝ) (ρ t : ℝ) : ℝ := ψ (t/ρ)/Real.sqrt ρ

def scoreFinalRadius (ψ : ℝ→ℝ) (δ : ℝ) : ℝ :=
  min (1/64) (δ/(128*(1+scoreDensityVariation ψ)))

def scoreGlobalConcentration {G : Type*} [PseudoMetricSpace G] (r : ℝ) (μ : G→₀ℝ) : ℝ :=
  sSup (Set.range (scoreGlobalAction r μ))

def scorePosition {ι : Type*} (ψ : ℝ → ℝ) (y : ℝ → ι → ℝ) (s : ℝ) : ι → ℝ :=
  fun i => ∫ t,(ψ (s-t))^2*y t i

def scoreGlobalPosition {G : Type*} [DecidableEq G] (S : Finset G)
    (ψ : ℝ→ℝ) (y : ℝ→G→₀ℝ) (t : ℝ) : G→₀ℝ :=
  scoreFiniteExtend S (scorePosition ψ (fun t i=>y t i) t)

structure ScoreGlobalSolution {G : Type*} [PseudoMetricSpace G] (r : ℝ)
    (f : ℝ→ℝ) (μ : G→₀ℝ) where
  y : G→₀ℝ
  v : G→₀ℝ
  eqY : ∀ i,y i=f (scoreGlobalAction r v i)
  eqV : ∀ i,v i=scoreFOdd f (scoreGlobalAction r (μ-y) i)

def scoreCG (c : ℝ) : ℝ :=
  let h : ∃ K : ℝ, 0 ≤ K ∧ ∀ t, deriv scoreCutoff t ≤ K := by
    have hcd : Continuous (deriv scoreCutoff) :=
      (Real.smoothTransition.contDiff.comp (by fun_prop : ContDiff ℝ ∞ (fun t : ℝ => 4*t-2))).continuous_deriv (by simp)
    have hh := (isCompact_Icc : IsCompact (Set.Icc (1/2:ℝ) (3/4))).image hcd
    obtain ⟨K,hK,hbound⟩ := hh.isBounded.exists_pos_norm_le
    refine ⟨K,hK.le,fun t => ?_⟩
    by_cases ht : t ∈ Set.Icc (1/2:ℝ) (3/4)
    · exact (le_abs_self _).trans (hbound _ ⟨t,ht,rfl⟩)
    · have h : t<1/2 ∨ 3/4<t := by
        change ¬ (1/2 ≤ t ∧ t ≤ 3/4) at ht
        by_cases hh : 1/2 ≤ t
        · exact Or.inr (lt_of_not_ge (fun hk => ht ⟨hh,hk⟩))
        · exact Or.inl (lt_of_not_ge hh)
      have hz : deriv scoreCutoff t=0 := by
        rcases h with h|h
        · have he : scoreCutoff =ᶠ[nhds t] (fun _ => (0:ℝ)) := by
            filter_upwards [gt_mem_nhds h] with x hx
            exact Real.smoothTransition.zero_of_nonpos (by linarith : 4*x-2≤0)
          rw [he.deriv_eq,deriv_const]
        · have he : scoreCutoff =ᶠ[nhds t] (fun _ => (1:ℝ)) := by
            filter_upwards [lt_mem_nhds h] with x hx
            exact Real.smoothTransition.one_of_one_le (by linarith : 1≤4*x-2)
          rw [he.deriv_eq,deriv_const]
      rw [hz]
      exact hK.le
  4*(max 0 c+2+20*Classical.choose h+1)

def scoreGlobalMapSigned {G : Type*} [DecidableEq G] [PseudoMetricSpace G]
    {r η lam : ℝ} (_hr : 0< r) (_hη : 0<η) (_hlam : 0≤ lam)
    (_hballs : ∀ k : G,(Metric.ball k (6*r)).Finite)
    (μ : G→₀ℝ) : G→₀ℝ := by
  classical
  exact if h : Nonempty (ScoreGlobalSolution r (scoreFunction η lam) μ) then
    (Classical.choice h).y else 0

def finalCutoff (t : ℝ) : ℝ := Real.smoothTransition ((100*t-58)/11)

def finalNormalizer (t : ℝ) : ℝ := t + (1-t)*Real.smoothTransition (2*(1-t))

def timeKernel (P : Measure ℝ) (φ : ℝ → ℝ) (t u : ℝ) : ℝ :=
  ∫ a, (∫ v : ℝ, ((if v < t ∧ t < u then 1 else 0) - (if u < t ∧ t < v then 1 else 0)) *
    φ (a-u) * φ (a-v)) ∂P

def smoothedSegmentWeight {d : ℕ} (F : ℝ → ℝ) (v : Fin d → ℝ) (t : ℝ) (i : Fin (d+1)) : ℝ :=
  Fin.cons (α := fun _ => ℝ) 1 (fun i => F (t-v i)) i - Fin.snoc (α := fun _ => ℝ) (fun i => F (t-v i)) 0 i

def windowDensity (ρ : ℝ) : Measure ℝ := volume.withDensity (fun t => ENNReal.ofReal (Cdf.mo ρ t))

def curvatureWindowAux (δ : ℕ → ℝ) (J : ℕ) : ℕ → Measure ℝ
  | 0 => Measure.dirac (-1/2)
  | k+1 => curvatureWindowAux δ J k ∗ windowDensity (δ (J-k))

def curvatureWindows (δ : ℕ → ℝ) (J j : ℕ) : Measure ℝ := curvatureWindowAux δ J (J-j)

def curvatureTimeKernel (δ : ℕ → ℝ) (J j : ℕ) (t u : ℝ) : ℝ :=
  timeKernel (curvatureWindows δ J (j+1)) (Cdf.mo (δ (j+1))) t u

def shiftedScaledCurvatureKernel (δ : ℕ → ℝ) (J j : ℕ) (s τ q : ℝ) (t u : ℝ) : ℝ :=
  τ * curvatureTimeKernel δ J j (t-s) (u-s) / q

def dyadicRadius (L n : ℝ) (j : ℕ) : ℝ := (2:ℝ)^j * L / n

def chartWindowRadius (L n ρ : ℝ) (J j : ℕ) : ℝ := if j ≤ J then dyadicRadius L n j else ρ

def chartCurvatureKernels (L n ρ : ℝ) (J : ℕ) (s τ : ℝ) : Fin (J+1) → ℝ → ℝ → ℝ :=
  Fin.lastCases (fun t u => n^(9/8:ℝ)*shiftedScaledCurvatureKernel (chartWindowRadius L n ρ J) (J+1) J s τ 1 t u)
    (fun j t u => n*shiftedScaledCurvatureKernel (chartWindowRadius L n ρ J) (J+1) j.val s τ 1 t u)

section GlobalChart

variable {G : Type*} [DecidableEq G] [PseudoMetricSpace G]

def chartGlobalProbability {d : ℕ} (F : ℝ → ℝ) (b : Fin (d+1) → G) (v : Fin d → ℝ) (t : ℝ) : G →₀ ℝ :=
  ∑ i, Finsupp.single (b i) (smoothedSegmentWeight F v t i)

def labelNeighbourhood {d : ℕ} (r : ℝ) (hballs : ∀ k : G, (Metric.ball k (6*r)).Finite)
    (b : Fin (d+1) → G) : Finset G := (Finset.univ.image b).biUnion (fun k => (hballs k).toFinset)

def globalTerminalNumerator (r : ℝ) (hballs : ∀ k : G, (Metric.ball k (6*r)).Finite) (μ : G→₀ℝ) : G→₀ℝ :=
  let S := μ.support.biUnion (fun k => (hballs k).toFinset)
  scoreFiniteExtend S (fun i => finalCutoff (scoreGlobalAction r μ i))

def globalTerminalVector (r : ℝ) (hballs : ∀ k : G, (Metric.ball k (6*r)).Finite) (μ : G→₀ℝ) : G→₀ℝ :=
  let χ := globalTerminalNumerator r hballs μ
  (finalNormalizer (χ.sum fun _ a => a))⁻¹ • χ

def chartGlobalField {d : ℕ} (b : Fin (d+1) → G) (v : Fin d → ℝ)
    (r L n CG ηstar : ℝ) (J : ℕ) (hr : 0 < r) (hη : ∀ j : ℕ, 0 < ηstar/(2+(j:ℝ))^2)
    (hlam : ∀ j : ℕ, 0 < scoreLambda CG r (ηstar/(2+(j:ℝ))^2))
    (hballs : ∀ k : G, (Metric.ball k (6*r)).Finite) : Fin (J+1) → ℝ → G→₀ℝ :=
  Fin.lastCases (fun t => globalTerminalVector r hballs (chartGlobalProbability (Cdf.cdf (dyadicRadius L n) J) b v t))
    (fun j t => scoreGlobalMapSigned hr (hη j.val) (hlam j.val).le hballs
      (chartGlobalProbability (Cdf.cdf (dyadicRadius L n) j.val) b v t))

def globalCurvatureMatrix (r : ℝ) (J : ℕ) (j : Fin (J+1)) (g h : G) : ℝ :=
  if j.val<J then scoreKernel r g h else if g=h then 1 else 0

def chartGlobalFieldDerivative {d : ℕ} (b : Fin (d+1) → G) (v : Fin d → ℝ)
    (r L n CG ηstar : ℝ) (J : ℕ) (hr : 0 < r) (hη : ∀ j : ℕ, 0 < ηstar/(2+(j:ℝ))^2)
    (hlam : ∀ j : ℕ, 0 < scoreLambda CG r (ηstar/(2+(j:ℝ))^2))
    (hballs : ∀ k : G, (Metric.ball k (6*r)).Finite) (j : Fin (J+1)) (i : Fin d) (t : ℝ) (g : G) : ℝ :=
  deriv (fun q => chartGlobalField b (Function.update v i q) r L n CG ηstar J hr hη hlam hballs j t g) (v i)

def globalThetaIntegrand {d : ℕ} (b : Fin (d+1) → G) (v : Fin d → ℝ)
    (r L n CG ηstar : ℝ) (J : ℕ) (hr : 0 < r) (hη : ∀ j : ℕ, 0 < ηstar/(2+(j:ℝ))^2)
    (hlam : ∀ j : ℕ, 0 < scoreLambda CG r (ηstar/(2+(j:ℝ))^2))
    (hballs : ∀ k : G, (Metric.ball k (6*r)).Finite) (S : Finset G) (j : Fin (J+1)) (i : Fin d) (t u : ℝ) : ℝ :=
  ∑ g∈S, ∑ h∈S, globalCurvatureMatrix r J j g h *
    (chartGlobalFieldDerivative b v r L n CG ηstar J hr hη hlam hballs j i t g * chartGlobalField b v r L n CG ηstar J hr hη hlam hballs j u h)

def chartGlobalThetaCoefficient {d : ℕ} (b : Fin (d+1) → G) (v : Fin d → ℝ)
    (r L n ρ CG ηstar : ℝ) (J : ℕ) (hr : 0 < r) (hη : ∀ j : ℕ, 0 < ηstar/(2+(j:ℝ))^2)
    (hlam : ∀ j : ℕ, 0 < scoreLambda CG r (ηstar/(2+(j:ℝ))^2))
    (hballs : ∀ k : G, (Metric.ball k (6*r)).Finite) (s τ : ℝ) (i : Fin d) : ℝ :=
  ∑ j : Fin (J+1), -∫ z : ℝ×ℝ, chartCurvatureKernels L n ρ J s τ j z.1 z.2 *
    globalThetaIntegrand b v r L n CG ηstar J hr hη hlam hballs (labelNeighbourhood r hballs b) j i z.1 z.2 ∂(volume.prod volume)

end GlobalChart

def transportBump (t : ℝ) : ℝ := Cdf.bump t/Real.sqrt Cdf.bumpSquareMass

def scorePositionRadius : ℝ := scoreFinalRadius transportBump (1/100)

def scorePositionRoot : ℝ→ℝ := scoreScaleSquareRoot transportBump scorePositionRadius

section Position

variable {G : Type*} [DecidableEq G] [PseudoMetricSpace G]

def scorePositionProbability {d : ℕ} (b : Fin (d+1)→G) (v : Fin d→ℝ)
    (L n : ℝ) (J : ℕ) (t : ℝ) : G→₀ℝ :=
  chartGlobalProbability (Cdf.cdf (dyadicRadius L n) J) b v t

def scorePositionQ {d : ℕ} (b : Fin (d+1)→G) (v : Fin d→ℝ) (L n : ℝ) (J : ℕ) : ℝ :=
  scoreGlobalConcentration (L^2) (scorePositionProbability b v L n J (-1/2))

def scoreChartPositionVector {d : ℕ} (b : Fin (d+1)→G) (v : Fin d→ℝ)
    (L n : ℝ) (J : ℕ) (hballs : ∀ k : G,(Metric.ball k (6*L^2)).Finite) : G→₀ℝ :=
  scoreGlobalPosition (labelNeighbourhood (L^2) hballs b) scorePositionRoot
    (fun t=>globalTerminalVector (L^2) hballs (scorePositionProbability b v L n J t)) (-1/2)

def scorePositionLp (x : G→₀ℝ) : lp (fun _ : G => ℝ) 2 :=
  ∑ g∈x.support,lp.single 2 g (x g)

end Position

structure CurvatureParameters (G : Type*) [PseudoMetricSpace G] where
  r : ℝ
  L : ℝ
  n : ℝ
  ρ : ℝ
  CG : ℝ
  ηstar : ℝ
  J : ℕ
  r_pos : 0 < r
  L_pos : 0 < L
  n_pos : 0 < n
  rho_pos : 0 < ρ
  rho_bound : ρ ≤ 1/32
  last_bound : dyadicRadius L n J ≤ 1/32
  eta_pos : ∀ j : ℕ, 0 < ηstar/(2+(j:ℝ))^2
  lambda_pos : ∀ j : ℕ, 0 < scoreLambda CG r (ηstar/(2+(j:ℝ))^2)
  balls : ∀ k : G, (Metric.ball k (6*r)).Finite

namespace CurvatureParameters

variable {G : Type*} [DecidableEq G] [PseudoMetricSpace G]

def theta (p : CurvatureParameters G) {d : ℕ} (b : Fin (d+1) → G) (v : Fin d → ℝ) (τ : ℝ) (i : Fin d) : ℝ :=
  chartGlobalThetaCoefficient b v p.r p.L p.n p.ρ p.CG p.ηstar p.J p.r_pos p.eta_pos p.lambda_pos p.balls 0 τ i

def coeff (p : CurvatureParameters G) (τ : ℝ) (d : ℕ) (b : Fin (d+1) → G) (v : ℤ → ℝ) (i : ℤ) : ℝ :=
  if h : 0 ≤ i ∧ i < (d:ℤ) then p.theta b (fun k => v (k.val:ℤ)) τ ⟨i.toNat,by omega⟩ else 0

end CurvatureParameters

end Novikov

namespace Novikov.Gr

variable {A : Type*} [AddCommGroup A]

instance : Zero (Gr A) := ⟨⟨0⟩⟩
instance : Add (Gr A) := ⟨fun f g => ⟨f.coeff + g.coeff⟩⟩
instance : Neg (Gr A) := ⟨fun f => ⟨-f.coeff⟩⟩
instance : Sub (Gr A) := ⟨fun f g => ⟨f.coeff - g.coeff⟩⟩
instance {𝕜 : Type*} [SMul 𝕜 A] : SMul 𝕜 (Gr A) := ⟨fun c f => ⟨c • f.coeff⟩⟩

instance : AddCommGroup (Gr A) :=
  (show Function.Injective (coeff : Gr A → Finset ℤ → A) from
    fun ⟨_⟩ ⟨_⟩ h => congrArg Gr.mk h).addCommGroup coeff rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl)

def coeffHom : Gr A →+ (Finset ℤ → A) := ⟨⟨coeff, rfl⟩, fun _ _ => rfl⟩

instance {𝕜 : Type*} [Semiring 𝕜] [Module 𝕜 A] : Module 𝕜 (Gr A) :=
  (show Function.Injective (coeff : Gr A → Finset ℤ → A) from
    fun ⟨_⟩ ⟨_⟩ h => congrArg Gr.mk h).module 𝕜 coeffHom fun _ _ => rfl


end Novikov.Gr

namespace Novikov.Gr

variable {A : Type*} [Ring A]

def dv (i : ℤ) : Gr A := ⟨fun I => if I = {i} then 1 else 0⟩

def oneForm (c : ℤ → A) : Gr A := ⟨fun I => ∑ i ∈ I, if I = {i} then c i else 0⟩

def ins (i : ℤ) : Gr A →+ Gr A where
  toFun f := ⟨fun I => if i ∈ I then 0 else
    (-1:ℤ)^((insert i I).filter (· < i)).card • f (insert i I)⟩
  map_zero' := by
    change Gr.mk (fun I => if i ∈ I then 0 else _ • (0:A)) = Gr.mk (fun _ => 0)
    congr 1
    funext I
    split_ifs <;> simp
  map_add' f g := by
    change Gr.mk _ = Gr.mk _
    congr 1
    funext I
    change (if i ∈ I then 0 else _ • (f (insert i I)+g (insert i I))) =
      (if i ∈ I then 0 else _ • f (insert i I))+(if i ∈ I then 0 else _ • g (insert i I))
    split_ifs <;> simp [smul_add]

def omitAxis (i : ℤ) (f : Gr A) : Gr A := ⟨fun I => if i ∈ I then 0 else f I⟩

def interior (S : Finset ℤ) : Gr A →+ Gr A := ∑ i ∈ S, ins i

end Novikov.Gr

namespace Novikov.Gr

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

def d (f : (ℤ → ℝ) → Gr A) (v : ℤ → ℝ) : Gr A :=
  ⟨fun I => ∑ i ∈ I, (-1 : ℤ) ^ (I.filter (· < i)).card • pd i (fun v => f v (I.erase i)) v⟩

end Novikov.Gr

namespace Novikov.PathCalculus

open Gr Function

variable {G : Type*} [Group G]

def horizontal (j : ℤ) (f : LocalForm) : LocalForm := fun v => Gr.omitAxis j (f v)
def vertical (j : ℤ) (f : LocalForm) : LocalForm := fun v => Gr.ins j (f v)
def horizontalD (j : ℤ) (f : LocalForm) : LocalForm := horizontal j (Gr.d f)

def moveCuts (S : Finset ℤ) (j : ℤ) (v : ℤ → ℝ) : ℤ → ℝ :=
  fun i => if i = j then -v j else if i ∈ S then v i - v j else v i

def motionHorizontal (S : Finset ℤ) (j : ℤ) (f : LocalForm) : LocalForm :=
  horizontal j (f ∘ moveCuts S j)

def motionVertical (S : Finset ℤ) (j : ℤ) (f : LocalForm) : LocalForm :=
  horizontal j (fun v => -Gr.interior (insert j S) (f (moveCuts S j v)))

def evalAtTime (j : ℤ) (u : ℝ) (f : LocalForm) : LocalForm := fun v => f (update v j u)

structure ChartConnection (G : Type*) [Group G] where
  coeff : ∀ (n : ℕ), (Fin (n+1) → G) → (ℤ → ℝ) → ℤ → ℝ
  smooth : ∀ n labels i, Gr.CD ∞ (fun v => coeff n labels v i)
  zeroFace : ∀ (n : ℕ) (labels : Fin (n+1) → G), evalAtTime (n : ℤ) 0
      (horizontal (n : ℤ) (fun w => Gr.oneForm (coeff (n+1) (Fin.snoc labels 1) w))) =
      fun w => Gr.oneForm (coeff n labels w)

namespace ChartConnection

variable (C : ChartConnection G)

def form (n : ℕ) (labels : Fin (n+1) → G) : LocalForm := fun v => Gr.oneForm (C.coeff n labels v)

end ChartConnection

structure RegularPathConnection (G : Type*) [Group G] where
  connection : (τ : Set.Icc (0 : ℝ) 1) → ChartConnection G
  flat : ∀ n labels v i, (connection ⟨0, by norm_num⟩).coeff n labels v i = 0
  invariant : ∀ τ g n labels v i,
    (connection τ).coeff n (fun k => g * labels k) v i = (connection τ).coeff n labels v i
  finiteAxes : ∀ τ, chartFiniteAxes (fun n labels => (connection τ).form n labels)
  finiteDependence : ∀ τ, chartFiniteDependence (fun n labels => (connection τ).form n labels)
  interiorSupport : ∃ a b : ℝ, -1 < a ∧ a < b ∧ b < 0 ∧
    ∀ τ, chartCompatibleOn a b (fun n labels => (connection τ).form n labels)
  continuousDerivs : ∀ n labels I l,
    Continuous (fun z : Set.Icc (0 : ℝ) 1 × (Fin n → ℝ) =>
      formCoordinateDerivs l (fun w => (connection z.1).form n labels w I) (cutCoordinates z.2))
  uniformDerivs : ∀ j, ∃ C : ℝ, 0 ≤ C ∧ ∀ τ n labels (v : Fin n → ℝ), validCutCoordinates v →
    ∀ I (l : List ℤ), l.length = j →
      |formCoordinateDerivs l (fun w => (connection τ).form n labels w I) (cutCoordinates v)| ≤ C ∧
      |formCoordinateDerivs l (fun w => Gr.d ((connection τ).form n labels) w I) (cutCoordinates v)| ≤ C
  uniformMotionDerivs : ∀ j, ∃ C : ℝ, 0 ≤ C ∧ ∀ τ n labels (v : Fin n → ℝ), validCutCoordinates v →
    ∀ u : ℝ, 0 ≤ u → ∀ I (l : List ℤ), l.length = j →
      let w := Function.update (cutCoordinates v) (n : ℤ) u
      let θ := (connection τ).form (n+1) (Fin.snoc labels 1)
      |formCoordinateDerivs l (fun z => motionHorizontal (chartAxes n) (n : ℤ) θ z I) w| ≤ C ∧
      |formCoordinateDerivs l (fun z => motionVertical (chartAxes n) (n : ℤ) θ z I) w| ≤ C ∧
      |formCoordinateDerivs l (fun z => motionHorizontal (chartAxes n) (n : ℤ) (Gr.d θ) z I) w| ≤ C ∧
      |formCoordinateDerivs l (fun z => motionVertical (chartAxes n) (n : ℤ) (Gr.d θ) z I) w| ≤ C

end Novikov.PathCalculus

namespace Novikov

open PathCalculus

def CurvatureParameters.ofScore {H A : Type*} [Group H] [Fintype A] [DecidableEq H]
    (P : Group.Generators H A) (c L n : ℝ) (hL : 1≤L) (hn : 0<n)
    (η : ℝ) (hη0 : 0<η) (hη1 : η≤1/1000) (J : ℕ) (hJmin : dyadicRadius L n J≤1/32) :
    letI := P.normedGroup
    CurvatureParameters H := by
  letI := P.normedGroup
  have hρ : 0<scorePositionRadius := by
    unfold scorePositionRadius scoreFinalRadius
    have hV : 0 ≤ scoreDensityVariation transportBump := integral_nonneg (fun _ => abs_nonneg _)
    positivity
  have hρ' : scorePositionRadius≤1/32 := by
    unfold scorePositionRadius scoreFinalRadius
    exact (min_le_left _ _).trans (by norm_num)
  have hCG : 4 ≤ scoreCG c := by
    unfold scoreCG
    dsimp only
    linarith [le_max_left 0 c, (Classical.choose_spec (show ∃ K : ℝ, 0 ≤ K ∧ ∀ t, deriv scoreCutoff t ≤ K from by
      have hcd : Continuous (deriv scoreCutoff) := (Real.smoothTransition.contDiff.comp
        (by fun_prop : ContDiff ℝ ∞ (fun t : ℝ => 4*t-2))).continuous_deriv (by simp)
      have hh := (isCompact_Icc : IsCompact (Set.Icc (1/2:ℝ) (3/4))).image hcd
      obtain ⟨K,hK,hbound⟩ := hh.isBounded.exists_pos_norm_le
      refine ⟨K,hK.le,fun t => ?_⟩
      by_cases ht : t∈Set.Icc (1/2:ℝ) (3/4)
      · exact (le_abs_self _).trans (hbound _ ⟨t,ht,rfl⟩)
      · have hz : t<1/2∨3/4<t := by
          change ¬(1/2≤t∧t≤3/4) at ht
          by_cases h : 1/2≤t
          · exact Or.inr (lt_of_not_ge (fun hk => ht ⟨h,hk⟩))
          · exact Or.inl (lt_of_not_ge h)
        have hz' : deriv scoreCutoff t=0 := by
          rcases hz with hz|hz
          · have he : scoreCutoff =ᶠ[nhds t] (fun _ => (0:ℝ)) := by
              filter_upwards [gt_mem_nhds hz] with x hx
              exact Real.smoothTransition.zero_of_nonpos (by linarith : 4*x-2≤0)
            rw [he.deriv_eq,deriv_const]
          · have he : scoreCutoff =ᶠ[nhds t] (fun _ => (1:ℝ)) := by
              filter_upwards [lt_mem_nhds hz] with x hx
              exact Real.smoothTransition.one_of_one_le (by linarith : 1≤4*x-2)
            rw [he.deriv_eq,deriv_const]
        rw [hz']
        exact hK.le)).1]
  have hballs (k : H) : (Metric.ball k (6*L^2)).Finite := by
    classical
    let S := (scoreWordBall P ⌈6*L^2⌉₊).image (fun x=>k*x)
    apply S.finite_toSet.subset
    intro i hi
    have hdist : (P.wordLength (i⁻¹*k):ℝ)<6*L^2 := hi
    have he : P.wordLength (k⁻¹*i)=P.wordLength (i⁻¹*k) := by
      rw [← P.wordLength_inv (k⁻¹*i)]
      congr 1
      group
    have hle : P.wordLength (k⁻¹*i)≤⌈6*L^2⌉₊ := by
      rw [he]
      exact_mod_cast hdist.le.trans (Nat.le_ceil (6*L^2))
    apply Finset.mem_image.mpr
    refine ⟨k⁻¹*i,?_,by group⟩
    obtain ⟨w,hw,hprod⟩ := (P.wordLength_le_iff _).mp hle
    exact Finset.mem_biUnion.mpr ⟨w.length,Finset.mem_range.mpr (by omega),
      Finset.mem_image.mpr ⟨w.get,Finset.mem_univ _,by rw [List.ofFn_get,hprod]⟩⟩
  exact {
    r := L^2
    L := L
    n := n
    ρ := scorePositionRadius
    CG := scoreCG c
    ηstar := η
    J := J
    r_pos := by positivity
    L_pos := by linarith
    n_pos := hn
    rho_pos := hρ
    rho_bound := hρ'
    last_bound := hJmin
    eta_pos := fun _=>by positivity
    lambda_pos := fun j=>by
      have hηj : 0<η/(2+(j:ℝ))^2 := by positivity
      have hηj' : η/(2+(j:ℝ))^2≤1 := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith [show (0:ℝ)≤j by positivity]
      have hlog : 0≤Real.log (1/(η/(2+(j:ℝ))^2)) :=
        Real.log_nonneg ((le_div_iff₀ hηj).mpr (by simpa using hηj'))
      unfold scoreLambda
      exact div_pos (mul_pos (by linarith) (by nlinarith)) hηj
    balls := hballs }

variable {G : Type*} [Group G] [PseudoMetricSpace G] [DecidableEq G]

namespace CurvatureParameters

def rawForm (p : CurvatureParameters G) (τ : Set.Icc (0:ℝ) 1) (d : ℕ) (b : Fin (d+1)→G) : LocalForm := fun v => Gr.oneForm (p.coeff τ d b v)

end CurvatureParameters

def absoluteChartJumpLength {d : ℕ} (b : Fin (d+1)→G) (i : ℤ) : ℝ :=
  if h : 0 ≤ i ∧ i < (d:ℤ) then
    let j : Fin d := ⟨i.toNat,by omega⟩
    1+dist (b j.castSucc) (b j.succ)
  else 1

namespace CurvatureParameters

def rawAbsoluteCurvatureBound (p : CurvatureParameters G) (C ε : ℝ) : Prop :=
  ∀ {d k : ℕ} (b : Fin (d+1)→G) (v : Fin d→ℝ), Monotone v → ∀ τ : Set.Icc (0:ℝ) 1,
    ∀ I : Finset ℤ, I.card=2*k → ∀ s : Fin k→ℝ,
    |(List.ofFn fun a=>Gr.d (p.rawForm τ d b) (fun i=>cutCoordinates v i-s a)).prod I| ≤
    (C*ε*p.n^(3/4:ℝ)*(I.card:ℝ)^(1/4:ℝ))^I.card * ∏ i∈I,absoluteChartJumpLength b i

def rawAbsoluteBetaBound (p : CurvatureParameters G) (C : ℝ) : Prop :=
  ∀ {d : ℕ} (b : Fin (d+1)→G) (v : Fin d→ℝ), Monotone v → ∀ τ : Set.Icc (0:ℝ) 1, ∀ i : ℤ,
  (∀ s : ℝ, |-(Gr.interior (chartAxes d) (Gr.d (p.rawForm τ d b) (fun q=>cutCoordinates v q-s))) {i}|≤C) ∧
  ∀ a b' : ℝ, a≤b' → |∫ s in a..b', -(Gr.interior (chartAxes d) (Gr.d (p.rawForm τ d b) (fun q=>cutCoordinates v q-s))) {i}|≤C*(b'-a)

def rawConnectionDerivativeBound (p : CurvatureParameters G) (k : ℕ) (C : ℝ) : Prop :=
  ∀ τ n labels (v : Fin n → ℝ), validCutCoordinates v →
    ∀ I (l : List ℤ), l.length = k →
      |formCoordinateDerivs l (fun w => p.rawForm τ n labels w I) (cutCoordinates v)| ≤ C ∧
      |formCoordinateDerivs l (fun w => Gr.d (p.rawForm τ n labels) w I) (cutCoordinates v)| ≤ C

def rawConnectionMotionDerivativeBound (p : CurvatureParameters G) (k : ℕ) (C : ℝ) : Prop :=
  ∀ τ n labels (v : Fin n → ℝ), validCutCoordinates v →
    ∀ u : ℝ, 0 ≤ u → ∀ I (l : List ℤ), l.length = k →
      let w := Function.update (cutCoordinates v) (n : ℤ) u
      let θ := p.rawForm τ (n+1) (Fin.snoc labels 1)
      |formCoordinateDerivs l (fun z => motionHorizontal (chartAxes n) (n : ℤ) θ z I) w| ≤ C ∧
      |formCoordinateDerivs l (fun z => motionVertical (chartAxes n) (n : ℤ) θ z I) w| ≤ C ∧
      |formCoordinateDerivs l (fun z => motionHorizontal (chartAxes n) (n : ℤ) (Gr.d θ) z I) w| ≤ C ∧
      |formCoordinateDerivs l (fun z => motionVertical (chartAxes n) (n : ℤ) (Gr.d θ) z I) w| ≤ C

end CurvatureParameters

end Novikov
