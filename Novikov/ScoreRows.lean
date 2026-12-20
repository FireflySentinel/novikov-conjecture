module

public import NovikovDefinitions.KernelControl
public import Novikov.SideEstimate

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open Filter IntegratedWords Set Cut

theorem KernelRows.connection {G : Type*} [SeminormedGroup G] [DecidableEq G] [Countable G]
    {a κ H T ζ γ : ℝ} {s N n : ℕ} (K : KernelRows G a κ H T ζ γ s N n) :
    K.regular.connection = K.parameters.connection := by
  have ext {C C' : ChartConnection G} (h : C.coeff = C'.coeff) : C = C' := by
    cases C
    cases C'
    cases h
    rfl
  funext τ
  exact ext (K.connectionCoeff τ)

variable {G A : Type*} [Group G] [DecidableEq G] [Fintype A] [Countable G]
variable {a κ γ T : ℝ}

theorem kernelRows_eventually (P : Group.Generators G A) (s : ℕ)
    (hκ : 0 < κ) (ha : 4*κ ≤ a) (hγ : 0 < γ) (hT : 1 ≤ T) :
    ∃ H : ℝ, 1 ≤ H ∧ ∀ ζ : ℝ, 0 < ζ → ∃ N : ℕ,
      ∀ᶠ n : ℕ in atTop, letI := P.normedGroup
      Nonempty (KernelRows G a κ H T ζ γ s N n) := by
  let : MeasurableSpace G := ⊤
  let : MeasurableSingletonClass G := ⟨fun _ => trivial⟩
  obtain ⟨cG,_,hrow⟩ := scoreWordMetric_row_bound P
  obtain ⟨C,hC,hsharp⟩ := scoreConnection_traceDerivativeSharp_limit P cG T (by linarith) s hrow
  obtain ⟨e,hinput⟩ := scoreConnection_directionalPairJetAtMost_global P cG s
  let H := sideGrowth C κ s
  have hH : 1 ≤ H := sideGrowth_ge_one hC hκ s
  refine ⟨pairConstant H s,pairConstant_ge_one hH s,fun ζ hζ => ?_⟩
  let η := min (1/1000:ℝ) ((γ/8)/(40*T))
  have hη0 : 0 < η := by unfold η; positivity
  have hη1 : η ≤ 1/1000 := min_le_left _ _
  have hsmall : 40*T*η ≤ γ/8 :=
    (mul_comm _ _).le.trans ((le_div_iff₀ (by positivity : 0 < 40*T)).mp (min_le_right _ _))
  obtain ⟨L,hL',hκL⟩ := ((hsharp η hη0 hη1 ζ (γ/32) hζ (by positivity)).and
    ((tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop (4/κ)))).exists
  obtain ⟨_,hL,_⟩ := hL'.exists
  have hk : 2/(L:ℝ) ≤ κ/2 := by
    rw [div_le_iff₀ (by positivity : (0:ℝ)<L)]
    linarith [(div_le_iff₀ hκ).mp hκL]
  have hrow' := hrow ((L:ℝ)^2) (one_le_pow₀ hL)
  obtain ⟨D,hD,hjets⟩ := hinput η hη0 hη1 L hL hrow'
  let := P.normedGroup
  refine ⟨(scoreWordBall P ⌈4*(L:ℝ)^2⌉₊).card,?_⟩
  have hT' := zero_le_one.trans hT
  filter_upwards [hL',connectionJet_subexponential D (γ/32) (zero_le_one.trans hD) (by positivity) e s,
      radius_penalty_eventually (scorePositionRadius/5) (scorePosition_transport_constants_pos hT').2,
      eventually_ge_atTop 1,(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop (1/ζ))]
    with n hsharp' hBn hpen hn hζn
  have hn1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hz : 1 ≤ ζ*(n:ℝ) := by linarith [(div_le_iff₀ hζ).mp hζn]
  obtain ⟨hL₀,hn₀,J,hJ,hJpos,_,hJmax,hsh⟩ := hsharp'
  let p := CurvatureParameters.ofScore P cG L n hL₀ hn₀ η hη0 hη1 J hJ
  let F := scorePositionField P L n hL₀ hn₀ J hJpos hJ hJmax
  obtain ⟨R,hR⟩ := scoreConnection_regular_fixed P cG L n hL₀ hn₀ η hη0 hη1 J hJ hrow'
  have hdim : 0 < (scoreWordBall P ⌈4*(L:ℝ)^2⌉₊).card := by
    refine Finset.card_pos.mpr ⟨1,(scoreWordBall_mem _ _ _).mpr ?_⟩
    rw [P.wordLength_one]
    exact Nat.zero_le _
  refine ⟨p,R,fun τ => congrArg (fun C : Icc (0:ℝ) 1 → ChartConnection G =>
    (C τ).coeff) hR,F,hdim,?_⟩
  intro τ b hτ D' l hl hq
  have hh : p.TraceSharp T C ζ (γ/32) s := hsh
  have hj : ∀ k ≤ s, p.directionalJetBound k (D*(n:ℝ)^e) := hjets n hn1 J hJ
  rw [mul_assoc 2] at hBn
  have hb := p.sideCoefficientBounds (n:=n) rfl hC hz hκ R hR hh (by positivity) hj hBn τ
  rw [hR]
  exact score_pairEntryEstimate P cG hL₀ hn1 hη0 hη1 J hJpos hJ hJmax τ b hT'
    hpen hk hsmall hτ hH hκ.le ha hz hl hq hb

end Novikov.PathCalculus
