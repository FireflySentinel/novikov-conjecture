module

public import Novikov.BottIntegralCover
public import Novikov.BottAmplification
public import Novikov.BottInjectivity

@[expose] public section

noncomputable section

open scoped Classical Matrix Matrix.Norms.Operator TensorProduct nonZeroDivisors
open Matrix

namespace Novikov.BottIndex

open BottPeriodicity

set_option backward.isDefEq.respectTransparency false

variable {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [NormedAlgebra ℝ R] [CompleteSpace R]
    [StarRing R] [StarModule ℂ R] [StarModule ℝ R] [ContinuousStar R] [SMulCommClass ℝ ℂ R]

local notation "S" => Cut.Sphere
local notation "A" => C(S,R)
local notation "B" => C(S,A)
local notation "D" n => Matrix (Fin n) (Fin n) R

local instance surjectionCoefficientStar : ContinuousStar A :=
  ⟨by apply ContinuousMap.continuous_of_continuous_uncurry; exact continuous_star.comp continuous_eval⟩

local instance surjectionMatrixTopology (n : ℕ) : TopologicalSpace (D n) :=
  (@UniformSpace.toTopologicalSpace _ (@PseudoMetricSpace.toUniformSpace _
    (@SeminormedRing.toPseudoMetricSpace _ (@NormedRing.toSeminormedRing _
      (Matrix.linftyOpNormedRing : NormedRing (D n))))))

local instance surjectionMatrixStar (n : ℕ) : ContinuousStar (D n) :=
  inferInstanceAs (@ContinuousStar (D n) instTopologicalSpaceMatrix inferInstance)

omit [NormedAlgebra ℂ R] [NormedAlgebra ℝ R] [CompleteSpace R] [StarModule ℂ R] [StarModule ℝ R]
    [SMulCommClass ℝ ℂ R] in
theorem exists_nat_kills_of_rational_zero (w : Witt B) (hw : (1:ℚ) ⊗ₜ[ℤ] w=0) :
    ∃ n : ℕ, 0<n ∧ n • w=0 := by
  let : IsLocalization ℤ⁰ ℚ := Rat.isFractionRing
  let mt := TensorProduct.mk ℤ ℚ (Witt B) 1
  have : IsLocalizedModule ℤ⁰ mt := IsLocalization.tensorProduct_isLocalizedModule ℤ⁰ ℚ
  obtain ⟨t,ht⟩ := (IsLocalizedModule.eq_zero_iff ℤ⁰ (f:=mt)).mp hw
  change (t:ℤ) • w=0 at ht
  have ht₀ : (t:ℤ)≠0 := mem_nonZeroDivisors_iff_ne_zero.mp t.property
  refine ⟨(t:ℤ).natAbs,Int.natAbs_pos.mpr ht₀,?_⟩
  rcases Int.natAbs_eq (t:ℤ) with he|he
  · rwa [← natCast_zsmul,← he]
  · have hsign : ((t:ℤ).natAbs:ℤ)=-(t:ℤ) := by omega
    rw [← natCast_zsmul,hsign,neg_zsmul,ht,neg_zero]

theorem oneDimSphereBottCover_of_nontrivial [Nontrivial R] {δ : ℝ} (hδ : 0<δ) :
    OneDimSphereBottCover R hδ := by
  intro p J hp hJ hJJ hpJ
  dsimp only
  intro hx
  let w := Witt.ofData (constantPairedOneDim p J hp hJ hJJ hpJ)
  change sphereEvaluation R ((1:ℚ)⊗ₜ[ℤ] w)=0 at hx
  let a := betaExterior A hδ w
  let b := Witt.map (sphereSwapEquiv (R:=R)).toNonUnitalStarRingHom a
  have hs := beta_nestedSphere_swap hδ ((1:ℚ)⊗ₜ[ℤ] w) hx
  rw [betaRational_tmul,RationalWitt.map_tmul] at hs
  change (1:ℚ)⊗ₜ[ℤ] b=(1:ℚ)⊗ₜ[ℤ] a at hs
  have h0 : (1:ℚ)⊗ₜ[ℤ] (b-a)=0 := by rw [TensorProduct.tmul_sub,hs,sub_self]
  obtain ⟨n,hn,hw⟩ := exists_nat_kills_of_rational_zero _ h0
  let k : Fin n := ⟨0,hn⟩
  let P := repeatFunctionStar n p
  let L := diagonalRepeatStar n J
  have hP : P*P=P := (map_mul (repeatFunctionStar n) p p).symm.trans (congrArg (repeatFunctionStar n) hp)
  have hL : star L=L := (map_star (diagonalRepeatStar n) J).symm.trans (congrArg (diagonalRepeatStar n) hJ)
  have hLL : L*L=1 := by
    change diagonalRepeatStar n J*diagonalRepeatStar n J=1
    rw [← map_mul,hJJ]
    ext i j
    simp [diagonalRepeatStar_apply,Matrix.one_apply]
  have hconst : repeatFunctionStar n (constantStar S R J)=constantStar S (D n) L := rfl
  have hPL : star P*constantStar S (D n) L=constantStar S (D n) L*P := by
    change star (repeatFunctionStar n p)*constantStar S (D n) L=_
    rw [← hconst,← map_star,← map_mul,← map_mul,hpJ]
  have h1 : Witt.map (repeatFunctionStar n) w=
      Witt.ofData (constantPairedOneDim P L hP hL hLL hPL) := by
    dsimp only [w]
    rw [Witt.map_ofData]
    congr 1
    unfold constantPairedOneDim
    have hK : star (constantStar S R J)=constantStar S R J := by rw [← map_star,hJ]
    have hKK : constantStar S R J*constantStar S R J=1 := by rw [← map_mul,hJJ]; rfl
    exact oneDim_map (repeatFunctionStar (R:=R) n) p (constantStar S R J) hp hK hKK hpJ
      hP (by rw [hconst,← map_star,hL]) (by rw [hconst,← map_mul,hLL]; rfl) (by rw [hconst]; exact hPL)
  have he := repeatNestedStar_kills n k (b-a) hw
  rw [map_sub,sub_eq_zero] at he
  have ha : Witt.map (repeatNestedStar n) a=
      betaExterior C(S,D n) hδ (Witt.ofData (constantPairedOneDim P L hP hL hLL hPL)) := by
    dsimp only [a]
    rw [repeatNestedStar_betaExterior,h1]
  have hb : Witt.map (repeatNestedStar n) b=
      Witt.map (sphereSwapEquiv (R:=D n)).toNonUnitalStarRingHom (Witt.map (repeatNestedStar n) a) := by
    dsimp only [b]
    rw [← AddMonoidHom.comp_apply,← Witt.map_comp,repeatNestedStar_swap,Witt.map_comp,AddMonoidHom.comp_apply]
  rw [hb,ha] at he
  obtain ⟨y,hy⟩ := beta_preimage_of_integralSwap P L hP hL hLL hPL hδ he
  rw [← h1] at hy
  exact beta_preimage_descends_repeat n k hδ w y hy

theorem oneDimSphereBottCover {δ : ℝ} (hδ : 0<δ) : OneDimSphereBottCover R hδ := by
  rcases subsingleton_or_nontrivial R with h|h
  · let : Subsingleton R := h
    exact oneDimSphereBottCover_subsingleton hδ
  · let : Nontrivial R := h
    exact oneDimSphereBottCover_of_nontrivial hδ

end Novikov.BottIndex

namespace Novikov.BottPeriodicity

variable {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R]
    [StarRing R] [StarModule ℂ R] [ContinuousStar R]

theorem bottMap_surjective {δ : ℝ} (hδ : 0<δ) : Function.Surjective (bottMap R hδ) := by
  let : NormedAlgebra ℝ R := NormedAlgebra.restrictScalars ℝ ℂ R
  let : StarModule ℝ R := ⟨fun r a => by
    change star ((r:ℂ) • a)=(↑(star r):ℂ) • star a
    simp⟩
  apply BottIndex.bottMap_surjective_of_oneDim hδ
  intro d _ _
  let : @ContinuousStar (Matrix d d R) (@UniformSpace.toTopologicalSpace _
      (@PseudoMetricSpace.toUniformSpace _ (@SeminormedRing.toPseudoMetricSpace _
        (@NormedRing.toSeminormedRing _ Matrix.linftyOpNormedRing)))) inferInstance :=
    inferInstanceAs (@ContinuousStar (Matrix d d R) instTopologicalSpaceMatrix inferInstance)
  let : SMulCommClass ℝ ℂ R := ⟨fun r c x => by
    change (r : ℂ) • (c • x) = c • ((r : ℂ) • x)
    exact smul_comm (r : ℂ) c x⟩
  exact BottIndex.oneDimSphereBottCover hδ

theorem bottMap_bijective {δ : ℝ} (hδ : 0<δ) : Function.Bijective (bottMap R hδ) :=
  ⟨bottMap_injective hδ,bottMap_surjective hδ⟩

def bottEquiv {δ : ℝ} (hδ : 0<δ) : RationalWitt R ≃ₗ[ℤ] ReducedSphereWitt R :=
  LinearEquiv.ofBijective (bottMap R hδ) (bottMap_bijective hδ)

@[simp] theorem bottEquiv_apply {δ : ℝ} (hδ : 0<δ) (x : RationalWitt R) :
    bottEquiv hδ x=bottMap R hδ x := rfl

theorem bottPeriodicity : Function.Bijective (bottMap R (δ:=1) zero_lt_one) :=
  bottMap_bijective zero_lt_one

end Novikov.BottPeriodicity
