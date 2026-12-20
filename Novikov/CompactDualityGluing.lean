module

public import Novikov.CompactCapConnecting
public import Novikov.MayerVietorisInclusions
public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.Algebra.FiveLemma

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex TopologicalSpace
open scoped Classical Topology

namespace Novikov

universe u

abbrev CompactDuality {X : TopCat.{u}} {d : ℕ} (z : CompactHomologyClasses X d) : Prop :=
  (∀ p q (h : p+q=d), Function.Bijective (compactSupportCap z p q h)) ∧
  (∀ n, d < n → Subsingleton (rationalHomology X n)) ∧
  (∀ n, d < n → Subsingleton (compactlySupportedCohomology X n))

variable {X : TopCat.{u}} [T2Space X] (U V : Set X) (hU : IsOpen U) (hV : IsOpen V) (hcov : U∪V = Set.univ)

def mvHomologyPairEquiv (n : ℕ) : (rationalHomology (TopCat.of U) n ⊞ rationalHomology (TopCat.of V) n : ModuleCat.{u} ℚ) ≃ₗ[ℚ]
    rationalHomology (TopCat.of U) n × rationalHomology (TopCat.of V) n :=
  (ModuleCat.biprodIsoProd _ _).toLinearEquiv

def capPair {d : ℕ} (z : CompactHomologyClasses X d) (p q : ℕ) (h : p+q=d) :
    (compactlySupportedCohomology (TopCat.of U) q × compactlySupportedCohomology (TopCat.of V) q) →ₗ[ℚ]
      (rationalHomology (TopCat.of U) p ⊞ rationalHomology (TopCat.of V) p : ModuleCat.{u} ℚ) :=
  (mvHomologyPairEquiv U V p).symm.toLinearMap.comp
    ((compactSupportCap (z.restrict U hU) p q h).prodMap (compactSupportCap (z.restrict V hV) p q h))

lemma capPair_bijective {d : ℕ} (z : CompactHomologyClasses X d) (p q : ℕ) (h : p+q=d)
    (h₁ : Function.Bijective (compactSupportCap (z.restrict U hU) p q h))
    (h₂ : Function.Bijective (compactSupportCap (z.restrict V hV) p q h)) : Function.Bijective (capPair U V hU hV z p q h) :=
  (mvHomologyPairEquiv U V p).symm.bijective.comp (h₁.prodMap h₂)

set_option backward.isDefEq.respectTransparency false in
omit [T2Space X] in
lemma mvHomologyFirst_exact (n : ℕ) : Function.Exact (mayerVietorisConnecting U V hU hV hcov n).hom (mayerVietorisFirst U V n).hom :=
  (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp (mayerVietorisHomologyExactFirst U V hU hV hcov n)

set_option backward.isDefEq.respectTransparency false in
omit [T2Space X] in
lemma mvHomologySecond_exact (n : ℕ) : Function.Exact (mayerVietorisFirst U V n).hom (mayerVietorisSecond U V hU hV hcov n).hom :=
  (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp (mayerVietorisHomologyExactSecond U V hU hV hcov n)

set_option backward.isDefEq.respectTransparency false in
omit [T2Space X] in
lemma mvHomologyThird_exact (n : ℕ) : Function.Exact (mayerVietorisSecond U V hU hV hcov (n+1)).hom (mayerVietorisConnecting U V hU hV hcov n).hom :=
  (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp (mayerVietorisHomologyExactThird U V hU hV hcov n)

omit [T2Space X] in
lemma mvHomologySecond_zero_surj : Function.Surjective (mayerVietorisSecond U V hU hV hcov 0).hom :=
  (ModuleCat.epi_iff_surjective _).mp (mayerVietorisSecond_zero_epi U V hU hV hcov)

lemma subsingleton_second_of_exact {A B C : Type*} [Zero A] [Zero B] [Zero C] {f : A → B} {g : B → C}
    (h : Function.Exact f g) [Subsingleton A] [Subsingleton C] : Subsingleton B := by
  refine ⟨fun x y => ?_⟩
  obtain ⟨a,ha⟩ := (h x).mp (Subsingleton.elim _ 0)
  obtain ⟨b,hb⟩ := (h y).mp (Subsingleton.elim _ 0)
  rw [←ha,←hb,Subsingleton.elim a b]

set_option backward.isDefEq.respectTransparency false in
include hcov in
lemma compactDualityGluing_homology_above {d : ℕ} (z : CompactHomologyClasses X d)
    (hU' : CompactDuality (z.restrict U hU)) (hV' : CompactDuality (z.restrict V hV))
    (hW' : CompactDuality (z.restrict (U∩V) (hU.inter hV)))
    (hfirst : ∀ p q (h : p+q=d) (a : compactlySupportedCohomology (TopCat.of (U∩V : Set X)) q),
      mayerVietorisFirst U V p (compactSupportCap (z.restrict (U∩V) (hU.inter hV)) p q h a) =
        capPair U V hU hV z p q h (compactCohomologyMVFirst U V hU hV q a))
    (n : ℕ) (hn : d < n) : Subsingleton (rationalHomology X n) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  have hn₁ := hU'.2.1 (n+1) hn
  have hn₂ := hV'.2.1 (n+1) hn
  have hpair : Subsingleton (rationalHomology (TopCat.of U) (n+1) ⊞ rationalHomology (TopCat.of V) (n+1) : ModuleCat.{u} ℚ) :=
    (mvHomologyPairEquiv U V (n+1)).injective.subsingleton
  by_cases hd : d < n
  · let := hW'.2.1 n hd
    exact subsingleton_second_of_exact (mvHomologyThird_exact U V hU hV hcov n)
  · have hd' : d=n := by omega
    subst d
    have htop : Function.Injective (mayerVietorisFirst U V n).hom := by
      intro x y hxy
      obtain ⟨a,rfl⟩ := (hW'.1 n 0 (Nat.add_zero n)).2 x
      obtain ⟨b,rfl⟩ := (hW'.1 n 0 (Nat.add_zero n)).2 y
      change mayerVietorisFirst U V n _ = mayerVietorisFirst U V n _ at hxy
      rw [hfirst,hfirst] at hxy
      have h₁ := capPair_bijective U V hU hV z n 0 (Nat.add_zero n) (hU'.1 n 0 (Nat.add_zero n)) (hV'.1 n 0 (Nat.add_zero n))
      rw [compactCohomologyMV_mono₀ U V hU hV (h₁.1 hxy)]
    have hzero : ∀ a, (mayerVietorisConnecting U V hU hV hcov n).hom a = 0 := by
      intro a
      apply htop
      rw [map_zero]
      exact (mvHomologyFirst_exact U V hU hV hcov n).apply_apply_eq_zero a
    refine ⟨fun a b => ?_⟩
    obtain ⟨x,hx⟩ := (mvHomologyThird_exact U V hU hV hcov n a).mp (hzero a)
    obtain ⟨y,hy⟩ := (mvHomologyThird_exact U V hU hV hcov n b).mp (hzero b)
    rw [←hx,←hy,Subsingleton.elim x y]

include hcov in
lemma compactDualityGluing_cohomology_above {d : ℕ} (z : CompactHomologyClasses X d)
    (hU' : CompactDuality (z.restrict U hU)) (hV' : CompactDuality (z.restrict V hV))
    (hW' : CompactDuality (z.restrict (U∩V) (hU.inter hV))) (n : ℕ) (hn : d < n) :
    Subsingleton (compactlySupportedCohomology X n) := by
  let := hU'.2.2 n hn
  let := hV'.2.2 n hn
  let := hW'.2.2 (n+1) (by omega : d < n+1)
  exact subsingleton_second_of_exact (compactCohomologyMV_exact₃ U V hU hV hcov n)

lemma nonzero_smul_linearMap_bijective {P Q : Type*} [AddCommGroup P] [Module ℚ P] [AddCommGroup Q] [Module ℚ Q]
    (f : P →ₗ[ℚ] Q) (s : ℚ) (hs : s ≠ 0) (hf : Function.Bijective f) : Function.Bijective (s • f) := by
  refine ⟨?_,?_⟩
  · intro a b h
    apply hf.1
    exact (smul_right_injective Q hs) h
  · intro b
    obtain ⟨a,ha⟩ := hf.2 (s⁻¹ • b)
    exact ⟨a,by change s • f a = b; rw [ha,smul_smul,mul_inv_cancel₀ hs,one_smul]⟩

set_option backward.isDefEq.respectTransparency false in
theorem compactDualityGluing_cap_succ {d : ℕ} (z : CompactHomologyClasses X d)
    (hU' : CompactDuality (z.restrict U hU)) (hV' : CompactDuality (z.restrict V hV))
    (hW' : CompactDuality (z.restrict (U∩V) (hU.inter hV)))
    (hfirst : ∀ p q (h : p+q=d) (a : compactlySupportedCohomology (TopCat.of (U∩V : Set X)) q),
      mayerVietorisFirst U V p (compactSupportCap (z.restrict (U∩V) (hU.inter hV)) p q h a) =
        capPair U V hU hV z p q h (compactCohomologyMVFirst U V hU hV q a))
    (hsecond : ∀ p q (h : p+q=d) (a : compactlySupportedCohomology (TopCat.of U) q × compactlySupportedCohomology (TopCat.of V) q),
      mayerVietorisSecond U V hU hV hcov p (capPair U V hU hV z p q h a) =
        compactSupportCap z p q h (compactCohomologyMVSecond U V hU hV hcov q a))
    (p q : ℕ) (h : p+1+q=d) : Function.Bijective (compactSupportCap z (p+1) q h) := by
  subst d
  let s : ℚ := -((-1 : ℚ)^p)
  let i₁ := compactSupportCap (z.restrict (U∩V) (hU.inter hV)) (p+1) q rfl
  let i₂ := capPair U V hU hV z (p+1) q rfl
  let i₃ := compactSupportCap z (p+1) q rfl
  let i₄ := compactSupportCap (z.restrict (U∩V) (hU.inter hV)) p (q+1) (by omega)
  let i₅ := capPair U V hU hV z p (q+1) (by omega)
  let f₁ := compactCohomologyMVFirst U V hU hV q
  let f₂ := compactCohomologyMVSecond U V hU hV hcov q
  let f₃ := compactCohomologyMVConnecting U V hU hV hcov q
  let f₄ := compactCohomologyMVFirst U V hU hV (q+1)
  let g₁ := (mayerVietorisFirst U V (p+1)).hom
  let g₂ := (mayerVietorisSecond U V hU hV hcov (p+1)).hom
  let g₃ := (mayerVietorisConnecting U V hU hV hcov p).hom
  let g₄ := (mayerVietorisFirst U V p).hom
  have hc₁ : g₁.comp i₁ = i₂.comp f₁ := LinearMap.ext (hfirst (p+1) q rfl)
  have hc₂ : g₂.comp i₂ = i₃.comp f₂ := LinearMap.ext (hsecond (p+1) q rfl)
  have hc₃ : g₃.comp i₃ = (s • i₄).comp f₃ := by
    apply LinearMap.ext
    intro a
    have he := compactCapConnecting_at U V hU hV hcov p q (p+1+q) (by omega) z a
    change g₃ (i₃ a) = s • i₄ (f₃ a)
    change _ = (-((-1 : ℚ)^p)) • i₄ (f₃ a)
    rw [neg_smul]
    exact he
  have hc₄ : g₄.comp (s • i₄) = (s • i₅).comp f₄ := by
    apply LinearMap.ext
    intro a
    change g₄ (s • i₄ a) = s • i₅ (f₄ a)
    rw [map_smul]
    exact congrArg (s • ·) (hfirst p (q+1) (by omega) a)
  have hi₁ := (hW'.1 (p+1) q rfl).2
  have hi₂ := capPair_bijective U V hU hV z (p+1) q rfl (hU'.1 (p+1) q rfl) (hV'.1 (p+1) q rfl)
  have hs : s ≠ 0 := neg_ne_zero.mpr (pow_ne_zero _ (by norm_num))
  have hi₄ := nonzero_smul_linearMap_bijective i₄ s hs (hW'.1 p (q+1) (by omega))
  have hi₅ := (nonzero_smul_linearMap_bijective i₅ s hs (capPair_bijective U V hU hV z p (q+1) (by omega)
    (hU'.1 p (q+1) (by omega)) (hV'.1 p (q+1) (by omega)))).1
  exact LinearMap.bijective_of_surjective_of_bijective_of_bijective_of_injective f₁ f₂ f₃ f₄ g₁ g₂ g₃ g₄ i₁ i₂ i₃ (s • i₄) (s • i₅)
    hc₁ hc₂ hc₃ hc₄ (compactCohomologyMV_exact₂ U V hU hV hcov q) (compactCohomologyMV_exact₃ U V hU hV hcov q)
    (compactCohomologyMV_exact₁ U V hU hV hcov q) (mvHomologySecond_exact U V hU hV hcov (p+1))
    (mvHomologyThird_exact U V hU hV hcov p) (mvHomologyFirst_exact U V hU hV hcov p) hi₁ hi₂ hi₄ hi₅

set_option backward.isDefEq.respectTransparency false in
theorem compactDualityGluing_cap_zero {d : ℕ} (z : CompactHomologyClasses X d)
    (hU' : CompactDuality (z.restrict U hU)) (hV' : CompactDuality (z.restrict V hV))
    (hW' : CompactDuality (z.restrict (U∩V) (hU.inter hV)))
    (hfirst : ∀ p q (h : p+q=d) (a : compactlySupportedCohomology (TopCat.of (U∩V : Set X)) q),
      mayerVietorisFirst U V p (compactSupportCap (z.restrict (U∩V) (hU.inter hV)) p q h a) =
        capPair U V hU hV z p q h (compactCohomologyMVFirst U V hU hV q a))
    (hsecond : ∀ p q (h : p+q=d) (a : compactlySupportedCohomology (TopCat.of U) q × compactlySupportedCohomology (TopCat.of V) q),
      mayerVietorisSecond U V hU hV hcov p (capPair U V hU hV z p q h a) =
        compactSupportCap z p q h (compactCohomologyMVSecond U V hU hV hcov q a)) :
    Function.Bijective (compactSupportCap z 0 d (Nat.zero_add d)) := by
  let i₁ := compactSupportCap (z.restrict (U∩V) (hU.inter hV)) 0 d (Nat.zero_add d)
  let i₂ := capPair U V hU hV z 0 d (Nat.zero_add d)
  let i₃ := compactSupportCap z 0 d (Nat.zero_add d)
  let f₁ := compactCohomologyMVFirst U V hU hV d
  let f₂ := compactCohomologyMVSecond U V hU hV hcov d
  let g₁ := (mayerVietorisFirst U V 0).hom
  let g₂ := (mayerVietorisSecond U V hU hV hcov 0).hom
  have hc₁ : g₁.comp i₁ = i₂.comp f₁ := LinearMap.ext (hfirst 0 d (Nat.zero_add d))
  have hc₂ : g₂.comp i₂ = i₃.comp f₂ := LinearMap.ext (hsecond 0 d (Nat.zero_add d))
  have hf₂ : Function.Surjective f₂ := by
    intro a
    exact (compactCohomologyMV_exact₃ U V hU hV hcov d a).mp
      (@Subsingleton.elim _ (hW'.2.2 (d+1) (Nat.lt_succ_self d)) _ 0)
  exact LinearMap.bijective_of_surjective_of_bijective_of_right_exact f₁ f₂ g₁ g₂ i₁ i₂ i₃ hc₁ hc₂
    (compactCohomologyMV_exact₂ U V hU hV hcov d) (mvHomologySecond_exact U V hU hV hcov 0)
    (hW'.1 0 d (Nat.zero_add d)).2 (capPair_bijective U V hU hV z 0 d (Nat.zero_add d) (hU'.1 0 d (Nat.zero_add d))
      (hV'.1 0 d (Nat.zero_add d))) hf₂ (mvHomologySecond_zero_surj U V hU hV hcov)

theorem compactDualityGluing_of_squares {d : ℕ} (z : CompactHomologyClasses X d)
    (hU' : CompactDuality (z.restrict U hU)) (hV' : CompactDuality (z.restrict V hV))
    (hW' : CompactDuality (z.restrict (U∩V) (hU.inter hV)))
    (hfirst : ∀ p q (h : p+q=d) (a : compactlySupportedCohomology (TopCat.of (U∩V : Set X)) q),
      mayerVietorisFirst U V p (compactSupportCap (z.restrict (U∩V) (hU.inter hV)) p q h a) =
        capPair U V hU hV z p q h (compactCohomologyMVFirst U V hU hV q a))
    (hsecond : ∀ p q (h : p+q=d) (a : compactlySupportedCohomology (TopCat.of U) q × compactlySupportedCohomology (TopCat.of V) q),
      mayerVietorisSecond U V hU hV hcov p (capPair U V hU hV z p q h a) =
        compactSupportCap z p q h (compactCohomologyMVSecond U V hU hV hcov q a)) :
    CompactDuality z := by
  refine ⟨?_,compactDualityGluing_homology_above U V hU hV hcov z hU' hV' hW' hfirst,
    compactDualityGluing_cohomology_above U V hU hV hcov z hU' hV' hW'⟩
  intro p q h
  cases p with
  | zero =>
    have he : q=d := by omega
    subst q
    exact compactDualityGluing_cap_zero U V hU hV hcov z hU' hV' hW' hfirst hsecond
  | succ p => exact compactDualityGluing_cap_succ U V hU hV hcov z hU' hV' hW' hfirst hsecond p q h

end Novikov
