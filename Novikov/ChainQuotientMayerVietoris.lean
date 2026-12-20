module

public import Novikov.ChainSubmoduleQuotient
public import Mathlib.Algebra.Homology.HomologySequenceLemmas

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex

namespace Novikov

universe u

variable {C : ChainComplex (ModuleCat.{u} ℚ) ℕ}

def chainProduct (A B : ChainComplex (ModuleCat.{u} ℚ) ℕ) : ChainComplex (ModuleCat.{u} ℚ) ℕ :=
  ChainComplex.of (fun n => ModuleCat.of ℚ (A.X n × B.X n))
    (fun n => ModuleCat.ofHom ((A.d (n+1) n).hom.prodMap (B.d (n+1) n).hom)) (by
      intro n
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro c
      apply Prod.ext
      · exact ConcreteCategory.congr_hom (A.d_comp_d (n+2) (n+1) n) c.1
      · exact ConcreteCategory.congr_hom (B.d_comp_d (n+2) (n+1) n) c.2)

@[simp] lemma chainProduct_d (A B : ChainComplex (ModuleCat.{u} ℚ) ℕ) (n : ℕ) :
    (chainProduct A B).d (n+1) n = ModuleCat.ofHom ((A.d (n+1) n).hom.prodMap (B.d (n+1) n).hom) := by simp [chainProduct]

def chainProductLift {A B D : ChainComplex (ModuleCat.{u} ℚ) ℕ} (f : D ⟶ A) (g : D ⟶ B) : D ⟶ chainProduct A B :=
  ChainComplex.ofHom (fun n => ModuleCat.ofHom ((f.f n).hom.prod (g.f n).hom)) (by
    intro n
    rw [chainProduct_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro c
    exact Prod.ext (ConcreteCategory.congr_hom (f.comm (n+1) n) c) (ConcreteCategory.congr_hom (g.comm (n+1) n) c))

def chainProductDesc {A B D : ChainComplex (ModuleCat.{u} ℚ) ℕ} (f : A ⟶ D) (g : B ⟶ D) : chainProduct A B ⟶ D :=
  ChainComplex.ofHom (fun n => ModuleCat.ofHom ((f.f n).hom.coprod (g.f n).hom)) (by
    intro n
    rw [chainProduct_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro c
    change D.d (n+1) n (f.f (n+1) c.1 + g.f (n+1) c.2) = f.f n (A.d (n+1) n c.1) + g.f n (B.d (n+1) n c.2)
    rw [map_add]
    exact congrArg₂ (· + ·) (ConcreteCategory.congr_hom (f.comm (n+1) n) c.1) (ConcreteCategory.congr_hom (g.comm (n+1) n) c.2))

def ChainSubmodule.quotientInterChainMap (P Q : ChainSubmodule C) :
    (P.inf Q).quotientComplex ⟶ chainProduct P.quotientComplex Q.quotientComplex :=
  chainProductLift ((P.inf Q).quotientMap P fun _ => inf_le_left) ((P.inf Q).quotientMap Q fun _ => inf_le_right)

def ChainSubmodule.quotientUnionChainMap (P Q : ChainSubmodule C) :
    chainProduct P.quotientComplex Q.quotientComplex ⟶ (P.sup Q).quotientComplex :=
  chainProductDesc (P.quotientMap (P.sup Q) fun _ => le_sup_left) (-(Q.quotientMap (P.sup Q) fun _ => le_sup_right))

lemma ChainSubmodule.quotientInterUnion_zero (P Q : ChainSubmodule C) :
    P.quotientInterChainMap Q ≫ P.quotientUnionChainMap Q = 0 := by
  ext n : 1
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro c
  change (quotientPairToUnion (P.degree n) (Q.degree n)) (quotientInterToPair (P.degree n) (Q.degree n) c) = 0
  exact (quotientInterPairUnion_exact _ _).apply_apply_eq_zero c

def ChainSubmodule.quotientMayerVietoris (P Q : ChainSubmodule C) : ShortComplex (ChainComplex (ModuleCat.{u} ℚ) ℕ) :=
  ShortComplex.mk (P.quotientInterChainMap Q) (P.quotientUnionChainMap Q) (P.quotientInterUnion_zero Q)

set_option backward.isDefEq.respectTransparency false in
theorem ChainSubmodule.quotientMayerVietoris_shortExact (P Q : ChainSubmodule C) : (P.quotientMayerVietoris Q).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro n
  refine { exact := ?_, mono_f := ?_, epi_g := ?_ }
  · rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
    exact quotientInterPairUnion_exact _ _
  · exact (ModuleCat.mono_iff_injective _).mpr (quotientInterToPair_injective _ _)
  · exact (ModuleCat.epi_iff_surjective _).mpr (quotientPairToUnion_surjective _ _)

def ChainSubmodule.quotientShortMap (P Q : ChainSubmodule C) (h : ∀ n, P.degree n ≤ Q.degree n) :
    P.quotientShortComplex ⟶ Q.quotientShortComplex where
  τ₁ := P.subcomplexMap Q h
  τ₂ := 𝟙 C
  τ₃ := P.quotientMap Q h
  comm₁₂ := by simp [quotientShortComplex,subcomplexMap_inclusion]
  comm₂₃ := by simp [quotientShortComplex,quotientProjection_map]

theorem ChainSubmodule.quotientMap_quasiIso (P Q : ChainSubmodule C) (h : ∀ n, P.degree n ≤ Q.degree n)
    (hP : QuasiIso (P.subcomplexMap Q h)) : QuasiIso (P.quotientMap Q h) := by
  apply HomologicalComplex.HomologySequence.quasiIso_τ₃ (P.quotientShortMap Q h) P.quotientShortExact Q.quotientShortExact hP
  change QuasiIso (𝟙 C)
  infer_instance

end Novikov
