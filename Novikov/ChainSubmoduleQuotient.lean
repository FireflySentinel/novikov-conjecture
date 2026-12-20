module

public import Novikov.QuotientMayerVietoris
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex

namespace Novikov

universe u

@[ext] structure ChainSubmodule (C : ChainComplex (ModuleCat.{u} ℚ) ℕ) where
  degree : (n : ℕ) → Submodule ℚ (C.X n)
  boundary_mem : ∀ n c, c ∈ degree (n+1) → C.d (n+1) n c ∈ degree n

variable {C : ChainComplex (ModuleCat.{u} ℚ) ℕ}

def ChainSubmodule.inf (P Q : ChainSubmodule C) : ChainSubmodule C where
  degree n := P.degree n ⊓ Q.degree n
  boundary_mem n c hc := ⟨P.boundary_mem n c hc.1,Q.boundary_mem n c hc.2⟩

def ChainSubmodule.sup (P Q : ChainSubmodule C) : ChainSubmodule C where
  degree n := P.degree n ⊔ Q.degree n
  boundary_mem n c hc := by
    obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp hc
    rw [map_add]
    exact Submodule.mem_sup.mpr ⟨_,P.boundary_mem n x hx,_,Q.boundary_mem n y hy,rfl⟩

def ChainSubmodule.quotientBoundary (P : ChainSubmodule C) (n : ℕ) :
    C.X (n+1) ⧸ P.degree (n+1) →ₗ[ℚ] C.X n ⧸ P.degree n :=
  (P.degree (n+1)).mapQ (P.degree n) (C.d (n+1) n).hom (P.boundary_mem n)

def ChainSubmodule.quotientComplex (P : ChainSubmodule C) : ChainComplex (ModuleCat.{u} ℚ) ℕ :=
  ChainComplex.of (fun n => ModuleCat.of ℚ (C.X n ⧸ P.degree n))
    (fun n => ModuleCat.ofHom (P.quotientBoundary n)) (by
      intro n
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro z
      obtain ⟨c,rfl⟩ := Submodule.Quotient.mk_surjective _ z
      change (P.degree n).mkQ (C.d (n+1) n (C.d (n+2) (n+1) c)) = 0
      have h : C.d (n+1) n (C.d (n+2) (n+1) c) = 0 := ConcreteCategory.congr_hom (C.d_comp_d (n+2) (n+1) n) c
      rw [h,map_zero])

@[simp] lemma ChainSubmodule.quotientComplex_d (P : ChainSubmodule C) (n : ℕ) :
    P.quotientComplex.d (n+1) n = ModuleCat.ofHom (P.quotientBoundary n) := by simp [quotientComplex]

def ChainSubmodule.quotientProjection (P : ChainSubmodule C) : C ⟶ P.quotientComplex :=
  ChainComplex.ofHom (fun n => ModuleCat.ofHom (P.degree n).mkQ) (by
    intro n
    rw [P.quotientComplex_d]
    rfl)

def ChainSubmodule.quotientMap (P Q : ChainSubmodule C) (h : ∀ n, P.degree n ≤ Q.degree n) : P.quotientComplex ⟶ Q.quotientComplex :=
  ChainComplex.ofHom (fun n => ModuleCat.ofHom (submoduleQuotientInclusion _ _ (h n))) (by
    intro n
    rw [P.quotientComplex_d,Q.quotientComplex_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    obtain ⟨c,rfl⟩ := Submodule.Quotient.mk_surjective (P.degree (n+1)) z
    rfl)

lemma ChainSubmodule.quotientProjection_map (P Q : ChainSubmodule C) (h : ∀ n, P.degree n ≤ Q.degree n) :
    P.quotientProjection ≫ P.quotientMap Q h = Q.quotientProjection := by
  ext n : 1
  rfl

def ChainSubmodule.subcomplexBoundary (P : ChainSubmodule C) (n : ℕ) : P.degree (n+1) →ₗ[ℚ] P.degree n :=
  (C.d (n+1) n).hom.restrict (P.boundary_mem n)

def ChainSubmodule.subcomplex (P : ChainSubmodule C) : ChainComplex (ModuleCat.{u} ℚ) ℕ :=
  ChainComplex.of (fun n => ModuleCat.of ℚ (P.degree n))
    (fun n => ModuleCat.ofHom (P.subcomplexBoundary n)) (by
      intro n
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro c
      apply Subtype.ext
      exact ConcreteCategory.congr_hom (C.d_comp_d (n+2) (n+1) n) c.1)

@[simp] lemma ChainSubmodule.subcomplex_d (P : ChainSubmodule C) (n : ℕ) :
    P.subcomplex.d (n+1) n = ModuleCat.ofHom (P.subcomplexBoundary n) := by simp [subcomplex]

def ChainSubmodule.subcomplexInclusion (P : ChainSubmodule C) : P.subcomplex ⟶ C :=
  ChainComplex.ofHom (fun n => ModuleCat.ofHom (P.degree n).subtype) (by
    intro n
    rw [P.subcomplex_d]
    rfl)

def ChainSubmodule.subcomplexMap (P Q : ChainSubmodule C) (h : ∀ n, P.degree n ≤ Q.degree n) : P.subcomplex ⟶ Q.subcomplex :=
  ChainComplex.ofHom (fun n => ModuleCat.ofHom (Submodule.inclusion (h n))) (by
    intro n
    rw [P.subcomplex_d,Q.subcomplex_d]
    rfl)

lemma ChainSubmodule.subcomplexMap_inclusion (P Q : ChainSubmodule C) (h : ∀ n, P.degree n ≤ Q.degree n) :
    P.subcomplexMap Q h ≫ Q.subcomplexInclusion = P.subcomplexInclusion := by
  ext n : 1
  rfl

def ChainSubmodule.quotientShortComplex (P : ChainSubmodule C) : ShortComplex (ChainComplex (ModuleCat.{u} ℚ) ℕ) :=
  ShortComplex.mk P.subcomplexInclusion P.quotientProjection (by
    ext n : 1
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    exact fun c => (Submodule.Quotient.mk_eq_zero _).mpr c.2)

set_option backward.isDefEq.respectTransparency false in
theorem ChainSubmodule.quotientShortExact (P : ChainSubmodule C) : P.quotientShortComplex.ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro n
  refine { exact := ?_, mono_f := ?_, epi_g := ?_ }
  · rw [ShortComplex.moduleCat_exact_iff_range_eq_ker]
    change LinearMap.range (P.degree n).subtype = LinearMap.ker (P.degree n).mkQ
    rw [Submodule.range_subtype,Submodule.ker_mkQ]
  · exact (ModuleCat.mono_iff_injective _).mpr Subtype.val_injective
  · exact (ModuleCat.epi_iff_surjective _).mpr (Submodule.mkQ_surjective _)

end Novikov
