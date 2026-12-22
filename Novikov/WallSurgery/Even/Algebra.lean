module

public import Novikov.WhiteheadGroup.BassHellerSwan
public import Mathlib.Algebra.Category.ModuleCat.ProjectiveDimension
public import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt

@[expose] public section

noncomputable section

open CategoryTheory Abelian Function LinearMap

namespace Novikov.WallSurgery.Even

open Novikov.WhiteheadGroup

universe w

variable {R : Type} [CommRing R]

theorem shortExact_of_exact {A B C : Type w} [AddCommGroup A] [Module R A] [AddCommGroup B]
    [Module R B] [AddCommGroup C] [Module R C] (f : A →ₗ[R] B) (g : B →ₗ[R] C) (hf : Injective f)
    (hg : Surjective g) (h : Function.Exact f g) :
    ∃ hw : ModuleCat.ofHom f ≫ ModuleCat.ofHom g = 0,
      (ShortComplex.mk (ModuleCat.ofHom f) (ModuleCat.ofHom g) hw).ShortExact := by
  have hw : ModuleCat.ofHom f ≫ ModuleCat.ofHom g = 0 :=
    ModuleCat.hom_ext (LinearMap.ext fun x => h.apply_apply_eq_zero x)
  refine ⟨hw, ?_⟩
  exact
    { exact := (ShortComplex.moduleCat_exact_iff _).2 fun x hx => (h x).1 hx
      mono_f := (ModuleCat.mono_iff_injective _).2 hf
      epi_g := (ModuleCat.epi_iff_surjective _).2 hg }

theorem ext_pi_eq_zero (M : ModuleCat.{w} R) (n m : ℕ)
    (h : ∀ x : Ext M (ModuleCat.of R (ULift.{w} R)) n, x = 0)
    (x : Ext M (ModuleCat.of R (Fin m → ULift.{w} R)) n) : x = 0 := by
  have hid : 𝟙 (ModuleCat.of R (Fin m → ULift.{w} R)) = ∑ j : Fin m,
      ModuleCat.ofHom (LinearMap.proj (R := R) (φ := fun _ => ULift.{w} R) j) ≫
        ModuleCat.ofHom (LinearMap.single R (fun _ => ULift.{w} R) j) := by
    refine ModuleCat.hom_ext (LinearMap.ext fun v => ?_)
    rw [ModuleCat.hom_sum, LinearMap.sum_apply]
    exact (Finset.univ_sum_single v).symm
  calc x = x.comp (Ext.mk₀ (𝟙 _)) (add_zero n) := (Ext.comp_mk₀_id x).symm
    _ = 0 := by
      rw [hid, Ext.mk₀_sum, Ext.comp_sum]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [← Ext.mk₀_comp_mk₀, ← Ext.comp_assoc_of_third_deg_zero,
        h (x.comp (Ext.mk₀ _) (add_zero n)), Ext.zero_comp]

theorem projective_of_ext_eq_zero [IsNoetherianRing R] {N : ℕ} (hgd : GlobalDimensionLT R N)
    (M : Type w) [AddCommGroup M] [Module R M] [Module.Finite R M]
    (h : ∀ i, 1 ≤ i → ∀ x : Ext (ModuleCat.of R M) (ModuleCat.of R (ULift.{w} R)) i, x = 0) :
    Module.Projective R M := by
  have htop : ∀ i, N ≤ i → ∀ (Q : ModuleCat.{w} R) (x : Ext (ModuleCat.of R M) Q i), x = 0 := by
    obtain ⟨m, f, hf⟩ := Module.Finite.exists_fin' R M
    have e : ((Fin m → R) ⧸ ker f) ≃ₗ[R] M := f.quotKerEquivOfSurjective hf
    cases N with
    | zero =>
      have : HasProjectiveDimensionLT (ModuleCat.of R ((Fin m → R) ⧸ ker f)) 0 := hgd _
      have h0 := ModuleCat.isZero_iff_subsingleton.1
        ((hasProjectiveDimensionLT_zero_iff_isZero _).1 this)
      have : Subsingleton M := e.symm.injective.subsingleton
      intro i _ Q x
      have : Projective (ModuleCat.of R M) :=
        (ModuleCat.isZero_of_subsingleton (ModuleCat.of R M)).projective
      cases i with
      | zero =>
        have hz : Ext.mk₀ (𝟙 (ModuleCat.of R M)) = 0 := by
          rw [(ModuleCat.isZero_of_subsingleton (ModuleCat.of R M)).eq_of_src (𝟙 _) 0,
            Ext.mk₀_zero]
        rw [← Ext.mk₀_id_comp x, hz, Ext.zero_comp]
      | succ i => exact Ext.eq_zero_of_projective x
    | succ N =>
      have : HasProjectiveDimensionLE (ModuleCat.of R ((Fin m → R) ⧸ ker f)) N := hgd _
      have : HasProjectiveDimensionLE (ModuleCat.of R M) N :=
        ModuleCat.hasProjectiveDimensionLE_of_linearEquiv
          (M := ModuleCat.of R ((Fin m → R) ⧸ ker f)) (N := ModuleCat.of R M) e N
      intro i hi Q x
      exact x.eq_zero_of_hasProjectiveDimensionLT (N + 1) hi
  have hfin : ∀ (Q : Type w) [AddCommGroup Q] [Module R Q] [Module.Finite R Q],
      ∃ (m : ℕ) (f : (Fin m → ULift.{w} R) →ₗ[R] Q), Surjective f ∧ Module.Finite R (ker f) := by
    intro Q _ _ _
    obtain ⟨m, f, hf⟩ := Module.Finite.exists_fin' R Q
    let e : (Fin m → ULift.{w} R) ≃ₗ[R] (Fin m → R) :=
      LinearEquiv.piCongrRight fun _ => ULift.moduleEquiv
    refine ⟨m, f ∘ₗ e.toLinearMap, hf.comp e.surjective, ?_⟩
    exact Module.Finite.of_injective (ker (f ∘ₗ e.toLinearMap)).subtype
      (Submodule.injective_subtype _)
  have hstep : ∀ d i, 1 ≤ i → N ≤ i + d → ∀ (Q : Type w) [AddCommGroup Q] [Module R Q]
      [Module.Finite R Q] (x : Ext (ModuleCat.of R M) (ModuleCat.of R Q) i), x = 0 := by
    intro d
    induction d with
    | zero => exact fun i _ hi Q _ _ _ x => htop i (by omega) _ x
    | succ d ih =>
      intro i hi hN Q _ _ _ x
      obtain ⟨m, f, hf, hk⟩ := hfin Q
      obtain ⟨hw, hS⟩ := shortExact_of_exact (ker f).subtype f (Submodule.injective_subtype _) hf
        (LinearMap.exact_subtype_ker_map f)
      obtain ⟨y, hy⟩ := Ext.covariant_sequence_exact₃ (ModuleCat.of R M) hS (n₀ := i) x
        (n₁ := i + 1) rfl (ih (i + 1) (by omega) (by omega) (ker f) _)
      have hy0 : y = 0 := ext_pi_eq_zero (ModuleCat.of R M) i m (h i hi) y
      rw [← hy, hy0, Ext.zero_comp]
  obtain ⟨m, f, hf, hk⟩ := hfin M
  obtain ⟨hw, hS⟩ := shortExact_of_exact (ker f).subtype f (Submodule.injective_subtype _) hf
    (LinearMap.exact_subtype_ker_map f)
  have hc : hS.extClass = 0 := hstep N 1 le_rfl (by omega) (ker f) _
  obtain ⟨y, hy⟩ := Ext.covariant_sequence_exact₃ (ModuleCat.of R M) hS (n₀ := 0)
    (Ext.mk₀ (𝟙 (ModuleCat.of R M))) (n₁ := 1) rfl (by rw [hc, Ext.comp_zero])
  obtain ⟨s, rfl⟩ := (Ext.mk₀_bijective _ _).2 y
  rw [Ext.mk₀_comp_mk₀] at hy
  have hs := (Ext.mk₀_bijective _ _).1 hy
  exact Module.Projective.of_split s.hom f (congrArg ModuleCat.Hom.hom hs)

section Complex

variable {C : ℕ → Type w} [∀ i, AddCommGroup (C i)] [∀ i, Module R (C i)]
  (d : ∀ i, C (i + 1) →ₗ[R] C i)

def chainCycles : ∀ i, Submodule R (C i)
  | 0 => ⊤
  | i + 1 => ker (d i)

abbrev chainHomology (i : ℕ) :=
  chainCycles d i ⧸ (LinearMap.range (d i)).comap (chainCycles d i).subtype

theorem range_le_chainCycles (hd : ∀ i, d i ∘ₗ d (i + 1) = 0) :
    ∀ i, LinearMap.range (d i) ≤ chainCycles d i
  | 0 => le_top
  | i + 1 => range_le_ker_iff.2 (hd i)

theorem projective_chainCycles [∀ i, Module.Projective R (C i)]
    (hd : ∀ i, d i ∘ₗ d (i + 1) = 0) {r : ℕ}
    (hr : ∀ i < r, chainCycles d i ≤ LinearMap.range (d i)) :
    ∀ i ≤ r, Module.Projective R (chainCycles d i) := by
  intro i
  induction i with
  | zero =>
    exact fun _ => Module.Projective.of_equiv (Submodule.topEquiv (R := R) (M := C 0)).symm
  | succ i ih =>
    intro hi
    have := ih (by omega)
    set p : C (i + 1) →ₗ[R] chainCycles d i := (d i).codRestrict (chainCycles d i)
      fun x => range_le_chainCycles d hd i (mem_range_self _ x) with hp
    have hps : Surjective p := fun z => by
      obtain ⟨x, hx⟩ := hr i (by omega) z.2
      exact ⟨x, Subtype.ext hx⟩
    obtain ⟨σ, hσ⟩ := Module.projective_lifting_property p LinearMap.id hps
    have hpσ (z : chainCycles d i) : p (σ z) = z := LinearMap.congr_fun hσ z
    refine Module.Projective.of_split (ker (d i)).subtype
      ((LinearMap.id - σ ∘ₗ p).codRestrict (ker (d i)) fun x => ?_)
      (LinearMap.ext fun x => Subtype.ext ?_)
    · change (x : C (i + 1)) - σ (p x) = x
      rw [show p x = 0 from Subtype.ext x.2, map_zero]
      exact sub_zero _
    · change (p (x - σ (p x))).1 = 0
      rw [map_sub, hpσ, sub_self]
      rfl

theorem ext_one_eq_zero_of_extends {A B Q : Type w} [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] [AddCommGroup Q] [Module R Q] [Module.Projective R B]
    (i : A →ₗ[R] B) (g : B →ₗ[R] Q) (hi : Injective i) (hg : Surjective g)
    (h : Function.Exact i g)
    (hext : ∀ f : A →ₗ[R] ULift.{w} R, ∃ f' : B →ₗ[R] ULift.{w} R, f' ∘ₗ i = f)
    (x : Ext (ModuleCat.of R Q) (ModuleCat.of R (ULift.{w} R)) 1) : x = 0 := by
  obtain ⟨hw, hS⟩ := shortExact_of_exact i g hi hg h
  have : Projective (ModuleCat.of R B) :=
    (ModuleCat.of R B).projective_of_categoryTheory_projective
  have hsub := (Ext.one_subsingleton_iff_of_projective (ModuleCat.of R (ULift.{w} R)) _ hS
    this).2 fun y => by
      obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective _ _).2 y
      obtain ⟨f', hf'⟩ := hext f.hom
      refine ⟨Ext.mk₀ (ModuleCat.ofHom f'), ?_⟩
      change (Ext.mk₀ (ModuleCat.ofHom i)).comp (Ext.mk₀ (ModuleCat.ofHom f')) (zero_add 0) = _
      rw [Ext.mk₀_comp_mk₀]
      exact congrArg _ (ModuleCat.hom_ext hf')
  exact @Subsingleton.elim _ hsub x 0

theorem ext_succ_eq_zero_of_shortExact {A B Q : Type w} [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] [AddCommGroup Q] [Module R Q] [Module.Projective R B]
    (i : A →ₗ[R] B) (g : B →ₗ[R] Q) (hi : Injective i) (hg : Surjective g)
    (h : Function.Exact i g) (n : ℕ)
    (hA : ∀ y : Ext (ModuleCat.of R A) (ModuleCat.of R (ULift.{w} R)) (n + 1), y = 0)
    (x : Ext (ModuleCat.of R Q) (ModuleCat.of R (ULift.{w} R)) (n + 1 + 1)) : x = 0 := by
  obtain ⟨hw, hS⟩ := shortExact_of_exact i g hi hg h
  have : Projective (ModuleCat.of R B) :=
    (ModuleCat.of R B).projective_of_categoryTheory_projective
  obtain ⟨y, hy⟩ := Ext.contravariant_sequence_exact₃ hS (ModuleCat.of R (ULift.{w} R))
    (n₀ := n + 1) x (Ext.eq_zero_of_projective _) (n₁ := n + 1 + 1) (by omega)
  rw [← hy, hA y, Ext.comp_zero]

theorem projective_homology_of_dual_exact [IsNoetherianRing R] {N : ℕ}
    (hgd : GlobalDimensionLT R N) [∀ i, Module.Projective R (C i)]
    (hd : ∀ i, d i ∘ₗ d (i + 1) = 0) {r : ℕ}
    (hr : ∀ i ≠ r, chainCycles d i ≤ LinearMap.range (d i))
    [Module.Finite R (chainHomology d r)]
    (hco : ∀ i, r ≤ i → ∀ f : C (i + 1) →ₗ[R] R, f ∘ₗ d (i + 1) = 0 →
      ∃ g : C i →ₗ[R] R, g ∘ₗ d i = f) :
    Module.Projective R (chainHomology d r) := by
  have hco' : ∀ i, r ≤ i → ∀ f : C (i + 1) →ₗ[R] ULift.{w} R, f ∘ₗ d (i + 1) = 0 →
      ∃ g : C i →ₗ[R] ULift.{w} R, g ∘ₗ d i = f := by
    intro i hi f hf
    let u : ULift.{w} R ≃ₗ[R] R := ULift.moduleEquiv
    obtain ⟨g, hg⟩ := hco i hi (u.toLinearMap ∘ₗ f) (by
      rw [LinearMap.comp_assoc, hf, LinearMap.comp_zero])
    refine ⟨u.symm.toLinearMap ∘ₗ g, ?_⟩
    rw [LinearMap.comp_assoc, hg, ← LinearMap.comp_assoc]
    exact LinearMap.ext fun x => u.symm_apply_apply (f x)
  have hrel : ∀ i, r ≤ i → d i ∘ₗ d (i + 1) = 0 := fun i _ => hd i
  have hexact : ∀ i, r ≤ i →
      Function.Exact (LinearMap.range (d (i + 1))).subtype (d i).rangeRestrict := by
    intro i hi x
    refine ⟨fun hx => ?_, ?_⟩
    · have hz : x ∈ chainCycles d (i + 1) := congrArg Subtype.val hx
      exact ⟨⟨x, hr (i + 1) (by omega) hz⟩, rfl⟩
    · rintro ⟨⟨y, z, rfl⟩, rfl⟩
      exact Subtype.ext (LinearMap.congr_fun (hd i) z)
  have hextends : ∀ i, r ≤ i → ∀ f : LinearMap.range (d (i + 1)) →ₗ[R] ULift.{w} R,
      ∃ f' : C (i + 1) →ₗ[R] ULift.{w} R, f' ∘ₗ (LinearMap.range (d (i + 1))).subtype = f := by
    intro i hi f
    obtain ⟨g, hg⟩ := hco' (i + 1) (by omega) (f ∘ₗ (d (i + 1)).rangeRestrict) (by
      refine LinearMap.ext fun x => ?_
      change f ((d (i + 1)).rangeRestrict (d (i + 1 + 1) x)) = 0
      rw [show (d (i + 1)).rangeRestrict (d (i + 1 + 1) x) = 0 from
        Subtype.ext (LinearMap.congr_fun (hd (i + 1)) x), map_zero])
    refine ⟨g, LinearMap.ext fun ⟨y, z, hz⟩ => ?_⟩
    subst hz
    exact LinearMap.congr_fun hg z
  have hB : ∀ n i, r ≤ i → ∀ x : Ext (ModuleCat.of R (LinearMap.range (d i)))
      (ModuleCat.of R (ULift.{w} R)) (n + 1), x = 0 := by
    intro n
    induction n with
    | zero =>
      intro i hi x
      exact ext_one_eq_zero_of_extends (LinearMap.range (d (i + 1))).subtype (d i).rangeRestrict
        (Submodule.injective_subtype _) (surjective_rangeRestrict _) (hexact i hi)
        (hextends i hi) x
    | succ n ih =>
      intro i hi x
      exact ext_succ_eq_zero_of_shortExact (LinearMap.range (d (i + 1))).subtype
        (d i).rangeRestrict
        (Submodule.injective_subtype _) (surjective_rangeRestrict _) (hexact i hi) n
        (ih (i + 1) (by omega)) x
  have : Module.Projective R (chainCycles d r) :=
    projective_chainCycles d hd (fun i hi => hr i (by omega)) r le_rfl
  set ι : LinearMap.range (d r) →ₗ[R] chainCycles d r :=
    Submodule.inclusion (range_le_chainCycles d hd r) with hι
  set q := ((LinearMap.range (d r)).comap (chainCycles d r).subtype).mkQ with hq
  have hιinj : Injective ι := Submodule.inclusion_injective _
  have hιq : Function.Exact ι q := by
    intro x
    refine (Submodule.Quotient.mk_eq_zero _).trans ⟨fun hx => ⟨⟨x.1, hx⟩, Subtype.ext rfl⟩, ?_⟩
    rintro ⟨y, rfl⟩
    exact y.2
  have hH : ∀ i, 1 ≤ i → ∀ x : Ext (ModuleCat.of R (chainHomology d r))
      (ModuleCat.of R (ULift.{w} R)) i, x = 0 := by
    intro i hi x
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hi
    cases n with
    | zero =>
      refine ext_one_eq_zero_of_extends ι q hιinj (Submodule.mkQ_surjective _) hιq (fun f => ?_) x
      obtain ⟨g, hg⟩ := hco' r le_rfl (f ∘ₗ (d r).rangeRestrict) (by
        refine LinearMap.ext fun x => ?_
        change f ((d r).rangeRestrict (d (r + 1) x)) = 0
        rw [show (d r).rangeRestrict (d (r + 1) x) = 0 from
          Subtype.ext (LinearMap.congr_fun (hd r) x), map_zero])
      refine ⟨g ∘ₗ (chainCycles d r).subtype, LinearMap.ext fun ⟨y, z, hz⟩ => ?_⟩
      subst hz
      exact LinearMap.congr_fun hg z
    | succ n =>
      exact ext_succ_eq_zero_of_shortExact ι q hιinj (Submodule.mkQ_surjective _) hιq n
        (hB n r le_rfl) x
  exact projective_of_ext_eq_zero hgd (chainHomology d r) hH

theorem isStablyFree_of_projective_of_finite (hsf : StablyFreeProjectives R) (M : Type w)
    [AddCommGroup M] [Module R M] [Module.Finite R M] [Module.Projective R M] :
    Module.IsStablyFree R M := by
  obtain ⟨m, f, hf⟩ := Module.Finite.exists_fin' R M
  have e : ((Fin m → R) ⧸ ker f) ≃ₗ[R] M := f.quotKerEquivOfSurjective hf
  have : Module.Projective R ((Fin m → R) ⧸ ker f) := Module.Projective.of_equiv e.symm
  have := hsf ((Fin m → R) ⧸ ker f)
  exact Module.IsStablyFree.equiv e

end Complex

end Novikov.WallSurgery.Even
