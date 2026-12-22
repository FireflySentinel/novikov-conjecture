module

public import OAI.CategoryTheory.Thomason.Simplicial.LoopDimensionShift
public import OAI.CategoryTheory.Thomason.Simplicial.SimplicialSpanFactorization
public import OAI.CategoryTheory.Thomason.Simplicial.TruncatedLocalPresentability
public import OAI.CategoryTheory.Thomason.Strict.StrictCompositeListReplacement
public import OAI.CategoryTheory.Thomason.Transfer.FiniteEmptyAttachmentFibers
public import OAI.CategoryTheory.Thomason.Transfer.ThomasonQuillenBridge
public import OAI.CategoryTheory.Thomason.Transfer.WeakFactorizationRecognition
public import Mathlib.CategoryTheory.Localization.LocalizerMorphism
public import Mathlib.SetTheory.Cardinal.NatCard

@[expose] public section

namespace OAI

section

namespace Thomason.Construction.NormalizedSimplexIdentities

open CategoryTheory CategoryTheory.Limits StrictOmegaCategory

variable (h : NormalizedSimplexIdentities) [StrictColimitsInput]

theorem finite_poset_couniversal
    (G : RightGrayInput h) (aw : SimplexComplex.AlexanderWhitneyInput h)
    (s : PublishedPosetSieveInput h)
    (g : PublishedSimplicialGluingInput)
    (kq : KanQuillenPublishedInput.{0})
    {P : Type} [PartialOrder P] [Finite P] (A : Set P) (R : SieveRetraction A) :
    h.CouniversalStreetWeakEquivalence (h.posetMap (subposetInclusion A)) := by
  classical
  have main : ∀ k : ℕ, ∀ {P : Type} [PartialOrder P] [Finite P], Nat.card P ≤ k →
      ∀ (A : Set P) (R : SieveRetraction A),
        h.CouniversalStreetWeakEquivalence (h.posetMap (subposetInclusion A)) := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro P _ _ hcard A R
      by_cases hall : ∀ x, x ∈ A
      · have := h.posetMap_isIso_of_all A hall
        exact h.couniversal_of_isIso kq _
      by_cases hgreat : ∃ x, SieveRetraction.GreatestNew (A := A) x
      · obtain ⟨x, hx⟩ := hgreat
        exact h.greatestNew_couniversal R hx G aw kq
      have hne : Aᶜ.Nonempty := by
        obtain ⟨x, hx⟩ := not_forall.mp hall
        exact ⟨x, hx⟩
      obtain ⟨x, y, _, _, _, hU, hV, hAU, hAV, hcover⟩ := R.finite_two_sieve_cover hne hgreat
      have small (S : Set P) (hAS : A ⊆ S) (z : P) (hz : z ∉ S) :
          h.CouniversalStreetWeakEquivalence (h.posetMap (subposetInclusionWithin A S hAS)) := by
        have hc : Nat.card S < k := (Finite.card_subtype_lt hz).trans_le hcard
        have hw : h.CouniversalStreetWeakEquivalence
            (h.posetMap (subposetInclusion {e : S | e.val ∈ A})) :=
          ih (Nat.card S) hc (P := S) le_rfl {e : S | e.val ∈ A} (R.restrict S hAS)
        rw [← h.restrictedOldIso_fac A S hAS]
        intro X Y a b j hp
        exact h.couniversal_precompose_iso (h.posetMapIso (restrictedOldIso A S hAS)) _
          (fun hp' => hw hp') hp
      exact h.couniversal_of_two_sieve_cover s g kq A
        {e | e ≠ x} {e | e ≠ y} hU hV hAU hAV hcover
        (small _ hAU x (by simp)) (small _ hAV y (by simp))
        (small ({e : P | e ≠ x} ∩ {e : P | e ≠ y})
          (fun _e he => ⟨hAU he, hAV he⟩) x (by simp))
  intro X Y a b j hp
  exact main (Nat.card P) (P := P) le_rfl A R hp

theorem finite_poset_pushout_weakEquivalence
    (G : RightGrayInput h) (aw : SimplexComplex.AlexanderWhitneyInput h)
    (s : PublishedPosetSieveInput h)
    (g : PublishedSimplicialGluingInput)
    (kq : KanQuillenPublishedInput.{0})
    {P : Type} [PartialOrder P] [Finite P] (A : Set P) (R : SieveRetraction A)
    {X Y : StrictOmegaCategory.{0}} {a : h.categorification.obj (nerve A) ⟶ X}
    {b : h.categorification.obj (nerve P) ⟶ Y} {j : X ⟶ Y}
    (hp : IsPushout (h.posetMap (subposetInclusion A)) a b j) : h.streetWeakEquivalences j :=
  h.finite_poset_couniversal G aw s g kq A R hp

end Thomason.Construction.NormalizedSimplexIdentities

end

section

namespace Thomason.Construction

open CategoryTheory CategoryTheory.Limits StrictOmegaCategory

namespace NormalizedSimplexIdentities

variable (h : NormalizedSimplexIdentities) (n : ℕ)

theorem finite_couniversal_precompose_iso {A A' B : Truncated.{0} (n + 1)}
    (e : A' ≅ A) (i : A ⟶ B) (hi : h.FiniteCouniversalStreetWeakEquivalence n i) :
    h.FiniteCouniversalStreetWeakEquivalence n (e.hom ≫ i) := by
  intro X Y a b j hp
  have hp' : IsPushout i (e.inv ≫ a) b j := hp.of_iso e (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (by simp) (by simp) (by simp) (by simp)
  exact hi hp'

theorem finite_couniversal_of_isIso (kq : KanQuillenPublishedInput.{0})
    {A B : Truncated.{0} (n + 1)} (i : A ⟶ B) [IsIso (C := Truncated (n + 1)) i] :
    h.FiniteCouniversalStreetWeakEquivalence n i := by
  intro X Y a b j hp
  have := hp.isIso_inr_of_isIso
  have := kq.weakEquivalences_retracts
  exact realizationWeakEquivalences.of_isIso (h.streetNerve.map ((StrictOmegaCategory.inclusion (n + 1)).map j))

end NormalizedSimplexIdentities

namespace FiniteReflectionInput

variable {n : ℕ} (r : FiniteReflectionInput n)
  (h : NormalizedSimplexIdentities) [StrictColimitsInput]

theorem finite_poset_couniversal
    (G : RightGrayInput h) (t : GrayTruncationInput G)
    (aw : SimplexComplex.AlexanderWhitneyInput h)
    (s : PublishedPosetSieveInput h)
    (g : PublishedSimplicialGluingInput)
    (kq : KanQuillenPublishedInput.{0})
    {P : Type} [PartialOrder P] [Finite P] (A : Set P) (R : SieveRetraction A) :
    h.FiniteCouniversalStreetWeakEquivalence n
      (r.reflect.map (h.posetMap (subposetInclusion A))) := by
  classical
  have main : ∀ k : ℕ, ∀ {P : Type} [PartialOrder P] [Finite P], Nat.card P ≤ k →
      ∀ (A : Set P) (R : SieveRetraction A),
        h.FiniteCouniversalStreetWeakEquivalence n
          (r.reflect.map (h.posetMap (subposetInclusion A))) := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro P _ _ hcard A R
      by_cases hall : ∀ x, x ∈ A
      · have := h.posetMap_isIso_of_all A hall
        exact h.finite_couniversal_of_isIso n kq _
      by_cases hgreat : ∃ x, SieveRetraction.GreatestNew (A := A) x
      · obtain ⟨x, hx⟩ := hgreat
        exact r.greatestNew_couniversal h R hx G t aw kq
      have hne : Aᶜ.Nonempty := by
        obtain ⟨x, hx⟩ := not_forall.mp hall
        exact ⟨x, hx⟩
      obtain ⟨x, y, _, _, _, hU, hV, hAU, hAV, hcover⟩ := R.finite_two_sieve_cover hne hgreat
      have small (S : Set P) (hAS : A ⊆ S) (z : P) (hz : z ∉ S) :
          h.FiniteCouniversalStreetWeakEquivalence n
            (r.reflect.map (h.posetMap (subposetInclusionWithin A S hAS))) := by
        have hc : Nat.card S < k := (Finite.card_subtype_lt hz).trans_le hcard
        have hw : h.FiniteCouniversalStreetWeakEquivalence n
            (r.reflect.map (h.posetMap (subposetInclusion {e : S | e.val ∈ A}))) :=
          ih (Nat.card S) hc (P := S) le_rfl {e : S | e.val ∈ A} (R.restrict S hAS)
        have he : (r.reflect.mapIso (h.posetMapIso (restrictedOldIso A S hAS))).hom ≫
            r.reflect.map (h.posetMap (subposetInclusion {e : S | e.val ∈ A})) =
            r.reflect.map (h.posetMap (subposetInclusionWithin A S hAS)) := by
          exact (r.reflect.map_comp _ _).symm.trans
            (congrArg r.reflect.map (h.restrictedOldIso_fac A S hAS))
        rw [← he]
        intro X Y a b j hp
        exact h.finite_couniversal_precompose_iso n
          (r.reflect.mapIso (h.posetMapIso (restrictedOldIso A S hAS))) _
          (fun hp' => hw hp') hp
      exact r.couniversal_of_two_sieve_cover h s g kq A
        {e | e ≠ x} {e | e ≠ y} hU hV hAU hAV hcover
        (small _ hAU x (by simp)) (small _ hAV y (by simp))
        (small ({e : P | e ≠ x} ∩ {e : P | e ≠ y})
          (fun _e he => ⟨hAU he, hAV he⟩) x (by simp))
  intro X Y a b j hp
  exact main (Nat.card P) (P := P) le_rfl A R hp

theorem finite_poset_pushout_weakEquivalence
    (G : RightGrayInput h) (t : GrayTruncationInput G)
    (aw : SimplexComplex.AlexanderWhitneyInput h)
    (s : PublishedPosetSieveInput h)
    (g : PublishedSimplicialGluingInput)
    (kq : KanQuillenPublishedInput.{0})
    {P : Type} [PartialOrder P] [Finite P] (A : Set P) (R : SieveRetraction A)
    {X Y : Truncated.{0} (n + 1)}
    {a : (r.categorification h).obj (nerve A) ⟶ X}
    {b : (r.categorification h).obj (nerve P) ⟶ Y} {j : X ⟶ Y}
    (hp : IsPushout (r.reflect.map (h.posetMap (subposetInclusion A))) a b j) :
    h.streetWeakEquivalences ((StrictOmegaCategory.inclusion (n + 1)).map j) :=
  r.finite_poset_couniversal h G t aw s g kq A R hp

end FiniteReflectionInput
end Thomason.Construction

end

section

namespace Thomason.Construction

open CategoryTheory CategoryTheory.Limits StrictOmegaCategory

namespace KanQuillenPublishedInput

theorem pushout_weakEquivalence (kq : KanQuillenPublishedInput.{0})
    {A B X Y : SSet.{0}} {i : A ⟶ B} {a : A ⟶ X} {b : B ⟶ Y} {j : X ⟶ Y}
    (hp : IsPushout i a b j) [Mono i] (wi : realizationWeakEquivalences i) :
    realizationWeakEquivalences j := by
  have := kq.fibrationFactorization
  have hs : (MorphismProperty.monomorphisms SSet.{0} ⊓ realizationWeakEquivalences).IsStableUnderCobaseChange := by
    rw [← MorphismProperty.llp_eq_of_wfs
      (MorphismProperty.monomorphisms SSet.{0} ⊓ realizationWeakEquivalences) SSet.modelCategoryQuillen.J.rlp]
    infer_instance
  exact ((MorphismProperty.monomorphisms SSet.{0} ⊓ realizationWeakEquivalences).of_isPushout
    hp.flip ⟨inferInstance, wi⟩).2

end KanQuillenPublishedInput

section Comparison

variable {C : Type*} [Category* C] (N : C ⥤ SSet.{0})
  {A B X Y : C} {i : A ⟶ B} {a : A ⟶ X} {b : B ⟶ Y} {j : X ⟶ Y}

noncomputable def nervePushoutComparison (hp : IsPushout i a b j) :
    pushout (N.map i) (N.map a) ⟶ N.obj Y :=
  pushout.desc (N.map b) (N.map j)
    ((N.map_comp i b).symm.trans ((congrArg N.map hp.w).trans (N.map_comp a j)))

theorem nervePushoutComparison_weakEquivalence (kq : KanQuillenPublishedInput.{0})
    (hp : IsPushout i a b j) [Mono (N.map i)]
    (wi : realizationWeakEquivalences (N.map i))
    (wj : realizationWeakEquivalences (N.map j)) :
    realizationWeakEquivalences (nervePushoutComparison N hp) := by
  have := kq.twoOutOfThree
  have winc := kq.pushout_weakEquivalence
    (IsPushout.of_hasPushout (N.map i) (N.map a)) wi
  apply realizationWeakEquivalences.of_precomp (pushout.inr (N.map i) (N.map a)) _ winc
  simpa only [nervePushoutComparison, pushout.inr_desc] using wj

end Comparison

namespace NormalizedSimplexIdentities

variable (h : NormalizedSimplexIdentities) [StrictColimitsInput]

theorem finite_poset_attachment_comparison
    (G : RightGrayInput h) (aw : SimplexComplex.AlexanderWhitneyInput h)
    (s : PublishedPosetSieveInput h)
    (g : PublishedSimplicialGluingInput)
    (kq : KanQuillenPublishedInput.{0})
    {P : Type} [PartialOrder P] [Finite P] (A : Set P) (R : SieveRetraction A)
    {X Y : StrictOmegaCategory.{0}} {a : h.categorification.obj (nerve A) ⟶ X}
    {b : h.categorification.obj (nerve P) ⟶ Y} {j : X ⟶ Y}
    (hp : IsPushout (h.posetMap (subposetInclusion A)) a b j) :
    realizationWeakEquivalences (nervePushoutComparison h.streetNerve hp) := by
  have := s.omega_nerve_mono A R.lower
  have hw : h.CouniversalStreetWeakEquivalence (h.posetMap (subposetInclusion A)) :=
    h.finite_poset_couniversal G aw s g kq A R
  have hid : IsPushout (h.posetMap (subposetInclusion A)) (𝟙 _) (𝟙 _)
      (h.posetMap (subposetInclusion A)) := IsPushout.of_id_snd
  exact nervePushoutComparison_weakEquivalence h.streetNerve kq hp (hw hid) (hw hp)

end NormalizedSimplexIdentities
namespace FiniteReflectionInput

variable {n : ℕ} (r : FiniteReflectionInput n)
  (h : NormalizedSimplexIdentities) [StrictColimitsInput]

theorem posetSieve_nerve_mono (s : PublishedPosetSieveInput h)
    {P : Type} [PartialOrder P] [Finite P] (A : Set P) (hA : IsLowerSet A) :
    Mono ((h.finiteStreetNerve (n + 1)).map (r.reflect.map (h.posetMap (subposetInclusion A)))) := by
  let e : (r.categorification h).obj (nerve A) ≅
      finiteLabelFiber (r.membershipLabel h A hA) 0 :=
    @asIso (Truncated (n + 1)) _ _ _ (r.posetFiberMap h A hA) (s.finite n r A hA)
  let e' := (StrictOmegaCategory.inclusion (n + 1)).mapIso e
  have he : (h.finiteStreetNerve (n + 1)).map (r.reflect.map (h.posetMap (subposetInclusion A))) =
      h.streetNerve.map e'.hom ≫ h.streetNerve.map (labelFiberInclusion (r.membershipLabel h A hA) 0) := by
    have hf : (StrictOmegaCategory.inclusion (n + 1)).map (r.reflect.map (h.posetMap (subposetInclusion A))) =
        e'.hom ≫ labelFiberInclusion (r.membershipLabel h A hA) 0 := by
      apply Hom.ext
      rfl
    exact (congrArg h.streetNerve.map hf).trans (h.streetNerve.map_comp _ _)
  have hm₁ : Mono (h.streetNerve.map e'.hom) := inferInstance
  have hm₂ : Mono (h.streetNerve.map (labelFiberInclusion (r.membershipLabel h A hA) 0)) := inferInstance
  rw [he]
  exact mono_comp' hm₁ hm₂

theorem finite_poset_attachment_comparison
    (G : RightGrayInput h) (t : GrayTruncationInput G)
    (aw : SimplexComplex.AlexanderWhitneyInput h)
    (s : PublishedPosetSieveInput h)
    (g : PublishedSimplicialGluingInput)
    (kq : KanQuillenPublishedInput.{0})
    {P : Type} [PartialOrder P] [Finite P] (A : Set P) (R : SieveRetraction A)
    {X Y : Truncated.{0} (n + 1)} {a : (r.categorification h).obj (nerve A) ⟶ X}
    {b : (r.categorification h).obj (nerve P) ⟶ Y} {j : X ⟶ Y}
    (hp : IsPushout (r.reflect.map (h.posetMap (subposetInclusion A))) a b j) :
    realizationWeakEquivalences (nervePushoutComparison (h.finiteStreetNerve (n + 1)) hp) := by
  have := r.posetSieve_nerve_mono h s A R.lower
  have hw : h.FiniteCouniversalStreetWeakEquivalence n
      (r.reflect.map (h.posetMap (subposetInclusion A))) :=
    r.finite_poset_couniversal h G t aw s g kq A R
  have hid : IsPushout (r.reflect.map (h.posetMap (subposetInclusion A))) (𝟙 _) (𝟙 _)
      (r.reflect.map (h.posetMap (subposetInclusion A))) := IsPushout.of_id_snd
  exact nervePushoutComparison_weakEquivalence (h.finiteStreetNerve (n + 1)) kq hp (hw hid) (hw hp)

end FiniteReflectionInput
end Thomason.Construction

end

section

namespace Thomason.Construction

open CategoryTheory CategoryTheory.Limits

variable {C : Type*} [Category* C] (N : C ⥤ SSet.{0})

theorem nervePushoutComparison_weak_iff {A B X Y : C}
    {i i' : A ⟶ B} {a : A ⟶ X} {b : B ⟶ Y} {j : X ⟶ Y}
    (hi : i = i') (hp : IsPushout i a b j) (hp' : IsPushout i' a b j) :
    realizationWeakEquivalences (nervePushoutComparison N hp) ↔
      realizationWeakEquivalences (nervePushoutComparison N hp') := by
  subst i'
  rfl

theorem nervePushoutComparison_inl {A B X Y : C}
    {i : A ⟶ B} {a : A ⟶ X} {b : B ⟶ Y} {j : X ⟶ Y}
    (hp : IsPushout i a b j) :
    pushout.inl (N.map i) (N.map a) ≫ nervePushoutComparison N hp = N.map b :=
  pushout.inl_desc _ _ _

theorem nervePushoutComparison_inr {A B X Y : C}
    {i : A ⟶ B} {a : A ⟶ X} {b : B ⟶ Y} {j : X ⟶ Y}
    (hp : IsPushout i a b j) :
    pushout.inr (N.map i) (N.map a) ≫ nervePushoutComparison N hp = N.map j :=
  pushout.inr_desc _ _ _

theorem nervePushoutComparison_weak_of_cosieve_cover
    (g : PublishedSimplicialGluingInput)
    {A Z B T U X V Y : C}
    {i : A ⟶ Z} {u : Z ⟶ B} {t : T ⟶ Z} {v : T ⟶ U} {c : U ⟶ B}
    {a : A ⟶ X} {b : B ⟶ Y} {j : X ⟶ Y}
    {d : Z ⟶ V} {e : X ⟶ V} {k : V ⟶ Y}
    (hp : IsPushout (i ≫ u) a b j) (hz : IsPushout i a d e)
    (hk : d ≫ k = u ≫ b) (he : e ≫ k = j)
    (hs : IsPushout (N.map t) (N.map v) (N.map u) (N.map c))
    (ht : IsPushout (N.map (t ≫ d)) (N.map v) (N.map k) (N.map (c ≫ b)))
    [Mono (N.map v)]
    (wz : realizationWeakEquivalences (nervePushoutComparison N hz)) :
    realizationWeakEquivalences (nervePushoutComparison N hp) := by
  let iB := N.map (i ≫ u)
  let aa := N.map a
  let r : pushout (N.map i) aa ⟶ pushout iB aa :=
    pushout.desc (N.map u ≫ pushout.inl iB aa) (pushout.inr iB aa) (by
      rw [← Category.assoc, ← N.map_comp]
      exact pushout.condition)
  have hPZ := IsPushout.of_hasPushout (N.map i) aa
  have hPB : IsPushout (N.map i ≫ N.map u) aa
      (pushout.inl iB aa) (pushout.inr iB aa) := by
    simpa only [iB, Functor.map_comp] using IsPushout.of_hasPushout iB aa
  have hr : N.map u ≫ pushout.inl iB aa = pushout.inl (N.map i) aa ≫ r := by
    change _ = _ ≫ pushout.desc _ _ _
    exact (pushout.inl_desc _ _ _).symm
  have hr' : pushout.inr (N.map i) aa ≫ r = pushout.inr iB aa := by
    change _ ≫ pushout.desc _ _ _ = _
    exact pushout.inr_desc _ _ _
  have hPB' : IsPushout (N.map i ≫ N.map u) aa
      (pushout.inl iB aa) (pushout.inr (N.map i) aa ≫ r) := by
    rw [hr']
    exact hPB
  have hup := hs.paste_horiz (hPB'.of_left hr hPZ).flip
  have hrf : r ≫ nervePushoutComparison N hp = nervePushoutComparison N hz ≫ N.map k := by
    apply pushout.hom_ext
    · calc
        pushout.inl (N.map i) aa ≫ (r ≫ nervePushoutComparison N hp) =
            (N.map u ≫ pushout.inl iB aa) ≫ nervePushoutComparison N hp := by
          rw [← Category.assoc, ← hr]
        _ = N.map u ≫ N.map b := by
          rw [Category.assoc, nervePushoutComparison_inl]
        _ = N.map d ≫ N.map k := by
          simpa only [Functor.map_comp] using congrArg N.map hk.symm
        _ = pushout.inl (N.map i) aa ≫ (nervePushoutComparison N hz ≫ N.map k) := by
          rw [← Category.assoc, nervePushoutComparison_inl]
    · calc
        pushout.inr (N.map i) aa ≫ (r ≫ nervePushoutComparison N hp) =
            pushout.inr iB aa ≫ nervePushoutComparison N hp := by
          rw [← Category.assoc, hr']
        _ = N.map j := nervePushoutComparison_inr N hp
        _ = N.map e ≫ N.map k := by
          simpa only [Functor.map_comp] using congrArg N.map he.symm
        _ = pushout.inr (N.map i) aa ≫ (nervePushoutComparison N hz ≫ N.map k) := by
          rw [← Category.assoc, nervePushoutComparison_inr]
  apply g.glue hup.flip ht.flip (𝟙 _) (𝟙 _)
    (nervePushoutComparison N hz) (nervePushoutComparison N hp)
  · simp
  · rw [Category.assoc, nervePushoutComparison_inl, Category.id_comp, N.map_comp]
  · rw [Category.assoc, nervePushoutComparison_inl, Category.id_comp, N.map_comp]
  · exact hrf
  · exact realizationWeakEquivalences.of_isIso _
  · exact realizationWeakEquivalences.of_isIso _
  · exact wz

end Thomason.Construction

end

section

namespace Thomason.Construction

open CategoryTheory CategoryTheory.Limits StrictOmegaCategory

section Comparison

variable {C : Type*} [Category* C] (N : C ⥤ SSet.{0})
  {A B X Y : C} {i : A ⟶ B} {a : A ⟶ X} {b : B ⟶ Y} {j : X ⟶ Y}

theorem extendedNervePushoutComparison_weakEquivalence (kq : KanQuillenPublishedInput.{0})
    (hj : ∀ X : SSet.{0}, realizationWeakEquivalences (canonicalExtension.app X))
    (hp : IsPushout i a b j) [Mono (N.map i)]
    (wi : realizationWeakEquivalences (N.map i))
    (wj : realizationWeakEquivalences (N.map j)) :
    realizationWeakEquivalences (nervePushoutComparison (N ⋙ SSet.ex ⋙ SSet.ex) hp) := by
  have : realizationWeakEquivalences.{0}.HasTwoOutOfThreeProperty := kq.twoOutOfThree
  have hmono : Mono ((N ⋙ SSet.ex ⋙ SSet.ex).map i) := by
    change Mono (SSet.ex.map (SSet.ex.map (N.map i)))
    infer_instance
  exact nervePushoutComparison_weakEquivalence (N ⋙ SSet.ex ⋙ SSet.ex) kq hp
    ((realization_ex_twice_iff hj (N.map i)).mpr wi)
    ((realization_ex_twice_iff hj (N.map j)).mpr wj)

end Comparison

namespace NormalizedSimplexIdentities

variable (h : NormalizedSimplexIdentities) [StrictColimitsInput]

theorem finite_poset_extended_attachment_comparison
    (G : RightGrayInput h)
    (s : PublishedPosetSieveInput h)
    (g : PublishedSimplicialGluingInput)
    (kq : KanQuillenPublishedInput.{0})
    (hj : ∀ X : SSet.{0}, realizationWeakEquivalences (canonicalExtension.app X))
    {P : Type} [PartialOrder P] [Finite P] (A : Set P) (R : SieveRetraction A)
    {X Y : StrictOmegaCategory.{0}} {a : h.categorification.obj (nerve A) ⟶ X}
    {b : h.categorification.obj (nerve P) ⟶ Y} {j : X ⟶ Y}
    (hp : IsPushout (h.posetMap (subposetInclusion A)) a b j) :
    realizationWeakEquivalences
      (nervePushoutComparison (h.streetNerve ⋙ SSet.ex ⋙ SSet.ex) hp) := by
  have := s.omega_nerve_mono A R.lower
  have hw : h.CouniversalStreetWeakEquivalence (h.posetMap (subposetInclusion A)) :=
    h.finite_poset_couniversal G (SimplexComplex.alexanderWhitneyInput h) s g kq A R
  have hid : IsPushout (h.posetMap (subposetInclusion A)) (𝟙 _) (𝟙 _)
      (h.posetMap (subposetInclusion A)) := IsPushout.of_id_snd
  exact extendedNervePushoutComparison_weakEquivalence h.streetNerve kq hj hp (hw hid) (hw hp)

end NormalizedSimplexIdentities

namespace FiniteReflectionInput

variable {n : ℕ} (r : FiniteReflectionInput n)
  (h : NormalizedSimplexIdentities) [StrictColimitsInput]

theorem finite_poset_extended_attachment_comparison
    (G : RightGrayInput h) (t : GrayTruncationInput G)
    (s : PublishedPosetSieveInput h)
    (g : PublishedSimplicialGluingInput)
    (kq : KanQuillenPublishedInput.{0})
    (hj : ∀ X : SSet.{0}, realizationWeakEquivalences (canonicalExtension.app X))
    {P : Type} [PartialOrder P] [Finite P] (A : Set P) (R : SieveRetraction A)
    {X Y : Truncated.{0} (n + 1)} {a : (r.categorification h).obj (nerve A) ⟶ X}
    {b : (r.categorification h).obj (nerve P) ⟶ Y} {j : X ⟶ Y}
    (hp : IsPushout (r.reflect.map (h.posetMap (subposetInclusion A))) a b j) :
    realizationWeakEquivalences
      (nervePushoutComparison (h.finiteStreetNerve (n + 1) ⋙ SSet.ex ⋙ SSet.ex) hp) := by
  have := r.posetSieve_nerve_mono h s A R.lower
  have hw : h.FiniteCouniversalStreetWeakEquivalence n
      (r.reflect.map (h.posetMap (subposetInclusion A))) :=
    r.finite_poset_couniversal h G t (SimplexComplex.alexanderWhitneyInput h) s g kq A R
  have hid : IsPushout (r.reflect.map (h.posetMap (subposetInclusion A))) (𝟙 _) (𝟙 _)
      (r.reflect.map (h.posetMap (subposetInclusion A))) := IsPushout.of_id_snd
  exact extendedNervePushoutComparison_weakEquivalence
    (h.finiteStreetNerve (n + 1)) kq hj hp (hw hid) (hw hp)

end FiniteReflectionInput
end Thomason.Construction

end

section

namespace Thomason.Construction

open CategoryTheory

structure PublishedFinitePosetUnitInput (h : NormalizedSimplexIdentities)
    [StrictColimitsInput] : Prop where
  omega (P : Type) [PartialOrder P] [Finite P] :
    realizationWeakEquivalences (h.categorificationAdjunction.unit.app (nerve P))
  finite (n : ℕ) (r : FiniteReflectionInput n) (P : Type) [PartialOrder P] [Finite P] :
    realizationWeakEquivalences ((r.categorificationAdjunction h).unit.app (nerve P))

structure PublishedThomasonReduction (h : NormalizedSimplexIdentities)
    [StrictColimitsInput] : Prop where
  omega
    (d : ∀ {P : Type} [PartialOrder P] [Finite P] (A : Set P) (_R : SieveRetraction A),
      h.CouniversalStreetWeakEquivalence (h.posetMap (subposetInclusion A)))
    (e : ∀ (P : Type) [PartialOrder P] [Finite P],
      realizationWeakEquivalences (h.categorificationAdjunction.unit.app (nerve P))) :
    ProperCombinatorialAxioms StrictOmegaCategory.{0} h.streetWeakEquivalences h.thomasonFibrations
  finite (n : ℕ) (r : FiniteReflectionInput n)
    (d : ∀ {P : Type} [PartialOrder P] [Finite P] (A : Set P) (_R : SieveRetraction A),
      h.FiniteCouniversalStreetWeakEquivalence n (r.reflect.map (h.posetMap (subposetInclusion A))))
    (e : ∀ (P : Type) [PartialOrder P] [Finite P],
      realizationWeakEquivalences ((r.categorificationAdjunction h).unit.app (nerve P))) :
    ProperCombinatorialAxioms (StrictOmegaCategory.Truncated.{0} (n + 1))
      (FiniteReflectionInput.thomasonWeakEquivalences (n := n) h)
      (FiniteReflectionInput.thomasonFibrations (n := n) h)

namespace NormalizedSimplexIdentities

variable (h : NormalizedSimplexIdentities) [StrictColimitsInput]

theorem conditional_model_axioms
    (G : RightGrayInput h) (aw : SimplexComplex.AlexanderWhitneyInput h)
    (s : PublishedPosetSieveInput h)
    (g : PublishedSimplicialGluingInput)
    (kq : KanQuillenPublishedInput.{0})
    (units : PublishedFinitePosetUnitInput h) (transfer : PublishedThomasonReduction h) :
    ProperCombinatorialAxioms StrictOmegaCategory.{0} h.streetWeakEquivalences h.thomasonFibrations := by
  apply transfer.omega
  · intro P _ _ A R X Y a b j hp
    exact h.finite_poset_pushout_weakEquivalence G aw s g kq A R hp
  · exact units.omega

end NormalizedSimplexIdentities

namespace FiniteReflectionInput

variable {n : ℕ} (r : FiniteReflectionInput n)
  (h : NormalizedSimplexIdentities) [StrictColimitsInput]

include r

theorem conditional_model_axioms
    (G : RightGrayInput h) (t : GrayTruncationInput G)
    (aw : SimplexComplex.AlexanderWhitneyInput h)
    (s : PublishedPosetSieveInput h)
    (g : PublishedSimplicialGluingInput)
    (kq : KanQuillenPublishedInput.{0})
    (units : PublishedFinitePosetUnitInput h) (transfer : PublishedThomasonReduction h) :
    ProperCombinatorialAxioms (StrictOmegaCategory.Truncated.{0} (n + 1))
      (thomasonWeakEquivalences (n := n) h) (thomasonFibrations (n := n) h) := by
  apply transfer.finite n r
  · intro P _ _ A R X Y a b j hp
    exact r.finite_poset_pushout_weakEquivalence h G t aw s g kq A R hp
  · exact units.finite n r

end FiniteReflectionInput
end Thomason.Construction

end

section

namespace Thomason.Construction

open CategoryTheory

noncomputable def nerveLocalizer {C : Type*} [Category* C] (N : C ⥤ SSet.{0}) :
    LocalizerMorphism (realizationWeakEquivalences.inverseImage N) realizationWeakEquivalences :=
  LocalizerMorphism.ofEq rfl

noncomputable def extensionLocalizer (kq : KanQuillenPublishedInput.{0})
    (hj : ∀ X, realizationWeakEquivalences (canonicalExtension.app X)) :
    LocalizerMorphism realizationWeakEquivalences realizationWeakEquivalences where
  functor := SSet.ex
  map := by
    have := kq.twoOutOfThree
    intro X Y f hf
    exact (ex_map_iff realizationWeakEquivalences canonicalExtension hj f).mpr hf

theorem extensionLocalizer_isLocalizedEquivalence (kq : KanQuillenPublishedInput.{0})
    (hj : ∀ X, realizationWeakEquivalences (canonicalExtension.app X)) :
    (extensionLocalizer kq hj).IsLocalizedEquivalence := by
  let Φ := extensionLocalizer kq hj
  let Ψ := LocalizerMorphism.id realizationWeakEquivalences
  apply Φ.isLocalizedEquivalence_of_unit_of_unit Ψ
    (canonicalExtension ≫ (Functor.rightUnitor SSet.ex).inv)
    (canonicalExtension ≫ (Functor.leftUnitor SSet.ex).inv)
  · intro X
    change realizationWeakEquivalences (canonicalExtension.app X ≫ 𝟙 _)
    simpa using hj X
  · intro X
    change realizationWeakEquivalences (canonicalExtension.app X ≫ 𝟙 _)
    simpa using hj X

noncomputable def thomasonRightLocalizer {C : Type*} [Category* C] (N : C ⥤ SSet.{0})
    (kq : KanQuillenPublishedInput.{0})
    (hj : ∀ X, realizationWeakEquivalences (canonicalExtension.app X)) :
    LocalizerMorphism (realizationWeakEquivalences.inverseImage N) realizationWeakEquivalences :=
  ((nerveLocalizer N).comp (extensionLocalizer kq hj)).comp (extensionLocalizer kq hj)

theorem thomasonRightLocalizer_isLocalizedEquivalence {C : Type*} [Category* C]
    (N : C ⥤ SSet.{0}) (kq : KanQuillenPublishedInput.{0})
    (hj : ∀ X, realizationWeakEquivalences (canonicalExtension.app X))
    (hN : (nerveLocalizer N).IsLocalizedEquivalence) :
    (thomasonRightLocalizer N kq hj).IsLocalizedEquivalence := by
  have := hN
  have := extensionLocalizer_isLocalizedEquivalence kq hj
  exact LocalizerMorphism.IsLocalizedEquivalence.comp _ _

structure PublishedStreetLocalizationInput (h : NormalizedSimplexIdentities) : Prop where
  omega : (nerveLocalizer h.streetNerve).IsLocalizedEquivalence
  finite (n : ℕ) : (nerveLocalizer (h.finiteStreetNerve (n + 1))).IsLocalizedEquivalence

end Thomason.Construction

end

section

namespace Thomason.Construction

open CategoryTheory CategoryTheory.Functor

universe u₁ u₂ v₁ v₂

section

variable {C₁ : Type u₁} {C₂ : Type u₂} [Category.{v₁} C₁] [Category.{v₂} C₂]
    {W₁ : MorphismProperty C₁} {W₂ : MorphismProperty C₂}
    (Φ : LocalizerMorphism W₁ W₂) (Ψ : LocalizerMorphism W₂ W₁)
    (adj : Ψ.functor ⊣ Φ.functor)

theorem localizer_equivalence_of_weak_unit_counit
    (hu : ∀ X, W₂ (adj.unit.app X)) (hc : ∀ X, W₁ (adj.counit.app X)) :
    Φ.IsLocalizedEquivalence where
  isEquivalence := by
    have : IsIso (whiskerRight adj.unit W₂.Q) := by
      rw [NatTrans.isIso_iff_isIso_app]
      exact fun X => Localization.inverts W₂.Q W₂ _ (hu X)
    have : IsIso (whiskerRight adj.counit W₁.Q) := by
      rw [NatTrans.isIso_iff_isIso_app]
      exact fun X => Localization.inverts W₁.Q W₁ _ (hc X)
    refine (Localization.equivalence W₁.Q W₁ W₂.Q W₂ (Φ.functor ⋙ W₂.Q)
      (Φ.localizedFunctor W₁.Q W₂.Q)
      (Ψ.functor ⋙ W₁.Q) (Ψ.localizedFunctor W₂.Q W₁.Q) ?_ ?_).isEquivalence_functor
    · exact Functor.associator _ _ _ ≪≫
        isoWhiskerLeft _ (CatCommSq.iso Ψ.functor W₂.Q W₁.Q _).symm ≪≫
        (Functor.associator _ _ _).symm ≪≫
        asIso (whiskerRight adj.counit W₁.Q) ≪≫ Functor.leftUnitor _
    · exact Functor.associator _ _ _ ≪≫
        isoWhiskerLeft _ (CatCommSq.iso Φ.functor W₁.Q W₂.Q _).symm ≪≫
        (Functor.associator _ _ _).symm ≪≫
        (asIso (whiskerRight adj.unit W₂.Q)).symm ≪≫ Functor.leftUnitor _

end

theorem right_counit_weak_of_unit
    {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
    {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R)
    (W : MorphismProperty C) [W.HasTwoOutOfThreeProperty] [W.ContainsIdentities]
    (hu : ∀ X, W (adj.unit.app X)) (Y : D) :
    W (R.map (adj.counit.app Y)) := by
  apply W.of_precomp (adj.unit.app (R.obj Y)) _ (hu _)
  rw [adj.right_triangle_components]
  exact W.id_mem _

end Thomason.Construction

end

section

namespace Thomason.Construction

open CategoryTheory HomotopicalAlgebra
open SSet.modelCategoryQuillen

structure ThomasonModelResult {C : Type 1} [Category.{0} C]
    (L : SSet.{0} ⥤ C) (N : C ⥤ SSet.{0})
    (kq : KanQuillenPublishedInput.{0})
    (hj : ∀ X, realizationWeakEquivalences (canonicalExtension.app X)) where
  axioms : ProperCombinatorialAxioms C (realizationWeakEquivalences.inverseImage N)
    (J.rlp.inverseImage (N ⋙ SSet.ex ⋙ SSet.ex))
  adjunction : L ⊣ (N ⋙ SSet.ex ⋙ SSet.ex)
  boundaryLifting : J.rlp.inverseImage (N ⋙ SSet.ex ⋙ SSet.ex) ⊓
      realizationWeakEquivalences.inverseImage N = (I.map L).rlp
  hornLifting : J.rlp.inverseImage (N ⋙ SSet.ex ⋙ SSet.ex) = (J.map L).rlp
  derivedEquivalence : (thomasonRightLocalizer N kq hj).IsLocalizedEquivalence

namespace ThomasonModelResult

variable {C : Type 1} [Category.{0} C]
  {L : SSet.{0} ⥤ C} {N : C ⥤ SSet.{0}}
  {kq : KanQuillenPublishedInput.{0}}
  {hj : ∀ X, realizationWeakEquivalences (canonicalExtension.app X)}
  (m : ThomasonModelResult L N kq hj)

@[instance_reducible]
noncomputable def model : ModelCategory C := by
  have := kq.twoOutOfThree
  exact m.axioms.model

theorem cofibrations_eq_generated :
    @cofibrations C _ m.model.categoryWithCofibrations = (I.map L).rlp.llp := by
  change (J.rlp.inverseImage (N ⋙ SSet.ex ⋙ SSet.ex) ⊓
    realizationWeakEquivalences.inverseImage N).llp = _
  rw [m.boundaryLifting]

include kq hj in

theorem right_preserves_trivialFibrations :
    (J.rlp.inverseImage (N ⋙ SSet.ex ⋙ SSet.ex) ⊓ realizationWeakEquivalences.inverseImage N) ≤
      (J.rlp ⊓ realizationWeakEquivalences).inverseImage (N ⋙ SSet.ex ⋙ SSet.ex) := by
  have := kq.twoOutOfThree
  intro X Y f hf
  refine ⟨hf.1, ?_⟩
  exact (realization_ex_twice_iff hj (N.map f)).mpr hf.2

theorem right_preserves_fibrations :
    J.rlp.inverseImage (N ⋙ SSet.ex ⋙ SSet.ex) ≤
      J.rlp.inverseImage (N ⋙ SSet.ex ⋙ SSet.ex) := le_rfl

end ThomasonModelResult

end Thomason.Construction

end

section

namespace Thomason.Construction

open CategoryTheory

namespace NormalizedSimplexIdentities

variable (h : NormalizedSimplexIdentities) [StrictColimitsInput]

noncomputable def conditional_main
    (G : RightGrayInput h) (aw : SimplexComplex.AlexanderWhitneyInput h)
    (s : PublishedPosetSieveInput h)
    (g : PublishedSimplicialGluingInput)
    (kq : KanQuillenPublishedInput.{0})
    (hj : ∀ X, realizationWeakEquivalences (canonicalExtension.app X))
    (units : PublishedFinitePosetUnitInput h) (transfer : PublishedThomasonReduction h)
    (loc : PublishedStreetLocalizationInput h) :
    ThomasonModelResult h.thomasonLeft h.streetNerve kq hj where
  axioms := h.conditional_model_axioms G aw s g kq units transfer
  adjunction := h.thomasonAdjunction
  boundaryLifting := h.thomason_trivialFibrations_eq_generating_rlp kq hj
  hornLifting := h.thomasonFibrations_eq_generating_rlp
  derivedEquivalence := thomasonRightLocalizer_isLocalizedEquivalence h.streetNerve kq hj loc.omega

end NormalizedSimplexIdentities

namespace FiniteReflectionInput

variable {n : ℕ} (r : FiniteReflectionInput n)
  (h : NormalizedSimplexIdentities) [StrictColimitsInput]

noncomputable def conditional_main
    (G : RightGrayInput h) (t : GrayTruncationInput G)
    (aw : SimplexComplex.AlexanderWhitneyInput h)
    (s : PublishedPosetSieveInput h)
    (g : PublishedSimplicialGluingInput)
    (kq : KanQuillenPublishedInput.{0})
    (hj : ∀ X, realizationWeakEquivalences (canonicalExtension.app X))
    (units : PublishedFinitePosetUnitInput h) (transfer : PublishedThomasonReduction h)
    (loc : PublishedStreetLocalizationInput h) :
    ThomasonModelResult (r.thomasonLeft h) (h.finiteStreetNerve (n + 1)) kq hj where
  axioms := r.conditional_model_axioms h G t aw s g kq units transfer
  adjunction := r.thomasonAdjunction h
  boundaryLifting := r.thomason_trivialFibrations_eq_generating_rlp h kq hj
  hornLifting := r.thomasonFibrations_eq_generating_rlp h
  derivedEquivalence := thomasonRightLocalizer_isLocalizedEquivalence
    (h.finiteStreetNerve (n + 1)) kq hj (loc.finite n)

end FiniteReflectionInput
end Thomason.Construction
namespace Thomason.Construction

theorem conditional_main_all_dimensions
    (h : NormalizedSimplexIdentities) [StrictColimitsInput]
    (G : RightGrayInput h) (t : GrayTruncationInput G)
    (r : ∀ n, FiniteReflectionInput n)
    (aw : SimplexComplex.AlexanderWhitneyInput h)
    (s : PublishedPosetSieveInput h)
    (g : PublishedSimplicialGluingInput)
    (kq : KanQuillenPublishedInput.{0})
    (hj : ∀ X, realizationWeakEquivalences (canonicalExtension.app X))
    (units : PublishedFinitePosetUnitInput h) (transfer : PublishedThomasonReduction h)
    (loc : PublishedStreetLocalizationInput h) :
    Nonempty (ThomasonModelResult h.thomasonLeft h.streetNerve kq hj) ∧
      ∀ n, Nonempty (ThomasonModelResult ((r n).thomasonLeft h)
        (h.finiteStreetNerve (n + 1)) kq hj) :=
  ⟨⟨h.conditional_main G aw s g kq hj units transfer loc⟩,
    fun n => ⟨(r n).conditional_main h G t aw s g kq hj units transfer loc⟩⟩

end Thomason.Construction

end

section

namespace Thomason.Construction

open CategoryTheory CategoryTheory.Limits

theorem simplicial_isPushout_of_ranges
    {I S T P : SSet.{0}} (i : I ⟶ S) (j : I ⟶ T) (b : S ⟶ P) (c : T ⟶ P)
    [Mono b] [Mono c] [Mono (i ≫ b)] (hw : i ≫ b = j ≫ c)
    (hcover : SSet.Subcomplex.range b ⊔ SSet.Subcomplex.range c = ⊤)
    (hinter : SSet.Subcomplex.range (i ≫ b) =
      SSet.Subcomplex.range b ⊓ SSet.Subcomplex.range c) : IsPushout i j b c := by
  let U := SSet.Subcomplex.range (i ≫ b)
  let V := SSet.Subcomplex.range b
  let W := SSet.Subcomplex.range c
  have sq : SSet.Subcomplex.BicartSq U V W ⊤ := ⟨hcover, hinter.symm⟩
  have hp : IsPushout (SSet.Subcomplex.homOfLE sq.le₁₂)
      (SSet.Subcomplex.homOfLE sq.le₁₃) V.ι W.ι :=
    sq.isPushout.of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (SSet.Subcomplex.topIso P) (by simp) (by simp) (by simp) (by simp)
  apply hp.of_iso' (asIso (SSet.Subcomplex.toRange (i ≫ b)))
    (asIso (SSet.Subcomplex.toRange b)) (asIso (SSet.Subcomplex.toRange c)) (Iso.refl P)
  · apply (cancel_mono V.ι).mp
    change i ≫ b = i ≫ b
    rfl
  · apply (cancel_mono W.ι).mp
    change i ≫ b = j ≫ c
    exact hw
  · exact SSet.Subcomplex.toRange_ι b
  · exact SSet.Subcomplex.toRange_ι c

instance nerve_subposetInclusion_mono {P : Type} [PartialOrder P] (A : Set P) :
    Mono (nerveMap (subposetInclusion A).monotone.functor) := by
  rw [NatTrans.mono_iff_mono_app]
  intro m
  apply (CategoryTheory.mono_iff_injective _).mpr
  intro x y he
  apply nerve.ext_of_isThin
  funext k
  exact Subtype.ext (congrArg (fun z => z.obj k) he)

theorem nerve_subposetInclusion_range {P : Type} [PartialOrder P] (A : Set P) :
    SSet.Subcomplex.range (nerveMap (subposetInclusion A).monotone.functor) =
      fullSubposetComplex A := by
  rw [fullSubposetComplex_eq_range]
  congr 1

def interLeft {P : Type} [PartialOrder P] (A B : Set P) : (A ∩ B : Set P) →o A where
  toFun x := ⟨x.val, x.property.1⟩
  monotone' := fun _ _ h => h

def interRight {P : Type} [PartialOrder P] (A B : Set P) : (A ∩ B : Set P) →o B where
  toFun x := ⟨x.val, x.property.2⟩
  monotone' := fun _ _ h => h

theorem interLeft_comp {P : Type} [PartialOrder P] (A B : Set P) :
    (subposetInclusion A).comp (interLeft A B) = subposetInclusion (A ∩ B) := rfl

theorem interRight_comp {P : Type} [PartialOrder P] (A B : Set P) :
    (subposetInclusion B).comp (interRight A B) = subposetInclusion (A ∩ B) := rfl

theorem sieve_nerve_maps_isPushout {P : Type} [PartialOrder P]
    (A B : Set P) (hA : IsLowerSet A) (hB : IsLowerSet B)
    (hcover : ∀ x, x ∈ A ∨ x ∈ B) :
    IsPushout (nerveMap (interLeft A B).monotone.functor)
      (nerveMap (interRight A B).monotone.functor)
      (nerveMap (subposetInclusion A).monotone.functor)
      (nerveMap (subposetInclusion B).monotone.functor) := by
  have hi : nerveMap (interLeft A B).monotone.functor ≫
      nerveMap (subposetInclusion A).monotone.functor =
      nerveMap (subposetInclusion (A ∩ B)).monotone.functor :=
    (orderNerveMap_comp _ _).symm
  have hj : nerveMap (interRight A B).monotone.functor ≫
      nerveMap (subposetInclusion B).monotone.functor =
      nerveMap (subposetInclusion (A ∩ B)).monotone.functor :=
    (orderNerveMap_comp _ _).symm
  have : Mono (nerveMap (interLeft A B).monotone.functor ≫
      nerveMap (subposetInclusion A).monotone.functor) := by rw [hi]; infer_instance
  apply simplicial_isPushout_of_ranges _ _ _ _ (hi.trans hj.symm)
  · rw [nerve_subposetInclusion_range, nerve_subposetInclusion_range]
    exact sieve_nerve_cover hA hB hcover
  · rw [hi, nerve_subposetInclusion_range, nerve_subposetInclusion_range,
      nerve_subposetInclusion_range, fullSubposetComplex_inter]

end Thomason.Construction

end

end OAI
