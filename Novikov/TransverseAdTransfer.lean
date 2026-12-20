module

public import Novikov.TransverseAdPairing
public import Novikov.TransverseAdBoundary
public import Novikov.SurgeryRelative
public import Novikov.SurgeryCone

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive
  OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains OAI.Analysis
open HomologicalComplex HomologicalComplex.homotopyCofiber

namespace Novikov

namespace AdditiveAdjoint

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C] (d : AdditiveAdjoint C)

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

def projectiveDualHomotopy (n : ℤ) {X Y : ProjectiveChain (C := C)} {f g : X ⟶ Y}
    (h : Homotopy f g) :
    Homotopy (projectiveDualChainMap d n f) (projectiveDualChainMap d n g) where
  hom i j := orientationSign (n-i) • projectiveAdjoint d (h.hom (n-j) (n-i))
  zero i j hij := by
    have hn : ¬ (ComplexShape.down ℤ).Rel (n-i) (n-j) := by
      intro hh
      apply hij
      change (n-j)+1 = n-i at hh
      change i+1 = j
      omega
    have z : projectiveAdjoint d (0 : X.X (n-j) ⟶ Y.X (n-i)) = 0 :=
      map_zero (projectiveAdjointHom d _ _)
    rw [h.zero _ _ hn, z, smul_zero]
    rfl
  comm i := by
    have radj : ∀ {P Q : Karoubi C} (a b : P ⟶ Q),
        projectiveAdjoint d (a+b) = projectiveAdjoint d a + projectiveAdjoint d b :=
      fun a b => map_add (projectiveAdjointHom d _ _) a b
    have h₁ : (ComplexShape.down ℤ).Rel i (i-1) := by
      change i-1+1 = i
      omega
    have h₂ : (ComplexShape.down ℤ).Rel (i+1) i := rfl
    have h₃ : (ComplexShape.down ℤ).Rel (n-i) (n-(i+1)) := by
      change n-(i+1)+1 = n-i
      omega
    have h₄ : (ComplexShape.down ℤ).Rel (n-(i-1)) (n-i) := by
      change n-i+1 = n-(i-1)
      omega
    erw [dNext_eq _ h₁, prevD_eq _ h₂]
    change projectiveAdjoint d (f.f (n-i)) =
      (orientationSign (n-i+1) • projectiveAdjoint d (Y.d (n-(i-1)) (n-i))) ≫
          (orientationSign (n-(i-1)) • projectiveAdjoint d (h.hom (n-i) (n-(i-1)))) +
        (orientationSign (n-i) • projectiveAdjoint d (h.hom (n-(i+1)) (n-i))) ≫
          (orientationSign (n-(i+1)+1) • projectiveAdjoint d (X.d (n-i) (n-(i+1)))) +
        projectiveAdjoint d (g.f (n-i))
    have e₁ : n-(i-1) = n-i+1 := by ring
    have e₂ : n-(i+1)+1 = n-i := by ring
    have s : ∀ a : ℤ, orientationSign a * orientationSign a = 1 := fun a => by
      unfold orientationSign
      split <;> simp
    have c := h.comm (n-i)
    rw [dNext_eq _ h₃, prevD_eq _ h₄] at c
    rw [congrArg orientationSign e₂, show orientationSign (n-(i-1)) = orientationSign (n-i+1) from
      congrArg orientationSign e₁]
    simp only [zsmul_comp, comp_zsmul, smul_smul, s, one_smul, ← projectiveAdjoint_comp]
    rw [c, radj, radj]
    abel

omit [HasFiniteBiproducts C] in
theorem projectiveDualChainMap_homotopyEquivalences (n : ℤ) {X Y : ProjectiveChain (C := C)}
    {w : X ⟶ Y} (hw : homotopyEquivalences _ _ w) :
    homotopyEquivalences _ _ (projectiveDualChainMap d n w) := by
  obtain ⟨e, rfl⟩ := hw
  refine ⟨{ hom := projectiveDualChainMap d n e.hom
            inv := projectiveDualChainMap d n e.inv
            homotopyHomInvId := ?_
            homotopyInvHomId := ?_ }, rfl⟩
  · exact (Homotopy.ofEq (projectiveDualChainMap_comp d n e.inv e.hom).symm).trans
      ((projectiveDualHomotopy d n e.homotopyInvHomId).trans
        (Homotopy.ofEq (projectiveDualChainMap_id d n _)))
  · exact (Homotopy.ofEq (projectiveDualChainMap_comp d n e.hom e.inv).symm).trans
      ((projectiveDualHomotopy d n e.homotopyHomInvId).trans
        (Homotopy.ofEq (projectiveDualChainMap_id d n _)))

theorem relativeSymmetricNondegenerate_iff {X Y : ProjectiveChain (C := C)} {f : X ⟶ Y} {n : ℤ}
    (s : RelativeSymmetricStructure d f n) :
    relativeSymmetricNondegenerate d s ↔
      homotopyEquivalences _ _ (s.boundaryStructure.chainMap d) ∧
        homotopyEquivalences _ _ (relativeStructureChainMap d s) := by
  refine and_congr ⟨fun ⟨e, he⟩ => ⟨e, he⟩, fun ⟨e, he⟩ => ⟨e, he⟩⟩ ⟨?_, ?_⟩
  · rintro ⟨e, he⟩
    exact ⟨e, HomologicalComplex.hom_ext _ _ he⟩
  · rintro ⟨e, he⟩
    exact ⟨e, fun i => congrArg (fun φ : projectiveDualChain d n Y ⟶ homotopyCofiber f => φ.f i) he⟩

theorem relativeSymmetricNondegenerate_iff_of_push {X Y X' Y' : ProjectiveChain (C := C)}
    {f : X ⟶ Y} {f' : X' ⟶ Y'} {n : ℤ} (s : RelativeSymmetricStructure d f n)
    (s' : RelativeSymmetricStructure d f' n) (a : X ⟶ X') (b : Y ⟶ Y') (h : f ≫ b = a ≫ f')
    (hb : s'.boundaryStructure.leading = pushPairing d a (n-1) s.boundaryStructure.leading)
    (hl : s'.leading = pushPairing d b n s.leading) (ha : homotopyEquivalences _ _ a)
    (hbe : homotopyEquivalences _ _ b) :
    relativeSymmetricNondegenerate d s ↔ relativeSymmetricNondegenerate d s' := by
  have e₁ : s'.boundaryStructure.chainMap d =
      projectiveDualChainMap d (n-1) a ≫ s.boundaryStructure.chainMap d ≫ a := by
    apply HomologicalComplex.Hom.ext
    funext i
    change s'.boundaryStructure.leading ⟨(n-1-i, i), by dsimp; omega⟩ =
      projectiveAdjoint d (a.f (n-1-i)) ≫
        s.boundaryStructure.leading ⟨(n-1-i, i), by dsimp; omega⟩ ≫ a.f i
    rw [hb]
    rfl
  have e₂ : relativeStructureChainMap d s' =
      projectiveDualChainMap d n b ≫ relativeStructureChainMap d s ≫ chainConeMap a b h := by
    apply HomologicalComplex.Hom.ext
    funext i
    have r : (ComplexShape.down ℤ).Rel i (i-1) := by
      change i-1+1 = i
      omega
    have ci : inlX f (i-1) i r ≫ (chainConeMap a b h).f i = a.f (i-1) ≫ inlX f' (i-1) i r :=
      chainConeMap_inl a b h r
    have cr : inrX f i ≫ (chainConeMap a b h).f i = b.f i ≫ inrX f' i :=
      congrArg (fun φ : Y ⟶ homotopyCofiber f' => φ.f i)
        (show inr f ≫ chainConeMap a b h = b ≫ inr f' from inr_desc _ _ _)
    have sq : projectiveAdjoint d (b.f (n-i)) ≫ projectiveAdjoint d (f.f (n-i)) =
        projectiveAdjoint d (f'.f (n-i)) ≫ projectiveAdjoint d (a.f (n-i)) := by
      rw [← projectiveAdjoint_comp, ← projectiveAdjoint_comp]
      exact congrArg (projectiveAdjoint d) (congrArg (fun φ : X ⟶ Y' => φ.f (n-i)) h)
    change (orientationSign (n-i+1) • (projectiveAdjoint d (f'.f (n-i)) ≫
          s'.boundaryStructure.leading ⟨(n-i, i-1), by dsimp; omega⟩)) ≫ inlX f' (i-1) i r +
        s'.leading ⟨(n-i, i), by dsimp; omega⟩ ≫ inrX f' i =
      projectiveAdjoint d (b.f (n-i)) ≫
        ((orientationSign (n-i+1) • (projectiveAdjoint d (f.f (n-i)) ≫
          s.boundaryStructure.leading ⟨(n-i, i-1), by dsimp; omega⟩)) ≫ inlX f (i-1) i r +
        s.leading ⟨(n-i, i), by dsimp; omega⟩ ≫ inrX f i) ≫ (chainConeMap a b h).f i
    have h₁ : s'.boundaryStructure.leading ⟨(n-i, i-1), by dsimp; omega⟩ =
        projectiveAdjoint d (a.f (n-i)) ≫
          s.boundaryStructure.leading ⟨(n-i, i-1), by dsimp; omega⟩ ≫ a.f (i-1) := by
      rw [hb]
      rfl
    have h₂ : s'.leading ⟨(n-i, i), by dsimp; omega⟩ =
        projectiveAdjoint d (b.f (n-i)) ≫ s.leading ⟨(n-i, i), by dsimp; omega⟩ ≫ b.f i := by
      rw [hl]
      rfl
    rw [h₁, h₂]
    simp only [Preadditive.add_comp, Preadditive.comp_add, zsmul_comp, comp_zsmul, Category.assoc,
      ci, cr]
    rw [← reassoc_of% sq]
  have hd₁ := projectiveDualChainMap_homotopyEquivalences d (n-1) ha
  have hd₂ := projectiveDualChainMap_homotopyEquivalences d n hbe
  have hc : homotopyEquivalences _ _ (chainConeMap a b h) := by
    obtain ⟨ea, rfl⟩ := ha
    obtain ⟨eb, rfl⟩ := hbe
    exact ⟨chainConeMapHomotopyEquiv ea eb h, rfl⟩
  rw [relativeSymmetricNondegenerate_iff, relativeSymmetricNondegenerate_iff, e₁, e₂]
  refine and_congr ⟨fun hs => ?_, fun hs => ?_⟩ ⟨fun hs => ?_, fun hs => ?_⟩
  · exact MorphismProperty.comp_mem _ _ _ hd₁ (MorphismProperty.comp_mem _ _ _ hs ha)
  · exact MorphismProperty.of_postcomp _ _ _ ha (MorphismProperty.of_precomp _ _ _ hd₁ hs)
  · exact MorphismProperty.comp_mem _ _ _ hd₂ (MorphismProperty.comp_mem _ _ _ hs hc)
  · exact MorphismProperty.of_postcomp _ _ _ hc (MorphismProperty.of_precomp _ _ _ hd₂ hs)

theorem homotopyEquivalences_of_homotopy {V : Type*} [Category* V] [Preadditive V]
    {K L : ChainComplex V ℤ} {f f' : K ⟶ L} (h : Homotopy f f')
    (hf : homotopyEquivalences _ _ f) : homotopyEquivalences _ _ f' := by
  obtain ⟨e, rfl⟩ := hf
  exact ⟨{ hom := f'
           inv := e.inv
           homotopyHomInvId := (h.symm.compRight e.inv).trans e.homotopyHomInvId
           homotopyInvHomId := (h.symm.compLeft e.inv).trans e.homotopyInvHomId }, rfl⟩

theorem relativeSymmetricNondegenerate_iff_of_boundary {X Y : ProjectiveChain (C := C)}
    {f : X ⟶ Y} {n : ℤ} (s s' : RelativeSymmetricStructure d f n) (η : GradedPairing d X n)
    (hb : s'.boundaryStructure.leading =
      s.boundaryStructure.leading + pairingBoundary d X n η)
    (hl : s'.leading = s.leading + pushPairing d f n η) :
    relativeSymmetricNondegenerate d s ↔ relativeSymmetricNondegenerate d s' := by
  have sq : ∀ a : ℤ, orientationSign a * orientationSign a = 1 := fun a => by
    unfold orientationSign
    split <;> simp
  let h₁ : ∀ i j, (ComplexShape.down ℤ).Rel j i →
      ((projectiveDualChain d (n-1) X).X i ⟶ X.X j) := fun i j hij =>
    orientationSign (n-1-i) • η ⟨(n-1-i, j), by
      change i+1 = j at hij
      dsimp
      omega⟩
  have e₁ : s'.boundaryStructure.chainMap d =
      Homotopy.nullHomotopicMap' h₁ + s.boundaryStructure.chainMap d := by
    apply HomologicalComplex.Hom.ext
    funext i
    have r₁ : (ComplexShape.down ℤ).Rel i (i-1) := by
      change i-1+1 = i
      omega
    have r₂ : (ComplexShape.down ℤ).Rel (i+1) i := rfl
    change s'.boundaryStructure.leading ⟨(n-1-i, i), by dsimp; omega⟩ =
      (show (projectiveDualChain d (n-1) X).X i ⟶ X.X i from
          (Homotopy.nullHomotopicMap' h₁).f i) +
        (show (projectiveDualChain d (n-1) X).X i ⟶ X.X i from
          s.boundaryStructure.leading ⟨(n-1-i, i), by dsimp; omega⟩)
    rw [Homotopy.nullHomotopicMap'_f r₂ r₁, hb]
    change s.boundaryStructure.leading ⟨(n-1-i, i), _⟩ +
      pairingBoundary d X n η ⟨(n-1-i, i), by dsimp; omega⟩ = _
    refine (add_comm _ _).trans (congrArg₂ (· + ·) ?_ rfl)
    have c₁ : ∀ (a : ℤ) (ha : a = n-1-i+1) (hp : a+i = n),
        projectiveAdjoint d (X.d a (n-1-i)) ≫ η ⟨(a, i), hp⟩ =
          projectiveAdjoint d (X.d (n-1-i+1) (n-1-i)) ≫
            η ⟨(n-1-i+1, i), by dsimp; omega⟩ := fun a ha hp => by
      subst ha
      rfl
    have c₂ := c₁ (n-1-(i-1)) (by ring) (by omega)
    change projectiveAdjoint d (X.d (n-1-i+1) (n-1-i)) ≫ η ⟨(n-1-i+1, i), _⟩ +
        orientationSign (n-1-i) • (η ⟨(n-1-i, i+1), by dsimp; omega⟩ ≫ X.d (i+1) i) =
      (projectiveDualChain d (n-1) X).d i (i-1) ≫ h₁ (i-1) i r₁ + h₁ i (i+1) r₂ ≫ X.d (i+1) i
    have s₁ : orientationSign (n-1-i+1) = orientationSign (n-1-(i-1)) :=
      congrArg orientationSign (by ring)
    refine congrArg₂ (· + ·) (c₂.symm.trans ?_)
      (show orientationSign (n-1-i) • (η ⟨(n-1-i, i+1), by dsimp; omega⟩ ≫ X.d (i+1) i) =
        h₁ i (i+1) r₂ ≫ X.d (i+1) i from (zsmul_comp _ _ _).symm)
    change _ = (orientationSign (n-1-i+1) • projectiveAdjoint d (X.d (n-1-(i-1)) (n-1-i))) ≫
      (orientationSign (n-1-(i-1)) • η ⟨(n-1-(i-1), i), by change n-1-(i-1)+i = n; omega⟩)
    rw [s₁, zsmul_comp, comp_zsmul, smul_smul, sq, one_smul]
  let h₂ : ∀ i j, (ComplexShape.down ℤ).Rel j i →
      ((projectiveDualChain d n Y).X i ⟶ (homotopyCofiber f).X j) := fun i j hij =>
    projectiveAdjoint d (f.f (n-i)) ≫ η ⟨(n-i, i), by dsimp; omega⟩ ≫ inlX f i j hij
  have e₂ : relativeStructureChainMap d s' =
      Homotopy.nullHomotopicMap' h₂ + relativeStructureChainMap d s := by
    apply HomologicalComplex.Hom.ext
    funext i
    have r₁ : (ComplexShape.down ℤ).Rel i (i-1) := by
      change i-1+1 = i
      omega
    have r₂ : (ComplexShape.down ℤ).Rel (i+1) i := rfl
    change s'.relativeComponent d i =
      (Homotopy.nullHomotopicMap' h₂).f i + s.relativeComponent d i
    rw [Homotopy.nullHomotopicMap'_f r₂ r₁]
    unfold RelativeSymmetricStructure.relativeComponent
    rw [hb, hl]
    change (orientationSign (n-i+1) • (projectiveAdjoint d (f.f (n-i)) ≫
          (s.boundaryStructure.leading ⟨(n-i, i-1), by dsimp; omega⟩ +
            pairingBoundary d X n η ⟨(n-i, i-1), _⟩))) ≫ inlX f (i-1) i r₁ +
        (s.leading ⟨(n-i, i), by dsimp; omega⟩ +
          pushPairing d f n η ⟨(n-i, i), _⟩) ≫ inrX f i =
      (show (projectiveDualChain d n Y).X i ⟶ (homotopyCofiber f).X i from
          (projectiveDualChain d n Y).d i (i-1) ≫ h₂ (i-1) i r₁) +
        (show (projectiveDualChain d n Y).X i ⟶ (homotopyCofiber f).X i from
          h₂ i (i+1) r₂ ≫ (homotopyCofiber f).d (i+1) i) +
        (show (projectiveDualChain d n Y).X i ⟶ (homotopyCofiber f).X i from
          (orientationSign (n-i+1) • (projectiveAdjoint d (f.f (n-i)) ≫
              s.boundaryStructure.leading ⟨(n-i, i-1), by dsimp; omega⟩)) ≫ inlX f (i-1) i r₁ +
            s.leading ⟨(n-i, i), by dsimp; omega⟩ ≫ inrX f i)
    have key : (orientationSign (n-i+1) • (projectiveAdjoint d (f.f (n-i)) ≫
            pairingBoundary d X n η ⟨(n-i, i-1), by change n-i+(i-1) = n-1; omega⟩)) ≫ inlX f (i-1) i r₁ +
          pushPairing d f n η ⟨(n-i, i), by dsimp; omega⟩ ≫ inrX f i =
        (show (projectiveDualChain d n Y).X i ⟶ (homotopyCofiber f).X i from
            (projectiveDualChain d n Y).d i (i-1) ≫ h₂ (i-1) i r₁) +
          (show (projectiveDualChain d n Y).X i ⟶ (homotopyCofiber f).X i from
            h₂ i (i+1) r₂ ≫ (homotopyCofiber f).d (i+1) i) := by
      have c : ∀ (a b : ℤ) (ha : a = n-i+1) (hbi : b = i-1) (hp : a+b = n),
          HEq (projectiveAdjoint d (Y.d a (n-i)) ≫ projectiveAdjoint d (f.f a) ≫
              η ⟨(a, b), hp⟩)
            (projectiveAdjoint d (f.f (n-i)) ≫ projectiveAdjoint d (X.d (n-i+1) (n-i)) ≫
              η ⟨(n-i+1, i-1), by dsimp; omega⟩) := fun a b ha hbi hp => by
        subst ha hbi
        apply heq_of_eq
        rw [← Category.assoc, ← Category.assoc, ← projectiveAdjoint_comp,
          ← projectiveAdjoint_comp, f.comm]
      have c' := eq_of_heq (c (n-(i-1)) (i-1) (by ring) rfl (by omega))
      have d₁ : (projectiveDualChain d n Y).d i (i-1) ≫ h₂ (i-1) i r₁ =
          orientationSign (n-i+1) • ((projectiveAdjoint d (f.f (n-i)) ≫
            projectiveAdjoint d (X.d (n-i+1) (n-i)) ≫
              η ⟨(n-i+1, i-1), by dsimp; omega⟩) ≫ inlX f (i-1) i r₁) := by
        change (orientationSign (n-i+1) • projectiveAdjoint d (Y.d (n-(i-1)) (n-i))) ≫
            (projectiveAdjoint d (f.f (n-(i-1))) ≫ η ⟨(n-(i-1), i-1), _⟩ ≫
              inlX f (i-1) i r₁) = _
        rw [zsmul_comp, ← c']
        simp only [Category.assoc]
      have d₂ : h₂ i (i+1) r₂ ≫ (homotopyCofiber f).d (i+1) i =
          -((projectiveAdjoint d (f.f (n-i)) ≫ η ⟨(n-i, i), by dsimp; omega⟩ ≫
              X.d i (i-1)) ≫ inlX f (i-1) i r₁) +
            (projectiveAdjoint d (f.f (n-i)) ≫ η ⟨(n-i, i), by dsimp; omega⟩ ≫ f.f i) ≫
              inrX f i := by
        change (projectiveAdjoint d (f.f (n-i)) ≫ η ⟨(n-i, i), _⟩ ≫ inlX f i (i+1) r₂) ≫
          homotopyCofiber.d f (i+1) i = _
        simp only [Category.assoc]
        rw [inlX_d f (i+1) i (i-1) r₂ r₁]
        simp only [comp_add, comp_neg]
      rw [d₁, d₂]
      change (orientationSign (n-i+1) • (projectiveAdjoint d (f.f (n-i)) ≫
          (projectiveAdjoint d (X.d (n-i+1) (n-i)) ≫ η ⟨(n-i+1, i-1), by dsimp; omega⟩ +
            orientationSign (n-i) • (η ⟨(n-i, i-1+1), by dsimp; omega⟩ ≫
              X.d (i-1+1) (i-1))))) ≫ inlX f (i-1) i r₁ +
        (projectiveAdjoint d (f.f (n-i)) ≫ η ⟨(n-i, i), by dsimp; omega⟩ ≫ f.f i) ≫
          inrX f i = _
      have c₆ : ∀ (b : ℤ) (hbi : b = i) (hp : n-i+b = n),
          η ⟨(n-i, b), hp⟩ ≫ X.d b (i-1) =
            η ⟨(n-i, i), by dsimp; omega⟩ ≫ X.d i (i-1) := fun b hbi hp => by
        subst hbi
        rfl
      have s₂ : orientationSign (n-i+1) * orientationSign (n-i) = -1 := by
        rw [orientationSign_succ, neg_mul, sq]
      rw [c₆ (i-1+1) (by ring) (by omega)]
      simp only [comp_add, comp_zsmul, smul_add, smul_smul, s₂, neg_one_zsmul, add_comp,
        neg_comp, zsmul_comp, Category.assoc]
      abel
    rw [← key]
    simp only [comp_add, smul_add, add_comp]
    abel
  rw [relativeSymmetricNondegenerate_iff, relativeSymmetricNondegenerate_iff]
  have H₁ : Homotopy (s'.boundaryStructure.chainMap d) (s.boundaryStructure.chainMap d) :=
    (Homotopy.ofEq e₁).trans
      (((Homotopy.nullHomotopy' h₁).add (Homotopy.refl _)).trans (Homotopy.ofEq (zero_add _)))
  have H₂ : Homotopy (relativeStructureChainMap d s') (relativeStructureChainMap d s) :=
    (Homotopy.ofEq e₂).trans
      (((Homotopy.nullHomotopy' h₂).add (Homotopy.refl _)).trans (Homotopy.ofEq (zero_add _)))
  exact and_congr
    ⟨homotopyEquivalences_of_homotopy H₁.symm, homotopyEquivalences_of_homotopy H₁⟩
    ⟨homotopyEquivalences_of_homotopy H₂.symm, homotopyEquivalences_of_homotopy H₂⟩

end AdditiveAdjoint

variable {Y : Type} [TopologicalSpace Y] {Z : Type} [TopologicalSpace Z] (f : C(Z, Y))

abbrev IsVertexChain (K : ChainComplex (Karoubi (PathMatrix Y)) ℤ)
    (v : ∀ (p : ℕ) (σ : C(Simplex p, Z)),
      pathObj (f (σ (FunctionSimplex.stdSimplex.vertex 0))) ⟶ K.X p) : Prop :=
  (∀ (p : ℕ) (σ : C(Simplex (p+1), Z)), v (p+1) σ ≫ K.d (p+1 : ℕ) p =
      ∑ i : Fin (p+2), (-1 : ℤ)^i.val •
        (pathHom (singularEdge f σ (FunctionSimplex.stdSimplex.vertex 0)
          (facet i (FunctionSimplex.stdSimplex.vertex 0))) ≫ v p (σ.comp (facet i)))) ∧
    ∀ σ : C(Simplex 0, Z), v 0 σ ≫ K.d 0 (-1) = 0

section Average

variable (K : ChainComplex (Karoubi (PathMatrix Y)) ℤ)
  (v : ∀ (p : ℕ) (σ : C(Simplex p, Z)),
    pathObj (f (σ (FunctionSimplex.stdSimplex.vertex 0))) ⟶ K.X p)

def averageDiagonal (n : ℤ) (z : ∀ p : ℕ, Chains ℤ Z p) :
    AdditiveAdjoint.GradedPairing (pathMatrixAdjoint Y) K n :=
  AdditiveAdjoint.averageGradedPairing (pathMatrixAdjoint Y)
    (AdditiveAdjoint.karoubiComplexUniqueHalf (C := PathMatrix Y)) K n
    (cycleDiagonal f K v n z)

theorem cycleDiagonal_congr (n : ℤ) (z w : ∀ p : ℕ, Chains ℤ Z p)
    (h : ∀ p : ℕ, (p : ℤ) = n → z p = w p) : cycleDiagonal f K v n z = cycleDiagonal f K v n w := by
  funext t
  by_cases ht : 0 ≤ t.val.1 ∧ 0 ≤ t.val.2
  · have e : ((t.val.1.toNat + t.val.2.toNat : ℕ) : ℤ) = n := by
      have := t.property
      omega
    unfold cycleDiagonal
    rw [dite_eq_left ht, dite_eq_left ht, h _ e]
  · rw [cycleDiagonal_neg f K v n z t ht, cycleDiagonal_neg f K v n w t ht]

theorem pushPairing_halfPairing {X X' : AdditiveAdjoint.ProjectiveChain (C := PathMatrix Y)}
    (g : X ⟶ X') (n : ℤ) (p : AdditiveAdjoint.GradedPairing (pathMatrixAdjoint Y) X n) :
    AdditiveAdjoint.pushPairing (pathMatrixAdjoint Y) g n
        (AdditiveAdjoint.halfPairing (pathMatrixAdjoint Y)
          (AdditiveAdjoint.karoubiComplexUniqueHalf (C := PathMatrix Y)) X n p) =
      AdditiveAdjoint.halfPairing (pathMatrixAdjoint Y)
        (AdditiveAdjoint.karoubiComplexUniqueHalf (C := PathMatrix Y)) X' n
        (AdditiveAdjoint.pushPairing (pathMatrixAdjoint Y) g n p) := by
  refine (AdditiveAdjoint.gradedPairingUniqueHalf (pathMatrixAdjoint Y)
    (AdditiveAdjoint.karoubiComplexUniqueHalf (C := PathMatrix Y)) X' n).injective ?_
  refine ((map_add _ _ _).symm.trans (congrArg _
    (AdditiveAdjoint.halfPairing_double _ _ _ _ _))).trans
      (AdditiveAdjoint.halfPairing_double _ _ _ _ _).symm

theorem pushPairing_averageGradedPairing
    {X X' : AdditiveAdjoint.ProjectiveChain (C := PathMatrix Y)} (g : X ⟶ X') (n : ℤ)
    (p : AdditiveAdjoint.GradedPairing (pathMatrixAdjoint Y) X n) :
    AdditiveAdjoint.pushPairing (pathMatrixAdjoint Y) g n
        (AdditiveAdjoint.averageGradedPairing (pathMatrixAdjoint Y)
          (AdditiveAdjoint.karoubiComplexUniqueHalf (C := PathMatrix Y)) X n p) =
      AdditiveAdjoint.averageGradedPairing (pathMatrixAdjoint Y)
        (AdditiveAdjoint.karoubiComplexUniqueHalf (C := PathMatrix Y)) X' n
        (AdditiveAdjoint.pushPairing (pathMatrixAdjoint Y) g n p) := by
  refine (pushPairing_halfPairing g n _).trans (congrArg (AdditiveAdjoint.halfPairing
    (pathMatrixAdjoint Y) (AdditiveAdjoint.karoubiComplexUniqueHalf (C := PathMatrix Y)) _ n) ?_)
  refine (map_add _ _ _).trans (congrArg (_ + ·) ?_)
  exact (AdditiveAdjoint.pushPairing_transpose _ g n p).symm

theorem pushPairing_averageDiagonal {W : Type} [TopologicalSpace W] (ι : C(W, Z))
    (L : ChainComplex (Karoubi (PathMatrix Y)) ℤ)
    (w : ∀ (p : ℕ) (σ : C(Simplex p, W)),
      pathObj (f (ι (σ (FunctionSimplex.stdSimplex.vertex 0)))) ⟶ L.X p)
    (g : L ⟶ K) (hv : ∀ p σ, v p (ι.comp σ) = w p σ ≫ g.f p) (n : ℤ)
    (z : ∀ p : ℕ, Chains ℤ W p) :
    AdditiveAdjoint.pushPairing (pathMatrixAdjoint Y) g n (averageDiagonal (f.comp ι) L w n z) =
      averageDiagonal f K v n (fun p => push ℤ ι p (z p)) := by
  refine (pushPairing_averageGradedPairing g n _).trans (congrArg _ ?_)
  refine pushPairing_cycleDiagonal f K v ι (f.comp ι) rfl L w g (fun p σ => ?_) n z
  exact (hv p σ).trans (Category.id_comp _).symm

theorem pushPairing_averageDiagonal_self (L : ChainComplex (Karoubi (PathMatrix Y)) ℤ)
    (w : ∀ (p : ℕ) (σ : C(Simplex p, Z)),
      pathObj (f (σ (FunctionSimplex.stdSimplex.vertex 0))) ⟶ L.X p)
    (g : L ⟶ K) (hv : ∀ p σ, v p σ = w p σ ≫ g.f p) (n : ℤ) (z : ∀ p : ℕ, Chains ℤ Z p) :
    AdditiveAdjoint.pushPairing (pathMatrixAdjoint Y) g n (averageDiagonal f L w n z) =
      averageDiagonal f K v n z := by
  refine (pushPairing_averageGradedPairing g n _).trans (congrArg _ ?_)
  refine (pushPairing_cycleDiagonal f K v (ContinuousMap.id Z) f rfl L w g (fun p σ => ?_) n z).trans
    (congrArg _ (funext fun p => ?_))
  · exact (hv p σ).trans (Category.id_comp _).symm
  · exact push_id ℤ p (z p)

theorem pairingBoundary_averageDiagonal (hv : IsVertexChain f K v) (n : ℤ)
    (z w : ∀ p : ℕ, Chains ℤ Z p)
    (hw : ∀ p : ℕ, (p : ℤ) = n-1 → boundary ℤ p (z (p+1)) = w p) :
    AdditiveAdjoint.pairingBoundary (pathMatrixAdjoint Y) K n (averageDiagonal f K v n z) =
      averageDiagonal f K v (n-1) w := by
  refine (AdditiveAdjoint.averageGradedPairing_boundary _ _ _ _ _).trans (congrArg _ ?_)
  exact (pairingBoundary_cycleDiagonal f K v hv.1 hv.2 n z
    (fun p => boundary ℤ p (z (p+1))) (fun _ _ => rfl)).trans (cycleDiagonal_congr f K v _ _ _ hw)

end Average

section Structure

variable {W : Type} [TopologicalSpace W] (ι : C(W, Z))
  {K : ChainComplex (Karoubi (PathMatrix Y)) ℤ}
  {v : ∀ (p : ℕ) (σ : C(Simplex p, Z)),
    pathObj (f (σ (FunctionSimplex.stdSimplex.vertex 0))) ⟶ K.X p}
  {B : ChainComplex (Karoubi (PathMatrix Y)) ℤ}
  {u : ∀ (p : ℕ) (σ : C(Simplex p, W)),
    pathObj (f (ι (σ (FunctionSimplex.stdSimplex.vertex 0)))) ⟶ B.X p}
  {g : B ⟶ K}

structure VertexPair (K : ChainComplex (Karoubi (PathMatrix Y)) ℤ)
    (v : ∀ (p : ℕ) (σ : C(Simplex p, Z)),
      pathObj (f (σ (FunctionSimplex.stdSimplex.vertex 0))) ⟶ K.X p)
    (B : ChainComplex (Karoubi (PathMatrix Y)) ℤ)
    (u : ∀ (p : ℕ) (σ : C(Simplex p, W)),
      pathObj (f (ι (σ (FunctionSimplex.stdSimplex.vertex 0)))) ⟶ B.X p)
    (g : B ⟶ K) : Prop where
  chain : IsVertexChain f K v
  boundaryChain : IsVertexChain (f.comp ι) B u
  split : ∀ i, IsSplitMono (g.f i)
  compatible : ∀ p σ, v p (ι.comp σ) = u p σ ≫ g.f p

variable {f ι}

def vertexStructure (h : VertexPair f ι K v B u g) (n : ℤ) (z : ∀ p : ℕ, Chains ℤ Z p)
    (y : ∀ p : ℕ, Chains ℤ W p)
    (hz : ∀ p : ℕ, (p : ℤ) = n-1 → boundary ℤ p (z (p+1)) = push ℤ ι p (y p)) :
    AdditiveAdjoint.RelativeSymmetricStructure (pathMatrixAdjoint Y) g n :=
  relativeOfSymmetric (pathMatrixAdjoint Y) g h.split n (averageDiagonal (f.comp ι) B u (n-1) y)
    (averageDiagonal f K v n z) (AdditiveAdjoint.averageGradedPairing_transpose _ _ _ _ _)
    (AdditiveAdjoint.averageGradedPairing_transpose _ _ _ _ _)
    ((pairingBoundary_averageDiagonal f K v h.chain n z (fun p => push ℤ ι p (y p)) hz).trans
      (pushPairing_averageDiagonal f K v ι B u g h.compatible (n-1) y).symm)

def IsNondegeneratePair (h : VertexPair f ι K v B u g) (n : ℤ) (z : ∀ p : ℕ, Chains ℤ Z p)
    (y : ∀ p : ℕ, Chains ℤ W p)
    (hz : ∀ p : ℕ, (p : ℤ) = n-1 → boundary ℤ p (z (p+1)) = push ℤ ι p (y p)) : Prop :=
  AdditiveAdjoint.relativeSymmetricNondegenerate (pathMatrixAdjoint Y) (vertexStructure h n z y hz)

theorem isNondegeneratePair_iff_of_map {K' B' : ChainComplex (Karoubi (PathMatrix Y)) ℤ}
    {v' : ∀ (p : ℕ) (σ : C(Simplex p, Z)),
      pathObj (f (σ (FunctionSimplex.stdSimplex.vertex 0))) ⟶ K'.X p}
    {u' : ∀ (p : ℕ) (σ : C(Simplex p, W)),
      pathObj (f (ι (σ (FunctionSimplex.stdSimplex.vertex 0)))) ⟶ B'.X p}
    {g' : B' ⟶ K'} (h : VertexPair f ι K v B u g) (h' : VertexPair f ι K' v' B' u' g')
    (a : B ⟶ B') (b : K ⟶ K') (sq : g ≫ b = a ≫ g')
    (ha : homotopyEquivalences _ _ a) (hb : homotopyEquivalences _ _ b)
    (hu : ∀ p σ, u' p σ = u p σ ≫ a.f p) (hv : ∀ p σ, v' p σ = v p σ ≫ b.f p) (n : ℤ)
    (z : ∀ p : ℕ, Chains ℤ Z p) (y : ∀ p : ℕ, Chains ℤ W p)
    (hz : ∀ p : ℕ, (p : ℤ) = n-1 → boundary ℤ p (z (p+1)) = push ℤ ι p (y p)) :
    IsNondegeneratePair h n z y hz ↔ IsNondegeneratePair h' n z y hz :=
  AdditiveAdjoint.relativeSymmetricNondegenerate_iff_of_push (pathMatrixAdjoint Y)
    (vertexStructure h n z y hz) (vertexStructure h' n z y hz) a b sq
    (pushPairing_averageDiagonal_self (f.comp ι) B' u' B u a hu (n-1) y).symm
    (pushPairing_averageDiagonal_self f K' v' K v b hv n z).symm ha hb

end Structure

section Path

variable (X : ChainComplex (Karoubi (PathMatrix Y)) ℤ)

def coverPath : ChainComplex (Karoubi (PathMatrix Y)) ℤ :=
  ChainComplex.of (fun j => X.X j ⊞ X.X (j+1))
    (fun j => biprod.lift (biprod.fst ≫ X.d (j+1) j)
      (biprod.fst - biprod.snd ≫ X.d (j+1+1) (j+1))) (fun j => by
    refine biprod.hom_ext _ _ ?_ ?_
    · simp only [Category.assoc, biprod.lift_fst, zero_comp]
      rw [← Category.assoc, biprod.lift_fst, Category.assoc, X.d_comp_d, comp_zero]
    · simp only [Category.assoc, biprod.lift_snd, zero_comp, comp_sub]
      rw [biprod.lift_fst, ← Category.assoc, biprod.lift_snd, sub_comp, Category.assoc,
        X.d_comp_d, comp_zero, sub_zero, sub_self])

theorem coverPath_d (j : ℤ) : (coverPath X).d (j+1) j =
    biprod.lift (biprod.fst ≫ X.d (j+1) j)
      (biprod.fst - biprod.snd ≫ X.d (j+1+1) (j+1)) := by
  dsimp only [coverPath]
  exact ChainComplex.of_d _ (fun j => biprod.lift (biprod.fst ≫ X.d (j+1) j)
    (biprod.fst - biprod.snd ≫ X.d (j+1+1) (j+1))) j

def coverPathProjection : coverPath X ⟶ X where
  f _ := biprod.fst
  comm' i j h := by
    obtain rfl : j+1 = i := h
    rw [coverPath_d]
    exact (biprod.lift_fst _ _).symm

variable {X}

def coverPathMap {X' : ChainComplex (Karoubi (PathMatrix Y)) ℤ} (φ : X ⟶ X') :
    coverPath X ⟶ coverPath X' where
  f j := biprod.map (φ.f j) (φ.f (j+1))
  comm' i j h := by
    obtain rfl : j+1 = i := h
    rw [coverPath_d, coverPath_d]
    refine biprod.hom_ext _ _ ?_ ?_
    · erw [Category.assoc, biprod.lift_fst, Category.assoc, biprod.map_fst, ← Category.assoc,
        biprod.map_fst, Category.assoc, φ.comm]
      erw [biprod.lift_fst_assoc, Category.assoc]
    · erw [Category.assoc, biprod.lift_snd, Category.assoc, biprod.map_snd,
        ← Category.assoc (biprod.lift _ _), biprod.lift_snd, comp_sub, sub_comp, biprod.map_fst,
        Category.assoc, biprod.map_snd_assoc, φ.comm]
      rfl

variable (X)

theorem biprod_path_identity {V : Type*} [Category* V] [Preadditive V] [HasBinaryBiproducts V]
    {P Q R S : V} (a : Q ⟶ P) (b : R ⟶ Q) (c : S ⟶ R) :
    𝟙 (Q ⊞ R) =
      biprod.lift (biprod.fst ≫ a) (biprod.fst - biprod.snd ≫ b) ≫
          (biprod.snd ≫ (biprod.inl : Q ⟶ Q ⊞ R)) +
        (biprod.snd ≫ (biprod.inl : R ⟶ R ⊞ S)) ≫
          biprod.lift (biprod.fst ≫ b) (biprod.fst - biprod.snd ≫ c) := by
  refine biprod.hom_ext _ _ ?_ ?_
  · rw [Category.id_comp, add_comp]
    simp only [Category.assoc, biprod.inl_fst, Category.comp_id, biprod.lift_fst,
      biprod.lift_snd, biprod.inl_fst_assoc]
    abel
  · rw [Category.id_comp, add_comp]
    simp only [Category.assoc, biprod.inl_snd, comp_zero, zero_add, biprod.lift_snd, comp_sub,
      biprod.inl_snd_assoc, zero_comp, sub_zero, biprod.inl_fst, Category.comp_id]

def coverPathContractionHom (i j : ℤ) (h : (ComplexShape.down ℤ).Rel j i) :
    (coverPath X).X i ⟶ (coverPath X).X j :=
  (biprod.snd : X.X i ⊞ X.X (i+1) ⟶ X.X (i+1)) ≫ (X.XIsoOfEq h).hom ≫
    (biprod.inl : X.X j ⟶ X.X j ⊞ X.X (j+1))

theorem coverPath_id : 𝟙 (coverPath X) =
    Homotopy.nullHomotopicMap' (coverPathContractionHom X) := by
  apply HomologicalComplex.Hom.ext
  funext i
  obtain ⟨j, rfl⟩ : ∃ j, i = j+1 := ⟨i-1, by omega⟩
  rw [Homotopy.nullHomotopicMap'_f (show (ComplexShape.down ℤ).Rel (j+1+1) (j+1) from rfl)
    (show (ComplexShape.down ℤ).Rel (j+1) j from rfl)]
  have e : ∀ k : ℤ, coverPathContractionHom X k (k+1) rfl =
      (biprod.snd : X.X k ⊞ X.X (k+1) ⟶ X.X (k+1)) ≫
        (biprod.inl : X.X (k+1) ⟶ X.X (k+1) ⊞ X.X (k+1+1)) := fun k => by
    unfold coverPathContractionHom
    rw [HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom]
    exact congrArg (CategoryStruct.comp biprod.snd) (Category.id_comp _)
  rw [e, e, coverPath_d, coverPath_d, HomologicalComplex.id_f]
  exact biprod_path_identity _ _ _

def coverPathContraction : Homotopy (𝟙 (coverPath X)) 0 :=
  (Homotopy.ofEq (coverPath_id X)).trans (Homotopy.nullHomotopy' _)

theorem lift_coverPath_d {P : Karoubi (PathMatrix Y)} (i j : ℤ) (h : j+1 = i) (a : P ⟶ X.X i)
    (b : P ⟶ X.X (i+1)) (h₁ : a ≫ X.d i j = 0) (h₂ : a = b ≫ X.d (i+1) i) :
    biprod.lift a b ≫ (coverPath X).d i j = 0 := by
  subst h
  rw [coverPath_d]
  refine biprod.hom_ext _ _ ?_ ?_
  · erw [Category.assoc, biprod.lift_fst, ← Category.assoc, biprod.lift_fst, zero_comp, h₁]
  · erw [Category.assoc, biprod.lift_snd, comp_sub, biprod.lift_fst, ← Category.assoc,
      biprod.lift_snd, zero_comp, ← h₂, sub_self]

def coverCylinderFirst : X ⊞ coverPath X ⟶ X := biprod.fst

def coverCylinderZeroth : X ⊞ coverPath X ⟶ X :=
  biprod.fst + biprod.snd ≫ coverPathProjection X

theorem coverCylinderFirst_homotopyEquivalences :
    homotopyEquivalences _ _ (coverCylinderFirst X) := by
  refine ⟨{ hom := coverCylinderFirst X
            inv := biprod.inl
            homotopyHomInvId := ?_
            homotopyInvHomId := Homotopy.ofEq biprod.inl_fst }, rfl⟩
  have h : Homotopy ((biprod.snd : X ⊞ coverPath X ⟶ coverPath X) ≫
      (biprod.inr : coverPath X ⟶ X ⊞ coverPath X)) 0 := by
    have c := ((coverPathContraction X).compRight
      (biprod.inr : coverPath X ⟶ X ⊞ coverPath X)).compLeft
      (biprod.snd : X ⊞ coverPath X ⟶ coverPath X)
    exact (Homotopy.ofEq (by rw [Category.id_comp])).trans
      (c.trans (Homotopy.ofEq (by rw [zero_comp, comp_zero])))
  have e : coverCylinderFirst X ≫ biprod.inl +
      (biprod.snd : X ⊞ coverPath X ⟶ coverPath X) ≫ biprod.inr = 𝟙 _ := biprod.total
  exact (Homotopy.ofEq (add_zero _).symm).trans
    (((Homotopy.refl _).add h.symm).trans (Homotopy.ofEq e))

def coverCylinderShear : X ⊞ coverPath X ≅ X ⊞ coverPath X where
  hom := biprod.lift (coverCylinderZeroth X) biprod.snd
  inv := biprod.lift (biprod.fst - biprod.snd ≫ coverPathProjection X) biprod.snd
  hom_inv_id := by
    refine biprod.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, biprod.lift_fst, comp_sub, ← Category.assoc, biprod.lift_snd,
        biprod.lift_fst, Category.id_comp]
      exact add_sub_cancel_right _ _
    · rw [Category.assoc, biprod.lift_snd, biprod.lift_snd, Category.id_comp]
  inv_hom_id := by
    refine biprod.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, biprod.lift_fst, Category.id_comp]
      unfold coverCylinderZeroth
      rw [comp_add, biprod.lift_fst, ← Category.assoc, biprod.lift_snd]
      exact sub_add_cancel _ _
    · rw [Category.assoc, biprod.lift_snd, biprod.lift_snd, Category.id_comp]

theorem coverCylinderZeroth_homotopyEquivalences :
    homotopyEquivalences _ _ (coverCylinderZeroth X) := by
  have e : coverCylinderZeroth X = (coverCylinderShear X).hom ≫ coverCylinderFirst X :=
    (biprod.lift_fst _ _).symm
  rw [e]
  exact MorphismProperty.comp_mem _ _ _ ⟨HomotopyEquiv.ofIso (coverCylinderShear X), rfl⟩
    (coverCylinderFirst_homotopyEquivalences X)

end Path

section Homotopy

variable {W : Type} [TopologicalSpace W] {ι : C(W, Z)} {f}
  {K : ChainComplex (Karoubi (PathMatrix Y)) ℤ}

structure IsVertexHomotopy
    (v v' : ∀ (p : ℕ) (σ : C(Simplex p, Z)),
      pathObj (f (σ (FunctionSimplex.stdSimplex.vertex 0))) ⟶ K.X p)
    (H : ∀ (p : ℕ) (σ : C(Simplex p, Z)),
      pathObj (f (σ (FunctionSimplex.stdSimplex.vertex 0))) ⟶ K.X (p+1)) : Prop where
  zero : ∀ σ : C(Simplex 0, Z), v 0 σ - v' 0 σ = H 0 σ ≫ K.d (0+1) 0
  succ : ∀ (p : ℕ) (σ : C(Simplex (p+1), Z)), v (p+1) σ - v' (p+1) σ =
    H (p+1) σ ≫ K.d ((p+1 : ℕ)+1) (p+1 : ℕ) +
      ∑ i : Fin (p+2), (-1 : ℤ)^i.val •
        (pathHom (singularEdge f σ (FunctionSimplex.stdSimplex.vertex 0)
          (facet i (FunctionSimplex.stdSimplex.vertex 0))) ≫ H p (σ.comp (facet i)) :
            pathObj (f (σ (FunctionSimplex.stdSimplex.vertex 0))) ⟶ K.X (p+1 : ℕ))

variable (K) in
def cylinderVertex
    (v v' : ∀ (p : ℕ) (σ : C(Simplex p, Z)),
      pathObj (f (σ (FunctionSimplex.stdSimplex.vertex 0))) ⟶ K.X p)
    (H : ∀ (p : ℕ) (σ : C(Simplex p, Z)),
      pathObj (f (σ (FunctionSimplex.stdSimplex.vertex 0))) ⟶ K.X (p+1))
    (p : ℕ) (σ : C(Simplex p, Z)) :
    pathObj (f (σ (FunctionSimplex.stdSimplex.vertex 0))) ⟶ (K ⊞ coverPath K).X p :=
  v' p σ ≫ (biprod.inl : K ⟶ K ⊞ coverPath K).f p +
    biprod.lift (v p σ - v' p σ) (H p σ) ≫ (biprod.inr : coverPath K ⟶ K ⊞ coverPath K).f p

theorem cylinderVertex_first
    (v v' : ∀ (p : ℕ) (σ : C(Simplex p, Z)),
      pathObj (f (σ (FunctionSimplex.stdSimplex.vertex 0))) ⟶ K.X p)
    (H : ∀ (p : ℕ) (σ : C(Simplex p, Z)),
      pathObj (f (σ (FunctionSimplex.stdSimplex.vertex 0))) ⟶ K.X (p+1))
    (p : ℕ) (σ : C(Simplex p, Z)) :
    cylinderVertex K v v' H p σ ≫ (coverCylinderFirst K).f p = v' p σ := by
  have h₁ : (biprod.inl : K ⟶ K ⊞ coverPath K).f p ≫ (coverCylinderFirst K).f p = 𝟙 _ :=
    congrArg (fun φ : K ⟶ K => φ.f p) (biprod.inl_fst (X := K) (Y := coverPath K))
  have h₂ : (biprod.inr : coverPath K ⟶ K ⊞ coverPath K).f p ≫ (coverCylinderFirst K).f p = 0 :=
    congrArg (fun φ : coverPath K ⟶ K => φ.f p) (biprod.inr_fst (X := K) (Y := coverPath K))
  unfold cylinderVertex
  erw [add_comp, Category.assoc, Category.assoc, h₁, h₂, comp_zero, add_zero, Category.comp_id]

theorem cylinderVertex_zeroth
    (v v' : ∀ (p : ℕ) (σ : C(Simplex p, Z)),
      pathObj (f (σ (FunctionSimplex.stdSimplex.vertex 0))) ⟶ K.X p)
    (H : ∀ (p : ℕ) (σ : C(Simplex p, Z)),
      pathObj (f (σ (FunctionSimplex.stdSimplex.vertex 0))) ⟶ K.X (p+1))
    (p : ℕ) (σ : C(Simplex p, Z)) :
    cylinderVertex K v v' H p σ ≫ (coverCylinderZeroth K).f p = v p σ := by
  have h₁ : (biprod.inl : K ⟶ K ⊞ coverPath K).f p ≫ (coverCylinderZeroth K).f p = 𝟙 _ := by
    have e : (biprod.inl : K ⟶ K ⊞ coverPath K) ≫ coverCylinderZeroth K = 𝟙 _ := by
      unfold coverCylinderZeroth
      rw [comp_add, biprod.inl_fst, biprod.inl_snd_assoc, zero_comp, add_zero]
    exact congrArg (fun φ : K ⟶ K => φ.f p) e
  have h₂ : (biprod.inr : coverPath K ⟶ K ⊞ coverPath K).f p ≫ (coverCylinderZeroth K).f p =
      (coverPathProjection K).f p := by
    have e : (biprod.inr : coverPath K ⟶ K ⊞ coverPath K) ≫ coverCylinderZeroth K =
        coverPathProjection K := by
      unfold coverCylinderZeroth
      rw [comp_add, biprod.inr_fst, biprod.inr_snd_assoc, zero_add]
    exact congrArg (fun φ : coverPath K ⟶ K => φ.f p) e
  unfold cylinderVertex
  erw [add_comp, Category.assoc, Category.assoc, h₁, h₂, Category.comp_id]
  refine (congrArg (v' p σ + ·) (biprod.lift_fst _ _)).trans ?_
  exact add_sub_cancel _ _

theorem isVertexChain_cylinder
    {v v' : ∀ (p : ℕ) (σ : C(Simplex p, Z)),
      pathObj (f (σ (FunctionSimplex.stdSimplex.vertex 0))) ⟶ K.X p}
    {H : ∀ (p : ℕ) (σ : C(Simplex p, Z)),
      pathObj (f (σ (FunctionSimplex.stdSimplex.vertex 0))) ⟶ K.X (p+1)}
    (hv : IsVertexChain f K v) (hv' : IsVertexChain f K v') (hH : IsVertexHomotopy v v' H) :
    IsVertexChain f (K ⊞ coverPath K) (cylinderVertex K v v' H) := by
  have inl_d : ∀ i j : ℤ, (biprod.inl : K ⟶ K ⊞ coverPath K).f i ≫ (K ⊞ coverPath K).d i j =
      K.d i j ≫ (biprod.inl : K ⟶ K ⊞ coverPath K).f j := fun i j =>
    (biprod.inl : K ⟶ K ⊞ coverPath K).comm i j
  have inr_d : ∀ i j : ℤ, (biprod.inr : coverPath K ⟶ K ⊞ coverPath K).f i ≫
      (K ⊞ coverPath K).d i j = (coverPath K).d i j ≫
        (biprod.inr : coverPath K ⟶ K ⊞ coverPath K).f j := fun i j =>
    (biprod.inr : coverPath K ⟶ K ⊞ coverPath K).comm i j
  have split : ∀ (p : ℕ) (σ : C(Simplex p, Z)) (j : ℤ),
      cylinderVertex K v v' H p σ ≫ (K ⊞ coverPath K).d p j =
        (v' p σ ≫ K.d p j) ≫ (biprod.inl : K ⟶ K ⊞ coverPath K).f j +
          (biprod.lift (v p σ - v' p σ) (H p σ) ≫ (coverPath K).d p j) ≫
            (biprod.inr : coverPath K ⟶ K ⊞ coverPath K).f j := fun p σ j => by
    unfold cylinderVertex
    erw [add_comp, Category.assoc, Category.assoc, inl_d, inr_d, Category.assoc, Category.assoc]
    rfl
  refine ⟨fun p σ => ?_, fun σ => ?_⟩
  · have key : biprod.lift (v (p+1) σ - v' (p+1) σ) (H (p+1) σ) ≫
        (coverPath K).d (p+1 : ℕ) p =
          ∑ i : Fin (p+2), (-1 : ℤ)^i.val •
            (pathHom (singularEdge f σ (FunctionSimplex.stdSimplex.vertex 0)
              (facet i (FunctionSimplex.stdSimplex.vertex 0))) ≫
                biprod.lift (v p (σ.comp (facet i)) - v' p (σ.comp (facet i)))
                  (H p (σ.comp (facet i)))) := by
      refine biprod.hom_ext (C := Karoubi (PathMatrix Y)) _ _ ?_ ?_
      · change (biprod.lift (v (p+1) σ - v' (p+1) σ) (H (p+1) σ) ≫
            (coverPath K).d ((p : ℤ)+1) p) ≫ biprod.fst = _
        erw [coverPath_d, Category.assoc, biprod.lift_fst, ← Category.assoc, biprod.lift_fst,
          sum_comp]
        change (v (p+1) σ - v' (p+1) σ) ≫ K.d (p+1 : ℕ) p = _
        erw [sub_comp, hv.1 p σ, hv'.1 p σ, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        erw [zsmul_comp, Category.assoc, biprod.lift_fst, comp_sub, smul_sub]
      · change (biprod.lift (v (p+1) σ - v' (p+1) σ) (H (p+1) σ) ≫
            (coverPath K).d ((p : ℤ)+1) p) ≫ biprod.snd = _
        erw [coverPath_d, Category.assoc, biprod.lift_snd, comp_sub, biprod.lift_fst,
          ← Category.assoc, biprod.lift_snd, sum_comp]
        change (v (p+1) σ - v' (p+1) σ) - H (p+1) σ ≫ K.d ((p+1 : ℕ)+1) (p+1 : ℕ) = _
        erw [hH.succ p σ, add_sub_cancel_left]
        refine Finset.sum_congr rfl fun i _ => ?_
        erw [zsmul_comp, Category.assoc, biprod.lift_snd]
    erw [split, hv'.1 p σ, key, sum_comp, sum_comp, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    erw [zsmul_comp, zsmul_comp, ← smul_add, Category.assoc, Category.assoc, ← comp_add]
    rfl
  · have key : biprod.lift (v 0 σ - v' 0 σ) (H 0 σ) ≫ (coverPath K).d 0 (-1) = 0 :=
      lift_coverPath_d K 0 (-1) (by norm_num) (v 0 σ - v' 0 σ) (H 0 σ)
        (by erw [sub_comp, hv.2, hv'.2, sub_self]) (hH.zero σ)
    have h₁ : v' 0 σ ≫ K.d 0 (-1) = 0 := hv'.2 σ
    exact (split 0 σ (-1)).trans ((congrArg₂ (· + ·)
      ((congrArg (· ≫ (biprod.inl : K ⟶ K ⊞ coverPath K).f (-1)) h₁).trans zero_comp)
      ((congrArg (· ≫ (biprod.inr : coverPath K ⟶ K ⊞ coverPath K).f (-1)) key).trans
        zero_comp)).trans (add_zero _))

variable {B : ChainComplex (Karoubi (PathMatrix Y)) ℤ}

theorem isNondegeneratePair_iff_of_homotopy
    {v v' : ∀ (p : ℕ) (σ : C(Simplex p, Z)),
      pathObj (f (σ (FunctionSimplex.stdSimplex.vertex 0))) ⟶ K.X p}
    {u u' : ∀ (p : ℕ) (σ : C(Simplex p, W)),
      pathObj (f (ι (σ (FunctionSimplex.stdSimplex.vertex 0)))) ⟶ B.X p}
    {g : B ⟶ K} (h : VertexPair f ι K v B u g) (h' : VertexPair f ι K v' B u' g)
    (H : ∀ (p : ℕ) (σ : C(Simplex p, Z)),
      pathObj (f (σ (FunctionSimplex.stdSimplex.vertex 0))) ⟶ K.X (p+1))
    (J : ∀ (p : ℕ) (σ : C(Simplex p, W)),
      pathObj (f (ι (σ (FunctionSimplex.stdSimplex.vertex 0)))) ⟶ B.X (p+1))
    (hH : IsVertexHomotopy v v' H) (hJ : IsVertexHomotopy (f := f.comp ι) u u' J)
    (compatible : ∀ p σ, H p (ι.comp σ) = J p σ ≫ g.f (p+1)) (n : ℤ)
    (z : ∀ p : ℕ, Chains ℤ Z p) (y : ∀ p : ℕ, Chains ℤ W p)
    (hz : ∀ p : ℕ, (p : ℤ) = n-1 → boundary ℤ p (z (p+1)) = push ℤ ι p (y p)) :
    IsNondegeneratePair h n z y hz ↔ IsNondegeneratePair h' n z y hz := by
  let G : B ⊞ coverPath B ⟶ K ⊞ coverPath K := biprod.map g (coverPathMap g)
  have hG₁ : G ≫ coverCylinderFirst K = coverCylinderFirst B ≫ g := biprod.map_fst _ _
  have hG₀ : G ≫ coverCylinderZeroth K = coverCylinderZeroth B ≫ g := by
    have e : coverPathMap g ≫ coverPathProjection K = coverPathProjection B ≫ g := by
      apply HomologicalComplex.Hom.ext
      funext j
      exact biprod.map_fst _ _
    change biprod.map g (coverPathMap g) ≫ (biprod.fst + biprod.snd ≫ coverPathProjection K) =
      (biprod.fst + biprod.snd ≫ coverPathProjection B) ≫ g
    rw [comp_add, add_comp, biprod.map_fst, biprod.map_snd_assoc, e, Category.assoc]
  have hGsplit : ∀ i, IsSplitMono (G.f i) := fun i => by
    have a := h.split i
    have b := h.split (i+1)
    have m : (coverPathMap g).f i ≫ biprod.map (retraction (g.f i)) (retraction (g.f (i+1))) =
        𝟙 ((coverPath B).X i) := by
      change biprod.map (g.f i) (g.f (i+1)) ≫
        biprod.map (retraction (g.f i)) (retraction (g.f (i+1))) = 𝟙 (B.X i ⊞ B.X (i+1))
      refine biprod.hom_ext _ _ ?_ ?_
      · rw [Category.assoc, biprod.map_fst, biprod.map_fst_assoc, IsSplitMono.id,
          Category.comp_id, Category.id_comp]
      · rw [Category.assoc, biprod.map_snd, biprod.map_snd_assoc, IsSplitMono.id,
          Category.comp_id, Category.id_comp]
    let r : (K ⊞ coverPath K).X i ⟶ (B ⊞ coverPath B).X i :=
      (biprod.fst : K ⊞ coverPath K ⟶ K).f i ≫ retraction (g.f i) ≫
          (biprod.inl : B ⟶ B ⊞ coverPath B).f i +
        (biprod.snd : K ⊞ coverPath K ⟶ coverPath K).f i ≫
          biprod.map (retraction (g.f i)) (retraction (g.f (i+1))) ≫
            (biprod.inr : coverPath B ⟶ B ⊞ coverPath B).f i
    have h₁ : G.f i ≫ (biprod.fst : K ⊞ coverPath K ⟶ K).f i =
        (biprod.fst : B ⊞ coverPath B ⟶ B).f i ≫ g.f i :=
      congrArg (fun φ : B ⊞ coverPath B ⟶ K => φ.f i) (biprod.map_fst g (coverPathMap g))
    have h₂ : G.f i ≫ (biprod.snd : K ⊞ coverPath K ⟶ coverPath K).f i =
        (biprod.snd : B ⊞ coverPath B ⟶ coverPath B).f i ≫ (coverPathMap g).f i :=
      congrArg (fun φ : B ⊞ coverPath B ⟶ coverPath K => φ.f i)
        (biprod.map_snd g (coverPathMap g))
    refine IsSplitMono.mk' ⟨r, ?_⟩
    have total : (biprod.fst : B ⊞ coverPath B ⟶ B).f i ≫
        (biprod.inl : B ⟶ B ⊞ coverPath B).f i +
          (biprod.snd : B ⊞ coverPath B ⟶ coverPath B).f i ≫
            (biprod.inr : coverPath B ⟶ B ⊞ coverPath B).f i = 𝟙 _ :=
      congrArg (fun φ : B ⊞ coverPath B ⟶ B ⊞ coverPath B => φ.f i)
        (biprod.total (X := B) (Y := coverPath B))
    refine Eq.trans ?_ total
    unfold r
    erw [comp_add, ← Category.assoc (G.f i), h₁, ← Category.assoc (G.f i), h₂]
    refine congrArg₂ (· + ·) ?_ ?_
    · erw [Category.assoc, ← Category.assoc (g.f i), IsSplitMono.id (g.f i), Category.id_comp]
    · erw [Category.assoc, ← Category.assoc ((coverPathMap g).f i), m, Category.id_comp]

  have comp : ∀ p σ, cylinderVertex K v v' H p (ι.comp σ) =
      cylinderVertex (f := f.comp ι) B u u' J p σ ≫ G.f p := fun p σ => by
    have h₁ : (biprod.inl : B ⟶ B ⊞ coverPath B).f p ≫ G.f p =
        g.f p ≫ (biprod.inl : K ⟶ K ⊞ coverPath K).f p :=
      congrArg (fun φ : B ⟶ K ⊞ coverPath K => φ.f p) (biprod.inl_map g (coverPathMap g))
    have h₂ : (biprod.inr : coverPath B ⟶ B ⊞ coverPath B).f p ≫ G.f p =
        (coverPathMap g).f p ≫ (biprod.inr : coverPath K ⟶ K ⊞ coverPath K).f p :=
      congrArg (fun φ : coverPath B ⟶ K ⊞ coverPath K => φ.f p)
        (biprod.inr_map g (coverPathMap g))
    have h₃ : biprod.lift (v p (ι.comp σ) - v' p (ι.comp σ)) (H p (ι.comp σ)) =
        biprod.lift (u p σ - u' p σ) (J p σ) ≫ (coverPathMap g).f p := by
      refine biprod.hom_ext (C := Karoubi (PathMatrix Y)) _ _ ?_ ?_
      · change _ = (biprod.lift (u p σ - u' p σ) (J p σ) ≫
          biprod.map (g.f p) (g.f (p+1))) ≫ biprod.fst
        rw [biprod.lift_fst, Category.assoc, biprod.map_fst, ← Category.assoc, biprod.lift_fst,
          sub_comp, h.compatible, h'.compatible]
      · change _ = (biprod.lift (u p σ - u' p σ) (J p σ) ≫
          biprod.map (g.f p) (g.f (p+1))) ≫ biprod.snd
        rw [biprod.lift_snd, Category.assoc, biprod.map_snd, ← Category.assoc, biprod.lift_snd]
        exact compatible p σ
    change v' p (ι.comp σ) ≫ _ + biprod.lift (v p (ι.comp σ) - v' p (ι.comp σ))
        (H p (ι.comp σ)) ≫ _ = (u' p σ ≫ _ + biprod.lift (u p σ - u' p σ) (J p σ) ≫ _) ≫ G.f p
    erw [add_comp, Category.assoc, Category.assoc, h₁, h₂, h₃, h'.compatible, Category.assoc,
      Category.assoc]
    rfl
  have total : VertexPair f ι (K ⊞ coverPath K) (cylinderVertex K v v' H) (B ⊞ coverPath B)
      (cylinderVertex (f := f.comp ι) B u u' J) G :=
    { chain := isVertexChain_cylinder h.chain h'.chain hH
      boundaryChain := isVertexChain_cylinder h.boundaryChain h'.boundaryChain hJ
      split := hGsplit
      compatible := comp }
  have e₀ := isNondegeneratePair_iff_of_map total h (coverCylinderZeroth B) (coverCylinderZeroth K)
    hG₀ (coverCylinderZeroth_homotopyEquivalences B) (coverCylinderZeroth_homotopyEquivalences K)
    (fun p σ => (cylinderVertex_zeroth (f := f.comp ι) u u' J p σ).symm)
    (fun p σ => (cylinderVertex_zeroth v v' H p σ).symm) n z y hz
  have e₁ := isNondegeneratePair_iff_of_map total h' (coverCylinderFirst B) (coverCylinderFirst K)
    hG₁ (coverCylinderFirst_homotopyEquivalences B) (coverCylinderFirst_homotopyEquivalences K)
    (fun p σ => (cylinderVertex_first (f := f.comp ι) u u' J p σ).symm)
    (fun p σ => (cylinderVertex_first v v' H p σ).symm) n z y hz
  exact e₀.symm.trans e₁

end Homotopy

end Novikov
