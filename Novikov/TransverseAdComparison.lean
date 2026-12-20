module

public import Novikov.ChainStrictification

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive HomologicalComplex

namespace Novikov

universe u v

section Extension

variable {V : Type u} [Category.{v} V] [Preadditive V] {S C K : ChainComplex V ℤ}

theorem exists_extension_of_homotopy (i : S ⟶ C) (hi : ∀ n, IsSplitMono (i.f n)) (f₀ : C ⟶ K)
    {f₁ : S ⟶ K} (h : Homotopy f₁ (i ≫ f₀)) :
    ∃ (f : C ⟶ K) (H : Homotopy f f₀), i ≫ f = f₁ ∧ ∀ n m, i.f n ≫ H.hom n m = h.hom n m := by
  have := hi
  let e : ∀ n m, C.X n ⟶ K.X m := fun n m => retraction (i.f n) ≫ h.hom n m
  have ze : ∀ n m, ¬ (ComplexShape.down ℤ).Rel m n → e n m = 0 := fun n m hnm => by
    unfold e
    rw [h.zero n m hnm, comp_zero]
  have ie : ∀ n m, i.f n ≫ e n m = h.hom n m := fun n m => IsSplitMono.id_assoc (i.f n) _
  let N := Homotopy.nullHomotopicMap e
  have iN : i ≫ N = f₁ - i ≫ f₀ := by
    have a : i ≫ N = Homotopy.nullHomotopicMap h.hom := by
      refine (Homotopy.comp_nullHomotopicMap i e).trans ?_
      exact congrArg Homotopy.nullHomotopicMap (funext fun n => funext fun m => ie n m)
    have b : f₁ = Homotopy.nullHomotopicMap h.hom + i ≫ f₀ := by
      apply HomologicalComplex.Hom.ext
      funext n
      exact h.comm n
    exact a.trans (eq_sub_of_add_eq b.symm)
  let H₀ : Homotopy N 0 := Homotopy.nullHomotopy e ze
  refine ⟨N + f₀, (H₀.add (Homotopy.refl f₀)).trans (Homotopy.ofEq (zero_add f₀)), ?_, ?_⟩
  · rw [comp_add, iN, sub_add_cancel]
  · intro n m
    refine Eq.trans ?_ (ie n m)
    refine congrArg (i.f n ≫ ·) ?_
    change e n m + 0 + 0 = e n m
    rw [add_zero, add_zero]

end Extension

section Comparison

variable {A : Type u} [Category.{v} A] [Abelian A]

theorem homotopyEquivalences_of_quasiIso_nonneg {X Y : ChainComplex A ℤ} (f : X ⟶ Y) [QuasiIso f]
    (hX : ∀ i, Projective (X.X i)) (hY : ∀ i, Projective (Y.X i))
    (hX0 : ∀ i, i < 0 → IsZero (X.X i)) (hY0 : ∀ i, i < 0 → IsZero (Y.X i)) :
    homotopyEquivalences _ _ f := by
  have q : QuasiIso (restrictionMap f (reverseChainEmbedding 0)) := by
    refine ⟨fun j => ?_⟩
    have h₁ : (ComplexShape.up ℤ).prev j = j-1 := CochainComplex.prev ℤ j
    have h₂ : (ComplexShape.up ℤ).next j = j+1 := CochainComplex.next ℤ j
    have h₃ : (ComplexShape.down ℤ).prev (0-j) = 0-(j-1) :=
      (ChainComplex.prev ℤ (0-j)).trans (by ring)
    have h₄ : (ComplexShape.down ℤ).next (0-j) = 0-(j+1) :=
      (ChainComplex.next ℤ (0-j)).trans (by ring)
    rw [quasiIsoAt_iff' _ (j-1) j (j+1) h₁ h₂]
    exact (quasiIsoAt_iff' f (0-(j-1)) (0-j) (0-(j+1)) h₃ h₄).mp inferInstance
  exact homotopyEquivalences_of_quasiIso_reverse f 0 hX hY hX0 hY0 q

variable {S C B K B' K' : ChainComplex A ℤ} (i : S ⟶ C) (g : B ⟶ K) (g' : B' ⟶ K')

theorem exists_pair_comparison (hi : ∀ n, IsSplitMono (i.f n)) (hg : ∀ n, IsSplitMono (g.f n))
    (hC : ∀ n, Projective (C.X n)) (hK : ∀ n, Projective (K.X n))
    (hC0 : ∀ n, n < 0 → IsZero (C.X n)) (hK0 : ∀ n, n < 0 → IsZero (K.X n))
    (φ : HomotopyEquiv S B) (ψ : HomotopyEquiv C K) (sq : i ≫ ψ.hom = φ.hom ≫ g)
    (φ' : HomotopyEquiv S B') (ψ' : HomotopyEquiv C K') (sq' : i ≫ ψ'.hom = φ'.hom ≫ g') :
    ∃ (a : B ⟶ B') (b : K ⟶ K') (h : Homotopy (φ.hom ≫ a) φ'.hom)
      (H : Homotopy (ψ.hom ≫ b) ψ'.hom), homotopyEquivalences _ _ a ∧
      homotopyEquivalences _ _ b ∧ g ≫ b = a ≫ g' ∧
      ∀ n m, i.f n ≫ H.hom n m = h.hom n m ≫ g'.f m := by
  let a : B ⟶ B' := φ.inv ≫ φ'.hom
  have ha : homotopyEquivalences _ _ a :=
    MorphismProperty.comp_mem _ _ _ ⟨φ.symm, rfl⟩ ⟨φ', rfl⟩
  let h : Homotopy (φ.hom ≫ a) φ'.hom :=
    (Homotopy.ofEq (Category.assoc _ _ _).symm).trans
      ((φ.homotopyHomInvId.compRight φ'.hom).trans (Homotopy.ofEq (Category.id_comp _)))
  obtain ⟨ψ'', H₁, e₁, c₁⟩ := exists_extension_of_homotopy i hi ψ'.hom
    (f₁ := φ.hom ≫ a ≫ g')
    ((Homotopy.ofEq (Category.assoc _ _ _).symm).trans
      ((h.compRight g').trans (Homotopy.ofEq sq'.symm)))
  let b₀ : K ⟶ K' := ψ.inv ≫ ψ''
  have k₀ : Homotopy (g ≫ b₀) (a ≫ g') := by
    have s₁ : Homotopy g (φ.inv ≫ i ≫ ψ.hom) :=
      (Homotopy.ofEq (Category.id_comp _).symm).trans
        ((φ.homotopyInvHomId.symm.compRight g).trans
          (Homotopy.ofEq (by rw [Category.assoc, sq])))
    have s₂ : Homotopy (g ≫ ψ.inv) (φ.inv ≫ i) :=
      (s₁.compRight ψ.inv).trans
        ((Homotopy.ofEq (by simp only [Category.assoc])).trans
          (((ψ.homotopyHomInvId.compLeft i).compLeft φ.inv).trans
            (Homotopy.ofEq (by rw [Category.comp_id]))))
    have s₃ : φ.inv ≫ i ≫ ψ'' = (φ.inv ≫ φ.hom) ≫ a ≫ g' := by
      rw [e₁]
      exact (Category.assoc _ _ _).symm
    exact (Homotopy.ofEq (Category.assoc _ _ _).symm).trans
      ((s₂.compRight ψ'').trans
        ((Homotopy.ofEq ((Category.assoc _ _ _).trans s₃)).trans
          ((φ.homotopyInvHomId.compRight (a ≫ g')).trans (Homotopy.ofEq (Category.id_comp _)))))
  obtain ⟨b₁, H₂, e₂, _⟩ := exists_extension_of_homotopy g hg b₀ (f₁ := a ≫ g') k₀.symm
  have vanish : i ≫ (ψ'' - ψ.hom ≫ b₁) = 0 := by
    rw [comp_sub, e₁, ← Category.assoc i, sq, Category.assoc φ.hom g b₁, e₂, sub_self]
  let δ : cokernel i ⟶ K' := cokernel.desc i (ψ'' - ψ.hom ≫ b₁) vanish
  let ψb : cokernel i ⟶ cokernel g := cokernel.map i g φ.hom ψ.hom sq
  have hψb : cokernel.π i ≫ ψb = ψ.hom ≫ cokernel.π g := cokernel.π_desc _ _ _
  let SC : ShortComplex (ChainComplex A ℤ) := ShortComplex.mk i (cokernel.π i) (cokernel.condition i)
  let BK : ShortComplex (ChainComplex A ℤ) := ShortComplex.mk g (cokernel.π g) (cokernel.condition g)
  have monoi : Mono i := by
    have : ∀ n, Mono (i.f n) := fun n => by
      have := hi n
      infer_instance
    exact HomologicalComplex.mono_of_mono_f _ this
  have monog : Mono g := by
    have : ∀ n, Mono (g.f n) := fun n => by
      have := hg n
      infer_instance
    exact HomologicalComplex.mono_of_mono_f _ this
  have hSC : SC.ShortExact :=
    { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel i)
      mono_f := monoi
      epi_g := coequalizer.π_epi }
  have hBK : BK.ShortExact :=
    { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel g)
      mono_f := monog
      epi_g := coequalizer.π_epi }
  let Φ : SC ⟶ BK := ShortComplex.homMk φ.hom ψ.hom ψb sq.symm hψb.symm
  have qφ : QuasiIso Φ.τ₁ := homotopyEquivalences_le_quasiIso _ _ _ ⟨φ, rfl⟩
  have qψ : QuasiIso Φ.τ₂ := homotopyEquivalences_le_quasiIso _ _ _ ⟨ψ, rfl⟩
  have qb : QuasiIso ψb := HomologicalComplex.HomologySequence.quasiIso_τ₃ Φ hSC hBK qφ qψ
  have split : ∀ (X Y : ChainComplex A ℤ) (j : X ⟶ Y) (hj : ∀ n, IsSplitMono (j.f n))
      (hY : ∀ n, Projective (Y.X n)) (hY0 : ∀ n, n < 0 → IsZero (Y.X n)) (n : ℤ),
      Projective ((cokernel j).X n) ∧ (n < 0 → IsZero ((cokernel j).X n)) := by
    intro X Y j hj hY hY0 n
    have := hj n
    have := hY n
    let π := (cokernel.π j).f n
    have hπ : Epi π := by
      have : Epi (cokernel.π j) := coequalizer.π_epi
      infer_instance
    have w : j.f n ≫ π = 0 := by
      rw [← comp_f, cokernel.condition, zero_f]
    have hc : IsColimit (CokernelCofork.ofπ π w) :=
      CokernelCofork.mapIsColimit _ (cokernelIsCokernel j) (eval A (ComplexShape.down ℤ) n)
    let s : (cokernel j).X n ⟶ Y.X n := hc.desc (CokernelCofork.ofπ
      (𝟙 (Y.X n) - retraction (j.f n) ≫ j.f n) (by
        rw [comp_sub, Category.comp_id, IsSplitMono.id_assoc, sub_self]))
    have hs : π ≫ s = 𝟙 (Y.X n) - retraction (j.f n) ≫ j.f n :=
      hc.fac _ WalkingParallelPair.one
    have sπ : s ≫ π = 𝟙 _ := by
      apply (cancel_epi π).mp
      rw [← Category.assoc, hs, sub_comp, Category.id_comp, Category.assoc, w, comp_zero,
        sub_zero, Category.comp_id]
    refine ⟨Retract.projective ⟨s, π, sπ⟩, fun hn => ?_⟩
    refine (IsZero.iff_id_eq_zero _).mpr ?_
    rw [← sπ, (hY0 n hn).eq_of_src π 0, comp_zero]
  have hψbe : homotopyEquivalences _ _ ψb :=
    homotopyEquivalences_of_quasiIso_nonneg ψb (fun n => (split S C i hi hC hC0 n).1)
      (fun n => (split B K g hg hK hK0 n).1) (fun n => (split S C i hi hC hC0 n).2)
      (fun n => (split B K g hg hK hK0 n).2)
  obtain ⟨ep, hep⟩ := hψbe
  let c : cokernel g ⟶ K' := ep.inv ≫ δ
  let b : K ⟶ K' := b₁ + cokernel.π g ≫ c
  have gb : g ≫ b = a ≫ g' := by
    rw [comp_add, e₂, ← Category.assoc g, cokernel.condition, zero_comp, add_zero]
  have eδ : cokernel.π i ≫ δ = ψ'' - ψ.hom ≫ b₁ := cokernel.π_desc _ _ _
  have eψ : ψ.hom ≫ b = ψ.hom ≫ b₁ + cokernel.π i ≫ (ep.hom ≫ ep.inv) ≫ δ := by
    rw [comp_add, ← Category.assoc ψ.hom (cokernel.π g), ← hψb, ← hep]
    simp only [c, Category.assoc]
  have eψ'' : ψ.hom ≫ b₁ + cokernel.π i ≫ 𝟙 _ ≫ δ = ψ'' := by
    rw [Category.id_comp, eδ, add_sub_cancel]
  let m₀ := (ep.homotopyHomInvId.compRight δ).compLeft (cokernel.π i)
  let m : Homotopy (ψ.hom ≫ b) ψ'' :=
    (Homotopy.ofEq eψ).trans (((Homotopy.refl (ψ.hom ≫ b₁)).add m₀).trans (Homotopy.ofEq eψ''))
  have im : ∀ n p, i.f n ≫ m.hom n p = 0 := by
    intro n p
    have z : i.f n ≫ (cokernel.π i).f n = 0 := by
      rw [← comp_f, cokernel.condition, zero_f]
    change i.f n ≫ (0 + ((0 + (cokernel.π i).f n ≫ ep.homotopyHomInvId.hom n p ≫ δ.f p) + 0)) = 0
    rw [zero_add, add_zero, zero_add, ← Category.assoc, z, zero_comp]
  have hbh : Homotopy b (ψ.inv ≫ ψ'.hom) :=
    (Homotopy.ofEq (Category.id_comp _).symm).trans
      ((ψ.homotopyInvHomId.symm.compRight b).trans
        ((Homotopy.ofEq (Category.assoc _ _ _)).trans ((m.trans H₁).compLeft ψ.inv)))
  have hb : homotopyEquivalences _ _ b := by
    obtain ⟨E, hE⟩ : homotopyEquivalences _ _ (ψ.inv ≫ ψ'.hom) :=
      MorphismProperty.comp_mem _ _ _ ⟨ψ.symm, rfl⟩ ⟨ψ', rfl⟩
    refine ⟨{ hom := b
              inv := E.inv
              homotopyHomInvId := ?_
              homotopyInvHomId := ?_ }, rfl⟩
    · exact ((hbh.trans (Homotopy.ofEq hE.symm)).compRight E.inv).trans E.homotopyHomInvId
    · exact ((hbh.trans (Homotopy.ofEq hE.symm)).compLeft E.inv).trans E.homotopyInvHomId
  refine ⟨a, b, h, m.trans H₁, ha, hb, gb, fun n p => ?_⟩
  change i.f n ≫ (m.hom n p + H₁.hom n p) = h.hom n p ≫ g'.f p
  rw [comp_add, im, zero_add, c₁]
  change 0 + (h.hom n p ≫ g'.f p + 0) = h.hom n p ≫ g'.f p
  rw [add_zero, zero_add]

end Comparison

end Novikov
