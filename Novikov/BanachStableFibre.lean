module

public import Mathlib

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace Novikov.Banach

universe u

section ReducedChainMap

variable {S A B C : ChainComplex (ModuleCat.{u} ℚ) ℤ}
  (a : A ⟶ S) (b : B ⟶ S) (c : C ⟶ S)

abbrev reducedStableChains := kernel a

def reducedStableChainMap (f : A ⟶ B) (h : f ≫ b=a) : reducedStableChains a ⟶ reducedStableChains b :=
  kernel.lift b (kernel.ι a ≫ f) (by rw [Category.assoc,h,kernel.condition])

@[reassoc]
theorem reducedStableChainMap_ι (f : A ⟶ B) (h : f ≫ b=a) :
    reducedStableChainMap a b f h ≫ kernel.ι b=kernel.ι a ≫ f :=
  kernel.lift_ι b _ _

theorem reducedStableChainMap_id :
    reducedStableChainMap a a (𝟙 A) (Category.id_comp a)=𝟙 _ := by
  apply (cancel_mono (kernel.ι a)).mp
  simp [reducedStableChainMap_ι]

theorem reducedStableChainMap_comp (f : A ⟶ B) (g : B ⟶ C) (hf : f ≫ b=a) (hg : g ≫ c=b) :
    reducedStableChainMap a b f hf ≫ reducedStableChainMap b c g hg =
      reducedStableChainMap a c (f ≫ g) (by rw [Category.assoc,hg,hf]) := by
  apply (cancel_mono (kernel.ι c)).mp
  rw [Category.assoc,reducedStableChainMap_ι,← Category.assoc,reducedStableChainMap_ι,
    Category.assoc,reducedStableChainMap_ι]

theorem reducedStableChainMap_zero_of_factors (f : A ⟶ B) (h : f ≫ b=a)
    (t : S ⟶ B) (hf : f=a ≫ t) : reducedStableChainMap a b f h=0 := by
  apply (cancel_mono (kernel.ι b)).mp
  rw [reducedStableChainMap_ι,zero_comp,hf,← Category.assoc,kernel.condition,zero_comp]

theorem reducedStableChainMap_comp_zero (f : A ⟶ B) (g : B ⟶ C) (hf : f ≫ b=a) (hg : g ≫ c=b)
    (s : S ⟶ C) (h : f ≫ g=a ≫ s) :
    reducedStableChainMap a b f hf ≫ reducedStableChainMap b c g hg=0 := by
  rw [reducedStableChainMap_comp a b c f g hf hg]
  exact reducedStableChainMap_zero_of_factors a c (f ≫ g) _ s h

def stableAugmentationShortComplex : ShortComplex (ChainComplex (ModuleCat.{u} ℚ) ℤ) :=
  ShortComplex.mk (kernel.ι a) a (kernel.condition a)

def stableAugmentationRetraction (s : S ⟶ A) (hs : s ≫ a=𝟙 S) : A ⟶ kernel a :=
  kernel.lift a (𝟙 A-a≫s) (by rw [Preadditive.sub_comp,Category.id_comp,Category.assoc,hs,Category.comp_id,sub_self])

def stableAugmentationSplitting (s : S ⟶ A) (hs : s ≫ a=𝟙 S) :
    (stableAugmentationShortComplex a).Splitting where
  r := stableAugmentationRetraction a s hs
  s := s
  f_r := by
    apply (cancel_mono (kernel.ι a)).mp
    change (kernel.ι a ≫ stableAugmentationRetraction a s hs) ≫ kernel.ι a =
      𝟙 _ ≫ kernel.ι a
    rw [Category.assoc,stableAugmentationRetraction,kernel.lift_ι,Category.id_comp,
      Preadditive.comp_sub,Category.comp_id,← Category.assoc,kernel.condition,zero_comp,sub_zero]
  s_g := hs
  id := by
    change stableAugmentationRetraction a s hs ≫ kernel.ι a + a ≫ s=𝟙 A
    rw [stableAugmentationRetraction,kernel.lift_ι,sub_add_cancel]

def splitKernelHomologyEquiv (s : S ⟶ A) (hs : s ≫ a=𝟙 S) (n : ℤ) :
    (kernel a).homology n ≃ₗ[ℚ] LinearMap.ker (homologyMap a n).hom := by
  let K := stableAugmentationShortComplex a
  let H := homologyFunctor (ModuleCat.{u} ℚ) (ComplexShape.down ℤ) n
  let h := ((stableAugmentationSplitting a s hs).map H).shortExact
  let l := (homologyMap (kernel.ι a) n).hom
  let m := l.codRestrict (LinearMap.ker (homologyMap a n).hom) (fun x => by
    have h₀ : homologyMap (kernel.ι a) n ≫ homologyMap a n = 0 := by
      rw [← homologyMap_comp,kernel.condition,homologyMap_zero]
    exact ConcreteCategory.congr_hom h₀ x)
  refine LinearEquiv.ofBijective m ⟨?_,?_⟩
  · intro x y hxy
    exact h.moduleCat_injective_f (congrArg Subtype.val hxy)
  · intro z
    have he := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact (K.map H)).mp h.exact
    obtain ⟨x,hx⟩ := (he z.val).mp z.property
    exact ⟨x,Subtype.ext hx⟩

theorem splitKernelHomologyEquiv_apply (s : S ⟶ A) (hs : s ≫ a=𝟙 S)
    (n : ℤ) (x : (kernel a).homology n) :
    (splitKernelHomologyEquiv a s hs n x).val = homologyMap (kernel.ι a) n x := rfl

end ReducedChainMap

section Cofiber

variable {X Y Z X' Y' Z' : ChainComplex (ModuleCat.{u} ℚ) ℤ}
  (i : X ⟶ Y) (q : Y ⟶ Z) (h : i ≫ q=0)

def extensionChainCofiberMap : homotopyCofiber i ⟶ Z :=
  homotopyCofiber.desc i q (Homotopy.ofEq h)

@[reassoc]
theorem extensionChainCofiberMap_inr :
    homotopyCofiber.inr i ≫ extensionChainCofiberMap i q h=q :=
  homotopyCofiber.inr_desc _ _ _

theorem extensionChainCofiberMap_inlX (n m : ℤ) (hnm : (ComplexShape.down ℤ).Rel n m) :
    homotopyCofiber.inlX i m n hnm ≫ (extensionChainCofiberMap i q h).f n=0 := by
  rw [extensionChainCofiberMap,homotopyCofiber.inlX_desc_f]
  rfl

variable (i' : X' ⟶ Y') (q' : Y' ⟶ Z') (h' : i' ≫ q'=0)
  (u : X ⟶ X') (v : Y ⟶ Y') (w : Z ⟶ Z')
  (hi : u ≫ i'=i ≫ v) (hq : q ≫ w=v ≫ q')

def extensionChainCofiberSquareMap : homotopyCofiber i ⟶ homotopyCofiber i' :=
  homotopyCofiber.mapArrowHom i i'
    (fun j => ⟨j+1,by change j+1=j+1; rfl⟩) (Arrow.homMk' u v hi)

theorem extensionChainCofiberSquareMap_inlX (n m : ℤ) (hnm : (ComplexShape.down ℤ).Rel n m) :
    homotopyCofiber.inlX i m n hnm ≫ (extensionChainCofiberSquareMap i i' u v hi).f n =
      u.f m ≫ homotopyCofiber.inlX i' m n hnm := by
  rw [extensionChainCofiberSquareMap,homotopyCofiber.mapArrowHom,homotopyCofiber.inlX_desc_f]
  simp [Homotopy.trans,Homotopy.compLeft,Homotopy.ofEq,homotopyCofiber.inrCompHomotopy_hom _ _ _ _ hnm]

@[reassoc]
theorem extensionChainCofiberSquareMap_inr :
    homotopyCofiber.inr i ≫ extensionChainCofiberSquareMap i i' u v hi =
      v ≫ homotopyCofiber.inr i' := by
  rw [extensionChainCofiberSquareMap,homotopyCofiber.mapArrowHom,homotopyCofiber.inr_desc]
  rfl

include hq in
theorem extensionChainCofiberMap_natural :
    extensionChainCofiberMap i q h ≫ w =
      extensionChainCofiberSquareMap i i' u v hi ≫ extensionChainCofiberMap i' q' h' := by
  ext1 n
  have hr : (ComplexShape.down ℤ).Rel n (n-1) := by change n-1+1=n; omega
  apply homotopyCofiber.ext_from_X i (n-1) n hr
  · have ha : homotopyCofiber.inlX i (n-1) n hr ≫ (extensionChainCofiberMap i q h ≫ w).f n=0 := by
      rw [HomologicalComplex.comp_f,← Category.assoc,extensionChainCofiberMap_inlX,zero_comp]
    have hb : homotopyCofiber.inlX i (n-1) n hr ≫
        (extensionChainCofiberSquareMap i i' u v hi ≫ extensionChainCofiberMap i' q' h').f n=0 := by
      rw [HomologicalComplex.comp_f,← Category.assoc,extensionChainCofiberSquareMap_inlX,
        Category.assoc,extensionChainCofiberMap_inlX,comp_zero]
    exact ha.trans hb.symm
  · change ((homotopyCofiber.inr i ≫ extensionChainCofiberMap i q h ≫ w).f n) =
      ((homotopyCofiber.inr i ≫ extensionChainCofiberSquareMap i i' u v hi ≫ extensionChainCofiberMap i' q' h').f n)
    have he : homotopyCofiber.inr i ≫ extensionChainCofiberMap i q h ≫ w =
        homotopyCofiber.inr i ≫ extensionChainCofiberSquareMap i i' u v hi ≫
          extensionChainCofiberMap i' q' h' := by
      rw [extensionChainCofiberMap_inr_assoc,extensionChainCofiberSquareMap_inr_assoc,
        extensionChainCofiberMap_inr,hq]
    exact congrArg (fun e : Y ⟶ Z' => e.f n) he

end Cofiber

section ConeSequence

variable {X Y : ChainComplex (ModuleCat.{u} ℚ) ℤ} (i : X ⟶ Y)

abbrev cofiberShiftedSource (X : ChainComplex (ModuleCat.{u} ℚ) ℤ) :
    ChainComplex (ModuleCat.{u} ℚ) ℤ where
  X n := X.X (n-1)
  d n m := -X.d (n-1) (m-1)
  shape n m h := by
    rw [X.shape]
    · exact neg_zero
    · intro hm
      apply h
      change m-1+1=n-1 at hm
      change m+1=n
      omega
  d_comp_d' n m k _ _ := by
    rw [Preadditive.neg_comp_neg,X.d_comp_d]

theorem previousChainDegree (n : ℤ) : (ComplexShape.down ℤ).Rel n (n-1) := by
  change n-1+1=n
  omega

abbrev cofiberShiftedProjection : homotopyCofiber i ⟶ cofiberShiftedSource X where
  f n := homotopyCofiber.fstX i n (n-1) (previousChainDegree n)
  comm' n m h := by
    have hm : m=n-1 := by
      change m+1=n at h
      omega
    subst m
    change homotopyCofiber.fstX i n (n-1) _ ≫ (-X.d (n-1) (n-1-1)) =
      homotopyCofiber.d i n (n-1) ≫ homotopyCofiber.fstX i (n-1) (n-1-1) _
    rw [homotopyCofiber.d_fstX i n (n-1) (n-1-1) (previousChainDegree n) (previousChainDegree (n-1)),
      Preadditive.comp_neg]

abbrev cofiberShortComplex : ShortComplex (ChainComplex (ModuleCat.{u} ℚ) ℤ) :=
  ShortComplex.mk (homotopyCofiber.inr i) (cofiberShiftedProjection i) (by
    ext1 n
    change homotopyCofiber.inrX i n ≫ homotopyCofiber.fstX i n (n-1) _=0
    exact homotopyCofiber.inrX_fstX i n (n-1) (previousChainDegree n))

def cofiberComponentSplitting (n : ℤ) :
    ((cofiberShortComplex i).map (eval (ModuleCat.{u} ℚ) (ComplexShape.down ℤ) n)).Splitting where
  r := homotopyCofiber.sndX i n
  s := homotopyCofiber.inlX i (n-1) n (previousChainDegree n)
  f_r := by
    change homotopyCofiber.inrX i n ≫ homotopyCofiber.sndX i n=𝟙 (Y.X n)
    exact homotopyCofiber.inrX_sndX i n
  s_g := by
    change homotopyCofiber.inlX i (n-1) n _ ≫ homotopyCofiber.fstX i n (n-1) _=𝟙 (X.X (n-1))
    exact homotopyCofiber.inlX_fstX i (n-1) n (previousChainDegree n)
  id := by
    apply homotopyCofiber.ext_to_X i n (n-1) (previousChainDegree n)
    · change (homotopyCofiber.sndX i n ≫ homotopyCofiber.inrX i n +
        homotopyCofiber.fstX i n (n-1) _ ≫ homotopyCofiber.inlX i (n-1) n _) ≫ _ = _
      simp [Preadditive.add_comp,cofiberShortComplex]
    · change (homotopyCofiber.sndX i n ≫ homotopyCofiber.inrX i n +
        homotopyCofiber.fstX i n (n-1) _ ≫ homotopyCofiber.inlX i (n-1) n _) ≫ _ = _
      simp [Preadditive.add_comp,cofiberShortComplex]

theorem cofiberShortComplex_shortExact : (cofiberShortComplex i).ShortExact :=
  (HomologicalComplex.shortExact_iff_degreewise_shortExact _).mpr
    (fun n => (cofiberComponentSplitting i n).shortExact)

def cofiberNegIdentity (M : ModuleCat.{u} ℚ) : M ≅ M where
  hom := -𝟙 M
  inv := -𝟙 M
  hom_inv_id := by simp
  inv_hom_id := by simp

def cofiberShiftedDegreeIso (X : ChainComplex (ModuleCat.{u} ℚ) ℤ) (n : ℤ) :
    (cofiberShiftedSource X).sc' (n+1) n (n-1) ≅ X.sc' (n+1-1) (n-1) (n-1-1) :=
  ShortComplex.isoMk (cofiberNegIdentity _) (Iso.refl _) (cofiberNegIdentity _)
    (by simp [cofiberShiftedSource,cofiberNegIdentity,Preadditive.neg_comp])
    (by simp [cofiberShiftedSource,cofiberNegIdentity,Preadditive.comp_neg])

def cofiberShiftedCyclesIso (X : ChainComplex (ModuleCat.{u} ℚ) ℤ) (n : ℤ) :
    (cofiberShiftedSource X).cycles n ≅ X.cycles (n-1) :=
  ((cofiberShiftedSource X).cyclesIsoSc' (n+1) n (n-1)
    ((ComplexShape.down ℤ).prev_eq' (by rfl)) ((ComplexShape.down ℤ).next_eq' (previousChainDegree n))) ≪≫
    ShortComplex.cyclesMapIso (cofiberShiftedDegreeIso X n) ≪≫
    (X.cyclesIsoSc' (n+1-1) (n-1) (n-1-1)
      ((ComplexShape.down ℤ).prev_eq' (by change (n-1)+1=n+1-1; omega))
      ((ComplexShape.down ℤ).next_eq' (previousChainDegree (n-1)))).symm

def cofiberShiftedHomologyIso (X : ChainComplex (ModuleCat.{u} ℚ) ℤ) (n : ℤ) :
    (cofiberShiftedSource X).homology n ≅ X.homology (n-1) :=
  ((cofiberShiftedSource X).homologyIsoSc' (n+1) n (n-1)
    ((ComplexShape.down ℤ).prev_eq' (by rfl)) ((ComplexShape.down ℤ).next_eq' (previousChainDegree n))) ≪≫
    ShortComplex.homologyMapIso (cofiberShiftedDegreeIso X n) ≪≫
    (X.homologyIsoSc' (n+1-1) (n-1) (n-1-1)
      ((ComplexShape.down ℤ).prev_eq' (by change (n-1)+1=n+1-1; omega))
      ((ComplexShape.down ℤ).next_eq' (previousChainDegree (n-1)))).symm

@[reassoc]
theorem cofiberShiftedCyclesIso_i (X : ChainComplex (ModuleCat.{u} ℚ) ℤ) (n : ℤ) :
    (cofiberShiftedCyclesIso X n).hom ≫ X.iCycles (n-1)=(cofiberShiftedSource X).iCycles n := by
  unfold cofiberShiftedCyclesIso
  simp only [Iso.trans_hom,Iso.symm_hom,Category.assoc,cyclesIsoSc'_inv_iCycles,
    ShortComplex.cyclesMapIso_hom,ShortComplex.cyclesMap_i]
  change _ ≫ (sc' (cofiberShiftedSource X) (n+1) n (n-1)).iCycles ≫ 𝟙 _ = _
  rw [Category.comp_id,cyclesIsoSc'_hom_iCycles]

@[reassoc]
theorem cofiberShiftedHomologyIso_π (X : ChainComplex (ModuleCat.{u} ℚ) ℤ) (n : ℤ) :
    (cofiberShiftedSource X).homologyπ n ≫ (cofiberShiftedHomologyIso X n).hom =
      (cofiberShiftedCyclesIso X n).hom ≫ X.homologyπ (n-1) := by
  unfold cofiberShiftedHomologyIso cofiberShiftedCyclesIso
  simp only [Iso.trans_hom,Iso.symm_hom,π_homologyIsoSc'_hom_assoc,Category.assoc,
    ShortComplex.homologyMapIso_hom,ShortComplex.cyclesMapIso_hom,ShortComplex.homologyπ_naturality_assoc,
    π_homologyIsoSc'_inv]

theorem cofiberShortExact_boundary (n : ℤ) :
    (cofiberShortComplex_shortExact i).δ n (n-1) (previousChainDegree n) =
      (cofiberShiftedHomologyIso X n).hom ≫ homologyMap i (n-1) := by
  let U := cofiberShiftedSource X
  let z : U.cycles n ⟶ X.X (n-1) := U.iCycles n
  let r := previousChainDegree n
  let r' := previousChainDegree (n-1)
  let A := cofiberShortComplex i
  have hz : z ≫ U.d n (n-1)=0 := U.iCycles_d n (n-1)
  have hz' : z ≫ X.d (n-1) (n-1-1)=0 := by
    change z ≫ (-X.d (n-1) (n-1-1))=0 at hz
    rw [Preadditive.comp_neg,neg_eq_zero] at hz
    exact hz
  have h₂ : (z ≫ homotopyCofiber.inlX i (n-1) n r) ≫ A.g.f n=z := by
    change (z ≫ homotopyCofiber.inlX i (n-1) n r) ≫ homotopyCofiber.fstX i n (n-1) r=z
    rw [Category.assoc,homotopyCofiber.inlX_fstX,Category.comp_id]
  have h₁ : (z ≫ i.f (n-1)) ≫ A.f.f (n-1)=
      (z ≫ homotopyCofiber.inlX i (n-1) n r) ≫ A.X₂.d n (n-1) := by
    change (z ≫ i.f (n-1)) ≫ homotopyCofiber.inrX i (n-1)=
      (z ≫ homotopyCofiber.inlX i (n-1) n r) ≫ homotopyCofiber.d i n (n-1)
    simp only [Category.assoc,homotopyCofiber.inlX_d i n (n-1) (n-1-1) r r',
      Preadditive.comp_add,Preadditive.comp_neg]
    rw [← Category.assoc z (X.d (n-1) (n-1-1)),hz',zero_comp,neg_zero,zero_add]
  have h := (cofiberShortComplex_shortExact i).δ_eq n (n-1) r z hz
    (z ≫ homotopyCofiber.inlX i (n-1) n r) h₂ (z ≫ i.f (n-1)) h₁ (n-1-1)
    ((ComplexShape.down ℤ).next_eq' r')
  change U.liftCycles z (n-1) _ _ ≫ U.homologyπ n ≫ (cofiberShortComplex_shortExact i).δ n (n-1) r =
    Y.liftCycles (z ≫ i.f (n-1)) (n-1-1) _ _ ≫ Y.homologyπ (n-1) at h
  have hzid : U.liftCycles z (n-1) ((ComplexShape.down ℤ).next_eq' r) hz=𝟙 _ := by
    apply (cancel_mono (U.iCycles n)).mp
    rw [liftCycles_i,Category.id_comp]
  have he : ∀ ht, Y.liftCycles (z ≫ i.f (n-1)) (n-1-1) ((ComplexShape.down ℤ).next_eq' r') ht =
      (cofiberShiftedCyclesIso X n).hom ≫ cyclesMap i (n-1) := by
    intro ht
    apply (cancel_mono (Y.iCycles (n-1))).mp
    rw [liftCycles_i,Category.assoc,cyclesMap_i,cofiberShiftedCyclesIso_i_assoc]
  rw [hzid,Category.id_comp,he] at h
  apply (cancel_epi (U.homologyπ n)).mp
  calc
    _ = ((cofiberShiftedCyclesIso X n).hom ≫ cyclesMap i (n-1)) ≫ Y.homologyπ (n-1) := h
    _ = (cofiberShiftedCyclesIso X n).hom ≫ X.homologyπ (n-1) ≫ homologyMap i (n-1) := by
      rw [Category.assoc,← homologyπ_naturality]
    _ = _ := (cofiberShiftedHomologyIso_π_assoc X n _).symm

end ConeSequence

section HomologyComparison

variable {U V W T Y P : Type*} [AddCommGroup U] [AddCommGroup V]
  [AddCommGroup W] [AddCommGroup T] [AddCommGroup Y] [AddCommGroup P]
  (i : U→+V) (j : V→+Y) (c : Y→+T) (q : V→+W) (δ : W→+T) (r : T→+P)
  (m : Y→+W) (hm : ∀ v, m (j v)=q v) (hδ : ∀ y, δ (m y)=c y)
  (hij : Function.Exact i j) (hjc : Function.Exact j c) (hcr : Function.Exact c r)
  (hiq : Function.Exact i q) (hqδ : Function.Exact q δ) (hδr : Function.Exact δ r)

include hm hδ hij hjc hcr hiq hqδ hδr in
theorem cofiberComparison_bijective : Function.Bijective m := by
  constructor
  · apply (injective_iff_map_eq_zero m).mpr
    intro y hy
    have hcy : c y=0 := by rw [← hδ,hy,map_zero]
    obtain ⟨v,hv⟩ := (hjc y).mp hcy
    have hqv : q v=0 := by rw [← hm,hv,hy]
    obtain ⟨x,hx⟩ := (hiq v).mp hqv
    rw [← hv,← hx]
    exact hij.apply_apply_eq_zero x
  · intro w
    have hw : r (δ w)=0 := hδr.apply_apply_eq_zero w
    obtain ⟨y,hy⟩ := (hcr (δ w)).mp hw
    have hz : δ (w-m y)=0 := by rw [map_sub,hδ,hy,sub_self]
    obtain ⟨v,hv⟩ := (hqδ (w-m y)).mp hz
    exact ⟨j v+y,by rw [map_add,hm,hv,sub_add_cancel]⟩

end HomologyComparison

section CofiberQuasiIso

variable {X Y Z : ChainComplex (ModuleCat.{u} ℚ) ℤ}
  (i : X ⟶ Y) (q : Y ⟶ Z) (h : i ≫ q=0)
  (c : ∀ n : ℤ, (homotopyCofiber i).homology n →+ X.homology (n-1))
  (δ : ∀ n : ℤ, Z.homology n →+ X.homology (n-1))

def mapHomologyAdd {U V : ChainComplex (ModuleCat.{u} ℚ) ℤ} (f : U ⟶ V) (n : ℤ) :
    U.homology n →+ V.homology n :=
  (homologyMap f n).hom.toAddMonoidHom

theorem mapHomologyAdd_comp_extension (n : ℤ) (x : Y.homology n) :
    mapHomologyAdd (extensionChainCofiberMap i q h) n
      (mapHomologyAdd (homotopyCofiber.inr i) n x)=mapHomologyAdd q n x := by
  have he : homologyMap (homotopyCofiber.inr i) n ≫ homologyMap (extensionChainCofiberMap i q h) n =
      homologyMap q n := by
    rw [← homologyMap_comp, extensionChainCofiberMap_inr]
  exact ConcreteCategory.congr_hom he x

theorem extensionChainCofiberMap_quasiIso_of_boundary
    (hc₀ : ∀ n, Function.Exact (mapHomologyAdd i n) (mapHomologyAdd (homotopyCofiber.inr i) n))
    (hc₁ : ∀ n, Function.Exact (mapHomologyAdd (homotopyCofiber.inr i) n) (c n))
    (hc₂ : ∀ n, Function.Exact (c n) (mapHomologyAdd i (n-1)))
    (hq₀ : ∀ n, Function.Exact (mapHomologyAdd i n) (mapHomologyAdd q n))
    (hq₁ : ∀ n, Function.Exact (mapHomologyAdd q n) (δ n))
    (hq₂ : ∀ n, Function.Exact (δ n) (mapHomologyAdd i (n-1)))
    (hδ : ∀ n x, δ n (mapHomologyAdd (extensionChainCofiberMap i q h) n x)=c n x) :
    QuasiIso (extensionChainCofiberMap i q h) := by
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  exact cofiberComparison_bijective
    (mapHomologyAdd i n) (mapHomologyAdd (homotopyCofiber.inr i) n) (c n)
    (mapHomologyAdd q n) (δ n) (mapHomologyAdd i (n-1))
    (mapHomologyAdd (extensionChainCofiberMap i q h) n)
    (mapHomologyAdd_comp_extension i q h n) (hδ n)
    (hc₀ n) (hc₁ n) (hc₂ n) (hq₀ n) (hq₁ n) (hq₂ n)

theorem cofiberHomology_exact_at_cofiber (n : ℤ) :
    Function.Exact (mapHomologyAdd (homotopyCofiber.inr i) n)
      (mapHomologyAdd (cofiberShiftedProjection i) n) := by
  let S := cofiberShortComplex i
  let hs := cofiberShortComplex_shortExact i
  let Sh := ShortComplex.mk (homologyMap S.f n) (homologyMap S.g n) (by
    rw [← homologyMap_comp,S.zero,homologyMap_zero])
  exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact Sh).mp (hs.homology_exact₂ n)

def cofiberHomologyBoundary (i : X ⟶ Y) (n : ℤ) :
    (homotopyCofiber i).homology n →+ X.homology (n-1) :=
  ((cofiberShiftedHomologyIso X n).hom.hom.toAddMonoidHom).comp
    (mapHomologyAdd (cofiberShiftedProjection i) n)

theorem cofiberHomology_exact_at_shifted_source (n : ℤ) :
    Function.Exact (cofiberHomologyBoundary i n) (mapHomologyAdd i (n-1)) := by
  let S := cofiberShortComplex i
  let hS := cofiberShortComplex_shortExact i
  let e := (cofiberShiftedHomologyIso X n).toLinearEquiv
  let a := homologyMap S.g n
  let b := hS.δ n (n-1) (previousChainDegree n)
  let T := ShortComplex.mk a b (hS.comp_δ n (n-1) (previousChainDegree n))
  have he := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact T).mp
    (hS.homology_exact₃ n (n-1) (previousChainDegree n))
  intro x
  obtain ⟨y,rfl⟩ := e.surjective x
  have hb : ∀ y, b y=mapHomologyAdd i (n-1) (e y) :=
    fun t => ConcreteCategory.congr_hom (cofiberShortExact_boundary i n) t
  change mapHomologyAdd i (n-1) (e y)=0 ↔
    ∃ z, e (mapHomologyAdd (cofiberShiftedProjection i) n z)=e y
  constructor
  · intro hx
    obtain ⟨z,hz⟩ := (he y).mp ((hb y).trans hx)
    exact ⟨z,congrArg e hz⟩
  · rintro ⟨z,hz⟩
    exact (hb y).symm.trans ((he y).mpr ⟨z,e.injective hz⟩)

theorem cofiberHomology_exact_at_cofiber_boundary (n : ℤ) :
    Function.Exact (mapHomologyAdd (homotopyCofiber.inr i) n) (cofiberHomologyBoundary i n) := by
  let e := (cofiberShiftedHomologyIso X n).toLinearEquiv
  have he := cofiberHomology_exact_at_cofiber i n
  intro x
  change e (mapHomologyAdd (cofiberShiftedProjection i) n x)=0 ↔ _
  rw [← e.map_zero, e.injective.eq_iff]
  exact he x

theorem cofiberHomology_exact_at_middle_previous (n : ℤ) :
    Function.Exact (mapHomologyAdd i (n-1)) (mapHomologyAdd (homotopyCofiber.inr i) (n-1)) := by
  let S := cofiberShortComplex i
  let hS := cofiberShortComplex_shortExact i
  let e := (cofiberShiftedHomologyIso X n).toLinearEquiv
  let a := hS.δ n (n-1) (previousChainDegree n)
  let b := homologyMap S.f (n-1)
  let T := ShortComplex.mk a b (hS.δ_comp n (n-1) (previousChainDegree n))
  have he := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact T).mp
    (hS.homology_exact₁ n (n-1) (previousChainDegree n))
  have ha : ∀ y, a y=mapHomologyAdd i (n-1) (e y) :=
    fun t => ConcreteCategory.congr_hom (cofiberShortExact_boundary i n) t
  intro x
  change b x=0 ↔ x ∈ Set.range (mapHomologyAdd i (n-1))
  constructor
  · intro hx
    obtain ⟨y,hy⟩ := (he x).mp hx
    exact ⟨e y,(ha y).symm.trans hy⟩
  · rintro ⟨z,hz⟩
    obtain ⟨y,rfl⟩ := e.surjective z
    exact (he x).mpr ⟨y,(ha y).trans hz⟩

theorem cofiberHomology_exact_at_middle (n : ℤ) :
    Function.Exact (mapHomologyAdd i n) (mapHomologyAdd (homotopyCofiber.inr i) n) := by
  let P (m : ℤ) := Function.Exact (mapHomologyAdd i m) (mapHomologyAdd (homotopyCofiber.inr i) m)
  have h : (n+1)-1=n := by omega
  exact Eq.mp (congrArg P h) (cofiberHomology_exact_at_middle_previous i (n+1))

theorem extensionChainCofiberMap_quasiIso
    (hq₀ : ∀ n, Function.Exact (mapHomologyAdd i n) (mapHomologyAdd q n))
    (hq₁ : ∀ n, Function.Exact (mapHomologyAdd q n) (δ n))
    (hq₂ : ∀ n, Function.Exact (δ n) (mapHomologyAdd i (n-1)))
    (hδ : ∀ n x, δ n (mapHomologyAdd (extensionChainCofiberMap i q h) n x)=cofiberHomologyBoundary i n x) :
    QuasiIso (extensionChainCofiberMap i q h) :=
  extensionChainCofiberMap_quasiIso_of_boundary i q h (cofiberHomologyBoundary i) δ
    (cofiberHomology_exact_at_middle i) (cofiberHomology_exact_at_cofiber_boundary i)
    (cofiberHomology_exact_at_shifted_source i) hq₀ hq₁ hq₂ hδ

theorem extensionChainCofiberMap_quasiIso_of_homology_shortExact
    (hi : ∀ n, Function.Injective (mapHomologyAdd i n))
    (hExact : ∀ n, Function.Exact (mapHomologyAdd i n) (mapHomologyAdd q n))
    (hq : ∀ n, Function.Surjective (mapHomologyAdd q n)) :
    QuasiIso (extensionChainCofiberMap i q h) := by
  have hqδ (n : ℤ) : Function.Exact (mapHomologyAdd q n) (0 : Z.homology n →+ X.homology (n-1)) :=
    fun y => ⟨fun _ => hq n y,fun _ => rfl⟩
  have hδi (n : ℤ) : Function.Exact (0 : Z.homology n →+ X.homology (n-1)) (mapHomologyAdd i (n-1)) := by
    intro x
    constructor
    · intro hx
      have e : x=0 := hi (n-1) (hx.trans ((mapHomologyAdd i (n-1)).map_zero).symm)
      exact ⟨0,e.symm⟩
    · rintro ⟨_,rfl⟩
      exact (mapHomologyAdd i (n-1)).map_zero
  apply extensionChainCofiberMap_quasiIso i q h (fun _ => 0) hExact hqδ hδi
  intro n x
  change 0=cofiberHomologyBoundary i n x
  have he := (cofiberHomology_exact_at_shifted_source i n (cofiberHomologyBoundary i n x)).mpr ⟨x,rfl⟩
  exact (hi (n-1) (he.trans ((mapHomologyAdd i (n-1)).map_zero).symm)).symm

end CofiberQuasiIso

end Novikov.Banach
