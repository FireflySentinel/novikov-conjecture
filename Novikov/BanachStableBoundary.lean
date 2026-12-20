module

public import Novikov.BanachStableFibre
public import Novikov.RationalSpectrumBar

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive HomologicalComplex

namespace Novikov.Banach

universe u

section FormalChains

variable (X : ℤ → ModuleCat.{u} ℚ)

private abbrev gradedRationalChains : ChainComplex (ModuleCat.{u} ℚ) ℤ where
  X n := X n
  d _ _ := 0
  shape _ _ _ := rfl
  d_comp_d' _ _ _ _ _ := by simp

private def gradedRationalHomologyIso (n : ℤ) : (gradedRationalChains X).homology n ≅ X n := by
  let K := gradedRationalChains X
  haveI : IsIso (K.homologyπ n) := K.isIso_homologyπ ((ComplexShape.down ℤ).prev n) n rfl rfl
  haveI : IsIso (K.iCycles n) := K.isIso_iCycles n ((ComplexShape.down ℤ).next n) rfl rfl
  exact (asIso (K.homologyπ n)).symm ≪≫ asIso (K.iCycles n)

@[reassoc]
private theorem gradedRationalHomologyIso_π (n : ℤ) :
    (gradedRationalChains X).homologyπ n ≫ (gradedRationalHomologyIso X n).hom =
      (gradedRationalChains X).iCycles n := by
  unfold gradedRationalHomologyIso
  simp

variable {X} {Y : ℤ → ModuleCat.{u} ℚ}

private def gradedRationalChainMap (f : ∀ n, X n ⟶ Y n) : gradedRationalChains X ⟶ gradedRationalChains Y where
  f n := f n
  comm' n m _ := by
    change f n ≫ (0 : Y n ⟶ Y m)=(0 : X n ⟶ X m) ≫ f m
    exact comp_zero.trans zero_comp.symm

private theorem gradedRationalHomologyIso_natural (f : ∀ n, X n ⟶ Y n) (n : ℤ) :
    homologyMap (gradedRationalChainMap f) n ≫ (gradedRationalHomologyIso Y n).hom =
      (gradedRationalHomologyIso X n).hom ≫ f n := by
  apply (cancel_epi ((gradedRationalChains X).homologyπ n)).mp
  rw [homologyπ_naturality_assoc, gradedRationalHomologyIso_π, cyclesMap_i,
    gradedRationalHomologyIso_π_assoc]
  rfl

end FormalChains

section BoundarySection

variable {U V W : ModuleCat.{u} ℚ} (i : U ⟶ V) (δ : W ⟶ U)

private theorem quotientConnectingSection (h : Function.Exact δ i) :
    ∃ s : U ⟶ W, ∀ x, i x=0 → δ (s x)=x := by
  let K := LinearMap.ker i.hom
  let b : W →ₗ[ℚ] K := δ.hom.codRestrict K (fun w => h.apply_apply_eq_zero w)
  have hb : Function.Surjective b := by
    intro z
    obtain ⟨y,hy⟩ := (h z.val).mp z.property
    exact ⟨y,Subtype.ext hy⟩
  obtain ⟨s,hs⟩ := b.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hb)
  let r := LinearMap.leftInverse K.subtype
  refine ⟨ModuleCat.ofHom (s.comp r),?_⟩
  intro x hx
  let y : K := ⟨x,hx⟩
  have hr : r x=y := DFunLike.congr_fun
    (LinearMap.leftInverse_comp_of_inj (LinearMap.ker_eq_bot.mpr K.injective_subtype)) y
  change δ (s (r x))=x
  rw [hr]
  exact congrArg Subtype.val (DFunLike.congr_fun hs y)

end BoundarySection

section ExactConjugation

variable {U V W U' V' W' : ModuleCat.{u} ℚ}
  (f : U ⟶ V) (g : V ⟶ W) (f' : U' ⟶ V') (g' : V' ⟶ W')
  (a : U ≅ U') (b : V ≅ V') (c : W ≅ W')
  (hf : f ≫ b.hom=a.hom ≫ f') (hg : g ≫ c.hom=b.hom ≫ g')

include hf hg in
theorem exact_under_isos (h : Function.Exact f' g') : Function.Exact f g := by
  intro y
  have H (x : U) : b.hom (f x)=f' (a.hom x) := ConcreteCategory.congr_hom hf x
  have H' : c.hom (g y)=g' (b.hom y) := ConcreteCategory.congr_hom hg y
  have ha := a.toLinearEquiv.surjective
  have hb := b.toLinearEquiv.injective
  have hc := c.toLinearEquiv.injective
  constructor
  · intro hy
    have hy' : g' (b.hom y)=0 := by rw [← H',hy,map_zero]
    obtain ⟨x',hx'⟩ := (h _).mp hy'
    obtain ⟨x,rfl⟩ := ha x'
    exact ⟨x,hb ((H x).trans hx')⟩
  · rintro ⟨x,rfl⟩
    apply hc
    change c.hom (g (f x))=c.hom 0
    rw [H', H, h.apply_apply_eq_zero, map_zero]

end ExactConjugation


section StableCofiber

private theorem linearCofiberComparison
    {U V W T Y P : ModuleCat.{u} ℚ} (i : U ⟶ V) (j : V ⟶ Y) (c : Y ⟶ T)
    (q : V ⟶ W) (δ : W ⟶ T) (r : T ⟶ P)
    (hij : Function.Exact i j) (hjc : Function.Exact j c) (hcr : Function.Exact c r)
    (hiq : Function.Exact i q) (hqδ : Function.Exact q δ) (hδr : Function.Exact δ r) :
    ∃ m : Y ⟶ W, Function.Bijective m ∧
      (∀ v, m (j v)=q v) ∧ (∀ y, δ (m y)=c y) := by
  let J := LinearMap.range j.hom
  have hk : LinearMap.ker j.hom ≤ LinearMap.ker q.hom := by
    intro v hv
    obtain ⟨u,hu⟩ := (hij v).mp hv
    change q v=0
    rw [← hu]
    exact hiq.apply_apply_eq_zero u
  let π := (LinearMap.ker j.hom).liftQ q.hom hk
  let l : J →ₗ[ℚ] W := π.comp j.hom.quotKerEquivRange.symm.toLinearMap
  let s := LinearMap.leftInverse J.subtype
  have hl (v : V) : l (j.hom.rangeRestrict v)=q v := by
    exact congrArg π (j.hom.quotKerEquivRange_symm_apply_image v ⟨v,rfl⟩)
  have hs (z : J) : s z.val=z :=
    DFunLike.congr_fun (LinearMap.leftInverse_comp_of_inj (LinearMap.ker_eq_bot.mpr J.injective_subtype)) z
  have hz (z : J) : δ (l z)=0 := by
    obtain ⟨v,hv⟩ := z.property
    have h : j.hom.rangeRestrict v=z := Subtype.ext hv
    rw [← h,hl]
    exact hqδ.apply_apply_eq_zero v
  obtain ⟨τ,hτ⟩ := quotientConnectingSection r δ hδr
  let m : Y ⟶ W := ModuleCat.ofHom (l.comp s + τ.hom.comp c.hom)
  have hm (v : V) : m (j v)=q v := by
    change l (s (j v))+τ (c (j v))=q v
    rw [hjc.apply_apply_eq_zero, map_zero, add_zero]
    exact (congrArg l (hs (j.hom.rangeRestrict v))).trans (hl v)
  have hd (y : Y) : δ (m y)=c y := by
    change δ (l (s y)+τ (c y))=c y
    rw [map_add,hz,zero_add]
    exact hτ (c y) (hcr.apply_apply_eq_zero y)
  exact ⟨m,cofiberComparison_bijective i.hom.toAddMonoidHom j.hom.toAddMonoidHom
    c.hom.toAddMonoidHom q.hom.toAddMonoidHom δ.hom.toAddMonoidHom r.hom.toAddMonoidHom
    m.hom.toAddMonoidHom hm hd hij hjc hcr hiq hqδ hδr,hm,hd⟩

private theorem rationalHomologySection_homology_eq
    (C : ChainComplex (ModuleCat.{u} ℚ) ℤ) (n : ℤ) :
    homologyMap (rationalHomologySection C) n=(gradedRationalHomologyIso (fun k => C.homology k) n).hom := by
  apply (cancel_epi ((rationalHomologyComplex C).homologyπ n)).mp
  rw [rationalHomologySection_homology_relation,gradedRationalHomologyIso_π]

private theorem liftHomologyMaps_homology
    {C D : ChainComplex (ModuleCat.{u} ℚ) ℤ} (g : ∀ n, C.homology n ⟶ D.homology n) (n : ℤ) :
    homologyMap (rationalHomologyProjection C ≫ gradedRationalChainMap g ≫ rationalHomologySection D) n=g n := by
  apply (cancel_epi (gradedRationalHomologyIso (fun k => C.homology k) n).hom).mp
  rw [← rationalHomologySection_homology_eq,← homologyMap_comp,
    ← Category.assoc (rationalHomologySection C),rationalHomologySection_projection,Category.id_comp,
    homologyMap_comp,rationalHomologySection_homology_eq,rationalHomologySection_homology_eq]
  exact gradedRationalHomologyIso_natural g n

private theorem rationalChainSpectrumMap_eq_of_homology
    {X Y : ChainComplex (ModuleCat.{u} ℚ) ℤ} (f g : X ⟶ Y)
    (h : ∀ n, homologyMap f n=homologyMap g n) :
    rationalChainSpectrumFunctor.map f=rationalChainSpectrumFunctor.map g := by
  let Q := rationalChainSpectrumFunctor.{u}
  let s := rationalHomologySection X
  let t := rationalHomologySection Y
  let p := rationalHomologyProjection Y
  have : IsIso (Q.map s) :=
    rationalChainSpectrumFunctor_map_iso s (rationalHomologySection_quasiIso X)
  have : IsIso (Q.map t) :=
    rationalChainSpectrumFunctor_map_iso t (rationalHomologySection_quasiIso Y)
  have ht : Q.map t ≫ Q.map p=𝟙 _ := by
    rw [← Q.map_comp,rationalHomologySection_projection,Q.map_id]
  have hr : Q.map p ≫ Q.map t=𝟙 _ := by
    rw [IsIso.eq_inv_of_hom_inv_id ht,IsIso.inv_hom_id]
  have he : rationalHomologyComplexMap f=rationalHomologyComplexMap g := by
    ext1 n
    exact h n
  have hp : s ≫ f ≫ p=s ≫ g ≫ p := by
    rw [← rationalHomologyComplexMap_as_composite f,← rationalHomologyComplexMap_as_composite g,he]
  change Q.map f=Q.map g
  apply (cancel_epi (Q.map s)).mp
  calc
    _ = Q.map (s ≫ f ≫ p) ≫ Q.map t := by simp [Category.assoc,hr]
    _ = Q.map (s ≫ g ≫ p) ≫ Q.map t := congrArg (fun k => Q.map k ≫ Q.map t) hp
    _ = _ := by simp [Category.assoc,hr]

theorem rationalExactCofiber
    {X Y Z : ChainComplex (ModuleCat.{u} ℚ) ℤ} (i : X ⟶ Y) (q : Y ⟶ Z)
    (δ : ∀ n, Z.homology n ⟶ X.homology (n-1))
    (h₀ : ∀ n, Function.Exact (homologyMap i n) (homologyMap q n))
    (h₁ : ∀ n, Function.Exact (homologyMap q n) (δ n))
    (h₂ : ∀ n, Function.Exact (δ n) (homologyMap i (n-1))) :
    ∃ m : homotopyCofiber i ⟶ Z, QuasiIso m ∧
      (rationalChainSpectrumFunctor.map (homotopyCofiber.inr i) ≫ rationalChainSpectrumFunctor.map m =
        rationalChainSpectrumFunctor.map q) ∧
      (∀ n x, δ n (homologyMap m n x)=cofiberHomologyBoundary i n x) := by
  let b (n : ℤ) : (homotopyCofiber i).homology n ⟶ X.homology (n-1) :=
    homologyMap (cofiberShiftedProjection i) n ≫ (cofiberShiftedHomologyIso X n).hom
  have h (n : ℤ) : ∃ m : (homotopyCofiber i).homology n ⟶ Z.homology n,
      Function.Bijective m ∧
      (∀ x, m (homologyMap (homotopyCofiber.inr i) n x)=homologyMap q n x) ∧
      (∀ x, δ n (m x)=b n x) :=
    linearCofiberComparison (homologyMap i n) (homologyMap (homotopyCofiber.inr i) n)
      (b n) (homologyMap q n) (δ n) (homologyMap i (n-1))
      (cofiberHomology_exact_at_middle i n) (cofiberHomology_exact_at_cofiber_boundary i n)
      (cofiberHomology_exact_at_shifted_source i n) (h₀ n) (h₁ n) (h₂ n)
  choose g hg hq hd using h
  let m := rationalHomologyProjection (homotopyCofiber i) ≫
    gradedRationalChainMap g ≫ rationalHomologySection Z
  have hm (n : ℤ) : homologyMap m n=g n := liftHomologyMaps_homology g n
  refine ⟨m,?_,?_,?_⟩
  · rw [quasiIso_iff]
    intro n
    rw [quasiIsoAt_iff_isIso_homologyMap,hm]
    exact (ConcreteCategory.isIso_iff_bijective _).mpr (hg n)
  · rw [← rationalChainSpectrumFunctor.map_comp]
    apply rationalChainSpectrumMap_eq_of_homology
    intro n
    rw [homologyMap_comp,hm]
    apply ConcreteCategory.hom_ext
    exact hq n
  · intro n x
    rw [hm]
    exact hd n x

end StableCofiber

end Novikov.Banach
