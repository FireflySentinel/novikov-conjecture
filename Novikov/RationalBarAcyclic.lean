module

public import Novikov.RationalSpectrumBar

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive HomologicalComplex
open scoped Classical DirectSum

namespace Novikov

universe u

variable (K : HomologicalComplex₂ (ModuleCat.{u} ℚ) (ComplexShape.down ℕ) (ComplexShape.down ℤ))

abbrev TotalColumn (n : ℤ) (p : ℕ) := (K.X p).X (n-(p:ℤ))

abbrev TotalColumns (n : ℤ) := ⨁ p, ↑(TotalColumn K n p)

def totalColumnInclusion (n : ℤ) (p : ℕ) :
    TotalColumn K n p →ₗ[ℚ] (K.total (ComplexShape.down ℤ)).X n :=
  (K.ιTotal (ComplexShape.down ℤ) p (n-(p:ℤ)) n (by change (p:ℤ)+(n-(p:ℤ))=n; omega)).hom

def totalColumnJoin (n : ℤ) : TotalColumns K n →ₗ[ℚ] (K.total (ComplexShape.down ℤ)).X n :=
  DirectSum.toModule ℚ ℕ _ (totalColumnInclusion K n)

def totalColumnSplit (n : ℤ) : (K.total (ComplexShape.down ℤ)).X n →ₗ[ℚ] TotalColumns K n :=
  (K.totalDesc fun p q h =>
    eqToHom (congrArg ((K.X p).X) (show q = n-(p:ℤ) by
      change (p:ℤ)+q=n at h
      omega)) ≫
    ModuleCat.ofHom (DirectSum.lof ℚ ℕ (fun p => ↑(TotalColumn K n p)) p)).hom

theorem totalColumnSplit_inclusion (n : ℤ) (p : ℕ) (x : TotalColumn K n p) :
    totalColumnSplit K n (totalColumnInclusion K n p x) =
      DirectSum.lof ℚ ℕ (fun p => ↑(TotalColumn K n p)) p x := by
  have h := K.ι_totalDesc (c₁₂:=ComplexShape.down ℤ) (i₁₂:=n) (fun p q h =>
    eqToHom (congrArg ((K.X p).X) (show q = n-(p:ℤ) by
      change (p:ℤ)+q=n at h
      omega)) ≫ ModuleCat.ofHom (DirectSum.lof ℚ ℕ (fun p => ↑(TotalColumn K n p)) p))
    p (n-(p:ℤ)) (show (p:ℤ)+(n-(p:ℤ))=n by omega)
  have hx := ConcreteCategory.congr_hom h x
  change totalColumnSplit K n (totalColumnInclusion K n p x) =
    DirectSum.lof ℚ ℕ _ p ((eqToHom (congrArg ((K.X p).X) (rfl : n-(p:ℤ)=n-(p:ℤ)))) x) at hx
  simpa only [eqToHom_refl,ConcreteCategory.id_apply] using hx

theorem totalColumnJoin_lof (n : ℤ) (p : ℕ) (x : TotalColumn K n p) :
    totalColumnJoin K n (DirectSum.lof ℚ ℕ (fun p => ↑(TotalColumn K n p)) p x) =
      totalColumnInclusion K n p x :=
  DirectSum.toModule_lof _ _ _

theorem totalColumnSplit_join (n : ℤ) (x : TotalColumns K n) :
    totalColumnSplit K n (totalColumnJoin K n x) = x := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | of p x =>
    rw [← DirectSum.lof_eq_of ℚ ℕ (fun p => ↑(TotalColumn K n p)) p x,
      totalColumnJoin_lof,totalColumnSplit_inclusion]

theorem totalColumnJoin_split (n : ℤ) (x : (K.total (ComplexShape.down ℤ)).X n) :
    totalColumnJoin K n (totalColumnSplit K n x) = x := by
  have h : ModuleCat.ofHom ((totalColumnJoin K n).comp (totalColumnSplit K n)) =
      𝟙 ((K.total (ComplexShape.down ℤ)).X n) := by
    apply HomologicalComplex₂.total.hom_ext
    intro p q h
    change (p:ℤ)+q=n at h
    obtain rfl : q = n-(p:ℤ) := by omega
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change totalColumnJoin K n (totalColumnSplit K n (totalColumnInclusion K n p x)) =
      totalColumnInclusion K n p x
    rw [totalColumnSplit_inclusion,totalColumnJoin_lof]
  exact ConcreteCategory.congr_hom h x

def totalColumnEquiv (n : ℤ) :
    (K.total (ComplexShape.down ℤ)).X n ≃ₗ[ℚ] TotalColumns K n where
  toLinearMap := totalColumnSplit K n
  invFun := totalColumnJoin K n
  left_inv := totalColumnJoin_split K n
  right_inv := totalColumnSplit_join K n

def columnVertical (n : ℤ) (p : ℕ) :
    TotalColumn K n p →ₗ[ℚ] TotalColumn K (n-1) p :=
  (((-1 : ℤˣ)^p) • ((K.X p).d (n-(p:ℤ)) ((n-1)-(p:ℤ)))).hom

def columnHorizontal (n : ℤ) (p : ℕ) :
    TotalColumn K n (p+1) →ₗ[ℚ] TotalColumn K (n-1) p :=
  (((K.d (p+1) p).f (n-((p+1:ℕ):ℤ))) ≫
    eqToHom (congrArg ((K.X p).X) (by omega : n-((p+1:ℕ):ℤ)=(n-1)-(p:ℤ)))).hom

theorem totalColumnSplit_ι (n : ℤ) (p : ℕ) (q : ℤ) (h : (p:ℤ)+q=n) (x : (K.X p).X q) :
    totalColumnSplit K n ((K.ιTotal (ComplexShape.down ℤ) p q n h) x) =
      DirectSum.lof ℚ ℕ (fun p => ↑(TotalColumn K n p)) p
        ((eqToHom (congrArg ((K.X p).X) (by omega : q=n-(p:ℤ)))) x) := by
  have hi := K.ι_totalDesc (c₁₂:=ComplexShape.down ℤ) (i₁₂:=n) (fun p q h =>
    eqToHom (congrArg ((K.X p).X) (show q = n-(p:ℤ) by
      change (p:ℤ)+q=n at h
      omega)) ≫ ModuleCat.ofHom (DirectSum.lof ℚ ℕ (fun p => ↑(TotalColumn K n p)) p)) p q h
  exact ConcreteCategory.congr_hom hi x

theorem totalColumnDifferential_zero (n : ℤ) (x : TotalColumn K n 0) :
    totalColumnSplit K (n-1) ((K.total (ComplexShape.down ℤ)).d n (n-1)
      (totalColumnInclusion K n 0 x)) =
      DirectSum.lof ℚ ℕ (fun p => ↑(TotalColumn K (n-1) p)) 0 (columnVertical K n 0 x) := by
  have hd : K.ιTotal (ComplexShape.down ℤ) 0 (n-(0:ℕ)) n (by change (0:ℤ)+(n-0)=n; omega) ≫
      (K.total (ComplexShape.down ℤ)).d n (n-1) =
        ModuleCat.ofHom (columnVertical K n 0) ≫
          K.ιTotal (ComplexShape.down ℤ) 0 ((n-1)-(0:ℕ)) (n-1)
            (by change (0:ℤ)+(n-1-0)=n-1; omega) := by
    rw [HomologicalComplex₂.total_d,comp_add,K.ι_D₁,K.ι_D₂,
      K.d₁_eq_zero (ComplexShape.down ℤ) 0 (n-(0:ℕ)) (n-1) (by decide)]
    rw [K.d₂_eq (ComplexShape.down ℤ) 0 (show (ComplexShape.down ℤ).Rel
      (n-(0:ℕ)) ((n-1)-(0:ℕ)) by change (n-1)-0+1=n-0; omega) (n-1)
        (by change (0:ℤ)+(n-1-0)=n-1; omega)]
    rw [zero_add]
    change (((-1:ℤˣ)^0) • ((_ ≫ _) : _ ⟶ _)) = _
    simp [columnVertical]
  rw [show (K.total (ComplexShape.down ℤ)).d n (n-1) (totalColumnInclusion K n 0 x) =
    totalColumnInclusion K (n-1) 0 (columnVertical K n 0 x) from ConcreteCategory.congr_hom hd x]
  exact totalColumnSplit_inclusion K (n-1) 0 _

theorem totalColumnDifferential_succ (n : ℤ) (p : ℕ) (x : TotalColumn K n (p+1)) :
    totalColumnSplit K (n-1) ((K.total (ComplexShape.down ℤ)).d n (n-1)
      (totalColumnInclusion K n (p+1) x)) =
      DirectSum.lof ℚ ℕ (fun p => ↑(TotalColumn K (n-1) p)) p (columnHorizontal K n p x) +
      DirectSum.lof ℚ ℕ (fun p => ↑(TotalColumn K (n-1) p)) (p+1) (columnVertical K n (p+1) x) := by
  let q := n-((p+1:ℕ):ℤ)
  let r := (n-1)-((p+1:ℕ):ℤ)
  have hq : ((p+1:ℕ):ℤ)+q=n := by dsimp [q]; omega
  have hr : ((p+1:ℕ):ℤ)+r=n-1 := by dsimp [r]; omega
  have hp : (p:ℤ)+q=n-1 := by dsimp [q]; omega
  have hvr : (ComplexShape.down ℤ).Rel q r := by
    change r+1=q
    dsimp [r,q]
    omega
  have hh : K.ιTotal (ComplexShape.down ℤ) (p+1) q n hq ≫
      (K.total (ComplexShape.down ℤ)).d n (n-1) =
      (K.d (p+1) p).f q ≫ K.ιTotal (ComplexShape.down ℤ) p q (n-1) hp +
      ModuleCat.ofHom (columnVertical K n (p+1)) ≫
        K.ιTotal (ComplexShape.down ℤ) (p+1) r (n-1) hr := by
    rw [HomologicalComplex₂.total_d,comp_add,K.ι_D₁,K.ι_D₂,
      K.d₁_eq (ComplexShape.down ℤ) (show (ComplexShape.down ℕ).Rel (p+1) p from rfl) q (n-1) hp,
      K.d₂_eq (ComplexShape.down ℤ) (p+1) hvr (n-1) hr]
    have hε : ComplexShape.ε₁ (ComplexShape.down ℕ) (ComplexShape.down ℤ)
        (ComplexShape.down ℤ) (p+1,q) = 1 := rfl
    rw [hε,one_smul]
    change _ + ((-1:ℤˣ)^(p+1)) • (_ ≫ _) =
      _ + (((-1:ℤˣ)^(p+1)) • ((K.X (p+1)).d q r)) ≫ _
    rw [Linear.units_smul_comp]
  have hx := ConcreteCategory.congr_hom hh x
  change (K.total (ComplexShape.down ℤ)).d n (n-1) (totalColumnInclusion K n (p+1) x) =
    (K.ιTotal (ComplexShape.down ℤ) p q (n-1) hp) ((K.d (p+1) p).f q x) +
      totalColumnInclusion K (n-1) (p+1) (columnVertical K n (p+1) x) at hx
  rw [hx,map_add,totalColumnSplit_ι,totalColumnSplit_inclusion]
  rfl

def columnTotalDifferential (n : ℤ) : TotalColumns K n →ₗ[ℚ] TotalColumns K (n-1) :=
  (totalColumnSplit K (n-1)).comp
    (((K.total (ComplexShape.down ℤ)).d n (n-1)).hom.comp (totalColumnJoin K n))

theorem columnTotalDifferential_apply (n : ℤ) (x : TotalColumns K n) (p : ℕ) :
    columnTotalDifferential K n x p =
      columnVertical K n p (x p) + columnHorizontal K n p (x (p+1)) := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | add x y hx hy =>
    change _ = columnVertical K n p (x p+y p) + columnHorizontal K n p (x (p+1)+y (p+1))
    rw [map_add]
    change columnTotalDifferential K n x p + columnTotalDifferential K n y p = _
    rw [hx,hy,map_add,map_add]
    abel
  | of s x =>
    rw [← DirectSum.lof_eq_of ℚ ℕ (fun p => ↑(TotalColumn K n p)) s x]
    change totalColumnSplit K (n-1) ((K.total (ComplexShape.down ℤ)).d n (n-1)
      (totalColumnJoin K n (DirectSum.lof ℚ ℕ (fun p => ↑(TotalColumn K n p)) s x))) p = _
    rw [totalColumnJoin_lof]
    cases s with
    | zero =>
      rw [totalColumnDifferential_zero]
      by_cases hp : p=0
      · subst p
        simp only [DirectSum.lof_eq_of,DirectSum.of_eq_same,
          DirectSum.of_eq_of_ne 0 1 _ (by decide),map_zero,add_zero]
      · have hp' : p+1 ≠ 0 := Nat.succ_ne_zero p
        simp only [DirectSum.lof_eq_of,DirectSum.of_eq_of_ne 0 p _ hp,
          DirectSum.of_eq_of_ne 0 (p+1) _ hp',map_zero,add_zero]
    | succ s =>
      rw [totalColumnDifferential_succ]
      let a := DirectSum.lof ℚ ℕ (fun p => ↑(TotalColumn K (n-1) p)) s (columnHorizontal K n s x)
      let b := DirectSum.lof ℚ ℕ (fun p => ↑(TotalColumn K (n-1) p)) (s+1) (columnVertical K n (s+1) x)
      change a p+b p=_
      dsimp only [a,b]
      by_cases h₁ : p=s
      · subst p
        have hs : s ≠ s+1 := by omega
        simp only [DirectSum.lof_eq_of,DirectSum.of_eq_same,
          DirectSum.of_eq_of_ne (s+1) s _ hs,map_zero,zero_add,add_zero]
      · by_cases h₂ : p=s+1
        · subst p
          have hs : s+1+1 ≠ s+1 := by omega
          simp only [DirectSum.lof_eq_of,DirectSum.of_eq_same,
            DirectSum.of_eq_of_ne (s+1) (s+1+1) _ hs,DirectSum.of_eq_of_ne s (s+1) _ h₁,
            map_zero,zero_add,add_zero]
        · have h₃ : p+1 ≠ s+1 := by omega
          simp only [DirectSum.lof_eq_of,DirectSum.of_eq_of_ne s p _ h₁,
            DirectSum.of_eq_of_ne (s+1) p _ h₂,DirectSum.of_eq_of_ne (s+1) (p+1) _ h₃,map_zero]

theorem columnTotalDifferential_comp (n : ℤ) (x : TotalColumns K n) :
    columnTotalDifferential K (n-1) (columnTotalDifferential K n x) = 0 := by
  change totalColumnSplit K ((n-1)-1) ((K.total (ComplexShape.down ℤ)).d (n-1) ((n-1)-1)
    (totalColumnJoin K (n-1) (totalColumnSplit K (n-1)
      ((K.total (ComplexShape.down ℤ)).d n (n-1) (totalColumnJoin K n x))))) = 0
  rw [totalColumnJoin_split]
  have h := ConcreteCategory.congr_hom ((K.total (ComplexShape.down ℤ)).d_comp_d n (n-1) ((n-1)-1))
    (totalColumnJoin K n x)
  change (K.total (ComplexShape.down ℤ)).d (n-1) ((n-1)-1)
    ((K.total (ComplexShape.down ℤ)).d n (n-1) (totalColumnJoin K n x)) = 0 at h
  rw [h,map_zero]

theorem columnVerticalVertical (n : ℤ) (p : ℕ) (x : TotalColumn K n p) :
    columnVertical K (n-1) p (columnVertical K n p x) = 0 := by
  have h := congrArg (fun y : TotalColumns K ((n-1)-1) => y p)
    (columnTotalDifferential_comp K n (DirectSum.lof ℚ ℕ (fun p => ↑(TotalColumn K n p)) p x))
  simp only [columnTotalDifferential_apply,DFinsupp.zero_apply,DirectSum.lof_eq_of] at h
  rw [DirectSum.of_eq_same,DirectSum.of_eq_of_ne p (p+1) _ (by omega),
    DirectSum.of_eq_of_ne p (p+2) _ (by omega)] at h
  simpa only [map_zero,add_zero] using h

theorem columnHorizontalHorizontal (n : ℤ) (p : ℕ) (x : TotalColumn K n (p+2)) :
    columnHorizontal K (n-1) p (columnHorizontal K n (p+1) x) = 0 := by
  have h := congrArg (fun y : TotalColumns K ((n-1)-1) => y p)
    (columnTotalDifferential_comp K n (DirectSum.lof ℚ ℕ (fun p => ↑(TotalColumn K n p)) (p+2) x))
  simp only [columnTotalDifferential_apply,DFinsupp.zero_apply,DirectSum.lof_eq_of] at h
  rw [DirectSum.of_eq_of_ne (p+2) p _ (by omega),
    DirectSum.of_eq_of_ne (p+2) (p+1) _ (by omega),DirectSum.of_eq_same] at h
  simpa only [map_zero,zero_add,add_zero] using h

theorem columnVerticalHorizontal (n : ℤ) (p : ℕ) (x : TotalColumn K n (p+1)) :
    columnVertical K (n-1) p (columnHorizontal K n p x) +
      columnHorizontal K (n-1) p (columnVertical K n (p+1) x) = 0 := by
  have h := congrArg (fun y : TotalColumns K ((n-1)-1) => y p)
    (columnTotalDifferential_comp K n (DirectSum.lof ℚ ℕ (fun p => ↑(TotalColumn K n p)) (p+1) x))
  simp only [columnTotalDifferential_apply,DFinsupp.zero_apply,DirectSum.lof_eq_of] at h
  rw [DirectSum.of_eq_of_ne (p+1) p _ (by omega),DirectSum.of_eq_same,
    DirectSum.of_eq_of_ne (p+1) (p+2) _ (by omega)] at h
  simpa only [map_zero,zero_add,add_zero] using h

def columnV (n m : ℤ) (p : ℕ) : TotalColumn K n p →ₗ[ℚ] TotalColumn K m p :=
  (((-1 : ℤˣ)^p) • ((K.X p).d (n-(p:ℤ)) (m-(p:ℤ)))).hom

def columnH (n m : ℤ) (p : ℕ) : TotalColumn K n (p+1) →ₗ[ℚ] TotalColumn K m p :=
  if e : m=n-1 then e.symm ▸ columnHorizontal K n p else 0

@[simp] theorem columnV_next (n : ℤ) (p : ℕ) : columnV K n (n-1) p = columnVertical K n p := by
  rfl

theorem columnV_shape (n m : ℤ) (p : ℕ) (h : n≠m+1) : columnV K n m p = 0 := by
  unfold columnV
  rw [(K.X p).shape _ _ (by change ¬ (m-(p:ℤ)+1=n-(p:ℤ)); omega),smul_zero]
  rfl

@[simp] theorem columnH_next (n : ℤ) (p : ℕ) : columnH K n (n-1) p = columnHorizontal K n p := by
  simp [columnH]

def columnBicomplex : RationalSpectrumBicomplex.{u} where
  X := TotalColumn K
  v := columnV K
  h := columnH K
  v_shape n m p h := columnV_shape K n m p h
  h_shape n m p h := dite_eq_right (by omega)
  vv n m k p x := by
    by_cases e : m=n-1
    · subst m
      by_cases e' : k=(n-1)-1
      · subst k
        simpa only [columnV_next] using columnVerticalVertical K n p x
      · rw [columnV_shape K (n-1) k p (by omega)]
        rfl
    · rw [columnV_shape K n m p (by omega)]
      simp
  hh n m k p x := by
    by_cases e : m=n-1
    · subst m
      by_cases e' : k=(n-1)-1
      · subst k
        simpa only [columnH_next] using columnHorizontalHorizontal K n p x
      · simp [columnH,e']
    · simp [columnH,e]

  vh n m k p x := by
    by_cases e : m=n-1
    · subst m
      by_cases e' : k=(n-1)-1
      · subst k
        simpa only [columnV_next,columnH_next] using columnVerticalHorizontal K n p x
      · rw [columnV_shape K _ _ p (by omega)]
        simp [columnH,e']
    · rw [columnV_shape K _ _ (p+1) (by omega)]
      simp [columnH,e]

theorem columnBicomplex_total_differential (n : ℤ) :
    (columnBicomplex K).differential n (n-1) = columnTotalDifferential K n := by
  apply LinearMap.ext
  intro x
  apply DFinsupp.ext
  intro p
  rw [RationalSpectrumBicomplex.differential_component]
  change columnV K n (n-1) p (x p) + columnH K n (n-1) p (x (p+1)) =
    columnTotalDifferential K n (show TotalColumns K n from x) p
  rw [columnTotalDifferential_apply]
  rw [columnV_next,columnH_next]
  rfl

def columnTotalIso : K.total (ComplexShape.down ℤ) ≅ (columnBicomplex K).totalChainComplex :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n => (totalColumnEquiv K n).toModuleIso)
    (fun n m h => by
      change m+1=n at h
      obtain rfl : m=n-1 := by omega
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      change (columnBicomplex K).differential n (n-1) (totalColumnSplit K n x) =
        totalColumnSplit K (n-1) ((K.total (ComplexShape.down ℤ)).d n (n-1) x)
      rw [columnBicomplex_total_differential]
      change totalColumnSplit K (n-1) ((K.total (ComplexShape.down ℤ)).d n (n-1)
        (totalColumnJoin K n (totalColumnSplit K n x))) = _
      rw [totalColumnJoin_split])

private theorem exact_zunit_smul {A B C : Type u}
    [AddCommGroup A] [Module ℚ A] [AddCommGroup B] [Module ℚ B]
    [AddCommGroup C] [Module ℚ C]
    (u : ℤˣ) (f : A →ₗ[ℚ] B) (g : B →ₗ[ℚ] C) (h : Function.Exact f g) :
    Function.Exact ((u:ℤ) • f) ((u:ℤ) • g) := by
  intro x
  constructor
  · intro hx
    change (u:ℤ) • g x = 0 at hx
    have hz := congrArg (fun z : C => ((u⁻¹:ℤˣ):ℤ) • z) hx
    have hx' : g x = 0 := by
      simpa only [smul_smul,← Units.val_mul,inv_mul_cancel,Units.val_one,one_smul,smul_zero] using hz
    obtain ⟨y,hy⟩ := (h x).mp hx'
    refine ⟨((u⁻¹:ℤˣ):ℤ) • y,?_⟩
    change (u:ℤ) • f (((u⁻¹:ℤˣ):ℤ) • y) = x
    rw [map_zsmul,smul_smul,← Units.val_mul,mul_inv_cancel,Units.val_one,one_smul,hy]
  · rintro ⟨y,rfl⟩
    change (u:ℤ) • g ((u:ℤ) • f y) = 0
    rw [map_zsmul,(h (f y)).mpr ⟨y,rfl⟩,smul_zero,smul_zero]

theorem columnBicomplex_vertical_exact (h : ∀ p, (K.X p).Acyclic) (n : ℤ) (p : ℕ) :
    Function.Exact ((columnBicomplex K).v (n+1) n p) ((columnBicomplex K).v n (n-1) p) := by
  have he := (HomologicalComplex.exactAt_iff' (K := K.X p)
    (i := n+1-(p:ℤ)) (j := n-(p:ℤ)) (k := n-1-(p:ℤ)) (by simp; omega)
      (by simp; omega)).mp (h p (n-(p:ℤ)))
  have he' : Function.Exact ((K.X p).d (n+1-(p:ℤ)) (n-(p:ℤ)))
      ((K.X p).d (n-(p:ℤ)) (n-1-(p:ℤ))) :=
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp he
  change Function.Exact (columnV K (n+1) n p) (columnV K n (n-1) p)
  simp only [columnV,Units.smul_def,ModuleCat.hom_zsmul]
  exact exact_zunit_smul ((-1:ℤˣ)^p) _ _ he'

namespace RationalSpectrumBicomplex

theorem verticalHomologyExact_of_columns (A : RationalSpectrumBicomplex.{u})
    (h : ∀ n p, Function.Exact (A.v (n+1) n p) (A.v n (n-1) p)) :
    A.VerticalHomologyExact := by
  intro n p z _
  have hz : z = 0 := by
    obtain ⟨x,rfl⟩ := (A.verticalBoundaries n p).mkQ_surjective z
    apply (Submodule.Quotient.mk_eq_zero (A.verticalBoundaries n p)).mpr
    obtain ⟨a,ha⟩ := (h n p x.val).mp x.property
    exact ⟨a,Subtype.ext ha⟩
  refine ⟨0,?_⟩
  rw [hz,map_zero]

theorem totalAcyclic_of_columns (A : RationalSpectrumBicomplex.{u})
    (h : ∀ n p, Function.Exact (A.v (n+1) n p) (A.v n (n-1) p)) :
    A.totalChainComplex.Acyclic := by
  intro n
  apply (HomologicalComplex.exactAt_iff' A.totalChainComplex (i := n+1) (j:=n) (k := n-1)
    (by simp) (by simp)).mpr
  apply (ShortComplex.moduleCat_exact_iff_range_eq_ker _).mpr
  exact A.total_differential_exact (A.verticalHomologyExact_of_columns h) n

end RationalSpectrumBicomplex

namespace RationalSpectrumBicomplex

variable {A B : RationalSpectrumBicomplex.{u}} (f : A.Map B)

def Map.IsVerticalQuasiIso : Prop :=
  (∀ n p (a : A.X n p), A.v n (n-1) p a = 0 →
    (∃ t : B.X (n+1) p, B.v (n+1) n p t = f.component n p a) →
    ∃ t : A.X (n+1) p, A.v (n+1) n p t = a) ∧
  (∀ n p (b : B.X n p), B.v n (n-1) p b = 0 →
    ∃ a : A.X n p, A.v n (n-1) p a = 0 ∧
    ∃ t : B.X (n+1) p, B.v (n+1) n p t = b-f.component n p a)

theorem Map.isRowQuasiIso_of_vertical (h : f.IsVerticalQuasiIso) : f.IsRowQuasiIso := by
  constructor
  · intro n p a ha himg
    obtain ⟨w,hw,t,ht⟩ := himg
    have hn : n+1-1=n := by omega
    have hw' : B.v (n+1) ((n+1)-1) (p+1) w = 0 := by
      rw [hn]
      exact hw
    obtain ⟨y,hy,z,hz⟩ := h.2 (n+1) (p+1) w hw'
    have hy' : A.v (n+1) n (p+1) y = 0 := by
      rw [hn] at hy
      exact hy
    let a' := a-A.h (n+1) n p y
    have hcyc : A.v n (n-1) p a' = 0 := by
      have hc := A.vh (n+1) n (n-1) p y
      rw [hy',map_zero,add_zero] at hc
      exact (map_sub _ _ _).trans (by rw [ha.1,hc,sub_self])
    have hv : B.v (n+1) n p (t-B.h (n+1+1) (n+1) p z) = f.component n p a' := by
      have hc := eq_neg_of_add_eq_zero_left (B.vh (n+1+1) (n+1) n p z)
      dsimp [a']
      rw [map_sub,map_sub,← f.comm_h,hc,hz,map_sub]
      rw [← ht]
      abel
    obtain ⟨a'',ha''⟩ := h.1 n p a' hcyc ⟨_,hv⟩
    refine ⟨y,hy',a'',?_⟩
    rw [ha'']
    dsimp [a']
    abel
  · intro n p b hb
    obtain ⟨a,ha,t,ht⟩ := h.2 n p b hb.1
    refine ⟨a,⟨ha,?_⟩,0,map_zero _,t,?_⟩
    · cases p with
      | zero => trivial
      | succ p =>
        obtain ⟨w,hw⟩ := hb.2
        have hc : A.v (n-1) ((n-1)-1) p (A.h n (n-1) p a) = 0 := by
          have hz := A.vh n (n-1) ((n-1)-1) p a
          rw [ha,map_zero,add_zero] at hz
          exact hz
        have hv : B.v n (n-1) p (w+B.h (n+1) n p t) =
            f.component (n-1) p (A.h n (n-1) p a) := by
          have hz := eq_neg_of_add_eq_zero_left (B.vh (n+1) n (n-1) p t)
          rw [map_add,← hw,hz,ht,map_sub,← f.comm_h]
          abel
        have hh := h.1 (n-1) p (A.h n (n-1) p a) hc
        rw [sub_add_cancel] at hh
        obtain ⟨y,hy⟩ := hh ⟨_,hv⟩
        exact ⟨y,hy.symm⟩
    · rw [map_zero,zero_add,ht]

end RationalSpectrumBicomplex

theorem totalAcyclic_of_columns (h : ∀ p, (K.X p).Acyclic) :
    (K.total (ComplexShape.down ℤ)).Acyclic := by
  intro n
  exact ((columnBicomplex K).totalAcyclic_of_columns (columnBicomplex_vertical_exact K h) n).of_iso
    (columnTotalIso K).symm

variable {K} {L : HomologicalComplex₂ (ModuleCat.{u} ℚ) (ComplexShape.down ℕ) (ComplexShape.down ℤ)}
    (φ : K ⟶ L)

private theorem eqToHom_comm_component
    {A B : ChainComplex (ModuleCat.{u} ℚ) ℤ} (f : A ⟶ B) {n m : ℤ} (e : n=m) :
    eqToHom (congrArg A.X e) ≫ f.f m = f.f n ≫ eqToHom (congrArg B.X e) := by
  subst m
  simp

def columnBicomplexMap : RationalSpectrumBicomplex.Map (columnBicomplex K) (columnBicomplex L) where
  component n p := ((φ.f p).f (n-(p:ℤ))).hom
  comm_v n m p x := by
    change columnV L n m p ((φ.f p).f (n-(p:ℤ)) x) =
      (φ.f p).f (m-(p:ℤ)) (columnV K n m p x)
    have hc : (φ.f p).f (n-(p:ℤ)) ≫
        (((-1:ℤˣ)^p) • (L.X p).d (n-(p:ℤ)) (m-(p:ℤ))) =
        (((-1:ℤˣ)^p) • (K.X p).d (n-(p:ℤ)) (m-(p:ℤ))) ≫ (φ.f p).f (m-(p:ℤ)) := by
      rw [Linear.comp_units_smul,Linear.units_smul_comp, (φ.f p).comm]
    exact ConcreteCategory.congr_hom hc x
  comm_h n m p x := by
    change columnH L n m p ((φ.f (p+1)).f (n-((p+1:ℕ):ℤ)) x) =
      (φ.f p).f (m-(p:ℤ)) (columnH K n m p x)
    by_cases e : m=n-1
    · subst m
      rw [columnH_next,columnH_next]
      let q := n-((p+1:ℕ):ℤ)
      let r := (n-1)-(p:ℤ)
      have hqr : q=r := by dsimp [q,r]; omega
      have h₁ := congrArg (fun f : K.X (p+1) ⟶ L.X p => f.f q) (φ.comm (p+1) p)
      change (φ.f (p+1)).f q ≫ (L.d (p+1) p).f q =
        (K.d (p+1) p).f q ≫ (φ.f p).f q at h₁
      have h₂ := eqToHom_comm_component (φ.f p) hqr
      have hc : (φ.f (p+1)).f q ≫ (L.d (p+1) p).f q ≫
          eqToHom (congrArg (L.X p).X hqr) =
          ((K.d (p+1) p).f q ≫ eqToHom (congrArg (K.X p).X hqr)) ≫ (φ.f p).f r := by
        rw [← Category.assoc,h₁,Category.assoc,← h₂,Category.assoc]
      exact ConcreteCategory.congr_hom hc x
    · simp only [columnH,dite_eq_right e,LinearMap.zero_apply]
      exact (map_zero (((φ.f p).f (m-(p:ℤ))).hom)).symm

theorem columnTotalIso_natural :
    HomologicalComplex₂.total.map φ (ComplexShape.down ℤ) ≫ (columnTotalIso L).hom =
      (columnTotalIso K).hom ≫ (columnBicomplexMap φ).totalMap := by
  apply HomologicalComplex.hom_ext
  intro n
  apply HomologicalComplex₂.total.hom_ext
  intro p q h
  change (p:ℤ)+q=n at h
  obtain rfl : q=n-(p:ℤ) := by omega
  simp only [HomologicalComplex.comp_f,HomologicalComplex₂.ιTotal_map_assoc]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change totalColumnSplit L n (totalColumnInclusion L n p ((φ.f p).f (n-(p:ℤ)) x)) =
    (columnBicomplexMap φ).totalLinear n (totalColumnSplit K n (totalColumnInclusion K n p x))
  rw [totalColumnSplit_inclusion,totalColumnSplit_inclusion]
  exact (DirectSum.lmap_lof (R:=ℚ) (fun p => ((φ.f p).f (n-(p:ℤ))).hom) p x).symm

end Novikov
