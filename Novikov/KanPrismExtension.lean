module

public import Novikov.StableSemiSimplicialChainMap

@[expose] public section

noncomputable section

open CategoryTheory Opposite
open scoped Classical Simplicial

namespace Novikov

universe u

variable (X : SemiSimplexCategoryᵒᵖ ⥤ Type u)

def sface {n m : ℕ} (f : Fin (m+1) ↪o Fin (n+1)) (x : X.obj (op ⦋n⦌ₛ)) : X.obj (op ⦋m⦌ₛ) :=
  X.map (SemiSimplexCategory.homEquiv.symm f : (⦋m⦌ₛ : SemiSimplexCategory) ⟶ ⦋n⦌ₛ).op x

theorem sface_refl {n : ℕ} (x : X.obj (op ⦋n⦌ₛ)) : sface X (RelEmbedding.refl _) x = x := by
  have e : (SemiSimplexCategory.homEquiv.symm (RelEmbedding.refl _) :
      (⦋n⦌ₛ : SemiSimplexCategory) ⟶ ⦋n⦌ₛ) = 𝟙 _ := by
    apply SemiSimplexCategory.homEquiv.injective
    rw [Equiv.apply_symm_apply,SemiSimplexCategory.homEquiv_id]
  unfold sface
  rw [e,op_id,X.map_id]
  rfl

theorem sface_sface {n m l : ℕ} (f : Fin (l+1) ↪o Fin (m+1)) (g : Fin (m+1) ↪o Fin (n+1))
    (x : X.obj (op ⦋n⦌ₛ)) : sface X f (sface X g x) = sface X (f.trans g) x := by
  have e : (SemiSimplexCategory.homEquiv.symm (f.trans g) :
      (⦋l⦌ₛ : SemiSimplexCategory) ⟶ ⦋n⦌ₛ) =
        (SemiSimplexCategory.homEquiv.symm f : (⦋l⦌ₛ : SemiSimplexCategory) ⟶ ⦋m⦌ₛ) ≫
          SemiSimplexCategory.homEquiv.symm g := by
    apply SemiSimplexCategory.homEquiv.injective
    rw [SemiSimplexCategory.homEquiv_comp,Equiv.apply_symm_apply,Equiv.apply_symm_apply,
      Equiv.apply_symm_apply]
  unfold sface
  rw [e,op_comp,X.map_comp]
  rfl

abbrev cofaceEmb {n : ℕ} (i : Fin (n+2)) : Fin (n+1) ↪o Fin (n+2) := Fin.succAboveOrderEmb i

def chainBd (n : ℕ) : (X.obj (op ⦋n+1⦌ₛ) →₀ ℚ) →ₗ[ℚ] (X.obj (op ⦋n⦌ₛ) →₀ ℚ) :=
  ((semiSimplicialModuleChains (X ⋙ stableRationalFree.{u})).d (n+1) n).hom

theorem chainBd_single (n : ℕ) (x : X.obj (op ⦋n+1⦌ₛ)) :
    chainBd X n (Finsupp.single x (1:ℚ)) =
      ∑ i : Fin (n+2), (-1:ℤ)^i.val • Finsupp.single (sface X (cofaceEmb i) x) (1:ℚ) := by
  let a := Finsupp.single x (1:ℚ)
  let S := semiSimplicialModuleChains (X ⋙ stableRationalFree.{u})
  let F := X.obj (op ⦋n+1⦌ₛ) →₀ ℚ
  let G := X.obj (op ⦋n⦌ₛ) →₀ ℚ
  let δ (i : Fin (n+2)) : F →ₗ[ℚ] G :=
    ((stableRationalFree.{u}).map (X.map (semiSimplexFace i).op)).hom
  have hd : S.d (n+1) n =
      ∑ i : Fin (n+2), (-1:ℤ)^i.val • (X ⋙ stableRationalFree.{u}).map (semiSimplexFace i).op := by
    simp [S,semiSimplicialModuleChains,semiSimplicialD]
  have hda : S.d (n+1) n a =
      ∑ i : Fin (n+2), (-1:ℤ)^i.val • Finsupp.single (X.map (semiSimplexFace i).op x) (1:ℚ) := by
    rw [hd]
    change (∑ i : Fin (n+2), ((-1:ℤ)^i.val •
      (X ⋙ stableRationalFree.{u}).map (semiSimplexFace i).op)).hom a = _
    rw [ModuleCat.hom_sum]
    change (∑ i : Fin (n+2), (-1:ℤ)^i.val • δ i) a = _
    rw [LinearMap.sum_apply]
    apply Finset.sum_congr rfl
    intro i _
    change (-1:ℤ)^i.val • δ i a = _
    exact congrArg (fun b : G => (-1:ℤ)^i.val • b)
      (stableRationalFree_map_single (X.map (semiSimplexFace i).op) x 1)
  exact hda

theorem chainBd_chainBd (n : ℕ) (z : X.obj (op ⦋n+2⦌ₛ) →₀ ℚ) :
    chainBd X n (chainBd X (n+1) z) = 0 := by
  have h := ConcreteCategory.congr_hom
    ((semiSimplicialModuleChains (X ⋙ stableRationalFree.{u})).d_comp_d (n+2) (n+1) n) z
  exact h

variable {X}

theorem chainBd_mapDomain {Y : SemiSimplexCategoryᵒᵖ ⥤ Type u}
    (φ : ∀ n : ℕ, X.obj (op ⦋n⦌ₛ) → Y.obj (op ⦋n⦌ₛ))
    (hφ : ∀ (n m : ℕ) (f : Fin (m+1) ↪o Fin (n+1)) (x : X.obj (op ⦋n⦌ₛ)),
      φ m (sface X f x) = sface Y f (φ n x))
    (n : ℕ) (z : X.obj (op ⦋n+1⦌ₛ) →₀ ℚ) :
    chainBd Y n (Finsupp.lmapDomain ℚ ℚ (φ (n+1)) z) =
      Finsupp.lmapDomain ℚ ℚ (φ n) (chainBd X n z) := by
  have h : (chainBd Y n).comp (Finsupp.lmapDomain ℚ ℚ (φ (n+1))) =
      (Finsupp.lmapDomain ℚ ℚ (φ n)).comp (chainBd X n) := by
    refine Finsupp.lhom_ext' (fun x => LinearMap.ext_ring ?_)
    simp only [LinearMap.comp_apply,Finsupp.lsingle_apply,Finsupp.lmapDomain_apply,
      Finsupp.mapDomain_single,chainBd_single,Finsupp.mapDomain_finsetSum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← Int.cast_smul_eq_zsmul ℚ,← Int.cast_smul_eq_zsmul ℚ,Finsupp.mapDomain_smul,
      Finsupp.mapDomain_single,hφ]
  exact LinearMap.congr_fun h z

variable {P : Type} [PartialOrder P]

def chainImage {n : ℕ} (c : Fin (n+1) ↪o P) : Finset P := Finset.univ.map c.toEmbedding

theorem mem_chainImage {n : ℕ} (c : Fin (n+1) ↪o P) (x : P) :
    x ∈ chainImage c ↔ ∃ i, c i = x := by
  simp [chainImage]

theorem chainImage_nonempty {n : ℕ} (c : Fin (n+1) ↪o P) : (chainImage c).Nonempty :=
  ⟨c 0,(mem_chainImage c _).mpr ⟨0,rfl⟩⟩

theorem chainImage_trans_subset {n m : ℕ} (f : Fin (m+1) ↪o Fin (n+1)) (c : Fin (n+1) ↪o P) :
    chainImage (f.trans c) ⊆ chainImage c := by
  intro x hx
  obtain ⟨i,hi⟩ := (mem_chainImage _ _).mp hx
  exact (mem_chainImage _ _).mpr ⟨f i,hi⟩

theorem chainImage_card {n : ℕ} (c : Fin (n+1) ↪o P) : (chainImage c).card = n+1 := by
  simp [chainImage]

theorem chainImage_isChain {n : ℕ} (c : Fin (n+1) ↪o P) :
    IsChain (· ≤ ·) (chainImage c : Set P) := by
  intro x hx y hy _
  obtain ⟨i,rfl⟩ := (mem_chainImage _ _).mp hx
  obtain ⟨j,rfl⟩ := (mem_chainImage _ _).mp hy
  exact (le_total i j).imp c.le_iff_le.mpr c.le_iff_le.mpr

theorem exists_chainEmb (s : Finset P) (hs : s.Nonempty) (hc : IsChain (· ≤ ·) (s : Set P)) :
    ∃ (n : ℕ) (c : Fin (n+1) ↪o P), chainImage c = s := by
  obtain ⟨n,hn⟩ : ∃ n, s.card = n+1 := ⟨s.card-1,(Nat.sub_add_cancel hs.card_pos).symm⟩
  let : LinearOrder s :=
    { (inferInstance : PartialOrder s) with
      le_total := fun a b => hc.total a.property b.property
      toDecidableLE := Classical.decRel _ }
  have hcard : (Finset.univ : Finset s).card = n+1 := by simpa using hn
  let e := (Finset.univ : Finset s).orderEmbOfFin hcard
  refine ⟨n,e.trans (OrderEmbedding.subtype _),?_⟩
  ext x
  rw [mem_chainImage]
  constructor
  · rintro ⟨i,rfl⟩
    exact (e i).property
  · intro hx
    have h : (⟨x,hx⟩ : s) ∈ Set.range e := by
      rw [Finset.range_orderEmbOfFin]
      exact Finset.mem_univ _
    obtain ⟨i,hi⟩ := h
    exact ⟨i,congrArg Subtype.val hi⟩

theorem exists_factor {n m : ℕ} (c : Fin (m+1) ↪o P) (τ : Fin (n+1) ↪o P)
    (h : chainImage c ⊆ chainImage τ) : ∃ f : Fin (m+1) ↪o Fin (n+1), f.trans τ = c := by
  have hx : ∀ i, ∃ j, τ j = c i := fun i =>
    (mem_chainImage _ _).mp (h ((mem_chainImage _ _).mpr ⟨i,rfl⟩))
  choose f hf using hx
  have hm : StrictMono f := by
    intro a b hab
    apply τ.lt_iff_lt.mp
    rw [hf,hf]
    exact c.lt_iff_lt.mpr hab
  refine ⟨OrderEmbedding.ofStrictMono f hm,?_⟩
  ext i
  exact hf i

theorem chainImage_coface [DecidableEq P] {n : ℕ} (τ : Fin (n+2) ↪o P) (j : Fin (n+2)) :
    chainImage ((cofaceEmb j).trans τ) = (chainImage τ).erase (τ j) := by
  ext x
  rw [Finset.mem_erase,mem_chainImage,mem_chainImage]
  constructor
  · rintro ⟨i,rfl⟩
    refine ⟨fun h => ?_,⟨_,rfl⟩⟩
    exact Fin.succAbove_ne j i (τ.injective h)
  · rintro ⟨hne,k,rfl⟩
    obtain ⟨i,hi⟩ := Fin.exists_succAbove_eq (x:=k) (y:=j) (fun h => hne (congrArg τ h))
    exact ⟨i,congrArg τ hi⟩

variable (X) in
def IsNatural (L : Finset P → Prop) (v : ∀ n : ℕ, (Fin (n+1) ↪o P) → X.obj (op ⦋n⦌ₛ)) : Prop :=
  ∀ (n m : ℕ) (c : Fin (n+1) ↪o P) (f : Fin (m+1) ↪o Fin (n+1)), L (chainImage c) →
    v m (f.trans c) = sface X f (v n c)

variable (X) in
structure FaceFilling (Good : ∀ n : ℕ, (Fin (n+1) ↪o P) → X.obj (op ⦋n⦌ₛ) → Prop) : Prop where
  restrict : ∀ (n m : ℕ) (c : Fin (n+1) ↪o P) (f : Fin (m+1) ↪o Fin (n+1)) (x : X.obj (op ⦋n⦌ₛ)),
    Good n c x → Good m (f.trans c) (sface X f x)
  fill : ∀ (n : ℕ) (τ : Fin (n+2) ↪o P) (i : Fin (n+2)) (y : Fin (n+2) → X.obj (op ⦋n⦌ₛ)),
    (∀ j l, j ≠ i → l ≠ i → ∀ (m : ℕ) (f g : Fin (m+1) ↪o Fin (n+1)),
      f.trans (cofaceEmb j) = g.trans (cofaceEmb l) → sface X f (y j) = sface X g (y l)) →
    (∀ j, j ≠ i → Good n ((cofaceEmb j).trans τ) (y j)) →
    ∃ x, Good (n+1) τ x ∧ ∀ j, j ≠ i → sface X (cofaceEmb j) x = y j

variable [DecidableEq P]

structure Matching (L : Finset P → Prop) where
  w : Finset P → P
  μ : Finset P → ℕ
  down : ∀ s t : Finset P, t ⊆ s → t.Nonempty → L s → L t
  pair : ∀ s : Finset P, s.Nonempty → IsChain (· ≤ ·) (s : Set P) → ¬L s →
    IsChain (· ≤ ·) (insert (w s) s : Set P) ∧ (s.erase (w s)).Nonempty ∧ ¬L (s.erase (w s)) ∧
      w (insert (w s) s) = w s ∧ w (s.erase (w s)) = w s ∧ μ (insert (w s) s) = μ s ∧
      μ (s.erase (w s)) = μ s
  drop : ∀ τ : Finset P, τ.Nonempty → IsChain (· ≤ ·) (τ : Set P) → ¬L τ → w τ ∈ τ →
    ∀ e ∈ τ, e ≠ w τ → L (τ.erase e) ∨ μ (τ.erase e) < μ τ

namespace Matching

variable {L : Finset P → Prop} (M : Matching L)

include M in
theorem stage_down (N : ℕ) (s t : Finset P) (hs : IsChain (· ≤ ·) (s : Set P)) (hts : t ⊆ s)
    (ht : t.Nonempty) (h : L s ∨ M.μ s < N) : L t ∨ M.μ t < N := by
  have key : ∀ (k : ℕ) (s : Finset P), M.μ s = k → IsChain (· ≤ ·) (s : Set P) → t ⊆ s →
      (L s ∨ M.μ s < N) → L t ∨ M.μ t < N := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
    intro s hk hs hts h
    by_cases hL : L s
    · exact Or.inl (M.down s t hts ht hL)
    have hsN : M.μ s < N := h.resolve_left hL
    have hne : s.Nonempty := ht.mono hts
    obtain ⟨hτc,_,_,hwτ,_,hμτ,_⟩ := M.pair s hne hs hL
    have hτc' : IsChain (· ≤ ·) ((insert (M.w s) s : Finset P) : Set P) := by
      rw [Finset.coe_insert]
      exact hτc
    have hτne : (insert (M.w s) s).Nonempty := Finset.insert_nonempty _ _
    have hτL : ¬L (insert (M.w s) s) := fun h => hL (M.down _ s (Finset.subset_insert _ _) hne h)
    have hmem : M.w (insert (M.w s) s) ∈ insert (M.w s) s := by
      rw [hwτ]
      exact Finset.mem_insert_self _ _
    have htτ : t ⊆ insert (M.w s) s := hts.trans (Finset.subset_insert _ _)
    by_cases h1 : t = insert (M.w s) s
    · exact Or.inr (by rw [h1,hμτ]; exact hsN)
    by_cases h2 : t = (insert (M.w s) s).erase (M.w s)
    · have h3 := (M.pair _ hτne hτc' hτL).2.2.2.2.2.2
      rw [hwτ] at h3
      exact Or.inr (by rw [h2,h3,hμτ]; exact hsN)
    obtain ⟨e,he,het,hew⟩ : ∃ e ∈ insert (M.w s) s, e ∉ t ∧ e ≠ M.w s := by
      by_contra hc
      push Not at hc
      by_cases hw : M.w s ∈ t
      · apply h1
        refine Finset.Subset.antisymm htτ (fun e he => ?_)
        by_contra het
        exact het (hc e he het ▸ hw)
      · apply h2
        refine Finset.Subset.antisymm (fun e he => ?_) (fun e he => ?_)
        · exact Finset.mem_erase.mpr ⟨fun h => hw (h ▸ he),htτ he⟩
        · obtain ⟨hne,hm⟩ := Finset.mem_erase.mp he
          by_contra het
          exact hne (hc e hm het)
    have htsub : t ⊆ (insert (M.w s) s).erase e := fun x hx =>
      Finset.mem_erase.mpr ⟨fun h => het (h ▸ hx),htτ hx⟩
    rcases M.drop _ hτne hτc' hτL hmem e he (by rw [hwτ]; exact hew) with hd | hd
    · exact Or.inl (M.down _ t htsub ht hd)
    · rw [hμτ] at hd
      have hch : IsChain (· ≤ ·) (((insert (M.w s) s).erase e : Finset P) : Set P) :=
        hτc'.mono (Finset.coe_subset.mpr (Finset.erase_subset _ _))
      exact ih _ (by omega) _ rfl hch htsub (Or.inr (hd.trans hsN))
  exact key _ s rfl hs hts h

include M in
theorem extend [Finite P] {Good : ∀ n : ℕ, (Fin (n+1) ↪o P) → X.obj (op ⦋n⦌ₛ) → Prop}
    (F : FaceFilling X Good) (pt : ∀ n : ℕ, X.obj (op ⦋n⦌ₛ))
    (u : ∀ n : ℕ, (Fin (n+1) ↪o P) → X.obj (op ⦋n⦌ₛ)) (hu : IsNatural X L u)
    (hgood : ∀ n c, L (chainImage c) → Good n c (u n c)) :
    ∃ v : ∀ n : ℕ, (Fin (n+1) ↪o P) → X.obj (op ⦋n⦌ₛ), IsNatural X (fun _ => True) v ∧
      (∀ n c, Good n c (v n c)) ∧ ∀ n c, L (chainImage c) → v n c = u n c := by
  have stage : ∀ N : ℕ, ∃ v : ∀ n : ℕ, (Fin (n+1) ↪o P) → X.obj (op ⦋n⦌ₛ),
      IsNatural X (fun s => L s ∨ M.μ s < N) v ∧
      (∀ n c, L (chainImage c) ∨ M.μ (chainImage c) < N → Good n c (v n c)) ∧
      ∀ n c, L (chainImage c) → v n c = u n c := by
    intro N
    induction N with
    | zero =>
      refine ⟨u,?_,?_,fun _ _ _ => rfl⟩
      · intro n m c f h
        exact hu n m c f (h.resolve_right (Nat.not_lt_zero _))
      · intro n c h
        exact hgood n c (h.resolve_right (Nat.not_lt_zero _))
    | succ N ih =>
      obtain ⟨v,hv,hvg,hvu⟩ := ih
      let Top : Finset P → Prop := fun τ => τ.Nonempty ∧ IsChain (· ≤ ·) (τ : Set P) ∧ ¬L τ ∧
        M.w τ ∈ τ ∧ M.μ τ = N
      have filler : ∀ τ : Finset P, Top τ → ∃ (k : ℕ) (e : Fin (k+2) ↪o P)
          (x : X.obj (op ⦋k+1⦌ₛ)), chainImage e = τ ∧ Good (k+1) e x ∧
            ∀ (n : ℕ) (c : Fin (n+1) ↪o P) (f : Fin (n+1) ↪o Fin (k+2)), f.trans e = c →
              (L (chainImage c) ∨ M.μ (chainImage c) < N) → sface X f x = v n c := by
        intro τ hτ
        obtain ⟨hne,hc,hL,hw,hμ⟩ := hτ
        have hcard : 2 ≤ τ.card := by
          have h2 := (M.pair τ hne hc hL).2.1
          have h3 := h2.card_pos
          rw [Finset.card_erase_of_mem hw] at h3
          omega
        obtain ⟨n,e,he⟩ := exists_chainEmb τ hne hc
        obtain ⟨k,rfl⟩ : ∃ k, n = k+1 := by
          refine ⟨n-1,?_⟩
          have h := chainImage_card e
          rw [he] at h
          omega
        obtain ⟨i,hi⟩ := (mem_chainImage e (M.w τ)).mp (he.symm ▸ hw)
        have hface : ∀ j, j ≠ i → L (chainImage ((cofaceEmb j).trans e)) ∨
            M.μ (chainImage ((cofaceEmb j).trans e)) < N := by
          intro j hj
          rw [chainImage_coface,he,← hμ]
          refine M.drop τ hne hc hL hw (e j) (he ▸ (mem_chainImage e _).mpr ⟨j,rfl⟩) ?_
          rw [← hi]
          exact fun h => hj (e.injective h)
        have hy : ∀ j, j ≠ i → ∀ (m : ℕ) (f : Fin (m+1) ↪o Fin (k+1)),
            sface X f (v k ((cofaceEmb j).trans e)) = v m (f.trans ((cofaceEmb j).trans e)) :=
          fun j hj m f => (hv k m _ f (hface j hj)).symm
        obtain ⟨x,hxg,hx⟩ := F.fill k e i (fun j => v k ((cofaceEmb j).trans e))
          (fun j l hj hl m f g hfg => by
            rw [hy j hj,hy l hl]
            exact congrArg (v m) (congrArg (fun a : Fin (m+1) ↪o Fin (k+2) => a.trans e) hfg))
          (fun j hj => hvg k _ (hface j hj))
        refine ⟨k,e,x,he,hxg,?_⟩
        intro n c f hf hcL
        have hmiss : ∃ j, j ≠ i ∧ ∀ a, f a ≠ j := by
          by_contra hcon
          push Not at hcon
          have hsub : τ.erase (M.w τ) ⊆ chainImage c := by
            intro z hz
            obtain ⟨hzne,hzm⟩ := Finset.mem_erase.mp hz
            rw [← he] at hzm
            obtain ⟨j,rfl⟩ := (mem_chainImage _ _).mp hzm
            obtain ⟨a,ha⟩ := hcon j (fun h => hzne (by rw [h,hi]))
            exact (mem_chainImage _ _).mpr ⟨a,by rw [← hf]; exact congrArg e ha⟩
          obtain ⟨_,hσne,hσL,_,_,_,hσμ⟩ := M.pair τ hne hc hL
          have h3 := M.stage_down N (chainImage c) (τ.erase (M.w τ)) (chainImage_isChain c) hsub
            hσne hcL
          rcases h3 with h3 | h3
          · exact hσL h3
          · rw [hσμ,hμ] at h3
            exact lt_irrefl _ h3
        obtain ⟨j,hj,hfj⟩ := hmiss
        obtain ⟨f',hf'⟩ := exists_factor f (cofaceEmb j) (by
          intro z hz
          obtain ⟨a,rfl⟩ := (mem_chainImage _ _).mp hz
          obtain ⟨b,hb⟩ := Fin.exists_succAbove_eq (x:=f a) (y:=j) (hfj a)
          exact (mem_chainImage _ _).mpr ⟨b,hb⟩)
        rw [← hf',← sface_sface,hx j hj,hy j hj,← hf,← hf']
        rfl
      choose k e x he hxg hx using filler
      let V : ∀ n : ℕ, (Fin (n+1) ↪o P) → X.obj (op ⦋n⦌ₛ) := fun n c =>
        if L (chainImage c) ∨ M.μ (chainImage c) < N then v n c
        else if h : ∃ (τ : Finset P) (hτ : Top τ) (f : Fin (n+1) ↪o Fin (k τ hτ+2)),
            f.trans (e τ hτ) = c then
          sface X h.choose_spec.choose_spec.choose (x h.choose h.choose_spec.choose)
        else pt n
      have glue : ∀ (τ : Finset P) (hτ : Top τ) (τ' : Finset P) (hτ' : Top τ') (n : ℕ)
          (f : Fin (n+1) ↪o Fin (k τ hτ+2)) (f' : Fin (n+1) ↪o Fin (k τ' hτ'+2))
          (c : Fin (n+1) ↪o P), f.trans (e τ hτ) = c → f'.trans (e τ' hτ') = c →
          ¬(L (chainImage c) ∨ M.μ (chainImage c) < N) →
          sface X f (x τ hτ) = sface X f' (x τ' hτ') := by
        intro τ hτ τ' hτ' n f f' c hf hf' hc
        have key : ∀ (τ : Finset P) (hτ : Top τ) (f : Fin (n+1) ↪o Fin (k τ hτ+2)),
            f.trans (e τ hτ) = c → τ = insert (M.w (chainImage c)) (chainImage c) := by
          intro τ hτ f hf
          have hsub : chainImage c ⊆ τ := by
            rw [← hf]
            exact (chainImage_trans_subset _ _).trans (le_of_eq (he τ hτ))
          obtain ⟨hne,hch,hL,hw,hμ⟩ := hτ
          have hcase : chainImage c = τ ∨ chainImage c = τ.erase (M.w τ) := by
            by_contra hcon
            rw [not_or] at hcon
            obtain ⟨z,hz,hzc,hzw⟩ : ∃ z ∈ τ, z ∉ chainImage c ∧ z ≠ M.w τ := by
              by_contra h
              push Not at h
              by_cases hwc : M.w τ ∈ chainImage c
              · apply hcon.1
                refine Finset.Subset.antisymm hsub (fun z hz => ?_)
                by_contra hzc
                exact hzc (h z hz hzc ▸ hwc)
              · apply hcon.2
                refine Finset.Subset.antisymm (fun z hz => ?_) (fun z hz => ?_)
                · exact Finset.mem_erase.mpr ⟨fun h => hwc (h ▸ hz),hsub hz⟩
                · obtain ⟨hzne,hzm⟩ := Finset.mem_erase.mp hz
                  by_contra hzc
                  exact hzne (h z hzm hzc)
            have hsub' : chainImage c ⊆ τ.erase z := fun a ha =>
              Finset.mem_erase.mpr ⟨fun h => hzc (h ▸ ha),hsub ha⟩
            apply hc
            have hch' : IsChain (· ≤ ·) ((τ.erase z : Finset P) : Set P) :=
              hch.mono (Finset.coe_subset.mpr (Finset.erase_subset _ _))
            refine M.stage_down N (τ.erase z) (chainImage c) hch' hsub' (chainImage_nonempty c) ?_
            rw [← hμ]
            exact M.drop τ hne hch hL hw z hz hzw
          rcases hcase with h | h
          · rw [h,Finset.insert_eq_of_mem hw]
          · have hw' : M.w (chainImage c) = M.w τ := by
              rw [h]
              exact (M.pair τ hne hch hL).2.2.2.2.1
            rw [hw',h,Finset.insert_erase hw]
        have hττ : τ = τ' := (key τ hτ f hf).trans (key τ' hτ' f' hf').symm
        subst hττ
        have hff : f = f' := by
          ext a : 1
          apply (e τ hτ).injective
          exact congrArg (fun g : Fin (n+1) ↪o P => g a) (hf.trans hf'.symm)
        rw [hff]
      have value : ∀ (τ : Finset P) (hτ : Top τ) (n : ℕ) (f : Fin (n+1) ↪o Fin (k τ hτ+2)),
          V n (f.trans (e τ hτ)) = sface X f (x τ hτ) := by
        intro τ hτ n f
        by_cases hc : L (chainImage (f.trans (e τ hτ))) ∨ M.μ (chainImage (f.trans (e τ hτ))) < N
        · exact (ite_eq_left hc).trans (hx τ hτ n _ f rfl hc).symm
        have h : ∃ (τ' : Finset P) (hτ' : Top τ') (f' : Fin (n+1) ↪o Fin (k τ' hτ'+2)),
            f'.trans (e τ' hτ') = f.trans (e τ hτ) := ⟨τ,hτ,f,rfl⟩
        refine (ite_eq_right hc).trans ((dite_eq_left h).trans ?_)
        exact glue _ _ τ hτ n _ f _ h.choose_spec.choose_spec.choose_spec rfl hc
      have top : ∀ (n : ℕ) (c : Fin (n+1) ↪o P), ¬L (chainImage c) → M.μ (chainImage c) = N →
          ∃ (τ : Finset P) (hτ : Top τ) (f : Fin (n+1) ↪o Fin (k τ hτ+2)),
            f.trans (e τ hτ) = c := by
        intro n c hL hμ
        obtain ⟨hch,_,_,hw,_,hμτ,_⟩ := M.pair _ (chainImage_nonempty c) (chainImage_isChain c) hL
        have hτ : Top (insert (M.w (chainImage c)) (chainImage c)) := by
          refine ⟨Finset.insert_nonempty _ _,?_,?_,?_,hμτ.trans hμ⟩
          · rw [Finset.coe_insert]
            exact hch
          · exact fun h => hL (M.down _ _ (Finset.subset_insert _ _) (chainImage_nonempty c) h)
          · rw [hw]
            exact Finset.mem_insert_self _ _
        obtain ⟨f,hf⟩ := exists_factor c (e _ hτ) (by
          rw [he]
          exact Finset.subset_insert _ _)
        exact ⟨_,hτ,f,hf⟩
      refine ⟨V,?_,?_,?_⟩
      · intro n m c f hc
        by_cases hold : L (chainImage c) ∨ M.μ (chainImage c) < N
        · have hfold : L (chainImage (f.trans c)) ∨ M.μ (chainImage (f.trans c)) < N :=
            M.stage_down N _ _ (chainImage_isChain c) (chainImage_trans_subset f c)
              (chainImage_nonempty _) hold
          have h1 : V n c = v n c := ite_eq_left hold
          have h2 : V m (f.trans c) = v m (f.trans c) := ite_eq_left hfold
          rw [h1,h2]
          exact hv n m c f hold
        have hL : ¬L (chainImage c) := fun h => hold (Or.inl h)
        have hμ : M.μ (chainImage c) = N := by
          have h1 : M.μ (chainImage c) < N+1 := hc.resolve_left hL
          have h2 : ¬M.μ (chainImage c) < N := fun h => hold (Or.inr h)
          omega
        obtain ⟨τ,hτ,g,rfl⟩ := top n c hL hμ
        have h1 := value τ hτ m (f.trans g)
        change V m ((f.trans g).trans (e τ hτ)) = sface X f (V n (g.trans (e τ hτ)))
        rw [h1,value τ hτ n g,sface_sface]
      · intro n c hc
        by_cases hold : L (chainImage c) ∨ M.μ (chainImage c) < N
        · have h1 : V n c = v n c := ite_eq_left hold
          rw [h1]
          exact hvg n c hold
        have hL : ¬L (chainImage c) := fun h => hold (Or.inl h)
        have hμ : M.μ (chainImage c) = N := by
          have h1 : M.μ (chainImage c) < N+1 := hc.resolve_left hL
          have h2 : ¬M.μ (chainImage c) < N := fun h => hold (Or.inr h)
          omega
        obtain ⟨τ,hτ,g,rfl⟩ := top n c hL hμ
        rw [value τ hτ n g]
        exact F.restrict _ _ _ _ _ (hxg τ hτ)
      · intro n c hc
        have h1 : V n c = v n c := ite_eq_left (Or.inl hc)
        rw [h1]
        exact hvu n c hc
  have : Fintype P := Fintype.ofFinite P
  let N := (Finset.univ : Finset (Finset P)).sup M.μ + 1
  have hN : ∀ s : Finset P, M.μ s < N := fun s =>
    Nat.lt_succ_of_le (Finset.le_sup (f:=M.μ) (Finset.mem_univ s))
  obtain ⟨v,hv,hvg,hvu⟩ := stage N
  exact ⟨v,fun n m c f _ => hv n m c f (Or.inr (hN _)),fun n c => hvg n c (Or.inr (hN _)),hvu⟩

end Matching

abbrev PrismPoset (s t : ℕ) : Type := Fin (s+1) × Fin (t+1)

def PrismBase (s t : ℕ) (σ : Finset (PrismPoset s t)) : Prop :=
  (∀ p ∈ σ, p.1 = 0) ∨ σ.image Prod.snd ≠ Finset.univ

def prismPositive {s t : ℕ} (σ : Finset (PrismPoset s t)) : Finset (PrismPoset s t) :=
  σ.filter (fun p => p.1 ≠ 0)

def prismVertex {s t : ℕ} (σ : Finset (PrismPoset s t)) : PrismPoset s t :=
  (0, if h : ((prismPositive σ).image Prod.snd).Nonempty then
    ((prismPositive σ).image Prod.snd).min' h else 0)

def prismRank {s t : ℕ} (σ : Finset (PrismPoset s t)) : ℕ :=
  (prismPositive σ).card * (Fintype.card (PrismPoset s t) + 2) +
    (insert (prismVertex σ) σ).card

def prismMatching (s t : ℕ) : Matching (PrismBase s t) where
  w := prismVertex
  μ := prismRank
  down := by
    intro σ τ hsub _ h
    rcases h with h | h
    · exact Or.inl (fun p hp => h p (hsub hp))
    · refine Or.inr (fun ht => h (Finset.eq_univ_of_forall (fun y => ?_)))
      have hy : y ∈ τ.image Prod.snd := ht ▸ Finset.mem_univ y
      exact Finset.image_subset_image hsub hy
  pair := by
    intro σ _ hσ hL
    rw [PrismBase,not_or,not_not] at hL
    obtain ⟨hpos,hsurj⟩ := hL
    push Not at hpos
    obtain ⟨p,hp,hp0⟩ := hpos
    have hne : ((prismPositive σ).image Prod.snd).Nonempty :=
      ⟨p.2,Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hp,hp0⟩)⟩
    obtain ⟨q,hq,hqb⟩ := Finset.mem_image.mp (Finset.min'_mem _ hne)
    have hqσ : q ∈ σ := (Finset.mem_filter.mp hq).1
    have hq0 : q.1 ≠ 0 := (Finset.mem_filter.mp hq).2
    have hw : prismVertex σ = (0,q.2) := by
      rw [prismVertex,dite_eq_left hne,hqb]
    have hqw : q ≠ prismVertex σ := fun h => hq0 (by rw [h,hw])
    have hfi : prismPositive (insert (prismVertex σ) σ) = prismPositive σ := by
      unfold prismPositive
      rw [Finset.filter_insert,ite_eq_right]
      rw [hw]
      exact fun h => h rfl
    have hfe : prismPositive (σ.erase (prismVertex σ)) = prismPositive σ := by
      unfold prismPositive
      rw [Finset.filter_erase,Finset.erase_eq_of_notMem]
      intro h
      exact (Finset.mem_filter.mp h).2 (by rw [hw])
    have hvi : prismVertex (insert (prismVertex σ) σ) = prismVertex σ := by
      conv_lhs => rw [prismVertex,hfi]
      rfl
    have hve : prismVertex (σ.erase (prismVertex σ)) = prismVertex σ := by
      conv_lhs => rw [prismVertex,hfe]
      rfl
    have hie : insert (prismVertex σ) (σ.erase (prismVertex σ)) = insert (prismVertex σ) σ := by
      ext a
      simp only [Finset.mem_insert,Finset.mem_erase]
      tauto
    refine ⟨?_,⟨q,Finset.mem_erase.mpr ⟨hqw,hqσ⟩⟩,?_,hvi,hve,?_,?_⟩
    · refine hσ.insert (fun x hx _ => ?_)
      rw [hw]
      by_cases hx0 : x.1 = 0
      · right
        have hxq : x ≤ q := by
          rcases eq_or_ne x q with h | h
          · exact h.le
          rcases hσ hx hqσ h with h | h
          · exact h
          · exact (hq0 (le_antisymm (hx0 ▸ h.1) (Fin.zero_le _))).elim
        exact ⟨hx0.le,hxq.2⟩
      · left
        refine ⟨Fin.zero_le _,?_⟩
        rw [← show ((prismPositive σ).image Prod.snd).min' hne = q.2 from hqb.symm]
        exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hx,hx0⟩))
    · rw [PrismBase,not_or,not_not]
      refine ⟨fun h => hq0 (h q (Finset.mem_erase.mpr ⟨hqw,hqσ⟩)),?_⟩
      apply Finset.eq_univ_of_forall
      intro y
      have hy : y ∈ σ.image Prod.snd := hsurj ▸ Finset.mem_univ y
      obtain ⟨a,ha,hay⟩ := Finset.mem_image.mp hy
      by_cases haw : a = prismVertex σ
      · refine Finset.mem_image.mpr ⟨q,Finset.mem_erase.mpr ⟨hqw,hqσ⟩,?_⟩
        rw [← hay,haw,hw]
      · exact Finset.mem_image.mpr ⟨a,Finset.mem_erase.mpr ⟨haw,ha⟩,hay⟩
    · rw [prismRank,prismRank,hfi,hvi,Finset.insert_idem]
    · rw [prismRank,prismRank,hfe,hve,hie]
  drop := by
    intro τ _ _ _ hw e he hew
    right
    have hins : insert (prismVertex τ) τ = τ := Finset.insert_eq_of_mem hw
    have hlt : (τ.erase e).card < τ.card := Finset.card_erase_lt_of_mem he
    by_cases he0 : e.1 = 0
    · have hf : prismPositive (τ.erase e) = prismPositive τ := by
        unfold prismPositive
        rw [Finset.filter_erase,Finset.erase_eq_of_notMem]
        intro h
        exact (Finset.mem_filter.mp h).2 he0
      have hv : prismVertex (τ.erase e) = prismVertex τ := by
        conv_lhs => rw [prismVertex,hf]
        rfl
      have hm : prismVertex τ ∈ τ.erase e := Finset.mem_erase.mpr ⟨hew.symm,hw⟩
      rw [prismRank,prismRank,hf,hv,Finset.insert_eq_of_mem hm,hins]
      omega
    · have hf : prismPositive (τ.erase e) = (prismPositive τ).erase e := by
        unfold prismPositive
        rw [Finset.filter_erase]
      have hmem : e ∈ prismPositive τ := Finset.mem_filter.mpr ⟨he,he0⟩
      obtain ⟨a,ha⟩ : ∃ a, (prismPositive τ).card = a+1 :=
        ⟨(prismPositive τ).card-1,(Nat.sub_add_cancel (Finset.card_pos.mpr ⟨e,hmem⟩)).symm⟩
      have hb : (insert (prismVertex (τ.erase e)) (τ.erase e)).card ≤
          Fintype.card (PrismPoset s t) := Finset.card_le_univ _
      rw [prismRank,prismRank,hf,Finset.card_erase_of_mem hmem,ha,Nat.add_sub_cancel,add_one_mul]
      omega

end Novikov
