module

public import Novikov.SmoothCobordism.HandleHomology.Descent
public import Novikov.SmoothCobordism.HandleHomology.Level
public import Novikov.SmoothCobordism.HandleHomology.Collar
public import Novikov.SmoothCobordism.Trajectory

@[expose] public section

noncomputable section

open Set Function Filter Topology TopologicalSpace
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open scoped Manifold ContDiff

namespace Novikov.SmoothCobordism.HandleHomology

open RelativeCobordism RelativeCobordism.MorseFunction
  RelativeCobordism.MorseFunction.GradientLikeField

universe u

def coverTranslate {E π : Type*} [TopologicalSpace E] [Group π] [MulAction π E]
    [ContinuousConstSMul π E] {X : Type*} [TopologicalSpace X] (p : C(E, X))
    (hp : ∀ (g : π) x, p (g • x) = p x) (s : Set X) (g : π) : C(p ⁻¹' s, p ⁻¹' s) :=
  ⟨fun x => ⟨g • x.1, show p (g • x.1) ∈ s by rw [hp]; exact x.2⟩,
    ((continuous_const_smul g).comp continuous_subtype_val).subtype_mk _⟩

section Cover

variable {X : Type u} [TopologicalSpace X] {E : Type u} [TopologicalSpace E] {π : Type u}
  [Group π] [MulAction π E] [ContinuousConstSMul π E] (p : C(E, X))
  (hp : ∀ (g : π) x, p (g • x) = p x)

abbrev sublevelPair (A Y : Set X) : Set (p ⁻¹' Y) := Subtype.val ⁻¹' (p ⁻¹' A)

theorem mapsTo_coverTranslate (A Y : Set X) (g : π) :
    MapsTo (coverTranslate p hp Y g) (sublevelPair p A Y) (sublevelPair p A Y) :=
  fun y hy => show p (g • y.1) ∈ A by
    rw [hp]
    exact hy

def translateHomology (A Y : Set X) (g : π) (n : ℕ) :
    Relative.Homology ℤ (sublevelPair p A Y) n →ₗ[ℤ]
      Relative.Homology ℤ (sublevelPair p A Y) n :=
  (Relative.inducedMap ℤ _ _ (coverTranslate p hp Y g)
    (mapsTo_coverTranslate p hp A Y g)).homologyMap n

def orbitSum (A Y : Set X) (l : ℕ) {I : Type u}
    (β : I → Relative.Homology ℤ (sublevelPair p A Y) l) :
    (π × I →₀ ℤ) →ₗ[ℤ] Relative.Homology ℤ (sublevelPair p A Y) l :=
  Finsupp.linearCombination ℤ fun x : π × I => translateHomology p hp A Y x.1 l (β x.2)

theorem orbitSum_single (A Y : Set X) (l : ℕ) {I : Type u}
    (β : I → Relative.Homology ℤ (sublevelPair p A Y) l) (x : π × I) (a : ℤ) :
    orbitSum p hp A Y l β (Finsupp.single x a) =
      a • translateHomology p hp A Y x.1 l (β x.2) :=
  Finsupp.linearCombination_single ..

def HandleBasis (A Y : Set X) (l : ℕ) (I : Type u) : Prop :=
  (∀ n, n ≠ l → Subsingleton (Relative.Homology ℤ (sublevelPair p A Y) n)) ∧
    ∃ β : I → Relative.Homology ℤ (sublevelPair p A Y) l, Bijective (orbitSum p hp A Y l β)

theorem handleBasis_of_subsingleton {A Y : Set X} {l : ℕ} {I : Type u} [IsEmpty I]
    (h : ∀ n, Subsingleton (Relative.Homology ℤ (sublevelPair p A Y) n)) :
    HandleBasis p hp A Y l I := by
  refine ⟨fun n _ => h n, fun i => isEmptyElim i, ?_, fun y => ⟨0, ?_⟩⟩
  · exact fun a b _ => Subsingleton.elim a b
  · have := h l
    exact Subsingleton.elim _ _

theorem HandleBasis.congr {A Y : Set X} {l : ℕ} {I J : Type u} (e : I ≃ J)
    (h : HandleBasis p hp A Y l I) : HandleBasis p hp A Y l J := by
  obtain ⟨h₀, β, hβ⟩ := h
  refine ⟨h₀, β ∘ e.symm, ?_⟩
  have : orbitSum p hp A Y l (β ∘ e.symm) = orbitSum p hp A Y l β ∘ₗ
      (Finsupp.domLCongr ((Equiv.refl π).prodCongr e.symm) :
        (π × J →₀ ℤ) ≃ₗ[ℤ] (π × I →₀ ℤ)).toLinearMap := by
    refine Finsupp.lhom_ext fun x a => ?_
    simp [orbitSum]
  rw [this]
  exact hβ.comp (Finsupp.domLCongr _).bijective

def stepMap {M Y : Set X} (hMY : M ⊆ Y) : C(p ⁻¹' M, p ⁻¹' Y) :=
  ⟨inclusion (preimage_mono hMY), continuous_inclusion (preimage_mono hMY)⟩

theorem mapsTo_stepMap {A M Y : Set X} (hMY : M ⊆ Y) :
    MapsTo (stepMap p hMY) (sublevelPair p A M) (sublevelPair p A Y) := fun _ h => h

theorem mapsTo_enlarge {A M Y : Set X} (hAM : A ⊆ M) :
    MapsTo (ContinuousMap.id (p ⁻¹' Y)) (sublevelPair p A Y) (sublevelPair p M Y) :=
  fun _ h => hAM h

def tripleIn {A M Y : Set X} (hMY : M ⊆ Y) :
    ChainMap (Relative.complex ℤ (sublevelPair p A M)) (Relative.complex ℤ (sublevelPair p A Y)) :=
  Relative.inducedMap ℤ _ _ (stepMap p hMY) (mapsTo_stepMap p hMY)

def tripleOut {A M Y : Set X} (hAM : A ⊆ M) :
    ChainMap (Relative.complex ℤ (sublevelPair p A Y)) (Relative.complex ℤ (sublevelPair p M Y)) :=
  Relative.inducedMap ℤ _ _ (ContinuousMap.id _) (mapsTo_enlarge p hAM)

theorem shortExact_triple {A M Y : Set X} (hAM : A ⊆ M) (hMY : M ⊆ Y) :
    ShortExact (tripleIn p (A := A) hMY) (tripleOut p (Y := Y) hAM) := by
  have hsub : p ⁻¹' M ⊆ p ⁻¹' Y := preimage_mono hMY
  set ι := stepMap p hMY with hιdef
  have hι : MapsTo ι (sublevelPair p A M) (sublevelPair p A Y) := mapsTo_stepMap p hMY
  have hid : MapsTo (ContinuousMap.id (p ⁻¹' Y)) (sublevelPair p A Y) (sublevelPair p M Y) :=
    mapsTo_enlarge p hAM
  set i := Relative.inducedMap ℤ (sublevelPair p A M) (sublevelPair p A Y) ι hι with hi
  set j := Relative.inducedMap ℤ (sublevelPair p A Y) (sublevelPair p M Y)
    (ContinuousMap.id _) hid with hj
  change ShortExact i j
  have hι' : Injective ι := inclusion_injective hsub
  have hιe : IsEmbedding ι := IsEmbedding.inclusion hsub
  have hrange : range ι = sublevelPair p M Y := range_inclusion hsub
  refine ⟨fun n => ?_, fun n => ?_, fun n => ?_⟩
  · refine (injective_iff_map_eq_zero _).2 fun z hz => ?_
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    have hx : push ℤ ι n x ∈ supportedIn ℤ (sublevelPair p A Y) n :=
      (Submodule.Quotient.mk_eq_zero _).1 hz
    exact (Submodule.Quotient.mk_eq_zero _).2 (supportedIn_preimage ℤ ι hιe x hx)
  · intro z
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    exact ⟨Submodule.Quotient.mk x,
      congrArg Submodule.Quotient.mk (push_id ℤ n x)⟩
  · intro z
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    have e : j.f n (Submodule.Quotient.mk x) = Submodule.Quotient.mk x :=
      congrArg Submodule.Quotient.mk (push_id ℤ n x)
    constructor
    · intro hz
      have hx : x ∈ supportedIn ℤ (sublevelPair p M Y) n :=
        (Submodule.Quotient.mk_eq_zero _).1 (e.symm.trans hz)
      rw [← hrange, ← image_univ, ← Chains.map_supportedIn ℤ ι hιe.isInducing] at hx
      obtain ⟨y, -, hy⟩ := hx
      exact ⟨Submodule.Quotient.mk y, congrArg Submodule.Quotient.mk hy⟩
    · rintro ⟨w, hw⟩
      obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ w
      refine hw ▸ ?_
      have e' : j.f n (i.f n (Submodule.Quotient.mk y)) =
          Submodule.Quotient.mk (push ℤ ι n y) :=
        congrArg Submodule.Quotient.mk (push_id ℤ n _)
      refine e'.trans ((Submodule.Quotient.mk_eq_zero _).2 ?_)
      refine push_supportedIn ℤ ι (A := univ) (fun w _ => ?_) n (mem_supportedIn_univ y)
      exact hrange.subset (mem_range_self w)

theorem bijective_tripleIn {A M Y : Set X} (hAM : A ⊆ M) (hMY : M ⊆ Y)
    (h : ∀ n, Subsingleton (Relative.Homology ℤ (sublevelPair p M Y) n)) (n : ℕ) :
    Bijective ((tripleIn p (A := A) hMY).homologyMap n) := by
  have S := shortExact_triple p hAM hMY
  have hz (m : ℕ) (z : (Relative.complex ℤ (sublevelPair p M Y)).Homology m) : z = 0 := by
    have := h m
    exact Subsingleton.elim _ _
  refine ⟨(injective_iff_map_eq_zero _).2 fun z h0 => ?_, fun z => ?_⟩
  · obtain ⟨w, rfl⟩ := (S.exact_left n z).1 h0
    rw [hz (n + 1) w, map_zero]
  · exact (S.exact_middle n z).1 (hz n _)

theorem bijective_tripleOut {A M Y : Set X} (hAM : A ⊆ M) (hMY : M ⊆ Y)
    (h : ∀ n, Subsingleton (Relative.Homology ℤ (sublevelPair p A M) n)) (n : ℕ) :
    Bijective ((tripleOut p (Y := Y) hAM).homologyMap n) := by
  have S := shortExact_triple p hAM hMY
  have hz (m : ℕ) (z : (Relative.complex ℤ (sublevelPair p A M)).Homology m) : z = 0 := by
    have := h m
    exact Subsingleton.elim _ _
  refine ⟨(injective_iff_map_eq_zero _).2 fun z h0 => ?_, fun z => ?_⟩
  · obtain ⟨w, rfl⟩ := (S.exact_middle n z).1 h0
    rw [hz n w, map_zero]
  · cases n with
    | zero => exact S.surjective_zero z
    | succ m => exact (S.exact_right m z).1 (hz m _)

theorem HandleBasis.trans {A M Y : Set X} (hAM : A ⊆ M) (hMY : M ⊆ Y) {l : ℕ} {I J : Type u}
    (h₁ : HandleBasis p hp A M l I) (h₂ : HandleBasis p hp M Y l J) :
    HandleBasis p hp A Y l (I ⊕ J) := by
  obtain ⟨v₁, β₁, b₁⟩ := h₁
  obtain ⟨v₂, β₂, b₂⟩ := h₂
  set ι := stepMap p hMY with hιdef
  have hι : MapsTo ι (sublevelPair p A M) (sublevelPair p A Y) := mapsTo_stepMap p hMY
  have hid : MapsTo (ContinuousMap.id (p ⁻¹' Y)) (sublevelPair p A Y) (sublevelPair p M Y) :=
    mapsTo_enlarge p hAM
  set i := Relative.inducedMap ℤ (sublevelPair p A M) (sublevelPair p A Y) ι hι with hi
  set j := Relative.inducedMap ℤ (sublevelPair p A Y) (sublevelPair p M Y)
    (ContinuousMap.id _) hid with hj
  have S : ShortExact i j := shortExact_triple p hAM hMY
  have hzero₂ (n : ℕ) (hn : n ≠ l) (z : (Relative.complex ℤ (sublevelPair p M Y)).Homology n) :
      z = 0 := by
    have := v₂ n hn
    exact Subsingleton.elim _ _
  have hzero₁ (n : ℕ) (hn : n ≠ l) (z : (Relative.complex ℤ (sublevelPair p A M)).Homology n) :
      z = 0 := by
    have := v₁ n hn
    exact Subsingleton.elim _ _
  have hiinj : Injective (i.homologyMap l) := by
    refine (injective_iff_map_eq_zero _).2 fun z hz => ?_
    obtain ⟨w, rfl⟩ := (S.exact_left l z).1 hz
    rw [hzero₂ (l + 1) (by omega) w, map_zero]
  have hjsurj : Surjective (j.homologyMap l) := by
    intro z
    cases l with
    | zero => exact S.surjective_zero z
    | succ m => exact (S.exact_right m z).1 (hzero₁ m (by omega) _)
  choose s hs using hjsurj
  refine ⟨fun n hn => ?_, Sum.elim (i.homologyMap l ∘ β₁) (s ∘ β₂), ?_⟩
  · refine subsingleton_of_forall_eq 0 fun z => ?_
    obtain ⟨w, rfl⟩ := (S.exact_middle n z).1 (hzero₂ n hn _)
    rw [hzero₁ n hn w, map_zero]
  have htι (g : π) (w) : translateHomology p hp A Y g l (i.homologyMap l w) =
      i.homologyMap l (translateHomology p hp A M g l w) := by
    have h₁ := DFunLike.congr_fun (relative_comp ι (coverTranslate p hp Y g) hι
      (mapsTo_coverTranslate p hp A Y g) (fun _ h => mapsTo_coverTranslate p hp A Y g (hι h)) l) w
    have h₂ := DFunLike.congr_fun (relative_comp (coverTranslate p hp M g) ι
      (mapsTo_coverTranslate p hp A M g) hι
      (fun _ h => hι (mapsTo_coverTranslate p hp A M g h)) l) w
    exact h₁.symm.trans h₂
  have htj (g : π) (w) : j.homologyMap l (translateHomology p hp A Y g l w) =
      translateHomology p hp M Y g l (j.homologyMap l w) := by
    have h₁ := DFunLike.congr_fun (relative_comp (coverTranslate p hp Y g) (ContinuousMap.id _)
      (mapsTo_coverTranslate p hp A Y g) hid
      (fun _ h => hid (mapsTo_coverTranslate p hp A Y g h)) l) w
    have h₂ := DFunLike.congr_fun (relative_comp (ContinuousMap.id _) (coverTranslate p hp Y g)
      hid (mapsTo_coverTranslate p hp M Y g)
      (fun _ h => mapsTo_coverTranslate p hp M Y g (hid h)) l) w
    exact h₁.symm.trans h₂
  set Φ₁ := orbitSum p hp A M l β₁ with hΦ₁
  set Φ₂ := orbitSum p hp M Y l β₂ with hΦ₂
  set Ψ := orbitSum p hp A Y l (s ∘ β₂) with hΨ
  have hjΨ : j.homologyMap l ∘ₗ Ψ = Φ₂ := by
    refine Finsupp.lhom_ext fun x a => ?_
    have h₁ : Ψ (Finsupp.single x a) = a • translateHomology p hp A Y x.1 l (s (β₂ x.2)) :=
      orbitSum_single p hp A Y l _ x a
    have h₂ : Φ₂ (Finsupp.single x a) = a • translateHomology p hp M Y x.1 l (β₂ x.2) :=
      orbitSum_single p hp M Y l _ x a
    exact ((congrArg (j.homologyMap l) h₁).trans (map_zsmul (j.homologyMap l) a _)).trans
      ((congrArg (a • ·) ((htj _ _).trans (congrArg _ (hs _)))).trans h₂.symm)
  set e : (π × (I ⊕ J) →₀ ℤ) ≃ₗ[ℤ] (π × I →₀ ℤ) × (π × J →₀ ℤ) :=
    (Finsupp.domLCongr (Equiv.prodSumDistrib π I J)).trans
      (Finsupp.sumFinsuppLEquivProdFinsupp ℤ) with he
  have hel (x : π × (I ⊕ J)) (a : ℤ) : e (Finsupp.single x a) =
      Finsupp.sumFinsuppLEquivProdFinsupp ℤ
        (Finsupp.single (Equiv.prodSumDistrib π I J x) a) := by
    rw [he, LinearEquiv.trans_apply, Finsupp.domLCongr_single]
  have hsplit : orbitSum p hp A Y l (Sum.elim (i.homologyMap l ∘ β₁) (s ∘ β₂)) =
      (i.homologyMap l ∘ₗ Φ₁).coprod Ψ ∘ₗ e.toLinearMap := by
    refine Finsupp.lhom_ext fun x a => ?_
    classical
    obtain ⟨g, q | q⟩ := x
    · have : e (Finsupp.single (g, Sum.inl q) a) = (Finsupp.single (g, q) a, 0) := by
        rw [hel]
        refine Prod.ext (Finsupp.ext fun y => ?_) (Finsupp.ext fun y => ?_)
        · rw [Finsupp.fst_sumFinsuppLEquivProdFinsupp]
          simp [Finsupp.single_apply]
        · rw [Finsupp.snd_sumFinsuppLEquivProdFinsupp]
          simp
      have h₁ : Φ₁ (Finsupp.single (g, q) a) = a • translateHomology p hp A M g l (β₁ q) :=
        orbitSum_single p hp A M l _ _ a
      have h₂ : ((i.homologyMap l ∘ₗ Φ₁).coprod Ψ) (e (Finsupp.single (g, Sum.inl q) a)) =
          i.homologyMap l (Φ₁ (Finsupp.single (g, q) a)) := by
        rw [this]
        exact (congrArg₂ (· + ·) rfl (map_zero Ψ)).trans (add_zero _)
      refine (orbitSum_single p hp A Y l _ _ a).trans (Eq.trans ?_ h₂.symm)
      refine Eq.trans ?_ ((congrArg (i.homologyMap l) h₁).trans
        (map_zsmul (i.homologyMap l) a _)).symm
      exact congrArg (a • ·) (htι g (β₁ q))
    · have : e (Finsupp.single (g, Sum.inr q) a) = (0, Finsupp.single (g, q) a) := by
        rw [hel]
        refine Prod.ext (Finsupp.ext fun y => ?_) (Finsupp.ext fun y => ?_)
        · rw [Finsupp.fst_sumFinsuppLEquivProdFinsupp]
          simp
        · rw [Finsupp.snd_sumFinsuppLEquivProdFinsupp]
          simp [Finsupp.single_apply]
      have h₁ : Ψ (Finsupp.single (g, q) a) = a • translateHomology p hp A Y g l (s (β₂ q)) :=
        orbitSum_single p hp A Y l _ _ a
      have h₂ : ((i.homologyMap l ∘ₗ Φ₁).coprod Ψ) (e (Finsupp.single (g, Sum.inr q) a)) =
          Ψ (Finsupp.single (g, q) a) := by
        rw [this]
        exact (congrArg₂ (· + ·) (map_zero (i.homologyMap l ∘ₗ Φ₁)) rfl).trans (zero_add _)
      exact (orbitSum_single p hp A Y l _ _ a).trans (h₁.symm.trans h₂.symm)
  rw [hsplit]
  refine Bijective.comp (g := ⇑((i.homologyMap l ∘ₗ Φ₁).coprod Ψ)) ?_ e.bijective
  have hji (w) : j.homologyMap l (i.homologyMap l w) = 0 :=
    (S.exact_middle l).apply_apply_eq_zero w
  have hjΨ' (b) : j.homologyMap l (Ψ b) = Φ₂ b := DFunLike.congr_fun hjΨ b
  have hadd (a b) : ((i.homologyMap l ∘ₗ Φ₁).coprod Ψ) (a, b) =
      i.homologyMap l (Φ₁ a) + Ψ b := rfl
  constructor
  · rintro ⟨a, b⟩ ⟨a', b'⟩ h
    have h : i.homologyMap l (Φ₁ a) + Ψ b = i.homologyMap l (Φ₁ a') + Ψ b' :=
      (hadd a b).symm.trans (h.trans (hadd a' b'))
    have h' := congrArg (j.homologyMap l) h
    have key (a b) : j.homologyMap l (i.homologyMap l (Φ₁ a) + Ψ b) = Φ₂ b :=
      (map_add (j.homologyMap l) _ _).trans
        ((congrArg₂ (· + ·) (hji _) (hjΨ' b)).trans (zero_add _))
    rw [key, key] at h'
    obtain rfl := b₂.injective h'
    obtain rfl := b₁.injective (hiinj (add_right_cancel h))
    rfl
  · intro y
    obtain ⟨b, hb⟩ := b₂.surjective (j.homologyMap l y)
    have : j.homologyMap l (y - Ψ b) = 0 :=
      (map_sub (j.homologyMap l) _ _).trans
        (sub_eq_zero.2 (hb.symm.trans (hjΨ' b).symm))
    obtain ⟨w, hw⟩ := (S.exact_middle l _).1 this
    obtain ⟨a, ha⟩ := b₁.surjective w
    exact ⟨(a, b), (hadd a b).trans ((congrArg (· + Ψ b)
      ((congrArg (i.homologyMap l) ha).trans hw)).trans (sub_add_cancel y (Ψ b)))⟩

end Cover

theorem bijective_orbitSum_sheets {X : Type u} [TopologicalSpace X] {E : Type u}
    [TopologicalSpace E] {π : Type u} [Group π] [MulAction π E] [ContinuousConstSMul π E]
    (p : C(E, X)) (hπ : ∀ (g : π) x, p (g • x) = p x) {A Y : Set X} {ι : Type u} {M : Type*}
    [TopologicalSpace M] {N : Set M} {l : ℕ} (j : π × ι → C(M, p ⁻¹' Y))
    (hj : ∀ s, MapsTo (j s) N (sublevelPair p A Y))
    (htr : ∀ g i z, (j (g, i) z).1 = g • (j (1, i) z).1)
    (hbij : Bijective (Finsupp.lsum ℤ fun s : π × ι =>
      (Relative.inducedMap ℤ N (sublevelPair p A Y) (j s) (hj s)).homologyMap l))
    (e : Relative.Homology ℤ N l ≃ₗ[ℤ] ℤ) :
    Bijective (orbitSum p hπ A Y l fun i =>
      (Relative.inducedMap ℤ N (sublevelPair p A Y) (j (1, i)) (hj (1, i))).homologyMap l
        (e.symm 1)) := by
  have htj (x : π × ι) : translateHomology p hπ A Y x.1 l
      ((Relative.inducedMap ℤ N (sublevelPair p A Y) (j (1, x.2)) (hj (1, x.2))).homologyMap l
        (e.symm 1)) =
      (Relative.inducedMap ℤ N (sublevelPair p A Y) (j x) (hj x)).homologyMap l (e.symm 1) := by
    have hm : (coverTranslate p hπ Y x.1).comp (j (1, x.2)) = j x :=
      ContinuousMap.ext fun z => Subtype.ext (htr x.1 x.2 z).symm
    have h := DFunLike.congr_fun (relative_comp (j (1, x.2)) (coverTranslate p hπ Y x.1)
      (hj (1, x.2)) (mapsTo_coverTranslate p hπ A Y x.1) (hm.symm ▸ hj x) l) (e.symm 1)
    refine h.symm.trans ?_
    congr 3
  have heq : orbitSum p hπ A Y l (fun i => (Relative.inducedMap ℤ N (sublevelPair p A Y)
        (j (1, i)) (hj (1, i))).homologyMap l (e.symm 1)) =
      (Finsupp.lsum ℤ fun s : π × ι =>
        (Relative.inducedMap ℤ N (sublevelPair p A Y) (j s) (hj s)).homologyMap l) ∘ₗ
        (Finsupp.mapRange.linearEquiv e.symm).toLinearMap := by
    refine Finsupp.lhom_ext fun x a => ?_
    have h₁ : Finsupp.mapRange.linearEquiv e.symm (Finsupp.single x a) =
        Finsupp.single x (e.symm a) := by
      simp
    have h₂ : e.symm a = a • e.symm 1 := by
      rw [← map_zsmul, smul_eq_mul, mul_one]
    refine (orbitSum_single p hπ A Y l _ x a).trans ?_
    rw [htj]
    refine Eq.symm ?_
    change (Finsupp.lsum ℤ fun s : π × ι =>
      (Relative.inducedMap ℤ N (sublevelPair p A Y) (j s) (hj s)).homologyMap l)
        (Finsupp.mapRange.linearEquiv e.symm (Finsupp.single x a)) = _
    rw [h₁, Finsupp.lsum_single, h₂, map_zsmul]
  rw [heq]
  exact hbij.comp (Finsupp.mapRange.linearEquiv e.symm).bijective

variable {k : ℕ} {V V' : CompactManifold.{u} (manifoldModel (k + 1))}
  {B : CompactManifold.{u} (closedModel k)} {c : RelativeCobordism V V' B} {f : c.MorseFunction}
  {ξ : f.GradientLikeField}

section Flow

variable (S : SpeedFlow ξ) {E : Type u} [TopologicalSpace E] (p : C(E, c.total))
  (hcov : IsCoveringMap p)

theorem descending {α β : ℝ} (hα : 0 < α) (hβ : β < 1)
    (hcrit : ∀ q ∈ f.criticalPoints, f q ∉ Icc α β) :
    DescendingFlow (fun t x => S.Φ (-t) x) f α β where
  continuous := S.reverse.continuous
  zero := S.reverse.zero
  add := S.reverse.add
  continuous_value := f.contMDiff.continuous
  antitone x := fun _ _ h => S.monotone_value x (neg_le_neg h)
  strict x hx t ht := by
    have h := S.strictMono_value (x := x) ⟨hα.trans_le hx.1, hx.2.trans_lt hβ⟩
      (fun h => hcrit x h hx) (neg_lt_zero.2 ht)
    simpa only [S.zero] using h

include hcov in
theorem vanishing_interior {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < 1)
    (hcrit : ∀ q ∈ f.criticalPoints, f q ∉ Icc a b) {A Y : Set c.total}
    (hA : ∀ x ∈ A, ∀ t, 0 ≤ t → S.Φ (-t) x ∈ A) (hY : ∀ x ∈ Y, ∀ t, 0 ≤ t → S.Φ (-t) x ∈ Y)
    (haA : ∀ x ∈ Y, f x ≤ a → x ∈ A) (hYb : ∀ x ∈ Y, f x ≤ b) (n : ℕ) :
    Subsingleton (Relative.Homology ℤ (sublevelPair p A Y) n) := by
  have hC : IsClosed (f '' f.criticalPoints) := (ξ.finite_criticalPoints.image f).isClosed
  obtain ⟨α, hα, hα0, hαcrit⟩ : ∃ α < a, 0 < α ∧ ∀ q ∈ f.criticalPoints, f q ∉ Icc α b := by
    have h₁ : ∀ᶠ α in 𝓝[<] a, ∀ v ∈ f '' f.criticalPoints, v < a → v < α := by
      refine (ξ.finite_criticalPoints.image f).eventually_all.2 fun v _ => ?_
      by_cases hv : v < a
      · exact nhdsWithin_le_nhds ((eventually_gt_nhds hv).mono fun _ h _ => h)
      · exact Eventually.of_forall fun _ h => (hv h).elim
    obtain ⟨α, ⟨h, h0⟩, hα⟩ :=
      ((h₁.and (nhdsWithin_le_nhds (eventually_gt_nhds ha))).and self_mem_nhdsWithin).exists
    refine ⟨α, hα, h0, fun q hq hmem => ?_⟩
    rcases lt_or_ge (f q) a with hlt | hge
    · exact hmem.1.not_gt (h _ (mem_image_of_mem f hq) hlt)
    · exact hcrit q hq ⟨hge, hmem.2⟩
  exact (descending S hα0 hb hαcrit).subsingleton_relative p hcov hα hab hA hY haA hYb n

theorem flow_mem_sublevel {a : ℝ} (x : c.total) (hx : f x ≤ a) (t : ℝ) (ht : 0 ≤ t) :
    f (S.Φ (-t) x) ≤ a := by
  have h := S.monotone_value x (neg_nonpos.2 ht)
  simp only [S.zero] at h
  exact h.trans hx

theorem flow_mem_strict {a : ℝ} (x : c.total) (hx : f x < a) (t : ℝ) (ht : 0 ≤ t) :
    f (S.Φ (-t) x) < a := by
  have h := S.monotone_value x (neg_nonpos.2 ht)
  simp only [S.zero] at h
  exact h.trans_lt hx

include S hcov in
theorem vanishing_lower {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1)
    (hcrit : ∀ q ∈ f.criticalPoints, ε < f q) (n : ℕ) :
    Subsingleton (Relative.Homology ℤ (sublevelPair p (f ⁻¹' Iic 0) (f ⁻¹' Iic ε)) n) := by
  have hη : 1 - ε ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hε.2], by linarith [hε.1]⟩
  obtain ⟨Ψ, hinj, hrange, h1, h0⟩ := S.reverse.exists_collar hη fun q hq => by
    rw [criticalPoints_reverse] at hq
    change 1 - f q < 1 - ε
    linarith [hcrit q hq]
  set N := {y : c.total // f.reverse y = 1 - ε} with hN
  have : CompactSpace N := isCompact_iff_compactSpace.1
    (isClosed_eq f.reverse.contMDiff.continuous continuous_const).isCompact
  have hmem (z : N × unitInterval) : Ψ z ∈ f ⁻¹' Iic ε := by
    have h : Ψ z ∈ f.reverse ⁻¹' Ici (1 - ε) := hrange ▸ mem_range_self z
    change 1 - ε ≤ 1 - f (Ψ z) at h
    change f (Ψ z) ≤ ε
    linarith
  let Ψ' : N × unitInterval → f ⁻¹' Iic ε := fun z => ⟨Ψ z, hmem z⟩
  have hbij : Bijective Ψ' := by
    refine ⟨fun a b h => hinj (congrArg Subtype.val h), fun x => ?_⟩
    have hx : x.1 ∈ range Ψ := by
      rw [hrange]
      have := x.2
      change f x.1 ≤ ε at this
      change 1 - ε ≤ 1 - f x.1
      linarith
    obtain ⟨z, hz⟩ := hx
    exact ⟨z, Subtype.ext hz⟩
  let h : N × unitInterval ≃ₜ f ⁻¹' Iic ε :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective Ψ' hbij)
      (Ψ.continuous.subtype_mk _)
  have hh (z) : (h z).1 = Ψ z := rfl
  let slide : unitInterval × (N × unitInterval) → N × unitInterval := fun z =>
    (z.2.1, unitInterval.symm (unitInterval.symm z.1 * unitInterval.symm z.2.2))
  have hslide : Continuous slide :=
    (continuous_fst.comp continuous_snd).prodMk
      (unitInterval.continuous_symm.comp
        ((unitInterval.continuous_symm.comp continuous_fst).mul
          (unitInterval.continuous_symm.comp (continuous_snd.comp continuous_snd))))
  let H : C(unitInterval × (f ⁻¹' Iic ε), c.total) :=
    ⟨fun z => Ψ (slide (z.1, h.symm z.2)),
      Ψ.continuous.comp (hslide.comp (continuous_fst.prodMk
        (h.symm.continuous.comp continuous_snd)))⟩
  have hback (y : f ⁻¹' Iic ε) : Ψ (h.symm y) = y.1 := by
    rw [← hh, h.apply_symm_apply]
  have hzero (z : N × unitInterval) : f (Ψ z) ≤ 0 ↔ z.2 = 1 := by
    rw [← h1 z.1 z.2]
    change f (Ψ z) ≤ 0 ↔ 1 - f (Ψ z) = 1
    constructor
    · intro h
      linarith [(f.mem_Icc (Ψ z)).1]
    · intro h
      linarith
  refine subsingleton_relative_of_deformation p hcov H (fun y => ?_) (fun z => hmem _)
    (fun s y hy => ?_) (fun y => ?_) n
  · have : slide (0, h.symm y) = h.symm y := by
      refine Prod.ext rfl ?_
      change unitInterval.symm (unitInterval.symm 0 * unitInterval.symm (h.symm y).2) = _
      rw [unitInterval.symm_zero, one_mul, unitInterval.symm_symm]
    change Ψ (slide (0, h.symm y)) = y.1
    rw [this, hback]
  · have h₂ : (h.symm y).2 = 1 := (hzero _).1 (by rw [hback]; exact hy)
    refine (hzero _).2 ?_
    change unitInterval.symm (unitInterval.symm s * unitInterval.symm (h.symm y).2) = 1
    rw [h₂, unitInterval.symm_one, mul_zero, unitInterval.symm_zero]
  · refine (hzero _).2 ?_
    change unitInterval.symm (unitInterval.symm 1 * unitInterval.symm (h.symm y).2) = 1
    rw [unitInterval.symm_one, zero_mul, unitInterval.symm_zero]

include S hcov in
theorem vanishing_upper {η : ℝ} (hη : η ∈ Ioo (0 : ℝ) 1)
    (hcrit : ∀ q ∈ f.criticalPoints, f q < η) (n : ℕ) :
    Subsingleton (Relative.Homology ℤ (sublevelPair p (f ⁻¹' Iic η) (f ⁻¹' Iic 1)) n) := by
  obtain ⟨Ψ, hinj, hrange, h1, h0⟩ := S.exists_collar hη hcrit
  set N := {y : c.total // f y = η} with hN
  have : CompactSpace N := isCompact_iff_compactSpace.1
    (isClosed_eq f.contMDiff.continuous continuous_const).isCompact
  have hmem (z : N × unitInterval) : Ψ z ∈ f ⁻¹' Ici η := hrange ▸ mem_range_self z
  let Ψ' : N × unitInterval → f ⁻¹' Ici η := fun z => ⟨Ψ z, hmem z⟩
  have hbij : Bijective Ψ' := by
    refine ⟨fun a b h => hinj (congrArg Subtype.val h), fun x => ?_⟩
    have hx : x.1 ∈ range Ψ := by
      rw [hrange]
      exact x.2
    obtain ⟨z, hz⟩ := hx
    exact ⟨z, Subtype.ext hz⟩
  let h : N × unitInterval ≃ₜ f ⁻¹' Ici η :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective Ψ' hbij)
      (Ψ.continuous.subtype_mk _)
  have hh (z) : (h z).1 = Ψ z := rfl
  have hback (y : f ⁻¹' Ici η) : Ψ (h.symm y) = y.1 := by
    rw [← hh, h.apply_symm_apply]
  have hlevel (y : f ⁻¹' Ici η) (hy : f y.1 ≤ η) : (h.symm y).2 = 0 := by
    have hyN : f y.1 = η := le_antisymm hy y.2
    have : h.symm y = (⟨y.1, hyN⟩, 0) := by
      refine h.symm_apply_eq.2 (Subtype.ext ?_)
      rw [hh, h0]
    rw [this]
  let shrink : unitInterval × (N × unitInterval) → N × unitInterval := fun z =>
    (z.2.1, unitInterval.symm z.1 * z.2.2)
  have hshrink : Continuous shrink :=
    (continuous_fst.comp continuous_snd).prodMk
      ((unitInterval.continuous_symm.comp continuous_fst).mul
        (continuous_snd.comp continuous_snd))
  let Y : Set c.total := f ⁻¹' Iic 1
  let G : unitInterval × Y → c.total := fun z =>
    if hz : η ≤ f z.2.1 then Ψ (shrink (z.1, h.symm ⟨z.2.1, hz⟩)) else z.2.1
  have hGhigh (z : unitInterval × Y) (hz : η ≤ f z.2.1) :
      G z = Ψ (shrink (z.1, h.symm ⟨z.2.1, hz⟩)) := dite_eq_left hz
  have hGlow (z : unitInterval × Y) (hz : f z.2.1 ≤ η) : G z = z.2.1 := by
    by_cases hz' : η ≤ f z.2.1
    · rw [hGhigh z hz']
      have h₂ := hlevel ⟨z.2.1, hz'⟩ hz
      have : shrink (z.1, h.symm ⟨z.2.1, hz'⟩) = h.symm ⟨z.2.1, hz'⟩ := by
        refine Prod.ext rfl ?_
        change unitInterval.symm z.1 * (h.symm ⟨z.2.1, hz'⟩).2 = (h.symm ⟨z.2.1, hz'⟩).2
        rw [h₂, mul_zero]
      rw [this, hback]
    · exact dite_eq_right hz'
  have hfz : Continuous fun z : unitInterval × Y => f z.2.1 :=
    f.contMDiff.continuous.comp (continuous_subtype_val.comp continuous_snd)
  have hGc : Continuous G := by
    have h₁ : ContinuousOn G {z | f z.2.1 ≤ η} :=
      (continuous_subtype_val.comp continuous_snd).continuousOn.congr fun z hz => hGlow z hz
    have h₂ : ContinuousOn G {z | η ≤ f z.2.1} := by
      rw [continuousOn_iff_continuous_domRestrict]
      have : Set.domRestrict {z : unitInterval × Y | η ≤ f z.2.1} G =
          fun z => Ψ (shrink (z.1.1, h.symm ⟨z.1.2.1, z.2⟩)) :=
        funext fun z => hGhigh z.1 z.2
      rw [this]
      exact Ψ.continuous.comp (hshrink.comp ((continuous_fst.comp continuous_subtype_val).prodMk
        (h.symm.continuous.comp ((continuous_subtype_val.comp (continuous_snd.comp
          continuous_subtype_val)).subtype_mk _))))
    rw [← continuousOn_univ]
    have hu : (univ : Set (unitInterval × Y)) = {z | f z.2.1 ≤ η} ∪ {z | η ≤ f z.2.1} :=
      (eq_univ_of_forall fun (z : unitInterval × Y) =>
        show f z.2.1 ≤ η ∨ η ≤ f z.2.1 from le_total _ _).symm
    rw [hu]
    exact h₁.union_of_isClosed h₂ (isClosed_le hfz continuous_const)
      (isClosed_le continuous_const hfz)
  have hY (x : c.total) : x ∈ Y := (f.mem_Icc x).2
  refine subsingleton_relative_of_deformation p hcov ⟨G, hGc⟩ (fun y => ?_) (fun z => hY _)
    (fun s y hy => ?_) (fun y => ?_) n
  · change G (0, y) = y.1
    by_cases hz : η ≤ f y.1
    · rw [hGhigh (0, y) hz]
      have : shrink (0, h.symm ⟨y.1, hz⟩) = h.symm ⟨y.1, hz⟩ := by
        refine Prod.ext rfl ?_
        change unitInterval.symm 0 * (h.symm ⟨y.1, hz⟩).2 = (h.symm ⟨y.1, hz⟩).2
        rw [unitInterval.symm_zero, one_mul]
      rw [this, hback]
    · exact hGlow _ (le_of_not_ge hz)
  · change G (s, y) ∈ f ⁻¹' Iic η
    rw [hGlow (s, y) hy]
    exact hy
  · change G (1, y) ∈ f ⁻¹' Iic η
    by_cases hz : η ≤ f y.1
    · rw [hGhigh (1, y) hz]
      have : shrink (1, h.symm ⟨y.1, hz⟩) = ((h.symm ⟨y.1, hz⟩).1, 0) := by
        refine Prod.ext rfl ?_
        change unitInterval.symm 1 * (h.symm ⟨y.1, hz⟩).2 = 0
        rw [unitInterval.symm_one, zero_mul]
      rw [this, h0]
      exact (h.symm ⟨y.1, hz⟩).1.2.le
    · rw [hGlow _ (le_of_not_ge hz)]
      exact le_of_not_ge hz

include S hcov in
theorem vanishing_sublevel {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    (hcrit : ∀ q ∈ f.criticalPoints, f q ∉ Icc a b) {π : Type u} [Group π] [MulAction π E]
    [ContinuousConstSMul π E] (hπ : ∀ (g : π) x, p (g • x) = p x) {l : ℕ} {I : Type u}
    [IsEmpty I] : HandleBasis p hπ (f ⁻¹' Iic a) (f ⁻¹' Iic b) l I := by
  have hint : ∀ q ∈ f.criticalPoints, f q ∈ Ioo (0 : ℝ) 1 := fun q hq => by
    have hi : (cobordismModel (k + 1)).IsInteriorPoint q := f.isInteriorPoint_of_isCriticalPoint q hq
    have hm := f.mem_Icc q
    have hb : q ∉ (cobordismModel (k + 1)).boundary c.total := fun h =>
      (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).mp hi h
    rw [c.boundary_total] at hb
    refine ⟨hm.1.lt_of_ne fun h => ?_, hm.2.lt_of_ne fun h => ?_⟩
    · exact hb (Or.inl (Or.inl ((f.eq_zero_iff q).mp h.symm)))
    · exact hb (Or.inr ((f.eq_one_iff q).mp h))
  have key : ∀ a' b' : ℝ, 0 < a' → a' ≤ b' → b' < 1 →
      (∀ q ∈ f.criticalPoints, f q ∉ Icc a' b') →
      HandleBasis p hπ (f ⁻¹' Iic a') (f ⁻¹' Iic b') l I := fun a' b' h0 h h1 hc =>
    handleBasis_of_subsingleton p hπ fun n =>
      vanishing_interior S p hcov h0 h h1 hc (fun x hx t ht => flow_mem_sublevel S x hx t ht)
        (fun x hx t ht => flow_mem_sublevel S x hx t ht) (fun _ _ h => h) (fun _ h => h) n
  obtain ⟨ε, hε0, hε1, hεab, hεc⟩ : ∃ ε > (0 : ℝ), ε < 1 / 2 ∧ ε < (b - a) / 3 ∧
      ∀ q ∈ f.criticalPoints, ε < f q ∧ f q < 1 - ε := by
    have h : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < 1 / 2 ∧ ε < (b - a) / 3 ∧
        ∀ q ∈ f.criticalPoints, ε < f q ∧ f q < 1 - ε := by
      refine nhdsWithin_le_nhds ((eventually_lt_nhds (by norm_num)).and
        ((eventually_lt_nhds (by linarith)).and
          (ξ.finite_criticalPoints.eventually_all.2 fun q hq => ?_)))
      refine (eventually_lt_nhds (hint q hq).1).and ?_
      exact (eventually_lt_nhds (show (0 : ℝ) < 1 - f q by linarith [(hint q hq).2])).mono
        fun ε h => by linarith
    obtain ⟨ε, h, h0⟩ := (h.and self_mem_nhdsWithin).exists
    exact ⟨ε, h0, h⟩
  have hsum : ∀ {A M Y : Set c.total}, A ⊆ M → M ⊆ Y → HandleBasis p hπ A M l I →
      HandleBasis p hπ M Y l I → HandleBasis p hπ A Y l I := fun h₁ h₂ x y =>
    (HandleBasis.trans p hπ h₁ h₂ x y).congr p hπ (Equiv.equivOfIsEmpty _ _)
  have hmono : ∀ {s t : ℝ}, s ≤ t → f ⁻¹' Iic s ⊆ f ⁻¹' Iic t := fun h =>
    preimage_mono (Iic_subset_Iic.2 h)
  have hlow : ∀ b' : ℝ, ε ≤ b' → b' < 1 → (∀ q ∈ f.criticalPoints, f q ∉ Icc a b') → a = 0 →
      HandleBasis p hπ (f ⁻¹' Iic a) (f ⁻¹' Iic b') l I := by
    intro b' h h1 hc ha0
    subst ha0
    refine hsum (hmono hε0.le) (hmono h) (handleBasis_of_subsingleton p hπ fun n =>
      vanishing_lower S p hcov ⟨hε0, by linarith⟩ (fun q hq => (hεc q hq).1) n)
      (key ε b' hε0 h h1 fun q hq hm => hc q hq ⟨hε0.le.trans hm.1, hm.2⟩)
  have hbelow : ∀ b' : ℝ, a + (b - a) / 3 ≤ b' → b' < 1 → b' ≤ b →
      HandleBasis p hπ (f ⁻¹' Iic a) (f ⁻¹' Iic b') l I := by
    intro b' h h1 h2
    have hc : ∀ q ∈ f.criticalPoints, f q ∉ Icc a b' := fun q hq hm =>
      hcrit q hq ⟨hm.1, hm.2.trans h2⟩
    rcases ha.eq_or_lt with ha0 | ha0
    · exact hlow b' (by linarith) h1 hc ha0.symm
    · exact key a b' ha0 (by linarith) h1 hc
  rcases hb.lt_or_eq with hb1 | hb1
  · exact hbelow b (by linarith) hb1 le_rfl
  have hup : HandleBasis p hπ (f ⁻¹' Iic (1 - ε)) (f ⁻¹' Iic b) l I := by
    rw [hb1]
    exact handleBasis_of_subsingleton p hπ fun n =>
      vanishing_upper S p hcov ⟨by linarith, by linarith⟩ (fun q hq => (hεc q hq).2) n
  have h1ε : a + (b - a) / 3 ≤ 1 - ε := by linarith
  exact hsum (hmono (by linarith)) (hmono (by linarith))
    (hbelow (1 - ε) h1ε (by linarith) (by linarith)) hup

theorem descending_lowered {level α β : ℝ} {ι : Type u} [Fintype ι]
    (L : LevelCharts ξ level ι)
    (hend : ∀ x : c.total, f x = 0 ∨ f x = 1 → L.lowered x ∉ Icc α β)
    (hcrit : ∀ q ∈ f.criticalPoints, L.lowered q ∉ Icc α β) :
    DescendingFlow (fun t x => S.Φ (-t) x) L.lowered α β := by
  have hd (x : c.total) (t : ℝ) := S.hasDerivAt_comp (G := L.lowered) (x := x) (t := t)
    ((L.contMDiff_lowered _).mdifferentiableAt (by simp))
  have hmono (x : c.total) : Monotone fun t => L.lowered (S.Φ t x) := by
    by_cases hx : x ∈ f.criticalPoints
    · intro a b _
      simp only [S.apply_critical hx, le_refl]
    exact monotone_of_hasDerivAt_nonneg (hd x) fun t => mul_nonneg (SpeedFlow.speed_nonneg _)
      (L.mfderiv_lowered_pos (S.notMem_criticalPoints hx t)).le
  refine ⟨S.reverse.continuous, S.reverse.zero, S.reverse.add, L.contMDiff_lowered.continuous,
    fun x _ _ h => hmono x (neg_le_neg h), fun x hx t ht => ?_⟩
  have hxc : x ∉ f.criticalPoints := fun h => hcrit x h hx
  have hxI : f x ∈ Ioo (0 : ℝ) 1 := by
    have hm := f.mem_Icc x
    exact ⟨hm.1.lt_of_ne fun h => hend x (Or.inl h.symm) hx,
      hm.2.lt_of_ne fun h => hend x (Or.inr h) hx⟩
  have h : StrictMono fun t => L.lowered (S.Φ t x) :=
    strictMono_of_hasDerivAt_pos (hd x) fun t =>
      mul_pos (mul_pos (S.value_mem_Ioo hxI t).1 (sub_pos.2 (S.value_mem_Ioo hxI t).2))
        (L.mfderiv_lowered_pos (S.notMem_criticalPoints hxc t))
  simpa only [S.zero] using h (neg_lt_zero.2 ht)

include hcov S in
theorem level_vanishing {level a b : ℝ} {ι : Type u} [Fintype ι] (L : LevelCharts ξ level ι)
    (ha : 0 < a) (hb : b < 1) (hεa : 2 * L.ε < level - a)
    (hεb : 2 * L.ε < b - level) (hcrit : ∀ q ∈ f.criticalPoints, f q ∈ Icc a b → f q = level)
    (hpts : ∀ q ∈ f.criticalPoints, f q = level → ∃ i, L.point i = q) :
    (∀ n, Subsingleton (Relative.Homology ℤ
      (sublevelPair p (f ⁻¹' Iic a) {x | f x < level - L.ε}) n)) ∧
    (∀ n, Subsingleton (Relative.Homology ℤ
      (sublevelPair p {x | L.lowered x < level - L.ε} {x | f x < level + L.ε}) n)) ∧
    ∀ n, Subsingleton (Relative.Homology ℤ
      (sublevelPair p {x | f x < level + L.ε} (f ⁻¹' Iic b)) n) := by
  have hε := L.pos
  have hout : ∀ x : c.total, f x < level - 2 * L.ε ∨ level + L.ε < f x → L.lowered x = f x :=
    fun x h => L.lowered_eq_of_value fun hm => by
      rcases h with h | h
      · exact hm.1.not_gt h
      · exact hm.2.not_gt h
  refine ⟨fun n => ?_, fun n => ?_, fun n => ?_⟩
  · refine vanishing_interior S p hcov ha (b := level - L.ε) (by linarith) (by linarith)
      (fun q hq hm => ?_) (fun x hx t ht => flow_mem_sublevel S x hx t ht)
      (fun x hx t ht => flow_mem_strict S x hx t ht) (fun _ _ h => h)
      (fun x (hx : f x < level - L.ε) => hx.le) n
    have := hcrit q hq ⟨hm.1, by linarith [hm.2]⟩
    linarith [hm.2]
  swap
  · refine vanishing_interior S p hcov (a := level + L.ε / 2) (by linarith) (by linarith) hb
      (fun q hq hm => ?_) (fun x hx t ht => flow_mem_strict S x hx t ht)
      (fun x hx t ht => flow_mem_sublevel S x hx t ht)
      (fun x _ (hx : f x ≤ level + L.ε / 2) => show f x < level + L.ε by linarith)
      (fun _ h => h) n
    have := hcrit q hq ⟨by linarith [hm.1], hm.2⟩
    linarith [hm.1]
  obtain ⟨α, ⟨hαp, hα2⟩, hα1⟩ : ∃ α, ((∀ i, L.lowered (L.point i) < α) ∧
      level - 2 * L.ε < α) ∧ α < level - L.ε := by
    have h : ∀ᶠ α in 𝓝[<] (level - L.ε), (∀ i, L.lowered (L.point i) < α) ∧
        level - 2 * L.ε < α :=
      nhdsWithin_le_nhds ((eventually_all.2 fun i =>
        eventually_gt_nhds (L.lowered_point i)).and (eventually_gt_nhds (by linarith)))
    obtain ⟨α, h, h'⟩ := (h.and self_mem_nhdsWithin).exists
    exact ⟨α, h, h'⟩
  have hD : DescendingFlow (fun t x => S.Φ (-t) x) L.lowered α (level + L.ε) := by
    refine descending_lowered S L (α := α) (β := level + L.ε) (fun x hx hm => ?_)
      fun q hq hm => ?_
    · have h := hout x (by
        rcases hx with h | h
        · exact Or.inl (by linarith)
        · exact Or.inr (by linarith))
      rw [h] at hm
      rcases hx with h | h
      · linarith [hm.1]
      · linarith [hm.2]
    by_cases hv : f q ∈ Icc a b
    · obtain ⟨i, rfl⟩ := hpts q hq (hcrit q hq hv)
      exact hm.1.not_gt (hαp i)
    have h := hout q (by
      rcases not_and_or.1 hv with h | h
      · exact Or.inl (by linarith [not_le.1 h])
      · exact Or.inr (by linarith [not_le.1 h]))
    rw [h] at hm
    exact hv ⟨by linarith [hm.1], by linarith [hm.2]⟩
  obtain ⟨ℓ, hℓ, hℓ'⟩ := exists_between hα1
  refine hD.subsingleton_relative p hcov hℓ (by linarith)
    (A := {x | L.lowered x < level - L.ε}) (Y := {x | f x < level + L.ε})
    (fun x hx t ht => (hD.value_le x ht).trans_lt hx) (fun x hx t ht => ?_)
    (fun x _ hx => show L.lowered x < level - L.ε by linarith)
    (fun x hx => ((L.lowered_lt_iff x).2 hx).le) n
  exact (L.lowered_lt_iff _).1 ((hD.value_le x ht).trans_lt ((L.lowered_lt_iff x).2 hx))

end Flow

section Basis

variable (S : SpeedFlow ξ) {E : Type u} [TopologicalSpace E] {π : Type u} [Group π]
  [MulAction π E] [ContinuousConstSMul π E] (p : C(E, c.total)) (hp : IsQuotientCoveringMap p π)
  (hπ : ∀ (g : π) x, p (g • x) = p x)

include S hp in
theorem handleBasis_level {level a b : ℝ} (ha : 0 < a) (hal : a < level) (hlb : level < b)
    (hb : b < 1) (hcrit : ∀ q ∈ f.criticalPoints, f q ∈ Icc a b → f q = level) {l : ℕ}
    (hl : ∀ q ∈ f.criticalPoints, f q = level → q ∈ ξ.criticalOfIndex l) (hl2 : 2 ≤ l) :
    HandleBasis p hπ (f ⁻¹' Iic a) (f ⁻¹' Iic b) l
      {q // q ∈ f.criticalPoints ∧ f q = level} := by
  set ι := {q // q ∈ f.criticalPoints ∧ f q = level} with hι
  have : Finite ι := (ξ.finite_criticalPoints.subset fun _ h => h.1).to_subtype
  have := Fintype.ofFinite ι
  obtain ⟨L, hL, hLε⟩ := nonempty_levelCharts ξ level (ι := ι) (fun i => i.1)
    Subtype.val_injective (fun i => i.2.1) (fun i => i.2.2)
    (lt_min (half_pos (sub_pos.2 hal)) (half_pos (sub_pos.2 hlb)))
  have hε := L.pos
  have hεa : 2 * L.ε < level - a := by
    have := hLε.trans_le (min_le_left _ _)
    linarith
  have hεb : 2 * L.ε < b - level := by
    have := hLε.trans_le (min_le_right _ _)
    linarith
  set S₂ : Set c.total := {x | f x < level - L.ε} with hS₂
  set S₃ : Set c.total := {x | L.lowered x < level - L.ε} with hS₃
  set S₄ : Set c.total := {x | f x < level + L.ε} with hS₄
  have h₁₂ : f ⁻¹' Iic a ⊆ S₂ := fun x (hx : f x ≤ a) => show f x < level - L.ε by linarith
  have h₂₃ : S₂ ⊆ S₃ := fun x hx => (L.lowered_le x).trans_lt hx
  have h₃₄ : S₃ ⊆ S₄ := fun x (hx : L.lowered x < level - L.ε) =>
    (L.lowered_lt_iff x).1 (by linarith)
  have h₄₅ : S₄ ⊆ f ⁻¹' Iic b := fun x (hx : f x < level + L.ε) => show f x ≤ b by linarith
  obtain ⟨V₁, V₃, V₄⟩ := level_vanishing S p hp.isCoveringMap L ha hb hεa hεb hcrit
    fun q hq hv => ⟨⟨q, hq, hv⟩, by rw [hL]⟩
  have P₁ : HandleBasis p hπ (f ⁻¹' Iic a) S₂ l PEmpty.{u + 1} :=
    handleBasis_of_subsingleton p hπ V₁
  have P₃ : HandleBasis p hπ S₃ S₄ l PEmpty.{u + 1} := handleBasis_of_subsingleton p hπ V₃
  have P₄ : HandleBasis p hπ S₄ (f ⁻¹' Iic b) l PEmpty.{u + 1} :=
    handleBasis_of_subsingleton p hπ V₄
  have P₂ : HandleBasis p hπ S₂ S₃ l ι := by
    have hind (i : ι) : (L.chart i).index = l := by
      have hi : L.point i ∈ ξ.criticalOfIndex l := by
        rw [hL]
        exact hl i.1 i.2.1 i.2.2
      obtain ⟨_, h⟩ := hi
      exact (L.index_chart i).trans h
    obtain ⟨e', t, j, hj, -, -, -, -, -, htr, hbij⟩ := exists_level_sheets L hind p hp
    refine ⟨fun n hn => ?_, ?_⟩
    · have := subsingleton_model k l hε hn
      exact (hbij n).surjective.subsingleton
    obtain ⟨e⟩ := nonempty_modelHomologyEquiv k l hε hl2
    refine ⟨fun i => (Relative.inducedMap ℤ (modelSub k l L.ε) (sublevelPair p S₂ S₃)
      (j (1, i)) (hj (1, i))).homologyMap l (e.symm 1), ?_⟩
    exact bijective_orbitSum_sheets p hπ (A := S₂) (Y := S₃) j hj
      (fun g i z => by rw [htr, htr, one_smul]) (hbij l) e
  have h := HandleBasis.trans p hπ h₁₂ (h₂₃.trans (h₃₄.trans h₄₅)) P₁
    (HandleBasis.trans p hπ h₂₃ (h₃₄.trans h₄₅) P₂ (HandleBasis.trans p hπ h₃₄ h₄₅ P₃ P₄))
  exact h.congr p hπ ((Equiv.emptySum _ _).trans
    ((Equiv.sumCongr (Equiv.refl _) (Equiv.equivOfIsEmpty _ PEmpty.{u + 1})).trans
      (Equiv.sumEmpty _ _)))

include S hp in
theorem handleBasis_sublevel {l : ℕ} (hl2 : 2 ≤ l) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hb : b ≤ 1) (hreg : ∀ q ∈ f.criticalPoints, f q ≠ a ∧ f q ≠ b)
    (hl : ∀ q ∈ f.criticalPoints, f q ∈ Ioo a b → q ∈ ξ.criticalOfIndex l) :
    HandleBasis p hπ (f ⁻¹' Iic a) (f ⁻¹' Iic b) l
      {q // q ∈ f.criticalPoints ∧ f q ∈ Ioo a b} := by
  have hfin : (f '' f.criticalPoints).Finite := ξ.finite_criticalPoints.image f
  induction h : (f '' f.criticalPoints ∩ Ioo a b).ncard using Nat.strong_induction_on
    generalizing a with
  | h n ih =>
    have hIcc : ∀ q ∈ f.criticalPoints, f q ∈ Icc a b → f q ∈ Ioo a b := fun q hq hm =>
      ⟨hm.1.lt_of_ne (hreg q hq).1.symm, hm.2.lt_of_ne (hreg q hq).2⟩
    rcases (f '' f.criticalPoints ∩ Ioo a b).eq_empty_or_nonempty with he | hne
    · have hno : ∀ q ∈ f.criticalPoints, f q ∉ Icc a b := fun q hq hm =>
        (he.subset ⟨mem_image_of_mem f hq, hIcc q hq hm⟩ : f q ∈ (∅ : Set ℝ))
      have : IsEmpty {q // q ∈ f.criticalPoints ∧ f q ∈ Ioo a b} :=
        ⟨fun q => hno q.1 q.2.1 (Ioo_subset_Icc_self q.2.2)⟩
      exact vanishing_sublevel S p hp.isCoveringMap ha hab hb hno hπ
    obtain ⟨level, ⟨hlv, hlm⟩, hle⟩ :=
      Set.exists_min_image _ id (hfin.inter_of_left _) hne
    obtain ⟨a', ha', haa⟩ : ∃ a', a' < level ∧ a < a' :=
      (exists_between hlm.1).imp fun _ h => ⟨h.2, h.1⟩
    obtain ⟨b', hlb', hb'b, hb'v⟩ : ∃ b', level < b' ∧ b' < b ∧
        ∀ v ∈ f '' f.criticalPoints, level < v → b' < v := by
      have h₁ : ∀ᶠ w in 𝓝[>] level, ∀ v ∈ f '' f.criticalPoints, level < v → w < v := by
        refine hfin.eventually_all.2 fun v _ => ?_
        by_cases hv : level < v
        · exact nhdsWithin_le_nhds ((eventually_lt_nhds hv).mono fun _ h _ => h)
        · exact Eventually.of_forall fun _ h => (hv h).elim
      obtain ⟨w, ⟨h₂, h₃⟩, h₄⟩ :=
        ((h₁.and (nhdsWithin_le_nhds (eventually_lt_nhds hlm.2))).and self_mem_nhdsWithin).exists
      exact ⟨w, h₄, h₃, h₂⟩
    have hvals : ∀ q ∈ f.criticalPoints, f q ∈ Icc a b' → f q = level := by
      intro q hq hm
      have hq' : f q ∈ Ioo a b := hIcc q hq ⟨hm.1, hm.2.trans hb'b.le⟩
      refine le_antisymm (not_lt.1 fun h => ?_) (hle _ ⟨mem_image_of_mem f hq, hq'⟩)
      exact (hb'v _ (mem_image_of_mem f hq) h).not_ge hm.2
    have P₁ : HandleBasis p hπ (f ⁻¹' Iic a) (f ⁻¹' Iic a') l PEmpty.{u + 1} := by
      refine vanishing_sublevel S p hp.isCoveringMap ha haa
        (ha'.le.trans (hlm.2.le.trans hb)) (fun q hq hm => ?_) hπ
      have := hvals q hq ⟨hm.1, hm.2.trans (ha'.le.trans hlb'.le)⟩
      exact ha'.not_ge (this ▸ hm.2)
    have P₂ := handleBasis_level S p hp hπ (a := a') (b := b') (ha.trans_lt haa) ha' hlb'
      (hb'b.trans_le hb) (fun q hq hm => hvals q hq ⟨haa.le.trans hm.1, hm.2⟩) (l := l)
      (fun q hq hv => hl q hq (hv ▸ hlm)) hl2
    have hreg' : ∀ q ∈ f.criticalPoints, f q ≠ b' ∧ f q ≠ b := fun q hq =>
      ⟨fun h => by
        have := hvals q hq ⟨h ▸ (haa.trans (ha'.trans hlb')).le, h.le⟩
        exact hlb'.ne (this.symm.trans h), (hreg q hq).2⟩
    have hsub : f '' f.criticalPoints ∩ Ioo b' b ⊂ f '' f.criticalPoints ∩ Ioo a b := by
      refine ⟨inter_subset_inter_right _ (Ioo_subset_Ioo_left
        (haa.trans (ha'.trans hlb')).le), fun h => ?_⟩
      exact (h ⟨hlv, hlm⟩).2.1.not_gt hlb'
    have P₃ := ih _ (h ▸ ncard_lt_ncard hsub (hfin.inter_of_left _)) (a := b')
      (ha.trans (haa.trans (ha'.trans hlb')).le) hb'b hreg'
      (fun q hq hm => hl q hq ⟨(haa.trans (ha'.trans hlb')).trans hm.1, hm.2⟩) rfl
    have hm₁ : f ⁻¹' Iic a ⊆ f ⁻¹' Iic a' := preimage_mono (Iic_subset_Iic.2 haa.le)
    have hm₂ : f ⁻¹' Iic a' ⊆ f ⁻¹' Iic b' :=
      preimage_mono (Iic_subset_Iic.2 (ha'.trans hlb').le)
    have hm₃ : f ⁻¹' Iic b' ⊆ f ⁻¹' Iic b := preimage_mono (Iic_subset_Iic.2 hb'b.le)
    have T := HandleBasis.trans p hπ hm₁ (hm₂.trans hm₃) P₁
      (HandleBasis.trans p hπ hm₂ hm₃ P₂ P₃)
    refine T.congr p hπ ((Equiv.emptySum _ _).trans (Equiv.ofBijective
      (Sum.elim
        (fun q => ⟨q.1, q.2.1, q.2.2.symm ▸ hlm⟩)
        (fun q => ⟨q.1, q.2.1, (haa.trans (ha'.trans hlb')).trans q.2.2.1, q.2.2.2⟩))
      ⟨?_, ?_⟩))
    · rintro (⟨q, hq, hv⟩ | ⟨q, hq, hv⟩) (⟨q', hq', hv'⟩ | ⟨q', hq', hv'⟩) he
      · obtain rfl : q = q' := congrArg Subtype.val he
        rfl
      · obtain rfl : q = q' := congrArg Subtype.val he
        exact absurd (hv ▸ hv'.1) hlb'.not_gt
      · obtain rfl : q = q' := congrArg Subtype.val he
        exact absurd (hv' ▸ hv.1) hlb'.not_gt
      · obtain rfl : q = q' := congrArg Subtype.val he
        rfl
    · rintro ⟨q, hq, hv⟩
      by_cases hql : f q = level
      · exact ⟨Sum.inl ⟨q, hq, hql⟩, rfl⟩
      have hlt : level < f q := lt_of_le_of_ne (hle _ ⟨mem_image_of_mem f hq, hv⟩) (Ne.symm hql)
      exact ⟨Sum.inr ⟨q, hq, hb'v _ (mem_image_of_mem f hq) hlt, hv.2⟩, rfl⟩

end Basis

end Novikov.SmoothCobordism.HandleHomology
