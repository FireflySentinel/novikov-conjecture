module

public import Mathlib.GroupTheory.PushoutI
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import OAI.Topology.VanKampen.Descent

@[expose] public section

noncomputable section

open Set Function Topology
open OAI.Topology.VanKampen
open MulOpposite (op)
open scoped unitInterval

namespace Novikov.EndCollar

universe u

section Group

variable {G A B : Type u} [Group G] [Group A] [Group B] (f : G →* A) (g : G →* B)

inductive KillList : List G → Prop
  | nil : KillList []
  | concat {l : List G} {r : G} : KillList l →
      f r ∈ Subgroup.normalClosure (f '' {x | x ∈ l}) ∨
        g r ∈ Subgroup.normalClosure (g '' {x | x ∈ l}) → KillList (l ++ [r])

theorem KillList.append {f : G →* A} {g : G →* B} {l₁ l₂ : List G} (h₁ : KillList f g l₁)
    (h₂ : KillList f g l₂) : KillList f g (l₁ ++ l₂) := by
  induction h₂ with
  | nil => rwa [List.append_nil]
  | @concat l r _ hr ih =>
    rw [← List.append_assoc]
    have hsub : {x | x ∈ l} ⊆ {x | x ∈ l₁ ++ l} := fun x hx => List.mem_append_right l₁ hx
    exact ih.concat (hr.imp (fun h => Subgroup.normalClosure_mono (image_mono hsub) h)
      fun h => Subgroup.normalClosure_mono (image_mono hsub) h)

def killed : Subgroup G where
  carrier := {x | ∃ l, KillList f g l ∧ x ∈ Subgroup.normalClosure {y | y ∈ l}}
  one_mem' := ⟨[], .nil, one_mem _⟩
  mul_mem' := by
    rintro x y ⟨l₁, h₁, hx⟩ ⟨l₂, h₂, hy⟩
    exact ⟨l₁ ++ l₂, h₁.append h₂, mul_mem
      (Subgroup.normalClosure_mono (fun z hz => List.mem_append_left l₂ hz) hx)
      (Subgroup.normalClosure_mono (fun z hz => List.mem_append_right l₁ hz) hy)⟩
  inv_mem' := by
    rintro x ⟨l, h, hx⟩
    exact ⟨l, h, inv_mem hx⟩

instance : (killed f g).Normal :=
  ⟨fun _ ⟨l, h, hx⟩ y => ⟨l, h, Subgroup.normalClosure_normal.conj_mem _ hx y⟩⟩

theorem exists_killList_of_mem_normalClosure {C : Type u} [Group C] (φ : G →* C) {y : C}
    (hy : y ∈ Subgroup.normalClosure (φ '' (killed f g : Set G))) :
    ∃ l, KillList f g l ∧ y ∈ Subgroup.normalClosure (φ '' {x | x ∈ l}) := by
  let M : Subgroup C :=
    { carrier := {y | ∃ l, KillList f g l ∧ y ∈ Subgroup.normalClosure (φ '' {x | x ∈ l})}
      one_mem' := ⟨[], .nil, one_mem _⟩
      mul_mem' := by
        rintro x y ⟨l₁, h₁, hx⟩ ⟨l₂, h₂, hy⟩
        exact ⟨l₁ ++ l₂, h₁.append h₂, mul_mem
          (Subgroup.normalClosure_mono
            (image_mono fun z hz => List.mem_append_left l₂ hz) hx)
          (Subgroup.normalClosure_mono
            (image_mono fun z hz => List.mem_append_right l₁ hz) hy)⟩
      inv_mem' := by
        rintro x ⟨l, h, hx⟩
        exact ⟨l, h, inv_mem hx⟩ }
  have : M.Normal :=
    ⟨fun _ ⟨l, h, hx⟩ z => ⟨l, h, Subgroup.normalClosure_normal.conj_mem _ hx z⟩⟩
  refine Subgroup.normalClosure_le_normal (N := M) ?_ hy
  rintro _ ⟨x, ⟨l, hl, hx⟩, rfl⟩
  refine ⟨l, hl, ?_⟩
  have h : Subgroup.normalClosure {y | y ∈ l} ≤
      (Subgroup.normalClosure (φ '' {x | x ∈ l})).comap φ :=
    Subgroup.normalClosure_le_normal fun z hz =>
      Subgroup.subset_normalClosure (mem_image_of_mem φ hz)
  exact h hx

def pairType (A B : Type u) : Bool → Type u
  | true => A
  | false => B

instance pairGroup (A B : Type u) [Group A] [Group B] : (b : Bool) → Group (pairType A B b)
  | true => inferInstanceAs (Group A)
  | false => inferInstanceAs (Group B)

theorem exists_killList [Group.FG G]
    (h : ∀ (H : Type u) [Group H] (α : A →* H) (β : B →* H), α.comp f = β.comp g →
      ∀ x, α (f x) = 1) :
    ∃ l, KillList f g l ∧ Subgroup.normalClosure {x | x ∈ l} = ⊤ := by
  set N := killed f g with hN
  have key {C : Type u} [Group C] (φ : G →* C) (x : G)
      (hx : φ x ∈ Subgroup.normalClosure (φ '' (N : Set G)))
      (hstep : ∀ l : List G, φ x ∈ Subgroup.normalClosure (φ '' {x | x ∈ l}) →
        f x ∈ Subgroup.normalClosure (f '' {x | x ∈ l}) ∨
          g x ∈ Subgroup.normalClosure (g '' {x | x ∈ l})) : x ∈ N := by
    obtain ⟨l, hl, hxl⟩ := exists_killList_of_mem_normalClosure f g φ hx
    exact ⟨l ++ [x], hl.concat (hstep l hxl), Subgroup.subset_normalClosure
      (List.mem_append_right l (List.mem_singleton_self x))⟩
  set NA := Subgroup.normalClosure (f '' (N : Set G)) with hNA
  set NB := Subgroup.normalClosure (g '' (N : Set G)) with hNB
  have : NA.Normal := Subgroup.normalClosure_normal
  have : NB.Normal := Subgroup.normalClosure_normal
  have hA : N ≤ NA.comap f := fun x hx => Subgroup.subset_normalClosure (mem_image_of_mem f hx)
  have hB : N ≤ NB.comap g := fun x hx => Subgroup.subset_normalClosure (mem_image_of_mem g hx)
  let φ : (b : Bool) → G ⧸ N →* pairType (A ⧸ NA) (B ⧸ NB) b
    | true => QuotientGroup.map N NA f hA
    | false => QuotientGroup.map N NB g hB
  have hinj : ∀ b, Injective (φ b) := by
    rintro (_ | _)
    · refine (injective_iff_map_eq_one (φ false)).2 fun x => ?_
      induction x using QuotientGroup.induction_on with
      | H x =>
        intro hx
        have hx' : g x ∈ NB := (QuotientGroup.eq_one_iff (g x)).1 hx
        exact (QuotientGroup.eq_one_iff x).2 (key g x hx' fun _ h => Or.inr h)
    · refine (injective_iff_map_eq_one (φ true)).2 fun x => ?_
      induction x using QuotientGroup.induction_on with
      | H x =>
        intro hx
        have hx' : f x ∈ NA := (QuotientGroup.eq_one_iff (f x)).1 hx
        exact (QuotientGroup.eq_one_iff x).2 (key f x hx' fun _ h => Or.inl h)
  have htop (x : G) : x ∈ N := by
    let α : A →* Monoid.PushoutI φ :=
      (Monoid.PushoutI.of (φ := φ) true).comp (QuotientGroup.mk' NA)
    let β : B →* Monoid.PushoutI φ :=
      (Monoid.PushoutI.of (φ := φ) false).comp (QuotientGroup.mk' NB)
    have hα (y : G) : α (f y) = Monoid.PushoutI.base φ (QuotientGroup.mk y) :=
      Monoid.PushoutI.of_apply_eq_base φ true (QuotientGroup.mk y)
    have hβ (y : G) : β (g y) = Monoid.PushoutI.base φ (QuotientGroup.mk y) :=
      Monoid.PushoutI.of_apply_eq_base φ false (QuotientGroup.mk y)
    have h1 := h (Monoid.PushoutI φ) α β (MonoidHom.ext fun y => (hα y).trans (hβ y).symm) x
    rw [hα] at h1
    exact (QuotientGroup.eq_one_iff x).1
      (Monoid.PushoutI.base_injective hinj (h1.trans (map_one _).symm))
  obtain ⟨S₀, hS, hS₀⟩ := Group.fg_iff.1 ‹Group.FG G›
  obtain ⟨S, rfl⟩ := hS₀.exists_finset_coe
  have hfin (T : Finset G) : ∃ l, KillList f g l ∧
      (T : Set G) ⊆ Subgroup.normalClosure {x | x ∈ l} := by
    classical
    induction T using Finset.induction with
    | empty => exact ⟨[], .nil, by simp⟩
    | insert a T _ ih =>
      obtain ⟨l₁, h₁, hT⟩ := ih
      obtain ⟨l₂, h₂, ha⟩ := htop a
      refine ⟨l₁ ++ l₂, h₁.append h₂, ?_⟩
      rw [Finset.coe_insert]
      exact insert_subset
        (Subgroup.normalClosure_mono (fun z hz => List.mem_append_right l₁ hz) ha)
        (hT.trans (Subgroup.normalClosure_mono fun z hz => List.mem_append_left l₂ hz))
  obtain ⟨l, hl, hsub⟩ := hfin S
  exact ⟨l, hl, top_le_iff.1 (hS ▸ (Subgroup.closure_le _).2 hsub)⟩

end Group

section Glue

variable {X G : Type*} [TopologicalSpace X] [Group G]

open Classical in
def patchTransport {Y : Type*} [TopologicalSpace Y] (x : Y)
    (c : (y : Y) → Joined x y → Arrow x y) (u : Loops Y x →* G) : Transport Y G where
  val {y z} p :=
    if h : Joined x y then u (toLoop (c y h ▷ p ▷ (c z (h.trans ⟨p.out⟩)).symm)) else 1
  val_id y := by
    split_ifs
    · simp
    · rfl
  val_trans {y z w} p q := by
    by_cases h : Joined x y
    · have h' : Joined x z := h.trans ⟨p.out⟩
      rw [dite_eq_left h, dite_eq_left h, dite_eq_left h', ← map_mul, ← toLoop_trans]
      simp
    · have h' : ¬Joined x z := fun hz => h (hz.trans (Joined.symm ⟨p.out⟩))
      rw [dite_eq_right h, dite_eq_right h, dite_eq_right h', one_mul]

theorem patchTransport_path {Y : Type*} [TopologicalSpace Y] (x : Y)
    (c : (y : Y) → Joined x y → Arrow x y) (u : Loops Y x →* G) {y z : Y} (p : Path y z)
    (h : Joined x y) (h' : Joined x z) :
    (patchTransport x c u).path p =
      u (toLoop (c y h ▷ Path.Homotopic.Quotient.mk p ▷ (c z h').symm)) := by
  classical
  exact dite_eq_left h

def pieces (U V : Set X) : Bool → Set X
  | true => U
  | false => V

theorem eq_one_of_cover [SimplyConnectedSpace X] {H : Type*} [Group H] {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (hcov : ∀ y, y ∈ U ∨ y ∈ V) {x : X} (hxU : x ∈ U)
    (hxV : x ∈ V) (hUV : IsPathConnected (U ∩ V))
    (α : FundamentalGroup U ⟨x, hxU⟩ →* H) (β : FundamentalGroup V ⟨x, hxV⟩ →* H)
    (h : ∀ ℓ : Path x x, ∀ h₁ : ∀ t, ℓ t ∈ U, ∀ h₂ : ∀ t, ℓ t ∈ V,
      α (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (restrictPath ℓ U h₁))) =
        β (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (restrictPath ℓ V h₂))))
    (ℓ : Path x x) (h₁ : ∀ t, ℓ t ∈ U) :
    α (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (restrictPath ℓ U h₁))) = 1 := by
  classical
  have hj (y : X) (hy : y ∈ U ∩ V) : JoinedIn (U ∩ V) x y := hUV.joinedIn x ⟨hxU, hxV⟩ y hy
  have hmem (y : X) (hy : y ∈ U ∩ V) (t : I) : (hj y hy).somePath t ∈ U ∩ V :=
    (hj y hy).somePath_mem t
  let cU : (y : U) → Joined (⟨x, hxU⟩ : U) y → Arrow (⟨x, hxU⟩ : U) y := fun y hy =>
    if hv : y.1 ∈ V then
      Path.Homotopic.Quotient.mk (restrictPath (hj y.1 ⟨y.2, hv⟩).somePath U
        fun t => (hmem y.1 ⟨y.2, hv⟩ t).1)
    else Path.Homotopic.Quotient.mk hy.somePath
  let cV : (y : V) → Joined (⟨x, hxV⟩ : V) y → Arrow (⟨x, hxV⟩ : V) y := fun y hy =>
    if hu : y.1 ∈ U then
      Path.Homotopic.Quotient.mk (restrictPath (hj y.1 ⟨hu, y.2⟩).somePath V
        fun t => (hmem y.1 ⟨hu, y.2⟩ t).2)
    else Path.Homotopic.Quotient.mk hy.somePath
  let TU : Transport U Hᵐᵒᵖ := patchTransport ⟨x, hxU⟩ cU (MonoidHom.op α)
  let TV : Transport V Hᵐᵒᵖ := patchTransport ⟨x, hxV⟩ cV (MonoidHom.op β)
  let T : (b : Bool) → Transport (pieces U V b) Hᵐᵒᵖ
    | true => TU
    | false => TV
  have hUj (y : U) (hy : y.1 ∈ V) : Joined (⟨x, hxU⟩ : U) y :=
    ((hj y.1 ⟨y.2, hy⟩).mono inter_subset_left).joined_subtype
  have hVj (y : V) (hy : y.1 ∈ U) : Joined (⟨x, hxV⟩ : V) y :=
    ((hj y.1 ⟨hy, y.2⟩).mono inter_subset_right).joined_subtype
  have hmix : ∀ {a b : U} {c d : V} (p : Path a b) (q : Path c d), (∀ t, (p t).1 = (q t).1) →
      TU.path p = TV.path q := by
    intro a b c d p q hpq
    obtain ⟨a, ha⟩ := a
    obtain ⟨b, hb⟩ := b
    obtain ⟨c, hc⟩ := c
    obtain ⟨d, hd⟩ := d
    obtain rfl : a = c := by simpa using hpq 0
    obtain rfl : b = d := by simpa using hpq 1
    have haU : Joined (⟨x, hxU⟩ : U) ⟨a, ha⟩ := hUj ⟨a, ha⟩ hc
    have hbU : Joined (⟨x, hxU⟩ : U) ⟨b, hb⟩ := hUj ⟨b, hb⟩ hd
    have haV : Joined (⟨x, hxV⟩ : V) ⟨a, hc⟩ := hVj ⟨a, hc⟩ ha
    have hbV : Joined (⟨x, hxV⟩ : V) ⟨b, hd⟩ := hVj ⟨b, hd⟩ hb
    set r : Path a b := p.map continuous_subtype_val with hr
    set m : Path x x := (hj a ⟨ha, hc⟩).somePath.trans (r.trans (hj b ⟨hb, hd⟩).somePath.symm)
      with hm
    have hrU (t : I) : r t ∈ U := (p t).2
    have hrV (t : I) : r t ∈ V := by
      change (p t).1 ∈ V
      rw [hpq t]
      exact (q t).2
    have hmU (t : I) : m t ∈ U := by
      have : m t ∈ range m := mem_range_self t
      rw [hm, Path.trans_range, Path.trans_range, Path.symm_range] at this
      rcases this with ⟨s, hs⟩ | ⟨s, hs⟩ | ⟨s, hs⟩
      · exact hs ▸ (hmem a ⟨ha, hc⟩ s).1
      · exact hs ▸ hrU s
      · exact hs ▸ (hmem b ⟨hb, hd⟩ s).1
    have hmV (t : I) : m t ∈ V := by
      have : m t ∈ range m := mem_range_self t
      rw [hm, Path.trans_range, Path.trans_range, Path.symm_range] at this
      rcases this with ⟨s, hs⟩ | ⟨s, hs⟩ | ⟨s, hs⟩
      · exact hs ▸ (hmem a ⟨ha, hc⟩ s).2
      · exact hs ▸ hrV s
      · exact hs ▸ (hmem b ⟨hb, hd⟩ s).2
    have hcU (y : X) (hy : y ∈ U) (hv : y ∈ V) (h : Joined (⟨x, hxU⟩ : U) ⟨y, hy⟩) :
        cU ⟨y, hy⟩ h = Path.Homotopic.Quotient.mk (restrictPath (hj y ⟨hy, hv⟩).somePath U
          fun t => (hmem y ⟨hy, hv⟩ t).1) := dite_eq_left hv
    have hcV (y : X) (hy : y ∈ V) (hu : y ∈ U) (h : Joined (⟨x, hxV⟩ : V) ⟨y, hy⟩) :
        cV ⟨y, hy⟩ h = Path.Homotopic.Quotient.mk (restrictPath (hj y ⟨hu, hy⟩).somePath V
          fun t => (hmem y ⟨hu, hy⟩ t).2) := dite_eq_left hu
    have eU : cU ⟨a, ha⟩ haU ▷ Path.Homotopic.Quotient.mk p ▷ (cU ⟨b, hb⟩ hbU).symm =
        Path.Homotopic.Quotient.mk (restrictPath m U hmU) := by
      rw [hcU a ha hc haU, hcU b hb hd hbU, ← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.mk_trans,
        ← Path.Homotopic.Quotient.mk_trans]
      congr 1
      refine Path.ext (funext fun t => Subtype.ext ?_)
      change (Path.map _ continuous_subtype_val) t = m t
      rw [Path.map_trans, Path.map_trans, ← Path.map_symm]
      rfl
    have eV : cV ⟨a, hc⟩ haV ▷ Path.Homotopic.Quotient.mk q ▷ (cV ⟨b, hd⟩ hbV).symm =
        Path.Homotopic.Quotient.mk (restrictPath m V hmV) := by
      rw [hcV a hc ha haV, hcV b hd hb hbV, ← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.mk_trans,
        ← Path.Homotopic.Quotient.mk_trans]
      have e : q.map continuous_subtype_val = r := Path.ext (funext fun t => (hpq t).symm)
      congr 1
      refine Path.ext (funext fun t => Subtype.ext ?_)
      change (Path.map _ continuous_subtype_val) t = m t
      rw [Path.map_trans, Path.map_trans, ← Path.map_symm, e]
      rfl
    rw [patchTransport_path _ _ _ p haU hbU, patchTransport_path _ _ _ q haV hbV, eU, eV]
    exact congrArg op (h m hmU hmV)
  have hsame {Y : Set X} (S : Transport Y Hᵐᵒᵖ) {a b : Y} {c d : Y} (p : Path a b)
      (q : Path c d) (hpq : ∀ t, (p t).1 = (q t).1) : S.path p = S.path q :=
    S.path_congr fun t => Subtype.ext (hpq t)
  have w : DescentData T :=
    { isOpen := by
        rintro (_ | _)
        · exact hV
        · exact hU
      cover := fun y => (hcov y).elim (fun h => ⟨true, h⟩) fun h => ⟨false, h⟩
      agree := by
        rintro (_ | _) (_ | _) a b c d p q hpq
        · exact hsame TV p q hpq
        · exact (hmix q p fun t => (hpq t).symm).symm
        · exact hmix p q hpq
        · exact hsame TU p q hpq }
  set S := w.glued with hS
  have hrestr : (S.pull (OAI.Topology.VanKampen.inclusion U)).path (restrictPath ℓ U h₁) =
      S.path ℓ := by
    rw [Transport.path_pull]
    exact S.path_congr fun _ => rfl
  have hpull : S.pull (OAI.Topology.VanKampen.inclusion U) = TU := w.pull_glued true
  have h1 : S.path ℓ = 1 := by
    rw [S.path_homotopic (SimplyConnectedSpace.paths_homotopic ℓ (Path.refl x)), S.path_refl]
  have hxx : Joined (⟨x, hxU⟩ : U) ⟨x, hxU⟩ := Joined.refl _
  rw [h1, hpull, patchTransport_path _ _ _ _ hxx hxx, toLoop_trans, toLoop_trans, map_mul,
    map_mul] at hrestr
  have h2 : toLoop (cU ⟨x, hxU⟩ hxx).symm = (toLoop (cU ⟨x, hxU⟩ hxx))⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← toLoop_trans, Path.Homotopic.Quotient.symm_trans, toLoop_refl]
  rw [h2, map_inv, ← mul_assoc, conj_eq_one_iff] at hrestr
  exact MulOpposite.op_injective hrestr

theorem isPathConnected_inter_of_cover [SimplyConnectedSpace X] {U V : Set X} (hU : IsOpen U)
    (hV : IsOpen V) (hcov : ∀ y, y ∈ U ∨ y ∈ V) (hUc : IsPathConnected U)
    (hVc : IsPathConnected V) {x : X} (hxU : x ∈ U) (hxV : x ∈ V) : IsPathConnected (U ∩ V) := by
  classical
  refine ⟨x, ⟨hxU, hxV⟩, fun {y} hy => ?_⟩
  set t : Multiplicative ℤ := Multiplicative.ofAdd 1 with ht
  let k : V → Multiplicative ℤ := fun z => if JoinedIn (U ∩ V) x z.1 then t else 1
  let TU : Transport U (Multiplicative ℤ) :=
    { val := fun _ => 1
      val_id := fun _ => rfl
      val_trans := fun _ _ => (one_mul _).symm }
  let TV : Transport V (Multiplicative ℤ) :=
    { val := fun {a b} _ => k a * (k b)⁻¹
      val_id := fun _ => mul_inv_cancel _
      val_trans := fun _ _ => by group }
  let T : (b : Bool) → Transport (pieces U V b) (Multiplicative ℤ)
    | true => TU
    | false => TV
  have hmix : ∀ {a b : U} {c d : V} (p : Path a b) (q : Path c d), (∀ s, (p s).1 = (q s).1) →
      TU.path p = TV.path q := by
    intro a b c d p q hpq
    have hj : JoinedIn (U ∩ V) c.1 d.1 :=
      ⟨q.map continuous_subtype_val, fun s => ⟨by
        change (q s).1 ∈ U
        rw [← hpq s]
        exact (p s).2, (q s).2⟩⟩
    have e : k c = k d := by
      refine ite_congr (propext ⟨fun h => h.trans hj, fun h => h.trans hj.symm⟩) (fun _ => rfl)
        fun _ => rfl
    change (1 : Multiplicative ℤ) = k c * (k d)⁻¹
    rw [e, mul_inv_cancel]
  have w : DescentData T :=
    { isOpen := by
        rintro (_ | _)
        · exact hV
        · exact hU
      cover := fun y => (hcov y).elim (fun h => ⟨true, h⟩) fun h => ⟨false, h⟩
      agree := by
        rintro (_ | _) (_ | _) a b c d p q hpq
        · exact TV.path_congr fun s => Subtype.ext (hpq s)
        · exact (hmix q p fun s => (hpq s).symm).symm
        · exact hmix p q hpq
        · rfl }
  set S := w.glued with hS
  set p := (hUc.joinedIn x hxU y hy.1).somePath with hp
  set q := (hVc.joinedIn y hy.2 x hxV).somePath with hq
  have hpU : ∀ s, p s ∈ U := (hUc.joinedIn x hxU y hy.1).somePath_mem
  have hqV : ∀ s, q s ∈ V := (hVc.joinedIn y hy.2 x hxV).somePath_mem
  have h1 : S.path p = 1 := by
    have e : (S.pull (OAI.Topology.VanKampen.inclusion U)).path (restrictPath p U hpU) =
        S.path p := by
      rw [Transport.path_pull]
      exact S.path_congr fun _ => rfl
    rw [← e, show S.pull (OAI.Topology.VanKampen.inclusion U) = TU from w.pull_glued true]
    rfl
  have h2 : S.path q = k ⟨y, hy.2⟩ * (k ⟨x, hxV⟩)⁻¹ := by
    have e : (S.pull (OAI.Topology.VanKampen.inclusion V)).path (restrictPath q V hqV) =
        S.path q := by
      rw [Transport.path_pull]
      exact S.path_congr fun _ => rfl
    rw [← e, show S.pull (OAI.Topology.VanKampen.inclusion V) = TV from w.pull_glued false]
    rfl
  have h3 : S.path (p.trans q) = 1 := by
    rw [S.path_homotopic (SimplyConnectedSpace.paths_homotopic (p.trans q) (Path.refl x)),
      S.path_refl]
  rw [S.path_trans, h1, h2, one_mul, mul_inv_eq_one] at h3
  have hx : JoinedIn (U ∩ V) x x := JoinedIn.refl ⟨hxU, hxV⟩
  have h4 : k ⟨x, hxV⟩ = t := ite_eq_left hx
  by_contra hn
  have h5 : k ⟨y, hy.2⟩ = 1 := ite_eq_right hn
  rw [h4, h5] at h3
  exact one_ne_zero (α := ℤ) (congrArg Multiplicative.toAdd h3).symm

end Glue

end Novikov.EndCollar
