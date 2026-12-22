module

public import Novikov.Fibering.Finiteness.Cover

@[expose] public section

noncomputable section

open Set Function Metric Topology OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open Novikov.LefschetzDuality

namespace Novikov.Fibering.Finiteness

universe u

variable {π : Type u} [Group π] {E : Type u} [TopologicalSpace E] [MulAction π E]
  [ContinuousConstSMul π E]

section Small

variable (A B : Set E) (hA : ∀ g : π, MapsTo (translate π g) A A)
  (hB : ∀ g : π, MapsTo (translate π g) B B)

theorem mapsTo_translate_inter (hA : ∀ g : π, MapsTo (translate π g) A A)
    (hB : ∀ g : π, MapsTo (translate π g) B B) (g : π) :
    MapsTo (translate π g) (A ∩ B) (A ∩ B) := fun _ hx => ⟨hA g hx.1, hB g hx.2⟩

theorem mapsTo_translate_union (g : π) (hA : ∀ g : π, MapsTo (translate π g) A A)
    (hB : ∀ g : π, MapsTo (translate π g) B B) : MapsTo (translate π g) (A ∪ B) (A ∪ B) :=
  fun _ hx => hx.imp (fun h => hA g h) fun h => hB g h

def smallCx : Cx (MonoidAlgebra ℤ π) where
  X n := ↥(coverSub A hA n ⊔ coverSub B hB n)
  d n := (coverBoundary n).restrict fun x hx => by
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hx
    rw [map_add]
    refine Submodule.add_mem_sup ?_ ?_
    · exact (supportedComplex ℤ A).d_mem (show ofCover _ a ∈ supportedIn ℤ A (n + 1) from ha)
    · exact (supportedComplex ℤ B).d_mem (show ofCover _ b ∈ supportedIn ℤ B (n + 1) from hb)
  d_d n x := Subtype.ext ((singularComplex ℤ E).d_sq n (ofCover _ x.1))

def interToSum : Cx.Hom (coverCx (A ∩ B) fun g => mapsTo_translate_inter A B hA hB g)
    ((coverCx A hA).sum (coverCx B hB)) where
  f n := (Submodule.inclusion (p := coverSub (A ∩ B)
      (fun g => mapsTo_translate_inter A B hA hB g) n) (p' := coverSub A hA n) fun x hx =>
        ((supportedComplex_mono (R := ℤ) inter_subset_left) n)
          (show ofCover n x ∈ supportedIn ℤ (A ∩ B) n from hx)).prod
    (-Submodule.inclusion (p := coverSub (A ∩ B)
      (fun g => mapsTo_translate_inter A B hA hB g) n) (p' := coverSub B hB n) fun x hx =>
        ((supportedComplex_mono (R := ℤ) inter_subset_right) n)
          (show ofCover n x ∈ supportedIn ℤ (A ∩ B) n from hx))
  comm n x := by
    refine Prod.ext (Subtype.ext rfl) (Subtype.ext ?_)
    change -(coverBoundary n _) = coverBoundary n (-_)
    rw [map_neg]
    rfl

def sumToSmall : Cx.Hom ((coverCx A hA).sum (coverCx B hB)) (smallCx A B hA hB) where
  f n := (Submodule.inclusion (le_sup_left : coverSub A hA n ≤ _ ⊔ coverSub B hB n)).coprod
    (Submodule.inclusion (le_sup_right : coverSub B hB n ≤ coverSub A hA n ⊔ _))
  comm n x := Subtype.ext <| by
    let a : coverSub A hA (n + 1) := x.1
    let b : coverSub B hB (n + 1) := x.2
    exact (map_add (coverBoundary (π := π) n) a.1 b.1).symm

theorem isShortExact_small :
    Cx.IsShortExact (interToSum A B hA hB) (sumToSmall A B hA hB) := by
  refine ⟨fun n x y h => ?_, fun n y => ?_, fun n z => ⟨fun hz => ?_, ?_⟩⟩
  · exact Subtype.ext (congrArg (fun z => z.1.1) h)
  · let w : ↥(coverSub A hA n ⊔ coverSub B hB n) := y
    obtain ⟨a, ha, b, hb, e⟩ := Submodule.mem_sup.1 w.2
    exact ⟨((⟨a, ha⟩ : coverSub A hA n), (⟨b, hb⟩ : coverSub B hB n)), Subtype.ext e⟩
  · let a : coverSub A hA n := z.1
    let b : coverSub B hB n := z.2
    have hab : a.1 + b.1 = 0 := congrArg (fun w : ↥(coverSub A hA n ⊔ coverSub B hB n) => w.1) hz
    have hb : b.1 = -a.1 := eq_neg_of_add_eq_zero_right hab
    have haB : a.1 ∈ coverSub B hB n := by
      rw [show a.1 = -b.1 by rw [hb, neg_neg]]
      exact Submodule.neg_mem _ b.2
    have hmem : a.1 ∈ coverSub (A ∩ B) (fun g => mapsTo_translate_inter A B hA hB g) n := by
      change ofCover n a.1 ∈ (supportedComplex ℤ (A ∩ B)).chains n
      rw [supportedComplex_inter]
      exact ⟨a.2, haB⟩
    refine ⟨(⟨a.1, hmem⟩ : coverSub (A ∩ B) _ n), Prod.ext (Subtype.ext rfl) (Subtype.ext ?_)⟩
    exact hb.symm
  · rintro ⟨x, rfl⟩
    refine Subtype.ext ?_
    let w : coverSub (A ∩ B) (fun g => mapsTo_translate_inter A B hA hB g) n := x
    exact add_neg_cancel w.1

def smallToUnion : Cx.Hom (smallCx A B hA hB)
    (coverCx (A ∪ B) fun g => mapsTo_translate_union A B g hA hB) where
  f n := Submodule.inclusion (sup_le
    (fun x hx => ((supportedComplex_mono (R := ℤ) subset_union_left) n)
      (show ofCover n x ∈ supportedIn ℤ A n from hx))
    fun x hx => ((supportedComplex_mono (R := ℤ) subset_union_right) n)
      (show ofCover n x ∈ supportedIn ℤ B n from hx))
  comm _ _ := Subtype.ext rfl

theorem isQuasiIso_smallToUnion (p : IsOpen A) (q : IsOpen B) :
    Cx.IsQuasiIso (smallToUnion A B hA hB) := by
  have h := Excision.quasiIso_smallComplex ℤ p q
  let φ := Subcomplex.inclusionOfLE (Excision.smallComplex_le ℤ A B)
  have hmem (n : ℕ) (x : CoverChains π E n) : x ∈ coverSub A hA n ⊔ coverSub B hB n ↔
      ofCover n x ∈ Excision.smallChains ℤ A B n := by
    rw [Excision.smallChains_eq_sup, Submodule.mem_sup, Submodule.mem_sup]
    exact ⟨fun ⟨a, ha, b, hb, e⟩ => ⟨ofCover n a, ha, ofCover n b, hb, e⟩,
      fun ⟨a, ha, b, hb, e⟩ => ⟨toCover n a, ha, toCover n b, hb, e⟩⟩
  refine ⟨fun n y hy => ?_, fun n x hx hb => ?_⟩
  · let y' : coverSub (A ∪ B) (fun g => mapsTo_translate_union A B g hA hB) n := y
    let z : (supportedComplex ℤ (A ∪ B)).complex.M n := ⟨ofCover n y'.1, y'.2⟩
    have hz : z ∈ (supportedComplex ℤ (A ∪ B)).complex.cycles n := by
      cases n with
      | zero => trivial
      | succ n =>
        exact Subtype.ext (congrArg (fun w : coverSub (A ∪ B) _ n => ofCover n w.1)
          (show (coverCx (A ∪ B) _).d n y = 0 from hy))
    obtain ⟨c, hc⟩ := (h n).2 ((supportedComplex ℤ (A ∪ B)).complex.cycleClass z hz)
    obtain ⟨x, hx, rfl⟩ := (Excision.smallComplex ℤ A B).complex.exists_representative n c
    rw [ChainMap.homologyMap_cycleClass, (supportedComplex ℤ (A ∪ B)).complex.cycleClass_eq_iff] at hc
    obtain ⟨w, hw⟩ := hc
    let xs : (smallCx A B hA hB).X n :=
      (⟨toCover n x.1, (hmem n _).2 x.2⟩ : ↥(coverSub A hA n ⊔ coverSub B hB n))
    let ws : (coverCx (A ∪ B) fun g => mapsTo_translate_union A B g hA hB).X (n + 1) :=
      (⟨toCover (n + 1) w.1, w.2⟩ :
        coverSub (A ∪ B) (fun g => mapsTo_translate_union A B g hA hB) (n + 1))
    refine ⟨xs, ?_, -ws, ?_⟩
    · cases n with
      | zero => trivial
      | succ n =>
        have hx' : (Excision.smallComplex ℤ A B).complex.d n x = 0 := hx
        have e := congrArg Subtype.val hx'
        exact Subtype.ext ((ofCover n).injective e)
    · rw [map_neg]
      refine neg_eq_iff_eq_neg.2 (Subtype.ext ((ofCover n).injective ?_))
      have e := congrArg Subtype.val hw
      change boundary ℤ n w.1 = (show Chains ℤ E n from x.1) - ofCover n y'.1 at e
      change boundary ℤ n w.1 = -(ofCover n y'.1 - (show Chains ℤ E n from x.1))
      rw [neg_sub, e]
  · obtain ⟨w, hw⟩ := hb
    let x' : ↥(coverSub A hA n ⊔ coverSub B hB n) := x
    let w' : coverSub (A ∪ B) (fun g => mapsTo_translate_union A B g hA hB) (n + 1) := w
    let z : (Excision.smallComplex ℤ A B).complex.M n := ⟨ofCover n x'.1, (hmem n _).1 x'.2⟩
    have hz : z ∈ (Excision.smallComplex ℤ A B).complex.cycles n := by
      cases n with
      | zero => trivial
      | succ n =>
        exact Subtype.ext (congrArg (fun w : ↥(coverSub A hA n ⊔ coverSub B hB n) => ofCover n w.1)
          (show (smallCx A B hA hB).d n x = 0 from hx))
    have h0 : (Excision.smallComplex ℤ A B).complex.cycleClass z hz = 0 := by
      refine (h n).1 ?_
      rw [ChainMap.homologyMap_cycleClass, map_zero,
        (supportedComplex ℤ (A ∪ B)).complex.cycleClass_eq_zero_iff]
      refine ⟨⟨ofCover (n + 1) w'.1, w'.2⟩, Subtype.ext ?_⟩
      exact congrArg (fun v : coverSub (A ∪ B) _ n => ofCover n v.1) hw
    obtain ⟨v, hv⟩ := ((Excision.smallComplex ℤ A B).complex.cycleClass_eq_zero_iff hz).1 h0
    let vs : (smallCx A B hA hB).X (n + 1) :=
      (⟨toCover (n + 1) v.1, (hmem (n + 1) _).2 v.2⟩ :
        ↥(coverSub A hA (n + 1) ⊔ coverSub B hB (n + 1)))
    have e := congrArg Subtype.val hv
    exact ⟨vs, Subtype.ext ((ofCover n).injective e)⟩

theorem hasFiniteModel_union (p : IsOpen A) (q : IsOpen B)
    (hI : Cx.HasFiniteModel (coverCx (A ∩ B) fun g => mapsTo_translate_inter A B hA hB g))
    (h₁ : Cx.HasFiniteModel (coverCx A hA)) (h₂ : Cx.HasFiniteModel (coverCx B hB)) :
    Cx.HasFiniteModel (coverCx (A ∪ B) fun g => mapsTo_translate_union A B g hA hB) :=
  (Cx.HasFiniteModel.of_shortExact (isShortExact_small A B hA hB) hI (h₁.sum h₂)).of_quasiIso
    (isQuasiIso_smallToUnion A B hA hB p q)

end Small

section Boxes

variable {N : ℕ} {K : Set (Fin N → ℝ)} {p : C(E, ↥K)}

theorem hasFiniteModel_preimage_iUnion (hp : IsQuotientCoveringMap p π) :
    ∀ (m : ℕ) (W : Fin m → Set K), (∀ i, IsOpen (W i)) →
      (∀ i, Convex ℝ (Subtype.val '' W i)) → Cx.HasFiniteModel (preimageCx hp (⋃ i, W i)) := by
  have congr (V V' : Set K) (e : V = V') (h : Cx.HasFiniteModel (preimageCx hp V)) :
      Cx.HasFiniteModel (preimageCx hp V') := e ▸ h
  intro m
  induction m with
  | zero =>
    intro W _ _
    refine congr ∅ _ (iUnion_of_empty W).symm (hasFiniteModel_preimage_convex hp ∅ ?_)
    rw [image_empty]
    exact convex_empty
  | succ m ih =>
    intro W ho hc
    let A : Set K := ⋃ i : Fin m, W i.castSucc
    let B : Set K := W (Fin.last m)
    have hAB : A ∪ B = ⋃ i, W i := by
      refine Subset.antisymm (union_subset (iUnion_subset fun i => subset_iUnion W _)
        (subset_iUnion W _)) (iUnion_subset fun i => ?_)
      induction i using Fin.lastCases with
      | last => exact subset_union_right
      | cast i =>
        exact (subset_iUnion (fun i : Fin m => W i.castSucc) i).trans subset_union_left
    have hI : Cx.HasFiniteModel (preimageCx hp (A ∩ B)) := by
      refine congr (⋃ i : Fin m, W i.castSucc ∩ B) _ (iUnion_inter _ _).symm
        (ih _ (fun i => (ho _).inter (ho _)) fun i => ?_)
      rw [image_inter Subtype.val_injective]
      exact (hc _).inter (hc _)
    have h := hasFiniteModel_union (p ⁻¹' A) (p ⁻¹' B) (mapsTo_translate_preimage hp A)
      (mapsTo_translate_preimage hp B)
      ((isOpen_iUnion fun i => ho _).preimage p.continuous) ((ho _).preimage p.continuous)
      hI (ih _ (fun i => ho _) fun i => hc _) (hasFiniteModel_preimage_convex hp B (hc _))
    exact congr (A ∪ B) _ hAB h

theorem hasFiniteModel_coverCx_of_boxes {N : ℕ} {r : ℝ} {s : Finset (Fin N → ℝ)}
    {p : C(E, ↥(⋃ c ∈ s, ball c r))} (hp : IsQuotientCoveringMap p π)
    (h : ∀ g : π, MapsTo (translate π g) (univ : Set E) univ) :
    Cx.HasFiniteModel (coverCx univ h) := by
  let c (i : Fin s.card) : Fin N → ℝ := (s.equivFin.symm i).1
  let W (i : Fin s.card) : Set ↥(⋃ c ∈ s, ball c r) := Subtype.val ⁻¹' ball (c i) r
  have hsub (i : Fin s.card) : ball (c i) r ⊆ ⋃ c ∈ s, ball c r :=
    subset_biUnion_of_mem (u := fun c => ball c r) (s.equivFin.symm i).2
  have hW : (⋃ i, W i) = univ := by
    refine eq_univ_of_forall fun x => ?_
    obtain ⟨a, ha, hx⟩ := mem_iUnion₂.1 x.2
    refine mem_iUnion.2 ⟨s.equivFin ⟨a, ha⟩, ?_⟩
    change x.1 ∈ ball (c _) r
    simpa [c] using hx
  have hm := hasFiniteModel_preimage_iUnion hp s.card W
    (fun i => isOpen_ball.preimage continuous_subtype_val) fun i => by
      rw [Subtype.image_preimage_coe, inter_eq_right.2 (hsub i)]
      exact convex_ball _ _
  have congr (V : Set E) (hV : ∀ g : π, MapsTo (translate π g) V V) (e : V = univ)
      (h' : Cx.HasFiniteModel (coverCx V hV)) : Cx.HasFiniteModel (coverCx univ h) := by
    subst e
    exact h'
  exact congr _ (mapsTo_translate_preimage hp _) (by rw [hW, preimage_univ]) hm

end Boxes

section Pullback

universe v

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

def Pull (b : C(Y, X)) (p : C(E, X)) : Type (max u v) := {z : Y × E // b z.1 = p z.2}

instance (b : C(Y, X)) (p : C(E, X)) : TopologicalSpace (Pull b p) :=
  inferInstanceAs (TopologicalSpace {z : Y × E // b z.1 = p z.2})

variable {p : C(E, X)}

@[instance_reducible]
def pullAction (hp : IsQuotientCoveringMap p π) (b : C(Y, X)) : MulAction π (Pull b p) where
  smul g z := ⟨(z.1.1, g • z.1.2), z.2.trans
    (hp.apply_eq_iff_mem_orbit.2 (MulAction.mem_orbit z.1.2 g)).symm⟩
  one_smul z := Subtype.ext (Prod.ext rfl (one_smul π z.1.2))
  mul_smul g h z := Subtype.ext (Prod.ext rfl (mul_smul g h z.1.2))

omit [ContinuousConstSMul π E] in
theorem isQuotientCoveringMap_pull (hp : IsQuotientCoveringMap p π) (b : C(Y, X)) :
    letI := pullAction hp b
    ∃ q : C(Pull b p, Y), (∀ z, q z = z.1.1) ∧ IsQuotientCoveringMap q π := by
  let := pullAction hp b
  let q : C(Pull b p, Y) := ⟨fun z => z.1.1, continuous_fst.comp continuous_subtype_val⟩
  have hq : IsOpenMap q := by
    intro O hO
    obtain ⟨O', hO', rfl⟩ := isOpen_induced_iff.1 hO
    refine isOpen_iff_forall_mem_open.2 ?_
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨V, U, hV, hU, hzV, hzU, hVU⟩ := isOpen_prod_iff.1 hO' z.1.1 z.1.2 hz
    refine ⟨V ∩ b ⁻¹' (p '' U), ?_, hV.inter ((hp.isCoveringMap.isOpenMap U hU).preimage
      b.continuous), hzV, ⟨z.1.2, hzU, z.2.symm⟩⟩
    rintro y ⟨hyV, e, heU, he⟩
    exact ⟨⟨(y, e), he.symm⟩, hVU ⟨hyV, heU⟩, rfl⟩
  have hs : Surjective q := fun y => by
    obtain ⟨e, he⟩ := hp.surjective (b y)
    exact ⟨⟨(y, e), he.symm⟩, rfl⟩
  have hc (g : π) : Continuous fun z : Pull b p => g • z := by
    have := hp.toContinuousConstSMul
    refine Continuous.subtype_mk ?_ _
    exact (continuous_fst.comp continuous_subtype_val).prodMk
      ((continuous_const_smul g).comp (continuous_snd.comp continuous_subtype_val))
  refine ⟨q, fun _ => rfl, ?_⟩
  exact
    { toIsQuotientMap := hq.isQuotientMap q.continuous hs
      continuous_const_smul := hc
      apply_eq_iff_mem_orbit := by
        intro z w
        constructor
        · intro h
          have h' : z.1.1 = w.1.1 := h
          have he : p z.1.2 = p w.1.2 := by rw [← z.2, ← w.2, h']
          obtain ⟨g, hg⟩ := hp.apply_eq_iff_mem_orbit.1 he
          exact ⟨g, Subtype.ext (Prod.ext h'.symm hg)⟩
        · rintro ⟨g, rfl⟩
          rfl
      disjoint := fun z => by
        obtain ⟨U, hU, h⟩ := hp.disjoint z.1.2
        refine ⟨(fun w : Pull b p => w.1.2) ⁻¹' U,
          (continuous_snd.comp continuous_subtype_val).continuousAt.preimage_mem_nhds hU,
          fun g ⟨_, ⟨v, hv, e⟩, hw⟩ => h g ⟨g • v.1.2, ⟨v.1.2, hv, rfl⟩, ?_⟩⟩
        rw [← e] at hw
        exact hw }

end Pullback

theorem isDominated_coverCx {X : Type u} [TopologicalSpace X] {p : C(E, X)}
    (hp : IsQuotientCoveringMap p π) (hX : IsBoxDominated X)
    (h : ∀ g : π, MapsTo (translate π g) (univ : Set E) univ) :
    Cx.IsDominated (coverCx univ h) := by
  obtain ⟨N, r, s, a, b, ⟨H⟩⟩ := hX
  have hfree : IsCancelSMul π E := hp.isCancelSMul
  let K := ↥(⋃ c ∈ s, ball c r)
  let back : C(unitInterval × E, X) :=
    ⟨fun z => H (unitInterval.symm z.1, p z.2), H.continuous.comp
      ((unitInterval.continuous_symm.comp continuous_fst).prodMk
        (p.continuous.comp continuous_snd))⟩
  have h0 (e : E) : back (0, e) = p (ContinuousMap.id E e) := by
    change H (unitInterval.symm 0, p e) = p e
    rw [unitInterval.symm_zero, H.apply_one]
    rfl
  let G := hp.isCoveringMap.liftHomotopy back (ContinuousMap.id E) h0
  have hG (t : unitInterval) (e : E) : p (G (t, e)) = back (t, e) :=
    congrFun (hp.isCoveringMap.liftHomotopy_lifts back (ContinuousMap.id E) h0) (t, e)
  have hG0 (e : E) : G (0, e) = e := hp.isCoveringMap.liftHomotopy_zero back _ h0 e
  have hGsmul (g : π) (t : unitInterval) (e : E) : G (t, g • e) = g • G (t, e) := by
    have hb (t : unitInterval) : back (t, g • e) = back (t, e) := by
      change H (_, p (g • e)) = H (_, p e)
      rw [show p (g • e) = p e from hp.apply_eq_iff_mem_orbit.2 (MulAction.mem_orbit e g)]
    have := hp.isCoveringMap.eq_of_comp_eq (A := unitInterval)
      (g₁ := fun t => G (t, g • e)) (g₂ := fun t => g • G (t, e))
      (G.continuous.comp (continuous_id.prodMk continuous_const))
      ((continuous_const_smul g).comp (G.continuous.comp (continuous_id.prodMk continuous_const)))
      (funext fun t => by
        change p (G (t, g • e)) = p (g • G (t, e))
        rw [show p (g • G (t, e)) = p (G (t, e)) from
          hp.apply_eq_iff_mem_orbit.2 (MulAction.mem_orbit _ g), hG, hG, hb]) 0
      (by rw [hG0, hG0])
    exact congrFun this t
  let := pullAction hp b
  obtain ⟨q, -, hqc⟩ := isQuotientCoveringMap_pull hp b
  have : ContinuousConstSMul π (Pull b p) := hqc.toContinuousConstSMul
  have hi (e : E) : b (a (p e)) = p (G (1, e)) := by
    rw [hG]
    change b (a (p e)) = H (unitInterval.symm 1, p e)
    rw [unitInterval.symm_one, H.apply_zero]
    rfl
  let i : C(E, Pull b p) :=
    ⟨fun e => ⟨(a (p e), G (1, e)), hi e⟩, Continuous.subtype_mk
      ((a.continuous.comp p.continuous).prodMk
        (G.continuous.comp (continuous_const.prodMk continuous_id))) _⟩
  let ρ : C(Pull b p, E) := ⟨fun z => z.1.2, continuous_snd.comp continuous_subtype_val⟩
  have hism (g : π) (e : E) : i (g • e) = g • i e := by
    refine Subtype.ext (Prod.ext ?_ (hGsmul g 1 e))
    change a (p (g • e)) = a (p e)
    rw [show p (g • e) = p e from hp.apply_eq_iff_mem_orbit.2 (MulAction.mem_orbit e g)]
  have hρsm (g : π) (z : Pull b p) : ρ (g • z) = g • ρ z := rfl
  have hu : ∀ g : π, MapsTo (translate π g) (univ : Set (Pull b p)) univ :=
    fun _ _ _ => mem_univ _
  have hmodel : Cx.HasFiniteModel (coverCx (univ : Set (Pull b p)) hu) :=
    hasFiniteModel_coverCx_of_boxes hqc hu
  have : ∀ n, Module.Projective (MonoidAlgebra ℤ π) ((coverCx (univ : Set E) h).X n) :=
    projective_coverCx_univ hfree h
  let T : ContinuousMap.Homotopy (ContinuousMap.id E) (ρ.comp i) :=
    { toContinuousMap := G
      map_zero_left := hG0
      map_one_left := fun _ => rfl }
  let Hm := Prism.chainHomotopy ℤ T
  have hHm (g : π) (n : ℕ) (c : Chains ℤ E n) :
      Hm.h n (push ℤ (translate π g) n c) = push ℤ (translate π g) (n + 1) (Hm.h n c) := by
    have : Hm.h n ∘ₗ push ℤ (translate π g) n = push ℤ (translate π g) (n + 1) ∘ₗ Hm.h n := by
      refine hom_ext fun σ => ?_
      change (Prism.realization T).evaluate _ (push ℤ (translate π g) n (generator σ)) =
        push ℤ (translate π g) (n + 1) ((Prism.realization T).evaluate _ (generator σ))
      rw [push_generator, CosemisimplicialSpace.Realization.evaluate_generator,
        CosemisimplicialSpace.Realization.evaluate_generator]
      refine Eq.trans ?_ (push_comp ℤ _ (translate π g) _ _).symm
      exact congrArg (fun f => push ℤ f (n + 1) _) (ContinuousMap.ext fun w => hGsmul g _ _)
    exact LinearMap.congr_fun this c
  let P (n : ℕ) : (coverCx (univ : Set E) h).X n →ₗ[MonoidAlgebra ℤ π]
      (coverCx (univ : Set E) h).X (n + 1) :=
    LinearMap.codRestrict (coverSub univ h (n + 1))
      (coverLinear n ((toCover (π := π) (n + 1)).toAddMonoidHom.comp (Hm.h n).toAddMonoidHom)
        (fun g c => by
          refine (ofCover (n + 1)).injective ?_
          change Hm.h n (push ℤ (translate π g) n c) = _
          rw [ofCover_single_smul, one_smul]
          exact hHm g n c) ∘ₗ (coverSub univ h n).subtype)
      fun _ => mem_supportedIn_univ _
  have comp (n : ℕ) (c : Chains ℤ E n) :
      push ℤ ρ n (push ℤ i n c) = (inducedMap ℤ (ρ.comp i)).f n c := push_comp ℤ i ρ n c
  have a₀ (n : ℕ) (c : Chains ℤ E n) :
      ((Prism.realization T).chainMap (Prism.sliceChains ℤ 0)).f n c = c := by
    rw [Prism.chainMap_zero ℤ T]
    exact push_id ℤ n c
  have a₁ (n : ℕ) (c : Chains ℤ E n) :
      ((Prism.realization T).chainMap (Prism.sliceChains ℤ 1)).f n c =
        push ℤ ρ n (push ℤ i n c) := by
    rw [Prism.chainMap_one ℤ T, comp]
  refine hmodel.isDominated_of_retract (coverMap h hu i hism fun _ _ => mem_univ _)
    (coverMap hu h ρ hρsm fun _ _ => mem_univ _) P (fun x => ?_) fun n x => ?_
  · let y : coverSub (univ : Set E) h 0 := x
    refine Subtype.ext ((ofCover 0).injective ?_)
    have e := Hm.comm_zero (ofCover 0 y.1)
    rw [a₀, a₁] at e
    change ofCover 0 y.1 = push ℤ ρ 0 (push ℤ i 0 (ofCover 0 y.1)) +
      (boundary ℤ 0 (Hm.h 0 (ofCover 0 y.1)) : Chains ℤ E 0)
    exact (sub_eq_iff_eq_add'.1 e)
  · let y : coverSub (univ : Set E) h (n + 1) := x
    refine Subtype.ext ((ofCover (n + 1)).injective ?_)
    have e := Hm.comm_succ n (ofCover (n + 1) y.1)
    rw [a₀, a₁] at e
    change ofCover (n + 1) y.1 = push ℤ ρ (n + 1) (push ℤ i (n + 1) (ofCover (n + 1) y.1)) +
      (boundary ℤ (n + 1) (Hm.h (n + 1) (ofCover (n + 1) y.1)) : Chains ℤ E (n + 1)) +
        (show Chains ℤ E (n + 1) from Hm.h n (boundary ℤ n (ofCover (n + 1) y.1)))
    rw [add_assoc]
    exact (sub_eq_iff_eq_add'.1 e)

end Novikov.Fibering.Finiteness
