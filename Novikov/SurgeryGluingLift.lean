module

public import Novikov.SurgeryGluingEquivalence

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive
open HomologicalComplex

namespace Novikov

universe u v

variable {V : Type u} [Category.{v} V] [Preadditive V]
variable {X Y E Z : ChainComplex V ℤ} {j : Y ⟶ E} {q : E ⟶ Z}
  (s : DegreewiseSplit j q)

set_option backward.isDefEq.respectTransparency false in
def DegreewiseSplit.liftKernel (f : X ⟶ E) (hf : f≫q=0) : X ⟶ Y where
  f i := f.f i≫s.retract i
  comm' i k hik := by
    have hz (a : ℤ) : f.f a≫q.f a=0 :=
      congrArg (fun m => HomologicalComplex.Hom.f m a) hf
    have hd : f.f i≫E.d i k≫s.retract k = f.f i≫s.retract i≫Y.d i k := by
      rw [s.d_retract i k,comp_add,← Category.assoc (f.f i) (q.f i),hz,zero_comp,add_zero]
    change (f.f i≫s.retract i)≫Y.d i k = X.d i k≫f.f k≫s.retract k
    rw [Category.assoc,← hd,← Category.assoc (f.f i),f.comm' i k hik,Category.assoc]

set_option backward.isDefEq.respectTransparency false in
theorem DegreewiseSplit.liftKernel_comp (f : X ⟶ E) (hf : f≫q=0) :
    s.liftKernel f hf≫j=f := by
  apply HomologicalComplex.Hom.ext
  funext i
  have h := congrArg (fun m => HomologicalComplex.Hom.f m i) hf
  change f.f i≫q.f i=0 at h
  change (f.f i≫s.retract i)≫j.f i=f.f i
  calc
    _ = f.f i≫(s.retract i≫j.f i+q.f i≫s.sectionHom i) := by
      rw [comp_add, ← Category.assoc (f.f i) (q.f i), h,zero_comp,add_zero,Category.assoc]
    _ = _ := by rw [s.split_identity,Category.comp_id]

variable (σ : ∀ k, Z.X k ⟶ E.X k)

def liftHomotopyComponents {f : X ⟶ E} (h : Homotopy (f≫q) 0) :
    ∀ i k : ℤ, X.X i ⟶ E.X k :=
  fun i k => h.hom i k≫σ k

def nullCorrection {f : X ⟶ E} (h : Homotopy (f≫q) 0) : X ⟶ E :=
  Homotopy.nullHomotopicMap (liftHomotopyComponents σ h)

variable (hσ : ∀ k, σ k≫q.f k=𝟙 _)

include hσ in
set_option backward.isDefEq.respectTransparency false in
theorem nullCorrection_comp {f : X ⟶ E} (h : Homotopy (f≫q) 0) :
    nullCorrection σ h≫q=f≫q := by
  apply HomologicalComplex.Hom.ext
  funext i
  have h₁ : (ComplexShape.down ℤ).Rel i (i-1) := by change i-1+1=i; omega
  have h₂ : (ComplexShape.down ℤ).Rel (i+1) i := rfl
  have k := h.comm i
  rw [dNext_eq _ h₁,prevD_eq _ h₂,HomologicalComplex.zero_f,add_zero] at k
  change (Homotopy.nullHomotopicMap (liftHomotopyComponents σ h)).f i≫q.f i = f.f i≫q.f i
  unfold Homotopy.nullHomotopicMap
  change (dNext i (liftHomotopyComponents σ h) + prevD i (liftHomotopyComponents σ h))≫q.f i = _
  rw [dNext_eq _ h₁,prevD_eq _ h₂,add_comp]
  change ((X.d i (i-1)≫h.hom (i-1) i≫σ i)≫q.f i) +
      (((h.hom i (i+1)≫σ (i+1))≫E.d (i+1) i)≫q.f i) = _
  simp only [Category.assoc]
  rw [hσ,Category.comp_id,← q.comm' (i+1) i h₂,← Category.assoc (σ (i+1)),
    hσ,Category.id_comp]
  exact k.symm

def DegreewiseSplit.liftOfNullHomotopy {f : X ⟶ E} (h : Homotopy (f≫q) 0) : X ⟶ Y :=
  s.liftKernel (f-nullCorrection σ h) (by rw [sub_comp,nullCorrection_comp σ hσ,sub_self])

set_option backward.isDefEq.respectTransparency false in
theorem DegreewiseSplit.liftOfNullHomotopy_comp {f : X ⟶ E} (h : Homotopy (f≫q) 0) :
    s.liftOfNullHomotopy σ hσ h≫j=f-nullCorrection σ h :=
  s.liftKernel_comp _ _

def DegreewiseSplit.liftOfNullHomotopy_homotopy {f : X ⟶ E} (h : Homotopy (f≫q) 0) :
    Homotopy f (s.liftOfNullHomotopy σ hσ h≫j) :=
  let H := Homotopy.nullHomotopy (liftHomotopyComponents σ h) (fun i k hk => by
    change h.hom i k≫σ k=0
    rw [h.zero i k hk,zero_comp])
  (Homotopy.ofEq (show f=nullCorrection σ h+(f-nullCorrection σ h) by abel)).trans
    ((H.add (Homotopy.ofEq (rfl : f-nullCorrection σ h=f-nullCorrection σ h))).trans
      (Homotopy.ofEq (by rw [zero_add,s.liftOfNullHomotopy_comp σ hσ])))

set_option backward.isDefEq.respectTransparency false in
theorem DegreewiseSplit.liftOfNullHomotopy_homotopy_component {f : X ⟶ E} (h : Homotopy (f≫q) 0)
    (i k : ℤ) :
    (s.liftOfNullHomotopy_homotopy σ hσ h).hom i k≫q.f k=h.hom i k := by
  unfold DegreewiseSplit.liftOfNullHomotopy_homotopy
  simp only [Homotopy.trans,Homotopy.add,Homotopy.ofEq,Homotopy.nullHomotopy,zero_add,add_zero]
  change (h.hom i k≫σ k)≫q.f k=_
  rw [Category.assoc,hσ,Category.comp_id]

end Novikov
