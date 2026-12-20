module

public import Novikov.PathLinear
public import Novikov.PathNormalForm

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

variable {G : Type*} [Group G]

abbrev ChartEnd (G : Type*) [Group G] := SmoothChart G →+ SmoothChart G

abbrev ChartProbe (G : Type*) [Group G] := SmoothChart G →+ ℝ

abbrev PairKernel (G : Type*) [Group G] := ChartProbe G →+ ChartProbe G

abbrev PairAction (G : Type*) [Group G] := Module.End ℤ (PairKernel G)

def pairKernelMove (a b : ChartEnd G) (F : PairKernel G) : PairKernel G where
  toFun x := (F (x.comp a)).comp b
  map_zero' := by ext y; simp
  map_add' x z := by
    ext y
    have h : (x+z).comp a=x.comp a+z.comp a := by ext w; rfl
    simp [h]

def pairAction (a b : ChartEnd G) : PairAction G :=
  (show PairKernel G →+ PairKernel G from
    { toFun := pairKernelMove a b
      map_zero' := by ext x y; rfl
      map_add' F H := by ext x y; rfl }).toIntLinearMap

@[simp] theorem pairAction_apply (a b : ChartEnd G) (F : PairKernel G) (x : ChartProbe G) (y : SmoothChart G) :
    pairAction a b F x y = F (x.comp a) (b y) := rfl

theorem pairAction_mul (a b c d : ChartEnd G) :
    pairAction a b * pairAction c d = pairAction (a.comp c) (d.comp b) := by
  ext F x y
  simp only [Module.End.mul_apply,pairAction_apply,AddMonoidHom.comp_apply]
  rfl

theorem pairAction_one :
    pairAction (AddMonoidHom.id (SmoothChart G)) (AddMonoidHom.id (SmoothChart G)) = 1 := by
  ext F x y
  simp

theorem pairAction_add_left (a c b : ChartEnd G) :
    pairAction (a+c) b=pairAction a b+pairAction c b := by
  ext F x y
  simp only [pairAction_apply,LinearMap.add_apply,AddMonoidHom.add_apply]
  have h : x.comp (a+c)=x.comp a+x.comp c := by ext z; simp
  rw [h,map_add]
  rfl

theorem pairAction_add_right (a b c : ChartEnd G) :
    pairAction a (b+c)=pairAction a b+pairAction a c := by
  ext F x y
  simp

theorem pairAction_neg_left (a b : ChartEnd G) :
    pairAction (-a) b= -pairAction a b := by
  ext F x y
  have h : x.comp (-a)= -(x.comp a) := by ext z; simp
  simp [h]

theorem pairAction_neg_right (a b : ChartEnd G) :
    pairAction a (-b)= -pairAction a b := by
  ext F x y
  simp

theorem pairAction_sub_left (a c b : ChartEnd G) :
    pairAction (a-c) b=pairAction a b-pairAction c b := by
  simp [sub_eq_add_neg,pairAction_add_left,pairAction_neg_left]

theorem pairAction_sub_right (a b c : ChartEnd G) :
    pairAction a (b-c)=pairAction a b-pairAction a c := by
  simp [sub_eq_add_neg,pairAction_add_right,pairAction_neg_right]

def simplePairKernel (f : SmoothChart G) (y : ChartProbe G) : PairKernel G where
  toFun x := {toFun := fun g=>x f*y g,map_zero' := by simp,map_add' g h := by simp [mul_add]}
  map_zero' := by ext g; simp
  map_add' x z := by ext g; simp [add_mul]

@[simp] theorem simplePairKernel_apply (f : SmoothChart G) (y x : ChartProbe G) (g : SmoothChart G) :
    simplePairKernel f y x g=x f*y g := rfl

end Novikov.PathCalculus
