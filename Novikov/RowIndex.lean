module

public import Novikov.RowSpace
public import Novikov.PathWordEvaluation

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

variable {G : Type*}

namespace RowIndex

def test [Group G] (i : RowIndex G) (f : TestForm G) : ChartTestValue G where
  form := f
  n := i.1.1
  labels := i.chart.labels
  v := i.chart.cuts
  valid := ⟨i.chart.ordered,i.chart.nonpos⟩
  monomial := i.monomial

theorem test_eval [Group G] (i : RowIndex G) (f : TestForm G) (F : ChartFamily G) :
    (i.test f).evaluate F = i.eval F := rfl

end RowIndex

end Novikov.PathCalculus
