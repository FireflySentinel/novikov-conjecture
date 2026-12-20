module

public import Novikov.PathIntegratedNormalSeries
public import Novikov.WordKernel

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open IntegratedWords

theorem IntegratedNormal.normalWord {w : OperatorWord} (h : IntegratedNormal w) : NormalWord w := by
  have he (a : OperatorLetter) : a.normalRank=a.order := by
    rcases a with ⟨k,s⟩
    cases k <;> cases s <;> rfl
  simpa only [NormalWord,integratedNormal_pairwise,he] using h

end Novikov.PathCalculus
