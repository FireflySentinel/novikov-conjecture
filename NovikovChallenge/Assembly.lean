module

public import NovikovDefinitions.Assembly

@[expose] public section

namespace Novikov

theorem assembly (G : Type) [Group G] [Countable G] (j : ℤ) :
    ∃ D : AssemblySpectrumData G, Function.Bijective (D.assemblyMap j) := by sorry

end Novikov
