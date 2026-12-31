module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».integral_line_first_chern_class

public section

namespace HodgeAtoms

/-- Integral Euler class of a complex line with the geometric sign convention.
The reference oriented triangle in the complex plane is `(1, i, -1-i)`.
The conversion is made once, on the integral class before any coefficient change. -/
@[blueprint "geometric_line_euler_class"]
noncomputable def geometricLineEulerClass
    (T : Type) [TopologicalSpace T]
    (F : Type) [NormedAddCommGroup F] [NormedSpace ℂ F]
    (E : T → Type) [∀ t, AddCommGroup (E t)] [∀ t, Module ℂ (E t)]
    [∀ t, TopologicalSpace (E t)] [TopologicalSpace (Bundle.TotalSpace F E)]
    [FiberBundle F E] [VectorBundle ℂ F E]
    (hRank : Module.finrank ℂ F = 1) :
    (TopCat.of T).singularCohomology (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) 2 :=
  -integralLineFirstChernClass T F E hRank

end HodgeAtoms
