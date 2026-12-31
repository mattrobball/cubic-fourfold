module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power

@[expose] public section

open CategoryTheory AlgebraicTopology

namespace HodgeAtoms

universe u

/-- The first cup power of a degree-two singular cohomology class is the class itself. -/
@[blueprint "ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.euler_part.tangent_class.power_one"]
theorem tangentClass_power_one (X : TopCat.{u}) {K : Type u} [Field K]
    (P : X.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) 2) :
    ((singularCohomologyCupPower X P).1 1) = P := by
  have hspec := (singularCohomologyCupPower X P).2
  have h0 := hspec.1
  have hstep := hspec.2.1 0
  rw [h0] at hstep
  exact hstep.trans (TopCat.singularCup_constSingularCocycle_left X K (η := 𝟙 _) (by rfl) (by simp) (by ring) P)

end HodgeAtoms
