module

public meta import HodgeAtoms.Blueprint.Attr
public import StacksFrontier.AlgebraicGeometry.Picard.GaloisDescent.Pullback
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Curves.RootsOfUnitySmoothProjectiveCurve
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.SmallEtaleAbelianDerivedFunctors
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.picard_quotient_finite_of_finite_etaleH2
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.finite_etale_h2_rootsOfUnity_proper

public section

open AlgebraicGeometry

universe u

namespace HodgeAtoms.BlowupCoefficientRings


/-- Over an algebraically closed field, the Picard group of a proper scheme modulo a prime
`l` invertible in the field is finite. -/
@[blueprint "finite_picard_quotient_proper"]
theorem finite_picard_quotient_proper
    {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}}
    (π : X ⟶ Spec (.of k)) [IsProper π]
    (l : ℕ) (hl : l.Prime) (hlk : IsUnit (l : k)) :
    Finite (Stacks.Picard.ofScheme X ⧸
      (nsmulAddMonoidHom l : Stacks.Picard.ofScheme X →+ Stacks.Picard.ofScheme X).range) := by
  have hn0 : l ≠ 0 := hl.ne_zero
  have hX : IsUnit ((l : ℕ) : Γ(X, ⊤)) :=
    Stacks.AlgebraicGeometry.isUnit_natCast_globalSections k X π l hlk
  haveI := Stacks.EtaleCohomology.isGrothendieckAbelian_sheaf_smallEtale_objectUniverse.{u} X
  exact picard_quotient_finite_of_finite_etaleH2 hn0 hX
    (finite_etaleH2_rootsOfUnity_proper π l hl hlk)

end HodgeAtoms.BlowupCoefficientRings
