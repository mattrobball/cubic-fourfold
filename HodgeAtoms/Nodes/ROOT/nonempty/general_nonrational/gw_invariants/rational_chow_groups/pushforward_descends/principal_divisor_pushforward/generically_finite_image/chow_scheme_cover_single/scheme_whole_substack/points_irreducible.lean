module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».chow.stack_points_scheme
public import Mathlib.AlgebraicGeometry.Properties
public import HodgeAtoms.Nodes.«def».chow.stack_points_topology

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The point space of the stack of an integral scheme is irreducible, via its canonical
homeomorphism with the scheme's point space. -/
@[blueprint "scheme_whole_substack.points_irreducible"]
theorem schemeWholeSubstack_pointsIrreducible {S : Scheme.{u}} [IsIntegral S] :
    @IrreducibleSpace (StackPoints (schemeStack S))
      (StackPoints.instTopologicalSpace (schemeStack S)) := by
  let φ := StackPoints.ofScheme
    (Pseudofunctor.StrongTrans.id (schemeStack S).toSchPseudofunctor)
  obtain ⟨hφ, ψ, hleft, hright, hψ⟩ :=
    (isHomeomorph_iff_exists_inverse).1 (isHomeomorph_stackPointsOfScheme_id S)
  let e : S ≃ₜ StackPoints (schemeStack S) :=
    Homeomorph.mk ⟨φ, ψ, hleft, hright⟩ hφ hψ
  have hSirr : IrreducibleSpace S := AlgebraicGeometry.irreducibleSpace_of_isIntegral S
  exact e.irreducibleSpace_iff.mp hSirr

end HodgeAtoms.Stack
