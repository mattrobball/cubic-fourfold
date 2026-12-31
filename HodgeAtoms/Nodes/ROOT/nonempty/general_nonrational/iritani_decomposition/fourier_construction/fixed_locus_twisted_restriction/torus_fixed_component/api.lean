module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.torus_fixed_component
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.torus_fixed_component

public section

open AlgebraicGeometry CategoryTheory
open MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

namespace HodgeAtoms

local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)

/-- Unfolding of `IsTorusFixedComponent`: the inclusion is a closed immersion, equivariant for
the trivial action on `F`, and its image is one connected component of the fixed-point space. -/
theorem isTorusFixedComponent_iff
    (Y F : SmoothProjectiveComplexVariety) [ModObj (T).X Y.over]
    [MulAction ℂˣ (ComplexPoint Y.over)] (i : F.over ⟶ Y.over) :
    IsTorusFixedComponent Y F i ↔
      letI : ModObj (T).X F.over := ModObj.trivialAction (T).X F.over
      IsClosedImmersion i.left ∧ IsModHom (T).X i ∧
        ∃ c : ConnectedComponents (MulAction.fixedPoints ℂˣ (ComplexPoint Y.over)),
          ∀ p : MulAction.fixedPoints ℂˣ (ComplexPoint Y.over),
            ConnectedComponents.mk p = c ↔
              ∃ q : ComplexPoint F.over, Point.map i q = p.1 := by
  rfl

end HodgeAtoms
