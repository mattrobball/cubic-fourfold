module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.torus_reparametrizations_public.TorusReparametrizations
import all HodgeAtoms.Nodes.«def».stack_layer.torus_reparametrizations_public.TorusReparametrizations

public section

open AlgebraicGeometry CategoryTheory

universe u

namespace HodgeAtoms

variable {S : Scheme.{u}} {T : Grp (Over S)}

/-- Refinement along an identity is the identity. -/
@[blueprint "HodgeAtoms.TorusReparametrizations.refine_id"]
theorem TorusReparametrizations.refine_id (i : TorusReparametrizations T) :
    TorusReparametrizations.refine (𝟙 i) = 𝟙 i.presheaf := by
  change yonedaGrp.map (𝟙 _) = _
  rw [yonedaGrp.map_id]
  rfl

/-- Refinement along a composite is the composite of the refinements in the opposite order. -/
@[blueprint "HodgeAtoms.TorusReparametrizations.refine_comp"]
theorem TorusReparametrizations.refine_comp {i j k : TorusReparametrizations T}
    (a : i ⟶ j) (b : j ⟶ k) :
    TorusReparametrizations.refine (a ≫ b) =
      TorusReparametrizations.refine b ≫ TorusReparametrizations.refine a := by
  change yonedaGrp.map (b.unop.hom.left ≫ a.unop.hom.left) = _
  rw [yonedaGrp.map_comp]
  rfl

end HodgeAtoms
