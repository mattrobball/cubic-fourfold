module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.homotopy_fixed_fiber
public import HodgeAtoms.Nodes.«def».stack_layer.torus_reparametrizations
public import HodgeAtoms.Nodes.«def».stack_layer.torus_reparametrizations_public.TorusReparametrizations
import all HodgeAtoms.Nodes.«def».stack_layer.torus_reparametrizations_public.TorusReparametrizations
import all HodgeAtoms.Nodes.«def».stack_layer.torus_reparametrizations.api

public section

open AlgebraicGeometry CategoryTheory
open scoped Bicategory MonObj

namespace HodgeAtoms.HomotopyFixedFiber

universe u w z

/-- An object fixed for an isogeny from a split torus is an object fixed at a torus stage with
the same value. -/
theorem exists_stage_evaluate_of_isogeny
    {S : Scheme.{u}} {T G : Grp (Over S)} (hG : IsSplitTorusOver G)
    (p : G ⟶ T) (hp : TauCeti.GroupScheme.IsIsogeny p)
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{w, z}}
    (A : CoherentGroupPresheafAction (yonedaGrp.obj T) F) (U : Over S)
    (y : HomotopyFixedFiber (yonedaGrp.map p) A U) :
    ∃ (i : TorusReparametrizations T) (y' : HomotopyFixedFiber i.overTarget A U),
      (evaluate i.overTarget A U).obj y' = (evaluate (yonedaGrp.map p) A U).obj y :=
  ⟨TorusReparametrizations.ofIsogeny p hG hp, y, rfl⟩

end HodgeAtoms.HomotopyFixedFiber
