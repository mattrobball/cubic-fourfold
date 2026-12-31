module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.GroupScheme.Isogeny.Basic
import HodgeAtoms.Nodes.«def».stack_layer.torus_reparametrizations

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite

universe u

namespace HodgeAtoms


/-- Isogenies into a group scheme from split tori, with the refinement arrows. -/
@[no_expose, blueprint "torus_reparametrizations"]
def TorusReparametrizations {S : Scheme.{u}} (T : Grp (Over S)) : Type (u + 1) :=
  (ObjectProperty.FullSubcategory (C := Over T)
    (fun ρ => IsSplitTorusOver ρ.left ∧ TauCeti.GroupScheme.IsIsogeny ρ.hom))ᵒᵖ
deriving Category

variable {S : Scheme.{u}} {T : Grp (Over S)}

/-- The presheaf represented by the source torus of a reparametrization. -/
@[no_expose] def TorusReparametrizations.presheaf (i : TorusReparametrizations T) :
    (Over S)ᵒᵖ ⥤ GrpCat.{u} := by
  exact yonedaGrp.obj i.unop.obj.left

/-- The map to the presheaf represented by the target torus. -/
@[no_expose] def TorusReparametrizations.overTarget (i : TorusReparametrizations T) :
    i.presheaf ⟶ yonedaGrp.obj T := by
  exact yonedaGrp.map i.unop.obj.hom

/-- Refinement restricts sections along the homomorphism of source tori. -/
@[no_expose] def TorusReparametrizations.refine {i j : TorusReparametrizations T} (a : i ⟶ j) :
    j.presheaf ⟶ i.presheaf := by
  exact yonedaGrp.map a.unop.hom.left

theorem TorusReparametrizations.refine_overTarget
    {i j : TorusReparametrizations T} (a : i ⟶ j) :
    TorusReparametrizations.refine a ≫ i.overTarget = j.overTarget := by
  exact (yonedaGrp.map_comp a.unop.hom.left i.unop.obj.hom).symm.trans
    (congrArg yonedaGrp.map (Over.w a.unop.hom))

end HodgeAtoms
