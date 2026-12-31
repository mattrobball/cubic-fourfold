module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.dualPullbackIsoOfIso
import all HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.dualPullbackIsoOfIso

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open scoped MonoidalCategory

namespace HodgeAtoms.Stack

universe u

/-- The induced dual pullback isomorphism is the pullback-dual comparison followed by
precomposition with the inverse of the given isomorphism. -/
theorem dualPullbackIsoOfIso_hom {T' T : Scheme.{u}} (g : T' ⟶ T)
    (E : FiniteLocallyFreeSheaf T) (E' : FiniteLocallyFreeSheaf T')
    (e : (FiniteLocallyFreeSheaf.pullback g).obj E ≅ E') :
    (dualPullbackIsoOfIso g E E' e).hom =
      eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj g E.dual).symm ≫
        (FiniteLocallyFreeSheaf.pullbackDualIso g E).hom.hom ≫
        (MonoidalClosed.pre e.inv.hom).app (𝟙_ T'.Modules) := by
  rfl

/-- The hom of `dualPullbackIsoOfIso` as the composite of the pullback-object identification,
the dual pullback comparison and the dual of the inverse comparison, viewed in modules. -/
theorem dualPullbackIsoOfIso_hom_map {T' T : Scheme.{u}} (g : T' ⟶ T)
    (E : FiniteLocallyFreeSheaf T) (E' : FiniteLocallyFreeSheaf T')
    (e : (FiniteLocallyFreeSheaf.pullback g).obj E ≅ E') :
    (dualPullbackIsoOfIso g E E' e).hom =
      eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj g E.dual).symm ≫
        (Scheme.Modules.isFiniteLocallyFree T').ι.map
          ((FiniteLocallyFreeSheaf.pullbackDualIso g E).hom ≫
            FiniteLocallyFreeSheaf.dualFunctor.map e.inv.op) := by
  rfl

end HodgeAtoms.Stack
