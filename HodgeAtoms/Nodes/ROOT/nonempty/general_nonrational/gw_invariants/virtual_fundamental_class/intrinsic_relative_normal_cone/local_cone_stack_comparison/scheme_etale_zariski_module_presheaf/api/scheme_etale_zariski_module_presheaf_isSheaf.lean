module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.scheme_etale_zariski_module_presheaf

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry TopologicalSpace
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u

/-- The Zariski realization of an étale module sheaf is a sheaf on the original site of opens. -/
@[blueprint "scheme_etale_zariski_module_presheaf_isSheaf"]
theorem schemeEtaleZariskiModulePresheaf_isSheaf {P : Scheme.{u}}
    (M : SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing (schemeStack P).toSchPseudofunctor))) :
    Presheaf.IsSheaf (Opens.grothendieckTopology P)
      (schemeEtaleZariskiModulePresheaf P M).presheaf := by
  let ε := SchemeEtaleZariski.etaleZariskiRingedToposMorphism P
  let e : P.Opens ≌ AsSmall.{u + 1} P.Opens := AsSmall.equiv
  exact e.functor.op_comp_isSheaf_of_isSheaf (Opens.grothendieckTopology P)
    (e.inverse.inducedTopology (Opens.grothendieckTopology P))
    (((Sheaf.moduleDirectImage ε).obj M).val.presheaf)
    (((Sheaf.moduleDirectImage ε).obj M).isSheaf)

end HodgeAtoms.Stack
