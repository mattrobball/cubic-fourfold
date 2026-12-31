module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_zariski_presheaf_lift

@[expose] public section

open CategoryTheory AlgebraicGeometry TopologicalSpace
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.SchemeEtaleZariski

universe u

/-- Lift a native Zariski module from `X.Modules` to the lifted Zariski
ringed site. Reindex along `CategoryTheory.AsSmall.equiv`, lift sections
through `ULift`, transport scalar actions along
`ULift.ringEquiv.toRingHom`, and lift restrictions through `ULift.map`;
then sheafify the resulting module presheaf. -/
@[blueprint "native_zariski_module_lift"]
noncomputable def nativeZariskiModuleLift (X : Scheme.{u}) :
    X.Modules ⥤ SheafOfModules.{u + 1}
      (ringCatSheaf (zariskiLiftedCommRingSheaf.{u,u+1} X).1) :=
  nativeZariskiPresheafLift X ⋙ PresheafOfModules.sheafification (𝟙 _)

end HodgeAtoms.SchemeEtaleZariski
