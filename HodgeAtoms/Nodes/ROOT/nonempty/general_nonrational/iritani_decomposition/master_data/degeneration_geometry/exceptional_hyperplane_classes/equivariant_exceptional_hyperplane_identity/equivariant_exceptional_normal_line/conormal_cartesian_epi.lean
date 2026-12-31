module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_cartesian_map
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.schemeQuasicoherentDegreeOneQuotient.api
import TauCeti.AlgebraicGeometry.IdealSheaf.Pullback

public section

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits

namespace HodgeAtoms.Stack

universe u

/-- The conormal comparison on a Cartesian square of closed immersions is an
epimorphism: all defining factors are isomorphisms except the pullback along
`i'` of the ideal-sheaf pullback comparison, which is epi. -/
@[blueprint "conormal_cartesian_epi"]
theorem conormalCartesianMap_epi {U U' P P' : Scheme.{u}}
    {i : U ⟶ P} {i' : U' ⟶ P'} {g : U' ⟶ U} {r : P' ⟶ P}
    [IsClosedImmersion i] [IsClosedImmersion i'] (sq : IsPullback i' g r i) :
    Epi (conormalCartesianMap sq) := by
  have : Epi (i.ker.pullbackSheafHom r ≫
      eqToHom (congrArg Scheme.IdealSheafData.sheaf
        (Scheme.IdealSheafData.ker_eq_comap_of_isPullback i sq).symm)) :=
    epi_comp' inferInstance inferInstance
  have : Epi ((Scheme.Modules.pullback i').map (i.ker.pullbackSheafHom r ≫
      eqToHom (congrArg Scheme.IdealSheafData.sheaf
        (Scheme.IdealSheafData.ker_eq_comap_of_isPullback i sq).symm))) :=
    schemeModulesPullback_map_epi i' _
  unfold conormalCartesianMap
  refine epi_comp' ?_ (epi_comp' ?_ (epi_comp' ?_ (epi_comp' ?_ (epi_comp' ?_ ?_))))
  · exact IsIso.epi_of_iso ((Scheme.Modules.pullback g).mapIso
      (Scheme.Hom.conormalObjIsoPullbackKer i)).hom
  · infer_instance
  · infer_instance
  · infer_instance
  · infer_instance
  · exact @IsIso.epi_of_iso _ _ _ _ _
      (Scheme.Hom.conormalObjIsoPullbackKer i').isIso_inv

end HodgeAtoms.Stack
