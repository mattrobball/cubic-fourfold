module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stack_tautological_line_subbundle
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_action_unit.projective_bundle_map_comp_pullback_universe
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_action_unit.projective_bundle_map_congr_pullback_universe

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.scheme_tautological_pullback_coherence

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite

namespace HodgeAtoms.Stack

universe u

/-- Defining property of `schemeTautologicalO1BaseChange`. -/
theorem schemeTautologicalO1BaseChange_spec
    {T' T : Scheme.{u}} (g : T' ⟶ T)
    (D : QuasicoherentSheaf T) (D' : QuasicoherentSheaf T')
    (e : (Scheme.Modules.pullback g).obj D.obj ≅ D'.obj) :
    let f : Scheme.Modules.projectiveBundle (D'.obj : T'.Modules) ⟶
        Scheme.Modules.projectiveBundle (D.obj : T.Modules) :=
      @Scheme.Modules.projectiveBundleMap.{u} T T' g
        D.obj D'.obj D.property D'.property
        e.hom (@IsIso.epi_of_iso _ _ _ _ e.hom (Iso.isIso_hom e))
    let π := Scheme.Modules.projectiveBundleπ (D.obj : T.Modules)
    let π' := Scheme.Modules.projectiveBundleπ (D'.obj : T'.Modules)
    let hsq : f ≫ π = π' ≫ g :=
      (projectiveBundleMap_ofIso_isPullback g D.obj D'.obj e).w
    (Scheme.Modules.pullbackComp π' g).hom.app D.obj ≫
      (Scheme.Modules.pullbackCongr hsq.symm).hom.app D.obj ≫
      (Scheme.Modules.pullbackComp f π).inv.app D.obj ≫
      (Scheme.Modules.pullback f).map (schemeQuasicoherentDegreeOneQuotient D) ≫
      eqToHom (InvertibleSheaf.pullback_obj_obj f (schemeTautologicalO1 D)).symm ≫
      (schemeTautologicalO1BaseChange g D D' e).hom.hom =
    (Scheme.Modules.pullback π').map e.hom ≫ schemeQuasicoherentDegreeOneQuotient D' :=
  (schemeTautologicalO1_quasicoherentBaseChange_exists g D D' e).choose_spec.1


end HodgeAtoms.Stack
