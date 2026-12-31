module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_object
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_le
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_qcoh
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_affine_restrictions_public.HasCotangentAffineRestrictions

@[expose] public section

namespace HodgeAtoms.Stack

open TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)

universe u

/-- The descended complex has quasi-coherent, nonpositive cohomology and the full
affine cotangent restrictions. -/
@[blueprint "relative_dm_cotangent_affine"]
theorem relativeDmCotangent_hasAffineRestrictions
    {X S : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X S}
    (A : RelativeDmCotangentPresentation f) (hX : IsDeligneMumford X) (hS : IsAlgebraicStack S)
    [derived : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))] :
    @HasCotangentAffineRestrictions S X f hX derived
      (@RelativeDmCotangentPresentation.cotangentObject X S f hX hS A derived) :=
  ⟨relativeDmCotangent_isLE A hX hS,
    fun i => relativeDmCotangent_cohomology_isQuasicoherent A hX hS i,
    fun V B eV v hv U R eU hU _ a ha g hg =>
      relativeDmCotangent_affineChart_iso A hX hS V B eV v hv U R eU hU a ha g hg⟩

end HodgeAtoms.Stack
