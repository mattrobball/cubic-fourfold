module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.smooth_atlas_module_restriction_public.smoothAtlasDerivedRestriction
public import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.qc_derived_subcategory
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.IsDmSmallQcoh
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.IsDmSmallQcoh.api
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_quotient_derived_pullback_descent_public.smooth_atlas_module_restriction_qcoh
import TauCeti.Algebra.Homology.DerivedCategory.ExactFunctor

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u

attribute [local instance] smallEtaleHasDerivedCategory

/-- Derived restriction along a smooth chart with Deligne–Mumford source
preserves quasi-coherence of all cohomology sheaves. -/
theorem smoothAtlasDerivedRestriction_preserves_isDmSmallQcoh
    {X Z : StackInGroupoids.{u}} (q : StackInGroupoids.Hom X Z)
    (hq : IsRepresentableWith (HoldsViaSome @Smooth) q) (hX : IsDeligneMumford X)
    (E : (chartQcDerivedSubcategory Z.toSchPseudofunctor @Smooth).FullSubcategory) :
    IsDmSmallQcoh hX ((smoothAtlasDerivedRestriction q hq hX).obj E.obj) := by
  apply (isDmSmallQcoh_iff hX _).mpr
  intro i
  let F := (smoothAtlasModuleRestriction q hq hX).choose
  let := HasDerivedCategory.standard
    (SheafOfModules.{u + 1} (chartStructureSheaf Z.toSchPseudofunctor @Smooth))
  have : F.Additive := (smoothAtlasModuleRestriction q hq hX).choose_spec.1
  have : PreservesFiniteLimits F := (smoothAtlasModuleRestriction q hq hX).choose_spec.2.1
  have : PreservesFiniteColimits F := (smoothAtlasModuleRestriction q hq hX).choose_spec.2.2.1
  exact (SheafOfModules.isQuasicoherent
    (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))).prop_of_iso
      ((F.mapDerivedCategoryCompHomologyFunctorIso i).app E.obj).symm
      (smoothAtlasModuleRestriction_preserves_isQuasicoherent q hq hX _ (E.property i))

end HodgeAtoms.Stack
