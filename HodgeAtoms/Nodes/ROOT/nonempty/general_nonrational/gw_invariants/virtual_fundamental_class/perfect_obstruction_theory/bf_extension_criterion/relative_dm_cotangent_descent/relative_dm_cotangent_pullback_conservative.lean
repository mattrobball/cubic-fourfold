module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_module_pullback_conservative
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_derived_reduction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.stack_identity_representable
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_descent_object
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback_public.ringedToposTotalLeftPullback
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Biproducts

@[expose] public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory Bicategory TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

local notation "EtaleRing" X:max =>
  ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X))

set_option hygiene false in
set_option quotPrecheck false in
/-- The structure ring of the total small étale site of the Čech presentation of an atlas. -/
local notation "CechRing" X:max hX:max a:max =>
  ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf
    (strictifyRepresentedDiagram
      (relativeCechDiagram.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme.{u})
        (𝟙 (StackInGroupoids.toSchPseudofunctor X)) (SmoothAtlas.map a))
      (fun n => (relativeCechAlgebraicSpaceModels (IsDeligneMumford.isAlgebraicStack hX)
        (𝟙 (StackInGroupoids.toSchPseudofunctor X)) (stackIdentity_isRepresentable X) a n).1.1)
      (fun n => (relativeCechAlgebraicSpaceModels (IsDeligneMumford.isAlgebraicStack hX)
        (𝟙 (StackInGroupoids.toSchPseudofunctor X)) (stackIdentity_isRepresentable X) a n).1.2)))

/-- The total left derived pullback along the augmentation of the Cech presentation of a
smooth surjective atlas of a Deligne–Mumford stack reflects isomorphisms. -/
@[blueprint "relative_dm_cotangent_pullback_conservative"]
theorem relativeDmCotangentPullback_reflectsIsomorphisms
    {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X) (a : SmoothAtlas X.toSchPseudofunctor)
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (EtaleRing X))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (CechRing X hX a))] :
    (Sheaf.ringedToposTotalLeftPullback _ _
      (relativeCotangentAugmentation hX.isAlgebraicStack (𝟙 X.toSchPseudofunctor)
        (stackIdentity_isRepresentable X) a hX)).ReflectsIsomorphisms := by
  have hAdd : (Sheaf.modulePullback _ _
      (relativeCotangentAugmentation hX.isAlgebraicStack (𝟙 X.toSchPseudofunctor)
        (stackIdentity_isRepresentable X) a hX)).Additive :=
    Classical.choose (Sheaf.modulePullback_preserves_kflat_and_quasi_iso _ _
      (relativeCotangentAugmentation hX.isAlgebraicStack (𝟙 X.toSchPseudofunctor)
        (stackIdentity_isRepresentable X) a hX))
  letI := hAdd
  exact relativeDmCotangent_derived_reduction.{u + 1} _ _ _
    (fun P Q hP hQ _ _ f hf =>
      relativeDmCotangentModulePullback_reflectsQuasiIso hX a P Q hP hQ f hf)

end HodgeAtoms.Stack
