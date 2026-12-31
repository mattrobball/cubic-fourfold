module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.stack_identity_representable
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_descent_object
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_etale_augmentation
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_hom_is_etale
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.dm_etale_pullback_application.etale_slice_ringed_topos_equivalence.etale_slice_sieve_mem_of_point_surj
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_augmentation_lift_cover
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent

public section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
  CategoryTheory.Pseudofunctor
  TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

/-- Étale-local lifts of a cover of the total Čech étale site to members of the
cover: after refining the small étale site of `X`, every chart lifts to the
smooth atlas and then, through the degree-zero part of the given cover, to a
member of that cover. -/
@[blueprint "cech_augmentation_lift_cover"]
theorem cechAugmentation_liftCover
    {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X) (a : SmoothAtlas X.toSchPseudofunctor)
    (L : Type (u + 1)) (Y : L → SimplicialSpaceEtaleSite
      (strictifyRepresentedDiagram
        (relativeCechDiagram.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme.{u})
          (𝟙 X.toSchPseudofunctor) a.map)
        (fun n => (relativeCechAlgebraicSpaceModels hX.isAlgebraicStack
          (𝟙 X.toSchPseudofunctor) (stackIdentity_isRepresentable X) a n).1.1)
        (fun n => (relativeCechAlgebraicSpaceModels hX.isAlgebraicStack
          (𝟙 X.toSchPseudofunctor) (stackIdentity_isRepresentable X) a n).1.2)))
    (hY : (SimplicialSpaceEtaleSite.topology _).CoversTop Y) :
    ∃ (I : Type (u + 1)) (U : I → AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
      (_ : (etaleTopology X.toSchPseudofunctor).CoversTop U) (j : I → L)
      (s : ∀ i, (U i).V ⟶ (Y (j i)).obj.left),
      ∀ i, Nonempty ((HodgeAtoms.Stack.ofPresheafHom (s i).hom ≫
        relativeCechEtaleObjectAugmentation hX.isAlgebraicStack
          (𝟙 X.toSchPseudofunctor) (stackIdentity_isRepresentable X) a (Y (j i))) ≅
        (U i).v) :=
  relativeCechAugmentation_liftCover hX.isAlgebraicStack (𝟙 X.toSchPseudofunctor)
    (stackIdentity_isRepresentable X) a hX L Y hY

end HodgeAtoms.Stack
