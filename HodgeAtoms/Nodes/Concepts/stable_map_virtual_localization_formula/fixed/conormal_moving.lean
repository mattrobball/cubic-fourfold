module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.fixed.moving_linearization
public import HodgeAtoms.Nodes.Concepts.equivariant_fixed_component_data_public.fixedInclusion
public import HodgeAtoms.Nodes.Concepts.equivariant_fixed_component_data_public.fixedStack_isDM
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors.api
public import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.strict.restrict_group
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_differential
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.component_conormal

/-!
# The conormal sheaf of a fixed component is the moving part of the differentials
-/

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms.EquivariantFixedComponentData

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false

variable {k : Type} [Field k] {r : ℕ} (D : EquivariantFixedComponentData k r)

local notation "WTor" => splitTorusOver (Spec (CommRingCat.of k)) (ULift.{0} (Fin r))

/-- The conormal differential of a connected component of the fixed stack identifies the conormal
sheaf with the moving part of the restricted differentials, for the action of the split torus of
rank `r` through its coordinates. -/
theorem exists_conormal_moving :
    let ρ := (splitTorusOverSpecIso k (ULift.{0} (Fin r))).hom
    let A := D.space.action.restrictGroup (yonedaGrp.map D.isogeny)
    let F := D.inclusion.stack
    ∀ (hi : Stack.IsClosedImmersion D.fixedInclusion.left)
      (hGX : IsDeligneMumford (groupSchemeActionProduct (WTor).X D.space.toStackOver).X) e' vertical',
      (coherentFixedConormalDifferential (X := D.space.stack) (F := F)
        (A.restrictGroup (yonedaGrp.map ρ))
        (restrictTrivialEquivariant ρ F D.space.stack A D.inclusion.equivariant)
        D.fixedInclusion e' vertical' hi D.fixedStack_isDM.1 D.space.isDM.1
        (groupSchemeActionProduct_isDeligneMumford WTor D.fixedStack D.fixedStack_isDM.1) hGX
        (groupSchemeActionTriple_isDeligneMumford WTor D.fixedStack D.fixedStack_isDM.1)).IsMoving
          r := by
  intro ρ A F hi hGX e' vertical'
  exact (EquivariantConormalDifferentialData.isMoving_iff r _).mpr
    (D.conormal_moving_of_equivariant
      (restrictTrivialEquivariant ρ F D.space.stack A D.inclusion.equivariant) hi
      (groupSchemeActionProduct_isDeligneMumford WTor D.fixedStack D.fixedStack_isDM.1) hGX
      (groupSchemeActionTriple_isDeligneMumford WTor D.fixedStack D.fixedStack_isDM.1) e' vertical')

end HodgeAtoms.EquivariantFixedComponentData
