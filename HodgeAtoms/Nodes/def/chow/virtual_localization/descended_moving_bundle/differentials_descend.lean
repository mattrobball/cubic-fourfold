module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.fixed.degree_zero_compat
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_equivariant_inclusion_public.underlyingInclusion
import HodgeAtoms.Nodes.Concepts.dm_cotangent_action_square_isos
import HodgeAtoms.Nodes.Concepts.dm_cotangent_torus_linearization_laws.linearization_triangle
import HodgeAtoms.Nodes.Concepts.dm_cotangent_action_descent.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.differentials_descend_truncated
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_presentation_public.ofSmoothAtlas

public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open CategoryTheory.Pseudofunctor
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms

universe u

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false

local notation "OnBase" X:max => StackOver.ofSlice (X).val (X).property.1 (X).property.2
local notation "Pt[" k "]" => Spec (CommRingCat.of k)
local notation "Base[" k "]" => (⟨schemeStack Pt[k], 𝟙 (schemeStack Pt[k]).toSchPseudofunctor⟩ :
  StackOver Pt[k])

/-- The truncated obstruction theory followed by the map to the differentials of `X` is compatible
with the descent isomorphism of the obstruction complex. -/
theorem TorusObstructionFixedData.differentialsDescend {k : Type u} [Field k]
    (D : TorusObstructionFixedData k) :
    DifferentialsDescend D.space.isDM.1
      (groupSchemeActionProduct_isDeligneMumford D.torus.val D.space.toStackOver D.space.isDM.1)
      (groupSchemeActionProduct_isDeligneMumford D.torus.val Base[k]
        (schemeStack_isDeligneMumford Pt[k]))
      (groupSchemeActionProjectionPseudofunctor D.torus.val.X D.space.toStackOver) D.action.smul
      D.space.toStackOver.toBase D.structureMap.onProduct
      (D.theory.phi ≫ (existsUnique_dmTruncation_desc (dmCotangentToDifferentials
        (X := D.space.toStackOver) D.space.isDM.1 D.theory.presentation)).exists.choose)
      D.theory.descent.descentIso := by
  let hTX := groupSchemeActionProduct_isDeligneMumford D.torus.val D.space.toStackOver
    D.space.isDM.1
  let hS := schemeStack_isDeligneMumford Pt[k]
  let hTS := groupSchemeActionProduct_isDeligneMumford D.torus.val Base[k] hS
  let B : RelativeDmCotangentPresentation D.structureMap.onProduct :=
    RelativeDmCotangentPresentation.ofSmoothAtlas hTX hTS.isAlgebraicStack
      hTS.isAlgebraicStack.nonempty_smoothAtlas.some
  obtain ⟨hp, ha⟩ := dmCotangentActionSquareIsos D.structureMap D.space.isDM.1
    hS.isAlgebraicStack hTX hTS.isAlgebraicStack D.theory.presentation B D.flat
  exact DifferentialsDescend.of_truncated_cotangent D.space.toStackOver D.space.isDM.1
    hTX hTS D.structureMap.onProduct _ _ _ _ _ _ D.theory.presentation B hp ha
    D.theory.phi
    (dmCotangentActionDescent D.structureMap D.space.isDM.1 hS.isAlgebraicStack
      hTX hTS.isAlgebraicStack D.theory.presentation B D.flat
      (groupSchemeActionTriple_isDeligneMumford D.torus.val D.space.toStackOver
        D.space.isDM.1)).descentIso.hom
    (by
      rw [dmCotangentActionDescent_descentIso D.structureMap D.space.isDM.1
        hS.isAlgebraicStack hTX hTS.isAlgebraicStack D.theory.presentation B D.flat
        (groupSchemeActionTriple_isDeligneMumford D.torus.val D.space.toStackOver
          D.space.isDM.1)]
      exact dmCotangentTorusLinearization_hom_comp D.structureMap D.space.isDM.1
        hS.isAlgebraicStack hTX hTS.isAlgebraicStack D.theory.presentation B D.flat)
    D.theory.descent.descentIso (D.theory.equivariant B)

end HodgeAtoms
