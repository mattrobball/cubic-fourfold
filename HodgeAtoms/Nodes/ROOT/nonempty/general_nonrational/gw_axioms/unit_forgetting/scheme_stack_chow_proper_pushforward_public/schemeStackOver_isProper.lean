module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.smooth_artin_stack_definition
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
public import Mathlib.AlgebraicGeometry.Artinian
public import Mathlib.AlgebraicGeometry.QuasiAffine

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- A scheme proper over a quasi-compact, quasi-separated base is proper as a stack over it. -/
theorem schemeStackOver_isProper {B : Scheme.{u}} [CompactSpace B] [QuasiSeparatedSpace B]
    (U : Over B) [IsProper U.hom] :
    dmFiniteTypeProperStacks.IsProperStack
      (⟨schemeStack U.left, schemeStackMap U.hom⟩ : StackOver B) := by
  let A : Over (AlgSpace.ofScheme.obj B) := Over.mk (AlgSpace.ofScheme.map U.hom)
  change dmFiniteTypeProperStacks.IsProperStack (StackOver.ofAlgSpace A)
  have hProper : IsProperHom A.hom.hom := by
    change IsProperHom (yoneda.map U.hom)
    obtain ⟨_, _, _, _, _, _, _, _, agrees⟩ := scheme_agreement U.hom
    exact agrees.mpr inferInstance
  exact ((algebraic_space_agreement A).2.2.2.2 inferInstance inferInstance).mpr hProper


end HodgeAtoms.Stack
