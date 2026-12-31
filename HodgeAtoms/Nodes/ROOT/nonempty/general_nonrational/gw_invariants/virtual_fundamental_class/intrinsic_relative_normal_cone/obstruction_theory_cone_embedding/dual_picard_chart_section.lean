module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import TauCeti.AlgebraicGeometry.Stack.Yoneda
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.cone_dimension.two_yoneda_schemeStack
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.pt

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false in
/-- A morphism of scheme stacks `h_U ⟶ h_S` is isomorphic to the scheme stack map of a
morphism `U ⟶ S` (Yoneda). -/
theorem exists_schemeStackMap_iso {S U : Scheme.{u}}
    (ψ : (schemeStack U).toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor) :
    ∃ sU : U ⟶ S, Nonempty (ψ ≅ HodgeAtoms.schemeStackMap sU) := by
  let x : (schemeStack S).toSchPseudofunctor.obj (.mk (op U)) :=
    (ψ.app (.mk (op U))).toFunctor.obj ⟨⟨𝟙 U⟩⟩
  let sU : U ⟶ S := x.down.as
  refine ⟨sU, ⟨?_⟩⟩
  have hx : x = (show ULift.{u + 1} (Discrete (U ⟶ S)) from ⟨⟨sU⟩⟩) := by
    apply ULift.ext
    apply Discrete.ext
    rfl
  have hsch :
      ((HodgeAtoms.schemeStackMap sU).app (.mk (op U))).toFunctor.obj ⟨⟨𝟙 U⟩⟩ =
        (show ULift.{u + 1} (Discrete (U ⟶ S)) from ⟨⟨sU⟩⟩) := by
    rw [HodgeAtoms.schemeStackMap_def]
    apply congrArg (fun k : U ⟶ S =>
      (show ULift.{u + 1} (Discrete (U ⟶ S)) from ⟨⟨k⟩⟩))
    exact Category.id_comp sU
  have hα : x = ((HodgeAtoms.schemeStackMap sU).app (.mk (op U))).toFunctor.obj ⟨⟨𝟙 U⟩⟩ :=
    hx.trans hsch.symm
  exact strongTrans_iso_of_schemeStack_id ψ (HodgeAtoms.schemeStackMap sU) (eqToIso hα)

/-- For a stack `X` over a base scheme, a chart morphism `h_U ⟶ X` followed by the structure
morphism is the scheme stack map of a morphism `U ⟶ Base`, up to isomorphism. -/
theorem exists_toBase_section {Base : Scheme.{u}} {X : StackInGroupoids.{u}}
    (πX : X.toSchPseudofunctor ⟶ (schemeStack Base).toSchPseudofunctor)
    {U : Scheme.{u}}
    (u : (schemeStack U).toSchPseudofunctor ⟶ X.toSchPseudofunctor) :
    ∃ sU : U ⟶ Base, Nonempty (u ≫ πX ≅ HodgeAtoms.schemeStackMap sU) :=
  exists_schemeStackMap_iso (u ≫ πX)

end HodgeAtoms.Stack
