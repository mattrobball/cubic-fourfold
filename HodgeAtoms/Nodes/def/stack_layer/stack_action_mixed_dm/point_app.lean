module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

/-! # Points under a morphism of scheme stacks -/

public section

open CategoryTheory Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms.Stack

attribute [local instance] CategoryTheory.uliftCategory

/-- A morphism from a scheme stack to a scheme stack moves points by composition. -/
@[blueprint "scheme_stack_hom_app_point"]
theorem schemeStack_hom_app_point {T Y U : Scheme.{u}}
    (s : (schemeStack T).toSchPseudofunctor ⟶ (schemeStack Y).toSchPseudofunctor) (p : U ⟶ T) :
    (show ULift.{u + 1} (Discrete (U ⟶ Y)) from (s.app ⟨op U⟩).toFunctor.obj
        (show ULift.{u + 1} (Discrete (U ⟶ T)) from ⟨⟨p⟩⟩)).down.as =
      p ≫ (show ULift.{u + 1} (Discrete (T ⟶ Y)) from (s.app ⟨op T⟩).toFunctor.obj
        (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩)).down.as := by
  have h := (Cat.Hom.toNatIso (s.naturality p.op.toLoc)).app
    (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩)
  have h' := Discrete.eq_of_hom h.hom
  change (show ULift.{u + 1} (Discrete (U ⟶ Y)) from (s.app ⟨op U⟩).toFunctor.obj
    (show ULift.{u + 1} (Discrete (U ⟶ T)) from ⟨⟨p ≫ 𝟙 T⟩⟩)).down.as = _ at h'
  rw [Category.comp_id] at h'
  exact h'

end HodgeAtoms.Stack
