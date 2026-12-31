module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf1.total_stack_is_stack
import HodgeAtoms.Nodes.«def».stack_layer.discrete_is_stack
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.homOfEq
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.total_stack_presheaf_map_public.totalStackPresheafLift
public import TauCeti.AlgebraicGeometry.Stack.StackInGroupoids
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The total stack of the section sheaf, with projection and its natural zero
morphism, on an arbitrary base stack in groupoids. -/
@[blueprint "cartesian_bundle_section_stack"]
def cartesianBundleSectionStack (X : StackInGroupoids.{u})
    (M : Sheaf ((Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor).restrictedTopology
      Scheme.fppfTopology) AddCommGrpCat.{u}) :
    Σ V : StackInGroupoids.{u}, StackInGroupoids.Hom V X × StackInGroupoids.Hom X V := by
  let F := M.obj ⋙ CategoryTheory.forget AddCommGrpCat
  let T := CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} F
  let π := Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor
  have hF : Presieve.IsSheaf (π.restrictedTopology Scheme.fppfTopology) F :=
    (isSheaf_iff_isSheaf_of_type _ _).mp
      (Presheaf.isSheaf_comp_of_isSheaf _ _ _ M.property)
  have ht := totalStack_isStack Scheme.fppfTopology X.toSchPseudofunctor T X.isGroupoid
    (fun x => isGroupoid F x) X.isStack
    (presheafPseudofunctor_isStack _ F
      (Presieve.isSheaf_of_le F (π.inducedTopology_le_restrictedTopology (K := Scheme.fppfTopology)) hF))
  let V : StackInGroupoids.{u} := ⟨totalStack T, ht.1, ht.2⟩
  let idX := 𝟙 X.toSchPseudofunctor
  let z := totalStackPresheafLift idX F
    (fun y => (0 : M.obj.obj (op ((map idX).obj y))))
    (fun f => (map_zero (M.obj.map ((map idX).map f).op).hom).symm)
  exact ⟨V, totalStackProj T, z⟩

end HodgeAtoms.Stack
