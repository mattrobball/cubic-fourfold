module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.selectedPushforwardStackCoherence
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.selectedPushforwardStackCoherence
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.slice_pushforward
import all HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.slice_pushforward
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.joint_monoidal_assignment.composition_modification
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.joint_monoidal_assignment.identity_modification
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.additive_quotient_pushforward
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_diagram_public.ofArrow
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_diagram_public.quotientPicardRestriction
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_diagram_public.Hom

public noncomputable section

open CategoryTheory Opposite Limits
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe w v u
section
variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) {V : C}
    [∀ X : Over V, HasWeakSheafify ((J.over V).over X) (Type w)]
    [∀ X : Over V, ((J.over V).over X).WEqualsLocallyBijective (Type w)]
    {A B A' B' : Sheaf (J.over V) AddCommGrpCat.{w}} {d : A ⟶ B} {d' : A' ⟶ B'}
    (l : A' ⟶ A) (r : B' ⟶ B) (h : d' ≫ r = l ≫ d)
theorem selectedAssignmentEq :
    ∃ M : QuotientObject.MonoidalStackMorphism (J.over V) A' B' A B d' d
        (Classical.choose (abelianQuotientStack_picardStructure (J.over V) A' B' d'))
        (Classical.choose (abelianQuotientStack_picardStructure (J.over V) A B d))
        (Classical.choose (Classical.choose_spec (abelianQuotientStack_picardStructure (J.over V) A' B' d')))
        (Classical.choose (Classical.choose_spec (abelianQuotientStack_picardStructure (J.over V) A B d))), selectedPushforwardStackCoherence J V d' d l r h = M.trans l r h := by
  refine ⟨(@Classical.choose _ _ (QuotientObject.exists_joint_monoidal_assignment
      (J := J.over V))) d' d, ?_⟩
  rfl

end
end HodgeAtoms.Stack
