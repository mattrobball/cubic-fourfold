module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.scalar_section_on_test
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.scalar_section_restriction_comparison_public.scalarSectionRestrictionIso

@[expose] public noncomputable section

open CategoryTheory Limits Bicategory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack CategoricalPullback
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Cones

universe u

set_option quotPrecheck false
local notation "restriction(" F ", " f ")" => ((F).map (f).op.toLoc).toFunctor




/-- For any map of stacks over a scheme, restricting a point and then inserting the
restricted scalar agrees with inserting the scalar and then restricting, by a natural
isomorphism whose `Z`-coordinate is the identity. -/
@[blueprint "scalar_section_restriction_comparison"]
theorem scalarSectionRestrictionComparison {S : Scheme.{u}} (X Z : StackInGroupoids.{u})
    (πZ : StackInGroupoids.Hom Z X) (πX : StackInGroupoids.Hom X (schemeStack S)) :
    ∃ restrictSection : ∀ {T T' : Scheme.{u}} (f : T' ⟶ T) (s : Γ(T, ⊤)),
        restriction(Z.toSchPseudofunctor, f) ⋙ scalarSectionOnTest πZ πX T' (f.appTop s) ≅
          scalarSectionOnTest πZ πX T s ⋙ restriction(actionDomain X Z πZ πX, f),
      ∀ {T T' : Scheme.{u}} (f : T' ⟶ T) (s : Γ(T, ⊤)) (z : Z.toSchPseudofunctor.obj ⟨op T⟩),
        ((restrictSection f s).hom.app z).snd = 𝟙 _ :=
  ⟨scalarSectionRestrictionIso X Z πZ πX, by
    intro T T' f s z
    exact scalarSectionRestrictionIso_hom_snd X Z πZ πX f s z⟩

end HodgeAtoms.Cones
