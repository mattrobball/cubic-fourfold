module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientActionStructure

public noncomputable section

open CategoryTheory Bicategory AlgebraicGeometry Limits Opposite MonoidalCategory
open TauCeti.AlgebraicGeometry HodgeAtoms.Cones
open scoped Bicategory Pseudofunctor.StrongTrans AlgebraicGeometry

namespace HodgeAtoms.Stack.SmoothAmbientConeQuotient

attribute [local instance] CategoryTheory.uliftCategory

namespace ConeQuotientSetup

attribute [local instance] instLocalSmallBridge

variable {X : Scheme.{0}} (S : ConeQuotientSetup X)

/-- Restriction along a map of tests over `X` of an included fibre morphism. -/
lemma pull_map_fibOver {T T' : Over X} (f : T' ⟶ T) {x y : S.Q.obj ⟨op T⟩} (u : x ⟶ y) :
    (S.Z.X.toSchPseudofunctor.map f.left.op.toLoc).toFunctor.map ((S.fibFunctor T).map u) =
      eqToHom (S.pull_obj_fibOver f x) ≫
        (S.fibFunctor T').map ((S.Q.map f.op.toLoc).toFunctor.map u) ≫
        eqToHom (S.pull_obj_fibOver f y).symm := by
  obtain ⟨U', ⟨⟨⟩⟩, g'⟩ := T'
  obtain ⟨fL, ⟨⟨⟨⟩⟩⟩, hf⟩ := f
  change U' ⟶ X at g'
  change U' ⟶ T.left at fL
  obtain rfl : fL ≫ T.hom = g' := hf.trans (Category.comp_id _)
  exact S.pull_map_fibFunctor fL T.hom u

end ConeQuotientSetup

end HodgeAtoms.Stack.SmoothAmbientConeQuotient

end
