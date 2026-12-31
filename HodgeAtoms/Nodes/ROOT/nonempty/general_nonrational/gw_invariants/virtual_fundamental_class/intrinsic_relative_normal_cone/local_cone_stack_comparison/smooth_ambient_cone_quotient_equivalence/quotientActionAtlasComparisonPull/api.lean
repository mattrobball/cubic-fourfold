module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientActionAtlasMap
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientActionAtlasMap
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientActionStructure
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientActionRestrict

public noncomputable section

open CategoryTheory Bicategory AlgebraicGeometry Limits Opposite MonoidalCategory
open TauCeti.AlgebraicGeometry HodgeAtoms.Cones
open scoped Bicategory Pseudofunctor.StrongTrans AlgebraicGeometry

namespace HodgeAtoms.Stack.SmoothAmbientConeQuotient

namespace ConeQuotientSetup

variable {X : Scheme.{0}} (S : ConeQuotientSetup X)

/-- The scalar comparison written with `quotientAction.m` is the quotient comparison. -/
lemma compareM_eq_family : S.compareM = S.quotientCompare := by
  rfl

/-- Acting through the quotient action is acting through its raw scalar action. -/
lemma quotientAction_m (T : Scheme.{0}) (r : Γ(T, ⊤)) :
    S.quotientAction.m T r =
      scalarSectionOnTest S.Z.toBase (schemeStackMap (𝟙 X)) T r ⋙
        (S.quotientAction.action.app ⟨op T⟩).toFunctor := by
  rw [ConeQuotientSetup.quotientAction]
  rfl

/-- The scalar comparison on an included object is the quotient comparison there. -/
lemma compareM_hom_app (T : Over X) (r : Γ(T.left, ⊤)) (x : S.Q.obj ⟨op T⟩) :
    (S.compareM T r).hom.app x = (S.quotientCompare T r).hom.app x := by
  rfl

/-- The quotient scalar action on a morphism is the raw scalar action on it. -/
lemma quotientAction_m_map (T : Scheme.{0}) (r : Γ(T, ⊤))
    {a b : S.Z.X.toSchPseudofunctor.obj ⟨op T⟩} (u : a ⟶ b) :
    (S.quotientAction.m T r).map u =
      (scalarSectionOnTest S.Z.toBase (schemeStackMap (𝟙 X)) T r ⋙
        (S.quotientAction.action.app ⟨op T⟩).toFunctor).map u := by
  rfl

end ConeQuotientSetup

end HodgeAtoms.Stack.SmoothAmbientConeQuotient

