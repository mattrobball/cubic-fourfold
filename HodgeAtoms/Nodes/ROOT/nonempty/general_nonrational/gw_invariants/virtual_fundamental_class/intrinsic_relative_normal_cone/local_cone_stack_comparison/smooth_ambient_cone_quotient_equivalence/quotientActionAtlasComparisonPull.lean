module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientActionAtlasMap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientActionAtlasComparisonPull.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientActionRestrict

public noncomputable section

open CategoryTheory Bicategory AlgebraicGeometry Limits Opposite MonoidalCategory
open TauCeti.AlgebraicGeometry HodgeAtoms.Cones
open scoped Bicategory Pseudofunctor.StrongTrans AlgebraicGeometry

namespace HodgeAtoms.Stack.SmoothAmbientConeQuotient

attribute [local instance] CategoryTheory.uliftCategory

namespace ConeQuotientSetup

attribute [local instance] instLocalSmallBridge

variable {X : Scheme.{0}} (S : ConeQuotientSetup X)

lemma atlas_pull_comparison_of
    (Z : StackInGroupoids.{0})
    (q : Z.toSchPseudofunctor ⟶ (schemeStack X).toSchPseudofunctor)
    (Q : LocallyDiscrete (Over X)ᵒᵖ ⥤ᵖ Cat.{1, 1})
    (F : ∀ T : Over X, Q.obj ⟨op T⟩ ⥤ Z.toSchPseudofunctor.obj ⟨op T.left⟩)
    (P : ∀ (T : Over X), Γ(T.left, ⊤) → Q.obj ⟨op T⟩ ⥤ Q.obj ⟨op T⟩)
    (ρ : ∀ {T T' : Over X} (f : T' ⟶ T) (r : Γ(T.left, ⊤)),
      (Q.map f.op.toLoc).toFunctor ⋙ P T' (f.left.appTop r) ≅
        P T r ⋙ (Q.map f.op.toLoc).toFunctor)
    (e : ∀ {T T' : Over X} (f : T' ⟶ T) (x : Q.obj ⟨op T⟩),
      (Z.toSchPseudofunctor.map f.left.op.toLoc).toFunctor.obj ((F T).obj x) =
        (F T').obj ((Q.map f.op.toLoc).toFunctor.obj x))
    (B : PointedContractingA1Action (schemeStack X) Z q (schemeStackMap (𝟙 X)))
    (κ : ∀ (T : Over X) (r : Γ(T.left, ⊤)),
      F T ⋙ B.m T.left r ≅ P T r ⋙ F T)
    (κ₀ : ∀ (T : Over X) (r : Γ(T.left, ⊤)),
      F T ⋙ (scalarSectionOnTest q (schemeStackMap (𝟙 X)) T.left r ⋙
        (B.action.app ⟨op T.left⟩).toFunctor) ≅ P T r ⋙ F T)
    (hκ : κ = κ₀)
    {T T' : Over X} (f : T' ⟶ T) (r : Γ(T.left, ⊤)) (x : Q.obj ⟨op T⟩)
    (h :
      Cones.scalarActionPullbackAt q (schemeStackMap (𝟙 X)) B.action
          f.left r (B.restrictSection f.left r) ((F T).obj x) ≫
        (Z.toSchPseudofunctor.map f.left.op.toLoc).toFunctor.map
          ((κ₀ T r).hom.app x) ≫
        eqToHom (e f ((P T r).obj x)) =
      (scalarSectionOnTest q (schemeStackMap (𝟙 X)) T'.left (f.left.appTop r) ⋙
        (B.action.app ⟨op T'.left⟩).toFunctor).map (eqToHom (e f x)) ≫
        (κ₀ T' (f.left.appTop r)).hom.app ((Q.map f.op.toLoc).toFunctor.obj x) ≫
        (F T').map ((ρ f r).hom.app x)) :
    Cones.scalarActionPullbackAt q (schemeStackMap (𝟙 X)) B.action
        f.left r (B.restrictSection f.left r) ((F T).obj x) ≫
      (Z.toSchPseudofunctor.map f.left.op.toLoc).toFunctor.map
        ((κ T r).hom.app x) ≫
      eqToHom (e f ((P T r).obj x)) =
    (B.m T'.left (f.left.appTop r)).map (eqToHom (e f x)) ≫
      (κ T' (f.left.appTop r)).hom.app ((Q.map f.op.toLoc).toFunctor.obj x) ≫
      (F T').map ((ρ f r).hom.app x) := by
  subst κ
  exact h

lemma atlas_pull_comparison {T T' : Over X} (f : T' ⟶ T) (r : Γ(T.left, ⊤))
    (x : S.Q.obj ⟨op T⟩) :
    Cones.scalarActionPullbackAt S.Z.toBase (schemeStackMap (𝟙 X)) S.quotientAction.action
        f.left r (S.quotientAction.restrictSection f.left r) ((S.fibFunctor T).obj x) ≫
      (S.Z.X.toSchPseudofunctor.map f.left.op.toLoc).toFunctor.map
        ((S.compareM T r).hom.app x) ≫
      eqToHom (S.pull_obj_fibOver f ((S.scaleQ T r).obj x)) =
    (S.quotientAction.m T'.left (f.left.appTop r)).map (eqToHom (S.pull_obj_fibOver f x)) ≫
      (S.compareM T' (f.left.appTop r)).hom.app ((S.Q.map f.op.toLoc).toFunctor.obj x) ≫
      (S.fibFunctor T').map ((S.scaleQRestrictIso f r).hom.app x) :=
  atlas_pull_comparison_of S.Z.X S.Z.toBase S.Q S.fibFunctor S.scaleQ
    (@scaleQRestrictIso X S) (@pull_obj_fibOver X S) S.quotientAction
    S.compareM S.quotientCompare S.compareM_eq_family f r x
    (S.quotientAction_restrict_app f r x)

end ConeQuotientSetup

end HodgeAtoms.Stack.SmoothAmbientConeQuotient
