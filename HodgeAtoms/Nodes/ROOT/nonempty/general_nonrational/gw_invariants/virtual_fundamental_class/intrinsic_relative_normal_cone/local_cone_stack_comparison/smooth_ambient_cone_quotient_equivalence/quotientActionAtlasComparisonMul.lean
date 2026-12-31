module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientActionAtlasMap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientActionAtlasComparisonPull.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientActionClauses

public noncomputable section

open CategoryTheory Bicategory AlgebraicGeometry Opposite
open HodgeAtoms.Cones
open scoped AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension.SliceExtension
open scoped Bicategory Pseudofunctor.StrongTrans

open CategoryTheory Limits MonoidalCategory Bicategory
open TauCeti.AlgebraicGeometry CategoricalPullback
namespace HodgeAtoms.Stack.SmoothAmbientConeQuotient

attribute [local instance] CategoryTheory.uliftCategory

namespace ConeQuotientSetup

attribute [local instance] instLocalSmallBridge

variable {X : Scheme.{0}} (S : ConeQuotientSetup X)

lemma atlas_mul_comparison_of
    (Z : StackInGroupoids.{0})
    (q : Z.toSchPseudofunctor ⟶ (schemeStack X).toSchPseudofunctor)
    (Q : LocallyDiscrete (Over X)ᵒᵖ ⥤ᵖ Cat.{1, 1})
    (F : ∀ T : Over X, Q.obj ⟨op T⟩ ⥤ Z.toSchPseudofunctor.obj ⟨op T.left⟩)
    (P : ∀ (T : Over X), Γ(T.left, ⊤) → Q.obj ⟨op T⟩ ⥤ Q.obj ⟨op T⟩)
    (μ : ∀ (T : Over X) (r t : Γ(T.left, ⊤)), P T (r * t) ≅ P T t ⋙ P T r)
    (B : PointedContractingA1Action (schemeStack X) Z q (schemeStackMap (𝟙 X)))
    (κ : ∀ (T : Over X) (r : Γ(T.left, ⊤)),
      F T ⋙ B.m T.left r ≅ P T r ⋙ F T)
    (κ₀ : ∀ (T : Over X) (r : Γ(T.left, ⊤)),
      F T ⋙ (scalarSectionOnTest q (schemeStackMap (𝟙 X)) T.left r ⋙
        (B.action.app ⟨op T.left⟩).toFunctor) ≅ P T r ⋙ F T)
    (hκ : κ = κ₀)
    (T : Over X) (r t : Γ(T.left, ⊤)) (x : Q.obj ⟨op T⟩)
    (h :
    (B.assocIso T.left r t).hom.app ((F T).obj x) ≫
        (scalarSectionOnTest q (schemeStackMap (𝟙 X)) T.left r ⋙
      (B.action.app ⟨op T.left⟩).toFunctor).map ((κ₀ T t).hom.app x) ≫
        (κ₀ T r).hom.app ((P T t).obj x) =
      (κ₀ T (r * t)).hom.app x ≫
        (F T).map ((μ T r t).hom.app x)) :
    (B.assocIso T.left r t).hom.app ((F T).obj x) ≫
        (B.m T.left r).map ((κ T t).hom.app x) ≫
        (κ T r).hom.app ((P T t).obj x) =
      (κ T (r * t)).hom.app x ≫
        (F T).map ((μ T r t).hom.app x) := by
  subst κ
  exact h

lemma atlas_mul_comparison (T : Over X) (r t : Γ(T.left, ⊤)) (x : S.Q.obj ⟨op T⟩) :
    (S.quotientAction.assocIso T.left r t).hom.app ((S.fibFunctor T).obj x) ≫
        (S.quotientAction.m T.left r).map ((S.compareM T t).hom.app x) ≫
        (S.compareM T r).hom.app ((S.scaleQ T t).obj x) =
      (S.compareM T (r * t)).hom.app x ≫
        (S.fibFunctor T).map ((S.scaleQMulIso T r t).hom.app x) :=
  atlas_mul_comparison_of S.Z.X S.Z.toBase S.Q S.fibFunctor S.scaleQ
    S.scaleQMulIso S.quotientAction S.compareM S.quotientCompare S.compareM_eq_family
    T r t x (S.quotientAction_assocIso_app T r t x)

end ConeQuotientSetup

end HodgeAtoms.Stack.SmoothAmbientConeQuotient
