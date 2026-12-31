module

public import
        HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientActionAtlasMap
import
        HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientActionAtlas.component.api
import
        HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientActionAtlasGeneric
import
        HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientActionAtlasAssocCore


public noncomputable section

open CategoryTheory Bicategory AlgebraicGeometry Limits Opposite MonoidalCategory
open TauCeti.AlgebraicGeometry HodgeAtoms.Cones CategoricalPullback
open CategoryTheory.Pseudofunctor.CoGrothendieck
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension.SliceExtension
open scoped Bicategory Pseudofunctor.StrongTrans AlgebraicGeometry

namespace HodgeAtoms.Stack.SmoothAmbientConeQuotient


attribute [local instance] CategoryTheory.uliftCategory

namespace ConeQuotientSetup

attribute [local instance] instLocalSmallBridge

variable {X : Scheme.{0}}

lemma atlas_assoc_bridge
    (H : Scheme.{0}) (π : H ⟶ X) (Z : StackInGroupoids.{0})
    (q : Z.toSchPseudofunctor ⟶ (schemeStack X).toSchPseudofunctor)
    (Q : LocallyDiscrete (Over X)ᵒᵖ ⥤ᵖ Cat.{1, 1})
    (F : ∀ T : Over X, Q.obj ⟨op T⟩ ⥤ Z.toSchPseudofunctor.obj ⟨op T.left⟩)
    (P : ∀ (T : Over X), Γ(T.left, ⊤) → Q.obj ⟨op T⟩ ⥤ Q.obj ⟨op T⟩)
    (φ : (schemeStack H).toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
    (A : PointedContractingA1Action (schemeStack X) (schemeStack H)
      (schemeStackMap π) (schemeStackMap (𝟙 X)))
    (B : PointedContractingA1Action (schemeStack X) Z q (schemeStackMap (𝟙 X)))
    (κ : ∀ (T : Over X) (r : Γ(T.left, ⊤)),
      F T ⋙ B.m T.left r ≅ P T r ⋙ F T)
    (θ : ∀ (T : Scheme.{0}) (r : Γ(T, ⊤)),
      A.m T r ⋙ (φ.app ⟨op T⟩).toFunctor ≅
        (φ.app ⟨op T⟩).toFunctor ⋙ B.m T r)
    (μ : ∀ (T : Over X) (r t : Γ(T.left, ⊤)), P T (r * t) ≅ P T t ⋙ P T r)
    (hMul : ∀ (T : Over X) (r t : Γ(T.left, ⊤)) (x : Q.obj ⟨op T⟩),
    (B.assocIso T.left r t).hom.app ((F T).obj x) ≫
        (B.m T.left r).map ((κ T t).hom.app x) ≫
        (κ T r).hom.app ((P T t).obj x) =
      (κ T (r * t)).hom.app x ≫
        (F T).map ((μ T r t).hom.app x))
    (T : Over X) (r t : Γ(T.left, ⊤)) (z : (schemeStack H).toSchPseudofunctor.obj ⟨op T.left⟩)
    (step : ∀ (α : B.m T.left (r * t) ⟶ B.m T.left t ⋙ B.m T.left r)
      (β : A.m T.left (r * t) ⟶ A.m T.left t ⋙ A.m T.left r),
      (∀ (x : Q.obj ⟨op T⟩), α.app ((F T).obj x) ≫ (B.m T.left r).map ((κ T t).hom.app x) ≫ (κ T
        r).hom.app ((P T t).obj x) = (κ T (r * t)).hom.app x ≫ (F T).map ((μ T r t).hom.app x)) →
      (θ T.left (r * t)).hom.app z ≫ α.app ((φ.app ⟨op T.left⟩).toFunctor.obj z) = (φ.app ⟨op
        T.left⟩).toFunctor.map (β.app z) ≫ (θ T.left r).hom.app ((A.m T.left t).obj z) ≫ (B.m T.left
        r).map ((θ T.left t).hom.app z)) :
    (θ T.left (r * t)).hom.app z ≫
        (B.assocIso T.left r t).hom.app
          ((φ.app ⟨op T.left⟩).toFunctor.obj z) =
      (φ.app ⟨op T.left⟩).toFunctor.map
          ((A.assocIso T.left r t).hom.app z) ≫
        (θ T.left r).hom.app ((A.m T.left t).obj z) ≫
        (B.m T.left r).map ((θ T.left t).hom.app z) := by
  exact step ((B.assocIso T.left r t).hom) ((A.assocIso T.left r t).hom) (hMul T r t)

end ConeQuotientSetup

end HodgeAtoms.Stack.SmoothAmbientConeQuotient
