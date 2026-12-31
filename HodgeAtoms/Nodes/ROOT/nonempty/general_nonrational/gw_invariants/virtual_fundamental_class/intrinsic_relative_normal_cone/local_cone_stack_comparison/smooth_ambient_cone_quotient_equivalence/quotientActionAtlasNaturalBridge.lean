module

public import
        HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientActionAtlasMap
import
        HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientActionAtlas.component.api
import
        HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientActionAtlasGeneric
import
        HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientActionAtlasNaturalCore

import
        HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientActionAtlasNaturalPoint
import
        HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.fibOverMap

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

lemma atlas_natural_bridge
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
    (ρ : ∀ {T T' : Over X} (f : T' ⟶ T) (r : Γ(T.left, ⊤)),
      (Q.map f.op.toLoc).toFunctor ⋙ P T' (f.left.appTop r) ≅
        P T r ⋙ (Q.map f.op.toLoc).toFunctor)
    (e : ∀ {T T' : Over X} (f : T' ⟶ T) (x : Q.obj ⟨op T⟩),
      (Z.toSchPseudofunctor.map f.left.op.toLoc).toFunctor.obj ((F T).obj x) =
        (F T').obj ((Q.map f.op.toLoc).toFunctor.obj x))
    (hPull : ∀ {T T' : Over X} (f : T' ⟶ T) (r : Γ(T.left, ⊤))
    (x : Q.obj ⟨op T⟩),
    Cones.scalarActionPullbackAt q (schemeStackMap (𝟙 X)) B.action
        f.left r (B.restrictSection f.left r) ((F T).obj x) ≫
      (Z.toSchPseudofunctor.map f.left.op.toLoc).toFunctor.map
        ((κ T r).hom.app x) ≫
      eqToHom (e f ((P T r).obj x)) =
    (B.m T'.left (f.left.appTop r)).map (eqToHom (e f x)) ≫
      (κ T' (f.left.appTop r)).hom.app ((Q.map f.op.toLoc).toFunctor.obj x) ≫
      (F T').map ((ρ f r).hom.app x))
    {T T' : Over X}
    (f : T' ⟶ T) (r : Γ(T.left, ⊤)) (z : (schemeStack H).toSchPseudofunctor.obj ⟨op T.left⟩)
    (step : ∀ (α : ∀ z : Z.toSchPseudofunctor.obj ⟨op T.left⟩,
        (B.m T'.left (f.left.appTop r)).obj ((Z.toSchPseudofunctor.map f.left.op.toLoc).toFunctor.obj z) ⟶
          (Z.toSchPseudofunctor.map f.left.op.toLoc).toFunctor.obj ((B.m T.left r).obj z))
      (β : (A.m T'.left (f.left.appTop r)).obj
        (((schemeStack H).toSchPseudofunctor.map f.left.op.toLoc).toFunctor.obj z) ⟶
        ((schemeStack H).toSchPseudofunctor.map f.left.op.toLoc).toFunctor.obj ((A.m T.left r).obj z)),
      (∀ (x : Q.obj ⟨op T⟩), α ((F T).obj x) ≫ (Z.toSchPseudofunctor.map f.left.op.toLoc).toFunctor.map
        ((κ T r).hom.app x) ≫ eqToHom (e f ((P T r).obj x)) = (B.m T'.left (f.left.appTop r)).map
        (eqToHom (e f x)) ≫ (κ T' (f.left.appTop r)).hom.app ((Q.map f.op.toLoc).toFunctor.obj x) ≫ (F
        T').map ((ρ f r).hom.app x)) →
      (θ T'.left (f.left.appTop r)).hom.app (((schemeStack H).toSchPseudofunctor.map
        f.left.op.toLoc).toFunctor.obj z) ≫ (B.m T'.left (f.left.appTop r)).map ((φ.naturality
        f.left.op.toLoc).hom.toNatTrans.app z) ≫ α ((φ.app ⟨op T.left⟩).toFunctor.obj z) = (φ.app ⟨op
        T'.left⟩).toFunctor.map (β) ≫ (φ.naturality f.left.op.toLoc).hom.toNatTrans.app ((A.m T.left
        r).obj z) ≫ ((Z.toSchPseudofunctor.map f.left.op.toLoc).toFunctor).map ((θ T.left r).hom.app z))
        :
    (θ T'.left (f.left.appTop r)).hom.app
          (((schemeStack H).toSchPseudofunctor.map f.left.op.toLoc).toFunctor.obj
            z) ≫
        (B.m T'.left (f.left.appTop r)).map
          ((φ.naturality f.left.op.toLoc).hom.toNatTrans.app z) ≫
        Cones.scalarActionPullbackAt q (schemeStackMap (𝟙 X)) B.action
          f.left r (B.restrictSection f.left r)
          ((φ.app ⟨op T.left⟩).toFunctor.obj z) =
      (φ.app ⟨op T'.left⟩).toFunctor.map
        (Cones.scalarActionPullbackAt (schemeStackMap π) (schemeStackMap (𝟙 X))
          A.action f.left r (A.restrictSection f.left r)
          z) ≫
      (φ.naturality f.left.op.toLoc).hom.toNatTrans.app
        ((A.m T.left r).obj z) ≫
      ((Z.toSchPseudofunctor.map f.left.op.toLoc).toFunctor).map
        ((θ T.left r).hom.app z) := by
  exact step (Cones.scalarActionPullbackAt q (schemeStackMap (𝟙 X)) B.action f.left r (B.restrictSection
        f.left r)) (Cones.scalarActionPullbackAt (schemeStackMap π) (schemeStackMap (𝟙 X)) A.action
        f.left r (A.restrictSection f.left r) z) (hPull f r)

end ConeQuotientSetup

end HodgeAtoms.Stack.SmoothAmbientConeQuotient
