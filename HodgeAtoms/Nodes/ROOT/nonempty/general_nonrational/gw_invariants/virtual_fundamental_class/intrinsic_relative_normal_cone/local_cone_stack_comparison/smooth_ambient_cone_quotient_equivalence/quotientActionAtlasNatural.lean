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

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.equivariant_morphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientActionAtlasNaturalBridge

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

lemma atlas_natural
    (U : Over X) (Z : StackInGroupoids.{0})
    (q : Z.toSchPseudofunctor ⟶ (schemeStack X).toSchPseudofunctor)
    (Q : LocallyDiscrete (Over X)ᵒᵖ ⥤ᵖ Cat.{1, 1})
    (F : ∀ T : Over X, Q.obj ⟨op T⟩ ⥤ Z.toSchPseudofunctor.obj ⟨op T.left⟩)
    (P : ∀ (T : Over X), Γ(T.left, ⊤) → Q.obj ⟨op T⟩ ⥤ Q.obj ⟨op T⟩)
    (φ : (schemeStack U.left).toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
    (A : PointedContractingA1Action (schemeStack X) (schemeStack U.left)
      (schemeStackMap U.hom) (schemeStackMap (𝟙 X)))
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
    (step : ∀ {T T' : Over X} (f : T' ⟶ T) (r : Γ(T.left, ⊤)) (cOver : T ⟶ U)
      (α : ∀ y₀ : Z.toSchPseudofunctor.obj ⟨op T.left⟩,
        (B.m T'.left (f.left.appTop r)).obj ((Z.toSchPseudofunctor.map f.left.op.toLoc).toFunctor.obj y₀) ⟶
          (Z.toSchPseudofunctor.map f.left.op.toLoc).toFunctor.obj ((B.m T.left r).obj y₀))
      (β : (A.m T'.left (f.left.appTop r)).obj
        (((schemeStack U.left).toSchPseudofunctor.map f.left.op.toLoc).toFunctor.obj ⟨⟨cOver.left⟩⟩) ⟶
        ((schemeStack U.left).toSchPseudofunctor.map f.left.op.toLoc).toFunctor.obj ((A.m T.left r).obj ⟨⟨cOver.left⟩⟩)),
      (∀ (x : Q.obj ⟨op T⟩), α ((F T).obj x) ≫ (Z.toSchPseudofunctor.map f.left.op.toLoc).toFunctor.map
        ((κ T r).hom.app x) ≫ eqToHom (e f ((P T r).obj x)) = (B.m T'.left (f.left.appTop r)).map
        (eqToHom (e f x)) ≫ (κ T' (f.left.appTop r)).hom.app ((Q.map f.op.toLoc).toFunctor.obj x) ≫ (F
        T').map ((ρ f r).hom.app x)) →
      (θ T'.left (f.left.appTop r)).hom.app (((schemeStack U.left).toSchPseudofunctor.map
        f.left.op.toLoc).toFunctor.obj ⟨⟨cOver.left⟩⟩) ≫ (B.m T'.left (f.left.appTop r)).map ((φ.naturality
        f.left.op.toLoc).hom.toNatTrans.app ⟨⟨cOver.left⟩⟩) ≫ α ((φ.app ⟨op T.left⟩).toFunctor.obj ⟨⟨cOver.left⟩⟩) = (φ.app ⟨op
        T'.left⟩).toFunctor.map (β) ≫ (φ.naturality f.left.op.toLoc).hom.toNatTrans.app ((A.m T.left
        r).obj ⟨⟨cOver.left⟩⟩) ≫ ((Z.toSchPseudofunctor.map f.left.op.toLoc).toFunctor).map ((θ T.left r).hom.app ⟨⟨cOver.left⟩⟩))
    {T T' : Scheme.{0}} (f : T' ⟶ T) (r : Γ(T, ⊤))
    (z : (schemeStack U.left).toSchPseudofunctor.obj ⟨op T⟩) :
    (θ T' (f.appTop r)).hom.app
          (((schemeStack U.left).toSchPseudofunctor.map f.op.toLoc).toFunctor.obj
            z) ≫
        (B.m T' (f.appTop r)).map
          ((φ.naturality f.op.toLoc).hom.toNatTrans.app z) ≫
        Cones.scalarActionPullbackAt q (schemeStackMap (𝟙 X)) B.action
          f r (B.restrictSection f r)
          ((φ.app ⟨op T⟩).toFunctor.obj z) =
      (φ.app ⟨op T'⟩).toFunctor.map
        (Cones.scalarActionPullbackAt (schemeStackMap U.hom) (schemeStackMap (𝟙 X))
          A.action f r (A.restrictSection f r)
          z) ≫
      (φ.naturality f.op.toLoc).hom.toNatTrans.app
        ((A.m T r).obj z) ≫
      ((Z.toSchPseudofunctor.map f.op.toLoc).toFunctor).map
        ((θ T r).hom.app z) := by
  rcases z with ⟨⟨c⟩⟩
  let V : Over X := Over.mk (c ≫ U.hom)
  let V' : Over X := Over.mk ((f ≫ c) ≫ U.hom)
  let g : V' ⟶ V := Over.homMk f (Category.assoc f c U.hom).symm
  let d : V ⟶ U := Over.homMk c rfl
  exact atlas_natural_bridge U.left U.hom Z q Q F P φ A B κ θ ρ e hPull g r ⟨⟨c⟩⟩ (step g r d)

/-- Assemble the four diagrams proved over the base into an equivariant map. -/
def atlasEquivariantOfLaws
    (U : Over X) (Z : StackInGroupoids.{0})
    (q : Z.toSchPseudofunctor ⟶ (schemeStack X).toSchPseudofunctor)
    (Q : LocallyDiscrete (Over X)ᵒᵖ ⥤ᵖ Cat.{1, 1})
    (F : ∀ T : Over X, Q.obj ⟨op T⟩ ⥤ Z.toSchPseudofunctor.obj ⟨op T.left⟩)
    (P : ∀ (T : Over X), Γ(T.left, ⊤) → Q.obj ⟨op T⟩ ⥤ Q.obj ⟨op T⟩)
    (φ : (schemeStack U.left).toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
    (A : PointedContractingA1Action (schemeStack X) (schemeStack U.left)
      (schemeStackMap U.hom) (schemeStackMap (𝟙 X)))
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
    (step : ∀ {T T' : Over X} (f : T' ⟶ T) (r : Γ(T.left, ⊤)) (cOver : T ⟶ U)
      (α : ∀ y₀ : Z.toSchPseudofunctor.obj ⟨op T.left⟩,
        (B.m T'.left (f.left.appTop r)).obj ((Z.toSchPseudofunctor.map f.left.op.toLoc).toFunctor.obj y₀) ⟶
          (Z.toSchPseudofunctor.map f.left.op.toLoc).toFunctor.obj ((B.m T.left r).obj y₀))
      (β : (A.m T'.left (f.left.appTop r)).obj
        (((schemeStack U.left).toSchPseudofunctor.map f.left.op.toLoc).toFunctor.obj ⟨⟨cOver.left⟩⟩) ⟶
        ((schemeStack U.left).toSchPseudofunctor.map f.left.op.toLoc).toFunctor.obj ((A.m T.left r).obj ⟨⟨cOver.left⟩⟩)),
      (∀ (x : Q.obj ⟨op T⟩), α ((F T).obj x) ≫ (Z.toSchPseudofunctor.map f.left.op.toLoc).toFunctor.map
        ((κ T r).hom.app x) ≫ eqToHom (e f ((P T r).obj x)) = (B.m T'.left (f.left.appTop r)).map
        (eqToHom (e f x)) ≫ (κ T' (f.left.appTop r)).hom.app ((Q.map f.op.toLoc).toFunctor.obj x) ≫ (F
        T').map ((ρ f r).hom.app x)) →
      (θ T'.left (f.left.appTop r)).hom.app (((schemeStack U.left).toSchPseudofunctor.map
        f.left.op.toLoc).toFunctor.obj ⟨⟨cOver.left⟩⟩) ≫ (B.m T'.left (f.left.appTop r)).map ((φ.naturality
        f.left.op.toLoc).hom.toNatTrans.app ⟨⟨cOver.left⟩⟩) ≫ α ((φ.app ⟨op T.left⟩).toFunctor.obj ⟨⟨cOver.left⟩⟩) = (φ.app ⟨op
        T'.left⟩).toFunctor.map (β) ≫ (φ.naturality f.left.op.toLoc).hom.toNatTrans.app ((A.m T.left
        r).obj ⟨⟨cOver.left⟩⟩) ≫ ((Z.toSchPseudofunctor.map f.left.op.toLoc).toFunctor).map ((θ T.left r).hom.app ⟨⟨cOver.left⟩⟩))
    (ω : φ ≫ q ≅ schemeStackMap U.hom)
    (W : A.zeroSection ≫ φ ≅ B.zeroSection)
    (hUnit : ∀ (T : Over X) (cOver : T ⟶ U),
    (φ.app ⟨op T.left⟩).toFunctor.map
          ((A.unitIso T.left).hom.app ⟨⟨cOver.left⟩⟩) ≫
        (θ T.left 1).hom.app ⟨⟨cOver.left⟩⟩ =
      (B.unitIso T.left).hom.app
        ((φ.app ⟨op T.left⟩).toFunctor.obj ⟨⟨cOver.left⟩⟩))
    (hZero : ∀ (T : Over X) (cOver : T ⟶ U),
    (φ.app ⟨op T.left⟩).toFunctor.map
          ((A.zeroIso T.left).hom.app ⟨⟨cOver.left⟩⟩) ≫
        (W.hom.as.app ⟨op T.left⟩).toNatTrans.app
          (((schemeStackMap U.hom).app ⟨op T.left⟩).toFunctor.obj ⟨⟨cOver.left⟩⟩) =
      (θ T.left 0).hom.app ⟨⟨cOver.left⟩⟩ ≫
        (B.zeroIso T.left).hom.app
          ((φ.app ⟨op T.left⟩).toFunctor.obj ⟨⟨cOver.left⟩⟩) ≫
        (B.zeroSection.app ⟨op T.left⟩).toFunctor.map
          ((ω.hom.as.app ⟨op T.left⟩).toNatTrans.app ⟨⟨cOver.left⟩⟩))
    (hAssoc : ∀ (T : Over X) (r t : Γ(T.left, ⊤)) (cOver : T ⟶ U),
    (θ T.left (r * t)).hom.app ⟨⟨cOver.left⟩⟩ ≫
        (B.assocIso T.left r t).hom.app
          ((φ.app ⟨op T.left⟩).toFunctor.obj ⟨⟨cOver.left⟩⟩) =
      (φ.app ⟨op T.left⟩).toFunctor.map
          ((A.assocIso T.left r t).hom.app ⟨⟨cOver.left⟩⟩) ≫
        (θ T.left r).hom.app ((A.m T.left t).obj ⟨⟨cOver.left⟩⟩) ≫
        (B.m T.left r).map ((θ T.left t).hom.app ⟨⟨cOver.left⟩⟩)) :
    { E : EquivariantMorphism A B // E.φ = φ } :=
  ⟨{ φ := φ
     overX := ω
     zeroMod := W
     actMod := θ
     actMod_natural := atlas_natural U Z q Q F P φ A B κ θ ρ e hPull step
     respectUnit := by
       rintro T ⟨⟨c⟩⟩
       exact hUnit (Over.mk (c ≫ U.hom)) (Over.homMk c rfl)
     respectZero := by
       rintro T ⟨⟨c⟩⟩
       exact hZero (Over.mk (c ≫ U.hom)) (Over.homMk c rfl)
     respectAssoc := by
       rintro T r t ⟨⟨c⟩⟩
       exact hAssoc (Over.mk (c ≫ U.hom)) r t (Over.homMk c rfl) }, rfl⟩

end ConeQuotientSetup

end HodgeAtoms.Stack.SmoothAmbientConeQuotient
