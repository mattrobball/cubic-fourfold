module
import HodgeAtoms.Nodes.Concepts.coherent_action_realization.api

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardLinear
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.conormalChangePushforward
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.selectedPushforwardStackCoherence
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.quotient_transport_public.conormalQuotientTransitionModel
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardTransposedPushSections
import HodgeAtoms.Nodes.«def».stack_layer.cogrothendieck_precomp.api

import StacksFrontier.CategoryTheory.Bicategory.CoGrothendieckInverseImage

public noncomputable section
open CategoryTheory AlgebraicGeometry Opposite Limits MonoidalCategory Bicategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open Pseudofunctor.CoGrothendieck (map)
open scoped Pseudofunctor.StrongTrans MonObj CartesianMonoidalCategory
namespace HodgeAtoms.Stack.CotangentLocal

attribute [-instance] CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_type_max


set_option backward.isDefEq.respectTransparency false
theorem conormalPointBaseNaturality {U : Scheme.{0}}
    {E H : QuasicoherentSheaf U} {d : E ⟶ H}
    {D : Type 1} [SmallCategory D] {J : GrothendieckTopology D}
    {ad : Arrow (Sheaf J AddCommGrpCat.{1})} {tests : D ⥤ Over U}
    {G : (conormalTranslationQuotient d).X.toSchPseudofunctor.CoGrothendieck ⥤
      (abelianQuotientStack J ad.left ad.right ad.hom).CoGrothendieck}
    (m : conormalQuotientPointModel d ad tests G)
    {x y : (conormalTranslationQuotient d).X.toSchPseudofunctor.CoGrothendieck}
    (f : x ⟶ y) :
    letI := conormalTranslationGrpObjAdapter H
    letI := conormalTranslationAction d
    (tests.map (G.map f).base).left ≫ (m.base.inv.app y).left ≫ eqToHom y.fiber.2 =
      ((m.base.inv.app x).left ≫ eqToHom x.fiber.2) ≫ f.base := by
  letI := conormalTranslationGrpObjAdapter H
  letI := conormalTranslationAction d
  have h : (tests.map (G.map f).base).left ≫ (m.base.inv.app y).left =
      (m.base.inv.app x).left ≫ ((conormalQuotientTotal d).map f).base.left :=
    congrArg Over.Hom.left (m.base.inv.naturality f)
  have h' : eqToHom x.fiber.2.symm ≫ ((conormalQuotientTotal d).map f).base.left ≫
      eqToHom y.fiber.2 = f.base :=
    sliceExtensionTotalComparison_map_base_left
      (quotientSlice ((relativeSpecSymmetricAlgebraAddGrp U).obj (op H)).X
        ((relativeSpecSymmetricAlgebraAddGrp U).obj (op E)).X) f
  rw [← Category.assoc, h, Category.assoc, ← h']
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

theorem transposedSectionHEq {U : Scheme.{0}} {E H : QuasicoherentSheaf U} {d : E ⟶ H}
    {D : Type 1} [SmallCategory D] {J : GrothendieckTopology D}
    {ad : Arrow (Sheaf J AddCommGrpCat.{1})} {tests : D ⥤ Over U}
    {G : (conormalTranslationQuotient d).X.toSchPseudofunctor.CoGrothendieck ⥤
      (abelianQuotientStack J ad.left ad.right ad.hom).CoGrothendieck}
    (m : conormalQuotientPointModel d ad tests G)
    (x : (conormalTranslationQuotient d).X.toSchPseudofunctor.CoGrothendieck)
    {T : D} {a b : T ⟶ (G.obj x).base} (hab : a = b) :
    letI := conormalTranslationGrpObjAdapter H
    letI := conormalTranslationAction d
    ∀ (p : (Over.post tests ⋙ Over.map (m.base.inv.app x)).obj (Over.mk a) ⟶
          Over.mk ((conormalQuotientTotal d).obj x).fiber.π)
      (q : (Over.post tests ⋙ Over.map (m.base.inv.app x)).obj (Over.mk b) ⟶
          Over.mk ((conormalQuotientTotal d).obj x).fiber.π),
      p.left.left = q.left.left →
      HEq ((m.sections x).hom.app (op (Over.mk a)) (ULift.up p))
          ((m.sections x).hom.app (op (Over.mk b)) (ULift.up q)) := by
  subst b
  intro p q h
  have e : p = q := Over.OverMorphism.ext (Over.OverMorphism.ext h)
  cases e
  rfl

end HodgeAtoms.Stack.CotangentLocal
