module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientComparisonSliceLift.api
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientComparisonSliceLift.api
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientComparisonShrink
import all HodgeAtoms.Nodes.«def».stack_layer.pseudofunctor_shrink_homs.shrink_map
import all HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientZeroSection
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientZeroSection
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.schemeStackSection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientActionAtlasMap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.zeroPush.transport.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.zeroPush.fibre.api

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.zeroPush

public noncomputable section

open CategoryTheory Bicategory AlgebraicGeometry Opposite
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension.SliceExtension
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack.SmoothAmbientConeQuotient.ConeQuotientComparison

variable {X : Scheme.{0}} {S' S : ConeQuotientSetup X} (D : ConeQuotientComparison S' S)

attribute [local instance] CategoryTheory.uliftCategory ConeQuotientSetup.Q_locallySmall

/-- Component of the zero comparison on a scheme point. -/
def G_phi_zeroPoint {B : Scheme.{0}} (a : B ⟶ X) :
    ((S'.zeroSectionTrans ≫ D.G_phi).app ⟨op B⟩).toFunctor.obj
        (show (schemeStack X).toSchPseudofunctor.obj ⟨op B⟩ from ⟨⟨a⟩⟩) ≅
      (S.zeroSectionTrans.app ⟨op B⟩).toFunctor.obj ⟨⟨a⟩⟩ :=
  (S.fibFunctor (Over.mk a)).mapIso (D.zeroPushIso (Over.mk a))

lemma G_phi_zero_comp {B B' : Scheme.{0}} (t : B' ⟶ B) (a : B ⟶ X) :
    let T := Over.mk a
    let U := Over.mk (t ≫ a)
    let i : U ⟶ T := Over.homMk t rfl
    ((S'.zeroSectionTrans ≫ D.G_phi).naturality t.op.toLoc).hom.toNatTrans.app ⟨⟨a⟩⟩ =
      eqToHom (by rfl) ≫ (S.fibFunctor U).map ((D.F.app ⟨op U⟩).toFunctor.map (S'.zeroQuotObjPullIso i).inv) ≫
      (S.fibFunctor U).map ((D.F.naturality i.op.toLoc).hom.toNatTrans.app (S'.zeroQuotObj T)) ≫ eqToHom (by rfl) := by
  intro T U i
  have drop {C : Type 1} [Category.{0} C] {x y : C} (u v : x ⟶ y) (p : x = x) (q : y = y)
      (e : u = eqToHom p ≫ v ≫ eqToHom q) : u = v := by simpa using e
  have h₁ :
      (D.G_phi.app ⟨op B'⟩).toFunctor.map
        ((S'.zeroSectionTrans.naturality t.op.toLoc).hom.toNatTrans.app ⟨⟨a⟩⟩) =
      (S.fibFunctor U).map ((D.F.app ⟨op U⟩).toFunctor.map (S'.zeroQuotObjPullIso i).inv) :=
    (congrArg (D.G_phi.app ⟨op B'⟩).toFunctor.map
      (Category.comp_id ((S'.fibFunctor U).map (S'.zeroQuotObjPullIso i).inv))).trans
        (drop _ _ _ _ (D.G_phi_map_fibFunctor (t ≫ a) (S'.zeroQuotObjPullIso i).inv))
  have h₂ :
      (D.G_phi.naturality t.op.toLoc).hom.toNatTrans.app
        ((S'.zeroSectionTrans.app ⟨op B⟩).toFunctor.obj ⟨⟨a⟩⟩) =
        (S.fibFunctor U).map ((D.F.naturality i.op.toLoc).hom.toNatTrans.app (S'.zeroQuotObj T)) :=
    drop _ _ _ _ (D.G_phiPsi_mk t a (S'.zeroQuotObj T))
  have hc := (Pseudofunctor.StrongTrans.comp_naturality_hom_app S'.zeroSectionTrans D.G_phi
    t.op.toLoc ⟨⟨a⟩⟩)
  have hn := congrArg₂ (· ≫ ·) h₁ h₂
  have hm := hc.trans hn
  have addId {C : Type 1} [Category.{0} C] {x y z : C} {u : x ⟶ z} {v : x ⟶ y} {w : y ⟶ z}
      (e : u = v ≫ w) : u = 𝟙 x ≫ v ≫ w ≫ 𝟙 z := by simp only [Category.id_comp, Category.comp_id, e]
  exact addId hm

lemma G_phi_zero_square {B B' : Scheme.{0}} (t : B' ⟶ B) (a : B ⟶ X) :
    (D.G_phi_zeroPoint (t ≫ a)).hom ≫
      (S.zeroSectionTrans.naturality t.op.toLoc).hom.toNatTrans.app ⟨⟨a⟩⟩ =
    ((S'.zeroSectionTrans ≫ D.G_phi).naturality t.op.toLoc).hom.toNatTrans.app ⟨⟨a⟩⟩ ≫
      (S.Z.X.toSchPseudofunctor.map t.op.toLoc).toFunctor.map (D.G_phi_zeroPoint a).hom := by
  let T := Over.mk a
  let U := Over.mk (t ≫ a)
  let i : U ⟶ T := Over.homMk t rfl
  have zero_nat : (S.zeroSectionTrans.naturality t.op.toLoc).hom.toNatTrans.app ⟨⟨a⟩⟩ =
      (S.fibFunctor U).map (S.zeroQuotObjPullIso i).inv :=
    Category.comp_id ((S.fibFunctor U).map (S.zeroQuotObjPullIso i).inv)
  have pull : (S.Z.X.toSchPseudofunctor.map t.op.toLoc).toFunctor.map (D.G_phi_zeroPoint a).hom =
      (S.fibFunctor U).map ((S.Q.map i.op.toLoc).toFunctor.map (D.zeroPushIso T).hom) :=
    (S.pull_map_fibFunctor t a (D.zeroPushIso T).hom).trans
      ((Category.id_comp _).trans (Category.comp_id _))
  have h := congrArg (S.fibFunctor U).map (D.zeroPushIso_restrict i)
  simp only [Functor.map_comp] at h
  have drop {C : Type 1} [Category.{0} C] {x y z : C} (u : x ⟶ z) (v : x ⟶ y) (w : y ⟶ z)
      (p : x = x) (q : z = z) (e : u = eqToHom p ≫ v ≫ w ≫ eqToHom q) : u = v ≫ w := by simpa using e
  have rhs := congrArg₂ (· ≫ ·) (drop _ _ _ _ _ (D.G_phi_zero_comp t a)) pull
  have lhs := congrArg ((D.G_phi_zeroPoint (t ≫ a)).hom ≫ ·) zero_nat
  have part := h.trans ((Category.assoc _ _ _).symm.trans rhs.symm)
  have allEq := lhs.trans part
  with_reducible_and_instances exact allEq

/-- The comparison of quotient stacks preserves the zero section. -/
def G_phi_zeroMod : S'.zeroSectionTrans ≫ D.G_phi ≅ S.zeroSectionTrans := by
  refine ConeQuotientSetup.transIsoOfPoints (Y := X) (G := S.Z.X.toSchPseudofunctor)
    (S'.zeroSectionTrans ≫ D.G_phi) S.zeroSectionTrans
    (@G_phi_zeroPoint X S' S D) ?_
  with_reducible_and_instances exact @G_phi_zero_square X S' S D

end HodgeAtoms.Stack.SmoothAmbientConeQuotient.ConeQuotientComparison
