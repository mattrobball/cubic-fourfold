module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientActionAssocMk
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientActionMap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientActionIsos
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientZeroSection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_pointed_action_pullback_public.pullbackStackOver
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_pointed_action_pullback_public.pullbackStackOver.api
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.isoP
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.isoP.api
import HodgeAtoms.Nodes.«def».stack_layer.pseudofunctor_shrink_homs.api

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

variable {X : Scheme.{0}} (S : ConeQuotientSetup X)

private def quotientAssocObj (T : Scheme.{0}) (r t : Γ(T, ⊤))
    (a : S.Z.X.toSchPseudofunctor.obj ⟨op T⟩) :
    (scalarSectionOnTest S.Z.toBase (schemeStackMap (𝟙 X)) T (r * t) ⋙
      (S.actionTrans.app ⟨op T⟩).toFunctor).obj a ≅ (scalarSectionOnTest S.Z.toBase (schemeStackMap (𝟙 X)) T r ⋙
      (S.actionTrans.app ⟨op T⟩).toFunctor).obj ((scalarSectionOnTest S.Z.toBase (schemeStackMap (𝟙 X)) T t ⋙
      (S.actionTrans.app ⟨op T⟩).toFunctor).obj a) :=
  S.liftFromFibreT (T := T) (fun a => (scalarSectionOnTest S.Z.toBase (schemeStackMap (𝟙 X)) T (r * t) ⋙
      (S.actionTrans.app ⟨op T⟩).toFunctor).obj a ≅ (scalarSectionOnTest S.Z.toBase (schemeStackMap (𝟙 X)) T r ⋙
      (S.actionTrans.app ⟨op T⟩).toFunctor).obj ((scalarSectionOnTest S.Z.toBase (schemeStackMap (𝟙 X)) T t ⋙
      (S.actionTrans.app ⟨op T⟩).toFunctor).obj a))
    (fun g x => S.quotientAssocMk T (r * t) r t g (S.scaleQMulIso (Over.mk g) r t) x) a

private lemma quotientAssocObj_hom_mk (T : Scheme.{0}) (r t : Γ(T, ⊤)) (g : T ⟶ X) (x : S.Q.obj ⟨op (Over.mk g)⟩) :
    (S.quotientAssocObj T r t ((S.fibT T g).obj x)).hom =
      (S.quotientAssocMk T (r * t) r t g (S.scaleQMulIso (Over.mk g) r t) x).hom :=
  congrArg Iso.hom (S.liftFromFibreT_mk _ _ g x)

private lemma quotientAssocObj_nat (T : Scheme.{0}) (r t : Γ(T, ⊤))
    {a b : S.Z.X.toSchPseudofunctor.obj ⟨op T⟩} (φ : a ⟶ b) :
    (scalarSectionOnTest S.Z.toBase (schemeStackMap (𝟙 X)) T (r * t) ⋙
      (S.actionTrans.app ⟨op T⟩).toFunctor).map φ ≫ (S.quotientAssocObj T r t b).hom =
      (S.quotientAssocObj T r t a).hom ≫ (scalarSectionOnTest S.Z.toBase (schemeStackMap (𝟙 X)) T r ⋙
      (S.actionTrans.app ⟨op T⟩).toFunctor).map ((scalarSectionOnTest S.Z.toBase (schemeStackMap (𝟙 X)) T t ⋙
      (S.actionTrans.app ⟨op T⟩).toFunctor).map φ) := by
  obtain ⟨g₁, x₁, rfl⟩ := S.fibT_exists a
  obtain ⟨g₂, x₂, rfl⟩ := S.fibT_exists b
  obtain rfl := S.fibT_hom_base φ
  obtain ⟨u, rfl⟩ := S.fibT_map_surj φ
  rw [S.quotientAssocObj_hom_mk, S.quotientAssocObj_hom_mk]
  exact S.quotientAssocMk_natural T (r * t) r t g₁ (S.scaleQMulIso (Over.mk g₁) r t) u

/-- Acting by `r * t` is acting by `t` then by `r`, on the quotient stack. -/
def quotientAssocIso (T : Scheme.{0}) (r t : Γ(T, ⊤)) :
    (scalarSectionOnTest S.Z.toBase (schemeStackMap (𝟙 X)) T (r * t) ⋙
      (S.actionTrans.app ⟨op T⟩).toFunctor) ≅ (scalarSectionOnTest S.Z.toBase (schemeStackMap (𝟙 X)) T t ⋙
      (S.actionTrans.app ⟨op T⟩).toFunctor) ⋙ (scalarSectionOnTest S.Z.toBase (schemeStackMap (𝟙 X)) T r ⋙
      (S.actionTrans.app ⟨op T⟩).toFunctor) :=
  natIsoOfNested (scalarSectionOnTest S.Z.toBase (schemeStackMap (𝟙 X)) T (r * t) ⋙
      (S.actionTrans.app ⟨op T⟩).toFunctor) (scalarSectionOnTest S.Z.toBase (schemeStackMap (𝟙 X)) T t ⋙
      (S.actionTrans.app ⟨op T⟩).toFunctor) (scalarSectionOnTest S.Z.toBase (schemeStackMap (𝟙 X)) T r ⋙
      (S.actionTrans.app ⟨op T⟩).toFunctor) (S.quotientAssocObj T r t) (fun φ => S.quotientAssocObj_nat T r t φ)

lemma quotientAssocIso_hom_app_mk (T : Scheme.{0}) (r t : Γ(T, ⊤)) (g : T ⟶ X)
    (x : S.Q.obj ⟨op (Over.mk g)⟩) :
    (S.quotientAssocIso T r t).hom.app ((S.fibT T g).obj x) =
      (S.quotientAssocMk T (r * t) r t g (S.scaleQMulIso (Over.mk g) r t) x).hom ≫
        (compObjIso (scalarSectionOnTest S.Z.toBase (schemeStackMap (𝟙 X)) T t ⋙
      (S.actionTrans.app ⟨op T⟩).toFunctor)
        (scalarSectionOnTest S.Z.toBase (schemeStackMap (𝟙 X)) T r ⋙
      (S.actionTrans.app ⟨op T⟩).toFunctor) ((S.fibT T g).obj x)).hom := by
  exact (natIsoOfNested_hom_app' _ _ _ (S.quotientAssocObj T r t)
    (fun φ => S.quotientAssocObj_nat T r t φ) _).trans
    (congrArg (· ≫ _) (S.quotientAssocObj_hom_mk T r t g x))

/-- `quotientAssocIso_hom_app_mk` with the composite written out. -/
lemma quotientAssocIso_hom_app_mk_eq (T : Scheme.{0}) (r t : Γ(T, ⊤)) (g : T ⟶ X)
    (x : S.Q.obj ⟨op (Over.mk g)⟩) :
    (S.quotientAssocIso T r t).hom.app ((S.fibT T g).obj x) =
      (S.scalarIsoT T (r * t) g x).hom ≫
        (S.fibT T g).map (nestedApp (P := S.scaleQ (Over.mk g) (r * t : Γ(T, ⊤))) (S.scaleQMulIso (Over.mk g) r t) x).hom ≫
        (S.scalarIsoT T r g ((S.scaleQ (Over.mk g) t).obj x)).inv ≫
        (scalarSectionOnTest S.Z.toBase (schemeStackMap (𝟙 X)) T r ⋙
      (S.actionTrans.app ⟨op T⟩).toFunctor).map (S.scalarIsoT T t g x).inv ≫
        (compObjIso (scalarSectionOnTest S.Z.toBase (schemeStackMap (𝟙 X)) T t ⋙
      (S.actionTrans.app ⟨op T⟩).toFunctor)
        (scalarSectionOnTest S.Z.toBase (schemeStackMap (𝟙 X)) T r ⋙
      (S.actionTrans.app ⟨op T⟩).toFunctor) ((S.fibT T g).obj x)).hom :=
  eq_comp_of_eq_chain4 _ _ _ _ (S.quotientAssocIso_hom_app_mk T r t g x)
    (S.quotientAssocMk_hom_eq T (r * t) r t g (S.scaleQMulIso (Over.mk g) r t) x)

end ConeQuotientSetup

end HodgeAtoms.Stack.SmoothAmbientConeQuotient
