module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientActionMap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientZeroSection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_pointed_action_pullback_public.pullbackStackOver
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_pointed_action_pullback_public.pullbackStackOver.api
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.isoP
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.isoP.api
import HodgeAtoms.Nodes.«def».stack_layer.pseudofunctor_shrink_homs.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientActionIsos
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientActionAssoc
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientActionAssocMk
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientActionChain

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

private lemma scaleQ_unit_outer_T (T : Scheme.{0}) (g : T ⟶ X) (s : Γ(T, ⊤))
    (x : S.Q.obj ⟨op (Over.mk g)⟩) :
    (nestedApp (P := S.scaleQ (Over.mk g) ((1 : Γ(T, ⊤)) * s)) (S.scaleQMulIso (Over.mk g) (1 : Γ(T, ⊤)) s) x).hom ≫
      (S.scaleQUnitIso (Over.mk g)).inv.app ((S.scaleQ (Over.mk g) s).obj x) =
      eqToHom (congrArg (fun c : Γ(T, ⊤) => (S.scaleQ (Over.mk g) c).obj x) (one_mul s)) := by
  rw [nestedApp_hom]
  exact S.scaleQ_unit_outer (Over.mk g) s x

private lemma scaleQ_unit_inner_T (T : Scheme.{0}) (g : T ⟶ X) (s : Γ(T, ⊤))
    (x : S.Q.obj ⟨op (Over.mk g)⟩) :
    (nestedApp (P := S.scaleQ (Over.mk g) (s * (1 : Γ(T, ⊤)))) (S.scaleQMulIso (Over.mk g) s (1 : Γ(T, ⊤))) x).hom ≫
      (S.scaleQ (Over.mk g) s).map ((S.scaleQUnitIso (Over.mk g)).inv.app x) =
      eqToHom (congrArg (fun c : Γ(T, ⊤) => (S.scaleQ (Over.mk g) c).obj x) (mul_one s)) := by
  rw [nestedApp_hom]
  exact S.scaleQ_unit_inner (Over.mk g) s x

lemma quotient_coh_unitOuter :
    coherentUnitTriangleOuter (schemeStack X) S.Z.X S.Z.toBase (schemeStackMap (𝟙 X))
      S.actionTrans S.quotientUnitIso S.quotientAssocIso := by
  intro T s z
  obtain ⟨g, x, rfl⟩ := S.fibT_exists z
  exact unitOuter_generic (S.fibT T g) (scalarSectionOnTest S.Z.toBase (schemeStackMap (𝟙 X)) T 1 ⋙
        (S.actionTrans.app ⟨op T⟩).toFunctor) (scalarSectionOnTest S.Z.toBase (schemeStackMap (𝟙 X)) T s ⋙
        (S.actionTrans.app ⟨op T⟩).toFunctor) (scalarSectionOnTest S.Z.toBase (schemeStackMap (𝟙 X)) T (1 * s) ⋙
        (S.actionTrans.app ⟨op T⟩).toFunctor)
    (S.quotientUnitIso T) (S.scaleQ (Over.mk g) (1 : Γ(T, ⊤))) (S.scaleQ (Over.mk g) s)
    (S.scaleQ (Over.mk g) ((1 : Γ(T, ⊤)) * s)) (S.scaleQUnitIso (Over.mk g))
    (S.scalarIsoT T 1 g) (S.scalarIsoT T s g) (S.scalarIsoT T (1 * s) g) x
    (congrArg (fun c : Γ(T, ⊤) => (scalarSectionOnTest S.Z.toBase (schemeStackMap (𝟙 X)) T c ⋙
        (S.actionTrans.app ⟨op T⟩).toFunctor).obj ((S.fibT T g).obj x)) (one_mul s))
    (congrArg (fun c : Γ(T, ⊤) => (S.scaleQ (Over.mk g) c).obj x) (one_mul s))
    (S.quotientAssocIso T 1 s) (S.scaleQMulIso (Over.mk g) (1 : Γ(T, ⊤)) s)
    (S.quotientAssocIso_hom_app_mk_eq T 1 s g x)
    (S.unitInv_app_fibT T g ((S.scaleQ (Over.mk g) s).obj x))
    (S.scaleQ_unit_outer_T T g s x)
    (S.scalarIsoT_eqToHom (one_mul s) g x)

lemma quotient_coh_unitInner :
    coherentUnitTriangleInner (schemeStack X) S.Z.X S.Z.toBase (schemeStackMap (𝟙 X))
      S.actionTrans S.quotientUnitIso S.quotientAssocIso := by
  intro T s z
  obtain ⟨g, x, rfl⟩ := S.fibT_exists z
  exact unitInner_generic (S.fibT T g) (scalarSectionOnTest S.Z.toBase (schemeStackMap (𝟙 X)) T 1 ⋙
        (S.actionTrans.app ⟨op T⟩).toFunctor) (scalarSectionOnTest S.Z.toBase (schemeStackMap (𝟙 X)) T s ⋙
        (S.actionTrans.app ⟨op T⟩).toFunctor) (scalarSectionOnTest S.Z.toBase (schemeStackMap (𝟙 X)) T (s * 1) ⋙
        (S.actionTrans.app ⟨op T⟩).toFunctor)
    (S.quotientUnitIso T) (S.scaleQ (Over.mk g) (1 : Γ(T, ⊤))) (S.scaleQ (Over.mk g) s)
    (S.scaleQ (Over.mk g) (s * (1 : Γ(T, ⊤)))) (S.scaleQUnitIso (Over.mk g))
    (S.scalarIsoT T 1 g) (S.scalarIsoT T s g) (S.scalarIsoT T (s * 1) g) x
    (congrArg (fun c : Γ(T, ⊤) => (scalarSectionOnTest S.Z.toBase (schemeStackMap (𝟙 X)) T c ⋙
        (S.actionTrans.app ⟨op T⟩).toFunctor).obj ((S.fibT T g).obj x)) (mul_one s))
    (congrArg (fun c : Γ(T, ⊤) => (S.scaleQ (Over.mk g) c).obj x) (mul_one s))
    (S.quotientAssocIso T s 1) (S.scaleQMulIso (Over.mk g) s (1 : Γ(T, ⊤)))
    (S.quotientAssocIso_hom_app_mk_eq T s 1 g x)
    (S.unitInv_app_fibT T g x)
    (S.scalarMapT T s g ((S.scaleQUnitIso (Over.mk g)).inv.app x))
    (S.scaleQ_unit_inner_T T g s x)
    (S.scalarIsoT_eqToHom (mul_one s) g x)

end ConeQuotientSetup

end HodgeAtoms.Stack.SmoothAmbientConeQuotient
