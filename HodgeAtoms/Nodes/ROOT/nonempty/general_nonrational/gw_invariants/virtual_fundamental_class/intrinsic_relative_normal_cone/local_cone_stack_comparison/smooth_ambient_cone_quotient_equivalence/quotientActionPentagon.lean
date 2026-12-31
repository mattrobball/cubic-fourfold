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
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientActionPentagonGeneric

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

private lemma scaleQ_assoc_pentagon_T (T : Scheme.{0}) (g : T ⟶ X) (r s t : Γ(T, ⊤))
    (x : S.Q.obj ⟨op (Over.mk g)⟩) :
    (nestedApp (P := (S.scaleQ (Over.mk g) (r * (s * t) : Γ(T, ⊤)))) (S.scaleQMulIso (Over.mk g) r (s * t : Γ(T, ⊤))) x).hom ≫
      (S.scaleQ (Over.mk g) r).map (nestedApp (P := (S.scaleQ (Over.mk g) (s * t : Γ(T, ⊤)))) (S.scaleQMulIso (Over.mk g) s t) x).hom =
    eqToHom (congrArg (fun c : Γ(T, ⊤) => (S.scaleQ (Over.mk g) c).obj x) (show (r * s * t : Γ(T, ⊤)) = r * (s * t) from mul_assoc r s t).symm) ≫
      (nestedApp (P := (S.scaleQ (Over.mk g) (r * s * t : Γ(T, ⊤)))) (S.scaleQMulIso (Over.mk g) (r * s : Γ(T, ⊤)) t) x).hom ≫
      (nestedApp (P := (S.scaleQ (Over.mk g) (r * s : Γ(T, ⊤)))) (S.scaleQMulIso (Over.mk g) r s) ((S.scaleQ (Over.mk g) t).obj x)).hom := by
  simp only [nestedApp_hom]
  exact S.scaleQ_assoc_pentagon (Over.mk g) r s t x

private lemma assocPentagon_at (T : Scheme.{0}) (r s t : Γ(T, ⊤)) (g : T ⟶ X)
    (x : S.Q.obj ⟨op (Over.mk g)⟩) :
    (S.quotientAssocIso T r (s * t)).hom.app ((S.fibT T g).obj x) ≫
      (scalarSectionOnTest S.Z.toBase (schemeStackMap (𝟙 X)) T (r) ⋙
      (S.actionTrans.app ⟨op T⟩).toFunctor).map ((S.quotientAssocIso T s t).hom.app ((S.fibT T g).obj x)) =
    eqToHom (congrArg (fun c : Γ(T, ⊤) => (scalarSectionOnTest S.Z.toBase (schemeStackMap (𝟙 X)) T (c) ⋙
      (S.actionTrans.app ⟨op T⟩).toFunctor).obj ((S.fibT T g).obj x)) (show (r * s * t : Γ(T, ⊤)) = r * (s * t) from mul_assoc r s t).symm) ≫
      (S.quotientAssocIso T (r * s) t).hom.app ((S.fibT T g).obj x) ≫
      (S.quotientAssocIso T r s).hom.app ((scalarSectionOnTest S.Z.toBase (schemeStackMap (𝟙 X)) T (t) ⋙
      (S.actionTrans.app ⟨op T⟩).toFunctor).obj ((S.fibT T g).obj x)) := by
  exact pentagon_generic (S.fibT T g) (scalarSectionOnTest S.Z.toBase (schemeStackMap (𝟙 X)) T (r) ⋙
      (S.actionTrans.app ⟨op T⟩).toFunctor) (scalarSectionOnTest S.Z.toBase (schemeStackMap (𝟙 X)) T (s) ⋙
      (S.actionTrans.app ⟨op T⟩).toFunctor) (scalarSectionOnTest S.Z.toBase (schemeStackMap (𝟙 X)) T (t) ⋙
      (S.actionTrans.app ⟨op T⟩).toFunctor)
    (scalarSectionOnTest S.Z.toBase (schemeStackMap (𝟙 X)) T (s * t) ⋙
      (S.actionTrans.app ⟨op T⟩).toFunctor) (scalarSectionOnTest S.Z.toBase (schemeStackMap (𝟙 X)) T (r * s) ⋙
      (S.actionTrans.app ⟨op T⟩).toFunctor) (scalarSectionOnTest S.Z.toBase (schemeStackMap (𝟙 X)) T (r * (s * t)) ⋙
      (S.actionTrans.app ⟨op T⟩).toFunctor) (scalarSectionOnTest S.Z.toBase (schemeStackMap (𝟙 X)) T (r * s * t) ⋙
      (S.actionTrans.app ⟨op T⟩).toFunctor)
    (S.scaleQ (Over.mk g) (r : Γ(T, ⊤))) (S.scaleQ (Over.mk g) (s : Γ(T, ⊤))) (S.scaleQ (Over.mk g) (t : Γ(T, ⊤))) (S.scaleQ (Over.mk g) (s * t : Γ(T, ⊤))) (S.scaleQ (Over.mk g) (r * s : Γ(T, ⊤))) (S.scaleQ (Over.mk g) (r * (s * t) : Γ(T, ⊤))) (S.scaleQ (Over.mk g) (r * s * t : Γ(T, ⊤)))
    (S.quotientAssocIso T r (s * t)) (S.quotientAssocIso T s t) (S.quotientAssocIso T (r * s) t)
    (S.quotientAssocIso T r s)
    (S.scaleQMulIso (Over.mk g) r (s * t : Γ(T, ⊤))) (S.scaleQMulIso (Over.mk g) s t) (S.scaleQMulIso (Over.mk g) (r * s : Γ(T, ⊤)) t) (S.scaleQMulIso (Over.mk g) r s)
    (S.scalarIsoT T r g) (S.scalarIsoT T s g) (S.scalarIsoT T t g) (S.scalarIsoT T (s * t) g)
    (S.scalarIsoT T (r * s) g) (S.scalarIsoT T (r * (s * t)) g) (S.scalarIsoT T (r * s * t) g) x
    (congrArg (fun c : Γ(T, ⊤) => (scalarSectionOnTest S.Z.toBase (schemeStackMap (𝟙 X)) T (c) ⋙
      (S.actionTrans.app ⟨op T⟩).toFunctor).obj ((S.fibT T g).obj x)) (show (r * s * t : Γ(T, ⊤)) = r * (s * t) from mul_assoc r s t).symm)
    (congrArg (fun c : Γ(T, ⊤) => (S.scaleQ (Over.mk g) c).obj x) (show (r * s * t : Γ(T, ⊤)) = r * (s * t) from mul_assoc r s t).symm)
    (S.quotientAssocIso_hom_app_mk_eq T r (s * t) g x) (S.quotientAssocIso_hom_app_mk_eq T s t g x)
    (S.quotientAssocIso_hom_app_mk_eq T (r * s) t g x)
    (S.quotientAssocIso_hom_app_mk_eq T r s g ((S.scaleQ (Over.mk g) t).obj x))
    (S.scalarMapT T r g (nestedApp (P := (S.scaleQ (Over.mk g) (s * t : Γ(T, ⊤)))) (S.scaleQMulIso (Over.mk g) s t) x).hom)
    (S.scaleQ_assoc_pentagon_T T g r s t x)
    (S.scalarIsoT_eqToHom (show (r * s * t : Γ(T, ⊤)) = r * (s * t) from mul_assoc r s t).symm g x)

private lemma assocPentagon_all (T : Scheme.{0}) (r s t : Γ(T, ⊤))
    (z : S.Z.X.toSchPseudofunctor.obj ⟨op T⟩) :
    (S.quotientAssocIso T r (s * t)).hom.app z ≫
      (scalarSectionOnTest S.Z.toBase (schemeStackMap (𝟙 X)) T (r) ⋙
      (S.actionTrans.app ⟨op T⟩).toFunctor).map ((S.quotientAssocIso T s t).hom.app z) =
    eqToHom (congrArg (fun c : Γ(T, ⊤) => (scalarSectionOnTest S.Z.toBase (schemeStackMap (𝟙 X)) T (c) ⋙
      (S.actionTrans.app ⟨op T⟩).toFunctor).obj z) (show (r * s * t : Γ(T, ⊤)) = r * (s * t) from mul_assoc r s t).symm) ≫
      (S.quotientAssocIso T (r * s) t).hom.app z ≫
      (S.quotientAssocIso T r s).hom.app ((scalarSectionOnTest S.Z.toBase (schemeStackMap (𝟙 X)) T (t) ⋙
      (S.actionTrans.app ⟨op T⟩).toFunctor).obj z) := by
  obtain ⟨g, x, rfl⟩ := S.fibT_exists z
  exact S.assocPentagon_at T r s t g x

omit S in
private lemma pentagon_of_comp (T : Scheme.{0}) {C B : Cat.{0, 1}}
    (n : Γ(T, ⊤) → C ⥤ B) (act : B ⥤ C)
    (a : ∀ s t : Γ(T, ⊤), n (s * t) ⋙ act ≅ (n t ⋙ act) ⋙ (n s ⋙ act))
    (h : ∀ (r s t : Γ(T, ⊤)) (z : C), (a r (s * t)).hom.app z ≫ (n r ⋙ act).map ((a s t).hom.app z) =
      eqToHom (congrArg (fun q : Γ(T, ⊤) => (n q ⋙ act).obj z)
        (show r * s * t = r * (s * t) from mul_assoc r s t).symm) ≫
        (a (r * s) t).hom.app z ≫ (a r s).hom.app ((n t ⋙ act).obj z)) :
    actionFunctorPentagon (fun s => n s ⋙ act) a :=
  actionFunctorPentagon_intro h

lemma quotient_coh_assocPentagon :
    coherentAssocPentagon (schemeStack X) S.Z.X S.Z.toBase (schemeStackMap (𝟙 X))
      S.actionTrans S.quotientAssocIso := by
  intro T
  exact pentagon_of_comp T (C := S.Z.X.toSchPseudofunctor.obj ⟨op T⟩)
    (B := (actionDomain (schemeStack X) S.Z.X S.Z.toBase (schemeStackMap (𝟙 X))).obj ⟨op T⟩)
    (scalarSectionOnTest S.Z.toBase (schemeStackMap (𝟙 X)) T) (S.actionTrans.app ⟨op T⟩).toFunctor
    (S.quotientAssocIso T) (fun r s t z => S.assocPentagon_all T r s t z)

end ConeQuotientSetup

end HodgeAtoms.Stack.SmoothAmbientConeQuotient
