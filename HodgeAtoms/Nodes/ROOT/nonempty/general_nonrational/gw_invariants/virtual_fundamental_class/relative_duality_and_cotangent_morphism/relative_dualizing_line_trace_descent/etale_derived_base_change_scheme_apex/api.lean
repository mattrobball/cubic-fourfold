module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.etale_derived_base_change_scheme_apex
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.etale_derived_base_change_scheme_apex

public section

open CategoryTheory CategoryTheory.Sheaf AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms.SchemeEtaleZariski

universe u

attribute [local instance] _root_.Child1

set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

/-- The direct-image transport along an identified projection of the stack apex is
the right unitor followed by the mate of the derived triangle comparison. -/
theorem etaleApexPushforwardComparison_eq {P V T : StackInGroupoids.{u}}
    (q : StackInGroupoids.Hom P T) (e : StackInGroupoids.Hom V P)
    (r : StackInGroupoids.Hom V T)
    (v : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := V.toSchPseudofunctor) (G := T.toSchPseudofunctor)) (e.vcomp q) r)
    (hP : IsDeligneMumford P) (hV : IsDeligneMumford V) (hT : IsDeligneMumford T) :
    etaleApexPushforwardComparison q e r v hP hV hT =
      (Functor.rightUnitor (unboundedTotalDirectImage
        (inducedEtaleRingedToposMorphism q hT hP))).inv ≫
        mateEquiv (derivedPullbackDirectImageAdjunction _ _
            (inducedEtaleRingedToposMorphism q hT hP)).derivedAdj
          (derivedPullbackDirectImageAdjunction _ _
            (inducedEtaleRingedToposMorphism r hT hV)).derivedAdj
          ((Functor.leftUnitor (dmStackDerivedPullback r hT hV)).hom ≫
            (dmEtaleDerivedTriangleComparison q e r v hP hT hV).inv) := by
  rfl

/-- Evaluating the existing mate at an object on the original total space is the
derived base-change comparison of the two-fibre square at that object. -/
theorem etaleBaseChangeMateAt_eq {C S S' : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom C S) (g : StackInGroupoids.Hom S' S)
    (hC : IsDeligneMumford C) (hS : IsDeligneMumford S) (hS' : IsDeligneMumford S')
    (hP : IsDeligneMumford (twoFibreProductStack f g))
    (A : DerivedCategory.{u+1} (SheafOfModules.{u+1}
      (ringCatSheaf (structureSheafCommRing C.toSchPseudofunctor)))) :
    etaleBaseChangeMateAt f g hC hS hS' hP A =
      (dmDerivedBaseChangeComparison f g hC hS hS' hP).app A := by
  rfl

/-- Evaluating the derived pullback comparison for the source projection at an
object is the derived triangle comparison of the projection identification at
that object. -/
theorem etaleApexPullbackComparisonAt_eq {P C C' : StackInGroupoids.{u}}
    (p : StackInGroupoids.Hom P C) (e : StackInGroupoids.Hom C' P)
    (g' : StackInGroupoids.Hom C' C)
    (ep : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := C'.toSchPseudofunctor) (G := C.toSchPseudofunctor)) (e.vcomp p) g')
    (hP : IsDeligneMumford P) (hC : IsDeligneMumford C) (hC' : IsDeligneMumford C')
    (A : DerivedCategory.{u+1} (SheafOfModules.{u+1}
      (ringCatSheaf (structureSheafCommRing C.toSchPseudofunctor)))) :
    etaleApexPullbackComparisonAt p e g' ep hP hC hC' A =
      (dmEtaleDerivedTriangleComparison p e g' ep hP hC hC').hom.app A := by
  rfl

/-- The étale derived base change via the canonical two-fibre product apex is the
two-fibre mate at the object, followed by the direct-image transport along the
second projection identification, followed by the direct image of the derived
pullback comparison for the first projection identification. -/
theorem etaleDerivedBaseChangeViaApex_eq {C S C' S' : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom C S) (g : StackInGroupoids.Hom S' S)
    (f' : StackInGroupoids.Hom C' S') (g' : StackInGroupoids.Hom C' C)
    (hC : IsDeligneMumford C) (hS : IsDeligneMumford S)
    (hC' : IsDeligneMumford C') (hS' : IsDeligneMumford S')
    (hP : IsDeligneMumford (twoFibreProductStack f g))
    (e : StackInGroupoids.Hom C' (twoFibreProductStack f g))
    (ep : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := C'.toSchPseudofunctor) (G := C.toSchPseudofunctor))
      (e.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u+1, u} f g)) g')
    (eq : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := C'.toSchPseudofunctor) (G := S'.toSchPseudofunctor))
      (e.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u+1, u} f g)) f')
    (A : DerivedCategory.{u+1} (SheafOfModules.{u+1}
      (ringCatSheaf (structureSheafCommRing C.toSchPseudofunctor)))) :
    etaleDerivedBaseChangeViaApex f g f' g' hC hS hC' hS' hP e ep eq A =
    let p : StackInGroupoids.Hom (twoFibreProductStack f g) C :=
      TauCeti.Stack.twoFiberProduct.fst.{u+1, u} f g
    let q : StackInGroupoids.Hom (twoFibreProductStack f g) S' :=
      TauCeti.Stack.twoFiberProduct.snd.{u+1, u} f g
    let pE := inducedEtaleRingedToposMorphism p hC hP
    let r := inducedEtaleRingedToposMorphism f' hS' hC'
    let baseChange := etaleBaseChangeMateAt f g hC hS hS' hP A
    let directImage := (@etaleApexPushforwardComparison (twoFibreProductStack f g)
      C' S' q e f' eq hP hC' hS').app
        ((Sheaf.ringedToposTotalLeftPullback _ _ pE).obj A)
    let pullback := etaleApexPullbackComparisonAt p e g' ep hP hC hC' A
    (baseChange ≫ directImage) ≫ (unboundedTotalDirectImage r).map pullback := by
  rfl

/-- The scheme-apex étale base-change comparison is the two-fibre mate transported
along the chosen scheme presentation of the stack apex. -/
theorem etaleDerivedBaseChangeSchemeApex_eq {C S C' S' : Scheme.{u}}
    (f : C ⟶ S) (g : S' ⟶ S) (f' : C' ⟶ S') (g' : C' ⟶ C)
    (sq : IsPullback g' f' f g)
    (hP : IsDeligneMumford (twoFibreProductStack (schemeStackMap f) (schemeStackMap g)))
    (A : DerivedCategory.{u+1} (SheafOfModules.{u+1}
      (ringCatSheaf (structureSheafCommRing (schemeStack C).toSchPseudofunctor)))) :
    etaleDerivedBaseChangeSchemeApex f g f' g' sq hP A =
      let model := cartesianStackApex f g f' g' sq
      etaleDerivedBaseChangeViaApex (schemeStackMap f) (schemeStackMap g)
        (schemeStackMap f') (schemeStackMap g')
        (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj C))
        (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj S))
        (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj C'))
        (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj S')) hP
        model.1.hom model.2.1 model.2.2 A := by
  rfl

end HodgeAtoms.SchemeEtaleZariski
