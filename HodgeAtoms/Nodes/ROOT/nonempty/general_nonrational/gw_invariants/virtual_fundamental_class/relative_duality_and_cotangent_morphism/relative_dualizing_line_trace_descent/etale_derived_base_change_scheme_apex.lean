module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_base_change_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_triangle_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_stack_cartesian_comparison_public.schemeStackCartesianComparison
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.artin_stack_public.algebraicSpace_isDeligneMumford

public noncomputable section

open CategoryTheory CategoryTheory.Sheaf AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms.SchemeEtaleZariski

universe u w

attribute [local instance] _root_.Child1

set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

local notation:max "L(" m ")" => ringedToposTotalLeftPullback _ _ m

local notation "DM[" X "]" => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj X)
local notation "F[" f ", " X ", " Y "]" =>
  inducedEtaleRingedToposMorphism (schemeStackMap f) (DM[Y]) (DM[X])

/-- Direct-image transport along an identified projection of the stack apex. -/
def etaleApexPushforwardComparison {P V T : StackInGroupoids.{u}}
    (q : StackInGroupoids.Hom P T) (e : StackInGroupoids.Hom V P)
    (r : StackInGroupoids.Hom V T)
    (v : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := V.toSchPseudofunctor) (G := T.toSchPseudofunctor)) (e.vcomp q) r)
    (hP : IsDeligneMumford P) (hV : IsDeligneMumford V) (hT : IsDeligneMumford T) :
    let qE := inducedEtaleRingedToposMorphism q hT hP
    let eE := inducedEtaleRingedToposMorphism e hP hV
    let rE := inducedEtaleRingedToposMorphism r hT hV
    unboundedTotalDirectImage qE ⟶ L(eE) ⋙ unboundedTotalDirectImage rE := by
  intro qE eE rE
  let cq := dmEtaleDerivedTriangleComparison q e r v hP hT hV
  exact (Functor.rightUnitor (unboundedTotalDirectImage qE)).inv ≫
    mateEquiv (derivedPullbackDirectImageAdjunction _ _ qE).derivedAdj
      (derivedPullbackDirectImageAdjunction _ _ rE).derivedAdj
      ((Functor.leftUnitor L(rE)).hom ≫ cq.inv)

/-- The chosen scheme presentation of the stack apex with both projection isomorphisms. -/
def cartesianStackApex {C S C' S' : Scheme.{u}}
    (f : C ⟶ S) (g : S' ⟶ S) (f' : C' ⟶ S') (g' : C' ⟶ C)
    (sq : IsPullback g' f' f g) :
    let F := schemeStackMap f
    let G := schemeStackMap g
    let P := twoFibreProductStack F G
    let p := TauCeti.Stack.twoFiberProduct.fst.{u+1, u} F G
    let q := TauCeti.Stack.twoFiberProduct.snd.{u+1, u} F G
    Σ e : Bicategory.Equivalence (schemeStack C').toSchPseudofunctor P.toSchPseudofunctor,
      (e.hom ≫ p ≅ schemeStackMap g') × (e.hom ≫ q ≅ schemeStackMap f') := by
  intro F G P p q
  let model := schemeStackCartesianComparison f g f' g' sq
  exact ⟨model.choose, model.choose_spec.choose, model.choose_spec.choose_spec.choose⟩

local notation "Oet[" X "]" => ringCatSheaf (structureSheafCommRing
  (StackInGroupoids.toSchPseudofunctor X))

/-- Evaluate the existing mate at an object on the original total space. -/
def etaleBaseChangeMateAt {C S S' : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom C S) (g : StackInGroupoids.Hom S' S)
    (hC : IsDeligneMumford C) (hS : IsDeligneMumford S) (hS' : IsDeligneMumford S')
    (hP : IsDeligneMumford (twoFibreProductStack f g))
    (A : DerivedCategory.{u+1} (SheafOfModules.{u+1} (Oet[C]))) :=
  (dmDerivedBaseChangeComparison f g hC hS hS' hP).app A

/-- Evaluate the derived pullback comparison for the source projection. -/
def etaleApexPullbackComparisonAt {P C C' : StackInGroupoids.{u}}
    (p : StackInGroupoids.Hom P C) (e : StackInGroupoids.Hom C' P)
    (g' : StackInGroupoids.Hom C' C)
    (ep : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := C'.toSchPseudofunctor) (G := C.toSchPseudofunctor)) (e.vcomp p) g')
    (hP : IsDeligneMumford P) (hC : IsDeligneMumford C) (hC' : IsDeligneMumford C')
    (A : DerivedCategory.{u+1} (SheafOfModules.{u+1} (Oet[C]))) :=
  (dmEtaleDerivedTriangleComparison p e g' ep hP hC hC').hom.app A

/-- Transport the two-fibre mate along the prescribed projection identifications. -/
def etaleDerivedBaseChangeViaApex {C S C' S' : StackInGroupoids.{u}}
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
    (A : DerivedCategory.{u+1} (SheafOfModules.{u+1} (Oet[C]))) :=
  let p : StackInGroupoids.Hom (twoFibreProductStack f g) C :=
    TauCeti.Stack.twoFiberProduct.fst.{u+1, u} f g
  let q : StackInGroupoids.Hom (twoFibreProductStack f g) S' :=
    TauCeti.Stack.twoFiberProduct.snd.{u+1, u} f g
  let pE := inducedEtaleRingedToposMorphism p hC hP
  let r := inducedEtaleRingedToposMorphism f' hS' hC'
  let baseChange := etaleBaseChangeMateAt f g hC hS hS' hP A
  let directImage := (@etaleApexPushforwardComparison (twoFibreProductStack f g) C' S' q e f' eq hP hC' hS').app (L(pE).obj A)
  let pullback := @etaleApexPullbackComparisonAt (twoFibreProductStack f g) C C' p e g' ep hP hC hC' A
  (baseChange ≫ directImage) ≫ (unboundedTotalDirectImage r).map pullback

/-- The existing étale mate, transported from the stack 2-fibre product to
the given Cartesian scheme apex by its projection comparisons. -/
@[blueprint "etale_derived_base_change_scheme_apex"]
def etaleDerivedBaseChangeSchemeApex {C S C' S' : Scheme.{u}}
    (f : C ⟶ S) (g : S' ⟶ S) (f' : C' ⟶ S') (g' : C' ⟶ C)
    (sq : IsPullback g' f' f g)
    (hP : IsDeligneMumford (twoFibreProductStack (schemeStackMap f) (schemeStackMap g)))
    (A : DerivedCategory.{u+1} (SheafOfModules.{u+1}
      (ringCatSheaf (structureSheafCommRing (schemeStack C).toSchPseudofunctor)))) :
    let fE := F[f, C, S]
    let gE := F[g, S', S]
    let f'E := F[f', C', S']
    let g'E := F[g', C', C]
    L(gE).obj ((unboundedTotalDirectImage fE).obj A) ⟶
      (unboundedTotalDirectImage f'E).obj (L(g'E).obj A) := by
  intro fE gE f'E g'E
  let model := cartesianStackApex f g f' g' sq
  exact etaleDerivedBaseChangeViaApex (schemeStackMap f) (schemeStackMap g)
    (schemeStackMap f') (schemeStackMap g') (DM[C]) (DM[S]) (DM[C']) (DM[S']) hP
    model.1.hom model.2.1 model.2.2 A

end HodgeAtoms.SchemeEtaleZariski
