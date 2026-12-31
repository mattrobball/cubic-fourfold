module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.normalCharts

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.chartEquiv
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.normalCharts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.chartCoefficientChange
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.equivariantChartFactorization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.push.both
public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits MonoidalCategory Bicategory
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open Pseudofunctor.CoGrothendieck (mapCompIso map)
open scoped Pseudofunctor.StrongTrans MonObj CartesianMonoidalCategory

namespace HodgeAtoms.Stack
namespace CotangentLocal

attribute [local instance] HasDerivedCategory.standard
attribute [-instance] CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_type_max

/- The composition cell of represented stacks, written as in the normal-sheaf local model. -/
set_option quotPrecheck false in
local notation "mapComp" =>
  (fun {V W Y : Scheme.{0}} (f : V ⟶ W) (g : W ⟶ Y) =>
    (eqToIso (congrArg (HodgeAtoms.Stack.ofPresheafHom) (yoneda.map_comp f g)) ≪≫
      CategoryTheory.Pseudofunctor.ofPresheafMapComp (yoneda.map f) (yoneda.map g) :
      (show (schemeStack V).toSchPseudofunctor ⟶ (schemeStack Y).toSchPseudofunctor
        from HodgeAtoms.schemeStackMap (f ≫ g)) ≅
        HodgeAtoms.schemeStackMap f ≫ HodgeAtoms.schemeStackMap g))

/- The map of relative spectra over `h` given by a module map `h^* E ⟶ E'`. -/
set_option quotPrecheck false in
local notation "specMap" h:arg E:arg E':arg f:arg =>
  (((relativeSpecSymmetricAlgebraAddGrp _).map
      (Quiver.Hom.op (show (QuasicoherentSheaf.pullback h).obj E ⟶ E' from
        ⟨(QuasicoherentSheaf.pullbackCompιIso h).hom.app E ≫ f⟩))).hom.hom.left ≫
    (relativeSpecSymmetricAlgebraPullbackFst h E).left)

attribute [-instance] smallSheafModuleDerivedCategory_dm_derived_base_change_comparison in
set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
theorem chartPushforwardComparison {Base : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{0, 1})
    (hF : ∀ T, IsGroupoid (F.obj ⟨T⟩))
    (hStk : F.IsStack (Scheme.fppfTopology.over Base))
    (site : @StackBigFlatSite _ F (fun T => hF (op T)))
    [locEt : HasDerivedCategory.{1} (SheafOfModules.{1} (TauCeti.SheafOfModules.ringCatSheaf
      (structureSheafCommRing (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor)))]
    [locFl : HasDerivedCategory.{1} (SheafOfModules.{1} (TauCeti.SheafOfModules.ringCatSheaf
      (site.structureSheafAsSmall.{0, 1, 1})))]
    (hDM : IsDeligneMumford (StackOver.ofSlice F hF hStk).X)
    (S : StackOver Base) (hS : IsAlgebraicStack S.X)
    (_smoothS : IsSmoothOver S)
    (_finiteS : dmFiniteTypeProperStacks.IsLocallyOfFiniteTypeStack S)
    (p : (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor ⟶ S.X.toSchPseudofunctor)
    (_finiteX : dmFiniteTypeProperStacks.IsLocallyOfFiniteTypeStack
      ⟨(StackOver.ofSlice F hF hStk).X, Pseudofunctor.StrongTrans.vcomp p S.toBase⟩)
    (_pOver : p ≫ S.toBase ≅ (StackOver.ofSlice F hF hStk).toBase)
    (_relativeDM : ∀ (T : Scheme.{0}) (t : (schemeStack T).toSchPseudofunctor ⟶ S.X.toSchPseudofunctor),
      IsDeligneMumford (twoFibreProductStack p t) ∧
      dmFiniteTypeProperStacks.IsLocallyOfFiniteTypeStack
        (⟨twoFibreProductStack p t, TauCeti.Stack.twoFiberProduct.snd.{1, 0} p t⟩ : StackOver T))
    (A : RelativeDmCotangentPresentation p)
    {I : Type*} (charts : I → RelativeConeEmbeddingChart p)
    (_joint : ∀ (T : Scheme.{0})
      (t : (schemeStack T).toSchPseudofunctor ⟶ (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor)
      (x : T), ∃ (j : I) (R : SpaceRep (charts j).toSource t) (y : Points R.space),
        Points.map R.toBase y = schemePoint T x)
    (a : SmoothAtlas S.X.toSchPseudofunctor) :
    let Chart := RelativeConeEmbeddingChart p
    let D := fun c : Chart => chartCoefficients hS a c
    let d := fun c : Chart => (D c).choose_spec.choose
    let G := fun c : Chart => (D c).choose
    let E (c : Chart) := @Scheme.Hom.conormal _ _ c.i
      (@IsImmersion.instOfIsClosedImmersion _ _ _ c.isClosedImmersion)
    let Q := fun c : Chart => conormalTranslationQuotient (d c)
    let π := (normalSmall F hF hStk site hDM S hS _smoothS _finiteS p _finiteX _pOver _relativeDM A charts _joint a).2.1
    let α := (chartEquiv F hF hStk site hDM S hS _smoothS _finiteS p _finiteX _pOver _relativeDM A charts _joint a).2.1
    ∀ (u v : Chart) (k : NormalSheafChartChange p mapComp v u),
    let h := k.ambient.chartMap
    let dM := @conormalSquareMap _ _ _ _ u.i v.i h k.ambient.ambientMap
      u.isClosedImmersion v.isClosedImmersion k.ambient.commutingSquare
    ∀ dG : (Scheme.Modules.pullback h).obj (G u).obj ⟶ (G v).obj,
    IsInducedCotangentTransition hS a u.i v.i h k.ambient.ambientMap u.toTarget v.toTarget
      u.smooth v.smooth k.ambient.overTarget k.ambient.commutingSquare (G u).obj (G v).obj dG →
    ∀ onQC : (QuasicoherentSheaf.pullback h).mapArrow.obj (Arrow.mk (d u)) ⟶ Arrow.mk (d v),
    onQC.left.hom = (QuasicoherentSheaf.pullbackCompιIso h).hom.app (E u) ≫ dM →
    onQC.right.hom = (QuasicoherentSheaf.pullbackCompιIso h).hom.app (G u) ≫ dG →
    let g := ((α v).hom ≫ normalFibreRestriction π u.toSource v.toSource h k.sourceCell.symm) ≫
      (α u).inv
    Nonempty (g ≫ (Q u).toBase ≅ (Q v).toBase ≫ schemeStackMap h) →
    let c := specMap h (E u) (E v) dM
    let tangent := specMap h (G u) (G v) dG
    let B (x : Chart) := conormalTranslationQuotient_chartAtlas (d x) (D x).choose_spec.choose_spec.1
    Nonempty ((B v).choose ≫ g ≅ schemeStackMap c ≫ (B u).choose) ∧
    Nonempty (conormalQuotientTransitionModel (d u) (d v) h tangent c g) := by
  intro Chart D d G E Q π α u v k h dM dG induced onQC left right g over c tangent B
  exact conormalAtlas_push_square (d u) (d v) h tangent c g
    (D u).choose_spec.choose_spec.1 (D v).choose_spec.choose_spec.1 over.some
    (chartEquiv_marks F hF hStk site hDM S hS _smoothS _finiteS p _finiteX _pOver _relativeDM A charts _joint a
      u v k dG induced onQC left right)

attribute [-instance] smallSheafModuleDerivedCategory_dm_derived_base_change_comparison in
set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
theorem normalCharts_transitions {Base : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{0, 1})
    (hF : ∀ T, IsGroupoid (F.obj ⟨T⟩))
    (hStk : F.IsStack (Scheme.fppfTopology.over Base))
    (site : @StackBigFlatSite _ F (fun T => hF (op T)))
    [locEt : HasDerivedCategory.{1} (SheafOfModules.{1} (TauCeti.SheafOfModules.ringCatSheaf
      (structureSheafCommRing (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor)))]
    [locFl : HasDerivedCategory.{1} (SheafOfModules.{1} (TauCeti.SheafOfModules.ringCatSheaf
      (site.structureSheafAsSmall.{0, 1, 1})))]
    (hDM : IsDeligneMumford (StackOver.ofSlice F hF hStk).X)
    (S : StackOver Base) (hS : IsAlgebraicStack S.X)
    (_smoothS : IsSmoothOver S)
    (_finiteS : dmFiniteTypeProperStacks.IsLocallyOfFiniteTypeStack S)
    (p : (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor ⟶ S.X.toSchPseudofunctor)
    (_finiteX : dmFiniteTypeProperStacks.IsLocallyOfFiniteTypeStack
      ⟨(StackOver.ofSlice F hF hStk).X, Pseudofunctor.StrongTrans.vcomp p S.toBase⟩)
    (_pOver : p ≫ S.toBase ≅ (StackOver.ofSlice F hF hStk).toBase)
    (_relativeDM : ∀ (T : Scheme.{0}) (t : (schemeStack T).toSchPseudofunctor ⟶ S.X.toSchPseudofunctor),
      IsDeligneMumford (twoFibreProductStack p t) ∧
      dmFiniteTypeProperStacks.IsLocallyOfFiniteTypeStack
        (⟨twoFibreProductStack p t, TauCeti.Stack.twoFiberProduct.snd.{1, 0} p t⟩ : StackOver T))
    (A : RelativeDmCotangentPresentation p)
    {I : Type*} (charts : I → RelativeConeEmbeddingChart p)
    (_joint : ∀ (T : Scheme.{0})
      (t : (schemeStack T).toSchPseudofunctor ⟶ (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor)
      (x : T), ∃ (j : I) (R : SpaceRep (charts j).toSource t) (y : Points R.space),
        Points.map R.toBase y = schemePoint T x)
    (a : SmoothAtlas S.X.toSchPseudofunctor) :
    let shared := normalCharts F hF hStk site hDM S hS _smoothS _finiteS p _finiteX _pOver _relativeDM A charts _joint a
    shared.HasChartTransitions := by
  intro shared
  constructor
  intro E d
  refine ⟨fun _ => rfl, ?_⟩
  intro v u k
  let D := fun c : RelativeConeEmbeddingChart p => chartCoefficients hS a c
  let δ := fun c => (D c).choose_spec.choose
  let h := k.ambient.chartMap
  have coef := chartCoefficientChange hS a u v k
  let dG := coef.choose
  have ind := coef.choose_spec
  let R := normalFibreRestriction shared.projection u.toSource v.toSource h k.sourceCell.symm
  let e := shared.equivalence u
  let b := (shared.equivalence v).hom ≫ R
  -- Use the same composite as chartEquiv_marks so its translation law applies to g.
  let g := b ≫ e.inv
  have sq : (shared.equivariant v).φ ≫ R ≅ g ≫ (shared.equivariant u).φ :=
    whiskerRightIso (eqToIso (shared.equivariantEquivalence v)) R ≪≫
      (Bicategory.rightUnitor b).symm ≪≫ whiskerLeftIso b e.counit.symm ≪≫ (Bicategory.associator b e.inv e.hom).symm ≪≫
      whiskerLeftIso g (eqToIso (shared.equivariantEquivalence u).symm)
  have fac := equivariantChartFactorization shared k g sq
  refine ⟨dG, g, fac.choose, ?_⟩
  intro coneMap tangentMap
  have over := normalFibreTransition_over (X := (StackOver.ofSlice F hF hStk).X)
    (N := shared.normal) (Z := (shared.quotient u).X) (Y := (shared.quotient v).X)
    (π := shared.projection) (u := u.toSource) (v := v.toSource)
    h k.sourceCell (shared.equivariant u).φ (shared.equivariant v).φ g
    (shared.equivariant u).overX (shared.equivariant v).overX sq
  have cmp := chartPushforwardComparison F hF hStk site hDM S hS _smoothS _finiteS p _finiteX _pOver _relativeDM A charts _joint a
    u v k dG ind.1 ind.2.choose ind.2.choose_spec.1 ind.2.choose_spec.2 over
  exact ⟨ind.1, cmp.1, cmp.2, fac.choose_spec.1, fac.choose_spec.2, ⟨sq⟩⟩

end CotangentLocal
end HodgeAtoms.Stack
