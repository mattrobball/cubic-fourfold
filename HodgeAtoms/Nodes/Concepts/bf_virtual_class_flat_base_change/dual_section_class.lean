module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.global_two_term_presentation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.dual_evaluation.dual_realization
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.goodTruncationArrowMapIso.obstruction_point_class.picard_class.value.total.section_class
public import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.childB_realizedCone

/-!
# Classes of sections of the dual of the term in degree minus one
-/

public section

set_option autoImplicit false
set_option cleanup.letToHave false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces MonoidalCategory MonoidalClosed
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans
open TauCeti.SheafOfModules (ringCatSheaf)
open HomologicalComplex

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory etaleSite_hasPullbacks CategoryTheory.uliftCategory

/-- An equality between the values of two maps of presheaves can be restricted. -/
theorem presheaf_value_eq_map {B : Type*} [Category* B] {H H' E D : Bᵒᵖ ⥤ AddCommGrpCat.{1}} (a : H ⟶ H')
    (a' : E ⟶ H') (β : D ⟶ E) {W W' : B} (g : W' ⟶ W) {cl : H.obj (op W)} {t : D.obj (op W)}
    (h : a.app (op W) cl = a'.app (op W) (β.app (op W) t)) :
    a.app (op W') (H.map g.op cl) = a'.app (op W') (β.app (op W') (D.map g.op t)) := by
  have h₁ := ConcreteCategory.congr_hom (a.naturality g.op) cl
  have h₂ := ConcreteCategory.congr_hom ((β ≫ a').naturality g.op) t
  exact h₁.trans ((congrArg (H'.map g.op) h).trans h₂.symm)

attribute [-instance] CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_type_max

variable {S : Scheme.{0}} (F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1})
  (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
  (hStk : F.IsStack (Scheme.fppfTopology.over S))
  (site : @StackBigFlatSite S F (fun T => hF (op T)))

set_option quotPrecheck false in
local notation "J𝒻(" F ", " site ")" => (AsSmall.down : AsSmall.{1} (Pseudofunctor.CoGrothendieck F) ⥤ _).inducedTopology
  (StackBigFlatSite.siteTopology site)
set_option quotPrecheck false in
local notation "R𝒻(" site ")" => StackBigFlatSite.structureSheafAsSmall.{0, 1, 1} site
set_option quotPrecheck false in
local notation "chartPt(" A ")" =>
  Functor.elementsMk (A).object.V.obj (op (A).U) ((A).chart.inv.hom.app (op (A).U) (𝟙 (A).U))
set_option quotPrecheck false in
local notation "Xₛ" => (StackOver.ofSlice F hF hStk).X
set_option quotPrecheck false in
local notation "Rₑ" => structureSheafCommRing (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor
set_option quotPrecheck false in
local notation "R𝒻" => StackBigFlatSite.structureSheafAsSmall.{0, 1, 1} site
set_option quotPrecheck false in
local notation "J𝒻" => (AsSmall.down : AsSmall.{1} (Pseudofunctor.CoGrothendieck F) ⥤ _).inducedTopology
  (StackBigFlatSite.siteTopology site)
set_option quotPrecheck false in
local notation "bC" => sliceExtensionTotalComparison F ⋙ (AsSmall.up : _ ⥤ AsSmall.{1} (Pseudofunctor.CoGrothendieck F))
set_option quotPrecheck false in
local notation "et(" N ")" => (SheafOfModules.restrictScalars (structureSheafComparison (StackOver.ofSlice F hF hStk).X).hom).obj
  (stackFiniteLocallyFree_toEtale N)

variable [GrothendieckTopology.HasSheafCompose J𝒻(F, site) (forget₂ CommRingCat.{1} RingCat.{1})]
  [HasSheafify J𝒻(F, site) AddCommGrpCat.{1}] [GrothendieckTopology.WEqualsLocallyBijective J𝒻(F, site) AddCommGrpCat.{1}]
  [HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf R𝒻(site)))]
  [HasDerivedCategory.{1} (Sheaf J𝒻(F, site) AddCommGrpCat.{1})]

set_option backward.isDefEq.respectTransparency false in
/-- The class `cl` is the class of a section `t` of the flat pullback of the dual. -/
def IsDualSectionClass (hX : IsDeligneMumford Xₛ)
    {K : DerivedCategory (SheafOfModules.{1} (ringCatSheaf Rₑ))} (P : GlobalTwoTermPresentation Xₛ hX K)
    (W : AsSmall.{1} (Pseudofunctor.CoGrothendieck F))
    (cl : ((DerivedCategory.homologyFunctor (Sheaf J𝒻 AddCommGrpCat.{1}) 1).obj
      ((SheafOfModules.toSheaf (ringCatSheaf R𝒻)).mapDerivedCategory.obj
        ((DmStackDualComplex F hF hStk site hX (bigFlatToSmallEtaleRingedTopos F hF hStk site hX)
          (HodgeAtoms.derivedSheafMonoidalClosedData R𝒻)).obj (op K)))).obj.obj (op W))
    (t : ((Sheaf.modulePullback Rₑ R𝒻 (bigFlatToSmallEtaleRingedTopos F hF hStk site hX)).obj P.neg.dual).val.obj (op W)) :
    Prop :=
  let R := Rₑ
  let T := R𝒻
  let v := bigFlatToSmallEtaleRingedTopos F hF hStk site hX
  letI := derived_monoidal_structure T
  letI := (derivedSheafMonoidalClosed T).some
  letI : (Sheaf.modulePullback R T v).Additive := (Sheaf.modulePullback_preserves_kflat_and_quasi_iso R T v).choose
  let A := K
  let P' : CochainComplex (SheafOfModules.{1} (ringCatSheaf R)) ℤ :=
    double (c := ComplexShape.up ℤ) (i₀ := -1) (i₁ := 0) P.differential (by decide)
  let Dglobal : (DerivedCategory (SheafOfModules.{1} (ringCatSheaf R)))ᵒᵖ ⥤
      DerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf T)) :=
    (Sheaf.ringedToposTotalLeftPullback R T v).op ⋙ (MonoidalClosed.internalHom.flip).obj (𝟙_ _)
  let Fv := (Sheaf.modulePullback R T v).mapHomologicalComplex (ComplexShape.up ℤ)
  let forgetGlobal : SheafOfModules.{1} (ringCatSheaf T) ⥤ Sheaf J𝒻 AddCommGrpCat.{1} :=
    SheafOfModules.toSheaf (ringCatSheaf T)
  let PD := Fv.obj ((sheafCochainDual R).obj (op P'))
  let Dchosen : (DerivedCategory (SheafOfModules.{1} (ringCatSheaf R)))ᵒᵖ ⥤
      DerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf T)) :=
    (Sheaf.ringedToposTotalLeftPullback R T v).op ⋙
      (@MonoidalClosed.internalHom _ _ _ (derivedSheafMonoidalClosedData T)).flip.obj (𝟙_ _)
  let pulledA := (Sheaf.ringedToposTotalLeftPullback R T v).obj A
  let dualComparisonA : Dchosen.obj (op A) ≅ Dglobal.obj (op A) := by
    exact ((@ihom.adjunction _ _ _ pulledA
      ((derivedSheafMonoidalClosedData T).closed pulledA)).rightAdjointUniq
        (@ihom.adjunction _ _ _ pulledA
          ((derivedSheafMonoidalClosed T).some.closed pulledA))).app (𝟙_ _)
  let dualR := MonoidalClosed.internalHom.flip.obj (𝟙_ (SheafOfModules.{1} (ringCatSheaf R)))
  let x : (Sheaf.modulePullback R T v).obj (dualR.obj (op (P'.X (-1)))) ⟶ PD.X 1 :=
    (Sheaf.modulePullback R T v).map (CochainComplex.scaleDifferentialXIso _ (fun j ↦ (j + 1).negOnePow) 1 :
      ((sheafCochainDual R).obj (op P')).X 1 ≅ dualR.obj (op (P'.X (-1)))).inv
  ∃ hx : x ≫ PD.d 1 2 = 0,
    ((DerivedCategory.homologyFunctor (Sheaf J𝒻 AddCommGrpCat.{1}) 1).map
        (forgetGlobal.mapDerivedCategory.map (dualComparisonA.hom ≫ Dglobal.map P.iso.hom.op))).hom.app (op W) cl =
      (derivedCycleClass ((forgetGlobal.mapHomologicalComplex (ComplexShape.up ℤ)).obj PD)
          (forgetGlobal.map x) (map_cycle_d forgetGlobal PD x hx) ≫
        (DerivedCategory.homologyFunctor (Sheaf J𝒻 AddCommGrpCat.{1}) 1).map
          (forgetGlobal.mapDerivedCategoryFactors.inv.app PD ≫
            forgetGlobal.mapDerivedCategory.map (pullbackDualRealization R T v P'))).hom.app (op W)
        (((Sheaf.modulePullback R T v).map (dualR.map (doubleXIso₀ P.differential
          (show (ComplexShape.up ℤ).Rel (-1) 0 by decide)).hom.op)).val.app (op W) t)

set_option backward.isDefEq.respectTransparency false in
/-- The class of a section restricts to the class of the restricted section. -/
theorem IsDualSectionClass.map {hX : IsDeligneMumford Xₛ}
    {K : DerivedCategory (SheafOfModules.{1} (ringCatSheaf Rₑ))} {P : GlobalTwoTermPresentation Xₛ hX K}
    {W W' : AsSmall.{1} (Pseudofunctor.CoGrothendieck F)}
    {cl : ((DerivedCategory.homologyFunctor (Sheaf J𝒻 AddCommGrpCat.{1}) 1).obj
      ((SheafOfModules.toSheaf (ringCatSheaf R𝒻)).mapDerivedCategory.obj
        ((DmStackDualComplex F hF hStk site hX (bigFlatToSmallEtaleRingedTopos F hF hStk site hX)
          (HodgeAtoms.derivedSheafMonoidalClosedData R𝒻)).obj (op K)))).obj.obj (op W)}
    {t : ((Sheaf.modulePullback Rₑ R𝒻 (bigFlatToSmallEtaleRingedTopos F hF hStk site hX)).obj P.neg.dual).val.obj (op W)}
    (h : IsDualSectionClass F hF hStk site hX P W cl t) (g : W' ⟶ W) :
    IsDualSectionClass F hF hStk site hX P W' (((DerivedCategory.homologyFunctor (Sheaf J𝒻 AddCommGrpCat.{1}) 1).obj
      ((SheafOfModules.toSheaf (ringCatSheaf R𝒻)).mapDerivedCategory.obj
        ((DmStackDualComplex F hF hStk site hX (bigFlatToSmallEtaleRingedTopos F hF hStk site hX)
          (HodgeAtoms.derivedSheafMonoidalClosedData R𝒻)).obj (op K)))).obj.map g.op cl)
      (((Sheaf.modulePullback Rₑ R𝒻 (bigFlatToSmallEtaleRingedTopos F hF hStk site hX)).obj P.neg.dual).val.map g.op t) := by
  obtain ⟨hx, h⟩ := h
  exact ⟨hx, presheaf_value_eq_map _ _ ((SheafOfModules.toSheaf (ringCatSheaf R𝒻)).map _).hom g h⟩

end HodgeAtoms.Stack
