module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.dual_section_class
import all HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.dual_section_class
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.dual_section_class.cycle_relation
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.trivial_torsor_chart_data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.two_term_derived_picard_comparison.realized_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.theta_square3.module_pullback_preserves_finite_locally_free
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.quotient_object_class.derived_class_maps.is_picard_stack_of
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.derived_dual_picard_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.dual_evaluation.dual_realization.two_term_realization.signed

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

attribute [-instance] CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_type_max

section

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
local notation "Xₛ" => (StackOver.ofSlice F hF hStk).X
set_option quotPrecheck false in
local notation "Rₑ" => structureSheafCommRing (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor
set_option quotPrecheck false in
local notation "R𝒻" => StackBigFlatSite.structureSheafAsSmall.{0, 1, 1} site
set_option quotPrecheck false in
local notation "J𝒻" => (AsSmall.down : AsSmall.{1} (Pseudofunctor.CoGrothendieck F) ⥤ _).inducedTopology
  (StackBigFlatSite.siteTopology site)
variable [GrothendieckTopology.HasSheafCompose J𝒻(F, site) (forget₂ CommRingCat.{1} RingCat.{1})]
  [HasSheafify J𝒻(F, site) AddCommGrpCat.{1}] [GrothendieckTopology.WEqualsLocallyBijective J𝒻(F, site) AddCommGrpCat.{1}]
  [HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf R𝒻(site)))]
  [HasDerivedCategory.{1} (Sheaf J𝒻(F, site) AddCommGrpCat.{1})]

set_option quotPrecheck false in
local notation "Pic(" h ", " E ")" => dmStackDualPicard F hF hStk site h (bigFlatToSmallEtaleRingedTopos F hF hStk site h) E

set_option quotPrecheck false in
local notation "dual(" h ", " E ")" => (SheafOfModules.toSheaf (ringCatSheaf R𝒻)).mapDerivedCategory.obj
  ((DmStackDualComplex F hF hStk site h (bigFlatToSmallEtaleRingedTopos F hF hStk site h)
    (HodgeAtoms.derivedSheafMonoidalClosedData R𝒻)).obj (op E))

set_option backward.isDefEq.respectTransparency false in
/-- The dual of a global two-term presentation admits a realization for which
the class of a point reached through the trivial torsor chart is represented by the
corresponding section of the pulled back dual module in degree one. -/
theorem exists_realization_class (hX : IsDeligneMumford Xₛ)
    {K : DerivedCategory (SheafOfModules.{1} (ringCatSheaf Rₑ))} (P : GlobalTwoTermPresentation Xₛ hX K)
    (hP : IsPicardStackOf dual(hX, K) Pic(hX, K)) :
    let v := bigFlatToSmallEtaleRingedTopos F hF hStk site hX
    let pull := Sheaf.modulePullback Rₑ R𝒻 v
    let forgetMod := SheafOfModules.toSheaf (ringCatSheaf R𝒻)
    let dualDifferential := (pre P.differential).app (SheafOfModules.unit (ringCatSheaf Rₑ))
    let δ' := forgetMod.map (pull.map dualDifferential)
    let A := forgetMod.obj (pull.obj P.zero.dual)
    let D := forgetMod.obj (pull.obj P.neg.dual)
    let source := ((CategoryTheory.Pseudofunctor.ofPresheaf (D.obj ⋙ forget AddCommGrpCat)).comp
      (catObjectULift.{1})).comp (catULift.{1})
    let quotient := abelianQuotientStack J𝒻 A D δ'
    let dual := DmStackDualComplex F hF hStk site hX v (HodgeAtoms.derivedSheafMonoidalClosedData R𝒻)
    let d := Arrow.mk (pull.map dualDifferential)
    let forgetComparison := derivedTwoTermRestrictionIso forgetMod 0 (a := d) (Iso.refl _)
    ∃ realization : DerivedCategory.Q.obj ((cochainDoubleFunctor _ 0).obj d) ≅
      dual.obj (op (DerivedCategory.Q.obj (HomologicalComplex.double
        (c := ComplexShape.up ℤ) (i₀ := -1) (i₁ := 0) P.differential (by decide)))),
      ∀ (comparison : quotient ⟶ Pic(hX, K)) (chart : source ⟶ quotient)
        (_ : Nonempty (TrivialTorsorChartData J𝒻 A D δ' chart))
        (_ : IsTwoTermDerivedPicardComparison J𝒻 δ' _ (forgetComparison ≪≫ forgetMod.mapDerivedCategory.mapIso
              (realization ≪≫ dual.mapIso P.iso.symm.op)) comparison)
        {C : Type*} [Category* C] (M : C ⥤ (Pic(hX, K)).CoGrothendieck) (s : C ⥤ source.CoGrothendieck)
        (square : M ≅ s ⋙ Pseudofunctor.CoGrothendieck.map chart ⋙ Pseudofunctor.CoGrothendieck.map comparison) (y : C)
        (b : D.obj.obj (op (s.obj y).base))
        (_ : pt (D.obj ⋙ forget AddCommGrpCat) (show ULift.{1} ((CategoryTheory.Pseudofunctor.ofPresheaf
          (D.obj ⋙ forget AddCommGrpCat)).obj ⟨op (s.obj y).base⟩) from (s.obj y).fiber).down = b),
        IsDualSectionClass F hF hStk site hX P (M.obj y).base
          (picardPointClass dual(hX, K) hP (M.obj y))
          (D.obj.map (square.hom.app y).base.op b) := by
  let v := bigFlatToSmallEtaleRingedTopos F hF hStk site hX
  let : (Sheaf.modulePullback Rₑ R𝒻 v).Additive := (Sheaf.modulePullback_preserves_kflat_and_quasi_iso Rₑ R𝒻 v).choose
  refine (exists_presentedRealization Rₑ R𝒻 v P.differential P.neg_locallyFree P.zero_locallyFree
    (HodgeAtoms.modulePullback_preserves_isFiniteLocallyFree Rₑ R𝒻 v P.neg P.neg_locallyFree)
    (HodgeAtoms.modulePullback_preserves_isFiniteLocallyFree Rₑ R𝒻 v P.zero P.zero_locallyFree) P.iso).elim fun ε h => ?_
  refine h.elim fun r hr => ?_
  refine ⟨r, ?_⟩
  refine pointClass_of_cycle_relation (SheafOfModules.toSheaf (ringCatSheaf R𝒻))
    _ _ _ ε _ hr.2.2 _ hr.2.1 _ hr.1 (IsDualSectionClass F hF hStk site hX P) ?_ hP
  refine fun W c b hh => ?_
  unfold IsDualSectionClass
  exact ⟨hr.2.1, hh⟩

set_option backward.isDefEq.respectTransparency false in
/-- A section represents the specified Picard class exactly when its degree-one cycle class agrees after applying the dual realization of the marked presentation. -/
theorem isDualSectionClass_iff (hX : IsDeligneMumford Xₛ)
    {K : DerivedCategory (SheafOfModules.{1} (ringCatSheaf Rₑ))} (P : GlobalTwoTermPresentation Xₛ hX K)
    (W : AsSmall.{1} (Pseudofunctor.CoGrothendieck F))
    (cl : ((DerivedCategory.homologyFunctor (Sheaf J𝒻 AddCommGrpCat.{1}) 1).obj
      ((SheafOfModules.toSheaf (ringCatSheaf R𝒻)).mapDerivedCategory.obj
        ((DmStackDualComplex F hF hStk site hX (bigFlatToSmallEtaleRingedTopos F hF hStk site hX)
          (HodgeAtoms.derivedSheafMonoidalClosedData R𝒻)).obj (op K)))).obj.obj (op W))
    (t : ((Sheaf.modulePullback Rₑ R𝒻 (bigFlatToSmallEtaleRingedTopos F hF hStk site hX)).obj P.neg.dual).val.obj (op W)) :
    IsDualSectionClass F hF hStk site hX P W cl t ↔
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
          (show (ComplexShape.up ℤ).Rel (-1) 0 by decide)).hom.op)).val.app (op W) t) := by
  rfl

end

end HodgeAtoms.Stack
