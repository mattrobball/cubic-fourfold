module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.atlas_class
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.dm_stack_dual_complex_public.DmStackDualComplex
public import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf3.slice_total_comparison
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.signed_section_map
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.roof_section
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.closed_substack_class.slice_forget
import all HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.signed_section_map
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.flat_section.picard.eval
import all HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.flat_section.picard.eval
public section

set_option autoImplicit false
set_option cleanup.letToHave false

open CategoryTheory.MonoidalCategory CategoryTheory.Limits AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory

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

set_option backward.isDefEq.respectTransparency false in
theorem markedPicardRoofValue (hX : IsDeligneMumford (StackOver.ofSlice F hF hStk).X) (L : DerivedCategory (SheafOfModules.{1} (ringCatSheaf Rₑ)))
    (Krep : CochainComplex (SheafOfModules.{1} (ringCatSheaf R𝒻)) ℤ)
    (representativeMap : picardStackOfComplex J𝒻 (((SheafOfModules.toSheaf (ringCatSheaf R𝒻)).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj Krep) ⟶ Pic(hX, L)) :
    IsChosenRepresentativeMap F hF hStk site hX L Krep representativeMap →
  let J := J𝒻
  let Fl := SheafOfModules.{1} (ringCatSheaf R𝒻)
  let KL := (DmStackDualComplex F hF hStk site hX (bigFlatToSmallEtaleRingedTopos F hF hStk site hX)
    (HodgeAtoms.derivedSheafMonoidalClosedData R𝒻)).obj (op L)
  let forgetAb := SheafOfModules.toSheaf (ringCatSheaf R𝒻)
  let abDerived := forgetAb.mapDerivedCategory.obj KL
  let K := (forgetAb.mapHomologicalComplex (ComplexShape.up ℤ)).obj Krep
  let R := Rₑ
  let O := R𝒻
  let v := bigFlatToSmallEtaleRingedTopos F hF hStk site hX
  ∀ (Et : SchemeChartEtaleObjectData (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor)
    (V : AsSmall.{1} F.CoGrothendieck)
    [HasSheafify (J.over V) AddCommGrpCat.{1}]
    [(J.over V).WEqualsLocallyBijective AddCommGrpCat.{1}]
    [HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf (O.over V)))]
    [PreservesFiniteLimits (SheafOfModules.overFunctor.{1} (ringCatSheaf R𝒻) V)]
    [PreservesFiniteColimits (SheafOfModules.overFunctor.{1} (ringCatSheaf R𝒻) V)]
    [(SheafOfModules.overFunctor.{1} (ringCatSheaf R𝒻) V).Additive],
  let U := Et.object
  ∀ [HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf (R.over U)))]
    [PreservesFiniteLimits (SheafOfModules.overFunctor.{1} (ringCatSheaf R) U)]
    [PreservesFiniteColimits (SheafOfModules.overFunctor.{1} (ringCatSheaf R) U)]
    [(SheafOfModules.overFunctor.{1} (ringCatSheaf R) U).Additive]
    (rEt : Sheaf.RingedToposMorphism R (R.over U))
    (rFl : Sheaf.RingedToposMorphism O (O.over V))
    (vU : Sheaf.RingedToposMorphism (R.over U) (O.over V))
    (square : Sheaf.RingedToposMorphism.Iso
      (Sheaf.RingedToposMorphism.comp rEt vU) (Sheaf.RingedToposMorphism.comp v rFl))
    (restrictionEt : Sheaf.modulePullback R (R.over U) rEt ≅
      SheafOfModules.overFunctor (ringCatSheaf R) U)
    (restrictionFl : Sheaf.modulePullback O (O.over V) rFl ≅
      SheafOfModules.overFunctor (ringCatSheaf O) V)
    {I G : SheafOfModules.{1} (ringCatSheaf (O.over V))} (dFlat : I ⟶ G)
    (Q : DerivedCategory Fl) (d : KL ⟶ Q)
    (hP : IsPicardStackOf abDerived Pic(hX, L)),
    let FlU := SheafOfModules.{1} (ringCatSheaf (O.over V))
    let dualOn := Arrow.mk ((MonoidalClosed.internalHom.flip.obj (𝟙_ FlU)).map dFlat.op)
    let ad := (SheafOfModules.toSheaf (ringCatSheaf (O.over V))).mapArrow.obj dualOn
    let BQ := abelianQuotientStack (J.over V) ad.left ad.right ad.hom
    let P₀ := picardStackOfComplex J K
    let Pchart := (Over.forget V).op.toPseudofunctor.comp P₀
    let forgetSlice := sliceTotalComparison P₀ V ⋙ CostructuredArrow.proj (Pseudofunctor.CoGrothendieck.forget P₀) V
    let H₀ := DerivedCategory.homologyFunctor Fl 1
    ∀ (lin : StructureSheafLinearPicardStack (J.over V) (O.over V) Pchart)
      (φ : BQ ⟶ Pchart)
      (chart : NormalChartTransitivityData ((Sheaf.moduleDirectImage vU).map dFlat)
        ((SheafOfModules.overFunctor.{1} (ringCatSheaf R) U).mapDerivedCategory (C₁ := SheafOfModules.{1} (ringCatSheaf R)) (C₂ := SheafOfModules.{1} (ringCatSheaf (R.over U))) |>.obj L)),
      normalChartPicardRoof U V R O v rEt rFl vU square restrictionEt restrictionFl L Krep dFlat
        dualOn lin φ chart →
    ∀ (u : BQ.CoGrothendieck) (z : (Pic(hX, L)).CoGrothendieck),
      (z ≅ (Pseudofunctor.CoGrothendieck.map φ ⋙ forgetSlice ⋙
        Pseudofunctor.CoGrothendieck.map representativeMap).obj u) →
    ∀ m : (SheafOfModules.dual I).val.obj (op u.base),
      quotientObjectClass u.base
        (show sliceQuotientObjects (J.over V) ad.left ad.right ad.hom u.base from u.fiber) =
          (cokernel.π ad.hom).hom.app (op u.base) m →
    ∃ (y : SheafOfModules.dual I ⟶ (SheafOfModules.overFunctor (ringCatSheaf O) V).obj (H₀.obj Q))
      (j : z.base ≅ u.base.left),
      markedSignedSectionMap U V R O v rEt rFl vU square restrictionEt restrictionFl L dFlat
        (P := KL) (Q := Q) d y chart ∧
      markedRoofSectionEval F hF hStk site hX L Q d hP z =
      (H₀.obj Q).val.map j.hom.op (y.val.app (op u.base) m) := by
  intro hrep J Fl KL forgetAb abDerived K R O v Et V sh wl der pl pc add U etDer pel pec ae
  intro rEt rFl vU square restrictionEt restrictionFl I G dFlat Q d hP
  intro FlU dualOn ad BQ P₀ Pchart forgetSlice H₀ lin φ chart hr u z hi m hm
  refine (markedRoofSection U V R O v rEt rFl vU square restrictionEt restrictionFl L Krep
    dFlat lin φ chart hr).elim fun hK hh => hh.elim fun restriction hh =>
      hh.elim fun θ hh => hh.elim fun hr hh => hh.elim fun hθ hv => ?_
  refine (HodgeAtoms.exists_overFunctor_toSheaf_iso (ringCatSheaf O) V).elim fun σ hσ => ?_
  let EtU := SheafOfModules.{1} (ringCatSheaf (R.over U))
  letI := derived_monoidal_structure O
  letI := derived_monoidal_structure (O.over V)
  letI := (derivedSheafMonoidalClosed O).some
  letI := (derivedSheafMonoidalClosed (O.over V)).some
  let sliceModules : SheafOfModules.{1} (ringCatSheaf O) ⥤ FlU :=
    SheafOfModules.overFunctor.{1} (ringCatSheaf O) V
  let restrictFl := sliceModules.mapDerivedCategory
    (C₁ := SheafOfModules.{1} (ringCatSheaf O)) (C₂ := FlU)
  let Dglobal : (DerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf R)))ᵒᵖ ⥤
      DerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf O)) :=
    (Sheaf.ringedToposTotalLeftPullback R O v).op ⋙ (MonoidalClosed.internalHom.flip).obj (𝟙_ _)
  let Dslice : (DerivedCategory.{1} EtU)ᵒᵖ ⥤ DerivedCategory.{1} FlU :=
    (Sheaf.ringedToposTotalLeftPullback (R.over U) (O.over V) vU).op ⋙
      (MonoidalClosed.internalHom.flip).obj (𝟙_ _)
  let pulledL := (Sheaf.ringedToposTotalLeftPullback R O v).obj L
  let chosenDual : DerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf O)) :=
    (@ihom _ _ _ pulledL ((derivedSheafMonoidalClosedData O).closed pulledL)).obj (𝟙_ _)
  let dualComparison : chosenDual ≅ Dglobal.obj (op L) := by
    exact ((@ihom.adjunction _ _ _ pulledL
      ((derivedSheafMonoidalClosedData O).closed pulledL)).rightAdjointUniq
        (@ihom.adjunction _ _ _ pulledL
          ((derivedSheafMonoidalClosed O).some.closed pulledL))).app (𝟙_ _)
  let y := derivedCycleClass ((cochainDoubleFunctor FlU 0).obj dualOn)
      (doubleInclusion dualOn) (doubleInclusion_d dualOn) ≫
    (DerivedCategory.homologyFunctor FlU 1).map
      (θ ≫ Dslice.map chart.conormalMap.op ≫ restriction.hom)
  letI : HasDerivedCategory.{1} (SheafOfModules.{1} ((ringCatSheaf O).over V)) := der
  have hval := markedAtlasClass F hF hStk site hX L Krep representativeMap hrep V
    (Dglobal.obj (op L)) Q dualComparison d hP σ hσ (SheafOfModules.dual I)
    ad.left ad.hom u φ z hi y m hm (fun γ _ hγ => hv σ hσ γ hγ)
  unfold markedRoofSectionEval
  refine hval.elim fun j hj => ?_
  refine ⟨y ≫ (DerivedCategory.homologyFunctor FlU 1).map (restrictFl.map (dualComparison.inv ≫ d)) ≫
      (sliceModules.mapDerivedCategoryCompHomologyFunctorIso 1).hom.app Q, j, ?_, hj⟩
  unfold markedSignedSectionMap
  exact ⟨restriction, θ, hr, hθ, d, rfl, HEq.rfl⟩

end HodgeAtoms.Stack
