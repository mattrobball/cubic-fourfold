module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.derived_dual_picard_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.derived_dual_picard_map.api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_assignment
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_map_assignment.heq_transport

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option quotPrecheck false in
local notation "Xₛ(" F ", " hF ", " hStk ")" => StackOver.ofSlice F hF hStk
set_option quotPrecheck false in
local notation "Mₑ(" F ", " hF ", " hStk ")" =>
  SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing Xₛ(F, hF, hStk).X.toSchPseudofunctor))
set_option quotPrecheck false in
local notation "J𝒻(" F ", " site ")" =>
  (AsSmall.down : AsSmall.{1} (Pseudofunctor.CoGrothendieck F) ⥤ _).inducedTopology
    (StackBigFlatSite.siteTopology site)
set_option quotPrecheck false in
local notation "M𝒻(" site ")" =>
  SheafOfModules.{1} (ringCatSheaf (StackBigFlatSite.structureSheafAsSmall.{0, 1, 1} site))

attribute [-instance] CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_type_max in
set_option cleanup.letToHave false in
/-- Every morphism `φ : E ⟶ L` in the small étale derived category induces at least one
derived-dual Picard stack morphism `dmStackDualPicard L ⟶ dmStackDualPicard E`. -/
theorem exists_isDerivedDualPicardMap
    {S : Scheme.{0}}
    (F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1})
    (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hStk : F.IsStack (Scheme.fppfTopology.over S))
    (site : @StackBigFlatSite S F (fun T => hF (op T)))
    [GrothendieckTopology.HasSheafCompose J𝒻(F, site) (forget₂ CommRingCat.{1} RingCat.{1})]
    [HasSheafify J𝒻(F, site) AddCommGrpCat.{1}]
    [GrothendieckTopology.WEqualsLocallyBijective J𝒻(F, site) AddCommGrpCat.{1}]
    [HasDerivedCategory.{1} Mₑ(F, hF, hStk)]
    [HasDerivedCategory.{1} M𝒻(site)]
    [HasDerivedCategory.{1} (Sheaf J𝒻(F, site) AddCommGrpCat.{1})]
    (hX : IsDeligneMumford Xₛ(F, hF, hStk).X)
    (v : Sheaf.RingedToposMorphism
      (structureSheafCommRing Xₛ(F, hF, hStk).X.toSchPseudofunctor)
      (StackBigFlatSite.structureSheafAsSmall.{0, 1, 1} site))
    {E L : DerivedCategory Mₑ(F, hF, hStk)} (φ : E ⟶ L) :
    ∃ α : dmStackDualPicard F hF hStk site hX v L ⟶ dmStackDualPicard F hF hStk site hX v E,
      IsDerivedDualPicardMap F hF hStk site hX v E L φ α := by
  simp_rw [isDerivedDualPicardMap_iff]
  refine exists_localizedMaps_heq ?_ ?_ ?_ _
  · refine isDerivedPicardAssignment_exists_of_heq J𝒻(F, site)
      (derivedPicard_assignment J𝒻(F, site)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · exact homologicalComplex_eq_of_zero _ _ rfl
    · exact homologicalComplex_category_heq_of_zero _ _ rfl
    · exact rfl
    · exact HEq.rfl
    · exact transportedGoodTruncation_heq _ _ _ _ _ _ _ _
    · exact HEq.rfl
    · intro K₁ K₂ hK
      refine ofArrow_eq J𝒻(F, site) _ _ _ _ ?_
      exact functor_obj_eq_of_heq
        (homologicalComplex_eq_of_zero _ _ rfl)
        (homologicalComplex_category_heq_of_zero _ _ rfl)
        (transportedGoodTruncation_heq _ _ _ _ _ _ _ _) hK
    · intro K₁ K₂ hK
      refine quotientPicardRestriction_heq J𝒻(F, site) _ _ _ _ ?_
      exact functor_obj_eq_of_heq
        (homologicalComplex_eq_of_zero _ _ rfl)
        (homologicalComplex_category_heq_of_zero _ _ rfl)
        (transportedGoodTruncation_heq _ _ _ _ _ _ _ _) hK
  · rw [ddpm_dmStackDualPicard_eq_diagram]
  · rw [ddpm_dmStackDualPicard_eq_diagram]

end HodgeAtoms.Stack
