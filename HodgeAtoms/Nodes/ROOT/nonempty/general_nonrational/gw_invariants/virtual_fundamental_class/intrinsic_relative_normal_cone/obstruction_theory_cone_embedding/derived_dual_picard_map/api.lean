module

public import HodgeAtoms.Nodes.Concepts.dm_cotangent_identity_square_iso
public import HodgeAtoms.Nodes.Concepts.dm_cotangent_identity_square_iso_self
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.derived_dual_picard_map
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.derived_dual_picard_map
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.dm_stack_dual_picard
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_slice_data
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_assignment
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_of_derived_complex.api
public import HodgeAtoms.Nodes.«def».stack_layer.cogrothendieck_precomp.is_equivalence
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.derived_picard_scalar_slice_equivalence.app_equivalence
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_map_assignment.heq_transport

public noncomputable section

open CategoryTheory CategoryTheory.Bicategory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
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

section Pic
variable {S : Scheme.{0}}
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

attribute [-instance] CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_type_max

set_option cleanup.letToHave false in
theorem ddpm_dmStackDualPicard_eq_picardStackOfDerivedComplex (L : DerivedCategory Mₑ(F, hF, hStk)) :
    dmStackDualPicard F hF hStk site hX v L = picardStackOfDerivedComplex J𝒻(F, site) ((SheafOfModules.toSheaf (ringCatSheaf site.structureSheafAsSmall.{0, 1, 1})).mapDerivedCategory.obj ((DmStackDualComplex F hF hStk site hX v (HodgeAtoms.derivedSheafMonoidalClosedData (site.structureSheafAsSmall.{0, 1, 1}))).obj (op L))) := by
  delta dmStackDualPicard
  exact rfl

set_option cleanup.letToHave false in
theorem ddpm_dmStackDualPicard_eq_diagram (L : DerivedCategory Mₑ(F, hF, hStk)) :
    dmStackDualPicard F hF hStk site hX v L = (derivedPicardDiagram J𝒻(F, site)
      ((DerivedCategory.Q (C := Sheaf J𝒻(F, site) AddCommGrpCat.{1})).objPreimage
        ((SheafOfModules.toSheaf (ringCatSheaf site.structureSheafAsSmall.{0, 1, 1})).mapDerivedCategory.obj ((DmStackDualComplex F hF hStk site hX v (HodgeAtoms.derivedSheafMonoidalClosedData (site.structureSheafAsSmall.{0, 1, 1}))).obj (op L))))).diagram := by
  rw [ddpm_dmStackDualPicard_eq_picardStackOfDerivedComplex, picardStackOfDerivedComplex_eq_diagram]

attribute [local irreducible] transportComplexZero in
set_option cleanup.letToHave false in
/-- Unfolding equivalence for `IsDerivedDualPicardMap`, expressed in the canonical abelian
zero-morphism instance of `derivedPicard_assignment`. -/
theorem isDerivedDualPicardMap_iff {E L : DerivedCategory Mₑ(F, hF, hStk)} (φ : E ⟶ L)
    (α : dmStackDualPicard F hF hStk site hX v L ⟶ dmStackDualPicard F hF hStk site hX v E) :
    IsDerivedDualPicardMap F hF hStk site hX v E L φ α ↔
      let dual := DmStackDualComplex F hF hStk site hX v
        (HodgeAtoms.derivedSheafMonoidalClosedData (site.structureSheafAsSmall.{0, 1, 1}))
      let forgetAb := SheafOfModules.toSheaf (ringCatSheaf site.structureSheafAsSmall.{0, 1, 1})
      let DL := forgetAb.mapDerivedCategory.obj (dual.obj (op L))
      let DE := forgetAb.mapDerivedCategory.obj (dual.obj (op E))
      let Q := DerivedCategory.Q (C := Sheaf J𝒻(F, site) AddCommGrpCat.{1})
      let f := (Q.objObjPreimageIso DL).hom ≫
        forgetAb.mapDerivedCategory.map (dual.map φ.op) ≫ (Q.objObjPreimageIso DE).inv
      let J := J𝒻(F, site)
      let H := derivedPicardDiagram J
      let T : @CochainComplex (Sheaf J AddCommGrpCat.{1}) _
          (@Preadditive.preadditiveHasZeroMorphisms _ _
            (inferInstance : Abelian (Sheaf J AddCommGrpCat.{1})).toPreadditive) ℤ _ _ ⥤
          Arrow (Sheaf J AddCommGrpCat.{1}) :=
        transportedGoodTruncationArrow (A := Sheaf J AddCommGrpCat.{1})
          (@Preadditive.preadditiveHasZeroMorphisms _ _
            (inferInstance : Abelian (Sheaf J AddCommGrpCat.{1})).toPreadditive)
      let h : ∀ K, (H K).Transition := fun K => by
        change (PicardStackDiagram.ofArrow J _).Transition
        exact @quotientPicardRestriction _ _ J _ _ _
      ∃ (maps : PicardStackDiagram.LocalizedMaps H h Q.obj)
        (chain : ∀ {K L}, (K ⟶ L) → (H K).Hom (H L) (h K) (h L)),
        IsDerivedPicardAssignment J T Q H h (@maps) (@chain) ∧ HEq α (maps f).toStrongTrans := by
  delta IsDerivedDualPicardMap
  refine isDerivedPicardAssignment_iff_of_heq J𝒻(F, site) α ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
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
  · exact HEq.rfl
  · exact HEq.rfl
  · exact HEq.rfl

end Pic
end HodgeAtoms.Stack
