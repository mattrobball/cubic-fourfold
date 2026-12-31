module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.derived_dual_picard_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.dm_stack_dual_complex_public.DmStackDualComplex.eq_comp.api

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

open MonoidalCategory MonoidalClosed
set_option cleanup.letToHave false in
/-- The derived dual Picard map acts through the assignment on the explicit
internal Hom of the pulled-back target, with its chosen representative. -/
theorem isDerivedDualPicardMap_chart {E L : DerivedCategory Mₑ(F, hF, hStk)} (φ : E ⟶ L)
    (α : dmStackDualPicard F hF hStk site hX v L ⟶ dmStackDualPicard F hF hStk site hX v E) :
    IsDerivedDualPicardMap F hF hStk site hX v E L φ α ↔
      let R := structureSheafCommRing Xₛ(F, hF, hStk).X.toSchPseudofunctor
      let T := StackBigFlatSite.structureSheafAsSmall.{0, 1, 1} site
      letI := derived_monoidal_structure T
      let pulledL := (Sheaf.ringedToposTotalLeftPullback R T v).obj L
      let chosenDual : DerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf T)) :=
        (@ihom _ _ _ pulledL ((derivedSheafMonoidalClosedData T).closed pulledL)).obj (𝟙_ _)
      let Dchosen : (DerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf R)))ᵒᵖ ⥤
          DerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf T)) :=
        (Sheaf.ringedToposTotalLeftPullback R T v).op ⋙
          (@MonoidalClosed.internalHom _ _ _ (derivedSheafMonoidalClosedData T)).flip.obj (𝟙_ _)
      let forgetAb := SheafOfModules.toSheaf (ringCatSheaf site.structureSheafAsSmall.{0, 1, 1})
      let DL := forgetAb.mapDerivedCategory.obj chosenDual
      let DE := forgetAb.mapDerivedCategory.obj (Dchosen.obj (op E))
      let Q := DerivedCategory.Q (C := Sheaf J𝒻(F, site) AddCommGrpCat.{1})
      let f := (Q.objObjPreimageIso DL).hom ≫
        forgetAb.mapDerivedCategory.map (Dchosen.map φ.op) ≫ (Q.objObjPreimageIso DE).inv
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
  rw [isDerivedDualPicardMap_iff, DmStackDualComplex_eq_comp F hF hStk site hX v
    (derivedSheafMonoidalClosedData (StackBigFlatSite.structureSheafAsSmall.{0, 1, 1} site))]
  constructor <;> rintro ⟨maps, chain, h, he⟩ <;> refine ⟨maps, chain, h, ?_⟩
  all_goals
    dsimp (config := { zeta := true }) only [Functor.comp_obj, Functor.flip_obj_obj, Functor.op_obj, MonoidalClosed.internalHom, unop_op] at he ⊢
    with_reducible_and_instances exact he

end Pic
end HodgeAtoms.Stack
