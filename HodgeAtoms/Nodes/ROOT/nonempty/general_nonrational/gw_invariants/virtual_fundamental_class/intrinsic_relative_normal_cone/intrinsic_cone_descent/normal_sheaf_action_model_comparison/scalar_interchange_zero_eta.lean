module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.scalar_interchange_zero_unit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.scalar_interchange_zero_unit.api

public noncomputable section

set_option linter.style.haveILetI false

open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite

namespace HodgeAtoms.Stack

universe u v w

set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
/-- The oplax unit of an additive quotient pushforward carries the transported left unit section of
the source Picard unit to the transported left unit section of the target Picard unit. -/
theorem additiveQuotientPushforward_eta_unit_transported
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
    [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]
    {A B A' B' : Sheaf J AddCommGrpCat.{w}} {fd : A ⟶ B} {fe : A' ⟶ B'}
    (sq : Arrow.mk fd ⟶ Arrow.mk fe)
    (g : (PicardStackDiagram.ofArrow J (Arrow.mk fd)).Hom (PicardStackDiagram.ofArrow J (Arrow.mk fe))
      (quotientPicardRestriction J (Arrow.mk fd)) (quotientPicardRestriction J (Arrow.mk fe)))
    (hg : IsAdditiveQuotientPushforward J sq g) (U : C)
    (monD : MonoidalCategory (sliceQuotientObjects J A B fd U))
    (monE : MonoidalCategory (sliceQuotientObjects J A' B' fe U))
    (hMD : monD = quotientPicardMonoidal J (Arrow.mk fd) ⟨op U⟩)
    (hME : monE = quotientPicardMonoidal J (Arrow.mk fe) ⟨op U⟩)
    (monG : @Functor.Monoidal _ _ monD _ _ monE (g.toStrongTrans.app ⟨op U⟩).toFunctor)
    (hmonG : HEq monG (g.braided ⟨op U⟩).toMonoidal)
    (W : Over U) :
    (@Functor.OplaxMonoidal.η _ _ monD _ _ monE
      (g.toStrongTrans.app ⟨op U⟩).toFunctor monG.toOplaxMonoidal).toIso.hom.hom.hom.app (op W)
      (hg.sectionMap (@MonoidalCategoryStruct.tensorUnit _ _ monD.toMonoidalCategoryStruct) W
        (transportedQuotientUnitSection fd U monD hMD W)) =
      transportedQuotientUnitSection fe U monE hME W := by
  subst hMD; subst hME
  obtain rfl := eq_of_heq hmonG
  rw [transportedQuotientUnitSection_def, transportedQuotientUnitSection_def]
  letI : MonoidalCategory (sliceQuotientObjects J A B fd U) :=
    quotientPicardMonoidal J (Arrow.mk fd) ⟨op U⟩
  letI : MonoidalCategory (sliceQuotientObjects J A' B' fe U) :=
    quotientPicardMonoidal J (Arrow.mk fe) ⟨op U⟩
  let G : sliceQuotientObjects J A B fd U ⥤ sliceQuotientObjects J A' B' fe U :=
    (g.toStrongTrans.app ⟨op U⟩).toFunctor
  letI : G.Monoidal := (g.braided ⟨op U⟩).toMonoidal
  let unitSpec_d :=
    ((abelianQuotientStack_picardStructure J A B fd).choose_spec.choose_spec.choose_spec.1 U).2.2.2.1
  let unitSpec_e :=
    ((abelianQuotientStack_picardStructure J A' B' fe).choose_spec.choose_spec.choose_spec.1 U).2.2.2.1
  refine @sliceQuotient_monoidal_eta_section C _ J _ _ A B A' B' fd fe U G
    (g.braided ⟨op U⟩).toMonoidal
    (fun x W p => hg.sectionMap x W p)
    (fun f W p => hg.sectionMap_map f W p)
    (fun x y W p q => hg.sectionMap_ten U x y W p q)
    W _ ?_ _ ?_
  · intro y q; rw [quotientPicardSection_eq_choose]; exact (unitSpec_d.choose_spec y W q).1
  · intro y q; rw [quotientPicardSection_eq_choose]; exact (unitSpec_e.choose_spec y W q).1

end HodgeAtoms.Stack
