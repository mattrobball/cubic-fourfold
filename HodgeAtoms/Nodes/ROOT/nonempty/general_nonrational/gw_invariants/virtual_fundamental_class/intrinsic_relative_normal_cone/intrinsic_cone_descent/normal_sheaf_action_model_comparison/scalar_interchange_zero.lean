module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.scalar_interchange_laws
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.scalar_interchange_zero_unit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.scalar_interchange_zero_eta
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.scalar_interchange_zero_section
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.derived_picard_scalar_slice_equivalence.section_transport
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.derived_picard_scalar_slice_equivalence.pushforward_sections

public noncomputable section

set_option linter.style.haveILetI false

open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u v w

section Transport

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  (O : Sheaf J CommRingCat.{w})
  [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
  [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]
  {d e : Arrow (SheafOfModules.{w} (ringCatSheaf O))} (m : d ⟶ e)
  (Ld : StructureSheafLinearPicardStack J O
    (abelianQuotientStack J
      ((SheafOfModules.toSheaf (ringCatSheaf O)).obj d.left)
      ((SheafOfModules.toSheaf (ringCatSheaf O)).obj d.right)
      ((SheafOfModules.toSheaf (ringCatSheaf O)).map d.hom)))
  (Le : StructureSheafLinearPicardStack J O
    (abelianQuotientStack J
      ((SheafOfModules.toSheaf (ringCatSheaf O)).obj e.left)
      ((SheafOfModules.toSheaf (ringCatSheaf O)).obj e.right)
      ((SheafOfModules.toSheaf (ringCatSheaf O)).map e.hom)))
  (hLd : QuotientScalarWitness O d.hom Ld)
  (hLe : QuotientScalarWitness O e.hom Le)
  (ld : QuotientScalarLaws O d.hom Ld hLd)
  (le : QuotientScalarLaws O e.hom Le hLe)
  (g : (PicardStackDiagram.ofArrow J
      (Arrow.mk ((SheafOfModules.toSheaf (ringCatSheaf O)).map d.hom))).Hom
    (PicardStackDiagram.ofArrow J
      (Arrow.mk ((SheafOfModules.toSheaf (ringCatSheaf O)).map e.hom)))
    (quotientPicardRestriction J
      (Arrow.mk ((SheafOfModules.toSheaf (ringCatSheaf O)).map d.hom)))
    (quotientPicardRestriction J
      (Arrow.mk ((SheafOfModules.toSheaf (ringCatSheaf O)).map e.hom))))
  (hg : IsAdditiveQuotientPushforward J
    ((SheafOfModules.toSheaf (ringCatSheaf O)).mapArrow.map m :
      Arrow.mk ((SheafOfModules.toSheaf (ringCatSheaf O)).map d.hom) ⟶
      Arrow.mk ((SheafOfModules.toSheaf (ringCatSheaf O)).map e.hom)) g)

set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
include ld le in
/-- The scalar interchange respects zero. -/
theorem scalarPushforwardInterchange_zero :
  let forget := SheafOfModules.toSheaf (ringCatSheaf O)
  let d' : Arrow (Sheaf J AddCommGrpCat.{w}) := Arrow.mk (forget.map d.hom)
  let e' : Arrow (Sheaf J AddCommGrpCat.{w}) := Arrow.mk (forget.map e.hom)
  let Pd := abelianQuotientStack J d'.left d'.right d'.hom
  let scIso := fun (U : C) (s : O.obj.obj (op U)) => (scalarPushforwardInterchange O m Ld Le hLd hLe g hg U s).choose
  ∀ (U : C) (x : Pd.obj ⟨op U⟩)
        (monG : @Functor.Monoidal _ _ (Ld.monoidal U) _ _ (Le.monoidal U)
          (g.toStrongTrans.app ⟨op U⟩).toFunctor),
      HEq monG (g.braided ⟨op U⟩).toMonoidal →
      (scIso U 0).hom.app x ≫
          (Le.scalarZero U).hom.app ((g.toStrongTrans.app ⟨op U⟩).toFunctor.obj x) =
        (g.toStrongTrans.app ⟨op U⟩).toFunctor.map ((Ld.scalarZero U).hom.app x) ≫
          @Functor.OplaxMonoidal.η _ _ (Ld.monoidal U) _ _ (Le.monoidal U)
            (g.toStrongTrans.app ⟨op U⟩).toFunctor monG.toOplaxMonoidal := by
  intro forget d' e' Pd scIso U x monG hmonG
  exact @sliceQuotient_scalarCompat_zero C _ J _ _
    ((SheafOfModules.toSheaf (ringCatSheaf O)).obj d.left)
    ((SheafOfModules.toSheaf (ringCatSheaf O)).obj d.right)
    ((SheafOfModules.toSheaf (ringCatSheaf O)).obj e.left)
    ((SheafOfModules.toSheaf (ringCatSheaf O)).obj e.right)
    ((SheafOfModules.toSheaf (ringCatSheaf O)).map d.hom)
    ((SheafOfModules.toSheaf (ringCatSheaf O)).map e.hom)
    U (Ld.monoidal U) (Le.monoidal U)
    (g.toStrongTrans.app ⟨op U⟩).toFunctor monG
    (fun y W p => hg.sectionMap y W p) (fun u W p => hg.sectionMap_map u W p)
    (Ld.scalar U 0) (Le.scalar U 0)
    (QuotientObject.pushforward (J := J.over U)
      (_root_.SheafOfModules.sliceSMul d.left U 0)
      (_root_.SheafOfModules.sliceSMul d.right U 0) (hLd.comm U 0))
    (QuotientObject.pushforward (J := J.over U)
      (_root_.SheafOfModules.sliceSMul e.left U 0)
      (_root_.SheafOfModules.sliceSMul e.right U 0) (hLe.comm U 0))
    (hLd.chi U 0) (hLe.chi U 0) (scIso U 0) (Ld.scalarZero U) (Le.scalarZero U)
    (fun y W p => (y.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map
      (_root_.SheafOfModules.sliceSMul d.left U 0))).hom.app (op W) p)
    (fun y W p => (y.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map
      (_root_.SheafOfModules.sliceSMul e.left U 0))).hom.app (op W) p)
    (transportedQuotientUnitSection
      ((SheafOfModules.toSheaf (ringCatSheaf O)).map d.hom) U (Ld.monoidal U) (hLd.mon U))
    (transportedQuotientUnitSection
      ((SheafOfModules.toSheaf (ringCatSheaf O)).map e.hom) U (Le.monoidal U) (hLe.mon U))
    x ((scalarPushforwardInterchange O m Ld Le hLd hLe g hg U 0).choose_spec x)
    (scalarPushforwardInterchange_zero_section O d.hom Ld hLd ld U x)
    (scalarPushforwardInterchange_zero_section O e.hom Le hLe le U
      ((g.toStrongTrans.app ⟨op U⟩).toFunctor.obj x))
    (fun W => additiveQuotientPushforward_eta_unit_transported
      (fd := (SheafOfModules.toSheaf (ringCatSheaf O)).map d.hom)
      (fe := (SheafOfModules.toSheaf (ringCatSheaf O)).map e.hom)
      ((SheafOfModules.toSheaf (ringCatSheaf O)).mapArrow.map m :
        Arrow.mk ((SheafOfModules.toSheaf (ringCatSheaf O)).map d.hom) ⟶
        Arrow.mk ((SheafOfModules.toSheaf (ringCatSheaf O)).map e.hom))
      g hg U (Ld.monoidal U) (Le.monoidal U) (hLd.mon U) (hLe.mon U) monG hmonG W)

end Transport

end HodgeAtoms.Stack
