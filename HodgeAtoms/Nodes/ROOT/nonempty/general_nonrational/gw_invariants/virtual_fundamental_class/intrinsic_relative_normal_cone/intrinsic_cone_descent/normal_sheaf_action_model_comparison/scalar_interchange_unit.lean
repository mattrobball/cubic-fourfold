module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.scalar_interchange_laws
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.derived_picard_scalar_slice_equivalence.section_transport
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.derived_picard_scalar_slice_equivalence.pushforward_sections

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.scalar_interchange_zero_eta
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.scalar_interchange_unit_section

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
/-- The scalar interchange respects the monoidal unit. -/
theorem scalarPushforwardInterchange_unit :
  let forget := SheafOfModules.toSheaf (ringCatSheaf O)
  let _d' : Arrow (Sheaf J AddCommGrpCat.{w}) := Arrow.mk (forget.map d.hom)
  let _e' : Arrow (Sheaf J AddCommGrpCat.{w}) := Arrow.mk (forget.map e.hom)
  let scIso := fun (U : C) (s : O.obj.obj (op U)) => (scalarPushforwardInterchange O m Ld Le hLd hLe g hg U s).choose
  ∀ (U : C) (s : O.obj.obj (op U))
        (monG : @Functor.Monoidal _ _ (Ld.monoidal U) _ _ (Le.monoidal U)
          (g.toStrongTrans.app ⟨op U⟩).toFunctor),
      HEq monG (g.braided ⟨op U⟩).toMonoidal →
      (scIso U s).hom.app (@MonoidalCategoryStruct.tensorUnit _ _
          (Ld.monoidal U).toMonoidalCategoryStruct) ≫
          (Le.scalar U s).map (@Functor.OplaxMonoidal.η _ _ (Ld.monoidal U) _ _ (Le.monoidal U)
            (g.toStrongTrans.app ⟨op U⟩).toFunctor monG.toOplaxMonoidal) ≫
          @Functor.OplaxMonoidal.η _ _ (Le.monoidal U) _ _ (Le.monoidal U)
            (Le.scalar U s) (Le.scalarMonoidal U s).toOplaxMonoidal =
        (g.toStrongTrans.app ⟨op U⟩).toFunctor.map
            (@Functor.OplaxMonoidal.η _ _ (Ld.monoidal U) _ _ (Ld.monoidal U)
              (Ld.scalar U s) (Ld.scalarMonoidal U s).toOplaxMonoidal) ≫
          @Functor.OplaxMonoidal.η _ _ (Ld.monoidal U) _ _ (Le.monoidal U)
            (g.toStrongTrans.app ⟨op U⟩).toFunctor monG.toOplaxMonoidal := by
  intro forget d' e' scIso
  let Qd (U : C) := sliceQuotientObjects J d'.left d'.right d'.hom U
  let Qe (U : C) := sliceQuotientObjects J e'.left e'.right e'.hom U
  let h_d (U : C) (s : O.obj.obj (op U)) :=
    QuotientObject.pushforward (J := J.over U)
      (_root_.SheafOfModules.sliceSMul d.left U s)
      (_root_.SheafOfModules.sliceSMul d.right U s) (hLd.comm U s)
  let h_e (U : C) (s : O.obj.obj (op U)) :=
    QuotientObject.pushforward (J := J.over U)
      (_root_.SheafOfModules.sliceSMul e.left U s)
      (_root_.SheafOfModules.sliceSMul e.right U s) (hLe.comm U s)
  let gen_d (U : C) (s : O.obj.obj (op U))
      (x : Qd U) (W : Over U) (p : x.torsor.sheaf.obj.obj (op W)) :
      ((h_d U s).obj x).torsor.sheaf.obj.obj (op W) :=
    (x.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map
      (_root_.SheafOfModules.sliceSMul d.left U s))).hom.app (op W) p
  let gen_e (U : C) (s : O.obj.obj (op U))
      (x : Qe U) (W : Over U) (p : x.torsor.sheaf.obj.obj (op W)) :
      ((h_e U s).obj x).torsor.sheaf.obj.obj (op W) :=
    (x.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map
      (_root_.SheafOfModules.sliceSMul e.left U s))).hom.app (op W) p
  have hgen_e_map : ∀ (U : C) (s : O.obj.obj (op U)) {x y : Qe U} (f : x ⟶ y) (W : Over U)
      (p : x.torsor.sheaf.obj.obj (op W)),
      ((h_e U s).map f).toIso.hom.hom.hom.app (op W) (gen_e U s x W p) =
        gen_e U s y W (f.toIso.hom.hom.hom.app (op W) p) := by
    intro U s x y f W p
    exact QuotientObject.pushforward_map_toMap
      (_root_.SheafOfModules.sliceSMul e.left U s)
      (_root_.SheafOfModules.sliceSMul e.right U s) (hLe.comm U s) f W p
  intro U s monG hmonG
  let ud := transportedQuotientUnitSection (forget.map d.hom) U (Ld.monoidal U) (hLd.mon U)
  let ue := transportedQuotientUnitSection (forget.map e.hom) U (Le.monoidal U) (hLe.mon U)
  exact @sliceQuotient_scalarOnUnit_of_sections C _ J _ _ d'.left d'.right e'.left e'.right d'.hom e'.hom U
    (Ld.monoidal U) (Le.monoidal U) (g.toStrongTrans.app ⟨op U⟩).toFunctor monG
    (Ld.scalar U s) (Ld.scalarMonoidal U s) (Le.scalar U s) (Le.scalarMonoidal U s)
    (h_e U s) (hLe.chi U s) (scIso U s) (fun x W p => hg.sectionMap x W p) (gen_e U s)
    ud ue
    (fun W =>
      ((hLd.chi U s).inv.app (@MonoidalCategoryStruct.tensorUnit _ _
        (Ld.monoidal U).toMonoidalCategoryStruct)).toIso.hom.hom.hom.app (op W)
        (gen_d U s (@MonoidalCategoryStruct.tensorUnit _ _
          (Ld.monoidal U).toMonoidalCategoryStruct) W (ud W)))
    (fun f W p => hg.sectionMap_map f W p) (fun f W p => hgen_e_map U s f W p)
    (fun W => additiveQuotientPushforward_eta_unit_transported
      (fd := forget.map d.hom) (fe := forget.map e.hom)
      (show d' ⟶ e' from forget.mapArrow.map m)
      g hg U (Ld.monoidal U) (Le.monoidal U) (hLd.mon U) (hLe.mon U) monG hmonG W)
    (scalarPushforwardInterchange_unit_section O d.hom Ld hLd ld U s)
    (scalarPushforwardInterchange_unit_section O e.hom Le hLe le U s)
    (fun W => (scalarPushforwardInterchange O m Ld Le hLd hLe g hg U s).choose_spec
      (@MonoidalCategoryStruct.tensorUnit _ _ (Ld.monoidal U).toMonoidalCategoryStruct) W (ud W))

end Transport

end HodgeAtoms.Stack
