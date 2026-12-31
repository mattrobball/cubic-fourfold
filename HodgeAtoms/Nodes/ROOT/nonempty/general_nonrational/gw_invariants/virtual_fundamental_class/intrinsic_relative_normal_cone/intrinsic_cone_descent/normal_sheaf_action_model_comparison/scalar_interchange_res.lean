module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.scalar_interchange_laws
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.derived_comparison_cb_restriction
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

set_option backward.isDefEq.respectTransparency false in
include ld le in
/-- The scalar interchange respects restriction. -/
theorem scalarPushforwardInterchange_res :
  let forget := SheafOfModules.toSheaf (ringCatSheaf O)
  let d' : Arrow (Sheaf J AddCommGrpCat.{w}) := Arrow.mk (forget.map d.hom)
  let e' : Arrow (Sheaf J AddCommGrpCat.{w}) := Arrow.mk (forget.map e.hom)
  let Pd := abelianQuotientStack J d'.left d'.right d'.hom
  let Pe := abelianQuotientStack J e'.left e'.right e'.hom
  let scIso := fun (U : C) (s : O.obj.obj (op U)) => (scalarPushforwardInterchange O m Ld Le hLd hLe g hg U s).choose
  ∀ {U V : C} (f : V ⟶ U) (s : O.obj.obj (op U)) (x : Pd.obj ⟨op U⟩),
      (g.toStrongTrans.app ⟨op V⟩).toFunctor.map ((Ld.scalarRestriction f s).hom.app x) ≫
          (scIso V (O.obj.map f.op s)).hom.app ((Pd.map f.op.toLoc).toFunctor.obj x) ≫
          (Le.scalar V (O.obj.map f.op s)).map
            ((g.toStrongTrans.naturality f.op.toLoc).hom.toNatTrans.app x) =
        (g.toStrongTrans.naturality f.op.toLoc).hom.toNatTrans.app ((Ld.scalar U s).obj x) ≫
          (Pe.map f.op.toLoc).toFunctor.map ((scIso U s).hom.app x) ≫
          (Le.scalarRestriction f s).hom.app ((g.toStrongTrans.app ⟨op U⟩).toFunctor.obj x) := by
  intro forget d' e' Pd Pe scIso
  let hscIso_gen := fun (U : C) (s : O.obj.obj (op U)) => (scalarPushforwardInterchange O m Ld Le hLd hLe g hg U s).choose_spec
  let comm_d := hLd.comm
  let χ_d := hLd.chi
  let comm_e := hLe.comm
  let χ_e := hLe.chi
  intro U V f s x
  let r := O.obj.map f.op s
  have ed := ld.restrictionLaw f s
  have ee := le.restrictionLaw f s
  exact scalarCompatPushforwardRestriction hg f
    (Ld.scalar U s) (Ld.scalar V r) (Le.scalar U s) (Le.scalar V r)
    (_root_.SheafOfModules.sliceSMul d.left U s)
    (_root_.SheafOfModules.sliceSMul d.right U s) (comm_d U s)
    (_root_.SheafOfModules.sliceSMul d.left V r)
    (_root_.SheafOfModules.sliceSMul d.right V r) (comm_d V r)
    (_root_.SheafOfModules.sliceSMul e.left U s)
    (_root_.SheafOfModules.sliceSMul e.right U s) (comm_e U s)
    (_root_.SheafOfModules.sliceSMul e.left V r)
    (_root_.SheafOfModules.sliceSMul e.right V r) (comm_e V r)
    (χ_d U s) (χ_d V r) (χ_e U s) (χ_e V r)
    (scIso U s) (scIso V r) (Ld.scalarRestriction f s) (Le.scalarRestriction f s)
    ed.choose ee.choose (hscIso_gen U s) (hscIso_gen V r) x
    (ed.choose_spec.1 x) (ee.choose_spec.1 _)
    (ed.choose_spec.2 x) (ee.choose_spec.2 _)

end Transport

end HodgeAtoms.Stack
