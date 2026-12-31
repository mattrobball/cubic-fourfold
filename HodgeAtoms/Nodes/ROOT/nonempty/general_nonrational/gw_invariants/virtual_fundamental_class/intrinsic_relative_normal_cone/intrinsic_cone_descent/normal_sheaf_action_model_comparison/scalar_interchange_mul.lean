module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.scalar_interchange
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
  (ld : ∀ U : C, QuotientScalarOperationComparison.mul O (ringCatSheaf O).property d.hom U
    (hLd.comm U) (𝟭 _) (Ld.scalar U) (hLd.chi U) (Ld.scalarMul U))
  (le : ∀ U : C, QuotientScalarOperationComparison.mul O (ringCatSheaf O).property e.hom U
    (hLe.comm U) (𝟭 _) (Le.scalar U) (hLe.chi U) (Le.scalarMul U))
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
/-- The scalar interchange respects multiplication. -/
theorem scalarPushforwardInterchange_mul :
  let forget := SheafOfModules.toSheaf (ringCatSheaf O)
  let d' : Arrow (Sheaf J AddCommGrpCat.{w}) := Arrow.mk (forget.map d.hom)
  let e' : Arrow (Sheaf J AddCommGrpCat.{w}) := Arrow.mk (forget.map e.hom)
  let Pd := abelianQuotientStack J d'.left d'.right d'.hom
  let scIso := fun (U : C) (s : O.obj.obj (op U)) => (scalarPushforwardInterchange O m Ld Le hLd hLe g hg U s).choose
  ∀ (U : C) (s t : O.obj.obj (op U)) (x : Pd.obj ⟨op U⟩),
      (scIso U (s * t)).hom.app x ≫
          (Le.scalarMul U s t).hom.app ((g.toStrongTrans.app ⟨op U⟩).toFunctor.obj x) =
        (g.toStrongTrans.app ⟨op U⟩).toFunctor.map ((Ld.scalarMul U s t).hom.app x) ≫
          (scIso U s).hom.app ((Ld.scalar U t).obj x) ≫
          (Le.scalar U s).map ((scIso U t).hom.app x) := by
  intro forget d' e' Pd scIso
  let hscIso_gen := fun (U : C) (s : O.obj.obj (op U)) => (scalarPushforwardInterchange O m Ld Le hLd hLe g hg U s).choose_spec
  let hORing : Presheaf.IsSheaf J (O.obj ⋙ forget₂ CommRingCat.{w} RingCat.{w}) :=
    (ringCatSheaf O).property
  let comm_d := hLd.comm
  let χ_d := hLd.chi
  let comm_e := hLe.comm
  let χ_e := hLe.chi
  let Qd (U : C) := sliceQuotientObjects J d'.left d'.right d'.hom U
  let Qe (U : C) := sliceQuotientObjects J e'.left e'.right e'.hom U
  let h_d (U : C) (s : O.obj.obj (op U)) :=
    QuotientObject.pushforward (J := J.over U)
      (_root_.SheafOfModules.sliceSMul d.left U s)
      (_root_.SheafOfModules.sliceSMul d.right U s) (comm_d U s)
  let h_e (U : C) (s : O.obj.obj (op U)) :=
    QuotientObject.pushforward (J := J.over U)
      (_root_.SheafOfModules.sliceSMul e.left U s)
      (_root_.SheafOfModules.sliceSMul e.right U s) (comm_e U s)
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
      (_root_.SheafOfModules.sliceSMul e.right U s) (comm_e U s) f W p
  intro U s t x
  exact
      sliceQuotient_scalarCompat_mul (A := d'.left) (B := d'.right)
        (A' := e'.left) (B' := e'.right) (d := d'.hom) (e := e'.hom) (U := U) (g.toStrongTrans.app ⟨op U⟩).toFunctor
        (fun y W p => hg.sectionMap y W p) (fun {x y} u => hg.sectionMap_map (y := x) (y' := y) u)
        (Ld.scalar U (s * t)) (Ld.scalar U s) (Ld.scalar U t)
        (Le.scalar U (s * t)) (Le.scalar U s) (Le.scalar U t)
        (h_d U (s * t)) (h_d U s) (h_d U t)
        (h_e U (s * t)) (h_e U s) (h_e U t)
        (χ_d U (s * t)) (χ_d U s) (χ_d U t)
        (χ_e U (s * t)) (χ_e U s) (χ_e U t)
        (scIso U (s * t)) (scIso U s) (scIso U t)
        (Ld.scalarMul U s t) (Le.scalarMul U s t)
        (gen_d U (s * t)) (gen_d U s) (gen_d U t)
        (gen_e U (s * t)) (gen_e U s) (gen_e U t)
        (fun u W p => hgen_e_map U s u W p) x
        (hscIso_gen U (s * t) x) (hscIso_gen U s ((Ld.scalar U t).obj x)) (hscIso_gen U t x)
        (quotientScalarCompat_mul_gen O hORing d.hom U (comm_d U) (Ld.scalar U)
          (χ_d U) (Ld.scalarMul U) (ld U) s t x)
        (quotientScalarCompat_mul_gen O hORing e.hom U (comm_e U) (Le.scalar U)
          (χ_e U) (Le.scalarMul U) (le U) s t ((g.toStrongTrans.app ⟨op U⟩).toFunctor.obj x))

end Transport

end HodgeAtoms.Stack
