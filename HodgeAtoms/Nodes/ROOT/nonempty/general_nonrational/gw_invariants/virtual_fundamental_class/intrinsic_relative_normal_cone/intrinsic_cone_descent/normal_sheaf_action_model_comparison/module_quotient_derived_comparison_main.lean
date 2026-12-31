module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.scalar_interchange_laws
public import HodgeAtoms.Nodes.«def».picard_stack_scalar_compatible_morphism
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.additive_quotient_pushforward
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.quotient_linear_scalar_compatibility
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.additive_quotient_pushforward_public.existsAdditiveQuotientPushforward
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.scalar_interchange_res
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.scalar_interchange_one
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.scalar_interchange_mul
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.scalar_interchange_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.scalar_interchange_unit

public noncomputable section

set_option linter.style.haveILetI false

open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u v w

set_option backward.isDefEq.respectTransparency false in
/-- A fixed additive quotient pushforward acquires scalar compatibility from
the five identities for its interchange on sections. -/
theorem exists_scalarCompatible_of_quotientScalarLaws
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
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
      Arrow.mk ((SheafOfModules.toSheaf (ringCatSheaf O)).map e.hom)) g) :
    ∃ (F : PicardStackMorphism
        (abelianQuotientStack J
          ((SheafOfModules.toSheaf (ringCatSheaf O)).obj d.left)
          ((SheafOfModules.toSheaf (ringCatSheaf O)).obj d.right)
          ((SheafOfModules.toSheaf (ringCatSheaf O)).map d.hom))
        (abelianQuotientStack J
          ((SheafOfModules.toSheaf (ringCatSheaf O)).obj e.left)
          ((SheafOfModules.toSheaf (ringCatSheaf O)).obj e.right)
          ((SheafOfModules.toSheaf (ringCatSheaf O)).map e.hom))
        (fun c => Ld.monoidal c.as.unop) (fun c => Le.monoidal c.as.unop)
        (fun c => Ld.symmetric c.as.unop) (fun c => Le.symmetric c.as.unop)
        (fun f => Ld.restrictionMonoidal f) (fun f => Le.restrictionMonoidal f)),
      Nonempty (PicardStackScalarCompatibility Ld Le F) ∧
      F.toStrongTrans = g.toStrongTrans := by
  let forget := SheafOfModules.toSheaf (ringCatSheaf O)
  let d' : Arrow (Sheaf J AddCommGrpCat.{w}) := Arrow.mk (forget.map d.hom)
  let e' : Arrow (Sheaf J AddCommGrpCat.{w}) := Arrow.mk (forget.map e.hom)
  have mk := mk_picardStackMorphism_of_eq O Ld Le
      (quotientPicardMonoidal J d') (quotientPicardSymmetric J d')
      (fun {_ _} f => quotientPicardRestriction J d' f)
      (quotientPicardMonoidal J e') (quotientPicardSymmetric J e')
      (fun {_ _} f => quotientPicardRestriction J e' f)
      hLd.mon hLd.sym (fun {_ _} f => hLd.res f) hLe.mon hLe.sym (fun {_ _} f => hLe.res f)
  have cells := mk
      g (fun U s => (scalarPushforwardInterchange O m Ld Le hLd hLe g hg U s).choose)
  exact cells
      (fun {_ _} f => scalarPushforwardInterchange_res O m Ld Le hLd hLe ld le g hg f)
      (scalarPushforwardInterchange_one O m Ld Le hLd hLe
        (fun U => (ld.operations U).1) (fun U => (le.operations U).1) g hg)
      (scalarPushforwardInterchange_mul O m Ld Le hLd hLe
        (fun U => (ld.operations U).2.2.1) (fun U => (le.operations U).2.2.1) g hg)
      (scalarPushforwardInterchange_zero O m Ld Le hLd hLe ld le g hg)
      (scalarPushforwardInterchange_unit O m Ld Le hLd hLe ld le g hg)

set_option backward.isDefEq.respectTransparency false in
/-- A morphism of arrows of sheaves of `O`-modules induces a scalar-compatible Picard stack
morphism between any two structure-sheaf-linear Picard structures on their abelian quotient
stacks satisfying `QuotientLinearScalarCompatibility`, with underlying strong transformation
equal to the chosen additive quotient pushforward. -/
theorem exists_scalarCompatible_pushforward_of_moduleArrowHom
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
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
    (hLd : QuotientLinearScalarCompatibility O d.hom Ld)
    (hLe : QuotientLinearScalarCompatibility O e.hom Le) :
    ∃ (F : PicardStackMorphism
        (abelianQuotientStack J
          ((SheafOfModules.toSheaf (ringCatSheaf O)).obj d.left)
          ((SheafOfModules.toSheaf (ringCatSheaf O)).obj d.right)
          ((SheafOfModules.toSheaf (ringCatSheaf O)).map d.hom))
        (abelianQuotientStack J
          ((SheafOfModules.toSheaf (ringCatSheaf O)).obj e.left)
          ((SheafOfModules.toSheaf (ringCatSheaf O)).obj e.right)
          ((SheafOfModules.toSheaf (ringCatSheaf O)).map e.hom))
        (fun c => Ld.monoidal c.as.unop) (fun c => Le.monoidal c.as.unop)
        (fun c => Ld.symmetric c.as.unop) (fun c => Le.symmetric c.as.unop)
        (fun f => Ld.restrictionMonoidal f) (fun f => Le.restrictionMonoidal f)),
      Nonempty (PicardStackScalarCompatibility Ld Le F) ∧
      ∃ g : (PicardStackDiagram.ofArrow J
          ((SheafOfModules.toSheaf (ringCatSheaf O)).mapArrow.obj d)).Hom
        (PicardStackDiagram.ofArrow J
          ((SheafOfModules.toSheaf (ringCatSheaf O)).mapArrow.obj e))
        (quotientPicardRestriction J _) (quotientPicardRestriction J _),
        IsAdditiveQuotientPushforward J
          ((SheafOfModules.toSheaf (ringCatSheaf O)).mapArrow.map m) g ∧
        F.toStrongTrans = g.toStrongTrans := by
  let forget := SheafOfModules.toSheaf (ringCatSheaf O)
  let d' : Arrow (Sheaf J AddCommGrpCat.{w}) := Arrow.mk (forget.map d.hom)
  let e' : Arrow (Sheaf J AddCommGrpCat.{w}) := Arrow.mk (forget.map e.hom)
  let sq : d' ⟶ e' := forget.mapArrow.map m
  obtain ⟨g, hg⟩ := existsAdditiveQuotientPushforward J sq
  obtain ⟨hLd, ld⟩ := exists_quotientScalarWitness O d.hom Ld hLd
  obtain ⟨hLe, le⟩ := exists_quotientScalarWitness O e.hom Le hLe
  obtain ⟨F, hF, htr⟩ := exists_scalarCompatible_of_quotientScalarLaws O m Ld Le hLd hLe ld le g hg
  exact ⟨F, hF, transport_additivePushforward_arrow rfl rfl sq
    ((SheafOfModules.toSheaf (ringCatSheaf O)).mapArrow.map m) HEq.rfl g hg F.toStrongTrans
    (heq_of_eq htr)⟩

end HodgeAtoms.Stack
