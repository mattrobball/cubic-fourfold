module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».structure_sheaf_linear_picard_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_pseudofunctor_public.abelianQuotientStack
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_diagram_public.ofArrow

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.module_quotient_derived_comparison

public noncomputable section

set_option linter.style.haveILetI false

open CategoryTheory Limits MonoidalCategory Opposite
open scoped Bicategory Pseudofunctor.StrongTrans
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u v w

section Unpack

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  (O : Sheaf J CommRingCat.{w})
  [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
  [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]
  {M₀ M₁ : SheafOfModules.{w} (ringCatSheaf O)} (d : M₀ ⟶ M₁)
  (L : StructureSheafLinearPicardStack J O
    (abelianQuotientStack J
      ((SheafOfModules.toSheaf (ringCatSheaf O)).obj M₀)
      ((SheafOfModules.toSheaf (ringCatSheaf O)).obj M₁)
      ((SheafOfModules.toSheaf (ringCatSheaf O)).map d)))

/-- Selected witnesses for a compatible scalar action on a quotient stack. -/
structure QuotientScalarWitness where
  mon : ∀ U : C, L.monoidal U = quotientPicardMonoidal J
    (Arrow.mk ((SheafOfModules.toSheaf (ringCatSheaf O)).map d)) ⟨op U⟩
  sym : ∀ U : C, HEq (L.symmetric U) (quotientPicardSymmetric J
    (Arrow.mk ((SheafOfModules.toSheaf (ringCatSheaf O)).map d)) ⟨op U⟩)
  res : ∀ ⦃U V : LocallyDiscrete Cᵒᵖ⦄ (f : U ⟶ V),
    HEq (L.restrictionMonoidal f) (quotientPicardRestriction J
      (Arrow.mk ((SheafOfModules.toSheaf (ringCatSheaf O)).map d)) f)
  comm :
    let Differential := (SheafOfModules.toSheaf (ringCatSheaf O)).map d
    ∀ (U : C) (s : O.obj.obj (op U)),
      (J.overPullback AddCommGrpCat U).map Differential ≫ _root_.SheafOfModules.sliceSMul M₁ U s =
        _root_.SheafOfModules.sliceSMul M₀ U s ≫ (J.overPullback AddCommGrpCat U).map Differential
  chi :
    let ORing := ringCatSheaf O
    let A := (SheafOfModules.toSheaf ORing).obj M₀
    let B := (SheafOfModules.toSheaf ORing).obj M₁
    let d' := (SheafOfModules.toSheaf ORing).map d
    let P := abelianQuotientStack J A B d'
    let F (U : C) : P.obj ⟨op U⟩ ⥤ sliceQuotientObjects J A B d' U := 𝟭 _
    ∀ (U : C) (s : O.obj.obj (op U)),
      L.scalar U s ⋙ F U ≅ F U ⋙ QuotientObject.pushforward (J := J.over U)
        (_root_.SheafOfModules.sliceSMul M₀ U s)
        (_root_.SheafOfModules.sliceSMul M₁ U s) (comm U s)

end Unpack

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

/-- Existence of a scalar interchange isomorphism with its specified effect on torsor generators. -/
theorem scalarPushforwardInterchange (U : C) (s : O.obj.obj (op U)) :
    ∃ sc : (Ld.scalar U s) ⋙ (g.toStrongTrans.app ⟨op U⟩).toFunctor ≅
        (g.toStrongTrans.app ⟨op U⟩).toFunctor ⋙ (Le.scalar U s),
      ∀ (x : sliceQuotientObjects J
          ((SheafOfModules.toSheaf (ringCatSheaf O)).obj d.left)
          ((SheafOfModules.toSheaf (ringCatSheaf O)).obj d.right)
          ((SheafOfModules.toSheaf (ringCatSheaf O)).map d.hom) U)
        (W : Over U) (p : x.torsor.sheaf.obj.obj (op W)),
        (sc.hom.app x).toIso.hom.hom.hom.app (op W)
            (hg.sectionMap ((Ld.scalar U s).obj x) W
              (((hLd.chi U s).inv.app x).toIso.hom.hom.hom.app (op W)
                ((x.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map
                  (_root_.SheafOfModules.sliceSMul d.left U s))).hom.app (op W) p))) =
          ((hLe.chi U s).inv.app ((g.toStrongTrans.app ⟨op U⟩).toFunctor.obj x)).toIso.hom.hom.hom.app (op W)
            ((((g.toStrongTrans.app ⟨op U⟩).toFunctor.obj x).torsor.toMap
              ((abelianSheafToGrpSheaf (J.over U)).map
                (_root_.SheafOfModules.sliceSMul e.left U s))).hom.app (op W)
              (hg.sectionMap x W p)) :=
    exists_scalarIso_of_additivePushforward O m g hg U s
      (hLd.comm U s)
      (hLe.comm U s)
      (Ld.scalar U s) (Le.scalar U s)
      (hLd.chi U s)
      (hLe.chi U s)

end Transport

end HodgeAtoms.Stack
