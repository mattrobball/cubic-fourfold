module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.Basic
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_order
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_map_iso
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_map_iso_ne_zero
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.zero_rational_section
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_map_iso.api
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_order_chart_data_independent
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_order_chart_data_pulled
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dm_stack_nowhere_vanishing_section.zariski_restriction_map_val_app.api

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- The order of a rational section along an integral closed substack of the normalization
source is invariant under transporting the section along an isomorphism of sheaves of
modules. -/
@[blueprint "section_order_map_iso"]
theorem sectionOrder_rationalSectionMapIso
    {B : Scheme.{u}} [B.IsSeparated] [CompactSpace B] [IsLocallyNoetherian B]
    (Y : StackOver B) (W : IntegralClosedSubstack Y)
    (a : normalizationDatum Y W)
    (F G : SheafOfModules.{u + 1} (structureSheaf a.source.X.toSchPseudofunctor))
    [TauCeti.SheafOfModules.IsInvertible (R := structureSheaf
      a.source.X.toSchPseudofunctor) F]
    [TauCeti.SheafOfModules.IsInvertible (R := structureSheaf
      a.source.X.toSchPseudofunctor) G]
    (φ : F ≅ G) (t : rationalSection a.source.X F)
    (ht : t ≠ zeroRationalSection a.source.X F)
    (D : IntegralClosedSubstack a.source) :
    sectionOrder Y W a G (rationalSectionMapIso φ t)
        (rationalSectionMapIso_ne_zero φ t ht) D =
      sectionOrder Y W a F t ht D := by
  classical
  let cF : sectionOrderChartData Y W a F t ht D :=
    Classical.choice (sectionOrderChartData_exists Y W a F t ht D)
  let ce := cF.etale
  let tr := cF.triv
  let ZR := zariskiRestriction a.source.X.toSchPseudofunctor ce.U ce.p ce.hp
  let sRep' : rationalSectionRepresentative a.source.X G :=
    ⟨tr.sRep.1,
      ⟨fun W => (φ.hom.val.app (op W.unop.1)).hom (tr.sRep.2.1 (op W.unop)), by
        intro W W' g
        exact ((ConcreteCategory.congr_hom
          (φ.hom.val.naturality ((ObjectProperty.ι _).op.map g))
          (tr.sRep.2.1 (op W.unop))).symm.trans
          (congrArg ((φ.hom.val.app (op W'.unop.1)).hom) (tr.sRep.2.2 g)))⟩⟩
  have hsRep' : rationalSectionMapIso φ (rationalSection.mk tr.sRep) =
      rationalSection.mk sRep' := by
    simpa only [sRep'] using (rationalSectionMapIso_mk φ tr.sRep)
  have hsRep_eq' : rationalSection.mk sRep' = rationalSectionMapIso φ t := by
    rw [← hsRep', tr.sRep_eq]
  let hMchart' : uliftModulePresheaf.{u + 1} _ tr.Mchart.val ≅ ((ZR).obj G).val :=
    tr.hMchart ≪≫ (SheafOfModules.forget _).mapIso ((ZR).mapIso φ)
  let tr' : sectionOrderChartTrivialization Y W a G
      (rationalSectionMapIso φ t) (rationalSectionMapIso_ne_zero φ t ht) D ce :=
    { Mchart := tr.Mchart
      hMchart := hMchart'
      hInvertible := tr.hInvertible
      O := tr.O
      e := tr.e
      hDense := tr.hDense
      sRep := sRep'
      sRep_eq := hsRep_eq'
      hChartMem := by
        simpa only [sRep'] using tr.hChartMem
      hGenerator := by
        have h := congrArg (fun x => (φ.hom.val.app
          (op (zariskiRestrictionObj a.source.X.toSchPseudofunctor ce.U ce.p ce.hp tr.O))).hom x)
          tr.hGenerator
        have hcomp :
            (tr.hMchart ≪≫ (SheafOfModules.forget _).mapIso ((ZR).mapIso φ)).hom.app
                (op tr.O)
                (ULift.up (Scheme.Modules.trivializationGenerator tr.Mchart tr.e)) =
              (φ.hom.val.app
                (op (zariskiRestrictionObj a.source.X.toSchPseudofunctor ce.U ce.p ce.hp tr.O))).hom
                (tr.hMchart.hom.app (op tr.O)
                  (ULift.up (Scheme.Modules.trivializationGenerator tr.Mchart tr.e))) := by
          change (((ZR).map φ.hom).val.app (op tr.O))
            (tr.hMchart.hom.app (op tr.O)
              (ULift.up (Scheme.Modules.trivializationGenerator tr.Mchart tr.e))) = _
          exact zariskiRestriction_map_val_app
            a.source.X.toSchPseudofunctor ce.U ce.p ce.hp φ.hom (op tr.O)
            (tr.hMchart.hom.app (op tr.O)
              (ULift.up (Scheme.Modules.trivializationGenerator tr.Mchart tr.e)))
        change (tr.hMchart ≪≫ (SheafOfModules.forget _).mapIso ((ZR).mapIso φ)).hom.app
          (op tr.O) (ULift.up (Scheme.Modules.trivializationGenerator tr.Mchart tr.e)) = _
        rw [hcomp]
        exact h }
  let c' : sectionOrderChartData Y W a G (rationalSectionMapIso φ t)
      (rationalSectionMapIso_ne_zero φ t ht) D :=
    { etale := ce
      triv := tr'
      pulledData := Classical.choice (sectionOrderChartPulled_exists Y W a G
        (rationalSectionMapIso φ t) (rationalSectionMapIso_ne_zero φ t ht) D ce tr') }
  have : IsIntegral ce.U := ce.hIntegral
  have : IsLocallyNoetherian ce.U := ce.hLocallyNoetherian
  have : SheafOfModules.isInvertible ce.U tr.Mchart := tr.hInvertible
  have hF : sectionOrder Y W a F t ht D =
      HodgeAtoms.Chow.rationalSectionDivisor tr.Mchart tr.e tr.hDense ce.u :=
    sectionOrderChartData_independent Y W a F t ht D _ cF
  have hG : sectionOrder Y W a G (rationalSectionMapIso φ t)
      (rationalSectionMapIso_ne_zero φ t ht) D =
      HodgeAtoms.Chow.rationalSectionDivisor tr'.Mchart tr'.e tr'.hDense ce.u :=
    sectionOrderChartData_independent Y W a G (rationalSectionMapIso φ t)
      (rationalSectionMapIso_ne_zero φ t ht) D _ c'
  exact hG.trans hF.symm

end HodgeAtoms.Stack
