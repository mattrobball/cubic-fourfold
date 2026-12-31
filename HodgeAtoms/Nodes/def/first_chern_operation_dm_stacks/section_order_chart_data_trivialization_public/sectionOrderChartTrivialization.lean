module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dm_stack_nowhere_vanishing_section.zariski_restriction
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.zero_rational_section
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.ulift_module_presheaf
public import TauCeti.AlgebraicGeometry.LineBundle.Basic
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_order_chart_data_etale_chart_public.sectionOrderChartEtale
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.AlgebraicGeometry.QuasiAffine

@[expose] public noncomputable section

open CategoryTheory Bicategory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack.IntegralSubstack

universe u

/-- On a fixed integral étale chart of the normalization source, an invertible module
identifying the Zariski restriction of `M`, a dense open trivialization, and a representative
of the nonzero rational section `s` taking the trivializing generator to the evaluated section
on the chart open. -/
structure sectionOrderChartTrivialization
    {B : Scheme.{u}} [B.IsSeparated] [CompactSpace B] [IsLocallyNoetherian B]
    (Y : StackOver B) (W : IntegralClosedSubstack Y)
    (a : normalizationDatum Y W)
    (M : SheafOfModules.{u + 1} (structureSheaf a.source.X.toSchPseudofunctor))
    [TauCeti.SheafOfModules.IsInvertible (R := structureSheaf
      a.source.X.toSchPseudofunctor) M]
    (s : rationalSection a.source.X M)
    (hs : s ≠ zeroRationalSection a.source.X M)
    (D : IntegralClosedSubstack a.source)
    (c : sectionOrderChartEtale Y W a D) where
  Mchart : c.U.Modules
  /-- Identify the universe lift of the chart module with the Zariski restriction along `p`. -/
  hMchart : uliftModulePresheaf.{u + 1} _ Mchart.val ≅
    ((zariskiRestriction a.source.X.toSchPseudofunctor c.U c.p c.hp).obj M).val
  hInvertible : SheafOfModules.isInvertible c.U Mchart
  O : c.U.Opens
  e : _root_.SheafOfModules.free (R := c.U.ringCatSheaf.over O) PUnit ≅ Mchart.over O
  hDense : Dense (O : Set c.U)
  sRep : rationalSectionRepresentative a.source.X M
  sRep_eq : rationalSection.mk sRep = s
  hChartMem :
    let V := zariskiRestrictionObj a.source.X.toSchPseudofunctor c.U c.p c.hp O
    ∀ (T : Scheme.{u}) (g : AlgSpace.ofScheme.obj T ⟶ V.V) (t : T),
      dmFiniteTypeProperStacks.pointOfScheme a.source.X T
        (Pseudofunctor.StrongTrans.vcomp
          (HodgeAtoms.Stack.ofPresheafHom g.hom) V.v) t ∈ sRep.denseOpen.val
  /-- The generator represents `s` evaluated along the given chart. -/
  hGenerator :
    hMchart.hom.app (op O) (ULift.up (Scheme.Modules.trivializationGenerator Mchart e)) =
      sRep.sectionData.val (op ⟨zariskiRestrictionObj a.source.X.toSchPseudofunctor c.U c.p c.hp O, hChartMem⟩)


end HodgeAtoms.Stack.IntegralSubstack
