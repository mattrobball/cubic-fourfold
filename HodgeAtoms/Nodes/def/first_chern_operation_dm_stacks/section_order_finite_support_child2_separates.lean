module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_order_chart_data
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map_embedding
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map_isClosed_range
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.divisorial_order_finite_support_child2_separates.integral_closed_carrier_eq_of_point_range

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack.IntegralSubstack

universe u

/-- If chart data over two integral closed substacks has the same image point in the normalization
source, then the substacks are equal. -/
@[blueprint "def.first_chern_operation_dm_stacks.section_order_finite_support_child2_separates"]
theorem sectionOrderFiniteSupport_child2_separates
    {B : Scheme.{u}} [B.IsSeparated] [CompactSpace B] [IsLocallyNoetherian B]
    (Y : StackOver B) (W : IntegralClosedSubstack Y)
    (a : normalizationDatum Y W)
    (M : SheafOfModules.{u + 1} (structureSheaf a.source.X.toSchPseudofunctor))
    [TauCeti.SheafOfModules.IsInvertible (R := structureSheaf
      a.source.X.toSchPseudofunctor) M]
    (s : rationalSection a.source.X M)
    (hs : s ≠ zeroRationalSection a.source.X M)
    (D D' : IntegralClosedSubstack a.source)
    (c : sectionOrderChartData Y W a M s hs D)
    (c' : sectionOrderChartData Y W a M s hs D')
    (h : dmFiniteTypeProperStacks.pointOfScheme a.source.X c.etale.U c.etale.p c.etale.u =
      dmFiniteTypeProperStacks.pointOfScheme a.source.X c'.etale.U c'.etale.p c'.etale.u) :
    D = D' := by
  let : TopologicalSpace (dmFiniteTypeProperStacks.points a.source.X) :=
    dmFiniteTypeProperStacks.pointsTopology a.source.X
  have hClosure : ∀ (E : IntegralClosedSubstack a.source)
      (ce : sectionOrderChartData Y W a M s hs E),
      closure {dmFiniteTypeProperStacks.pointOfScheme a.source.X ce.etale.U ce.etale.p ce.etale.u} =
        Set.range E.W.pointsMap := by
    intro E ce
    let : TopologicalSpace (dmFiniteTypeProperStacks.points E.W.toStack) :=
      dmFiniteTypeProperStacks.pointsTopology E.W.toStack
    obtain ⟨T, t, x, hxGen, hpt⟩ := ce.etale.hGeneric
    let η := dmFiniteTypeProperStacks.pointOfScheme E.W.toStack T t x
    have hη_eq : E.W.pointsMap η =
        dmFiniteTypeProperStacks.pointOfScheme a.source.X ce.etale.U ce.etale.p ce.etale.u :=
      hpt.symm
    rw [← hη_eq]
    apply Set.Subset.antisymm
    · exact closure_minimal (Set.singleton_subset_iff.mpr (Set.mem_range_self η))
        E.W.pointsMap_isClosed_range
    · rw [← Set.image_univ, ← hxGen.def]
      calc E.W.pointsMap '' closure {η}
          ⊆ closure (E.W.pointsMap '' {η}) :=
            image_closure_subset_closure_image E.W.pointsMap_embedding.continuous
        _ = closure {E.W.pointsMap η} := by rw [Set.image_singleton]
  have hRange : Set.range D.W.pointsMap = Set.range D'.W.pointsMap := by
    rw [← hClosure D c, ← hClosure D' c', h]
  have hW : D.W = D'.W := integralClosedCarrier_eq_of_pointRange D D' hRange
  rcases D with ⟨hSep, hFT, hDM, DW, hIrr, hAtl, hRed, hDim, hDimEq⟩
  rcases D' with ⟨hSep', hFT', hDM', DW', hIrr', hAtl', hRed', hDim', hDimEq'⟩
  dsimp only at hW
  subst hW
  obtain ⟨U, p, hEt, hSurj⟩ := hAtl
  have hDim_eq : hDim = hDim' := (hDimEq U p hEt hSurj).symm.trans (hDimEq' U p hEt hSurj)
  subst hDim_eq
  rfl

end HodgeAtoms.Stack.IntegralSubstack
