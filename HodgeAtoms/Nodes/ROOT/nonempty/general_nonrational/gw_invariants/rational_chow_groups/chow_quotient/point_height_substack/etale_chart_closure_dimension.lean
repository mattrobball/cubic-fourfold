module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.point_height_substack.etale_atlas_lift_generization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.point_height_substack.etale_chart_fibre_specializes
import TauCeti.Topology.KrullDimension.Basic
import HodgeAtoms.Nodes.«def».chow.stack_points_topology.api

@[expose] public section

open AlgebraicGeometry TauCeti.AlgebraicGeometry Order

namespace HodgeAtoms.Stack

universe u

/-- In the specialization order, a representable étale scheme chart preserves coheight. -/
@[blueprint "etale_chart_closure_dimension"]
theorem etaleChart_coheight {B : Scheme.{u}} [QuasiSeparatedSpace B] (Z : StackOver B)
    (hZ : IsDeligneMumford Z.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Z ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Z)
    {U : Scheme.{u}} (p : StackInGroupoids.Hom (schemeStack U) Z.X)
    (hp : IsRepresentableWith (HoldsViaSome @Etale) p) (x : U) :
    @Order.coheight U (specializationPreorder U) x =
      @Order.coheight (StackPoints Z.X) (specializationPreorder (StackPoints Z.X))
        (StackPoints.ofScheme p x) := by
  letI : Preorder U := specializationPreorder U
  letI : Preorder (StackPoints Z.X) := specializationPreorder (StackPoints Z.X)
  let f := StackPoints.ofScheme p
  have hcont : Continuous f := by
    rw [continuous_def]
    intro s hs
    exact (StackPoints.isOpen_iff_ofScheme.mp hs) U p
  have hgen : GeneralizingMap f := by
    intro a b h
    exact etaleChart_lift_generization Z hZ p hp a b h
  have hstrict : StrictMono f := by
    intro a b hab
    have hba : b ⤳ a := hab.le
    refine lt_of_le_not_ge (hba.map hcont) fun hfa => hab.not_ge ?_
    obtain ⟨c, hcb, hc⟩ := hgen hfa
    have hca := etaleChart_eq_of_specializes_of_map_eq Z hZ p hp c a (hcb.trans hba) hc
    exact hca ▸ hcb
  exact le_antisymm (Order.coheight_le_coheight_apply_of_strictMono f hstrict x)
    (hgen.coheight_apply_le_coheight hcont x)

end HodgeAtoms.Stack
