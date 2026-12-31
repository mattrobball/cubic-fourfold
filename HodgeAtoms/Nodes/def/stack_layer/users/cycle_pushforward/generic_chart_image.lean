module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.points_topology
public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.Topology.Sober
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api.schemePoint_map
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.represented_common_open_geometry
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.contracted_image.alg_space_pushforward_principal_divisor_dim_drop.generic_fibre_coefficient_eq_degree.horizontal_orders.chart_horizontal_orders.field_iso_chart_order.canonical_field_iso.isGenericPoint_map_of_denseRange

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- For an integral scheme `B` and a morphism `j : yoneda.obj B ⟶ M` with dense range on points,
the image under `Points.map j` of the scheme point of the generic point of `B` is generic in the
point space of `M`. -/
@[blueprint "HodgeAtoms.Stack.genericChartImage"]
theorem genericChartImage {B : Scheme.{u}} [AlgebraicGeometry.IsIntegral B]
    {M : SchemePresheaf.{u}} (j : yoneda.obj B ⟶ M) (hd : DenseRange (Points.map j)) :
    IsGenericPoint (Points.map j (schemePoint B (genericPoint B))) Set.univ := by
  have hc : Continuous (schemePoint B) := by
    have h : Continuous (fun y => Points.map (𝟙 (yoneda.obj B)) (schemePoint B y)) :=
      continuous_iSup_rng (i := B)
        (continuous_iSup_rng (i := 𝟙 (yoneda.obj B)) continuous_coinduced_rng)
    simpa only [pointsMap_id] using h
  have hs : Function.Surjective (schemePoint B) := by
    intro p
    obtain ⟨⟨S, hS, m⟩, rfl⟩ := Points.exists_rep p
    obtain ⟨s⟩ := (isSpecOfField_subsingleton hS).2
    let v : S ⟶ B := m
    refine ⟨v s, ?_⟩
    rw [← schemePoint_map v, schemePoint_eq, Points.map_mk]
    apply Points.sound
    refine ⟨Spec (S.residueField s), ⟨_, Field.toIsField _, ⟨Iso.refl _⟩⟩, 𝟙 _,
      S.fromSpecResidueField s, ?_⟩
    simp [v]
  exact isGenericPoint_map_of_denseRange (pointsMap_continuous j) hd
    (isGenericPoint_map_of_denseRange hc hs.denseRange (genericPoint_spec B))

end HodgeAtoms.Stack
