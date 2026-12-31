module
public import HodgeAtoms.Nodes.Concepts.stable_map_universal_target_under_postcomposition.transport
public import HodgeAtoms.Nodes.Concepts.dm_action_cartesian_squares
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.lift_with_cells
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.first_order_comodule_action_2cells
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.curve_transport_point
public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
universe u

set_option quotPrecheck false
local notation "Cell[" Y "," X ";" f "," g "]" =>
  @Iso _ (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
local notation "pr[" G "," M "]" => groupSchemeActionProjectionPseudofunctor G M

/-- Move the marked base identification across the naturality square
for the strict comparison. This determines its effect on the first
coordinate of the pulled universal curve. -/
theorem bigJFixed_curve_path {T M B : Type*} [Category* T] [Category* M] [Category* B]
    (g : M ⥤ B) (a b : T ⥤ M) (c : b ⋙ g ≅ a ⋙ g)
    {x y : T} (ζ : x ⟶ y) {w v u : M}
    (α : w ⟶ a.obj x) (β : v ≅ b.obj x)
    (ep : b.obj y ≅ u) (ea : a.obj y ⟶ u)
    (hc : g.map ep.hom = c.hom.app y ≫ g.map ea)
    (e : w ⟶ v) (he : e ≫ β.hom ≫ b.map ζ ≫ ep.hom = α ≫ a.map ζ ≫ ea)
    [IsIso ζ] :
    g.map e = g.map α ≫ c.inv.app x ≫ g.map β.inv := by
  have h := c.inv.naturality ζ
  change g.map (a.map ζ) ≫ c.inv.app y = c.inv.app x ≫ g.map (b.map ζ) at h
  apply (cancel_mono (g.map (β.hom ≫ b.map ζ ≫ ep.hom))).mp
  rw [← g.map_comp,he,g.map_comp,g.map_comp,g.map_comp β.hom,g.map_comp (b.map ζ),
    Category.assoc,Category.assoc,← g.map_comp_assoc β.inv β.hom,β.inv_hom_id,g.map_id,Category.id_comp,
    ← Category.assoc (c.inv.app x),← h,Category.assoc,hc,c.inv_hom_id_app_assoc]

end HodgeAtoms
