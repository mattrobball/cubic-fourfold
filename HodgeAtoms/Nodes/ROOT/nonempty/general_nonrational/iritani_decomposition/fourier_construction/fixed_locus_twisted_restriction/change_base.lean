module
public import HodgeAtoms.Nodes.Concepts.stable_map_universal_target_under_postcomposition.transport
public import HodgeAtoms.Nodes.Concepts.dm_action_cartesian_squares
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.lift_with_cells
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.first_order_comodule_action_2cells
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.curve_transport_point
public import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.strict.pasted_cells
public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
universe u

/-- At each point, change of group cancels the two transports of the
projection. Only the original fixing cell and the action comparison remain. -/
theorem bigJFixed_change_base {F X TF GF TX B : SchPseudofunctor.{u}}
    (k : GF ⟶ TF) (m : TF ⟶ TX) (p a₀ a : TX ⟶ X) (i : F ⟶ X)
    (r : TF ⟶ F) (l l' : GF ⟶ F) (hl : k ≫ r = l) (hl' : l' = l)
    (b : r ≫ i ≅ m ≫ p) (fix : r ≫ i ≅ m ≫ a₀) (θ : a₀ ≅ a)
    (g : X ⟶ B) (c : p ≫ g ≅ a ≫ g)
    (V : LocallyDiscrete Scheme.{u}ᵒᵖ) (y : GF.obj V) :
    let w := (k.app V).toFunctor.obj y
    let z := fix ≪≫ Bicategory.whiskerLeftIso m θ
    let b' := eqToIso (congrArg (fun t => t ≫ i) hl.symm) ≪≫ restrictCell k m b
    let z' := eqToIso (congrArg (fun t => t ≫ i) hl'.symm) ≪≫
      eqToIso (congrArg (fun t => t ≫ i) (hl'.trans hl.symm)) ≪≫ restrictCellThen k m fix θ
    (g.app V).toFunctor.map (cellAt b.inv V w) =
      cellAt c.hom V ((m.app V).toFunctor.obj w) ≫ (g.app V).toFunctor.map (cellAt z.inv V w) →
    (g.app V).toFunctor.map (cellAt b'.inv V y) =
      cellAt c.hom V (((k ≫ m).app V).toFunctor.obj y) ≫ (g.app V).toFunctor.map (cellAt z'.inv V y) := by
  subst l' l
  intro w z b' z' hc
  have hb : cellAt b'.inv V y = cellAt b.inv V w := by
    change ((𝟙 _ ≫ cellAt b.inv V w) ≫ 𝟙 _) ≫ 𝟙 _ = _
    simp only [Category.id_comp, Category.comp_id]
  have hz : cellAt z'.inv V y = cellAt z.inv V w := by
    change ((cellAt θ.inv V ((m.app V).toFunctor.obj w) ≫
      (𝟙 _ ≫ cellAt fix.inv V w) ≫ 𝟙 _) ≫ 𝟙 _) ≫ 𝟙 _ = _ ≫ _
    simp only [Category.comp_id]
    erw [Category.id_comp]
    rfl
  rw [hb,hz]
  exact hc

end HodgeAtoms.Stack
