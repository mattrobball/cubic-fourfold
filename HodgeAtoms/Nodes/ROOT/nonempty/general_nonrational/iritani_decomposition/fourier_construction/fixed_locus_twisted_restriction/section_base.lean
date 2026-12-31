module
public import HodgeAtoms.Nodes.Concepts.stable_map_universal_target_under_postcomposition.transport
public import HodgeAtoms.Nodes.Concepts.dm_action_cartesian_squares
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.lift_with_cells
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.first_order_comodule_action_2cells
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.curve_transport_point
public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
universe u

/-- A comparison on the base at the lifted point survives restriction
along the group section and cancellation of the common projection cell. -/
theorem bigJFixed_section_base {F U X TF TX B : SchPseudofunctor.{u}}
    (q : U ⟶ F) (s : F ⟶ TF) (h : TF ⟶ TX) (p a : TX ⟶ X)
    (m : TF ⟶ X) (i : F ⟶ X) (b : m ≅ h ≫ p) (z : m ≅ h ≫ a)
    (v : s ≫ m ≅ i) (g : X ⟶ B) (c : p ≫ g ≅ a ≫ g)
    (hc : ∀ V (x : U.obj V),
      let y := (s.app V).toFunctor.obj ((q.app V).toFunctor.obj x)
      (g.app V).toFunctor.map (cellAt b.inv V y) =
        cellAt c.hom V ((h.app V).toFunctor.obj y) ≫ (g.app V).toFunctor.map (cellAt z.inv V y)) :
    let l := s ≫ h
    let ep := (α_ s h p) ≪≫ Bicategory.whiskerLeftIso s b.symm ≪≫ v
    let ea := (α_ s h a) ≪≫ Bicategory.whiskerLeftIso s z.symm ≪≫ v
    let j := q ≫ l
    let jp := (α_ q l p) ≪≫ Bicategory.whiskerLeftIso q ep ≪≫ Iso.refl (q ≫ i)
    let ja := (α_ q l a) ≪≫ Bicategory.whiskerLeftIso q ea ≪≫ Iso.refl (q ≫ i)
    (α_ j p g).inv ≫ jp.hom ▷ g = j ◁ c.hom ≫ (α_ j a g).inv ≫ ja.hom ▷ g := by
  intro l ep ea j jp ja
  ext V x
  let w := (q.app V).toFunctor.obj x
  let y := (s.app V).toFunctor.obj w
  let G := (g.app V).toFunctor
  have hp : cellAt jp.hom V x = cellAt b.inv V y ≫ cellAt v.hom V w := by
    change 𝟙 _ ≫ (𝟙 _ ≫ cellAt b.inv V y ≫ cellAt v.hom V w) ≫ 𝟙 _ = _
    simp only [Category.id_comp, Category.comp_id]
  have ha : cellAt ja.hom V x = cellAt z.inv V y ≫ cellAt v.hom V w := by
    change 𝟙 _ ≫ (𝟙 _ ≫ cellAt z.inv V y ≫ cellAt v.hom V w) ≫ 𝟙 _ = _
    simp only [Category.id_comp, Category.comp_id]
  change 𝟙 _ ≫ G.map (cellAt jp.hom V x) =
    cellAt c.hom V ((h.app V).toFunctor.obj y) ≫ 𝟙 _ ≫ G.map (cellAt ja.hom V x)
  erw [hp, ha, G.map_comp, G.map_comp, Category.id_comp, Category.id_comp, hc V x, Category.assoc]
  rfl

end HodgeAtoms.Stack
