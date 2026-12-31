module
public import HodgeAtoms.Nodes.def.chow.virtual_localization.induced_normal_cone_embedding_public.squareCellComponent
public import HodgeAtoms.Nodes.def.chow.refined_gysin_flat_helpers.lift_with_cells
import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf2.total_stack_morphism_restriction_laws.api
import StacksFrontier.AlgebraicGeometry.Spaces.Groupoids.QuotientStackSquares.FunctorialityComparisonFullness
public noncomputable section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open Pseudofunctor.CoGrothendieck (map ι)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false in
theorem coneSpecialization_projectCell {G W V D : StackInGroupoids.{0}}
    (g : StackInGroupoids.Hom G W) (s : StackInGroupoids.Hom W D)
    (i : StackInGroupoids.Hom G V) (b : StackInGroupoids.Hom V D)
    (p : StackInGroupoids.Hom D W)
    (h : (g.vcomp s).vcomp p = (i.vcomp b).vcomp p)
    (cell : @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := G.toSchPseudofunctor) (G := D.toSchPseudofunctor))
          (g.vcomp s) (i.vcomp b))
    (hc : ∀ (T : Scheme) (y : G.toSchPseudofunctor.obj ⟨op T⟩),
        (p.app ⟨op T⟩).toFunctor.map (cellAt cell.hom ⟨op T⟩ y) =
          cellAt (@eqToIso _ (Pseudofunctor.StrongTrans.homCategory
            (F := G.toSchPseudofunctor) (G := W.toSchPseudofunctor)) _ _ h).hom ⟨op T⟩ y)
    (x : G.toSchPseudofunctor.CoGrothendieck) :
    (map p).map (squareCellComponent g s i b cell x) =
      eqToHom (Functor.congr_obj (congrArg map h) x) := by
  have he {f f' : StackInGroupoids.Hom G W} (e : f = f') :
      (ι W.toSchPseudofunctor x.base).map
        (cellAt (@eqToIso _ (Pseudofunctor.StrongTrans.homCategory
          (F := G.toSchPseudofunctor) (G := W.toSchPseudofunctor)) _ _ e).hom ⟨op x.base⟩ x.fiber) =
      eqToHom (Functor.congr_obj (congrArg map e) x) := by
    subst f'
    exact (ι W.toSchPseudofunctor x.base).map_id _
  change (map p).map (𝟙 _ ≫ (totalModificationComponent cell x).hom ≫ 𝟙 _) = _
  rw [Category.id_comp, Category.comp_id, totalModificationComponent_hom,
    Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.map_ι]
  exact (congrArg (fun a => (ι W.toSchPseudofunctor x.base).map a) (hc x.base x.fiber)).trans (he h)
end HodgeAtoms.Stack
