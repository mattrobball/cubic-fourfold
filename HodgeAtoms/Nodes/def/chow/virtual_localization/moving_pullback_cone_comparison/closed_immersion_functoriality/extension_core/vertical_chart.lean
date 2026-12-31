module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding_public.squareCellComponent
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_conormal_surjection
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.is_two_cartesian_paste
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.scheme_stack_arrows
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.terminal_arrow
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.terminal_arrow_base_change
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.terminal_arrow_converse
import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_module_cell_map
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.structure_presheaf_is_sheaf
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_conormal_surjection.smooth_chart_of_square

public section
open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck (map)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
universe u

set_option backward.isDefEq.respectTransparency false in
/-- Pasting a closed chart with the given square yields a closed chart with
the prescribed comparison arrow, on exactly the original pair of schemes. -/
theorem coneSpecialization_verticalChart {W F Z X : StackInGroupoids.{u}}
    {pW : StackInGroupoids.Hom W F} {f : StackInGroupoids.Hom F X} {w : StackInGroupoids.Hom W Z}
    {pZ : StackInGroupoids.Hom Z X}
    (cell : (show W.toSchPseudofunctor ⟶ F.toSchPseudofunctor from pW) ≫
        (show F.toSchPseudofunctor ⟶ X.toSchPseudofunctor from f) ≅
      (show W.toSchPseudofunctor ⟶ Z.toSchPseudofunctor from w) ≫
        (show Z.toSchPseudofunctor ⟶ X.toSchPseudofunctor from pZ))
    (hsq : IsTwoCartesian pW w f pZ) (hw : IsClosedImmersion w)
    {U T : Scheme.{u}} (j : StackInGroupoids.Hom (schemeStack U) W)
    (t : StackInGroupoids.Hom (schemeStack T) Z)
    (i : (map w).obj (schemePointObject j) ⟶ schemePointObject t)
    (hi : Nonempty (IsTerminal (CostructuredArrow.mk i)))
    [AlgebraicGeometry.IsClosedImmersion (show U ⟶ T from i.base)] :
    let c : (map f).obj ((map pW).obj (schemePointObject j)) ⟶ schemePointObject (t.vcomp pZ) :=
      squareCellComponent pW f w pZ cell (schemePointObject j) ≫ (map pZ).map i
    c.base = i.base ∧ AlgebraicGeometry.IsClosedImmersion (show U ⟶ T from c.base) ∧
      Nonempty (IsTerminal (CostructuredArrow.mk c)) := by
  intro c
  have hs := isTwoCartesian_paste_left hsq (isTwoCartesian_of_terminal_arrow hw t j i hi) rfl rfl
  obtain ⟨c₀, hc₀b, hc₀⟩ := hs.exists_terminal_arrow
  have hcb : (show U ⟶ T from c.base) = i.base :=
    (congrArg (· ≫ _) (squareCellComponent_base pW f w pZ cell _)).trans (Category.id_comp _)
  have hcl : AlgebraicGeometry.IsClosedImmersion (show U ⟶ T from c.base) := by
    rw [hcb]; infer_instance
  have hcm : Mono (show U ⟶ T from c.base) := inferInstance
  exact ⟨hcb, hcl, terminal_arrow_of_base_eq (ν := f) (a := schemePointObject (j.vcomp pW))
    (d := (map pW).obj (schemePointObject j)) (t := schemePointObject (t.vcomp pZ))
    c₀ hc₀ c (Iso.refl _) ((hc₀b.trans hcb.symm).trans (Category.id_comp _).symm)⟩

end HodgeAtoms.Stack
