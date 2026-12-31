module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_conormal_surjection
public import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion
public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.is_representable_with_fst
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
import HodgeAtoms.Nodes.Concepts.stack_two_fibre_product_cartesian_cell
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.proper_dm_stack_hom_is_proper_closed.scheme_stack_hom_representation
import HodgeAtoms.Nodes.«def».chow.virtual_localization.rank_locus.restriction.chart_exists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.composition_representable_etale_smooth
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_smooth
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.common_etale_refinement
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.dm_of_closed_immersion

/-!
# Values of a conormal surjection at a common point of two charts
-/

public section

open AlgebraicGeometry CategoryTheory Limits Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open CategoryTheory.Pseudofunctor
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false
set_option autoImplicit false

theorem common_smooth_point_chart {F X : StackInGroupoids.{u}}
    {f : StackInGroupoids.Hom F X} (hf : Stack.IsClosedImmersion f)
    {y : X.toSchPseudofunctor.CoGrothendieck} (A B : ClosedBaseChangeChart f)
    (hA : IsRepresentableWith (HoldsViaSome @Smooth) A.t)
    (hB : IsRepresentableWith (HoldsViaSome @Smooth) B.t)
    (a : y ⟶ schemePointObject A.t) (b : y ⟶ schemePointObject B.t) :
    ∃ (D : ClosedBaseChangeChart f) (l : schemePointObject D.t ⟶ schemePointObject A.t)
      (r : schemePointObject D.t ⟶ schemePointObject B.t)
      (z : X.toSchPseudofunctor.CoGrothendieck) (e : z ⟶ y) (w : z ⟶ schemePointObject D.t),
      IsRepresentableWith (HoldsViaSome @Smooth) D.t ∧ Etale e.base ∧ Surjective e.base ∧
      w ≫ l = e ≫ a ∧ w ≫ r = e ≫ b := by
  let P := twoFibreProductStack A.t B.t
  let π : StackInGroupoids.Hom P (schemeStack A.T) :=
    TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} A.t B.t
  let π' : StackInGroupoids.Hom P (schemeStack B.T) :=
    TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} A.t B.t
  have hπ : IsRepresentableWith (HoldsViaSome @Smooth) π :=
    isRepresentableWith_fst_of_isTwoCartesian (W' := P)
      (stackTwoFibreProductCartesianCell_isTwoCartesian A.t B.t) hB
  have hrep : IsRepresentableWith (fun _ _ _ => True) π := by
    refine ⟨hπ.1, hπ.2.1, fun S s => ?_⟩
    obtain ⟨R, _⟩ := hπ.2.2 S s
    exact ⟨R, trivial⟩
  obtain ⟨V, c, hc, hs⟩ := (isDeligneMumford_of_representable π hrep
    (schemeStack_isDeligneMumford A.T)).exists_etale_atlas
  obtain ⟨d, hd, _⟩ := schemeStackHom_representation (c.vcomp π)
  obtain ⟨d', hd', _⟩ := schemeStackHom_representation (c.vcomp π')
  obtain ⟨l, r, z, e, w, _, _, he, hsur, el, er⟩ :=
    exists_common_refinement_of_atlas A.t B.t c hc hs hd hd' (fun _ _ _ => True)
      trivial trivial a b
  have hsm : IsRepresentableWith (HoldsViaSome @Smooth) (schemeStackMap d) := by
    rw [← hd]
    exact compositionRepresentableEtaleSmooth _ _ hc hπ
  obtain ⟨u, v, hv, ht⟩ := exists_terminal_arrow_of_isClosedImmersion hf
    ((schemeStackMap d).vcomp A.t)
  exact ⟨⟨_, _, u, v, hv, ht⟩, l, r, z, e, w,
    compositionRepresentableSmooth _ _ hsm hA, he, hsur, el, er⟩

end HodgeAtoms
