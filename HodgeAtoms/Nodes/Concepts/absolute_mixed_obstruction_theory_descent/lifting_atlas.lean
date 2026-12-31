module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.cover
public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.etale_lift
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_torsor_comparison.torsor_atlas_trivialize
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.scheme_projection_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
import HodgeAtoms.Nodes.Concepts.stable_map_universal_target_under_postcomposition.two_fiber_product_action

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false in
/-- After base change of a smooth scheme surjection to a DM stack, some
surjective étale scheme chart of that stack factors through the projection. -/
theorem etaleAtlasOfSmoothPullback {E B : Scheme.{u}} (π : E ⟶ B) [Smooth π] [Surjective π]
    {Z : StackInGroupoids.{u}} (hZ : IsDeligneMumford Z)
    (z : StackInGroupoids.Hom Z (schemeStack B)) :
    let P := twoFibreProductStack z (schemeStackMap π)
    let c : StackInGroupoids.Hom P Z := TauCeti.Stack.twoFiberProduct.fst.{u + 1,u} z (schemeStackMap π)
    ∃ (W : Scheme.{u}) (l : StackInGroupoids.Hom (schemeStack W) P),
      IsRepresentableWith (HoldsViaSome @Etale) (l.vcomp c) ∧
      IsRepresentableWith (HoldsViaSome @Surjective) (l.vcomp c) := by
  intro P c
  obtain ⟨U, u, he, hs⟩ := hZ.exists_etale_atlas
  obtain ⟨g, hg⟩ := exists_schemeStackMap_eq_vcomp z u
  obtain ⟨W, e, s, het, hsur, h⟩ := etaleSurjectiveLiftOfSmooth π g
  let w := (schemeStackMap e).vcomp u
  let β := Bicategory.associator (B := SchPseudofunctor.{u}) (schemeStackMap e) u z
  have eq : (schemeStackMap e).vcomp (u.vcomp z) = (schemeStackMap s).vcomp (schemeStackMap π) := by
    rw [← hg, ← schemeStackMap_comp_eq, ← schemeStackMap_comp_eq, h]
  let cell := β ≪≫ eqToIso eq
  refine ⟨W, TauCeti.Stack.twoFiberProduct.lift.{u + 1,u} z (schemeStackMap π) w
    (schemeStackMap s) cell, ?_⟩
  unfold c
  rw [twoFiberProduct_lift_comp_fst_eq]
  exact isRepresentableWith_etale_surjective_comp_scheme e u he hs

end HodgeAtoms.Stack
