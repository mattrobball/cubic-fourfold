module

public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.dm_derived_action_descent.square_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_triangle_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_triangle_comparison.api
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.dm_derived_action_descent.equality_iso_refl.api

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.dm_pullback_laws
public section

open CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Pseudofunctor.StrongTrans Bicategory
namespace HodgeAtoms
universe u

attribute [local instance] HasDerivedCategory.standard _root_.Child1
set_option backward.isDefEq.respectTransparency false in
/-- After identifying both paths to the identity by the triangle
comparisons, the restriction of a unital coefficient is the identity. -/
theorem dmDerivedUnitIso_triangle
    {X Y : StackInGroupoids.{u}} (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    {p a : StackInGroupoids.Hom Y X} {d : StackInGroupoids.Hom X Y}
    (hp : d.vcomp p = Pseudofunctor.StrongTrans.id X.toSchPseudofunctor)
    (ha : d.vcomp a = Pseudofunctor.StrongTrans.id X.toSchPseudofunctor)
    (E : DerivedCategory.{u + 1} (DifferentialStackModules X))
    (z : (dmStackDerivedPullback p hX hY).obj E ≅ (dmStackDerivedPullback a hX hY).obj E)
    (hz : (dmStackDerivedPullback d hY hX).mapIso z =
      dmDerivedUnitIso hX hY inferInstance inferInstance hp ha E) :
    (dmEtaleDerivedTriangleComparison p d _ (eqToIso hp) hY hX hX).inv.app E ≫
        (dmStackDerivedPullback d hY hX).map z.hom ≫
        (dmEtaleDerivedTriangleComparison a d _ (eqToIso ha) hY hX hX).hom.app E =
      𝟙 _ := by
  have aux : ∀ {f g : StackInGroupoids.Hom X X} (e : f = g),
      (dmStackDerivedPullbackEqualityAppIso f g e hX hX E).hom =
        (dmEtaleDerivedTwoMorphism hX hX (eqToIso e)).hom.app E := by
    intro f g e
    subst g
    rw [dmStackDerivedPullbackEqualityAppIso_rfl]
    exact (dmEtaleDerivedTwoMorphism_refl_app hX hX f E).symm
  have tri : ∀ {g : StackInGroupoids.Hom Y X}
      (e : d.vcomp g = Pseudofunctor.StrongTrans.id X.toSchPseudofunctor),
      (dmDerivedPullbackSectionIso hX hY e E).hom =
        (dmEtaleDerivedTriangleComparison g d _ (eqToIso e) hY hX hX).hom.app E ≫
          (dmDerivedPullbackIdentityIso X hX).hom.app E := by
    intro g e
    have hc := dmEtaleDerivedPullbackCoherence.{u}.choose_spec.choose_spec.2.2.2.2.2.2.2 hX hY hX
    rw [dmEtaleDerivedTriangleComparison_eq, hc g d]
    simp only [Iso.trans_hom, NatTrans.comp_app, Iso.symm_hom]
    apply (cancel_epi ((dmDerivedPullbackCompIso g d hX hY hX).hom.app E)).mp
    rw [dmDerivedPullbackSectionIso_hom, aux e, Category.assoc, Iso.hom_inv_id_app_assoc]
  rw [dmDerivedUnitIso_eq] at hz
  have H := congrArg Iso.hom hz
  simp only [Functor.mapIso_hom, Iso.trans_hom, Iso.symm_hom] at H
  apply (cancel_mono ((dmDerivedPullbackIdentityIso X hX).hom.app E)).mp
  rw [Category.assoc, Category.assoc, ← tri ha, H, Category.assoc, Iso.inv_hom_id,
    Category.comp_id, tri hp, Iso.inv_hom_id_app_assoc, Category.id_comp]

end HodgeAtoms
