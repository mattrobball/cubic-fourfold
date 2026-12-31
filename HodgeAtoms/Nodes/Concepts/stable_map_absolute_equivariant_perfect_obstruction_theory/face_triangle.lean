module

public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.dm_derived_action_descent.square_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_triangle_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_triangle_comparison.api
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.dm_derived_action_descent.equality_iso_refl.api

public section

open CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Pseudofunctor.StrongTrans Bicategory
namespace HodgeAtoms
universe u

attribute [local instance] HasDerivedCategory.standard _root_.Child1
set_option backward.isDefEq.respectTransparency false in
/-- The comparison around a face square agrees with comparing both paths
to any common representative by the derived triangle maps. -/
theorem dmDerivedPullbackSquareIso_triangle
    {X Y Z : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    (hY : IsDeligneMumford Y) (hZ : IsDeligneMumford Z)
    {p a : StackInGroupoids.Hom Y X} {i j : StackInGroupoids.Hom Z Y}
    {r : StackInGroupoids.Hom Z X}
    (h : i.vcomp p = j.vcomp a) (hi : i.vcomp p = r) (hj : j.vcomp a = r)
    (E : DerivedCategory.{u + 1} (DifferentialStackModules X)) :
    (dmDerivedPullbackSquareIso hX hY hY hZ h E).hom ≫
      (dmEtaleDerivedTriangleComparison a j r (eqToIso hj) hY hX hZ).hom.app E =
    (dmEtaleDerivedTriangleComparison p i r (eqToIso hi) hY hX hZ).hom.app E := by
  have aux : ∀ {f g k : StackInGroupoids.Hom Z X} (e : f = g) (s : f = k) (t : g = k),
      (dmStackDerivedPullbackEqualityAppIso f g e hX hZ E).hom ≫
        (dmEtaleDerivedTwoMorphism hX hZ (eqToIso t)).hom.app E =
        (dmEtaleDerivedTwoMorphism hX hZ (eqToIso s)).hom.app E := by
    intro f g k e s t
    subst g k
    rw [dmStackDerivedPullbackEqualityAppIso_rfl, Iso.refl_hom, Category.id_comp]
  have hc := dmEtaleDerivedPullbackCoherence.{u}.choose_spec.choose_spec.2.2.2.2.2.2.2 hX hY hZ
  rw [dmEtaleDerivedTriangleComparison_eq, dmEtaleDerivedTriangleComparison_eq,
    hc a j, hc p i]
  simp only [Iso.trans_hom, NatTrans.comp_app, Iso.symm_hom]
  apply (cancel_epi ((dmDerivedPullbackCompIso p i hX hY hZ).hom.app E)).mp
  rw [← Category.assoc, dmDerivedPullbackSquareIso_hom, Category.assoc,
    Iso.hom_inv_id_app_assoc, Iso.hom_inv_id_app_assoc]
  exact aux h hi hj

end HodgeAtoms
