module

public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.dm_derived_action_descent.square_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_triangle_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_triangle_comparison.api
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.face_triangle

public section

open CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Pseudofunctor.StrongTrans Bicategory
namespace HodgeAtoms
universe u

attribute [local instance] HasDerivedCategory.standard _root_.Child1
set_option backward.isDefEq.respectTransparency false in
/-- A derived cocycle induces a commuting triangle on the pullbacks to the
three vertices, expressed using the chosen triangle comparisons. -/
theorem dmDerivedCocycleIso_triangle
    {X Y Z : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    (hY : IsDeligneMumford Y) (hZ : IsDeligneMumford Z)
    {p a : StackInGroupoids.Hom Y X} {i j k : StackInGroupoids.Hom Z Y}
    {r s t : StackInGroupoids.Hom Z X}
    (h₀ : j.vcomp p = i.vcomp p) (h₁ : i.vcomp a = k.vcomp p) (h₂ : k.vcomp a = j.vcomp a)
    (ip : i.vcomp p = r) (jp : j.vcomp p = r)
    (ia : i.vcomp a = s) (kp : k.vcomp p = s)
    (ka : k.vcomp a = t) (ja : j.vcomp a = t)
    (E : DerivedCategory.{u + 1} (DifferentialStackModules X))
    (z : (dmStackDerivedPullback p hX hY).obj E ≅ (dmStackDerivedPullback a hX hY).obj E)
    (hz : (dmStackDerivedPullback j hY hZ).mapIso z =
      dmDerivedCocycleIso hX hY hZ inferInstance inferInstance inferInstance h₀ h₁ h₂ E z) :
    ((dmEtaleDerivedTriangleComparison p i r (eqToIso ip) hY hX hZ).inv.app E ≫
      (dmStackDerivedPullback i hY hZ).map z.hom ≫
      (dmEtaleDerivedTriangleComparison a i s (eqToIso ia) hY hX hZ).hom.app E) ≫
    ((dmEtaleDerivedTriangleComparison p k s (eqToIso kp) hY hX hZ).inv.app E ≫
      (dmStackDerivedPullback k hY hZ).map z.hom ≫
      (dmEtaleDerivedTriangleComparison a k t (eqToIso ka) hY hX hZ).hom.app E) =
    ((dmEtaleDerivedTriangleComparison p j r (eqToIso jp) hY hX hZ).inv.app E ≫
      (dmStackDerivedPullback j hY hZ).map z.hom ≫
      (dmEtaleDerivedTriangleComparison a j t (eqToIso ja) hY hX hZ).hom.app E) := by
  have hstart := dmDerivedPullbackSquareIso_triangle hX hY hZ h₀ jp ip E
  have hmid := dmDerivedPullbackSquareIso_triangle hX hY hZ h₁ ia kp E
  have hend := dmDerivedPullbackSquareIso_triangle hX hY hZ h₂ ka ja E
  rw [dmDerivedCocycleIso_eq] at hz
  have H := congrArg Iso.hom hz
  simp only [Iso.trans_hom, Functor.mapIso_hom] at H
  apply (cancel_epi ((dmEtaleDerivedTriangleComparison p j r (eqToIso jp) hY hX hZ).hom.app E)).mp
  rw [H]
  simp only [Category.assoc, Iso.hom_inv_id_app_assoc, hend]
  rw [← hstart, ← hmid]
  simp only [Category.assoc, Iso.hom_inv_id_app_assoc]

end HodgeAtoms
