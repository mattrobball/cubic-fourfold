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
/-- Check the derived cocycle after mapping the three vertex pullbacks to
comparison objects. Only the last comparison needs to be monic. -/
theorem dmDerivedCocycleIso_of_faces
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
    {A B C : DerivedCategory.{u + 1} (DifferentialStackModules Z)}
    (b₀ : (dmStackDerivedPullback r hX hZ).obj E ⟶ A)
    (b₁ : (dmStackDerivedPullback s hX hZ).obj E ⟶ B)
    (b₂ : (dmStackDerivedPullback t hX hZ).obj E ⟶ C) [Mono b₂]
    (x : A ⟶ B) (y : B ⟶ C) (w : A ⟶ C) (hw : x ≫ y = w)
    (hi : (dmStackDerivedPullback i hY hZ).map z.hom ≫
        (dmEtaleDerivedTriangleComparison a i s (eqToIso ia) hY hX hZ).hom.app E ≫ b₁ =
      (dmEtaleDerivedTriangleComparison p i r (eqToIso ip) hY hX hZ).hom.app E ≫ b₀ ≫ x)
    (hj : (dmStackDerivedPullback j hY hZ).map z.hom ≫
        (dmEtaleDerivedTriangleComparison a j t (eqToIso ja) hY hX hZ).hom.app E ≫ b₂ =
      (dmEtaleDerivedTriangleComparison p j r (eqToIso jp) hY hX hZ).hom.app E ≫ b₀ ≫ w)
    (hk : (dmStackDerivedPullback k hY hZ).map z.hom ≫
        (dmEtaleDerivedTriangleComparison a k t (eqToIso ka) hY hX hZ).hom.app E ≫ b₂ =
      (dmEtaleDerivedTriangleComparison p k s (eqToIso kp) hY hX hZ).hom.app E ≫ b₁ ≫ y) :
    (dmStackDerivedPullback j hY hZ).mapIso z =
      dmDerivedCocycleIso hX hY hZ inferInstance inferInstance inferInstance h₀ h₁ h₂ E z := by
  rw [dmDerivedCocycleIso_eq]
  apply Iso.ext
  apply (cancel_mono ((dmEtaleDerivedTriangleComparison a j t (eqToIso ja) hY hX hZ).hom.app E ≫ b₂)).mp
  simp only [Iso.trans_hom, Functor.mapIso_hom, Category.assoc]
  have hstart := dmDerivedPullbackSquareIso_triangle hX hY hZ h₀ jp ip E
  have hmid := dmDerivedPullbackSquareIso_triangle hX hY hZ h₁ ia kp E
  have hend := dmDerivedPullbackSquareIso_triangle hX hY hZ h₂ ka ja E
  rw [hj, reassoc_of% hend, hk, reassoc_of% hmid,
    ← Category.assoc _ b₁ y, ← Category.assoc _ (_ ≫ b₁) y, hi]
  simp only [Category.assoc, hw, reassoc_of% hstart]

end HodgeAtoms
