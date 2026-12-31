module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.absolute_change
import HodgeAtoms.Nodes.Concepts.dm_cotangent_comparison_change_target
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.virtual_class_unique.smooth_target_differential_change
public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u
/-- The normalized absolute comparison commutes with changing the relative presentation. -/
theorem chartAbsoluteTransport {X Z S : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hZ : IsDeligneMumford Z) (hS : IsAlgebraicStack S)
    {k : X.toSchPseudofunctor ⟶ Z.toSchPseudofunctor}
    {f : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    (A : RelativeDmCotangentPresentation k) (P P' : RelativeDmCotangentPresentation f)
    (h : S.toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
    (e : 𝟙 X.toSchPseudofunctor ≫ k ≅ f ≫ h)
    [HasDerivedCategory.{u+1} (SheafOfModules.{u+1}
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))] :
    let m := fun R : RelativeDmCotangentPresentation f =>
      (dmCotangentPresentationIso hX hZ k A).hom ≫
        (dmDerivedPullbackIdentityIso X hX).inv.app (A.cotangentObject hX hZ.isAlgebraicStack) ≫
        (RelativeDmCotangentDescent hX hX hZ.isAlgebraicStack hS k f (𝟙 _) h e A R).val
    m P ≫ (dmCotangentIdentitySquareIso hX hS f P P').hom = m P' := by
  intro m
  unfold m
  rw [Category.assoc, Category.assoc,
    dmCotangentComparisonChangeTarget hX hX hZ.isAlgebraicStack hS (𝟙 _) h e A P P']

end HodgeAtoms.Stack
