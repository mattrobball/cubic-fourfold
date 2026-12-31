module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.relative_dm_cotangent_change_base_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent
import all HodgeAtoms.Nodes.Concepts.relative_dm_cotangent_change_base_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The change-of-base map of a presentation map over `(𝟙 X, h)` equals the inverse identity
pullback comparison followed by the descended cotangent comparison of the square. -/
theorem relativeDmCotangentChangeBaseMap_eq_descent
    {X B S : StackInGroupoids.{u}}
    {f : StackInGroupoids.Hom X S} {g : StackInGroupoids.Hom X B}
    {A : RelativeDmCotangentPresentation f} {G : RelativeDmCotangentPresentation g}
    (h : StackInGroupoids.Hom B S) (e : (𝟙 X.toSchPseudofunctor) ≫ f ≅ g ≫ h)
    (P : RelativeDmCotangentPresentationMap (X := X) (S := S) (X' := X) (S' := B)
      A G (𝟙 X.toSchPseudofunctor) h e)
    (hX : IsDeligneMumford X) (hB : IsAlgebraicStack B) (hS : IsAlgebraicStack S)
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))] :
    relativeDmCotangentChangeBaseMap h e P hX hB hS =
      (dmDerivedPullbackIdentityIso X hX).inv.app (A.cotangentObject hX hS) ≫
        (RelativeDmCotangentDescent hX hX hS hB f g (𝟙 X.toSchPseudofunctor) h e A G).val := by
  unfold relativeDmCotangentChangeBaseMap
  congr 1
  let idCell :=
    (Bicategory.leftUnitor (a := X.toSchPseudofunctor) (b := B.toSchPseudofunctor) g).trans
      (Bicategory.rightUnitor (a := X.toSchPseudofunctor) (b := B.toSchPseudofunctor) g).symm
  exact ((relativeDmCotangent_pasting hX hX hX hS hB hB
    (𝟙 X.toSchPseudofunctor) h (𝟙 X.toSchPseudofunctor) (𝟙 B.toSchPseudofunctor)
    e idCell A G G).2.2 P).symm

end HodgeAtoms.Stack
