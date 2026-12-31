module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.Concepts.dm_cotangent_torus_linearization_laws.pasted_cell
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.dm_derived_action_descent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.dm_derived_action_descent.square_iso
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.dm_derived_action_descent.equality_iso_refl.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting
import HodgeAtoms.Nodes.Concepts.strongTrans_vcomp_assoc
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
import Mathlib.CategoryTheory.Bicategory.Strict.Basic

/-!
# Pasting of strictly commuting squares for the relative cotangent comparison

For squares of stacks which commute on the nose, the comparison of relative cotangent complexes
respects composition, identities and equalities of the horizontal arrows.
-/

public section

open CategoryTheory TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false

variable {X S X' S' X'' S'' : StackInGroupoids.{u}}
  (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X') (hX'' : IsDeligneMumford X'')
  (hS : IsAlgebraicStack S) (hS' : IsAlgebraicStack S') (hS'' : IsAlgebraicStack S'')
  {f : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
  {f' : X'.toSchPseudofunctor ⟶ S'.toSchPseudofunctor}
  {f'' : X''.toSchPseudofunctor ⟶ S''.toSchPseudofunctor}
  [HasDerivedCategory.{u + 1} (DifferentialStackModules X)]
  [HasDerivedCategory.{u + 1} (DifferentialStackModules X')]
  [HasDerivedCategory.{u + 1} (DifferentialStackModules X'')]

/-- The cotangent comparison of a composite of two squares which commute on the nose. -/
@[blueprint "dm_cotangent_descent_strict_pasting"]
theorem relativeDmCotangentDescent_comp_eqToIso
    {g : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {h : S'.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {g' : X''.toSchPseudofunctor ⟶ X'.toSchPseudofunctor}
    {h' : S''.toSchPseudofunctor ⟶ S'.toSchPseudofunctor}
    (e : g ≫ f = f' ≫ h) (e' : g' ≫ f' = f'' ≫ h') (E : (g' ≫ g) ≫ f = f'' ≫ h' ≫ h)
    (A : RelativeDmCotangentPresentation f) (B : RelativeDmCotangentPresentation f')
    (C : RelativeDmCotangentPresentation f'') :
    (RelativeDmCotangentDescent hX hX'' hS hS'' f f'' (g' ≫ g) (h' ≫ h) (eqToIso E) A C).val =
      (dmDerivedPullbackCompIso g g' hX hX' hX'').hom.app (A.cotangentObject hX hS) ≫
        (dmStackDerivedPullback g' hX' hX'').map
          (RelativeDmCotangentDescent hX hX' hS hS' f f' g h (eqToIso e) A B).val ≫
          (RelativeDmCotangentDescent hX' hX'' hS' hS'' f' f'' g' h' (eqToIso e') B C).val :=
  (congrArg (fun c => (RelativeDmCotangentDescent hX hX'' hS hS'' f f'' (g' ≫ g) (h' ≫ h)
      c A C).val) (pastedCell_eqToIso e e' E).symm).trans
    (relativeDmCotangent_pasting hX hX' hX'' hS hS' hS'' g h g' h' (eqToIso e) (eqToIso e')
      A B C).2.1

/-- The cotangent comparison of the identity square is the identity comparison. -/
@[blueprint "dm_cotangent_descent_strict_identity"]
theorem relativeDmCotangentDescent_id_eqToIso
    (e : 𝟙 X.toSchPseudofunctor ≫ f = f ≫ 𝟙 S.toSchPseudofunctor)
    (A : RelativeDmCotangentPresentation f) :
    (RelativeDmCotangentDescent hX hX hS hS f f (𝟙 X.toSchPseudofunctor)
        (𝟙 S.toSchPseudofunctor) (eqToIso e) A A).val =
      (dmDerivedPullbackIdentityIso X hX).hom.app (A.cotangentObject hX hS) :=
  (congrArg (fun c => (RelativeDmCotangentDescent hX hX hS hS f f (𝟙 X.toSchPseudofunctor)
      (𝟙 S.toSchPseudofunctor) c A A).val) (unitors_eqToIso f e).symm).trans
    (relativeDmCotangent_pasting hX hX hX hS hS hS (𝟙 _) (𝟙 _) (𝟙 _) (𝟙 _) (eqToIso e)
      (eqToIso e) A A A).1

/-- The cotangent comparisons of two squares with equal sides agree up to the comparison of the
derived pull-backs along equal morphisms. -/
@[blueprint "dm_cotangent_descent_strict_congr"]
theorem relativeDmCotangentDescent_congr
    {g₁ g₂ : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {h₁ h₂ : S'.toSchPseudofunctor ⟶ S.toSchPseudofunctor} (hg : g₁ = g₂) (hh : h₁ = h₂)
    (e₁ : g₁ ≫ f = f' ≫ h₁) (e₂ : g₂ ≫ f = f' ≫ h₂)
    (A : RelativeDmCotangentPresentation f) (B : RelativeDmCotangentPresentation f') :
    (RelativeDmCotangentDescent hX hX' hS hS' f f' g₁ h₁ (eqToIso e₁) A B).val =
      (dmStackDerivedPullbackEqualityAppIso g₁ g₂ hg hX hX' (A.cotangentObject hX hS)).hom ≫
        (RelativeDmCotangentDescent hX hX' hS hS' f f' g₂ h₂ (eqToIso e₂) A B).val := by
  subst hg hh
  rw [dmStackDerivedPullbackEqualityAppIso_rfl]
  exact (Category.id_comp _).symm

end HodgeAtoms.Stack
