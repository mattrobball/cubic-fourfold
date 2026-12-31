module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.relative_obstruction_square_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison_public.dmDerivedPullbackIdentityIso
public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo

public noncomputable section

set_option autoImplicit false

open CategoryTheory TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Step 0 of the comparison for the new theory: identify the pullback along `j'` of an
object with its pullback after the identity pullback along `M'`, using the inverse identity
comparison. -/
def dmDerivedPullbackSquareStepId
    {M' P' : StackInGroupoids.{u}}
    (hM' : IsDeligneMumford M') (hP' : IsDeligneMumford P')
    [HasDerivedCategory.{u + 1}
      (SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing M'.toSchPseudofunctor)))]
    [HasDerivedCategory.{u + 1}
      (SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing P'.toSchPseudofunctor)))]
    (j' : StackInGroupoids.Hom P' M')
    {K_new : DerivedCategory (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing M'.toSchPseudofunctor)))} :
    (dmStackDerivedPullback j' hM' hP').obj K_new ≅
      (dmStackDerivedPullback j' hM' hP').obj
        ((dmStackDerivedPullback
          (Pseudofunctor.StrongTrans.id M'.toSchPseudofunctor) hM' hM').obj K_new) :=
  (dmStackDerivedPullback j' hM' hP').mapIso
    ((dmDerivedPullbackIdentityIso M' hM').symm.app K_new)

/-- Given a 2-commuting square `δ : u ≫ j ≅ j' ≫ g` of Deligne–Mumford stacks together with
derived-pullback comparison isomorphisms `b : Lg K_old ≅ K_E`, `o : Lj K_old ≅ K_oldP`,
`c : Lu K_oldP ≅ K_R`, and `z : Lid K_new ≅ K_E`, the induced comparison isomorphism
`Lj' K_new ≅ K_R` for the new theory, obtained from the identity comparison and the comparison
for `E`. -/
@[blueprint "relative_obstruction_square_comparison_new"]
def dmDerivedPullbackSquareComparisonNew
    {M M' P P' : StackInGroupoids.{u}}
    (hM : IsDeligneMumford M) (hM' : IsDeligneMumford M')
    (hP : IsDeligneMumford P) (hP' : IsDeligneMumford P')
    [HasDerivedCategory.{u + 1}
      (SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing M.toSchPseudofunctor)))]
    [HasDerivedCategory.{u + 1}
      (SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing M'.toSchPseudofunctor)))]
    [HasDerivedCategory.{u + 1}
      (SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing P.toSchPseudofunctor)))]
    [HasDerivedCategory.{u + 1}
      (SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing P'.toSchPseudofunctor)))]
    (g : StackInGroupoids.Hom M' M) (j : StackInGroupoids.Hom P M)
    (j' : StackInGroupoids.Hom P' M') (u : StackInGroupoids.Hom P' P)
    (δ : (u ≫ j : P'.toSchPseudofunctor ⟶ M.toSchPseudofunctor) ≅ j' ≫ g)
    {K_old : DerivedCategory (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing M.toSchPseudofunctor)))}
    {K_new : DerivedCategory (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing M'.toSchPseudofunctor)))}
    {K_E : DerivedCategory (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing M'.toSchPseudofunctor)))}
    {K_oldP : DerivedCategory (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing P.toSchPseudofunctor)))}
    {K_R : DerivedCategory (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing P'.toSchPseudofunctor)))}
    (b : (dmStackDerivedPullback g hM hM').obj K_old ≅ K_E)
    (o : (dmStackDerivedPullback j hM hP).obj K_old ≅ K_oldP)
    (c : (dmStackDerivedPullback u hP hP').obj K_oldP ≅ K_R)
    (z : (dmStackDerivedPullback
      (Pseudofunctor.StrongTrans.id M'.toSchPseudofunctor) hM' hM').obj K_new ≅ K_E) :
    (dmStackDerivedPullback j' hM' hP').obj K_new ≅ K_R :=
  dmDerivedPullbackSquareStepId hM' hP' j' ≪≫
    (dmStackDerivedPullback j' hM' hP').mapIso z ≪≫
    dmDerivedPullbackSquareComparison hM hM' hP hP' g j j' u δ b o c

/-- The forward morphism of `dmDerivedPullbackSquareComparisonNew` expands as the identity step,
the pullback of `z`, and the comparison for the intermediate theory. -/
theorem dmDerivedPullbackSquareComparisonNew_hom
    {M M' P P' : StackInGroupoids.{u}}
    (hM : IsDeligneMumford M) (hM' : IsDeligneMumford M')
    (hP : IsDeligneMumford P) (hP' : IsDeligneMumford P')
    [HasDerivedCategory.{u + 1}
      (SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing M.toSchPseudofunctor)))]
    [HasDerivedCategory.{u + 1}
      (SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing M'.toSchPseudofunctor)))]
    [HasDerivedCategory.{u + 1}
      (SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing P.toSchPseudofunctor)))]
    [HasDerivedCategory.{u + 1}
      (SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing P'.toSchPseudofunctor)))]
    (g : StackInGroupoids.Hom M' M) (j : StackInGroupoids.Hom P M)
    (j' : StackInGroupoids.Hom P' M') (u : StackInGroupoids.Hom P' P)
    (δ : (u ≫ j : P'.toSchPseudofunctor ⟶ M.toSchPseudofunctor) ≅ j' ≫ g)
    {K_old : DerivedCategory (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing M.toSchPseudofunctor)))}
    {K_new : DerivedCategory (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing M'.toSchPseudofunctor)))}
    {K_E : DerivedCategory (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing M'.toSchPseudofunctor)))}
    {K_oldP : DerivedCategory (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing P.toSchPseudofunctor)))}
    {K_R : DerivedCategory (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing P'.toSchPseudofunctor)))}
    (b : (dmStackDerivedPullback g hM hM').obj K_old ≅ K_E)
    (o : (dmStackDerivedPullback j hM hP).obj K_old ≅ K_oldP)
    (c : (dmStackDerivedPullback u hP hP').obj K_oldP ≅ K_R)
    (z : (dmStackDerivedPullback
      (Pseudofunctor.StrongTrans.id M'.toSchPseudofunctor) hM' hM').obj K_new ≅ K_E) :
    (dmDerivedPullbackSquareComparisonNew hM hM' hP hP' g j j' u δ b o c z).hom =
      (dmStackDerivedPullback j' hM' hP').map
          ((dmDerivedPullbackIdentityIso M' hM').symm.app K_new).hom ≫
        (dmStackDerivedPullback j' hM' hP').map z.hom ≫
        (dmDerivedPullbackSquareComparison hM hM' hP hP' g j j' u δ b o c).hom := by
  rfl

end HodgeAtoms.Stack
