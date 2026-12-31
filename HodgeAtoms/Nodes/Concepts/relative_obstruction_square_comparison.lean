module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison_public.dmEtaleDerivedTwoMorphism
public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo

public noncomputable section

set_option autoImplicit false

open CategoryTheory TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Step 1 of the derived-pullback square comparison: apply the derived pullback along `j'` to
the inverse of the global comparison `b`. -/
def dmDerivedPullbackSquareStepInvB
    {M M' P' : StackInGroupoids.{u}}
    (hM : IsDeligneMumford M) (hM' : IsDeligneMumford M') (hP' : IsDeligneMumford P')
    [HasDerivedCategory.{u + 1}
      (SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing M.toSchPseudofunctor)))]
    [HasDerivedCategory.{u + 1}
      (SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing M'.toSchPseudofunctor)))]
    [HasDerivedCategory.{u + 1}
      (SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing P'.toSchPseudofunctor)))]
    (g : StackInGroupoids.Hom M' M) (j' : StackInGroupoids.Hom P' M')
    {K_old : DerivedCategory (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing M.toSchPseudofunctor)))}
    {K_E : DerivedCategory (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing M'.toSchPseudofunctor)))}
    (b : (dmStackDerivedPullback g hM hM').obj K_old ≅ K_E) :
    (dmStackDerivedPullback j' hM' hP').obj K_E ≅
      (dmStackDerivedPullback j' hM' hP').obj ((dmStackDerivedPullback g hM hM').obj K_old) :=
  (dmStackDerivedPullback j' hM' hP').mapIso b.symm

/-- Step 2 of the derived-pullback square comparison: invert the composition isomorphism for
`g` and `j'` at `K_old`. -/
def dmDerivedPullbackSquareStepCompGJPrime
    {M M' P' : StackInGroupoids.{u}}
    (hM : IsDeligneMumford M) (hM' : IsDeligneMumford M') (hP' : IsDeligneMumford P')
    [HasDerivedCategory.{u + 1}
      (SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing M.toSchPseudofunctor)))]
    [HasDerivedCategory.{u + 1}
      (SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing M'.toSchPseudofunctor)))]
    [HasDerivedCategory.{u + 1}
      (SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing P'.toSchPseudofunctor)))]
    (g : StackInGroupoids.Hom M' M) (j' : StackInGroupoids.Hom P' M')
    (K_old : DerivedCategory (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing M.toSchPseudofunctor)))) :
    (dmStackDerivedPullback j' hM' hP').obj ((dmStackDerivedPullback g hM hM').obj K_old) ≅
      (dmStackDerivedPullback (j' ≫ g : P'.toSchPseudofunctor ⟶ M.toSchPseudofunctor) hM hP').obj
        K_old :=
  ((dmDerivedPullbackCompIso g j' hM hM' hP').app K_old).symm

/-- Step 3 of the derived-pullback square comparison: apply the 2-cell comparison for `δ.symm`
at `K_old`. -/
def dmDerivedPullbackSquareStepDelta
    {M M' P P' : StackInGroupoids.{u}}
    (hM : IsDeligneMumford M) (hP' : IsDeligneMumford P')
    [HasDerivedCategory.{u + 1}
      (SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing M.toSchPseudofunctor)))]
    [HasDerivedCategory.{u + 1}
      (SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing P'.toSchPseudofunctor)))]
    (g : StackInGroupoids.Hom M' M) (j : StackInGroupoids.Hom P M)
    (j' : StackInGroupoids.Hom P' M') (u : StackInGroupoids.Hom P' P)
    (δ : (u ≫ j : P'.toSchPseudofunctor ⟶ M.toSchPseudofunctor) ≅ j' ≫ g)
    (K_old : DerivedCategory (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing M.toSchPseudofunctor)))) :
    (dmStackDerivedPullback (j' ≫ g : P'.toSchPseudofunctor ⟶ M.toSchPseudofunctor) hM hP').obj
        K_old ≅
      (dmStackDerivedPullback (u ≫ j : P'.toSchPseudofunctor ⟶ M.toSchPseudofunctor) hM hP').obj
        K_old :=
  (dmEtaleDerivedTwoMorphism hM hP' δ.symm).app K_old

/-- Step 4 of the derived-pullback square comparison: apply the composition isomorphism for
`j` and `u` at `K_old`. -/
def dmDerivedPullbackSquareStepCompJU
    {M P P' : StackInGroupoids.{u}}
    (hM : IsDeligneMumford M) (hP : IsDeligneMumford P) (hP' : IsDeligneMumford P')
    [HasDerivedCategory.{u + 1}
      (SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing M.toSchPseudofunctor)))]
    [HasDerivedCategory.{u + 1}
      (SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing P.toSchPseudofunctor)))]
    [HasDerivedCategory.{u + 1}
      (SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing P'.toSchPseudofunctor)))]
    (j : StackInGroupoids.Hom P M) (u : StackInGroupoids.Hom P' P)
    (K_old : DerivedCategory (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing M.toSchPseudofunctor)))) :
    (dmStackDerivedPullback (u ≫ j : P'.toSchPseudofunctor ⟶ M.toSchPseudofunctor) hM hP').obj
        K_old ≅
      (dmStackDerivedPullback u hP hP').obj ((dmStackDerivedPullback j hM hP).obj K_old) :=
  (dmDerivedPullbackCompIso j u hM hP hP').app K_old

/-- Step 5 of the derived-pullback square comparison: apply the derived pullback along `u` to
the piece comparison `o`. -/
def dmDerivedPullbackSquareStepO
    {M P P' : StackInGroupoids.{u}}
    (hM : IsDeligneMumford M) (hP : IsDeligneMumford P) (hP' : IsDeligneMumford P')
    [HasDerivedCategory.{u + 1}
      (SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing M.toSchPseudofunctor)))]
    [HasDerivedCategory.{u + 1}
      (SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing P.toSchPseudofunctor)))]
    [HasDerivedCategory.{u + 1}
      (SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing P'.toSchPseudofunctor)))]
    (j : StackInGroupoids.Hom P M) (u : StackInGroupoids.Hom P' P)
    {K_old : DerivedCategory (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing M.toSchPseudofunctor)))}
    {K_oldP : DerivedCategory (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing P.toSchPseudofunctor)))}
    (o : (dmStackDerivedPullback j hM hP).obj K_old ≅ K_oldP) :
    (dmStackDerivedPullback u hP hP').obj ((dmStackDerivedPullback j hM hP).obj K_old) ≅
      (dmStackDerivedPullback u hP hP').obj K_oldP :=
  (dmStackDerivedPullback u hP hP').mapIso o

/-- Given a 2-commuting square `δ : u ≫ j ≅ j' ≫ g` of Deligne–Mumford stacks together with
derived-pullback comparison isomorphisms `b : Lg K_old ≅ K_E`, `o : Lj K_old ≅ K_oldP`, and
`c : Lu K_oldP ≅ K_R`, the induced comparison isomorphism `Lj' K_E ≅ K_R`. -/
@[blueprint "relative_obstruction_square_comparison"]
def dmDerivedPullbackSquareComparison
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
    {K_E : DerivedCategory (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing M'.toSchPseudofunctor)))}
    {K_oldP : DerivedCategory (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing P.toSchPseudofunctor)))}
    {K_R : DerivedCategory (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing P'.toSchPseudofunctor)))}
    (b : (dmStackDerivedPullback g hM hM').obj K_old ≅ K_E)
    (o : (dmStackDerivedPullback j hM hP).obj K_old ≅ K_oldP)
    (c : (dmStackDerivedPullback u hP hP').obj K_oldP ≅ K_R) :
    (dmStackDerivedPullback j' hM' hP').obj K_E ≅ K_R :=
  dmDerivedPullbackSquareStepInvB hM hM' hP' g j' b ≪≫
    dmDerivedPullbackSquareStepCompGJPrime hM hM' hP' g j' K_old ≪≫
    dmDerivedPullbackSquareStepDelta hM hP' g j j' u δ K_old ≪≫
    dmDerivedPullbackSquareStepCompJU hM hP hP' j u K_old ≪≫
    dmDerivedPullbackSquareStepO hM hP hP' j u o ≪≫
    c

/-- The forward morphism of `dmDerivedPullbackSquareComparison` expands as the composite of its
six constituent arrows. -/
theorem dmDerivedPullbackSquareComparison_hom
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
    {K_E : DerivedCategory (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing M'.toSchPseudofunctor)))}
    {K_oldP : DerivedCategory (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing P.toSchPseudofunctor)))}
    {K_R : DerivedCategory (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing P'.toSchPseudofunctor)))}
    (b : (dmStackDerivedPullback g hM hM').obj K_old ≅ K_E)
    (o : (dmStackDerivedPullback j hM hP).obj K_old ≅ K_oldP)
    (c : (dmStackDerivedPullback u hP hP').obj K_oldP ≅ K_R) :
    (dmDerivedPullbackSquareComparison hM hM' hP hP' g j j' u δ b o c).hom =
      (dmStackDerivedPullback j' hM' hP').map b.inv ≫
        (dmDerivedPullbackCompIso g j' hM hM' hP').inv.app K_old ≫
        (dmEtaleDerivedTwoMorphism hM hP' δ.symm).hom.app K_old ≫
        (dmDerivedPullbackCompIso j u hM hP hP').hom.app K_old ≫
        (dmStackDerivedPullback u hP hP').map o.hom ≫
        c.hom := by
  rfl

/-- Precomposing `dmDerivedPullbackSquareComparison` with the composition isomorphism for `g` and
`j'` and the pullback of `b` cancels the first two steps, yielding the route through `δ.symm`,
`o`, and `c`. -/
theorem dmDerivedPullbackSquareComparison_cancel_hom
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
    {K_E : DerivedCategory (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing M'.toSchPseudofunctor)))}
    {K_oldP : DerivedCategory (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing P.toSchPseudofunctor)))}
    {K_R : DerivedCategory (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing P'.toSchPseudofunctor)))}
    (b : (dmStackDerivedPullback g hM hM').obj K_old ≅ K_E)
    (o : (dmStackDerivedPullback j hM hP).obj K_old ≅ K_oldP)
    (c : (dmStackDerivedPullback u hP hP').obj K_oldP ≅ K_R) :
    (dmDerivedPullbackCompIso g j' hM hM' hP').hom.app K_old ≫
        (dmStackDerivedPullback j' hM' hP').map b.hom ≫
        (dmDerivedPullbackSquareComparison hM hM' hP hP' g j j' u δ b o c).hom =
      (dmEtaleDerivedTwoMorphism hM hP' δ.symm).hom.app K_old ≫
        (dmDerivedPullbackCompIso j u hM hP hP').hom.app K_old ≫
        (dmStackDerivedPullback u hP hP').map o.hom ≫
        c.hom := by
  rw [dmDerivedPullbackSquareComparison_hom]
  rw [← CategoryTheory.Functor.map_comp_assoc, Iso.hom_inv_id,
    CategoryTheory.Functor.map_id, Category.id_comp]
  rw [← Category.assoc, Iso.hom_inv_id_app, Category.id_comp]

end HodgeAtoms.Stack
