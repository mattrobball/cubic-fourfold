module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Sites.CoversTop.Basic
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.CategoryTheory.Limits.Preserves.Finite
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Restriction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.slice_module_restriction_exact
import TauCeti.Algebra.Category.ModuleCat.Sheaf.LocalIsomorphism
import StacksFrontier.Algebra.Homology.DerivedCategory.MapDerivedCategoryHomology

public noncomputable section

open CategoryTheory CategoryTheory.Limits TauCeti.SheafOfModules

namespace HodgeAtoms.Stack

universe u v w w'

/-- A morphism in the derived category of sheaves of modules is an isomorphism when its
restrictions to the slices over a covering family are isomorphisms, at any choices of the
derived-category models. -/
@[blueprint "derived_isIso_of_slices_isIso"]
theorem derived_isIso_of_slices_isIso
    {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    (R : Sheaf J CommRingCat.{u})
    [HasDerivedCategory.{w} (SheafOfModules.{u} (ringCatSheaf R))]
    {I : Type v} (U : I → C) (hcover : J.CoversTop U)
    [∀ i, HasDerivedCategory.{w'} (SheafOfModules.{u} (ringCatSheaf (R.over (U i))))]
    {K L : DerivedCategory (SheafOfModules.{u} (ringCatSheaf R))} (f : K ⟶ L)
    (hf : ∀ i,
      letI := (HodgeAtoms.Stack.sliceModuleRestriction_exact (ringCatSheaf R) (U i)).1.1
      letI := (HodgeAtoms.Stack.sliceModuleRestriction_exact (ringCatSheaf R) (U i)).1.2
      letI : (SheafOfModules.overFunctor (ringCatSheaf R) (U i)).Additive :=
        preservesFiniteColimits_le_additiveFunctor _ _ _
          (HodgeAtoms.Stack.sliceModuleRestriction_exact (ringCatSheaf R) (U i)).1.2
      letI : HasDerivedCategory.{w'} (SheafOfModules.{u} ((ringCatSheaf R).over (U i))) :=
        inferInstanceAs (HasDerivedCategory.{w'}
          (SheafOfModules.{u} (ringCatSheaf (R.over (U i)))))
      IsIso ((SheafOfModules.overFunctor (ringCatSheaf R) (U i)).mapDerivedCategory.map f)) :
    IsIso f := by
  rw [DerivedCategory.isIso_iff]
  intro n
  refine (SheafOfModules.isIso_iff_of_coversTop hcover
    ((DerivedCategory.homologyFunctor _ n).map f)).mpr ?_
  intro i
  let F := SheafOfModules.overFunctor (ringCatSheaf R) (U i)
  letI : HasDerivedCategory.{w'} (SheafOfModules.{u} ((ringCatSheaf R).over (U i))) :=
    inferInstanceAs (HasDerivedCategory.{w'}
      (SheafOfModules.{u} (ringCatSheaf (R.over (U i)))))
  haveI : F.Additive :=
    preservesFiniteColimits_le_additiveFunctor _ _ _
      (HodgeAtoms.Stack.sliceModuleRestriction_exact (ringCatSheaf R) (U i)).1.2
  haveI : PreservesFiniteLimits F :=
    (HodgeAtoms.Stack.sliceModuleRestriction_exact (ringCatSheaf R) (U i)).1.1
  haveI : PreservesFiniteColimits F :=
    (HodgeAtoms.Stack.sliceModuleRestriction_exact (ringCatSheaf R) (U i)).1.2
  have h1 : IsIso ((DerivedCategory.homologyFunctor _ n).map (F.mapDerivedCategory.map f)) :=
    (DerivedCategory.isIso_iff _ (F.mapDerivedCategory.map f)).mp (hf i) n
  have h2 : IsIso (F.map ((DerivedCategory.homologyFunctor _ n).map f)) :=
    ((Stacks.CategoryTheory.Functor.isIso_homologyFunctor_map_mapDerivedCategory_map_iff F) f n).mp h1
  change IsIso (F.map ((DerivedCategory.homologyFunctor _ n).map f))
  exact h2

end HodgeAtoms.Stack
