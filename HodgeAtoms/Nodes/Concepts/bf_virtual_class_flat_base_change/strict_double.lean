module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.LocallyFree
public import StacksFrontier.AlgebraicGeometry.Topologies.ModuleTypesOnSite
public import StacksFrontier.CategoryTheory.Sites.Cohomology.StrictlyPerfect.ConeOfAMorphism
public import Mathlib.Algebra.Homology.Double
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
import StacksFrontier.CategoryTheory.Sites.Cohomology.StrictlyPerfect.TensorOfStrictlyPerfectComplexes
import StacksFrontier.CategoryTheory.Sites.Cohomology.Perfect.StructureSheafPerfect
import StacksFrontier.CategoryTheory.Sites.Cohomology.Duals.LocallyStrictlyPerfectDualComplex
import StacksFrontier.CategoryTheory.Sites.Cohomology.Slice.RestrictionOfComplexes

public section

open CategoryTheory
open CategoryTheory.Limits
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u

/-- If the two terms of a two-term complex are finite free sheaves of modules on a slice,
then its image under restriction to that slice is strictly perfect. -/
@[blueprint "HodgeAtoms.Stack.strictlyPerfect_of_finiteFree_double"]
theorem strictlyPerfect_of_finiteFree_double
    {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
    {R : Sheaf J CommRingCat.{u}} [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    [∀ V : C, HasSheafify (J.over V) AddCommGrpCat.{u}]
    [∀ V : C, (J.over V).WEqualsLocallyBijective AddCommGrpCat.{u}]
    {M N : SheafOfModules.{u} (ringCatSheaf R)}
    (d : M ⟶ N) (U : C)
    (hM : Stacks.SheafOfModules.IsFiniteFree ((ringCatSheaf R).over U) (M.over U))
    (hN : Stacks.SheafOfModules.IsFiniteFree ((ringCatSheaf R).over U) (N.over U)) :
    Stacks.IsStrictlyPerfect ((ringCatSheaf R).over U)
      (((SheafOfModules.overFunctor (ringCatSheaf R) U).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj
        (HomologicalComplex.double (i₀ := -1) (i₁ := 0) d (by decide))) := by
  let F := SheafOfModules.overFunctor (ringCatSheaf R) U
  let K : CochainComplex (SheafOfModules.{u} (ringCatSheaf R)) ℤ :=
    HomologicalComplex.double (i₀ := -1) (i₁ := 0) d (by decide)
  let E : CochainComplex (SheafOfModules.{u} ((ringCatSheaf R).over U)) ℤ :=
    (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K
  haveI : F.Additive :=
    Stacks.Root.SheafOfModules.overFunctor_additive (ringCatSheaf R) U
  have finiteFree_to_direct :
      ∀ (L : SheafOfModules.{u} ((ringCatSheaf R).over U)),
        Stacks.SheafOfModules.IsFiniteFree ((ringCatSheaf R).over U) L →
        Stacks.IsDirectSummandOfFiniteFree ((ringCatSheaf R).over U) L := by
    intro L hL
    obtain ⟨n, ι, ⟨hι⟩⟩ :=
      (Stacks.SheafOfModules.isFiniteFree_iff_exists_isColimit
        ((ringCatSheaf R).over U) L).mp hL
    classical
    refine Stacks.SheafOfModules.Tensor.isDirectSummandOfFiniteFree_of_cofan
      (R := R.over U)
      (M := fun _ : Fin n => SheafOfModules.unit ((ringCatSheaf R).over U))
      (c := Cofan.mk L ι) hι ?_ ?_
    · exact Set.finite_univ.subset (Set.subset_univ _)
    · intro i
      exact Stacks.SheafOfModules.isDirectSummandOfFiniteFree_unit ((ringCatSheaf R).over U)
  have hM_direct :
      Stacks.IsDirectSummandOfFiniteFree ((ringCatSheaf R).over U) (F.obj M) :=
    finiteFree_to_direct (F.obj M) hM
  have hN_direct :
      Stacks.IsDirectSummandOfFiniteFree ((ringCatSheaf R).over U) (F.obj N) :=
    finiteFree_to_direct (F.obj N) hN
  change Stacks.IsStrictlyPerfect ((ringCatSheaf R).over U) E
  refine ⟨?_, ?_⟩
  · refine Set.Finite.subset
      ((Set.finite_singleton (-1 : ℤ)).union (Set.finite_singleton (0 : ℤ))) ?_
    intro i hi
    by_cases hneg : i = -1
    · simp [hneg]
    · by_cases hzero : i = 0
      · simp [hzero]
      · refine absurd ?_ hi
        have hzeroK : IsZero (K.X i) :=
          HomologicalComplex.isZero_double_X d (by decide) i hneg hzero
        have hzeroE : IsZero (E.X i) := by
          simpa only [E, Functor.mapHomologicalComplex_obj_X] using F.map_isZero hzeroK
        exact hzeroE
  · intro i
    by_cases hneg : i = -1
    · subst hneg
      refine Stacks.IsDirectSummandOfFiniteFree.of_iso ((ringCatSheaf R).over U)
        (F.mapIso (HomologicalComplex.doubleXIso₀ d (by decide))) ?_
      simpa only [E, F, Functor.mapHomologicalComplex_obj_X] using hM_direct
    · by_cases hzero : i = 0
      · subst hzero
        refine Stacks.IsDirectSummandOfFiniteFree.of_iso ((ringCatSheaf R).over U)
          (F.mapIso (HomologicalComplex.doubleXIso₁ d (by decide) (by decide))) ?_
        simpa only [E, F, Functor.mapHomologicalComplex_obj_X] using hN_direct
      · refine Stacks.SheafOfModules.Strict.isDirectSummandOfFiniteFree_of_isZero
          ((ringCatSheaf R).over U) ?_
        have hzeroK : IsZero (K.X i) :=
          HomologicalComplex.isZero_double_X d (by decide) i hneg hzero
        simpa only [E, Functor.mapHomologicalComplex_obj_X] using F.map_isZero hzeroK

end HodgeAtoms.Stack
