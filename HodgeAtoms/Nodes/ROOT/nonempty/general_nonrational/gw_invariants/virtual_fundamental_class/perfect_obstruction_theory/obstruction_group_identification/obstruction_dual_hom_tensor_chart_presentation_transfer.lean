module

public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.child2.sheaf_equivalence
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import StacksFrontier.CategoryTheory.Sites.AbelianSheafificationExistence

import StacksFrontier.CategoryTheory.Sites.Modules.GrothendieckAbelianSmall
import StacksFrontier.Homology.Injectives.KInjective.FunctorialResolution
public import TauCeti.Algebra.Homology.DerivedCategory.KInjective

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import StacksFrontier.CategoryTheory.Sites.Cohomology.Slice.RestrictionOfComplexes

public noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace HodgeAtoms.Stack

attribute [local instance 2000] HasDerivedCategory.standard
attribute [local instance high]
  Stacks.CategoryTheory.GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
  Stacks.CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_addCommGrpCat_diagonal

variable {D : Type 1} [Category.{1} D] {J : GrothendieckTopology D}
  {R S : Sheaf J RingCat.{1}}

theorem exactFunctor_preserves_Q_iso {A B : Type*} [Category* A] [Category* B]
    [Abelian A] [Abelian B] [HasDerivedCategory A] [HasDerivedCategory B]
    (G : A ⥤ B) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    {C E : CochainComplex A ℤ} (i : DerivedCategory.Q.obj C ≅ DerivedCategory.Q.obj E) :
    let F := G.mapHomologicalComplex (ComplexShape.up ℤ)
    Nonempty (DerivedCategory.Q.obj (F.obj C) ≅ DerivedCategory.Q.obj (F.obj E)) := by
  exact ⟨(G.mapDerivedCategoryFactors.app C).symm ≪≫ G.mapDerivedCategory.mapIso i ≪≫
    G.mapDerivedCategoryFactors.app E⟩

theorem restrictScalars_Q_iso (e : R ≅ S)
    {C E : CochainComplex (SheafOfModules.{1} S) ℤ}
    (i : DerivedCategory.Q.obj C ≅ DerivedCategory.Q.obj E) :
    let F := (SheafOfModules.restrictScalars.{1} e.hom).mapHomologicalComplex (ComplexShape.up ℤ)
    Nonempty (DerivedCategory.Q.obj (F.obj C) ≅ DerivedCategory.Q.obj (F.obj E)) := by
  let G := SheafOfModules.restrictScalars.{1} e.hom
  haveI : PreservesFiniteLimits G := (sheafRestrictEquivalence e).2.1
  haveI : PreservesFiniteColimits G := (sheafRestrictEquivalence e).2.2
  exact exactFunctor_preserves_Q_iso G i

theorem restrictScalars_Q_roundtrip (e : R ≅ S)
    (C : CochainComplex (SheafOfModules.{1} R) ℤ) :
    let F := (SheafOfModules.restrictScalars.{1} e.hom).mapHomologicalComplex (ComplexShape.up ℤ)
    let G := (SheafOfModules.restrictScalars.{1} e.inv).mapHomologicalComplex (ComplexShape.up ℤ)
    Nonempty (DerivedCategory.Q.obj (F.obj (G.obj C)) ≅ DerivedCategory.Q.obj C) := by
  intro F G
  let t : G ⋙ F ≅ 𝟭 _ :=
    Functor.mapHomologicalComplexCompIso (sheafRestrictEquiv e).counitIso _ ≪≫
      Functor.mapHomologicalComplexIdIso _ _
  exact ⟨DerivedCategory.Q.mapIso (t.app C)⟩

set_option backward.isDefEq.respectTransparency false in
theorem restrictScalars_Q_over (e : R ≅ S) (U : D)
    (C : CochainComplex (SheafOfModules.{1} S) ℤ) :
    let F := (SheafOfModules.restrictScalars.{1} e.hom).mapHomologicalComplex (ComplexShape.up ℤ)
    let G := (SheafOfModules.restrictScalars.{1}
      ((J.overPullback RingCat.{1} U).mapIso e).hom).mapHomologicalComplex (ComplexShape.up ℤ)
    let L := (SheafOfModules.overFunctor.{1} R U).mapHomologicalComplex (ComplexShape.up ℤ)
    let K := (SheafOfModules.overFunctor.{1} S U).mapHomologicalComplex (ComplexShape.up ℤ)
    Nonempty (DerivedCategory.Q.obj (G.obj (K.obj C)) ≅ DerivedCategory.Q.obj (L.obj (F.obj C))) := by
  refine ⟨DerivedCategory.Q.mapIso ?_⟩
  exact HomologicalComplex.Hom.isoOfComponents
    (fun i => (SheafOfModules.fullyFaithfulForget _).preimageIso
      (PresheafOfModules.isoMk (fun _ => CategoryTheory.eqToIso rfl) (fun V W g => rfl)))
    (fun i j _ => by ext V; rfl)

theorem exists_Q_restrictScalars_KInjective (e : R ≅ S)
    (Y : DerivedCategory (SheafOfModules.{1} R)) :
    ∃ I : CochainComplex (SheafOfModules.{1} S) ℤ, I.IsKInjective ∧
      Nonempty (Y ≅ DerivedCategory.Q.obj
        (((SheafOfModules.restrictScalars.{1} e.hom).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj I)) := by
  let C := DerivedCategory.Q.objPreimage Y
  let G := (SheafOfModules.restrictScalars.{1} e.inv).mapHomologicalComplex (ComplexShape.up ℤ)
  obtain ⟨I, f, hI, hf⟩ :=
    Stacks.Injectives.exists_quasiIso_isKInjective_of_isGrothendieckAbelian
      (SheafOfModules.{1} S) (G.obj C)
  haveI : IsIso (DerivedCategory.Q.map f) := (DerivedCategory.isIso_Q_map_iff_quasiIso _ f).mpr hf
  obtain ⟨j⟩ := restrictScalars_Q_iso e (asIso (DerivedCategory.Q.map f))
  obtain ⟨k⟩ := restrictScalars_Q_roundtrip e C
  exact ⟨I, hI, ⟨(DerivedCategory.Q.objObjPreimageIso Y).symm ≪≫ k.symm ≪≫ j⟩⟩

end HodgeAtoms.Stack
