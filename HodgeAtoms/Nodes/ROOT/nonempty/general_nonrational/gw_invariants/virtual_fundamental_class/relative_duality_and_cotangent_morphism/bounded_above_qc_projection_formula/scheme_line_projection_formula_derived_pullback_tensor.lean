module

public meta import HodgeAtoms.Blueprint.Attr
public import StacksFrontier.Topology.Sheaves.Cohomology.DerivedPullback.DerivedPullbackMonoidalKFlat
public import StacksFrontier.AlgebraicGeometry.Modules.DerivedMonoidal
public import StacksFrontier.Homology.DerivedCategory.LocallySmall

public section

open CategoryTheory MonoidalCategory AlgebraicGeometry
open _root_.Stacks.CochainComplex.KFlatBifunctor

namespace HodgeAtoms.SchemeEtaleZariski

universe u

open Stacks.Cohomology.DerivedPullbackTensor in
attribute [local instance] abelianModulesSheafTensor monoidalModules symmetricModules
  monoidalPreadditiveModules monoidalClosedModules hasTensorModules monoidalComplexes
  modulePullback_preservesAntidiagonalCoproducts liftMonoidal
  abelianStructureSheafRing

attribute [local instance] Stacks.AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

variable {X Y : Scheme.{u}} (f : X.toRingedSpace ⟶ Y.toRingedSpace)

/-- The comparison of derived pullback with termwise pullback on K-flat complexes is natural. -/
theorem derivedFunctorQComparison_modulePullback_naturality
    {K K' : CochainComplex (Stacks.AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Y.toRingedSpace) ℤ}
    (m : K ⟶ K')
    (hK : KFlat (curriedTensor
      (Stacks.AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Y.toRingedSpace)) K)
    (hK' : KFlat (curriedTensor
      (Stacks.AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Y.toRingedSpace)) K') :
    letI : HasDerivedCategory.{u}
        (SheafOfModules.{u} (Stacks.structureSheafRing X.toRingedSpace)) :=
      Stacks.AlgebraicGeometry.Scheme.Modules.hasDerivedCategory X
    letI : HasDerivedCategory.{u}
        (SheafOfModules.{u} (Stacks.SheafOfModules.Tensor.ringSheaf X.sheaf)) :=
      Stacks.AlgebraicGeometry.Scheme.Modules.hasDerivedCategory X
    letI : HasDerivedCategory.{u}
        (SheafOfModules.{u} (Stacks.structureSheafRing Y.toRingedSpace)) :=
      Stacks.AlgebraicGeometry.Scheme.Modules.hasDerivedCategory Y
    letI : HasDerivedCategory.{u}
        (SheafOfModules.{u} (Stacks.SheafOfModules.Tensor.ringSheaf Y.sheaf)) :=
      Stacks.AlgebraicGeometry.Scheme.Modules.hasDerivedCategory Y
    (Stacks.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback f).map
          (DerivedCategory.Q.map m) ≫
        Stacks.CochainComplex.KFlatMonoidal.derivedFunctorQComparison
          (Stacks.StacksDraft.KFlat.modulePullback f)
          (Stacks.Cohomology.DerivedPullbackTensor.kFlat_pullbackComplex f)
          (Stacks.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback f)
          (Stacks.Cohomology.DerivedPullbackTensor.derivedPullbackKFlatIso f) hK' =
      Stacks.CochainComplex.KFlatMonoidal.derivedFunctorQComparison
          (Stacks.StacksDraft.KFlat.modulePullback f)
          (Stacks.Cohomology.DerivedPullbackTensor.kFlat_pullbackComplex f)
          (Stacks.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback f)
          (Stacks.Cohomology.DerivedPullbackTensor.derivedPullbackKFlatIso f) hK ≫
        DerivedCategory.Q.map
          (((Stacks.StacksDraft.KFlat.modulePullback f).mapHomologicalComplex
            (ComplexShape.up ℤ)).map m) := by
  let _ : HasDerivedCategory.{u}
      (SheafOfModules.{u} (Stacks.structureSheafRing X.toRingedSpace)) :=
    Stacks.AlgebraicGeometry.Scheme.Modules.hasDerivedCategory X
  let _ : HasDerivedCategory.{u}
      (SheafOfModules.{u} (Stacks.SheafOfModules.Tensor.ringSheaf X.sheaf)) :=
    Stacks.AlgebraicGeometry.Scheme.Modules.hasDerivedCategory X
  let _ : HasDerivedCategory.{u}
      (SheafOfModules.{u} (Stacks.structureSheafRing Y.toRingedSpace)) :=
    Stacks.AlgebraicGeometry.Scheme.Modules.hasDerivedCategory Y
  let _ : HasDerivedCategory.{u}
      (SheafOfModules.{u} (Stacks.SheafOfModules.Tensor.ringSheaf Y.sheaf)) :=
    Stacks.AlgebraicGeometry.Scheme.Modules.hasDerivedCategory Y
  let G := (Stacks.StacksDraft.KFlat.modulePullback f).mapHomologicalComplex (ComplexShape.up ℤ)
  let Φ := Stacks.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback f
  let T := Stacks.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullbackComparison f
  have hγ : ∀ (M : CochainComplex
        (Stacks.AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Y.toRingedSpace) ℤ)
      (hM : KFlat (curriedTensor
        (Stacks.AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Y.toRingedSpace)) M),
      Stacks.CochainComplex.KFlatMonoidal.derivedFunctorQComparison
          (Stacks.StacksDraft.KFlat.modulePullback f)
          (Stacks.Cohomology.DerivedPullbackTensor.kFlat_pullbackComplex f) Φ
          (Stacks.Cohomology.DerivedPullbackTensor.derivedPullbackKFlatIso f) hM =
        Φ.map ((DerivedCategory.quotientCompQhIso _).inv.app M) ≫
          T.app ((HomotopyCategory.quotient _ _).obj M) ≫
          (DerivedCategory.quotientCompQhIso _).hom.app (G.obj M) := by
    intro M hM
    refine congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ?_)
    exact (congrArg (· ≫ _) (DerivedCategory.Qh.map_id _)).trans (Category.id_comp _)
  have h1 : Φ.map (DerivedCategory.Q.map m) ≫
        Φ.map ((DerivedCategory.quotientCompQhIso _).inv.app K') =
      Φ.map ((DerivedCategory.quotientCompQhIso _).inv.app K) ≫
        Φ.map (DerivedCategory.Qh.map ((HomotopyCategory.quotient _ _).map m)) := by
    exact (Φ.map_comp _ _).symm.trans ((congrArg Φ.map
      ((DerivedCategory.quotientCompQhIso _).inv.naturality m)).trans (Φ.map_comp _ _))
  have h2 := T.naturality ((HomotopyCategory.quotient _ _).map m)
  have h3 : DerivedCategory.Qh.map ((HomotopyCategory.quotient _ _).map (G.map m)) ≫
        (DerivedCategory.quotientCompQhIso _).hom.app (G.obj K') =
      (DerivedCategory.quotientCompQhIso _).hom.app (G.obj K) ≫
        DerivedCategory.Q.map (G.map m) :=
    (DerivedCategory.quotientCompQhIso _).hom.naturality (G.map m)
  rw [hγ K hK, hγ K' hK']
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ _) h1).trans ?_
  refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
  refine congrArg (_ ≫ ·) ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ _) h2).trans ?_
  refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
  exact congrArg (_ ≫ ·) h3

end HodgeAtoms.SchemeEtaleZariski

end
