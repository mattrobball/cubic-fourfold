module

public meta import HodgeAtoms.Blueprint.Attr
public import StacksFrontier.Topology.Sheaves.Cohomology.DerivedPullback.DerivedPullbackMonoidalKFlat
public import StacksFrontier.AlgebraicGeometry.Modules.DerivedMonoidal
public import StacksFrontier.Homology.DerivedCategory.LocallySmall
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.scheme_line_projection_formula_derived_pullback_tensor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.scheme_line_projection_formula_tensor_compat_formulas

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

/-- Compatibility of the tensorator of derived pullback with a comparison of complexes: if termwise
maps out of the pullbacks respect the tensor comparisons, so do the induced derived maps. -/
theorem derivedPullback_tensorKey
    (A B W : CochainComplex (Stacks.AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Y.toRingedSpace) ℤ)
    (A' B' C : CochainComplex (Stacks.AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules X.toRingedSpace) ℤ)
    (hA : KFlat (curriedTensor (Stacks.AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Y.toRingedSpace)) A) (hB : KFlat (curriedTensor (Stacks.AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Y.toRingedSpace)) B)
    (hW : KFlat (curriedTensor (Stacks.AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Y.toRingedSpace)) W)
    (hA' : KFlat (curriedTensor (Stacks.AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules X.toRingedSpace)) A') (hB' : KFlat (curriedTensor (Stacks.AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules X.toRingedSpace)) B')
    (C' : CochainComplex (Stacks.AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules X.toRingedSpace) ℤ)
    (tot : W ≅ HomologicalComplex.mapBifunctor A B
      (Stacks.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} Y.sheaf) (ComplexShape.up ℤ))
    (tot' : C' ≅ HomologicalComplex.mapBifunctor A' B'
      (Stacks.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.sheaf) (ComplexShape.up ℤ))
    (pbW : ((Stacks.StacksDraft.KFlat.modulePullback f).mapHomologicalComplex (ComplexShape.up ℤ)).obj W ⟶ C) (pbA : ((Stacks.StacksDraft.KFlat.modulePullback f).mapHomologicalComplex (ComplexShape.up ℤ)).obj A ⟶ A') (pbB : ((Stacks.StacksDraft.KFlat.modulePullback f).mapHomologicalComplex (ComplexShape.up ℤ)).obj B ⟶ B')
    (m : C ⟶ C')
    (h : pbW ≫ m = ((Stacks.StacksDraft.KFlat.modulePullback f).mapHomologicalComplex (ComplexShape.up ℤ)).map tot.hom ≫
      Functor.OplaxMonoidal.δ ((Stacks.StacksDraft.KFlat.modulePullback f).mapHomologicalComplex (ComplexShape.up ℤ)) A B ≫
      HomologicalComplex.mapBifunctorMap pbA pbB
        (Stacks.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.sheaf)
        (ComplexShape.up ℤ) ≫ tot'.inv) :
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
    letI := Stacks.SheafOfModules.DerivedMonoidal.canonicalDerivedMonoidal X.sheaf
    letI : MonoidalCategory
        (DerivedCategory (SheafOfModules.{u} (Stacks.structureSheafRing X.toRingedSpace))) :=
      Stacks.SheafOfModules.DerivedMonoidal.canonicalDerivedMonoidal X.sheaf
    letI := Stacks.SheafOfModules.DerivedMonoidal.canonicalDerivedMonoidal Y.sheaf
    letI : MonoidalCategory
        (DerivedCategory (SheafOfModules.{u} (Stacks.structureSheafRing Y.toRingedSpace))) :=
      Stacks.SheafOfModules.DerivedMonoidal.canonicalDerivedMonoidal Y.sheaf
    letI := Stacks.Cohomology.DerivedPullbackTensor.derivedPullbackCanonicalMonoidal f
    Stacks.CochainComplex.KFlatMonoidal.derivedFunctorQComparison
          (Stacks.StacksDraft.KFlat.modulePullback f)
          (Stacks.Cohomology.DerivedPullbackTensor.kFlat_pullbackComplex f)
          (Stacks.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback f)
          (Stacks.Cohomology.DerivedPullbackTensor.derivedPullbackKFlatIso f) hW ≫
        DerivedCategory.Q.map pbW ≫ DerivedCategory.Q.map m =
      (Stacks.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback f).map
          (DerivedCategory.Q.map tot.hom ≫
            ((Stacks.DerivedTensor.RingedSite.canonicalDerivedTensorProduct Y.sheaf).comparison A B
          ((Stacks.SheafOfModules.KFlat.kFlat_iff_kFlatBifunctor Y.sheaf _).1 hA)
          ((Stacks.SheafOfModules.KFlat.kFlat_iff_kFlatBifunctor Y.sheaf _).1 hB)).inv) ≫
        Functor.OplaxMonoidal.δ (Stacks.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback f)
          (DerivedCategory.Q.obj A) (DerivedCategory.Q.obj B) ≫
        ((Stacks.CochainComplex.KFlatMonoidal.derivedFunctorQComparison
          (Stacks.StacksDraft.KFlat.modulePullback f)
          (Stacks.Cohomology.DerivedPullbackTensor.kFlat_pullbackComplex f)
          (Stacks.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback f)
          (Stacks.Cohomology.DerivedPullbackTensor.derivedPullbackKFlatIso f) hA ≫ DerivedCategory.Q.map pbA) ⊗ₘ
          (Stacks.CochainComplex.KFlatMonoidal.derivedFunctorQComparison
          (Stacks.StacksDraft.KFlat.modulePullback f)
          (Stacks.Cohomology.DerivedPullbackTensor.kFlat_pullbackComplex f)
          (Stacks.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback f)
          (Stacks.Cohomology.DerivedPullbackTensor.derivedPullbackKFlatIso f) hB ≫ DerivedCategory.Q.map pbB)) ≫
        ((Stacks.DerivedTensor.RingedSite.canonicalDerivedTensorProduct X.sheaf).comparison A' B'
          ((Stacks.SheafOfModules.KFlat.kFlat_iff_kFlatBifunctor X.sheaf _).1 hA')
          ((Stacks.SheafOfModules.KFlat.kFlat_iff_kFlatBifunctor X.sheaf _).1 hB')).hom ≫ DerivedCategory.Q.map tot'.inv := by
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
  let _ := Stacks.SheafOfModules.DerivedMonoidal.canonicalDerivedMonoidal X.sheaf
  let _ : MonoidalCategory
      (DerivedCategory (SheafOfModules.{u} (Stacks.structureSheafRing X.toRingedSpace))) :=
    Stacks.SheafOfModules.DerivedMonoidal.canonicalDerivedMonoidal X.sheaf
  let _ := Stacks.SheafOfModules.DerivedMonoidal.canonicalDerivedMonoidal Y.sheaf
  let _ : MonoidalCategory
      (DerivedCategory (SheafOfModules.{u} (Stacks.structureSheafRing Y.toRingedSpace))) :=
    Stacks.SheafOfModules.DerivedMonoidal.canonicalDerivedMonoidal Y.sheaf
  let _ := Stacks.Cohomology.DerivedPullbackTensor.derivedPullbackCanonicalMonoidal f
  have hGA : KFlat (curriedTensor (Stacks.AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules X.toRingedSpace)) (((Stacks.StacksDraft.KFlat.modulePullback f).mapHomologicalComplex (ComplexShape.up ℤ)).obj A) :=
    Stacks.Cohomology.DerivedPullbackTensor.kFlat_pullbackComplex f A hA
  have hGB : KFlat (curriedTensor (Stacks.AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules X.toRingedSpace)) (((Stacks.StacksDraft.KFlat.modulePullback f).mapHomologicalComplex (ComplexShape.up ℤ)).obj B) :=
    Stacks.Cohomology.DerivedPullbackTensor.kFlat_pullbackComplex f B hB
  have h1 : DerivedCategory.Q.map pbW ≫ DerivedCategory.Q.map m =
      DerivedCategory.Q.map (((Stacks.StacksDraft.KFlat.modulePullback f).mapHomologicalComplex (ComplexShape.up ℤ)).map tot.hom) ≫
        DerivedCategory.Q.map (Functor.OplaxMonoidal.δ ((Stacks.StacksDraft.KFlat.modulePullback f).mapHomologicalComplex (ComplexShape.up ℤ)) A B) ≫
        DerivedCategory.Q.map (HomologicalComplex.mapBifunctorMap pbA pbB
          (Stacks.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.sheaf)
          (ComplexShape.up ℤ)) ≫
        DerivedCategory.Q.map tot'.inv := by
    rw [← Functor.map_comp, h, Functor.map_comp, Functor.map_comp, Functor.map_comp]
  have h2 := derivedFunctorQComparison_modulePullback_naturality f tot.hom hW
    (Stacks.CochainComplex.KFlatMonoidal.kFlat_tensor _ hA hB)
  have h3 := Stacks.Cohomology.DerivedPullbackTensor.derivedPullbackCanonicalMonoidal_δ_comp
    f A B hA hB
  have h4 := (Stacks.DerivedTensor.RingedSite.canonicalDerivedTensorProduct
      X.sheaf).comparison_naturality pbA pbB
    ((Stacks.SheafOfModules.KFlat.kFlat_iff_kFlatBifunctor X.sheaf _).1 hGA)
    ((Stacks.SheafOfModules.KFlat.kFlat_iff_kFlatBifunctor X.sheaf _).1 hA')
    ((Stacks.SheafOfModules.KFlat.kFlat_iff_kFlatBifunctor X.sheaf _).1 hGB)
    ((Stacks.SheafOfModules.KFlat.kFlat_iff_kFlatBifunctor X.sheaf _).1 hB')
  have key := tensor_key_of_formulas
    (Stacks.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback f)
    ((Stacks.DerivedTensor.RingedSite.canonicalDerivedTensorProduct Y.sheaf).comparison A B
          ((Stacks.SheafOfModules.KFlat.kFlat_iff_kFlatBifunctor Y.sheaf _).1 hA)
          ((Stacks.SheafOfModules.KFlat.kFlat_iff_kFlatBifunctor Y.sheaf _).1 hB))
    (DerivedCategory.Q.mapIso tot)
    (Stacks.CochainComplex.KFlatMonoidal.derivedFunctorQComparison
          (Stacks.StacksDraft.KFlat.modulePullback f)
          (Stacks.Cohomology.DerivedPullbackTensor.kFlat_pullbackComplex f)
          (Stacks.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback f)
          (Stacks.Cohomology.DerivedPullbackTensor.derivedPullbackKFlatIso f) hA) (Stacks.CochainComplex.KFlatMonoidal.derivedFunctorQComparison
          (Stacks.StacksDraft.KFlat.modulePullback f)
          (Stacks.Cohomology.DerivedPullbackTensor.kFlat_pullbackComplex f)
          (Stacks.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback f)
          (Stacks.Cohomology.DerivedPullbackTensor.derivedPullbackKFlatIso f) hB) _ (Stacks.CochainComplex.KFlatMonoidal.derivedFunctorQComparison
          (Stacks.StacksDraft.KFlat.modulePullback f)
          (Stacks.Cohomology.DerivedPullbackTensor.kFlat_pullbackComplex f)
          (Stacks.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback f)
          (Stacks.Cohomology.DerivedPullbackTensor.derivedPullbackKFlatIso f) hW) _
    (DerivedCategory.Q.map pbA) (DerivedCategory.Q.map pbB)
    (DerivedCategory.Q.map pbW) (DerivedCategory.Q.map m)
    _ _ _ _ _ (DerivedCategory.Q.map tot'.inv) h1 h2 ((congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans h3)
    ((Category.assoc _ _ _).trans h4)
  exact key

end HodgeAtoms.SchemeEtaleZariski

end
