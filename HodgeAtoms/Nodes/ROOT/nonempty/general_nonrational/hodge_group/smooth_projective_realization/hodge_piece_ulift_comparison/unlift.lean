module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization.actual_cohomology_coefficient_ulift_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization.actual_cohomology_coefficient_ulift_iso.api

/-!
# Removing the coefficient lift from a cohomology class of complex points
-/

public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

/-- Let `P` be a subspace of the complex Betti cohomology of `Y` in degree `k`. If the pullback of a
class `y` with lifted coefficients along the identity lies in the image of `P` under the inverse of
the coefficient comparison, then the coefficient comparison carries `y` into `P`. -/
theorem actualULiftIso_mem_of_map_id (Y : Over (Spec ↧ℂ)) [IsProper Y.hom] [IsProjective Y.hom]
    [Smooth Y.hom] (k : ℕ)
    (P : Submodule ℂ ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ
      (ModuleCat.of ℂ ℂ) k).obj (Opposite.op (TopCat.of (ComplexPoint Y))) : Type))
    (y : (TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ
      (ModuleCat.of ℂ (ULift.{0} ℂ)) k).obj (Opposite.op (TopCat.of (ComplexPoint Y))))
    (h : y ∈ (P.map ((HomologicalComplex.homologyFunctor _ _ k).mapIso
      (singularCochainULiftIso ℂ (complexAnalytification.obj Y)).1.symm).hom.hom).comap
        ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ
          (ModuleCat.of ℂ (ULift.{0} ℂ)) k).map (complexAnalytification.map (𝟙 Y)).op).hom) :
    (actualComplexPointSingularCohomologyULiftIso Y ℂ k).toLinearEquiv y ∈ P := by
  have hid : ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ
      (ModuleCat.of ℂ (ULift.{0} ℂ)) k).map (complexAnalytification.map (𝟙 Y)).op) = 𝟙 _ := by
    rw [CategoryTheory.Functor.map_id, op_id, CategoryTheory.Functor.map_id]
  obtain ⟨d, hd, hde⟩ := h
  have hy : ((HomologicalComplex.homologyFunctor _ _ k).mapIso
      (singularCochainULiftIso ℂ (complexAnalytification.obj Y)).1.symm).hom.hom d = y :=
    hde.trans (congrArg (fun f => f.hom y) hid)
  have hback : (actualComplexPointSingularCohomologyULiftIso Y ℂ k).hom.hom y = d := by
    rw [actualComplexPointSingularCohomologyULiftIso_eq_mapIso, ← hy]
    exact congrArg (fun f => f.hom d) (((HomologicalComplex.homologyFunctor _ _ k).mapIso
      (singularCochainULiftIso ℂ (complexAnalytification.obj Y)).1).inv_hom_id)
  exact (congrArg (· ∈ P) hback).mpr hd

/-- The total coefficient comparison acts on a class concentrated in one degree through that
degree. -/
theorem congr_actualULiftIso_lof (Y : Over (Spec ↧ℂ)) [IsProper Y.hom] [IsProjective Y.hom]
    [Smooth Y.hom] (k : ℕ)
    (y : (TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ
      (ModuleCat.of ℂ (ULift.{0} ℂ)) k).obj (Opposite.op (TopCat.of (ComplexPoint Y)))) :
    (DirectSum.congrLinearEquiv fun i =>
        (actualComplexPointSingularCohomologyULiftIso Y ℂ i).toLinearEquiv)
        (DirectSum.lof ℂ ℕ _ k y) =
      DirectSum.lof ℂ ℕ _ k
        ((actualComplexPointSingularCohomologyULiftIso Y ℂ k).toLinearEquiv y) :=
  DirectSum.lmap_lof (R := ℂ) (fun i =>
    ((actualComplexPointSingularCohomologyULiftIso Y ℂ i).toLinearEquiv).toLinearMap) k y

end HodgeAtoms
