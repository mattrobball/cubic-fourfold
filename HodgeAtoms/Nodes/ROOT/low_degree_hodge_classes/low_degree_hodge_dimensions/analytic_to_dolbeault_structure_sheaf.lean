module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.coherent_dolbeault_comparison.scheme_lft_of_over_complex
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold
public import Oka.AnalyticSpace.CohomologyModule
public import Oka.Analytification.GAGA.SheafAnalytification
public import TauCeti.Geometry.Manifold.DifferentialForm.Dolbeault.Complex

import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.analytic_to_dolbeault_structure_sheaf.analytic_to_dolbeault_structure_sheaf_native_unit

@[expose] public section

open AlgebraicGeometry CategoryTheory HodgeAtoms
open ComplexAnalytic
open scoped Manifold ContDiff

namespace HodgeAtoms

@[blueprint "analytic_to_dolbeault_structure_sheaf"]
theorem analytic_to_dolbeault_structure_sheaf
    (X : Over (Spec (CommRingCat.of ℂ))) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom]
    [IsProjective X.hom] (d : ℕ) [SmoothOfRelativeDimension d X.hom]
    [IsManifold 𝓘(ℂ, Fin d → ℂ) ω (ComplexPoint X)]
    (hLFT : LocallyOfFiniteType X.hom) (q : ℕ) :
    Nonempty (LocallyRingedSpace.H ((ComplexAnalytic.analytificationModules
      (schemeLFTOfOverComplex X hLFT)).obj
      (SheafOfModules.unit X.left.toLocallyRingedSpace.ringSheaf)) q ≃ₗ[ℂ]
        TauCeti.dolbeaultCohomology (Fin d → ℂ) (ComplexPoint X) ℂ 0 q) := by
  let Z := schemeLFTOfOverComplex X hLFT
  let i := analytificationModulesUnitIso Z
  let e : LocallyRingedSpace.H ((analytificationModules Z).obj
        (SheafOfModules.unit Z.obj.left.toLocallyRingedSpace.ringSheaf)) q ≃ₗ[ℂ]
      LocallyRingedSpace.H
        (SheafOfModules.unit (analytification.obj Z).toLocallyRingedSpace.ringSheaf) q :=
    { __ := AnalyticSpace.hMapₗ (Z := analytification.obj Z) i.hom q
      invFun := AnalyticSpace.hMapₗ (Z := analytification.obj Z) i.inv q
      left_inv := fun x => by
        change LocallyRingedSpace.H.map i.inv q (LocallyRingedSpace.H.map i.hom q x) = x
        rw [← LocallyRingedSpace.H.map_comp_apply, i.hom_inv_id,
          LocallyRingedSpace.H.map_id_apply]
      right_inv := fun x => by
        change LocallyRingedSpace.H.map i.hom q (LocallyRingedSpace.H.map i.inv q x) = x
        rw [← LocallyRingedSpace.H.map_comp_apply, i.inv_hom_id,
          LocallyRingedSpace.H.map_id_apply] }
  obtain ⟨comparison⟩ := analytic_to_dolbeault_structure_sheaf_native_unit X d hLFT q
  exact ⟨e.trans comparison⟩

end HodgeAtoms
