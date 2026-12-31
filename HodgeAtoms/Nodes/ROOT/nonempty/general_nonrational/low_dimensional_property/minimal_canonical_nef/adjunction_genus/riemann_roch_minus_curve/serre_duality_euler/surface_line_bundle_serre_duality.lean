module
public meta import HodgeAtoms.Blueprint.Attr
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import HodgeAtoms.Nodes.Concepts.AlgebraicSurfaceOverField
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Basic
public import TauCeti.AlgebraicGeometry.Cohomology.Module.Base
public import Oka.Geometry.RingedSpace.LocallyRingedSpace.Modules
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.ExteriorPower.Basic
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.serre_duality_euler.surface_line_bundle_serre_duality.finite_cohomology
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.serre_duality_euler.surface_line_bundle_serre_duality.vanishing_above_dimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.serre_duality_euler.surface_line_bundle_serre_duality.low_degree_dimension_duality
public section
open CategoryTheory TopologicalSpace AlgebraicGeometry Scheme.Modules
namespace HodgeAtoms

/-- Serre duality for an invertible sheaf on a smooth projective complex surface. -/
@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.serre_duality_euler.surface_line_bundle_serre_duality"]
theorem surfaceLineBundleSerreDuality
    (S : AlgebraicGeometry.SmoothProjectiveComplexVariety)
    [AlgebraicGeometry.SmoothOfRelativeDimension 2 S.structureMap]
    (hSdim : topologicalKrullDim S.scheme = 2)
    (hS : AlgebraicSurfaceOverField S.scheme S.structureMap)
    (M : S.scheme.Modules)
    [TauCeti.SheafOfModules.IsInvertible M] :
    letI : S.scheme.Over (AlgebraicGeometry.Spec (.of ℂ)) := ⟨S.structureMap⟩
    letI : CategoryTheory.MonoidalCategory S.scheme.Modules :=
      TauCeti.SheafOfModules.monoidalCategory S.scheme.sheaf
    letI : CategoryTheory.MonoidalClosed S.scheme.Modules :=
      TauCeti.SheafOfModules.monoidalClosed S.scheme.sheaf
    let ΩS := AlgebraicGeometry.Scheme.relativeDifferentials ℂ S.scheme
    let ωS := (SheafOfModules.exteriorPower S.scheme.sheaf 2).obj ΩS
    let Mdual := (ihom M).obj (SheafOfModules.unit S.scheme.ringCatSheaf)
    let F := M
    let Fdual := TauCeti.SheafOfModules.tensorProduct S.scheme.sheaf ωS Mdual
    let H : S.scheme.Modules → ℤ → Type := fun G q =>
      if hq : 0 ≤ q then
        TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology G q.toNat
      else Fin 0 → ℂ
    let dim : S.scheme.Modules → ℤ → ℕ := fun G q =>
      if hq : 0 ≤ q then
        letI : Module ℂ (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology G q.toNat) :=
          AlgebraicGeometry.Scheme.Modules.cohomologyBaseModule ℂ S.scheme G q.toNat
        Module.finrank ℂ (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology G q.toNat)
      else 0
    (∀ q : ℕ,
      letI : Module ℂ (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology Fdual q) :=
        AlgebraicGeometry.Scheme.Modules.cohomologyBaseModule ℂ S.scheme Fdual q
      FiniteDimensional ℂ (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology F q) ∧
      FiniteDimensional ℂ (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology Fdual q)) ∧
      (∀ q : ℤ, (q < 0 ∨ 2 < q) →
        Subsingleton (H F q) ∧ Subsingleton (H Fdual q)) ∧
      (∀ q : ℤ, dim Fdual q = dim F (2 - q)) := by
  letI : S.scheme.Over (AlgebraicGeometry.Spec (.of ℂ)) := ⟨S.structureMap⟩
  letI : CategoryTheory.MonoidalCategory S.scheme.Modules :=
    TauCeti.SheafOfModules.monoidalCategory S.scheme.sheaf
  letI : CategoryTheory.MonoidalClosed S.scheme.Modules :=
    TauCeti.SheafOfModules.monoidalClosed S.scheme.sheaf
  let ΩS := AlgebraicGeometry.Scheme.relativeDifferentials ℂ S.scheme
  let ωS := (SheafOfModules.exteriorPower S.scheme.sheaf 2).obj ΩS
  let Mdual := (ihom M).obj (SheafOfModules.unit S.scheme.ringCatSheaf)
  let F := M
  let Fdual := TauCeti.SheafOfModules.tensorProduct S.scheme.sheaf ωS Mdual
  let H : S.scheme.Modules → ℤ → Type := fun G q =>
    if hq : 0 ≤ q then
      TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology G q.toNat
    else Fin 0 → ℂ
  let dim : S.scheme.Modules → ℤ → ℕ := fun G q =>
    if hq : 0 ≤ q then
      letI : Module ℂ (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology G q.toNat) :=
        AlgebraicGeometry.Scheme.Modules.cohomologyBaseModule ℂ S.scheme G q.toNat
      Module.finrank ℂ (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology G q.toNat)
    else 0
  have hvanish := surfaceLineBundleVanishingAboveDimension S hSdim hS M
  have hmiddle := surfaceLineBundleLowDegreeDimensionDuality S hSdim hS M
  refine ⟨?_, ?_, ?_⟩
  · intro q
    letI : Module ℂ
        (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology Fdual q) :=
      AlgebraicGeometry.Scheme.Modules.cohomologyBaseModule ℂ S.scheme Fdual q
    exact surfaceLineBundleFiniteCohomology S hSdim hS M q
  · intro q hq
    rcases hq with hneg | hlarge
    · constructor
      · have hnot : ¬ 0 ≤ q := by omega
        have hzero : Subsingleton (Fin 0 → ℂ) := inferInstance
        simpa [H, hnot, F] using hzero
      · have hnot : ¬ 0 ≤ q := by omega
        have hzero : Subsingleton (Fin 0 → ℂ) := inferInstance
        simpa [H, hnot, F] using hzero
    · have hnonneg : 0 ≤ q := by omega
      simpa [H, hnonneg, F] using hvanish q hlarge
  · intro q
    by_cases hneg : q < 0
    · have hlarge : 2 < 2 - q := by omega
      have hnonneg : 0 ≤ 2 - q := by omega
      have hzero : Module.finrank ℂ
          (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology F (2 - q).toNat) = 0 := by
        have hqle : q ≤ 2 := by omega
        have hsub : Subsingleton
            (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology F (2 - q).toNat) := by
          simpa [H, hqle, F] using (hvanish (2 - q) hlarge).1
        letI : Module ℂ
            (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology F (2 - q).toNat) :=
          AlgebraicGeometry.Scheme.Modules.cohomologyBaseModule ℂ S.scheme F (2 - q).toNat
        letI : Module ℂ
            (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology Fdual (2 - q).toNat) :=
          AlgebraicGeometry.Scheme.Modules.cohomologyBaseModule ℂ S.scheme Fdual (2 - q).toNat
        have hfd : FiniteDimensional ℂ
            (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology F (2 - q).toNat) := by
          simpa [F] using
            (surfaceLineBundleFiniteCohomology S hSdim hS M (2 - q).toNat).1
        haveI : FiniteDimensional ℂ
            (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology F (2 - q).toNat) := hfd
        letI : Subsingleton
            (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology F (2 - q).toNat) := hsub
        exact Module.finrank_eq_zero_of_subsingleton ℂ _
      simp only [F, dif_neg (show ¬ 0 ≤ q by omega),
        dif_pos (show 0 ≤ 2 - q by omega), hzero]
    · by_cases hlarge : 2 < q
      · have hnonneg : 0 ≤ q := by omega
        letI : Module ℂ
            (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology Fdual q.toNat) :=
          AlgebraicGeometry.Scheme.Modules.cohomologyBaseModule ℂ S.scheme Fdual q.toNat
        have hzero : Module.finrank ℂ
            (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology Fdual q.toNat) = 0 := by
          have hsub : Subsingleton
              (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology Fdual q.toNat) := by
            simpa [H, hnonneg, Fdual, Mdual, ωS, ΩS] using (hvanish q hlarge).2
          letI : Module ℂ
              (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology F q.toNat) :=
            AlgebraicGeometry.Scheme.Modules.cohomologyBaseModule ℂ S.scheme F q.toNat
          have hfd : FiniteDimensional ℂ
              (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology Fdual q.toNat) := by
            exact (surfaceLineBundleFiniteCohomology S hSdim hS M q.toNat).2
          haveI : FiniteDimensional ℂ
              (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology Fdual q.toNat) := hfd
          letI : Subsingleton
              (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology Fdual q.toNat) := hsub
          exact Module.finrank_eq_zero_of_subsingleton ℂ _
        simp only [Fdual, Mdual, ωS, ΩS,
          dif_pos (show 0 ≤ q by omega),
          dif_neg (show ¬ 0 ≤ 2 - q by omega), hzero]
      · exact hmiddle q (le_of_not_gt hneg) (le_of_not_gt hlarge)

end HodgeAtoms

end
