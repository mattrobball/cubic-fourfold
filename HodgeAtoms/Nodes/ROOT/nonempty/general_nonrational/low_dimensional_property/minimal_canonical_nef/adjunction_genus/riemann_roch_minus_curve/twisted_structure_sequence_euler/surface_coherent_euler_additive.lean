module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.twisted_structure_sequence_euler.surface_coherent_euler_additive.coherent_cohomology_finite_vanish_above_surface_dimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.twisted_structure_sequence_euler.surface_coherent_euler_additive.euler_additivity_from_cohomology_long_exact_sequence
public import Oka.Algebra.Category.ModuleCat.Sheaf.Coherent.Basic
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import TauCeti.AlgebraicGeometry.Cohomology.Module.Base

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped BigOperators

namespace HodgeAtoms

/-- For every coherent module on a smooth connected projective complex surface,
coherent cohomology is finite-dimensional in every nonnegative degree and vanishes
above degree two. The alternating sum of dimensions in degrees zero through two is
additive along every short exact sequence of coherent modules. -/
@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.twisted_structure_sequence_euler.surface_coherent_euler_additive"]
theorem surface_coherent_euler_additive
    (S : SmoothProjectiveComplexVariety)
    [SmoothOfRelativeDimension 2 S.structureMap] :
    letI : S.scheme.Over (Spec (.of ℂ)) := ⟨S.structureMap⟩
    (∀ (F : S.scheme.Modules), (SheafOfModules.IsCoherent F) →
      (∀ q : ℕ, FiniteDimensional ℂ (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology F q)) ∧
      (∀ q : ℕ, 2 < q → Subsingleton (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology F q))) ∧
    (∀ (C : ShortComplex S.scheme.Modules), C.ShortExact →
      (SheafOfModules.IsCoherent C.X₁) → SheafOfModules.IsCoherent C.X₂ → SheafOfModules.IsCoherent C.X₃ →
      (∑ q ∈ Finset.range 3,
        (-1 : ℤ) ^ q * (Module.finrank ℂ (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology C.X₂ q) : ℤ)) =
      (∑ q ∈ Finset.range 3,
        (-1 : ℤ) ^ q * (Module.finrank ℂ (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology C.X₁ q) : ℤ)) +
      (∑ q ∈ Finset.range 3,
        (-1 : ℤ) ^ q * (Module.finrank ℂ (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology C.X₃ q) : ℤ))) := by
  constructor
  · intro F hF
    exact surface_coherent_cohomology_finite_vanish_above_surface_dimension S F hF
  · intro C hC hF hE hG
    have hFdata := surface_coherent_cohomology_finite_vanish_above_surface_dimension S C.X₁ hF
    have hEdata := surface_coherent_cohomology_finite_vanish_above_surface_dimension S C.X₂ hE
    have hGdata := surface_coherent_cohomology_finite_vanish_above_surface_dimension S C.X₃ hG
    exact euler_additivity_from_cohomology_long_exact_sequence S C hC hF hE hG
      hFdata.1 hFdata.2 hEdata.1 hEdata.2 hGdata.1 hGdata.2

end HodgeAtoms

