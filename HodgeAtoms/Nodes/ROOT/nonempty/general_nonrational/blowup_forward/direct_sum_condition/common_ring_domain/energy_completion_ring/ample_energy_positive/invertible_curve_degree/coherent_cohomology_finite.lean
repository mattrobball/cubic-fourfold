module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Curves.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology
public import Mathlib.Basic.Complex.Basic
public import Oka.Algebra.Category.ModuleCat.Sheaf.Coherent.Basic
import Mathlib.AlgebraicGeometry.QuasiAffine
public import Oka.Geometry.RingedSpace.LocallyRingedSpace.Modules
public import TauCeti.AlgebraicGeometry.Cohomology.Module.Base
public import TauCeti.Topology.Sheaves.Cohomology.Instances
import Mathlib.Analysis.Complex.Basic

/-!
# Coherent cohomology of a curve over `ℂ`

For a curve `C` over `ℂ` (`AlgebraicGeometry.Scheme.IsCurveOver`: integral, proper, of
dimension one) and a coherent `𝒪_C`-module `F`, every
`Hᵠ(C, F)` is a finite-dimensional `ℂ`-vector space and `Hᵠ(C, F) = 0` for `q > 1`.
This is the general fact `HodgeAtoms.proper_curve_cohomology` for `k = ℂ`: a scheme of finite type over a field is Noetherian, and a curve
has dimension one.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace HodgeAtoms

/-- For a curve `C` over `ℂ` (`AlgebraicGeometry.Scheme.IsCurveOver`: integral, proper, of
dimension one) and a coherent `𝒪_C`-module `F`, the
cohomology `Hᵠ(C, F)` (derived-functor cohomology of the abelian sheaf underlying `F`, as a
`ℂ`-vector space through the structure morphism `C → Spec ℂ`) is finite-dimensional for every
`q ≥ 0`, and `Hᵠ(C, F) = 0` for every `q > 1`. -/
@[blueprint "ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.ample_energy_positive.invertible_curve_degree.coherent_cohomology_finite"]
theorem integral_projective_curve_coherent_cohomology_finite
    (C : Scheme.{0}) [C.Over (Spec (.of ℂ))] [C.IsCurveOver ℂ] (F : C.Modules)
    (hF : SheafOfModules.IsCoherent F) :
    (∀ q : ℕ, FiniteDimensional ℂ (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology F q)) ∧
      (∀ q : ℕ, 1 < q →
        Subsingleton
          (Sheaf.H ((SheafOfModules.toSheaf C.ringCatSheaf).obj F) q)) := by
  have : IsLocallyNoetherian C :=
    LocallyOfFiniteType.isLocallyNoetherian (C ↘ Spec (.of ℂ))
  have : CompactSpace C := QuasiCompact.compactSpace_of_compactSpace (C ↘ Spec (.of ℂ))
  have : AlgebraicGeometry.IsNoetherian C := ⟨⟩
  exact proper_curve_cohomology ℂ C (C ↘ Spec (.of ℂ))
    (le_of_eq (Scheme.IsCurveOver.topologicalKrullDim_eq_one (k := ℂ) (X := C))) F hF

end HodgeAtoms
