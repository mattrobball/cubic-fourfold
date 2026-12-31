module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.CartierDivisor.Effective.Degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.ample_energy_positive.invertible_curve_degree.coherent_cohomology_finite
public import Oka.AlgebraicGeometry.Modules.Coherent

@[expose] public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.ample_energy_positive.invertible_curve_degree.curve_degree_tensor_additivity

/-- For every curve `C` over `ℂ` (`AlgebraicGeometry.Scheme.IsCurveOver`: a scheme over
`Spec ℂ`, integral, proper over `Spec ℂ`, of topological Krull dimension one), and
for every pair of invertible `𝒪_C`-modules `M` and `N`,
`χ(C, M ⊗_{𝒪_C} N) - χ(C, 𝒪_C) = (χ(C, M) - χ(C, 𝒪_C)) + (χ(C, N) - χ(C, 𝒪_C))`.
Here `χ(C, F) = dim_ℂ H⁰(C, F) - dim_ℂ H¹(C, F)` is the full coherent Euler characteristic:
these cohomology groups are finite-dimensional and `H^q(C, F) = 0` for `q > 1`. -/
@[blueprint "ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.ample_energy_positive.invertible_curve_degree.curve_degree_tensor_additivity"]
theorem eulerChar_tensorProduct_sub_unit (C : AlgebraicGeometry.Scheme.{0}) [C.Over (AlgebraicGeometry.Spec (.of ℂ))] [C.IsCurveOver ℂ]
    (M N : TauCeti.AlgebraicGeometry.InvertibleSheaf C) :
    AlgebraicGeometry.Scheme.Modules.eulerCharBelow ℂ C
        (TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorProduct M N).obj 2 -
      AlgebraicGeometry.Scheme.Modules.eulerCharBelow ℂ C
        (SheafOfModules.unit C.ringCatSheaf) 2 =
    (AlgebraicGeometry.Scheme.Modules.eulerCharBelow ℂ C M.obj 2 -
        AlgebraicGeometry.Scheme.Modules.eulerCharBelow ℂ C
          (SheafOfModules.unit C.ringCatSheaf) 2) +
      (AlgebraicGeometry.Scheme.Modules.eulerCharBelow ℂ C N.obj 2 -
        AlgebraicGeometry.Scheme.Modules.eulerCharBelow ℂ C
          (SheafOfModules.unit C.ringCatSheaf) 2) := by
  rw [← TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree_eq_sub_unit,
    ← TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree_eq_sub_unit,
    ← TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree_eq_sub_unit]
  letI : TauCeti.AlgebraicGeometry.RelativeDimensionLE 1
      (C ↘ AlgebraicGeometry.Spec (.of ℂ)) :=
    (TauCeti.AlgebraicGeometry.relativeDimensionLE_iff_of_field _).mpr <| by
      exact_mod_cast (AlgebraicGeometry.Scheme.IsCurveOver.topologicalKrullDim_eq_one
        (k := ℂ) (X := C)).le
  letI : IsLocallyNoetherian C :=
    LocallyOfFiniteType.isLocallyNoetherian (C ↘ AlgebraicGeometry.Spec (.of ℂ))
  have hfinite := HodgeAtoms.integral_projective_curve_coherent_cohomology_finite C
    (TauCeti.AlgebraicGeometry.InvertibleSheaf.trivial C).obj (by
      rw [TauCeti.AlgebraicGeometry.InvertibleSheaf.trivial_obj]
      exact AlgebraicGeometry.Scheme.isCoherent_free C PUnit)
  letI : Module ℂ
      (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
        (TauCeti.AlgebraicGeometry.InvertibleSheaf.trivial C).obj 0) :=
    AlgebraicGeometry.Scheme.Modules.cohomologyBaseModule ℂ C
      (TauCeti.AlgebraicGeometry.InvertibleSheaf.trivial C).obj 0
  letI : Module ℂ
      (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
        (TauCeti.AlgebraicGeometry.InvertibleSheaf.trivial C).obj 1) :=
    AlgebraicGeometry.Scheme.Modules.cohomologyBaseModule ℂ C
      (TauCeti.AlgebraicGeometry.InvertibleSheaf.trivial C).obj 1
  letI : FiniteDimensional ℂ
      (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
        (TauCeti.AlgebraicGeometry.InvertibleSheaf.trivial C).obj 0) := hfinite.1 0
  letI : FiniteDimensional ℂ
      (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
        (TauCeti.AlgebraicGeometry.InvertibleSheaf.trivial C).obj 1) := hfinite.1 1
  rw [← TauCeti.AlgebraicGeometry.LineBundleClass.eulerDegree_mk,
    ← TauCeti.AlgebraicGeometry.LineBundleClass.eulerDegree_mk,
    ← TauCeti.AlgebraicGeometry.LineBundleClass.eulerDegree_mk,
    TauCeti.AlgebraicGeometry.LineBundleClass.mk_tensorProduct]
  exact TauCeti.AlgebraicGeometry.LineBundleClass.eulerDegree_mul_of_isIntegral
    (k := ℂ) (a := TauCeti.AlgebraicGeometry.LineBundleClass.mk M)
    (b := TauCeti.AlgebraicGeometry.LineBundleClass.mk N)

end HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.ample_energy_positive.invertible_curve_degree.curve_degree_tensor_additivity
