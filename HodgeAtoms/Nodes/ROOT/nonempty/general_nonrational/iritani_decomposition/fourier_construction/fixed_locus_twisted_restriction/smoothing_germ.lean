module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.smoothing_parameter
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.tame_nodal_domination.chart_etale_at
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.poincare_duality_smooth_targets.component_splitting.components_clopen.component_smooth_integral.irreducibleSpace_of_smooth_connectedSpace.isDomain_stalk_of_smooth
public import StacksFrontier.AlgebraicGeometry.Morphisms.Flat.FaithfullyFlatSections
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth

public section
open CategoryTheory AlgebraicGeometry TauCeti NodeAlgebra
namespace HodgeAtoms.Stack

/-- When a node model admits a smooth total-space chart flat over the
model at the origin, its parameter has nonzero germ in the base. -/
theorem bigJFixed_smoothing_germ {K R : Type} [Field K] [CommRing R] (t : R)
    {U : Scheme} (p : U ⟶ Spec (.of K)) [Smooth p]
    (g : U ⟶ Spec (.of (NodeAlgebra R t))) [AlgebraicGeometry.Flat g]
    (y : U) (hx : coord t 0 ∈ (g y).asIdeal) (hy : coord t 1 ∈ (g y).asIdeal) :
    let Q : PrimeSpectrum (NodeAlgebra R t) := g y
    let P := PrimeSpectrum.comap (algebraMap R (NodeAlgebra R t)) Q
    algebraMap R (Localization.AtPrime P.asIdeal) t ≠ 0 := by
  intro Q P
  have : (g y).asIdeal.IsPrime := Q.isPrime
  let X := Spec (.of (NodeAlgebra R t))
  let A := X.presheaf.stalk (g y)
  let : Algebra (NodeAlgebra R t) A :=
    ((Scheme.ΓSpecIso (.of (NodeAlgebra R t))).inv ≫ X.presheaf.germ ⊤ (g y) trivial).hom.toAlgebra
  have : IsLocalization.AtPrime A (g y).asIdeal := isLocalization_atPrime_stalk_Spec (g y)
  have : IsDomain (U.presheaf.stalk y) := isDomain_stalk_of_smooth p y
  have : IsDomain A := Function.Injective.isDomain (g.stalkMap y).hom
    (Stacks.AlgebraicGeometry.Scheme.Hom.stalkMap_injective_of_flat g y)
  have hn := (bigJFixed_smoothing_parameter t (g y).asIdeal hx hy A).2.2
  intro he
  obtain ⟨s,hs⟩ := (IsLocalization.map_eq_zero_iff P.asIdeal.primeCompl (Localization.AtPrime P.asIdeal) t).mp he
  let f := algebraMap R (NodeAlgebra R t)
  let r : (g y).asIdeal.primeCompl := ⟨f s, s.property⟩
  have hu := (IsLocalization.map_units A r).ne_zero
  have h := congrArg (algebraMap (NodeAlgebra R t) A) (congrArg f hs)
  rw [map_mul, map_mul, map_zero, map_zero] at h
  exact mul_ne_zero hu hn h

end HodgeAtoms.Stack
