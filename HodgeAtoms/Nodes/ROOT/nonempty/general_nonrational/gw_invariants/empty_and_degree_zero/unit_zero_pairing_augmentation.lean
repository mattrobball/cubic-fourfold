module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class_public.mixedKroneckerPairing
public import TauCeti.AlgebraicTopology.Cohomology.DegreeZero
import TauCeti.AlgebraicTopology.Singular.Reduced
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.point_normalization.mixed_pairing_unit

@[expose] public noncomputable section

open CategoryTheory AlgebraicTopology AlgebraicTopology.Singular

namespace HodgeAtoms

/-- The Kronecker pairing of the degree-zero unit with a rational zeroth homology class is
its augmentation, mapped to the coefficient algebra. -/
@[blueprint "unit_zero_pairing_augmentation"]
theorem unitZeroPairing_augmentation (K : Type) [CommRing K] [Algebra ℚ K]
    (T : TopCat.{0}) (z : AlgebraicTopology.Singular.Homology ℚ T 0) :
    mixedKroneckerPairing K T 0 (T.singularCohomologyZeroOne (k := K)) z =
      algebraMap ℚ K ((T.singularHomology₀ε (ModuleCat.of ℚ ℚ)).hom z) := by
  let ev : AlgebraicTopology.Singular.Homology ℚ T 0 ⟶ ModuleCat.of ℚ K :=
    ModuleCat.ofHom (mixedKroneckerPairing K T 0 (T.singularCohomologyZeroOne (k := K)))
  let aug : AlgebraicTopology.Singular.Homology ℚ T 0 ⟶ ModuleCat.of ℚ K :=
    T.singularHomology₀ε (ModuleCat.of ℚ ℚ) ≫ ModuleCat.ofHom (Algebra.linearMap ℚ K)
  have h : ev = aug := by
    apply TauCeti.singularHomology₀_hom_ext (X := T) (ModuleCat.of ℚ ℚ)
    intro x
    apply ModuleCat.hom_ext
    apply LinearMap.ext_ring
    exact (mixedKroneckerPairing_unit_vertex K T x).trans
      ((congrArg (algebraMap ℚ K)
        (TauCeti.singularHomology₀Section_singularHomology₀ε_apply
          ℚ T (ModuleCat.of ℚ ℚ) x 1)).trans (map_one _)).symm
  exact ConcreteCategory.congr_hom h z

end HodgeAtoms
