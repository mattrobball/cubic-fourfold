module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.finite_model_inclusion
public import Mathlib.Topology.Algebra.Group.Units
public import TauCeti.AlgebraicTopology.Cohomology.ConnectedMap
public import TauCeti.AlgebraicTopology.Cohomology.Excision
public import TauCeti.Topology.VectorBundle.Thom.Connectivity
import Mathlib.LinearAlgebra.FreeModule.PID
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_stability
public import Mathlib.Algebra.Category.ModuleCat.Algebra
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Homology.GrothendieckAbelian
public import Mathlib.Algebra.Homology.Monoidal
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory

namespace HodgeAtoms

section StabilityHelpers

universe w







attribute [local instance high] SubMulAction.mulAction
















end StabilityHelpers

/-- For `k ≤ n`, a commutative ring `R`, and an `R`-module `M`, the zero-padding inclusion
`E_k ×_T Y → E_n ×_T Y` induces a bijection on degree-`k` singular cohomology with coefficients
in `M`. -/
@[blueprint "borel_cohomology_stability"]
theorem borelCohomology_stability_bijective {R : Type u} [CommRing R] (M : ModuleCat.{u} R)
    (Y : Type u) [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
    (k n : ℕ) (hkn : k ≤ n) :
    Function.Bijective
      (TopCat.singularCohomologyMap (R := ModuleCat.of R R) (k := R) (M := M)
        (finiteModelInclusion Y k n hkn) k).hom := by
  have key : ∀ n (hkn : k ≤ n), IsIso (TopCat.singularCohomologyMap (R := ModuleCat.of R R)
      (k := R) (M := M) (finiteModelInclusion Y k n hkn) k) := by
    intro n hkn
    induction n, hkn using Nat.le_induction with
    | base =>
      rw [finiteModelInclusion_self, TopCat.singularCohomologyMap_id]
      infer_instance
    | succ n hkn ih =>
      have step := finiteModelInclusion_succ_isIso M Y n k hkn
      rw [← finiteModelInclusion_trans Y hkn (Nat.le_succ n), TopCat.singularCohomologyMap_comp]
      infer_instance
  have := key n hkn
  exact (ConcreteCategory.isIso_iff_bijective _).mp this

end HodgeAtoms
