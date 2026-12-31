module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».proper_degree_of_zero_cycles_public.properDegreeOfZeroCycles

/-!
# The degree map on `CH_0` of a proper scheme over a field (Stacks 0AZ1)

Let `k` be a field and `P` a scheme proper over `k`. The degree of zero-cycles
`Σ n_x [x] ↦ Σ n_x [κ(x) : k]` (TauCeti's `Chow.cyclesDegree k P`) vanishes on cycles rationally
equivalent to zero (`HodgeAtoms.Chow.cyclesDegree_eq_zero_of_mem_ratEquiv`, Stacks 0AZ1), so it
descends to the Chow group `CH_0(P)` (TauCeti's `Chow.ChowGroup P 0`):

* `HodgeAtoms.Chow.ChowGroup.degree k P : CH_0(P) →+ ℤ`;
* `HodgeAtoms.Chow.properDegreeOfZeroCycles k P`: the pair of `deg_P` and its `ℚ`-linear extension
  `deg_{P,ℚ} : CH_0(P)_ℚ →ₗ[ℚ] ℚ`, where `CH_0(P)_ℚ = ℚ ⊗[ℤ] CH_0(P)` (Mathlib's base change of
  the abelian group `CH_0(P)` to `ℚ`).

Proof adapted from AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit
c496df0d9beea9deaeabcea8492605f9a0a2313b,
StacksFrontier/AlgebraicGeometry/Chow/Degrees/DegreeHomomorphism.lean (`Stacks.Chow.chowDegree`),
Apache-2.0.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry.Chow TensorProduct

universe u

namespace HodgeAtoms.Chow



end HodgeAtoms.Chow

end

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry.Chow

universe u

namespace HodgeAtoms.Chow

/-- The integral degree of a zero-cycle class is the degree of its representative. -/
theorem properDegreeOfZeroCycles_cycleClass (k : Type u) [Field k] (X : Scheme.{u})
    [X.Over (Spec (.of k))] [IsProper (X ↘ Spec (.of k))] :
    haveI := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of k))
    haveI : CompactSpace X := (quasiCompact_iff_compactSpace (X ↘ Spec (.of k))).mp inferInstance
    ∀ α : cyclesOfDimension X 0, (properDegreeOfZeroCycles k X).1 (cycleClass α) =
      cyclesDegree k X α := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of k))
  have : CompactSpace X := (quasiCompact_iff_compactSpace (X ↘ Spec (.of k))).mp inferInstance
  intro α
  dsimp only [properDegreeOfZeroCycles, ChowGroup.degree]
  exact ChowGroup.lift_cycleClass _ _ α

end HodgeAtoms.Chow
