module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.chow.degree_ratequiv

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

/-- The degree `deg_P : CH_0(P) →+ ℤ`, `[x] ↦ [κ(x) : k]`, of zero-cycle classes on a scheme `P`
proper over a field `k`: the degree of zero-cycles, which kills rational equivalence (Stacks 0AZ1),
descended to the Chow group. -/
noncomputable def ChowGroup.degree (k : Type u) [Field k] (P : Scheme.{u}) [P.Over (Spec (.of k))]
    [IsProper (P ↘ Spec (.of k))] :
    haveI := LocallyOfFiniteType.isLocallyNoetherian (P ↘ Spec (.of k))
    ChowGroup P 0 →+ ℤ :=
  haveI := LocallyOfFiniteType.isLocallyNoetherian (P ↘ Spec (.of k))
  haveI : CompactSpace P := (quasiCompact_iff_compactSpace (P ↘ Spec (.of k))).mp inferInstance
  ChowGroup.lift (cyclesDegree k P) fun α hα ↦ cyclesDegree_eq_zero_of_mem_ratEquiv k α hα

/-- **Proper degree of zero-cycles.** For a field `k` and a scheme `P` proper over `k`, the pair
`(deg_P, deg_{P,ℚ})`: the degree homomorphism `deg_P : CH_0(P) →+ ℤ`, `[x] ↦ [κ(x) : k]` on
closed points (`ChowGroup.degree`), and its unique `ℚ`-linear extension
`deg_{P,ℚ} : ℚ ⊗[ℤ] CH_0(P) →ₗ[ℚ] ℚ`, `q ⊗ z ↦ q · deg_P(z)`. -/
@[blueprint "def.proper_degree_of_zero_cycles"]
noncomputable def properDegreeOfZeroCycles (k : Type u) [Field k] (P : Scheme.{u})
    [P.Over (Spec (.of k))] [IsProper (P ↘ Spec (.of k))] :
    haveI := LocallyOfFiniteType.isLocallyNoetherian (P ↘ Spec (.of k))
    (ChowGroup P 0 →+ ℤ) × (ℚ ⊗[ℤ] ChowGroup P 0 →ₗ[ℚ] ℚ) :=
  haveI := LocallyOfFiniteType.isLocallyNoetherian (P ↘ Spec (.of k))
  (ChowGroup.degree k P,
    (AlgebraTensorModule.rid ℤ ℚ ℚ).toLinearMap ∘ₗ
      (ChowGroup.degree k P).toIntLinearMap.baseChange ℚ)

end HodgeAtoms.Chow

end

public section


universe u

namespace HodgeAtoms.Chow


end HodgeAtoms.Chow
