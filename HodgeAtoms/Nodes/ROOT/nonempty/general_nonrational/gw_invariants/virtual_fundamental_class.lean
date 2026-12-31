module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree_public.expectedDimensionAndChowDegree

@[expose] public noncomputable section

namespace HodgeAtoms.Stack

open AlgebraicGeometry TauCeti.AlgebraicGeometry

/-- The Behrend–Fantechi virtual fundamental class `[M]^vir` in `CH_*(M)_ℚ` of the genus-zero
`n`-pointed stable-map stack `M = M_{0,n}(Y, β)` for a smooth connected projective complex
variety `Y`, integer `n ≥ 0`, and homology class `β ∈ H₂(Y(ℂ), ℤ)`.

The class is the witness from `expectedDimensionAndChowDegree` for the smooth relative dimension
`d` of `Y` over `Spec ℂ`. On the universal relative stable-map square `p : M → B_n` over the smooth Artin stack `B_n` of dimension `n - 3` (with
universal curve `π : U → M` and universal map `F : U → Y`), the relative perfect obstruction
theory `φ : E → L_{M/B_n}` (with `E = (Rπ_* F^* T_Y)^∨ ≃ Rπ_*(F^* Ω_Y ⊗ ω_π)[1]` of perfect
amplitude `[-1, 0]`, `h⁰(φ)` an isomorphism, and `h⁻¹(φ)` surjective) embeds the global
intrinsic relative normal cone `C_{M/B_n}` (descended from its local normal-cone presentations
and of pure dimension `n - 3`) equivariantly into the vector-bundle stack `Ecal = h¹/h⁰(E^∨)`;
for every global two-term vector-bundle presentation `G⁻¹ → G⁰` of `E`, `[M]^vir` agrees
degreewise with the sum of the proper pushforwards of the zero-section classes `0_{G₁}^![C_G]` where
`G₁ = (G⁻¹)^∨` and `C_G = C_{M/B_n} ×_{Ecal} G₁` on the clopen pieces. This sum is
independent of the presentation and the partition. The class has rational Chow degree
`D = d + c₁(T_Y) · β + n - 3` (relative rank `d + c₁(T_Y) · β` plus base dimension `n - 3`),
vanishes outside degree `D`, vanishes when `M` is empty or `D < 0` (where `CH_D(M)_ℚ = 0`),
and equals `[point]` with `E = 0` and `D = 0` for `Y ≅ Spec ℂ`, `n = 3`, and `β = 0`. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class"]
def virtualFundamentalClass
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)) :
    RationalChowDegreeFamily (stableMapDMRealization Y n β).X := by
  let hd := Smooth.exists_smoothOfRelativeDimension Y.structureMap
  letI : SmoothOfRelativeDimension hd.choose Y.structureMap := hd.choose_spec
  exact (expectedDimensionAndChowDegree.{0, 0} Y hd.choose n β).choose

end HodgeAtoms.Stack
