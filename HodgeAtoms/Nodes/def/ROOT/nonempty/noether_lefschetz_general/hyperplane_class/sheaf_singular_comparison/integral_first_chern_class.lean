module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.exponential_chern_class
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.sheaf_singular_comparison.comparison_public.singularToConstantSheafCohomology_bijective
public import Oka.Topology.Sheaves.Cohomology.Basic

/-!
# The integral singular first Chern class of a holomorphic line bundle

Let `Y` be a Hausdorff, second-countable complex manifold modelled on `ℂⁿ` and `L` a holomorphic
line bundle on `Y`. The exponential sequence `0 → ℤ_Y → O_Y → O_Y^* → 0`, with `f ↦ exp (2πi f)`,
has the connecting class `δ_Y [L] ∈ H² (Y, ℤ_Y)` (`exponentialChernClass`). The integral singular
first Chern class of `L` is its image in `H²_sing (Y; ℤ)` under the canonical comparison
`H² (Y, ℤ_Y) ≃+ H²_sing (Y; ℤ)`, the inverse of `singularToConstantSheafCohomology`.

The exponential sequence is written with the constant sheaf with value `ULift ℤ` and the
comparison with the constant sheaf with value `ℤ`; the two are identified by `AddEquiv.ulift`.
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Bundle AlgebraicTopology.Singular
open scoped Manifold ContDiff

/-- The integral singular first Chern class `c₁ (L) ∈ H²_sing (Y; ℤ)` of a holomorphic line bundle
`L = E` on a Hausdorff, second-countable complex manifold `Y` modelled on `ℂⁿ`: the image of the
connecting class `δ_Y [L] ∈ H² (Y, ℤ_Y)` of the exponential sequence `0 → ℤ_Y → O_Y → O_Y^* → 0`
(`exponentialChernClass`) under the canonical comparison `H² (Y, ℤ_Y) ≃+ H²_sing (Y; ℤ)`, the
inverse of the bijection `singularToConstantSheafCohomology`. The class `δ_Y [L]` is first moved
from the constant sheaf with value `ULift ℤ` to the one with value `ℤ` along `AddEquiv.ulift`. -/
@[blueprint "def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class.sheaf_singular_comparison.integral_first_chern_class"]
def HodgeAtoms.integralFirstChernClass (n : ℕ) (Y : Type) [TopologicalSpace Y] [T2Space Y]
    [SecondCountableTopology Y] [ChartedSpace (Fin n → ℂ) Y] [IsManifold 𝓘(ℂ, Fin n → ℂ) ω Y]
    (E : Y → Type) [∀ x, AddCommMonoid (E x)] [∀ x, Module ℂ (E x)]
    [∀ x, TopologicalSpace (E x)] [TopologicalSpace (TotalSpace ℂ E)] [FiberBundle ℂ E]
    [VectorBundle ℂ ℂ E] [ContMDiffVectorBundle ω ℂ E 𝓘(ℂ, Fin n → ℂ)] :
    Cohomology ℤ (TopCat.of Y) 2 :=
  let X : TopCat.{0} := TopCat.of Y
  -- The canonical comparison `H² (Y, ℤ_Y) ≃+ H²_sing (Y; ℤ)`.
  let comparison : CategoryTheory.Sheaf.H (TopCat.Sheaf.const X (AddCommGrpCat.of ℤ)) 2 ≃+ Cohomology ℤ X 2 :=
    (AddEquiv.ofBijective (SheafSingular.singularToConstantSheafCohomology n Y 2)
      (SheafSingular.singularToConstantSheafCohomology_bijective n Y 2)).symm
  -- The identification of the constant sheaves with values `ULift ℤ` and `ℤ`.
  let ι : TopCat.Sheaf.const X (AddCommGrpCat.of (ULift ℤ)) ⟶
      TopCat.Sheaf.const X (AddCommGrpCat.of ℤ) :=
    (TopCat.Sheaf.constantFunctor X).map (AddEquiv.ulift (α := ℤ)).toAddCommGrpIso.hom
  comparison ((Abelian.Ext.mk₀ ι).postcomp _ (add_zero 2) (exponentialChernClass n Y E))

end
