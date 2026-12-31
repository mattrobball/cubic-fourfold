module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_admissible_completion_public.qrrAdmissibleCompletion
public import HodgeAtoms.Nodes.«def».qrr_normalized_twist.twist_data_public.energy
public import Mathlib.Algebra.Module.GradedModule
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.CategoryTheory.Abelian.Subcategory
public import Mathlib.CategoryTheory.Bicategory.End
public import Mathlib.CategoryTheory.Bicategory.Opposites
public import Mathlib.CategoryTheory.DifferentialObject
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Products
public import Mathlib.CategoryTheory.Preadditive.Comma
public import Mathlib.Data.FinEnum
public import Mathlib.Data.FunLike.Fintype
public import Mathlib.LinearAlgebra.FreeProduct.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Graded.External
public import Mathlib.ModelTheory.Basic
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
public import Mathlib.RingTheory.Ideal.NatInt

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicTopology TauCeti.AlgebraicGeometry
open scoped DirectSum TensorProduct

namespace HodgeAtoms

open QRR
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
  (effectiveNumericalCurveClasses energyOnEffectiveNumericalClasses)

/-- The data of the normalized twist of `F` by `V`, over the admissible completion of `F`. -/
structure QRR.NormalizedTwist (F : SmoothProjectiveComplexVariety)
    (𝒜 : InvertibleSheaf F.over.left) (h𝒜 : IsAmple F.over.left 𝒜)
    {J : Type} [LinearOrder J] (pos : J → ℕ) (hpos : StrictMono pos) (degx : J → ℤ) : Type 1 where
  /-- The class `c(V)` in `H^*(F) ⊗ ℂ[λ⁻¹]`. -/
  chernTwist : Polynomial (CohomologyRing F)
  /-- The twisted correlators of insertions with coefficients in the quotients of `A_F`, for a
  homogeneous basis of the cohomology. -/
  correlator : ∀ {I : Type} [Fintype I] (φ : Module.Basis I ℂ (CohomologyRing F)) (deg : I → ℕ)
    (_ : ∀ i, φ i ∈ DirectSum.summand ℂ (cohomologyPart F) (deg i)) (n : ℕ) {m : ℕ}
    (_ : effectiveNumericalCurveClasses F.over.hom)
    (_ : Fin m → TensorProduct ℂ (Stage (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos n) (CohomologyRing F))
    (_ : Fin m → ℕ), Stage (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos n
  /-- The twisted pairing. -/
  pairing : CohomologyRing F → CohomologyRing F → Polynomial ℂ
  /-- The twisted J-function, written in a homogeneous basis of the cohomology. -/
  jFunction : ∀ {I : Type} [Fintype I] [DecidableEq I] (φ : Module.Basis I ℂ (CohomologyRing F))
    (deg : I → ℕ) (_ : ∀ i, φ i ∈ DirectSum.summand ℂ (cohomologyPart F) (deg i)),
    (qrrAdmissibleCompletion F 𝒜 h𝒜 pos hpos degx).admissibleInputs → variableLoop F 𝒜 pos degx
  /-- The QRR operator. -/
  operator : Module.End (variableRing F 𝒜 pos degx) (variableLoop F 𝒜 pos degx)


end HodgeAtoms
