module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.lift_public.seidelBulkLift_existsUnique

public noncomputable section

namespace HodgeAtoms

section

variable (k : ℤ) (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]




/-- The lift of an equivariant class to the Seidel space, as a complex linear map. Coefficients
are complex (Iritani, Quantum cohomology of blowups, arXiv:2307.13555v3, section 2.6, works over
`C[lambda, z]`), and the restriction, transport and fibre pullback used here are stated over `C`,
so a general coefficient ring would require restating them. Linearity over the equivariant
coefficient ring of a point fails in general (Iritani, shift operators, Notation 3.8), but not for
every pair: it holds when `Y` is a point and `k = 0`. The value at `tau` is the unique class
restricting to `seidelFibrePullback 0 Y tau` at `[1, 0]` and to its transport by `Phi_k` at `[0, 1]`. -/
@[blueprint "seidel_bulk_lift"]
def seidelBulkLift :
    BorelCohomologyRing Y ℂ →ₗ[ℂ] torusBorelCohomology Bool (SeidelSpace k Y) where
  toFun τ := (seidelBulkLift_existsUnique k Y τ).choose
  map_add' x y := by
    have hx := (seidelBulkLift_existsUnique k Y x).choose_spec.1
    have hy := (seidelBulkLift_existsUnique k Y y).choose_spec.1
    let q := ((seidelTransport k Y).toLinearMap.comp (seidelFibrePullback 0 Y).toLinearMap)
    exact ((seidelBulkLift_existsUnique k Y (x + y)).choose_spec.2 _
      ⟨((seidelRestrictZero k Y).toLinearMap.map_add _ _).trans
          ((congrArg₂ (· + ·) hx.1 hy.1).trans
            ((seidelFibrePullback 0 Y).toLinearMap.map_add x y).symm),
        ((seidelRestrictInfinity k Y).toLinearMap.map_add _ _).trans
          ((congrArg₂ (· + ·) hx.2 hy.2).trans (q.map_add x y).symm)⟩).symm
  map_smul' c x := by
    have hx := (seidelBulkLift_existsUnique k Y x).choose_spec.1
    let q := ((seidelTransport k Y).toLinearMap.comp (seidelFibrePullback 0 Y).toLinearMap)
    exact ((seidelBulkLift_existsUnique k Y (c • x)).choose_spec.2 _
      ⟨((seidelRestrictZero k Y).toLinearMap.map_smul c _).trans
          ((congrArg (c • ·) hx.1).trans ((seidelFibrePullback 0 Y).toLinearMap.map_smul c x).symm),
        ((seidelRestrictInfinity k Y).toLinearMap.map_smul c _).trans
          ((congrArg (c • ·) hx.2).trans (q.map_smul c x).symm)⟩).symm

end

end HodgeAtoms
