module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.transport_public.seidelTransport.api
import all HodgeAtoms.Nodes.«def».iritani.seidel_space.transport_public.seidelTransport.api

public noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

namespace HodgeAtoms

/-- Under the one-parameter specialization `X true ↦ a X`, `X false ↦ b X`, evaluating a shifted
polynomial equals evaluating the original polynomial with
`X true ↦ (a - k b) X`, `X false ↦ b X`. -/
theorem seidelParameterShift_aeval (k a b : ℤ) (q : MvPolynomial Bool ℂ) :
    MvPolynomial.aeval (R := ℂ)
      (fun i : Bool => if i then Polynomial.C (a : ℂ) * Polynomial.X
        else Polynomial.C (b : ℂ) * Polynomial.X) (seidelParameterShift k q) =
    MvPolynomial.aeval (R := ℂ)
      (fun i : Bool => if i then Polynomial.C ((a - k * b : ℤ) : ℂ) * Polynomial.X
        else Polynomial.C (b : ℂ) * Polynomial.X) q := by
  let L : MvPolynomial Bool ℂ →ₐ[ℂ] Polynomial ℂ :=
    (MvPolynomial.aeval (R := ℂ)
      (fun i : Bool => if i then Polynomial.C (a : ℂ) * Polynomial.X
        else Polynomial.C (b : ℂ) * Polynomial.X)).comp (seidelParameterShift k)
  let R : MvPolynomial Bool ℂ →ₐ[ℂ] Polynomial ℂ :=
    MvPolynomial.aeval (R := ℂ)
      (fun i : Bool => if i then Polynomial.C ((a - k * b : ℤ) : ℂ) * Polynomial.X
        else Polynomial.C (b : ℂ) * Polynomial.X)
  change L q = R q
  have hLR : L = R := by
    apply MvPolynomial.algHom_ext
    intro i
    cases i
    · simp [L, R, seidelParameterShift]
    · simp [L, R, seidelParameterShift]
      ring
  exact congrArg (fun f : MvPolynomial Bool ℂ →ₐ[ℂ] Polynomial ℂ => f q) hLR

end HodgeAtoms
