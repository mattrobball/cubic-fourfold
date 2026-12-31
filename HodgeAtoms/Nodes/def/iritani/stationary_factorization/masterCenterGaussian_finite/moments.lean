module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.algebraic_bundle_chern_laurent_central
public import HodgeAtoms.Nodes.«def».iritani.cohomological_center_chern_gaussian
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data_public.masterCenterNormalData
public import Mathlib.CategoryTheory.DifferentialObject

public import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.center_qrr_operator_gaussian
public import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.gaussian_moments
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.lambda_phase

public noncomputable section

open AlgebraicGeometry TauCeti.AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

open Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants

/-- The ordinary inverse Euler QRR multiplier at the center, in the inverse
equivariant variable, including the weight-one trivial line. -/
def masterCenterQrrNormalSeries (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z)) :
    LaurentSeries (LaurentPolynomial (OrdinaryCohomologyRing
      (ComplexPoint (masterCenterNormalData X I r hr codimension).1.over) ℂ)) := by
  let data := masterCenterNormalData X I r hr codimension
  let Y := data.1.over
  let N := data.2.2.2.2.2.2.1
  let F := ComplexPoint Y
  let c := algebraicBundleChernClass Y r N ℂ
  let ch (i : Fin r) : Subalgebra.center ℂ (LaurentPolynomial (OrdinaryCohomologyRing F ℂ)) :=
    ⟨LaurentPolynomial.C (c (i.succ.cast (congrArg (· + 1) (Module.finrank_fin_fun ℂ).symm))),
      algebraicBundleChernLaurentCentral Y r N i⟩
  let A := LaurentPolynomial (OrdinaryCohomologyRing F ℂ)
  let R : Type := ↥(Subalgebra.center ℂ A)
  letI : Algebra ℚ R := ((algebraMap ℂ R).comp (algebraMap ℚ ℂ)).toAlgebra
  let u : Aˣ := LaurentPolynomial.genericUnit (OrdinaryCohomologyRing F ℂ)
  let z : Rˣ :=
    ⟨⟨(u : A), Subalgebra.mem_center_iff.mpr fun b => by
        rw [LaurentPolynomial.genericUnit_val]
        exact (LaurentPolynomial.commute_T 1 b).eq.symm⟩,
     ⟨(↑u⁻¹ : A), Subalgebra.mem_center_iff.mpr fun b => by
        rw [LaurentPolynomial.genericUnit_inv]
        exact (LaurentPolynomial.commute_T (-1) b).eq.symm⟩,
     Subtype.ext u.val_inv, Subtype.ext u.inv_val⟩
  let nf := PowerSeries.subst (qrrNegExpSeries r R ch z) (PowerSeries.exp R)
  exact HahnSeries.ofPowerSeries ℤ A (PowerSeries.map (Subalgebra.center ℂ A).val.toRingHom nf)

/-- The finite stationary moment at inverse degree n after removing the
offset o. The input at l is the normal-corrected coefficient at o+l. -/
def centerGaussianMoment (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (j : Fin (r - 1)) (o n : ℤ)
    (y : ℤ → LaurentPolynomial (OrdinaryCohomologyRing
      (ComplexPoint (masterCenterNormalData X I r hr codimension).1.over) ℂ)) :
    LaurentPolynomial (OrdinaryCohomologyRing
      (ComplexPoint (masterCenterNormalData X I r hr codimension).1.over) ℂ) := by
  let data := masterCenterNormalData X I r hr codimension
  let Y := data.1.over
  let N := data.2.2.2.2.2.2.1
  let F := ComplexPoint Y
  let c := algebraicBundleChernClass Y r N ℂ
  let ch (i : Fin r) : Subalgebra.center ℂ (LaurentPolynomial (OrdinaryCohomologyRing F ℂ)) :=
    ⟨LaurentPolynomial.C (c (i.succ.cast (congrArg (· + 1) (Module.finrank_fin_fun ℂ).symm))),
      algebraicBundleChernLaurentCentral Y r N i⟩
  let A := LaurentPolynomial (OrdinaryCohomologyRing F ℂ)
  let R : Type := ↥(Subalgebra.center ℂ A)
  letI : Algebra ℚ R := ((algebraMap ℂ R).comp (algebraMap ℚ ℂ)).toAlgebra
  let u : Aˣ := LaurentPolynomial.genericUnit (OrdinaryCohomologyRing F ℂ)
  let z : Rˣ :=
    ⟨⟨(u : A), Subalgebra.mem_center_iff.mpr fun b => by
        rw [LaurentPolynomial.genericUnit_val]
        exact (LaurentPolynomial.commute_T 1 b).eq.symm⟩,
     ⟨(↑u⁻¹ : A), Subalgebra.mem_center_iff.mpr fun b => by
        rw [LaurentPolynomial.genericUnit_inv]
        exact (LaurentPolynomial.commute_T (-1) b).eq.symm⟩,
     Subtype.ext u.val_inv, Subtype.ext u.inv_val⟩
  let ρ := ch ⟨0, by omega⟩
  let scale := (1 - (r : ℂ)) * lambdaPhase r j
  exact if n < 0 then 0 else
    scale ^ (-(o + n)) •
      ∑ i ∈ Finset.range (2 * n.toNat + 1), ∑ l ∈ Finset.range (n.toNat + 1),
        let b := n.toNat + i - l
        let k := o + (l : ℤ)
        let t := algebraMap ℚ R (1 - ((r + 1 : ℕ) : ℚ) / 2 - (k : ℚ)) - ρ * ↑(z⁻¹ : Rˣ)
        let a := algebraMap ℚ R ((i.factorial : ℚ)⁻¹ * (1 - (r : ℚ)) ^ k *
          (Nat.doubleFactorial (2 * b - 1) : ℚ)) *
          (-(↑(z⁻¹ : Rˣ) : R)) ^ i * (z : R) ^ b *
          PowerSeries.coeff (2 * b) (stationaryPhase R ^ i * PowerSeries.rescale t (PowerSeries.exp R))
        (a : A) * y l

end HodgeAtoms
