module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.descendant_power_series_evaluation.api
public import HodgeAtoms.Nodes.«def».iritani.fourier_left_bulk_coefficient
public import TauCeti.RingTheory.SuperMvPowerSeries.Derivative
public import TauCeti.Algebra.Polynomial.Laurent.Coeff
import HodgeAtoms.Nodes.«def».iritani.descendant_coefficient_family.parity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.signed_pderiv

public noncomputable section
open AlgebraicGeometry TauCeti CategoryTheory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped Classical DirectSum
namespace HodgeAtoms

local notation "𝕃" => LaurentSeries (LaurentPolynomial ℂ)
local notation "𝒮(" p "," e "," A ")" => NovikovSeries (SuperMvPowerSeries p (AlgHom.id A A)) _ e

/-- Read the left bulk derivative of a constant-input descendant column at
inverse loop degree one in right matrix coordinates, extended by zero off the cone. -/
theorem descendantLoop_bulk_column (Y : SmoothProjectiveComplexVariety)
    [SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.structureMap]
    [IsProper (Y.over.left ↘ Spec (.of Complex))]
    [SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left)
      (Y.over.left ↘ Spec (.of Complex))]
    {K Λ : Type} [Fintype K] [LinearOrder K] [AddCommGroup Λ]
    (degree : K → ℤ) (p : K → ZMod 2) (hp : ∀ a, Odd (degree a) ↔ p a = 1)
    (D : AddSubmonoid Λ) (e : D →+ ℝ)
    (exponent : effectiveNumericalCurveClasses Y.structureMap → Λ × ℤ)
    (character : effectiveNumericalCurveClasses Y.structureMap → ℂ)
    (b : Module.Basis K ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (δ : K → ℕ) (hδ : ∀ i, (δ i : ZMod 2) = p i)
    (hb : ∀ i, ∃ x, b i = DirectSum.of _ (δ i) x)
    (desc : Matrix K K 𝒮(p,e,PowerSeries (LaurentSeries ℂ)))
    (B B' : Matrix K K 𝒮(p,e,𝕃)) (a : K)
    (hB : ∀ i j d m k, ((((B i j).coeff d).coeff m).coeff k).coeff 0 =
      (PowerSeries.coeff 1 (((desc i j).coeff d).coeff m)).coeff k)
    (hD : ∀ i j d, (B' i j).coeff d =
      SuperMvPowerSeries.pderiv p (AlgHom.id 𝕃 𝕃) a ((B i j).coeff d)) :
    let gen (i : K) : 𝒮(p,e,LaurentSeries ℂ) := NovikovSeries.single 0
      (SuperMvPowerSeries.X p (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ)) i)
    IsDescendantPowerSeriesEvaluation Y b degree p D e exponent character gen desc →
    ∀ i j (l : Λ × ℤ) (m : K →₀ ℕ),
    let u := m + Finsupp.single a 1
    let col := if h : l.1 ∈ D then ∑ r, ((-1 : ℂ) ^ (oddDegree p u * δ r) *
      (PowerSeries.coeff 1 (((desc r j).coeff ⟨l.1,h⟩).coeff u)).coeff l.2) • b r else 0
    b.repr (fourierLeftBulkCoefficient degree a m • col) i =
      (-1 : ℂ) ^ (oddDegree p (Finsupp.single a 1) * (δ j + 1)) *
      ((-1 : ℂ) ^ (oddDegree p m * δ i) * if h : l.1 ∈ D then
        ((((B' i j).coeff ⟨l.1,h⟩).coeff m).coeff l.2).coeff 0 else 0) := by
  intro gen hd i j l m u col
  by_cases hl : l.1 ∈ D
  case neg => simp [col, hl]
  let d : D := ⟨l.1,hl⟩
  let f : 𝕃 →+ ℂ :=
    { toFun := fun x => (x.coeff l.2).coeff 0
      map_zero' := by simp
      map_add' := by intro x y; rw [HahnSeries.coeff_add, AddMonoidAlgebra.coeff_add]; rfl }
  have hgp : ∀ i d m, ((gen i).coeff d).coeff m ≠ 0 →
      (oddDegree p m : ZMod 2) = p i := by
    intro r q v hne
    by_cases hq : q = 0
    · subst q
      rw [NovikovSeries.coeff_single_same, SuperMvPowerSeries.coeff_X] at hne
      by_cases hv : v = Finsupp.single r 1
      · rw [hv, oddDegree_single]
        have hz : ∀ x : ZMod 2, (((if x = 1 then 1 else 0 : ℕ)) : ZMod 2) = x := by decide
        exact hz (p r)
      · exact absurd (ite_eq_right hv) hne
    · refine absurd ?_ hne
      rw [NovikovSeries.coeff_single_of_ne hq]
      rfl
  have hpar : f (((B i j).coeff d).coeff u) ≠ 0 →
      (oddDegree p u : ZMod 2) = δ i + (δ j : ZMod 2) := by
    intro hn
    exact descendantCoefficientFamily_oddDegree_parity Y degree p D e exponent character b gen desc hd
      (fun r => ⟨δ r, (hb r).choose, (hb r).choose_spec, hδ r⟩) hgp δ hb i j d u l.2 1
      (by rw [← hB]; exact hn)
  dsimp only [col]
  rw [dite_eq_left hl, dite_eq_left hl, ← Int.cast_smul_eq_zsmul ℂ, map_smul,
    Finsupp.smul_apply, smul_eq_mul, Module.Basis.repr_sum_self, ← hB, hD]
  exact descendant_signed_pderiv degree p hp ((B i j).coeff d) f m a (δ i) (δ j) hpar
end HodgeAtoms
