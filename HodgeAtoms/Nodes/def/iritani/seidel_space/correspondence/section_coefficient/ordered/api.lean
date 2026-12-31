module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.correspondence
import all HodgeAtoms.Nodes.«def».iritani.seidel_space.correspondence
public import HodgeAtoms.Nodes.change.descendant_bulk_coefficient
public import HodgeAtoms.Nodes.«def».iritani.homogeneous_parameter_translation
import HodgeAtoms.Nodes.change.descendant_bulk_coefficient.api

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

namespace HodgeAtoms

local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

/-- If the localized ordered section correlators agree with a function on every word of the prescribed multiset, the localized section coefficient equals the signed factorial-weighted extraction of that function. -/
theorem seidelSectionCoefficient_ordered {k : ℤ} {Y : SmoothProjectiveComplexVariety}
    [MulAction ℂˣ (ComplexPoint Y.over)] [ContinuousSMul ℂˣ (ComplexPoint Y.over)] (E : SeidelVariety k Y)
    (e : {a : ℕ // 0 < a} → BorelCohomologyRing (ComplexPoint Y.over) ℂ)
    (odd : {a : ℕ // 0 < a} → Bool) (sec : EquivariantNumericalCurveGroup Y.over)
    (m : {a : ℕ // 0 < a} →₀ ℕ) (a₀ : SeidelFibreCohomology 0 (ComplexPoint Y.over))
    (aInf : SeidelFibreCohomology k (ComplexPoint Y.over))
    (value : List {a : ℕ // 0 < a} → HomogeneousParameterLocalization ℂ)
    (h : ∀ w : List {a : ℕ // 0 < a}, (w : Multiset _) = m.toMultiset →
      algebraMap (MvPolynomial Bool ℂ) (HomogeneousParameterLocalization ℂ)
        (E.sectionCorrelator sec
          (seidelGysinZero k (ComplexPoint Y.over)
            (letI := seidelFibreAction 0 (ComplexPoint Y.over)
             ((torusBorelSign Bool (ComplexPoint Y.over))^[w.countP odd]) a₀) ::
            w.map (fun j => seidelBulkLift k (ComplexPoint Y.over) (e j)) ++
            [seidelGysinInfinity k (ComplexPoint Y.over) aInf])) = value w) :
    algebraMap (MvPolynomial Bool ℂ) (HomogeneousParameterLocalization ℂ)
      (seidelSectionCoefficient E e odd sec m a₀ aInf) = descendantBulkCoefficient odd m value := by
  classical
  let φ := (IsScalarTower.toAlgHom ℚ (MvPolynomial Bool ℂ) (HomogeneousParameterLocalization ℂ)).toLinearMap
  change φ (seidelSectionCoefficient E e odd sec m a₀ aInf) = _
  unfold seidelSectionCoefficient
  rw [descendantBulkCoefficient_map]
  unfold descendantBulkCoefficient
  split
  · rfl
  refine congrArg _ (Finset.sum_congr rfl fun w hw => ?_)
  letI : DecidableEq {a : ℕ // 0 < a} := fun a b => LinearOrder.toDecidableEq a b
  rw [List.mem_toFinset, List.mem_permutations] at hw
  have he : (w : Multiset {a : ℕ // 0 < a}) = m.toMultiset := by
    rw [← Multiset.coe_toList m.toMultiset]
    exact Quot.sound hw
  exact congrArg (fun x : HomogeneousParameterLocalization ℂ => (_ : ℚ) • x) (h w he)

end HodgeAtoms
