module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.fb337426221b6cb685b96360.coordinate_left_derivative
public import HodgeAtoms.Nodes.change.fb337426221b6cb685b96360.bulk_coefficient_public.monomialCoefficient_eq_zero
public import HodgeAtoms.Nodes.change.fb337426221b6cb685b96360.bulk_coefficient_public.pairingAgainst.api
public import HodgeAtoms.Nodes.change.fb337426221b6cb685b96360.bulk_coefficient_public.pairingAgainst_mem
public import HodgeAtoms.Nodes.change.fb337426221b6cb685b96360.descendant_coordinates_public.dilatonShift
public import HodgeAtoms.Nodes.change.fb337426221b6cb685b96360.descendant_coordinates_public.monomialExponents
public import HodgeAtoms.Nodes.change.fb337426221b6cb685b96360.descendant_coordinates_public.universalDisplacement
public import HodgeAtoms.Nodes.change.fb337426221b6cb685b96360.formal_loop_operations

@[expose] public noncomputable section

open scoped TensorProduct DirectSum

namespace HodgeAtoms.FormalLoop

open NativeFilteredGradedModuleCompletion

variable {V U : ℕ → Type} [∀ j, AddCommGroup (V j)] [∀ j, Module ℂ (V j)]
  [∀ j, AddCommGroup (U j)] [∀ j, Module ℂ (U j)]
  (B : (⨁ j, V j) →ₗ[ℂ] (⨁ j, V j) →ₗ[ℂ] (⨁ j, U j)) (c : ℤ)
  (hB : EquivariantLoop.BilinearShiftsDegree B c)
  (co : DescendantCoordinates V)
  {M : Type} [AddCommMonoid M] (degM : M →+ ℤ) (energy : M →+ ℝ) (level : ℤ → ℕ)

/-- The completed coefficient ring in the descendant coordinates with coefficients in `⨁ U_j`, as a
complex vector space: the formal loop module with coefficient module `(⨁ U_j) ⊗ ℂ[t]` (where
`ℂ[t]` is the polynomial superalgebra in the dual coordinates `t_a` of degree
`2 - (deg_a + 2 k_a)` and parity `deg_a`, graded by `coefficientDegreePiece` and filtered by the
bulk ideals of `coefficientFiltration`), Novikov monomials `Q^m` graded by `degM` and filtered by
`energy`, and a single trivial loop index of degree `0` and level `0` (no variable `z`). -/
@[blueprint "descendant_coordinate_ring"]
abbrev descendantCoordinateRing (U : ℕ → Type) [∀ j, AddCommGroup (U j)] [∀ j, Module ℂ (U j)]
    (co : DescendantCoordinates V) {M : Type} [AddCommMonoid M] (degM : M →+ ℤ)
    (energy : M →+ ℝ) : ModuleCat.{0} ℂ :=
  formalLoopModule (coefficientDegreePiece U co.weight) (coefficientFiltration U co.weight)
    (coefficientFiltration_antitone U co.weight) degM energy (fun _ : Unit => 0) (fun _ => 0)

/-- The residue pairing `Ω(φ_a z^(k_a), x) = -Res_(z=∞) B(φ_a (-z)^(k_a), x(z)) dz` of an element `x`
of the loop space with a basis insertion, in the completed coefficient ring. It is
`(-1)^(k_a)` times the pairing of `φ_a` with the coefficient of `z^(-k_a-1)`. -/
@[blueprint "residue_pairing_against_insertion"]
def residueAgainst (a : {a : ℕ // 0 < a}) :
    descendantLoopModule co degM energy level →ₗ[ℂ]
      descendantCoordinateRing U co degM energy :=
  ((-1 : ℂ) ^ co.power a) • modeMap (coefficientDegreePiece V co.weight)
    (coefficientFiltration V co.weight) (coefficientFiltration_antitone V co.weight) degM energy
    level (coefficientDegreePiece U co.weight) (coefficientFiltration U co.weight)
    (coefficientFiltration_antitone U co.weight)
    (pairingAgainst co.weight B (DirectSum.lof ℂ ℕ V (co.deg a) (co.cls a)))
    (co.deg a + c) (pairingAgainst_mem co.weight B c hB (co.deg a) (co.cls a))
    (pairingAgainst_mem_filtration co.weight B _) (-(co.power a : ℤ) - 1)

/-- The coefficient of `Q^m t^μ` of an element of the completed coefficient ring. -/
def scalarCoefficient (m : M) (μ : BulkIndex co.weight) :
    descendantCoordinateRing U co degM energy →ₗ[ℂ] ⨁ j, U j :=
  loopCoefficient _ _ _ degM energy _ _ (monomialCoefficient co.weight (⨁ j, U j) μ)
    (bulkLevel μ) (monomialCoefficient_eq_zero U co.weight μ) m ()

/-- The graph of the differential of a formal potential in the dilaton-shifted descendant
coordinates, inside the loop space over the coordinate ring. The potential is given by its
coefficients `F m e` of `Q^m t^e`. The graph consists of the loops `x` whose nonnegative part is
`z · 1 + t(z)` and whose residue pairing with each insertion `φ_a z^(k_a)` is the left derivative
`∂F/∂t_a`. -/
@[blueprint "dilaton_shifted_potential_graph"]
def potentialGraph (one : V 0) (F : M → ({a : ℕ // 0 < a} →₀ ℕ) → ⨁ j, U j) :
    Set (descendantLoopModule co degM energy level) :=
  {x | positivePart (coefficientDegreePiece V co.weight) (coefficientFiltration V co.weight)
        (coefficientFiltration_antitone V co.weight) degM energy level x =
      dilatonShift co degM energy level one + universalDisplacement co degM energy level ∧
    ∀ (a : {a : ℕ // 0 < a}) (m : M) (μ : BulkIndex co.weight),
      scalarCoefficient (U := U) co degM energy m μ
        (residueAgainst B c hB co degM energy level a x) =
      coordinateLeftDerivative (fun b => (co.deg b : ℤ)) a (F m) (monomialExponents μ)}

end HodgeAtoms.FormalLoop
