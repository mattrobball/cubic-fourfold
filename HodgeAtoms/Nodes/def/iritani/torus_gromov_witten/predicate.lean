module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.one_parameter
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value
import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.is_virtual_fundamental_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.action_on_closed_points
public import Mathlib.Algebra.Group.Equiv.Finite
public import Mathlib.AlgebraicTopology.SimplicialSet.HoFunctorMonoidal
public import Mathlib.CategoryTheory.MarkovCategory.Basic

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped MonObj

namespace HodgeAtoms

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T₂" => TauCeti.SplitTorus.groupScheme ℂ (ULift Bool)

/-- The algebraic action of a rank-two torus and the action of `(ℂˣ)²` on complex points agree. -/
def IsLoopTorusAction (V : SmoothProjectiveComplexVariety) [ModObj (T₂).X V.over]
    [MulAction (Bool → ℂˣ) (ComplexPoint V.over)] : Prop :=
  letI : MulAction (𝟙_ (Over S) ⟶ (T₂).X) (ComplexPoint V.over) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  ∀ (h : 𝟙_ (Over S) ⟶ (T₂).X) (x : ComplexPoint V.over),
    (fun i : Bool => TauCeti.SplitTorus.schemePointsMulEquiv (R := ℂ) (A := ℂ)
      (sigma := ULift.{0} Bool) (ClosedPointAction.baseIso.hom ≫ h) ⟨i⟩) • x = h • x

/-- A polynomial in the two equivariant parameters is the rank-two equivariant genus-zero primary
integral of a numerical class if, on every one-parameter subgroup `s ↦ (s^a, s^b)`, it specializes
to the rank-one equivariant integral of the restricted classes. -/
@[blueprint "is_torus_gromov_witten_value", no_expose]
def IsTorusGromovWittenValue (V : SmoothProjectiveComplexVariety) [ModObj (T₂).X V.over]
    [MulAction (Bool → ℂˣ) (ComplexPoint V.over)] [ContinuousSMul (Bool → ℂˣ) (ComplexPoint V.over)]
    (n : ℕ) (δ : effectiveNumericalCurveClasses V.structureMap)
    (v : Fin n → torusBorelCohomology Bool (ComplexPoint V.over)) (p : MvPolynomial Bool ℂ) : Prop :=
  ∀ a b : ℤ,
    letI : ModObj (TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))).X V.over :=
      Mod.scalarRestriction (loopTorusCocharacter a b).hom.hom V.over
    letI := loopCocharacterAction a b (ComplexPoint V.over)
    letI := loopCocharacterAction_continuousSMul a b (ComplexPoint V.over)
    IsGeometricBorelDescendantValue V n δ
      (fun i => torusBorelOneParameterRestriction a b (ComplexPoint V.over) (v i)) (fun _ => 0)
      (MvPolynomial.aeval (fun i : Bool => if i then Polynomial.C (a : ℂ) * Polynomial.X
        else Polynomial.C (b : ℂ) * Polynomial.X) p)

/-- The unfolding of `IsTorusGromovWittenValue`: a polynomial in the two equivariant parameters
is the rank-two equivariant genus-zero primary integral if and only if every one-parameter
specialization is the rank-one integral of the restricted classes. -/
theorem isTorusGromovWittenValue_iff (V : SmoothProjectiveComplexVariety) [ModObj (T₂).X V.over]
    [MulAction (Bool → ℂˣ) (ComplexPoint V.over)]
    [ContinuousSMul (Bool → ℂˣ) (ComplexPoint V.over)]
    (n : ℕ) (δ : effectiveNumericalCurveClasses V.structureMap)
    (v : Fin n → torusBorelCohomology Bool (ComplexPoint V.over)) (p : MvPolynomial Bool ℂ) :
    IsTorusGromovWittenValue V n δ v p ↔
      ∀ a b : ℤ,
        letI : ModObj (TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))).X V.over :=
          Mod.scalarRestriction (loopTorusCocharacter a b).hom.hom V.over
        letI := loopCocharacterAction a b (ComplexPoint V.over)
        letI := loopCocharacterAction_continuousSMul a b (ComplexPoint V.over)
        IsGeometricBorelDescendantValue V n δ
          (fun i => torusBorelOneParameterRestriction a b (ComplexPoint V.over) (v i)) (fun _ => 0)
          (MvPolynomial.aeval (fun i : Bool => if i then Polynomial.C (a : ℂ) * Polynomial.X
            else Polynomial.C (b : ℂ) * Polynomial.X) p) := by
  rfl

end HodgeAtoms
