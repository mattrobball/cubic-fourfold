module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.localized_pairing
public import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_realization
public import HodgeAtoms.Nodes.def.iritani.master_equivariant_target_public.masterTarget_action_coordinates
import HodgeAtoms.Nodes.change.geometric_borel_zero_product
import HodgeAtoms.Nodes.change.geometricBorelDescendantCorrelator
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.stage_transfer_pairing
import HodgeAtoms.Nodes.«def».iritani.rational_bulk_lattice_inclusion.api

public noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped MonObj TensorProduct

namespace HodgeAtoms

set_option quotPrecheck false
set_option linter.style.haveILetI false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "P" => MvPolynomial Bool ℂ
local notation "A" => HomogeneousParameterLocalization ℂ
local notation "Zc[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "Blc[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "W[" X "," I "]" => masterEquivariantTarget X I
local notation "F[" X "," I "]" => ComplexPoint (W[X, I]).over
local notation "L[" X "," I "]" => LocalizedBorelLoopCohomology F[X, I] ℂ

variable (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
  [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
  (r : ℕ) (hr : 2 ≤ r)
  (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
    (m : ℕ∞) = Order.coheight z ∧
    ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
  (g : degenerationGeometry X.over I
    ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)

/-- Pairing against the polynomial loop `1` turns the product into the argument: on the
localized Borel loop cohomology of the master blowup, `Q u v = Q (u * v) 1`. Both sides of the
constants hypothesis of `masterLocalizedSeidelKernel_inverse_iff` depend only on the product of
the two insertions. -/
theorem masterLocalizedPairing_mul_one :
    letI := masterTargetModObj g
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    letI : MulAction ℂˣ (ComplexPoint X.over) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X.over))
    letI : ContinuousSMul ℂˣ (ComplexPoint X.over) :=
      trivialTorusAction_continuousSMul (ComplexPoint X.over)
    letI : MulAction ℂˣ (ComplexPoint Zc[X.over, I]) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Zc[X.over, I]))
    letI : ContinuousSMul ℂˣ (ComplexPoint Zc[X.over, I]) :=
      trivialTorusAction_continuousSMul (ComplexPoint Zc[X.over, I])
    letI : MulAction ℂˣ (ComplexPoint Blc[X.over, I]) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Blc[X.over, I]))
    letI : ContinuousSMul ℂˣ (ComplexPoint Blc[X.over, I]) :=
      trivialTorusAction_continuousSMul (ComplexPoint Blc[X.over, I])
    ∀ u v : L[X, I],
      masterLocalizedPairing X I r hr hcodim g u v =
        masterLocalizedPairing X I r hr hcodim g (u * v)
          (borelLoopToRational F[X, I] (Polynomial.C 1)) := by
  letI := masterTargetModObj g
  letI := masterTargetMulAction g
  letI := masterTarget_continuousSMul g
  letI : MulAction ℂˣ (ComplexPoint X.over) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X.over))
  letI : ContinuousSMul ℂˣ (ComplexPoint X.over) :=
    trivialTorusAction_continuousSMul (ComplexPoint X.over)
  letI : MulAction ℂˣ (ComplexPoint Zc[X.over, I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Zc[X.over, I]))
  letI : ContinuousSMul ℂˣ (ComplexPoint Zc[X.over, I]) :=
    trivialTorusAction_continuousSMul (ComplexPoint Zc[X.over, I])
  letI : MulAction ℂˣ (ComplexPoint Blc[X.over, I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Blc[X.over, I]))
  letI : ContinuousSMul ℂˣ (ComplexPoint Blc[X.over, I]) :=
    trivialTorusAction_continuousSMul (ComplexPoint Blc[X.over, I])
  intro u v
  have hw : (masterBorelRestrictionHom X.over I g)
      (borelLoopToRational F[X, I] (Polynomial.C 1)) = 1 := by
    have h1 : (borelLoopToRational F[X, I] (Polynomial.C 1) : L[X, I]) = 1 := by
      rw [borelLoopToRational_apply, Polynomial.C_1]
      exact Algebra.TensorProduct.one_def.symm
    rw [h1]
    let res := masterBorelRestrictionHom X.over I g
    exact res.map_one
  have hres : (masterBorelRestrictionHom X.over I g) (u * v) =
      (masterBorelRestrictionHom X.over I g) u * (masterBorelRestrictionHom X.over I g) v := by
    let res := masterBorelRestrictionHom X.over I g
    exact res.map_mul u v
  rw [masterLocalizedPairing_apply, masterLocalizedPairing_apply, hres, hw]
  simp only [Prod.fst_mul, Prod.snd_mul, Prod.fst_one, Prod.snd_one, mul_one]

/-- The geometric Borel pairing with the unit depends on the product of the insertions alone:
`(geometricBorelFundamentalSolutionRealization ...).2.choose a b = ....2.choose (a * b) 1`.
Both sides are the polynomial of the degree-zero three-point class with insertions
`a, b, 1`; in class zero the descendant value depends on the insertions and their ordered
product only. -/
theorem geometricBorelFundamentalSolutionRealization_choose_mul_unit :
    letI := masterTargetModObj g
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    ∀ a b : BorelCohomologyRing F[X, I] ℂ,
      (geometricBorelFundamentalSolutionRealization W[X, I]
          (masterTarget_action_coordinates g)).2.choose a b =
        (geometricBorelFundamentalSolutionRealization W[X, I]
          (masterTarget_action_coordinates g)).2.choose (a * b) 1 := by
  letI := masterTargetModObj g
  letI := masterTargetMulAction g
  letI := masterTarget_continuousSMul g
  intro a b
  obtain ⟨hP, -⟩ := (geometricBorelFundamentalSolutionRealization W[X, I]
    (masterTarget_action_coordinates g)).2.choose_spec.choose_spec
  have hswap : IsGeometricBorelDescendantValue W[X, I] 3 0 ![a * b, 1, 1] (fun _ => 0)
      ((geometricBorelFundamentalSolutionRealization W[X, I]
        (masterTarget_action_coordinates g)).2.choose a b) := by
    refine IsGeometricBorelDescendantValue.zero_product W[X, I] ![a, b, 1] ![a * b, 1, 1]
      (fun _ => 0) _ (hP a b) ?_
    show (a :: b :: 1 :: []).prod = ((a * b) :: 1 :: 1 :: []).prod
    simp [List.prod_cons]
  have huniq := geometricBorelDescendantValue_unique W[X, I] borelLambda_aeval_punit_injective
    3 0 ![a * b, 1, 1] (fun _ => 0)
    ((geometricBorelFundamentalSolutionRealization W[X, I]
      (masterTarget_action_coordinates g)).2.choose (a * b) 1)
    ((geometricBorelFundamentalSolutionRealization W[X, I]
      (masterTarget_action_coordinates g)).2.choose a b)
    (hP (a * b) 1) hswap
  exact huniq.symm

/-- Reduction of the constants hypothesis of `masterLocalizedSeidelKernel_inverse_iff` to the
unit insertion: if the hypothesis holds for the second argument `1`, it holds for every pair
of constants. This is step (a) of the plan for `masterLocalizedPairing_constants`: both sides
are polynomial-bilinear, and each depends on the product `a * b` only. -/
theorem masterLocalizedPairing_constants_of_forall_unit :
    letI := masterTargetModObj g
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    letI : MulAction ℂˣ (ComplexPoint X.over) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X.over))
    letI : ContinuousSMul ℂˣ (ComplexPoint X.over) :=
      trivialTorusAction_continuousSMul (ComplexPoint X.over)
    letI : MulAction ℂˣ (ComplexPoint Zc[X.over, I]) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Zc[X.over, I]))
    letI : ContinuousSMul ℂˣ (ComplexPoint Zc[X.over, I]) :=
      trivialTorusAction_continuousSMul (ComplexPoint Zc[X.over, I])
    letI : MulAction ℂˣ (ComplexPoint Blc[X.over, I]) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Blc[X.over, I]))
    letI : ContinuousSMul ℂˣ (ComplexPoint Blc[X.over, I]) :=
      trivialTorusAction_continuousSMul (ComplexPoint Blc[X.over, I])
    (∀ c : BorelCohomologyRing F[X, I] ℂ,
      masterLocalizedPairing X I r hr hcodim g
          (borelLoopToRational F[X, I] (Polynomial.C c))
          (borelLoopToRational F[X, I] (Polynomial.C 1)) =
        algebraMap P A (Polynomial.aeval (R := ℂ) (MvPolynomial.X true)
          ((geometricBorelFundamentalSolutionRealization W[X, I]
            (masterTarget_action_coordinates g)).2.choose c 1))) →
    ∀ a b : BorelCohomologyRing F[X, I] ℂ,
      masterLocalizedPairing X I r hr hcodim g
          (borelLoopToRational F[X, I] (Polynomial.C a))
          (borelLoopToRational F[X, I] (Polynomial.C b)) =
        algebraMap P A (Polynomial.aeval (R := ℂ) (MvPolynomial.X true)
          ((geometricBorelFundamentalSolutionRealization W[X, I]
            (masterTarget_action_coordinates g)).2.choose a b)) := by
  letI := masterTargetModObj g
  letI := masterTargetMulAction g
  letI := masterTarget_continuousSMul g
  letI : MulAction ℂˣ (ComplexPoint X.over) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X.over))
  letI : ContinuousSMul ℂˣ (ComplexPoint X.over) :=
    trivialTorusAction_continuousSMul (ComplexPoint X.over)
  letI : MulAction ℂˣ (ComplexPoint Zc[X.over, I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Zc[X.over, I]))
  letI : ContinuousSMul ℂˣ (ComplexPoint Zc[X.over, I]) :=
    trivialTorusAction_continuousSMul (ComplexPoint Zc[X.over, I])
  letI : MulAction ℂˣ (ComplexPoint Blc[X.over, I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Blc[X.over, I]))
  letI : ContinuousSMul ℂˣ (ComplexPoint Blc[X.over, I]) :=
    trivialTorusAction_continuousSMul (ComplexPoint Blc[X.over, I])
  intro h a b
  rw [masterLocalizedPairing_mul_one X I r hr hcodim g,
    ← borelLoopToRational_mul F[X, I] (Polynomial.C a) (Polynomial.C b),
    ← Polynomial.C_mul]
  rw [h (a * b), geometricBorelFundamentalSolutionRealization_choose_mul_unit X I g a b]

end HodgeAtoms
