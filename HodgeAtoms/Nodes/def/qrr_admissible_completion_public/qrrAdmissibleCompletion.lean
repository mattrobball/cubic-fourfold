module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».geometry.ample_invertible_sheaf
public import HodgeAtoms.Nodes.«def».qrr_admissible_completion
public import HodgeAtoms.Nodes.«def».qrr_admissible_completion.loop_module_public.loopPositive
public import HodgeAtoms.Nodes.«def».qrr_admissible_completion.loop_module_public.loopTopology
public import HodgeAtoms.Nodes.«def».qrr_admissible_completion_public.novikovDegree
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.AffineScheme
public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.Algebra.Homology.GrothendieckAbelian
public import Mathlib.Algebra.Homology.Monoidal
public import Mathlib.AlgebraicTopology.SimplicialCategory.SimplicialObject
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.CategoryTheory.Groupoid.Discrete
public import Mathlib.CategoryTheory.Groupoid.VertexGroup
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes
public import Mathlib.LinearAlgebra.DirectSum.Basis
public import Mathlib.RingTheory.Henselian
public import TauCeti.AlgebraicGeometry.Modules.GradedAlgebra.Sections
public import TauCeti.AlgebraicTopology.Cohomology.Basic
public import TauCeti.AlgebraicTopology.SimplicialSet.Homology.Basic
public import TauCeti.AlgebraicTopology.TopologicalSimplex
public import TauCeti.CategoryTheory.ObjectProperty.FullSubcategory
public import TauCeti.GroupTheory.Finiteness
public import TauCeti.RingTheory.Ideal.AssociatedGraded

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped DirectSum

namespace HodgeAtoms.QRR

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
  (effectiveNumericalCurveClasses energyOnEffectiveNumericalClasses)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring
  (actualNovikovGrading)



end HodgeAtoms.QRR

namespace HodgeAtoms

open QRR
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
  (effectiveNumericalCurveClasses energyOnEffectiveNumericalClasses)

/-- The QRR-admissible completion of a smooth projective complex variety `F` with an ample
invertible sheaf `𝒜`, for formal parameters `x_j` of degree `degx j` numbered by `pos` (`x_j` is
number `pos j + 1`): the coefficient ring `A_F`, the loop module `H_F`, its positive part, the
admissible inputs and the small coefficients. The first stage is the stage with index `0`. -/
@[blueprint "def.qrr_admissible_completion"]
def qrrAdmissibleCompletion (F : SmoothProjectiveComplexVariety)
    (𝒜 : TauCeti.AlgebraicGeometry.InvertibleSheaf F.over.left) (_h𝒜 : IsAmple F.over.left 𝒜)
    {J : Type} [LinearOrder J] (pos : J → ℕ) (_hpos : StrictMono pos) (degx : J → ℤ) :
    AdmissibleCompletion :=
  let degΓ := novikovDegree F
  let ω : effectiveNumericalCurveClasses F.over.hom → ℝ :=
    energyOnEffectiveNumericalClasses F.over.hom 𝒜
  let V : ℕ → Type := fun n => (TopCat.of (ComplexPoint F.over)).singularCohomology
    (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n
  { ring := coefficientRing degΓ ω degx pos
    ringDegree := DirectSum.summand ℂ
      (fun u : ℤ => ((polyQuotientData degΓ ω degx pos).quotientTower u).lim)
    ringTopology := coefficientRingTopology degΓ ω degx pos
    loop := ModuleCat.of _ (loop degΓ ω degx pos V)
    loopDegree := fun w => (loopDegree degΓ ω degx pos V w).toAddSubmonoid.comap
      (loop degΓ ω degx pos V).subtype.toAddMonoidHom
    loopTopology := loopTopology degΓ ω degx pos V
    loopPositive := loopPositive degΓ ω degx pos V
    admissibleInputs := {t | t ∈ loopPositive degΓ ω degx pos V ∧
      t.1 ∈ loopDegree degΓ ω degx pos V 2 ∧ t.1 0 = 0}
    small := {a | stageProjection degΓ ω degx pos 0 a = 0} }

end HodgeAtoms
