module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change
public import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change.ulift_comparison
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.sheaf_singular_comparison.integral_first_chern_class
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison
public import TauCeti.AlgebraicTopology.Cohomology.DegreeZero
public import TauCeti.AlgebraicTopology.Cohomology.GradedCommutativity
public import TauCeti.Logic.Function.Extend
public import Mathlib.RingTheory.GradedAlgebra.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.finite_model_projection_public.finiteModelProjectiveProjection
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.weight_one_chern_class.weight_one_line_bundle_public.weightOneLineBundle_holomorphic
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.BorelCohomologyRing
public import Mathlib.Algebra.Category.ModuleCat.Algebra
public import Mathlib.Algebra.Homology.GrothendieckAbelian
public import Mathlib.AlgebraicTopology.SimplicialCategory.SimplicialObject
public import Mathlib.CategoryTheory.Action.Basic
public import Mathlib.CategoryTheory.Groupoid.VertexGroup
public import Mathlib.CategoryTheory.Linear.FunctorCategory
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes
public import TauCeti.AlgebraicTopology.Singular.Cubical.Comparison.Models
public import TauCeti.CategoryTheory.Discrete.Basic

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory MvPolynomial
open scoped TensorProduct

namespace HodgeAtoms

section BorelCup



end BorelCup

section BorelRing

variable {R : Type} [CommRing R] (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]



end BorelRing

section BorelRingApplications

variable (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]


/-- The degree-2 equivariant parameter `λ ∈ H^2_T(Y; R)` obtained by taking the image in
`H^2(ℙ²; R)` of the integral first Chern class `c₁(O(1)) ∈ H^2(ℙ²; ℤ)` along `ℤ → R` and pulling
it back along `E_2 ×_T Y → ℙ²`. -/
def borelLambda (R : Type) [CommRing R] : BorelCohomologyRing Y R :=
  letI := ChartedSpace.secondCountable_of_sigmaCompact (Fin 2 → ℂ)
    (TauCeti.ComplexProjectiveSpace 2)
  letI := weightOneLineBundle_holomorphic 2
  let P2 : TopCat.{0} := TopCat.of (TauCeti.ComplexProjectiveSpace 2)
  let c1Z := (cochainModelComparison ℤ P2 2).hom
    (integralFirstChernClass 2 (TauCeti.ComplexProjectiveSpace 2) (weightOneLineBundle 2).Fiber)
  let c1ZLift := (HomologicalComplex.homologyMapIso (singularCochainULiftIso ℤ P2).1 2).inv.hom c1Z
  let c1RLift := ((singularCoefficientChange (Int.castRingHom R) P2).1.2 2).hom c1ZLift
  let c1R := (HomologicalComplex.homologyMapIso (singularCochainULiftIso R P2).1 2).hom.hom c1RLift
  DirectSum.of (fun k : ℕ => (borelCohomology (ModuleCat.of R R) Y k : Type)) 2
    ((TopCat.singularCohomologyMap (R := ModuleCat.of R R) (k := R) (M := ModuleCat.of R R)
      (TopCat.ofHom (finiteModelProjectiveProjection Y 2)) 2).hom c1R)









end BorelRingApplications

end HodgeAtoms
