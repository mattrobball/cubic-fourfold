module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».cubic_fourfold
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold
public import HodgeConjecture.Lemmas.LinearAlgebra.HodgeStructure
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_classes.pure_structure_public.pureHodgeStructureDegree
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.projective_ambient
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.projective_ambient.ambient_comparison
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle.integral
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle_public.cubicHypersurfaceInclusion_isClosedImmersion
public import Mathlib.LinearAlgebra.DirectSum.Finite
public import TauCeti.Topology.Separation.Sigma

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped Manifold ContDiff

namespace HodgeAtoms

/-- For a smooth cubic fourfold `X ⊂ ℙ⁵_ℂ` (a smooth projective fourfold over `ℂ`) with
hyperplane class `P ∈ H²(X, ℚ)`, `X` is Noether–Lefschetz general if for every `a ≤ 4` the
rational Hodge classes `H^{2a}(X, ℚ) ∩ H^{a,a}(X, ℂ)` (the rational classes whose image under
the coefficient map lands in the `(a,a)` Hodge component) equal `ℚ · Pᵃ`. -/
@[blueprint "def.ROOT.nonempty.noether_lefschetz_general"]
noncomputable def noetherLefschetzGeneral
    (F : MvPolynomial (Fin 6) ℂ) (hF : F ≠ 0)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (hsmooth : («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).2)
    [SmoothOfRelativeDimension 4 ((«def.cubic_fourfold» F hF hhom hsmooth).2.1).hom] :
    Prop :=
  let X := («def.cubic_fourfold» F hF hhom hsmooth).2.1
  let i : X ⟶ (standardProjectiveO1 5).1 :=
    Over.homMk (cubicHypersurfaceInclusion F hF hhom) (by
      let h := cubicAmbientProjectiveSpaceComparison
      have hi := cubicHypersurfaceStructureMapFactorization F hF hhom
        (Classical.choose h) (Classical.choose_spec h)
      rw [Classical.choose_spec h] at hi
      letI : GradedRing (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) :=
        MvPolynomial.gradedAlgebra
      rw [show (standardProjectiveO1 5).1.hom =
        Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) ≫
          Spec.map (CommRingCat.ofHom
            (algebraMap ℂ (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 0))) from by
        change Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) = _
        rw [Proj.toSpecCoeff_def]]
      exact hi)
  letI : AlgebraicGeometry.Smooth X.hom := hsmooth
  letI : AlgebraicGeometry.IsClosedImmersion i.left :=
    cubicHypersurfaceInclusion_isClosedImmersion F hF hhom
  let P := HodgeAtoms.hyperplaneClass X i
  let power := (HodgeAtoms.singularCohomologyCupPower (TopCat.of (ComplexPoint X)) P).1
  let XT := TopCat.of (ComplexPoint X)
  let unlift (K : Type) [Field K] (m : ℕ) :
      (TopCat.singularCohomology (ModuleCat.of K (ULift.{0} K)) K
        (ModuleCat.of K (ULift.{0} K)) XT m) ≅
      (TopCat.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) XT m) :=
    (HomologicalComplex.homologyFunctor (ModuleCat K) (ComplexShape.up ℕ) m).mapIso
      (singularCochainULiftIso K XT).1
  letI : AlgebraicGeometry.IsIntegral X.left :=
    (cubicHypersurface_isIntegral F hF hhom hsmooth).1
  letI : IsProjective X.hom :=
    (cubicHypersurface_isIntegral F hF hhom hsmooth).2.2
  let Y : SmoothProjectiveComplexVariety := ⟨X.left, X.hom⟩
  let T := TopCat.of Y.analyticPoint
  let HQU : ℕ → Type := fun n ↦
    (TauCeti.singularCohomologyFunctor (ModuleCat.of ℚ (ULift.{0} ℚ)) ℚ
      (ModuleCat.of ℚ (ULift.{0} ℚ)) n).obj (Opposite.op T)
  let pure : ∀ p : ℕ, HodgeStructure.Pure (HQU (2 * p)) (2 * p) := fun p ↦
    (pureHodgeStructureDegree Y p)
  let Hdg : ∀ p : ℕ, Submodule ℚ (HQU (2 * p)) := fun p ↦
    HodgeStructure.Pure.hodgeClasses p (pure p)
  let powerU : ∀ a : ℕ, HQU (2 * a) := fun a ↦ by
    have h := (unlift ℚ (2 * a)).inv (power a)
    exact h
  ∀ a : ℕ, a ≤ 4 →
    Hdg a = Submodule.span ℚ {powerU a}

end HodgeAtoms
