module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.cup_power
public import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class
public import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.RingTheory.Coalgebra.IsFrobenius
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.HopfAlgebra.Basic
import Oka.AlgebraicGeometry.ProjectiveSpace.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.analytic_manifold_orientation_fundamental_class_public.analytic_manifold_orientation_fundamental_class
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.smooth_form_type_pq.complex_form_bundle.underlying_real_tangent
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.projective_ambient
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.projective_ambient.ambient_comparison
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.projective_ambient_public.cubicHypersurface_isProjective
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle.integral
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle_public.cubicHypersurfaceInclusion_isClosedImmersion
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle_public.cubicHypersurface_smoothOfRelativeDimension_four

@[expose] public section

open CategoryTheory AlgebraicGeometry
open scoped Manifold ContDiff

namespace HodgeAtoms

/-- For a smooth cubic fourfold `X = V(F)`, every rational degree-four class whose image in complex
cohomology has type `(2,2)` is a rational multiple of the square of the hyperplane class. -/
@[blueprint "cubic_hodge_classes_in_hyperplane_square_line"]
noncomputable def cubicHodgeClassesInHyperplaneSquareLine
    (F : MvPolynomial (Fin 6) ℂ) (hF : F ≠ 0)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (hSmooth : («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).2) : Prop :=
  let Y := («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1
  letI : Smooth Y.hom := hSmooth
  letI : SmoothOfRelativeDimension 4 Y.hom :=
    cubicHypersurface_smoothOfRelativeDimension_four F hF hhom hSmooth
  letI : IsProjective Y.hom := cubicHypersurface_isProjective F hF hhom hSmooth
  letI : AlgebraicGeometry.IsIntegral Y.left := (cubicHypersurface_isIntegral F hF hhom hSmooth).1
  let M := ComplexPoint Y
  let Xtop := TopCat.of M
  let hgeo := analytic_manifold_orientation_fundamental_class 4 Y
  letI : CompactSpace M := hgeo.1.1
  letI : IsManifold 𝓘(ℂ, Fin 4 → ℂ) ω M := hgeo.1.2.2.2.2
  let realTan := underlyingRealTangent (E := Fin 4 → ℂ) 4 (by norm_num) M
  letI : IsManifold 𝓘(ℝ, Fin 4 → ℂ) ∞ M := realTan.property.1
  let HQ : ℕ → Type _ := fun k ↦
    ↥(Xtop.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) k)
  let HC : ℕ → Type _ := fun k ↦
    ↥(Xtop.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k)
  letI : ∀ k, Module ℚ (HC k) := fun k ↦ Module.compHom _ (algebraMap ℚ ℂ)
  let i : Y ⟶ (standardProjectiveO1 5).1 :=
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
  letI : IsClosedImmersion i.left := private_decl% (cubicHypersurfaceInclusion_isClosedImmersion F hF hhom)
  let P := hyperplaneClass Y i
  let pow : ∀ a : ℕ, HQ (a + a) := fun a ↦ Nat.two_mul a ▸ (singularCohomologyCupPower Xtop P).1 a
  let RQ := ModuleCat.restrictScalars.{0} (algebraMap ℚ ℂ)
  let j : ∀ n : ℕ, HQ n →ₗ[ℚ] HC n := fun n ↦
    (((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℚ) (ComplexShape.up ℕ) n).mapIso
        (HodgeAtoms.singularCochainULiftIso ℚ Xtop).1).inv ≫
      (HodgeAtoms.singularCoefficientChange (algebraMap ℚ ℂ) Xtop).1.2 n ≫
        RQ.map ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℂ) (ComplexShape.up ℕ) n).mapIso
          (HodgeAtoms.singularCochainULiftIso ℂ Xtop).1).hom).hom
  let hodge : ∀ a : ℕ, Submodule ℂ (HC (a + a)) :=
    fun a ↦ (deRhamClass (E := Fin 4 → ℂ) M).2 a a
  Submodule.comap (j (2 + 2)) ((hodge 2).restrictScalars ℚ) ≤ Submodule.span ℚ {pow 2}

end HodgeAtoms
