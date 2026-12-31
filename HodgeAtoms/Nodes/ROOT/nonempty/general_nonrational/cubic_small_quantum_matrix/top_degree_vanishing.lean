module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».cubic_fourfold
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power
public import TauCeti.AlgebraicTopology.Cohomology.Manifold
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.complex_points.child1
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.projective_ambient
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.projective_ambient.ambient_comparison
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.projective_ambient_public.cubicHypersurface_isProjective
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle_public.cubicHypersurfaceInclusion_isClosedImmersion

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped MonoidalCategory

namespace HodgeAtoms

/-- For a smooth cubic fourfold `X` over `ℂ`, let `X(ℂ)` be its Euclidean complex-points carrier.
Its rational and complex singular cohomology vanish in every degree above eight. The powers
obtained from the existing rational hyperplane class and singular-cohomology cup product vanish
in `H^{2a}(X(ℂ), ℚ)` for every `a ≥ 5`. -/
@[blueprint "ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.top_degree_vanishing"]
theorem top_degree_vanishing
    (F : MvPolynomial (Fin 6) ℂ) (hF : F ≠ 0)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (hsmooth :
      («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).2) :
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
    letI : Smooth X.hom := hsmooth
    letI : IsClosedImmersion i.left := cubicHypersurfaceInclusion_isClosedImmersion F hF hhom
    let P := hyperplaneClass X i
    let power := (singularCohomologyCupPower (TopCat.of (ComplexPoint X)) P).1
    (∀ k : ℤ, 8 < k →
      IsZero ((TopCat.of (ComplexPoint X)).singularCohomology
        (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) k.toNat) ∧
      IsZero ((TopCat.of (ComplexPoint X)).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k.toNat)) ∧
    (∀ a : ℤ, 5 ≤ a → power a.toNat = 0) := by
  intro X i P power
  have hProjective : IsProjective X.hom :=
    cubicHypersurface_isProjective F hF hhom hsmooth
  have hDimension : SmoothOfRelativeDimension 4 X.hom :=
    (cubicFourfoldComplexPointsAnalyticBridge F hF hhom hsmooth).2.1
  have vanish : ∀ (K : Type) [Field K] (m : ℕ), 8 < m →
      IsZero ((TopCat.of (ComplexPoint X)).singularCohomology
        (ModuleCat.of K K) K (ModuleCat.of K K) m) := by
    intro K _ m hm
    have : ∀ V : ModuleCat.{0} K, HasProjectiveDimensionLE V 1 := fun V ↦ inferInstance
    exact TauCeti.isZero_singularCohomology_of_compactSpace
      (M := ComplexPoint X) (E := Fin 4 → ℂ) (ModuleCat.of K K) (ModuleCat.of K K)
      (n := 8) (by simp [Module.finrank_pi_fintype, Complex.finrank_real_complex]) hm
  refine ⟨fun k hk ↦ ⟨vanish ℚ _ (by omega), vanish ℂ _ (by omega)⟩, fun a ha ↦ ?_⟩
  have hzero := vanish ℚ (2 * a.toNat) (by omega)
  have := ModuleCat.subsingleton_of_isZero hzero
  exact Subsingleton.elim _ _

end HodgeAtoms
