module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».cubic_fourfold
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.quantum_product.numerical_primary_correlator
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.bidegree_top_intersection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_general_position
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_length_bezout
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count
import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_zero_scheme
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.projective_ambient
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.projective_ambient.ambient_comparison
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.projective_ambient_public.cubicHypersurface_isProjective
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle.integral
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle_public.cubicHypersurfaceInclusion_isClosedImmersion
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle_public.cubicHypersurface_smoothOfRelativeDimension_four
public import Mathlib.Algebra.Category.CoalgCat.ComonEquivalence
public import Mathlib.Algebra.Group.Action.Sigma
public import Mathlib.Algebra.Group.Action.Sum
public import Mathlib.Algebra.MonoidAlgebra.Grading
public import Mathlib.Analysis.InnerProductSpace.Reproducing
public import Mathlib.CategoryTheory.Sigma.Basic
public import Mathlib.Data.Finsupp.Encodable
public import Mathlib.Data.Finsupp.Pointwise
public import Mathlib.Data.Sigma.Interval
public import Mathlib.Data.Sum.Interval
public import Mathlib.LinearAlgebra.Matrix.CharP
public import Mathlib.RepresentationTheory.Maschke
public import Mathlib.RingTheory.Artinian.Instances
public import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
public import Mathlib.RingTheory.SimpleModule.WedderburnArtin
public import Mathlib.RingTheory.SimpleRing.Matrix
public import Mathlib.Topology.UniformSpace.Matrix
public import TauCeti.AlgebraicGeometry.IdealSheaf.Over

@[expose] public section

open CategoryTheory AlgebraicGeometry
open scoped DirectSum

namespace HodgeAtoms

/-- Let `X ⊂ P⁵_ℂ` be the smooth cubic fourfold cut out by `F`, with complex hyperplane class `P`,
and let `ℓ` be its numerical curve class of degree one (the image of `1` under the additive
identification of the effective numerical classes with `ℕ`). For `(a,b) = (3,1)` or `(2,2)`, a
general pair of matrices `(M,N)` (outside the zero set of a nonzero polynomial in their entries)
has linearly independent rows taken together, so spans disjoint linear subspaces `A ≅ P^a` and
`B ≅ P^b` of `P⁵`. For such a pair the common zero scheme `Z ⊂ A × B` of the four coefficients of
`F(sx+ty)` is finite, its length is the numerical two-point invariant
`⟨P^(5-a), P^(5-b)⟩_{0,2,ℓ}`, and its length is the top intersection number on `A × B` of the
divisors of bidegrees `(3,0)`, `(2,1)`, `(1,2)`, `(0,3)`. -/
@[blueprint "ROOT.nonempty.general_nonrational.line_counts.incidence_nonnegative"]
theorem incidence_nonnegative
    (F : MvPolynomial (Fin 6) ℂ) (hF : F ≠ 0)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (hSmooth : AlgebraicGeometry.Smooth
      («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1.hom) :
    let Y := («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1
    letI : AlgebraicGeometry.Smooth Y.hom := hSmooth
    letI : AlgebraicGeometry.SmoothOfRelativeDimension 4 Y.hom :=
      cubicHypersurface_smoothOfRelativeDimension_four F hF hhom hSmooth
    letI : IsProjective Y.hom :=
      cubicHypersurface_isProjective F hF hhom hSmooth
    letI : AlgebraicGeometry.IsIntegral Y.left :=
      (cubicHypersurface_isIntegral F hF hhom hSmooth).1
    let V : SmoothProjectiveComplexVariety :=
      { scheme := Y.left
        isIntegral := inferInstanceAs (AlgebraicGeometry.IsIntegral Y.left)
        structureMap := Y.hom
        smooth := inferInstanceAs (AlgebraicGeometry.Smooth Y.hom)
        projective := inferInstanceAs (IsProjective Y.hom) }
    let T := TopCat.of (AlgebraicGeometry.ComplexPoint Y)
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
    letI : AlgebraicGeometry.IsClosedImmersion i.left :=
      cubicHypersurfaceInclusion_isClosedImmersion F hF hhom
    let HQ : ℕ → Type _ := fun k ↦
      ↥(T.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) k)
    let HC : ℕ → Type _ := fun k ↦
      ↥(T.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k)
    letI : ∀ k, Module ℚ (HC k) := fun k ↦ Module.compHom _ (algebraMap ℚ ℂ)
    let P : HC 2 :=
      (((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℚ) (ComplexShape.up ℕ) 2).mapIso
          (HodgeAtoms.singularCochainULiftIso ℚ T).1).inv ≫
        (HodgeAtoms.singularCoefficientChange (algebraMap ℚ ℂ) T).1.2 2 ≫
          (ModuleCat.restrictScalars.{0} (algebraMap ℚ ℂ)).map
            ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℂ) (ComplexShape.up ℕ) 2).mapIso
              (HodgeAtoms.singularCochainULiftIso ℂ T).1).hom).hom
        (hyperplaneClass Y i : HQ 2)
    let γ : ℕ → ⨁ r : ℕ, ↥(T.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r) :=
      fun c ↦ DirectSum.lof ℂ ℕ _ (2 * c) ((HodgeAtoms.singularCohomologyCupPower T P).1 c)
    letI : IsProjective («def.cubic_fourfold» F hF hhom hSmooth).2.1.hom :=
      cubicHypersurface_isProjective F hF hhom hSmooth
    ∀ (e : Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.effectiveNumericalCurveClasses
        («def.cubic_fourfold» F hF hhom hSmooth).2.1.hom ≃+ ℕ) (a b : ℕ), (hab : (a = 3 ∧ b = 1) ∨ (a = 2 ∧ b = 2)) →
      ∃ D : MvPolynomial ((Fin (a + 1) × Fin 6) ⊕ (Fin (b + 1) × Fin 6)) ℂ, D ≠ 0 ∧
        ∀ (M : Matrix (Fin (a + 1)) (Fin 6) ℂ) (N : Matrix (Fin (b + 1)) (Fin 6) ℂ),
          MvPolynomial.eval (Sum.elim (fun p ↦ M p.1 p.2) (fun p ↦ N p.1 p.2)) D ≠ 0 →
          LinearIndependent ℂ (Sum.elim M.row N.row) ∧
          Finite (incidenceZeroIdeal a b F hhom M N).subscheme ∧
          ((incidenceZeroLength a b F hhom M N : ℤ) : ℂ) =
            HodgeAtoms.numericalPrimaryCorrelator V 2 (e.symm 1) ![γ (5 - a), γ (5 - b)] ∧
          incidenceZeroLength a b F hhom M N = bidegreeTopIntersection a b (by rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl) := by
  intro Y V T i HQ HC P γ e a b hab
  have hab4 : a + b = 4 := by rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  obtain ⟨D1, hD1, h1⟩ := incidence_general_position F hF hhom hSmooth a b hab4
  obtain ⟨D2, hD2, h2⟩ := incidence_correlator_count F hF hhom hSmooth e a b hab4
  refine ⟨D1 * D2, mul_ne_zero hD1 hD2, fun M N hMN => ?_⟩
  rw [map_mul] at hMN
  obtain ⟨hli, hfin, hred⟩ := h1 M N (left_ne_zero_of_mul hMN)
  obtain ⟨_, _, hc⟩ := h2 M N (right_ne_zero_of_mul hMN)
  obtain ⟨hl1, hl2⟩ := incidence_length_bezout a b hab4 F hhom M N hfin
  refine ⟨hli, hfin, ?_, hl1⟩
  rw [hl2 hred]
  exact hc

end HodgeAtoms
