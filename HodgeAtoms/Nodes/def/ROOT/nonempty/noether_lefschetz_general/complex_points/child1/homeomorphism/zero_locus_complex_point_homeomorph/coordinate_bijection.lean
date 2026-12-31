module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Projective
public import Hironaka.Algebra.Proj.BaseChange
public import TauCeti.LinearAlgebra.Projectivization.ZeroLocus
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.complex_points.child1.homeomorphism.zero_locus_complex_point_homeomorph.coordinate_bijection.forward_lift
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.complex_points.child1.homeomorphism.zero_locus_complex_point_homeomorph.coordinate_bijection.inverse_lift
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.complex_points.child1.homeomorphism.zero_locus_complex_point_homeomorph.coordinate_bijection.chart_injective
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle_public.cubicHypersurfaceInclusion

@[expose] public section
open AlgebraicGeometry CategoryTheory
attribute [local instance] MvPolynomial.gradedAlgebra

/-- The homogeneous coordinate map identifies the projective cubic zero set bijectively with the complex points of its graded quotient Proj, compatibly with their maps to the integral projective model. -/
@[blueprint "def.ROOT.nonempty.noether_lefschetz_general.complex_points.child1.homeomorphism.zero_locus_complex_point_homeomorph.coordinate_bijection"]
lemma cubicCoordinateBijection
    (F : MvPolynomial (Fin 6) ℂ) (hF : F ≠ 0)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3) :
    letI : TopologicalSpace (Projectivization ℂ (Fin 6 → ℂ)) :=
      TopologicalSpace.coinduced (Projectivization.mk' ℂ) inferInstance
    let X := ↥(TauCeti.complexProjectiveZeroLocus fun _ : Fin 1 => F)
    let Y := ComplexPoint ((«def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1)
    let a : ULift.{0, 0} ℤ →+* ℂ := (Int.castRingHom ℂ).comp ULift.ringEquiv.toRingHom
    ∃ ψ : X ≃ Y, ∀ (p : X) (v : Fin 6 → ℂ) (hv : v ≠ 0),
        Projectivization.mk ℂ v hv = p.1 →
        (ψ p).left ≫ HodgeAtoms.cubicHypersurfaceInclusion F hF hhom ≫
          @Proj.projMap (Fin 6) (ULift.{0, 0} ℤ) _ ℂ _ a.toAlgebra =
        ComplexProjectiveSpace.chartIntegralProj v hv := by
  classical
  -- Forward and inverse lifts are the child nodes; here we glue them into an equivalence.
  have hForward := cubicCoordinateForwardLift F hF hhom
  have hInverse := cubicCoordinateInverseLift F hF hhom
  -- `hForward p` gives `∃ q, ∀ v, ...`; choose `f p` via choice.
  choose f hf using hForward
  -- For the inverse, `hInverse q` gives `∃ p v hv, mk v = p.1 ∧ comp = chart`.
  have hInv : ∀ (q : ComplexPoint ((«def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1)),
      ∃ (p : ↥(TauCeti.complexProjectiveZeroLocus fun _ : Fin 1 => F)) (v : Fin 6 → ℂ) (hv : v ≠ 0),
        Projectivization.mk ℂ v hv = p.1 ∧
        q.left ≫ HodgeAtoms.cubicHypersurfaceInclusion F hF hhom ≫
          @Proj.projMap (Fin 6) (ULift.{0, 0} ℤ) _ ℂ _
            (((Int.castRingHom ℂ).comp ULift.ringEquiv.toRingHom).toAlgebra) =
        ComplexProjectiveSpace.chartIntegralProj v hv := hInverse
  choose g v hv hprop using hInv
  -- Define the equivalence.
  have hInj := cubicCoordinateChartInjective F hF hhom
  refine ⟨{ toFun := f, invFun := g, left_inv := ?_, right_inv := ?_ }, ?_⟩
  · -- `g (f p) = p`: both have same projective class.
    intro p
    have hf_rep := hf p p.1.rep p.1.rep_ne_zero (by rw [p.1.mk_rep])
    obtain ⟨hv'_eq, hcomp'⟩ := hprop (f p)
    -- `hv'_eq` : `mk (v (f p)) = (g (f p)).1`; `hcomp'` : `(f p).left ≫ ... = chart (v (f p))`.
    have hChartEq : ComplexProjectiveSpace.chartIntegralProj (v (f p)) (hv (f p)) =
        ComplexProjectiveSpace.chartIntegralProj p.1.rep p.1.rep_ne_zero :=
      hcomp'.symm.trans hf_rep
    have hmkEq : Projectivization.mk ℂ (v (f p)) (hv (f p)) = Projectivization.mk ℂ p.1.rep p.1.rep_ne_zero :=
      hInj.1 (v (f p)) p.1.rep (hv (f p)) p.1.rep_ne_zero hChartEq
    have : (g (f p)).1 = p.1 := by
      rw [← hv'_eq, hmkEq, p.1.mk_rep]
    have hEq : g (f p) = p := Subtype.ext this
    exact hEq
  · -- `f (g q) = q`: both have same integral chart point, hence same `q` by injectivity of `i ≫ projMap`.
    intro q
    obtain ⟨hv_eq, hcomp⟩ := hprop q
    have hpq : (f (g q)).left ≫ HodgeAtoms.cubicHypersurfaceInclusion F hF hhom ≫
        @Proj.projMap (Fin 6) (ULift.{0, 0} ℤ) _ ℂ _
          (((Int.castRingHom ℂ).comp ULift.ringEquiv.toRingHom).toAlgebra) =
        ComplexProjectiveSpace.chartIntegralProj (v q) (hv q) := hf (g q) (v q) (hv q) hv_eq
    have hEq : (f (g q)).left ≫ HodgeAtoms.cubicHypersurfaceInclusion F hF hhom ≫
        @Proj.projMap (Fin 6) (ULift.{0, 0} ℤ) _ ℂ _
          (((Int.castRingHom ℂ).comp ULift.ringEquiv.toRingHom).toAlgebra) =
        q.left ≫ HodgeAtoms.cubicHypersurfaceInclusion F hF hhom ≫
        @Proj.projMap (Fin 6) (ULift.{0, 0} ℤ) _ ℂ _
          (((Int.castRingHom ℂ).comp ULift.ringEquiv.toRingHom).toAlgebra) := by
      rw [hpq, hcomp]
    exact hInj.2 (f (g q)) q hEq
  · intro p v hv hv_eq
    exact hf p v hv hv_eq
