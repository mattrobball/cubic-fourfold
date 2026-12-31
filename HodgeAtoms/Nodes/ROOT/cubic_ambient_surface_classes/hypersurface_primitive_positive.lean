module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.cubic_ambient_surface_classes.intersection_function
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.complexify
public import Other.AlgebraicGeometry.ComplexPoint.SmoothConnected
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff

import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change.injective
import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.hodge_riemann_positive.primitive_hodge_riemann

import HodgeAtoms.Nodes.ROOT.cubic_ambient_surface_classes.hypersurface_primitive_positive.complex_pairing
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.constant_dimension_rational_chern
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.serre_core_chern_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.complexify.api
import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.square_in_hodge.complex_coefficient_cup
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.api.hyperplaneClass_eq_rationalAlgebraicLineBundleFirstChernClass
import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change.tower
import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change.cup_compatibility
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.serre_core_chern_class.complex_chart_coordinate
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.projective_ambient_public.cubicHypersurface_isProjective
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle.integral
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle_public.cubicHypersurface_smoothOfRelativeDimension_four
public import TauCeti.Topology.Algebra.MvPolynomial.HomogeneousSubmodule

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory
open scoped Manifold ContDiff

namespace HodgeAtoms

attribute [local instance 2000] ModuleCat.Algebra.instLinear

/-- The real primitive Hodge–Riemann inequality on a smooth cubic hypersurface,
expressed using its rational cup-integral pairing and canonical hyperplane square. -/
@[blueprint "cubic_hypersurface_rational_primitive_positive"]
theorem cubicHypersurface_rationalPrimitivePositive
    (F : MvPolynomial (Fin 6) ℂ) (hF : F ≠ 0)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (hsmooth : («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).2) :
    let Y := («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1
    letI : Smooth Y.hom := hsmooth
    letI : SmoothOfRelativeDimension 4 Y.hom :=
      cubicHypersurface_smoothOfRelativeDimension_four F hF hhom hsmooth
    letI : IsProjective Y.hom := cubicHypersurface_isProjective F hF hhom hsmooth
    letI : AlgebraicGeometry.IsIntegral Y.left := (cubicHypersurface_isIntegral F hF hhom hsmooth).1
    letI : IsManifold 𝓘(ℝ, Fin 4 → ℂ) ∞ (ComplexPoint Y) :=
      IsManifold.restrictScalars_of_ne_zero ∞ (m := ω) (by norm_num) inferInstance
    let T := TopCat.of (ComplexPoint Y)
    ∀ (i : Y ⟶ (standardProjectiveO1 5).1) [IsClosedImmersion i.left],
      i.left = cubicHypersurfaceInclusion F hF hhom →
      let hs := (singularCohomologyCupPower T (hyperplaneClass Y i)).1 2
      ∀ v, rationalToComplexCohomology T 4 v ∈
          (deRhamClass (E := Fin 4 → ℂ) (ComplexPoint Y)).2 2 2 →
        fourfoldIntersection Y v hs = 0 → v ≠ 0 → 0 < fourfoldIntersection Y v v := by
  intro Y T i _ hi hs v hv hprim hne
  let : Smooth Y.hom := hsmooth
  let : SmoothOfRelativeDimension 4 Y.hom :=
    cubicHypersurface_smoothOfRelativeDimension_four F hF hhom hsmooth
  let : IsProjective Y.hom := cubicHypersurface_isProjective F hF hhom hsmooth
  let : AlgebraicGeometry.IsIntegral Y.left := (cubicHypersurface_isIntegral F hF hhom hsmooth).1
  let : QuasiSeparatedSpace Y.left := quasiSeparatedSpace_of_quasiSeparated Y.hom
  let : SecondCountableTopology (ComplexPoint Y) :=
    ChartedSpace.secondCountable_of_sigmaCompact (Fin 4 → ℂ) (ComplexPoint Y)
  let EU := fun (k : Type) [CommRing k] (n : ℕ) =>
    (HomologicalComplex.homologyFunctor (ModuleCat k) (ComplexShape.up ℕ) n).mapIso
      (singularCochainULiftIso k T).1
  let coeff := fun {k k' : Type} [CommRing k] [CommRing k'] (f : k →+* k') (n : ℕ) a =>
    (EU k' n).hom.hom (((singularCoefficientChange f T).1.2 n).hom ((EU k n).inv.hom a))
  let toReal := coeff (algebraMap ℚ ℝ) 4
  let toComplex := coeff (algebraMap ℝ ℂ) 4
  have toReal_injective : Function.Injective toReal :=
    ((ModuleCat.mono_iff_injective (EU ℝ 4).hom).mp inferInstance).comp
      ((singularCoefficientChange_injective (algebraMap ℚ ℝ) (algebraMap ℚ ℝ).injective T 4).comp
        ((ModuleCat.mono_iff_injective (EU ℚ 4).inv).mp inferInstance))
  have toReal_zero : toReal 0 = 0 := by
    dsimp only [toReal, coeff]
    rw [map_zero, map_zero]
    exact map_zero (EU ℝ 4).hom.hom
  have hne_real : toReal v ≠ 0 := by
    rw [← toReal_zero]
    exact fun eq => hne (toReal_injective eq)
  have hcomp : ∀ {k : Type} [CommRing k] (f : k →+* ℝ) a,
      toComplex (coeff f 4 a) = coeff ((algebraMap ℝ ℂ).comp f) 4 a := by
    intro k _ f a
    have hinv (z) : (EU ℝ 4).inv.hom ((EU ℝ 4).hom.hom z) = z :=
      ConcreteCategory.congr_hom (EU ℝ 4).hom_inv_id z
    let z := (EU k 4).inv.hom a
    let g := (singularCoefficientChange (algebraMap ℝ ℂ) T).1.2 4
    exact (congrArg (fun y => (EU ℂ 4).hom.hom (g.hom y))
      (hinv (((singularCoefficientChange f T).1.2 4).hom z))).trans
      (congrArg (EU ℂ 4).hom.hom (singularCoefficientChange_tower T 4 f (algebraMap ℝ ℂ) z))
  have hQC (a) : toComplex (toReal a) = rationalToComplexCohomology T 4 a := by
    dsimp only [toReal]
    rw [hcomp, rationalToComplexCohomology_apply]
    have hcast : (algebraMap ℝ ℂ).comp (algebraMap ℚ ℝ) = algebraMap ℚ ℂ :=
      IsScalarTower.algebraMap_eq ℚ ℝ ℂ |>.symm
    rw [hcast]
    rfl
  let B := hyperplaneCycleClass F hF hhom hsmooth
  let L := Classical.choose B
  have hL := (Classical.choose_spec B).1
  let := hL
  let hZ := (cochainModelComparison ℤ T 2).hom
    (integralFirstChernClass 4 (ComplexPoint Y) L.Fiber)
  have hh : hyperplaneClass Y i = (integralCoefficientMap T 2).hom hZ := by
    have hchern := serreCore_integralFirstChernClass F hF hhom hsmooth i hi L hL
      (Classical.choose_spec B).2.1 (by
        simpa [L, complexChartCoordinate_eq_mk] using (Classical.choose_spec B).2.2.1)
    have hsep : Y.left.IsSeparated := by
      rw [Scheme.isSeparated_iff, ← Limits.terminal.comp_from Y.hom]
      infer_instance
    exact (hyperplaneClass_eq_rationalAlgebraicLineBundleFirstChernClass Y i).trans
      ((rationalFirstChern_eq_of_constantDimension Y 4 hsep _).trans
        (congrArg (fun x => (integralCoefficientMap T 2).hom ((cochainModelComparison ℤ T 2).hom x))
          hchern.symm))
  let cup22 := fun (k : Type) [CommRing k] => T.singularCup k
    (λ_ (ModuleCat.of k k)).inv (λ_ (ModuleCat.of k k)).hom 2 2 4 rfl
  let hSquareZ := cup22 ℤ hZ hZ
  have hsC : toComplex (coeff (Int.castRingHom ℝ) 4 hSquareZ) =
      rationalToComplexCohomology T 4 hs := by
    have hcast : (algebraMap ℝ ℂ).comp (Int.castRingHom ℝ) = Int.castRingHom ℂ := by
      ext n
      simp
    rw [hcomp, hcast]
    have hsQ : hs = cup22 ℚ (hyperplaneClass Y i) (hyperplaneClass Y i) := by
      let H : ℕ → Type :=
        fun n => T.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) n
      apply DirectSum.of_injective (β := H) 4
      change DirectSum.of H 4 ((singularCohomologyCupPower T (hyperplaneClass Y i)).1 2) = _
      rw [(singularCohomologyCupPower T (hyperplaneClass Y i)).2.2.2.1 2]
      have hmul := (singularCohomologyCupAlgebra T ℚ).1 2 2
        (hyperplaneClass Y i) (hyperplaneClass Y i)
      exact (pow_two _).trans hmul
    have hhC : rationalToComplexCohomology T 2 (hyperplaneClass Y i) =
        coeff (Int.castRingHom ℂ) 2 hZ := by
      rw [hh]
      exact (rationalToComplexCohomology_apply T 2 ((integralCoefficientMap T 2).hom hZ)).trans
        ((complexCoefficientCupMultiplicative T).1 2 hZ)
    have hcupZ : coeff (Int.castRingHom ℂ) 4 hSquareZ =
        cup22 ℂ (coeff (Int.castRingHom ℂ) 2 hZ) (coeff (Int.castRingHom ℂ) 2 hZ) :=
      singularCoefficientChange_cup T (Int.castRingHom ℂ) 2 2 hZ hZ
    have hcupQ : rationalToComplexCohomology T 4 hs =
        cup22 ℂ (rationalToComplexCohomology T 2 (hyperplaneClass Y i))
          (rationalToComplexCohomology T 2 (hyperplaneClass Y i)) := by
      simp only [hsQ, rationalToComplexCohomology_apply]
      exact (complexCoefficientCupMultiplicative T).2.2.1 2 2
        (hyperplaneClass Y i) (hyperplaneClass Y i)
    rw [hcupZ, hcupQ, hhC]
  let q := (Classical.choose (ExistsUnique.exists
    (intersectionPairingExists F hF hhom hsmooth))).2
  have hq := Classical.choose_spec (ExistsUnique.exists
    (intersectionPairingExists F hF hhom hsmooth))
  have hpair (a) (b) : q (toReal a) (toReal b) = (fourfoldIntersection Y a b : ℝ) := by
    apply Complex.ofReal_injective
    refine (hq.2 (toReal a) (toReal b)).trans ((hq.1 _ _).trans ?_)
    change (T.singularKronecker ℂ 8
      (T.singularCup ℂ (λ_ (ModuleCat.of ℂ ℂ)).inv (λ_ (ModuleCat.of ℂ ℂ)).hom 4 4 8 rfl
        (toComplex (toReal a)) (toComplex (toReal b)))).hom _ = _
    rw [hQC, hQC]
    simpa only [Complex.ofReal_ratCast] using fourfoldIntersection_complexPairing Y a b
  have hpos : 0 < q (toReal v) (toReal v) := by
    refine primitive_hodge_riemann F hF hhom hsmooth (toReal v) ?_ hne_real
    constructor
    · change toComplex (toReal v) ∈ _
      rwa [hQC]
    · apply Complex.ofReal_injective
      simp only [Complex.ofReal_zero]
      refine (hq.2 (toReal v) _).trans ((hq.1 _ _).trans ?_)
      change (T.singularKronecker ℂ 8
        (T.singularCup ℂ (λ_ (ModuleCat.of ℂ ℂ)).inv (λ_ (ModuleCat.of ℂ ℂ)).hom 4 4 8 rfl
          (toComplex (toReal v))
          (toComplex (coeff (Int.castRingHom ℝ) 4
            ((cochainModelComparison ℤ T 4).hom ((cochainModelComparison ℤ T 4).inv hSquareZ)))))).hom
        _ = 0
      have hcancel : (cochainModelComparison ℤ T 4).hom
          ((cochainModelComparison ℤ T 4).inv hSquareZ) = hSquareZ :=
        ConcreteCategory.congr_hom (cochainModelComparison ℤ T 4).inv_hom_id hSquareZ
      rw [hcancel, hQC, hsC, fourfoldIntersection_complexPairing, hprim, Rat.cast_zero]
  exact Rat.cast_pos.mp (hpair v v ▸ hpos)

end HodgeAtoms
