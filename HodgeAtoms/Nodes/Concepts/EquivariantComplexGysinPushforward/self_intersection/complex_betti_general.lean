module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.EquivariantComplexGysinPushforward.self_intersection.complex_span
public import HodgeAtoms.Nodes.Concepts.EquivariantComplexGysinPushforward.self_intersection.rational_nat_general
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.candidate_classes_independent.child1
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.candidate_classes_independent.child1.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.finite_slice_basis.coefficient_naturality.gysin_naturality
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.complexify.naturality
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.complexify.api
import HodgeAtoms.Nodes.«def».iritani.trivial_torus_borel_rational_coordinates.rational_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.chern_pairing_to_chow_degree.coeff_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists.chern_nonzero.top_chern_formula.flag_pullback_injective.rank_two_projective_bundle_left_inverse.child1.api.cochain_cup_compatibility.rationalCohomologyTauCetiEquiv_cup
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists.chern_nonzero.top_chern_formula.flag_pullback_injective.rank_two_projective_bundle_left_inverse.child1.api.cochain_cup_compatibility.rationalCohomologyTauCetiEquiv_naturality
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_fixed_decomposition.hodge_adapted_rational_basis_exists.unit_comparison
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison.api
public import TauCeti.AlgebraicTopology.Cohomology.DegreeZero

public section

open CategoryTheory MonoidalCategory AlgebraicTopology AlgebraicTopology.Singular

namespace HodgeAtoms

set_option quotPrecheck false

/-- Complex Betti form of the Gysin self-intersection formula in arbitrary
complex codimension `c`: for a closed embedding `j` of compact oriented
manifolds of dimensions `nD` and `nD + 2 * c`, every complex class `b` of
degree `a` on the source satisfies `j^*(j_! b) = b ∪ j^*(j_! 1)` for the Betti
oriented Gysin pushforward `j_!` and Tau Ceti singular cup product. -/
@[blueprint "betti_gysin_self_intersection_general_complex"]
theorem bettiOrientedGysin_selfIntersection_general_complex
    (nD nB c : ℕ) (hn : nD + 2 * c = nB)
    (D' W' : Type) [TopologicalSpace D'] [T2Space D']
    [ChartedSpace (Fin nD → ℝ) D'] [CompactSpace D']
    [TopologicalSpace W'] [T2Space W'] [ChartedSpace (Fin nB → ℝ) W'] [CompactSpace W']
    (oD : TauCeti.HomologicalOrientation D' (Fin nD → ℝ) nD)
    (oW : TauCeti.HomologicalOrientation W' (Fin nB → ℝ) nB)
    (j : TopCat.of D' ⟶ TopCat.of W') (hj : Topology.IsClosedEmbedding j)
    (a : ℕ) (b : (TopCat.of D').singularCohomology (ModuleCat.of ℂ ℂ) ℂ
      (ModuleCat.of ℂ ℂ) a) :
    (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
        (M := ModuleCat.of ℂ ℂ) j (a + 2 * c)).hom
        (bettiOrientedGysinPushforward ℂ nD nB D' W' oD oW j a (a + 2 * c) (by omega) b) =
      (TopCat.of D').singularCup ℂ ((λ_ _).inv) ((λ_ _).hom) a (2 * c) (a + 2 * c) (by omega) b
        ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
            (M := ModuleCat.of ℂ ℂ) j (2 * c)).hom
          (bettiOrientedGysinPushforward ℂ nD nB D' W' oD oW j 0 (2 * c) (by omega)
            ((TopCat.of D').singularCohomologyZeroOne (k := ℂ)))) := by
  have hequiv_apply : ∀ (T : TopCat.{0}) (n : ℕ) (z : Cohomology ℚ T n),
      rationalCohomologyTauCetiEquiv T n z = (cochainModelComparison ℚ T n).hom z :=
    fun T n z => rfl
  have heD_apply : ∀ (T : TopCat.{0}) (n : ℕ)
      (y : T.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) n),
      ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℚ) (ComplexShape.up ℕ) n).mapIso
          (bettiHcCochainIso ℚ T)).toLinearEquiv y =
        HomologicalComplex.homologyMap (bettiHcCochainIso ℚ T).hom n y :=
    fun T n y => rfl
  have he_cochain : ∀ (T : TopCat.{0}) (n : ℕ) (x : Cohomology ℚ T n),
      ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℚ) (ComplexShape.up ℕ) n).mapIso
          (bettiHcCochainIso ℚ T)).toLinearEquiv
          ((cochainModelComparison ℚ T n).hom x) = x := by
    intro T n x
    simp [cochainModelComparison_eq_homologyMapIso, HomologicalComplex.homologyMapIso]
    rw [← ModuleCat.comp_apply, ← HomologicalComplex.homologyMap_comp, Iso.inv_hom_id,
      HomologicalComplex.homologyMap_id]
    rfl
  have hEquiv_eD : ∀ (T : TopCat.{0}) (n : ℕ)
      (y : T.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) n),
      rationalCohomologyTauCetiEquiv T n
          (((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℚ)
            (ComplexShape.up ℕ) n).mapIso (bettiHcCochainIso ℚ T)).toLinearEquiv y) = y := by
    intro T n y
    rw [hequiv_apply, heD_apply, cochainModelComparison_eq_homologyMapIso]
    change HomologicalComplex.homologyMap (bettiHcCochainIso ℚ T).inv n
        (HomologicalComplex.homologyMap (bettiHcCochainIso ℚ T).hom n y) = y
    rw [← ModuleCat.comp_apply, ← HomologicalComplex.homologyMap_comp, Iso.hom_inv_id,
      HomologicalComplex.homologyMap_id]
    rfl
  have hUnitEquiv : rationalCohomologyTauCetiEquiv (TopCat.of D') 0
        (AlgebraicTopology.Singular.cohomologyUnitZero ℚ (TopCat.of D')) =
      (TopCat.of D').singularCohomologyZeroOne (k := ℚ) := by
    apply ((cochainModelComparison ℚ (TopCat.of D') 0).symm.toLinearEquiv).injective
    rw [cochainModelComparison_symm_singularCohomologyZeroOne, hequiv_apply,
      ← Iso.toLinearEquiv_symm]
    exact LinearEquiv.symm_apply_apply _ _
  have hUnitHC : ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℚ)
        (ComplexShape.up ℕ) 0).mapIso (bettiHcCochainIso ℚ (TopCat.of D'))).toLinearEquiv
        ((TopCat.of D').singularCohomologyZeroOne (k := ℚ)) =
      AlgebraicTopology.Singular.cohomologyUnitZero ℚ (TopCat.of D') := by
    apply (rationalCohomologyTauCetiEquiv (TopCat.of D') 0).injective
    rw [hEquiv_eD, hUnitEquiv]
  have hBettiEquiv : ∀ (n m : ℕ) (hshift : n + nB = m + nD)
      (y : (TopCat.of D').singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) n),
      bettiOrientedGysinPushforward ℚ nD nB D' W' oD oW j n m hshift y =
        rationalCohomologyTauCetiEquiv (TopCat.of W') m
          (complexOrientedGysinPushforwardNat ℚ nD nB D' W' oD oW j n m hshift
            (((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℚ)
              (ComplexShape.up ℕ) n).mapIso
                (bettiHcCochainIso ℚ (TopCat.of D'))).toLinearEquiv y)) := by
    intro n m hshift y
    have hnat := bettiOrientedGysinPushforward_eq_nat ℚ nD nB D' W' oD oW j n m hshift y
    dsimp only [] at hnat
    apply ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℚ)
      (ComplexShape.up ℕ) m).mapIso (bettiHcCochainIso ℚ (TopCat.of W'))).toLinearEquiv.injective
    rw [hnat, hequiv_apply]
    exact (he_cochain (TopCat.of W') m _).symm
  have hcoeff : ∀ (T : TopCat.{0}) (n : ℕ)
      (x : T.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) n),
      (((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℂ) (ComplexShape.up ℕ) n).mapIso
            (singularCochainULiftIso ℂ T).1).hom
          (((rationalToComplexBettiCoefficients T).1.2.1 n)
            (((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℚ) (ComplexShape.up ℕ) n).mapIso
              (singularCochainULiftIso ℚ T).1).inv x)))
        = rationalToComplexCohomology T n x := by
    intro T n x
    rw [rationalToComplexCohomology_apply, (rationalToComplexBettiCoefficients T).2.2.1 n]
    simp [Functor.mapIso_inv, Functor.mapIso_hom,
      HomologicalComplex.homologyFunctor_map]
    rfl
  have hCN : ∀ (n m : ℕ) (hshift : n + nB = m + nD)
      (y : (TopCat.of D').singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) n),
      rationalToComplexCohomology (TopCat.of W') m
          (bettiOrientedGysinPushforward ℚ nD nB D' W' oD oW j n m hshift y) =
        bettiOrientedGysinPushforward ℂ nD nB D' W' oD oW j n m hshift
          (rationalToComplexCohomology (TopCat.of D') n y) := by
    intro n m hshift y
    have h := coefficientNaturality_gysin nD nB D' W' oD oW j n m hshift y
    dsimp only at h
    rw [hcoeff, hcoeff] at h
    exact h
  have hcupC : ∀ (u : (TopCat.of D').singularCohomology (ModuleCat.of ℚ ℚ) ℚ
        (ModuleCat.of ℚ ℚ) a)
      (v : (TopCat.of D').singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) (2 * c)),
      rationalToComplexCohomology (TopCat.of D') (a + 2 * c)
          ((TopCat.of D').singularCup ℚ ((λ_ _).inv) ((λ_ _).hom) a (2 * c) (a + 2 * c) rfl u v) =
        (TopCat.of D').singularCup ℂ ((λ_ _).inv) ((λ_ _).hom) a (2 * c) (a + 2 * c) rfl
          (rationalToComplexCohomology (TopCat.of D') a u)
          (rationalToComplexCohomology (TopCat.of D') (2 * c) v) := by
    intro u v
    simp only [← rationalToComplexLinear_apply]
    exact rationalToComplexLinear_cup (TopCat.of D') a (2 * c) u v
  have hspan := compactManifold_rationalToComplex_span_eq_top nD D' a
  have hb : b ∈ Submodule.span ℂ
      (Set.range (rationalToComplexCohomology (TopCat.of D') a)) := by
    rw [hspan]
    trivial
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hb
  · rintro _ ⟨q, rfl⟩
    have hBettiQ := hBettiEquiv a (a + 2 * c) (by omega) q
    have hBettiUnit : bettiOrientedGysinPushforward ℚ nD nB D' W' oD oW j 0 (2 * c) (by omega)
          ((TopCat.of D').singularCohomologyZeroOne (k := ℚ)) =
        rationalCohomologyTauCetiEquiv (TopCat.of W') (2 * c)
          (complexOrientedGysinPushforwardNat ℚ nD nB D' W' oD oW j 0 (2 * c) (by omega)
            (AlgebraicTopology.Singular.cohomologyUnitZero ℚ (TopCat.of D'))) := by
      have h := hBettiEquiv 0 (2 * c) (by omega)
        ((TopCat.of D').singularCohomologyZeroOne (k := ℚ))
      rw [hUnitHC] at h
      exact h
    have hFILE2 := gysinSelfIntersection_nat_rational_general nD nB (2 * c) ⟨c, by ring⟩ hn D' W' oD oW j hj a
      (((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℚ) (ComplexShape.up ℕ) a).mapIso
          (bettiHcCochainIso ℚ (TopCat.of D'))).toLinearEquiv q)
    have hRat : (TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ)
            (M := ModuleCat.of ℚ ℚ) j (a + 2 * c)).hom
          (bettiOrientedGysinPushforward ℚ nD nB D' W' oD oW j a (a + 2 * c) (by omega) q) =
        (TopCat.of D').singularCup ℚ ((λ_ _).inv) ((λ_ _).hom) a (2 * c) (a + 2 * c) rfl q
          ((TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ)
              (M := ModuleCat.of ℚ ℚ) j (2 * c)).hom
            (bettiOrientedGysinPushforward ℚ nD nB D' W' oD oW j 0 (2 * c) (by omega)
              ((TopCat.of D').singularCohomologyZeroOne (k := ℚ)))) := by
      have hC := congrArg (rationalCohomologyTauCetiEquiv (TopCat.of D') (a + 2 * c)) hFILE2
      rw [rationalCohomologyTauCetiEquiv_naturality, rationalCohomologyTauCetiEquiv_cup,
        hEquiv_eD, rationalCohomologyTauCetiEquiv_naturality, ← hBettiQ, ← hBettiUnit] at hC
      exact hC
    have hD := congrArg (rationalToComplexCohomology (TopCat.of D') (a + 2 * c)) hRat
    rw [← rationalToComplexCohomology_naturality, hCN, hcupC,
      ← rationalToComplexCohomology_naturality, hCN, ChernPairing.changeQC_zeroOne] at hD
    exact hD
  · simp
  · intro u v _ _ hu hv
    simp only [map_add, LinearMap.add_apply]
    rw [hu, hv]
  · intro z u _ hu
    simp only [map_smul, LinearMap.smul_apply]
    rw [hu]

end HodgeAtoms
