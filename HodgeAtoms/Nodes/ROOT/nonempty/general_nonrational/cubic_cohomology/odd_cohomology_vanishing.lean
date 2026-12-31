module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».cubic_fourfold
public import Other.AlgebraicGeometry.ComplexPoint.Basic
public import TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient.Field
import TauCeti.AlgebraicTopology.Singular.LocalHomology.Noncompact
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.complex_chart_tau_orientation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_cohomology.odd_cohomology_vanishing.low_odd_homology
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_cohomology.odd_cohomology_vanishing.rational_homology_duality
import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.complex_points_analytic_manifold
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.complex_points_compact_topology_public.complex_points_compact_topology
import Mathlib.CategoryTheory.Monoidal.Braided.Opposite
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.Coalgebra.Basic
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.RegularLocalRing.Polynomial
import TauCeti.AlgebraicGeometry.Scheme.Opens

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace HodgeAtoms

/-- For a smooth cubic hypersurface `X = V(F)` in complex projective 5-space, with `X(C)` its
complex points in the euclidean topology as `AlgebraicGeometry.complexAnalytification` applied
to `X`, the rational singular cohomology `H^k(X(C), ℚ)` vanishes for every odd `k : ℕ`. -/
@[blueprint "ROOT.nonempty.general_nonrational.cubic_cohomology.odd_cohomology_vanishing"]
theorem oddCohomologyVanishing
    (F : MvPolynomial (Fin 6) ℂ) (hF : F ≠ 0)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (hsmooth : («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).2) :
    let X := («def.cubic_fourfold» F hF hhom hsmooth).2.1
    let Xtop := AlgebraicGeometry.complexAnalytification.obj X
    ∀ k : ℕ, Odd k →
      IsZero (Xtop.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) k) := by
  intro X Xtop k hk
  have hH : IsZero (((AlgebraicTopology.singularHomologyFunctor (ModuleCat ℚ) k).obj
      (ModuleCat.of ℚ ℚ)).obj Xtop) := by
    obtain ⟨hCompact, hT2, _, _, ⟨charts, _⟩, ⟨e⟩⟩ :=
      «def.ROOT.nonempty.noether_lefschetz_general.complex_points_compact_topology»
        F hF hhom hsmooth
    by_cases hk8 : 8 < k
    · let _ := charts
      have := hT2
      have h₀ := TauCeti.isZero_singularHomology_of_lt (ModuleCat.of ℚ ℚ)
        (M := cubicFourfoldComplexPoints F hF hhom) (E := Fin 8 → ℝ) (n := 8)
        (by simp) hk8
      exact h₀.of_iso (((AlgebraicTopology.singularHomologyFunctor (ModuleCat ℚ) k).obj
        (ModuleCat.of ℚ ℚ)).mapIso (TopCat.isoOfHomeo e)).symm
    · have hlow := cubicFourfold_lowOddRationalHomology F hF hhom hsmooth
      by_cases hk4 : k < 4
      · exact hlow k hk hk4
      · have hodd : Odd (8 - k) := by
          obtain ⟨m, rfl⟩ := hk
          exact ⟨3 - m, by omega⟩
        have h₀ : IsZero (((AlgebraicTopology.singularHomologyFunctor (ModuleCat ℚ) (8 - k)).obj
            (ModuleCat.of ℚ ℚ)).obj (TopCat.of (cubicFourfoldComplexPoints F hF hhom))) :=
          (hlow (8 - k) hodd (by
            obtain ⟨m, rfl⟩ := hk
            omega)).of_iso (((AlgebraicTopology.singularHomologyFunctor (ModuleCat ℚ) (8 - k)).obj
              (ModuleCat.of ℚ ℚ)).mapIso (TopCat.isoOfHomeo e))
        obtain ⟨_, _, _, _, _, c, hc, _⟩ :=
          «def.ROOT.nonempty.noether_lefschetz_general.complex_points_analytic_manifold»
            F hF hhom hsmooth
        let _ := c
        have := hT2
        have := hCompact
        have := hc
        obtain ⟨hReal, o, _⟩ := complexChartTauOrientation 4 (cubicFourfoldComplexPoints F hF hhom)
        let _ := hReal
        have hq := homology_isZero_of_complementary o (Module.finrank_fin_fun ℝ)
          (8 - k) k (by omega) h₀
        exact hq.of_iso (((AlgebraicTopology.singularHomologyFunctor (ModuleCat ℚ) k).obj
          (ModuleCat.of ℚ ℚ)).mapIso (TopCat.isoOfHomeo e)).symm
  have hsub : Subsingleton (((AlgebraicTopology.singularHomologyFunctor (ModuleCat ℚ) k).obj
      (ModuleCat.of ℚ ℚ)).obj Xtop) := ModuleCat.subsingleton_of_isZero hH
  have hdual : Subsingleton (Module.Dual ℚ (((AlgebraicTopology.singularHomologyFunctor
      (ModuleCat ℚ) k).obj (ModuleCat.of ℚ ℚ)).obj Xtop)) :=
    ⟨fun f g => LinearMap.ext fun x => by rw [Subsingleton.elim x 0, map_zero, map_zero]⟩
  have hcoh := (TopCat.singularCohomologyDualEquiv (k := ℚ) Xtop k).toEquiv.subsingleton
  exact ModuleCat.isZero_of_subsingleton _

end HodgeAtoms
