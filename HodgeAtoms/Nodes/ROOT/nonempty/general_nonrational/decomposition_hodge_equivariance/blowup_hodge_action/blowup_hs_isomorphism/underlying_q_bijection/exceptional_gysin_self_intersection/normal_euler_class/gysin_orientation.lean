module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.ComplexOrientedGysinPushforward
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.complex_chart_tau_orientation
import HodgeAtoms.Nodes.Concepts.ComplexOrientedGysinPushforward.api
import HodgeAtoms.Nodes.«def».concept.poincare_dual.child2.api.coefficient_fundamental_class_value
import HodgeAtoms.Nodes.«def».relative_homology_tau_ceti_comparison.integral_ulift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.resolution_independence.proper_birational_fundamental_class.proper_degree_integral_projection
import Mathlib.Analysis.CStarAlgebra.Classes
import TauCeti.Algebra.Category.ModuleCat.Algebra

public section

open CategoryTheory AlgebraicTopology.Singular TauCeti
open scoped Manifold ContDiff

namespace HodgeAtoms

/-- An integral class of a compact manifold with the same local classes as the fundamental class
of a homological orientation is that fundamental class. -/
theorem eq_fundamentalClass_of_relativeHomologyProjection {n : ℕ} {M : Type}
    [TopologicalSpace M] [T2Space M] [CompactSpace M] [ChartedSpace (Fin n → ℝ) M]
    (o : HomologicalOrientation M (Fin n → ℝ) n)
    (γ : ((TopCat.toSSet.obj (TopCat.of M)).homology (ModuleCat.of ℤ (ULift.{0} ℤ)) n :
      ModuleCat.{0} ℤ))
    (h : ∀ x : M, (relativeHomologyProjection ℤ (pointComplementPair x) n).hom
        ((uliftIntHomologyIso (TopCat.of M) n).hom γ) =
      (relativeHomologyProjection ℤ (pointComplementPair x) n).hom
        ((uliftIntHomologyIso (TopCat.of M) n).hom
          (o.fundamentalClass (Module.finrank_fin_fun ℝ)))) :
    γ = o.fundamentalClass (Module.finrank_fin_fun ℝ) := by
  refine o.eq_fundamentalClass (Module.finrank_fin_fun ℝ) fun x ↦ ?_
  have key (z : ((TopCat.toSSet.obj (TopCat.of M)).homology (ModuleCat.of ℤ (ULift.{0} ℤ)) n :
      ModuleCat.{0} ℤ)) :
      (relativeHomologyProjection ℤ (pointComplementPair x) n).hom
        ((uliftIntHomologyIso (TopCat.of M) n).hom z) =
      (relativeHomologyULiftIntegralIso (pointComplementPair x) n).hom
        (singularHomologyToLocalHomology (ModuleCat.of ℤ (ULift.{0} ℤ)) x n z) :=
    (ConcreteCategory.congr_hom
      (proper_degree_integral_projection (pointComplementPair x) n) z).trans
      (congrArg (relativeHomologyULiftIntegralIso (pointComplementPair x) n).hom
        (singularHomologyToLocalHomology_eq_singularHomologyπ
          (ModuleCat.of ℤ (ULift.{0} ℤ)) x z).symm)
  refine Eq.trans ?_
    (o.singularHomologyToLocalHomology_fundamentalClass (Module.finrank_fin_fun ℝ) x)
  apply (ModuleCat.mono_iff_injective
    (relativeHomologyULiftIntegralIso (pointComplementPair x) n).hom).1 inferInstance
  exact (key _).symm.trans ((h x).trans (key _))

/-- **Uniqueness of the complex orientation.** Two homological orientations of a compact complex
manifold, possibly for different real charts, whose local classes are those of the holomorphic
charts have the same fundamental class with coefficients in every commutative ring. -/
theorem coefficientFundamentalClass_eq_of_chartLocalClass (R : Type) [CommRing R] (d : ℕ)
    (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M] [ChartedSpace (Fin d → ℂ) M]
    [IsManifold 𝓘(ℂ, Fin d → ℂ) ω M]
    (chart chart' : ChartedSpace (Fin (2 * d) → ℝ) M)
    (o : @HomologicalOrientation M (Fin (2 * d) → ℝ) _ _ _ _ _ chart (2 * d))
    (o' : @HomologicalOrientation M (Fin (2 * d) → ℝ) _ _ _ _ _ chart' (2 * d))
    (ho : letI := chart
      ∀ (y : M) (φ : OpenPartialHomeomorph M (Fin d → ℂ)),
        φ ∈ IsManifold.maximalAtlas 𝓘(ℂ, Fin d → ℂ) ω M → ∀ hy : y ∈ φ.source,
          (relativeHomologyProjection ℤ (pointComplementPair y) (2 * d)).hom
            ((uliftIntHomologyIso (TopCat.of M) (2 * d)).hom
              (o.fundamentalClass (Module.finrank_fin_fun ℝ))) = chartLocalClass d φ y hy)
    (ho' : letI := chart'
      ∀ (y : M) (φ : OpenPartialHomeomorph M (Fin d → ℂ)),
        φ ∈ IsManifold.maximalAtlas 𝓘(ℂ, Fin d → ℂ) ω M → ∀ hy : y ∈ φ.source,
          (relativeHomologyProjection ℤ (pointComplementPair y) (2 * d)).hom
            ((uliftIntHomologyIso (TopCat.of M) (2 * d)).hom
              (o'.fundamentalClass (Module.finrank_fin_fun ℝ))) = chartLocalClass d φ y hy) :
    @coefficientFundamentalClass R _ (2 * d) M _ _ chart _ o =
      @coefficientFundamentalClass R _ (2 * d) M _ _ chart' _ o' := by
  have hF := @eq_fundamentalClass_of_relativeHomologyProjection (2 * d) M _ _ _ chart' o'
    (@HomologicalOrientation.fundamentalClass M (Fin (2 * d) → ℝ) _ _ _ _ _ chart (2 * d) o
      (Module.finrank_fin_fun ℝ) _)
    (fun x ↦ (ho x _ (IsManifold.chart_mem_maximalAtlas x) (mem_chart_source _ x)).trans
      (ho' x _ (IsManifold.chart_mem_maximalAtlas x) (mem_chart_source _ x)).symm)
  refine (@coefficientFundamentalClass_value R _ (2 * d) M _ _ chart _ o).trans ?_
  refine Eq.trans ?_ (@coefficientFundamentalClass_value R _ (2 * d) M _ _ chart' _ o').symm
  exact congrArg (fun z ↦ (generalChainCoefficientChange.1 (Int.castRingHom R)).2.2.2.1
    (TopCat.of M) (2 * d) ((uliftIntHomologyIso (TopCat.of M) (2 * d)).hom z)) hF

/-- The oriented pushforward along a map of compact manifolds depends on the orientations only
through the fundamental classes. -/
theorem complexOrientedGysinPushforwardNat_congr_fundamentalClass
    (R : Type) [CommRing R] (nD nB : ℕ) (D B : Type) [TopologicalSpace D] [T2Space D]
    [CompactSpace D] [TopologicalSpace B] [T2Space B] [CompactSpace B]
    (j : TopCat.of D ⟶ TopCat.of B)
    (chartD chartD' : ChartedSpace (Fin nD → ℝ) D)
    (chartB chartB' : ChartedSpace (Fin nB → ℝ) B)
    (oD : @HomologicalOrientation D _ _ _ _ _ _ chartD nD)
    (oD' : @HomologicalOrientation D _ _ _ _ _ _ chartD' nD)
    (oB : @HomologicalOrientation B _ _ _ _ _ _ chartB nB)
    (oB' : @HomologicalOrientation B _ _ _ _ _ _ chartB' nB)
    (hD : @coefficientFundamentalClass R _ nD D _ _ chartD _ oD =
      @coefficientFundamentalClass R _ nD D _ _ chartD' _ oD')
    (hB : @coefficientFundamentalClass R _ nB B _ _ chartB _ oB =
      @coefficientFundamentalClass R _ nB B _ _ chartB' _ oB')
    (p t : ℕ) (hshift : p + nB = t + nD) (hp : p ≤ nD) (α : Cohomology R (TopCat.of D) p) :
    @complexOrientedGysinPushforwardNat R _ nD nB D B _ _ chartD _ _ _ chartB _
        oD oB j p t hshift α =
      @complexOrientedGysinPushforwardNat R _ nD nB D B _ _ chartD' _ _ _ chartB' _
        oD' oB' j p t hshift α := by
  have htk : t + (nD - p) = nB := by omega
  have hpk : p + (nD - p) = nD := by omega
  have hcapD : @capFundamentalClass R _ nD D _ _ chartD _ oD p (nD - p) hpk α =
      @capFundamentalClass R _ nD D _ _ chartD' _ oD' p (nD - p) hpk α := by
    refine (@capFundamentalClass_standard R _ nD D _ _ chartD _ oD p (nD - p) hpk α).trans ?_
    refine Eq.trans ?_ (@capFundamentalClass_standard R _ nD D _ _ chartD' _ oD' p (nD - p)
      hpk α).symm
    rw [hD]
  have hcapB (β : Cohomology R (TopCat.of B) t) :
      @capFundamentalClass R _ nB B _ _ chartB _ oB t (nD - p) htk β =
        @capFundamentalClass R _ nB B _ _ chartB' _ oB' t (nD - p) htk β := by
    refine (@capFundamentalClass_standard R _ nB B _ _ chartB _ oB t (nD - p) htk β).trans ?_
    refine Eq.trans ?_ (@capFundamentalClass_standard R _ nB B _ _ chartB' _ oB' t (nD - p)
      htk β).symm
    rw [hB]
  apply (@capFundamentalClass_bijective R _ nB B _ _ chartB _ oB t (nD - p) htk).injective
  refine (@complexOrientedGysinPushforwardNat_cap R _ nD nB D B _ _ chartD _ _ _ chartB _
    oD oB j p t hshift hp α).trans ?_
  refine (congrArg (homologyMap R (nD - p) j) hcapD).trans ?_
  refine Eq.trans ?_ (hcapB _).symm
  exact (@complexOrientedGysinPushforwardNat_cap R _ nD nB D B _ _ chartD' _ _ _ chartB' _
    oD' oB' j p t hshift hp α).symm

end HodgeAtoms
