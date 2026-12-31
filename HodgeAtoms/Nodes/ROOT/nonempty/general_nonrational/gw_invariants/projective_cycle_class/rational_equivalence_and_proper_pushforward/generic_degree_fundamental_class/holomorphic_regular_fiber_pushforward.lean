module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.complex_chart_tau_orientation
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold
public import Other.AlgebraicGeometry.ComplexPoint.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.generic_degree_fundamental_class.holomorphic_regular_point_local_index
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.section_divisor_class_independent.fiber_divisor_resolved_class.analytic_chern_helpers
public import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Topology.GDelta.MetrizableSpace
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.analytic_manifold_orientation_fundamental_class_public.analytic_manifold_orientation_fundamental_class

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicTopology.Singular
open scoped Manifold ContDiff

namespace HodgeAtoms

/-- If a morphism of smooth projective complex varieties of equal dimension `k` has a complex point
`y` of the target with exactly `e` preimages, at each of which the holomorphic differential is
bijective, then the induced map sends the integral fundamental class of the source to `e` times
that of the target. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.generic_degree_fundamental_class.holomorphic_regular_fiber_pushforward"]
theorem holomorphic_regular_fiber_pushforward
    (k : ℕ)
    (A B : Over (Spec (CommRingCat.of ℂ)))
    [AlgebraicGeometry.IsIntegral A.left] [AlgebraicGeometry.IsIntegral B.left]
    [SmoothOfRelativeDimension k A.hom] [SmoothOfRelativeDimension k B.hom]
    [IsProjective A.hom] [IsProjective B.hom]
    (g : A ⟶ B) (y : ComplexPoint B) (e : ℕ)
    (hcard : Nat.card {x : ComplexPoint A // Point.map g x = y} = e)
    (hreg : ∀ x : ComplexPoint A, Point.map g x = y →
      Function.Bijective
        (mfderiv 𝓘(ℂ, Fin k → ℂ) 𝓘(ℂ, Fin k → ℂ)
          (Point.map g : ComplexPoint A → ComplexPoint B) x)) :
    homologyMap ℤ (2 * k) (complexAnalytification.map g)
        (Classical.choose (ExistsUnique.exists
          (analytic_manifold_orientation_fundamental_class k A).2.2.2)) =
      e • Classical.choose (ExistsUnique.exists
        (analytic_manifold_orientation_fundamental_class k B).2.2.2) := by
  classical
  have hmanA := (analytic_manifold_orientation_fundamental_class k A).1
  have : T2Space (ComplexPoint A) := hmanA.2.2.1
  have : ConnectedSpace (ComplexPoint A) := hmanA.2.1
  have : CompactSpace (ComplexPoint A) := hmanA.1
  have hmanB := (analytic_manifold_orientation_fundamental_class k B).1
  have : T2Space (ComplexPoint B) := hmanB.2.2.1
  have : ConnectedSpace (ComplexPoint B) := hmanB.2.1
  have : CompactSpace (ComplexPoint B) := hmanB.1
  obtain ⟨hRealA, oA, hAloc⟩ := complexChartTauOrientation k (ComplexPoint A)
  obtain ⟨hRealB, oB, hBloc⟩ := complexChartTauOrientation k (ComplexPoint B)
  have hhol : ContMDiff 𝓘(ℂ, Fin k → ℂ) 𝓘(ℂ, Fin k → ℂ) ω (Point.map g) :=
    HodgeAtoms.complexPoint_map_contMDiff A B g k k
  -- The fundamental classes, identified through the chart local classes.
  have hA : Classical.choose (ExistsUnique.exists
        (analytic_manifold_orientation_fundamental_class k A).2.2.2)
      = (TauCeti.uliftIntHomologyIso (TopCat.of (ComplexPoint A)) (2 * k)).hom
        (oA.fundamentalClass (Module.finrank_fin_fun ℝ)) := by
    apply (analytic_manifold_orientation_fundamental_class k A).2.2.2.unique _ _
    · intro z φ hφ hz
      exact (Classical.choose_spec (ExistsUnique.exists
        (analytic_manifold_orientation_fundamental_class k A).2.2.2)) z φ hφ hz
    · intro z φ hφ hz
      exact hAloc z φ hφ hz
  have hB : Classical.choose (ExistsUnique.exists
        (analytic_manifold_orientation_fundamental_class k B).2.2.2)
      = (TauCeti.uliftIntHomologyIso (TopCat.of (ComplexPoint B)) (2 * k)).hom
        (oB.fundamentalClass (Module.finrank_fin_fun ℝ)) := by
    apply (analytic_manifold_orientation_fundamental_class k B).2.2.2.unique _ _
    · intro z φ hφ hz
      exact (Classical.choose_spec (ExistsUnique.exists
        (analytic_manifold_orientation_fundamental_class k B).2.2.2)) z φ hφ hz
    · intro z φ hφ hz
      exact hBloc z φ hφ hz
  -- Properness of the map on complex points.
  have hproper : IsProperMap (Point.continuousMap g) :=
    (Point.continuousMap g).continuous.isProperMap
  -- The fibre over `y` is finite: it is compact, and every point of it is isolated.
  have hfin : ((Point.continuousMap g) ⁻¹' {y}).Finite := by
    have hcomp : IsCompact ((Point.continuousMap g) ⁻¹' {y}) :=
      ((isClosed_singleton).preimage (Point.continuousMap g).continuous).isCompact
    refine hcomp.finite ?_
    rw [isDiscrete_iff_forall_mem_exists_isOpen]
    intro x hx
    have hxy : Point.map g x = y := hx
    have h1 := holomorphic_regular_point_local_index k (ComplexPoint A) (ComplexPoint B)
      oA oB hAloc hBloc (Point.continuousMap g) hhol x (hreg x hxy)
    -- A point with nonzero local index is isolated in its fibre.
    have hiso : ∀ᶠ z in nhdsWithin x {x}ᶜ,
        Point.continuousMap g z ≠ Point.continuousMap g x := by
      by_contra hne
      rw [Filter.not_eventually] at hne
      simp only [not_not] at hne
      have h0 := oA.localIndex_of_frequently_eq oB (Point.continuousMap g) hne
      rw [h1] at h0
      exact one_ne_zero h0
    rw [eventually_nhdsWithin_iff] at hiso
    obtain ⟨t, ht, hto, hxt⟩ := mem_nhds_iff.1 hiso
    refine ⟨t, hto, ?_⟩
    ext z
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hzt, hz⟩
      by_contra hzx
      exact ht hzt hzx (hz.trans hx.symm)
    · rintro rfl
      exact ⟨hxt, hx⟩
  -- The degree.
  have hdeg : oA.degree oB (Module.finrank_fin_fun ℝ) (Point.continuousMap g)
      = (e : ℤ) := by
    rw [oA.degree_eq_sum_localIndex oB (Module.finrank_fin_fun ℝ) (Module.finrank_fin_fun ℝ)
      hproper hfin]
    rw [Finset.sum_congr rfl (fun x (hx : x ∈ hfin.toFinset) ↦
      holomorphic_regular_point_local_index k (ComplexPoint A) (ComplexPoint B)
        oA oB hAloc hBloc (Point.continuousMap g) hhol x
        (hreg x (hfin.mem_toFinset.mp hx)))]
    rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    have hcard' : ((Point.continuousMap g) ⁻¹' {y}).ncard = e := by
      rw [show ((Point.continuousMap g) ⁻¹' {y}) = {x | Point.map g x = y} from rfl,
        Set.ncard_ofPred]
      exact hcard
    rw [← Set.ncard_eq_toFinset_card _ hfin, hcard']
  -- Naturality of the comparison.
  have hnat : homologyMap ℤ (2 * k) (complexAnalytification.map g)
        ((TauCeti.uliftIntHomologyIso (TopCat.of (ComplexPoint A)) (2 * k)).hom
          (oA.fundamentalClass (Module.finrank_fin_fun ℝ)))
      = (TauCeti.uliftIntHomologyIso (TopCat.of (ComplexPoint B)) (2 * k)).hom
        ((((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) (2 * k)).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom (Point.continuousMap g))).hom
          (oA.fundamentalClass (Module.finrank_fin_fun ℝ))) := by
    have h := TauCeti.homologyMap_comp_uliftIntHomologyIso_hom
      (complexAnalytification.map g) (2 * k)
    exact (ConcreteCategory.congr_hom h (oA.fundamentalClass (Module.finrank_fin_fun ℝ))).symm
  have key : homologyMap ℤ (2 * k) (complexAnalytification.map g)
        ((TauCeti.uliftIntHomologyIso (TopCat.of (ComplexPoint A)) (2 * k)).hom
          (oA.fundamentalClass (Module.finrank_fin_fun ℝ))) =
      e • (TauCeti.uliftIntHomologyIso (TopCat.of (ComplexPoint B)) (2 * k)).hom
        (oB.fundamentalClass (Module.finrank_fin_fun ℝ)) := by
    rw [hnat, ← TauCeti.HomologicalOrientation.mapFundamentalClass_def,
      oA.mapFundamentalClass_eq_degree_smul oB (Module.finrank_fin_fun ℝ)
        (Module.finrank_fin_fun ℝ) (Point.continuousMap g), hdeg, map_zsmul]
    exact natCast_zsmul _ _
  rw [← hA, ← hB] at key
  exact key

end HodgeAtoms
