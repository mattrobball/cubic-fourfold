module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.stable_map_point_normalized_component_sums
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.pairing_eq_singular_kronecker
public import SymplecticGeometry.AlgebraicTopology.Cohomology.IntegralKronecker
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.marked_map_point_image_cycle
public import HodgeAtoms.Nodes.def.stack_layer.users.concepts.genus_zero_stable_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing_public.oneCyclePairing
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison
public import Hironaka.AnalyticSpace.KSpace
import TauCeti.RingTheory.Nagata
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.integral_homology_and_kronecker_pairing_public.homologyComparison

@[expose] public section

open AlgebraicGeometry CategoryTheory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing

namespace HodgeAtoms

/-- Pairing the image cycle of a stable map over the complex point with a line bundle computes
the integral Kronecker pairing of the bundle's first Chern class with the map's homological degree. -/
@[blueprint "gw_stable_map_point_image_cycle_pairing"]
theorem stableMapPointImageCycle_pairing
    (Y : Over (Spec (.of ℂ))) (d : ℕ) [SmoothOfRelativeDimension d Y.hom]
    [IsProper Y.hom] [T2Space (ComplexPoint Y)] [SecondCountableTopology (ComplexPoint Y)]
    {n : ℕ} {β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y)}
    (L : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.left) :
    letI : LocallyOfFiniteType (Over.mk (𝟙 (Spec (.of ℂ)))).hom :=
      inferInstanceAs (LocallyOfFiniteType (𝟙 (Spec (.of ℂ))))
    ∀ (F : Stack.GenusZeroStableMap Y n β (Over.mk (𝟙 (Spec (.of ℂ))))),
    oneCyclePairing Y.hom L (markedMapPointImageCycle Y.hom F.toStableMap.obj) =
      let X := TopCat.of (ComplexPoint Y)
      (X.integralKronecker 2
        ((X.integralCohomologyEquiv 2).symm
          ((HodgeAtoms.cochainModelComparison ℤ X 2).hom
            (algebraicLineBundleFirstChernClass Y d L))))
        (HodgeAtoms.IntegralKronecker.homologyComparison X 2 β) := by
  intro F
  obtain ⟨V, hV, g, hCycle, hDegree⟩ := stableMapPoint_normalizedComponentSums Y F
  let : Fintype V := hV
  rw [hCycle, ← hDegree]
  convert homologicalClassCompatibility Y d V g L using 1
  exact IntegralKronecker.pairing_eq_singularKronecker (TopCat.of (ComplexPoint Y)) 2
    (algebraicLineBundleFirstChernClass Y d L)
    (stableMapHomologyClass Y V (fun v => Point.continuousMap (g v)))

end HodgeAtoms
