module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.genus_zero_stable_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.marked_map_point_image_cycle
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.stable_map_homology_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.stable_map_point_normalized_construction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.stable_map_point_normalized_compute
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.RingTheory.Nagata

@[expose] public section

open AlgebraicGeometry CategoryTheory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.stable_map_image_cycle

namespace HodgeAtoms

/-- The maps from the normalized components of a genus-zero stable curve compute both its
algebraic image one-cycle and its integral homological degree. -/
@[blueprint "gw_stable_map_point_normalized_component_sums"]
theorem stableMapPoint_normalizedComponentSums
    (Y : Over (Spec (.of ℂ))) {n : ℕ}
    {β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y)} :
    let S := Spec (.of ℂ)
    letI : LocallyOfFiniteType (Over.mk (𝟙 S)).hom :=
      inferInstanceAs (LocallyOfFiniteType (𝟙 S))
    let p := ProjectiveSpace.toBase (Fin 2) S
    letI : IsLocallyNoetherian S := inferInstanceAs (IsLocallyNoetherian (Spec (.of ℂ)))
    letI : CompactSpace S := inferInstanceAs (CompactSpace (PrimeSpectrum ℂ))
    letI : IsNoetherian (Over.mk p).left :=
      { toIsLocallyNoetherian := LocallyOfFiniteType.isLocallyNoetherian p
        toCompactSpace := QuasiCompact.compactSpace_of_compactSpace p }
    ∀ (F : Stack.GenusZeroStableMap Y n β (Over.mk (𝟙 S))),
      ∃ (V : Type) (hV : Fintype V) (g : V → (Over.mk p ⟶ Y)),
        letI := hV
        markedMapPointImageCycle Y.hom F.toStableMap.obj = (∑ v : V, imageCycle (g v).left) ∧
          stableMapHomologyClass Y V (fun v => Point.continuousMap (g v)) = β := by
  dsimp only
  intro F
  letI : LocallyOfFiniteType (Over.mk (𝟙 (Spec (.of ℂ)))).hom :=
    inferInstanceAs (LocallyOfFiniteType (𝟙 _))
  obtain ⟨V, hV, g, hfac⟩ := stableMapPoint_normalizedConstruction ℂ Y F.toStableMap.obj
  use V
  use hV
  use g
  letI := hV
  exact ⟨(stableMapPoint_normalizedCompute Y F V hV g hfac).1,
    (stableMapPoint_normalizedCompute Y F V hV g hfac).2⟩

end HodgeAtoms
