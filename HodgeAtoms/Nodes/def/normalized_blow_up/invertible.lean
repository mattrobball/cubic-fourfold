module

public import HodgeAtoms.Nodes.«def».normalized_blow_up
public import Hironaka.Scheme.IdealSheaf.Defs
public import Mathlib.AlgebraicGeometry.Noetherian
import HodgeAtoms.Nodes.«def».normalized_blow_up.api
import HodgeAtoms.Nodes.«def».normalized_blow_up.geometry
import HodgeAtoms.Nodes.«def».normalized_blow_up.normal_lift
import Hironaka.Scheme.BlowUp.BlowUpMap
import Hironaka.Scheme.BlowUp.Glue.BlowUp
import Hironaka.Scheme.BlowUp.Glue.Global
import TauCeti.AlgebraicGeometry.IdealSheaf.Stalk
import Hironaka.Scheme.IdealSheaf.Invertible
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Dominant

/-!
# The ideal becomes invertible on the normalized blow-up
-/

public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

universe u

/-- The pullback of an invertible ideal along a dominant morphism of integral schemes is
invertible. -/
theorem isInvertible_comap_of_isDominant {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    [IsLocallyNoetherian Y] (g : Y ⟶ X) [IsDominant g] {J : X.IdealSheafData}
    (hJ : J.IsInvertible) : (J.comap g).IsInvertible := by
  refine Scheme.IdealSheafData.isInvertible_of_forall_stalkIdeal_eq_span _ fun y => ?_
  obtain ⟨a, ha, hs⟩ := hJ.exists_ne_zero_stalkIdeal_eq_span (g y)
  refine ⟨g.stalkMap y a, mem_nonZeroDivisors_of_ne_zero fun h => ha ?_, ?_⟩
  · exact g.stalkMap_injective_of_isDominant y (h.trans (map_zero _).symm)
  · rw [Scheme.IdealSheafData.stalkIdeal_comap, hs, Ideal.map_span, Set.image_singleton]

/-- The pullback of the ideal to the normalized blow-up is invertible. -/
theorem IsNormalizedBlowUp.isInvertible_comap {X X' : Scheme.{u}} [IsIntegral X]
    [IsLocallyNoetherian X'] {I : X.IdealSheafData} {f : X' ⟶ X} (hf : IsNormalizedBlowUp I f) :
    (I.comap f).IsInvertible := by
  have hblow := hf.isIntegral_blowUp
  obtain ⟨hint, -, ν, -, hbir, hfac⟩ := (isNormalizedBlowUp_iff I f).mp hf
  have hν : IsDominant ν := isDominant_of_isBirational ν hbir
  rw [← hfac, Scheme.IdealSheafData.comap_comp]
  exact isInvertible_comap_of_isDominant ν (Scheme.IdealSheafData.blowUp.isBlowUp I).admissible

end HodgeAtoms
