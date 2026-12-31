module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square_with
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square_with.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.slice_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.cartesian

@[expose] public noncomputable section

open CategoryTheory Limits Opposite Bicategory AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- The degree-β forgetful map and the universal prestable projection extend the designated
maps over the complex slice, with invertible comparisons compatible with base change.
Over a test family, the forgetful map is represented by an open subspace of the relative
Hom-space of the actual algebraic-space curve. Its map to that Hom-space sends a stable
map and its source-curve identification to the transported map.
The comparison of universal curves respects both projections and the commutation cell. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square"]
theorem stableMapUniversalSquare
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)) :
    stableMapUniversalSquareWith Y n β none := by
  obtain ⟨p₀, mp, hBG, hBS, hCG, hCS, iM, iB, iC, p, q, bCurve, ib, ip, iq, hM, hB, hC⟩ :=
    stableMapSquare_sliceData Y n β
  obtain ⟨hDM, hBalg, hCalg, hfaith, hp, hq, hHom⟩ :=
    stableMapSquare_geometry Y n β p₀ mp hBG hBS hCG hCS iM iB iC p q bCurve ib ip iq hM hB hC
  rw [stableMapUniversalSquareWith_eq]
  exact ⟨p₀, mp, hBG, hBS, hCG, hCS, iM, iB, iC, p, q, bCurve, ib, ip, iq, hM, hB, hC, hDM, hBalg,
    hCalg, hfaith, hp, hq, hHom,
    stableMapSquare_cartesian Y n β p₀ mp hBG hBS hCG hCS iM iB iC p q bCurve ib ip iq hM hB hC
      hDM hBalg hCalg hp hq⟩

end HodgeAtoms.Stack
