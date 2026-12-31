module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.rigid_atlas.finite_diagonal.stable_map_slice_finite_isom
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.rigid_atlas.finite_diagonal.stable_map_slice_finite_isom
import HodgeAtoms.Nodes.Concepts.fppf_torsor_section_trivialization

public section

open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

namespace HodgeAtoms.Stack

universe u

/-- Forward map of `quotientTrivIso`: `G` acts on the chosen section. -/
theorem quotientTrivIso_hom {S : Scheme.{u}} {G P T : Over S} [GrpObj G] [ModObj G P]
    (x : QuotientStackObj G P T) (s : T ⟶ x.E) (hs : s ≫ x.π = 𝟙 T) :
    (quotientTrivIso x s hs).hom = (G ◁ s) ≫ γ[G, x.E] :=
  fppfTorsorSectionTrivializationIso_hom x.π s hs

end HodgeAtoms.Stack
