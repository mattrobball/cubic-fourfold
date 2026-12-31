module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.frame_torsor.torsor_and_induced_frame.unit_bijective

public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry

namespace HodgeAtoms

universe u

/-- For a genus-zero prestable family, pullback of functions on every base open is an isomorphism. -/
theorem isIso_app_of_genusZero {X S : Scheme.{u}} (π : X ⟶ S) [PrestableFamily π]
    (hgenus : Stack.GenusZero π) (W : S.Opens) : IsIso (π.app W) :=
  (ConcreteCategory.isIso_iff_bijective (π.app W)).mpr (genusZero_app_bijective π hgenus W)

end HodgeAtoms
