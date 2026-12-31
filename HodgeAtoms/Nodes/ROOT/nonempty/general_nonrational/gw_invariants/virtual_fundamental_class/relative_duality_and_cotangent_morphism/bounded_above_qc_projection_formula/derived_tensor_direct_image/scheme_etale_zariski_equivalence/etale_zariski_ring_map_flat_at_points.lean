module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_etale_zariski_equivalence.etale_zariski_module_adjunction
public import TauCeti.RingTheory.StrictHenselization.Map
import TauCeti.RingTheory.Etale.IndEtale
import TauCeti.RingTheory.StrictHenselization.IndEtale

public section

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open HodgeAtoms.Stack TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.SchemeEtaleZariski

universe u

/-- For every point of a scheme, the map from the local ring at the point to its strict
henselization at a separable closure of the residue field is flat. These are the stalk ring
maps of `etaleZariskiRingMap X` at geometric points of the small étale site. -/
@[blueprint "etale_zariski_ring_map_flat_at_points"]
theorem etaleZariskiRingMap_flat_at_points (X : Scheme.{u}) (x : X) :
    RingHom.Flat
        (algebraMap (X.presheaf.stalk x)
          (TauCeti.StrictHenselization.algebra (X.presheaf.stalk x)
            (SeparableClosure (IsLocalRing.ResidueField (X.presheaf.stalk x))))) :=
  RingHom.flat_algebraMap_iff.mpr TauCeti.Algebra.IndEtale.flat

end HodgeAtoms.SchemeEtaleZariski
