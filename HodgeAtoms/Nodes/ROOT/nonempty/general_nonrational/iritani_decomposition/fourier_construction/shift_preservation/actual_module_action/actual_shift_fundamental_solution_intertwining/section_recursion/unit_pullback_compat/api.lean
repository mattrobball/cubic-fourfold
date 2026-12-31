module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.pullback.api
import all HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.pullback

public noncomputable section

open CategoryTheory

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false
set_option autoImplicit false

/-- The map from representative pairs to the common cover, factoring through the
balanced product, is a quotient map: the cover topology is the quotient topology. -/
@[blueprint "HodgeAtoms.torusBorelRoof_cast_isQuotientMap_mk"]
theorem torusBorelRoof_cast_isQuotientMap_mk {ι κ Y : Type} [Finite ι] [Finite κ]
    [TopologicalSpace Y] [MulAction (ι → ℂˣ) Y] (φ : (ι → ℂˣ) →* (κ → ℂˣ)) (n : ℕ) :
    letI := torusRoofAction (Y := Y) φ n
    Topology.IsQuotientMap (fun q : TorusVectors ι n × (TorusVectors κ n × Y) =>
      cast (torusBorelRoof_carrier_eq φ n).symm
        (TauCeti.BalancedProduct.mk (ι → ℂˣ) q.1 q.2)) :=
  isQuotientMap_quotient_mk'

end HodgeAtoms
