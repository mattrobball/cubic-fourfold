module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_universal_curve
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comm_ring
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_direct_image
import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_universal_curve_public.proj
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
public import TauCeti.CategoryTheory.Sites.CommRingCat

public noncomputable section

open CategoryTheory CategoryTheory.Sheaf AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

attribute [local irreducible] Sheaf.moduleDirectImage Sheaf.modulePullback

local notation "RingEt[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Oet[" X "]" => ringCatSheaf (RingEt[X])
set_option quotPrecheck false in
local notation "ModEt[" X "]" => SheafOfModules.{1} (Oet[X])

variable {Y : SmoothProjectiveComplexVariety} {n : ℕ}
  {β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)}

/-- The module `π_* f^* E` on the stable-map stack `M`, for a module `E` on the small
étale site of `Y`, the universal curve `π : U ⟶ M` and the universal map `f : U ⟶ Y`: the
three small étale ringed topoi are `(Sh(Y_et), O_Y)`, `(Sh(U_et), O_U)` and `(Sh(M_et), O_M)`
with `O_X = structureSheafCommRing X`. The induced étale ringed-topos morphism of `f` is the
geometric morphism `(Sh(U_et), O_U) ⟶ (Sh(Y_et), O_Y)` and that of `π` is
`(Sh(U_et), O_U) ⟶ (Sh(M_et), O_M)`; `f^* : Mod(O_Y) ⟶ Mod(O_U)` is the module pullback along
the induced morphism of `f`, and `π_* : Mod(O_U) ⟶ Mod(O_M)` is the module direct image along
the induced morphism of `π`. -/
@[blueprint "stable_map_universal_push_pull"]
def StableMapUniversalCurve.pushPull (U : StableMapUniversalCurve Y n β)
    (hM : IsDeligneMumford (stableMapDMRealization Y n β).X)
    (E : ModEt[schemeStack Y.scheme]) : ModEt[(stableMapDMRealization Y n β).X] :=
  (Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism U.proj hM U.isDeligneMumford)).obj
    ((Sheaf.modulePullback (RingEt[schemeStack Y.scheme]) (RingEt[U.curve])
      (inducedEtaleRingedToposMorphism U.f (schemeStack_isDeligneMumford Y.scheme)
        U.isDeligneMumford)).obj E)

end HodgeAtoms.Stack
