module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.morphism_pair
public import Mathlib.CategoryTheory.Abelian.Opposite
public import Mathlib.CategoryTheory.Sites.Continuous
public import Mathlib.CategoryTheory.Sites.DenseSubsite.SheafEquiv
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Defs

@[expose] public section

open CategoryTheory
open TauCeti.SheafOfModules (ringCatSheaf)

universe w

namespace CategoryTheory.Sheaf

variable {C D : Type w} [Category.{w} C] [Category.{w} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}

/-- For a ringed-topos morphism φ, the morphism of sheaves of rings on (D, K) from the inverse-image ring sheaf f⁻¹R to the identity pushforward of S obtained by forgetting commutativity in φ.structureMap and composing with pushforward₀. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1_ring_map"]
noncomputable def modulePullbackRingMap
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    (φ : RingedToposMorphism R S) :
    ringCatSheaf ((ringedInverseImage φ.geometric).obj R) ⟶
      ((Functor.id D).sheafPushforwardContinuous RingCat.{w} K K).obj (ringCatSheaf S) :=
  (sheafCompose K (forget₂ CommRingCat RingCat.{w})).map φ.structureMap ≫
    (Functor.sheafPushforwardContinuousId RingCat.{w} K).inv.app (ringCatSheaf S)

end CategoryTheory.Sheaf
