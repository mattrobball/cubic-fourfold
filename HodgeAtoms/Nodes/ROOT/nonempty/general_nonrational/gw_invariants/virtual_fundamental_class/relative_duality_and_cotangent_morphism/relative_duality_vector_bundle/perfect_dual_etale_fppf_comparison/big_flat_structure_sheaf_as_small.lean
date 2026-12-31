module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Sites.Equivalence
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.stack_big_flat_site
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.comm_ring_sheaf_universe_lift

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite

namespace HodgeAtoms.Stack.StackBigFlatSite

universe v u w

/-- The big fppf structure sheaf with its site and ring values in a common universe. -/
@[blueprint "big_flat_structure_sheaf_as_small"]
def structureSheafAsSmall {S : Scheme.{0}}
    {F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{v, u}}
    [∀ T : Over S, IsGroupoid (F.obj ⟨op T⟩)]
    (site : StackBigFlatSite S F) :
    Sheaf ((AsSmall.down : AsSmall.{w} (Pseudofunctor.CoGrothendieck F) ⥤ _).inducedTopology
      site.siteTopology)
      CommRingCat.{max 1 v u w} :=
  let e : Pseudofunctor.CoGrothendieck F ≌ AsSmall.{w} (Pseudofunctor.CoGrothendieck F) :=
    AsSmall.equiv
  (e.sheafCongr site.siteTopology (e.inverse.inducedTopology site.siteTopology)
    CommRingCat.{max 1 v u w}).functor.obj
    (commRingSheafUniverseLift.{max 1 u, v, 0, max 1 v u w} site.carrierSheaf)

end HodgeAtoms.Stack.StackBigFlatSite
