module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.stack_big_flat_site
public import Mathlib.CategoryTheory.Category.ULift
public import Mathlib.CategoryTheory.Sites.Over
public import Mathlib.CategoryTheory.Sites.DenseSubsite.InducedTopology
public import Mathlib.CategoryTheory.Sites.Equivalence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.site_equivalence

public section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry Opposite

namespace HodgeAtoms.Stack

/-- Membership of a sieve on an object of the small total category of a stack over a base in the
big flat topology is detected by its pushforward along the projection to the base. -/
theorem bigFlat_mem_iff_pushforward_scheme {S : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1})
    [∀ T : Over S, IsGroupoid (F.obj ⟨op T⟩)] (site : StackBigFlatSite S F)
    (Y : AsSmall.{1} F.CoGrothendieck) (R : Sieve Y) :
    R ∈ (AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _).inducedTopology site.siteTopology Y ↔
    R.functorPushforward (AsSmall.down ⋙ Pseudofunctor.CoGrothendieck.forget F ⋙ Over.forget S) ∈
      Scheme.fppfTopology (AsSmall.down.obj Y).base.left := by
  have : (AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ F.CoGrothendieck).IsEquivalence :=
    (AsSmall.equiv (C := F.CoGrothendieck)).isEquivalence_inverse
  rw [Functor.mem_inducedTopology_iff_of_isCoverDense]
  rw [site.siteTopology_eq]
  rw [cotangentForget_mem_inducedTopology_iff]
  rw [Sieve.functorPushforward_comp, Sieve.functorPushforward_comp]
  exact Iff.rfl

end HodgeAtoms.Stack
