module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.two_fibre_product_snd_is_representable_with_smooth
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_of_comp
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.finite_product_locally_finite_type
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.smooth_artin_stack_definition

/-!
# A representable flat morphism of stacks is flat in the native sense
-/

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms.Stack

/-- A morphism of stacks in groupoids that is representable by algebraic spaces with flat
projections is flat in the native sense: tested on every scheme over the target and every étale
surjective scheme atlas of the fibre product. -/
@[blueprint "native_flat_of_representable_flat"]
theorem isFlatMorphismDMStacks_of_isRepresentableWith {X Y : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom X Y) (hf : IsRepresentableWith (HoldsViaSome @Flat) f) :
    IsFlatMorphismDMStacks f := by
  intro T t U p hpE _hpS
  refine ((scheme_agreement _).2.2.1).mp ?_
  rw [yoneda.map_preimage]
  refine holdsViaSome_homOfStrongTrans
    (X := TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj U) _ ?_
  have hsndRep := twoFibreProductSnd_isRepresentableWith (X := X) (S := Y) (H := schemeStack T)
    f t hf
  refine compositionRepresentable_of_comp ?_ p _ hpE hsndRep
  intro A B C k l hk hl
  have : Etale k := hk
  have : Flat l := hl
  exact MorphismProperty.comp_mem (W := @Flat) k l inferInstance inferInstance

end HodgeAtoms.Stack
