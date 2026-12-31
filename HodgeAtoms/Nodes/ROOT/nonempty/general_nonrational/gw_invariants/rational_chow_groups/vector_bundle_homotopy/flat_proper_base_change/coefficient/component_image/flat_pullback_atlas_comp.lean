module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.component_image.flat_pullback_phi_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.component_image.flat_pullback_phi_rep
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_surjective
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack

public section

open CategoryTheory AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Refining an étale chart of a fiber product by an étale atlas of the closed base substack
gives an étale chart of the pulled-back substack on the same scheme. -/
@[blueprint "flat_pullback_atlas_comp"]
theorem flatPullbackAtlasComp
    {B : Scheme.{u}} {X Y : StackOver B}
    (f : StackOver.Hom X Y) (V : IntegralClosedSubstack Y)
    {T U : Scheme.{u}}
    (t : (schemeStack T).toSchPseudofunctor.StrongTrans
      V.W.toStack.toSchPseudofunctor)
    (htE : IsRepresentableWith (HoldsViaSome @Etale) t)
    (htS : IsRepresentableWith (HoldsViaSome @Surjective) t)
    (p : (schemeStack U).toSchPseudofunctor.StrongTrans
      (TauCeti.Stack.twoFiberProduct.{u + 1, u} f.left (t.vcomp (V.W.inclusionOver Y).left)))
    (hpE : IsRepresentableWith (HoldsViaSome @Etale) p)
    (hpS : IsRepresentableWith (HoldsViaSome @Surjective) p) :
    ∃ q : (schemeStack U).toSchPseudofunctor.StrongTrans
      (TauCeti.Stack.twoFiberProduct.{u + 1, u} f.left (V.W.inclusionOver Y).left),
      IsRepresentableWith (HoldsViaSome @Etale) q ∧
      IsRepresentableWith (HoldsViaSome @Surjective) q := by
  let fL := f.left
  let inclL := (V.W.inclusionOver Y).left
  obtain ⟨φ, aIso, bIso, hComp⟩ := flatPullbackPhiLift fL inclL t
  have hFgroup : IsGroupoidValued X.X.toSchPseudofunctor := fun S => X.X.isGroupoid S
  obtain ⟨hφE, hφS⟩ := flatPullbackPhiRep fL inclL t hFgroup htE htS φ aIso bIso hComp
  let q := p.vcomp φ
  have hEt : IsRepresentableWith (HoldsViaSome @Etale) q :=
    compositionRepresentableEtale p φ hpE hφE
  have hSurj : IsRepresentableWith (HoldsViaSome @Surjective) q :=
    compositionRepresentableSurjective p φ hpE hpS hφS
  exact ⟨q, hEt, hSurj⟩

end HodgeAtoms.Stack
