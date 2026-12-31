module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_substack_over
public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.generic_stabilizer_order.open_substack_of_open
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.closed_substack_etale_descent_artin_property
public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- A closed substack of a Deligne–Mumford stack is Deligne–Mumford over the same base. -/
@[blueprint "localization_closed_dm"]
theorem chowLocalizationClosedDM
    {B : Scheme} (X : StackOver B)
    (Z₀ : ClosedSubstack X.X)
    (hXdm : IsDeligneMumford X.X) :
    IsDeligneMumford (Z₀.toStackOver X).X := by
  let P : X.X.toSchPseudofunctor.ObjectProperty := Z₀.objects
  haveI hPiso : P.IsClosedUnderIsomorphisms := Z₀.isClosedUnderIsomorphisms
  haveI hPmap : P.IsClosedUnderMapObj := Z₀.isClosedUnderMapObj
  have hStack : P.fullsubcategory.IsStack Scheme.fppfTopology := Z₀.isStack
  have hclosed : IsClosedImmersion (X := Z₀.toStack) (Y := X.X) P.ι :=
    Z₀.isClosedImmersion
  have hAlg : IsAlgebraicStack Z₀.toStack :=
    (HodgeAtoms.IntrinsicConeDescent.closedSubstack_etale_descent_artin_property
      hXdm.isAlgebraicStack Z₀).1
  obtain ⟨U, p, hpEt, hpSurj⟩ := hXdm.exists_etale_atlas
  obtain ⟨R, hRclosed⟩ := hclosed.2.2 U p
  obtain ⟨U_W, j, fst, hpb⟩ := hRclosed.1 (𝟙 (yoneda.obj U))
  have hfst : IsIso fst := hpb.isIso_fst_of_isIso
  obtain ⟨pW, _, hrepW⟩ :=
    HodgeAtoms.Stack.IntegralSubstack.fullSubstack_pullback_atlas
      (Z := X) P hStack p j R (asIso fst).symm
      (hpb.w.trans (Category.comp_id _))
  have hpEtW : IsRepresentableWith (HoldsViaSome @Etale) pW := hrepW _ hpEt
  have hpSurjW : IsRepresentableWith (HoldsViaSome @Surjective) pW := hrepW _ hpSurj
  exact ⟨hAlg, U_W, pW, hpEtW, hpSurjW⟩

end HodgeAtoms.Stack
