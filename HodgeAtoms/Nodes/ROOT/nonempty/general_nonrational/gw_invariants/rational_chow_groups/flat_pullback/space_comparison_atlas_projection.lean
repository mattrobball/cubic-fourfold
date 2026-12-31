module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.component_image.flat_pullback_phi_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.component_image.flat_pullback_phi_rep
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_surjective
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api
import HodgeAtoms.Nodes.«def».chow.stack_point_of_object.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.api.realization_bundle

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false in
/-- The composite atlas of the inverse image has the same point map to the ambient source. -/
@[blueprint "dm_stack_space_comparison_atlas_projection"]
theorem space_comparison_atlas_projection
    {B : Scheme.{u}} {X Y : StackOver B} (f : StackOver.Hom X Y)
    (V : IntegralClosedSubstack Y) {T U : Scheme.{u}}
    (t : StackInGroupoids.Hom (schemeStack T) V.W.toStack)
    (htE : IsRepresentableWith (HoldsViaSome @Etale) t)
    (htS : IsRepresentableWith (HoldsViaSome @Surjective) t)
    (p : (schemeStack U).toSchPseudofunctor.StrongTrans
      (TauCeti.Stack.twoFiberProduct.{u + 1, u} f.left (t.vcomp (V.W.inclusionOver Y).left)))
    (hpE : IsRepresentableWith (HoldsViaSome @Etale) p)
    (hpS : IsRepresentableWith (HoldsViaSome @Surjective) p) :
    ∃ q : (schemeStack U).toSchPseudofunctor.StrongTrans
      (TauCeti.Stack.twoFiberProduct.{u + 1, u} f.left (V.W.inclusionOver Y).left),
      IsRepresentableWith (HoldsViaSome @Etale) q ∧
      IsRepresentableWith (HoldsViaSome @Surjective) q ∧
      ∀ a : U,
        dmFiniteTypeProperStacks.pointOfScheme X.X U
            (q.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f.left (V.W.inclusionOver Y).left)) a =
          dmFiniteTypeProperStacks.pointOfScheme X.X U
            (p.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f.left
              (t.vcomp (V.W.inclusionOver Y).left))) a := by
  let fL := f.left
  let incl := (V.W.inclusionOver Y).left
  obtain ⟨φ, hfst, hsnd, hcomm⟩ := flatPullbackPhiLift fL incl t
  obtain ⟨hφE, hφS⟩ := flatPullbackPhiRep fL incl t
    (fun S => X.X.isGroupoid S) htE htS φ hfst hsnd hcomm
  refine ⟨p.vcomp φ, compositionRepresentableEtale p φ hpE hφE,
    compositionRepresentableSurjective p φ hpE hpS hφS, fun a => ?_⟩
  rw [dmFiniteTypeProperStacks_pointOfScheme, dmFiniteTypeProperStacks_pointOfScheme,
    StackPoints.ofScheme_eq_ofObj, StackPoints.ofScheme_eq_ofObj,
    StackPoints.ofObj_eq_quot_mk, StackPoints.ofObj_eq_quot_mk]
  let idU : (schemeStack U).toSchPseudofunctor.obj (.mk (op U)) := ⟨⟨𝟙 U⟩⟩
  let w := (p.app (.mk (op U))).toFunctor.obj idU
  let e := (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp hfst (.mk (op U)))).app w
  let S := Spec (U.residueField a)
  let hS : IsSpecOfField S := ⟨U.residueField a, Field.toIsField _, ⟨Iso.refl _⟩⟩
  refine Quot.sound ⟨S, hS, 𝟙 S, 𝟙 S, ⟨?_⟩⟩
  exact (X.X.toSchPseudofunctor.map (𝟙 S).op.toLoc).toFunctor.mapIso
    ((X.X.toSchPseudofunctor.map (U.fromSpecResidueField a).op.toLoc).toFunctor.mapIso e)

end HodgeAtoms.Stack
