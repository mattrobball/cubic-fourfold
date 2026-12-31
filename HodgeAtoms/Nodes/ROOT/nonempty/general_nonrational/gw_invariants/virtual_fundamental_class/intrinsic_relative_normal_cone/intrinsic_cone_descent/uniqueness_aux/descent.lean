module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.closed_substack_etale_descent_poset_unique
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.closed_substack_etale_descent_effectivity_local_membership
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_posets_public.ClosedSubstack
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.pointed_contracting_a1_action
public import Mathlib.AlgebraicGeometry.Sites.Etale
public import TauCeti.CategoryTheory.Sites.Descent.IsStack
public import TauCeti.AlgebraicGeometry.Sites.Fpqc

public noncomputable section

open CategoryTheory Bicategory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack HodgeAtoms.Cones
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.IntrinsicConeDescent

universe u

set_option quotPrecheck false

local notation "fibre(" W ", " T ")" => (W).toSchPseudofunctor.obj ⟨op T⟩
local notation "atTest(" f ", " T ")" => ((f).app ⟨op T⟩).toFunctor
set_option hygiene false in
local notation "fst[" f ", " g "]" => TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f g
set_option hygiene false in
local notation "snd[" f ", " g "]" => TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f g
local notation "restrict(" W ", " f ", " z ")" =>
  ((W).toSchPseudofunctor.map (f).op.toLoc).toFunctor.obj (z)

/-- A closed substack is determined by its pullbacks to a jointly surjective étale family.
This version does not require the ambient stacks to be algebraic. -/
theorem ClosedSubstack.prop_iff_of_etaleCover
    {Z : StackInGroupoids.{u}} (E : HodgeAtoms.Stack.ClosedSubstack Z)
    {T : Scheme.{u}} (R : Scheme.Cover.{u, u} Scheme.etalePrecoverage T)
    (z : Z.toSchPseudofunctor.obj ⟨op T⟩) :
    E.objects.prop ⟨op T⟩ z ↔
      ∀ a : R.I₀, E.objects.prop ⟨op (R.X a)⟩
        ((Z.toSchPseudofunctor.map (R.f a).op.toLoc).toFunctor.obj z) := by
  haveI : E.objects.IsClosedUnderIsomorphisms := E.isClosedUnderIsomorphisms
  haveI : E.objects.IsClosedUnderMapObj := E.isClosedUnderMapObj
  have hloc : SmoothArtin.IsLocalObjectProperty Scheme.etaleTopology E.objects := by
    haveI : E.objects.IsClosedUnderIsomorphisms := E.isClosedUnderIsomorphisms
    haveI : E.objects.IsClosedUnderMapObj := E.isClosedUnderMapObj
    haveI : Z.toSchPseudofunctor.IsStack Scheme.fppfTopology := Z.isStack
    haveI : Z.toSchPseudofunctor.IsStack Scheme.etaleTopology :=
      Pseudofunctor.IsStack.of_le AlgebraicGeometry.Scheme.etaleTopology_le_fppfTopology
    haveI : E.objects.fullsubcategory.IsStack Scheme.fppfTopology := E.isStack
    haveI : E.objects.fullsubcategory.IsStack Scheme.etaleTopology :=
      Pseudofunctor.IsStack.of_le AlgebraicGeometry.Scheme.etaleTopology_le_fppfTopology
    exact (SmoothArtin.local_saturated_predicates Scheme.etaleTopology
      (fun S => Z.isGroupoid S.unop) E.objects).1.mp inferInstance
  constructor
  · intro hz a
    exact E.objects.map_obj hz (R.f a).op.toLoc
  · intro hz
    have hS : Sieve.generate (Presieve.ofArrows R.X R.f) ∈ Scheme.etaleTopology T :=
      (Scheme.mem_grothendieckTopology_iff (P := @Etale)).mpr ⟨R, Sieve.le_generate _⟩
    refine hloc z _ hS ?_
    rintro T' _ ⟨_, g, _, ⟨a⟩, rfl⟩
    have h1 := E.objects.map_obj (hz a) g.op.toLoc
    exact (E.objects.prop _).prop_of_iso
      (((Cat.Hom.toNatIso (Z.toSchPseudofunctor.mapComp (R.f a).op.toLoc
        g.op.toLoc)).app z).symm) h1

end HodgeAtoms.IntrinsicConeDescent
