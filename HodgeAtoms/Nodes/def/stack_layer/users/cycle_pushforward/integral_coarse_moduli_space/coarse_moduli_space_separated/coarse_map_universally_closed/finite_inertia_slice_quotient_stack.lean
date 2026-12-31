module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
public import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import HodgeAtoms.Nodes.«def».stack_layer.space_representation
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.groupoid.AffineSchemeGroupoid
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.groupoid.SpaceRepGroupoidMatch
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.finite_inertia_slice_quotient_stack_space_rep
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.finite_inertia_slice_quotient_stack_representable

/-!
# The quotient stack of the finite groupoid, as a presented stack

Step of `finite_inertia_slice_quotient` (Stacks Project, Morphisms of Stacks, Lemma
101.32.2 (Tag 0DU2)): the quotient stack `[U'/P]` of the groupoid `P ⇒ U'` is a stack
in groupoids on all schemes whose atlas from `h_U'` has self 2-fibre product represented
by the scheme `P`, with the source and target of the representation the source and target
of `P`.
-/

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Limits

namespace HodgeAtoms.Stack

universe u

/-- The groupoid `P ⇒ U'` in schemes, with flat and locally finitely presented source and
target, presents a stack in groupoids `W0 = [U'/P]` on all schemes: its atlas
`a0 : h_U' ⟶ W0` exhibits `W0` as the quotient stack of `P ⇒ U'`, in that `a0` is
representable by algebraic spaces that are flat and locally of finite presentation on
some etale presentation and is surjective on some etale presentation, and the self
2-fibre product of `a0` is represented by the scheme `P` through the source and target
of `P`, with the unit, inverse and composition of `P` corresponding under the
representation to the identity, inverse and composite isomorphisms in the fibres of
`W0` ([node:space_rep_groupoid_match]) (Stacks Project, Tags 0DU2 and 06FI). -/
@[blueprint "finite_inertia_slice_quotient_stack"]
theorem finiteInertia_sliceQuotientStack (U' P : Scheme.{u})
    (GP : AffineSchemeGroupoid U' P)
    (hGPsflat : Flat GP.source) (hGPtflat : Flat GP.target)
    (hGPslfp : LocallyOfFinitePresentation GP.source)
    (hGPtlfp : LocallyOfFinitePresentation GP.target) :
    ∃ (W0 : StackInGroupoids.{u})
      (a0 : StackInGroupoids.Hom (schemeStack U') W0)
      (R0rep : SpaceRep a0 a0) (ε : yoneda.obj P ≅ R0rep.space),
      ε.hom ≫ R0rep.toSource = yoneda.map GP.source ∧
      ε.hom ≫ R0rep.toBase = yoneda.map GP.target ∧
      SpaceRepGroupoidMatch R0rep ε GP ∧
      IsRepresentableWith (HoldsViaSome (@Flat ⊓ @LocallyOfFinitePresentation)) a0 ∧
      IsRepresentableWith (HoldsViaSome @Surjective) a0 := by
  obtain ⟨W0, a0, R0rep, ε, hsource, htarget, hmatch, hlocal⟩ :=
    finiteInertia_sliceQuotientStackSpaceRep U' P GP
  obtain ⟨hflat, hsurj⟩ := finiteInertia_sliceQuotientStackRepresentable U' P GP
    hGPsflat hGPtflat hGPslfp hGPtlfp W0 a0 R0rep ε hsource htarget hmatch hlocal
  exact ⟨W0, a0, R0rep, ε, hsource, htarget, hmatch, hflat, hsurj⟩

end HodgeAtoms.Stack
