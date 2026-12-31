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
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.descent_along_local_lifts
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.finite_inertia_slice_quotient_map_descent_lift
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.finite_inertia_slice_quotient_map_descent_theta

/-!
# Descent of a morphism along the quotient atlas

Step of `finite_inertia_slice_quotient_map` (Stacks Project, Morphisms of Stacks,
Tag 0DU2): the morphism `a' : h_U' ⟶ X` descends along the quotient atlas
`a0 : h_U' ⟶ W0 = [U'/P]` because the subgroupoid inclusion `ι : P ⟶ R'` identifies
the descent datum of `a'` along `a0`.
-/

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Limits

namespace HodgeAtoms.Stack

universe u

/-- Descent along the quotient atlas: given a presentation of `W0` by the groupoid
`P ⇒ U'` (atlas `a0` representable by algebraic spaces flat and locally of finite
presentation and surjective on some etale presentation, self 2-fibre product
represented by `P` through the canonical groupoid structure, matching unit, inverse
and composition), a morphism `a' : h_U' ⟶ X` whose relation is represented
by a scheme `R'` with its canonical groupoid structure (again matching unit, inverse
and composition), and a homomorphism of groupoids `ι : P ⟶ R'` transporting source
and target, the morphism `a'` descends along `a0`: there is `f0 : W0 ⟶ X` and an
invertible modification identifying the composite of `a0` with `f0` with `a'`, such
that for every `T` and every `p : T ⟶ P` the modification intertwines on arrows:
`f0` of the isomorphism in `W0` attached to `p` by the representation, followed by
`η` at the target component, equals the isomorphism in `X` attached to `p ≫ ι` by
the representation of `a'`, after `η` at the source component (the source and target
components of the two representing pullback objects being identified). -/
@[blueprint "finite_inertia_slice_quotient_map_descent"]
theorem finiteInertia_sliceQuotientMapDescent (X : StackInGroupoids.{u})
    (U' P : Scheme.{u}) (GP : AffineSchemeGroupoid U' P)
    (W0 : StackInGroupoids.{u})
    (a0 : StackInGroupoids.Hom (schemeStack U') W0)
    (R0rep : SpaceRep a0 a0) (ε : yoneda.obj P ≅ R0rep.space)
    (hεs : ε.hom ≫ R0rep.toSource = yoneda.map GP.source)
    (hεt : ε.hom ≫ R0rep.toBase = yoneda.map GP.target)
    (ha0 : IsRepresentableWith
      (HoldsViaSome (@Flat ⊓ @LocallyOfFinitePresentation)) a0)
    (ha0surj : IsRepresentableWith (HoldsViaSome @Surjective) a0)
    (hmatch0 : SpaceRepGroupoidMatch R0rep ε GP)
    (a' : StackInGroupoids.Hom (schemeStack U') X)
    (R'rep : SpaceRep a' a') (R' : Scheme.{u}) (ε' : yoneda.obj R' ≅ R'rep.space)
    (s' t' : R' ⟶ U')
    (hε's : ε'.hom ≫ R'rep.toSource = yoneda.map s')
    (hε't : ε'.hom ≫ R'rep.toBase = yoneda.map t')
    (GR' : AffineSchemeGroupoid U' R') (hGR's : GR'.source = s') (hGR't : GR'.target = t')
    (hmatch' : SpaceRepGroupoidMatch R'rep ε' GR')
    (ι : P ⟶ R')
    (hGPs : ι ≫ s' = GP.source) (hGPt : ι ≫ t' = GP.target)
    (hunit : GP.unit ≫ ι = GR'.unit)
    (hinv : GP.inverse ≫ ι = ι ≫ GR'.inverse)
    (hcomp : ∀ {T : Scheme.{u}} (p q : T ⟶ P) (h : p ≫ GP.target = q ≫ GP.source),
      pullback.lift (p ≫ ι) (q ≫ ι)
          (by simpa only [Category.assoc, hGR't, hGR's, hGPt, hGPs] using h) ≫
          GR'.composition =
        pullback.lift p q h ≫ GP.composition ≫ ι) :
    ∃ f0 : StackInGroupoids.Hom W0 X,
      ∃ η : Pseudofunctor.StrongTrans.Modification (a0.vcomp f0) a',
        (∀ (T : Scheme.{u})
          (a : (schemeStack U').toSchPseudofunctor.obj (.mk (op T))),
          IsIso ((η.app (.mk (op T))).toNatTrans.app a)) ∧
        ∀ {T : Scheme.{u}} (p : T ⟶ P)
          (hsrc : (R0rep.objOf (ε.hom.app (Opposite.op T) p)).fst =
            (R'rep.objOf (ε'.hom.app (Opposite.op T) (p ≫ ι))).fst)
          (htgt : (R0rep.objOf (ε.hom.app (Opposite.op T) p)).snd =
            (R'rep.objOf (ε'.hom.app (Opposite.op T) (p ≫ ι))).snd),
          (f0.app ⟨Opposite.op T⟩).toFunctor.map
              (R0rep.objOf (ε.hom.app (Opposite.op T) p)).iso.hom ≫
            (η.app (.mk (Opposite.op T))).toNatTrans.app
              (R0rep.objOf (ε.hom.app (Opposite.op T) p)).snd =
          (η.app (.mk (Opposite.op T))).toNatTrans.app
              (R0rep.objOf (ε.hom.app (Opposite.op T) p)).fst ≫
            (eqToIso (congrArg ((a'.app ⟨Opposite.op T⟩).toFunctor.obj) hsrc) ≪≫
              (R'rep.objOf (ε'.hom.app (Opposite.op T) (p ≫ ι))).iso ≪≫
              (eqToIso (congrArg ((a'.app ⟨Opposite.op T⟩).toFunctor.obj) htgt)).symm).hom := by
  obtain ⟨θ, hθnat, hθcoc, hθform⟩ :=
    finiteInertia_sliceQuotientMapDescentTheta X U' P GP W0 a0 R0rep ε hεs hεt hmatch0 a'
      R'rep R' ε' s' t' hε's hε't GR' hGR's hGR't hmatch' ι hGPs hGPt hunit hinv hcomp
  obtain ⟨f0, η, hηiso, hcompat⟩ :=
    descentAlongLocalLifts a0 a'
      (finiteInertia_sliceQuotientMapDescentLift U' W0 a0 ha0 ha0surj) θ hθnat hθcoc
  refine ⟨f0, η, hηiso, ?_⟩
  intro T p hsrc htgt
  have h := hcompat (R0rep.objOf (ε.hom.app (Opposite.op T) p)).iso
  rw [hθform p hsrc htgt] at h
  simpa using h

end HodgeAtoms.Stack
