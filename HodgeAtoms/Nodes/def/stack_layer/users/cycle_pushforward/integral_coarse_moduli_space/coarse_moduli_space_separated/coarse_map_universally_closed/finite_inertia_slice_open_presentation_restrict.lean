module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
public import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection
public import HodgeAtoms.Nodes.«def».stack_layer.space_representation
public import HodgeAtoms.Nodes.«def».stack_layer.stabilizer_preserving
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.representable_open_immersion
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.stack_points_map_continuous
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.OpenImmersion
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.finite_inertia_slice_open_substack_data
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.finite_inertia_slice_restricted_scheme_pullback
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.finite_inertia_slice_restricted_space_rep
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.finite_inertia_slice_open_substack_representable
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.finite_inertia_slice_open_points_lift
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.finite_inertia_slice_open_stabilizer

/-!
# Restricting a finite groupoid presentation to a saturated open (Stacks 0DUE, second step)

Given a presentation `R0 ⇒ U0` of an algebraic stack `W0` by schemes, with finite, flat,
locally finitely presented source and target, and a saturated open subscheme `U` of `U0` for
the atlas `a0 : h_U0 ⟶ W0`, the open substack `W` of `W0` cut out by `U` inherits a finite
groupoid presentation `R ⇒ U`: saturation says the source and target inverse images of `U`
in `R0` agree, finiteness, flatness and local finite presentation are stable under base
change along the open immersion `U ⟶ U0`, and the atlas and the morphism to `X` restrict.
When moreover every object of `W0` whose lifts to `U0` factor through `U` is one at which
`f0 : W0 ⟶ X` is bijective on automorphism groups, the restricted morphism `W ⟶ X` is
stabilizer-preserving.
-/

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Given `W0` presented by a finite groupoid `R0 ⇒ U0` whose projections are finite, flat,
and locally of finite presentation, an atlas `a0 : h_U0 ⟶ W0` surjective on points, a
saturated open subscheme `U` of `U0` (still open in an affine scheme), a representable,
etale morphism `f0 : W0 ⟶ X`, and the locus property that every object of `W0` whose lifts
to `U0` factor through `U` has `f0` bijective on automorphism groups, there is an open
substack `W` of `W0` with the restricted finite groupoid presentation `R ⇒ U`, whose atlas
is flat and locally of finite presentation on some etale presentation and surjective on
points, such that the inclusion `W ⟶ W0` is a representable open immersion (an open
substack inclusion) whose projections are etale on some etale presentation, the composite
`W ⟶ W0 ⟶ X` is stabilizer-preserving, and every `U`-point over a field spectrum lifts to `W` mapping to its
image in `W0` (Stacks Project, Tag 0DUE, second step: the presentation restricts to the open
substack cut out by the invariant open). -/
@[blueprint "finite_inertia_slice_open_presentation_restrict"]
theorem finiteInertia_sliceOpenPresentationRestrict (X W0 : StackInGroupoids.{u})
    (hW0 : IsAlgebraicStack W0)
    (U0 : Scheme.{u})
    (a0 : StackInGroupoids.Hom (schemeStack U0) W0)
    (ha0flat : IsRepresentableWith
      (HoldsViaSome (@Flat ⊓ @LocallyOfFinitePresentation)) a0)
    (R0rep : SpaceRep a0 a0) (R0 : Scheme.{u})
    (ε : yoneda.obj R0 ≅ R0rep.space) (s t : R0 ⟶ U0)
    (hs : ε.hom ≫ R0rep.toSource = yoneda.map s)
    (ht : ε.hom ≫ R0rep.toBase = yoneda.map t)
    (hsfin : IsFinite s) (htfin : IsFinite t)
    (hsflat : Flat s) (htflat : Flat t)
    (hslfp : LocallyOfFinitePresentation s) (htlfp : LocallyOfFinitePresentation t)
    (f0 : StackInGroupoids.Hom W0 X)
    (hf0et : IsRepresentableWith (HoldsViaSome @Etale) f0)
    (ha0surj : ∀ y : dmFiniteTypeProperStacks.points W0,
      y ∈ Set.range (Classical.choose (stackPoints_map_continuous a0)))
    (U : Scheme.{u}) (o : U ⟶ U0) (A : Scheme.{u}) (i : U ⟶ A)
    (ho : IsOpenImmersion o) (hA : IsAffine A) (hi : IsOpenImmersion i)
    (hsat : ∀ (T : Scheme.{u}) (u₁ u₂ : T ⟶ U0),
      Nonempty ((((HodgeAtoms.Stack.ofPresheafHom (yoneda.map u₁)).vcomp a0).app
          ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T))) ≅
        (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map u₂)).vcomp a0).app
          ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T)))) →
      ((∃ w : T ⟶ U, w ≫ o = u₁) ↔ ∃ w : T ⟶ U, w ≫ o = u₂))
    (hlocus : ∀ (T : Scheme.{u}) (y : W0.toSchPseudofunctor.obj ⟨op T⟩),
      (∀ (S : Scheme.{u}) (g : S ⟶ T) (u : S ⟶ U0),
        Nonempty (((W0.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj y) ≅
          (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map u)).vcomp a0).app
            ⟨op S⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 S)))) →
        ∃ w : S ⟶ U, w ≫ o = u) →
      Function.Bijective
        (fun (α : y ⟶ y) => (f0.app ⟨op T⟩).toFunctor.map α)) :
    ∃ (W : StackInGroupoids.{u}) (ι : StackInGroupoids.Hom W W0)
      (a : StackInGroupoids.Hom (schemeStack U) W)
      (Rrep : SpaceRep a a) (R : Scheme.{u})
      (ε' : yoneda.obj R ≅ Rrep.space) (s' t' : R ⟶ U),
      IsAlgebraicStack W ∧
      ε'.hom ≫ Rrep.toSource = yoneda.map s' ∧
      ε'.hom ≫ Rrep.toBase = yoneda.map t' ∧
      IsFinite s' ∧ IsFinite t' ∧
      Flat s' ∧ Flat t' ∧
      LocallyOfFinitePresentation s' ∧ LocallyOfFinitePresentation t' ∧
      IsRepresentableWith (HoldsViaSome (@Flat ⊓ @LocallyOfFinitePresentation)) a ∧
      IsRepresentableWith (HoldsViaSome @Etale) ι ∧
      representableOpenImmersion W0.toSchPseudofunctor W.toSchPseudofunctor ι ∧
      IsStabilizerPreserving (ι.vcomp f0) ∧
      (∀ y : dmFiniteTypeProperStacks.points W,
        y ∈ Set.range (Classical.choose (stackPoints_map_continuous a))) ∧
      (∀ (Sy : Scheme.{u}) (_hSy : IsSpecOfField Sy) (v : Sy ⟶ U),
        ∃ ow : W.toSchPseudofunctor.obj ⟨op Sy⟩, Nonempty
          ((ι.app ⟨op Sy⟩).toFunctor.obj ow ≅
            (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map (v ≫ o))).vcomp a0).app
              ⟨op Sy⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 Sy))))) := by
  obtain ⟨W, ι, a, hcart, haι, hfac, hlift, hff⟩ :=
    finiteInertia_sliceOpenSubstackData W0 U0 a0 U o ho hsat
  obtain ⟨R, ρ, s', t', hρs, hρt, hsfin', htfin', hsflat', htflat', hslfp', htlfp', hR⟩ :=
    finiteInertia_sliceRestrictedSchemePullback W0 U0 a0 R0rep R0 ε s t hs ht hsfin htfin
      hsflat htflat hslfp htlfp U o ho hsat
  obtain ⟨Rrep, ε', hs', ht'⟩ :=
    finiteInertia_sliceRestrictedSpaceRep W0 W U0 a0 U o R0rep R0 ε s t hs ht ι a haι hff
      R ρ s' t' hρs hρt hR
  obtain ⟨hW, haflat, hιet, hιopen⟩ :=
    finiteInertia_sliceOpenSubstackRepresentable W0 hW0 U0 a0 ha0flat ha0surj U o ho W ι a
      hcart hfac hlift hff hsat
  obtain ⟨hasurj, hfield⟩ :=
    finiteInertia_sliceOpenPointsLift W0 U0 a0 ha0surj U o ho hsat W ι a hcart haι hfac hlift hff
  have hstab := finiteInertia_sliceOpenStabilizer X W0 f0 U0 a0 U o hlocus W ι hfac hff
  exact ⟨W, ι, a, Rrep, R, ε', s', t', hW, hs', ht', hsfin', htfin', hsflat', htflat',
    hslfp', htlfp', haflat, hιet, hιopen, hstab, hasurj, hfield⟩

end HodgeAtoms.Stack
