module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
public import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection
public import HodgeAtoms.Nodes.«def».stack_layer.space_representation
public import HodgeAtoms.Nodes.«def».stack_layer.stabilizer_preserving
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.stack_points_map_continuous
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.OpenImmersion
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.finite_inertia_slice_open_presentation_restrict
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.finite_inertia_slice_stabilizer_locus_open
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale

/-!
# Shrinking an etale chart to a stabilizer-preserving one (Stacks 0DUA)

Stacks Project, Morphisms of Stacks, Lemma 101.45.4 (Tag 0DUA), applied in the second step of
the proof of Lemma 106.13.8 (Tag 0DUE): for a representable, etale morphism `f0 : W0 ⟶ X` of
algebraic stacks with `X` of finite inertia (so the inertia of `X` is proper), the locus of
points of `W0` at which `f0` induces an isomorphism on automorphism groups is open; shrinking
`W0` to the corresponding open substack makes `f0` stabilizer-preserving. In the situation of
Tag 0DUE the open substack is cut out by an invariant open subscheme of the presenting atlas
`U0`, so the finite groupoid presentation restricts, with finite, flat, locally finitely
presented projections.
-/

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Given an algebraic stack `W0` presented by a finite groupoid `R0 ⇒ U0` whose atlas
`a0 : h_U0 ⟶ W0` is representable by algebraic spaces that are flat and locally of finite
presentation on some etale presentation and surjective on points, with `U0` an open subscheme
of an affine scheme and the source and target projections `s, t : R0 ⟶ U0` finite, flat, and
locally of finite presentation, and a representable, etale morphism `f0 : W0 ⟶ X` to an
algebraic stack `X` with finite inertia, together with a field point `oy` of `W0` over a
spectrum of a field `Sy` at which `f0` induces an isomorphism of automorphism group algebraic
spaces (bijective at `oy` and after every base change `T ⟶ Sy`) and whose class maps to the
point `x` of `X`, there is an algebraic stack `W` with the same kind of
finite groupoid presentation `R ⇒ U`, an open immersion `U ⟶ A` into an affine scheme, and a
representable, etale, stabilizer-preserving morphism `f : W ⟶ X` still hitting `x`, whose
atlas is flat and locally of finite presentation on some etale presentation and surjective on
points (Stacks Project, Tags 0DUA and 0DUE, second step). -/
@[blueprint "finite_inertia_slice_stabilizer_shrink"]
theorem finiteInertia_sliceStabilizerShrink (X W0 : StackInGroupoids.{u})
    (hX : IsAlgebraicStack X)
    (hI : ∀ (S : Scheme.{u}) (a : StackInGroupoids.Hom (schemeStack S) X)
      (R : SpaceRep a a), MorphismProperty.presheaf @IsFinite R.isomToBase)
    (hW0 : IsAlgebraicStack W0)
    (U0 : Scheme.{u})
    (hU0open : ∃ (A : Scheme.{u}) (i : U0 ⟶ A), IsAffine A ∧ IsOpenImmersion i)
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
    (Sy : Scheme.{u}) (hSy : IsSpecOfField Sy)
    (oy : W0.toSchPseudofunctor.obj ⟨op Sy⟩)
    (hstab : Function.Bijective
      (fun (α : oy ⟶ oy) => (f0.app ⟨op Sy⟩).toFunctor.map α))
    (hstabgeo : ∀ {T : Scheme.{u}} (v : T ⟶ Sy), Function.Bijective
      (fun (α : ((W0.toSchPseudofunctor.map v.op.toLoc).toFunctor.obj oy) ⟶
          ((W0.toSchPseudofunctor.map v.op.toLoc).toFunctor.obj oy)) =>
        (f0.app ⟨op T⟩).toFunctor.map α))
    (x : dmFiniteTypeProperStacks.points X)
    (hyx : (Classical.choose (stackPoints_map_continuous f0))
      (show dmFiniteTypeProperStacks.points W0 from
        (Quot.mk _ ⟨Sy, hSy, oy⟩ : StackPoints W0)) = x) :
    ∃ (W : StackInGroupoids.{u}) (U : Scheme.{u})
      (a : StackInGroupoids.Hom (schemeStack U) W)
      (Rrep : SpaceRep a a) (R : Scheme.{u})
      (ε' : yoneda.obj R ≅ Rrep.space) (s' t' : R ⟶ U)
      (A : Scheme.{u}) (i : U ⟶ A)
      (f : StackInGroupoids.Hom W X),
      IsAlgebraicStack W ∧
      ε'.hom ≫ Rrep.toSource = yoneda.map s' ∧
      ε'.hom ≫ Rrep.toBase = yoneda.map t' ∧
      IsFinite s' ∧ IsFinite t' ∧
      Flat s' ∧ Flat t' ∧
      LocallyOfFinitePresentation s' ∧ LocallyOfFinitePresentation t' ∧
      IsAffine A ∧ IsOpenImmersion i ∧
      IsRepresentableWith (HoldsViaSome (@Flat ⊓ @LocallyOfFinitePresentation)) a ∧
      IsRepresentableWith (HoldsViaSome @Etale) f ∧
      IsStabilizerPreserving f ∧
      (∀ y : dmFiniteTypeProperStacks.points W,
        y ∈ Set.range (Classical.choose (stackPoints_map_continuous a))) ∧
      x ∈ Set.range (Classical.choose (stackPoints_map_continuous f)) := by
  obtain ⟨U, o, A, i, ho, hA, hi, hsat, ⟨Sy', hSy', g, v, hv⟩, hlocus⟩ :=
    finiteInertia_sliceStabilizerLocusOpen X W0 hX hI hW0 U0 hU0open a0 ha0flat
      R0rep R0 ε s t hs ht hsfin htfin hsflat htflat hslfp htlfp f0 hf0et ha0surj
      Sy hSy oy hstab hstabgeo x hyx
  obtain ⟨W, ι, a, Rrep, R, ε', s', t', hW, hs', ht', hsfin', htfin', hsflat', htflat',
      hslfp', htlfp', haflat', hιet, _hιopen, hstabf, hasurj, hlift⟩ :=
    finiteInertia_sliceOpenPresentationRestrict X W0 hW0 U0 a0 ha0flat R0rep R0 ε s t
      hs ht hsfin htfin hsflat htflat hslfp htlfp f0 hf0et ha0surj U o A i ho hA hi hsat
      hlocus
  obtain ⟨ow, how⟩ := hlift Sy' hSy' v
  obtain ⟨eι⟩ := how
  obtain ⟨ev⟩ := hv
  refine ⟨W, U, a, Rrep, R, ε', s', t', A, i, ι.vcomp f0, hW, hs', ht', hsfin', htfin',
    hsflat', htflat', hslfp', htlfp', hA, hi, haflat', ?_, hstabf, hasurj, ?_⟩
  · exact compositionRepresentableEtale ι f0 hιet hf0et
  · refine ⟨show dmFiniteTypeProperStacks.points W from
      (Quot.mk _ ⟨Sy', hSy', ow⟩ : StackPoints W), ?_⟩
    have hmap := (Classical.choose_spec (stackPoints_map_continuous (ι.vcomp f0))).2
      ⟨Sy', hSy', ow⟩
    have hmap0 := (Classical.choose_spec (stackPoints_map_continuous f0)).2
      ⟨Sy, hSy, oy⟩
    rw [hmap, ← hyx, hmap0]
    have e : ((ι.vcomp f0).app ⟨op Sy'⟩).toFunctor.obj ow ≅
        ((X.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj
          ((f0.app ⟨op Sy⟩).toFunctor.obj oy)) :=
      (f0.app ⟨op Sy'⟩).toFunctor.mapIso (eι ≪≫ ev) ≪≫
        (Cat.Hom.toNatIso (f0.naturality g.op.toLoc)).app oy
    have hrel : StackPoints.Rel (⟨Sy', hSy', ((ι.vcomp f0).app ⟨op Sy'⟩).toFunctor.obj ow⟩ :
        StackFieldPoint X.toSchPseudofunctor)
        ⟨Sy, hSy, (f0.app ⟨op Sy⟩).toFunctor.obj oy⟩ := by
      rw [StackPoints.rel_iff]
      exact ⟨Sy', hSy', 𝟙 Sy', g, ⟨(Cat.Hom.toNatIso
        (X.toSchPseudofunctor.mapId (.mk (op Sy')))).app _ ≪≫ e⟩⟩
    have hsound := StackPoints.sound hrel
    show (StackPoints.mk ⟨Sy', hSy', ((ι.vcomp f0).app ⟨op Sy'⟩).toFunctor.obj ow⟩ :
        StackPoints X) =
      StackPoints.mk ⟨Sy, hSy, (f0.app ⟨op Sy⟩).toFunctor.obj oy⟩
    exact hsound

end HodgeAtoms.Stack
