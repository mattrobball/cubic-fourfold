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
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.finite_inertia_slice_etale_chart
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.finite_inertia_slice_stabilizer_shrink

/-!
# An etale slice with finite groupoid presentation at a point of a stack with finite inertia

Stacks Project, Lemma 106.13.8 (Tag 0DUE), proof: for a point `x` of an algebraic stack `X`
with finite inertia, Morphisms of Stacks, Lemma 101.32.4 (Tag 0DU4) gives a presentation
`U0` with groupoid `R0` and a point mapping to `x`, and Morphisms of Stacks, Lemma 101.45.4
(Tag 0DUA) shrinks to an open substack whose inertia maps isomorphically to that of `X`
(i.e. the map to `X` is stabilizer-preserving). The resulting stack `W0` is presented by the
finite groupoid `R0 ⇒ U0`.
-/

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- A point `x` of an algebraic stack `X` with finite inertia lies in the image of a
representable, etale, stabilizer-preserving morphism `f0 : W0 ⟶ X` from an algebraic stack
`W0` admitting a presentation by a finite groupoid `R0 ⇒ U0` in schemes whose projections are
finite, flat, and locally of finite presentation, with `U0` an open subscheme of an affine
scheme `A0` and the atlas `a0 : h_U0 ⟶ W0` flat and locally of finite presentation on some etale
presentation and surjective on points (Stacks Project, Tag 0DUE, first part of the proof; the
extra data are those of Tag 0DU4 after the stabilizer-preserving open shrink). -/
@[blueprint "finite_inertia_etale_slice"]
theorem finiteInertia_etaleSlice (X : StackInGroupoids.{u})
    (hX : IsAlgebraicStack X)
    (hI : ∀ (S : Scheme.{u}) (a : StackInGroupoids.Hom (schemeStack S) X)
      (R : SpaceRep a a), MorphismProperty.presheaf @IsFinite R.isomToBase)
    (x : dmFiniteTypeProperStacks.points X) :
    ∃ (W0 : StackInGroupoids.{u}) (U0 : Scheme.{u})
      (a0 : StackInGroupoids.Hom (schemeStack U0) W0)
      (R0rep : SpaceRep a0 a0) (R0 : Scheme.{u})
      (ε : yoneda.obj R0 ≅ R0rep.space) (s t : R0 ⟶ U0)
      (A0 : Scheme.{u}) (i0 : U0 ⟶ A0)
      (f0 : StackInGroupoids.Hom W0 X),
      IsAlgebraicStack W0 ∧
      ε.hom ≫ R0rep.toSource = yoneda.map s ∧
      ε.hom ≫ R0rep.toBase = yoneda.map t ∧
      IsFinite s ∧ IsFinite t ∧
      Flat s ∧ Flat t ∧
      LocallyOfFinitePresentation s ∧ LocallyOfFinitePresentation t ∧
      IsAffine A0 ∧ IsOpenImmersion i0 ∧
      IsRepresentableWith (HoldsViaSome (@Flat ⊓ @LocallyOfFinitePresentation)) a0 ∧
      IsRepresentableWith (HoldsViaSome @Etale) f0 ∧
      IsStabilizerPreserving f0 ∧
      (∀ y : dmFiniteTypeProperStacks.points W0,
        y ∈ Set.range (Classical.choose (stackPoints_map_continuous a0))) ∧
      x ∈ Set.range (Classical.choose (stackPoints_map_continuous f0)) := by
  obtain ⟨W0, U0, a0, R0rep, R0, ε, s, t, A0, i0, f0, Sy, hSy, oy, hW0, hs, ht,
    hsfin, htfin, hsflat, htflat, hslfp, htlfp, hA0, hi0, ha0flat, hf0et, ha0surj,
    _hx0, hstab, hstabgeo, hyx⟩ := finiteInertia_sliceEtaleChart X hX hI x
  exact finiteInertia_sliceStabilizerShrink X W0 hX hI hW0 U0 ⟨A0, i0, hA0, hi0⟩
    a0 ha0flat R0rep R0 ε s t hs ht hsfin htfin hsflat htflat hslfp htlfp f0 hf0et
    ha0surj Sy hSy oy hstab hstabgeo x hyx

end HodgeAtoms.Stack
