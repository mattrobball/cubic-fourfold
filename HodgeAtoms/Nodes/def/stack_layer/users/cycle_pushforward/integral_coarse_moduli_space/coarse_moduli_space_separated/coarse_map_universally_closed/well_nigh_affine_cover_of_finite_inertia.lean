module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stabilizer_preserving
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.stack_points_map_continuous
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.finite_inertia_etale_slice
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.finite_groupoid_well_nigh_affine_shrink
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.separated_of_well_nigh_affine_stabilizer
import HodgeAtoms.Nodes.«def».stack_layer.representable_with.api

/-!
# Local well-nigh affine étale stabilizer-preserving charts for stacks with finite inertia

Stacks Project, Lemma 106.13.8 (Tag 0DUE): every point of an algebraic stack `X` with finite
inertia (each `Isom_S(a, a) ⟶ h_S` representable by finite morphisms of schemes) lies in the
image of a representable, separated, étale, stabilizer-preserving morphism
`f : W ⟶ X` from a well-nigh affine algebraic stack `W`.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Every point `x` of an algebraic stack `X` with finite inertia lies in the image of a
representable, separated, étale, stabilizer-preserving morphism `f : W ⟶ X` from a well-nigh
affine algebraic stack `W` (Stacks Project, Lemma 106.13.8, Tag 0DUE). Finite inertia is read
intrinsically: every `Isom_S(a, a) ⟶ h_S` is representable by finite morphisms of schemes. -/
@[blueprint "well_nigh_affine_cover_of_finite_inertia"]
theorem wellNighAffine_cover_of_finiteInertia (X : StackInGroupoids.{u})
    (hX : IsAlgebraicStack X)
    (hI : ∀ (S : Scheme.{u}) (a : StackInGroupoids.Hom (schemeStack S) X)
      (R : SpaceRep a a), MorphismProperty.presheaf @IsFinite R.isomToBase)
    (x : dmFiniteTypeProperStacks.points X) :
    ∃ (W : StackInGroupoids.{u}) (V : Scheme.{u})
      (v : StackInGroupoids.Hom (schemeStack V) W)
      (f : StackInGroupoids.Hom W X),
      IsAlgebraicStack W ∧
      IsAffine V ∧
      IsRepresentableWith
        (fun _ _ q => MorphismProperty.map
          (@IsFinite ⊓ @Flat ⊓ @LocallyOfFinitePresentation ⊓ @Surjective) yoneda q) v ∧
      IsRepresentableWith (HoldsViaSome @Etale) f ∧
      IsRepresentableWith IsSeparatedHom f ∧
      IsStabilizerPreserving f ∧
      x ∈ Set.range (Classical.choose (stackPoints_map_continuous f)) := by
  obtain ⟨W0, U0, a0, R0rep, R0, ε, s, t, A0, i0, f0, hW0, hs, ht, hsfin, htfin,
    hsflat, htflat, hslfp, htlfp, hA0, hi0, ha0flat,
    hf0et, hf0stab, ha0surj, hx0⟩ := finiteInertia_etaleSlice X hX hI x
  obtain ⟨W, V, v, f, hW, hV, hv, hfEt, hfStab, hx⟩ :=
    wellNighAffineShrink_of_finiteGroupoid X W0 hX hW0 U0 ⟨A0, i0, hA0, hi0⟩ a0 ha0flat
      R0rep R0 ε s t hs ht
      hsfin htfin hsflat htflat hslfp htlfp f0 hf0et hf0stab ha0surj x hx0
  -- Representability by algebraic spaces is the always-true property; it is
  -- extracted from the etale representability `hfEt` via the API characterization.
  -- The separatedness lemma needs no etale or stabilizer-preserving hypothesis.
  have hfRep : IsRepresentableWith (fun _ _ _ => True) f := by
    obtain ⟨h1, h2, h3⟩ := (isRepresentableWith_iff f).1 hfEt
    refine (isRepresentableWith_iff f).2 ⟨h1, h2, fun T t => ?_⟩
    obtain ⟨R, -⟩ := h3 T t
    exact ⟨R, trivial⟩
  exact ⟨W, V, v, f, hW, hV, hv, hfEt,
    separated_of_wellNighAffine_stabilizerPreserving W X hW hX hI V hV v hv f hfRep,
    hfStab, hx⟩

end HodgeAtoms.Stack
