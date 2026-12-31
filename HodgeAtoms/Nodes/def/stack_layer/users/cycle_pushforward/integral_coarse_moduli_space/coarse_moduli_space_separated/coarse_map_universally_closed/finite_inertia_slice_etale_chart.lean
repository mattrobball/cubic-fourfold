module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
public import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection
public import HodgeAtoms.Nodes.«def».stack_layer.space_representation
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.stack_points_map_continuous
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.OpenImmersion
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.finite_inertia_slice_atlas
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.finite_inertia_slice_quotient
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.finite_inertia_slice_splitting
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map

/-!
# The etale chart at a point of a stack with finite inertia (Stacks 0DU4)

Stacks Project, Morphisms of Stacks, Lemma 101.32.4 (Tag 0DU4), first step of the proof of
Lemma 106.13.8 (Tag 0DUE): for a point `x` of an algebraic stack `X` whose inertia is finite
(in particular the automorphism group at `x` is finite, and the inertia is locally quasi-finite
and separated), there is a representable, etale morphism `f0 : W0 ⟶ X` from an algebraic stack
`W0 = [U0/R0]`, presented by a groupoid scheme with `s, t` finite, flat and locally of finite
presentation, and a field point of `W0` above `x` at which `f0` induces an isomorphism of automorphism
group algebraic spaces. The morphism is obtained by splitting the relation of a presenting
groupoid after an elementary etale neighbourhood and inserting the splitting `P ⊆ R` (Stacks,
Lemmas 101.32.2 and 101.32.3 and More on Groupoids in Spaces, Lemma 79.15.12).
-/

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- A point `x` of an algebraic stack `X` with finite inertia has a representable, etale chart
`f0 : W0 ⟶ X` from an algebraic stack `W0` admitting a presentation by a finite groupoid
`R0 ⇒ U0` in schemes whose projections are finite, flat, and locally of finite presentation,
with `U0` an open subscheme of an affine scheme `A0` and the atlas `a0 : h_U0 ⟶ W0` flat and
locally of finite presentation on some etale presentation and surjective on points, together
with a field point `oy` of `W0` over a spectrum of a field `Sy` whose class maps to `x` under
the induced map on point spaces and at which `f0` induces an isomorphism of automorphism group
algebraic spaces (bijective on automorphism groups at `oy` and after every base change
`T ⟶ Sy`)
(Stacks Project, Tag 0DU4; the finite inertia hypotheses give the finite automorphism group
and the locally quasi-finite separated inertia that lemma assumes). -/
@[blueprint "finite_inertia_slice_etale_chart"]
theorem finiteInertia_sliceEtaleChart (X : StackInGroupoids.{u})
    (hX : IsAlgebraicStack X)
    (hI : ∀ (S : Scheme.{u}) (a : StackInGroupoids.Hom (schemeStack S) X)
      (R : SpaceRep a a), MorphismProperty.presheaf @IsFinite R.isomToBase)
    (x : dmFiniteTypeProperStacks.points X) :
    ∃ (W0 : StackInGroupoids.{u}) (U0 : Scheme.{u})
      (a0 : StackInGroupoids.Hom (schemeStack U0) W0)
      (R0rep : SpaceRep a0 a0) (R0 : Scheme.{u})
      (ε : yoneda.obj R0 ≅ R0rep.space) (s t : R0 ⟶ U0)
      (A0 : Scheme.{u}) (i0 : U0 ⟶ A0)
      (f0 : StackInGroupoids.Hom W0 X)
      (Sy : Scheme.{u}) (hSy : IsSpecOfField Sy)
      (oy : W0.toSchPseudofunctor.obj ⟨op Sy⟩),
      IsAlgebraicStack W0 ∧
      ε.hom ≫ R0rep.toSource = yoneda.map s ∧
      ε.hom ≫ R0rep.toBase = yoneda.map t ∧
      IsFinite s ∧ IsFinite t ∧
      Flat s ∧ Flat t ∧
      LocallyOfFinitePresentation s ∧ LocallyOfFinitePresentation t ∧
      IsAffine A0 ∧ IsOpenImmersion i0 ∧
      IsRepresentableWith (HoldsViaSome (@Flat ⊓ @LocallyOfFinitePresentation)) a0 ∧
      IsRepresentableWith (HoldsViaSome @Etale) f0 ∧
      (∀ y : dmFiniteTypeProperStacks.points W0,
        y ∈ Set.range (Classical.choose (stackPoints_map_continuous a0))) ∧
      x ∈ Set.range (Classical.choose (stackPoints_map_continuous f0)) ∧
      Function.Bijective
        (fun (α : oy ⟶ oy) => (f0.app ⟨op Sy⟩).toFunctor.map α) ∧
      (∀ {T : Scheme.{u}} (v : T ⟶ Sy), Function.Bijective
        (fun (α : ((W0.toSchPseudofunctor.map v.op.toLoc).toFunctor.obj oy) ⟶
            ((W0.toSchPseudofunctor.map v.op.toLoc).toFunctor.obj oy)) =>
          (f0.app ⟨op T⟩).toFunctor.map α)) ∧
      (Classical.choose (stackPoints_map_continuous f0))
        (show dmFiniteTypeProperStacks.points W0 from
          (Quot.mk _ ⟨Sy, hSy, oy⟩ : StackPoints W0)) = x := by
  obtain ⟨U, hU, a, Sy, hSy, uy, Rrep, R, ε, s, t, ha, hεs, hεt, hsflat, htflat,
    hslfp, htlfp, hssep, htsep, hslqf, htlqf, ⟨G, hGs, hGt, hmatchG⟩, hoy⟩ :=
    finiteInertia_sliceAtlas X hX hI x
  obtain ⟨U', hU', g, _hg, uy', _huy', R'rep, R', ε', s', t', _jR, _hjS, _hjT, GR',
    hGRs, hGRt, P, ι, hι, GP, hGPs, hGPt, ha', hε's, hε't, hmatch', hs'flat, ht'flat,
    hs'lfp, ht'lfp, hunit, hinv, hcomp, hGPsfin, hGPsflat, hGPslfp, hGPtfin,
    hGPtflat, hGPtlfp, hstab, hoy'⟩ :=
    finiteInertia_sliceSplitting X hX hI x U hU a ha Sy hSy uy hoy Rrep R ε s t hεs hεt
      hsflat htflat hslfp htlfp hssep htsep hslqf htlqf G hGs hGt hmatchG
  obtain ⟨W0, U0, a0, R0rep, R0, ε0, s0, t0, A0, i0, f0, Sy0, hSy0, oy, hW0, hεs0,
    hεt0, hsfin, htfin, hsflat0, htflat0, hslfp0, htlFP0, hA0, hi0, ha0, hf0, ha0pts,
    hxrange, hf0bij, hf0geo, hclass⟩ :=
    finiteInertia_sliceQuotient X U' hU' ((schemeStackMap g).vcomp a) ha' Sy hSy uy' x
      hoy' R'rep R' ε' s' t' hε's hε't hs'flat ht'flat hs'lfp ht'lfp GR' hGRs hGRt
      hmatch' P ι hι GP
      hGPs hGPt hunit hinv hcomp hGPsfin hGPsflat hGPslfp hGPtfin hGPtflat hGPtlfp hstab
  exact ⟨W0, U0, a0, R0rep, R0, ε0, s0, t0, A0, i0, f0, Sy0, hSy0, oy, hW0, hεs0, hεt0,
    hsfin, htfin, hsflat0, htflat0, hslfp0, htlFP0, hA0, hi0, ha0, hf0, ha0pts,
    hxrange, hf0bij, hf0geo, hclass⟩

end HodgeAtoms.Stack
