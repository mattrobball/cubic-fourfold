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
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import Mathlib.AlgebraicGeometry.OpenImmersion
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.finite_inertia_slice_quotient_map_etale_comp
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.finite_inertia_slice_quotient_map_etale_property
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.finite_inertia_slice_quotient_map_etale_rep

/-!
# Etaleness of the morphism descended from a quotient presentation

Step of `finite_inertia_slice_quotient_map` (Stacks Project, Morphisms of Stacks,
Lemma 101.32.2, Tag 0DU2): a morphism out of the quotient stack `[U'/P]` obtained by
descent from `a'` along the atlas `a0` is representable by algebraic spaces and etale
on some etale presentation when `P` is an open subgroupoid of the relation `R'` of
`a'`, with flat and locally finitely presented source and target.
-/

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Limits

namespace HodgeAtoms.Stack

universe u

/-- Etaleness of the descended morphism: given the quotient presentation of `W0` by
`P ⇒ U'` (atlas `a0` flat and locally of finite presentation and surjective on some
etale presentation, self 2-fibre product represented by `P` as a groupoid, matching
unit, inverse and composition), a morphism `a' : h_U' ⟶ X` representable by algebraic
spaces flat, locally of finite presentation and locally quasi-finite on some etale
presentation, whose relation is represented by a scheme `R'` with its canonical
groupoid structure, and an open immersion `ι : P ⟶ R'` that is a homomorphism of
groupoids transporting source and target, any morphism `f0 : W0 ⟶ X` whose composite
with `a0` is identified with `a'` by an invertible modification `η` that respects
the arrows of `P` (for every `g : T ⟶ P`, `f0` of the `a0`-isomorphism classified
by `g`, followed by `η` at its target, equals `η` at its source followed by the
`a'`-isomorphism classified by `g ≫ ι`, with source and target points identified
via the given equalities) is representable by algebraic spaces and etale on some
etale presentation: such an `f0` is the morphism `[U'/P] ⟶ [U'/R']` induced by
`ι` followed by the open immersion `[U'/R'] ⟶ X` (Stacks Tag 0DU2; `X` need not
equal `[U'/R']`). -/
@[blueprint "finite_inertia_slice_quotient_map_etale"]
theorem finiteInertia_sliceQuotientMapEtale (X : StackInGroupoids.{u})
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
    (ha' : IsRepresentableWith
      (HoldsViaSome (@Flat ⊓ @LocallyOfFinitePresentation ⊓ @LocallyQuasiFinite)) a')
    (R'rep : SpaceRep a' a') (R' : Scheme.{u}) (ε' : yoneda.obj R' ≅ R'rep.space)
    (s' t' : R' ⟶ U')
    (hε's : ε'.hom ≫ R'rep.toSource = yoneda.map s')
    (hε't : ε'.hom ≫ R'rep.toBase = yoneda.map t')
    (GR' : AffineSchemeGroupoid U' R') (hGR's : GR'.source = s') (hGR't : GR'.target = t')
    (hmatch' : SpaceRepGroupoidMatch R'rep ε' GR')
    (ι : P ⟶ R') (hι : IsOpenImmersion ι)
    (hGPs : ι ≫ s' = GP.source) (hGPt : ι ≫ t' = GP.target)
    (hunit : GP.unit ≫ ι = GR'.unit)
    (hinv : GP.inverse ≫ ι = ι ≫ GR'.inverse)
    (hcomp : ∀ {T : Scheme.{u}} (p q : T ⟶ P) (h : p ≫ GP.target = q ≫ GP.source),
      pullback.lift (p ≫ ι) (q ≫ ι)
          (by simpa only [Category.assoc, hGR't, hGR's, hGPt, hGPs] using h) ≫
          GR'.composition =
        pullback.lift p q h ≫ GP.composition ≫ ι)
    (f0 : StackInGroupoids.Hom W0 X)
    (η : Pseudofunctor.StrongTrans.Modification (a0.vcomp f0) a')
    (hηiso : ∀ (T : Scheme.{u})
      (a : (schemeStack U').toSchPseudofunctor.obj (.mk (op T))),
      IsIso ((η.app (.mk (op T))).toNatTrans.app a))
    (hcompat : ∀ {T : Scheme.{u}} (g : T ⟶ P)
      (hsrc : (R0rep.objOf (ε.hom.app (op T) g)).fst =
        (R'rep.objOf (ε'.hom.app (op T) (g ≫ ι))).fst)
      (htgt : (R0rep.objOf (ε.hom.app (op T) g)).snd =
        (R'rep.objOf (ε'.hom.app (op T) (g ≫ ι))).snd),
      (f0.app ⟨op T⟩).toFunctor.map (R0rep.objOf (ε.hom.app (op T) g)).iso.hom ≫
          (η.app (.mk (op T))).toNatTrans.app (R0rep.objOf (ε.hom.app (op T) g)).snd =
        (η.app (.mk (op T))).toNatTrans.app (R0rep.objOf (ε.hom.app (op T) g)).fst ≫
          (eqToIso (congrArg (a'.app ⟨op T⟩).toFunctor.obj hsrc) ≪≫
            (R'rep.objOf (ε'.hom.app (op T) (g ≫ ι))).iso ≪≫
            (eqToIso (congrArg (a'.app ⟨op T⟩).toFunctor.obj htgt)).symm).hom) :
    IsRepresentableWith (HoldsViaSome @Etale) f0 := by
  refine ⟨W0.isGroupoid, X.isGroupoid, fun T t => ?_⟩
  have hcompRep := finiteInertia_sliceQuotientMapEtaleComp X U' W0 a0 a' ha' f0 η hηiso
  obtain ⟨B, hB⟩ := hcompRep.2.2 T t
  obtain ⟨R, φ, hφ, hpts⟩ := finiteInertia_sliceQuotientMapEtaleRep X U' P GP W0 a0
    R0rep ε hεs hεt ha0 ha0surj hmatch0 a' ha' R'rep R' ε' s' t' hε's hε't GR' hGR's
    hGR't hmatch' ι hι hGPs hGPt hunit hinv hcomp f0 η hηiso hcompat T t B
  exact ⟨R, finiteInertia_sliceQuotientMapEtaleProperty X U' P GP W0 a0
    R0rep ε hεs hεt ha0 ha0surj hmatch0 a' ha' R'rep R' ε' s' t' hε's hε't GR' hGR's
    hGR't hmatch' ι hι hGPs hGPt hunit hinv hcomp f0 η hηiso hcompat T t B hB R φ hφ hpts⟩

end HodgeAtoms.Stack
