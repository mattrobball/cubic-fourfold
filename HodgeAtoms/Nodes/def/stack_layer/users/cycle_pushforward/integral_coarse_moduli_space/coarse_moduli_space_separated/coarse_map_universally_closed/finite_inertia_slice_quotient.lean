module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.algebraic_stack
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
public import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import HodgeAtoms.Nodes.«def».stack_layer.space_representation
public import HodgeAtoms.Nodes.«def».stack_layer.spec_of_field
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.groupoid.AffineSchemeGroupoid
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.groupoid.SpaceRepGroupoidMatch
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.stack_points_map_continuous
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import Mathlib.AlgebraicGeometry.OpenImmersion
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.finite_inertia_slice_quotient_algebraic
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.finite_inertia_slice_quotient_map
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.finite_inertia_slice_quotient_stack

/-!
# The quotient stack by a splitting is an etale chart

Step of `finite_inertia_slice_etale_chart` (Stacks Project, Morphisms of Stacks, Lemma
101.32.2 (Tag 0DU2), applied in the proof of Lemma 101.32.4 (Tag 0DU4)): for the canonical
groupoid `R' ⇒ U'` in schemes presenting the (shrunk) stack, an open subgroupoid `P ⊆ R'`
with source and target flat and locally of finite presentation gives a quotient stack
`[U'/P]` which is an algebraic stack, and the natural morphism `[U'/P] ⟶ [U'/R']` is
representable by algebraic spaces and etale. Since `P` contains the whole stabilizer fibre
product over the distinguished field point `uy'`, the morphism induces an isomorphism of
automorphism group algebraic spaces there (Stacks, Remark 101.19.5 (Tag 0DTW)).
-/

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Limits

namespace HodgeAtoms.Stack

universe u

/-- Given a scheme `U'` with a morphism `a' : h_U' ⟶ X` whose relation `R' = U' ×_X U'` is
represented by a scheme with flat, locally finitely presented projections `s', t'`, carrying
its canonical groupoid structure (matching unit, inverse and composition against the
representation), and an open subgroupoid `P ⊆ R'` (an open immersion `ι : P ⟶ R'`
compatible with unit, inverse and composition) whose source and target are finite, flat
and locally of finite presentation and which contains the whole stabilizer fibre product
over a field point `uy' : Sy ⟶ U'` whose class maps to `x`, the quotient stack
`W0 = [U'/P]` is an algebraic stack with atlas `a0 : h_U' ⟶ W0` (flat and locally of
finite presentation on some etale presentation, surjective on points, with self
2-fibre product represented by `P` as a groupoid) exhibiting `W0` as the quotient
stack, and the induced morphism `f0 : W0 ⟶ X` is representable by algebraic spaces
and etale on some etale presentation, inducing an isomorphism of automorphism group
algebraic spaces at the field point of `W0` over `Sy` induced by `uy'` (bijective on
automorphisms there and after every base change `T ⟶ Sy`), whose class maps to `x`
(Stacks Project, Tags 0DU2 and 0DTW). -/
@[blueprint "finite_inertia_slice_quotient"]
theorem finiteInertia_sliceQuotient (X : StackInGroupoids.{u})
    (U' : Scheme.{u}) (hU' : IsAffine U')
    (a' : StackInGroupoids.Hom (schemeStack U') X)
    (ha' : IsRepresentableWith
      (HoldsViaSome (@Flat ⊓ @LocallyOfFinitePresentation ⊓ @LocallyQuasiFinite)) a')
    (Sy : Scheme.{u}) (hSy : IsSpecOfField Sy) (uy' : Sy ⟶ U')
    (x : dmFiniteTypeProperStacks.points X)
    (hoy' : (Classical.choose (stackPoints_map_continuous a'))
      (show dmFiniteTypeProperStacks.points (schemeStack U') from
        (Quot.mk _ ⟨Sy, hSy, ⟨⟨uy'⟩⟩⟩ : StackPoints (schemeStack U'))) = x)
    (R'rep : SpaceRep a' a') (R' : Scheme.{u}) (ε' : yoneda.obj R' ≅ R'rep.space)
    (s' t' : R' ⟶ U')
    (hε's : ε'.hom ≫ R'rep.toSource = yoneda.map s')
    (hε't : ε'.hom ≫ R'rep.toBase = yoneda.map t')
    (hs'flat : Flat s') (ht'flat : Flat t')
    (hs'lfp : LocallyOfFinitePresentation s') (ht'lfp : LocallyOfFinitePresentation t')
    (GR' : AffineSchemeGroupoid U' R') (hGR's : GR'.source = s') (hGR't : GR'.target = t')
    (hmatch' : SpaceRepGroupoidMatch R'rep ε' GR')
    (P : Scheme.{u}) (ι : P ⟶ R') (hι : IsOpenImmersion ι)
    (GP : AffineSchemeGroupoid U' P)
    (hGPs : ι ≫ s' = GP.source) (hGPt : ι ≫ t' = GP.target)
    (hunit : GP.unit ≫ ι = GR'.unit)
    (hinv : GP.inverse ≫ ι = ι ≫ GR'.inverse)
    (hcomp : ∀ {T : Scheme.{u}} (p q : T ⟶ P) (h : p ≫ GP.target = q ≫ GP.source),
      pullback.lift (p ≫ ι) (q ≫ ι)
          (by simpa only [Category.assoc, hGR't, hGR's, hGPt, hGPs] using h) ≫
          GR'.composition =
        pullback.lift p q h ≫ GP.composition ≫ ι)
    (hGPsfin : IsFinite GP.source) (hGPsflat : Flat GP.source)
    (hGPslfp : LocallyOfFinitePresentation GP.source)
    (hGPtfin : IsFinite GP.target) (hGPtflat : Flat GP.target)
    (hGPtlfp : LocallyOfFinitePresentation GP.target)
    (hstab : ∀ {T : Scheme.{u}} (v : T ⟶ Sy) (r : T ⟶ R'),
      r ≫ s' = v ≫ uy' → r ≫ t' = v ≫ uy' → ∃ p : T ⟶ P, p ≫ ι = r) :
    ∃ (W0 : StackInGroupoids.{u}) (U0 : Scheme.{u})
      (a0 : StackInGroupoids.Hom (schemeStack U0) W0)
      (R0rep : SpaceRep a0 a0) (R0 : Scheme.{u})
      (ε : yoneda.obj R0 ≅ R0rep.space) (s t : R0 ⟶ U0)
      (A0 : Scheme.{u}) (i0 : U0 ⟶ A0)
      (f0 : StackInGroupoids.Hom W0 X)
      (Sy0 : Scheme.{u}) (hSy0 : IsSpecOfField Sy0)
      (oy : W0.toSchPseudofunctor.obj ⟨op Sy0⟩),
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
        (fun (α : oy ⟶ oy) => (f0.app ⟨op Sy0⟩).toFunctor.map α) ∧
      (∀ {T : Scheme.{u}} (v : T ⟶ Sy0), Function.Bijective
        (fun (α : ((W0.toSchPseudofunctor.map v.op.toLoc).toFunctor.obj oy) ⟶
            ((W0.toSchPseudofunctor.map v.op.toLoc).toFunctor.obj oy)) =>
          (f0.app ⟨op T⟩).toFunctor.map α)) ∧
      (Classical.choose (stackPoints_map_continuous f0))
        (show dmFiniteTypeProperStacks.points W0 from
          (Quot.mk _ ⟨Sy0, hSy0, oy⟩ : StackPoints W0)) = x := by
  obtain ⟨W0, a0, R0rep, ε, hεs, hεt, hmatch0, ha0, ha0surj⟩ :=
    finiteInertia_sliceQuotientStack U' P GP hGPsflat hGPtflat hGPslfp hGPtlfp
  obtain ⟨hW0alg, ha0surjPts⟩ :=
    finiteInertia_sliceQuotientAlgebraic U' W0 a0 ha0 ha0surj
  obtain ⟨f0, hf0etale, hf0bij, hf0geo, hf0pts⟩ :=
    finiteInertia_sliceQuotientMap X U' P GP W0 a0 R0rep ε hεs hεt ha0 ha0surj hmatch0
      a' ha' Sy hSy uy' x hoy'
      R'rep R' ε' s' t' hε's hε't GR' hGR's hGR't hmatch' ι hι hGPs hGPt hunit hinv hcomp
      hstab
      ((a0.app ⟨op Sy⟩).toFunctor.obj ⟨⟨uy'⟩⟩) rfl
  refine ⟨W0, U', a0, R0rep, P, ε, GP.source, GP.target, U', 𝟙 U', f0, Sy, hSy,
    (a0.app ⟨op Sy⟩).toFunctor.obj ⟨⟨uy'⟩⟩, hW0alg, hεs, hεt, hGPsfin, hGPtfin,
    hGPsflat, hGPtflat, hGPslfp, hGPtlfp, hU', ?_, ha0, hf0etale, ha0surjPts,
    ⟨_, hf0pts⟩, hf0bij, hf0geo, hf0pts⟩
  infer_instance

end HodgeAtoms.Stack
