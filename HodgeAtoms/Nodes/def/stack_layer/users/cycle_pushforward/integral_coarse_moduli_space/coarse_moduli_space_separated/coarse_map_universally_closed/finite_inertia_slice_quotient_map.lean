module

public meta import HodgeAtoms.Blueprint.Attr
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
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import Mathlib.AlgebraicGeometry.OpenImmersion
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.finite_inertia_slice_quotient_map_automorphisms
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.finite_inertia_slice_quotient_map_descent
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.finite_inertia_slice_quotient_map_etale

/-!
# The map from the quotient stack to the ambient stack is etale

Step of `finite_inertia_slice_quotient` (Stacks Project, Morphisms of Stacks, Lemma
101.32.2 (Tag 0DU2) and Remark 101.19.5 (Tag 0DTW)): for a presentation of a stack `W0`
as the quotient stack of an open subgroupoid `P` of the canonical relation groupoid
`R'` of a morphism `a' : h_U' ⟶ X`, the induced morphism `f0 : W0 ⟶ X` is representable
by algebraic spaces and etale on some etale presentation, and it induces an isomorphism
of automorphism group algebraic spaces at the field point of `W0` coming from `a0` and
the distinguished point of `U'` when `P` contains the whole stabilizer fibre product
over that point.
-/

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Limits

namespace HodgeAtoms.Stack

universe u

/-- Given a presentation of `W0` by the groupoid `P ⇒ U'` (atlas `a0` exhibiting `W0`
as the quotient stack `[U'/P]`: representable flat and locally of finite presentation
and surjective on some etale presentation, with self 2-fibre product represented by
`P` through the canonical groupoid structure, matching source, target, unit, inverse
and composition), a morphism `a' : h_U' ⟶ X` whose relation is represented by a scheme
`R'` with its canonical groupoid structure `GR'` (again matching unit, inverse and
composition), and an open immersion `ι : P ⟶ R'` that is a homomorphism of groupoids
contained in `GR'` and transports the source and target of `P` to those of `R'`, there
is a morphism `f0 : W0 ⟶ X` induced by `a'` (descent along the quotient atlas `a0`).
If the whole stabilizer fibre product of `R'` over the field point `uy' : Sy ⟶ U'`
lies in the image of `ι` (every arrow over every base change `T ⟶ Sy` factors
through `ι`), then `f0` is representable by algebraic spaces and etale on some etale
presentation (Stacks Project, Tag 0DU2), induces an isomorphism of automorphism
group algebraic spaces at the field point `oy` of `W0` induced by `uy'` in the sense
of Tag 0DTW (bijective on automorphisms of `oy` and of every pullback of `oy` along
`T ⟶ Sy`), and the class of `oy` maps under `f0` to the class `x` of `uy'` in `X`
(Tags 0DTW and 0DU4). -/
@[blueprint "finite_inertia_slice_quotient_map"]
theorem finiteInertia_sliceQuotientMap (X : StackInGroupoids.{u})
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
    (Sy : Scheme.{u}) (hSy : IsSpecOfField Sy) (uy' : Sy ⟶ U')
    (x : dmFiniteTypeProperStacks.points X)
    (hoy' : (Classical.choose (stackPoints_map_continuous a'))
      (show dmFiniteTypeProperStacks.points (schemeStack U') from
        (Quot.mk _ ⟨Sy, hSy, ⟨⟨uy'⟩⟩⟩ : StackPoints (schemeStack U'))) = x)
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
    (hstab : ∀ {T : Scheme.{u}} (v : T ⟶ Sy) (r : T ⟶ R'),
      r ≫ s' = v ≫ uy' → r ≫ t' = v ≫ uy' → ∃ p : T ⟶ P, p ≫ ι = r)
    (oy : W0.toSchPseudofunctor.obj ⟨op Sy⟩)
    (hoy : oy = (a0.app ⟨op Sy⟩).toFunctor.obj ⟨⟨uy'⟩⟩) :
    ∃ f0 : StackInGroupoids.Hom W0 X,
      IsRepresentableWith (HoldsViaSome @Etale) f0 ∧
      Function.Bijective
        (fun (α : oy ⟶ oy) => (f0.app ⟨op Sy⟩).toFunctor.map α) ∧
      (∀ {T : Scheme.{u}} (v : T ⟶ Sy), Function.Bijective
        (fun (α : ((W0.toSchPseudofunctor.map v.op.toLoc).toFunctor.obj oy) ⟶
            ((W0.toSchPseudofunctor.map v.op.toLoc).toFunctor.obj oy)) =>
          (f0.app ⟨op T⟩).toFunctor.map α)) ∧
      (Classical.choose (stackPoints_map_continuous f0))
        (show dmFiniteTypeProperStacks.points W0 from
          (Quot.mk _ ⟨Sy, hSy, oy⟩ : StackPoints W0)) = x := by
  obtain ⟨f0, η, hηiso, hcompat⟩ :=
    finiteInertia_sliceQuotientMapDescent X U' P GP W0 a0 R0rep ε hεs hεt ha0 ha0surj
      hmatch0 a' R'rep R' ε' s' t' hε's hε't GR' hGR's hGR't hmatch' ι hGPs hGPt hunit hinv
      hcomp
  obtain ⟨haut1, haut2⟩ :=
    finiteInertia_sliceQuotientMapAutomorphisms X U' P GP W0 a0 R0rep ε hεs hεt hmatch0 a'
      Sy hSy uy' R'rep R' ε' s' t' hε's hε't GR' hGR's hGR't hmatch' ι hι hGPs hGPt hunit hinv
      hcomp hstab oy hoy f0 η hηiso hcompat
  refine ⟨f0, ?_, haut1, haut2, ?_⟩
  · exact finiteInertia_sliceQuotientMapEtale X U' P GP W0 a0 R0rep ε hεs hεt ha0 ha0surj
      hmatch0 a' ha' R'rep R' ε' s' t' hε's hε't GR' hGR's hGR't hmatch' ι hι hGPs hGPt hunit
      hinv hcomp f0 η hηiso hcompat
  · -- The class of `oy` maps to `x`: use the specifications of the chosen point maps
    -- for `f0` and `a'`, and the invertible modification `η` at the point `uy'`.
    have hf0 := (Classical.choose_spec (stackPoints_map_continuous f0)).2
      ⟨Sy, hSy, oy⟩
    have ha'eq := (Classical.choose_spec (stackPoints_map_continuous a')).2
      ⟨Sy, hSy, ⟨⟨uy'⟩⟩⟩
    rw [hf0, ← hoy']
    rw [ha'eq]
    have : IsIso ((η.app (.mk (op Sy))).toNatTrans.app ⟨⟨uy'⟩⟩) :=
      hηiso Sy ⟨⟨uy'⟩⟩
    have hcomp_obj :
        ((a0.vcomp f0).app ⟨op Sy⟩).toFunctor.obj ⟨⟨uy'⟩⟩ =
          (f0.app ⟨op Sy⟩).toFunctor.obj oy := by
      rw [hoy]
      rfl
    have hmk :
        (Quot.mk _ ⟨Sy, hSy,
            ((a0.vcomp f0).app ⟨op Sy⟩).toFunctor.obj ⟨⟨uy'⟩⟩⟩ : StackPoints X) =
          (Quot.mk _ ⟨Sy, hSy, (a'.app ⟨op Sy⟩).toFunctor.obj ⟨⟨uy'⟩⟩⟩ :
            StackPoints X) :=
      StackPoints.mk_eq_of_pullback_iso hSy hSy hSy (𝟙 Sy) (𝟙 Sy)
        ((X.toSchPseudofunctor.map (𝟙 Sy).op.toLoc).toFunctor.mapIso
          (asIso ((η.app (.mk (op Sy))).toNatTrans.app ⟨⟨uy'⟩⟩)))
    rw [hcomp_obj] at hmk
    exact hmk

end HodgeAtoms.Stack
