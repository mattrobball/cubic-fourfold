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
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.finite_inertia_slice_quotient_stack_representable_holds
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.finite_inertia_slice_quotient_stack_representable_triples

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Limits

namespace HodgeAtoms.Stack

universe u

/-- Step of `finite_inertia_slice_quotient_stack`: if the self 2-fibre product of
`a0 : h_U' ⟶ W0` is represented by `P` through the source and target of the groupoid `GP`
(source and target flat and locally of finite presentation) and every object of `W0` over a
scheme `T` becomes isomorphic, after pullback along a covering family of `T` for the fppf
topology, to an object in the image of `a0`, then `a0` is representable by algebraic spaces
that are flat and locally of finite presentation on some etale presentation, and is
representable by algebraic spaces that are surjective on some etale presentation. -/
@[blueprint "finite_inertia_slice_quotient_stack_representable"]
theorem finiteInertia_sliceQuotientStackRepresentable (U' P : Scheme.{u})
    (GP : AffineSchemeGroupoid U' P)
    (hGPsflat : Flat GP.source) (hGPtflat : Flat GP.target)
    (hGPslfp : LocallyOfFinitePresentation GP.source)
    (hGPtlfp : LocallyOfFinitePresentation GP.target)
    (W0 : StackInGroupoids.{u}) (a0 : StackInGroupoids.Hom (schemeStack U') W0)
    (R0rep : SpaceRep a0 a0) (ε : yoneda.obj P ≅ R0rep.space)
    (hsource : ε.hom ≫ R0rep.toSource = yoneda.map GP.source)
    (htarget : ε.hom ≫ R0rep.toBase = yoneda.map GP.target)
    (hmatch : SpaceRepGroupoidMatch R0rep ε GP)
    (hlocal : ∀ (T : Scheme.{u})
      (t : (schemeStack T).toSchPseudofunctor.StrongTrans W0.toSchPseudofunctor),
      ∃ (ι : Type u) (Xι : ι → Scheme.{u}) (fι : ∀ i, Xι i ⟶ T),
        Sieve.ofArrows Xι fι ∈ Scheme.fppfTopology T ∧
        ∀ i, ∃ (x : Xι i ⟶ U'), Nonempty
          ((a0.app ⟨op (Xι i)⟩).toFunctor.obj ⟨⟨x⟩⟩ ≅
            (t.app ⟨op (Xι i)⟩).toFunctor.obj ⟨⟨fι i⟩⟩)) :
    IsRepresentableWith (HoldsViaSome (@Flat ⊓ @LocallyOfFinitePresentation)) a0 ∧
    IsRepresentableWith (HoldsViaSome @Surjective) a0 := by
  have key : ∀ (T : Scheme.{u})
      (t : (schemeStack T).toSchPseudofunctor.StrongTrans W0.toSchPseudofunctor),
      ∃ R : SpaceRep a0 t,
        HoldsViaSome (@Flat ⊓ @LocallyOfFinitePresentation) R.toBase ∧
          HoldsViaSome @Surjective R.toBase := by
    intro T t
    obtain ⟨S, equiv, isEquiv, nat, q, hq, hSheaf, ι, Xι, fι, hcover, hdata⟩ :=
      finiteInertia_sliceQuotientStackRepresentableTriples U' P GP hGPsflat hGPtflat
        hGPslfp hGPtlfp W0 a0 R0rep ε hsource htarget hmatch hlocal T t
    choose Qι rι aι hι using hdata
    have hpb : ∀ i, IsPullback (aι i) (yoneda.map (rι i)) q (yoneda.map (fι i)) :=
      fun i => (hι i).1
    have hflat : ∀ i, Flat (rι i) := fun i => (hι i).2.1
    have hlfp : ∀ i, LocallyOfFinitePresentation (rι i) := fun i => (hι i).2.2.1
    have hsec : ∀ i, ∃ sec : Xι i ⟶ Qι i, sec ≫ rι i = 𝟙 (Xι i) :=
      fun i => (hι i).2.2.2
    obtain ⟨hAlg, hHoldFlat, hHoldSurj⟩ :=
      finiteInertia_sliceQuotientStackRepresentableHolds q hSheaf hcover Qι rι aι hpb
        hflat hlfp hsec
    let R : SpaceRep a0 t :=
      { space := S
        isAlgebraicSpace := hAlg
        equiv := equiv
        isEquivalence := isEquiv
        naturality := nat }
    have htoBase : R.toBase = q := by
      ext b x
      exact (hq b x).symm
    refine ⟨R, ?_, ?_⟩
    · rw [htoBase]; exact hHoldFlat
    · rw [htoBase]; exact hHoldSurj
  refine ⟨⟨(schemeStack U').isGroupoid, W0.isGroupoid, fun T t => ?_⟩,
    ⟨(schemeStack U').isGroupoid, W0.isGroupoid, fun T t => ?_⟩⟩
  · obtain ⟨R, h1, -⟩ := key T t
    exact ⟨R, h1⟩
  · obtain ⟨R, -, h2⟩ := key T t
    exact ⟨R, h2⟩

end HodgeAtoms.Stack
