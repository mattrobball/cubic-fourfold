module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.prestable_marked_cotangent_representation
public import HodgeAtoms.Nodes.Concepts.marked_curve_infinitesimal_lifts
public import HodgeAtoms.Nodes.Concepts.prestable_marked_cotangent_representation.along
import all HodgeAtoms.Nodes.Concepts.prestable_marked_cotangent_representation.along
import HodgeAtoms.Nodes.Concepts.prestable_marked_cotangent_representation.api
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback

public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open HodgeAtoms.Stack.MarkedCurveSections

namespace HodgeAtoms.Stack

universe u
open scoped Bicategory Pseudofunctor.StrongTrans

set_option backward.isDefEq.respectTransparency false
open scoped Pseudofunctor.StrongTrans

/-- Affine description of the representing property along a classifying map. -/
theorem isMarkedCotangentRepresentationAlong_iff {n : ℕ} (i : Fin n) {X : StackInGroupoids.{u}}
    (b : X.toSchPseudofunctor ⟶ markedCurveStack n)
    {L : StackFiniteLocallyFreeModule X} :
    IsMarkedCotangentRepresentationAlong i b L ↔
      let obj {R : CommRingCat.{u}} (x : X.toSchPseudofunctor.obj ⟨op (Spec R)⟩) :
          X.toSchPseudofunctor.CoGrothendieck := ⟨Spec R, x⟩
      let sections {R : CommRingCat.{u}} (x : X.toSchPseudofunctor.obj ⟨op (Spec R)⟩) : ModuleCat.{u} R :=
        (ModuleCat.restrictScalars (Scheme.ΓSpecIso R).inv.hom).obj (L.carrier.val.obj (op (obj x)))
      letI {R : CommRingCat.{u}} (N : ModuleCat.{u} R) : Module (MulOpposite R) N :=
        Module.compHom N (RingEquiv.toOpposite R).symm.toRingHom
      letI {R : CommRingCat.{u}} (N : ModuleCat.{u} R) : IsCentralScalar R N := ⟨fun _ _ => rfl⟩
      ∃ e : ∀ (R : CommRingCat.{u}) (x : X.toSchPseudofunctor.obj ⟨op (Spec R)⟩) (N : ModuleCat.{u} R),
            (sections x ⟶ N) ≃ markedCurveInfinitesimalLifts (familyOf ((b.app ⟨op (Spec R)⟩).toFunctor.obj x)) i N,
          ∀ {R A : CommRingCat.{u}} (f : R ⟶ A) (x : X.toSchPseudofunctor.obj ⟨op (Spec A)⟩) (y : X.toSchPseudofunctor.obj ⟨op (Spec R)⟩)
            (t : obj x ⟶ obj y) (_ht : t.base = Spec.map f)
            (N : ModuleCat.{u} R) (P : ModuleCat.{u} A) (g : TrivSqZeroExt R N →+* TrivSqZeroExt A P),
            (∀ r, g (TrivSqZeroExt.inl r) = TrivSqZeroExt.inl (f r)) →
            (∀ s, (g (TrivSqZeroExt.inr s)).fst = 0) →
            ∀ (ω : sections y ⟶ N) (ω' : sections x ⟶ P),
              (∀ a, ω' (L.carrier.val.map t.op a) = (g (TrivSqZeroExt.inr (ω a))).snd) →
              let arrow := (familyHom ((Pseudofunctor.CoGrothendieck.map b).map t).fiber).left.hom ≫
                pullback.fst (familyOf ((b.app ⟨op (Spec R)⟩).toFunctor.obj y)).space.hom.hom (AlgSpace.ofScheme.map t.base).hom
              arrow.app (op (Spec (CommRingCat.of (TrivSqZeroExt A P)))) (e A x P ω').val =
                (familyOf ((b.app ⟨op (Spec R)⟩).toFunctor.obj y)).space.left.obj.map (Spec.map (CommRingCat.ofHom g)).op (e R y N ω).val := Iff.rfl

variable {n : ℕ} (i : Fin n)
    (hG : IsGroupoidValued (markedCurveStack.{u} n))
    (hS : (markedCurveStack.{u} n).IsStack Scheme.fppfTopology)

set_option quotPrecheck false in
local notation "Curves" => (⟨markedCurveStack n, hG, hS⟩ : StackInGroupoids)

/-- Restrict the universal representing property to the tests of a family. -/
theorem isMarkedCotangentRepresentationAlong_pullback
    {X : StackInGroupoids.{u}} (b : StackInGroupoids.Hom X Curves)
    {L : StackFiniteLocallyFreeModule Curves}
    (h : IsPrestableMarkedCotangentRepresentation i hG hS L) :
    IsMarkedCotangentRepresentationAlong i (X := X) b (stackFiniteLocallyFree_pullback b L) := by
  obtain ⟨_, e, he⟩ := (isPrestableMarkedCotangentRepresentation_iff i hG hS).mp h
  refine ⟨fun R x N => e R ((b.app ⟨op (Spec R)⟩).toFunctor.obj x) N, ?_⟩
  intro R A f x y t ht N P g hl hr a a' ha
  exact he f _ _ ((Pseudofunctor.CoGrothendieck.map b).map t) ht N P g hl hr a a' ha

/-- The identity family recovers the universal lifting test. -/
theorem isMarkedCotangentRepresentationAlong_id
    {L : StackFiniteLocallyFreeModule Curves}
    (h : IsPrestableMarkedCotangentRepresentation i hG hS L) :
    IsMarkedCotangentRepresentationAlong i (X := Curves) (𝟙 _) L := by
  obtain ⟨_, e, he⟩ := (isPrestableMarkedCotangentRepresentation_iff i hG hS).mp h
  refine ⟨e, ?_⟩
  intro R A f x y t ht N P g hl hr a a' ha

  refine he f x y ((Pseudofunctor.CoGrothendieck.map (𝟙 (markedCurveStack n))).map t) ht
    N P g hl hr a a' ?_
  rw [Pseudofunctor.CoGrothendieck.map_id_map]
  exact ha

end HodgeAtoms.Stack
