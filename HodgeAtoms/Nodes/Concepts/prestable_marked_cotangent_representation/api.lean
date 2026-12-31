module

public import HodgeAtoms.Nodes.Concepts.prestable_marked_cotangent_representation
import all HodgeAtoms.Nodes.Concepts.prestable_marked_cotangent_representation
public import HodgeAtoms.Nodes.Concepts.marked_curve_infinitesimal_lifts

/-!
# API for `IsPrestableMarkedCotangentRepresentation`
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open HodgeAtoms.Stack.MarkedCurveSections

namespace HodgeAtoms.Stack

universe u

variable {n : ℕ} (i : Fin n)
    (hG : IsGroupoidValued (markedCurveStack.{u} n))
    (hS : (markedCurveStack.{u} n).IsStack Scheme.fppfTopology)

set_option quotPrecheck false in
local notation "Curves" => (⟨markedCurveStack n, hG, hS⟩ : StackInGroupoids)

set_option backward.isDefEq.respectTransparency false in
/-- A line representing the cotangent lines at a marking has rank one at every test point. -/
theorem IsPrestableMarkedCotangentRepresentation.rank_eq_one
    {L : StackFiniteLocallyFreeModule Curves}
    (h : IsPrestableMarkedCotangentRepresentation i hG hS L) (x) (t : x.base) :
    FiniteLocallyFreeSheaf.rank (L.pullback x) t = 1 :=
  h.1 x t

set_option backward.isDefEq.respectTransparency false in
/-- Unfolding of `IsPrestableMarkedCotangentRepresentation`: rank one at every test point
together with a functorial family of bijections between affine `R`-linear maps from sections
of `L` and relative first-order lifts of the `i`-th marking. -/
theorem isPrestableMarkedCotangentRepresentation_iff
    {L : StackFiniteLocallyFreeModule Curves} :
    IsPrestableMarkedCotangentRepresentation i hG hS L ↔
      let obj {R : CommRingCat.{u}} (x : Family n (Spec R)) :
          (markedCurveStack n).CoGrothendieck := ⟨Spec R, x⟩
      let sections {R : CommRingCat.{u}} (x : Family n (Spec R)) : ModuleCat.{u} R :=
        (ModuleCat.restrictScalars (Scheme.ΓSpecIso R).inv.hom).obj (L.carrier.val.obj (op (obj x)))
      letI {R : CommRingCat.{u}} (N : ModuleCat.{u} R) : Module (MulOpposite R) N :=
        Module.compHom N (RingEquiv.toOpposite R).symm.toRingHom
      letI {R : CommRingCat.{u}} (N : ModuleCat.{u} R) : IsCentralScalar R N := ⟨fun _ _ => rfl⟩
      (∀ x, ∀ t : x.base, FiniteLocallyFreeSheaf.rank (L.pullback x) t = 1) ∧
        ∃ e : ∀ (R : CommRingCat.{u}) (x : Family n (Spec R)) (N : ModuleCat.{u} R),
            (sections x ⟶ N) ≃ markedCurveInfinitesimalLifts (familyOf x) i N,
          ∀ {R A : CommRingCat.{u}} (f : R ⟶ A) (x : Family n (Spec A)) (y : Family n (Spec R))
            (t : obj x ⟶ obj y) (_ht : t.base = Spec.map f)
            (N : ModuleCat.{u} R) (P : ModuleCat.{u} A) (g : TrivSqZeroExt R N →+* TrivSqZeroExt A P),
            (∀ r, g (TrivSqZeroExt.inl r) = TrivSqZeroExt.inl (f r)) →
            (∀ s, (g (TrivSqZeroExt.inr s)).fst = 0) →
            ∀ (ω : sections y ⟶ N) (ω' : sections x ⟶ P),
              (∀ a, ω' (L.carrier.val.map t.op a) = (g (TrivSqZeroExt.inr (ω a))).snd) →
              let arrow := (familyHom t.fiber).left.hom ≫
                pullback.fst (familyOf y).space.hom.hom (AlgSpace.ofScheme.map t.base).hom
              arrow.app (op (Spec (CommRingCat.of (TrivSqZeroExt A P)))) (e A x P ω').val =
                (familyOf y).space.left.obj.map (Spec.map (CommRingCat.ofHom g)).op (e R y N ω).val := by
  unfold IsPrestableMarkedCotangentRepresentation
  exact Iff.rfl

end HodgeAtoms.Stack
