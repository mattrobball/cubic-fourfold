module

public meta import HodgeAtoms.Blueprint.Attr
public import StacksFrontier.AlgebraicGeometry.Groupoids.Stabilizer.RestrictionGroupoid
public import StacksFrontier.AlgebraicGeometry.Groupoids.Stabilizer.Basic
public import StacksFrontier.AlgebraicGeometry.Morphisms.QuasiFinite.BaseChange
import StacksFrontier.AlgebraicGeometry.Groupoids.Stabilizer.RestrictionStabilizer

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.Groupoids
open Stacks.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Local quasi-finiteness of the stabilizer survives restriction along any object map. -/
theorem locallyQuasiFinite_restrict_stabilizer {S : Scheme.{u}} (G : GroupoidScheme S)
    {U' : Over S} (j : U' ⟶ G.objects) [LocallyQuasiFinite (stabilizer G).hom] :
    LocallyQuasiFinite (stabilizer (GroupoidScheme.restrict G j).groupoid).hom := by
  obtain ⟨X, p, rfl⟩ := Over.mk_surjective U'
  obtain ⟨g, hg, rfl⟩ := Over.homMk_surjective j
  change X ⟶ G.objects.left at g
  change g ≫ G.objects.hom = p at hg
  subst p
  let j' : Over.mk (g ≫ G.objects.hom) ⟶ G.objects := Over.homMk g
  let R := GroupoidScheme.restrict G j'
  let e := restrictStabilizerIso G g
  have h : LocallyQuasiFinite (pullback.fst g (stabilizer G).hom) :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback
      (IsPullback.of_hasPullback g (stabilizer G).hom).flip inferInstance
  have : MorphismProperty.RespectsIso (@LocallyQuasiFinite.{u}) :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  have : IsIso e.hom.left := (Over.forget X).map_isIso e.hom
  apply (MorphismProperty.cancel_right_of_respectsIso (@LocallyQuasiFinite.{u})
    (stabilizer R.groupoid).hom (eqToHom (congrArg Over.left R.objects_eq))).mp
  have hw : e.hom.left ≫ pullback.fst g (stabilizer G).hom =
      (stabilizer R.groupoid).hom ≫ eqToHom (congrArg Over.left R.objects_eq) := Over.w e.hom
  rw [← hw]
  exact (MorphismProperty.cancel_left_of_respectsIso (@LocallyQuasiFinite.{u})
    e.hom.left (pullback.fst g (stabilizer G).hom)).mpr h

end HodgeAtoms.Stack
