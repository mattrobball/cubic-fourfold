module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.smooth_surjective_pullback_reflects_zero.geometric_stalks_detect_zero_module
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.geometric_points_conservative
import Mathlib.CategoryTheory.Sites.Point.Skyscraper
import Mathlib.CategoryTheory.Functor.EpiMono
import Mathlib.Algebra.Category.Grp.AB

public section

open CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u

/-- A morphism of sheaves of modules on the small étale site of a Deligne–Mumford stack is
zero if its stalk map in abelian groups vanishes at every point of the small étale site whose
fiber functor is represented by a geometric point of the stack. The Deligne–Mumford
hypothesis (an étale surjective atlas by a scheme) is what reduces the Stacks Project
Tag 03PU scheme result to this stack: for an arbitrary stack the geometric points need
not be conservative here. Proof: conservativity of the geometric points
(`geometricPoints_conservative`) applied to the image sheaf of the underlying map in abelian
groups, whose stalk is the image of the stalk map, hence zero; the forgetful functor from
module sheaves to abelian sheaves then reflects vanishing. -/
@[blueprint "geometric_stalks_detect_zero_morphism"]
theorem geometricStalks_detectZeroMorphism {Y : StackInGroupoids.{u}} (_hY : IsDeligneMumford Y)
    (A B : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor)))
    (r : A ⟶ B)
    (hr : ∀ (p : GrothendieckTopology.Point.{u + 1} (etaleTopology Y.toSchPseudofunctor)),
      (∃ x : GeometricPoint Y, Nonempty (p.fiber ≅ geometricPointEtaleFiber x.point)) →
        ((p.sheafFiber (A := AddCommGrpCat.{u + 1})).map
          ((SheafOfModules.toSheaf (ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor))).map
            r) = 0)) :
    r = 0 := by
  set F := SheafOfModules.toSheaf (ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor)) with hF
  set r' := F.map r with hr'def
  have hI' : Limits.IsZero (Limits.image r') := by
    have hcons := geometricPoints_conservative (X := Y)
    have hrefl := hcons.jointlyReflectIsomorphisms (AddCommGrpCat.{u + 1})
    have hiso : CategoryTheory.IsIso (0 : Limits.image r' ⟶ Limits.image r') := by
      rw [hrefl.isIso_iff]
      intro Φ
      have hstalk : Limits.IsZero
          ((Φ.obj.sheafFiber (A := AddCommGrpCat.{u + 1})).obj (Limits.image r')) := by
        have hcomp : (Φ.obj.sheafFiber (A := AddCommGrpCat.{u + 1})).map
              (Limits.factorThruImage r') ≫
            (Φ.obj.sheafFiber (A := AddCommGrpCat.{u + 1})).map (Limits.image.ι r') = 0 := by
          rw [← Functor.map_comp, Limits.image.fac]
          exact hr Φ.obj Φ.property
        have hm : (Φ.obj.sheafFiber (A := AddCommGrpCat.{u + 1})).map
            (Limits.image.ι r') = 0 :=
          (cancel_epi ((Φ.obj.sheafFiber (A := AddCommGrpCat.{u + 1})).map
            (Limits.factorThruImage r'))).mp (by simpa using hcomp)
        exact Limits.IsZero.of_mono_eq_zero _ hm
      exact hstalk.isIso hstalk _
    exact (Limits.IsZero.iff_id_eq_zero _).mpr (Limits.isIsoZeroSelfEquiv _ hiso)
  have hr0 : r' = 0 := by
    rw [← Limits.image.fac r', hI'.eq_zero_of_src (Limits.image.ι r')]
    simp
  exact CategoryTheory.Functor.Faithful.map_injective (F := F) (by simpa using hr0)

end HodgeAtoms.Stack
