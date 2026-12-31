module

public meta import HodgeAtoms.Blueprint.Attr
public import StacksFrontier.AlgebraicGeometry.Groupoids.Basic
public import StacksFrontier.AlgebraicGeometry.Groupoids.Stabilizer.Basic
import StacksFrontier.AlgebraicGeometry.Groupoids.FiniteFlatAffine.EtaleQuotientMorphism
import StacksFrontier.AlgebraicGeometry.Groupoids.Stabilizer.Evaluation
import StacksFrontier.AlgebraicGeometry.Spaces.Groupoids.EtaleLocalizationStabilizerPart
import Mathlib.CategoryTheory.Limits.Shapes.Equalizers

/-!
# Finiteness of a stabilizer fibre from finiteness of the equalizer fibre

Step of `finite_inertia_slice_splitting_neighbourhood`: for a groupoid scheme, the
stabilizer fibre over a point of the object scheme injects (via the stabilizer arrow)
into the fibre of the equalizer of source and target over that point, so finiteness of
the latter gives finiteness of the former.
-/

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry Limits

namespace HodgeAtoms.Stack

universe u

/-- If the fibre of the equalizer of source and target over a point `u` of the object
scheme is finite, then the fibre of the stabilizer scheme over `u` is finite. -/
@[blueprint "finite_inertia_slice_splitting_neighbourhood_stabilizer_finite"]
theorem finiteInertia_sliceSplittingNeighbourhood_stabilizerFinite
    {S : Scheme.{u}} (GS : Stacks.Groupoids.GroupoidScheme S) (u : ↥GS.objects.left)
    (hfin : Set.Finite {r : ↥(equalizer GS.source.left GS.target.left) |
      (equalizer.ι GS.source.left GS.target.left ≫ GS.target.left).base r = u}) :
    Set.Finite {x : ↥(Stacks.AlgebraicGeometry.stabilizer GS).left |
      (Stacks.AlgebraicGeometry.stabilizer GS).hom.base x = u} := by
  let e : (Stacks.AlgebraicGeometry.stabilizer GS).left ⟶
      equalizer GS.source.left GS.target.left :=
    equalizer.lift (Stacks.AlgebraicGeometry.stabilizerArrow GS) (by
      rw [Stacks.AlgebraicGeometry.stabilizerArrow_comp_source,
        Stacks.AlgebraicGeometry.stabilizerArrow_comp_target])
  have key : ∀ x : ↥(Stacks.AlgebraicGeometry.stabilizer GS).left,
      (equalizer.ι GS.source.left GS.target.left).base (e.base x) =
        (Stacks.AlgebraicGeometry.stabilizerArrow GS).base x := fun x => by
    rw [← Scheme.Hom.comp_apply, equalizer.lift_ι]
  have hinj : Set.InjOn (fun x => e.base x)
      {x : ↥(Stacks.AlgebraicGeometry.stabilizer GS).left |
        (Stacks.AlgebraicGeometry.stabilizer GS).hom.base x = u} := by
    intro x _ y _ hxy
    have harr : (Stacks.AlgebraicGeometry.stabilizerArrow GS).base x =
        (Stacks.AlgebraicGeometry.stabilizerArrow GS).base y := by
      have h := congrArg
        (fun r => (equalizer.ι GS.source.left GS.target.left).base r) hxy
      rwa [key x, key y] at h
    exact Stacks.AlgebraicGeometry.stabilizerArrow_injective GS harr
  have hmaps : (fun x => e.base x) ''
      {x : ↥(Stacks.AlgebraicGeometry.stabilizer GS).left |
        (Stacks.AlgebraicGeometry.stabilizer GS).hom.base x = u} ⊆
      {r : ↥(equalizer GS.source.left GS.target.left) |
        (equalizer.ι GS.source.left GS.target.left ≫ GS.target.left).base r = u} := by
    rintro _ ⟨x, hx, rfl⟩
    show (equalizer.ι GS.source.left GS.target.left ≫ GS.target.left).base (e.base x) = u
    rw [Scheme.Hom.comp_apply, key, Stacks.AlgebraicGeometry.stabilizerArrow_target_apply]
    exact hx
  exact Set.Finite.of_finite_image (hfin.subset hmaps) hinj

end HodgeAtoms.Stack
