module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import StacksFrontier.AlgebraicGeometry.Groupoids.InvariantSubscheme.Basic
public import StacksFrontier.AlgebraicGeometry.Groupoids.Slicing.MaxSliceQuasiFinite
public import StacksFrontier.AlgebraicGeometry.Groupoids.Stabilizer.RestrictionGroupoid
public import StacksFrontier.AlgebraicGeometry.Groupoids.Stabilizer.Basic
public import StacksFrontier.AlgebraicGeometry.Morphisms.QuasiFinite.BaseChange
import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected
import StacksFrontier.AlgebraicGeometry.Groupoids.OpenIdentityUnramifiedSource
import StacksFrontier.AlgebraicGeometry.SchemeTheoreticImage.Basic
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_point_free.closed_restriction
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_point_free.restriction_stabilizer
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_point_free.affine_slice
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_point_free.reduced_slice
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_point_free.slice_pullback
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_point_free.saturate_slice

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.Groupoids
open Stacks.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- On a reduced closed invariant restriction, a finite type point guarantees
a reduced affine slice with finite surjective saturation over a nonempty invariant open. -/
theorem exists_reduced_affine_slice_over_invariant_open
    {S : Scheme.{u}} (G : GroupoidScheme S)
    [IsNoetherian G.objects.left] [IsNoetherian G.arrows.left]
    [Smooth G.source.left] [Smooth G.target.left]
    [LocallyQuasiFinite (stabilizer G).hom]
    {U' : Over S} (j : U' ⟶ G.objects) [IsClosedImmersion j.left] [IsReduced U'.left]
    (hj : IsInvariantSet G (Set.range j.left.base)) :
    let H := (GroupoidScheme.restrict G j).groupoid
    ∀ (u : H.objects.left), IsFiniteTypePoint u →
    ∃ (Z : Scheme.{u}) (g : Z ⟶ H.objects.left) (W : H.objects.left.Opens),
      IsReduced Z ∧ IsAffine Z ∧ IsImmersion g ∧ LocallyOfFinitePresentation g ∧
      (W : Set H.objects.left).Nonempty ∧ IsInvariantOpen H W ∧
      IsFinite ((pullback.snd g H.target.left ≫ H.source.left) ∣_ W) ∧
      Surjective ((pullback.snd g H.target.left ≫ H.source.left) ∣_ W) := by
  let R := GroupoidScheme.restrict G j
  intro H u hu
  have pb : IsPullback (restrictionArrowsToArrows G j).left
      (restrictionSource G j).left G.source.left j.left :=
    (isPullback_restrictionSource_of_closed_invariant G j hj).map (Over.forget S)
  have : IsClosedImmersion (restrictionArrowsToArrows G j).left :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback pb.flip inferInstance
  have : IsNoetherian H.objects.left := by
    rw [show H.objects = U' from R.objects_eq]
    exact isNoetherian_of_isClosedImmersion j.left
  have : IsNoetherian H.arrows.left := by
    rw [show H.arrows = restrictionArrows G j from R.arrows_eq]
    exact isNoetherian_of_isClosedImmersion (restrictionArrowsToArrows G j).left
  have : Smooth (restrictionSource G j).left :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback pb inferInstance
  have : Smooth H.source.left := by
    change Smooth R.groupoid.source.left
    rw [R.source_eq, Over.comp_left, Over.comp_left, Over.eqToHom_left, Over.eqToHom_left]
    infer_instance
  have : Smooth H.target.left := by
    have : IsIso H.inverse := H.isIso_inverse
    have : IsIso H.inverse.left := (Over.forget S).map_isIso H.inverse
    rw [← H.source_inverse, Over.comp_left]
    infer_instance
  have : LocallyQuasiFinite (stabilizer H).hom := locallyQuasiFinite_restrict_stabilizer G j
  obtain ⟨Z, g, W, ha, hi, hp, hn, hf, hs⟩ :=
    exists_affine_slice_finite_over_nonempty_open H u hu
  let i := Stacks.AlgebraicGeometry.Scheme.reductionι Z
  let f := pullback.snd (i ≫ g) H.target.left ≫ H.source.left
  have red : IsFinite (f ∣_ W) ∧ Surjective (f ∣_ W) :=
    finite_surjective_slice_reduction g H.target.left H.source.left W
  obtain ⟨hfin, hsur⟩ := red
  obtain ⟨e⟩ := sliceSource_pullback_iso H (i ≫ g)
  obtain ⟨V, hWV, hV, hF, hS⟩ := exists_invariant_open_finite_surjective H f e W hn
  exact ⟨_, i ≫ g, V, inferInstance, isAffine_of_isAffineHom i, inferInstance,
    inferInstance, hn.mono hWV, hV, hF, hS⟩

end HodgeAtoms.Stack
