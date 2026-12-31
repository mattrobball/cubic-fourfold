module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import StacksFrontier.AlgebraicGeometry.Smooth.InfinitesimalLifting
public import StacksFrontier.AlgebraicGeometry.Smooth.FormallySmoothScheme
public import StacksFrontier.AlgebraicGeometry.Thickenings.BaseChange
public import StacksFrontier.AlgebraicGeometry.Morphisms.ImmersionsAndAffine.Immersions
public import StacksFrontier.AlgebraicGeometry.MoreMorphisms.Deformation.Properties

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- If a proper morphism `f` is the restriction along a small extension `B' -> B` of a flat
morphism `f'`, then `f'` is proper. -/
theorem isProper_of_flat_lift_small_extension
    {B' B : Type u} [CommRing B'] [CommRing B] (φ : B' →+* B)
    [IsLocalRing B']
    (hφ : Stacks.InfinitesimalLifting.IsSmallExtension (CommRingCat.ofHom φ))
    {X X' : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of B)}
    {f' : X' ⟶ Spec (CommRingCat.of B')} (p : X ⟶ X')
    [Flat f'] [IsProper f]
    (hsq : IsPullback p f f' (Spec.map (CommRingCat.ofHom φ))) :
    IsProper f' := by
  classical
  have hsurj : Function.Surjective φ := by
    simpa only [CommRingCat.hom_ofHom] using
      (hφ.2.2.2.2.1 : Function.Surjective (CommRingCat.ofHom φ).hom)
  have hsurjCat : Function.Surjective (CommRingCat.ofHom φ) := by
    simpa using hsurj
  let iS : Spec (CommRingCat.of B) ⟶ Spec (CommRingCat.of B') :=
    Spec.map (CommRingCat.ofHom φ)
  have hclosed : IsClosedImmersion iS :=
    AlgebraicGeometry.IsClosedImmersion.spec_of_surjective (CommRingCat.ofHom φ) hsurjCat
  have hsqzero := Stacks.InfinitesimalLifting.IsSmallExtension.isSquareZeroSurjection
    (CommRingCat.ofHom φ) hφ
  have hker : (RingHom.ker (CommRingCat.ofHom φ).hom) ^ 2 = ⊥ := hsqzero.2.2.2
  have hkerApp : RingHom.ker (Scheme.Hom.appTop iS).hom ^ 2 = ⊥ :=
    Stacks.Smooth.ker_specMap_appTop_pow_eq_bot (CommRingCat.ofHom φ) hker
  haveI : IsClosedImmersion iS := hclosed
  have hqc : QuasiCompact iS :=
    ((Stacks.AlgebraicGeometry.isClosedImmersion_finiteType_and_isImmersion_locallyOfFiniteType).1
      iS).2
  haveI : QuasiCompact iS := hqc
  have hkerSheaf : iS.ker ^ 2 = ⊥ :=
    (Stacks.Smooth.ker_pow_eq_bot_iff_of_isAffine iS 2).mpr hkerApp
  have hfin : Stacks.Thickenings.IsFiniteOrderThickening iS :=
    ⟨hclosed, 1, by simpa using hkerSheaf⟩
  have hthickS : Stacks.Thickenings.IsThickening iS := hfin.isThickening
  have hthickX : Stacks.Thickenings.IsThickening p :=
    Stacks.Thickenings.isThickening_of_isPullback hsq hthickS
  let d : Stacks.Thickenings.CartesianFiniteOrderDeformationDiagram.{u} :=
    { S := Spec (CommRingCat.of B)
      S' := Spec (CommRingCat.of B')
      iS := iS
      iS_finiteOrder := hfin
      X := X
      X' := X'
      iX := p
      iX_thickening := hthickX
      Y := Spec (CommRingCat.of B)
      Y' := Spec (CommRingCat.of B')
      iY := iS
      iY_thickening := hthickS
      pX := f
      pX' := f'
      pY := 𝟙 (Spec (CommRingCat.of B))
      pY' := 𝟙 (Spec (CommRingCat.of B'))
      f := f
      f' := f'
      f_over_S := by simp
      f'_over_S' := by simp
      f_thickening_comm := hsq.w.symm
      X_cartesian := hsq
      Y_cartesian := IsPullback.id_vert _
      X'_flat := inferInstance }
  exact (Stacks.Thickenings.CartesianFiniteOrderDeformationDiagram.isProper_iff d).mp
    (by exact inferInstance : IsProper f)

end HodgeAtoms.Stack
