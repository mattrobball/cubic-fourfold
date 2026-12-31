module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.nested_rees
public import HodgeAtoms.Nodes.«def».chow.deformation_space.affine_chart
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.nested_ext
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.rees_pullback
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.nested_map

public section
open CategoryTheory AlgebraicGeometry Ideal.extendedReesAlgebra LaurentPolynomial
namespace HodgeAtoms.Stack

/-- Every map of nested Rees rings over a smooth change of ambient ring pulling back both ideals is Cartesian on spectra if it preserves both parameters. -/
theorem coneSpecialization_nestedPullback {R S : CommRingCat.{0}} [IsDomain S]
    (f : R ⟶ S) (hf : Smooth (Spec.map f)) (I J : Ideal R) (I' J' : Ideal S) (le : I' ≤ J')
    (e : I.map f.hom = I') (e' : J.map f.hom = J') :
    let B := CommRingCat.of (nestedIdeal I J).extendedReesAlgebra
    let P := CommRingCat.of (nestedIdeal I' J').extendedReesAlgebra
    let ι := (algebraMap I.extendedReesAlgebra B).comp (algebraMap R I.extendedReesAlgebra)
    let ι' := (algebraMap I'.extendedReesAlgebra P).comp (algebraMap S I'.extendedReesAlgebra)
    ∀ F : B ⟶ P, F (tInv (nestedIdeal I J)) = tInv (nestedIdeal I' J') →
      F (algebraMap I.extendedReesAlgebra B (tInv I)) =
        algebraMap I'.extendedReesAlgebra P (tInv I') →
      (∀ x, F (ι x) = ι' (f x)) →
      IsPullback (Spec.map F) (Spec.map (CommRingCat.ofHom ι'))
        (Spec.map (CommRingCat.ofHom ι)) (Spec.map f) := by
  intro B P ι ι' F hu hv hc
  obtain ⟨g, pg, gt, gc⟩ := coneSpecialization_reesPullback f hf I I' e
  have hg : Smooth (Spec.map g) := MorphismProperty.of_isPullback (P := @Smooth) pg.flip hf
  obtain ⟨k, pk, kt, kc⟩ := coneSpecialization_reesPullback g hg (nestedIdeal I J)
    (nestedIdeal I' J') (coneSpecialization_nestedMap f I J I' J' e e' g gt gc)
  have ne {A : Type} [CommRing A] [Nontrivial A] (L : Ideal A) : tInv L ≠ 0 := by
    intro h
    have hh := congrArg Subtype.val h
    rw [coe_tInv] at hh
    exact (LaurentPolynomial.isUnit_T (-1 : ℤ)).ne_zero hh
  have nv : algebraMap I'.extendedReesAlgebra P (tInv I') ≠ 0 := by
    obtain ⟨w, -, hw, -⟩ := exists_nestedSwap I' J' le
    exact fun hh => ne _ (hw.symm.trans ((congrArg w hh).trans (map_zero _)))
  let u := tInv (nestedIdeal I J)
  let v := algebraMap I.extendedReesAlgebra B (tInv I)
  have ueq : F u = k u := hu.trans kt.symm
  have veq : F v = k v := hv.trans ((kc _).trans (congrArg _ gt)).symm
  have ceq : ∀ x, F (ι x) = k (ι x) := fun x =>
    (hc x).trans ((kc _).trans (congrArg _ (gc x))).symm
  have nu : F u ≠ 0 := hu ▸ ne _
  have nfv : F v ≠ 0 := hv ▸ nv
  have he : F = k := by
    apply CommRingCat.hom_ext
    refine coneSpecialization_nestedExt I J F.hom k.hom ceq ueq veq ?_ ?_
    · intro b _ y hy
      apply mul_left_cancel₀ nu
      change F u * F y = F u * k y
      rw [← map_mul, hy, ceq, ueq, ← map_mul, hy]
    · intro a _ y hy
      apply mul_left_cancel₀ nu
      apply mul_left_cancel₀ nfv
      change F v * (F u * F y) = F v * (F u * k y)
      rw [← map_mul, ← map_mul, hy, ceq, veq, ueq, ← map_mul, ← map_mul, hy]
  rw [he]
  unfold ι ι'
  rw [CommRingCat.ofHom_comp, CommRingCat.ofHom_comp, Spec.map_comp, Spec.map_comp]
  exact pk.paste_vert pg

end HodgeAtoms.Stack
