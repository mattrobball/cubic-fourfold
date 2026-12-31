module
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Locus.Basic
import TauCeti.AlgebraicGeometry.Noetherian
import StacksFrontier.AlgebraicGeometry.AffineSymmetricAlgebra.BaseChange
import Mathlib.RingTheory.KrullDimension.Zero
import Mathlib.RingTheory.Localization.Submodule

public section
open AlgebraicGeometry CategoryTheory
namespace HodgeAtoms

/-- An affine open neighbourhood of a field-valued point inside a
prescribed open of a smooth affine chart over a Noetherian base. -/
theorem bigJFixed_affine_shrink {A R K : Type} [CommRing A] [IsNoetherianRing A]
    [CommRing R] [Field K] (b : Spec (.of R) ⟶ Spec (.of A)) [Smooth b]
    (y : Spec (.of K) ⟶ Spec (.of R)) (V : (Spec (.of R)).Opens)
    (hy : y (IsLocalRing.closedPoint K) ∈ V) :
    ∃ (L : Type) (_ : CommRing L) (_ : IsNoetherianRing L) (_ : Algebra R L)
      (z : Spec (.of K) ⟶ Spec (.of L)), z ≫ Spec.algebraMap R L = y ∧
      IsOpenImmersion (Spec.algebraMap R L) ∧ Set.range (Spec.algebraMap R L) ⊆ V := by
  have : IsLocallyNoetherian (Spec (.of A)) := isLocallyNoetherian_Spec.mpr inferInstance
  have hRloc : IsLocallyNoetherian (Spec (.of R)) := LocallyOfFiniteType.isLocallyNoetherian b
  have hR : IsNoetherianRing R := isLocallyNoetherian_Spec.mp hRloc
  obtain ⟨r, hr, hrV⟩ := Stacks.AffineBaseChange.exists_basicOpen_le (R := .of R) (U := V) hy
  have hnoeth : IsNoetherianRing (Localization.Away r) :=
    IsLocalization.isNoetherianRing (Submonoid.powers r) (Localization.Away r) hR
  have im : Set.range (Spec.algebraMap R (Localization.Away r)) =
      (PrimeSpectrum.basicOpen r : Set (PrimeSpectrum R)) :=
    PrimeSpectrum.localization_away_comap_range (Localization.Away r) r
  have hsub : Set.range (Spec.algebraMap R (Localization.Away r)) ⊆ V := by
    rw [im]
    intro x hx
    exact hrV hx
  have hyk : Set.range y ⊆ Set.range (Spec.algebraMap R (Localization.Away r)) := by
    intro t ht
    obtain ⟨p, rfl⟩ := ht
    have : Subsingleton (PrimeSpectrum K) := Ring.KrullDimLE.subsingleton_primeSpectrum K
    have hp : p = IsLocalRing.closedPoint K := Subsingleton.elim _ _
    rw [im, hp]
    exact hr
  refine ⟨Localization.Away r, inferInstance, hnoeth, inferInstance,
    IsOpenImmersion.lift (Spec.algebraMap R (Localization.Away r)) y hyk, ?_, inferInstance,
    hsub⟩
  exact IsOpenImmersion.lift_fac _ _ _

end HodgeAtoms
