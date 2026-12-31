module

public import StacksFrontier.AlgebraicGeometry.Duality.RelativeDualizingComplexTensorDescription
public import StacksFrontier.CategoryTheory.Adjunction.BaseChangeSquare
import StacksFrontier.AlgebraicGeometry.BlowupTwistUnit.TopFormsTrace

public section

open CategoryTheory AlgebraicGeometry
open Stacks.Duality

attribute [local instance] Stacks.AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

universe u

namespace HodgeAtoms
namespace LocalModel

noncomputable section

/-- Generic bijectivity of precomposition with the relative dualizing trace on a complex with
quasi-coherent cohomology, at the locally small model. -/
theorem relativeDualizingTrace_bijective
    {X Y : Scheme.{u}} (f : X ⟶ Y) [CompactSpace Y] [QuasiSeparatedSpace Y]
    [QuasiCompact f] [QuasiSeparated f]
    (hpush : ∀ (K : quasiCoherentDerivedCategory X) (i : ℤ),
      ((DerivedCategory.homologyFunctor Y.Modules i).obj
        ((derivedPushforward f).obj K.obj)).IsQuasicoherent)
    [(quasiCoherentDerivedPushforward f hpush).IsLeftAdjoint]
    (ωY : quasiCoherentDerivedCategory Y)
    (K : DerivedCategory X.Modules)
    (hK : ∀ i : ℤ,
      ((DerivedCategory.homologyFunctor X.Modules i).obj K).IsQuasicoherent) :
    Function.Bijective (fun t : K ⟶ (relativeDualizingComplex f hpush ωY).obj =>
      (derivedPushforward f).map t ≫ (relativeDualizingComplexTrace f hpush ωY).hom) := by
  let Kqc : quasiCoherentDerivedCategory X := ⟨K, hK⟩
  let e := Stacks.Duality.relativeDualizingComplexHomEquiv f hpush ωY Kqc
  have hmap : ∀ (t : K ⟶ (relativeDualizingComplex f hpush ωY).obj),
      ((quasiCoherentDerivedPushforward f hpush).map
          (ObjectProperty.homMk t : Kqc ⟶ relativeDualizingComplex f hpush ωY)).hom =
        (derivedPushforward f).map t := by
    intro t
    simpa only [ObjectProperty.homMk_hom] using
      Stacks.BlowupTwistUnit.quasiCoherentDerivedPushforward_map_hom f hpush
        (ObjectProperty.homMk t : Kqc ⟶ relativeDualizingComplex f hpush ωY)
  constructor
  · intro t₁ t₂ h
    have hu :
        e (ObjectProperty.homMk t₁ : Kqc ⟶ relativeDualizingComplex f hpush ωY) =
          e (ObjectProperty.homMk t₂ : Kqc ⟶ relativeDualizingComplex f hpush ωY) := by
      apply ObjectProperty.hom_ext
      change ((quasiCoherentDerivedPushforward f hpush).map
          (ObjectProperty.homMk t₁ : Kqc ⟶ relativeDualizingComplex f hpush ωY)).hom ≫
        (relativeDualizingComplexTrace f hpush ωY).hom =
        ((quasiCoherentDerivedPushforward f hpush).map
          (ObjectProperty.homMk t₂ : Kqc ⟶ relativeDualizingComplex f hpush ωY)).hom ≫
        (relativeDualizingComplexTrace f hpush ωY).hom
      rw [hmap t₁, hmap t₂]
      exact h
    have h1 := (Equiv.injective e) hu
    simpa using congrArg (fun u : Kqc ⟶ relativeDualizingComplex f hpush ωY => u.hom) h1
  · intro s
    let u0 : (quasiCoherentDerivedPushforward f hpush).obj Kqc ⟶ ωY :=
      ObjectProperty.homMk s
    let v : Kqc ⟶ relativeDualizingComplex f hpush ωY := e.symm u0
    refine ⟨v.hom, ?_⟩
    have hpoly := Stacks.Duality.relativeDualizingComplexHomEquiv_apply f hpush ωY Kqc v
    have hEq : (quasiCoherentDerivedPushforward f hpush).map v ≫
        relativeDualizingComplexTrace f hpush ωY = u0 := by
      rw [← hpoly]
      exact Equiv.apply_symm_apply e u0
    have h := congrArg (fun w : (quasiCoherentDerivedPushforward f hpush).obj Kqc ⟶ ωY => w.hom)
      hEq
    rw [ObjectProperty.FullSubcategory.comp_hom] at h
    rw [Stacks.BlowupTwistUnit.quasiCoherentDerivedPushforward_map_hom f hpush v] at h
    exact h

end

end LocalModel
end HodgeAtoms

end
