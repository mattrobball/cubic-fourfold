module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.Logic.Function.Iterate
import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback.api

public noncomputable section

open CategoryTheory
open scoped TensorProduct DirectSum

namespace HodgeAtoms

/-- Pullback of ordinary rational cohomology, base changed to an algebra `A` over `ℚ`,
commutes with the rational degree-parity sign on total cohomology. -/
theorem ordinaryCohomologyPullback_parity
    {A : Type} [CommRing A] [Algebra ℚ A]
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (x : A ⊗[ℚ] OrdinaryCohomologyRing Y ℚ) :
    ((ordinaryCohomologyPullback ℚ f).toLinearMap.baseChange A)
        ((LinearMap.baseChange A
          (DirectSum.lmap (R := ℚ)
            (fun q : ℕ => ((-1 : ℚ) ^ q) • LinearMap.id (R := ℚ)
              (M := ((TopCat.of Y).singularCohomology (ModuleCat.of ℚ ℚ) ℚ
                (ModuleCat.of ℚ ℚ) q : Type))))) x) =
      (LinearMap.baseChange A
        (DirectSum.lmap (R := ℚ)
          (fun q : ℕ => ((-1 : ℚ) ^ q) • LinearMap.id (R := ℚ)
            (M := ((TopCat.of X).singularCohomology (ModuleCat.of ℚ ℚ) ℚ
              (ModuleCat.of ℚ ℚ) q : Type)))))
        (((ordinaryCohomologyPullback ℚ f).toLinearMap.baseChange A) x) := by
  have hrat : ∀ y : OrdinaryCohomologyRing Y ℚ,
      (ordinaryCohomologyPullback ℚ f).toLinearMap
          (DirectSum.lmap (R := ℚ)
            (fun q : ℕ => ((-1 : ℚ) ^ q) • LinearMap.id (R := ℚ)
              (M := ((TopCat.of Y).singularCohomology (ModuleCat.of ℚ ℚ) ℚ
                (ModuleCat.of ℚ ℚ) q : Type))) y) =
        (DirectSum.lmap (R := ℚ)
          (fun q : ℕ => ((-1 : ℚ) ^ q) • LinearMap.id (R := ℚ)
            (M := ((TopCat.of X).singularCohomology (ModuleCat.of ℚ ℚ) ℚ
              (ModuleCat.of ℚ ℚ) q : Type))))
          ((ordinaryCohomologyPullback ℚ f).toLinearMap y) := by
    intro y
    apply DirectSum.ext
    intro q
    have hP0 : ∀ z : OrdinaryCohomologyRing Y ℚ,
        ((ordinaryCohomologyPullback ℚ f).toLinearMap z) q =
          (TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ)
            (M := ModuleCat.of ℚ ℚ) (TopCat.ofHom f) q).hom (z q) := by
      intro z
      exact HodgeAtoms.Stack.ordinaryCohomologyPullback_apply ℚ (TopCat.ofHom f) z q
    simp only [hP0, DirectSum.lmap_apply, LinearMap.smul_apply, LinearMap.id_apply,
      map_smul]
  induction x using TensorProduct.inductionOn with
  | tmul a y =>
    simp [LinearMap.baseChange_tmul, hrat]
  | add x₁ x₂ hx₁ hx₂ =>
    simp [map_add, hx₁, hx₂]

/-- The `n`-fold iterate of the pullback intertwines the `n`-fold iterate of the
rational degree-parity sign. -/
theorem ordinaryCohomologyPullback_parity_iterate
    {A : Type} [CommRing A] [Algebra ℚ A]
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (n : ℕ) (x : A ⊗[ℚ] OrdinaryCohomologyRing Y ℚ) :
    ((ordinaryCohomologyPullback ℚ f).toLinearMap.baseChange A)
        ((LinearMap.baseChange A
          (DirectSum.lmap (R := ℚ)
            (fun q : ℕ => ((-1 : ℚ) ^ q) • LinearMap.id (R := ℚ)
              (M := ((TopCat.of Y).singularCohomology (ModuleCat.of ℚ ℚ) ℚ
                (ModuleCat.of ℚ ℚ) q : Type)))))^[n] x) =
      ((LinearMap.baseChange A
        (DirectSum.lmap (R := ℚ)
          (fun q : ℕ => ((-1 : ℚ) ^ q) • LinearMap.id (R := ℚ)
            (M := ((TopCat.of X).singularCohomology (ModuleCat.of ℚ ℚ) ℚ
              (ModuleCat.of ℚ ℚ) q : Type))))))^[n]
        (((ordinaryCohomologyPullback ℚ f).toLinearMap.baseChange A) x) := by
  let signY : A ⊗[ℚ] OrdinaryCohomologyRing Y ℚ →ₗ[A]
      A ⊗[ℚ] OrdinaryCohomologyRing Y ℚ :=
    LinearMap.baseChange A
      (DirectSum.lmap (R := ℚ)
        (fun q : ℕ => ((-1 : ℚ) ^ q) • LinearMap.id (R := ℚ)
          (M := ((TopCat.of Y).singularCohomology (ModuleCat.of ℚ ℚ) ℚ
            (ModuleCat.of ℚ ℚ) q : Type))))
  let signX : A ⊗[ℚ] OrdinaryCohomologyRing X ℚ →ₗ[A]
      A ⊗[ℚ] OrdinaryCohomologyRing X ℚ :=
    LinearMap.baseChange A
      (DirectSum.lmap (R := ℚ)
        (fun q : ℕ => ((-1 : ℚ) ^ q) • LinearMap.id (R := ℚ)
          (M := ((TopCat.of X).singularCohomology (ModuleCat.of ℚ ℚ) ℚ
            (ModuleCat.of ℚ ℚ) q : Type))))
  change ((ordinaryCohomologyPullback ℚ f).toLinearMap.baseChange A)
      ((signY)^[n] x) =
    (signX)^[n] (((ordinaryCohomologyPullback ℚ f).toLinearMap.baseChange A) x)
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih (signY x)]
    exact congrArg (fun z => (signX)^[n] z)
      (ordinaryCohomologyPullback_parity (A := A) (X := X) (Y := Y) f x)

end HodgeAtoms
