module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.LineBundle.Power
public import Hironaka.Scheme.ProjectiveBundle.Defs
public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.Analysis.Normed.Order.Lattice
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Basic
public import Oka.Algebra.Category.ModuleCat.Sheaf.Coherent.Basic
public import Oka.AlgebraicGeometry.Modules.AffineVanishing
public import Oka.Geometry.RingedSpace.LocallyRingedSpace.Modules
public import TauCeti.AlgebraicGeometry.Cohomology.Affine
public import TauCeti.AlgebraicGeometry.Cohomology.EulerCharacteristic
public import TauCeti.Topology.Sheaves.Cohomology.Instances

@[expose] public section

open AlgebraicGeometry CategoryTheory
open Scheme.Modules
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace HodgeAtoms

/-- The actual sheaf obtained by tensoring `F` with the `m₁`th and `m₂`th
iterated tensor powers of two invertible sheaves on `X`. -/
@[blueprint "change.f15275c437f28c79d1c97f38"]
noncomputable def bihomogeneousTwist (X : Scheme.{u}) (F : X.Modules)
    (L₁ L₂ : TauCeti.AlgebraicGeometry.InvertibleSheaf X) (m₁ m₂ : ℕ) : X.Modules :=
  TauCeti.SheafOfModules.tensorProduct X.sheaf
    (TauCeti.SheafOfModules.tensorProduct X.sheaf F
      (TauCeti.tensorPow L₁ m₁).obj)
    (TauCeti.tensorPow L₂ m₂).obj

/-- A bihomogeneous Hilbert polynomial is the rational polynomial that agrees
with the genuine Euler characteristic of every sufficiently large two-factor
twist of a coherent sheaf on a projective scheme. -/
@[blueprint "change.15160dbdaff8d1c962c65180"]
noncomputable def HasBihomogeneousHilbertPolynomial
    (K : Type u) [Field K] (X : Scheme.{u}) [X.Over (Spec (.of K))]
    [AlgebraicGeometry.IsGrothendieckProjective (X ↘ Spec (.of K))]
    (F : X.Modules)
    (L₁ L₂ : TauCeti.AlgebraicGeometry.InvertibleSheaf X)
    (P : MvPolynomial (Fin 2) ℚ) : Prop :=
  (SheafOfModules.IsCoherent F) ∧
    ∃ N : ℕ, ∀ m₁ m₂ : ℕ, N ≤ m₁ → N ≤ m₂ →
      ∃ n : ℕ,
        (∀ i : ℕ,
          @FiniteDimensional K (Cohomology (bihomogeneousTwist X F L₁ L₂ m₁ m₂) i)
            inferInstance inferInstance
            (Scheme.Modules.cohomologyBaseModule K X
              (bihomogeneousTwist X F L₁ L₂ m₁ m₂) i)) ∧
        (∀ i : ℕ, n ≤ i →
          Subsingleton (Cohomology (bihomogeneousTwist X F L₁ L₂ m₁ m₂) i)) ∧
        P.eval ![(m₁ : ℚ), (m₂ : ℚ)] =
          (Scheme.Modules.eulerCharBelow K X
            (bihomogeneousTwist X F L₁ L₂ m₁ m₂) n : ℚ)

end HodgeAtoms
