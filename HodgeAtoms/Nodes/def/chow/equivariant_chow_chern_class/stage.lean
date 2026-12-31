module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.equivariant_chern_operations_compatible
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_eval

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory DirectSum MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

variable {k : Type u} [Field k] {r : ℕ}

local notation "Tgrp" => TauCeti.SplitTorus.groupScheme k (ULift (Fin r))

/-- The `j`-th Chern operation on the degree-`i` equivariant Chow group of `Z`, computed at
the stable stage `b` (stable for both `i` and `i - j`) from the ordinary Chern operations
`C`: evaluate at `b`, apply the ordinary `j`-th Chern operation of the bundle pulled back to
the mixed space, and transport back through evaluation at the same pair viewed in degree
`i - j`. -/
def stageChern
    (C : ∀ (Y : StackOver (Spec (CommRingCat.of k))) (_hY : IsSeparatedDMFiniteType Y)
      (_F : StackFiniteLocallyFreeModule Y.X) (j : ℕ) (m : ℤ),
      rationalChowGroup Y.X m →ₗ[ℚ] rationalChowGroup Y.X (m - (j : ℤ)))
    (Z : AffineEquivariantDMStack k r)
    (F : StackFiniteLocallyFreeModule (stackActionQuotient Tgrp Z.stack Z.action).X)
    (j : ℕ) (i : ℤ) (hZ : Nonempty (GeometricPoint Z.toStackOver.X))
    (b : EdidinGrahamStablePair (K := k) r i Z.toStackOver.chowDimension)
    (hb : Z.toStackOver.chowDimension - (i - (j : ℤ)) < (b.codim : ℤ)) :
    EquivariantChowGroup Z i →ₗ[ℚ] EquivariantChowGroup Z (i - (j : ℤ)) :=
  let b' : EdidinGrahamStablePair (K := k) r (i - (j : ℤ)) Z.toStackOver.chowDimension :=
    ⟨b.codim, hb, b.pair, b.classifying, b.classifies⟩
  let Fb := stackFiniteLocallyFree_pullback
    ((b.toQuotient (stackActionQuotientForget _ Z.stack Z.action)).left) F
  let ordinary := C
  ((equivariantChowEval Z (i - (j : ℤ)) hZ b').symm.toLinearMap).comp
    ((rationalChowReindex (X := (b.mixed (stackActionQuotientForget _ Z.stack Z.action)).X)
        (by show i + (b.pair.dimension : ℤ) - (r : ℤ) - (j : ℤ) =
            i - (j : ℤ) + (b'.pair.dimension : ℤ) - (r : ℤ)
            change _ = i - (j : ℤ) + (b.pair.dimension : ℤ) - (r : ℤ)
            omega)).comp
      ((ordinary (b.mixed (stackActionQuotientForget _ Z.stack Z.action))
          ((Z.comparisons i).mixedDM b) Fb j
          (i + (b.pair.dimension : ℤ) - (r : ℤ))).comp
        (equivariantChowEval Z i hZ b).toLinearMap))

/-- The value of the stage Chern operation on a class: evaluation, ordinary Chern operation
on the mixed space, and transport back. -/
theorem stageChern_apply
    (C : ∀ (Y : StackOver (Spec (CommRingCat.of k))) (_hY : IsSeparatedDMFiniteType Y)
      (_F : StackFiniteLocallyFreeModule Y.X) (j : ℕ) (m : ℤ),
      rationalChowGroup Y.X m →ₗ[ℚ] rationalChowGroup Y.X (m - (j : ℤ)))
    (Z : AffineEquivariantDMStack k r)
    (F : StackFiniteLocallyFreeModule (stackActionQuotient Tgrp Z.stack Z.action).X)
    (j : ℕ) (i : ℤ) (hZ : Nonempty (GeometricPoint Z.toStackOver.X))
    (b : EdidinGrahamStablePair (K := k) r i Z.toStackOver.chowDimension)
    (hb : Z.toStackOver.chowDimension - (i - (j : ℤ)) < (b.codim : ℤ))
    (x : EquivariantChowGroup Z i) :
    stageChern C Z F j i hZ b hb x =
      (equivariantChowEval Z (i - (j : ℤ)) hZ
        ⟨b.codim, hb, b.pair, b.classifying, b.classifies⟩).symm
        (rationalChowReindex (by show i + (b.pair.dimension : ℤ) - (r : ℤ) - (j : ℤ) = i - (j : ℤ) + (b.pair.dimension : ℤ) - (r : ℤ); omega)
          (C (b.mixed (stackActionQuotientForget _ Z.stack Z.action))
            ((Z.comparisons i).mixedDM b)
            (stackFiniteLocallyFree_pullback
              ((b.toQuotient (stackActionQuotientForget _ Z.stack Z.action)).left) F) j
            (i + (b.pair.dimension : ℤ) - (r : ℤ))
            (equivariantChowEval Z i hZ b x))) := by
  rfl

end HodgeAtoms.Stack
