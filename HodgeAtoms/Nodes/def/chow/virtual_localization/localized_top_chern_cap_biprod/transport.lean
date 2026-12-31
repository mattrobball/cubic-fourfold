module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.localized_top_chern_cap_biprod

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory DirectSum MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Two homogeneous classes in equal degrees give the same element of the total Chow module
once their evaluations at one stable pair agree. -/
theorem inc_eval_symm_cast_of_codim {k : Type u} [Field k] {r : ℕ}
    (X : AffineEquivariantDMStack k r) (hX : Nonempty (GeometricPoint X.toStackOver.X))
    {j1 j2 : ℤ} (hj : j1 = j2)
    (b1 : EdidinGrahamStablePair (K := k) r j1 X.toStackOver.chowDimension)
    (b2 : EdidinGrahamStablePair (K := k) r j2 X.toStackOver.chowDimension)
    (hcod : b1.codim = b2.codim) (hpair : HEq b1.pair b2.pair)
    (hclass : HEq b1.classifying b2.classifying)
    (e : rationalChowGroup
        (b2.mixed (stackActionQuotientForget _ X.stack X.action)).X
        (j2 + b2.pair.dimension - (r : ℤ)) =
      rationalChowGroup
        (b1.mixed (stackActionQuotientForget _ X.stack X.action)).X
        (j1 + b1.pair.dimension - (r : ℤ)))
    (w2 : rationalChowGroup
        (b2.mixed (stackActionQuotientForget _ X.stack X.action)).X
        (j2 + b2.pair.dimension - (r : ℤ))) :
    DirectSum.lof ℚ ℤ (fun v => EquivariantChowGroup X v) j2
        ((equivariantChowEval X j2 hX b2).symm w2) =
      DirectSum.lof ℚ ℤ (fun v => EquivariantChowGroup X v) j1
        ((equivariantChowEval X j1 hX b1).symm (cast e w2)) := by
  obtain ⟨c1, s1, p1, cl1, cf1⟩ := b1
  obtain ⟨c2, s2, p2, cl2, cf2⟩ := b2
  subst hj
  have hc : c1 = c2 := hcod
  subst hc
  have hp : p1 = p2 := eq_of_heq hpair
  subst hp
  have hcl : cl1 = cl2 := eq_of_heq hclass
  subst hcl
  rfl

/-- A cast after a reindexing is the reindexing along the composite degree equality. -/
theorem cast_rationalChowReindex_of_eq {Y : StackInGroupoids.{u}} {n1 n2 n3 : ℤ}
    (e : rationalChowGroup Y n2 = rationalChowGroup Y n3)
    (p1 : n1 = n2) (p3 : n1 = n3) (y : rationalChowGroup Y n1) :
    cast e (rationalChowReindex (X := Y) p1 y) =
      rationalChowReindex (X := Y) p3 y := by
  subst p1
  subst p3
  cases e
  rfl

end HodgeAtoms.Stack
