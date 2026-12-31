module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homological_restriction_reduction
import all HodgeAtoms.Nodes.«def».chow.equivariant_chow_homological_restriction_reduction
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_restriction_exists.torsor_compat
import all HodgeAtoms.Nodes.«def».chow.equivariant_chow_restriction_exists.torsor_compat
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_induction_comparison.api

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped Bicategory DirectSum MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

variable {k : Type u} [Field k] {r s : ℕ}

local notation "Torus" n:max => TauCeti.SplitTorus.groupScheme k (ULift (Fin n))

/-- Independence of the tuple, unfolded: any two tuples recover the same class. -/
theorem hrIndep_iff (ρ : Torus s ⟶ Torus r) (Y : AffineEquivariantDMStack k r) (j : ℤ)
    (hY : Nonempty (GeometricPoint (Y.restrictGroup ρ).toStackOver.X)) :
    HRIndep ρ Y j hY ↔
      ∀ (t₁ t₂ : HRTuple ρ Y j hY) (x : EquivariantChowGroup Y j)
        (hf₁ : IsFlatMorphismDMStacks (coherentActionUnderlyingMap (Torus r)
          t₁.w.source.stack t₁.w.source.action Y.stack Y.action t₁.w.hom).left)
        (hd₁ : IsPureRelativeDimensionDMStacks (coherentActionUnderlyingMap (Torus r)
          t₁.w.source.stack t₁.w.source.action Y.stack Y.action t₁.w.hom).left t₁.dim)
        (hf₂ : IsFlatMorphismDMStacks (coherentActionUnderlyingMap (Torus r)
          t₂.w.source.stack t₂.w.source.action Y.stack Y.action t₂.w.hom).left)
        (hd₂ : IsPureRelativeDimensionDMStacks (coherentActionUnderlyingMap (Torus r)
          t₂.w.source.stack t₂.w.source.action Y.stack Y.action t₂.w.hom).left t₂.dim),
        (HRTuple.F' t₁).symm
            (equivariantChowFlatPullback t₁.w.source Y t₁.w.hom hf₁ t₁.dim hd₁ j x) =
          (HRTuple.F' t₂).symm
            (equivariantChowFlatPullback t₂.w.source Y t₂.w.hom hf₂ t₂.dim hd₂ j x) :=
  Iff.rfl

/-- The flatness condition on a tuple, unfolded. -/
theorem hrTupleFlat_iff (ρ : Torus s ⟶ Torus r) (Y : AffineEquivariantDMStack k r) (j : ℤ)
    (hY : Nonempty (GeometricPoint (Y.restrictGroup ρ).toStackOver.X))
    (t : HRTuple ρ Y j hY) :
    HRTupleFlat ρ Y j hY t ↔
      IsFlatMorphismDMStacks (coherentActionUnderlyingMap (Torus r)
          t.w.source.stack t.w.source.action Y.stack Y.action t.w.hom).left ∧
        IsPureRelativeDimensionDMStacks (coherentActionUnderlyingMap (Torus r)
          t.w.source.stack t.w.source.action Y.stack Y.action t.w.hom).left t.dim :=
  Iff.rfl

/-- Moving a homogeneous class along an equality of degrees does not change its image in the
total Chow module. -/
private theorem lof_cast (W : AffineEquivariantDMStack k r) {a b : ℤ} (e : a = b)
    (x : EquivariantChowGroup W a) :
    DirectSum.lof ℚ ℤ (fun v => EquivariantChowGroup W v) b
        (LinearEquiv.cast (R := ℚ) (M := fun m : ℤ => ↥(EquivariantChowGroup W m)) e x) =
      DirectSum.lof ℚ ℤ (fun v => EquivariantChowGroup W v) a x := by
  subst e
  rfl

/-- In total Chow homology, the comparison of a tuple is evaluation at its pair followed by the
comparison for the torsor over the mixed space. -/
theorem HRTuple.lof_F' {ρ : Torus s ⟶ Torus r} {Y : AffineEquivariantDMStack k r} {j : ℤ}
    {hY : Nonempty (GeometricPoint (Y.restrictGroup ρ).toStackOver.X)}
    (t : HRTuple ρ Y j hY) (y : EquivariantChowGroup (Y.restrictGroup ρ) j) :
    DirectSum.lof ℚ ℤ (fun v => EquivariantChowGroup t.w.source v) (j + (t.dim : ℤ))
        (HRTuple.F' t y) =
      DirectSum.lof ℚ ℤ (fun v => EquivariantChowGroup t.w.source v)
        (j + (t.a.pair.dimension : ℤ) - s + r)
        (torsorComp t.w.source (t.a.mixed (stackActionQuotientForget (Torus s)
            (Y.restrictGroup ρ).stack (Y.restrictGroup ρ).action))
          (((Y.restrictGroup ρ).comparisons j).mixedDM t.a) t.hW t.e t.he
          (j + (t.a.pair.dimension : ℤ) - s)
          (equivariantChowEval (Y.restrictGroup ρ) j hY t.a y)) := by
  have e : j + (t.a.pair.dimension : ℤ) - s + r = j + (t.dim : ℤ) := by
    have := t.dim_cast
    omega
  refine (lof_cast t.w.source e (HRTuple.F t y)).trans (congrArg _ ?_)
  exact equivariantChowInducedTestComparison_apply (Y.restrictGroup ρ) t.w.source j t.a hY t.hW
    t.e t.he y

end HodgeAtoms.Stack
