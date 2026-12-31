module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.line_decomposition

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

variable {k : Type u} [Field k]
local notation "GT" => TauCeti.SplitTorus.groupScheme k (ULift (Fin 1))

/-- A nonzero character twist of a line with nilpotent cap,
giving the same first Chern cap as the line under consideration. -/
abbrev BigJFixedCapPresentation (F : AffineEquivariantDMStack k 1)
    (M : StackFiniteLocallyFreeModule (stackActionQuotient GT F.stack F.action).X) : Prop :=
    ∃ (V : StackFiniteLocallyFreeModule (stackActionQuotient GT F.stack F.action).X)
      (χ : ULift.{u} (Fin 1) →₀ ℤ), χ ≠ 0 ∧
      (∀ x, ∀ t : x.base, (V.pullback x).rank t = 1) ∧
      IsNilpotent (localizedEquivariantChernCap F V 1) ∧
      localizedEquivariantChernCap F M 1 = localizedEquivariantChernCap F
        (stackFiniteLocallyFree_tensor V (stackFiniteLocallyFree_pullback
          (stackActionQuotientForget GT F.stack F.action).left
          (torusCharacterLine (splitTorusOverSpecIso k (ULift.{u} (Fin 1))).symm χ))) 1

/-- The cap on a connected trivial quotient is nilpotent or comes from a nonzero character twist. -/
theorem bigJFixed_component_cap (Y : FppfSliceStack (Spec (CommRingCat.of k)))
    (hY : IsSeparatedDMFiniteType (StackOver.ofSlice Y.val Y.property.1 Y.property.2))
    [ConnectedSpace (StackPoints (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X)]
    {d : _} (hd : IsTorsorQuotientCoconeEvaluation (𝟙 GT) Y Y
      (trivialCoherentAction (yonedaGrp.obj GT) Y.val) (𝟙 _) d) :
    let F : AffineEquivariantDMStack k 1 := ⟨Y, trivialCoherentAction (yonedaGrp.obj GT) Y.val, hY⟩
    ∀ M : StackFiniteLocallyFreeModule (stackActionQuotient GT F.stack F.action).X,
    (∀ x, ∀ t : x.base, (M.pullback x).rank t = 1) →
    IsNilpotent (localizedEquivariantChernCap F M 1) ∨ BigJFixedCapPresentation F M := by
  intro F M hM
  obtain ⟨B, χ, hB, hzero, ⟨e⟩⟩ := bigJFixed_line_decomposition k Y hY hd M hM
  by_cases h : χ = 0
  · exact Or.inl (bigJFixed_fixed_line Y hY hd B hB M hM (hzero h).some)
  · exact Or.inr ⟨_, χ, h, bigJFixed_moving_unit Y hY hd B hB M hM χ e⟩

end HodgeAtoms
