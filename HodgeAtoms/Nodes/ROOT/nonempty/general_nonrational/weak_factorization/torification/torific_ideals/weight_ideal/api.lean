module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.torific_ideals.weight_ideal
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.torific_ideals.weight_ideal

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace HodgeAtoms

variable {K : Type} [Field K] [_root_.IsAlgClosed K]

local notation "𝐒" => Spec (CommRingCat.of K)
local notation "𝐆" => Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))

/-- The weight ideal is the sum indexed by equivariant ideals satisfying the stalk bounds. -/
theorem torificWeightIdeal_eq_iSup {B : Scheme} (b : B ⟶ 𝐒) [LocallyOfFiniteType b]
    [ModObj 𝐆 (Over.mk b)] (c : ℤ) :
    torificWeightIdeal b c =
      let Fstar : Set B :=
        ⋃ (q : closedPoints B) (_ : ¬ IsClosed (Set.range (ClosedPointAction.orbit b q).left)),
          Set.range (ClosedPointAction.orbit b q).left
      ⨆ J : {I : B.IdealSheafData //
          I.comap (γ[𝐆, Over.mk b]).left = I.comap (snd 𝐆 (Over.mk b)).left ∧
          ∀ p : closedPoints B, p.val ∉ Fstar →
            (AlgebraicGeometry.Scheme.IdealSheafData.stalkIdeal I) p.val ≤ torificStalkCharacterIdeal b p c}, J.val := by
  rfl

end HodgeAtoms
