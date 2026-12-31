module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.torific_ideals.weight_ideal.properties

public noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace HodgeAtoms

variable {K : Type} [Field K] [_root_.IsAlgClosed K]

local notation "𝐒" => Spec (CommRingCat.of K)
local notation "𝐆" => Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))

/-- A sheaf realizing the prescribed stalks supplies the opposite inequality
to the defining upper bound for the canonical weight ideal. -/
@[blueprint "torific_weight_ideal_stalks"]
theorem torificWeightIdeal_stalks {B : Scheme} (b : B ⟶ 𝐒) [LocallyOfFiniteType b]
    [ModObj 𝐆 (Over.mk b)] (c : ℤ) (J : B.IdealSheafData)
    (heq : J.comap (γ[𝐆, Over.mk b]).left = J.comap (snd 𝐆 (Over.mk b)).left) :
    let Fstar : Set B :=
      ⋃ (q : closedPoints B) (_ : ¬ IsClosed (Set.range (ClosedPointAction.orbit b q).left)),
        Set.range (ClosedPointAction.orbit b q).left
    (∀ p : closedPoints B, p.val ∉ Fstar →
      (AlgebraicGeometry.Scheme.IdealSheafData.stalkIdeal J) p.val = torificStalkCharacterIdeal b p c) →
    ∀ p : closedPoints B, p.val ∉ Fstar →
      (AlgebraicGeometry.Scheme.IdealSheafData.stalkIdeal (torificWeightIdeal b c)) p.val = torificStalkCharacterIdeal b p c := by
  intro Fstar hJ p hp
  have hgreatest := (torificWeightIdeal_properties b c).2
  have hle : J ≤ torificWeightIdeal b c :=
    hgreatest.2 ⟨heq, fun q hq => (hJ q hq).le⟩
  apply le_antisymm (hgreatest.1.2 p hp)
  rw [← hJ p hp]
  exact Scheme.IdealSheafData.stalkIdeal_mono hle p.val

end HodgeAtoms
