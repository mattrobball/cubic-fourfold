module

public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Scheme.BlowUpSequence.Pullback

public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

/-- The last stage of the pullback of a succession of blow-ups along a flat morphism is the fibre
product of the last stage with the source. -/
@[blueprint "blowup_sequence_pullback_last"]
theorem blowUpSequence_exists_isPullback_last {X Y : Scheme} (S : X.BlowUpSequence) (h : Y ⟶ X)
    [Flat h] (T : Y.BlowUpSequence) (hT : T = S.pullback h) :
    ∃ L : T.last ⟶ S.last, IsPullback L T.composite S.composite h := by
  subst hT
  have H : ∃ L : (S.pullback h).stage (S.pullbackStageIdx h (Fin.last S.length)) ⟶ S.last,
      IsPullback L ((S.pullback h).stageMap (S.pullbackStageIdx h (Fin.last S.length)))
        S.composite h :=
    ⟨_, AlgebraicGeometry.isPullback_pullbackStageHom S h (Fin.last S.length)⟩
  revert H
  generalize hi : S.pullbackStageIdx h (Fin.last S.length) = i
  obtain rfl : i = Fin.last _ := by
    rw [← hi]
    ext
    simp [AlgebraicGeometry.length_pullback]
  exact id

end HodgeAtoms
