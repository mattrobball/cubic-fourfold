module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.projective_reduction.blowup_chain
public import Hironaka.Scheme.ProjectiveBundle.Defs
import Hironaka.Scheme.BlowUp.BlowUpMap
import Hironaka.Scheme.BlowUp.ClosedImmersionLift
import Hironaka.Scheme.BlowUpSequence.ConcatApi
import Hironaka.Scheme.BlowUpSequence.Projective
import Hironaka.Scheme.ProjectiveBundle.BlowUp
import Mathlib.AlgebraicGeometry.Noetherian

@[expose] public section

open AlgebraicGeometry CategoryTheory

local notation "𝐒" => Spec (CommRingCat.of ℂ)

namespace HodgeAtoms

/-- The composite of a finite chain of smooth-center blowups of a complete nonsingular variety
over `ℂ` is a projective morphism. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.factor_chain.blowup_projective"]
theorem blowupChain_projective
    {X X' : Scheme.{0}} (sX : X ⟶ 𝐒) (s' : X' ⟶ 𝐒)
    (hXint : AlgebraicGeometry.IsIntegral X) (hXsep : Scheme.IsSeparated X) (hXft : FiniteType sX)
    (hXsm : Smooth sX) (hXpr : IsProper sX)
    (hInt : AlgebraicGeometry.IsIntegral X') (hSep : Scheme.IsSeparated X') (hFT : FiniteType s')
    (hSm : Smooth s')
    (g : X' ⟶ X) (hg : s' = g ≫ sX) (W : X.Opens)
    (chain : HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.projective_reduction.blowup_chain X X' sX s'
      hXint hXsep hXft hXsm hInt hSep hFT hSm g hg W) :
    IsGrothendieckProjective g := by
  have hPrefix (j : Fin (chain.length + 1)) :
      ∃ S : X.BlowUpSequence, ∃ e : S.last ≅ chain.vertex j,
        e.hom ≫ chain.composite j = S.composite := by
    induction j using Fin.induction with
    | zero =>
      refine ⟨.nil X, eqToIso chain.start.symm, ?_⟩
      rw [chain.composite_start]
      have hId {Y : Scheme.{0}} (h : X = Y) :
          eqToHom h ≫ (h ▸ (𝟙 X) : Y ⟶ X) = 𝟙 X := by
        subst Y
        simp
      exact hId chain.start.symm
    | succ j ih =>
      obtain ⟨S, e, he⟩ := ih
      obtain ⟨a, ha⟩ := chain.blowup_iso j
      -- Pull the next center back to the last scheme of the sequence built so far.
      let J := (chain.center j).comap e.hom
      let T : S.last.BlowUpSequence := .cons _ J (.nil _)
      have hT : T.composite = J.blowUpπ := Category.id_comp _
      let lift := @asIso _ _ _ _ (Scheme.Hom.blowUpMap e.hom (chain.center j))
        (isIso_blowUpMap_of_isIso _ _)
      have hOver : (Scheme.Hom.blowUpMap e.hom (chain.center j) ≫ a.inv) ≫
          chain.composite j.succ = J.blowUpπ ≫ S.composite := by
        rw [chain.composite_step, ← ha]
        simp only [J, Category.assoc, Iso.inv_hom_id_assoc, blowUpMap_π_assoc, he]
      refine ⟨S.concat T, eqToIso (S.last_concat T) ≪≫ lift ≪≫ a.symm, ?_⟩
      rw [S.composite_concat T, hT]
      exact (Category.assoc (eqToHom (S.last_concat T)) (lift.hom ≫ a.inv) _).trans
        (congrArg (eqToHom (S.last_concat T) ≫ ·) hOver)
  have : IsLocallyNoetherian X :=
    @LocallyOfFiniteType.isLocallyNoetherian _ _ sX hXpr.toLocallyOfFiniteType inferInstance
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace sX
  have : AlgebraicGeometry.IsNoetherian X := ⟨⟩
  obtain ⟨S, e, he⟩ := hPrefix (Fin.last chain.length)
  have := S.isProjective_composite
  have hLast : IsGrothendieckProjective (chain.composite (Fin.last chain.length)) := by
    have hcomp : e.inv ≫ S.composite = chain.composite (Fin.last chain.length) := by
      rw [← he, Iso.inv_hom_id_assoc]
    rw [← hcomp]
    exact IsGrothendieckProjective.isIso_comp e.inv S.composite
  have hTransport {A B : Scheme.{0}} (h : A = B) (f : A ⟶ X)
      (hf : IsGrothendieckProjective f) : IsGrothendieckProjective (h ▸ f : B ⟶ X) := by
    cases h
    exact hf
  rw [← chain.composite_finish]
  exact hTransport chain.finish _ hLast

end HodgeAtoms
